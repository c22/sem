use std::ops::ControlFlow;
use tree_sitter::{Node, Tree};

use crate::model::entity::{build_entity_id, SemanticEntity};
use crate::utils::hash::{content_hash, structural_hash, structural_hash_excluding_range};
use super::languages::LanguageConfig;

pub fn extract_entities(
    tree: &Tree,
    file_path: &str,
    config: &LanguageConfig,
    source_code: &str,
) -> Vec<SemanticEntity> {
    let mut visitor = ExtractVisitor {
        file_path,
        config,
        entities: Vec::new(),
        parent_id_stack: Vec::new(),
    };
    let _ = walk_tree(
        tree.root_node(),
        config,
        source_code.as_bytes(),
        None,
        None,
        &mut visitor,
    );
    visitor.entities
}

/// Check whether a named entity may exist in the AST.
///
/// Returns `true` if the name is found via a thorough AST walk that goes
/// beyond [`extract_entities`] (multi-binding declarations, C-like
/// declarator chains, etc.). Returns `false` only when the name is
/// definitely absent.
pub fn named_entity_may_exist(tree: &Tree, config: &LanguageConfig, source_code: &str, name: &str) -> bool {
    let mut visitor = DefinitionCheckVisitor { target: name };
    walk_tree(
        tree.root_node(),
        config,
        source_code.as_bytes(),
        None,
        None,
        &mut visitor,
    )
    .is_break()
}

// ---------------------------------------------------------------------------
// Tree walk infrastructure
// ---------------------------------------------------------------------------

/// Controls how the walk proceeds after visiting an entity.
enum WalkDirective {
    /// Recurse into container children with this entity as parent scope.
    Descend,
    /// Skip container recursion; fall through to default child traversal.
    Skip,
}

/// Visitor callbacks for the entity tree walk.
trait EntityVisitor {
    /// Called when a named entity is discovered.
    ///
    /// * `name` - qualified entity name (HCL qualification already applied)
    /// * `entity_type` - mapped type (e.g. "function", "class", "module")
    /// * `node` - tree-sitter AST node
    /// * `source` - source bytes
    /// * `enclosing_entity_node_type` - tree-sitter type of the nearest enclosing entity
    fn on_entity(
        &mut self,
        name: &str,
        entity_type: &str,
        node: Node,
        source: &[u8],
        enclosing_entity_node_type: Option<&'static str>,
    ) -> ControlFlow<(), WalkDirective>;

    /// Called before descending into container children of an entity.
    /// `node_type` is the tree-sitter node type of the entity being descended into.
    fn on_descend(&mut self, _name: &str, _node_type: &str) {}

    /// Called after returning from an entity's container children.
    fn on_exit(&mut self) {}
}

/// Walk the AST, discovering entities and delegating to the visitor.
fn walk_tree(
    node: Node,
    config: &LanguageConfig,
    source: &[u8],
    parent_name: Option<&str>,
    enclosing_entity_node_type: Option<&'static str>,
    visitor: &mut impl EntityVisitor,
) -> ControlFlow<()> {
    let node_type = node.kind();

    // Call-based entities (Elixir: def, defmodule, etc.)
    // Call nodes aren't in entity_node_types, so suppression rules don't
    // apply and enclosing_entity_node_type passes through unchanged.
    // Revisit if a language needs suppression rules for call-based containers.
    if node_type == "call" && !config.call_entity_identifiers.is_empty() {
        if let Some((name, entity_type)) = extract_call_entity(node, config, source) {
            let directive = visitor.on_entity(
                &name, entity_type, node, source, enclosing_entity_node_type,
            )?;
            if matches!(directive, WalkDirective::Descend) {
                visit_container_children(
                    node, config, source, &name,
                    enclosing_entity_node_type, visitor,
                )?;
            }
            return ControlFlow::Continue(());
        }
    }

    // AST entity nodes (functions, classes, etc.)
    if config.entity_node_types.contains(&node_type) {
        let entity_type = if node_type == "decorated_definition" {
            map_decorated_type(node)
        } else {
            map_node_type(node_type)
        };

        if let Some(name) = extract_name(node, source)
            .map(|raw| qualify_hcl_name(&raw, node_type, parent_name, enclosing_entity_node_type))
        {
            let directive = visitor.on_entity(
                &name, entity_type, node, source, enclosing_entity_node_type,
            )?;

            // Emit additional bindings from multi-declarator nodes
            // (e.g. `const a = 1, b = 2` → also emit `b`).
            // These are leaf entities with no container children.
            for extra_name in extract_additional_names(node, source, &name) {
                visitor.on_entity(
                    &extra_name, entity_type, node, source, enclosing_entity_node_type,
                )?;
            }

            match directive {
                WalkDirective::Descend => {
                    visit_container_children(
                        node, config, source, &name,
                        Some(node_type), visitor,
                    )?;
                    return ControlFlow::Continue(());
                }
                WalkDirective::Skip => {
                    // Fall through to default child recursion (suppressed entities).
                }
            }
        } else {
            // Nameless entity node (e.g. Go grouped `var (...)`).
            // Emit bindings found inside as individual entities.
            for name in extract_additional_names(node, source, "") {
                visitor.on_entity(
                    &name, entity_type, node, source, enclosing_entity_node_type,
                )?;
            }
            // Fall through to default child recursion.
        }
    }

    // Export statements: drill into the declaration child.
    if node_type == "export_statement" {
        if let Some(declaration) = node.child_by_field_name("declaration") {
            walk_tree(
                declaration, config, source, parent_name,
                enclosing_entity_node_type, visitor,
            )?;
            return ControlFlow::Continue(());
        }
    }

    // Default: recurse into all named children.
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        walk_tree(
            child, config, source, parent_name,
            enclosing_entity_node_type, visitor,
        )?;
    }

    ControlFlow::Continue(())
}

/// Recurse into container children of an entity node.
/// `on_descend`/`on_exit` are always structurally paired.
fn visit_container_children(
    node: Node,
    config: &LanguageConfig,
    source: &[u8],
    parent_name: &str,
    enclosing_entity_node_type: Option<&'static str>,
    visitor: &mut impl EntityVisitor,
) -> ControlFlow<()> {
    visitor.on_descend(parent_name, node.kind());
    let result = (|| {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if config.container_node_types.contains(&child.kind()) {
                let mut inner_cursor = child.walk();
                for nested in child.named_children(&mut inner_cursor) {
                    walk_tree(
                        nested, config, source, Some(parent_name),
                        enclosing_entity_node_type, visitor,
                    )?;
                }
            }
        }
        ControlFlow::Continue(())
    })();
    visitor.on_exit();
    result
}

// ---------------------------------------------------------------------------
// Visitors
// ---------------------------------------------------------------------------

/// Collects [`SemanticEntity`] values from the AST.
struct ExtractVisitor<'a> {
    file_path: &'a str,
    config: &'a LanguageConfig,
    entities: Vec<SemanticEntity>,
    parent_id_stack: Vec<String>,
}

impl EntityVisitor for ExtractVisitor<'_> {
    fn on_entity(
        &mut self,
        name: &str,
        entity_type: &str,
        node: Node,
        source: &[u8],
        enclosing_entity_node_type: Option<&'static str>,
    ) -> ControlFlow<(), WalkDirective> {
        // Call-based entities (e.g. Elixir macros) bypass skip rules since
        // only AST entity nodes can be suppressed.
        if node.kind() != "call"
            && should_skip_entity(self.config, enclosing_entity_node_type, node.kind())
        {
            return ControlFlow::Continue(WalkDirective::Skip);
        }

        let parent_id = self.parent_id_stack.last().map(String::as_str);
        let content = node_text(node, source).to_string();
        let struct_hash = compute_structural_hash(node, source);

        let entity = SemanticEntity {
            id: build_entity_id(self.file_path, entity_type, name, parent_id),
            file_path: self.file_path.to_string(),
            entity_type: entity_type.to_string(),
            name: name.to_string(),
            parent_id: parent_id.map(String::from),
            content_hash: content_hash(&content),
            structural_hash: Some(struct_hash),
            content,
            start_line: node.start_position().row + 1,
            end_line: node.end_position().row + 1,
            metadata: None,
        };

        self.entities.push(entity);
        ControlFlow::Continue(WalkDirective::Descend)
    }

    fn on_descend(&mut self, name: &str, _node_type: &str) {
        // Push the last entity's ID so nested entities get the correct parent_id.
        // Structurally paired with on_exit via visit_container_children.
        let parent_id = self.parent_id_stack.last().map(String::as_str);
        if let Some(entity) = self.entities.last() {
            self.parent_id_stack.push(entity.id.clone());
        } else {
            // Fallback: on_descend is only called after on_entity returned Descend.
            self.parent_id_stack.push(
                build_entity_id(self.file_path, "", name, parent_id),
            );
        }
    }

    fn on_exit(&mut self) {
        self.parent_id_stack.pop();
    }
}

/// Checks whether any entity has a given name, with early exit on match.
///
/// Goes beyond [`extract_name`] by scanning multi-binding declarations
/// for additional names (e.g. `const a = 1, b = 2`, C-like declarator
/// chains).
struct DefinitionCheckVisitor<'a> {
    target: &'a str,
}

impl DefinitionCheckVisitor<'_> {
    /// Check multi-binding names beyond what `extract_name` returned.
    fn check_additional_names(&self, node: Node, source: &[u8]) -> ControlFlow<()> {
        let names = collect_all_binding_names(node, source);
        for name in &names {
            if name == self.target {
                return ControlFlow::Break(());
            }
        }
        ControlFlow::Continue(())
    }
}

impl EntityVisitor for DefinitionCheckVisitor<'_> {
    fn on_entity(
        &mut self,
        name: &str,
        _entity_type: &str,
        node: Node,
        source: &[u8],
        _enclosing_entity_node_type: Option<&'static str>,
    ) -> ControlFlow<(), WalkDirective> {
        if name == self.target {
            return ControlFlow::Break(());
        }

        // Check additional bindings in multi-declarator nodes.
        self.check_additional_names(node, source)?;

        ControlFlow::Continue(WalkDirective::Descend)
    }
}


// ---------------------------------------------------------------------------
// Multi-binding extraction
// ---------------------------------------------------------------------------

/// Node types that represent individual bindings inside multi-declarator nodes.
const BINDING_NODE_TYPES: &[&str] = &[
    "variable_declarator", // JS/TS: const a = 1, b = 2
    "var_spec",            // Go: var (a = 1; b = 2)
    "const_spec",          // Go: const (A = 1; B = 2)
    "type_spec",           // Go: type (Foo struct{}; Bar struct{})
    "type_alias",          // Go: type A = B
    "init_declarator",     // C/C++: int a = 1, b = 2
];

/// Collect all resolvable binding names from a node.
/// Used by `DefinitionCheckVisitor` for thorough name checking.
fn collect_all_binding_names(node: Node, source: &[u8]) -> Vec<String> {
    let mut names = Vec::new();
    let mut stack = vec![node];
    while let Some(current) = stack.pop() {
        let mut cursor = current.walk();
        for child in current.named_children(&mut cursor) {
            if BINDING_NODE_TYPES.contains(&child.kind()) {
                if let Some(name_node) = child.child_by_field_name("name") {
                    if is_simple_name_node(name_node.kind()) {
                        names.push(node_text(name_node, source).to_string());
                    }
                    // Skip pattern nodes (destructuring) — can't resolve.
                } else if let Some(id) = extract_name_via_declarator(child, source) {
                    names.push(id);
                }
                continue;
            }
            if is_container_or_body(child.kind()) {
                continue;
            }
            stack.push(child);
        }
    }
    // C-like bare declarator fields (e.g. `int a, b;`).
    collect_declarator_field_names(node, source, &mut names);
    names
}

/// Extract names of bindings beyond the first from a multi-declarator node.
///
/// `first_name` is the name already returned by `extract_name` (to skip).
/// For nodes that aren't multi-declarator, returns an empty vec.
fn extract_additional_names(node: Node, source: &[u8], first_name: &str) -> Vec<String> {
    let mut names = Vec::new();
    collect_binding_names(node, source, &mut names);
    // C-like bare declarator-field children.
    collect_declarator_field_names(node, source, &mut names);
    // Remove the first name (already emitted by extract_name).
    if !first_name.is_empty() {
        if let Some(pos) = names.iter().position(|n| n == first_name) {
            names.remove(pos);
        }
    }
    names
}

/// Collect simple identifier names from known binding node types.
fn collect_binding_names(node: Node, source: &[u8], names: &mut Vec<String>) {
    let mut stack = vec![node];
    while let Some(current) = stack.pop() {
        let mut cursor = current.walk();
        for child in current.named_children(&mut cursor) {
            if BINDING_NODE_TYPES.contains(&child.kind()) {
                // Try `name` field (JS/TS, Go).
                if let Some(name_node) = child.child_by_field_name("name") {
                    if is_simple_name_node(name_node.kind()) {
                        names.push(node_text(name_node, source).to_string());
                    }
                    // Skip pattern nodes (destructuring) — can't resolve.
                } else if let Some(id) = extract_name_via_declarator(child, source) {
                    names.push(id);
                }
                continue; // Don't recurse into binding internals.
            }
            if is_container_or_body(child.kind()) {
                continue;
            }
            stack.push(child);
        }
    }
}

/// Collect names from C-like `declarator` field children not wrapped
/// in a binding node (e.g. `int a, b;`).
fn collect_declarator_field_names(node: Node, source: &[u8], names: &mut Vec<String>) {
    for i in 0..node.child_count() as u32 {
        if node.field_name_for_child(i) == Some("declarator") {
            if let Some(child) = node.child(i) {
                if BINDING_NODE_TYPES.contains(&child.kind()) {
                    continue; // Already handled by collect_binding_names.
                }
                if let Some(id_node) = unwrap_declarator_to_identifier(child) {
                    names.push(node_text(id_node, source).to_string());
                }
            }
        }
    }
}

/// Scope boundaries that binding scanners should not recurse into.
fn is_container_or_body(kind: &str) -> bool {
    matches!(
        kind,
        "statement_block"
            | "block"
            | "class_body"
            | "interface_body"
            | "enum_body"
            | "declaration_list"   // C++, Rust
            | "field_declaration_list" // Go, C
            | "body"              // Elixir
            | "do_block"          // Elixir
    )
}

/// Check if a node is a simple identifier that can be used as a name.
fn is_simple_name_node(kind: &str) -> bool {
    matches!(kind, "identifier" | "type_identifier")
}

/// Extract a name from a C-like declarator chain (init_declarator, etc.).
fn extract_name_via_declarator(node: Node, source: &[u8]) -> Option<String> {
    let declarator = node.child_by_field_name("declarator")?;
    let id_node = unwrap_declarator_to_identifier(declarator)?;
    Some(node_text(id_node, source).to_string())
}

/// Walk through C-like declarator wrappers to find the innermost identifier.
fn unwrap_declarator_to_identifier(node: Node) -> Option<Node> {
    match node.kind() {
        "identifier" | "field_identifier" => Some(node),
        "pointer_declarator" | "function_declarator" | "array_declarator"
        | "parenthesized_declarator" => {
            if let Some(inner) = node.child_by_field_name("declarator") {
                unwrap_declarator_to_identifier(inner)
            } else {
                let mut cursor = node.walk();
                let result = node.named_children(&mut cursor)
                    .find(|c| c.kind() == "identifier" || c.kind() == "field_identifier");
                result
            }
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Compute the structural hash for an entity, excluding the name token so that
/// renames of otherwise identical entities produce the same hash.
fn compute_structural_hash(node: Node, source: &[u8]) -> String {
    match find_name_byte_range(node, source) {
        Some((start, end)) => structural_hash_excluding_range(node, source, start, end),
        None => structural_hash(node, source),
    }
}

/// Find the byte range of the name node, mirroring extract_name() logic.
/// Returns (start_byte, end_byte) of the name token to exclude from hashing.
fn find_name_byte_range(node: Node, _source: &[u8]) -> Option<(usize, usize)> {
    // Try 'name' field first (works for most languages)
    if let Some(name_node) = node.child_by_field_name("name") {
        return Some((name_node.start_byte(), name_node.end_byte()));
    }

    let node_type = node.kind();

    // Variable/lexical declarations: name is inside variable_declarator
    if node_type == "lexical_declaration" || node_type == "variable_declaration" {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "variable_declarator" {
                if let Some(decl_name) = child.child_by_field_name("name") {
                    return Some((decl_name.start_byte(), decl_name.end_byte()));
                }
            }
        }
    }

    // Decorated definitions (Python): look at the inner definition
    if node_type == "decorated_definition" {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "function_definition" || child.kind() == "class_definition" {
                if let Some(inner_name) = child.child_by_field_name("name") {
                    return Some((inner_name.start_byte(), inner_name.end_byte()));
                }
            }
        }
    }

    // C/C++ function_definition: name is inside declarator
    if node_type == "function_definition" {
        if let Some(declarator) = node.child_by_field_name("declarator") {
            return find_declarator_name_range(declarator);
        }
    }

    // C++ template_declaration
    if node_type == "template_declaration" {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() != "template_parameter_list" {
                if let Some(name) = child.child_by_field_name("name") {
                    return Some((name.start_byte(), name.end_byte()));
                }
                if let Some(declarator) = child.child_by_field_name("declarator") {
                    return find_declarator_name_range(declarator);
                }
            }
        }
    }

    // C declarations
    if node_type == "declaration" || node_type == "type_definition" {
        if let Some(declarator) = node.child_by_field_name("declarator") {
            return find_declarator_name_range(declarator);
        }
    }

    // Fallback: first identifier child
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "identifier" || child.kind() == "type_identifier" {
            return Some((child.start_byte(), child.end_byte()));
        }
    }

    None
}

/// Find the byte range of the name within a C-style declarator chain.
fn find_declarator_name_range(node: Node) -> Option<(usize, usize)> {
    match node.kind() {
        "identifier" | "type_identifier" | "field_identifier" => {
            Some((node.start_byte(), node.end_byte()))
        }
        "qualified_identifier" | "scoped_identifier" => {
            Some((node.start_byte(), node.end_byte()))
        }
        "pointer_declarator" | "function_declarator" | "array_declarator"
        | "parenthesized_declarator" => {
            if let Some(inner) = node.child_by_field_name("declarator") {
                find_declarator_name_range(inner)
            } else {
                let mut cursor = node.walk();
                let result = node
                    .named_children(&mut cursor)
                    .find(|c| c.kind() == "identifier" || c.kind() == "type_identifier")
                    .map(|c| (c.start_byte(), c.end_byte()));
                result
            }
        }
        _ => {
            if let Some(name) = node.child_by_field_name("name") {
                return Some((name.start_byte(), name.end_byte()));
            }
            let mut cursor = node.walk();
            let result = node
                .named_children(&mut cursor)
                .find(|c| c.kind() == "identifier" || c.kind() == "type_identifier")
                .map(|c| (c.start_byte(), c.end_byte()));
            result
        }
    }
}

fn extract_name(node: Node, source: &[u8]) -> Option<String> {
    // Try 'name' field first (works for most languages)
    if let Some(name_node) = node.child_by_field_name("name") {
        return Some(node_text(name_node, source).to_string());
    }

    // For variable/lexical declarations, try to get the declarator name
    let node_type = node.kind();

    // For Rust impl blocks, construct unique name from trait + type
    // e.g. "impl Display for Foo" -> "Display for Foo", "impl Foo" -> "Foo"
    if node_type == "impl_item" {
        let trait_node = node.child_by_field_name("trait");
        let type_node = node.child_by_field_name("type");
        match (trait_node, type_node) {
            (Some(trait_n), Some(type_n)) => {
                return Some(format!(
                    "{} for {}",
                    node_text(trait_n, source),
                    node_text(type_n, source)
                ));
            }
            (None, Some(type_n)) => {
                return Some(node_text(type_n, source).to_string());
            }
            _ => {} // fall through to generic fallback
        }
    }

    if node_type == "lexical_declaration" || node_type == "variable_declaration" {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "variable_declarator" {
                if let Some(decl_name) = child.child_by_field_name("name") {
                    return Some(node_text(decl_name, source).to_string());
                }
            }
        }
    }

    // For decorated definitions (Python), look at the inner definition
    if node_type == "decorated_definition" {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "function_definition" || child.kind() == "class_definition" {
                if let Some(inner_name) = child.child_by_field_name("name") {
                    return Some(node_text(inner_name, source).to_string());
                }
            }
        }
    }

    // For C/C++ function_definition, the name is inside the declarator
    if node_type == "function_definition" {
        if let Some(declarator) = node.child_by_field_name("declarator") {
            return extract_declarator_name(declarator, source);
        }
    }

    // For C++ template_declaration, look at the inner declaration
    if node_type == "template_declaration" {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            let kind = child.kind();
            if kind != "template_parameter_list" {
                // The inner declaration (class, function, etc.)
                if let Some(name) = child.child_by_field_name("name") {
                    return Some(node_text(name, source).to_string());
                }
                if let Some(declarator) = child.child_by_field_name("declarator") {
                    return extract_declarator_name(declarator, source);
                }
            }
        }
    }

    // For C++ namespace_definition
    if node_type == "namespace_definition" {
        if let Some(name_node) = node.child_by_field_name("name") {
            return Some(node_text(name_node, source).to_string());
        }
    }

    // For C++ class_specifier
    if node_type == "class_specifier" {
        if let Some(name_node) = node.child_by_field_name("name") {
            return Some(node_text(name_node, source).to_string());
        }
    }

    // For C# property_declaration, namespace_declaration, struct_declaration
    if node_type == "property_declaration" || node_type == "namespace_declaration" || node_type == "struct_declaration" {
        if let Some(name_node) = node.child_by_field_name("name") {
            return Some(node_text(name_node, source).to_string());
        }
    }

    // For C declarations (global vars, function prototypes), extract the declarator name
    if node_type == "declaration" {
        if let Some(declarator) = node.child_by_field_name("declarator") {
            // Could be a plain identifier, pointer_declarator, function_declarator, etc.
            return extract_declarator_name(declarator, source);
        }
    }

    // For C struct/enum/union specifiers, try the 'name' field
    if node_type == "struct_specifier"
        || node_type == "enum_specifier"
        || node_type == "union_specifier"
    {
        if let Some(name_node) = node.child_by_field_name("name") {
            return Some(node_text(name_node, source).to_string());
        }
    }

    // For C type_definition (typedef), look for the type name
    if node_type == "type_definition" {
        if let Some(declarator) = node.child_by_field_name("declarator") {
            return extract_declarator_name(declarator, source);
        }
    }

    // For XML elements, extract tag name from STag or EmptyElemTag
    if node_type == "element" {
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            if child.kind() == "STag" || child.kind() == "EmptyElemTag" {
                if let Some(name_node) = child.child_by_field_name("name") {
                    return Some(node_text(name_node, source).to_string());
                }
                // Fallback: first Name child
                let mut inner = child.walk();
                for inner_child in child.named_children(&mut inner) {
                    if inner_child.kind() == "Name" {
                        return Some(node_text(inner_child, source).to_string());
                    }
                }
            }
        }
    }

    // For HCL blocks, combine block type with labels (e.g., resource.cloudflare_record.dns)
    if node_type == "block" {
        let mut parts = Vec::new();
        let mut cursor = node.walk();
        for child in node.named_children(&mut cursor) {
            match child.kind() {
                "identifier" => parts.push(node_text(child, source).to_string()),
                "string_lit" => {
                    let text = node_text(child, source);
                    parts.push(text.trim_matches('"').to_string());
                }
                _ => break, // stop at body or other non-label nodes
            }
        }
        if !parts.is_empty() {
            return Some(parts.join("."));
        }
    }

    // Fallback: first identifier child
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        if child.kind() == "identifier" || child.kind() == "type_identifier" {
            return Some(node_text(child, source).to_string());
        }
    }

    None
}

// Prefix nested HCL block names with their parent entity name for flat output.
fn qualify_hcl_name(
    name: &str,
    node_type: &str,
    parent_name: Option<&str>,
    enclosing_entity_node_type: Option<&'static str>,
) -> String {
    if node_type != "block" || enclosing_entity_node_type != Some("block") {
        return name.to_string();
    }

    match parent_name {
        Some(parent_name) => format!("{parent_name}.{name}"),
        None => name.to_string(),
    }
}

// Apply language-specific nested entity suppression rules from config.
fn should_skip_entity(
    config: &LanguageConfig,
    enclosing_entity_node_type: Option<&'static str>,
    node_type: &str,
) -> bool {
    config.suppressed_nested_entities.iter().any(|rule| {
        enclosing_entity_node_type == Some(rule.parent_entity_node_type)
            && node_type == rule.child_entity_node_type
    })
}

/// Extract the name from a C declarator (handles pointer_declarator, function_declarator, etc.)
fn extract_declarator_name(node: Node, source: &[u8]) -> Option<String> {
    match node.kind() {
        "identifier" | "type_identifier" | "field_identifier" => Some(node_text(node, source).to_string()),
        "qualified_identifier" | "scoped_identifier" => {
            // For C++ qualified names like ClassName::method, return the full qualified name
            Some(node_text(node, source).to_string())
        }
        "pointer_declarator"
        | "function_declarator"
        | "array_declarator"
        | "parenthesized_declarator" => {
            if let Some(inner) = node.child_by_field_name("declarator") {
                extract_declarator_name(inner, source)
            } else {
                let mut cursor = node.walk();
                let result = node
                    .named_children(&mut cursor)
                    .find(|c| c.kind() == "identifier" || c.kind() == "type_identifier")
                    .map(|c| node_text(c, source).to_string());
                result
            }
        }
        _ => {
            if let Some(name) = node.child_by_field_name("name") {
                return Some(node_text(name, source).to_string());
            }
            let mut cursor = node.walk();
            let result = node
                .named_children(&mut cursor)
                .find(|c| c.kind() == "identifier" || c.kind() == "type_identifier")
                .map(|c| node_text(c, source).to_string());
            result
        }
    }
}

fn node_text<'a>(node: Node, source: &'a [u8]) -> &'a str {
    node.utf8_text(source).unwrap_or("")
}

fn map_node_type<'a>(tree_sitter_type: &'a str) -> &'a str {
    match tree_sitter_type {
        "function_declaration" | "function_definition" | "function_item" => "function",
        "method_declaration" | "method_definition" | "method" | "singleton_method" => "method",
        "class_declaration" | "class_definition" | "class_specifier" => "class",
        "interface_declaration" => "interface",
        "type_alias_declaration" | "type_declaration" | "type_item" | "type_definition" => "type",
        "enum_declaration" | "enum_item" | "enum_specifier" => "enum",
        "struct_item" | "struct_specifier" | "struct_declaration" => "struct",
        "union_specifier" => "union",
        "impl_item" => "impl",
        "trait_item" => "trait",
        "mod_item" | "module" | "namespace_definition" | "namespace_declaration" => "module",
        "export_statement" => "export",
        "lexical_declaration" | "variable_declaration" | "var_declaration" | "declaration" => "variable",
        "const_declaration" | "const_item" => "constant",
        "static_item" => "static",
        "decorated_definition" => "decorated_definition",
        "constructor_declaration" => "constructor",
        "field_declaration" | "public_field_definition" | "field_definition" => "field",
        "property_declaration" => "property",
        "annotation_type_declaration" => "annotation",
        "template_declaration" => "template",
        other => other,
    }
}

/// Extract entity info from a call node (Elixir macros like def, defmodule, etc.)
fn extract_call_entity(node: Node, config: &LanguageConfig, source: &[u8]) -> Option<(String, &'static str)> {
    let target = node.child_by_field_name("target")?;
    if target.kind() != "identifier" {
        return None;
    }
    let keyword = node_text(target, source);

    if !config.call_entity_identifiers.contains(&keyword) {
        return None;
    }

    let entity_type = match keyword {
        "defmodule" => "module",
        "def" | "defp" | "defdelegate" => "function",
        "defmacro" | "defmacrop" => "macro",
        "defguard" | "defguardp" => "guard",
        "defprotocol" => "protocol",
        "defimpl" => "impl",
        "defstruct" => "struct",
        "defexception" => "exception",
        _ => return None,
    };

    // Get arguments node (child by kind, not field name)
    let mut cursor = node.walk();
    let args = node.named_children(&mut cursor).find(|c| c.kind() == "arguments")?;

    let name = match keyword {
        "defmodule" | "defprotocol" => extract_first_alias_or_identifier(args, source)?,
        "defimpl" => {
            let base = extract_first_alias_or_identifier(args, source)?;
            if let Some(target) = extract_keyword_value(args, "for", source) {
                format!("{} for {}", base, target)
            } else {
                base
            }
        }
        "defstruct" => "__struct__".to_string(),
        "defexception" => "__exception__".to_string(),
        _ => {
            // def, defp, defmacro, defguard, defdelegate
            // First arg is a call (fn with params), identifier (arity-0),
            // or binary_operator (defguard with when clause)
            let mut cursor = args.walk();
            let first_arg = args.named_children(&mut cursor).next()?;
            extract_fn_name_from_arg(first_arg, source)?
        }
    };

    Some((name, entity_type))
}

/// Extract function name from a def/defp/defmacro/defguard argument.
/// Handles: call (fn with params), identifier (arity-0), binary_operator (defguard when clause)
fn extract_fn_name_from_arg(node: Node, source: &[u8]) -> Option<String> {
    match node.kind() {
        "call" => {
            if let Some(fn_target) = node.child_by_field_name("target") {
                Some(node_text(fn_target, source).to_string())
            } else {
                let mut c = node.walk();
                let id = node.named_children(&mut c)
                    .find(|n| n.kind() == "identifier")?;
                Some(node_text(id, source).to_string())
            }
        }
        "identifier" => Some(node_text(node, source).to_string()),
        "binary_operator" => {
            // defguard is_positive(x) when ... -> left side has the actual call/identifier
            let left = node.child_by_field_name("left")?;
            extract_fn_name_from_arg(left, source)
        }
        _ => None,
    }
}

fn extract_first_alias_or_identifier(args: Node, source: &[u8]) -> Option<String> {
    let mut cursor = args.walk();
    for child in args.named_children(&mut cursor) {
        match child.kind() {
            "alias" => return Some(node_text(child, source).to_string()),
            "identifier" => return Some(node_text(child, source).to_string()),
            _ => {}
        }
    }
    None
}

fn extract_keyword_value(args: Node, key: &str, source: &[u8]) -> Option<String> {
    let mut cursor = args.walk();
    for child in args.named_children(&mut cursor) {
        if child.kind() == "keywords" {
            let mut kw_cursor = child.walk();
            for pair in child.named_children(&mut kw_cursor) {
                if pair.kind() == "pair" {
                    if let Some(pair_key) = pair.child_by_field_name("key") {
                        let key_text = node_text(pair_key, source).trim();
                        if key_text == format!("{}:", key) || key_text == key {
                            if let Some(pair_value) = pair.child_by_field_name("value") {
                                return Some(node_text(pair_value, source).to_string());
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

/// For Python decorated_definition, check the inner node to determine the real type.
fn map_decorated_type(node: Node) -> &'static str {
    let mut cursor = node.walk();
    for child in node.named_children(&mut cursor) {
        match child.kind() {
            "class_definition" => return "class",
            "function_definition" => return "function",
            _ => {}
        }
    }
    "function"
}
