use crate::model::entity::SemanticEntity;

/// Plugin trait for language-specific semantic parsing.
pub trait SemanticParserPlugin: Send + Sync {
    fn id(&self) -> &str;
    fn extensions(&self) -> &[&str];
    fn extract_entities(&self, content: &str, file_path: &str) -> Vec<SemanticEntity>;
    fn compute_similarity(&self, a: &SemanticEntity, b: &SemanticEntity) -> f64 {
        crate::model::identity::default_similarity(a, b)
    }
    /// Check whether a named entity may exist in the source.
    ///
    /// Returns `false` only when the name is definitely absent; returns
    /// `true` when found or when presence cannot be determined.
    ///
    /// Tree-sitter plugins override with a direct AST walk that catches
    /// definitions `extract_entities` might miss (e.g. the second binding
    /// in `const a = 1, b = 2`).
    fn named_entity_may_exist(&self, name: &str, source: &str, file_path: &str) -> bool {
        let entities = self.extract_entities(source, file_path);
        if entities.is_empty() {
            // Can't distinguish "no entities found" from "extraction failed".
            return true;
        }
        entities.iter().any(|e| e.name == name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::entity::build_entity_id;
    use crate::utils::hash::content_hash;

    struct StubPlugin;

    impl SemanticParserPlugin for StubPlugin {
        fn id(&self) -> &str { "stub" }
        fn extensions(&self) -> &[&str] { &[".stub"] }
        fn extract_entities(&self, _content: &str, file_path: &str) -> Vec<SemanticEntity> {
            vec![
                SemanticEntity {
                    id: build_entity_id(file_path, "function", "alpha", None),
                    file_path: file_path.to_string(),
                    entity_type: "function".to_string(),
                    name: "alpha".to_string(),
                    parent_id: None,
                    content_hash: content_hash("alpha"),
                    structural_hash: None,
                    content: "alpha".to_string(),
                    start_line: 1,
                    end_line: 1,
                    metadata: None,
                },
            ]
        }
    }

    #[test]
    fn test_default_named_entity_may_exist_fallback() {
        let plugin = StubPlugin;
        assert!(plugin.named_entity_may_exist("alpha", "", "test.stub"));
        assert!(!plugin.named_entity_may_exist("beta", "", "test.stub"));
    }
}
