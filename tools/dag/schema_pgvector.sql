-- PostgreSQL 17 + pgvector schema for streaming Lean 4 DAG rule deduplication
-- and Auto-Ontology retrieval (aligned with tools/infra/sql/001_decl_projection.sql
-- schema/transaction conventions; generation uuid nullable for standalone use).
--
-- Candidate equivalences recorded here require Lean kernel verification
-- (`DAG.KernelEquivalenceExport` / `Lean.Meta.isDefEq` or proof replay)
-- before downstream refactoring or theorem promotion.

BEGIN;

CREATE EXTENSION IF NOT EXISTS vector;
CREATE SCHEMA IF NOT EXISTS ig_dag_egraph;

CREATE TABLE IF NOT EXISTS ig_dag_egraph.dag_eq_rules (
  decl_key TEXT PRIMARY KEY CHECK (decl_key <> ''),
  generation uuid,
  decl_name TEXT NOT NULL CHECK (decl_name <> ''),
  module_name TEXT NOT NULL,
  kind TEXT NOT NULL CHECK (kind IN ('eq', 'iff', 'def_eq')),
  binder_count INT NOT NULL CHECK (binder_count >= 0),
  hyp_count INT NOT NULL CHECK (hyp_count >= 0),
  lhs_digest TEXT NOT NULL,
  rhs_digest TEXT NOT NULL,
  lhs_sexp TEXT NOT NULL,
  rhs_sexp TEXT NOT NULL,
  open_term BOOLEAN NOT NULL,
  fuel_exhausted BOOLEAN NOT NULL DEFAULT FALSE,
  is_trivial_hash_eq BOOLEAN NOT NULL,
  proof_anchor_status TEXT NOT NULL DEFAULT 'candidate_requires_kernel_check'
    CHECK (proof_anchor_status IN (
      'candidate_requires_kernel_check',
      'kernel_verified',
      'kernel_rejected'
    ))
);

CREATE INDEX IF NOT EXISTS idx_dag_eq_rules_decl_name
  ON ig_dag_egraph.dag_eq_rules (decl_name);
CREATE INDEX IF NOT EXISTS idx_dag_eq_rules_module_name
  ON ig_dag_egraph.dag_eq_rules (module_name);
CREATE INDEX IF NOT EXISTS idx_dag_eq_rules_generation
  ON ig_dag_egraph.dag_eq_rules (generation);
CREATE INDEX IF NOT EXISTS idx_dag_eq_rules_lhs_digest
  ON ig_dag_egraph.dag_eq_rules (lhs_digest);
CREATE INDEX IF NOT EXISTS idx_dag_eq_rules_rhs_digest
  ON ig_dag_egraph.dag_eq_rules (rhs_digest);

CREATE TABLE IF NOT EXISTS ig_dag_egraph.dag_egraph_nodes (
  node_id BIGSERIAL PRIMARY KEY,
  digest TEXT UNIQUE NOT NULL,
  sexp TEXT NOT NULL,
  parent_id BIGINT NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_dag_egraph_nodes_parent_id
  ON ig_dag_egraph.dag_egraph_nodes (parent_id);

CREATE TABLE IF NOT EXISTS ig_dag_egraph.dag_egraph_edges (
  edge_id BIGSERIAL PRIMARY KEY,
  src_id BIGINT NOT NULL REFERENCES ig_dag_egraph.dag_egraph_nodes(node_id) ON DELETE CASCADE,
  dst_id BIGINT NOT NULL REFERENCES ig_dag_egraph.dag_egraph_nodes(node_id) ON DELETE CASCADE,
  decl_name TEXT NOT NULL,
  direction TEXT NOT NULL CHECK (direction IN ('fwd', 'bwd', 'congr'))
);

CREATE INDEX IF NOT EXISTS idx_dag_egraph_edges_src
  ON ig_dag_egraph.dag_egraph_edges (src_id);
CREATE INDEX IF NOT EXISTS idx_dag_egraph_edges_dst
  ON ig_dag_egraph.dag_egraph_edges (dst_id);

CREATE TABLE IF NOT EXISTS ig_dag_egraph.dag_eclasses (
  root_id BIGINT PRIMARY KEY REFERENCES ig_dag_egraph.dag_egraph_nodes(node_id) ON DELETE CASCADE,
  eclass_id TEXT UNIQUE NOT NULL,
  canonical_rep TEXT NOT NULL,
  member_count INT NOT NULL CHECK (member_count >= 1),
  embedding vector(1536)
);

CREATE INDEX IF NOT EXISTS idx_dag_eclasses_eclass_id
  ON ig_dag_egraph.dag_eclasses (eclass_id);
-- Optional HNSW index once pgvector >= 0.5 is enabled and embeddings are populated:
-- CREATE INDEX IF NOT EXISTS idx_dag_eclasses_embedding_hnsw
--   ON ig_dag_eclasses.dag_eclasses USING hnsw (embedding vector_cosine_ops);

CREATE TABLE IF NOT EXISTS ig_dag_egraph.dag_duplicate_candidates (
  id BIGSERIAL PRIMARY KEY,
  decl_name TEXT NOT NULL,
  dup_decl_name TEXT NOT NULL,
  lhs_eclass_id TEXT NOT NULL,
  rhs_eclass_id TEXT NOT NULL,
  rewrite_chain_json JSONB NOT NULL,
  proof_anchor_status TEXT NOT NULL DEFAULT 'candidate_requires_kernel_check'
    CHECK (proof_anchor_status IN (
      'candidate_requires_kernel_check',
      'kernel_verified',
      'kernel_rejected'
    ))
);

CREATE INDEX IF NOT EXISTS idx_dag_dup_candidates_decl
  ON ig_dag_egraph.dag_duplicate_candidates (decl_name);
CREATE INDEX IF NOT EXISTS idx_dag_dup_candidates_pair
  ON ig_dag_egraph.dag_duplicate_candidates (lhs_eclass_id, rhs_eclass_id);

COMMIT;
