/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Lake
open Lake DSL System

package infogeometry where
  srcDir := "lean"
  lintDriver := "strictCheck"

script shadowPlantWorker (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/shadow_plant_worker.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script strictCheck (args) do
  let child ← IO.Process.spawn {
    cmd := "bash",
    args := #["scripts/quality/strict-check.sh"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script smokeSpikes (args) do
  let child ← IO.Process.spawn {
    cmd := "bash",
    args := #[
      "-lc",
      "cd $(pwd) && lake build InfoGeometry.Topology.All InfoGeometry.Projective.All"
    ] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script semanticAudit (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/quality/audit_semantic.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script semanticContentAudit (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/quality/semantic_content_audit.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script ingestSemanticContentAudit (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/ingest_semantic_content_audit.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script semanticSnapshot (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/frontier/semantic_snapshot.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script proofSession (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/frontier/proof_session.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script proofPrint (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/frontier/proof_print.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script graphToBlueprint (args) do
  -- archived compatibility wrapper for the old graph-only blueprint bootstrap path
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["archive/legacy/scripts/graph_to_blueprint_inplace.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script refreshBlueprintTags (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/refresh_blueprint_tags.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script bilingualSpineReport (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/reports/generate_bilingual_spine_report.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script dagStatus (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/dag_status.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script dagRefresh (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/dag_refresh.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script dagReports (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/dag_reports.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script dagDoctor (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/dag_doctor.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script dagAll (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/dag_all.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leanGraphSlice (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/hydrated_dag_to_lean_graph.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leandojoV2Bridge (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/leandojo_v2_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script pdaFormL4Bridge (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/pda_forml4_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script ulamTraceBridge (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/ulam_trace_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script tacticPathRankingDataset (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/build_tactic_path_ranking_dataset.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script analyzeTacticPathRanking (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/analyze_tactic_path_ranking.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script lightconeSpectralFilter (args) do
  let child ← IO.Process.spawn {
    cmd := ".venv-py312/bin/python",
    args := #["tools/infra/lightcone_spectral_filter.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script enrichTacticPathLightconeSpectrum (args) do
  let child ← IO.Process.spawn {
    cmd := ".venv-py312/bin/python",
    args := #["tools/infra/enrich_tactic_path_with_lightcone_spectrum.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script enrichTacticPathOperatorSpectrum (args) do
  let child ← IO.Process.spawn {
    cmd := ".venv-py312/bin/python",
    args := #["tools/infra/enrich_tactic_path_operator_spectrum.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leanAutoTraceBridge (args) do
  let child ← IO.Process.spawn {
    cmd := ".venv-py312/bin/python",
    args := #["tools/infra/lean_auto_trace_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script improverTraceBridge (args) do
  let child ← IO.Process.spawn {
    cmd := ".venv-py312/bin/python",
    args := #["tools/infra/improver_trace_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script causalChiralPromptBuilder (args) do
  let child ← IO.Process.spawn {
    cmd := ".venv-py312/bin/python",
    args := #["tools/infra/causal_chiral_prompt_builder.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script jixiaTrainingData (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/jixia_batch_training.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script paperproofTraceBridge (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/paperproof_trace_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script paperproofRpcExport (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/paperproof_rpc_export_schema.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script paperproofJixiaCompare (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/paperproof_jixia_compare.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script blueprintAlexandriaBridge (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/blueprint_alexandria_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script blueprintArangoMatch (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/blueprint_arango_match.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script paperproofTrainingEffects (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/paperproof_training_effects.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script paperproofProofForest (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/paperproof_proof_forest.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script paperproofTableauDetector (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/paperproof_tableau_detector.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script paperproofBidirectionalCone (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/paperproof_bidirectional_cone.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leanParanoiaAudit (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/leanparanoia_audit_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script safeVerifyAudit (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/safeverify_audit_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script hiveSpecSubmission (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/hive_spec_submission_policy.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leanAutograderReport (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/lean_autograder_report_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script hiveMultiCheckerMerge (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/hive_multichecker_merge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script buildPredigestionPackets (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/build_predigestion_packets.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script hivePredigestionIngest (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/hive_predigestion_ingest.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script txt2kgHiveIngest (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/alexandria/txt2kg_hive_ingest.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script extractCompressedCone (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/extract_compressed_cone.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script epistemicReactorEnsemble (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/epistemic_reactor_ensemble.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script predigestionHiveDemo (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/run_predigestion_to_hive_demo.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script checkResidentModel (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/check_resident_model_endpoint.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script checkVllmMistralCompat (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/check_vllm_mistral_compat.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script changedVerify (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/changed_verify.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailConformance (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/conformance.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailExport (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/export.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailArangoIngest (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/arango_ingest.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailArangoPhysicsEval (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/arango_physics_evaluator.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailAstExtract (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/ast_extract.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailAQLSchema (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/aql_schema.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailArangoDump (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/arango_dump.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailOracleSearch (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/oracle_search.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailExternalIndex (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/external_index.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailAQLQuery (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/aql_query.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailAstAQLOptimize (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/ast_aql_optimize.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailSmoke (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/smoke_test.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailSyntaxDump (args) do
  let child ← IO.Process.spawn {
    cmd := "lake",
    args := #["env", "lean", "--run", "tools/leantrail/DumpLeanGraph.lean"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailCheckDumpShape (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/check_dump_shape.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailSyntaxIngest (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/ingest_syntax_to_arango.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailAQLSmoke (args) do
  let child ← IO.Process.spawn {
    cmd := "bash",
    args := #["tools/leantrail/aql_smoke_test.sh"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailFailureHarvest (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/failure_harvester.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailPathLock (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/path_lock_registry.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailHolePackets (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/hole_packets.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailVacuityIngest (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/vacuity_ingest.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailVacuityAudit (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/vacuity_audit.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailSurgeryPlan (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/surgery_plan.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailSurgeryApply (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/surgery_apply.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailCriticPackets (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/critic_packets.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailCriticPrompts (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/critic_prompt_builder.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script leantrailCriticIngest (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/leantrail/critic_ingest.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

script chatgptCollaborator (args) do
  let child ← IO.Process.spawn {
    cmd := "python3",
    args := #["tools/infra/chatgpt_collaborator_bridge.py"] ++ args.toArray,
    stdin := .inherit,
    stdout := .inherit,
    stderr := .inherit
  }
  child.wait

input_file dagToolchainConfigFile where
  path := "dag-toolchain.json"
  text := true

input_file dagRefreshWrapperFile where
  path := "tools/infra/dag_refresh.py"
  text := true

input_file dagManifestWrapperFile where
  path := "tools/infra/dag_manifest.py"
  text := true

input_file dagConfigFile where
  path := "tools/infra/dag_config.py"
  text := true

input_file dagArtifactsFile where
  path := "tools/infra/artifacts.py"
  text := true

input_file dagBuildFile where
  path := "tools/infra/build.py"
  text := true

input_file dagRefreshCoreFile where
  path := "tools/infra/refresh_decl_graph.py"
  text := true

input_file dagPathingFile where
  path := "tools/pathing.py"
  text := true

require InfoGeometryCore from "lib" / "InfoGeometryCore"
-- Pin Mathlib to the Lean-matched upstream release; lake-manifest.json records
-- the immutable commit selected for this release.
require Paperproof from git "https://github.com/nickgou-nuke/paperproof.git"
  @ "137ed5e98004ede78876aebc6c998abe25a2779f" / "lean"
require paranoia from git "https://github.com/nickgou-nuke/LeanParanoia.git"
  @ "ab7844d13e10b5d45ad1c27fc2c5db5253865355"
require LeanArchitect from git "https://github.com/hanwenzhu/LeanArchitect.git"
  @ "4b28c63de73395e13f36f4e4af598964c1d6eeae"
require «doc-gen4» from git
  "https://github.com/leanprover/doc-gen4.git"
  @ "v4.36.0"

require Atlas from
  "external_refs/atlas-lean"
require HomotopyHypothesis from
  "external_refs/homotopy-hypothesis-lean4"
require LeanCopilot from git "https://github.com/lean-dojo/LeanCopilot.git"
  @ "ee9eb62cf3357d0991ce942f718ce0dafc75dc73"

@[default_target]
lean_lib DAG where
  globs := #[.andSubmodules `DAG]

@[default_target]
lean_lib Agent where
  globs := #[.andSubmodules `Agent]

@[default_target]
lean_lib Docs where
  globs := #[.andSubmodules `Docs]

@[default_target]
lean_lib Socratic where
  globs := #[.andSubmodules `Socratic]

@[default_target]
lean_lib Omega where
  globs := #[.andSubmodules `Omega]

@[default_target]
lean_lib proofs where
  srcDir := ".."
  globs := #[.submodules `proofs]

@[default_target]
lean_lib InfoGeometry where
  -- Build the root project entrypoint. Repository policy is that every
  -- repo-owned Lean module under `lean/InfoGeometry` must be buildable and
  -- provided through the root/`InfoGeometry.All` surface. Generated, proposal,
  -- and experimental modules are not exempt; if they fail this contract, repair
  -- them and wire them into the provided library surface.
  globs := #[.andSubmodules `InfoGeometry]

-- The Grothendieck–Riemann–Roch port is maintained as a separate library
-- because its Stacks dependency has a substantially larger build surface.
lean_lib GRR where
  globs := #[.andSubmodules `GRR]

-- OAI is compiled from the inspected external checkout against the root
-- Mathlib pin, without resolving its unrelated workspace-wide dependencies.
lean_lib OAI where
  srcDir := "../external_refs/openai-math/lean"
  roots := #[
    `OAI.GroupTheory.BooneHigman.Main,
    `OAI.GroupTheory.BooneHigman.TwistedSimplicity,
    `OAI.GroupTheory.FiniteType.TwistedBrinSeparated,
    `OAI.GroupTheory.SimpleAmenable.PolygonGeometry.ShiftedSlots,
    `OAI.GroupTheory.SimpleAmenable.Main
  ]
  globs := #[
    .submodules `OAI.Analysis.Cuntz,
    .submodules `OAI.Analysis.Quasitrace,
    .submodules `OAI.Algebra.OrderedStates,
    .submodules `OAI.GroupTheory.FiniteType,
    .submodules `OAI.GroupTheory.FiniteLattice,
    .submodules `OAI.GroupTheory.BooneHigman,
    .submodules `OAI.GroupTheory.SimpleOvergroups,
    .submodules `OAI.Computability,
    .submodules `OAI.Combinatorics.PerfectMatching,
    .submodules `OAI.GroupTheory.SimpleAmenable,
    `OAI.GroupTheory.SimpleAmenable.Arithmetic.PolygonArithmetic,
    `OAI.GroupTheory.SimpleAmenable.Configurations.TrackPoint,
    `OAI.GroupTheory.SimpleAmenable.PolygonGeometry.PolygonAction,
    `OAI.GroupTheory.SimpleAmenable.PolygonGeometry.TupleChartDomain,
    `OAI.GroupTheory.SimpleAmenable.PolygonGeometry.Supported,
    `OAI.GroupTheory.SimpleAmenable.PolygonGeometry.ShiftedSlots,
    .submodules `OAI.LinearAlgebra.SpectralBooks
  ]

-- The external Coxeter reference is compiled against the same root Mathlib
-- pin. Keep its sources in external_refs while exposing its public umbrella
-- module to repo-owned Lean files.
lean_lib Coxeter where
  srcDir := "../external_refs/lean-coxeter"
  roots := #[
    `Coxeter.Basic,
    `Coxeter.PermutationRepresentation,
    `Coxeter.StrongExchange,
    `Coxeter.Bruhat,
    `Coxeter.Data.List.Lemmas,
    `Coxeter.LinearAlgebra.BilinearForm,
    `Coxeter.LinearAlgebra.TwoDim,
    `Coxeter.Order.Directed
  ]

@[default_target, test_driver]
lean_lib InfoGeometryTestSuite where
  srcDir := "../tests"
  roots := #[]
  globs := #[
    .one `BalabanOperatorTests,
    .one `MatrixPeirceZornAxiomAudit,
    .one `OperatorGaugeConnectionsAxiomAudit,
    .one `OperatorContentNetworkAxiomAudit,
    .one `PeirceStarColimitAudit,
    .one `SeligmanCubicOperatorTests,
    .one `SeligmanCubicOperatorAxiomAudit,
    .one `YangMillsMatrixGeometryTests,
    .one `YangMillsNativeGaugeAxiomAudit,
    .one `BekensteinHawkingDyadicEntropyTests,
    .one `ComplexAnalyticBridgeTests,
    .one `DvorakSystemTest,
    .one `ExprFingerprintHashTests,
    .one `InfoGeometryTests,
    .one `OperatorZornTwinCyclotomicAxiomAudit,
    .one `PO55ConformalClosureTests,
    .one `PR78Audit,
    .one `PrimitiveCuntzIsometryTests,
    .one `PrimitiveExactnessTests,
    .one `ProjectiveGraphZornBilayerAxiomAudit,
    .one `QutritMobiusFiniteFlowTests,
    .one `QutritProjectiveColorBridgeTests,
    .one `QutritProjectiveGeometryOwnerBridgeTests,
    .one `benchmarks.TrialityNonVacuity,
    .one `lean.InfoGeometry.Lie.DoubledMinkowskiCircularChiralYangMillsBridgeTest,
    .one `lean.InfoGeometry.Lie.DoubledMinkowskiExtensionsE2ETest,
    .one `lean.InfoGeometry.Meta.AuditRemediationTest,
    .one `lean.InfoGeometry.Lint.PauliTest,
    .one `TermDigestTests,
    .one `NuclearOperatorSynthesis,
    .one `OperatorAlgebraGraceWaveTests,
    .one `PeirceDefectParityAxioms,
    .one `PeirceGradingTransportAxioms,
    .one `RawInfoTreeProjectionTests,
    .one `WheelerEpilogueAudit,
    .one `sandbox_hestenes,
    .one `JordanE6CompleteTests,
    .one `JordanE6CompleteAxiomAudit,
    .one `JordanE6StructureGroupTests,
    .one `JordanE6StructureGroupAxiomAudit,
    .one `E6ClosureTests,
    .one `E7TKKFreudenthalTests,
    .one `E8MagicSquareTests,
    .one `E6E7E8CrossFeatureTests,
    .one `E6E7E8Tier5AdversarialTests,
    .one `E6E7E8AxiomAudit,
    .one `E7E8Tier2Tests,
    .one `DoubledMinkowskiKreinSpinInstabilityAxiomAudit,
    .one `ErlangenTwoZeroOperatorRingAxiomAudit,
    .one `TomitaFrontiersRoadmapAxiomAudit,
    .one `TomitaFrontiersRoadmapTests,
    .one `lean.InfoGeometry.Lie.SplitOctonionChiralCl33DaviauE2ETest,
    .one `lean.InfoGeometry.Lie.SplitOctonionE2ETier1FeatureTest,
    .one `lean.InfoGeometry.Lie.SplitOctonionE2ETier2BoundaryTest,
    .one `lean.InfoGeometry.Lie.SplitOctonionE2ETier3CrossTest,
    .one `lean.InfoGeometry.Lie.SplitOctonionE2ETier4AppsAxiomTest,
    .one `lean.InfoGeometry.Synthesis.MannheimPart2E2ETest,
    .one `polarized_z2_e2e.AxiomAuditHelper,
    .one `polarized_z2_e2e.Tier1_R1,
    .one `polarized_z2_e2e.Tier1_R2,
    .one `polarized_z2_e2e.Tier1_R3,
    .one `polarized_z2_e2e.Tier1_R4,
    .one `polarized_z2_e2e.Tier2_R1,
    .one `polarized_z2_e2e.Tier2_R2,
    .one `polarized_z2_e2e.Tier2_R3,
    .one `polarized_z2_e2e.Tier2_R4,
    .one `polarized_z2_e2e.Tier3_CrossFeature,
    .one `polarized_z2_e2e.Tier4_Applications,
    .one `E7E8Tier2AxiomAudit,
    .one `Erlangen2FunctorOntologyAxiomAudit,
    .one `WikiArithmeticBridgesAudit,
    .one `OperatorAlgebraGroupoidsE2ETests,
    .one `O55Cl55KreinCayleyAcceptanceTests,
    .one `FourCarrierLayerAlignmentAcceptanceTests,
    .one `MathArchetypesAcceptanceTests,
    .one `TwoLevelNuclearSpacetimeAcceptanceTests,
    .one `GaloisDrazinPicardVessiotAcceptanceTests,
    .one `SplitG22DerivationsAxiomAudit,
    .one `BismutFreedBandGluingAudit,
    .one `DrazinTwistorBakamjianAcceptanceTests,
    .one `EightArchetypesAxiomAudit,
    .one `EllipsoidKleinDrazinAcceptanceTests,
    .one `ErlangenOperatorModularAcceptanceTests,
    .one `ErlangenOperatorModularChallengerTests,
    .one `FeshbachTripotentUnifiedTheoryAudit,
    .one `FreedFiniteGaugeAudit,
    .one `FreedProjectiveGrassmannianDetBridgesTests,
    .one `G22WignerOrbitsAxiomAudit,
    .one `GaloisDrazinPicardVessiotChallengerTests,
    .one `GaloisDrazinPicardVessiotTests,
    .one `GoldstoneThoulessValatinDrazinAcceptanceTests,
    .one `GoldstoneThoulessValatinDrazinChallengerTests,
    .one `LittleGroupStabilizerSelectionAxiomAudit,
    .one `MajoranaEquatorZitterbewegungDrazinBridgeAcceptanceTests,
    .one `NoncommClosureAcceptanceTest,
    .one `OperatorSchwarzianVirasoroAcceptanceTest,
    .one `ParaKahlerFirstQuantPureMathAcceptanceTests,
    .one `QuantumInfoFrechetAcceptanceTest,
    .one `StabilizerSelectionSynthesisTests,
    .one `TopologicalSymmetryAudit,
    .one `TripotentDrazinBoundaryAcceptanceTests,
    .one `WignerSouriauErlangenAxiomAudit,
    .one `PolarizedChiralCurvatureWeilAcceptanceTests,
    .one `SouriauWeylEntropodynamicsTests,
    .one `ArithmeticExplicitFormulaMellinTests,
    .one `CrossLanePolarizedWeilFaithfulnessTests,
    .one `UnifiedPQSKAndSouriauWeylTests,
    .one `CyclicSpectralSchemeAcceptanceTests,
    .one `CyclicSpectralSchemeSynthesisAcceptanceTests,
    .one `BismutQuillenExprelFamilyIndexTests,
    .one `PolarizedChiralCurvatureWeilChallengerTests,
    .one `SevenModuleTheoryAcceptanceTests,
    .one `OneillPeirceGaussCodazziRicciTests,
    .one `SouriauWeylContactMetriplecticTests,
    .one `MellinArtinianSchemeFullJetTests,
    .one `OneillPeirceAudit,
    .one `OneillPeirceOptionalAudit,
    .one `SouriauWeylEntropodynamicsAudit,
    .one `SouriauWeylEntropodynamicsOptionalAudit,
    .one `JaynesBraidBerezinianQuillenAudit,
    .one `DeterminantBerezinianLineBundleAudit,
    .one `ArithmeticSpectralMonodromyExplicitFormulaAudit
  ]

lean_lib MathArchetypes where
  srcDir := ".."
  roots := #[`MathArchetypes]

lean_lib AuditNativeScoped where
  srcDir := "../tests"
  roots := #[`AuditNativeScoped]

@[default_target]
lean_lib VirasoroProject where
  globs := #[.andSubmodules `VirasoroProject]

@[default_target]
lean_lib StandaloneMathematics where
  roots := #[
    `AuditStrict,
    `B3PresentedGroup,
    `CheckBasis,
    `CheckTemp,
    `GrandPartitionAll,
    `GrandPartitionEuler,
    `GrandPartitionOnline,
    `GrandPartitionPolynomial,
    `GrandPartitionProbability,
    `GrandPartitionRational,
    `GrandPartitionRobustPoisson,
    `GrandPartitionTransform,
    `GrandUnifiedNoncommutativeOperatorSynthesis,
    `KaplanskyCliffordBridge,
    `lean.InfoGeometry.Spectral.Spectrum.Basic,
    `NonIsoConf3OrlikSolomon,
    `sandbox.PeirceProjectors,
    `sandbox.PinGroupStructures,
    `sandbox.SplitArchetypeDictionary,
    `sandbox.TrifactorHomomorphism,
    `sandbox.TrifactorHomomorphismClean,
    `sandbox.TrifactorHomomorphismComplex,
    `sandbox.TrifactorHomomorphismSuper,
    `SplitOctonionBraidSU3,
    `Test,
    `TestFin,
    `YangBaxterQSwap,
    `YangBaxterZornBridge,
    `ZornScalingFlow,
    `ast_export_test,
    `sandbox.GoldenMeanShift,
    `temp_test,
    `test_fixes2,
    `test_reflection,
    `test_rpow,
    `test_selfconcordance
  ]

lean_lib AuditNative where
  roots := #[`AuditNative]

lean_lib AuditNativeRun where
  roots := #[`AuditNativeRun]

/--
Pinned local clone of the formal Lean proof of Erdos Problem #1196.

The source lives under `external/Erdos1196` at commit
`02fba13be7487cc51315f68d8fa7ef277633d3c8`, with theorem
`PrimitiveSetsAboveX.mainTheorem`.

The compatibility root is tracked under `lean/` and delegates only to the
repository-owned proof-pin metadata, so it uses the root toolchain.
-/
@[default_target]
lean_lib PrimitiveSetsAboveX where
  globs := #[.andSubmodules `PrimitiveSetsAboveX]

@[default_target]
lean_lib InfoGeometryMeta where
  globs := #[.andSubmodules `InfoGeometry.Meta]

@[default_target]
lean_lib InfoGeometryCanonical where
  roots := #[`InfoGeometry.Canonical.All]

@[default_target]
lean_lib InfoGeometryLLM where
  globs := #[.andSubmodules `InfoGeometry.LLM]

@[default_target]
lean_lib SelfReference where
  globs := #[.andSubmodules `SelfReference]

@[default_target]
lean_lib scripts where
  globs := #[.submodules `scripts]

lean_exe semanticBlockExport where
  root := `scripts.DAG.Exploration.SemanticBlockExport
  supportInterpreter := true

lean_exe semanticBlockServer where
  root := `scripts.DAG.Exploration.SemanticBlockServer
  supportInterpreter := true

lean_exe compilerBridgeServer where
  root := `scripts.DAG.Exploration.CompilerBridgeServer
  supportInterpreter := true

lean_exe semanticSnapshotServer where
  root := `scripts.DAG.Exploration.SemanticSnapshotServer
  supportInterpreter := true

lean_exe dagIndexer where
  root := `DAG.Indexer
  supportInterpreter := true

lean_exe groundTruthHarvester where
  root := `DAG.GroundTruthHarvester
  supportInterpreter := true

lean_exe infotreeExtract where
  root := `DAG.InfoTreeExtract
  supportInterpreter := true

lean_exe disconnectedAudit where
  root := `DAG.DisconnectedAudit
  supportInterpreter := true

lean_exe exactProoflessnessAudit where
  root := `DAG.ExactProoflessnessAudit
  supportInterpreter := true

/--
Experimental authoritative DAG facet.
 It intentionally reuses the managed
Python refresh path and skips its internal prebuild because Lake already tracks
the built `dagIndexer` executable and the umbrella import-root olean below.
-/
package_facet dagMeta (pkg : Package) : FilePath := do
  let configAndWrapperInputs := Job.collectArray <| #[
    ← dagToolchainConfigFile.fetch,
    ← dagRefreshWrapperFile.fetch,
    ← dagConfigFile.fetch,
    ← dagArtifactsFile.fetch,
    ← dagBuildFile.fetch,
    ← dagRefreshCoreFile.fetch,
    ← dagPathingFile.fetch
  ]
  let dagIndexerExe ← dagIndexer.fetch
  let some importRootMod := pkg.findModule? "InfoGeometry.All".toName
    | error "dagMeta facet expects InfoGeometry.All to be a buildable local module"
  let importRootOlean ← fetch <| importRootMod.facet `olean
  let metaPath := pkg.dir / "artifacts" / "dag" / "index" / "meta.json"
  configAndWrapperInputs.bindM (sync := true) fun _ =>
  dagIndexerExe.bindM (sync := true) fun _ =>
  importRootOlean.mapM (sync := true) fun _ => do
    buildFileUnlessUpToDate' metaPath (text := true) do
      proc {
        cmd := "python3"
        args := #[
          "tools/infra/dag_refresh.py",
          "--config", "dag-toolchain.json",
          "--skip-prebuild"
        ]
        cwd := some pkg.dir
      } (quiet := true)
    return metaPath

/--
Experimental manifest-style DAG facet. It tracks one small stamp file that
summarizes the current authoritative refresh state instead of pretending Lake
identically owns each large DAG artifact.
-/
package_facet dagArtifactsManifest (pkg : Package) : FilePath := do
  let configAndWrapperInputs := Job.collectArray <| #[
    ← dagToolchainConfigFile.fetch,
    ← dagManifestWrapperFile.fetch,
    ← dagRefreshWrapperFile.fetch,
    ← dagConfigFile.fetch,
    ← dagArtifactsFile.fetch,
    ← dagBuildFile.fetch,
    ← dagRefreshCoreFile.fetch,
    ← dagPathingFile.fetch
  ]
  let dagIndexerExe ← dagIndexer.fetch
  let some importRootMod := pkg.findModule? "InfoGeometry.All".toName
    | error "dagArtifactsManifest facet expects InfoGeometry.All to be a buildable local module"
  let importRootOlean ← fetch <| importRootMod.facet `olean
  let manifestPath := pkg.dir / "artifacts" / "dag" / "index" / "manifest.json"
  configAndWrapperInputs.bindM (sync := true) fun _ =>
  dagIndexerExe.bindM (sync := true) fun _ =>
  importRootOlean.mapM (sync := true) fun _ => do
    buildFileUnlessUpToDate' manifestPath (text := true) do
      proc {
        cmd := "python3"
        args := #[
          "tools/infra/dag_manifest.py",
          "--config", "dag-toolchain.json",
          "--skip-prebuild"
        ]
        cwd := some pkg.dir
      } (quiet := true)
    return manifestPath

@[default_target]
lean_lib Experimental where
  globs := #[.andSubmodules `Experimental]


require Stacks from "external_refs/Stacks"
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"
