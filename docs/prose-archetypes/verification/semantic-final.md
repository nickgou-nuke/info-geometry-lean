# Semantic content audit

This report is generated from the current checkout. It does not use folder names as truth labels.

## Definitions
- `canonical_definition`: Canonical is a semantic status, not a folder name. A surface is a canonical candidate only when its exported mathematical claims are Lean-kernel checked, trust-clean, non-vacuous, rooted in mathlib or local owner theorems or checked constructive certificates, and free of dependency on unpromoted quarantine/prognosis material as theorem authority.
- `quarantine_definition`: Quarantine is a controlled non-promotable holding status, not a claim that a file is worthless or permanently noncanonical. It is appropriate for proof holes, unapproved axioms, True-only/trivial theorem surfaces, stored-witness or graph-only bridges, diagnostic-only overlays, or external claims that still lack Lean owner proofs.
- `to_be_quarantined_definition`: A surface is to be quarantined only when current source evidence shows a proof hole, unapproved axiom, vacuous/surrogate theorem claim, graph-only or diagnostic-only support used as proof, or dependency on unpromoted material, and the surface cannot be immediately rewritten or split into a proved owner statement plus an explicitly non-authority hypothesis/prognosis lane.
- `prognosis_definition`: Prognosis/prima-materia is research guidance or literature material that may become mathematics later. It is allowed to guide search, but it is not proof authority until rewritten as a Lean theorem, checked certificate, or explicit hypothesis-bearing context.
- `graph_boundary`: DAG, InfoTree, Arango, retrieval, Hodge, Drazin, and spectral evidence are navigation/provenance diagnostics only. They never promote a claim without raw Lean descent and a proof/certificate owner.

## Coverage
{"authority": "lexical findings and approximate attribution; no semantic or kernel verification", "coverage_complete": true, "files_read": 5, "files_selected": 5, "read_failures": [], "selected_paths": ["lean/InfoGeometry/Algebra/CliffordBivectorAction.lean", "lean/InfoGeometry/Algebra/MajoranaSignatureObstruction.lean", "lean/InfoGeometry/Epistemology/MajoranaProseArchetypes.lean", "lean/InfoGeometry/Geometry/BlochBallMetricComparison.lean", "lean/InfoGeometry/Modular/KMSOrientationCounterexample.lean"], "successfully_read_paths": ["lean/InfoGeometry/Algebra/CliffordBivectorAction.lean", "lean/InfoGeometry/Algebra/MajoranaSignatureObstruction.lean", "lean/InfoGeometry/Epistemology/MajoranaProseArchetypes.lean", "lean/InfoGeometry/Geometry/BlochBallMetricComparison.lean", "lean/InfoGeometry/Modular/KMSOrientationCounterexample.lean"]}

## Summary
- `selected_file_count`: 5
- `modules_reported`: 0
- `modules_with_current_findings`: 0
- `manifest_only_module_count`: 0
- `finding_count`: 0
- `blocking_finding_count`: 0
- `review_finding_count`: 0
- `category_counts`: `{}`
- `semantic_status_counts`: `{}`

## Module findings
