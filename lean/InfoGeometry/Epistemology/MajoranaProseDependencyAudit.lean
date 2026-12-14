/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Epistemology.MajoranaProseArchetypes
import Lean.Util.CollectAxioms

/-! Export direct declaration dependencies from the compiled environment.
The distinction between dependencies in a declaration type and in its value is
retained. A node or edge here is compiler evidence, not a physical causal claim.
The separate complete owner audit checks private and generated declarations too.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Algebra.CliffordBivectorAction,
    `InfoGeometry.Algebra.MajoranaSignatureObstruction,
    `InfoGeometry.Geometry.BlochBallMetricComparison,
    `InfoGeometry.Modular.KMSOrientationCounterexample,
    `InfoGeometry.Epistemology.MajoranaProseArchetypes]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner || name.isInternal then continue
    logInfo m!"PROSE_NODE|{owner}|{name}"
    for dependency in info.type.getUsedConstants do
      logInfo m!"PROSE_EDGE|type|{name}|{dependency}"
    if let some value := info.value? (allowOpaque := true) then
      for dependency in value.getUsedConstants do
        logInfo m!"PROSE_EDGE|value|{name}|{dependency}"
    let axioms ← Lean.collectAxioms name
    logInfo m!"PROSE_AXIOMS|{name}|{axioms}"

#audit_archetype InfoGeometry.Epistemology.MajoranaProseArchetypes.quadraticPresentationToVectorAction
#audit_archetype InfoGeometry.Epistemology.MajoranaProseArchetypes.bivectorSpanToLieClosure
#audit_archetype InfoGeometry.Epistemology.MajoranaProseArchetypes.quantumHyperbolicMetricComparison
#audit_archetype InfoGeometry.Epistemology.MajoranaProseArchetypes.signatureAdjointBoundary
#audit_archetype InfoGeometry.Epistemology.MajoranaProseArchetypes.densityToCyclicBoundary
