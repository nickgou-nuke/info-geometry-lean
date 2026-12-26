/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
import InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge
import InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
import InfoGeometry.PureMath.SingularSymplecticDrazin
import InfoGeometry.PureMath.ParabolicBoundaryDrazinLog
import InfoGeometry.PureMath.OzakiIIModularGEMM
import InfoGeometry.PureMath.ExactModularNoncommIdentities
import InfoGeometry.PureMath.OzakiNarainLeechCRT
import InfoGeometry.Singular.OzakiCrtDotProductExact
import InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
import InfoGeometry.Convex.NemirovskiConicDualityDikin
import InfoGeometry.Thermodynamics.LandauerArrheniusMarkov
import InfoGeometry.Canonical.YangMillsSchurBootstrapDrazin
import InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot
import InfoGeometry.PureMath.CantorBitwordLattice
import InfoGeometry.PureMath.NarainBitwordLattice
import InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
import InfoGeometry.PureMath.GolayLeechNarain
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Evaluation Suite Kernel Audit

Authoritative kernel-level axiom and safety audit across all 19 prebuilt core
modules spanning Targets 1, 2, 3, and 5 of the unified evaluation suite:
- Zero `sorryAx`
- Zero custom axioms (strictly subset of `[propext, Classical.choice, Quot.sound]`)
- Zero `unsafe` or `partial` declarations
- Nonzero declaration count per audited module
-/

set_option autoImplicit false

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin,
    `InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge,
    `InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge,
    `InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge,
    `InfoGeometry.PureMath.SingularSymplecticDrazin,
    `InfoGeometry.PureMath.ParabolicBoundaryDrazinLog,
    `InfoGeometry.PureMath.OzakiIIModularGEMM,
    `InfoGeometry.PureMath.ExactModularNoncommIdentities,
    `InfoGeometry.PureMath.OzakiNarainLeechCRT,
    `InfoGeometry.Singular.OzakiCrtDotProductExact,
    `InfoGeometry.Erlangen.ThompsonSymmetricConeMetric,
    `InfoGeometry.Convex.NemirovskiConicDualityDikin,
    `InfoGeometry.Thermodynamics.LandauerArrheniusMarkov,
    `InfoGeometry.Canonical.YangMillsSchurBootstrapDrazin,
    `InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot,
    `InfoGeometry.PureMath.CantorBitwordLattice,
    `InfoGeometry.PureMath.NarainBitwordLattice,
    `InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT,
    `InfoGeometry.PureMath.GolayLeechNarain
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Selected module not imported: {target}"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalDecls : Nat := 0
  let mut customAxiomCount : Nat := 0
  let mut sorryCount : Nat := 0
  let mut unsafeCount : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut ownerAxioms : NameMap (Array Name) := {}
  let mut allAxioms : Array Name := #[]
  let mut errors : Array String := #[]

  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCompilerCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCompilerCtorIdxImpl then continue
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
      unsafeCount := unsafeCount + 1
      errors := errors.push s!"Unsafe or partial declaration in audited module: {name}"
    let axioms ← Lean.collectAxioms name
    let mut modAxioms := (ownerAxioms.find? owner).getD #[]
    for ax in axioms do
      if ax == Name.mkSimple ("sorry" ++ "Ax") then
        sorryCount := sorryCount + 1
        errors := errors.push s!"disallowed axiom in {name}"
      else unless allowed.contains ax do
        customAxiomCount := customAxiomCount + 1
        errors := errors.push s!"Disallowed custom axiom {ax} in {name}"
      if !modAxioms.contains ax then
        modAxioms := modAxioms.push ax
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    ownerAxioms := ownerAxioms.insert owner modAxioms
    totalDecls := totalDecls + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)

  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    if moduleCount == 0 then
      errors := errors.push s!"No declarations audited in module: {target}"
    let modAxs := ((ownerAxioms.find? target).getD #[]).qsort Name.lt
    let axiomsCsv := String.intercalate "," (modAxs.toList.map (·.toString))
    IO.println s!"AUDIT_MODULE|{target}|{moduleCount}|{axiomsCsv}"

  let allAxiomsSorted := allAxioms.qsort Name.lt
  let allAxiomsCsv := String.intercalate "," (allAxiomsSorted.toList.map (·.toString))
  IO.println s!"AUDIT_AXIOMS|{allAxiomsCsv}"
  IO.println s!"AUDIT_SUMMARY|{totalDecls}|{customAxiomCount}|{sorryCount}|{unsafeCount}"

  if totalDecls == 0 then
    errors := errors.push "No declarations audited across target modules"
  unless errors.isEmpty do
    throwError (String.intercalate "\n" errors.toList)
