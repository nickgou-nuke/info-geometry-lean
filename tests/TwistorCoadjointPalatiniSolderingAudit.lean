/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.TwistorCoadjointPalatiniSoldering
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Twistor Coadjoint Palatini Soldering Kernel & Axiom Audit

Verifies:
1. Every constant owned by `InfoGeometry.PureMath.TwistorCoadjointPalatiniSoldering`:
   - nonzero declaration count,
   - zero `sorryAx`,
   - zero `unsafe` or `partial` declarations,
   - axiom dependencies strictly subset of `[propext, Classical.choice, Quot.sound]`.
2. Presence and ownership of all required declarations across Parts 1–5 in
   `namespace TwistorCoadjointPalatiniSoldering`.
3. Compile-time typechecks (`example` / `#check`) and `#print axioms` on key
   declarations across Parts 1–5.
-/

set_option autoImplicit false

open Lean Elab Command

-- ============================================================================
-- Section 1: Module-Wide Axiom, Safety, and Declaration Inventory Audit
-- ============================================================================

run_cmd do
  let env ← getEnv
  let target : Name := `InfoGeometry.PureMath.TwistorCoadjointPalatiniSoldering
  unless env.header.moduleNames.contains target do
    throwError "Target module not imported: {target}"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalDecls : Nat := 0
  let mut customAxiomCount : Nat := 0
  let mut sorryCount : Nat := 0
  let mut unsafeCount : Nat := 0
  let mut allAxioms : Array Name := #[]
  let mut errors : Array String := #[]

  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner != target then continue
    let isCompilerCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCompilerCtorIdxImpl then continue
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
      unsafeCount := unsafeCount + 1
      errors := errors.push s!"Unsafe or partial declaration in {target}: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      if ax == Name.mkSimple ("sorry" ++ "Ax") then
        sorryCount := sorryCount + 1
        errors := errors.push s!"disallowed axiom in {name}"
      else unless allowed.contains ax do
        customAxiomCount := customAxiomCount + 1
        errors := errors.push s!"Disallowed custom axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    totalDecls := totalDecls + 1

  if totalDecls == 0 then
    errors := errors.push s!"No declarations audited in {target}"

  let requiredDecls : Array Name := #[
    -- Part 1: Pauli soldering
    `TwistorCoadjointPalatiniSoldering.Hermitian2,
    `TwistorCoadjointPalatiniSoldering.pauliMatrix,
    `TwistorCoadjointPalatiniSoldering.pauliReadout,
    `TwistorCoadjointPalatiniSoldering.pauliEquiv,
    `TwistorCoadjointPalatiniSoldering.pauliMatrix_det,
    -- Part 2: SU(2,2) & parabolic quotient soldering
    `TwistorCoadjointPalatiniSoldering.J22,
    `TwistorCoadjointPalatiniSoldering.SU22,
    `TwistorCoadjointPalatiniSoldering.su22,
    `TwistorCoadjointPalatiniSoldering.parabolicP,
    `TwistorCoadjointPalatiniSoldering.hermitianTranslation,
    `TwistorCoadjointPalatiniSoldering.solderingMap,
    `TwistorCoadjointPalatiniSoldering.solderingEquiv,
    `TwistorCoadjointPalatiniSoldering.solderingFourVecEquiv,
    -- Part 3: Klein chart & Plücker lift
    `TwistorCoadjointPalatiniSoldering.IsJIsotropic,
    `TwistorCoadjointPalatiniSoldering.kleinChart,
    `TwistorCoadjointPalatiniSoldering.kleinChart_isHermitian,
    `TwistorCoadjointPalatiniSoldering.normalizedPlucker,
    `TwistorCoadjointPalatiniSoldering.pluckerSpacetimePoint,
    `TwistorCoadjointPalatiniSoldering.pluckerLift,
    `TwistorCoadjointPalatiniSoldering.parabolicUpper,
    -- Part 4: Curve derivatives & Cartan tangent soldering
    `TwistorCoadjointPalatiniSoldering.pluckerCurve_pauliReadout_hasDerivAt,
    `TwistorCoadjointPalatiniSoldering.pluckerLift_hasDerivAt,
    `TwistorCoadjointPalatiniSoldering.pluckerLift_cartanTangent_eq_deriv,
    `TwistorCoadjointPalatiniSoldering.Ad_SU22,
    `TwistorCoadjointPalatiniSoldering.pluckerGaugeCurve_cartanTangent_eq_deriv,
    -- Part 5: Coadjoint functionals & covariance
    `TwistorCoadjointPalatiniSoldering.twistorFunctional,
    `TwistorCoadjointPalatiniSoldering.bitwistorFunctional,
    `TwistorCoadjointPalatiniSoldering.twistor_eq_bitwistor,
    `TwistorCoadjointPalatiniSoldering.coadjointAction,
    `TwistorCoadjointPalatiniSoldering.bitwistorFunctional_coadjoint_covariant,
    `TwistorCoadjointPalatiniSoldering.twistorFunctional_coadjoint_covariant,
    `TwistorCoadjointPalatiniSoldering.twistorFunctional_hermitianTranslation,
    `TwistorCoadjointPalatiniSoldering.bitwistorFunctional_hermitianTranslation,
    `TwistorCoadjointPalatiniSoldering.bitwistorOfPair_hermitianTranslation,
    `TwistorCoadjointPalatiniSoldering.momentumFourVector,
    `TwistorCoadjointPalatiniSoldering.bitwistorFunctional_pauliTranslation
  ]

  for decl in requiredDecls do
    match env.getModuleIdxFor? decl with
    | none => errors := errors.push s!"Missing required declaration: {decl}"
    | some idx =>
      let owner := env.header.moduleNames[idx.toNat]!
      if owner != target then
        errors := errors.push s!"Declaration {decl} owned by {owner}, expected {target}"

  let allAxiomsSorted := allAxioms.qsort Name.lt
  let allAxiomsCsv := String.intercalate "," (allAxiomsSorted.toList.map (·.toString))
  IO.println s!"AUDIT_MODULE|{target}|{totalDecls}|{allAxiomsCsv}"
  IO.println s!"AUDIT_SUMMARY|{totalDecls}|{customAxiomCount}|{sorryCount}|{unsafeCount}"

  unless errors.isEmpty do
    throwError (String.intercalate "\n" errors.toList)

-- ============================================================================
-- Section 2: Typecheck Assertions & `#print axioms` (Parts 1–5)
-- ============================================================================

section SignatureAudit

open TwistorCoadjointPalatiniSoldering

-- Part 1: Pauli soldering
noncomputable example : (Fin 4 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := pauliMatrix
noncomputable example : Matrix (Fin 2) (Fin 2) ℂ → (Fin 4 → ℝ) := pauliReadout
noncomputable example : (Fin 4 → ℝ) ≃ₗ[ℝ] Hermitian2 := pauliEquiv
example (v : Fin 4 → ℝ) :
    (pauliMatrix v).det = ((v 0 ^ 2 - (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) : ℝ) : ℂ) :=
  pauliMatrix_det v

-- Part 2: SU(2,2) & parabolic quotient soldering
local instance : LieRing (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := LieRing.ofAssociativeRing
noncomputable example : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := J22
example : J22 = Matrix.fromBlocks 0 1 1 0 := rfl
noncomputable example : Group SU22 := inferInstance
noncomputable example : LieSubalgebra ℝ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := su22
noncomputable example : Submodule ℝ su22 := parabolicP
noncomputable example : (su22 ⧸ parabolicP) ≃ₗ[ℝ] Hermitian2 := solderingEquiv
noncomputable example : (su22 ⧸ parabolicP) ≃ₗ[ℝ] (Fin 4 → ℝ) := solderingFourVecEquiv

-- Part 3: Klein chart & Plücker lift
noncomputable example : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ → Prop := IsJIsotropic
noncomputable example : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
  kleinChart
noncomputable example : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  normalizedPlucker
noncomputable example : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ → (Fin 4 → ℝ) :=
  pluckerSpacetimePoint
noncomputable example : Hermitian2 → SU22 := pluckerLift
#check @kleinChart_isHermitian
#check @parabolicUpper

-- Part 4: Curve derivatives & Cartan tangent soldering
noncomputable example (g : SU22) : su22 ≃ₗ[ℝ] su22 := Ad_SU22 g
#check @pluckerCurve_pauliReadout_hasDerivAt
#check @pluckerLift_hasDerivAt
#check @pluckerLift_cartanTangent_eq_deriv
#check @pluckerGaugeCurve_cartanTangent_eq_deriv

-- Part 5: Coadjoint functionals & covariance
noncomputable example (Z : (Fin 2 ⊕ Fin 2) → ℂ) : su22 →ₗ[ℝ] ℝ := twistorFunctional Z
noncomputable example (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : su22 →ₗ[ℝ] ℝ :=
  bitwistorFunctional B
noncomputable example (g : SU22) (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  coadjointAction g B
noncomputable example : (Fin 2 → ℂ) → (Fin 4 → ℝ) := momentumFourVector
#check @twistor_eq_bitwistor
#check @bitwistorFunctional_coadjoint_covariant
#check @twistorFunctional_coadjoint_covariant
#check @twistorFunctional_hermitianTranslation
#check @bitwistorFunctional_hermitianTranslation
#check @bitwistorOfPair_hermitianTranslation
#check @bitwistorFunctional_pauliTranslation

-- Kernel axiom prints for key declarations across Parts 1–5
#print axioms TwistorCoadjointPalatiniSoldering.pauliEquiv
#print axioms TwistorCoadjointPalatiniSoldering.pauliMatrix_det
#print axioms TwistorCoadjointPalatiniSoldering.solderingEquiv
#print axioms TwistorCoadjointPalatiniSoldering.solderingFourVecEquiv
#print axioms TwistorCoadjointPalatiniSoldering.kleinChart_isHermitian
#print axioms TwistorCoadjointPalatiniSoldering.pluckerLift
#print axioms TwistorCoadjointPalatiniSoldering.parabolicUpper
#print axioms TwistorCoadjointPalatiniSoldering.pluckerCurve_pauliReadout_hasDerivAt
#print axioms TwistorCoadjointPalatiniSoldering.pluckerLift_hasDerivAt
#print axioms TwistorCoadjointPalatiniSoldering.pluckerLift_cartanTangent_eq_deriv
#print axioms TwistorCoadjointPalatiniSoldering.Ad_SU22
#print axioms TwistorCoadjointPalatiniSoldering.pluckerGaugeCurve_cartanTangent_eq_deriv
#print axioms TwistorCoadjointPalatiniSoldering.twistor_eq_bitwistor
#print axioms TwistorCoadjointPalatiniSoldering.bitwistorFunctional_coadjoint_covariant
#print axioms TwistorCoadjointPalatiniSoldering.twistorFunctional_coadjoint_covariant
#print axioms TwistorCoadjointPalatiniSoldering.twistorFunctional_hermitianTranslation
#print axioms TwistorCoadjointPalatiniSoldering.bitwistorFunctional_hermitianTranslation
#print axioms TwistorCoadjointPalatiniSoldering.bitwistorOfPair_hermitianTranslation
#print axioms TwistorCoadjointPalatiniSoldering.bitwistorFunctional_pauliTranslation

end SignatureAudit
