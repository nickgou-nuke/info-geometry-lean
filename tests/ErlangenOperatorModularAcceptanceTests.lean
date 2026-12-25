/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
import InfoGeometry.Synthesis.CliffordCayleySp2ParaKahlerBridge
import InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge
import InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
import InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle
import InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan
import InfoGeometry.Synthesis.ErlangenOperatorModularFunctors
import InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner
import InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Erlangen Operator-Modular Acceptance & Axiom-Audit Tests (All 10 Target Modules)

Black-box acceptance tests, concrete non-vacuity witnesses, and module-wide
axiom/safety audits for all 10 target modules:
1. `InfoGeometry.Algebraic.OperatorModularForms`
2. `InfoGeometry.Synthesis.OperatorModularParaKahlerBridge`
3. `InfoGeometry.Synthesis.CliffordCayleySp2ParaKahlerBridge`
4. `InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge`
5. `InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace`
6. `InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle`
7. `InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan`
8. `InfoGeometry.Synthesis.ErlangenOperatorModularFunctors`
9. `InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner`
10. `InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge`
-/

set_option autoImplicit false

open Lean Elab Command

-- ============================================================================
-- Section 1: Module-Wide Axiom & Safety Audit
-- ============================================================================

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `«InfoGeometry».«Algebraic».«OperatorModularForms»,
    `«InfoGeometry».«Synthesis».«OperatorModularParaKahlerBridge»,
    `«InfoGeometry».«Synthesis».«CliffordCayleySp2ParaKahlerBridge»,
    `«InfoGeometry».«Synthesis».«ErlangenModularWeilFrechetBridge»,
    `«InfoGeometry».«OperatorAlgebra».«OperatorSiegelHomogeneousSpace»,
    `«InfoGeometry».«OperatorAlgebra».«InfiniteModularTomitaCocycle»,
    `«InfoGeometry».«OperatorAlgebra».«BanachFrechetMaurerCartan»,
    `«InfoGeometry».«Synthesis».«ErlangenOperatorModularFunctors»,
    `«InfoGeometry».«Nuclear».«RHBSp2SiegelIntertwiner»,
    `«InfoGeometry».«Synthesis».«RHBToParaKahlerSp2SiegelBridge»
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Selected module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCompilerCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCompilerCtorIdxImpl then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    logInfo m!"AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "No declarations audited in reviewed module: {target}"
    logInfo m!"AUDIT_MODULE: {target}"
  if count == 0 then throwError "No declarations audited"
  logInfo m!"AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"
  logInfo m!"AUDIT_COUNT: {count}"

-- ============================================================================
-- Section 2: Black-Box Acceptance & Non-Vacuity Tests
-- ============================================================================

section BlackBoxAcceptance

open scoped Matrix CStarAlgebra InnerProductSpace
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
open InfoGeometry.Synthesis.CliffordCayleySp2ParaKahlerBridge
open InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge
open InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
open InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle
open InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Canonical.Erlangen20OperatorGeometryDatum
open InfoGeometry.Clifford.CliffordPQCayleyRotor
open InfoGeometry.Krein.DoubleRealKreinGrading
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Optics.OperatorDerivationForms
open InfoGeometry.NCG.Calculus
open InfoGeometry.Core.PeirceDecomposition

-- ----------------------------------------------------------------------------
-- 1. OperatorModularForms
-- ----------------------------------------------------------------------------

section OperatorModularFormsTests

example {A : Type*} [Ring A] [StarRing A] (g₁ g₂ : Sp2 A) (Z : A) (u₂ u₁ : Aˣ)
    (hu₂ : Sp2.j g₂ Z = u₂) (hu₁ : Sp2.j g₁ (Sp2.mobius g₂ Z u₂) = u₁) :
    Sp2.j (g₁ * g₂) Z = (u₁ * u₂ : Aˣ) ∧
    Sp2.mobius g₁ (Sp2.mobius g₂ Z u₂) u₁ = Sp2.mobius (g₁ * g₂) Z (u₁ * u₂) :=
  ⟨Sp2.automorphyCocycle_mul g₁ g₂ Z u₂ u₁ hu₂ hu₁,
    Sp2.mobius_mul g₁ g₂ Z u₂ u₁ hu₂⟩

example {A : Type*} [Ring A] [StarRing A] (g : Sp2 A) (Z Q : A) (u : Aˣ)
    (hu : Sp2.j g Z = u) (hQL : Q * (Z - star Z) = 1) (hQR : (Z - star Z) * Q = 1) :
    let jZ := Sp2.j g Z
    let W := Sp2.mobius g Z u
    (jZ * Q * star jZ) * (W - star W) = 1 ∧ (W - star W) * (jZ * Q * star jZ) = 1 :=
  Sp2.souriau_momentum_modular_law g Z Q u hu hQL hQR

example {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (g : Sp2 A) (Z : A) (u v : Aˣ)
    (hu : Sp2.j g Z = u) (hv : (v : A) = Sp2.mobius g Z u + Complex.I • (1 : A)) :
    let W := (Sp2.mobius g Z u - Complex.I • (1 : A)) * (↑v⁻¹ : A)
    1 - star W * W = (4 : ℂ) • (star (↑(v * u)⁻¹ : A) * opIm Z * (↑(v * u)⁻¹ : A)) :=
  cayley_mobius_defect_eq g Z u v hu hv

example {A : Type*} [Ring A] [StarRing A] (P g : A) (hP : IsStarProjection P)
    (u : Aˣ) (hu : (u : A) = complementIdempotent P * g + P) :
    1 - star (InfoGeometry.Algebraic.PeircePotapovGinzburg.pgTransform P g u) *
        InfoGeometry.Algebraic.PeircePotapovGinzburg.pgTransform P g u =
      star (↑u⁻¹ : A) * (InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P -
        star g * InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P * g) * (↑u⁻¹ : A) :=
  pgTransform_defect_eq P g hP u hu

/-- Concrete `ZMod 3` (`k = 1`) Weil `(S T_q)³ = γ(q) P` acceptance witness. -/
theorem acceptance_zmod3_weilST_cubed (f : ZMod 3 → ℂ) (x : ZMod 3) :
    weilS AddChar.zmodAddEquiv (weilT (zmodQuadPhase 1)
      (weilS AddChar.zmodAddEquiv (weilT (zmodQuadPhase 1)
        (weilS AddChar.zmodAddEquiv (weilT (zmodQuadPhase 1) f))))) x =
      weilGaussSum (zmodQuadPhase 1) * weilP f x :=
  zmod_weilST_cubed 1 f x

end OperatorModularFormsTests

-- ----------------------------------------------------------------------------
-- 2. OperatorModularParaKahlerBridge
-- ----------------------------------------------------------------------------

section OperatorModularParaKahlerTests

theorem acceptance_sp2S_sp2T_preserves_flatLegendre_symplectic :
    let P := flatLegendreParaKahlerTriple 1
    sp2ToMatrix sp2S * P.Ω * (sp2ToMatrix sp2S).transpose = P.Ω ∧
    (sp2ToMatrix sp2S).transpose * P.Ω * sp2ToMatrix sp2S = P.Ω ∧
    sp2ToMatrix sp2T * P.Ω * (sp2ToMatrix sp2T).transpose = P.Ω ∧
    (sp2ToMatrix sp2T).transpose * P.Ω * sp2ToMatrix sp2T = P.Ω :=
  ⟨sp2_preserves_flatLegendre_symplectic_right sp2S,
    sp2_preserves_flatLegendre_symplectic_left sp2S,
    sp2_preserves_flatLegendre_symplectic_right sp2T,
    sp2_preserves_flatLegendre_symplectic_left sp2T⟩

noncomputable example {n : ℕ}
    (g : Sp2 (Matrix (Fin n) (Fin n) ℝ)) (Z Q : Matrix (Fin n) (Fin n) ℝ)
    (u : (Matrix (Fin n) (Fin n) ℝ)ˣ) (hu : Sp2.j g Z = u)
    (hQL : Q * (Z - star Z) = 1) (hQR : (Z - star Z) * Q = 1) :
    ParaKahlerTriple (2 * n) :=
  souriau_momentum_paraKahler_triple g Z Q u hu hQL hQR

theorem acceptance_sp2_relations_and_pauli1_weil (f : ZMod 2 × ZMod 2 → ℂ) :
    (sp2S * sp2S = sp2NegOne ∧
      (sp2S * sp2S) * (sp2S * sp2S) = (1 : Sp2 (Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (sp2S * sp2T) * (sp2S * sp2T) * (sp2S * sp2T) = sp2NegOne ∧
      sp2S * sp2T ≠ sp2T * sp2S) ∧
    (InfoGeometry.Algebraic.FiniteWeilRepresentation.pauli1QuadraticModule.weilS (1 / 2)
      (InfoGeometry.Algebraic.FiniteWeilRepresentation.pauli1QuadraticModule.weilT
        (InfoGeometry.Algebraic.FiniteWeilRepresentation.pauli1QuadraticModule.weilS (1 / 2)
          (InfoGeometry.Algebraic.FiniteWeilRepresentation.pauli1QuadraticModule.weilT
            (InfoGeometry.Algebraic.FiniteWeilRepresentation.pauli1QuadraticModule.weilS (1 / 2)
              (InfoGeometry.Algebraic.FiniteWeilRepresentation.pauli1QuadraticModule.weilT f))))) = f) :=
  ⟨sp2_S_T_relations, (sp2_pauli1_weil_correspondence f).2.2⟩

end OperatorModularParaKahlerTests

-- ----------------------------------------------------------------------------
-- 3. CliffordCayleySp2ParaKahlerBridge
-- ----------------------------------------------------------------------------

section CliffordCayleySp2Tests

/-- Explicit black-box exercise of `doubledComplexJ1_mul_flatG_ne`. -/
theorem acceptance_doubledComplexJ1_mul_flatG_ne :
    doubledComplexJ 1 * (flatLegendreParaKahlerTriple 1).G ≠
      (flatLegendreParaKahlerTriple 1).G * doubledComplexJ 1 :=
  doubledComplexJ1_mul_flatG_ne

theorem acceptance_doubledComplexJ_and_tau3Mat_preserves_symplectic (n N : ℕ) :
    let Pn := flatLegendreParaKahlerTriple (2 * n)
    let gn := doubledComplexJToSp2 n
    let PN := flatLegendreParaKahlerTriple (4 * N)
    let gN := tau3MatToSp2 N
    (sp2ToMatrix gn * Pn.Ω * (sp2ToMatrix gn).transpose = Pn.Ω ∧
      (sp2ToMatrix gn).transpose * Pn.Ω * sp2ToMatrix gn = Pn.Ω) ∧
    (sp2ToMatrix gN * PN.Ω * (sp2ToMatrix gN).transpose = PN.Ω ∧
      (sp2ToMatrix gN).transpose * PN.Ω * sp2ToMatrix gN = PN.Ω) :=
  ⟨doubledComplexJ_preserves_flatLegendre_symplectic n,
    tau3Mat_preserves_flatLegendre_symplectic N⟩

private lemma zeroQuadBivector_ortho :
    let Q : QuadraticForm ℝ (Fin 2 → ℝ) := 0
    Q.IsOrtho (![1, 0] : Fin 2 → ℝ) ![0, 1] := by
  simp [QuadraticMap.IsOrtho]

private lemma zeroQuadBivector_sq :
    let Q : QuadraticForm ℝ (Fin 2 → ℝ) := 0
    let e0 : Fin 2 → ℝ := ![1, 0]
    let e1 : Fin 2 → ℝ := ![0, 1]
    let B := CliffordAlgebra.ι Q e0 * CliffordAlgebra.ι Q e1
    B * B = 0 := by
  intro Q e0 e1 B
  have h00 : CliffordAlgebra.ι Q e0 * CliffordAlgebra.ι Q e0 = 0 := by
    simp [Q]
  have hanti : CliffordAlgebra.ι Q e1 * CliffordAlgebra.ι Q e0 =
      -(CliffordAlgebra.ι Q e0 * CliffordAlgebra.ι Q e1) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := Q) zeroQuadBivector_ortho.symm
  calc B * B
      = CliffordAlgebra.ι Q e0 * (CliffordAlgebra.ι Q e1 * CliffordAlgebra.ι Q e0) *
          CliffordAlgebra.ι Q e1 := by simp only [B, mul_assoc]
    _ = CliffordAlgebra.ι Q e0 * (-(CliffordAlgebra.ι Q e0 * CliffordAlgebra.ι Q e1)) *
          CliffordAlgebra.ι Q e1 := by rw [hanti]
    _ = -((CliffordAlgebra.ι Q e0 * CliffordAlgebra.ι Q e0) *
          (CliffordAlgebra.ι Q e1 * CliffordAlgebra.ι Q e1)) := by
          simp only [mul_neg, neg_mul, mul_assoc]
    _ = 0 := by rw [h00]; simp

/-- Concrete non-vacuous Cayley–Hestenes rotor embedded into `Sp2 (CliffordAlgebra 0)` over `ℝ²`. -/
noncomputable def concreteZeroQuadCayleySp2 :
    Sp2 (CliffordAlgebra (0 : QuadraticForm ℝ (Fin 2 → ℝ))) :=
  let Q : QuadraticForm ℝ (Fin 2 → ℝ) := 0
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let B := CliffordAlgebra.ι Q e0 * CliffordAlgebra.ι Q e1
  have hB : B ∈ bivectorSubmodule Q :=
    ortho_mul_mem_bivectorSubmodule Q zeroQuadBivector_ortho
  have hU : IsUnit (1 + B) := ⟨⟨1 + B, 1 - B,
    by calc (1 + B) * (1 - B) = 1 - B * B := by noncomm_ring
        _ = 1 := by rw [zeroQuadBivector_sq, sub_zero],
    by calc (1 - B) * (1 + B) = 1 - B * B := by noncomm_ring
        _ = 1 := by rw [zeroQuadBivector_sq, sub_zero]⟩, rfl⟩
  cayleyRotorToSp2 Q B hB hU

example (Z₁ Z₂ : CliffordAlgebra (0 : QuadraticForm ℝ (Fin 2 → ℝ))) :
    let Q : QuadraticForm ℝ (Fin 2 → ℝ) := 0
    let e0 : Fin 2 → ℝ := ![1, 0]
    let e1 : Fin 2 → ℝ := ![0, 1]
    let B := CliffordAlgebra.ι Q e0 * CliffordAlgebra.ι Q e1
    let R := cayleyRotor Q B
    R * Z₁ * star R - star (R * Z₂ * star R) = R * (Z₁ - star Z₂) * star R := by
  intro Q e0 e1 B R
  have hB : B ∈ bivectorSubmodule Q :=
    ortho_mul_mem_bivectorSubmodule Q zeroQuadBivector_ortho
  have hU : IsUnit (1 + B) := ⟨⟨1 + B, 1 - B,
    by calc (1 + B) * (1 - B) = 1 - B * B := by noncomm_ring
        _ = 1 := by rw [zeroQuadBivector_sq, sub_zero],
    by calc (1 - B) * (1 + B) = 1 - B * B := by noncomm_ring
        _ = 1 := by rw [zeroQuadBivector_sq, sub_zero]⟩, rfl⟩
  exact cayleyRotor_polarized_diff_equivariant Q B Z₁ Z₂ hB hU

end CliffordCayleySp2Tests

-- ----------------------------------------------------------------------------
-- 4. ErlangenModularWeilFrechetBridge
-- ----------------------------------------------------------------------------

section ErlangenModularWeilFrechetTests

open scoped Matrix.Norms.Operator

/-- Black-box exercise of `unitaryConjErlangen20Datum` and `unitaryConjMatrixErlangen20Datum`. -/
noncomputable example {A α : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (R : InvariantReadout (unitaryConjSymmetryAction A) α) :
    Erlangen20Datum ℝ A (SkewAdjointSubalgebra A)
      (SymmetryAction (unitary A) A)
      (InvariantReadout (unitaryConjSymmetryAction A) α) :=
  unitaryConjErlangen20Datum A α R

noncomputable example :
    Erlangen20Datum ℝ (Matrix (Fin 2) (Fin 2) ℂ)
      (SkewAdjointSubalgebra (Matrix (Fin 2) (Fin 2) ℂ))
      (SymmetryAction (unitary (Matrix (Fin 2) (Fin 2) ℂ)) (Matrix (Fin 2) (Fin 2) ℂ))
      (InvariantReadout (unitaryConjSymmetryAction (Matrix (Fin 2) (Fin 2) ℂ)) ℂ) :=
  unitaryConjMatrixErlangen20Datum 2

/-- Concrete `OperatorIntertwiner` instantiation via `unitaryConjIntertwiner` on `M_2(ℂ)`. -/
noncomputable def concreteUnitaryConjIntertwiner2C :
    OperatorIntertwiner ℝ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) :=
  let R : unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨!![(0 : ℂ), (1 : ℂ); (1 : ℂ), (0 : ℂ)], by
      rw [Unitary.mem_iff]
      constructor <;> {
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      }⟩
  let X : SkewAdjointSubalgebra (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨!![(0 : ℂ), (1 : ℂ); (-1 : ℂ), (0 : ℂ)], by
      ext i j
      fin_cases i <;> fin_cases j <;> simp⟩
  unitaryConjIntertwiner R X

theorem acceptance_concreteUnitaryConjIntertwiner2C_apply :
    let v : Matrix (Fin 2) (Fin 2) ℂ := !![(Complex.I : ℂ), 0; 0, (-Complex.I : ℂ)]
    concreteUnitaryConjIntertwiner2C.target (concreteUnitaryConjIntertwiner2C.carrierEquiv v) =
      concreteUnitaryConjIntertwiner2C.carrierEquiv (concreteUnitaryConjIntertwiner2C.source v) :=
  concreteUnitaryConjIntertwiner2C.intertwines _

/-- Black-box exercise of `form2_maurerCartan_flatness`. -/
example {A : Type*} [Ring A] [StarRing A] (D : NCDerivation A) {R : A}
    (hL : star R * R = 1) (hR : R * star R = 1) :
    D (star R * D R) = D (star R) * D R + star R * D (D R) ∧
      D (star R * D R) = -(star R * D R * star R) * D R + star R * D (D R) ∧
      D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R) :=
  form2_maurerCartan_flatness D hL hR

/-- Black-box exercise of `cayleyRotor_ncDerivation_maurerCartan_flatness`. -/
example {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (D : NCDerivation (CliffordAlgebra Q)) {B : CliffordAlgebra Q}
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    let R := cayleyRotor Q B
    D (star R) = -(star R * D R * star R) ∧
      D (star R * D R) = D (star R) * D R + star R * D (D R) ∧
      D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R) :=
  cayleyRotor_ncDerivation_maurerCartan_flatness Q D hB hU

/-- Black-box exercise of `frechetDerivation_two_maurerCartan_flatness`. -/
example {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
    (D₁ D₂ : FrechetOperatorDerivation ℝ A) {R : A} (hmem : R ∈ unitary A) :
    let θ₁ : A := star R * D₁ R
    let θ₂ : A := star R * D₂ R
    D₁ θ₂ - D₂ θ₁ - star R * FrechetOperatorDerivation.commutator D₁ D₂ R =
      -(θ₁ * θ₂ - θ₂ * θ₁) :=
  frechetDerivation_two_maurerCartan_flatness D₁ D₂ hmem

/-- Concrete nonzero value of the two-direction CE Maurer–Cartan form on
    `M₂(ℂ)`, for two inner derivations and a unitary rotation. -/
theorem acceptance_matrix2C_maurerCartan_two_form_value :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
    let D : FrechetOperatorDerivation ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
      FrechetOperatorDerivation.ofInner X
    let E : FrechetOperatorDerivation ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
      FrechetOperatorDerivation.ofInner Y
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(3 / 5 : ℂ), (4 / 5 : ℂ); (-4 / 5 : ℂ), (3 / 5 : ℂ)]
    R ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
      maurerCartanFlatnessForm2 R D E =
        !![(0 : ℂ), (-64 / 25 : ℂ); (64 / 25 : ℂ), 0] := by
  intro X Y D E R
  have hmem : R ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Unitary.mem_iff]
    have hstar : star R = !![(3 / 5 : ℂ), (-4 / 5 : ℂ); (4 / 5 : ℂ), (3 / 5 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.star_apply]
    constructor <;> {
      rw [hstar]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [R, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    }
  have hθD : maurerCartanForm1 R D =
      !![(-16 / 25 : ℂ), (12 / 25 : ℂ); (12 / 25 : ℂ), (16 / 25 : ℂ)] := by
    change star R * (X * R - R * X) = _
    have hstar : star R = !![(3 / 5 : ℂ), (-4 / 5 : ℂ); (4 / 5 : ℂ), (3 / 5 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.star_apply]
    rw [hstar]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, R, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  have hθE : maurerCartanForm1 R E =
      !![(-24 / 25 : ℂ), (-32 / 25 : ℂ); (-32 / 25 : ℂ), (24 / 25 : ℂ)] := by
    change star R * (Y * R - R * Y) = _
    have hstar : star R = !![(3 / 5 : ℂ), (-4 / 5 : ℂ); (4 / 5 : ℂ), (3 / 5 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.star_apply]
    rw [hstar]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, R, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  refine ⟨hmem, ?_⟩
  rw [matrix_form2_maurerCartan_flatness R hmem D E, hθD, hθE]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp <;> field_simp <;> ring

theorem acceptance_flatLegendre1_sym_action_noncomm :
    let P := flatLegendreParaKahlerTriple 1
    P.K * P.G ≠ P.G * P.K :=
  flatLegendre1_sym_action_noncomm

end ErlangenModularWeilFrechetTests

-- ----------------------------------------------------------------------------
-- 5. OperatorSiegelHomogeneousSpace
-- ----------------------------------------------------------------------------

section OperatorSiegelTests

example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsOpen {Z : H →L[ℂ] H | IsStrictPosIm Z} :=
  opSiegelDomain_B_isOpen

example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (g : Sp2 (H →L[ℂ] H)) (Z : H →L[ℂ] H)
    (u : (H →L[ℂ] H)ˣ) (hu : Sp2.j g Z = u) (hZ : IsStrictPosIm Z) :
    IsStrictPosIm (Sp2.mobius g Z u) :=
  sp2_B_preserves_operatorSiegelDomain g Z u hu hZ

example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (g : Sp2 (H →L[ℂ] H)) :
    IsOpen (siegelInvertibleLocus g) ∧ ContinuousOn (sp2MobiusFun g) (siegelInvertibleLocus g) :=
  sp2_B_mobius_continuousOn g

example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) :
    IsTopologicalGroup (unitary (H →L[ℂ] H)) ∧
    ContinuousSMul (unitary (H →L[ℂ] H)) (UnitaryHomogeneousSpace P) ∧
    T1Space (UnitaryHomogeneousSpace P) :=
  unitaryHomogeneousSpace_B_topologicalAction P

/-- Concrete non-vacuity witness: `i • 1 ∈ OperatorSiegelDomain (ℂ →L[ℂ] ℂ)`. -/
theorem acceptance_complex_siegel_nonempty :
    IsStrictPosIm (Complex.I • (1 : ℂ →L[ℂ] ℂ)) := by
  refine ⟨1, zero_lt_one, ?_⟩
  have hopIm : opIm (Complex.I • (1 : ℂ →L[ℂ] ℂ)) = (1 : ℂ →L[ℂ] ℂ) := by
    ext
    simp [opIm, opKernel]
    ring_nf
    norm_num [Complex.I_sq]
  rw [hopIm, Algebra.algebraMap_eq_smul_one, one_smul]

/-- Concrete `H = ℂ` specialization of `sp2_B_preserves_operatorSiegelDomain` on `sp2S` (`g = [[0,-1],[1,0]]`) at `i • 1`. -/
theorem acceptance_complex_siegel_sp2_S_inversion :
    let Z : ℂ →L[ℂ] ℂ := Complex.I • (1 : ℂ →L[ℂ] ℂ)
    let g : Sp2 (ℂ →L[ℂ] ℂ) := {
      a := 0, b := -1, c := 1, d := 0,
      h_ac := by simp, h_bd := by simp, h_ad_cb := by simp,
      h_ab := by simp, h_cd := by simp, h_ad_bc := by simp
    }
    let u : (ℂ →L[ℂ] ℂ)ˣ := ⟨Z, (-Complex.I) • (1 : ℂ →L[ℂ] ℂ),
      by simp [Z, smul_smul], by simp [Z, smul_smul]⟩
    IsStrictPosIm (Sp2.mobius g Z u) := by
  intro Z g u
  refine sp2_B_preserves_operatorSiegelDomain g Z u ?_ acceptance_complex_siegel_nonempty
  simp [Sp2.j, g, u]

end OperatorSiegelTests

-- ----------------------------------------------------------------------------
-- 6. InfiniteModularTomitaCocycle
-- ----------------------------------------------------------------------------

section InfiniteModularTomitaTests

noncomputable example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : ModularConjugation H) :
    (H →L[ℂ] H) ≃⋆ₐ[ℝ] (H →L[ℂ] H) :=
  jConjStarAlgEquiv J

example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : ModularConjugation H) (M : VonNeumannAlgebra H)
    (hTomita : ∀ x : H →L[ℂ] H, x ∈ M ↔ jConj J x ∈ M.commutant)
    (x : H →L[ℂ] H) :
    x ∈ M.commutant ↔ jConj J x ∈ M :=
  jConj_commutant_iff J M hTomita x

example {A : Type*} [CStarAlgebra A] (σ : ModularGroup A) (u : ConnesCocycle σ) :
    cocycleTwist (cocycleTwist σ u) (connesCocycle_inv σ u) = σ :=
  cocycleTwist_connesCocycle_inv σ u

example {A : Type*} [CStarAlgebra A] {ω : A →L[ℂ] ℂ} {σ : ModularGroup A}
    {β : ℝ} {b : A} {b_analytic : ℂ → A}
    (hKMS : IsKMSEntirePair ω σ β 1 b b_analytic)
    (hdiff : Differentiable ℂ b_analytic)
    (hbdd : Bornology.IsBounded (Set.range b_analytic)) (t : ℝ) :
    ω (σ.toEquiv t b) = ω b :=
  isKMSEntirePair_invariant_of_bounded_entire hKMS hdiff hbdd t

/-- Concrete `H = ℂ` witness for `jConjStarAlgEquiv ModularConjugation.complexConj` and
    `jConj_commutant_iff` on `⊤ : VonNeumannAlgebra ℂ`. -/
theorem acceptance_complex_jConjStarAlgEquiv_involutive (T : ℂ →L[ℂ] ℂ) :
    jConjStarAlgEquiv ModularConjugation.complexConj
      (jConjStarAlgEquiv ModularConjugation.complexConj T) = T :=
  jConj_involutive ModularConjugation.complexConj T

/-- Concrete trivial-cocycle cancellation and constant bounded entire KMS pair on `ℂ`. -/
theorem acceptance_complex_connesCocycle_and_kms (t : ℝ) (b : ℂ) :
    let σ := ModularGroup.trivial ℂ
    let u := witnessConnesCocycle
    cocycleTwist (cocycleTwist σ u) (connesCocycle_inv σ u) = σ ∧
    (ContinuousLinearMap.id ℂ ℂ) (σ.toEquiv t b) = (ContinuousLinearMap.id ℂ ℂ) b := by
  intro σ u
  refine ⟨cocycleTwist_connesCocycle_inv σ u, ?_⟩
  refine isKMSEntirePair_invariant_of_bounded_entire (β := 1)
    (b_analytic := fun _ => b) ?_ (differentiable_const b) ?_ t
  · refine ⟨fun _ => rfl, ?_⟩
    simp
  · rw [Set.range_const]
    exact Bornology.isBounded_singleton

end InfiniteModularTomitaTests

-- ----------------------------------------------------------------------------
-- 7. BanachFrechetMaurerCartan
-- ----------------------------------------------------------------------------

section BanachFrechetMaurerCartanTests

open scoped Matrix.Norms.Operator
open InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan

example {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : WithTop ℕ∞} (ω : BanachFrechetForm n E F)
    (hω : ContDiff ℝ r ω) (hr : minSmoothness ℝ 2 ≤ r) :
    extDeriv (extDeriv ω) = 0 :=
  banachForm_d_sq_eq_zero ω hω hr

example {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (x : Aˣ) :
    let U : Set A := {y : A | IsUnit y}
    extDerivWithin (mcOneForm (A := A)) U (x : A) +
      mcBracket (mcOneForm (x : A)) (mcOneForm (x : A)) = 0 :=
  mcOneForm_maurerCartan_eq x

example {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (g : Sp2 A) :
    let U : Set (Mat2 A) := {M : Mat2 A | IsUnit M}
    extDerivWithin (mcOneForm (A := Mat2 A)) U (sp2ToMat2Unit g : Mat2 A) +
      mcBracket (mcOneForm (sp2ToMat2Unit g : Mat2 A))
        (mcOneForm (sp2ToMat2Unit g : Mat2 A)) = 0 :=
  sp2_mcOneForm_maurerCartan_eq g

example {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (P : A) (hP : P * P = P) (u : Aˣ) (v : A) :
    let Q := grassmannOrbit P (u : A)
    let T := fderiv ℝ (grassmannOrbit P) (u : A) v
    T = Q * T * (1 - Q) + (1 - Q) * T * Q ∧
      Q * T * Q = 0 ∧ (1 - Q) * T * (1 - Q) = 0 :=
  fderiv_grassmannOrbit_mem_peirceOffDiag P hP u v

/-- Concrete `Mat2 ℂ` non-trivial norm, submultiplicativity, and `Sp2` embedding witness. -/
theorem acceptance_mat2_complex_witness :
    let M : Mat2 ℂ := ⟨1, Complex.I, 0, 1⟩
    let g : Sp2 ℂ := ⟨0, -1, 1, 0, by simp, by simp, by simp, by simp, by simp, by simp⟩
    ‖M * M‖ ≤ ‖M‖ * ‖M‖ ∧
    (sp2ToMat2Unit g : Mat2 ℂ).b = -1 ∧
    extDerivWithin (mcOneForm (A := Mat2 ℂ)) {N : Mat2 ℂ | IsUnit N}
      (sp2ToMat2Unit g : Mat2 ℂ) +
      mcBracket (mcOneForm (sp2ToMat2Unit g : Mat2 ℂ))
        (mcOneForm (sp2ToMat2Unit g : Mat2 ℂ)) = 0 := by
  intro M g
  refine ⟨norm_mul_le M M, rfl, sp2_mcOneForm_maurerCartan_eq g⟩

/-- Concrete `2 × 2` idempotent Grassmannian off-diagonal Peirce tangent witness on `M_2(ℝ)`. -/
theorem acceptance_grassmannOrbit_mat2R_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := 1
    let v : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let Q := grassmannOrbit P (u : Matrix (Fin 2) (Fin 2) ℝ)
    let T := fderiv ℝ (grassmannOrbit P) (u : Matrix (Fin 2) (Fin 2) ℝ) v
    T = Q * T * (1 - Q) + (1 - Q) * T * Q ∧
      Q * T * Q = 0 ∧ (1 - Q) * T * (1 - Q) = 0 := by
  intro P u v Q T
  have hP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  exact fderiv_grassmannOrbit_mem_peirceOffDiag P hP u v

end BanachFrechetMaurerCartanTests

-- ----------------------------------------------------------------------------
-- 8. ErlangenOperatorModularFunctors
-- ----------------------------------------------------------------------------

section ErlangenOperatorModularFunctorsTests

open CategoryTheory
open InfoGeometry.Synthesis.Erlangen2FunctorOntology
open InfoGeometry.Synthesis.ErlangenOperatorModularFunctors
open InfoGeometry.Algebraic.CStarPeirceVN

noncomputable example : StarRingObj.{0} ⥤ SymPairObj.{0} := sp2SymPairFunctor
noncomputable example : StarRingObj.{0} ⥤ HomSpaceObj.{0, 0} := sp2HomSpaceFunctor
noncomputable example : CStarProjectionObj.{0} ⥤ HomSpaceObj.{0, 0} := cstarPeirceHomSpaceFunctor
noncomputable example : CStarProjectionObj.{0} ⥤ SymPairObj.{0} := cstarPeirceSymPairFunctor

noncomputable example :
    cstarPeirceSymPairFunctor.{0} ⋙ erlangenFunctor.{0} ≅ cstarPeirceHomSpaceFunctor.{0} :=
  cstarPeirceSymPair_comp_erlangen_iso

noncomputable example : CStarProjectionObj.{0} ⥤ CoreAlgebraObj.{0} :=
  cstarPeirceCoreAlgebraFunctor

example {X Y : CStarProjectionObj.{0}}
    [PartialOrder X.A] [StarOrderedRing X.A]
    [PartialOrder Y.A] [StarOrderedRing Y.A]
    (f : X ⟶ Y) (a : X.A) :
    f.toStarAlgHom (peirceExpCP X.P X.hP a) = peirceExpCP Y.P Y.hP (f.toStarAlgHom a) :=
  cstarProjectionHom_map_peirceExpCP f a

example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (hP : IsStarProjection P) (T : H →L[ℂ] H) :
    peirceExpCP P hP T ∈ peirceVonNeumann P hP :=
  hilbert_peirceExpCP_mem_peirceVonNeumann P hP T

noncomputable example : Sp2ParaKahlerObj ⥤ ParaKahlerLieKKSObj.{0} :=
  sp2ParaKahlerLieKKSFunctor

noncomputable example : Sp2ParaKahlerObj ⥤ LieModuleObj.{0, 0} ℝ :=
  sp2ParaKahlerToNoetherFunctor

/-- Concrete non-vacuous `witnessSp2ParaKahlerObj` non-commutativity, KKS pullback,
    Noether pairing, and `Sp2` symplectic coherence witness. -/
theorem acceptance_witnessSp2ParaKahlerObj_noncomm_and_coherence :
    let X := witnessSp2ParaKahlerObj
    let P := sp2ParaKahlerLieKKSFunctor.obj X
    let C := sp2ParaKahlerToCompatibleKKSFunctor.obj X
    let N := sp2ParaKahlerToNoetherFunctor.obj X
    (∃ A B : P.Obs, ⁅A, B⁆ ≠ 0) ∧
    (∀ A B : P.Obs,
      SouriauKKS.kksForm C.μ A B =
        C.paraDatum.paraBerryTwoForm (C.solderMap A) (C.solderMap B)) ∧
    (∀ A B : P.Obs, N.pairing A B =
      InfoGeometry.Thermo.RealMatrixGibbs.gibbsSouriauForm X.K X.J X.hJ A B) ∧
    (sp2ToMatrix X.g * (flatLegendreParaKahlerTriple X.m).Ω * (sp2ToMatrix X.g).transpose =
        (flatLegendreParaKahlerTriple X.m).Ω) := by
  have hc := sp2ParaKahler_kks_noether_coherence witnessSp2ParaKahlerObj
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩

end ErlangenOperatorModularFunctorsTests

-- ----------------------------------------------------------------------------
-- 9. RHBSp2SiegelIntertwiner
-- ----------------------------------------------------------------------------

section RHBSp2SiegelIntertwinerTests

open InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner

example {n : ℕ} [DecidableEq (Fin n)] (R : RHBNambuDatum n) :
    opIm (rhbSiegelPoint R) = (R.β : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) :=
  rhbSiegelPoint_opIm R

example {n : ℕ} [DecidableEq (Fin n)]
    (R : RHBNambuDatum n) (g : Sp2 (Matrix (Fin n) (Fin n) ℂ))
    (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hu : Sp2.j g (rhbSiegelPoint R) = u) :
    let jZ := Sp2.j g (rhbSiegelPoint R)
    let W := Sp2.mobius g (rhbSiegelPoint R) u
    (jZ * rhbSouriauMomentum R * star jZ) * (W - star W) = 1 ∧
    (W - star W) * (jZ * rhbSouriauMomentum R * star jZ) = 1 :=
  rhb_souriau_momentum_equivariant R g u hu

example {n : ℕ} [DecidableEq (Fin n)]
    (R : RHBNambuDatum n) (g : Sp2 (Matrix (Fin n) (Fin n) ℂ))
    (u v : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hu : Sp2.j g (rhbSiegelPoint R) = u)
    (hv : (v : Matrix (Fin n) (Fin n) ℂ) =
      Sp2.mobius g (rhbSiegelPoint R) u + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    let W := (Sp2.mobius g (rhbSiegelPoint R) u -
      Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (↑v⁻¹ : Matrix (Fin n) (Fin n) ℂ)
    1 - star W * W =
      (4 * (R.β : ℂ)) •
        (star (↑(v * u)⁻¹ : Matrix (Fin n) (Fin n) ℂ) *
         (↑(v * u)⁻¹ : Matrix (Fin n) (Fin n) ℂ)) :=
  rhb_cayley_defect_equivariant R g u v hu hv

/-- Concrete `RHBNambuDatum 1` witness exercising `rhbSiegelPoint_opIm`,
    `rhb_souriau_momentum_equivariant`, and `rhb_cayley_defect_equivariant` with `g = 1`. -/
theorem acceptance_concrete_rhbNambu1_sp2_witness :
    let R : RHBNambuDatum 1 := { h := 0, h_herm := by simp, β := 1, β_pos := zero_lt_one }
    let g : Sp2 (Matrix (Fin 1) (Fin 1) ℂ) := 1
    let u : (Matrix (Fin 1) (Fin 1) ℂ)ˣ := 1
    let v : (Matrix (Fin 1) (Fin 1) ℂ)ˣ :=
      ⟨(2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ),
       (-(Complex.I / 2)) • (1 : Matrix (Fin 1) (Fin 1) ℂ),
       by
         rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul]
         ext; simp; ring_nf; norm_num [Complex.I_sq],
       by
         rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul]
         ext; simp; ring_nf; norm_num [Complex.I_sq]⟩
    let W := (Sp2.mobius g (rhbSiegelPoint R) u -
      Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) * (↑v⁻¹ : Matrix (Fin 1) (Fin 1) ℂ)
    opIm (rhbSiegelPoint R) = (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    (Sp2.j g (rhbSiegelPoint R) * rhbSouriauMomentum R * star (Sp2.j g (rhbSiegelPoint R))) *
      (Sp2.mobius g (rhbSiegelPoint R) u - star (Sp2.mobius g (rhbSiegelPoint R) u)) = 1 ∧
    1 - star W * W =
      (4 : ℂ) •
        (star (↑(v * u)⁻¹ : Matrix (Fin 1) (Fin 1) ℂ) *
         (↑(v * u)⁻¹ : Matrix (Fin 1) (Fin 1) ℂ)) := by
  intro R g u v W
  have hu : Sp2.j g (rhbSiegelPoint R) = u := by
    change (0 : Matrix (Fin 1) (Fin 1) ℂ) * rhbSiegelPoint R + 1 = 1
    simp
  have hv : (v : Matrix (Fin 1) (Fin 1) ℂ) =
      Sp2.mobius g (rhbSiegelPoint R) u + Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have hZ : rhbSiegelPoint R = Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [R, rhbSiegelPoint]
    have hMob : Sp2.mobius g (rhbSiegelPoint R) u =
        Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      change (1 * rhbSiegelPoint R + 0) * 1 = Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      simp [hZ]
    rw [hMob]
    change (2 * Complex.I) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ) + Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    rw [two_mul, add_smul]
  have hIm : opIm (rhbSiegelPoint R) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have h := rhbSiegelPoint_opIm R
    simpa [R] using h
  have hMom := (rhb_souriau_momentum_equivariant R g u hu).1
  have hCay := rhb_cayley_defect_equivariant R g u v hu hv
  dsimp only [R] at hCay
  simp only [Complex.ofReal_one, mul_one] at hCay
  exact ⟨hIm, hMom, hCay⟩

end RHBSp2SiegelIntertwinerTests

-- ----------------------------------------------------------------------------
-- 10. RHBToParaKahlerSp2SiegelBridge
-- ----------------------------------------------------------------------------

section RHBToParaKahlerSp2SiegelBridgeTests

set_option synthInstance.maxSize 512

open scoped Matrix.Norms.L2Operator

open InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge
open InfoGeometry.Thermodynamics.NuclearBlockNambuTripotentFlow
open InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
open InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables
open InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
open InfoGeometry.Algebraic.PeircePotapovGinzburg
open InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner

example
    {β : Type*} [Fintype β] [DecidableEq β]
    {ι : β → Type*} [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hh_re : ∀ b, star (h_re b) = h_re b)
    (hh_im : ∀ b, star (h_im b) = -h_im b)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im)
    (U : unitary (RHBMat β ι))
    (hUJ : (U : RHBMat β ι) * J_phase = J_phase * (U : RHBMat β ι))
    (hUPp : (U : RHBMat β ι) * (tripFrame _).Pp = (tripFrame _).Pp * (U : RHBMat β ι))
    (hUPm : (U : RHBMat β ι) * (tripFrame _).Pm = (tripFrame _).Pm * (U : RHBMat β ι))
    (D : FrechetOperatorDerivation ℝ (RHBMat β ι))
    (hDU : D (U : RHBMat β ι) = 0) (hDUs : D (star (U : RHBMat β ι)) = 0)
    (hD_star : ∀ X, D (star X) = star (D X))
    (hD_J : D J_phase = 0)
    (X_ad : SkewAdjointSubalgebra (RHBMat β ι))
    {d : ℕ} (H H_inv : Matrix (Fin d) (Fin d) ℝ)
    (hL : H_inv * H = 1) (hR : H * H_inv = 1)
    (u_ph : unitary (Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ))
    (hu_ph : (u_ph : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) * mixedK d =
      mixedK d * (u_ph : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) :=
  rhb_paraKahler_symmetry_frechet_intertwiner h_re h_im hh_re hh_im Δ_re Δ_im hΔ_re hΔ_im
    U hUJ hUPp hUPm D hDU hDUs hD_star hD_J X_ad H H_inv hL hR u_ph hu_ph

/-- Concrete `Unit`/`Fin 1` instantiation of `rhb_grade0_pair_poincare_separation`. -/
theorem acceptance_concrete_rhb_grade0_pair_poincare_separation :
    let F := tripFrame (NambuIdx (BlockIdx Unit (fun _ => Fin 1)))
    let H_rep := rhbRep (β := Unit) (ι := fun _ => Fin 1) (fun _ => 0) (fun _ => 0) 0 0
    let W_p := gradeP2Witness (NambuIdx (BlockIdx Unit (fun _ => Fin 1)))
    let W_m := gradeM2Witness (NambuIdx (BlockIdx Unit (fun _ => Fin 1)))
    let D : CurrentRHBReadoutData := ⟨1, none⟩
    (F.grade0 H_rep = H_rep ∧ F.gradeP2 H_rep = 0 ∧ F.gradeM2 H_rep = 0) ∧
    (F.gradeP2 W_p = W_p ∧ W_p ≠ 0 ∧ F.grade0 W_p = 0 ∧ H_rep ≠ W_p) ∧
    (F.gradeM2 W_m = W_m ∧ W_m ≠ 0 ∧ F.grade0 W_m = 0 ∧ H_rep ≠ W_m) ∧
    (currentRHBGeneratorReadout D .P0 = none ∧
      currentRHBGeneratorReadout D .P1 = none ∧
      currentRHBGeneratorReadout D .P2 = none ∧
      currentRHBGeneratorReadout D .P3 = none) ∧
    (currentRHBModelEnergy D = D.modelEnergy ∧ currentRHBGeneratorReadout D .P0 = none) := by
  intro F H_rep W_p W_m D
  have hs := rhb_grade0_pair_poincare_separation (β := Unit) (ι := fun _ => Fin 1)
    (fun _ => 0) (fun _ => 0) 0 0 D
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2⟩

example
    {β : Type*} [DecidableEq β]
    {ι : β → Type*}
    {d s m : ℕ} [NeZero s] (e : BlockIdx β ι ≃ Fin d)
    (h_re h_im : ∀ b : β, Matrix (ι b) (ι b) ℝ)
    (hh_re : ∀ b, star (h_re b) = h_re b)
    (hh_im : ∀ b, star (h_im b) = -h_im b)
    (Δ_re Δ_im : Matrix (BlockIdx β ι) (BlockIdx β ι) ℝ)
    (hΔ_re : star Δ_re = -Δ_re) (hΔ_im : star Δ_im = -Δ_im)
    (k : Fin s → ℝ)
    (W_bkm : Fin s → Fin s → ℝ) (hW : ∀ i j, 0 ≤ W_bkm i j)
    (O_bkm : Fin m → Fin s → Fin s → ℝ) (v_bkm : Fin m → ℝ)
    (g : Sp2 (Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ))
    (u v : (Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)ˣ)
    (hu : Sp2.j g (rhbSiegelPoint
      (rhbSouriauNambuDatum e h_re h_im hh_re hh_im Δ_re Δ_im hΔ_re hΔ_im k)) = u)
    (hv : (v : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) =
      Sp2.mobius g (rhbSiegelPoint
        (rhbSouriauNambuDatum e h_re h_im hh_re hh_im Δ_re Δ_im hΔ_re hΔ_im k)) u +
      Complex.I • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ))
    (g_scat : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (u_pg : (Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)ˣ)
    (hu_pg : (u_pg : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) =
      complementIdempotent (nambuParticleProjC d) * g_scat + nambuParticleProjC d) :=
  rhb_sp2_siegel_pg_souriau_intertwiner e h_re h_im hh_re hh_im Δ_re Δ_im hΔ_re hΔ_im
    k W_bkm hW O_bkm v_bkm g u v hu hv g_scat u_pg hu_pg

/-- Concrete `g_scat = 1` instantiation of `nambu4_pgTransform_defect_eq`. -/
theorem acceptance_concrete_nambu4_pgTransform_defect_eq :
    let P_nambu4 : Matrix (Fin 4) (Fin 4) ℂ := pPP + pMP
    1 - star (pgTransform P_nambu4 1 1) * pgTransform P_nambu4 1 1 =
      (tauZ4 : Matrix (Fin 4) (Fin 4) ℂ) -
        (tauZ4 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro P_nambu4
  have h := nambu4_pgTransform_defect_eq 1 1 (by simp [complementIdempotent])
  simpa [P_nambu4] using h

end RHBToParaKahlerSp2SiegelBridgeTests

-- ============================================================================
-- Section 3: Targeted `#print axioms` on Key Acceptance Exports
-- ============================================================================

#print axioms InfoGeometry.Synthesis.CliffordCayleySp2ParaKahlerBridge.doubledComplexJ1_mul_flatG_ne
#print axioms InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge.unitaryConjErlangen20Datum
#print axioms InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge.unitaryConjIntertwiner
#print axioms InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge.form2_maurerCartan_flatness
#print axioms InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge.cayleyRotor_ncDerivation_maurerCartan_flatness
#print axioms InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge.frechetDerivation_two_maurerCartan_flatness
#print axioms InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge.matrix_form2_maurerCartan_flatness
#print axioms InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace.opSiegelDomain_B_isOpen
#print axioms InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace.sp2_B_preserves_operatorSiegelDomain
#print axioms InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace.sp2_B_mobius_continuousOn
#print axioms InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace.unitaryHomogeneousSpace_B_topologicalAction
#print axioms InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle.jConjStarAlgEquiv
#print axioms InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle.jConj_commutant_iff
#print axioms InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle.connesCocycle_inv
#print axioms InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle.cocycleTwist_connesCocycle_inv
#print axioms InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle.isKMSEntirePair_invariant_of_bounded_entire
#print axioms InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan.banachForm_d_sq_eq_zero
#print axioms InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan.mcOneForm_maurerCartan_eq
#print axioms InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan.sp2_mcOneForm_maurerCartan_eq
#print axioms InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan.fderiv_grassmannOrbit_mem_peirceOffDiag
#print axioms InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan.Mat2.norm_mul_le'
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.sp2SymPairFunctor
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.sp2HomSpaceFunctor
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.cstarPeirceHomSpaceFunctor
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.cstarPeirceSymPairFunctor
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.cstarPeirceSymPair_comp_erlangen_iso
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.cstarPeirceCoreAlgebraFunctor
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.cstarProjectionHom_map_peirceExpCP
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.hilbert_peirceExpCP_mem_peirceVonNeumann
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.sp2ParaKahlerLieKKSFunctor
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.sp2ParaKahlerToNoetherFunctor
#print axioms InfoGeometry.Synthesis.ErlangenOperatorModularFunctors.witnessSp2ParaKahlerObj
#print axioms InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner.rhbSiegelPoint_opIm
#print axioms InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner.rhb_souriau_momentum_equivariant
#print axioms InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner.rhb_cayley_defect_equivariant
#print axioms InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge.rhb_paraKahler_symmetry_frechet_intertwiner
#print axioms InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge.rhb_grade0_pair_poincare_separation
#print axioms InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge.rhb_sp2_siegel_pg_souriau_intertwiner
#print axioms InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge.nambu4_pgTransform_defect_eq

end BlackBoxAcceptance
