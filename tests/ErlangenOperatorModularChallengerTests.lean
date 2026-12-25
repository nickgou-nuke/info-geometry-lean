/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
import InfoGeometry.Synthesis.CliffordCayleySp2ParaKahlerBridge
import InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge
import InfoGeometry.Synthesis.ErlangenOperatorModularFunctors
import InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
import InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle
import InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan
import InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner
import InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Gate 2 Adversarial Challenger & Regression Probes (R1–R5)

Independent empirical / adversarial challenge suite probing non-degeneracy,
non-commutativity, non-vacuity, and full axiom/safety closure across:
1. `CliffordCayleySp2ParaKahlerBridge`
2. `ErlangenModularWeilFrechetBridge`
3. `ErlangenOperatorModularFunctors`
4. `OperatorSiegelHomogeneousSpace`
5. `InfiniteModularTomitaCocycle`
6. `BanachFrechetMaurerCartan`
7. `RHBSp2SiegelIntertwiner`
8. `RHBToParaKahlerSp2SiegelBridge`
(plus `OperatorModularForms` and `OperatorModularParaKahlerBridge`).
-/

set_option autoImplicit false

open Lean Elab Command

-- ============================================================================
-- Section 1: Module-Wide Axiom, Unsafe & Partial Audit (All 10 Modules)
-- ============================================================================

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `«InfoGeometry».«Algebraic».«OperatorModularForms»,
    `«InfoGeometry».«Synthesis».«OperatorModularParaKahlerBridge»,
    `«InfoGeometry».«Synthesis».«CliffordCayleySp2ParaKahlerBridge»,
    `«InfoGeometry».«Synthesis».«ErlangenModularWeilFrechetBridge»,
    `«InfoGeometry».«Synthesis».«ErlangenOperatorModularFunctors»,
    `«InfoGeometry».«OperatorAlgebra».«OperatorSiegelHomogeneousSpace»,
    `«InfoGeometry».«OperatorAlgebra».«InfiniteModularTomitaCocycle»,
    `«InfoGeometry».«OperatorAlgebra».«BanachFrechetMaurerCartan»,
    `«InfoGeometry».«Nuclear».«RHBSp2SiegelIntertwiner»,
    `«InfoGeometry».«Synthesis».«RHBToParaKahlerSp2SiegelBridge»
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Target module not imported: {target}"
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
      throwError "Unsafe or partial declaration in target module: {name}"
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
    logInfo m!"CHALLENGER_AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "No declarations audited in target module: {target}"
  if count == 0 then throwError "No declarations audited"
  logInfo m!"CHALLENGER_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"
  logInfo m!"CHALLENGER_AUDIT_TOTAL_DECLS: {count}"

namespace InfoGeometry.Tests.Challenger

open scoped BigOperators Matrix CStarAlgebra InnerProductSpace Matrix.Norms.Operator
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Algebraic.PeircePotapovGinzburg
open InfoGeometry.Algebraic.SouriauPeirce
open InfoGeometry.Algebraic.CStarPeirceVN
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
open InfoGeometry.Synthesis.CliffordCayleySp2ParaKahlerBridge
open InfoGeometry.Synthesis.ErlangenModularWeilFrechetBridge
open InfoGeometry.Synthesis.ErlangenOperatorModularFunctors
open InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
open InfoGeometry.Synthesis.Erlangen2FunctorOntology
open InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
open InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
open InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
open InfoGeometry.OperatorAlgebra.InfiniteModularTomitaCocycle
open InfoGeometry.OperatorAlgebra.BanachFrechetMaurerCartan
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Optics.OperatorDerivationForms
open InfoGeometry.NCG.Calculus
open InfoGeometry.Clifford.CliffordPQCayleyRotor
open InfoGeometry.Krein.DoubleRealKreinGrading
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Nuclear.RHBSp2SiegelIntertwiner
open InfoGeometry.Synthesis.RHBToParaKahlerSp2SiegelBridge
open InfoGeometry.SuperGrassmannian.SuperPoincareSubalgebraObservables
open InfoGeometry.Thermodynamics.NuclearBlockNambuTripotentFlow
open InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
open InfoGeometry.Thermo.RealMatrixGibbs
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

-- ============================================================================
-- Section 2: `BanachFrechetMaurerCartan` Non-Degradable & Submultiplicativity Probes
-- ============================================================================

section BanachMaurerCartanProbes

/-- Probe 1a: `Mat2 ℂ` is genuinely non-abelian, satisfies `‖M₁ * M₂‖ ≤ ‖M₁‖ * ‖M₂‖`,
    and exposes the exact `Prod` sup-norm failure counterexample (`supNorm (M₁ * M₂) = 2 > 1 * 1`). -/
theorem probe_mat2C_noncomm_and_submultiplicative_vs_supNorm :
    let M₁ : Mat2 ℂ := ⟨1, 1, 0, 1⟩
    let M₂ : Mat2 ℂ := ⟨1, 0, 1, 1⟩
    let supNorm (M : Mat2 ℂ) : ℝ := max (max ‖M.a‖ ‖M.b‖) (max ‖M.c‖ ‖M.d‖)
    M₁ * M₂ ≠ M₂ * M₁ ∧
    ‖M₁ * M₂‖ ≤ ‖M₁‖ * ‖M₂‖ ∧
    ‖M₁ * M₂‖ = 5 ∧ ‖M₁‖ * ‖M₂‖ = 9 ∧
    supNorm (M₁ * M₂) > supNorm M₁ * supNorm M₂ := by
  intro M₁ M₂ supNorm
  refine ⟨?_, norm_mul_le M₁ M₂, ?_, ?_, ?_⟩
  · intro h
    have ha : (M₁ * M₂).a = (M₂ * M₁).a := congrArg Mat2.a h
    simp only [M₁, M₂, Mat2.mul_a, mul_one, mul_zero, add_zero] at ha
    exact absurd ha (by norm_num)
  · change ‖(M₁ * M₂).a‖ + ‖(M₁ * M₂).b‖ + ‖(M₁ * M₂).c‖ + ‖(M₁ * M₂).d‖ = 5
    simp [M₁, M₂]
    norm_num
  · change (‖M₁.a‖ + ‖M₁.b‖ + ‖M₁.c‖ + ‖M₁.d‖) *
        (‖M₂.a‖ + ‖M₂.b‖ + ‖M₂.c‖ + ‖M₂.d‖) = 9
    simp [M₁, M₂]
    norm_num
  · have ha : (M₁ * M₂).a = (2 : ℂ) := by simp [M₁, M₂]; ring
    have hb : (M₁ * M₂).b = (1 : ℂ) := by simp [M₁, M₂]
    have hc : (M₁ * M₂).c = (1 : ℂ) := by simp [M₁, M₂]
    have hd : (M₁ * M₂).d = (1 : ℂ) := by simp [M₁, M₂]
    change max (max ‖(M₁ * M₂).a‖ ‖(M₁ * M₂).b‖) (max ‖(M₁ * M₂).c‖ ‖(M₁ * M₂).d‖) >
      max (max ‖M₁.a‖ ‖M₁.b‖) (max ‖M₁.c‖ ‖M₁.d‖) *
        max (max ‖M₂.a‖ ‖M₂.b‖) (max ‖M₂.c‖ ‖M₂.d‖)
    rw [ha, hb, hc, hd]
    have hnorm1 : ‖(1 : ℂ)‖ = 1 := norm_one
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := Complex.norm_two
    simp only [hnorm1, hnorm2]
    norm_num

/-- Probe 1b: On non-abelian `M₂(ℝ)`, `mcBracket (mcOneForm 1) (mcOneForm 1)` is non-zero
    on `![E₁₂, E₂₁]`, AND therefore `extDerivWithin mcOneForm U 1 ≠ 0` by `mcOneForm_maurerCartan_eq`.
    Proves `dθ + θ ∧ θ = 0` is NOT `0 + 0 = 0`. -/
theorem probe_mat2R_mcBracket_and_extDeriv_nonzero :
    let x : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := 1
    let E₁₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let E₂₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let U : Set (Matrix (Fin 2) (Fin 2) ℝ) := {y | IsUnit y}
    mcBracket (mcOneForm (x : Matrix (Fin 2) (Fin 2) ℝ))
      (mcOneForm (x : Matrix (Fin 2) (Fin 2) ℝ)) ![E₁₂, E₂₁] ≠ 0 ∧
    extDerivWithin (mcOneForm (A := Matrix (Fin 2) (Fin 2) ℝ)) U
      (x : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  intro x E₁₂ E₂₁ U
  have hx1 : Ring.inverse (x : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    change Ring.inverse (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1
    exact Ring.inverse_one _
  have hBr : mcBracket (mcOneForm (x : Matrix (Fin 2) (Fin 2) ℝ))
      (mcOneForm (x : Matrix (Fin 2) (Fin 2) ℝ)) ![E₁₂, E₂₁] ≠ 0 := by
    rw [mcBracket_apply_vec]
    simp only [mcOneForm_apply, hx1, Matrix.cons_val_zero, one_mul]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    simp [E₁₂, E₂₁] at h00
  refine ⟨hBr, ?_⟩
  intro hd
  have hMC := mcOneForm_maurerCartan_eq x
  change extDerivWithin (mcOneForm (A := Matrix (Fin 2) (Fin 2) ℝ)) U
      (x : Matrix (Fin 2) (Fin 2) ℝ) +
    mcBracket (mcOneForm (x : Matrix (Fin 2) (Fin 2) ℝ))
      (mcOneForm (x : Matrix (Fin 2) (Fin 2) ℝ)) = 0 at hMC
  rw [hd, zero_add] at hMC
  exact hBr (congrArg (fun ω => ω ![E₁₂, E₂₁]) hMC)

/-- Probe 1c: On non-identity `Sp2` element `g = sp2S * sp2T : Sp2 (Matrix (Fin 1) (Fin 1) ℝ)`
    inside `(Mat2 (Matrix (Fin 1) (Fin 1) ℝ))ˣ`, BOTH `mcBracket (mcOneForm _) (mcOneForm _)`
    and `extDerivWithin mcOneForm U _` are strictly non-zero, while summing to `0`. -/
theorem probe_sp2_mcOneForm_nonzero_terms :
    let g : Sp2 (Matrix (Fin 1) (Fin 1) ℝ) := sp2S * sp2T
    let u := sp2ToMat2Unit g
    let U : Set (Mat2 (Matrix (Fin 1) (Fin 1) ℝ)) := {M | IsUnit M}
    let V₁ : Mat2 (Matrix (Fin 1) (Fin 1) ℝ) := ⟨0, 1, 0, 0⟩
    let V₂ : Mat2 (Matrix (Fin 1) (Fin 1) ℝ) := ⟨0, 0, 1, 0⟩
    (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)) ≠ 1 ∧
    mcBracket (mcOneForm (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)))
      (mcOneForm (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ))) ![V₁, V₂] ≠ 0 ∧
    extDerivWithin (mcOneForm (A := Mat2 (Matrix (Fin 1) (Fin 1) ℝ))) U
      (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)) ≠ 0 ∧
    extDerivWithin (mcOneForm (A := Mat2 (Matrix (Fin 1) (Fin 1) ℝ))) U
        (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)) +
      mcBracket (mcOneForm (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)))
        (mcOneForm (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ))) = 0 := by
  intro g u U V₁ V₂
  have hne1 : (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)) ≠ 1 := by
    intro h
    have hb := congrArg Mat2.b h
    have hb00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hb
    change (sp2S.a * sp2T.b + sp2S.b * sp2T.d) 0 0 = (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 at hb00
    simp [sp2S, sp2T] at hb00
  have hBr : mcBracket (mcOneForm (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)))
      (mcOneForm (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ))) ![V₁, V₂] ≠ 0 := by
    rw [mcBracket_apply_vec]
    simp only [mcOneForm_apply, Matrix.cons_val_zero, Ring.inverse_unit]
    intro h
    have hInv : (↑u⁻¹ : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)) = sp2ToMat2 (g⁻¹) := rfl
    have hga : (g⁻¹).a = !![(1 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j
      change (g.d)ᴴ 0 0 = 1
      change (sp2S.c * sp2T.b + sp2S.d * sp2T.d) 0 0 = 1
      simp [sp2S, sp2T]
    have hgb : (g⁻¹).b = !![(1 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j
      change -((g.b)ᴴ 0 0) = 1
      change -((sp2S.a * sp2T.b + sp2S.b * sp2T.d) 0 0) = 1
      simp [sp2S, sp2T]
    have hgc : (g⁻¹).c = !![(-1 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j
      change -((g.c)ᴴ 0 0) = -1
      change -((sp2S.c * sp2T.a + sp2S.d * sp2T.c) 0 0) = -1
      simp [sp2S, sp2T]
    have hgd : (g⁻¹).d = !![(0 : ℝ)] := by
      ext i j; fin_cases i; fin_cases j
      change (g.a)ᴴ 0 0 = 0
      change (sp2S.a * sp2T.a + sp2S.b * sp2T.c) 0 0 = 0
      simp [sp2S, sp2T]
    have hInvVal : (↑u⁻¹ : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)) =
        ⟨!![(1 : ℝ)], !![(1 : ℝ)], !![(-1 : ℝ)], !![(0 : ℝ)]⟩ := by
      rw [hInv]
      exact Mat2.ext hga hgb hgc hgd
    rw [hInvVal] at h
    have hb00 := congrArg (fun M : Mat2 (Matrix (Fin 1) (Fin 1) ℝ) => M.b 0 0) h
    simp [V₁, V₂] at hb00
  refine ⟨hne1, hBr, ?_, sp2_mcOneForm_maurerCartan_eq g⟩
  intro hd
  have hMC := sp2_mcOneForm_maurerCartan_eq g
  change extDerivWithin (mcOneForm (A := Mat2 (Matrix (Fin 1) (Fin 1) ℝ))) U
      (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)) +
    mcBracket (mcOneForm (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ)))
      (mcOneForm (u : Mat2 (Matrix (Fin 1) (Fin 1) ℝ))) = 0 at hMC
  rw [hd, zero_add] at hMC
  exact hBr (congrArg (fun ω => ω ![V₁, V₂]) hMC)

/-- Probe 1d: Non-trivial Grassmannian off-diagonal Peirce tangent (`T ≠ 0`, `Q * T * Q = 0`,
    `(1 - Q) * T * (1 - Q) = 0`). -/
theorem probe_grassmannOrbit_nonzero_offDiag_tangent :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
      ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    let v : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let Q := grassmannOrbit P (u : Matrix (Fin 2) (Fin 2) ℝ)
    let T := fderiv ℝ (grassmannOrbit P) (u : Matrix (Fin 2) (Fin 2) ℝ) v
    T ≠ 0 ∧ T = Q * T * (1 - Q) + (1 - Q) * T * Q ∧ Q * T * Q = 0 ∧ (1 - Q) * T * (1 - Q) = 0 := by
  intro P u v Q T
  have hP : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hOff := fderiv_grassmannOrbit_mem_peirceOffDiag P hP u v
  refine ⟨?_, hOff.1, hOff.2.1, hOff.2.2⟩
  intro hT
  have hEq := fderiv_grassmannOrbit_eq_commutator P u v
  change T = (v * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) * Q -
    Q * (v * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) at hEq
  rw [hT] at hEq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hEq.symm
  simp [Q, grassmannOrbit_unit, P, u, v] at h00

end BanachMaurerCartanProbes

-- ============================================================================
-- Section 3: `ErlangenOperatorModularFunctors` Non-Degeneracy Probes
-- ============================================================================

section ErlangenFunctorsProbes

private def challMat4J : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

private def challMat4K : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

private def challMat4X : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

private def challMat4Y : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0]

/-- Probe 2a: `witnessSp2ParaKahlerObj` exhibits genuine non-zero Lie bracket `⁅A, B⁆ ≠ 0`
    AND `sp2ParaKahlerToCompatibleKKSFunctor.obj witnessSp2ParaKahlerObj` has a genuinely
    non-zero `kksForm` / `paraBerryTwoForm` (`h_compat` is NOT `0 = 0`)! -/
theorem probe_sp2ParaKahlerObj_nondegenerate_bracket_and_h_compat :
    let X := witnessSp2ParaKahlerObj
    let P := sp2ParaKahlerLieKKSFunctor.obj X
    let C := sp2ParaKahlerToCompatibleKKSFunctor.obj X
    (∃ A B : P.Obs, ⁅A, B⁆ ≠ 0) ∧
    (∃ A' B' : P.Obs,
      SouriauKKS.kksForm C.μ A' B' ≠ 0 ∧
      SouriauKKS.kksForm C.μ A' B' = C.paraDatum.paraBerryTwoForm (C.solderMap A') (C.solderMap B')) := by
  intro X P C
  refine ⟨X.noncomm_obs, ?_⟩
  have hXJ_eq : X.J = challMat4J := rfl
  have hXK_eq : X.K = challMat4K := rfl
  have hXH_eq : X.H.1 = challMat4K := rfl
  have hJX : Commute X.J challMat4X := by
    change Commute challMat4J challMat4X
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [challMat4J, challMat4X, Matrix.mul_apply, Fin.sum_univ_four]
  have hJY : Commute X.J challMat4Y := by
    change Commute challMat4J challMat4Y
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [challMat4J, challMat4Y, Matrix.mul_apply, Fin.sum_univ_four]
  have hXsa : star challMat4X = challMat4X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [challMat4X, Matrix.star_apply]
  have hYsa : star challMat4Y = challMat4Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [challMat4Y, Matrix.star_apply]
  let A' : P.Obs := ⟨challMat4X, (mem_observables_iff X.J challMat4X).mpr ⟨hXsa, hJX⟩⟩
  let B' : P.Obs := ⟨challMat4Y, (mem_observables_iff X.J challMat4Y).mpr ⟨hYsa, hJY⟩⟩
  refine ⟨A', B', ?_, C.h_compat A' B'⟩
  have hBr : (@Bracket.bracket P.Obs P.Obs _ A' B').1 = (-2 : ℝ) • X.K := by
    change phaseBracket X.J challMat4X challMat4Y = (-2 : ℝ) • X.K
    change phaseBracket challMat4J challMat4X challMat4Y = (-2 : ℝ) • challMat4K
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseBracket, challMat4J, challMat4K, challMat4X, challMat4Y, one_add_one_eq_two]
  have hKKS : SouriauKKS.kksForm C.μ A' B' =
      (-2 : ℝ) * gibbsObservableState X.K X.J X.H := by
    change gibbsObservableState X.K X.J (@Bracket.bracket P.Obs P.Obs _ A' B') = _
    change _root_.InfoGeometry.Thermo.RealMatrixGibbs.expectation X.K
        (@Bracket.bracket P.Obs P.Obs _ A' B').1 =
      (-2 : ℝ) * _root_.InfoGeometry.Thermo.RealMatrixGibbs.expectation X.K X.H.1
    rw [hBr, _root_.InfoGeometry.Thermo.RealMatrixGibbs.expectation,
      _root_.InfoGeometry.Thermo.RealMatrixGibbs.expectation, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, show (X.H : Matrix (Fin X.m) (Fin X.m) ℝ) = X.K from rfl]
  rw [hKKS]
  have hH_ne : gibbsObservableState X.K X.J X.H ≠ 0 := by
    intro h0
    let d : Fin 4 → ℝ := ![1, 1, -1, -1]
    have hK_diag : X.K = Matrix.diagonal d := by
      rw [hXK_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [challMat4K, d]
    have hExp : NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.exp (d i)) := by
      ext i j
      let evalIJ : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M => M i j
            map_add' := fun M N => rfl
            map_smul' := fun r M => rfl }
      have hEval : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, evalIJ M = M i j := fun _ => rfl
      have hSumm : Summable (fun k : ℕ => ((k.factorial : ℝ)⁻¹) • (Matrix.diagonal d) ^ k) :=
        NormedSpace.expSeries_summable' (𝕂 := ℝ) (Matrix.diagonal d)
      change evalIJ (NormedSpace.exp (Matrix.diagonal d)) = _
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), evalIJ.map_tsum hSumm]
      simp_rw [hEval, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_pow, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
        simp [smul_eq_mul]
      · simp [hij]
    have hNum : Matrix.trace (NormedSpace.exp X.K * X.H.1) =
        2 * Real.exp 1 - 2 * Real.exp (-1) := by
      have hHK : X.H.1 = Matrix.diagonal d := by
        rw [hXH_eq, ← hXK_eq]; exact hK_diag
      have hExpK : NormedSpace.exp X.K = Matrix.diagonal (fun i => Real.exp (d i)) := by
        rw [hK_diag]; exact hExp
      rw [hExpK, hHK]
      change Matrix.trace ((Matrix.diagonal (fun i => Real.exp (d i))) * Matrix.diagonal d) = _
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_four]
      simp [d]
      ring
    have hZ_pos : 0 < partition X.K := partition_pos X.K X.hK
    change _root_.InfoGeometry.Thermo.RealMatrixGibbs.expectation X.K X.H.1 = 0 at h0
    rw [_root_.InfoGeometry.Thermo.RealMatrixGibbs.expectation, density, smul_mul_assoc,
      Matrix.trace_smul, smul_eq_mul, hNum] at h0
    have hExpNe : 2 * Real.exp 1 - 2 * Real.exp (-1) ≠ 0 := by
      have hlt : Real.exp (-1 : ℝ) < Real.exp (1 : ℝ) := Real.exp_strictMono (by norm_num)
      linarith
    have hInvNe : (partition X.K)⁻¹ ≠ 0 := inv_ne_zero hZ_pos.ne'
    exact absurd h0 (mul_ne_zero hInvNe hExpNe)
  exact mul_ne_zero (by norm_num) hH_ne

/-- Probe 2b: Non-trivial `sp2CartanAut` and non-trivial `cstarPeirceCoreAlgebraFunctor`
    on `M₂(ℂ)` with `P = diag(1, 0)` (`P ≠ 0`, `P ≠ 1`). -/
theorem probe_sp2CartanAut_and_coreAlgebra_nontrivial :
    let g : Sp2 (Matrix (Fin 1) (Fin 1) ℝ) := sp2T
    sp2CartanAut (Matrix (Fin 1) (Fin 1) ℝ) g ≠ g ∧
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    IsStarProjection P ∧ P ≠ 0 ∧ P ≠ 1 := by
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  · intro h
    have hb := congrArg Sp2.b h
    have hb00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hb
    change -(1 : ℝ) = 1 at hb00
    norm_num at hb00
  · change !![(1 : ℂ), 0; 0, 0] * !![(1 : ℂ), 0; 0, 0] = !![(1 : ℂ), 0; 0, 0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · change star !![(1 : ℂ), 0; 0, 0] = !![(1 : ℂ), 0; 0, 0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · intro h; have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h; simp at h00
  · intro h; have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h; simp at h11

end ErlangenFunctorsProbes

-- ============================================================================
-- Section 4: `InfiniteModularTomitaCocycle` Antilinearity & Tomita Transport
-- ============================================================================

section TomitaAntilinearityProbes

abbrev Hilb2 := EuclideanSpace ℂ (Fin 2)

/-- Coordinate-wise complex conjugation as a `ModularConjugation` on `H = ℂ²`. -/
noncomputable def hilb2Conj : ModularConjugation Hilb2 where
  toLinearIsometry :=
    { toFun := fun x => (WithLp.equiv 2 (Fin 2 → ℂ)).symm (fun i => star (x i))
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp
      norm_map' := fun x => by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp }
  involutive := fun x => by ext i; simp

/-- Probe 3a: Strict `ℂ`-antilinearity of `jConjStarAlgEquiv`:
    `jConj J (I • 1) = -I • 1` and `jConjStarAlgEquiv J (I • 1) ≠ I • jConjStarAlgEquiv J 1`
    for any nontrivial Hilbert space `H` (and concretely `Hilb2 = ℂ²`). -/
theorem probe_jConjStarAlgEquiv_antilinear
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (J : ModularConjugation H) :
    jConj J (Complex.I • (1 : H →L[ℂ] H)) = -Complex.I • (1 : H →L[ℂ] H) ∧
    jConjStarAlgEquiv J (Complex.I • (1 : H →L[ℂ] H)) ≠
      Complex.I • jConjStarAlgEquiv J (1 : H →L[ℂ] H) := by
  have hAnti : jConj J (Complex.I • (1 : H →L[ℂ] H)) = -Complex.I • (1 : H →L[ℂ] H) := by
    rw [jConj_smul_conj, jConj_one, Complex.star_def, Complex.conj_I]
  refine ⟨hAnti, ?_⟩
  intro hEq
  change jConj J (Complex.I • (1 : H →L[ℂ] H)) = Complex.I • jConj J (1 : H →L[ℂ] H) at hEq
  rw [hAnti, jConj_one] at hEq
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hvEq := congrArg (fun T : H →L[ℂ] H => T v) hEq
  simp only [smul_apply, one_apply_eq_self, neg_smul] at hvEq
  have h2I : (2 * Complex.I) • v = 0 := by
    calc (2 * Complex.I) • v = Complex.I • v - (-(Complex.I • v)) := by
          rw [sub_neg_eq_add, ← two_smul ℂ (Complex.I • v), smul_smul, mul_comm]
      _ = 0 := sub_eq_zero.mpr hvEq.symm
  rcases smul_eq_zero.mp h2I with hZero | hvZero
  · exact Complex.I_ne_zero ((mul_eq_zero.mp hZero).resolve_left (by norm_num))
  · exact hv hvZero

/-- Projection onto the first coordinate in `Hilb2 = EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def hilb2P0 : Hilb2 →L[ℂ] Hilb2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![x 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private lemma hilb2P0_isStarProj : IsStarProjection hilb2P0 := by
  refine ⟨?_, ?_⟩
  · change hilb2P0 * hilb2P0 = hilb2P0
    ext x i; fin_cases i <;> simp [hilb2P0]
  · change star hilb2P0 = hilb2P0
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    simp [PiLp.inner_apply, hilb2P0, Fin.sum_univ_two]

private lemma jConj_hilb2P0 : jConj hilb2Conj hilb2P0 = hilb2P0 := by
  ext x i
  fin_cases i <;> simp [jConj, hilb2P0, hilb2Conj]

/-- Probe 3b: Non-trivial Tomita commutant transport on `H = ℂ²` (`Hilb2`) for the
    non-scalar von Neumann algebra `M := peirceBicommutant hilb2P0 hilb2P0_isStarProj`,
    with explicit `x = I • hilb2P0 ∈ M`, `jConj hilb2Conj x ≠ x`,
    `jConj hilb2Conj x ∈ M.commutant`, and `jConj hilb2Conj (jConj hilb2Conj x) ∈ M.commutant.commutant`. -/
theorem probe_hilb2_tomita_commutant_transport :
    let M : VonNeumannAlgebra Hilb2 := peirceBicommutant hilb2P0 hilb2P0_isStarProj
    let x : Hilb2 →L[ℂ] Hilb2 := Complex.I • hilb2P0
    x ∈ M ∧
    jConj hilb2Conj x ≠ x ∧
    jConj hilb2Conj x ∈ M.commutant ∧
    jConj hilb2Conj (jConj hilb2Conj x) ∈ M.commutant.commutant := by
  intro M x
  have hTomita : ∀ y : Hilb2 →L[ℂ] Hilb2, y ∈ M ↔ jConj hilb2Conj y ∈ M.commutant := by
    intro y
    have hMcomm : M.commutant = peirceVonNeumann hilb2P0 hilb2P0_isStarProj :=
      VonNeumannAlgebra.commutant_commutant _
    rw [hMcomm, mem_peirceBicommutant_iff, mem_peirceVonNeumann_iff]
    constructor
    · rintro ⟨a, b, rfl⟩
      rw [jConj_add, jConj_smul_conj, jConj_smul_conj, jConj_hilb2P0]
      have hComp : jConj hilb2Conj (complementIdempotent hilb2P0) = complementIdempotent hilb2P0 := by
        ext z i
        fin_cases i <;> simp [jConj, hilb2P0, hilb2Conj, complementIdempotent]
      change hilb2P0 * (star a • hilb2P0 + star b • jConj hilb2Conj (complementIdempotent hilb2P0)) =
        (star a • hilb2P0 + star b • jConj hilb2Conj (complementIdempotent hilb2P0)) * hilb2P0
      rw [hComp]
      unfold complementIdempotent
      have hP2 : hilb2P0 * hilb2P0 = hilb2P0 := hilb2P0_isStarProj.isIdempotentElem.eq
      calc hilb2P0 * (star a • hilb2P0 + star b • (1 - hilb2P0))
          = star a • hilb2P0 := by
              rw [mul_add, mul_smul_comm, mul_smul_comm, hP2, mul_sub,
                mul_one, hP2, sub_self, smul_zero, add_zero]
        _ = (star a • hilb2P0 + star b • (1 - hilb2P0)) * hilb2P0 := by
              rw [add_mul, smul_mul_assoc, smul_mul_assoc, hP2, sub_mul,
                one_mul, hP2, sub_self, smul_zero, add_zero]
    · intro hComm
      have hPComm : hilb2P0 * y = y * hilb2P0 := by
        have hy' := congrArg (jConj hilb2Conj) (by
          calc hilb2P0 * jConj hilb2Conj y = jConj hilb2Conj y * hilb2P0 := hComm)
        rw [jConj_mul, jConj_mul, jConj_hilb2P0, jConj_involutive] at hy'
        exact hy'
      let e0 : Hilb2 := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 0]
      let e1 : Hilb2 := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1]
      refine ⟨(y e0) 0, (y e1) 1, ?_⟩
      ext v i
      have hv0 : hilb2P0 (y e0) = y (hilb2P0 e0) :=
        congrArg (fun T : Hilb2 →L[ℂ] Hilb2 => T e0) hPComm
      have hv1 : hilb2P0 (y e1) = y (hilb2P0 e1) :=
        congrArg (fun T : Hilb2 →L[ℂ] Hilb2 => T e1) hPComm
      have he0 : hilb2P0 e0 = e0 := by ext j; fin_cases j <;> simp [hilb2P0, e0]
      have he1 : hilb2P0 e1 = 0 := by ext j; fin_cases j <;> simp [hilb2P0, e1]
      rw [he0] at hv0
      rw [he1, map_zero] at hv1
      have hy01 : (y e0) 1 = 0 := by
        have h1 := congrArg (fun w : Hilb2 => w 1) hv0
        simpa [hilb2P0] using h1.symm
      have hy10 : (y e1) 0 = 0 := by
        have h0 := congrArg (fun w : Hilb2 => w 0) hv1
        simpa [hilb2P0] using h0
      have hvDec : v = (v 0) • e0 + (v 1) • e1 := by
        ext j; fin_cases j <;> simp [e0, e1]
      conv_lhs => rw [hvDec, map_add, map_smul, map_smul]
      have hy01' : (y !₂[1, 0]).ofLp 1 = 0 := hy01
      have hy10' : (y !₂[0, 1]).ofLp 0 = 0 := hy10
      fin_cases i
      · simp [hilb2P0, complementIdempotent, e0, e1, hy10']; ring
      · simp [hilb2P0, complementIdempotent, e0, e1, hy01']; ring
  have hxM : x ∈ M := by
    rw [mem_peirceBicommutant_iff]
    exact ⟨Complex.I, 0, by simp [x]⟩
  have hne : jConj hilb2Conj x ≠ x := by
    intro hEq
    have hL : jConj hilb2Conj x = -Complex.I • hilb2P0 := by
      dsimp [x]
      rw [jConj_smul_conj, jConj_hilb2P0, Complex.star_def, Complex.conj_I]
    rw [hL] at hEq
    let e0 : Hilb2 := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 0]
    have h0 := congrArg (fun T : Hilb2 →L[ℂ] Hilb2 => (T e0) 0) hEq
    simp [x, hilb2P0, e0] at h0
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h0
    exact Complex.I_ne_zero ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hComm : jConj hilb2Conj x ∈ M.commutant := jConj_maps_into_commutant hilb2Conj M hTomita hxM
  have hBi : jConj hilb2Conj (jConj hilb2Conj x) ∈ M.commutant.commutant :=
    jConj_commutant_mem_bicommutant hilb2Conj M hTomita hComm
  exact ⟨hxM, hne, hComm, hBi⟩

end TomitaAntilinearityProbes

-- ============================================================================
-- Section 5: `RHBToParaKahlerSp2SiegelBridge` & `RHBSp2SiegelIntertwiner` Probes
-- ============================================================================

section RHBProbes

/-- Probe 4a: Strict separation of `gradeP2Witness ≠ 0`, `tripotentEmbed_ne_gradeP2Witness`,
    and `currentRHB_translations_unavailable` (`P0..P3 = none`). -/
theorem probe_rhb_grade_and_poincare_separation (D : CurrentRHBReadoutData) :
    let m := NambuIdx (BlockIdx Unit (fun _ => Fin 1))
    let h_re : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ => !![1]
    let h_im : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
    let Δ_re : Matrix (BlockIdx Unit (fun _ => Fin 1)) (BlockIdx Unit (fun _ => Fin 1)) ℝ := 0
    let Δ_im : Matrix (BlockIdx Unit (fun _ => Fin 1)) (BlockIdx Unit (fun _ => Fin 1)) ℝ := 0
    let H_rep := rhbRep h_re h_im Δ_re Δ_im
    (gradeP2Witness m ≠ 0) ∧
    (H_rep ≠ gradeP2Witness m) ∧
    (currentRHBGeneratorReadout D .P0 = none ∧
      currentRHBGeneratorReadout D .P1 = none ∧
      currentRHBGeneratorReadout D .P2 = none ∧
      currentRHBGeneratorReadout D .P3 = none) := by
  intro m h_re h_im Δ_re Δ_im H_rep
  have hSep := rhb_grade0_pair_poincare_separation h_re h_im Δ_re Δ_im D
  exact ⟨hSep.2.1.2.1, hSep.2.1.2.2.2, hSep.2.2.2.1⟩

private noncomputable def probeRHB_e : BlockIdx Unit (fun _ => Fin 1) ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨(), 0⟩
  left_inv p := by rcases p with ⟨⟨⟩, i⟩; fin_cases i; rfl
  right_inv i := by fin_cases i; rfl

/-- Probe 4b: Concrete non-trivial `Sp2` / `pgTransform_defect_eq` / `cayley_mobius_defect_eq`
    instantiation of `rhb_sp2_siegel_pg_souriau_intertwiner` with NON-ZERO defects! -/
theorem probe_rhb_sp2_pg_cayley_nontrivial_witness :
    let h_re : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ => !![1]
    let h_im : Unit → Matrix (Fin 1) (Fin 1) ℝ := fun _ => 0
    let Δ_re : Matrix (BlockIdx Unit (fun _ => Fin 1)) (BlockIdx Unit (fun _ => Fin 1)) ℝ := 0
    let Δ_im : Matrix (BlockIdx Unit (fun _ => Fin 1)) (BlockIdx Unit (fun _ => Fin 1)) ℝ := 0
    let k : Fin 2 → ℝ := ![0, 1]
    let R := rhbSouriauNambuDatum probeRHB_e h_re h_im
      (fun ⟨⟩ => by ext i j; fin_cases i; fin_cases j; simp [h_re])
      (fun ⟨⟩ => by simp [h_im])
      Δ_re Δ_im (by simp [Δ_re]) (by simp [Δ_im]) k
    let Z_RHB := rhbSiegelPoint R
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, (-1 : ℂ)]
    let g : Sp2 (Matrix (Fin 2) (Fin 2) ℂ) := rhbPairingSp2 B
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.star_apply])
    let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
    let W_mob := Sp2.mobius g Z_RHB u
    let g_scat : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, (1 : ℂ)]
    let u_pg : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := 1
    (W_mob ≠ Z_RHB) ∧
    (1 - star (pgTransform (nambuParticleProjC 1) g_scat u_pg) *
      pgTransform (nambuParticleProjC 1) g_scat u_pg ≠ 0) ∧
    (∃ v : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (v : Matrix (Fin 2) (Fin 2) ℂ) = W_mob + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      let W_cayley := (W_mob - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (↑v⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)
      1 - star W_cayley * W_cayley ≠ 0 ∧
      1 - star W_cayley * W_cayley =
        (4 * (R.β : ℂ)) • (star (↑(v * u)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) *
          (↑(v * u)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ))) := by
  intro h_re h_im Δ_re Δ_im k R Z_RHB B g u W_mob g_scat u_pg
  have hZR : Z_RHB = Matrix.diagonal ![(1 : ℂ) + Complex.I * (R.β : ℂ),
      (-1 : ℂ) + Complex.I * (R.β : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z_RHB, rhbSiegelPoint, R, rhbSouriauNambuDatum, rhbComplexHamiltonian,
        nambuFinEquiv, probeRHB_e, sumFinEquivTwoMul, finSumFinEquiv, Fin.addCases,
        nambuRe, nambuIm, blockDirectSum, h_re, h_im, Δ_re, Δ_im]
  have hWmob : W_mob = Z_RHB + B := by
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ) * Z_RHB + B) * (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Z_RHB + B
    simp
  have hWmob_ne : W_mob ≠ Z_RHB := by
    rw [hWmob]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp [B] at h00
  have hu_pg : (u_pg : Matrix (Fin 2) (Fin 2) ℂ) =
      complementIdempotent (nambuParticleProjC 1) * g_scat + nambuParticleProjC 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u_pg, complementIdempotent, nambuParticleProjC, sumFinEquivTwoMul,
        finSumFinEquiv, Fin.addCases, g_scat, Matrix.mul_apply, Fin.sum_univ_two]
  have hpg_ne : 1 - star (pgTransform (nambuParticleProjC 1) g_scat u_pg) *
      pgTransform (nambuParticleProjC 1) g_scat u_pg ≠ 0 := by
    rw [pgTransform_defect_eq (nambuParticleProjC 1) g_scat (nambuParticleProjC_isStarProjection 1)
      u_pg hu_pg]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    have hCartan : cartanInvolution (nambuParticleProjC 1) = !![(1 : ℂ), 0; 0, (-1 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [cartanInvolution, complementIdempotent, nambuParticleProjC, sumFinEquivTwoMul,
          finSumFinEquiv, Fin.addCases]
    rw [hCartan] at h00
    have hstar2 : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofReal 2
    simp [u_pg, g_scat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hstar2] at h00
    norm_num at h00
  have hβ_pos : (0 : ℝ) < R.β := R.β_pos
  have hz0 : (2 : ℂ) + Complex.I * ((R.β : ℂ) + 1) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [Complex.add_im, Complex.mul_im] at him
    linarith
  have hz1 : (-2 : ℂ) + Complex.I * ((R.β : ℂ) + 1) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [Complex.add_im, Complex.mul_im] at him
    linarith
  let vDiag : Fin 2 → ℂ :=
    ![(2 : ℂ) + Complex.I * ((R.β : ℂ) + 1), (-2 : ℂ) + Complex.I * ((R.β : ℂ) + 1)]
  let v : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨Matrix.diagonal vDiag, Matrix.diagonal (fun i => (vDiag i)⁻¹),
      by
        rw [Matrix.diagonal_mul_diagonal]
        have hfun : (fun i => vDiag i * (vDiag i)⁻¹) = fun _ => (1 : ℂ) := funext fun i => by
          fin_cases i
          · exact mul_inv_cancel₀ hz0
          · exact mul_inv_cancel₀ hz1
        rw [hfun, Matrix.diagonal_one],
      by
        rw [Matrix.diagonal_mul_diagonal]
        have hfun : (fun i => (vDiag i)⁻¹ * vDiag i) = fun _ => (1 : ℂ) := funext fun i => by
          fin_cases i
          · exact inv_mul_cancel₀ hz0
          · exact inv_mul_cancel₀ hz1
        rw [hfun, Matrix.diagonal_one]⟩
  have hv_eq : (v : Matrix (Fin 2) (Fin 2) ℂ) = W_mob + Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hWmob, hZR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v, vDiag, B] <;> ring
  have hju : Sp2.j g Z_RHB = u := by
    change 0 * Z_RHB + 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    simp
  have hEnd := rhb_sp2_siegel_pg_souriau_intertwiner (m := 1) probeRHB_e h_re h_im
    (fun ⟨⟩ => by ext i j; fin_cases i; fin_cases j; simp [h_re])
    (fun ⟨⟩ => by simp [h_im])
    Δ_re Δ_im (by simp [Δ_re]) (by simp [Δ_im]) k
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ => 0) (fun _ => 0)
    g u v hju hv_eq g_scat u_pg hu_pg
  refine ⟨hWmob_ne, hpg_ne, v, hv_eq, ?_, hEnd.2.2.1⟩
  rw [hEnd.2.2.1]
  intro h0
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h0
  have hv_inv : (↑(v * u)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun i => (vDiag i)⁻¹) := by
    have hvu : v * u = v := mul_one v
    rw [hvu]
    rfl
  rw [hv_inv] at h00
  simp [Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00
  rcases h00 with hβ0 | hinv
  · exact hβ_pos.ne' hβ0
  · exact hz0 hinv

end RHBProbes

-- ============================================================================
-- Section 6: `CliffordCayley`, `ErlangenModularWeilFrechet` & `OperatorSiegel`
-- ============================================================================

section CliffordForm2AndSiegelProbes

/-- Probe 5a: `doubledComplexJ1_mul_flatG_ne`. -/
theorem probe_doubledComplexJ1_mul_flatG_ne :
    doubledComplexJ 1 * (flatLegendreParaKahlerTriple 1).G ≠
      (flatLegendreParaKahlerTriple 1).G * doubledComplexJ 1 :=
  doubledComplexJ1_mul_flatG_ne

/-- A nonzero finite-dimensional Maurer–Cartan 2-form value on `M₂(ℂ)`.
    The value is computed from two distinct inner derivations and satisfies
    the two-direction structural equation. -/
theorem probe_matrix2C_maurerCartan_two_form_nontrivial :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
    let D : FrechetOperatorDerivation ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
      FrechetOperatorDerivation.ofInner X
    let E : FrechetOperatorDerivation ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
      FrechetOperatorDerivation.ofInner Y
    let R : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(3 / 5 : ℂ), (4 / 5 : ℂ); (-4 / 5 : ℂ), (3 / 5 : ℂ)]
    R ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
      maurerCartanFlatnessForm2 R D E ≠ 0 ∧
      maurerCartanFlatnessForm2 R D E =
        -(maurerCartanForm1 R D * maurerCartanForm1 R E -
          maurerCartanForm1 R E * maurerCartanForm1 R D) ∧
      maurerCartanFlatnessForm2 R D D = 0 := by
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
  have hce := matrix_form2_maurerCartan_flatness R hmem D E
  have hnonzero : maurerCartanFlatnessForm2 R D E ≠ 0 := by
    rw [hce, hθD, hθE]
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hdd : maurerCartanFlatnessForm2 R D D = 0 := by
    exact maurerCartanFlatnessForm2_diag_zero R D
  exact ⟨hmem, hnonzero, hce, hdd⟩

private noncomputable def probeCliffordQ : QuadraticForm ℝ (Fin 2 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![1, 1]

private noncomputable def probeCliffordDeriv : NCDerivation (CliffordAlgebra probeCliffordQ) where
  toLinearMap :=
    { toFun := fun Z =>
        CliffordAlgebra.ι probeCliffordQ ![1, 0] * Z -
          Z * CliffordAlgebra.ι probeCliffordQ ![1, 0]
      map_add' := fun X Y => by noncomm_ring
      map_smul' := fun r X => by
        change CliffordAlgebra.ι probeCliffordQ ![1, 0] * (r • X) -
            (r • X) * CliffordAlgebra.ι probeCliffordQ ![1, 0] =
          r • (CliffordAlgebra.ι probeCliffordQ ![1, 0] * X -
            X * CliffordAlgebra.ι probeCliffordQ ![1, 0])
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub] }
  leibniz' := fun X Y => by
    change CliffordAlgebra.ι probeCliffordQ ![1, 0] * (X * Y) -
        (X * Y) * CliffordAlgebra.ι probeCliffordQ ![1, 0] =
      (CliffordAlgebra.ι probeCliffordQ ![1, 0] * X -
          X * CliffordAlgebra.ι probeCliffordQ ![1, 0]) * Y +
        X * (CliffordAlgebra.ι probeCliffordQ ![1, 0] * Y -
          Y * CliffordAlgebra.ι probeCliffordQ ![1, 0])
    noncomm_ring

/-- Probe 5c: Non-trivial `cayleyRotor_ncDerivation_maurerCartan_flatness` over the
    Euclidean Clifford algebra `Cl(2, 0)` (`Q(v) = v₀² + v₁²`) with inner derivation `[ι e₀, ·]`
    and `B = ι e₀ * ι e₁`, proving `D R ≠ 0`, `star R * D R ≠ 0`, and full flatness! -/
theorem probe_cayleyRotor_form2_nontrivial :
    let Q := probeCliffordQ
    let e₀ : Fin 2 → ℝ := ![1, 0]
    let e₁ : Fin 2 → ℝ := ![0, 1]
    let B : CliffordAlgebra Q := CliffordAlgebra.ι Q e₀ * CliffordAlgebra.ι Q e₁
    let D := probeCliffordDeriv
    let R := cayleyRotor Q B
    D R ≠ 0 ∧ star R * D R ≠ 0 ∧
    (D (star R) = -(star R * D R * star R) ∧
      D (star R * D R) = D (star R) * D R + star R * D (D R) ∧
      D (star R * D R) + (star R * D R) ^ 2 = star R * D (D R)) := by
  intro Q e₀ e₁ B D R
  let A : CliffordAlgebra Q := CliffordAlgebra.ι Q e₀
  have hQ0 : Q e₀ = 1 := by
    simp [Q, probeCliffordQ, e₀, QuadraticMap.weightedSumSquares_apply]
  have hQ1 : Q e₁ = 1 := by
    simp [Q, probeCliffordQ, e₁, QuadraticMap.weightedSumSquares_apply]
  have hortho : Q.IsOrtho e₀ e₁ := by
    unfold QuadraticMap.IsOrtho
    have hsum : Q (e₀ + e₁) = 2 := by
      simp [Q, probeCliffordQ, e₀, e₁, QuadraticMap.weightedSumSquares_apply]; norm_num
    rw [hsum, hQ0, hQ1]; norm_num
  have hA2 : A * A = 1 := by
    dsimp [A]
    rw [CliffordAlgebra.ι_sq_scalar, hQ0, map_one]
  have hE12 : CliffordAlgebra.ι Q e₁ * CliffordAlgebra.ι Q e₁ = 1 := by
    rw [CliffordAlgebra.ι_sq_scalar, hQ1, map_one]
  have hanti : CliffordAlgebra.ι Q e₁ * A = -(A * CliffordAlgebra.ι Q e₁) := by
    simpa [A] using CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := Q) hortho.symm
  have hB2 : B * B = -1 := by
    calc B * B = A * (CliffordAlgebra.ι Q e₁ * A) * CliffordAlgebra.ι Q e₁ := by
          simp only [B, A, mul_assoc]
      _ = A * (-(A * CliffordAlgebra.ι Q e₁)) * CliffordAlgebra.ι Q e₁ := by rw [hanti]
      _ = -((A * A) * (CliffordAlgebra.ι Q e₁ * CliffordAlgebra.ι Q e₁)) := by noncomm_ring
      _ = -1 := by rw [hA2, hE12, one_mul]
  have hB_mem : B ∈ bivectorSubmodule Q := ortho_mul_mem_bivectorSubmodule Q hortho
  have hU_inv : (1 + B) * ((1 / 2 : ℝ) • (1 - B)) = 1 ∧
      ((1 / 2 : ℝ) • (1 - B)) * (1 + B) = 1 := by
    have htwo : (1 : CliffordAlgebra Q) - (-1) = (2 : ℝ) • (1 : CliffordAlgebra Q) := by
      rw [sub_neg_eq_add, show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    constructor
    · rw [Algebra.mul_smul_comm]
      calc (1 / 2 : ℝ) • ((1 + B) * (1 - B)) = (1 / 2 : ℝ) • (1 - B * B) := by noncomm_ring
        _ = (1 / 2 : ℝ) • ((2 : ℝ) • (1 : CliffordAlgebra Q)) := by rw [hB2, htwo]
        _ = 1 := by rw [smul_smul]; norm_num
    · rw [Algebra.smul_mul_assoc]
      calc (1 / 2 : ℝ) • ((1 - B) * (1 + B)) = (1 / 2 : ℝ) • (1 - B * B) := by noncomm_ring
        _ = (1 / 2 : ℝ) • ((2 : ℝ) • (1 : CliffordAlgebra Q)) := by rw [hB2, htwo]
        _ = 1 := by rw [smul_smul]; norm_num
  let u1B : (CliffordAlgebra Q)ˣ := ⟨1 + B, (1 / 2 : ℝ) • (1 - B), hU_inv.1, hU_inv.2⟩
  have hU : IsUnit (1 + B) := ⟨u1B, rfl⟩
  have hR_eq : R = -B := by
    dsimp [R, cayleyRotor]
    rw [show Ring.inverse (1 + B) = (↑u1B⁻¹ : CliffordAlgebra Q) from Ring.inverse_unit u1B]
    change (1 - B) * ((1 / 2 : ℝ) • (1 - B)) = -B
    rw [Algebra.mul_smul_comm]
    have hsq : (1 - B) * (1 - B) = (-2 : ℝ) • B := by
      calc (1 - B) * (1 - B) = 1 - 2 * B + B * B := by noncomm_ring
        _ = 1 - 2 * B + (-1) := by rw [hB2]
        _ = -(2 * B) := by noncomm_ring
        _ = (-2 : ℝ) • B := by
          rw [neg_smul, show (2 : ℝ) • B = 2 * B by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; rfl]
    rw [hsq, smul_smul]
    norm_num
  have hDR_eq : D R = (-2 : ℝ) • CliffordAlgebra.ι Q e₁ := by
    rw [hR_eq]
    have hAB : A * B = CliffordAlgebra.ι Q e₁ := by
      calc A * B = A * (A * CliffordAlgebra.ι Q e₁) := rfl
        _ = (A * A) * CliffordAlgebra.ι Q e₁ := by rw [mul_assoc]
        _ = CliffordAlgebra.ι Q e₁ := by rw [hA2, one_mul]
    have hBA : B * A = -CliffordAlgebra.ι Q e₁ := by
      calc B * A = A * (CliffordAlgebra.ι Q e₁ * A) := by
            change (A * CliffordAlgebra.ι Q e₁) * A = _; rw [mul_assoc]
        _ = A * (-(A * CliffordAlgebra.ι Q e₁)) := by rw [hanti]
        _ = -((A * A) * CliffordAlgebra.ι Q e₁) := by noncomm_ring
        _ = -CliffordAlgebra.ι Q e₁ := by rw [hA2, one_mul]
    change A * (-B) - (-B) * A = (-2 : ℝ) • CliffordAlgebra.ι Q e₁
    rw [mul_neg, neg_mul, hAB, hBA, neg_neg, sub_eq_add_neg]
    module
  have hNe0 : CliffordAlgebra.ι Q e₁ ≠ 0 := by
    let σz : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let σx : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let f : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := fun v => v 0 • σz + v 1 • σx
        map_add' := fun u v => by
          ext i j; simp [add_smul]; ring
        map_smul' := fun r v => by
          ext i j; simp; ring }
    have hf_sq : ∀ v : Fin 2 → ℝ, f v * f v = algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (Q v) := by
      intro v
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [f, σz, σx, Q, probeCliffordQ, QuadraticMap.weightedSumSquares_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one] <;> ring
    intro h
    have heval := congrArg (CliffordAlgebra.lift Q ⟨f, hf_sq⟩) h
    rw [CliffordAlgebra.lift_ι_apply, map_zero] at heval
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heval
    simp [f, e₁, σz, σx] at h01
  have hDR_ne : D R ≠ 0 := by
    rw [hDR_eq]
    intro h
    exact hNe0 ((smul_eq_zero.mp h).resolve_left (by norm_num))
  have hmem := Unitary.mem_iff.mp (cayleyRotor_mem_unitary Q hB_mem hU)
  have hθ_ne : star R * D R ≠ 0 := by
    intro h
    have hmul := congrArg (R * ·) h
    rw [← mul_assoc, hmem.2, one_mul, mul_zero] at hmul
    exact hDR_ne hmul
  exact ⟨hDR_ne, hθ_ne, cayleyRotor_ncDerivation_maurerCartan_flatness Q D hB_mem hU⟩

/-- Probe 5d: `OperatorSiegelHomogeneousSpace` on `H = Hilb2` (`ℂ²`) with non-diagonal
    `Sp2` shear `B ≠ 0` and non-trivial projection `hilb2P0` (`≠ 0, ≠ 1`). -/
theorem probe_siegel_hilb2_nontrivial :
    let Z : Hilb2 →L[ℂ] Hilb2 := Complex.I • (1 : Hilb2 →L[ℂ] Hilb2)
    let B : Hilb2 →L[ℂ] Hilb2 := hilb2P0
    let g : Sp2 (Hilb2 →L[ℂ] Hilb2) :=
      { a := 1, b := B, c := 0, d := 1,
        h_ac := by simp, h_bd := by simp [B, hilb2P0_isStarProj.isSelfAdjoint.star_eq],
        h_ad_cb := by simp, h_ab := by simp [B, hilb2P0_isStarProj.isSelfAdjoint.star_eq],
        h_cd := by simp, h_ad_bc := by simp }
    let u : (Hilb2 →L[ℂ] Hilb2)ˣ := 1
    IsStrictPosIm Z ∧
    Sp2.mobius g Z u ≠ Z ∧
    IsStrictPosIm (Sp2.mobius g Z u) := by
  intro Z B g u
  have hZ : IsStrictPosIm Z := by
    refine ⟨1, zero_lt_one, ?_⟩
    have hopIm : opIm Z = (1 : Hilb2 →L[ℂ] Hilb2) := by
      ext x i
      simp [Z, opIm, opKernel]
      ring_nf
      norm_num [Complex.I_sq]
    rw [hopIm, Algebra.algebraMap_eq_smul_one, one_smul]
  have hMob : Sp2.mobius g Z u = Z + B := by
    change ((1 : Hilb2 →L[ℂ] Hilb2) * Z + B) * (1 : Hilb2 →L[ℂ] Hilb2) = Z + B
    simp
  have hNe : Sp2.mobius g Z u ≠ Z := by
    rw [hMob]
    intro h
    have hB0 : B = 0 := add_eq_left.mp h
    let e0 : Hilb2 := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 0]
    have h0 := congrArg (fun T : Hilb2 →L[ℂ] Hilb2 => (T e0) 0) hB0
    simp [B, hilb2P0, e0] at h0
  exact ⟨hZ, hNe, sp2_B_preserves_operatorSiegelDomain g Z u (by simp [Sp2.j, g, u]) hZ⟩

end CliffordForm2AndSiegelProbes

end InfoGeometry.Tests.Challenger
