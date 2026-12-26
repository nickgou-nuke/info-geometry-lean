/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.BismutQuillenExprelFamilyIndex
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Black-Box Acceptance Tests: `InfoGeometry.Physics.BismutQuillenExprelFamilyIndex`

Independent black-box acceptance and axiom-audit suite verifying:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) audit over
   every declaration in `InfoGeometry.Physics.BismutQuillenExprelFamilyIndex`.
2. Explicit `#print axioms` checks on key R1, R2, R3 theorems and witnesses.
3. R1: Universal odd-anticommutator supertrace vanishing, odd-even product vanishing,
   arbitrary-index nilpotent Dirac and Laplacian jet vanishing (`m ≥ 0`), harmonic
   localization `Tr(Γ Q) = Tr(Γ)`, and non-vanishing `m = 0` contrast over `ℝ` and `ℂ`,
   plus canonical bridge `ChiralDiracDrazinTriple.ofCanonical`.
4. R2: `matExprel` series summability and algebraic identities, finite-time McKean–Singer
   chain homotopy `I - exp(-t Δ) = {D, H_t}`, index preservation `Tr(Γ exp(-t Δ)) = Tr(Γ Q) = Tr(Γ)`
   over both `ℝ` and `ℂ`, and nontriviality `NormedSpace.exp ((-t) • Δ) ≠ 1` for `t ≠ 0`.
5. R3: General and harmonic Kato–Drazin projector variation, concrete analytic curve
   `hasDerivAt_kato_drazin_harmonic_projector` over `ℝ` and `ℂ`, Bismut–Peirce Berezinian
   curvature decomposition `Tr(Γ Ω_Q) = Tr(Q⁺[dQ_X⁺, dQ_Y⁺]Q⁺) - Tr(Q⁻[dQ_X⁻, dQ_Y⁻]Q⁻)`,
   end-to-end `kato_drazin_bismut_peirce_family_index_curvature` on an independent
   non-commuting family with nonzero supertrace curvature (`= 7`), and canonical sign bridge.
6. Trap T16 non-commutativity witnesses over `ℝ` and `ℂ`.
-/

set_option autoImplicit false

noncomputable section

namespace BismutQuillenExprelFamilyIndexTests

open Matrix
open InfoGeometry.Physics.BismutQuillenExprelFamilyIndex

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let target : Name := `InfoGeometry.Physics.BismutQuillenExprelFamilyIndex
  unless env.header.moduleNames.contains target do
    throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner != target then continue
    let isCompilerCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isCompilerCtorIdxImpl || isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in audited module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
  if count == 0 then
    throwError "Zero declarations audited in {target}"
  logInfo m!"BISMUT_QUILLEN_EXPREL_AUDIT_COUNT: {count}"
  logInfo m!"BISMUT_QUILLEN_EXPREL_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses (`ℝ` and `ℂ`)
-- ============================================================================

section TrapT16Witnesses

theorem t16_noncomm_real : ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  noncomm_witness_real

theorem t16_noncomm_complex : ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  noncomm_witness_complex

theorem t16_witnessTriple3_real_noncomm :
    (witnessTriple3 ℝ).d * (witnessTriple3 ℝ).δ ≠
      (witnessTriple3 ℝ).δ * (witnessTriple3 ℝ).d :=
  (witnessTriple3_nonvacuous ℝ).2.2.2.2

theorem t16_witnessTriple3_complex_noncomm :
    (witnessTriple3 ℂ).d * (witnessTriple3 ℂ).δ ≠
      (witnessTriple3 ℂ).δ * (witnessTriple3 ℂ).d :=
  (witnessTriple3_nonvacuous ℂ).2.2.2.2

end TrapT16Witnesses

-- ============================================================================
-- Section 3: R1 Acceptance Checks (Supertrace & Nilpotent Jet Vanishing)
-- ============================================================================

section R1Acceptance

theorem r1_universal_anticommutator_and_odd_even
    {n : Type*} [Fintype n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (Γ A B C : Matrix n n 𝕜)
    (hA : Γ * A = -A * Γ) (hB : Γ * B = -B * Γ) (hC : Γ * C = C * Γ) :
    Matrix.trace (Γ * (A * B + B * A)) = 0 ∧
      Matrix.trace (Γ * (C * B + B * C)) = 0 ∧
      Matrix.trace (Γ * (A * C)) = 0 :=
  ⟨supertrace_anticommutator_zero Γ A B hA,
    supertrace_anticommutator_zero_right Γ C B hB,
    supertrace_odd_even_mul_zero Γ A C hA hC⟩

theorem r1_witnessTriple3_jets_real (m : ℕ) :
    Matrix.trace ((witnessTriple3 ℝ).Γ * (witnessTriple3 ℝ).P) = 0 ∧
      Matrix.trace ((witnessTriple3 ℝ).Γ * (witnessTriple3 ℝ).Q) =
        Matrix.trace (witnessTriple3 ℝ).Γ ∧
      Matrix.trace ((witnessTriple3 ℝ).Γ * ((witnessTriple3 ℝ).N ^ (m + 1) * (witnessTriple3 ℝ).Q)) = 0 ∧
      Matrix.trace ((witnessTriple3 ℝ).Γ * ((witnessTriple3 ℝ).N_Δ ^ (m + 1) * (witnessTriple3 ℝ).Q)) = 0 ∧
      Matrix.trace ((witnessTriple3 ℝ).Γ * (witnessTriple3 ℝ).N ^ 0 * (witnessTriple3 ℝ).Q) = 1 :=
  ⟨(witnessTriple3 ℝ).supertrace_active_P_zero,
    (witnessTriple3 ℝ).supertrace_harmonic_eq_supertrace,
    (witnessTriple3 ℝ).supertrace_radical_succ_pow_zero m,
    (witnessTriple3 ℝ).supertrace_laplacian_radical_succ_pow_zero m,
    (witnessTriple3_nonvacuous ℝ).2.2.2.1⟩

theorem r1_witnessTriple3_jets_complex (m : ℕ) :
    Matrix.trace ((witnessTriple3 ℂ).Γ * (witnessTriple3 ℂ).P) = 0 ∧
      Matrix.trace ((witnessTriple3 ℂ).Γ * (witnessTriple3 ℂ).Q) =
        Matrix.trace (witnessTriple3 ℂ).Γ ∧
      Matrix.trace ((witnessTriple3 ℂ).Γ * ((witnessTriple3 ℂ).N ^ (m + 1) * (witnessTriple3 ℂ).Q)) = 0 ∧
      Matrix.trace ((witnessTriple3 ℂ).Γ * ((witnessTriple3 ℂ).N_Δ ^ (m + 1) * (witnessTriple3 ℂ).Q)) = 0 ∧
      Matrix.trace ((witnessTriple3 ℂ).Γ * (witnessTriple3 ℂ).N ^ 0 * (witnessTriple3 ℂ).Q) = 1 :=
  ⟨(witnessTriple3 ℂ).supertrace_active_P_zero,
    (witnessTriple3 ℂ).supertrace_harmonic_eq_supertrace,
    (witnessTriple3 ℂ).supertrace_radical_succ_pow_zero m,
    (witnessTriple3 ℂ).supertrace_laplacian_radical_succ_pow_zero m,
    (witnessTriple3_nonvacuous ℂ).2.2.2.1⟩

theorem r1_canonical_bridge_acceptance
    {n : Type*} [Fintype n] [DecidableEq n]
    (C : InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge.ChiralHodgeDrazin (Matrix n n ℝ))
    (m : ℕ) :
    let T := ChiralDiracDrazinTriple.ofCanonical C
    T.N ^ T.k = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (m + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * T.Q) = Matrix.trace T.Γ := by
  intro T
  exact ⟨T.nilpotent_N, T.supertrace_radical_succ_pow_zero m, T.supertrace_harmonic_eq_supertrace⟩

end R1Acceptance

-- ============================================================================
-- Section 4: R2 Acceptance Checks (`exprel` McKean–Singer over `ℝ` and `ℂ`)
-- ============================================================================

section R2Acceptance

theorem r2_exprel_identities_field {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] (X : Matrix n n 𝕜) :
    Summable (fun m : ℕ => (((m + 1).factorial : ℚ)⁻¹) • X ^ m) ∧
      matExprel (0 : Matrix n n 𝕜) = 1 ∧
      X * matExprel X = NormedSpace.exp X - 1 ∧
      matExprel X * X = NormedSpace.exp X - 1 :=
  ⟨summable_matExprel_series X, matExprel_zero, mul_matExprel X, matExprel_mul X⟩

theorem r2_mckean_singer_real (t : ℝ) (ht : t ≠ 0) :
    let T := witnessTriple3 ℝ
    1 - NormedSpace.exp ((-t) • T.Δ) =
        T.D * T.mckeanSingerHomotopy t + T.mckeanSingerHomotopy t * T.D ∧
      T.Γ * T.mckeanSingerHomotopy t = -T.mckeanSingerHomotopy t * T.Γ ∧
      Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * T.Q) = Matrix.trace T.Γ ∧
      Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = 1 ∧
      NormedSpace.exp ((-t) • T.Δ) ≠ 1 := by
  intro T
  have hst := mckean_singer_heat_supertrace_eq T t
  have htr : Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = 1 := by
    rw [supertrace_heat_eq_supertrace T t, (witnessTriple3_nonvacuous ℝ).1]
  exact ⟨mckean_singer_exprel_chain_homotopy T t,
    Γ_anti_mckeanSingerHomotopy T t, hst.1, hst.2, htr,
    witnessTriple3_exp_ne_one ht⟩

theorem r2_mckean_singer_complex (t : ℂ) (ht : t ≠ 0) :
    let T := witnessTriple3 ℂ
    1 - NormedSpace.exp ((-t) • T.Δ) =
        T.D * T.mckeanSingerHomotopy t + T.mckeanSingerHomotopy t * T.D ∧
      T.Γ * T.mckeanSingerHomotopy t = -T.mckeanSingerHomotopy t * T.Γ ∧
      Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * T.Q) = Matrix.trace T.Γ ∧
      Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = 1 ∧
      NormedSpace.exp ((-t) • T.Δ) ≠ 1 := by
  intro T
  have hst := mckean_singer_heat_supertrace_eq T t
  have htr : Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = 1 := by
    rw [supertrace_heat_eq_supertrace T t, (witnessTriple3_nonvacuous ℂ).1]
  exact ⟨mckean_singer_exprel_chain_homotopy T t,
    Γ_anti_mckeanSingerHomotopy T t, hst.1, hst.2, htr,
    witnessTriple3_exp_ne_one ht⟩

end R2Acceptance

-- ============================================================================
-- Section 5: R3 Acceptance Checks (Kato–Drazin & Bismut–Peirce Curvature)
-- ============================================================================

section R3Acceptance

private def testD0 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 1, 0;
     1, 0, 0;
     0, 0, 0]

private def testQ0 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     0, 0, 0;
     0, 0, 1]

private def testE02 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 1;
     0, 0, 0;
     0, 0, 0]

private def testE12 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     0, 0, 1;
     0, 0, 0]

private def testDCurve (𝕜 : Type*) [RCLike 𝕜] (t : 𝕜) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  testD0 𝕜 + t • (-testE12 𝕜)

private def testQCurve (𝕜 : Type*) [RCLike 𝕜] (t : 𝕜) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  testQ0 𝕜 + t • testE02 𝕜

private lemma test_affine_hasDerivAt
    {𝕜 : Type*} [RCLike 𝕜] (A B : Matrix (Fin 3) (Fin 3) 𝕜) (t₀ : 𝕜) :
    HasDerivAt (fun t : 𝕜 => A + t • B) B t₀ := by
  change HasFDerivAt (fun t : 𝕜 => A + t • B) (ContinuousLinearMap.toSpanSingleton 𝕜 B) t₀
  rw [hasFDerivAt_iff_isLittleOTVS]
  have hzero : (fun x' : 𝕜 => (A + x' • B) - (A + t₀ • B) -
      ContinuousLinearMap.toSpanSingleton 𝕜 B (x' - t₀)) = 0 := by
    funext x'
    simp only [ContinuousLinearMap.toSpanSingleton_apply, Pi.zero_apply]
    rw [sub_smul]
    abel
  rw [hzero]
  exact Asymptotics.IsLittleOTVS.zero _ _

/-- Concrete analytic curve check for `hasDerivAt_kato_drazin_harmonic_projector`
    over `[RCLike 𝕜]` (covers both `ℝ` and `ℂ`), verifying nontrivial `dQ ≠ 0` and `dD ≠ 0`. -/
theorem r3_hasDerivAt_concrete_curve {𝕜 : Type*} [RCLike 𝕜] :
    testE02 𝕜 =
        -(testD0 𝕜) * (-testE12 𝕜) * testQ0 𝕜 - testQ0 𝕜 * (-testE12 𝕜) * testD0 𝕜 ∧
      testE02 𝕜 ≠ 0 ∧ (-testE12 𝕜) ≠ 0 := by
  have hD : HasDerivAt (testDCurve 𝕜) (-testE12 𝕜) (0 : 𝕜) :=
    test_affine_hasDerivAt (testD0 𝕜) (-testE12 𝕜) 0
  have hQ : HasDerivAt (testQCurve 𝕜) (testE02 𝕜) (0 : 𝕜) :=
    test_affine_hasDerivAt (testQ0 𝕜) (testE02 𝕜) 0
  have hQ_idem : ∀ t : 𝕜, testQCurve 𝕜 t * testQCurve 𝕜 t = testQCurve 𝕜 t := by
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testQCurve, testQ0, testE02, Matrix.mul_apply, Fin.sum_univ_three]
  have hP_L : testDCurve 𝕜 0 * testD0 𝕜 = 1 - testQCurve 𝕜 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testDCurve, testQCurve, testD0, testQ0, testE12, testE02,
        Matrix.mul_apply, Fin.sum_univ_three]
  have hP_R : testD0 𝕜 * testDCurve 𝕜 0 = 1 - testQCurve 𝕜 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testDCurve, testQCurve, testD0, testQ0, testE12, testE02,
        Matrix.mul_apply, Fin.sum_univ_three]
  have hDQ : ∀ t : 𝕜, testDCurve 𝕜 t * testQCurve 𝕜 t = 0 := by
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testDCurve, testQCurve, testD0, testQ0, testE12, testE02,
        Matrix.mul_apply, Fin.sum_univ_three]
  have hQD : ∀ t : 𝕜, testQCurve 𝕜 t * testDCurve 𝕜 t = 0 := by
    intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testDCurve, testQCurve, testD0, testQ0, testE12, testE02,
        Matrix.mul_apply, Fin.sum_univ_three]
  have hk := hasDerivAt_kato_drazin_harmonic_projector
    (testDCurve 𝕜) (fun _ => testD0 𝕜) (testQCurve 𝕜) 0 (-testE12 𝕜) (testE02 𝕜)
    hD hQ hQ_idem hP_L hP_R hDQ hQD
  have hk' : testE02 𝕜 =
      -(testD0 𝕜) * (-testE12 𝕜) * testQ0 𝕜 - testQ0 𝕜 * (-testE12 𝕜) * testD0 𝕜 := by
    have hD0 : testDCurve 𝕜 0 = testD0 𝕜 := by
      simp [testDCurve]
    have hQ0 : testQCurve 𝕜 0 = testQ0 𝕜 := by
      simp [testQCurve]
    simpa only [hQ0] using hk
  refine ⟨hk', ?_, ?_⟩
  · intro h0
    have h02 := congr_fun (congr_fun h0 0) 2
    simp [testE02] at h02
  · intro h0
    have h12 := congr_fun (congr_fun h0 1) 2
    simp [testE12] at h12

theorem r3_hasDerivAt_real :
    testE02 ℝ =
        -(testD0 ℝ) * (-testE12 ℝ) * testQ0 ℝ - testQ0 ℝ * (-testE12 ℝ) * testD0 ℝ ∧
      testE02 ℝ ≠ 0 ∧ (-testE12 ℝ) ≠ 0 :=
  r3_hasDerivAt_concrete_curve

theorem r3_hasDerivAt_complex :
    testE02 ℂ =
        -(testD0 ℂ) * (-testE12 ℂ) * testQ0 ℂ - testQ0 ℂ * (-testE12 ℂ) * testD0 ℂ ∧
      testE02 ℂ ≠ 0 ∧ (-testE12 ℂ) ≠ 0 :=
  r3_hasDerivAt_concrete_curve

private def testD3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     1, 0, 0;
     0, 0, 0]

private def testDeltaSemisimple3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 1, 0;
     0, 0, 0;
     0, 0, 0]

private def testGamma3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![1, 0, 0;
     0, -1, 0;
     0, 0, 1]

private def testDdSemisimple3 (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 1, 0;
     1, 0, 0;
     0, 0, 0]

private def testSemisimpleTriple3 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ChiralDiracDrazinTriple (Fin 3) 𝕜 where
  d := testD3 𝕜
  δ := testDeltaSemisimple3 𝕜
  Γ := testGamma3 𝕜
  D_D := testDdSemisimple3 𝕜
  k := 1
  d_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [testD3, Matrix.mul_apply, Fin.sum_univ_three]
  delta_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testDeltaSemisimple3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testGamma3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testGamma3, testD3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_delta := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testGamma3, testDeltaSemisimple3, Matrix.mul_apply, Fin.sum_univ_three]
  Γ_anti_D_D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testGamma3, testDdSemisimple3, Matrix.mul_apply, Fin.sum_univ_three]
  comm_D_D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testD3, testDeltaSemisimple3, testDdSemisimple3, Matrix.mul_apply, Fin.sum_univ_three]
  reflexive_D_D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testD3, testDeltaSemisimple3, testDdSemisimple3, Matrix.mul_apply, Fin.sum_univ_three]
  nilpotent_radical := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [testD3, testDeltaSemisimple3, testDdSemisimple3, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three]

private def familyVarDX (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     0, 0, 1;
     0, 2, 0]

private def familyVarDY (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, 0;
     0, 0, 3;
     0, -1, 0]

private def familyVarQX (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, -1;
     0, 0, 0;
     -2, 0, 0]

private def familyVarQY (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 :=
  !![0, 0, -3;
     0, 0, 0;
     1, 0, 0]

/-- Independent non-commuting family test of `kato_drazin_bismut_peirce_family_index_curvature`
    over any `[Field 𝕜] [CharZero 𝕜]` (tested on `ℝ` and `ℂ`), producing nonzero Berezinian
    supertrace curvature `Tr(Γ Ω_Q(dQ_X, dQ_Y)) = 7 ≠ 0`. -/
theorem r3_family_index_curvature_acceptance (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    let T := testSemisimpleTriple3 𝕜
    let dQ_X := familyVarQX 𝕜
    let dQ_Y := familyVarQY 𝕜
    dQ_X = -T.D_D * familyVarDX 𝕜 * T.Q - T.Q * familyVarDX 𝕜 * T.D_D ∧
      dQ_Y = -T.D_D * familyVarDY 𝕜 * T.Q - T.Q * familyVarDY 𝕜 * T.D_D ∧
      dQ_X * dQ_Y ≠ dQ_Y * dQ_X ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) =
        Matrix.trace
            (plusSector T.Γ T.Q *
              (plusSector T.Γ dQ_X * plusSector T.Γ dQ_Y -
                plusSector T.Γ dQ_Y * plusSector T.Γ dQ_X) *
              plusSector T.Γ T.Q) -
          Matrix.trace
            (minusSector T.Γ T.Q *
              (minusSector T.Γ dQ_X * minusSector T.Γ dQ_Y -
                minusSector T.Γ dQ_Y * minusSector T.Γ dQ_X) *
              minusSector T.Γ T.Q) ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = 7 ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) ≠ 0 := by
  intro T dQ_X dQ_Y
  have hD_eq : T.D = !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, ChiralDiracDrazinTriple.D, testSemisimpleTriple3, testD3, testDeltaSemisimple3]
  have hQ_eq : T.Q = !![0, 0, 0; 0, 0, 0; 0, 0, 1] := by
    rw [ChiralDiracDrazinTriple.Q, hD_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, testSemisimpleTriple3, testDdSemisimple3]
  have h1Q_eq : (1 - T.Q : Matrix (Fin 3) (Fin 3) 𝕜) = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
    rw [hQ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hΓ_eq : T.Γ = !![1, 0, 0; 0, -1, 0; 0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, testSemisimpleTriple3, testGamma3]
  have hK := kato_drazin_bismut_peirce_family_index_curvature T
    dQ_X dQ_Y (familyVarDX 𝕜) (familyVarDY 𝕜)
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [dQ_X, hQ_eq, familyVarQX])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [dQ_Y, hQ_eq, familyVarQY])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [dQ_X, hQ_eq, hD_eq, familyVarDX, familyVarQX])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [dQ_X, hQ_eq, hD_eq, familyVarDX, familyVarQX])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [dQ_Y, hQ_eq, hD_eq, familyVarDY, familyVarQY])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [dQ_Y, hQ_eq, hD_eq, familyVarDY, familyVarQY])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [hΓ_eq, familyVarDX])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [hΓ_eq, familyVarDY])
  have hnoncomm : dQ_X * dQ_Y ≠ dQ_Y * dQ_X := by
    intro hcomm
    have h00 := congr_fun (congr_fun hcomm 0) 0
    simp [dQ_X, dQ_Y, familyVarQX, familyVarQY] at h00
    norm_num at h00
  have hval : Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = 7 := by
    unfold bismutPeirceCurvature
    rw [h1Q_eq, hQ_eq, hΓ_eq]
    simp [dQ_X, dQ_Y, familyVarQX, familyVarQY, Matrix.trace, Fin.sum_univ_three]
    norm_num
  have hne : Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) ≠ 0 := by
    rw [hval]
    norm_num
  exact ⟨hK.1, hK.2.1, hnoncomm, hK.2.2, hval, hne⟩

example := semisimpleTriple3_nonzero_curvature ℝ

example := semisimpleTriple3_nonzero_curvature ℂ

theorem r3_family_index_curvature_real :
    let T := testSemisimpleTriple3 ℝ
    let dQ_X := familyVarQX ℝ
    let dQ_Y := familyVarQY ℝ
    dQ_X = -T.D_D * familyVarDX ℝ * T.Q - T.Q * familyVarDX ℝ * T.D_D ∧
      dQ_Y = -T.D_D * familyVarDY ℝ * T.Q - T.Q * familyVarDY ℝ * T.D_D ∧
      dQ_X * dQ_Y ≠ dQ_Y * dQ_X ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) =
        Matrix.trace
            (plusSector T.Γ T.Q *
              (plusSector T.Γ dQ_X * plusSector T.Γ dQ_Y -
                plusSector T.Γ dQ_Y * plusSector T.Γ dQ_X) *
              plusSector T.Γ T.Q) -
          Matrix.trace
            (minusSector T.Γ T.Q *
              (minusSector T.Γ dQ_X * minusSector T.Γ dQ_Y -
                minusSector T.Γ dQ_Y * minusSector T.Γ dQ_X) *
              minusSector T.Γ T.Q) ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = 7 ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) ≠ 0 :=
  r3_family_index_curvature_acceptance ℝ

theorem r3_family_index_curvature_complex :
    let T := testSemisimpleTriple3 ℂ
    let dQ_X := familyVarQX ℂ
    let dQ_Y := familyVarQY ℂ
    dQ_X = -T.D_D * familyVarDX ℂ * T.Q - T.Q * familyVarDX ℂ * T.D_D ∧
      dQ_Y = -T.D_D * familyVarDY ℂ * T.Q - T.Q * familyVarDY ℂ * T.D_D ∧
      dQ_X * dQ_Y ≠ dQ_Y * dQ_X ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) =
        Matrix.trace
            (plusSector T.Γ T.Q *
              (plusSector T.Γ dQ_X * plusSector T.Γ dQ_Y -
                plusSector T.Γ dQ_Y * plusSector T.Γ dQ_X) *
              plusSector T.Γ T.Q) -
          Matrix.trace
            (minusSector T.Γ T.Q *
              (minusSector T.Γ dQ_X * minusSector T.Γ dQ_Y -
                minusSector T.Γ dQ_Y * minusSector T.Γ dQ_X) *
              minusSector T.Γ T.Q) ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = 7 ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) ≠ 0 :=
  r3_family_index_curvature_acceptance ℂ

theorem r3_general_variation_and_operator_decomp_acceptance
    {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (Γ Q D D_D dQ_X dQ_Y dD dN_L dN_R : Matrix n n 𝕜)
    (hΓ : Γ * Γ = 1) (hQ : Q * Q = Q)
    (hP_L : D * D_D = 1 - Q) (hP_R : D_D * D = 1 - Q)
    (hΓQ : Γ * Q = Q * Γ) (hΓX : Γ * dQ_X = dQ_X * Γ) (hΓY : Γ * dQ_Y = dQ_Y * Γ)
    (hdX : dQ_X = dQ_X * Q + Q * dQ_X) (hdY : dQ_Y = dQ_Y * Q + Q * dQ_Y)
    (hvarL : dD * Q + D * dQ_X = dN_L) (hvarR : dQ_X * D + Q * dD = dN_R) :
    dQ_X = -D_D * dD * Q - Q * dD * D_D + D_D * dN_L * Q + Q * dN_R * D_D ∧
      bismutPeirceCurvature Q dQ_X dQ_Y = Q * (dQ_X * dQ_Y - dQ_Y * dQ_X) * Q ∧
      Γ * bismutPeirceCurvature Q dQ_X dQ_Y =
        plusSector Γ Q *
            (plusSector Γ dQ_X * plusSector Γ dQ_Y -
              plusSector Γ dQ_Y * plusSector Γ dQ_X) *
            plusSector Γ Q -
          minusSector Γ Q *
            (minusSector Γ dQ_X * minusSector Γ dQ_Y -
              minusSector Γ dQ_Y * minusSector Γ dQ_X) *
            minusSector Γ Q :=
  ⟨kato_drazin_harmonic_variation_general Q D D_D dQ_X dD dN_L dN_R
      hQ hP_L hP_R hdX hvarL hvarR,
    bismutPeirceCurvature_eq_commutator_of_tangent Q dQ_X dQ_Y hQ hdX hdY,
    bismut_peirce_operator_decomp Γ Q dQ_X dQ_Y hΓ hQ hΓQ hΓX hΓY hdX hdY⟩

theorem r3_canonical_curvature_sign_bridge (Q A B : Matrix (Fin 3) (Fin 3) ℝ) :
    bismutPeirceCurvature Q A B =
        InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge.peirceHarmonicCurvature Q B A ∧
      bismutPeirceCurvature Q A B =
        -InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge.peirceHarmonicCurvature Q A B :=
  ⟨bismutPeirceCurvature_eq_peirceHarmonicCurvature_swap Q A B,
    bismutPeirceCurvature_eq_neg_peirceHarmonicCurvature Q A B⟩

end R3Acceptance

-- ============================================================================
-- Section 6: Explicit `#print axioms` Audit on Exported R1, R2, R3 Theorems
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.supertrace_anticommutator_zero
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.supertrace_anticommutator_zero_right
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.supertrace_odd_even_mul_zero
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.supertrace_active_P_zero
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.supertrace_harmonic_eq_supertrace
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.supertrace_radical_succ_pow_zero
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.supertrace_laplacian_radical_succ_pow_zero
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical

#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.summable_matExprel_series
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.mul_matExprel
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel_mul
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.mckean_singer_exprel_chain_homotopy
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.mckean_singer_heat_supertrace_eq
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.supertrace_heat_eq_supertrace
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3_exp_ne_one

#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.kato_drazin_harmonic_variation_general
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.kato_drazin_harmonic_variation
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.hasDerivAt_kato_drazin_harmonic_projector
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.kato_drazin_variation_even_of_odd_dD
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature_eq_commutator_of_tangent
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismut_peirce_operator_decomp
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismut_peirce_supertrace_curvature_decomp
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.kato_drazin_bismut_peirce_family_index_curvature
#print axioms InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.semisimpleTriple3_nonzero_curvature

#print axioms r1_witnessTriple3_jets_real
#print axioms r1_witnessTriple3_jets_complex
#print axioms r2_mckean_singer_real
#print axioms r2_mckean_singer_complex
#print axioms r3_hasDerivAt_real
#print axioms r3_hasDerivAt_complex
#print axioms r3_family_index_curvature_real
#print axioms r3_family_index_curvature_complex

end AxiomPrints

-- ============================================================================
-- Section 7: Gate 2 Regression Probes (k = 4 Fin 7, Rotated Curve, Dual Q⁺/Q⁻)
-- ============================================================================

section Gate2RegressionProbes

private def e7 (𝕜 : Type*) [Field 𝕜] (a b : Fin 7) : Matrix (Fin 7) (Fin 7) 𝕜 :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private lemma e7_mul (𝕜 : Type*) [Field 𝕜] (a b c d : Fin 7) :
    e7 𝕜 a b * e7 𝕜 c d = if b = c then e7 𝕜 a d else 0 := by
  ext i j
  simp only [Matrix.mul_apply, e7, Matrix.of_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · by_cases hi : i = a <;> by_cases hj : j = d <;> simp [hi, hj]
    · intro k _ hk; simp [hk]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkb : k = b
    · subst hkb; simp [hbc]
    · simp [hkb]

private lemma one_fin7_eq_e7 (𝕜 : Type*) [Field 𝕜] :
    (1 : Matrix (Fin 7) (Fin 7) 𝕜) =
      e7 𝕜 0 0 + e7 𝕜 1 1 + e7 𝕜 2 2 + e7 𝕜 3 3 + e7 𝕜 4 4 + e7 𝕜 5 5 + e7 𝕜 6 6 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e7]

private lemma trace_e7 (𝕜 : Type*) [Field 𝕜] (a b : Fin 7) :
    Matrix.trace (e7 𝕜 a b) = if a = b then 1 else 0 := by
  unfold Matrix.trace Matrix.diag e7
  simp only [Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hka : k = a
    · subst hka; simp [hab]
    · simp [hka]

/-- `k = 4` mixed active + Jordan-4 nilpotent + 1D harmonic triple on `Fin 7`:
    `d = E₁₀ + E₃₂ + E₅₄`, `δ = E₀₁ + E₄₃`, `D_D = E₁₀ + E₀₁`, `Γ = diag(1,-1,1,-1,1,-1,1)`. -/
private def probe1Triple7 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ChiralDiracDrazinTriple (Fin 7) 𝕜 where
  d := e7 𝕜 1 0 + e7 𝕜 3 2 + e7 𝕜 5 4
  δ := e7 𝕜 0 1 + e7 𝕜 4 3
  Γ := e7 𝕜 0 0 - e7 𝕜 1 1 + e7 𝕜 2 2 - e7 𝕜 3 3 + e7 𝕜 4 4 - e7 𝕜 5 5 + e7 𝕜 6 6
  D_D := e7 𝕜 1 0 + e7 𝕜 0 1
  k := 4
  d_sq := by
    simp only [mul_add, add_mul, e7_mul, Fin.reduceEq, ↓reduceIte, add_zero]
  delta_sq := by
    simp only [mul_add, add_mul, e7_mul, Fin.reduceEq, ↓reduceIte, add_zero]
  Γ_sq := by
    rw [one_fin7_eq_e7 𝕜]
    simp only [mul_add, add_mul, mul_sub, sub_mul, e7_mul, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
  Γ_anti_d := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, e7_mul,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero]
    abel
  Γ_anti_delta := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, e7_mul,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub, neg_zero]
    abel
  Γ_anti_D_D := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, e7_mul,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub]
    abel
  comm_D_D := by
    simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  reflexive_D_D := by
    simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  nilpotent_radical := by
    have hP :
        ((e7 𝕜 1 0 + e7 𝕜 3 2 + e7 𝕜 5 4) + (e7 𝕜 0 1 + e7 𝕜 4 3)) *
          (e7 𝕜 1 0 + e7 𝕜 0 1) = e7 𝕜 0 0 + e7 𝕜 1 1 := by
      simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
    rw [hP, one_fin7_eq_e7 𝕜]
    have hQ :
        (e7 𝕜 0 0 + e7 𝕜 1 1 + e7 𝕜 2 2 + e7 𝕜 3 3 + e7 𝕜 4 4 + e7 𝕜 5 5 + e7 𝕜 6 6) -
            (e7 𝕜 0 0 + e7 𝕜 1 1) =
          e7 𝕜 2 2 + e7 𝕜 3 3 + e7 𝕜 4 4 + e7 𝕜 5 5 + e7 𝕜 6 6 := by
      abel
    rw [hQ]
    have hN :
        ((e7 𝕜 1 0 + e7 𝕜 3 2 + e7 𝕜 5 4) + (e7 𝕜 0 1 + e7 𝕜 4 3)) *
            (e7 𝕜 2 2 + e7 𝕜 3 3 + e7 𝕜 4 4 + e7 𝕜 5 5 + e7 𝕜 6 6) =
          e7 𝕜 3 2 + e7 𝕜 4 3 + e7 𝕜 5 4 := by
      simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
    rw [hN, pow_succ, pow_three]
    simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]

private lemma probe1Triple7_P_eq (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (probe1Triple7 𝕜).P = e7 𝕜 0 0 + e7 𝕜 1 1 := by
  unfold ChiralDiracDrazinTriple.P ChiralDiracDrazinTriple.D probe1Triple7
  dsimp only
  simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]

private lemma probe1Triple7_Q_eq (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (probe1Triple7 𝕜).Q = e7 𝕜 2 2 + e7 𝕜 3 3 + e7 𝕜 4 4 + e7 𝕜 5 5 + e7 𝕜 6 6 := by
  unfold ChiralDiracDrazinTriple.Q
  change 1 - (probe1Triple7 𝕜).P = _
  rw [probe1Triple7_P_eq, one_fin7_eq_e7 𝕜]
  abel

private lemma probe1Triple7_N_eq (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (probe1Triple7 𝕜).N = e7 𝕜 3 2 + e7 𝕜 4 3 + e7 𝕜 5 4 := by
  unfold ChiralDiracDrazinTriple.N
  rw [probe1Triple7_Q_eq]
  change ((e7 𝕜 1 0 + e7 𝕜 3 2 + e7 𝕜 5 4) + (e7 𝕜 0 1 + e7 𝕜 4 3)) * _ = _
  simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]

private lemma probe1Triple7_N_Δ_eq (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (probe1Triple7 𝕜).N_Δ = e7 𝕜 4 2 + e7 𝕜 5 3 := by
  rw [← (probe1Triple7 𝕜).N_sq_eq_N_Δ, probe1Triple7_N_eq]
  simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]

private lemma probe1Triple7_Δ_eq (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (probe1Triple7 𝕜).Δ = e7 𝕜 0 0 + e7 𝕜 1 1 + e7 𝕜 4 2 + e7 𝕜 5 3 := by
  unfold ChiralDiracDrazinTriple.Δ ChiralDiracDrazinTriple.D probe1Triple7
  dsimp only
  simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  abel

private lemma probe1Triple7_Δ_pow_ge_two (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    (m : ℕ) (hm : 2 ≤ m) :
    (probe1Triple7 𝕜).Δ ^ m = e7 𝕜 0 0 + e7 𝕜 1 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r with
  | zero =>
    rw [zero_add, sq, probe1Triple7_Δ_eq]
    simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  | succ r ih =>
    rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ, ih, probe1Triple7_Δ_eq]
    simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]

private lemma probe1Triple7_exp_42 {𝕜 : Type*} [RCLike 𝕜] (t : 𝕜) :
    NormedSpace.exp ((-t) • (probe1Triple7 𝕜).Δ) 4 2 = -t := by
  have hs : Summable fun m : ℕ =>
      ((m.factorial : ℚ)⁻¹) • (((-t) • (probe1Triple7 𝕜).Δ) ^ m) := by
    have hcoord : ∀ i j : Fin 7, Summable fun m : ℕ =>
        (((m.factorial : ℚ)⁻¹) • (((-t) • (probe1Triple7 𝕜).Δ) ^ m)) i j := by
      open scoped Matrix.Norms.Operator in
      have hexp : Summable fun m : ℕ =>
          ‖(m.factorial⁻¹ : ℝ) • (((-t) • (probe1Triple7 𝕜).Δ) ^ m)‖ :=
        NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (𝔸 := Matrix (Fin 7) (Fin 7) 𝕜)
          ((-t) • (probe1Triple7 𝕜).Δ)
      intro i j
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hexp
      have hq : ((m.factorial : ℚ)⁻¹) • (((-t) • (probe1Triple7 𝕜).Δ) ^ m) =
          (m.factorial⁻¹ : ℝ) • (((-t) • (probe1Triple7 𝕜).Δ) ^ m) :=
        (inv_natCast_smul_eq ℝ ℚ m.factorial (((-t) • (probe1Triple7 𝕜).Δ) ^ m)).symm
      rw [hq]
      exact Matrix.norm_apply_le_linfty_opNorm
        ((m.factorial⁻¹ : ℝ) • (((-t) • (probe1Triple7 𝕜).Δ) ^ m)) i j
    exact Pi.summable.mpr fun i => Pi.summable.mpr fun j => hcoord i j
  let eval42 : Matrix (Fin 7) (Fin 7) 𝕜 →+ 𝕜 :=
    { toFun := fun A => A 4 2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have heval_cont : Continuous eval42 := (continuous_apply 2).comp (continuous_apply 4)
  have htsum := (hs.hasSum.map eval42 heval_cont).tsum_eq
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  change eval42 (∑' m : ℕ, ((m.factorial : ℚ)⁻¹) • ((-t) • (probe1Triple7 𝕜).Δ) ^ m) = -t
  rw [← htsum]
  change (∑' m : ℕ, (((m.factorial : ℚ)⁻¹) • ((-t) • (probe1Triple7 𝕜).Δ) ^ m) 4 2) = -t
  rw [tsum_eq_single 1]
  · simp [probe1Triple7_Δ_eq, e7]
  · intro m hm
    rcases m with _ | m
    · simp
    · have hm2 : 2 ≤ m + 1 := by omega
      have hpow : ((-t) • (probe1Triple7 𝕜).Δ) ^ (m + 1) =
          (-t) ^ (m + 1) • (e7 𝕜 0 0 + e7 𝕜 1 1) := by
        rw [smul_pow, probe1Triple7_Δ_pow_ge_two 𝕜 (m + 1) hm2]
      rw [hpow]
      simp [e7]

/-- Regression test 1 (`k = 4` mixed active + Jordan-4 nilpotent triple with `D_D ≠ 0, P ≠ 0, Q ≠ 0`):
    verifies `N^3 ≠ 0`, `N^4 = 0`, R1 radical jets at `m = 0, 1, 2, 3`, R2 McKean–Singer chain
    homotopy and heat supertrace preservation at nonzero `t`, and `exp(-t Δ) ≠ 1`. -/
theorem probe1_non_nilpotent_trivial_r1_r2 {𝕜 : Type*} [RCLike 𝕜] (t : 𝕜) (ht : t ≠ 0) :
    let T := probe1Triple7 𝕜
    T.D_D ≠ 0 ∧ T.P ≠ 0 ∧ T.Q ≠ 0 ∧
      T.N ^ 3 ≠ 0 ∧ T.N ^ 4 = 0 ∧
      T.N_Δ ≠ 0 ∧ T.N_Δ ^ 2 = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (0 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (1 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (2 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (3 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N_Δ ^ (0 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N_Δ ^ (1 + 1) * T.Q)) = 0 ∧
      1 - NormedSpace.exp ((-t) • T.Δ) =
        T.D * T.mckeanSingerHomotopy t + T.mckeanSingerHomotopy t * T.D ∧
      Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) = Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * T.Q) = Matrix.trace T.Γ ∧
      Matrix.trace T.Γ = 1 ∧
      NormedSpace.exp ((-t) • T.Δ) ≠ 1 := by
  intro T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    T.supertrace_radical_succ_pow_zero 0,
    T.supertrace_radical_succ_pow_zero 1,
    T.supertrace_radical_succ_pow_zero 2,
    T.supertrace_radical_succ_pow_zero 3,
    T.supertrace_laplacian_radical_succ_pow_zero 0,
    T.supertrace_laplacian_radical_succ_pow_zero 1,
    mckean_singer_exprel_chain_homotopy T t,
    (mckean_singer_heat_supertrace_eq T t).1,
    (mckean_singer_heat_supertrace_eq T t).2,
    ?_, ?_⟩
  · intro h0
    have h10 := congr_fun (congr_fun h0 1) 0
    simp [T, probe1Triple7, e7] at h10
  · intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [probe1Triple7_P_eq] at h00
    simp [e7] at h00
  · intro h0
    have h22 := congr_fun (congr_fun h0 2) 2
    rw [probe1Triple7_Q_eq] at h22
    simp [e7] at h22
  · intro h0
    have hN3 : T.N ^ 3 = e7 𝕜 5 2 := by
      change (probe1Triple7 𝕜).N ^ 3 = _
      rw [probe1Triple7_N_eq, pow_three]
      simp only [mul_add, add_mul, e7_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
    have h52 := congr_fun (congr_fun h0 5) 2
    rw [hN3] at h52
    simp [e7] at h52
  · exact T.nilpotent_N
  · intro h0
    have h42 := congr_fun (congr_fun h0 4) 2
    rw [show T.N_Δ = (probe1Triple7 𝕜).N_Δ from rfl, probe1Triple7_N_Δ_eq] at h42
    simp [e7] at h42
  · change (probe1Triple7 𝕜).N_Δ ^ 2 = 0
    rw [probe1Triple7_N_Δ_eq, sq]
    simp only [mul_add, add_mul, e7_mul, Fin.reduceEq, ↓reduceIte, add_zero]
  · change Matrix.trace (probe1Triple7 𝕜).Γ = 1
    simp [probe1Triple7, Matrix.trace_add, Matrix.trace_sub, trace_e7]
  · intro h1
    have h42 := congr_fun (congr_fun h1 4) 2
    rw [probe1Triple7_exp_42 t] at h42
    simp only [Matrix.one_apply_ne (by decide : (4 : Fin 7) ≠ 2)] at h42
    exact ht (neg_eq_zero.mp h42)

theorem probe1_real :
    let T := probe1Triple7 ℝ
    T.D_D ≠ 0 ∧ T.P ≠ 0 ∧ T.Q ≠ 0 ∧
      T.N ^ 3 ≠ 0 ∧ T.N ^ 4 = 0 ∧
      T.N_Δ ≠ 0 ∧ T.N_Δ ^ 2 = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (0 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (1 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (2 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (3 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N_Δ ^ (0 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N_Δ ^ (1 + 1) * T.Q)) = 0 ∧
      1 - NormedSpace.exp ((-(1 : ℝ)) • T.Δ) =
        T.D * T.mckeanSingerHomotopy 1 + T.mckeanSingerHomotopy 1 * T.D ∧
      Matrix.trace (T.Γ * NormedSpace.exp ((-(1 : ℝ)) • T.Δ)) = Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * T.Q) = Matrix.trace T.Γ ∧
      Matrix.trace T.Γ = 1 ∧
      NormedSpace.exp ((-(1 : ℝ)) • T.Δ) ≠ 1 :=
  probe1_non_nilpotent_trivial_r1_r2 (𝕜 := ℝ) (1 : ℝ) one_ne_zero

theorem probe1_complex :
    let T := probe1Triple7 ℂ
    T.D_D ≠ 0 ∧ T.P ≠ 0 ∧ T.Q ≠ 0 ∧
      T.N ^ 3 ≠ 0 ∧ T.N ^ 4 = 0 ∧
      T.N_Δ ≠ 0 ∧ T.N_Δ ^ 2 = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (0 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (1 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (2 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N ^ (3 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N_Δ ^ (0 + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * (T.N_Δ ^ (1 + 1) * T.Q)) = 0 ∧
      1 - NormedSpace.exp ((-Complex.I) • T.Δ) =
        T.D * T.mckeanSingerHomotopy Complex.I + T.mckeanSingerHomotopy Complex.I * T.D ∧
      Matrix.trace (T.Γ * NormedSpace.exp ((-Complex.I) • T.Δ)) = Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * T.Q) = Matrix.trace T.Γ ∧
      Matrix.trace T.Γ = 1 ∧
      NormedSpace.exp ((-Complex.I) • T.Δ) ≠ 1 :=
  probe1_non_nilpotent_trivial_r1_r2 (𝕜 := ℂ) (Complex.I) Complex.I_ne_zero

private def rotMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, -Real.sin t;
     0,          1,  0;
     Real.sin t, 0,  Real.cos t]

private def rotMatDeriv (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-Real.sin t, 0, -Real.cos t;
     0,           0,  0;
     Real.cos t,  0, -Real.sin t]

private def rotD0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0;
     1, 0, 0;
     0, 0, 0]

private def rotQ0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     0, 0, 0;
     0, 0, 1]

private def rotD (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotMat t * rotD0 * (rotMat t)ᵀ

private def rotD_D (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotMat t * rotD0 * (rotMat t)ᵀ

private def rotQ (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotMat t * rotQ0 * (rotMat t)ᵀ

private lemma rotMat_mul_transpose (t : ℝ) :
    rotMat t * (rotMat t)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

private lemma rotMat_transpose_mul (t : ℝ) :
    (rotMat t)ᵀ * rotMat t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

private lemma matrix_hasDerivAt_iff_real
    {f : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {f' : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ} :
    HasDerivAt f f' t₀ ↔ ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) t₀ := by
  change HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ f') t₀ ↔
    ∀ i j, HasFDerivAt (fun t => f t i j) (ContinuousLinearMap.toSpanSingleton ℝ (f' i j)) t₀
  simp only [hasFDerivAt_iff_isLittleOTVS, ContinuousLinearMap.toSpanSingleton_apply]
  change (fun x' : ℝ => (fun i j => f x' i j - f t₀ i j - (x' - t₀) • f' i j)) =o[ℝ; nhds t₀]
      (fun x' => x' - t₀) ↔ _
  rw [Asymptotics.isLittleOTVS_pi]
  refine forall_congr' fun i => ?_
  rw [Asymptotics.isLittleOTVS_pi]

private lemma hasDerivAt_matrix_mul_real
    {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {dA dB : Matrix (Fin 3) (Fin 3) ℝ} {t₀ : ℝ}
    (hA : HasDerivAt A dA t₀) (hB : HasDerivAt B dB t₀) :
    HasDerivAt (fun t => A t * B t) (dA * B t₀ + A t₀ * dB) t₀ := by
  rw [matrix_hasDerivAt_iff_real]
  intro i j
  have hA' : ∀ k, HasDerivAt (fun t => A t i k) (dA i k) t₀ :=
    fun k => matrix_hasDerivAt_iff_real.mp hA i k
  have hB' : ∀ k, HasDerivAt (fun t => B t k j) (dB k j) t₀ :=
    fun k => matrix_hasDerivAt_iff_real.mp hB k j
  have hsum : HasDerivAt (fun t => ∑ k : Fin 3, A t i k * B t k j)
      (∑ k : Fin 3, (dA i k * B t₀ k j + A t₀ i k * dB k j)) t₀ :=
    HasDerivAt.fun_sum fun k _ => (hA' k).mul (hB' k)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_rotMat (t₀ : ℝ) :
    HasDerivAt rotMat (rotMatDeriv t₀) t₀ := by
  rw [matrix_hasDerivAt_iff_real]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [rotMat, rotMatDeriv, Matrix.of_apply]
  · exact Real.hasDerivAt_cos t₀
  · exact hasDerivAt_const t₀ 0
  · exact (Real.hasDerivAt_sin t₀).neg
  · exact hasDerivAt_const t₀ 0
  · exact hasDerivAt_const t₀ 1
  · exact hasDerivAt_const t₀ 0
  · exact Real.hasDerivAt_sin t₀
  · exact hasDerivAt_const t₀ 0
  · exact Real.hasDerivAt_cos t₀

private lemma hasDerivAt_rotMat_transpose (t₀ : ℝ) :
    HasDerivAt (fun t => (rotMat t)ᵀ) (rotMatDeriv t₀)ᵀ t₀ := by
  rw [matrix_hasDerivAt_iff_real]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotMat, rotMatDeriv, Matrix.transpose_apply, Matrix.of_apply]
  · exact Real.hasDerivAt_cos t₀
  · exact hasDerivAt_const t₀ 0
  · exact Real.hasDerivAt_sin t₀
  · exact hasDerivAt_const t₀ 0
  · exact hasDerivAt_const t₀ 1
  · exact hasDerivAt_const t₀ 0
  · exact (Real.hasDerivAt_sin t₀).neg
  · exact hasDerivAt_const t₀ 0
  · exact Real.hasDerivAt_cos t₀

private lemma hasDerivAt_matrix_const_real (c : Matrix (Fin 3) (Fin 3) ℝ) (t₀ : ℝ) :
    HasDerivAt (fun _ : ℝ => c) 0 t₀ :=
  matrix_hasDerivAt_iff_real.mpr fun i j => hasDerivAt_const t₀ (c i j)

/-- Regression test 2 (nonlinear rotated `Fin 3` family with time-dependent `D(t), D_D(t), Q(t)`):
    verifies `hasDerivAt_kato_drazin_harmonic_projector` derives `dQ = -D_D dD Q - Q dD D_D` at
    `t₀ = π / 2` where `Q(t₀) ≠ Q(0)` and `D_D(t₀) ≠ D_D(0)`. -/
theorem probe2_rotated_family_kato_variation :
    let t₀ := Real.pi / 2
    let dD := rotMatDeriv t₀ * rotD0 * (rotMat t₀)ᵀ + rotMat t₀ * rotD0 * (rotMatDeriv t₀)ᵀ
    let dQ := rotMatDeriv t₀ * rotQ0 * (rotMat t₀)ᵀ + rotMat t₀ * rotQ0 * (rotMatDeriv t₀)ᵀ
    dQ = -rotD_D t₀ * dD * rotQ t₀ - rotQ t₀ * dD * rotD_D t₀ ∧
      dQ ≠ 0 ∧ dD ≠ 0 ∧ rotQ t₀ ≠ rotQ 0 ∧ rotD_D t₀ ≠ rotD_D 0 := by
  intro t₀ dD dQ
  have hD : HasDerivAt rotD dD t₀ := by
    have h1 := hasDerivAt_matrix_mul_real (hasDerivAt_rotMat t₀) (hasDerivAt_matrix_const_real rotD0 t₀)
    have h2 := hasDerivAt_matrix_mul_real h1 (hasDerivAt_rotMat_transpose t₀)
    unfold rotD
    simpa only [mul_zero, zero_mul, add_zero] using h2
  have hQ : HasDerivAt rotQ dQ t₀ := by
    have h1 := hasDerivAt_matrix_mul_real (hasDerivAt_rotMat t₀) (hasDerivAt_matrix_const_real rotQ0 t₀)
    have h2 := hasDerivAt_matrix_mul_real h1 (hasDerivAt_rotMat_transpose t₀)
    unfold rotQ
    simpa only [mul_zero, zero_mul, add_zero] using h2
  have hQ_idem : ∀ t : ℝ, rotQ t * rotQ t = rotQ t := by
    intro t
    have hQ0 : rotQ0 * rotQ0 = rotQ0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotQ0, Matrix.mul_apply, Fin.sum_univ_three]
    unfold rotQ
    calc
      (rotMat t * rotQ0 * (rotMat t)ᵀ) * (rotMat t * rotQ0 * (rotMat t)ᵀ)
          = rotMat t * rotQ0 * ((rotMat t)ᵀ * rotMat t) * rotQ0 * (rotMat t)ᵀ := by noncomm_ring
      _ = rotMat t * (rotQ0 * rotQ0) * (rotMat t)ᵀ := by
          rw [rotMat_transpose_mul]; noncomm_ring
      _ = rotMat t * rotQ0 * (rotMat t)ᵀ := by rw [hQ0]
  have hP0 : rotD0 * rotD0 = 1 - rotQ0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotD0, rotQ0, Matrix.mul_apply, Fin.sum_univ_three]
  have hP_L : rotD t₀ * rotD_D t₀ = 1 - rotQ t₀ := by
    unfold rotD rotD_D rotQ
    calc
      (rotMat t₀ * rotD0 * (rotMat t₀)ᵀ) * (rotMat t₀ * rotD0 * (rotMat t₀)ᵀ)
          = rotMat t₀ * rotD0 * ((rotMat t₀)ᵀ * rotMat t₀) * rotD0 * (rotMat t₀)ᵀ := by
            noncomm_ring
      _ = rotMat t₀ * (rotD0 * rotD0) * (rotMat t₀)ᵀ := by
          rw [rotMat_transpose_mul]; noncomm_ring
      _ = rotMat t₀ * (1 - rotQ0) * (rotMat t₀)ᵀ := by rw [hP0]
      _ = rotMat t₀ * (rotMat t₀)ᵀ - rotMat t₀ * rotQ0 * (rotMat t₀)ᵀ := by noncomm_ring
      _ = 1 - rotMat t₀ * rotQ0 * (rotMat t₀)ᵀ := by rw [rotMat_mul_transpose]
  have hP_R : rotD_D t₀ * rotD t₀ = 1 - rotQ t₀ := hP_L
  have hDQ : ∀ t : ℝ, rotD t * rotQ t = 0 := by
    intro t
    have hDQ0 : rotD0 * rotQ0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotD0, rotQ0, Matrix.mul_apply, Fin.sum_univ_three]
    unfold rotD rotQ
    calc
      (rotMat t * rotD0 * (rotMat t)ᵀ) * (rotMat t * rotQ0 * (rotMat t)ᵀ)
          = rotMat t * rotD0 * ((rotMat t)ᵀ * rotMat t) * rotQ0 * (rotMat t)ᵀ := by
            noncomm_ring
      _ = rotMat t * (rotD0 * rotQ0) * (rotMat t)ᵀ := by
          rw [rotMat_transpose_mul]; noncomm_ring
      _ = 0 := by rw [hDQ0, mul_zero, zero_mul]
  have hQD : ∀ t : ℝ, rotQ t * rotD t = 0 := by
    intro t
    have hQD0 : rotQ0 * rotD0 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotD0, rotQ0, Matrix.mul_apply, Fin.sum_univ_three]
    unfold rotD rotQ
    calc
      (rotMat t * rotQ0 * (rotMat t)ᵀ) * (rotMat t * rotD0 * (rotMat t)ᵀ)
          = rotMat t * rotQ0 * ((rotMat t)ᵀ * rotMat t) * rotD0 * (rotMat t)ᵀ := by
            noncomm_ring
      _ = rotMat t * (rotQ0 * rotD0) * (rotMat t)ᵀ := by
          rw [rotMat_transpose_mul]; noncomm_ring
      _ = 0 := by rw [hQD0, mul_zero, zero_mul]
  have hk := hasDerivAt_kato_drazin_harmonic_projector
    rotD rotD_D rotQ t₀ dD dQ hD hQ hQ_idem hP_L hP_R hDQ hQD
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h02 := congr_fun (congr_fun h0 0) 2
    simp only [dQ, rotMat, rotMatDeriv, rotQ0, t₀, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Matrix.zero_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Fin.isValue] at h02
    norm_num at h02
  · intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    simp only [dD, rotMat, rotMatDeriv, rotD0, t₀, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Matrix.zero_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Fin.isValue] at h01
    norm_num at h01
  · intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp only [rotQ, rotMat, rotQ0, t₀, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_zero, Real.sin_zero, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Fin.isValue] at h00
    norm_num at h00
  · intro heq
    have h01 := congr_fun (congr_fun heq 0) 1
    simp only [rotD_D, rotMat, rotD0, t₀, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.cos_zero, Real.sin_zero, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Fin.isValue] at h01
    norm_num at h01

private def e4 (𝕜 : Type*) [Field 𝕜] (a b : Fin 4) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

private lemma e4_mul (𝕜 : Type*) [Field 𝕜] (a b c d : Fin 4) :
    e4 𝕜 a b * e4 𝕜 c d = if b = c then e4 𝕜 a d else 0 := by
  ext i j
  simp only [Matrix.mul_apply, e4, Matrix.of_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · by_cases hi : i = a <;> by_cases hj : j = d <;> simp [hi, hj]
    · intro k _ hk; simp [hk]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkb : k = b
    · subst hkb; simp [hbc]
    · simp [hkb]

private lemma one_fin4_eq_e4 (𝕜 : Type*) [Field 𝕜] :
    (1 : Matrix (Fin 4) (Fin 4) 𝕜) =
      e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e4]

private lemma trace_e4 (𝕜 : Type*) [Field 𝕜] (a b : Fin 4) :
    Matrix.trace (e4 𝕜 a b) = if a = b then 1 else 0 := by
  unfold Matrix.trace Matrix.diag e4
  simp only [Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hka : k = a
    · subst hka; simp [hab]
    · simp [hka]

/-- `4 × 4` semisimple chiral Dirac–Drazin triple with both `Q⁺ = E₂₂ ≠ 0` and `Q⁻ = E₃₃ ≠ 0`. -/
private def probe3Triple4 (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    ChiralDiracDrazinTriple (Fin 4) 𝕜 where
  d := e4 𝕜 1 0
  δ := e4 𝕜 0 1
  Γ := e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3
  D_D := e4 𝕜 1 0 + e4 𝕜 0 1
  k := 1
  d_sq := by simp [e4_mul]
  delta_sq := by simp [e4_mul]
  Γ_sq := by
    rw [one_fin4_eq_e4 𝕜]
    simp only [mul_add, add_mul, mul_sub, sub_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
  Γ_anti_d := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, e4_mul,
      ↓reduceIte, Fin.reduceEq, add_zero, sub_zero]
    abel
  Γ_anti_delta := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, e4_mul,
      ↓reduceIte, Fin.reduceEq, add_zero, sub_zero]
    abel
  Γ_anti_D_D := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, e4_mul,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub]
    abel
  comm_D_D := by
    simp only [mul_add, add_mul, e4_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  reflexive_D_D := by
    simp only [mul_add, add_mul, e4_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
  nilpotent_radical := by
    rw [pow_one, one_fin4_eq_e4 𝕜]
    have hP : (e4 𝕜 1 0 + e4 𝕜 0 1) * (e4 𝕜 1 0 + e4 𝕜 0 1) = e4 𝕜 0 0 + e4 𝕜 1 1 := by
      simp only [mul_add, add_mul, e4_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
    rw [hP]
    have hQ : (e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) - (e4 𝕜 0 0 + e4 𝕜 1 1) =
        e4 𝕜 2 2 + e4 𝕜 3 3 := by abel
    rw [hQ]
    simp only [mul_add, add_mul, e4_mul, Fin.reduceEq, ↓reduceIte, add_zero]

private def p3dDX (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 4) (Fin 4) 𝕜 :=
  e4 𝕜 1 2 + (2 : 𝕜) • e4 𝕜 2 1 + e4 𝕜 0 3 + e4 𝕜 3 0

private def p3dDY (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 4) (Fin 4) 𝕜 :=
  (3 : 𝕜) • e4 𝕜 1 2 - e4 𝕜 2 1 + (2 : 𝕜) • e4 𝕜 0 3 + (5 : 𝕜) • e4 𝕜 3 0

private def p3dQX (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 4) (Fin 4) 𝕜 :=
  -(e4 𝕜 0 2 + (2 : 𝕜) • e4 𝕜 2 0) - (e4 𝕜 1 3 + e4 𝕜 3 1)

private def p3dQY (𝕜 : Type*) [Field 𝕜] : Matrix (Fin 4) (Fin 4) 𝕜 :=
  -((3 : 𝕜) • e4 𝕜 0 2 - e4 𝕜 2 0) - ((2 : 𝕜) • e4 𝕜 1 3 + (5 : 𝕜) • e4 𝕜 3 1)

/-- Regression test 3 (dual-sector `Q⁺ ≠ 0` and `Q⁻ ≠ 0` R3 curvature decomposition):
    verifies `Tr(Q⁺[dQ_X⁺, dQ_Y⁺]Q⁺) = 7 ≠ 0`, `Tr(Q⁻[dQ_X⁻, dQ_Y⁻]Q⁻) = -3 ≠ 0`,
    and `Tr(Γ Ω_Q(dQ_X, dQ_Y)) = 7 - (-3) = 10`. -/
theorem probe3_both_chiral_sectors_nonzero (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    let T := probe3Triple4 𝕜
    let dQ_X := p3dQX 𝕜
    let dQ_Y := p3dQY 𝕜
    let trPlus := Matrix.trace
      (plusSector T.Γ T.Q *
        (plusSector T.Γ dQ_X * plusSector T.Γ dQ_Y -
          plusSector T.Γ dQ_Y * plusSector T.Γ dQ_X) *
        plusSector T.Γ T.Q)
    let trMinus := Matrix.trace
      (minusSector T.Γ T.Q *
        (minusSector T.Γ dQ_X * minusSector T.Γ dQ_Y -
          minusSector T.Γ dQ_Y * minusSector T.Γ dQ_X) *
        minusSector T.Γ T.Q)
    trPlus = 7 ∧ trMinus = -3 ∧
      trPlus ≠ 0 ∧ trMinus ≠ 0 ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = trPlus - trMinus ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = 10 := by
  intro T dQ_X dQ_Y trPlus trMinus
  have hQeq : T.Q = e4 𝕜 2 2 + e4 𝕜 3 3 := by
    unfold T ChiralDiracDrazinTriple.Q ChiralDiracDrazinTriple.D probe3Triple4
    dsimp only
    rw [one_fin4_eq_e4 𝕜]
    have hP : (e4 𝕜 1 0 + e4 𝕜 0 1) * (e4 𝕜 1 0 + e4 𝕜 0 1) = e4 𝕜 0 0 + e4 𝕜 1 1 := by
      simp only [mul_add, add_mul, e4_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
    rw [hP]
    abel
  have hDeq : T.D = e4 𝕜 1 0 + e4 𝕜 0 1 := rfl
  have hΓeq : T.Γ = e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3 := rfl
  have hK := kato_drazin_bismut_peirce_family_index_curvature T
    dQ_X dQ_Y (p3dDX 𝕜) (p3dDY 𝕜)
    (by
      rw [hQeq]
      simp only [dQ_X, p3dQX, mul_neg, neg_mul, mul_add, add_mul, sub_mul, mul_sub,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_zero, smul_zero]
      abel)
    (by
      rw [hQeq]
      simp only [dQ_Y, p3dQY, mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, smul_zero]
      abel)
    (by
      rw [hQeq, hDeq]
      simp only [dQ_X, p3dDX, p3dQX, mul_neg, mul_add, add_mul, mul_sub,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, smul_zero]
      abel)
    (by
      rw [hQeq, hDeq]
      simp only [dQ_X, p3dDX, p3dQX, neg_mul, mul_add, add_mul, sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, smul_zero]
      abel)
    (by
      rw [hQeq, hDeq]
      simp only [dQ_Y, p3dDY, p3dQY, mul_neg, mul_add, add_mul, sub_mul, mul_sub,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_zero, smul_zero]
      abel)
    (by
      rw [hQeq, hDeq]
      simp only [dQ_Y, p3dDY, p3dQY, neg_mul, mul_add, add_mul, sub_mul, mul_sub,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_zero, smul_zero]
      abel)
    (by
      rw [hΓeq]
      simp only [p3dDX, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_zero, zero_sub, smul_zero]
      abel)
    (by
      rw [hΓeq]
      simp only [p3dDY, mul_add, add_mul, mul_sub, sub_mul, neg_mul,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_zero, zero_sub, smul_zero]
      abel)
  have hplusQ : plusSector T.Γ T.Q = e4 𝕜 2 2 := by
    unfold plusSector chiralPlus
    rw [hQeq, hΓeq, one_fin4_eq_e4 𝕜, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hch :
        (e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) +
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3) =
          (2 : 𝕜) • (e4 𝕜 0 0 + e4 𝕜 2 2) := by
      rw [two_smul]
      abel
    rw [hch, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hprod :
        (e4 𝕜 0 0 + e4 𝕜 2 2) * (e4 𝕜 2 2 + e4 𝕜 3 3) * (e4 𝕜 0 0 + e4 𝕜 2 2) = e4 𝕜 2 2 := by
      simp only [mul_add, add_mul, e4_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
    rw [hprod, smul_smul, show ((1 / 2 : 𝕜) * (1 / 2 : 𝕜) * 2 * 2) = 1 by ring, one_smul]
  have hminusQ : minusSector T.Γ T.Q = e4 𝕜 3 3 := by
    unfold minusSector chiralMinus
    rw [hQeq, hΓeq, one_fin4_eq_e4 𝕜, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hch :
        (e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) -
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3) =
          (2 : 𝕜) • (e4 𝕜 1 1 + e4 𝕜 3 3) := by
      rw [two_smul]
      abel
    rw [hch, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hprod :
        (e4 𝕜 1 1 + e4 𝕜 3 3) * (e4 𝕜 2 2 + e4 𝕜 3 3) * (e4 𝕜 1 1 + e4 𝕜 3 3) = e4 𝕜 3 3 := by
      simp only [mul_add, add_mul, e4_mul, ↓reduceIte, Fin.reduceEq, add_zero, zero_add]
    rw [hprod, smul_smul, show ((1 / 2 : 𝕜) * (1 / 2 : 𝕜) * 2 * 2) = 1 by ring, one_smul]
  have hplusX : plusSector T.Γ dQ_X = -(e4 𝕜 0 2 + (2 : 𝕜) • e4 𝕜 2 0) := by
    unfold plusSector chiralPlus
    rw [hΓeq, one_fin4_eq_e4 𝕜, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hprod :
        ((e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) +
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3)) * dQ_X *
          ((e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) +
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3)) =
          (4 : 𝕜) • (-(e4 𝕜 0 2 + (2 : 𝕜) • e4 𝕜 2 0)) := by
      simp only [dQ_X, p3dQX, mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_zero, zero_sub, sub_self, smul_zero, neg_zero]
      module
    rw [hprod, smul_smul, show ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) * 4 = 1 by ring, one_smul]
  have hplusY : plusSector T.Γ dQ_Y = -((3 : 𝕜) • e4 𝕜 0 2 - e4 𝕜 2 0) := by
    unfold plusSector chiralPlus
    rw [hΓeq, one_fin4_eq_e4 𝕜, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hprod :
        ((e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) +
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3)) * dQ_Y *
          ((e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) +
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3)) =
          (4 : 𝕜) • (-((3 : 𝕜) • e4 𝕜 0 2 - e4 𝕜 2 0)) := by
      simp only [dQ_Y, p3dQY, mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_zero, zero_sub, sub_self, smul_zero, neg_zero]
      module
    rw [hprod, smul_smul, show ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) * 4 = 1 by ring, one_smul]
  have hminusX : minusSector T.Γ dQ_X = -(e4 𝕜 1 3 + e4 𝕜 3 1) := by
    unfold minusSector chiralMinus
    rw [hΓeq, one_fin4_eq_e4 𝕜, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hprod :
        ((e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) -
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3)) * dQ_X *
          ((e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) -
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3)) =
          (4 : 𝕜) • (-(e4 𝕜 1 3 + e4 𝕜 3 1)) := by
      simp only [dQ_X, p3dQX, mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul,
        Matrix.mul_smul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_zero, zero_sub, sub_self, smul_zero, neg_zero]
      module
    rw [hprod, smul_smul, show ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) * 4 = 1 by ring, one_smul]
  have hminusY : minusSector T.Γ dQ_Y = -((2 : 𝕜) • e4 𝕜 1 3 + (5 : 𝕜) • e4 𝕜 3 1) := by
    unfold minusSector chiralMinus
    rw [hΓeq, one_fin4_eq_e4 𝕜, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have hprod :
        ((e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) -
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3)) * dQ_Y *
          ((e4 𝕜 0 0 + e4 𝕜 1 1 + e4 𝕜 2 2 + e4 𝕜 3 3) -
            (e4 𝕜 0 0 - e4 𝕜 1 1 + e4 𝕜 2 2 - e4 𝕜 3 3)) =
          (4 : 𝕜) • (-((2 : 𝕜) • e4 𝕜 1 3 + (5 : 𝕜) • e4 𝕜 3 1)) := by
      simp only [dQ_Y, p3dQY, mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add, sub_zero, zero_sub, sub_self, smul_zero, neg_zero]
      module
    rw [hprod, smul_smul, show ((1 / 2 : 𝕜) * (1 / 2 : 𝕜)) * 4 = 1 by ring, one_smul]
  have htrPlus : trPlus = 7 := by
    dsimp only [trPlus]
    rw [hplusQ, hplusX, hplusY]
    simp only [mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add, sub_zero, zero_sub, smul_zero, neg_zero]
    simp only [Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul,
      trace_e4, ↓reduceIte, smul_eq_mul, mul_one]
    norm_num
  have htrMinus : trMinus = -3 := by
    dsimp only [trMinus]
    rw [hminusQ, hminusX, hminusY]
    simp only [mul_neg, neg_mul, mul_add, add_mul, mul_sub, sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, e4_mul, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add, smul_zero, neg_zero]
    simp only [Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul,
      trace_e4, ↓reduceIte, smul_eq_mul, mul_one]
    norm_num
  have hsum : Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = 10 := by
    rw [hK.2.2]
    change trPlus - trMinus = 10
    rw [htrPlus, htrMinus]
    norm_num
  refine ⟨htrPlus, htrMinus, ?_, ?_, hK.2.2, hsum⟩
  · rw [htrPlus]; norm_num
  · rw [htrMinus]; norm_num

theorem probe3_real :
    let T := probe3Triple4 ℝ
    let dQ_X := p3dQX ℝ
    let dQ_Y := p3dQY ℝ
    let trPlus := Matrix.trace
      (plusSector T.Γ T.Q *
        (plusSector T.Γ dQ_X * plusSector T.Γ dQ_Y -
          plusSector T.Γ dQ_Y * plusSector T.Γ dQ_X) *
        plusSector T.Γ T.Q)
    let trMinus := Matrix.trace
      (minusSector T.Γ T.Q *
        (minusSector T.Γ dQ_X * minusSector T.Γ dQ_Y -
          minusSector T.Γ dQ_Y * minusSector T.Γ dQ_X) *
        minusSector T.Γ T.Q)
    trPlus = 7 ∧ trMinus = -3 ∧
      trPlus ≠ 0 ∧ trMinus ≠ 0 ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = trPlus - trMinus ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = 10 :=
  probe3_both_chiral_sectors_nonzero ℝ

theorem probe3_complex :
    let T := probe3Triple4 ℂ
    let dQ_X := p3dQX ℂ
    let dQ_Y := p3dQY ℂ
    let trPlus := Matrix.trace
      (plusSector T.Γ T.Q *
        (plusSector T.Γ dQ_X * plusSector T.Γ dQ_Y -
          plusSector T.Γ dQ_Y * plusSector T.Γ dQ_X) *
        plusSector T.Γ T.Q)
    let trMinus := Matrix.trace
      (minusSector T.Γ T.Q *
        (minusSector T.Γ dQ_X * minusSector T.Γ dQ_Y -
          minusSector T.Γ dQ_Y * minusSector T.Γ dQ_X) *
        minusSector T.Γ T.Q)
    trPlus = 7 ∧ trMinus = -3 ∧
      trPlus ≠ 0 ∧ trMinus ≠ 0 ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = trPlus - trMinus ∧
      Matrix.trace (T.Γ * bismutPeirceCurvature T.Q dQ_X dQ_Y) = 10 :=
  probe3_both_chiral_sectors_nonzero ℂ

theorem t16_fin7_noncomm_field (𝕜 : Type*) [Field 𝕜] :
    ∃ A B : Matrix (Fin 7) (Fin 7) 𝕜, A * B ≠ B * A := by
  refine ⟨e7 𝕜 1 0, e7 𝕜 0 1, ?_⟩
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  rw [e7_mul, e7_mul] at h11
  simp [e7] at h11

theorem t16_fin7_noncomm_real :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℝ, A * B ≠ B * A :=
  t16_fin7_noncomm_field ℝ

theorem t16_fin7_noncomm_complex :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℂ, A * B ≠ B * A :=
  t16_fin7_noncomm_field ℂ

theorem t16_fin4_noncomm_field (𝕜 : Type*) [Field 𝕜] :
    ∃ A B : Matrix (Fin 4) (Fin 4) 𝕜, A * B ≠ B * A := by
  refine ⟨e4 𝕜 1 0, e4 𝕜 0 1, ?_⟩
  intro h
  have h11 := congr_fun (congr_fun h 1) 1
  rw [e4_mul, e4_mul] at h11
  simp [e4] at h11

theorem t16_fin4_noncomm_real :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  t16_fin4_noncomm_field ℝ

theorem t16_fin4_noncomm_complex :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A :=
  t16_fin4_noncomm_field ℂ

#print axioms probe1_non_nilpotent_trivial_r1_r2
#print axioms probe1_real
#print axioms probe1_complex
#print axioms probe2_rotated_family_kato_variation
#print axioms probe3_both_chiral_sectors_nonzero
#print axioms probe3_real
#print axioms probe3_complex

end Gate2RegressionProbes

end BismutQuillenExprelFamilyIndexTests
