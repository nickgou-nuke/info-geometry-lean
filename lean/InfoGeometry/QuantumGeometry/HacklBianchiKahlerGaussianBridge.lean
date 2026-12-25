/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.HacklBianchiKahlerGaussian
import InfoGeometry.Canonical.KillingKostantPart1CartanSpin
import InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Hackl–Bianchi Kähler Gaussian Bridge, Brockett Dissipation, and Unified Cartan Split

Re-exports `InfoGeometry.Analysis.HacklBianchiKahlerGaussian` without duplicating its
definitions/theorems, preserves `BrockettDissipationAndPauliBarrier`, and establishes
explicit kernel-checked bridges between:
1. `KahlerTriple.cartanU` / `KahlerTriple.cartanUPerp` (`HacklBianchiKahlerGaussian`),
2. `KillingKostantCayleySiegelBridge.cartanK` / `cartanP` (`KillingKostantPart1CartanSpin`)
   under the involutive conjugation `θ_J(X) := -K.J * X * K.J`, and
3. `ParaKahlerTriple` (`ε = +1, I₀ = K`) vs `KahlerTriple` (`ε = -1, I₀ = J`) via the
   unified `ε = ±1` Cartan involution `θ(X) = ε • (I₀ * X * I₀)`.
-/

set_option autoImplicit false

namespace InfoGeometry.QuantumGeometry.HacklBianchiKahlerGaussianBridge

open InfoGeometry.Analysis.HacklBianchiKahlerGaussian

export InfoGeometry.Analysis.HacklBianchiKahlerGaussian (
  KahlerTriple
  symmetric_space_brackets
  relativeJ relativeJ_self relativeJ_of_TJ_eq_JTinv relativeJ_cartan_eq_sq
  relativeJ_anticomm_eq_neg_one stabilizer_action_invariant
  liouville_lax_preserves_tangent adiabatic_vacuum_order2_defect
  mixed_spectrum_duality_iff
  fermEntanglement fermEntanglement_even fermEntanglement_zero
  fermEntanglement_one fermEntanglement_le_log_two
  fermion_renyi2_identity boson_renyi2_identity mixed_mode_coth_tanh_duality
  stdG2 stdΩ2 stdKahler2
  toComplex toComplex_one toComplex_add toComplex_neg toComplex_sub
  toComplex_mul toComplex_transpose toComplex_trace toComplex_add_I_eq_zero_iff
  projPlus projMinus projPlus_add_projMinus projPlus_sq projMinus_sq
  projPlus_mul_projMinus projMinus_mul_projPlus J_mul_projPlus J_mul_projMinus
  C2 C2_eq_boson_proj C2_eq_fermion_proj projPlus_mul_C2_eq_zero
  covariant_two_point_iff_kahler_compat compat_implies_J_sq_add_one_G
  trace_symm_mul_skew numberPairing numberPairing_eq_real_trace
  boson_numberPairing fermion_numberPairing
  hsNormSq fermion_hsNormSq_eq boson_hsNormSq_eq
  bosonHamGen fermionHamGen bosonHamGen_in_spAlg fermionHamGen_in_soAlg
  groundStateJ_properties boson_ground_shift_stationary vacuum_subtraction_trace
  mixed_duality_inv mixed_boson_J_sq_bound mixed_fermion_J_sq_bound
  bosonEntanglement bosonEntanglement_zero bosonEntanglement_nonneg
  fermionicDensityFromJ fermionicBarrierArg_eq
  fermionicDensity_idempotent_iff fermionicBarrierArg_center
)

noncomputable section

/-- Explicit non-commutativity witness in `M₂(ℝ)` for `stdKahler2`. -/
theorem fin2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

section BrockettDissipationAndPauliBarrier

variable {n : ℕ}

/-- **Brockett Double-Commutator Dissipation Identity:**
`Tr(H [R, [R, H]]) = -Tr([R, H]²)`, so for skew-Hermitian `[R, H]` (when `R, H` are
Hermitian), `-γ Tr(H [R, [R, H]]) = -γ ‖[R, H]‖_F² ≤ 0`. -/
theorem brockett_double_comm_trace {F : Type*} [Field F]
    (H R : Matrix (Fin n) (Fin n) F) :
    Matrix.trace (H * (R * (R * H - H * R) - (R * H - H * R) * R)) =
      -(Matrix.trace ((R * H - H * R) * (R * H - H * R))) := by
  let C := R * H - H * R
  have h1 : Matrix.trace (H * (R * C)) = Matrix.trace ((H * R) * C) := by
    congr 1; noncomm_ring
  have h2 : Matrix.trace (H * (C * R)) = Matrix.trace ((R * H) * C) := by
    calc Matrix.trace (H * (C * R))
        = Matrix.trace ((H * C) * R) := by congr 1; noncomm_ring
      _ = Matrix.trace (R * (H * C)) := Matrix.trace_mul_comm (H * C) R
      _ = Matrix.trace ((R * H) * C) := by congr 1; noncomm_ring
  calc Matrix.trace (H * (R * C - C * R))
      = Matrix.trace (H * (R * C) - H * (C * R)) := by rw [mul_sub]
    _ = Matrix.trace (H * (R * C)) - Matrix.trace (H * (C * R)) := Matrix.trace_sub _ _
    _ = Matrix.trace ((H * R) * C) - Matrix.trace ((R * H) * C) := by rw [h1, h2]
    _ = Matrix.trace ((H * R) * C - (R * H) * C) := (Matrix.trace_sub _ _).symm
    _ = Matrix.trace (-(C * C)) := by
          congr 1; dsimp [C]; noncomm_ring
    _ = -(Matrix.trace (C * C)) := Matrix.trace_neg _

private lemma cplx_half_sq : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by ring

/-- **Pauli Exclusion Barrier ↔ Hackl–Bianchi Table IV Correspondence:**
Under `R = projMinus J = (1 + iJ)/2`, `R (1 - R) = (1 + J²)/4`. -/
theorem pauli_barrier_eq_hackl_bianchi_tableIV (J : Matrix (Fin n) (Fin n) ℝ) :
    projMinus J * (1 - projMinus J) = (1 / 4 : ℂ) • (1 + toComplex (J * J)) := by
  have hcomp : 1 - projMinus J = projPlus J := by
    have h := projPlus_add_projMinus J
    rw [add_comm] at h
    exact sub_eq_of_eq_add' h.symm
  rw [hcomp]
  unfold projMinus projPlus
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, cplx_half_sq]
  congr 1
  calc (1 + Complex.I • toComplex J) * (1 - Complex.I • toComplex J)
      = 1 + toComplex (J * J) := by
          simp only [add_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, Complex.I_mul_I, neg_smul, one_smul, toComplex_mul]
          abel

/-- At the pure-state Shilov boundary (`J² = -1`), the Pauli barrier argument vanishes. -/
theorem pauli_barrier_zero_of_pure {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J * J = -1) :
    projMinus J * (1 - projMinus J) = 0 := by
  rw [pauli_barrier_eq_hackl_bianchi_tableIV, hJ, toComplex_neg, toComplex_one, add_neg_cancel,
      smul_zero]

/-- At the maximally mixed center (`J = 0`, `R = (1/2) I`), `R (1 - R) = (1/4) I`. -/
theorem pauli_barrier_max_mixed :
    projMinus (0 : Matrix (Fin n) (Fin n) ℝ) * (1 - projMinus 0) =
      (1 / 4 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rw [pauli_barrier_eq_hackl_bianchi_tableIV, mul_zero]
  have hz : toComplex (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    ext i j; simp [toComplex]
  rw [hz, add_zero]

end BrockettDissipationAndPauliBarrier

section CartanSplittingBridge

open InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling

variable {n : ℕ}

/-- Kähler Cartan involution `θ_J(X) := -K.J * X * K.J = K.J * X * (-K.J)`
(conjugation by `K.J` since `J⁻¹ = -J`). -/
def kahlerCartanTheta (K : KahlerTriple n) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -K.J * X * K.J

theorem kahlerCartanTheta_eq_neg (K : KahlerTriple n) (X : Matrix (Fin n) (Fin n) ℝ) :
    kahlerCartanTheta K X = -(K.J * X * K.J) := by
  unfold kahlerCartanTheta
  noncomm_ring

/-- **Kähler Cartan Involution Property:** `θ_J(θ_J(X)) = X`. -/
theorem kahlerCartanTheta_involutive (K : KahlerTriple n) (X : Matrix (Fin n) (Fin n) ℝ) :
    kahlerCartanTheta K (kahlerCartanTheta K X) = X := by
  unfold kahlerCartanTheta
  calc -K.J * (-K.J * X * K.J) * K.J
      = (K.J * K.J) * X * (K.J * K.J) := by noncomm_ring
    _ = (-1) * X * (-1) := by rw [K.J_sq]
    _ = X := by noncomm_ring

/-- **Bridge Theorem 1 (`cartanU ↔ cartanK`):**
`KahlerTriple.cartanU` equals `KillingKostantPart1`'s `cartanK` for `θ_J(X) = -K.J * X * K.J`. -/
theorem kahler_cartanU_eq_cartanK (K : KahlerTriple n) (X : Matrix (Fin n) (Fin n) ℝ) :
    K.cartanU X =
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanK
        (kahlerCartanTheta K) X := by
  unfold KahlerTriple.cartanU
    InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanK
    kahlerCartanTheta
  congr 1
  noncomm_ring

/-- **Bridge Theorem 2 (`cartanUPerp ↔ cartanP`):**
`KahlerTriple.cartanUPerp` equals `KillingKostantPart1`'s `cartanP` for `θ_J(X) = -K.J * X * K.J`. -/
theorem kahler_cartanUPerp_eq_cartanP (K : KahlerTriple n) (X : Matrix (Fin n) (Fin n) ℝ) :
    K.cartanUPerp X =
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanP
        (kahlerCartanTheta K) X := by
  unfold KahlerTriple.cartanUPerp
    InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanP
    kahlerCartanTheta
  congr 1
  noncomm_ring

/-- Every `KahlerTriple n` instantiates `UnifiedCartanStructure` with `ε = -1` and `I₀ = K.J`. -/
def kahlerToUnifiedCartan (K : KahlerTriple n) :
    UnifiedCartanStructure (Matrix (Fin n) (Fin n) ℝ) where
  I₀ := K.J
  ε := -1
  ε_sq := by norm_num
  I₀_sq := by rw [neg_one_smul]; exact K.J_sq

theorem kahlerToUnifiedCartan_eq (K : KahlerTriple n) (X : Matrix (Fin n) (Fin n) ℝ) :
    (kahlerToUnifiedCartan K).theta X = kahlerCartanTheta K X ∧
    (kahlerToUnifiedCartan K).cartanK X = K.cartanU X ∧
    (kahlerToUnifiedCartan K).cartanP X = K.cartanUPerp X := by
  have hth : (kahlerToUnifiedCartan K).theta X = kahlerCartanTheta K X := by
    unfold UnifiedCartanStructure.theta kahlerToUnifiedCartan kahlerCartanTheta
    rw [neg_one_smul]
    noncomm_ring
  refine ⟨hth, ?_, ?_⟩
  · unfold UnifiedCartanStructure.cartanK KahlerTriple.cartanU
    rw [hth, kahlerCartanTheta_eq_neg, ← sub_eq_add_neg]
  · unfold UnifiedCartanStructure.cartanP KahlerTriple.cartanUPerp
    rw [hth, kahlerCartanTheta_eq_neg, sub_neg_eq_add]

/-- **Unified `ε = ±1` Kähler vs. Para-Kähler Cartan Bridge:**
Connects `KahlerTriple` (`ε = -1, I₀ = J`, `cartanU`/`cartanUPerp`) and
`ParaKahlerTriple` (`ε = +1, I₀ = K`, `cartanK`/`cartanP`) through the single unified
involution `θ(X) = ε • (I₀ * X * I₀)` and `KillingKostantPart1`'s `cartanK`/`cartanP`. -/
theorem kahler_vs_parakahler_unified_cartan
    (K : KahlerTriple n) (P : ParaKahlerTriple n) (X : Matrix (Fin n) (Fin n) ℝ) :
    let UK := kahlerToUnifiedCartan K
    let UP := P.toUnifiedCartan
    UK.ε = -1 ∧ UK.I₀ = K.J ∧
    UP.ε = 1 ∧ UP.I₀ = P.K ∧
    UK.theta X = kahlerCartanTheta K X ∧
    UP.theta X = P.cartanInvolution X ∧
    (UK.cartanK X = K.cartanU X ∧
      K.cartanU X = InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanK UK.theta X) ∧
    (UK.cartanP X = K.cartanUPerp X ∧
      K.cartanUPerp X = InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanP UK.theta X) ∧
    (UP.cartanK X = P.cartanK X ∧
      P.cartanK X = InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanK UP.theta X) ∧
    (UP.cartanP X = P.cartanP X ∧
      P.cartanP X = InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanP UP.theta X) := by
  intro UK UP
  have hK := kahlerToUnifiedCartan_eq K X
  have hP := P.toUnifiedCartan_eq X
  have hUKth : UK.theta = kahlerCartanTheta K := funext fun Y => (kahlerToUnifiedCartan_eq K Y).1
  have hUPth : UP.theta = P.cartanInvolution := funext fun Y => (P.toUnifiedCartan_eq Y).1
  refine ⟨rfl, rfl, rfl, rfl, hK.1, hP.1, ?_, ?_, ?_, ?_⟩
  · refine ⟨hK.2.1, ?_⟩
    rw [hUKth]
    exact kahler_cartanU_eq_cartanK K X
  · refine ⟨hK.2.2, ?_⟩
    rw [hUKth]
    exact kahler_cartanUPerp_eq_cartanP K X
  · refine ⟨hP.2.1, ?_⟩
    rw [hUPth]
    rfl
  · refine ⟨hP.2.2, ?_⟩
    rw [hUPth]
    rfl

/-- Concrete `2×2` specialization of `kahler_vs_parakahler_unified_cartan`
witnessing `stdKahler2` (`ε = -1`, `J = !![0, 1; -1, 0]`) vs `paraKahlerTriple2Witness`
(`ε = +1`, `K = !![1, 0; 0, -1]`). -/
theorem stdKahler2_vs_paraKahler2_unified_cartan (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (kahlerToUnifiedCartan stdKahler2).ε = -1 ∧
    (paraKahlerTriple2Witness.toUnifiedCartan).ε = 1 ∧
    stdKahler2.cartanU X =
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanK
        (kahlerCartanTheta stdKahler2) X ∧
    paraKahlerTriple2Witness.cartanK X =
      InfoGeometry.Canonical.KillingKostantCayleySiegelBridge.cartanK
        paraKahlerTriple2Witness.cartanInvolution X := by
  have h := kahler_vs_parakahler_unified_cartan stdKahler2 paraKahlerTriple2Witness X
  exact ⟨h.1, h.2.2.1, kahler_cartanU_eq_cartanK stdKahler2 X, rfl⟩

#print axioms brockett_double_comm_trace
#print axioms pauli_barrier_eq_hackl_bianchi_tableIV
#print axioms pauli_barrier_zero_of_pure
#print axioms pauli_barrier_max_mixed
#print axioms kahlerCartanTheta_involutive
#print axioms kahler_cartanU_eq_cartanK
#print axioms kahler_cartanUPerp_eq_cartanP
#print axioms kahler_vs_parakahler_unified_cartan

end CartanSplittingBridge

end

end InfoGeometry.QuantumGeometry.HacklBianchiKahlerGaussianBridge
