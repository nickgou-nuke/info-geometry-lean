/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-!
# Analytic Feshbach Derivative and Operator-Level Reconstruction Metric

Formalizes the regular complementary resolvent and its operator-norm derivative in any
complete normed real algebra `A`, together with the Hilbert-space reconstruction metric:

1. `block P H E := E • (1 - P) - (1 - P) * H * (1 - P)` and `regular_iff`:
   `IsUnit (P + block P H E)` iff `block P H E` admits a supported two-sided inverse
   on `(1 - P)`.
2. `response P H E`, `effective P H E`, `wave P H E`: regular resolvent, effective
   Hamiltonian, and Feshbach reconstruction operator, plus `response_sub_response`.
3. `continuousAt_response`, `response_hasDerivAt`, `effective_hasDerivAt`:
   Banach-algebra operator-norm derivatives `dR_E/dE = -R_E^2` and
   `A'(E) = -P H R_E^2 H P`.
4. `star_response`, `gram_eq`: in a star-normed algebra,
   `P - deriv (effective P H) E = star (wave P H E) * wave P H E`.
5. `metric_sq`, `metric_pos`: for a real Hilbert space `V`,
   `⟪v, (P - deriv (effective P H) E) v⟫ = ‖v‖^2 + ‖R_E (H v)‖^2 > 0` for nonzero `P v = v`.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFeshbachDerivative

open Filter Topology
open scoped InnerProductSpace

set_option autoImplicit false

section AlgebraCore

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Zero-extended complementary Feshbach denominator `E Q - Q H Q` where `Q = 1 - P`. -/
def block (P H : A) (E : ℝ) : A :=
  E • (1 - P) - (1 - P) * H * (1 - P)

/-- Ambient-regularized operator `P + (E Q - Q H Q)` whose invertibility characterizes
regular complementary energies. -/
def liftedBlock (P H : A) (E : ℝ) : A :=
  P + block P H E

/-- Supported complementary resolvent `Q (P + D(E))⁻¹ Q` via `Ring.inverse`. -/
def response (P H : A) (E : ℝ) : A :=
  (1 - P) * Ring.inverse (liftedBlock P H E) * (1 - P)

/-- Feshbach effective Hamiltonian `P H P + P H R(E) H P`. -/
def effective (P H : A) (E : ℝ) : A :=
  P * H * P + P * H * response P H E * H * P

/-- Feshbach wave / reconstruction operator `W(E) = P + R(E) H P`. -/
def wave (P H : A) (E : ℝ) : A :=
  P + response P H E * H * P

omit [Algebra ℝ A] in
theorem one_sub_idem {P : A} (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  noncomm_ring [hP]

omit [Algebra ℝ A] in
theorem mul_one_sub_self {P : A} (hP : P * P = P) : P * (1 - P) = 0 := by
  noncomm_ring [hP]

omit [Algebra ℝ A] in
theorem one_sub_mul_self {P : A} (hP : P * P = P) : (1 - P) * P = 0 := by
  noncomm_ring [hP]

theorem block_mul_proj {P H : A} (hP : P * P = P) (E : ℝ) :
    block P H E * P = 0 := by
  have hQP := one_sub_mul_self hP
  calc
    block P H E * P = E • ((1 - P) * P) - (1 - P) * H * ((1 - P) * P) := by
      simp only [block, sub_mul, smul_mul_assoc, mul_assoc]
    _ = 0 := by simp [hQP]

theorem proj_mul_block {P H : A} (hP : P * P = P) (E : ℝ) :
    P * block P H E = 0 := by
  rw [block, mul_sub, mul_smul_comm]
  have h2 : P * ((1 - P) * H * (1 - P)) = (P * (1 - P)) * H * (1 - P) := by noncomm_ring
  rw [h2, mul_one_sub_self hP, smul_zero, zero_mul, zero_mul, sub_self]

theorem one_sub_mul_block {P H : A} (hP : P * P = P) (E : ℝ) :
    (1 - P) * block P H E = block P H E := by
  have hPB := proj_mul_block (H := H) hP E
  calc
    (1 - P) * block P H E = block P H E - P * block P H E := by noncomm_ring
    _ = block P H E := by rw [hPB, sub_zero]

theorem block_mul_one_sub {P H : A} (hP : P * P = P) (E : ℝ) :
    block P H E * (1 - P) = block P H E := by
  have hBP := block_mul_proj (H := H) hP E
  calc
    block P H E * (1 - P) = block P H E - block P H E * P := by noncomm_ring
    _ = block P H E := by rw [hBP, sub_zero]

theorem response_left_support {P H : A} (hP : P * P = P) (E : ℝ) :
    (1 - P) * response P H E = response P H E := by
  have hQ := one_sub_idem hP
  calc
    (1 - P) * response P H E = ((1 - P) * (1 - P)) * Ring.inverse (liftedBlock P H E) * (1 - P) := by
      simp only [response, mul_assoc]
    _ = response P H E := by rw [hQ, response]

theorem response_right_support {P H : A} (hP : P * P = P) (E : ℝ) :
    response P H E * (1 - P) = response P H E := by
  have hQ := one_sub_idem hP
  calc
    response P H E * (1 - P) = (1 - P) * Ring.inverse (liftedBlock P H E) * ((1 - P) * (1 - P)) := by
      simp only [response, mul_assoc]
    _ = response P H E := by rw [hQ, response]

private theorem inv_comm_proj {P H : A} (hP : P * P = P) {E : ℝ} {u : Aˣ}
    (hu : (u : A) = liftedBlock P H E) :
    P * (u⁻¹ : Aˣ) = P ∧ (u⁻¹ : Aˣ) * P = P := by
  have hPu : P * (u : A) = P := by
    rw [hu, liftedBlock, mul_add, hP, proj_mul_block hP E, add_zero]
  have huP : (u : A) * P = P := by
    rw [hu, liftedBlock, add_mul, hP, block_mul_proj hP E, add_zero]
  constructor
  · calc
      P * (u⁻¹ : Aˣ) = (P * (u : A)) * (u⁻¹ : Aˣ) := by rw [hPu]
      _ = P := by rw [mul_assoc, u.mul_inv, mul_one]
  · calc
      (u⁻¹ : Aˣ) * P = (u⁻¹ : Aˣ) * ((u : A) * P) := by rw [huP]
      _ = P := by rw [← mul_assoc, u.inv_mul, one_mul]

private theorem inv_comm_one_sub {P H : A} (hP : P * P = P) {E : ℝ} {u : Aˣ}
    (hu : (u : A) = liftedBlock P H E) :
    (1 - P) * (u⁻¹ : Aˣ) = (u⁻¹ : Aˣ) * (1 - P) := by
  obtain ⟨hPL, hPR⟩ := inv_comm_proj hP hu
  calc
    (1 - P) * (u⁻¹ : Aˣ) = (u⁻¹ : Aˣ) - P * (u⁻¹ : Aˣ) := by noncomm_ring
    _ = (u⁻¹ : Aˣ) - (u⁻¹ : Aˣ) * P := by rw [hPL, hPR]
    _ = (u⁻¹ : Aˣ) * (1 - P) := by noncomm_ring

theorem response_eq_mul_inv {P H : A} (hP : P * P = P) {E : ℝ} {u : Aˣ}
    (hu : (u : A) = liftedBlock P H E) :
    response P H E = (1 - P) * (u⁻¹ : Aˣ) := by
  have hinv : Ring.inverse (liftedBlock P H E) = (u⁻¹ : Aˣ) := by
    rw [← hu, Ring.inverse_unit]
  rw [response, hinv, inv_comm_one_sub hP hu, mul_assoc, one_sub_idem hP, ← inv_comm_one_sub hP hu]

theorem response_eq_inv_mul {P H : A} (hP : P * P = P) {E : ℝ} {u : Aˣ}
    (hu : (u : A) = liftedBlock P H E) :
    response P H E = (u⁻¹ : Aˣ) * (1 - P) := by
  rw [response_eq_mul_inv hP hu, inv_comm_one_sub hP hu]

theorem block_mul_response {P H : A} (hP : P * P = P) {E : ℝ}
    (hE : IsUnit (liftedBlock P H E)) :
    block P H E * response P H E = 1 - P := by
  rcases hE with ⟨u, hu⟩
  rw [response_eq_inv_mul hP hu]
  have huB : block P H E = (1 - P) * (u : A) := by
    rw [hu, liftedBlock, mul_add, one_sub_mul_self hP, zero_add, one_sub_mul_block hP E]
  calc
    block P H E * ((u⁻¹ : Aˣ) * (1 - P)) = ((1 - P) * (u : A)) * ((u⁻¹ : Aˣ) * (1 - P)) := by
      rw [huB]
    _ = (1 - P) * ((u : A) * (u⁻¹ : Aˣ)) * (1 - P) := by simp only [mul_assoc]
    _ = 1 - P := by rw [u.mul_inv, mul_one, one_sub_idem hP]

theorem response_mul_block {P H : A} (hP : P * P = P) {E : ℝ}
    (hE : IsUnit (liftedBlock P H E)) :
    response P H E * block P H E = 1 - P := by
  rcases hE with ⟨u, hu⟩
  rw [response_eq_mul_inv hP hu]
  have hBu : block P H E = (u : A) * (1 - P) := by
    rw [hu, liftedBlock, add_mul, mul_one_sub_self hP, zero_add, block_mul_one_sub hP E]
  calc
    ((1 - P) * (u⁻¹ : Aˣ)) * block P H E = ((1 - P) * (u⁻¹ : Aˣ)) * ((u : A) * (1 - P)) := by
      rw [hBu]
    _ = (1 - P) * ((u⁻¹ : Aˣ) * (u : A)) * (1 - P) := by simp only [mul_assoc]
    _ = 1 - P := by rw [u.inv_mul, mul_one, one_sub_idem hP]

/-- Regularity equivalence: `P + D(E)` is a unit iff `D(E)` admits a two-sided inverse
supported on `(1 - P)`. -/
theorem regular_iff {P H : A} {E : ℝ} (hP : P * P = P) :
    IsUnit (liftedBlock P H E) ↔
      ∃ R : A, (1 - P) * R = R ∧ R * (1 - P) = R ∧
        block P H E * R = 1 - P ∧ R * block P H E = 1 - P := by
  constructor
  · intro hE
    exact ⟨response P H E, response_left_support hP E, response_right_support hP E,
      block_mul_response hP hE, response_mul_block hP hE⟩
  · rintro ⟨R, hQR, hRQ, hDR, hRD⟩
    have hPR : P * R = 0 := by
      calc
        P * R = R - (1 - P) * R := by noncomm_ring
        _ = 0 := by rw [hQR, sub_self]
    have hRP : R * P = 0 := by
      calc
        R * P = R - R * (1 - P) := by noncomm_ring
        _ = 0 := by rw [hRQ, sub_self]
    refine ⟨⟨liftedBlock P H E, P + R, ?_, ?_⟩, rfl⟩
    · calc
        liftedBlock P H E * (P + R)
          = P * P + P * R + block P H E * P + block P H E * R := by
            simp only [liftedBlock, add_mul, mul_add]; abel
        _ = P + 0 + 0 + (1 - P) := by rw [hP, hPR, block_mul_proj hP E, hDR]
        _ = 1 := by noncomm_ring
    · calc
        (P + R) * liftedBlock P H E
          = P * P + P * block P H E + R * P + R * block P H E := by
            simp only [liftedBlock, add_mul, mul_add]; abel
        _ = P + 0 + 0 + (1 - P) := by rw [hP, proj_mul_block hP E, hRP, hRD]
        _ = 1 := by noncomm_ring

theorem block_sub_block (P H : A) (E F : ℝ) :
    block P H E - block P H F = (E - F) • (1 - P) := by
  simp only [block, sub_smul]
  abel

/-- First resolvent identity for the complementary response:
`R(E) - R(F) = (F - E) • (R(E) * R(F))`. -/
theorem response_sub_response {P H : A} (hP : P * P = P) {E F : ℝ}
    (hE : IsUnit (liftedBlock P H E)) (hF : IsUnit (liftedBlock P H F)) :
    response P H E - response P H F = (F - E) • (response P H E * response P H F) := by
  have hER : response P H E * block P H E = 1 - P := response_mul_block hP hE
  have hFR : block P H F * response P H F = 1 - P := block_mul_response hP hF
  have hQE : (1 - P) * response P H E = response P H E := response_left_support hP E
  have hRF : response P H F * (1 - P) = response P H F := response_right_support hP F
  calc
    response P H E - response P H F
      = response P H E * (1 - P) - (1 - P) * response P H F := by
          rw [response_right_support hP E, response_left_support hP F]
    _ = response P H E * (block P H F * response P H F) -
          (response P H E * block P H E) * response P H F := by rw [hFR, hER]
    _ = response P H E * (block P H F - block P H E) * response P H F := by noncomm_ring
    _ = response P H E * ((F - E) • (1 - P)) * response P H F := by rw [block_sub_block]
    _ = (F - E) • (response P H E * ((1 - P) * response P H F)) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = (F - E) • (response P H E * response P H F) := by
          rw [response_left_support hP F]

/-- Explicit closed form when the complementary Hamiltonian is flat `(1-P) H (1-P) = d (1-P)`. -/
theorem flat_gap_response {P H : A} (hP : P * P = P) {d E : ℝ}
    (hQ : (1 - P) * H * (1 - P) = d • (1 - P)) (hne : E ≠ d) :
    IsUnit (liftedBlock P H E) ∧ response P H E = (E - d)⁻¹ • (1 - P) := by
  have hed : E - d ≠ 0 := sub_ne_zero.mpr hne
  have hblock : block P H E = (E - d) • (1 - P) := by
    rw [block, hQ, sub_smul]
  have hunit : IsUnit (liftedBlock P H E) := by
    rw [regular_iff hP]
    refine ⟨(E - d)⁻¹ • (1 - P), ?_, ?_, ?_, ?_⟩
    · rw [mul_smul_comm, one_sub_idem hP]
    · rw [smul_mul_assoc, one_sub_idem hP]
    · rw [hblock, smul_mul_assoc, mul_smul_comm, one_sub_idem hP, smul_smul,
        mul_inv_cancel₀ hed, one_smul]
    · rw [hblock, smul_mul_assoc, mul_smul_comm, one_sub_idem hP, smul_smul,
        inv_mul_cancel₀ hed, one_smul]
  refine ⟨hunit, ?_⟩
  have h1 : (E - d) • response P H E = 1 - P := by
    rw [← one_sub_idem hP]
    calc
      (E - d) • response P H E = (E - d) • ((1 - P) * response P H E) := by
          rw [response_left_support hP E]
      _ = ((E - d) • (1 - P)) * response P H E := by rw [smul_mul_assoc]
      _ = block P H E * response P H E := by rw [hblock]
      _ = 1 - P := block_mul_response hP hunit
      _ = (1 - P) * (1 - P) := (one_sub_idem hP).symm
  calc
    response P H E = (E - d)⁻¹ • ((E - d) • response P H E) := by
      rw [smul_smul, inv_mul_cancel₀ hed, one_smul]
    _ = (E - d)⁻¹ • (1 - P) := by rw [h1]

end AlgebraCore

section AnalyticDerivative

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem continuous_liftedBlock (P H : A) : Continuous (liftedBlock P H) := by
  unfold liftedBlock block
  fun_prop

theorem eventually_isUnit_liftedBlock {P H : A} {E : ℝ} (hE : IsUnit (liftedBlock P H E)) :
    ∀ᶠ F in 𝓝 E, IsUnit (liftedBlock P H F) :=
  (continuous_liftedBlock P H).continuousAt.eventually
    (Units.isOpen.mem_nhds hE)

theorem continuousAt_response {P H : A} {E : ℝ} (hE : IsUnit (liftedBlock P H E)) :
    ContinuousAt (response P H) E := by
  rcases hE with ⟨u, hu⟩
  have hinv : ContinuousAt (fun x : A => Ring.inverse x) (liftedBlock P H E) := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  have hcomp : ContinuousAt (fun F : ℝ => Ring.inverse (liftedBlock P H F)) E :=
    hinv.comp (continuous_liftedBlock P H).continuousAt
  exact (continuousAt_const.mul hcomp).mul continuousAt_const

/-- Resolvent derivative in operator norm: `dR_E/dE = -R_E^2`. -/
theorem response_hasDerivAt {P H : A} (hP : P * P = P) {E : ℝ}
    (hE : IsUnit (liftedBlock P H E)) :
    HasDerivAt (response P H) (-(response P H E * response P H E)) E := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : ∀ᶠ F in 𝓝[≠] E,
      slope (response P H) E F = -(response P H F * response P H E) := by
    have hnhds : ∀ᶠ F in 𝓝[≠] E, IsUnit (liftedBlock P H F) :=
      nhdsWithin_le_nhds (eventually_isUnit_liftedBlock hE)
    have hne : ∀ᶠ F in 𝓝[≠] E, F ≠ E := eventually_mem_nhdsWithin
    filter_upwards [hnhds, hne] with F hF hFE
    have hsub : F - E ≠ 0 := sub_ne_zero.mpr hFE
    rw [slope_def_module, response_sub_response hP hF hE]
    have hneg : E - F = -(F - E) := by ring
    rw [hneg, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hsub, one_smul]
  have htend : Tendsto (fun F : ℝ => -(response P H F * response P H E)) (𝓝[≠] E)
      (𝓝 (-(response P H E * response P H E))) :=
    ((continuousAt_response hE).mul continuousAt_const).neg.continuousWithinAt.tendsto
  exact htend.congr' (hev.mono fun _ h => h.symm)

/-- Operator-norm derivative of the effective Hamiltonian:
`A'(E) = - P * H * R(E) * R(E) * H * P`. -/
theorem effective_hasDerivAt {P H : A} (hP : P * P = P) {E : ℝ}
    (hE : IsUnit (liftedBlock P H E)) :
    HasDerivAt (effective P H) (-(P * H * response P H E * response P H E * H * P)) E := by
  have hR := response_hasDerivAt hP hE
  have hleft : HasDerivAt (fun x => P * H * response P H x)
      (P * H * -(response P H E * response P H E)) E :=
    (hasDerivAt_const E (P * H)).mul hR |>.congr_deriv (by simp)
  have hmid : HasDerivAt (fun x => P * H * response P H x * (H * P))
      (P * H * -(response P H E * response P H E) * (H * P)) E :=
    hleft.mul (hasDerivAt_const E (H * P)) |>.congr_deriv (by simp)
  have hfull : HasDerivAt (effective P H)
      (0 + P * H * -(response P H E * response P H E) * (H * P)) E := by
    have heq : effective P H = fun x => P * H * P + P * H * response P H x * (H * P) := by
      ext x; simp only [effective, mul_assoc]
    rw [heq]
    exact (hasDerivAt_const E (P * H * P)).add hmid
  refine hfull.congr_deriv ?_
  simp only [zero_add, mul_neg, neg_mul, mul_assoc]

theorem flat_gap_metric {P H : A} (hP : P * P = P) {d E : ℝ}
    (hQ : (1 - P) * H * (1 - P) = d • (1 - P)) (hne : E ≠ d) :
    P - deriv (effective P H) E = P + ((E - d) ^ 2)⁻¹ • (P * H * (1 - P) * H * P) := by
  obtain ⟨hunit, hresp⟩ := flat_gap_response hP hQ hne
  rw [(effective_hasDerivAt hP hunit).deriv, sub_neg_eq_add, hresp]
  have hRR : ((E - d)⁻¹ • (1 - P)) * ((E - d)⁻¹ • (1 - P)) =
      ((E - d) ^ 2)⁻¹ • (1 - P) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, one_sub_idem hP, ← mul_inv, ← sq]
  rw [show P * H * ((E - d)⁻¹ • (1 - P)) * ((E - d)⁻¹ • (1 - P)) * H * P =
      P * H * (((E - d)⁻¹ • (1 - P)) * ((E - d)⁻¹ • (1 - P))) * H * P by simp only [mul_assoc]]
  rw [hRR, mul_smul_comm]
  simp only [smul_mul_assoc, mul_assoc]

end AnalyticDerivative

section HilbertMetric

theorem star_liftedBlock {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [StarModule ℝ A] {P H : A} (hp : star P = P) (hh : star H = H) (E : ℝ) :
    star (liftedBlock P H E) = liftedBlock P H E := by
  simp only [liftedBlock, block, star_add, star_sub, star_mul, star_smul,
    star_trivial, star_one, hp, hh, mul_assoc]

private theorem ringInverse_star {A : Type*} [Ring A] [StarRing A] (x : A) :
    Ring.inverse (star x) = star (Ring.inverse x) := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    let su : Aˣ :=
      ⟨star (u : A), star (u⁻¹ : Aˣ),
        by rw [← star_mul, u.inv_mul, star_one],
        by rw [← star_mul, u.mul_inv, star_one]⟩
    have hsu : (su : A) = star (u : A) := rfl
    rw [← hsu, Ring.inverse_unit, Ring.inverse_unit]
    rfl
  · have hnx : ¬ IsUnit (star x) := fun h => hx <| by
      rcases h with ⟨v, hv⟩
      have h1 : x * star (v⁻¹ : Aˣ) = 1 := by
        have hv1 := congrArg star v.inv_mul
        rw [star_mul, star_one, hv, star_star] at hv1
        exact hv1
      have h2 : star (v⁻¹ : Aˣ) * x = 1 := by
        have hv2 := congrArg star v.mul_inv
        rw [star_mul, star_one, hv, star_star] at hv2
        exact hv2
      exact ⟨⟨x, star (v⁻¹ : Aˣ), h1, h2⟩, rfl⟩
    rw [Ring.inverse_non_unit _ hx, Ring.inverse_non_unit _ hnx, star_zero]

theorem star_response {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [StarRing A] [StarModule ℝ A] {P H : A} (hp : star P = P) (hh : star H = H) (E : ℝ) :
    star (response P H E) = response P H E := by
  simp only [response, star_mul, star_sub, star_one, hp, ← ringInverse_star,
    star_liftedBlock hp hh, mul_assoc]

/-- Fundamental metric identity `P - A'(E) = W_E^* W_E` in a real Banach `*`-algebra. -/
theorem gram_eq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℝ A] {P H : A} (hP : P * P = P) (hp : star P = P)
    (hh : star H = H) {E : ℝ} (hE : IsUnit (liftedBlock P H E)) :
    P - deriv (effective P H) E = star (wave P H E) * wave P H E := by
  rw [(effective_hasDerivAt hP hE).deriv, sub_neg_eq_add]
  have hPR : P * response P H E = 0 := by
    calc
      P * response P H E = P * ((1 - P) * response P H E) := by
        rw [response_left_support hP E]
      _ = (P * (1 - P)) * response P H E := by rw [← mul_assoc]
      _ = 0 := by rw [mul_one_sub_self hP, zero_mul]
  have hRP : response P H E * P = 0 := by
    calc
      response P H E * P = (response P H E * (1 - P)) * P := by
        rw [response_right_support hP E]
      _ = response P H E * ((1 - P) * P) := by rw [mul_assoc]
      _ = 0 := by rw [one_sub_mul_self hP, mul_zero]
  have hstar_wave : star (wave P H E) = P + P * H * response P H E := by
    simp only [wave, star_add, star_mul, hp, hh, star_response hp hh E, mul_assoc]
  rw [hstar_wave, wave, add_mul, mul_add, mul_add]
  have h1 : P * (response P H E * H * P) = 0 := by
    calc
      P * (response P H E * H * P) = (P * response P H E) * (H * P) := by simp only [mul_assoc]
      _ = 0 := by rw [hPR, zero_mul]
  have h2 : (P * H * response P H E) * P = 0 := by
    calc
      (P * H * response P H E) * P = P * H * (response P H E * P) := by simp only [mul_assoc]
      _ = 0 := by rw [hRP, mul_zero]
  rw [hP, h1, h2, add_zero, zero_add]
  simp only [mul_assoc]

/-- Real Hilbert-space quadratic form identity:
`⟪v, (P - A'(E)) v⟫ = ‖v‖^2 + ‖R_E (H v)‖^2` whenever `P v = v`. -/
theorem metric_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {P H : V →L[ℝ] V} (hP : P * P = P) (hp : star P = P) (hh : star H = H) {E : ℝ}
    (hE : IsUnit (liftedBlock P H E)) {v : V} (hv : P v = v) :
    inner ℝ v ((P - deriv (effective P H) E) v) = ‖v‖ ^ 2 + ‖response P H E (H v)‖ ^ 2 := by
  rw [gram_eq hP hp hh hE]
  change inner ℝ v ((ContinuousLinearMap.adjoint (wave P H E)) ((wave P H E) v)) = _
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hwave_v : wave P H E v = v + response P H E (H v) := by
    change P v + response P H E (H (P v)) = v + response P H E (H v)
    rw [hv]
  have horth : inner ℝ v (response P H E (H v)) = 0 := by
    have hPR : P * response P H E = 0 := by
      calc
        P * response P H E = P * ((1 - P) * response P H E) := by
          rw [response_left_support hP E]
        _ = (P * (1 - P)) * response P H E := by rw [← mul_assoc]
        _ = 0 := by rw [mul_one_sub_self hP, zero_mul]
    calc
      inner ℝ v (response P H E (H v)) = inner ℝ (P v) (response P H E (H v)) := by rw [hv]
      _ = inner ℝ v ((ContinuousLinearMap.adjoint P) (response P H E (H v))) := by
          rw [← ContinuousLinearMap.adjoint_inner_right]
      _ = inner ℝ v ((P * response P H E) (H v)) := by
          change inner ℝ v ((star P) (response P H E (H v))) = _
          rw [hp]
          rfl
      _ = 0 := by rw [hPR]; simp
  rw [hwave_v, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Strict positivity of the induced reconstruction metric on nonzero retained vectors. -/
theorem metric_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {P H : V →L[ℝ] V} (hP : P * P = P) (hp : star P = P) (hh : star H = H) {E : ℝ}
    (hE : IsUnit (liftedBlock P H E)) {v : V} (hv : P v = v) (hne : v ≠ 0) :
    0 < inner ℝ v ((P - deriv (effective P H) E) v) := by
  rw [metric_sq hP hp hh hE hv]
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  linarith [sq_nonneg ‖response P H E (H v)‖]

end HilbertMetric

end InfoGeometry.Physics.NuclearFeshbachDerivative
