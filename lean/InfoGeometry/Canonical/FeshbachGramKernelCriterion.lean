/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FeshbachBoundaryCounterexamples
set_option autoImplicit false

open scoped BigOperators Matrix

namespace InfoGeometry.Canonical.FeshbachGramKernelCriterion

open InfoGeometry.Canonical.FeshbachBoundaryCounterexamples

private theorem sum_norm_sq_eq_zero_iff {n : ℕ} (w : Fin n → ℂ) :
    (∑ i : Fin n, ‖w i‖ ^ 2) = 0 ↔ w = 0 := by
  constructor
  · intro h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg (‖w j‖))).mp h i (Finset.mem_univ i)
    have hn : ‖w i‖ = 0 := by nlinarith [norm_nonneg (w i)]
    exact norm_eq_zero.mp hn
  · intro h
    simp [h]

private theorem sum_norm_sq_pos_iff {n : ℕ} (w : Fin n → ℂ) :
    0 < ∑ i : Fin n, ‖w i‖ ^ 2 ↔ w ≠ 0 := by
  constructor
  · intro h hw
    have hz := (sum_norm_sq_eq_zero_iff w).2 hw
    rw [hz] at h
    norm_num at h
  · intro hw
    have hnonneg : 0 ≤ ∑ i : Fin n, ‖w i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg (‖w i‖)
    by_contra hnot
    have hle : (∑ i : Fin n, ‖w i‖ ^ 2) ≤ 0 := le_of_not_gt hnot
    have hz : (∑ i : Fin n, ‖w i‖ ^ 2) = 0 := le_antisymm hle hnonneg
    exact hw ((sum_norm_sq_eq_zero_iff w).1 hz)

/-- The real Gram quadratic value is exactly the sum of the two model-space
norm squares and the complementary-space norm squares. -/
theorem hermitian_gram_re_eq_sum_norm_sq {n : ℕ}
    (P R : Matrix (Fin n) (Fin n) ℂ)
    (hPconj : Pᴴ = P) (hleft : (1 - P) * R = R)
    (v : Fin n → ℂ) :
    (star v ⬝ᵥ (((P + R)ᴴ * (P + R)).mulVec v)).re =
      (∑ i : Fin n, ‖(P.mulVec v) i‖ ^ 2) +
      (∑ i : Fin n, ‖(R.mulVec v) i‖ ^ 2) := by
  rw [hermitian_gram_quad_form P R hPconj hleft v, Complex.add_re]
  have hre : ∀ w : Fin n → ℂ, (star w ⬝ᵥ w).re = ∑ i : Fin n, ‖w i‖ ^ 2 := by
    intro w
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (star (w i) * w i).re = ‖w i‖ ^ 2
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre (P.mulVec v), hre (R.mulVec v)]

/-- Strict positivity of the sesquilinear Gram quadratic value is equivalent
to at least one of the model-space or complementary-space components being
nonzero. -/
theorem hermitian_gram_re_pos_iff {n : ℕ}
    (P R : Matrix (Fin n) (Fin n) ℂ)
    (hPconj : Pᴴ = P) (hleft : (1 - P) * R = R)
    (v : Fin n → ℂ) :
    0 < (star v ⬝ᵥ (((P + R)ᴴ * (P + R)).mulVec v)).re ↔
      P.mulVec v ≠ 0 ∨ R.mulVec v ≠ 0 := by
  rw [hermitian_gram_re_eq_sum_norm_sq P R hPconj hleft v]
  constructor
  · intro h
    by_contra hboth
    push Not at hboth
    have hP0 : (∑ i : Fin n, ‖(P.mulVec v) i‖ ^ 2) = 0 :=
      (sum_norm_sq_eq_zero_iff _).2 hboth.1
    have hR0 : (∑ i : Fin n, ‖(R.mulVec v) i‖ ^ 2) = 0 :=
      (sum_norm_sq_eq_zero_iff _).2 hboth.2
    rw [hP0, hR0] at h
    norm_num at h
  · intro h
    rcases h with hP | hR
    · have hPpos : 0 < ∑ i : Fin n, ‖(P.mulVec v) i‖ ^ 2 :=
        (sum_norm_sq_pos_iff _).2 hP
      have hRnonneg : 0 ≤ ∑ i : Fin n, ‖(R.mulVec v) i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg (‖(R.mulVec v) i‖)
      exact add_pos_of_pos_of_nonneg hPpos hRnonneg
    · have hRpos : 0 < ∑ i : Fin n, ‖(R.mulVec v) i‖ ^ 2 :=
        (sum_norm_sq_pos_iff _).2 hR
      have hPnonneg : 0 ≤ ∑ i : Fin n, ‖(P.mulVec v) i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg (‖(P.mulVec v) i‖)
      exact add_pos_of_nonneg_of_pos hPnonneg hRpos

/-- If the two component maps have trivial common kernel, their Gram quadratic
form is positive on every nonzero vector. -/
theorem hermitian_gram_re_pos_of_trivial_common_kernel {n : ℕ}
    (P R : Matrix (Fin n) (Fin n) ℂ)
    (hPconj : Pᴴ = P) (hleft : (1 - P) * R = R)
    (hker : ∀ v : Fin n → ℂ, P.mulVec v = 0 → R.mulVec v = 0 → v = 0)
    {v : Fin n → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (((P + R)ᴴ * (P + R)).mulVec v)).re := by
  rw [hermitian_gram_re_pos_iff P R hPconj hleft]
  by_contra h
  push Not at h
  exact hv (hker v h.1 h.2)

/-- Positive definiteness of the Gram quadratic form on nonzero vectors is
equivalent to triviality of the common kernel of the two component maps. -/
theorem hermitian_gram_re_pos_def_iff_trivial_common_kernel {n : ℕ}
    (P R : Matrix (Fin n) (Fin n) ℂ)
    (hPconj : Pᴴ = P) (hleft : (1 - P) * R = R) :
    (∀ v : Fin n → ℂ, v ≠ 0 →
      0 < (star v ⬝ᵥ (((P + R)ᴴ * (P + R)).mulVec v)).re) ↔
    (∀ v : Fin n → ℂ, P.mulVec v = 0 → R.mulVec v = 0 → v = 0) := by
  constructor
  · intro h v hPv hRv
    by_contra hv
    have hpos := h v hv
    have hcomponents := (hermitian_gram_re_pos_iff P R hPconj hleft v).1 hpos
    rcases hcomponents with hP0 | hR0
    · exact hP0 hPv
    · exact hR0 hRv
  · intro h v hv
    exact hermitian_gram_re_pos_of_trivial_common_kernel
      P R hPconj hleft h (v := v) hv

end InfoGeometry.Canonical.FeshbachGramKernelCriterion
