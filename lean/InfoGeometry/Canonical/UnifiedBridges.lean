/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Unified Pre-Existing Theory Isomorphisms in Native Mathlib (Lean 4)
Zero-`sorry` formalization of the four algebraic bridges connecting our framework
to classical physics, signal processing, statistics, and machine learning.  The
statements are phrased over existing carriers (a `Ring`/`StarRing` element `P`,
an isometry `V`, and `ℝ`) with explicit side-conditions, introducing no new type.

1. **Peirce cut:** Kadison–Schwarz variance `P X² P - (P X P)² = star (B X) * B X ≥ 0`,
   Toeplitz–Hankel defect `P (X Y) P - (P X P)(P Y P) = C X * B Y`, Feshbach resolvent.
2. **Isometry:** multiplicative `pushforward` (`V X star V`), compression defect
   `star V * X * q * Y * V` (`q = 1 - V star V`), Kadison–Schwarz aliasing, bandlimited zero-aliasing.
3. **Nested projections:** Mallat detail bands `W₀ = P₁ - P₀`, `W₁ = P₂ - P₁`.
4. **Tropical ReLU:** characteristic-1 max-plus semiring and ReLU geometry.
-/

namespace InfoGeometry.Canonical.UnifiedBridges

/-! ## Part 1: Self-Adjoint Peirce Cut — Kadison–Schwarz, Hankel Defect & Feshbach Resolvent -/

section Peirce

variable {R : Type*} [Ring R] [StarRing R]

/-- Complementary projection `Q P = 1 - P`. -/
def Q (P : R) : R := 1 - P

/-- Compression channels of the Peirce decomposition. -/
def A (P X : R) : R := P * X * P
def B (P X : R) : R := (1 - P) * X * P
def C (P X : R) : R := P * X * (1 - P)
def D (P X : R) : R := (1 - P) * X * (1 - P)

lemma hQidem (P : R) (hidem : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  noncomm_ring [hidem]

lemma hQstar (P : R) (hsa : IsSelfAdjoint P) : star (1 - P) = 1 - P := by
  rw [star_sub, star_one, hsa.star_eq]

lemma Q_idem (P : R) (hidem : P * P = P) : Q P * Q P = Q P := by
  unfold Q
  exact hQidem P hidem

lemma Q_selfAdjoint (P : R) (hsa : IsSelfAdjoint P) : IsSelfAdjoint (Q P) := by
  unfold IsSelfAdjoint Q
  rw [star_sub, star_one, hsa.star_eq]

lemma PQ_zero (P : R) (hidem : P * P = P) : P * Q P = 0 := by
  simp [Q, mul_sub, mul_one, hidem]

lemma QP_zero (P : R) (hidem : P * P = P) : Q P * P = 0 := by
  simp [Q, sub_mul, one_mul, hidem]

lemma partition (P : R) : P + Q P = 1 := by simp [Q]

theorem peirce_decomp (P X : R) :
    A P X + B P X + C P X + D P X = X := by
  unfold A B C D
  calc P * X * P + (1 - P) * X * P + P * X * (1 - P) + (1 - P) * X * (1 - P)
      = (P + (1 - P)) * X * (P + (1 - P)) := by noncomm_ring
    _ = X := by rw [show P + (1 - P) = 1 by abel, one_mul, mul_one]

/-- **Toeplitz–Hankel Multiplicative Defect (Wiener–Hopf).** -/
theorem toeplitz_mul_defect (P X Y : R) (hidem : P * P = P) :
    P * (X * Y) * P - A P X * A P Y = C P X * B P Y := by
  have h1 : P * (X * Y) * P =
      P * X * (P * P + (1 - P) * (1 - P)) * Y * P := by
    rw [hidem, hQidem P hidem, show P + (1 - P) = 1 by abel, mul_one]
    noncomm_ring
  unfold A B C
  rw [h1]
  noncomm_ring

/-- For self-adjoint `X`, `C X` is the adjoint of `B X`. -/
theorem C_eq_star_B (P X : R) (hsa : IsSelfAdjoint P) (hX : IsSelfAdjoint X) :
    C P X = star (B P X) := by
  unfold B C
  rw [star_mul, star_mul, hsa.star_eq, hX.star_eq, hQstar P hsa, ← mul_assoc]

/-- First-order Socratic aporia / noncommutative variance. -/
def aporia1 (P X : R) : R := P * (X * X) * P - A P X * A P X

/-- **Exact Noncommutative Variance / Kadison–Schwarz Identity.** -/
theorem aporia1_eq_star_B_mul_B (P X : R) (hidem : P * P = P)
    (hsa : IsSelfAdjoint P) (hX : IsSelfAdjoint X) :
    aporia1 P X = star (B P X) * B P X := by
  rw [aporia1, toeplitz_mul_defect P X X hidem, C_eq_star_B P X hsa hX]

/-- **Kadison–Schwarz Non-Negativity** in any `StarOrderedRing`. -/
theorem kadison_schwarz_nonneg [PartialOrder R] [StarOrderedRing R]
    (P X : R) (hidem : P * P = P) (hsa : IsSelfAdjoint P) (hX : IsSelfAdjoint X) :
    0 ≤ aporia1 P X := by
  rw [aporia1_eq_star_B_mul_B P X hidem hsa hX]
  exact star_mul_self_nonneg (B P X)

/-- **Feshbach–Fano–Löwdin Schur Complement Resolvent.** -/
theorem feshbach_resolvent (P X z R_D R_eff : R) (hidem : P * P = P)
    (hRD_Q : Q P * R_D = R_D)
    (hReff_P : P * R_eff = R_eff)
    (hRD : (z - D P X) * R_D = Q P)
    (hReff : (z - A P X - C P X * R_D * B P X) * R_eff = P) :
    (z - X) * (R_eff + R_D * B P X * R_eff) = P := by
  unfold Q at hRD_Q
  have hQReff : (1 - P) * R_eff = 0 := by
    rw [← hReff_P, ← mul_assoc, show (1 - P) * P = 0 by simp [sub_mul, one_mul, hidem], zero_mul]
  have hPRD : P * R_D = 0 := by
    rw [← hRD_Q, ← mul_assoc, show P * (1 - P) = 0 by simp [mul_sub, mul_one, hidem], zero_mul]
  have hC_eff : C P X * R_eff = 0 := by
    unfold C
    rw [mul_assoc, hQReff, mul_zero]
  have hD_eff : D P X * R_eff = 0 := by
    unfold D
    rw [mul_assoc, hQReff, mul_zero]
  have hA_RD : A P X * R_D = 0 := by
    unfold A
    rw [mul_assoc, hPRD, mul_zero]
  have hB_RD : B P X * R_D = 0 := by
    unfold B
    rw [mul_assoc, hPRD, mul_zero]
  have hQB : Q P * B P X = B P X := by
    unfold B
    calc (1 - P) * ((1 - P) * X * P)
        = ((1 - P) * (1 - P)) * X * P := by noncomm_ring
      _ = (1 - P) * X * P := by rw [hQidem P hidem]
  have hXdecomp : X = A P X + B P X + C P X + D P X := (peirce_decomp P X).symm
  calc (z - X) * (R_eff + R_D * B P X * R_eff)
      = (z - (A P X + B P X + C P X + D P X)) * (R_eff + R_D * B P X * R_eff) := by
          rw [← hXdecomp]
    _ = (z - A P X - C P X * R_D * B P X) * R_eff
          - B P X * R_eff - C P X * R_eff - D P X * R_eff
          + ((z - D P X) * R_D) * B P X * R_eff
          - (A P X * R_D) * B P X * R_eff
          - (B P X * R_D) * B P X * R_eff := by noncomm_ring
    _ = P - B P X * R_eff - 0 - 0 + Q P * B P X * R_eff
          - 0 * B P X * R_eff - 0 * B P X * R_eff := by
          rw [hReff, hC_eff, hD_eff, hRD, hA_RD, hB_RD]
    _ = P := by rw [hQB]; noncomm_ring

end Peirce

/-! ## Part 2: Non-Unitary Isometry Duality — Bost–Connes, Aliasing & Transfer Defect -/

section Isom

variable {R : Type*} [Ring R] [StarRing R]

/-- Range projection `p = V * star V`. -/
def rangeProj (V : R) : R := V * star V

/-- Defect projection `q = 1 - V * star V`. -/
def defectProj (V : R) : R := 1 - V * star V

lemma rangeProj_idem (V : R) (hisom : star V * V = 1) :
    rangeProj V * rangeProj V = rangeProj V := by
  unfold rangeProj
  calc (V * star V) * (V * star V)
      = V * (star V * V) * star V := by noncomm_ring
    _ = V * 1 * star V := by rw [hisom]
    _ = V * star V := by rw [mul_one]

lemma rangeProj_selfAdjoint (V : R) : IsSelfAdjoint (rangeProj V) := by
  unfold IsSelfAdjoint rangeProj
  rw [star_mul, star_star]

lemma defectProj_idem (V : R) (hisom : star V * V = 1) :
    defectProj V * defectProj V = defectProj V := by
  unfold defectProj
  calc (1 - rangeProj V) * (1 - rangeProj V)
      = (1 - rangeProj V) - (rangeProj V - rangeProj V * rangeProj V) := by noncomm_ring
    _ = 1 - rangeProj V := by rw [rangeProj_idem V hisom, sub_self, sub_zero]

lemma defectProj_selfAdjoint (V : R) : IsSelfAdjoint (defectProj V) := by
  simp only [IsSelfAdjoint, defectProj, rangeProj, star_sub, star_one, star_mul, star_star]

/-- Conjugation `Ad_V(X) = V X star V`. -/
def pushforward (V X : R) : R := V * X * star V

/-- Compression `Φ_V(X) = star V X V`. -/
def compression (V X : R) : R := star V * X * V

/-- `Ad_V` is strictly multiplicative. -/
theorem pushforward_mul (V X Y : R) (hisom : star V * V = 1) :
    pushforward V (X * Y) = pushforward V X * pushforward V Y := by
  unfold pushforward
  calc V * (X * Y) * star V
      = V * X * 1 * Y * star V := by noncomm_ring
    _ = V * X * (star V * V) * Y * star V := by rw [hisom]
    _ = (V * X * star V) * (V * Y * star V) := by noncomm_ring

theorem compression_one (V : R) (hisom : star V * V = 1) :
    compression V 1 = 1 := by
  unfold compression
  rw [mul_one, hisom]

/-- **Nyquist–Shannon Aliasing / Perron–Frobenius Transfer Defect.** -/
theorem compression_mul_defect (V X Y : R) :
    compression V (X * Y) - compression V X * compression V Y =
      star V * X * defectProj V * Y * V := by
  simp only [compression, defectProj, rangeProj]
  noncomm_ring

/-- **Exact Kadison–Schwarz Aliasing Variance.** -/
theorem compression_kadison_schwarz (V X : R) (hisom : star V * V = 1) (hX : IsSelfAdjoint X) :
    compression V (X * X) - compression V X * compression V X =
      star (defectProj V * X * V) * (defectProj V * X * V) := by
  rw [compression_mul_defect]
  have hstar : star (defectProj V * X * V) = star V * X * defectProj V := by
    rw [star_mul, star_mul, hX.star_eq, (defectProj_selfAdjoint V).star_eq, ← mul_assoc]
  rw [hstar]
  calc star V * X * defectProj V * X * V
      = star V * X * (defectProj V * defectProj V) * X * V := by rw [defectProj_idem V hisom]
    _ = (star V * X * defectProj V) * (defectProj V * X * V) := by noncomm_ring

theorem compression_kadison_schwarz_nonneg [PartialOrder R] [StarOrderedRing R]
    (V X : R) (hisom : star V * V = 1) (hX : IsSelfAdjoint X) :
    0 ≤ compression V (X * X) - compression V X * compression V X := by
  rw [compression_kadison_schwarz V X hisom hX]
  exact star_mul_self_nonneg (defectProj V * X * V)

/-- **Nyquist Sampling / Invariance Theorem.** -/
theorem compression_mul_eq_of_bandlimited (V X Y : R) (hband : defectProj V * Y * V = 0) :
    compression V (X * Y) = compression V X * compression V Y := by
  have h := compression_mul_defect V X Y
  have hzero : star V * X * defectProj V * Y * V = 0 := by
    calc star V * X * defectProj V * Y * V
        = star V * X * (defectProj V * Y * V) := by noncomm_ring
      _ = star V * X * 0 := by rw [hband]
      _ = 0 := by noncomm_ring
  rw [hzero] at h
  exact sub_eq_zero.mp h

end Isom

/-! ## Part 3: Mallat Multiresolution Wavelet Ladder & Semilocal Horizon Flux -/

section Nested

variable {R : Type*} [Ring R] [StarRing R]

/-- Detail / horizon-flux projection `W₀ = P₁ - P₀`. -/
def W₀ (P₀ P₁ : R) : R := P₁ - P₀

/-- Detail / horizon-flux projection `W₁ = P₂ - P₁`. -/
def W₁ (P₁ P₂ : R) : R := P₂ - P₁

lemma nest₀₁_rev (P₀ P₁ : R) (hsa₀ : IsSelfAdjoint P₀) (hsa₁ : IsSelfAdjoint P₁)
    (hnest : P₀ * P₁ = P₀) : P₁ * P₀ = P₀ := by
  have h := congrArg star hnest
  rw [star_mul, hsa₀.star_eq, hsa₁.star_eq] at h
  exact h

lemma nest₁₂_rev (P₁ P₂ : R) (hsa₁ : IsSelfAdjoint P₁) (hsa₂ : IsSelfAdjoint P₂)
    (hnest : P₁ * P₂ = P₁) : P₂ * P₁ = P₁ := by
  have h := congrArg star hnest
  rw [star_mul, hsa₁.star_eq, hsa₂.star_eq] at h
  exact h

lemma nest₀₂ (P₀ P₁ P₂ : R) (hnest₀₁ : P₀ * P₁ = P₀) (hnest₁₂ : P₁ * P₂ = P₁) :
    P₀ * P₂ = P₀ := by
  calc P₀ * P₂ = (P₀ * P₁) * P₂ := by rw [hnest₀₁]
    _ = P₀ * (P₁ * P₂) := by rw [mul_assoc]
    _ = P₀ * P₁ := by rw [hnest₁₂]
    _ = P₀ := hnest₀₁

lemma nest₀₂_rev (P₀ P₁ P₂ : R) (hsa₀ : IsSelfAdjoint P₀) (hsa₂ : IsSelfAdjoint P₂)
    (hnest₀₁ : P₀ * P₁ = P₀) (hnest₁₂ : P₁ * P₂ = P₁) : P₂ * P₀ = P₀ := by
  have h := congrArg star (nest₀₂ P₀ P₁ P₂ hnest₀₁ hnest₁₂)
  rw [star_mul, hsa₀.star_eq, hsa₂.star_eq] at h
  exact h

theorem W₀_idem (P₀ P₁ : R) (hidem₀ : P₀ * P₀ = P₀) (hidem₁ : P₁ * P₁ = P₁)
    (hsa₀ : IsSelfAdjoint P₀) (hsa₁ : IsSelfAdjoint P₁) (hnest₀₁ : P₀ * P₁ = P₀) :
    W₀ P₀ P₁ * W₀ P₀ P₁ = W₀ P₀ P₁ := by
  unfold W₀
  calc (P₁ - P₀) * (P₁ - P₀)
      = P₁ * P₁ - P₁ * P₀ - P₀ * P₁ + P₀ * P₀ := by noncomm_ring
    _ = P₁ - P₀ - P₀ + P₀ := by
        rw [hidem₁, nest₀₁_rev P₀ P₁ hsa₀ hsa₁ hnest₀₁, hnest₀₁, hidem₀]
    _ = P₁ - P₀ := by noncomm_ring

theorem W₁_idem (P₁ P₂ : R) (hidem₁ : P₁ * P₁ = P₁) (hidem₂ : P₂ * P₂ = P₂)
    (hsa₁ : IsSelfAdjoint P₁) (hsa₂ : IsSelfAdjoint P₂) (hnest₁₂ : P₁ * P₂ = P₁) :
    W₁ P₁ P₂ * W₁ P₁ P₂ = W₁ P₁ P₂ := by
  unfold W₁
  calc (P₂ - P₁) * (P₂ - P₁)
      = P₂ * P₂ - P₂ * P₁ - P₁ * P₂ + P₁ * P₁ := by noncomm_ring
    _ = P₂ - P₁ - P₁ + P₁ := by
        rw [hidem₂, nest₁₂_rev P₁ P₂ hsa₁ hsa₂ hnest₁₂, hnest₁₂, hidem₁]
    _ = P₂ - P₁ := by noncomm_ring

theorem W₀_selfAdjoint (P₀ P₁ : R) (hsa₀ : IsSelfAdjoint P₀) (hsa₁ : IsSelfAdjoint P₁) :
    IsSelfAdjoint (W₀ P₀ P₁) := by
  unfold IsSelfAdjoint W₀
  rw [star_sub, hsa₁.star_eq, hsa₀.star_eq]

theorem W₁_selfAdjoint (P₁ P₂ : R) (hsa₁ : IsSelfAdjoint P₁) (hsa₂ : IsSelfAdjoint P₂) :
    IsSelfAdjoint (W₁ P₁ P₂) := by
  unfold IsSelfAdjoint W₁
  rw [star_sub, hsa₂.star_eq, hsa₁.star_eq]

/-- **Inter-Scale Orthogonality** `W₀ W₁ = 0`. -/
theorem W₀_W₁_orth (P₀ P₁ P₂ : R) (hidem₁ : P₁ * P₁ = P₁)
    (hnest₀₁ : P₀ * P₁ = P₀) (hnest₁₂ : P₁ * P₂ = P₁) :
    W₀ P₀ P₁ * W₁ P₁ P₂ = 0 := by
  unfold W₀ W₁
  calc (P₁ - P₀) * (P₂ - P₁)
      = P₁ * P₂ - P₁ * P₁ - P₀ * P₂ + P₀ * P₁ := by noncomm_ring
    _ = P₁ - P₁ - P₀ + P₀ := by
        rw [hnest₁₂, hidem₁, nest₀₂ P₀ P₁ P₂ hnest₀₁ hnest₁₂, hnest₀₁]
    _ = 0 := by noncomm_ring

/-- **Inter-Scale Orthogonality** `W₁ W₀ = 0`. -/
theorem W₁_W₀_orth (P₀ P₁ P₂ : R) (hidem₁ : P₁ * P₁ = P₁)
    (hsa₀ : IsSelfAdjoint P₀) (hsa₁ : IsSelfAdjoint P₁) (hsa₂ : IsSelfAdjoint P₂)
    (hnest₀₁ : P₀ * P₁ = P₀) (hnest₁₂ : P₁ * P₂ = P₁) :
    W₁ P₁ P₂ * W₀ P₀ P₁ = 0 := by
  unfold W₀ W₁
  calc (P₂ - P₁) * (P₁ - P₀)
      = P₂ * P₁ - P₂ * P₀ - P₁ * P₁ + P₁ * P₀ := by noncomm_ring
    _ = P₁ - P₀ - P₁ + P₀ := by
        rw [nest₁₂_rev P₁ P₂ hsa₁ hsa₂ hnest₁₂, nest₀₂_rev P₀ P₁ P₂ hsa₀ hsa₂ hnest₀₁ hnest₁₂,
          hidem₁, nest₀₁_rev P₀ P₁ hsa₀ hsa₁ hnest₀₁]
    _ = 0 := by noncomm_ring

/-- **Telescoping Multiresolution Reconstruction** `W₀ + W₁ = P₂ - P₀`. -/
theorem reconstruct (P₀ P₁ P₂ : R) :
    W₀ P₀ P₁ + W₁ P₁ P₂ = P₂ - P₀ := by
  unfold W₀ W₁
  noncomm_ring

end Nested

/-! ## Part 4: Characteristic-1 Tropical Semiring (`ℝ_max`) & ReLU Geometry -/

namespace TropicalReLU

/-- Tropical addition `a ⊕ b = max(a, b)` (characteristic-1 idempotent operation). -/
def tropAdd (a b : ℝ) : ℝ := max a b

/-- Tropical multiplication `a ⊙ b = a + b`. -/
def tropMul (a b : ℝ) : ℝ := a + b

/-- Rectified linear unit `ReLU(x) = x ⊕ 0 = max(x, 0)`. -/
def relu (x : ℝ) : ℝ := tropAdd x 0

/-- **Characteristic-1 Idempotence:** `a ⊕ a = a`. -/
theorem tropAdd_idem (a : ℝ) : tropAdd a a = a :=
  max_self a

/-- **Tropical Distributivity:** `a ⊙ (b ⊕ c) = (a ⊙ b) ⊕ (a ⊙ c)`. -/
theorem tropMul_distrib_tropAdd (a b c : ℝ) :
    tropMul a (tropAdd b c) = tropAdd (tropMul a b) (tropMul a c) := by
  simp only [tropAdd, tropMul, max_def]
  split_ifs <;> linarith

/-- **Exact Linear Reconstruction via ReLU:** `ReLU(x) - ReLU(-x) = x`. -/
theorem relu_sub_neg (x : ℝ) : relu x - relu (-x) = x := by
  simp only [relu, tropAdd, max_def]
  split_ifs <;> linarith

/-- **Exact Norm Reconstruction via ReLU:** `ReLU(x) + ReLU(-x) = |x|`. -/
theorem relu_add_neg (x : ℝ) : relu x + relu (-x) = |x| := by
  simp only [relu, tropAdd, abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- **Positive Homogeneity (Tropical Scaling):** `ReLU(c x) = c ReLU(x)` for `c ≥ 0`. -/
theorem relu_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    relu (c * x) = c * relu x := by
  unfold relu tropAdd
  by_cases hx : 0 ≤ x
  · rw [max_eq_left (mul_nonneg hc hx), max_eq_left hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx'), max_eq_right hx', mul_zero]

end TropicalReLU

end InfoGeometry.Canonical.UnifiedBridges