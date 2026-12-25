/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Algebraic.OzakiHyperpowerDrazin
import InfoGeometry.Singular.DrazinFittingLawvereSchulzBridge
import InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
import InfoGeometry.Synthesis.GoldstoneSchulzOzakiDikinBridge

set_option autoImplicit false

/-!
# Index-$k$ Hyperpower–Fitting–Cline Drazin Bridge

Non-duplicating pure-mathematics complement to:
- `InfoGeometry.Canonical.Drazin` (`IsDrazinInverse`, `DrazinFittingDecomposition`,
  `power_mul_complementaryProjection_eq_zero`, `complementaryProjection_mul_power_eq_zero`),
- `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin` (`hyperpowerStep`, `hyperpowerIter`),
- `InfoGeometry.Algebraic.OzakiHyperpowerDrazin` (`hyperpowerIter_right_annihilator`,
  `hyperpowerIter_left_annihilator`, `hyperpowerIter_core_residual_pow`),
- `InfoGeometry.Singular.DrazinFittingLawvereSchulzBridge` (`algKernelColimit`, `algRangeLimit`,
  `drazin_on_algColimit_split`, `singularDrazin_to_canonicalDrazin`),
- `InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge` (`clineDrazin`),
- `InfoGeometry.Synthesis.GoldstoneSchulzOzakiDikinBridge` (`clineSchulzLift`,
  `clineSchulzLift_error_residual`).

Establishes:
1. **Arbitrary Index-$k$ Radical-Annihilating Seeds for Order-$p$ Hyperpower (`p ≥ 1`)**:
   Generalizes the `k = 2` seeds of `OzakiHyperpowerDrazin` to `seedMk M α k := α • M ^ k` and
   the oblique Gram seed `obliqueStarSeedMk M α k := α • (star (M ^ k) * M ^ k)` for any
   `IsDrazinInverse M D k`.
2. **General Index-$k$ Direct Core-Projector Lift (`M^k * X^k`)**:
   Justifies the direct index-$k$ lift in an arbitrary associative ring, allowing oblique
   `Q * X ≠ 0` while recovering `M^k * X^k = P` and `P * X = D` under core exactness
   `M * P * X = P`.
3. **Index-$k$ Fitting-Colimit + General-$p$ Hyperpower–Cline Unification**:
   Connects `DrazinFittingDecomposition`, `algKernelColimit`/`algRangeLimit` stabilization,
   `clineSchulzLift` (`p = 2`), and general order-$p$ `clineHyperpowerLift`.
4. **Concrete Non-Normal Index-3 Witness (`M3 : Matrix (Fin 4) (Fin 4) ℝ`)**:
   Explicit non-normal index-3 matrix and oblique similarity transform `S * M3 * S⁻¹` with
   genuinely oblique complementary projector `Q3_oblique` (`Q3_oblique * X₀ ≠ 0`, `X₀ * Q3_oblique = 0`).
-/

namespace InfoGeometry.PureMath.IndexKHyperpowerFittingBridge

open scoped Matrix BigOperators
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.Drazin.IsDrazinInverse
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Algebraic.OzakiHyperpowerDrazin
open InfoGeometry.Singular.DrazinFittingLawvereSchulzBridge
open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
open InfoGeometry.Synthesis.GoldstoneSchulzOzakiDikinBridge

/-! ## Section 1: Arbitrary Index-$k$ Radical-Annihilating Seeds for Order-$p$ Hyperpower -/

section IndexKHyperpowerSeeds

variable {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]

/-- Arbitrary index-`k` hyperpower seed `X₀ = α • M ^ k`. -/
def seedMk (M : R) (α : 𝕜) (k : ℕ) : R :=
  α • (M ^ k)

/-- Arbitrary index-`k` oblique Gram seed `X₀ = α • (star (M ^ k) * M ^ k)`. -/
def obliqueStarSeedMk [StarRing R] (M : R) (α : 𝕜) (k : ℕ) : R :=
  α • (star (M ^ k) * M ^ k)

/-- Step-0 right annihilation of the complementary Fitting projector `Q = 1 - M * D`
by `seedMk M α k`. -/
theorem seedMk_mul_Q_eq_zero {M D : R} {k : ℕ} (hD : IsDrazinInverse M D k) (α : 𝕜) :
    seedMk M α k * complementaryProjection M D = 0 := by
  unfold seedMk
  rw [Algebra.smul_mul_assoc, power_mul_complementaryProjection_eq_zero hD, smul_zero]

/-- Step-0 left annihilation of the complementary Fitting projector `Q = 1 - M * D`
by `seedMk M α k`. -/
theorem Q_mul_seedMk_eq_zero {M D : R} {k : ℕ} (hD : IsDrazinInverse M D k) (α : 𝕜) :
    complementaryProjection M D * seedMk M α k = 0 := by
  unfold seedMk
  rw [Algebra.mul_smul_comm, complementaryProjection_mul_power_eq_zero hD, smul_zero]

/-- Step-0 right annihilation of `Q = 1 - M * D` by the oblique Gram seed
`obliqueStarSeedMk M α k`, even when `Q` is non-orthogonal (`Q * obliqueStarSeedMk ≠ 0`). -/
theorem obliqueStarSeedMk_mul_Q_eq_zero [StarRing R] {M D : R} {k : ℕ}
    (hD : IsDrazinInverse M D k) (α : 𝕜) :
    obliqueStarSeedMk M α k * complementaryProjection M D = 0 := by
  unfold obliqueStarSeedMk
  rw [Algebra.smul_mul_assoc, mul_assoc, power_mul_complementaryProjection_eq_zero hD,
    mul_zero, smul_zero]

/-- Inductive right annihilation of `Q = 1 - M * D` along order-`p` hyperpower iterates
seeded by `obliqueStarSeedMk M α k`. -/
theorem hyperpowerIter_obliqueStarSeedMk_mul_Q_eq_zero [StarRing R] (p : ℕ)
    {M D : R} {k : ℕ} (hD : IsDrazinInverse M D k) (α : 𝕜) (m : ℕ) :
    hyperpowerIter p M (obliqueStarSeedMk M α k) m * complementaryProjection M D = 0 :=
  hyperpowerIter_right_annihilator p M (obliqueStarSeedMk M α k)
    (complementaryProjection M D) (obliqueStarSeedMk_mul_Q_eq_zero hD α) m

/-- Inductive right core-projector preservation for order-`p` hyperpower iterates
seeded by `obliqueStarSeedMk M α k`: `(hyperpowerIter p M X₀ m) * P = hyperpowerIter p M X₀ m`. -/
theorem hyperpowerIter_obliqueStarSeedMk_mul_P_eq_self [StarRing R] (p : ℕ)
    {M D : R} {k : ℕ} (hD : IsDrazinInverse M D k) (α : 𝕜) (m : ℕ) :
    hyperpowerIter p M (obliqueStarSeedMk M α k) m * projection M D =
      hyperpowerIter p M (obliqueStarSeedMk M α k) m := by
  have hQ : hyperpowerIter p M (obliqueStarSeedMk M α k) m * complementaryProjection M D = 0 :=
    hyperpowerIter_obliqueStarSeedMk_mul_Q_eq_zero p hD α m
  calc
    hyperpowerIter p M (obliqueStarSeedMk M α k) m * projection M D
        = hyperpowerIter p M (obliqueStarSeedMk M α k) m * projection M D +
            hyperpowerIter p M (obliqueStarSeedMk M α k) m * complementaryProjection M D := by
          rw [hQ, add_zero]
    _ = hyperpowerIter p M (obliqueStarSeedMk M α k) m *
          (projection M D + complementaryProjection M D) := (mul_add _ _ _).symm
    _ = hyperpowerIter p M (obliqueStarSeedMk M α k) m := by
          rw [projection_add_complementaryProjection, mul_one]

/-- Inductive both-sided core-projector `P = M * D` preservation along order-`p`
hyperpower iterates seeded by `seedMk M α k` for arbitrary `k`. -/
theorem hyperpowerIter_seedMk_preserves_P (p : ℕ)
    {M D : R} {k : ℕ} (hD : IsDrazinInverse M D k) (α : 𝕜) (m : ℕ) :
    hyperpowerIter p M (seedMk M α k) m * projection M D =
        hyperpowerIter p M (seedMk M α k) m ∧
      projection M D * hyperpowerIter p M (seedMk M α k) m =
        hyperpowerIter p M (seedMk M α k) m := by
  have hXR : hyperpowerIter p M (seedMk M α k) m * complementaryProjection M D = 0 :=
    hyperpowerIter_right_annihilator p M (seedMk M α k) (complementaryProjection M D)
      (seedMk_mul_Q_eq_zero hD α) m
  have hXL : complementaryProjection M D * hyperpowerIter p M (seedMk M α k) m = 0 :=
    hyperpowerIter_left_annihilator p M (seedMk M α k) (complementaryProjection M D)
      (Q_mul_seedMk_eq_zero hD α) m
  constructor
  · calc
      hyperpowerIter p M (seedMk M α k) m * projection M D
          = hyperpowerIter p M (seedMk M α k) m * projection M D +
              hyperpowerIter p M (seedMk M α k) m * complementaryProjection M D := by
            rw [hXR, add_zero]
      _ = hyperpowerIter p M (seedMk M α k) m *
            (projection M D + complementaryProjection M D) := (mul_add _ _ _).symm
      _ = hyperpowerIter p M (seedMk M α k) m := by
            rw [projection_add_complementaryProjection, mul_one]
  · calc
      projection M D * hyperpowerIter p M (seedMk M α k) m
          = projection M D * hyperpowerIter p M (seedMk M α k) m +
              complementaryProjection M D * hyperpowerIter p M (seedMk M α k) m := by
            rw [hXL, add_zero]
      _ = (projection M D + complementaryProjection M D) *
            hyperpowerIter p M (seedMk M α k) m := (add_mul _ _ _).symm
      _ = hyperpowerIter p M (seedMk M α k) m := by
            rw [projection_add_complementaryProjection, one_mul]

/-- Exact order-`p` (`1 ≤ p`) core residual identity for arbitrary index `k`:
`P - M * hyperpowerIter p M (seedMk M α k) m = (P - M * seedMk M α k) ^ (p ^ m)`. -/
theorem hyperpowerIter_seedMk_core_residual_pow (p : ℕ) (hp : 1 ≤ p)
    {M D : R} {k : ℕ} (hD : IsDrazinInverse M D k) (α : 𝕜) (m : ℕ) :
    projection M D - M * hyperpowerIter p M (seedMk M α k) m =
      (projection M D - M * seedMk M α k) ^ (p ^ m) := by
  have hP0 := hyperpowerIter_seedMk_preserves_P p hD α 0
  simp only [hyperpowerIter_zero] at hP0
  exact hyperpowerIter_core_residual_pow p hp
    (projection_is_idempotent hD)
    (projection_comm_self hD)
    hP0.2 hP0.1 m

end IndexKHyperpowerSeeds

/-! ## Section 2: General Index-$k$ Direct Core-Projector Lift (`M^k * X^k`) -/

section DirectIndexKLift

variable {R : Type*} [Ring R]

private lemma pow_mul_P_mul_pow_eq_P {M P X : R}
    (hMP : M * P = P * M) (hMPX : M * P * X = P) :
    ∀ j : ℕ, M ^ j * P * X ^ j = P
  | 0 => by simp
  | j + 1 => by
      calc
        M ^ (j + 1) * P * X ^ (j + 1)
            = (M ^ j * M) * P * (X * X ^ j) := by rw [pow_succ, pow_succ']
        _ = M ^ j * (M * P * X) * X ^ j := by noncomm_ring
        _ = M ^ j * P * X ^ j := by rw [hMPX]
        _ = P := pow_mul_P_mul_pow_eq_P hMP hMPX j

/-- Right annihilation of `Q` by the direct lift `M ^ k * X ^ k` whenever `1 ≤ k` and
`X * Q = 0`. -/
theorem directLift_mul_Q_eq_zero {M X Q : R} {k : ℕ} (hk : 1 ≤ k) (hXQ : X * Q = 0) :
    (M ^ k * X ^ k) * Q = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ X j, mul_assoc (M ^ (j + 1)), mul_assoc (X ^ j), hXQ, mul_zero, mul_zero]

/-- Left annihilation of `Q = 1 - M * D` by `M ^ k * X ^ k`. -/
theorem Q_mul_directLift_eq_zero {M D X : R} {k : ℕ} (hD : IsDrazinInverse M D k) :
    complementaryProjection M D * (M ^ k * X ^ k) = 0 := by
  rw [← mul_assoc, complementaryProjection_mul_power_eq_zero hD, zero_mul]

/-- **General Index-`k` Direct Core-Projector Lift (`M^k * X^k`)**:
In an arbitrary ring, if `IsDrazinInverse M D k` (`1 ≤ k`), `P = M * D`, `Q = 1 - P`, and
`X * Q = 0`, then `M^k * X^k * Q = 0` and `Q * (M^k * X^k) = 0`; and if core exactness
`M * P * X = P` holds (allowing oblique `Q * X ≠ 0`), then `M^k * X^k = P`, `P * X = D`,
and `(M^k * X^k) * X = D`. -/
theorem direct_indexK_lift_theorem {M D X : R} {k : ℕ}
    (hk : 1 ≤ k) (hD : IsDrazinInverse M D k)
    (hXQ : X * complementaryProjection M D = 0) :
    let P := projection M D
    let Q := complementaryProjection M D
    (M ^ k * X ^ k) * Q = 0 ∧
      Q * (M ^ k * X ^ k) = 0 ∧
      (M * P * X = P → M ^ k * X ^ k = P ∧ P * X = D ∧ (M ^ k * X ^ k) * X = D) := by
  intro P Q
  refine ⟨directLift_mul_Q_eq_zero hk hXQ, Q_mul_directLift_eq_zero hD, ?_⟩
  intro hMPX
  have hcommP : M * P = P * M := (projection_comm_self hD).symm
  have hP_pow : M ^ k * P * X ^ k = P := pow_mul_P_mul_pow_eq_P hcommP hMPX k
  have hMkX : M ^ k * X ^ k = P := by
    have h1 : M ^ k * X ^ k = M ^ k * (P + Q) * X ^ k := by
      rw [projection_add_complementaryProjection, mul_one]
    have hMQ : M ^ k * Q = 0 := power_mul_complementaryProjection_eq_zero hD
    calc
      M ^ k * X ^ k = M ^ k * (P + Q) * X ^ k := h1
      _ = M ^ k * P * X ^ k + (M ^ k * Q) * X ^ k := by noncomm_ring
      _ = P + 0 := by rw [hP_pow, hMQ, zero_mul]
      _ = P := add_zero P
  have hPX : P * X = D := by
    have hDP : D * P = D := by
      calc
        D * P = D * (M * D) := rfl
        _ = D * M * D := by noncomm_ring
        _ = D := hD.idempotent
    have hDM : D * M = P := hD.comm.symm
    have hPP : P * P = P := projection_is_idempotent hD
    calc
      P * X = (P * P) * X := by rw [hPP]
      _ = (D * M) * P * X := by rw [hDM]
      _ = D * (M * P * X) := by noncomm_ring
      _ = D * P := by rw [hMPX]
      _ = D := hDP
  refine ⟨hMkX, hPX, ?_⟩
  rw [hMkX, hPX]

end DirectIndexKLift

/-! ## Section 3: Index-$k$ Fitting-Colimit + General-$p$ Hyperpower–Cline Unification -/

section FittingColimitAndClineHyperpower

section RingLift

variable {R : Type*} [Ring R]

/-- General order-`p` Cline–hyperpower lift `clineDrazin A (hyperpowerIter p (A^(2k+1)) G steps) k`. -/
def clineHyperpowerLift (p : ℕ) (A G : R) (k steps : ℕ) : R :=
  clineDrazin A (hyperpowerIter p (A ^ (2 * k + 1)) G steps) k

/-- At `p = 2`, `clineHyperpowerLift` coincides identically with `GoldstoneSchulzOzakiDikinBridge.clineSchulzLift`. -/
theorem clineHyperpowerLift_two_eq_clineSchulzLift (A G : R) (k steps : ℕ) :
    clineHyperpowerLift 2 A G k steps = clineSchulzLift A G k steps := by
  unfold clineHyperpowerLift clineDrazin clineSchulzLift
  rw [hyperpowerIter_two_eq_nsIter]

private lemma hyperpowerStep_fixed_of_outerInv (p : ℕ) (hp : 1 ≤ p) {B G : R}
    (hG : G * B * G = G) :
    hyperpowerStep p B G = G := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  unfold hyperpowerStep
  have hG_res : G * (1 - B * G) = 0 := by
    calc
      G * (1 - B * G) = G - G * B * G := by noncomm_ring
      _ = 0 := by rw [hG, sub_self]
  have hG_pow : ∀ j : ℕ, G * (1 - B * G) ^ (j + 1) = 0 := by
    intro j
    rw [pow_succ', ← mul_assoc, hG_res, zero_mul]
  rw [Finset.mul_sum, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    exact hG_pow j
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.succ_pos q))

/-- Reflexive seeds `G * B * G = G` are fixed at every finite iterate of order `p ≥ 1`. -/
theorem hyperpowerIter_eq_of_reflexive_seed (p : ℕ) (hp : 1 ≤ p) {B G : R}
    (hG : G * B * G = G) :
    ∀ steps : ℕ, hyperpowerIter p B G steps = G
  | 0 => rfl
  | steps + 1 => by
      rw [hyperpowerIter_succ, hyperpowerIter_eq_of_reflexive_seed p hp hG steps]
      exact hyperpowerStep_fixed_of_outerInv p hp hG

/-- If `G` is a reflexive `{1}`-inverse of `A ^ (2 * k + 1)` and `1 ≤ p`, every finite
order-`p` Cline–hyperpower lift equals the exact Drazin inverse `D`. -/
theorem clineHyperpowerLift_eq_drazin (p : ℕ) (hp : 1 ≤ p) {A D G : R} {k steps : ℕ}
    (hD : IsDrazinInverse A D k)
    (hseed : G * (A ^ (2 * k + 1)) * G = G)
    (hinner : A ^ (2 * k + 1) * G * A ^ (2 * k + 1) = A ^ (2 * k + 1)) :
    clineHyperpowerLift p A G k steps = D := by
  unfold clineHyperpowerLift clineDrazin
  rw [hyperpowerIter_eq_of_reflexive_seed p hp hseed steps]
  exact InfoGeometry.Singular.SchulzMoorePenroseDrazin.drazin_eq_pow_mul_innerInv_mul_pow
    (canonicalToSingularDrazin hD) hinner

/-- Exact finite-iterate residual error formula for arbitrary order `p` and index `k`:
`clineHyperpowerLift p A G k steps - D = D^(k+1) * (-((1 - A^(2k+1)*G)^(p^steps) * A^(2k+1))) * D^(k+1)`.
At `p = 2`, this recovers `GoldstoneSchulzOzakiDikinBridge.clineSchulzLift_error_residual`. -/
theorem clineHyperpowerLift_error_residual (p : ℕ) {A D G : R} {k steps : ℕ}
    (hD : IsDrazinInverse A D k) :
    clineHyperpowerLift p A G k steps - D =
      D ^ (k + 1) *
        (-((1 - A ^ (2 * k + 1) * G) ^ (p ^ steps) * A ^ (2 * k + 1))) *
          D ^ (k + 1) := by
  let B := A ^ (2 * k + 1)
  have hraw : A ^ k * hyperpowerIter p B G steps * A ^ k - D =
      D ^ (k + 1) * (B * hyperpowerIter p B G steps * B - B) * D ^ (k + 1) := by
    simpa [B] using
      (InfoGeometry.Singular.SchulzMoorePenroseDrazin.drazin_approx_error_from_pow
        (canonicalToSingularDrazin hD))
  have hprod : B * hyperpowerIter p B G steps * B - B =
      -((1 - B * hyperpowerIter p B G steps) * B) := by noncomm_ring
  calc
    clineHyperpowerLift p A G k steps - D
        = D ^ (k + 1) * (B * hyperpowerIter p B G steps * B - B) * D ^ (k + 1) := hraw
    _ = D ^ (k + 1) * (-((1 - B * G) ^ (p ^ steps) * B)) * D ^ (k + 1) := by
        rw [hprod, InfoGeometry.Algebraic.OzakiHyperpowerDrazin.hyperpowerIter_residual_pow p B G steps]
    _ = D ^ (k + 1) *
          (-((1 - A ^ (2 * k + 1) * G) ^ (p ^ steps) * A ^ (2 * k + 1))) *
            D ^ (k + 1) := by rfl

end RingLift

section NormedLift

variable {R : Type*} [NormedRing R] [NormOneClass R]

/-- Submultiplicative finite-step error bound for the order-`p` Cline–hyperpower lift. -/
theorem clineHyperpowerLift_norm_error_le (p : ℕ) {A D G : R} {k steps : ℕ}
    (hD : IsDrazinInverse A D k) :
    ‖clineHyperpowerLift p A G k steps - D‖ ≤
      ‖D ^ (k + 1)‖ *
        (‖1 - A ^ (2 * k + 1) * G‖ ^ (p ^ steps) * ‖A ^ (2 * k + 1)‖) *
          ‖D ^ (k + 1)‖ := by
  let E := D ^ (k + 1)
  let R₀ := 1 - A ^ (2 * k + 1) * G
  let B := A ^ (2 * k + 1)
  let n := p ^ steps
  rw [clineHyperpowerLift_error_residual p hD]
  change ‖E * (-(R₀ ^ n * B)) * E‖ ≤ ‖E‖ * (‖R₀‖ ^ n * ‖B‖) * ‖E‖
  have hleft : ‖E * (-(R₀ ^ n * B))‖ ≤ ‖E‖ * ‖R₀ ^ n * B‖ := by
    calc
      ‖E * (-(R₀ ^ n * B))‖ ≤ ‖E‖ * ‖-(R₀ ^ n * B)‖ := norm_mul_le _ _
      _ = ‖E‖ * ‖R₀ ^ n * B‖ := by rw [norm_neg]
  have hres : ‖R₀ ^ n * B‖ ≤ ‖R₀‖ ^ n * ‖B‖ := by
    calc
      ‖R₀ ^ n * B‖ ≤ ‖R₀ ^ n‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ ‖R₀‖ ^ n * ‖B‖ :=
        mul_le_mul_of_nonneg_right (norm_pow_le R₀ n) (norm_nonneg B)
  calc
    ‖E * (-(R₀ ^ n * B)) * E‖ ≤ ‖E * (-(R₀ ^ n * B))‖ * ‖E‖ := norm_mul_le _ _
    _ ≤ (‖E‖ * ‖R₀ ^ n * B‖) * ‖E‖ := mul_le_mul_of_nonneg_right hleft (norm_nonneg E)
    _ ≤ (‖E‖ * (‖R₀‖ ^ n * ‖B‖)) * ‖E‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hres (norm_nonneg E)) (norm_nonneg E)

end NormedLift

section FittingUnification

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Index-$k$ Fitting-Colimit + General-$p$ Hyperpower–Cline Unification**:
Given an algebraic `DrazinFittingDecomposition T` on `T : Module.End K V` with index
`k := DF.nilpotentIndex + 1` and Drazin inverse `D := DF.inversePart`:
1. `IsDrazinInverse T D k` holds and `DF.nilPart ^ k = 0`;
2. `algKernelColimit T` and `algRangeLimit T` stabilize at `k` and split `V = N_∞(T) ⊕ C_∞(T)`
   via `drazin_on_algColimit_split`;
3. For every `p ≥ 1`, `α : K`, `m : ℕ`, `seedMk T α k` preserves both sides of `P = T * D` and
   obeys `P - T * hyperpowerIter p T (seedMk T α k) m = (P - T * seedMk T α k) ^ (p ^ m)`;
4. For any `G : Module.End K V`, `clineHyperpowerLift p T G k m` obeys the exact error factor
   `(1 - T^(2k+1) * G)^(p^m)`, recovering `clineSchulzLift_error_residual` at `p = 2`. -/
theorem indexK_fitting_colimit_hyperpower_cline_unification
    {T : Module.End K V} (DF : DrazinFittingDecomposition T)
    (p : ℕ) (hp : 1 ≤ p) (α : K) (G : Module.End K V) (m : ℕ) :
    let k := DF.nilpotentIndex + 1
    let D := DF.inversePart
    IsDrazinInverse T D k ∧
      DF.nilPart ^ k = 0 ∧
      (IsCompl (algKernelColimit T) (algRangeLimit T) ∧
        (∀ v ∈ algKernelColimit T, D v = 0) ∧
        (∀ v ∈ algRangeLimit T, D (T v) = v ∧ T (D v) = v) ∧
        (T * D) * (T * D) = T * D ∧
        (T * D).range = algRangeLimit T ∧
        (T * D).ker = algKernelColimit T) ∧
      (projection T D - T * hyperpowerIter p T (seedMk T α k) m =
        (projection T D - T * seedMk T α k) ^ (p ^ m)) ∧
      (clineHyperpowerLift p T G k m - D =
        D ^ (k + 1) *
          (-((1 - T ^ (2 * k + 1) * G) ^ (p ^ m) * T ^ (2 * k + 1))) *
            D ^ (k + 1)) ∧
      (clineSchulzLift T G k m - D =
        D ^ (k + 1) *
          (-((1 - T ^ (2 * k + 1) * G) ^ (2 ^ m) * T ^ (2 * k + 1))) *
            D ^ (k + 1)) := by
  intro k D
  have hD : IsDrazinInverse T D k :=
    of_core_nilpotent_split
      (a := T) (u := DF.corePart) (n := DF.nilPart) (d := DF.inversePart)
      (m := DF.nilpotentIndex)
      DF.decompose DF.core_mul_nil DF.nil_mul_core DF.core_comm_inverse
      DF.nil_mul_inverse DF.inverse_mul_nil DF.core_inverse_core
      DF.inverse_core_inverse DF.nilpotent
  have hSing : InfoGeometry.Singular.Drazin.IsDrazinInverse T D k :=
    canonicalDrazin_to_singularDrazin hD
  refine ⟨hD, DF.nilpotent, drazin_on_algColimit_split hSing, ?_, ?_, ?_⟩
  · exact hyperpowerIter_seedMk_core_residual_pow p hp hD α m
  · exact clineHyperpowerLift_error_residual p hD
  · exact clineSchulzLift_error_residual hD

end FittingUnification

end FittingColimitAndClineHyperpower

/-! ## Section 4: Concrete Non-Normal Index-3 Witness & Oblique Similarity Transform -/

section Index3ConcreteWitness

/-- Non-normal index-3 `4 × 4` witness matrix combining a `1×1` nonzero core block (`2`)
and a `3×3` Jordan nilpotent block of index `3`. -/
def witnessM3 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

/-- Exact index-3 Drazin inverse of `witnessM3`. -/
noncomputable def witnessD3 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 / 2 : ℝ), 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Oblique shear similarity matrix `S` (`det S = 1`). -/
def witnessShearS : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Inverse of `witnessShearS`. -/
def witnessShearSInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -1, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- Oblique similarity transform `S * witnessM3 * S⁻¹`. -/
def witnessM3Oblique : Matrix (Fin 4) (Fin 4) ℝ :=
  witnessShearS * witnessM3 * witnessShearSInv

/-- Oblique similarity transform `S * witnessD3 * S⁻¹`. -/
noncomputable def witnessD3Oblique : Matrix (Fin 4) (Fin 4) ℝ :=
  witnessShearS * witnessD3 * witnessShearSInv

theorem witnessShearS_mul_inv : witnessShearS * witnessShearSInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessShearS, witnessShearSInv, Matrix.mul_apply, Fin.sum_univ_four]

theorem witnessShearSInv_mul_S : witnessShearSInv * witnessShearS = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessShearS, witnessShearSInv, Matrix.mul_apply, Fin.sum_univ_four]

/-- Transpose of `witnessM3` as an explicit `Matrix (Fin 4) (Fin 4) ℝ` operator. -/
def witnessM3T : Matrix (Fin 4) (Fin 4) ℝ := witnessM3ᵀ

/-- Noncommutativity and non-normality witness on `Matrix (Fin 4) (Fin 4) ℝ`:
`witnessM3 * witnessM3T ≠ witnessM3T * witnessM3`. -/
theorem witnessM3_not_normal_noncomm :
    witnessM3 * witnessM3T ≠ witnessM3T * witnessM3 := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  simp [witnessM3, witnessM3T, Matrix.mul_apply, Fin.sum_univ_four] at h11

/-- `witnessD3` is the exact index-3 Drazin inverse of `witnessM3`. -/
theorem witnessM3_isDrazinInverse : IsDrazinInverse witnessM3 witnessD3 3 := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessM3, witnessD3, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessM3, witnessD3, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessM3, witnessD3, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]

/-- Strict index-3 nilpotency on the radical part of `witnessM3`:
`(M3 * Q3)^2 ≠ 0` and `(M3 * Q3)^3 = 0`. -/
theorem witnessM3_radical_strict_index3 :
    let Q3 := complementaryProjection witnessM3 witnessD3
    (witnessM3 * Q3) ^ 2 ≠ 0 ∧ (witnessM3 * Q3) ^ 3 = 0 := by
  intro Q3
  have hQ3_eq : Q3 = !![(0 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
    dsimp [Q3, complementaryProjection, projection]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessM3, witnessD3]
  have hM3Q3 : witnessM3 * Q3 =
      !![(0 : ℝ), 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
    rw [hQ3_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessM3, Matrix.mul_apply, Fin.sum_univ_four]
  constructor
  · intro h
    have h13 := congrFun (congrFun h 1) 3
    rw [pow_two, hM3Q3] at h13
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h13
  · rw [pow_succ, pow_two, hM3Q3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]

private lemma witnessM3Oblique_pow (r : ℕ) :
    witnessM3Oblique ^ r = witnessShearS * witnessM3 ^ r * witnessShearSInv := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, witnessShearS_mul_inv]
  | succ r ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (witnessShearS * witnessM3 ^ r * witnessShearSInv) *
          (witnessShearS * witnessM3 * witnessShearSInv)
          = witnessShearS * witnessM3 ^ r * (witnessShearSInv * witnessShearS) *
              witnessM3 * witnessShearSInv := by simp only [Matrix.mul_assoc]
      _ = witnessShearS * (witnessM3 ^ r * witnessM3) * witnessShearSInv := by
          rw [witnessShearSInv_mul_S, Matrix.mul_one]
          simp only [Matrix.mul_assoc]

/-- The oblique similarity transform `witnessM3Oblique = S * witnessM3 * S⁻¹` has Drazin
inverse `witnessD3Oblique = S * witnessD3 * S⁻¹` of index `3`. -/
theorem witnessM3Oblique_isDrazinInverse :
    IsDrazinInverse witnessM3Oblique witnessD3Oblique 3 := by
  have hD := witnessM3_isDrazinInverse
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · calc
      witnessM3Oblique * witnessD3Oblique
          = (witnessShearS * witnessM3 * witnessShearSInv) *
              (witnessShearS * witnessD3 * witnessShearSInv) := rfl
      _ = witnessShearS * witnessM3 * (witnessShearSInv * witnessShearS) *
            witnessD3 * witnessShearSInv := by simp only [Matrix.mul_assoc]
      _ = witnessShearS * (witnessM3 * witnessD3) * witnessShearSInv := by
          rw [witnessShearSInv_mul_S, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = witnessShearS * (witnessD3 * witnessM3) * witnessShearSInv := by rw [hD.comm]
      _ = witnessShearS * witnessD3 * (witnessShearSInv * witnessShearS) *
            witnessM3 * witnessShearSInv := by
          rw [witnessShearSInv_mul_S, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = witnessD3Oblique * witnessM3Oblique := by simp only [witnessM3Oblique, witnessD3Oblique, Matrix.mul_assoc]
  · calc
      witnessD3Oblique * witnessM3Oblique * witnessD3Oblique
          = (witnessShearS * witnessD3 * witnessShearSInv) *
              (witnessShearS * witnessM3 * witnessShearSInv) *
              (witnessShearS * witnessD3 * witnessShearSInv) := rfl
      _ = witnessShearS * witnessD3 * (witnessShearSInv * witnessShearS) *
            witnessM3 * (witnessShearSInv * witnessShearS) *
            witnessD3 * witnessShearSInv := by simp only [Matrix.mul_assoc]
      _ = witnessShearS * (witnessD3 * witnessM3 * witnessD3) * witnessShearSInv := by
          simp only [witnessShearSInv_mul_S, Matrix.mul_one, Matrix.mul_assoc]
      _ = witnessD3Oblique := by rw [hD.idempotent]; rfl
  · rw [witnessM3Oblique_pow 4, witnessM3Oblique_pow 3]
    calc
      witnessShearS * witnessM3 ^ 4 * witnessShearSInv *
          (witnessShearS * witnessD3 * witnessShearSInv)
          = witnessShearS * witnessM3 ^ 4 * (witnessShearSInv * witnessShearS) *
              witnessD3 * witnessShearSInv := by simp only [Matrix.mul_assoc]
      _ = witnessShearS * (witnessM3 ^ 4 * witnessD3) * witnessShearSInv := by
          rw [witnessShearSInv_mul_S, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = witnessShearS * witnessM3 ^ 3 * witnessShearSInv := by rw [hD.power]

/-- Combined concrete index-3 oblique witness:
1. `witnessM3Oblique` is non-normal and satisfies `IsDrazinInverse witnessM3Oblique witnessD3Oblique 3`;
2. Its complementary projector `Q_ob := complementaryProjection witnessM3Oblique witnessD3Oblique`
   is genuinely oblique (`Q_ob * obliqueStarSeedMk witnessM3Oblique 1 3 ≠ 0`);
3. Yet `obliqueStarSeedMk witnessM3Oblique α 3 * Q_ob = 0` and every order-`p` hyperpower iterate
   preserves right-annihilation `hyperpowerIter p witnessM3Oblique (obliqueStarSeedMk witnessM3Oblique α 3) m * Q_ob = 0`. -/
theorem witnessM3Oblique_hyperpower_annihilation (p : ℕ) (α : ℝ) (m : ℕ) :
    let Q_ob := complementaryProjection witnessM3Oblique witnessD3Oblique
    IsDrazinInverse witnessM3Oblique witnessD3Oblique 3 ∧
      witnessM3Oblique * witnessM3Obliqueᵀ ≠ witnessM3Obliqueᵀ * witnessM3Oblique ∧
      Q_ob * obliqueStarSeedMk witnessM3Oblique (1 : ℝ) 3 ≠ 0 ∧
      obliqueStarSeedMk witnessM3Oblique α 3 * Q_ob = 0 ∧
      hyperpowerIter p witnessM3Oblique (obliqueStarSeedMk witnessM3Oblique α 3) m * Q_ob = 0 := by
  intro Q_ob
  have hD_ob := witnessM3Oblique_isDrazinInverse
  refine ⟨hD_ob, ?_, ?_,
    obliqueStarSeedMk_mul_Q_eq_zero hD_ob α,
    hyperpowerIter_obliqueStarSeedMk_mul_Q_eq_zero p hD_ob α m⟩
  · intro h
    have h11 := congrFun (congrFun h 1) 1
    simp [witnessM3Oblique, witnessShearS, witnessM3, witnessShearSInv,
      Matrix.mul_apply, Fin.sum_univ_four] at h11
    norm_num at h11
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have hM3_pow3 : witnessM3Oblique ^ 3 =
        !![(8 : ℝ), -8, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
      rw [witnessM3Oblique_pow 3]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessShearS, witnessM3, witnessShearSInv, pow_succ,
          Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    have hQ_eq : Q_ob =
        !![(0 : ℝ), 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
      dsimp [Q_ob, complementaryProjection, projection]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessM3Oblique, witnessD3Oblique, witnessShearS, witnessM3, witnessD3,
          witnessShearSInv]
    dsimp [obliqueStarSeedMk] at h00
    rw [one_smul] at h00
    rw [hM3_pow3, hQ_eq] at h00
    change (!![(0 : ℝ), 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] *
      ((!![(8 : ℝ), -8, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0])ᴴ *
       !![(8 : ℝ), -8, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0])) 0 0 = 0 at h00
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h00

end Index3ConcreteWitness

end InfoGeometry.PureMath.IndexKHyperpowerFittingBridge
