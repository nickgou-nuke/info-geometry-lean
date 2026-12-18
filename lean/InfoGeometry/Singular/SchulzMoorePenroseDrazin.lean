/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Singular.MoorePenrose
import InfoGeometry.Singular.Drazin

set_option autoImplicit false

namespace InfoGeometry.Singular.SchulzMoorePenroseDrazin

open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.Singular.Drazin

/-!
# Schulz–Hyperpower Moore–Penrose Iteration and Cline–Greville Drazin Reduction

Formalizes the algebraic core behind GPU / Ozaki-II tensor-core generalized inverse solvers:
1. Quadratic Schulz (`X (2 - A X)`) and cubic hyperpower (`X (3 - 3 A X + (A X)^2)`)
   residual identities in an arbitrary associative ring, fixed-point characterization on
   Moore–Penrose inverses, quadratic error contraction in the `(R(A†), N(A†)⊥)` subspace,
   and preservation of self-adjoint idempotent-approximation products.
2. Cline–Greville–Hartwig Drazin reduction: for any Drazin inverse `D` of index `k`,
   every generalized inner inverse `G` of `A ^ (2 * k + 1)` — in particular its
   Moore–Penrose inverse `(A ^ (2 * k + 1))†` — recovers `D` via `A^k * G * A^k = D`,
   with exact propagation of generalized-inverse residuals to the Drazin approximation.
-/

section SchulzHyperpowerMoorePenrose

variable {R : Type*} [Ring R]

/-- Quadratic Newton–Schulz step for generalized inverse iteration: `X ↦ X (2 - A X)`. -/
def schulzStep (A X : R) : R :=
  X * (2 - A * X)

/-- Cubic (3rd-order) hyperpower step for generalized inverse iteration:
`X ↦ X (3 - 3 A X + (A X)^2)`. -/
def hyperpower3Step (A X : R) : R :=
  X * (3 - 3 * (A * X) + (A * X) * (A * X))

/-- Right-residual squaring under a Schulz step: `1 - A * schulzStep A X = (1 - A * X)^2`. -/
theorem schulzStep_residual_sq (A X : R) :
    1 - A * schulzStep A X = (1 - A * X) * (1 - A * X) := by
  unfold schulzStep
  noncomm_ring

/-- Left-residual squaring under a Schulz step: `1 - schulzStep A X * A = (1 - X * A)^2`. -/
theorem schulzStep_left_residual_sq (A X : R) :
    1 - schulzStep A X * A = (1 - X * A) * (1 - X * A) := by
  unfold schulzStep
  noncomm_ring

/-- Right-residual cubing under a 3rd-order hyperpower step:
`1 - A * hyperpower3Step A X = (1 - A * X)^3`. -/
theorem hyperpower3Step_residual_cube (A X : R) :
    1 - A * hyperpower3Step A X = (1 - A * X) * (1 - A * X) * (1 - A * X) := by
  unfold hyperpower3Step
  noncomm_ring

/-- Left-residual cubing under a 3rd-order hyperpower step:
`1 - hyperpower3Step A X * A = (1 - X * A)^3`. -/
theorem hyperpower3Step_left_residual_cube (A X : R) :
    1 - hyperpower3Step A X * A = (1 - X * A) * (1 - X * A) * (1 - X * A) := by
  unfold hyperpower3Step
  noncomm_ring

/-- Any outer generalized inverse (`B * A * B = B`) is a fixed point of the Schulz map. -/
theorem schulzStep_fixed_of_outerInv {A B : R} (hB : B * A * B = B) :
    schulzStep A B = B := by
  unfold schulzStep
  calc
    B * (2 - A * B) = B * 2 - B * A * B := by noncomm_ring
    _ = B * 2 - B := by rw [hB]
    _ = B := by noncomm_ring

/-- Any outer generalized inverse (`B * A * B = B`) is a fixed point of the cubic hyperpower map. -/
theorem hyperpower3Step_fixed_of_outerInv {A B : R} (hB : B * A * B = B) :
    hyperpower3Step A B = B := by
  unfold hyperpower3Step
  calc
    B * (3 - 3 * (A * B) + (A * B) * (A * B))
        = B * 3 - 3 * (B * A * B) + (B * A * B) * (A * B) := by noncomm_ring
    _ = B * 3 - 3 * B + B * (A * B) := by rw [hB]
    _ = B * 3 - 3 * B + (B * A * B) := by noncomm_ring
    _ = B * 3 - 3 * B + B := by rw [hB]
    _ = B := by noncomm_ring

/-- Every Moore–Penrose inverse is fixed by the Schulz step. -/
theorem schulzStep_fixed_of_moorePenrose [StarRing R] {A B : R}
    (hMP : IsMoorePenroseInverse A B) :
    schulzStep A B = B :=
  schulzStep_fixed_of_outerInv hMP.2.1

/-- Every Moore–Penrose inverse is fixed by the cubic hyperpower step. -/
theorem hyperpower3Step_fixed_of_moorePenrose [StarRing R] {A B : R}
    (hMP : IsMoorePenroseInverse A B) :
    hyperpower3Step A B = B :=
  hyperpower3Step_fixed_of_outerInv hMP.2.1

/-- Exact quadratic error identity for Schulz iteration inside the `(B * A, A * B)` subspace:
if `B * A * B = B`, `B * A * X = X`, and `X * A * B = X`, then
`schulzStep A X - B = -((X - B) * A * (X - B))`. -/
theorem schulzStep_error_sq_of_subspace {A B X : R}
    (hB : B * A * B = B) (h_left : B * A * X = X) (h_right : X * A * B = X) :
    schulzStep A X - B = -((X - B) * A * (X - B)) := by
  unfold schulzStep
  calc
    X * (2 - A * X) - B = X + X - X * A * X - B := by noncomm_ring
    _ = X * A * B + B * A * X - X * A * X - B * A * B := by rw [h_right, h_left, hB]
    _ = -((X - B) * A * (X - B)) := by noncomm_ring

/-- Schulz iteration preserves membership in the `(B * A, A * B)` two-sided subspace
whenever `B * A * B = B`. -/
theorem schulzStep_preserves_subspace {A B X : R}
    (h_left : B * A * X = X) (h_right : X * A * B = X) :
    B * A * schulzStep A X = schulzStep A X ∧ schulzStep A X * A * B = schulzStep A X := by
  unfold schulzStep
  constructor
  · calc
      B * A * (X * (2 - A * X))
          = (B * A * X) * (2 - A * X) := by noncomm_ring
      _ = X * (2 - A * X) := by rw [h_left]
  · calc
      X * (2 - A * X) * A * B
          = 2 * (X * A * B) - X * A * (X * A * B) := by noncomm_ring
      _ = 2 * X - X * A * X := by rw [h_right]
      _ = X * (2 - A * X) := by noncomm_ring

/-- Starting seed `A†` lies in the Moore–Penrose `(B * A, A * B)` two-sided subspace:
`B * A * A† = A†` and `A† * A * B = A†`. -/
theorem moorePenrose_star_in_subspace [StarRing R] {A B : R}
    (hMP : IsMoorePenroseInverse A B) :
    B * A * A† = A† ∧ A† * A * B = A† := by
  constructor
  · calc
      B * A * A† = (B * A)† * A† := by rw [hMP.2.2.2]
      _ = (A * (B * A))† := by rw [← star_mul]
      _ = (A * B * A)† := by rw [mul_assoc]
      _ = A† := by rw [hMP.1]
  · calc
      A† * A * B = A† * (A * B) := by rw [mul_assoc]
      _ = A† * (A * B)† := by rw [hMP.2.2.1]
      _ = (A * B * A)† := by rw [← star_mul]
      _ = A† := by rw [hMP.1]

/-- Schulz updates preserve Hermiticity of both `A * X` and `X * A`, guaranteeing that
iterative refinements stay aligned with the Moore–Penrose symmetry conditions. -/
theorem schulzStep_preserves_selfAdjoint_products [StarRing R] {A X : R}
    (hAX : (A * X)† = A * X) (hXA : (X * A)† = X * A) :
    (A * schulzStep A X)† = A * schulzStep A X ∧
      (schulzStep A X * A)† = schulzStep A X * A := by
  unfold schulzStep
  constructor
  · have h_expand : A * (X * (2 - A * X)) = (A * X + A * X) - (A * X) * (A * X) := by
      noncomm_ring
    calc
      (A * (X * (2 - A * X)))†
          = ((A * X + A * X) - (A * X) * (A * X))† := by rw [h_expand]
      _ = (A * X + A * X)† - ((A * X) * (A * X))† := by rw [star_sub]
      _ = ((A * X)† + (A * X)†) - (A * X)† * (A * X)† := by
            rw [star_add]
            congr 1
            exact star_mul _ _
      _ = (A * X + A * X) - (A * X) * (A * X) := by rw [hAX]
      _ = A * (X * (2 - A * X)) := h_expand.symm
  · have h_expand : X * (2 - A * X) * A = (X * A + X * A) - (X * A) * (X * A) := by
      noncomm_ring
    calc
      (X * (2 - A * X) * A)†
          = ((X * A + X * A) - (X * A) * (X * A))† := by rw [h_expand]
      _ = (X * A + X * A)† - ((X * A) * (X * A))† := by rw [star_sub]
      _ = ((X * A)† + (X * A)†) - (X * A)† * (X * A)† := by
            rw [star_add]
            congr 1
            exact star_mul _ _
      _ = (X * A + X * A) - (X * A) * (X * A) := by rw [hXA]
      _ = X * (2 - A * X) * A := h_expand.symm

end SchulzHyperpowerMoorePenrose

section ClineGrevilleDrazinReduction

variable {R : Type*} [Ring R]

private lemma commute_pow_left {x y : R} (h : x * y = y * x) :
    ∀ m : ℕ, x ^ m * y = y * x ^ m
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, mul_assoc, h, ← mul_assoc, commute_pow_left h m, mul_assoc]

/-- Commutativity of arbitrary powers of `A` and its Drazin inverse `D`. -/
theorem drazin_pow_comm {A D : R} {k : ℕ} (hD : IsDrazinInverse A D k) (m n : ℕ) :
    A ^ m * D ^ n = D ^ n * A ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, commute_pow_left hD.comm m, ← mul_assoc]

/-- For every `m ≥ 1`, `A ^ (m + 1) * D ^ (m + 1) = A * D` collapses to the spectral projector. -/
theorem drazin_pow_mul_pow_eq_proj {A D : R} {k : ℕ} (hD : IsDrazinInverse A D k) :
    ∀ m : ℕ, A ^ (m + 1) * D ^ (m + 1) = A * D
  | 0 => by simp
  | m + 1 => by
      have ih := drazin_pow_mul_pow_eq_proj hD m
      calc
        A ^ (m + 2) * D ^ (m + 2)
            = (A * A ^ (m + 1)) * (D ^ (m + 1) * D) := by
              rw [pow_succ' A (m + 1), pow_succ D (m + 1)]
        _ = A * (A ^ (m + 1) * D ^ (m + 1)) * D := by noncomm_ring
        _ = A * (A * D) * D := by rw [ih]
        _ = A * (D * A) * D := by rw [hD.comm]
        _ = A * (D * A * D) := by noncomm_ring
        _ = A * D := by rw [hD.dad_eq_d]

/-- Core Drazin power-cancellation identity for all indices `k`: `A ^ k * D ^ (k + 1) = D`. -/
theorem drazin_pow_mul_pow_succ {A D : R} {k : ℕ} (hD : IsDrazinInverse A D k) :
    A ^ k * D ^ (k + 1) = D := by
  cases k with
  | zero => simp
  | succ m =>
      calc
        A ^ (m + 1) * D ^ (m + 2)
            = (A ^ (m + 1) * D ^ (m + 1)) * D := by rw [pow_succ D (m + 1), ← mul_assoc]
        _ = (A * D) * D := by rw [drazin_pow_mul_pow_eq_proj hD m]
        _ = (D * A) * D := by rw [hD.comm]
        _ = D * A * D := by rfl
        _ = D := hD.dad_eq_d

/-- Left Drazin reduction factor: `D ^ (k + 1) * A ^ (2 * k + 1) = A ^ k`. -/
theorem drazin_pow_succ_mul_two_k_succ {A D : R} {k : ℕ} (hD : IsDrazinInverse A D k) :
    D ^ (k + 1) * A ^ (2 * k + 1) = A ^ k := by
  have h2k : 2 * k + 1 = k + (k + 1) := by omega
  rw [h2k, pow_add A k (k + 1), ← mul_assoc, ← drazin_pow_comm hD k (k + 1),
    drazin_pow_mul_pow_succ hD]
  rw [← commute_pow_left hD.comm (k + 1)]
  exact hD.pow_eq_pow_succ_mul.symm

/-- Right Drazin reduction factor: `A ^ (2 * k + 1) * D ^ (k + 1) = A ^ k`. -/
theorem drazin_two_k_succ_mul_pow_succ {A D : R} {k : ℕ} (hD : IsDrazinInverse A D k) :
    A ^ (2 * k + 1) * D ^ (k + 1) = A ^ k := by
  rw [drazin_pow_comm hD (2 * k + 1) (k + 1)]
  exact drazin_pow_succ_mul_two_k_succ hD

/-- **Cline–Greville–Hartwig Theorem (Generalized Inner-Inverse Form):**
If `D` is the index-`k` Drazin inverse of `A`, and `G` is any inner `{1}`-inverse of
`A ^ (2 * k + 1)` (`A^(2k+1) * G * A^(2k+1) = A^(2k+1)`), then `A^k * G * A^k = D`. -/
theorem drazin_eq_pow_mul_innerInv_mul_pow {A D G : R} {k : ℕ}
    (hD : IsDrazinInverse A D k)
    (hG : A ^ (2 * k + 1) * G * A ^ (2 * k + 1) = A ^ (2 * k + 1)) :
    A ^ k * G * A ^ k = D := by
  calc
    A ^ k * G * A ^ k
        = (D ^ (k + 1) * A ^ (2 * k + 1)) * G * (A ^ (2 * k + 1) * D ^ (k + 1)) := by
          rw [drazin_pow_succ_mul_two_k_succ hD, drazin_two_k_succ_mul_pow_succ hD]
    _ = D ^ (k + 1) * (A ^ (2 * k + 1) * G * A ^ (2 * k + 1)) * D ^ (k + 1) := by
          noncomm_ring
    _ = D ^ (k + 1) * A ^ (2 * k + 1) * D ^ (k + 1) := by rw [hG]
    _ = A ^ k * D ^ (k + 1) := by rw [drazin_pow_succ_mul_two_k_succ hD]
    _ = D := drazin_pow_mul_pow_succ hD

/-- **Drazin via Moore–Penrose Reduction:**
Every Moore–Penrose inverse `G = (A ^ (2 * k + 1))†` yields the exact Drazin inverse
`D = A^k * G * A^k`. -/
theorem drazin_eq_pow_mul_moorePenrose_mul_pow [StarRing R] {A D G : R} {k : ℕ}
    (hD : IsDrazinInverse A D k)
    (hMP : IsMoorePenroseInverse (A ^ (2 * k + 1)) G) :
    A ^ k * G * A ^ k = D :=
  drazin_eq_pow_mul_innerInv_mul_pow hD hMP.1

/-- `A^k * G * A^k` satisfies `IsDrazinInverse A _ k` whenever `G` is a Moore–Penrose
inverse of `A^(2*k+1)` (and `A` admits a Drazin inverse `D` of index `k`). -/
theorem isDrazinInverse_of_moorePenrose_pow [StarRing R] {A D G : R} {k : ℕ}
    (hD : IsDrazinInverse A D k)
    (hMP : IsMoorePenroseInverse (A ^ (2 * k + 1)) G) :
    IsDrazinInverse A (A ^ k * G * A ^ k) k := by
  rw [drazin_eq_pow_mul_moorePenrose_mul_pow hD hMP]
  exact hD

/-- Exact error transfer from an iterative generalized-inverse candidate `X` for `A^(2*k+1)`
to the lifted Drazin approximation `A^k * X * A^k`:
`A^k * X * A^k - D = D^(k+1) * (A^(2k+1) * X * A^(2k+1) - A^(2k+1)) * D^(k+1)`. -/
theorem drazin_approx_error_from_pow {A D X : R} {k : ℕ}
    (hD : IsDrazinInverse A D k) :
    A ^ k * X * A ^ k - D =
      D ^ (k + 1) * (A ^ (2 * k + 1) * X * A ^ (2 * k + 1) - A ^ (2 * k + 1)) * D ^ (k + 1) := by
  symm
  calc
    D ^ (k + 1) * (A ^ (2 * k + 1) * X * A ^ (2 * k + 1) - A ^ (2 * k + 1)) * D ^ (k + 1)
        = (D ^ (k + 1) * A ^ (2 * k + 1)) * X * (A ^ (2 * k + 1) * D ^ (k + 1)) -
            (D ^ (k + 1) * A ^ (2 * k + 1)) * D ^ (k + 1) := by noncomm_ring
    _ = A ^ k * X * A ^ k - A ^ k * D ^ (k + 1) := by
          rw [drazin_pow_succ_mul_two_k_succ hD, drazin_two_k_succ_mul_pow_succ hD]
    _ = A ^ k * X * A ^ k - D := by rw [drazin_pow_mul_pow_succ hD]

/-- Combined Schulz fixed-point invariance for the Cline–Greville Drazin lift of
`G = (A^(2*k+1))†`. -/
theorem drazin_schulzStep_fixed [StarRing R] {A D G : R} {k : ℕ}
    (hD : IsDrazinInverse A D k)
    (hMP : IsMoorePenroseInverse (A ^ (2 * k + 1)) G) :
    A ^ k * schulzStep (A ^ (2 * k + 1)) G * A ^ k = D := by
  rw [schulzStep_fixed_of_moorePenrose hMP]
  exact drazin_eq_pow_mul_moorePenrose_mul_pow hD hMP

end ClineGrevilleDrazinReduction

section CoreNilpotentSplit

variable {R : Type*} [Ring R]

/-- Core (spectral / invertible-on-range) part `A_C = A^2 A^D` induced by a Drazin inverse `D`. -/
def drazinCore (A D : R) : R :=
  A * A * D

/-- Nilpotent part `A_N = A - A^2 A^D` induced by a Drazin inverse `D`. -/
def drazinNilp (A D : R) : R :=
  A - A * A * D

/-- Exact additive core–nilpotent reconstruction: `A_C + A_N = A`. -/
theorem drazinCore_add_drazinNilp (A D : R) :
    drazinCore A D + drazinNilp A D = A := by
  unfold drazinCore drazinNilp
  abel

/-- Left orthogonality of the core–nilpotent split: `A_C * A_N = 0`. -/
theorem drazinCore_mul_drazinNilp_eq_zero {A D : R} {k : ℕ} (hD : IsDrazinInverse A D k) :
    drazinCore A D * drazinNilp A D = 0 := by
  unfold drazinCore drazinNilp
  calc
    (A * A * D) * (A - A * A * D)
        = A * A * (D * A) - A * A * (D * A) * A * D := by noncomm_ring
    _ = A * A * (A * D) - A * A * (A * D) * A * D := by rw [hD.comm]
    _ = A * A * A * D - A * A * A * (D * A * D) := by noncomm_ring
    _ = A * A * A * D - A * A * A * D := by rw [hD.dad_eq_d]
    _ = 0 := sub_self _

/-- Right orthogonality of the core–nilpotent split: `A_N * A_C = 0`. -/
theorem drazinNilp_mul_drazinCore_eq_zero {A D : R} {k : ℕ} (hD : IsDrazinInverse A D k) :
    drazinNilp A D * drazinCore A D = 0 := by
  unfold drazinCore drazinNilp
  calc
    (A - A * A * D) * (A * A * D)
        = A * A * A * D - A * A * (D * A) * A * D := by noncomm_ring
    _ = A * A * A * D - A * A * (A * D) * A * D := by rw [hD.comm]
    _ = A * A * A * D - A * A * A * (D * A * D) := by noncomm_ring
    _ = A * A * A * D - A * A * A * D := by rw [hD.dad_eq_d]
    _ = 0 := sub_self _

/-- At index `0` (when `A` is invertible with `A^0 = A * D`), the nilpotent component vanishes. -/
theorem drazinNilp_eq_zero_of_index_zero {A D : R} (hD : IsDrazinInverse A D 0) :
    drazinNilp A D = 0 := by
  unfold drazinNilp
  have h1 : (1 : R) = A * D := by simpa using hD.pow_eq_pow_succ_mul
  calc
    A - A * A * D = A * 1 - A * (A * D) := by noncomm_ring
    _ = A * (A * D) - A * (A * D) := by rw [← h1]
    _ = 0 := sub_self _

/-- Nilpotency of index `k ≥ 1`: `(A_N)^k = 0` for the core–nilpotent split induced by `D`. -/
theorem drazinNilp_pow_eq_zero {A D : R} {k : ℕ}
    (hD : IsDrazinInverse A D k) (hk : 1 ≤ k) :
    (drazinNilp A D) ^ k = 0 := by
  let Q : R := 1 - A * D
  have hQ_idem : Q * Q = Q := by
    dsimp [Q]
    calc
      (1 - A * D) * (1 - A * D)
          = 1 - A * D - A * D + A * (D * A * D) := by noncomm_ring
      _ = 1 - A * D - A * D + A * D := by rw [hD.dad_eq_d]
      _ = 1 - A * D := by noncomm_ring
  have hAQ : A * Q = Q * A := by
    dsimp [Q]
    calc
      A * (1 - A * D) = A - A * (A * D) := by noncomm_ring
      _ = A - A * (D * A) := by rw [hD.comm]
      _ = (1 - A * D) * A := by noncomm_ring
  have hNilp : drazinNilp A D = A * Q := by
    unfold drazinNilp
    dsimp [Q]
    noncomm_ring
  have hPow : ∀ m : ℕ, (A * Q) ^ (m + 1) = A ^ (m + 1) * Q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        calc
          (A * Q) ^ (m + 2) = (A * Q) ^ (m + 1) * (A * Q) := by rw [pow_succ]
          _ = (A ^ (m + 1) * Q) * (A * Q) := by rw [ih]
          _ = A ^ (m + 1) * (Q * A) * Q := by noncomm_ring
          _ = A ^ (m + 1) * (A * Q) * Q := by rw [← hAQ]
          _ = (A ^ (m + 1) * A) * (Q * Q) := by noncomm_ring
          _ = A ^ (m + 2) * Q := by rw [hQ_idem, ← pow_succ]
  cases k with
  | zero => exact absurd hk (by omega)
  | succ m =>
      rw [hNilp, hPow m]
      dsimp [Q]
      calc
        A ^ (m + 1) * (1 - A * D)
            = A ^ (m + 1) - (A ^ (m + 1) * A) * D := by noncomm_ring
        _ = A ^ (m + 1) - A ^ (m + 2) * D := by rw [← pow_succ]
        _ = A ^ (m + 1) - A ^ (m + 1) := by rw [← hD.pow_eq_pow_succ_mul]
        _ = 0 := sub_self _

end CoreNilpotentSplit

end InfoGeometry.Singular.SchulzMoorePenroseDrazin
