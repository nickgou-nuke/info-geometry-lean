/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Newton–Schulz Iteration & Cline–Campbell–Meyer Drazin Bridge

Zero-structure algebraic formalization of the two non-SVD matrix inversion kernels
executed on the GB10 Ozaki-II CRT tensor-core engine:

1. **Newton–Schulz Hyperpower Contraction (`NewtonSchulz`):**
   For `nsStep a x := x * (2 - a * x)` and `m`-fold iteration `nsIter a x₀ m`,
   - `nsStep_residual_sq`: `1 - a * nsStep a x = (1 - a * x) ^ 2`
   - `nsStep_left_residual_sq`: `1 - nsStep a x * a = (1 - x * a) ^ 2`
   - `nsIter_residual_pow`: `1 - a * nsIter a x₀ m = (1 - a * x₀) ^ (2 ^ m)`
   - `nsIter_left_residual_pow`: `1 - nsIter a x₀ m * a = (1 - x₀ * a) ^ (2 ^ m)`
   - `nsStep_preserves_comm` & `nsIter_preserves_comm`: preservation of `a * x = x * a`
   - `nsStep_preserves_left_range` & `nsStep_preserves_right_range`: ideal/range invariance
   - `nsStep_preserves_star_proj`: preservation of self-adjointness of `a * x` and `x * a`

2. **Cline–Campbell–Meyer Drazin Reduction (`ClineCampbellMeyer`):**
   With `clineDrazin a m_pinv k := a ^ k * m_pinv * a ^ k`, given index-`k` ascent/descent
   witnesses `a ^ (k + 1) * x = a ^ k`, `y * a ^ (k + 1) = a ^ k`, and ANY `{1}`-inverse
   `a ^ (2 * k + 1) * m_pinv * a ^ (2 * k + 1) = a ^ (2 * k + 1)`:
   - `clineDrazin_indep`: `clineDrazin a m_pinv k = a ^ k * x ^ (k + 1) = y ^ (k + 1) * a ^ k`
   - `clineDrazin_eq_pow`: `a ^ (k + 1) * clineDrazin a m_pinv k = a ^ k`
   - `clineDrazin_eq_pow_right`: `clineDrazin a m_pinv k * a ^ (k + 1) = a ^ k`
   - `clineDrazin_outer`: `clineDrazin a m_pinv k * a * clineDrazin a m_pinv k = clineDrazin a m_pinv k`
   - `clineDrazin_comm`: `a * clineDrazin a m_pinv k = clineDrazin a m_pinv k * a`

3. **Core–Nilpotent Decomposition (`CoreNilpotentSplit`):**
   For any Drazin inverse `d` of `a` at index `k`, with spectral projector `p := a * d`,
   - `drazinProj_idem`: `p * p = p`
   - `core_add_nilp`: `a * a * d + (a - a * a * d) = a`
   - `core_mul_nilp_zero` & `nilp_mul_core_zero`: mutual orthogonality
   - `nilp_pow_eq_zero`: `(a - a * a * d) ^ k = 0` for `1 ≤ k`
-/

namespace InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge

section NewtonSchulz

variable {R : Type*} [Ring R]

/-- Single Newton–Schulz quadratic hyperpower step `x ↦ x (2 - a x)`. -/
def nsStep (a x : R) : R := x * (2 - a * x)

/-- `m`-fold Newton–Schulz iteration starting from `x₀`. -/
def nsIter (a x₀ : R) : ℕ → R
  | 0 => x₀
  | m + 1 => nsStep a (nsIter a x₀ m)

/-- Right residual squares under one Newton–Schulz step: `1 - a * X₁ = (1 - a * X) ^ 2`. -/
theorem nsStep_residual_sq (a x : R) :
    1 - a * nsStep a x = (1 - a * x) ^ 2 := by
  unfold nsStep
  rw [sq, ← one_add_one_eq_two]
  noncomm_ring

/-- Left residual squares under one Newton–Schulz step: `1 - X₁ * a = (1 - X * a) ^ 2`. -/
theorem nsStep_left_residual_sq (a x : R) :
    1 - nsStep a x * a = (1 - x * a) ^ 2 := by
  unfold nsStep
  rw [sq, ← one_add_one_eq_two]
  noncomm_ring

/-- Right residual decays as the `(2 ^ m)`-th power after `m` Newton–Schulz steps. -/
theorem nsIter_residual_pow (a x₀ : R) :
    ∀ m : ℕ, 1 - a * nsIter a x₀ m = (1 - a * x₀) ^ (2 ^ m)
  | 0 => by simp [nsIter]
  | m + 1 => by
      rw [nsIter, nsStep_residual_sq, nsIter_residual_pow a x₀ m, ← pow_mul, Nat.pow_succ]

/-- Left residual decays as the `(2 ^ m)`-th power after `m` Newton–Schulz steps. -/
theorem nsIter_left_residual_pow (a x₀ : R) :
    ∀ m : ℕ, 1 - nsIter a x₀ m * a = (1 - x₀ * a) ^ (2 ^ m)
  | 0 => by simp [nsIter]
  | m + 1 => by
      rw [nsIter, nsStep_left_residual_sq, nsIter_left_residual_pow a x₀ m, ← pow_mul, Nat.pow_succ]

/-- Newton–Schulz preserves commutation with `a`. -/
theorem nsStep_preserves_comm {a x : R} (h : a * x = x * a) :
    a * nsStep a x = nsStep a x * a := by
  unfold nsStep
  calc a * (x * (2 - a * x))
      = (a * x) * 2 - (a * x) * (a * x) := by
          rw [← one_add_one_eq_two]; noncomm_ring
    _ = (x * a) * 2 - (x * a) * (x * a) := by rw [h]
    _ = (x * (2 - a * x)) * a := by
          rw [← one_add_one_eq_two]; noncomm_ring

/-- `m`-fold Newton–Schulz preserves commutation with `a` from `x₀`. -/
theorem nsIter_preserves_comm {a x₀ : R} (h : a * x₀ = x₀ * a) :
    ∀ m : ℕ, a * nsIter a x₀ m = nsIter a x₀ m * a
  | 0 => h
  | m + 1 => nsStep_preserves_comm (nsIter_preserves_comm h m)

/-- Right-ideal / column-space preservation: `x = b * y → nsStep a x = b * y'`. -/
theorem nsStep_preserves_left_range {a b x y : R} (hx : x = b * y) :
    nsStep a x = b * (y * (2 - a * x)) := by
  unfold nsStep
  rw [hx, mul_assoc]

/-- Left-ideal / row-space preservation: `x = y * b → nsStep a x = y' * b`. -/
theorem nsStep_preserves_right_range {a b x y : R} (hx : x = y * b) :
    nsStep a x = (y * (2 - b * a * y)) * b := by
  unfold nsStep
  rw [hx, ← one_add_one_eq_two]
  noncomm_ring

/-- Range preservation specifically for `b = star a` (`X = A* Y` stays in `Range(A*)`). -/
theorem nsStep_preserves_range_star {Rstar : Type*} [Ring Rstar] [StarRing Rstar]
    {a x y : Rstar} (hx : x = star a * y) :
    nsStep a x = star a * (y * (2 - a * x)) :=
  nsStep_preserves_left_range hx

/-- Self-adjointness preservation for the left projector `a * x` under Newton–Schulz. -/
theorem nsStep_preserves_star_left_proj {Rstar : Type*} [Ring Rstar] [StarRing Rstar]
    {a x : Rstar} (hsa : star (a * x) = a * x) :
    star (a * nsStep a x) = a * nsStep a x := by
  have h1 : a * nsStep a x = 1 - (1 - a * x) ^ 2 := by
    calc a * nsStep a x
        = 1 - (1 - a * nsStep a x) := by abel
      _ = 1 - (1 - a * x) ^ 2 := by rw [nsStep_residual_sq]
  rw [h1, star_sub, star_one, star_pow, star_sub, star_one, hsa]

/-- Self-adjointness preservation for the right projector `x * a` under Newton–Schulz. -/
theorem nsStep_preserves_star_right_proj {Rstar : Type*} [Ring Rstar] [StarRing Rstar]
    {a x : Rstar} (hsa : star (x * a) = x * a) :
    star (nsStep a x * a) = nsStep a x * a := by
  have h1 : nsStep a x * a = 1 - (1 - x * a) ^ 2 := by
    calc nsStep a x * a
        = 1 - (1 - nsStep a x * a) := by abel
      _ = 1 - (1 - x * a) ^ 2 := by rw [nsStep_left_residual_sq]
  rw [h1, star_sub, star_one, star_pow, star_sub, star_one, hsa]

end NewtonSchulz

section ClineCampbellMeyer

variable {R : Type*} [Ring R]

/--
Cline–Campbell–Meyer formula for the Drazin inverse of index `≤ k` using any
`{1}`-inverse `m_pinv` of `a ^ (2 * k + 1)`:
`A^D = A^k (A^{2k+1})⁺ A^k`.
-/
def clineDrazin (a m_pinv : R) (k : ℕ) : R :=
  a ^ k * m_pinv * a ^ k

lemma right_pow_absorb {a x : R} {k : ℕ} (hx : a ^ (k + 1) * x = a ^ k) :
    ∀ j : ℕ, a ^ (k + j) * x ^ j = a ^ k
  | 0 => by simp
  | j + 1 => by
      calc a ^ (k + (j + 1)) * x ^ (j + 1)
          = a ^ (j + (k + 1)) * x ^ (1 + j) := by
              rw [show k + (j + 1) = j + (k + 1) by omega, show j + 1 = 1 + j by omega]
        _ = (a ^ j * a ^ (k + 1)) * (x * x ^ j) := by
              rw [pow_add a j (k + 1), pow_add x 1 j, pow_one]
        _ = a ^ j * (a ^ (k + 1) * x) * x ^ j := by noncomm_ring
        _ = a ^ j * a ^ k * x ^ j := by rw [hx]
        _ = a ^ (k + j) * x ^ j := by
              rw [mul_assoc, ← mul_assoc (a ^ j), ← pow_add, Nat.add_comm j k]
        _ = a ^ k := right_pow_absorb hx j

lemma left_pow_absorb {a y : R} {k : ℕ} (hy : y * a ^ (k + 1) = a ^ k) :
    ∀ j : ℕ, y ^ j * a ^ (k + j) = a ^ k
  | 0 => by simp
  | j + 1 => by
      calc y ^ (j + 1) * a ^ (k + (j + 1))
          = (y ^ j * y) * (a ^ (k + 1) * a ^ j) := by
              rw [pow_add, pow_one, show k + (j + 1) = (k + 1) + j by omega, pow_add]
        _ = y ^ j * (y * a ^ (k + 1)) * a ^ j := by noncomm_ring
        _ = y ^ j * a ^ k * a ^ j := by rw [hy]
        _ = y ^ j * a ^ (k + j) := by rw [mul_assoc, pow_add]
        _ = a ^ k := left_pow_absorb hy j

/--
Gauge-independence of Cline–Campbell–Meyer: for ANY `{1}`-inverse `m_pinv` of
`a ^ (2 * k + 1)`, `clineDrazin a m_pinv k` equals `a ^ k * x ^ (k + 1)`.
-/
theorem clineDrazin_eq_core_right {a m_pinv x y : R} {k : ℕ}
    (hx : a ^ (k + 1) * x = a ^ k)
    (hy : y * a ^ (k + 1) = a ^ k)
    (hm : a ^ (2 * k + 1) * m_pinv * a ^ (2 * k + 1) = a ^ (2 * k + 1)) :
    clineDrazin a m_pinv k = a ^ k * x ^ (k + 1) := by
  have hL : y ^ (k + 1) * a ^ (2 * k + 1) = a ^ k := by
    rw [show 2 * k + 1 = k + (k + 1) by omega]
    exact left_pow_absorb hy (k + 1)
  have hR : a ^ (2 * k + 1) * x ^ (k + 1) = a ^ k := by
    rw [show 2 * k + 1 = k + (k + 1) by omega]
    exact right_pow_absorb hx (k + 1)
  calc clineDrazin a m_pinv k
      = (y ^ (k + 1) * a ^ (2 * k + 1)) * m_pinv * (a ^ (2 * k + 1) * x ^ (k + 1)) := by
          unfold clineDrazin
          rw [hL, hR]
    _ = y ^ (k + 1) * (a ^ (2 * k + 1) * m_pinv * a ^ (2 * k + 1)) * x ^ (k + 1) := by
          noncomm_ring
    _ = y ^ (k + 1) * a ^ (2 * k + 1) * x ^ (k + 1) := by rw [hm]
    _ = a ^ k * x ^ (k + 1) := by rw [hL]

/--
Dual core representation: `clineDrazin a m_pinv k = y ^ (k + 1) * a ^ k`.
-/
theorem clineDrazin_eq_core_left {a m_pinv x y : R} {k : ℕ}
    (hx : a ^ (k + 1) * x = a ^ k)
    (hy : y * a ^ (k + 1) = a ^ k)
    (hm : a ^ (2 * k + 1) * m_pinv * a ^ (2 * k + 1) = a ^ (2 * k + 1)) :
    clineDrazin a m_pinv k = y ^ (k + 1) * a ^ k := by
  have hL : y ^ (k + 1) * a ^ (2 * k + 1) = a ^ k := by
    rw [show 2 * k + 1 = k + (k + 1) by omega]
    exact left_pow_absorb hy (k + 1)
  have hR : a ^ (2 * k + 1) * x ^ (k + 1) = a ^ k := by
    rw [show 2 * k + 1 = k + (k + 1) by omega]
    exact right_pow_absorb hx (k + 1)
  calc clineDrazin a m_pinv k
      = a ^ k * x ^ (k + 1) := clineDrazin_eq_core_right hx hy hm
    _ = y ^ (k + 1) * a ^ (2 * k + 1) * x ^ (k + 1) := by rw [hL]
    _ = y ^ (k + 1) * (a ^ (2 * k + 1) * x ^ (k + 1)) := by rw [mul_assoc]
    _ = y ^ (k + 1) * a ^ k := by rw [hR]

/-- **Drazin Axiom 1 (left):** `a ^ (k + 1) * A^D = a ^ k`. -/
theorem clineDrazin_eq_pow {a m_pinv x y : R} {k : ℕ}
    (hx : a ^ (k + 1) * x = a ^ k)
    (hy : y * a ^ (k + 1) = a ^ k)
    (hm : a ^ (2 * k + 1) * m_pinv * a ^ (2 * k + 1) = a ^ (2 * k + 1)) :
    a ^ (k + 1) * clineDrazin a m_pinv k = a ^ k := by
  rw [clineDrazin_eq_core_right hx hy hm, ← mul_assoc, ← pow_add,
      show k + 1 + k = 2 * k + 1 by omega, show 2 * k + 1 = k + (k + 1) by omega]
  exact right_pow_absorb hx (k + 1)

/-- **Drazin Axiom 1 (right):** `A^D * a ^ (k + 1) = a ^ k`. -/
theorem clineDrazin_eq_pow_right {a m_pinv x y : R} {k : ℕ}
    (hx : a ^ (k + 1) * x = a ^ k)
    (hy : y * a ^ (k + 1) = a ^ k)
    (hm : a ^ (2 * k + 1) * m_pinv * a ^ (2 * k + 1) = a ^ (2 * k + 1)) :
    clineDrazin a m_pinv k * a ^ (k + 1) = a ^ k := by
  rw [clineDrazin_eq_core_left hx hy hm, mul_assoc, ← pow_add,
      show k + (k + 1) = k + (k + 1) from rfl]
  exact left_pow_absorb hy (k + 1)

/-- **Drazin Axiom 2 (outer inverse):** `A^D * a * A^D = A^D`. -/
theorem clineDrazin_outer {a m_pinv x y : R} {k : ℕ}
    (hx : a ^ (k + 1) * x = a ^ k)
    (hy : y * a ^ (k + 1) = a ^ k)
    (hm : a ^ (2 * k + 1) * m_pinv * a ^ (2 * k + 1) = a ^ (2 * k + 1)) :
    clineDrazin a m_pinv k * a * clineDrazin a m_pinv k = clineDrazin a m_pinv k := by
  have hR : a ^ (2 * k + 1) * x ^ (k + 1) = a ^ k := by
    rw [show 2 * k + 1 = k + (k + 1) by omega]
    exact right_pow_absorb hx (k + 1)
  calc clineDrazin a m_pinv k * a * clineDrazin a m_pinv k
      = (y ^ (k + 1) * a ^ k) * a * (a ^ k * x ^ (k + 1)) := by
          conv_lhs =>
            arg 1; arg 1
            rw [clineDrazin_eq_core_left hx hy hm]
          rw [clineDrazin_eq_core_right hx hy hm]
    _ = y ^ (k + 1) * (a ^ k * a * a ^ k) * x ^ (k + 1) := by simp only [mul_assoc]
    _ = y ^ (k + 1) * (a ^ (2 * k + 1) * x ^ (k + 1)) := by
          have ha : a ^ k * a * a ^ k = a ^ (2 * k + 1) := by
            rw [show 2 * k + 1 = k + 1 + k by omega, pow_add, pow_add, pow_one]
          rw [ha]; simp only [mul_assoc]
    _ = y ^ (k + 1) * a ^ k := by rw [hR]
    _ = clineDrazin a m_pinv k := (clineDrazin_eq_core_left hx hy hm).symm

/-- **Drazin Axiom 3 (commutation):** `a * A^D = A^D * a`. -/
theorem clineDrazin_comm {a m_pinv x y : R} {k : ℕ}
    (hx : a ^ (k + 1) * x = a ^ k)
    (hy : y * a ^ (k + 1) = a ^ k)
    (hm : a ^ (2 * k + 1) * m_pinv * a ^ (2 * k + 1) = a ^ (2 * k + 1)) :
    a * clineDrazin a m_pinv k = clineDrazin a m_pinv k * a := by
  have hL_k : y ^ k * a ^ (2 * k) = a ^ k := by
    rw [show 2 * k = k + k by omega]
    exact left_pow_absorb hy k
  have hR_k : a ^ (2 * k) * x ^ k = a ^ k := by
    rw [show 2 * k = k + k by omega]
    exact right_pow_absorb hx k
  calc a * clineDrazin a m_pinv k
      = a * (a ^ k * x ^ (k + 1)) := by rw [clineDrazin_eq_core_right hx hy hm]
    _ = (a ^ (k + 1) * x) * x ^ k := by
          rw [pow_succ' x k, pow_succ' a k]; simp only [mul_assoc]
    _ = a ^ k * x ^ k := by rw [hx]
    _ = (y ^ k * a ^ (2 * k)) * x ^ k := by rw [hL_k]
    _ = y ^ k * (a ^ (2 * k) * x ^ k) := by rw [mul_assoc]
    _ = y ^ k * a ^ k := by rw [hR_k]
    _ = y ^ k * (y * a ^ (k + 1)) := by rw [hy]
    _ = (y ^ (k + 1) * a ^ k) * a := by
          rw [pow_succ y k, pow_succ a k]; simp only [mul_assoc]
    _ = clineDrazin a m_pinv k * a := by rw [clineDrazin_eq_core_left hx hy hm]

end ClineCampbellMeyer

section CoreNilpotentSplit

variable {R : Type*} [Ring R]

/-- Drazin spectral projector `P := a * d` onto the invertible core subspace. -/
def drazinProj (a d : R) : R := a * d

/-- Core–nilpotent projector `a * d` is idempotent whenever `d * a * d = d`. -/
theorem drazinProj_idem {a d : R} (h2 : d * a * d = d) :
    drazinProj a d * drazinProj a d = drazinProj a d := by
  unfold drazinProj
  calc (a * d) * (a * d)
      = a * (d * a * d) := by noncomm_ring
    _ = a * d := by rw [h2]

/-- Core–nilpotent additive splitting `a = (a * a * d) + (a - a * a * d)`. -/
theorem core_add_nilp (a d : R) :
    a * a * d + (a - a * a * d) = a := by
  abel

/-- Commutation of the spectral projector `a * d` with `a`. -/
lemma drazinProj_comm {a d : R} (h3 : a * d = d * a) :
    a * drazinProj a d = drazinProj a d * a := by
  unfold drazinProj
  calc a * (a * d) = a * (d * a) := by rw [h3]
    _ = (a * d) * a := by rw [mul_assoc]

/-- Left-right orthogonality: `(a * a * d) * (a - a * a * d) = 0`. -/
theorem core_mul_nilp_zero {a d : R} (h2 : d * a * d = d) (h3 : a * d = d * a) :
    (a * a * d) * (a - a * a * d) = 0 := by
  have hp : drazinProj a d * drazinProj a d = drazinProj a d := drazinProj_idem h2
  have hpc : a * drazinProj a d = drazinProj a d * a := drazinProj_comm h3
  have horth : drazinProj a d * (1 - drazinProj a d) = 0 := by
    calc drazinProj a d * (1 - drazinProj a d)
        = drazinProj a d - drazinProj a d * drazinProj a d := by noncomm_ring
      _ = 0 := by rw [hp, sub_self]
  have hcore : a * a * d = a * drazinProj a d := by unfold drazinProj; rw [mul_assoc]
  have hnilp : a - a * a * d = a * (1 - drazinProj a d) := by
    unfold drazinProj; noncomm_ring
  calc (a * a * d) * (a - a * a * d)
      = (a * drazinProj a d) * (a * (1 - drazinProj a d)) := by rw [hnilp, hcore]
    _ = a * (drazinProj a d * a) * (1 - drazinProj a d) := by noncomm_ring
    _ = a * (a * drazinProj a d) * (1 - drazinProj a d) := by rw [← hpc]
    _ = a * a * (drazinProj a d * (1 - drazinProj a d)) := by noncomm_ring
    _ = 0 := by rw [horth, mul_zero]

/-- Right-left orthogonality: `(a - a * a * d) * (a * a * d) = 0`. -/
theorem nilp_mul_core_zero {a d : R} (h2 : d * a * d = d) (h3 : a * d = d * a) :
    (a - a * a * d) * (a * a * d) = 0 := by
  have hp : drazinProj a d * drazinProj a d = drazinProj a d := drazinProj_idem h2
  have hpc : a * drazinProj a d = drazinProj a d * a := drazinProj_comm h3
  have horth : (1 - drazinProj a d) * drazinProj a d = 0 := by
    calc (1 - drazinProj a d) * drazinProj a d
        = drazinProj a d - drazinProj a d * drazinProj a d := by noncomm_ring
      _ = 0 := by rw [hp, sub_self]
  have hcore : a * a * d = drazinProj a d * a := by
    rw [show a * a * d = a * drazinProj a d by unfold drazinProj; rw [mul_assoc], hpc]
  have hnilp : a - a * a * d = a * (1 - drazinProj a d) := by
    unfold drazinProj; noncomm_ring
  calc (a - a * a * d) * (a * a * d)
      = (a * (1 - drazinProj a d)) * (drazinProj a d * a) := by rw [hnilp, hcore]
    _ = a * ((1 - drazinProj a d) * drazinProj a d) * a := by noncomm_ring
    _ = 0 := by rw [horth, mul_zero, zero_mul]

lemma nilp_pow_succ_eq {a d : R} (h2 : d * a * d = d) (h3 : a * d = d * a) :
    ∀ m : ℕ, (a - a * a * d) ^ (m + 1) = a ^ (m + 1) * (1 - drazinProj a d)
  | 0 => by
      simp only [Nat.zero_add, pow_one, drazinProj]
      noncomm_ring
  | m + 1 => by
      have hp : drazinProj a d * drazinProj a d = drazinProj a d := drazinProj_idem h2
      have hpc : a * drazinProj a d = drazinProj a d * a := drazinProj_comm h3
      have hq_idem : (1 - drazinProj a d) * (1 - drazinProj a d) = 1 - drazinProj a d := by
        calc (1 - drazinProj a d) * (1 - drazinProj a d)
            = 1 - drazinProj a d - drazinProj a d + drazinProj a d * drazinProj a d := by
                noncomm_ring
          _ = 1 - drazinProj a d := by rw [hp]; abel
      have hq_comm : (1 - drazinProj a d) * a = a * (1 - drazinProj a d) := by
        calc (1 - drazinProj a d) * a
            = a - drazinProj a d * a := by noncomm_ring
          _ = a - a * drazinProj a d := by rw [← hpc]
          _ = a * (1 - drazinProj a d) := by noncomm_ring
      have hnilp : a - a * a * d = a * (1 - drazinProj a d) := by
        unfold drazinProj; noncomm_ring
      calc (a - a * a * d) ^ (m + 2)
          = (a - a * a * d) ^ (m + 1) * (a - a * a * d) := by rw [pow_succ]
        _ = (a ^ (m + 1) * (1 - drazinProj a d)) * (a * (1 - drazinProj a d)) := by
              rw [nilp_pow_succ_eq h2 h3 m, hnilp]
        _ = a ^ (m + 1) * ((1 - drazinProj a d) * a) * (1 - drazinProj a d) := by noncomm_ring
        _ = a ^ (m + 1) * (a * (1 - drazinProj a d)) * (1 - drazinProj a d) := by rw [hq_comm]
        _ = (a ^ (m + 1) * a) * ((1 - drazinProj a d) * (1 - drazinProj a d)) := by noncomm_ring
        _ = a ^ (m + 2) * (1 - drazinProj a d) := by rw [hq_idem, ← pow_succ]

/-- Index-`k` nilpotency of the nilpotent part: `(a - a * a * d) ^ k = 0` for `0 < k`. -/
theorem nilp_pow_eq_zero {a d : R} {k : ℕ} (hk : 0 < k)
    (h1 : a ^ (k + 1) * d = a ^ k)
    (h2 : d * a * d = d)
    (h3 : a * d = d * a) :
    (a - a * a * d) ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  calc (a - a * a * d) ^ (m + 1)
      = a ^ (m + 1) * (1 - drazinProj a d) := nilp_pow_succ_eq h2 h3 m
    _ = a ^ (m + 1) - a ^ (m + 2) * d := by
          unfold drazinProj
          rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ]
    _ = a ^ (m + 1) - a ^ (m + 1) := by rw [h1]
    _ = 0 := sub_self _

/-- Instantiation: Cline–Campbell–Meyer yields a spectral projector and nilpotent split. -/
theorem clineDrazin_nilp_pow_zero {a m_pinv x y : R} {k : ℕ} (hk : 0 < k)
    (hx : a ^ (k + 1) * x = a ^ k)
    (hy : y * a ^ (k + 1) = a ^ k)
    (hm : a ^ (2 * k + 1) * m_pinv * a ^ (2 * k + 1) = a ^ (2 * k + 1)) :
    (a - a * a * clineDrazin a m_pinv k) ^ k = 0 :=
  nilp_pow_eq_zero hk
    (clineDrazin_eq_pow hx hy hm)
    (clineDrazin_outer hx hy hm)
    (clineDrazin_comm hx hy hm)

end CoreNilpotentSplit

end InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
