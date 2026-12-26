/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Tensor.ThreeWireCutRanks
import InfoGeometry.Arithmetic.ERHArithmeticTensor.EuclideanArithmeticTensorTriangle
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.TriangleExactSixImpossibility

open Matrix
open scoped BigOperators

/-! ## 1. The 3-Cut LP Lower Bound & Uniqueness at Equality -/

/-- The 3-cut LP lower bound on the `(3, 4, 5)` triangle:
`n ≤ x + y`, `n ≤ x + z`, `n ≤ y + z` imply `6n ≤ 4x + 3y + 5z`. -/
theorem triangle_345_lp_lower (n x y z : ℝ)
    (ha : n ≤ x + y) (hb : n ≤ x + z) (hc : n ≤ y + z) :
    6 * n ≤ 4 * x + 3 * y + 5 * z := by
  linarith only [ha, hb, hc]

/-- Equality in the `(3, 4, 5)` 3-cut LP forces every side to carry exactly `n / 2` bits
and every cut inequality to be tight. -/
theorem triangle_345_lp_eq_iff (n x y z : ℝ)
    (ha : n ≤ x + y) (hb : n ≤ x + z) (hc : n ≤ y + z) :
    4 * x + 3 * y + 5 * z = 6 * n ↔ x = n / 2 ∧ y = n / 2 ∧ z = n / 2 := by
  constructor
  · intro heq
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, heq]
  · rintro ⟨rfl, rfl, rfl⟩
    ring

/-! ## 2. Slice Ranks & Invertible-Map Impossibility -/

/-- Corner-`a` slice of the `d`-ary GHZ / common-label tensor at index `i₀`. -/
def ghzSlice (d : ℕ) (i₀ : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => if j = i₀ ∧ k = i₀ then 1 else 0

/-- Every slice of the common-label tensor has rank `1`. -/
theorem ghzSlice_rank {d : ℕ} (i₀ : Fin d) : (ghzSlice d i₀).rank = 1 := by
  let u : Fin d → ℝ := fun j => if j = i₀ then 1 else 0
  have hfac : ghzSlice d i₀ = Matrix.vecMulVec u u := by
    ext j k
    simp [ghzSlice, u, Matrix.vecMulVec_apply]
    by_cases hj : j = i₀ <;> by_cases hk : k = i₀ <;> simp [hj, hk]
  have hle : (ghzSlice d i₀).rank ≤ 1 := by
    rw [hfac]
    let A : Matrix (Fin d) (Fin 1) ℝ := fun j _ => u j
    let B : Matrix (Fin 1) (Fin d) ℝ := fun _ k => u k
    have hmul : Matrix.vecMulVec u u = A * B := by
      ext j k
      rw [Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_one]
    rw [hmul]
    exact (Matrix.rank_mul_le_left A B).trans
      (by simpa using Matrix.rank_le_card_width A)
  have hge : 1 ≤ (ghzSlice d i₀).rank := by
    have hsub := Matrix.rank_submatrix_le (ghzSlice d i₀)
      (fun _ : Fin 1 => i₀) (fun _ : Fin 1 => i₀)
    have hid : (ghzSlice d i₀).submatrix (fun _ : Fin 1 => i₀) (fun _ : Fin 1 => i₀) = 1 := by
      ext i j; simp [ghzSlice, Matrix.submatrix_apply, Matrix.one_apply, Subsingleton.elim i j]
    rw [hid, Matrix.rank_one, Fintype.card_fin] at hsub
    exact hsub
  exact le_antisymm hle hge

/-- Corner-`a` slice of the 3-wire tensor at wire-`ab` value `u₀` and wire-`ac` value `v₀`,
viewed as a matrix between site `b` (`Fin d_ab × Fin d_bc`) and site `c` (`Fin d_ac × Fin d_bc`). -/
def wireSlice (d_ab d_ac d_bc : ℕ) (u₀ : Fin d_ab) (v₀ : Fin d_ac) :
    Matrix (Fin d_ab × Fin d_bc) (Fin d_ac × Fin d_bc) ℝ :=
  fun uw₁ vw₂ => if uw₁.1 = u₀ ∧ vw₂.1 = v₀ ∧ uw₁.2 = vw₂.2 then 1 else 0

/-- Every individual basis slice of the 3-wire tensor has rank `d_bc`. -/
theorem wireSlice_rank (d_ab d_ac d_bc : ℕ) (u₀ : Fin d_ab) (v₀ : Fin d_ac) :
    (wireSlice d_ab d_ac d_bc u₀ v₀).rank = d_bc := by
  have hge : d_bc ≤ (wireSlice d_ab d_ac d_bc u₀ v₀).rank := by
    have hsub := Matrix.rank_submatrix_le (wireSlice d_ab d_ac d_bc u₀ v₀)
      (fun w : Fin d_bc => (u₀, w)) (fun w : Fin d_bc => (v₀, w))
    have hid : (wireSlice d_ab d_ac d_bc u₀ v₀).submatrix
        (fun w : Fin d_bc => (u₀, w)) (fun w : Fin d_bc => (v₀, w)) = 1 := by
      ext w₁ w₂
      simp [wireSlice, Matrix.submatrix_apply, Matrix.one_apply]
    rw [hid, Matrix.rank_one, Fintype.card_fin] at hsub
    exact hsub
  have hle : (wireSlice d_ab d_ac d_bc u₀ v₀).rank ≤ d_bc := by
    let L : Matrix (Fin d_ab × Fin d_bc) (Fin d_bc) ℝ :=
      fun uw w => if uw.1 = u₀ ∧ uw.2 = w then 1 else 0
    let R : Matrix (Fin d_bc) (Fin d_ac × Fin d_bc) ℝ :=
      fun w vw => if vw.1 = v₀ ∧ w = vw.2 then 1 else 0
    have hfac : wireSlice d_ab d_ac d_bc u₀ v₀ = L * R := by
      ext ⟨u, w₁⟩ ⟨v, w₂⟩
      change (if u = u₀ ∧ v = v₀ ∧ w₁ = w₂ then (1 : ℝ) else 0) =
        ∑ w : Fin d_bc, L (u, w₁) w * R w (v, w₂)
      rw [Finset.sum_eq_single w₁]
      · dsimp only [L, R]
        by_cases h1 : u = u₀ <;> by_cases h2 : v = v₀ <;> by_cases h3 : w₁ = w₂ <;>
          simp [h1, h2, h3]
      · intro w _ hne
        dsimp only [L, R]
        simp [Ne.symm hne]
      · intro hw; exact (hw (Finset.mem_univ w₁)).elim
    rw [hfac]
    exact (Matrix.rank_mul_le_right L R).trans
      (by simpa using Matrix.rank_le_card_height R)
  exact le_antisymm hle hge

/-- Every **nonzero linear combination** of corner-`a` slices of the 3-wire tensor still has
rank at least `d_bc` (the `b–c` wire identity block survives any invertible local map at `a`). -/
theorem wireSlice_linearCombo_rank_ge {d_ab d_ac d_bc : ℕ}
    (c : Fin d_ab × Fin d_ac → ℝ) (hc : ∃ p, c p ≠ 0) :
    d_bc ≤ (∑ p : Fin d_ab × Fin d_ac, c p • wireSlice d_ab d_ac d_bc p.1 p.2).rank := by
  obtain ⟨⟨u₀, v₀⟩, hne⟩ := hc
  let M : Matrix (Fin d_ab × Fin d_bc) (Fin d_ac × Fin d_bc) ℝ :=
    ∑ p : Fin d_ab × Fin d_ac, c p • wireSlice d_ab d_ac d_bc p.1 p.2
  have hsub := Matrix.rank_submatrix_le M
    (fun w : Fin d_bc => (u₀, w)) (fun w : Fin d_bc => (v₀, w))
  have hblock : M.submatrix (fun w : Fin d_bc => (u₀, w)) (fun w : Fin d_bc => (v₀, w)) =
      c (u₀, v₀) • (1 : Matrix (Fin d_bc) (Fin d_bc) ℝ) := by
    ext w₁ w₂
    simp only [M, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      wireSlice, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (u₀, v₀)]
    · by_cases hw : w₁ = w₂ <;> simp [hw]
    · intro p _ hp
      have : ¬(u₀ = p.1 ∧ v₀ = p.2 ∧ w₁ = w₂) := fun ⟨h1, h2, _⟩ =>
        hp (Prod.ext h1.symm h2.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hscaled_rank : (c (u₀, v₀) • (1 : Matrix (Fin d_bc) (Fin d_bc) ℝ)).rank = d_bc := by
    have hle := Matrix.rank_le_card_height (c (u₀, v₀) • (1 : Matrix (Fin d_bc) (Fin d_bc) ℝ))
    rw [Fintype.card_fin] at hle
    have hge : d_bc ≤ (c (u₀, v₀) • (1 : Matrix (Fin d_bc) (Fin d_bc) ℝ)).rank := by
      have hm := Matrix.rank_mul_le_right
        ((c (u₀, v₀))⁻¹ • (1 : Matrix (Fin d_bc) (Fin d_bc) ℝ))
        (c (u₀, v₀) • (1 : Matrix (Fin d_bc) (Fin d_bc) ℝ))
      have hid : ((c (u₀, v₀))⁻¹ • (1 : Matrix (Fin d_bc) (Fin d_bc) ℝ)) *
          (c (u₀, v₀) • (1 : Matrix (Fin d_bc) (Fin d_bc) ℝ)) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hne,
          one_smul, Matrix.one_mul]
      rw [hid, Matrix.rank_one, Fintype.card_fin] at hm
      exact hm
    exact le_antisymm hle hge
  rw [hblock, hscaled_rank] at hsub
  exact hsub

/-- Multiplying on the left and right by invertible matrices preserves matrix rank. -/
theorem rank_mul_units_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (U : (Matrix m m ℝ)ˣ) (M : Matrix m n ℝ) (V : (Matrix n n ℝ)ˣ) :
    (U.val * M * V.val).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ V.val).trans (Matrix.rank_mul_le_right U.val M)
  · have hback : U.inv * (U.val * M * V.val) * V.inv = M := by
      calc
        U.inv * (U.val * M * V.val) * V.inv
          = (U.inv * U.val) * M * (V.val * V.inv) := by simp only [Matrix.mul_assoc]
        _ = (1 : Matrix m m ℝ) * M * (1 : Matrix n n ℝ) := by
              rw [show U.inv * U.val = (1 : Matrix m m ℝ) from U.inv_mul,
                show V.val * V.inv = (1 : Matrix n n ℝ) from V.mul_inv]
        _ = M := by rw [Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [← hback]
    exact (Matrix.rank_mul_le_left _ V.inv).trans (Matrix.rank_mul_le_right U.inv _)

/-- **Finite-`n` Impossibility of Exact `6n` on the `(3, 4, 5)` Triangle**:
Whenever the `b–c` wire carries at least `2` levels (`d_bc ≥ 2`, forced by `z = n / 2 > 0`),
no invertible local maps `(U_b, U_c)` can turn any nonzero linear combination of `a`-slices
of the 3-wire tensor into a rank-`1` slice of the common-label tensor. -/
theorem exact_six_n_impossible {d d_ab d_ac d_bc : ℕ}
    (hbc : 2 ≤ d_bc) (i₀ : Fin d)
    (c : Fin d_ab × Fin d_ac → ℝ) (hc : ∃ p, c p ≠ 0)
    (e_b : (Fin d_ab × Fin d_bc) ≃ Fin d)
    (e_c : (Fin d_ac × Fin d_bc) ≃ Fin d)
    (U_b : (Matrix (Fin d) (Fin d) ℝ)ˣ)
    (U_c : (Matrix (Fin d) (Fin d) ℝ)ˣ) :
    U_b.val * (∑ p : Fin d_ab × Fin d_ac, c p • wireSlice d_ab d_ac d_bc p.1 p.2).submatrix
        e_b.symm e_c.symm * U_c.val ≠ ghzSlice d i₀ := by
  intro heq
  have hr := congrArg Matrix.rank heq
  rw [rank_mul_units_eq, Matrix.rank_submatrix, ghzSlice_rank] at hr
  have hge := wireSlice_linearCombo_rank_ge (d_bc := d_bc) c hc
  have hbc' : 2 ≤ d_bc := hbc
  omega

end InfoGeometry.Canonical.TriangleExactSixImpossibility
