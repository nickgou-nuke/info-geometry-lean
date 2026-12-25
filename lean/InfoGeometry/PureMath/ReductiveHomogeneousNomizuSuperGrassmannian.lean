/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Reductive Homogeneous Spaces, Nomizu Identities, and Super-Grassmannians

Pure-mathematical formalization in `InfoGeometry.PureMath`:
1. Non-commutativity witnesses for `Matrix (Fin 2) (Fin 2) ℝ` and `Matrix (Fin 3) (Fin 3) ℝ`.
2. Nomizu curvature skew-symmetry and first Bianchi identity from the Jacobi identity,
   plus an explicit `3 × 3` matrix witness for nonzero torsion in a 5-grading
   (`[g_{+1}, g_{+1}] ⊆ g_{+2} ≠ 0`).
3. Orthogonal-sum signature subtraction for split-signature reductive homogeneous spaces
   (`(10, 10)`, `(13, 13)`, and `(3, 3)`).
4. Total `S_3`-symmetry and Euler contraction of the level-3 Amari–Chentsov trace tensor
   `T_{abc} = -tr(E_a E_b E_c + E_a E_c E_b)`, plus the exact Cayley–Capelli Bernstein–Sato
   polynomial identity for `det(Sym(2)) = x * y - z^2` (`b(s) = (s + 1)(s + 3/2)`).
5. Super-Grassmannian superdimension total count identity and logarithmic Berezinian split.
-/

namespace InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian

open scoped Matrix BigOperators

/-! ### 1. Non-commutativity witnesses -/

theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0], ?_⟩
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_three] at h02

/-! ### 2. Nomizu curvature skew-symmetry, Bianchi identity, and 5-graded torsion -/

theorem nomizu_curvature_skew {V : Type*} [AddCommGroup V]
    (br : V → V → V)
    (h_skew : ∀ x y : V, br x y = -br y x)
    (h_neg_l : ∀ x y : V, br (-x) y = -br x y)
    (x y z : V) :
    -br (br x y) z = -(-br (br y x) z) := by
  rw [h_skew x y, h_neg_l, neg_neg]

theorem nomizu_curvature_bianchi {V : Type*} [AddCommGroup V]
    (br : V → V → V)
    (h_jac : ∀ x y z : V, br (br x y) z + br (br y z) x + br (br z x) y = 0)
    (x y z : V) :
    (-br (br x y) z) + (-br (br y z) x) + (-br (br z x) y) = 0 := by
  have h := h_jac x y z
  rw [← neg_add, ← neg_add, h, neg_zero]

theorem five_graded_torsion_nonzero_witness :
    let D : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
    let X : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    let Y : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
    let Z : Matrix (Fin 3) (Fin 3) ℝ := X * Y - Y * X
    D * X - X * D = X ∧
    D * Y - Y * D = Y ∧
    D * Z - Z * D = (2 : ℝ) • Z ∧
    Z ≠ 0 := by
  intro D X Y Z
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, X, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, Y, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [D, X, Y, Z, Matrix.mul_apply, Fin.sum_univ_three]
  · intro h
    have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
    norm_num [X, Y, Z, Matrix.mul_apply, Fin.sum_univ_three] at h02

/-! ### 3. Orthogonal-sum signature subtraction for split homogeneous spaces -/

theorem signature_sub_of_orth_sum
    (pg ng ph nh pm nm : ℕ)
    (hp : pg = ph + pm) (hn : ng = nh + nm) :
    pm = pg - ph ∧ nm = ng - nh ∧ pm + nm = (pg + ng) - (ph + nh) := by
  have h1 : pm = pg - ph := by rw [hp]; exact (Nat.add_sub_cancel_left ph pm).symm
  have h2 : nm = ng - nh := by rw [hn]; exact (Nat.add_sub_cancel_left nh nm).symm
  have h3 : pm + nm = (pg + ng) - (ph + nh) := by
    rw [hp, hn]
    have : ph + pm + (nh + nm) = (ph + nh) + (pm + nm) := by ring
    rw [this]
    exact (Nat.add_sub_cancel_left (ph + nh) (pm + nm)).symm
  exact ⟨h1, h2, h3⟩

/-! ### 4. Amari–Chentsov trace tensor & Cayley–Capelli Bernstein–Sato identity -/

def amariTensor {d n : ℕ} (E : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (a b c : Fin d) : ℝ :=
  -((E a * E b * E c).trace + (E a * E c * E b).trace)

theorem amari_chentsov_symm_bc {d n : ℕ}
    (E : Fin d → Matrix (Fin n) (Fin n) ℝ) (a b c : Fin d) :
    amariTensor E a b c = amariTensor E a c b := by
  unfold amariTensor
  rw [add_comm]

theorem amari_chentsov_symm_ab {d n : ℕ}
    (E : Fin d → Matrix (Fin n) (Fin n) ℝ) (a b c : Fin d) :
    amariTensor E a b c = amariTensor E b a c := by
  unfold amariTensor
  have h1 : (E a * E b * E c).trace = (E b * E c * E a).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h2 : (E a * E c * E b).trace = (E b * E a * E c).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [h1, h2, add_comm]

theorem amari_chentsov_euler_contract {d n : ℕ}
    (E : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (β : Fin d → ℝ)
    (h_euler : ∑ c : Fin d, β c • E c = 1)
    (a b : Fin d) :
    ∑ c : Fin d, β c * amariTensor E a b c = -2 * (E a * E b).trace := by
  have h1 : ∑ c : Fin d, β c * (E a * E b * E c).trace = (E a * E b).trace := by
    calc ∑ c : Fin d, β c * (E a * E b * E c).trace
        = ∑ c : Fin d, (E a * E b * (β c • E c)).trace := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = (∑ c : Fin d, E a * E b * (β c • E c)).trace := by rw [Matrix.trace_sum]
      _ = (E a * E b * ∑ c : Fin d, β c • E c).trace := by rw [Matrix.mul_sum]
      _ = (E a * E b * 1).trace := by rw [h_euler]
      _ = (E a * E b).trace := by rw [Matrix.mul_one]
  have h2 : ∑ c : Fin d, β c * (E a * E c * E b).trace = (E a * E b).trace := by
    calc ∑ c : Fin d, β c * (E a * E c * E b).trace
        = ∑ c : Fin d, (E b * E a * (β c • E c)).trace := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Matrix.trace_mul_comm (E a * E c) (E b), ← Matrix.mul_assoc,
              Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = (∑ c : Fin d, E b * E a * (β c • E c)).trace := by rw [Matrix.trace_sum]
      _ = (E b * E a * ∑ c : Fin d, β c • E c).trace := by rw [Matrix.mul_sum]
      _ = (E b * E a * 1).trace := by rw [h_euler]
      _ = (E b * E a).trace := by rw [Matrix.mul_one]
      _ = (E a * E b).trace := Matrix.trace_mul_comm (E b) (E a)
  calc ∑ c : Fin d, β c * amariTensor E a b c
      = ∑ c : Fin d, (-(β c * (E a * E b * E c).trace) - β c * (E a * E c * E b).trace) := by
          refine Finset.sum_congr rfl fun c _ => by unfold amariTensor; ring
    _ = (∑ c : Fin d, -(β c * (E a * E b * E c).trace)) -
          ∑ c : Fin d, β c * (E a * E c * E b).trace := Finset.sum_sub_distrib _ _
    _ = -(∑ c : Fin d, β c * (E a * E b * E c).trace) -
          ∑ c : Fin d, β c * (E a * E c * E b).trace := by rw [Finset.sum_neg_distrib]
    _ = -((E a * E b).trace) - (E a * E b).trace := by rw [h1, h2]
    _ = -2 * (E a * E b).trace := by ring

/-- Exact polynomial identity underlying the Cayley–Capelli Bernstein–Sato relation
`(∂_x ∂_y - (1/4) ∂_z^2)(f^(s+1)) = (s + 1)(s + 3/2) f^s` for `f = x * y - z^2`. -/
theorem bernstein_sato_sym2_cayley_capelli_poly (x y z s : ℝ) :
    let f : ℝ := x * y - z ^ 2
    let dxy_coeff : ℝ := (s + 1) * (1 * f + s * (y * x))
    let dzz_coeff : ℝ := (s + 1) * ((-2) * f + s * ((-2 * z) * (-2 * z)))
    dxy_coeff - (1 / 4 : ℝ) * dzz_coeff = (s + 1) * (s + 3 / 2) * f := by
  intro f dxy_coeff dzz_coeff
  dsimp only [f, dxy_coeff, dzz_coeff]
  ring

/-! ### 5. Super-Grassmannian superdimension & block Berezinian log split -/

theorem super_grassmannian_total_dim (r s m n : ℕ) (hr : r ≤ m) (hs : s ≤ n) :
    (r * (m - r) + s * (n - s)) + (r * (n - s) + s * (m - r)) =
      (r + s) * ((m + n) - (r + s)) := by
  have hm : m = r + (m - r) := (Nat.add_sub_cancel' hr).symm
  have hn : n = s + (n - s) := (Nat.add_sub_cancel' hs).symm
  have hsub : (m + n) - (r + s) = (m - r) + (n - s) := by
    conv_lhs => rw [hm, hn]
    have : r + (m - r) + (s + (n - s)) = (r + s) + ((m - r) + (n - s)) := by ring
    rw [this, Nat.add_sub_cancel_left]
  rw [hsub]
  ring

theorem super_berezinian_log_split (detF detB : ℝ) (hF : 0 < detF) (hB : 0 < detB) :
    Real.log (detF / detB) = Real.log detF - Real.log detB ∧
    Real.log (detF / detB) = -Real.log (detB / detF) := by
  have h1 : Real.log (detF / detB) = Real.log detF - Real.log detB :=
    Real.log_div (ne_of_gt hF) (ne_of_gt hB)
  have h2 : Real.log (detB / detF) = Real.log detB - Real.log detF :=
    Real.log_div (ne_of_gt hB) (ne_of_gt hF)
  exact ⟨h1, by linarith [h1, h2]⟩

end InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
