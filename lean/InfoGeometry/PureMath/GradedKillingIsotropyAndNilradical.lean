/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Graded Killing Orthogonality and Nilradical Isotropy

Formalizes the universal $\operatorname{ad}_D$-invariance mechanism for any
$\mathbb{Z}$-graded Lie algebra:
1. If $K$ is $\operatorname{ad}_D$-invariant ($K(\operatorname{ad}_D x, y) + K(x, \operatorname{ad}_D y) = 0$)
   and $\operatorname{ad}_D x = i \cdot x$, $\operatorname{ad}_D y = j \cdot y$, then
   $(i + j) \cdot K(x, y) = 0$, hence $K(x, y) = 0$ whenever $i + j \neq 0$.
2. Consequently, every positive-grade nilradical $\mathfrak{n}_+ = \bigoplus_{k > 0} \mathfrak{g}_k$
   (and negative-grade $\mathfrak{n}_-$) is strictly Killing-isotropic, and
   non-degeneracy survives exclusively across opposite grades $\mathfrak{g}_{-k} \leftrightarrow \mathfrak{g}_{+k}$.
3. Concrete $2 \times 2$ $\mathfrak{sl}(2, \mathbb{R})$ realization (`hGrad`, `ePlus`, `eMinus`)
   showing `K(ePlus, ePlus) = 0`, `K(eMinus, eMinus) = 0`, and `K(eMinus, ePlus) = 4 ≠ 0`.
-/

namespace InfoGeometry.PureMath.GradedKillingIsotropyAndNilradical

section AbstractGradedKilling

variable {R L : Type*} [CommRing R] [IsDomain R] [AddCommGroup L] [Module R L]

/-- **Graded Killing Orthogonality**:
    If `K` is `adD`-invariant (`K (adD x) y + K x (adD y) = 0`) and `x, y` have
    integer grades `i, j` under `adD`, then `i + j ≠ 0` forces `K x y = 0`. -/
theorem graded_killing_orthogonality
    (adD : L →ₗ[R] L) (K : L →ₗ[R] L →ₗ[R] R)
    (hK_inv : ∀ x y : L, K (adD x) y + K x (adD y) = 0)
    (x y : L) (i j : ℤ)
    (hx : adD x = (i : R) • x) (hy : adD y = (j : R) • y)
    (hij : ((i + j : ℤ) : R) ≠ 0) :
    K x y = 0 := by
  have h0 := hK_inv x y
  rw [hx, hy, map_smul, LinearMap.smul_apply, map_smul,
    smul_eq_mul, smul_eq_mul, ← add_mul, ← Int.cast_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left hij

/-- **Positive-Grade Nilradical Isotropy**:
    Every positive-grade nilradical `⊕_{k > 0} g_k` is strictly Killing-isotropic. -/
theorem positive_nilradical_killing_isotropic [CharZero R]
    (adD : L →ₗ[R] L) (K : L →ₗ[R] L →ₗ[R] R)
    (hK_inv : ∀ x y : L, K (adD x) y + K x (adD y) = 0)
    (x y : L) (i j : ℤ) (hi : 0 < i) (hj : 0 < j)
    (hx : adD x = (i : R) • x) (hy : adD y = (j : R) • y) :
    K x y = 0 := by
  refine graded_killing_orthogonality adD K hK_inv x y i j hx hy ?_
  exact Int.cast_ne_zero.mpr (ne_of_gt (add_pos hi hj))

/-- **Negative-Grade Nilradical Isotropy**:
    Every negative-grade nilradical `⊕_{k < 0} g_k` is strictly Killing-isotropic. -/
theorem negative_nilradical_killing_isotropic [CharZero R]
    (adD : L →ₗ[R] L) (K : L →ₗ[R] L →ₗ[R] R)
    (hK_inv : ∀ x y : L, K (adD x) y + K x (adD y) = 0)
    (x y : L) (i j : ℤ) (hi : i < 0) (hj : j < 0)
    (hx : adD x = (i : R) • x) (hy : adD y = (j : R) • y) :
    K x y = 0 := by
  refine graded_killing_orthogonality adD K hK_inv x y i j hx hy ?_
  exact Int.cast_ne_zero.mpr (ne_of_lt (add_neg hi hj))

end AbstractGradedKilling

section ConcreteSL2Realization

abbrev M2R := Matrix (Fin 2) (Fin 2) ℝ

def hGrad : M2R := !![1, 0; 0, -1]
def ePlus : M2R := !![0, 1; 0, 0]
def eMinus : M2R := !![0, 0; 1, 0]

def sl2Bracket (X Y : M2R) : M2R := X * Y - Y * X

/-- Killing form on `sl(2, ℝ)`: `K(X, Y) = 4 * Tr(X * Y)`. -/
def sl2Killing (X Y : M2R) : ℝ := 4 * Matrix.trace (X * Y)

theorem sl2_noncomm_witness : ePlus * eMinus ≠ eMinus * ePlus := by
  intro h
  have h00 := congrArg (fun M : M2R => M 0 0) h
  norm_num [ePlus, eMinus, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem sl2_bracket_h_ePlus : sl2Bracket hGrad ePlus = (2 : ℝ) • ePlus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Bracket, hGrad, ePlus, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem sl2_bracket_h_eMinus : sl2Bracket hGrad eMinus = (-2 : ℝ) • eMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Bracket, hGrad, eMinus, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem sl2_killing_nilradical_zero :
    sl2Killing ePlus ePlus = 0 ∧ sl2Killing eMinus eMinus = 0 := by
  constructor <;>
    simp [sl2Killing, ePlus, eMinus, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2_killing_opposite_grades_nonzero :
    sl2Killing eMinus ePlus = 4 ∧ sl2Killing eMinus ePlus ≠ 0 := by
  have hval : sl2Killing eMinus ePlus = 4 := by
    simp [sl2Killing, eMinus, ePlus, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hval, by rw [hval]; norm_num⟩

end ConcreteSL2Realization

#print axioms graded_killing_orthogonality
#print axioms positive_nilradical_killing_isotropic
#print axioms negative_nilradical_killing_isotropic
#print axioms sl2_bracket_h_ePlus
#print axioms sl2_bracket_h_eMinus
#print axioms sl2_killing_nilradical_zero
#print axioms sl2_killing_opposite_grades_nonzero

end InfoGeometry.PureMath.GradedKillingIsotropyAndNilradical
