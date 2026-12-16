/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Odds-to-Modular Bridge, Jordan Pairs, Corner TROs, and Density-Factor Qualification

Formalizes Priority Adapters 4, 5, 6 and the `ComplexMatrixTomitaCommutantDuality`
source qualification of the Barbilian–Peirce literature programme:
1. **Odds-to-modular bridge** on an associative `ℝ`-algebra `A` with idempotent
   `P * P = P` (`Q = 1 - P`) and `r > 0`: `D r := r • P + Q`, certified inverse
   `D (r⁻¹)`, scalar-normalization invariance `(c • D r) * X * (c⁻¹ • D (r⁻¹)) = D r * X * D (r⁻¹)`,
   corner scaling, hyperbolic action
   `D r * X * D (r⁻¹) = cosh (log r) • X + sinh (log r) • (P * X - X * P)`
   on odd tangents `X = P * X * Q + Q * X * P`, and rapidity doubling
   `D (exp (2 * ρ)) = exp ρ • (exp ρ • P + exp (-ρ) • Q)`.
2. **Rectangular Jordan pairs** on the Peirce corners `(P A Q, Q A P)`:
   `[[x, y], z] = x * y * z + z * y * x` for `x, z ∈ P A Q` and `y ∈ Q A P`,
   and closure in `P A Q`.
3. **Corner TROs and fullness obstruction**: `p * x * (1 - p) = x` is closed under
   the triple product `x * star y * z`, and in `ℝ × ℝ` with `p = (1, 0)`,
   `p * A * (1 - p) = 0` while both diagonal corners `p * A * p` and
   `(1 - p) * A * (1 - p)` are nonzero.
4. **`PositiveComplexDensityFactor` qualification witness**: `r = !![1, 0; 0, -1]`
   satisfies `rᵀ = r` and `r * r = 1`, yet `r * E₀₁ * r = -E₀₁`.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.PeirceModularJordanTRO

section PeirceOddsModular

variable {A : Type*} [Ring A] [Algebra ℝ A]

private lemma qq_idem {R : Type*} [Ring R] (P : R) (hP : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hP, sub_self, sub_zero]

/-- Two-sheet positive odds operator `D_r = r • P + (1 - P)`. -/
def oddsOp (P : A) (r : ℝ) : A :=
  r • P + (1 - P)

theorem oddsOp_mul_inv (P : A) (hP : P * P = P) {r : ℝ} (hr : r ≠ 0) :
    oddsOp P r * oddsOp P r⁻¹ = 1 := by
  dsimp only [oddsOp]
  rw [add_mul, mul_add, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := qq_idem P hP
  rw [hP, hPQ, hQP, hQQ, mul_inv_cancel₀ hr, one_smul, smul_zero, smul_zero,
    add_zero, zero_add, add_sub_cancel]

theorem oddsOp_conj_scale_invariant (P : A) (r c : ℝ) (hc : c ≠ 0) (X : A) :
    (c • oddsOp P r) * X * (c⁻¹ • oddsOp P r⁻¹) = oddsOp P r * X * oddsOp P r⁻¹ := by
  rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

theorem oddsOp_conj_PQ (P : A) (hP : P * P = P) {r : ℝ} (X : A) :
    oddsOp P r * (P * X * (1 - P)) * oddsOp P r⁻¹ = r • (P * X * (1 - P)) := by
  dsimp only [oddsOp]
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := qq_idem P hP
  calc
    (r • P + (1 - P)) * (P * X * (1 - P)) * (r⁻¹ • P + (1 - P))
        = (r • ((P * P) * X * (1 - P)) + ((1 - P) * P) * X * (1 - P)) *
            (r⁻¹ • P + (1 - P)) := by
              rw [add_mul, Algebra.smul_mul_assoc]
              simp only [mul_assoc]
    _ = r • (P * X * (1 - P)) * (r⁻¹ • P + (1 - P)) := by
          rw [hP, hQP, zero_mul, zero_mul, add_zero]
    _ = r • (r⁻¹ • (P * X * ((1 - P) * P)) + P * X * ((1 - P) * (1 - P))) := by
          rw [Algebra.smul_mul_assoc, mul_add, Algebra.mul_smul_comm]
          simp only [mul_assoc]
    _ = r • (P * X * (1 - P)) := by
          rw [hQP, mul_zero, smul_zero, zero_add, hQQ]

theorem oddsOp_conj_QP (P : A) (hP : P * P = P) {r : ℝ} (X : A) :
    oddsOp P r * ((1 - P) * X * P) * oddsOp P r⁻¹ = r⁻¹ • ((1 - P) * X * P) := by
  dsimp only [oddsOp]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := qq_idem P hP
  calc
    (r • P + (1 - P)) * ((1 - P) * X * P) * (r⁻¹ • P + (1 - P))
        = (r • ((P * (1 - P)) * X * P) + ((1 - P) * (1 - P)) * X * P) *
            (r⁻¹ • P + (1 - P)) := by
              rw [add_mul, Algebra.smul_mul_assoc]
              simp only [mul_assoc]
    _ = ((1 - P) * X * P) * (r⁻¹ • P + (1 - P)) := by
          rw [hPQ, zero_mul, zero_mul, smul_zero, zero_add, hQQ]
    _ = r⁻¹ • ((1 - P) * X * (P * P)) + (1 - P) * X * (P * (1 - P)) := by
          rw [mul_add, Algebra.mul_smul_comm]
          simp only [mul_assoc]
    _ = r⁻¹ • ((1 - P) * X * P) := by
          rw [hP, hPQ, mul_zero, add_zero]

/-- On odd Peirce tangent elements `X = P * X * (1 - P) + (1 - P) * X * P`,
conjugation by `D_r` agrees with `cosh (log r) • X + sinh (log r) • [P, X]`. -/
theorem oddsOp_conj_odd_tangent (P : A) (hP : P * P = P) {r : ℝ} (hr : 0 < r)
    (X : A) (hodd : X = P * X * (1 - P) + (1 - P) * X * P) :
    oddsOp P r * X * oddsOp P r⁻¹ =
      Real.cosh (Real.log r) • X + Real.sinh (Real.log r) • (P * X - X * P) := by
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  set Xp := P * X * (1 - P)
  set Xm := (1 - P) * X * P
  have hK : P * X - X * P = Xp - Xm := by
    conv_lhs => rw [hodd]
    have hp1 : P * Xp = Xp := by
      dsimp only [Xp]; simp only [← mul_assoc, hP]
    have hp2 : P * Xm = 0 := by
      dsimp only [Xm]; simp only [← mul_assoc, hPQ, zero_mul]
    have hq1 : Xp * P = 0 := by
      dsimp only [Xp]; simp only [mul_assoc, hQP, mul_zero]
    have hq2 : Xm * P = Xm := by
      dsimp only [Xm]; simp only [mul_assoc, hP]
    rw [mul_add, add_mul, hp1, hp2, hq1, hq2]
    abel
  have hconj : oddsOp P r * X * oddsOp P r⁻¹ = r • Xp + r⁻¹ • Xm := by
    conv_lhs => rw [hodd]
    rw [mul_add, add_mul, oddsOp_conj_PQ P hP X, oddsOp_conj_QP P hP X]
  have hcosh : Real.cosh (Real.log r) = (r + r⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hr]
  have hsinh : Real.sinh (Real.log r) = (r - r⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hr]
  rw [hconj, hK, hcosh, hsinh]
  conv_rhs => rw [hodd]
  rw [smul_add, smul_sub]
  have hp_coef : ((r + r⁻¹) / 2) • Xp + ((r - r⁻¹) / 2) • Xp = r • Xp := by
    rw [← add_smul, show (r + r⁻¹) / 2 + (r - r⁻¹) / 2 = r by ring]
  have hm_coef : ((r + r⁻¹) / 2) • Xm - ((r - r⁻¹) / 2) • Xm = r⁻¹ • Xm := by
    rw [← sub_smul, show (r + r⁻¹) / 2 - (r - r⁻¹) / 2 = r⁻¹ by ring]
  calc
    r • Xp + r⁻¹ • Xm
        = (((r + r⁻¹) / 2) • Xp + ((r - r⁻¹) / 2) • Xp) +
            (((r + r⁻¹) / 2) • Xm - ((r - r⁻¹) / 2) • Xm) := by rw [hp_coef, hm_coef]
    _ = (((r + r⁻¹) / 2) • Xp + ((r + r⁻¹) / 2) • Xm) +
          (((r - r⁻¹) / 2) • Xp - ((r - r⁻¹) / 2) • Xm) := by abel

/-- Rapidity doubling identity: `D_{exp(2ρ)} = exp ρ • (exp ρ • P + exp (-ρ) • (1 - P))`. -/
theorem oddsOp_rapidity_doubling (P : A) (ρ : ℝ) :
    oddsOp P (Real.exp (2 * ρ)) =
      Real.exp ρ • (Real.exp ρ • P + Real.exp (-ρ) • (1 - P)) := by
  dsimp only [oddsOp]
  rw [smul_add, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add,
    show ρ + ρ = 2 * ρ by ring, add_neg_cancel, Real.exp_zero, one_smul]

end PeirceOddsModular

section JordanPair

variable {A : Type*} [Ring A]

/-- Rectangular Jordan triple product `[[x, y], z]` in an associative ring `A`:
for `x, z ∈ P A Q` and `y ∈ Q A P`, the commutator bracket recovers `x * y * z + z * y * x`. -/
theorem jordanPair_commutator_identity (P : A) (hP : P * P = P)
    (x y z : A)
    (hx : P * x * (1 - P) = x)
    (_hy : (1 - P) * y * P = y)
    (hz : P * z * (1 - P) = z) :
    (x * y - y * x) * z - z * (x * y - y * x) = x * y * z + z * y * x := by
  have hQP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hPQ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hxz : x * z = 0 := by
    calc
      x * z = (P * x * (1 - P)) * (P * z * (1 - P)) := by rw [hx, hz]
      _ = P * x * ((1 - P) * P) * z * (1 - P) := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]
  have hzx : z * x = 0 := by
    calc
      z * x = (P * z * (1 - P)) * (P * x * (1 - P)) := by rw [hx, hz]
      _ = P * z * ((1 - P) * P) * x * (1 - P) := by simp only [mul_assoc]
      _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]
  calc
    (x * y - y * x) * z - z * (x * y - y * x)
        = x * y * z - y * (x * z) - (z * x) * y + z * y * x := by
            rw [sub_mul, mul_sub]
            simp only [mul_assoc]
            abel
    _ = x * y * z + z * y * x := by
          rw [hxz, hzx, mul_zero, zero_mul, sub_zero, sub_zero]

/-- Closure of the Peirce corner `P A (1 - P)` under the ternary Jordan-pair product. -/
theorem jordanPair_corner_closed (P : A) (hP : P * P = P) (x y z : A)
    (hx : P * x * (1 - P) = x) (hz : P * z * (1 - P) = z) :
    P * (x * y * z + z * y * x) * (1 - P) = x * y * z + z * y * x := by
  have hQQ : (1 - P) * (1 - P) = 1 - P := qq_idem P hP
  have hPx : P * x = x := by
    calc
      P * x = P * (P * x * (1 - P)) := by rw [hx]
      _ = (P * P) * x * (1 - P) := by simp only [mul_assoc]
      _ = x := by rw [hP, hx]
  have hPz : P * z = z := by
    calc
      P * z = P * (P * z * (1 - P)) := by rw [hz]
      _ = (P * P) * z * (1 - P) := by simp only [mul_assoc]
      _ = z := by rw [hP, hz]
  have hxQ : x * (1 - P) = x := by
    calc
      x * (1 - P) = (P * x * (1 - P)) * (1 - P) := by rw [hx]
      _ = P * x * ((1 - P) * (1 - P)) := by simp only [mul_assoc]
      _ = x := by rw [hQQ, hx]
  have hzQ : z * (1 - P) = z := by
    calc
      z * (1 - P) = (P * z * (1 - P)) * (1 - P) := by rw [hz]
      _ = P * z * ((1 - P) * (1 - P)) := by simp only [mul_assoc]
      _ = z := by rw [hQQ, hz]
  calc
    P * (x * y * z + z * y * x) * (1 - P)
        = (P * x) * y * (z * (1 - P)) + (P * z) * y * (x * (1 - P)) := by
            rw [mul_add, add_mul]
            simp only [mul_assoc]
    _ = x * y * z + z * y * x := by rw [hPx, hPz, hxQ, hzQ]

end JordanPair

section CornerTROAndFullness

/-- Any Peirce corner `X = p * C * (1 - p)` in a `*`-ring `C` is a ternary ring of
operators (TRO), closed under `(x, y, z) ↦ x * star y * z`. -/
theorem tro_corner_closed {C : Type*} [Ring C] [StarRing C] (p : C) (hp : p * p = p)
    (x y z : C) (hx : p * x * (1 - p) = x) (hz : p * z * (1 - p) = z) :
    p * (x * star y * z) * (1 - p) = x * star y * z := by
  have hQQ : (1 - p) * (1 - p) = 1 - p := qq_idem p hp
  have hpx : p * x = x := by
    calc
      p * x = p * (p * x * (1 - p)) := by rw [hx]
      _ = (p * p) * x * (1 - p) := by simp only [mul_assoc]
      _ = x := by rw [hp, hx]
  have hzQ : z * (1 - p) = z := by
    calc
      z * (1 - p) = (p * z * (1 - p)) * (1 - p) := by rw [hz]
      _ = p * z * ((1 - p) * (1 - p)) := by simp only [mul_assoc]
      _ = z := by rw [hQQ, hz]
  calc
    p * (x * star y * z) * (1 - p)
        = (p * x) * star y * (z * (1 - p)) := by simp only [mul_assoc]
    _ = x * star y * z := by rw [hpx, hzQ]

/-- Non-fullness witness from a central projection `p = (1, 0)` in `ℝ × ℝ`:
both diagonal corners `p * (1, 1) * p ≠ 0` and `(1 - p) * (1, 1) * (1 - p) ≠ 0`,
yet every off-diagonal element `p * c * (1 - p)` vanishes identically. -/
theorem central_projection_nonfull_witness :
    let p : ℝ × ℝ := (1, 0)
    p * p = p ∧
      p * (1 : ℝ × ℝ) * p ≠ 0 ∧
      (1 - p) * (1 : ℝ × ℝ) * (1 - p) ≠ 0 ∧
      ∀ c : ℝ × ℝ, p * c * (1 - p) = 0 := by
  refine ⟨by ext <;> norm_num, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg Prod.fst h
    norm_num at h0
  · intro h
    have h1 := congrArg Prod.snd h
    norm_num at h1
  · intro c
    ext <;> norm_num

end CornerTROAndFullness

section PositiveDensityQualification

open Matrix

/-- Symmetry-without-positivity counterexample qualifying `PositiveComplexDensityFactor`:
`r = !![1, 0; 0, -1]` is symmetric (`rᵀ = r`) and involutive (`r * r = 1`, hence invertible),
yet conjugation by `r` negates the upper-corner matrix unit `E₀₁` (eigenvalue `-1 < 0`). -/
def signFlipMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

def upperCornerUnit : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

theorem signFlipMatrix_symm : signFlipMatrixᵀ = signFlipMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signFlipMatrix]

theorem signFlipMatrix_sq : signFlipMatrix * signFlipMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signFlipMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem signFlipMatrix_conj_upperCorner_neg :
    signFlipMatrix * upperCornerUnit * signFlipMatrix = -upperCornerUnit := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signFlipMatrix, upperCornerUnit, Matrix.mul_apply, Fin.sum_univ_two]

end PositiveDensityQualification

end InfoGeometry.OperatorAlgebra.PeirceModularJordanTRO
