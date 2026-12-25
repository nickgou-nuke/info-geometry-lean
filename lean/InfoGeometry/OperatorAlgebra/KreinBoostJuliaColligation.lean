/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Krein Graph Boost to Julia Unitary Colligation via Potapov–Ginzburg

This module formalizes Section 4 of the Scattering–Krein–Modular dossier:

1. **Operator-level Krein boost → Julia unitary colligation**:
   For an arbitrary unital `*`-ring `A` and elements `X, a, d, sL, sR : A` modeling
   `sL = √(1 - X^* X)`, `sR = √(1 - X X^*)`, `a = sL⁻¹`, `d = sR⁻¹`, and the
   intertwinings `sR X = X sL`, `d X = X a` with self-adjoint `a, d, sL, sR`, we prove:
   * `kreinBoost X a d` is two-sided `J`-unitary for `jSymm = diag(1, -1)`;
   * the left block Potapov–Ginzburg transform `blockPG (kreinBoost X a d) sR`
     equals the Julia colligation `![![sL, star X], ![-X, sR]]`;
   * `juliaColligation X sL sR` is two-sided unitary (`Mᴴ * M = 1 = M * Mᴴ`).

2. **Scalar Gudermannian specialization (`A = ℝ`)**:
   Specializing to `X = tanh η`, `sL = sR = sech η`, `a = d = cosh η` reproduces
   the classical Gudermannian rotation matrix `![![sech η, tanh η], ![-tanh η, sech η]]`
   together with its orthogonality and `J`-unitarity.

The operator identities are conditional algebra over a `StarRing`: the displayed
square, inverse, intertwining, and self-adjointness equations are hypotheses.
This file does not construct square roots or prove that a norm-strict contraction
supplies those witnesses. In the PG formula theorem, the stated right-inverse
equation is exactly the denominator law used by the calculation.
-/

namespace InfoGeometry.OperatorAlgebra.KreinBoostJuliaColligation

open Matrix

section OperatorColligation

variable {A : Type*} [Ring A] [StarRing A]

/-- Fundamental symmetry `J = diag(1, -1)` on `2 × 2` blocks over `A`. -/
def jSymm : Matrix (Fin 2) (Fin 2) A := ![![1, 0], ![0, -1]]

/-- Normalized `J`-unitary Krein graph boost `V_X = [[a, X* d], [X a, d]]`. -/
def kreinBoost (X a d : A) : Matrix (Fin 2) (Fin 2) A :=
  ![![a, star X * d], ![X * a, d]]

/-- Julia unitary scattering colligation `[[sL, X*], [-X, sR]]`. -/
def juliaColligation (X sL sR : A) : Matrix (Fin 2) (Fin 2) A :=
  ![![sL, star X], ![-X, sR]]

/-- Left block Potapov–Ginzburg transform using a supplied right inverse `dInv` of `M 1 1`. -/
def blockPG (M : Matrix (Fin 2) (Fin 2) A) (dInv : A) : Matrix (Fin 2) (Fin 2) A :=
  ![![M 0 0 - M 0 1 * dInv * M 1 0, M 0 1 * dInv], ![-(dInv * M 1 0), dInv]]

omit [Ring A] [StarRing A] in
private lemma mat2_eq_iff (M N : Matrix (Fin 2) (Fin 2) A) :
    M = N ↔ M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h00, h01, h10, h11⟩ => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private theorem star_intertwine_ad {X a d : A}
    (ha_star : star a = a) (hd_star : star d = d) (hinter_ad : d * X = X * a) :
    star X * d = a * star X := by
  have h := congrArg star hinter_ad
  simpa [star_mul, hd_star, ha_star] using h

private theorem star_intertwine_s {X sL sR : A}
    (hsL_star : star sL = sL) (hsR_star : star sR = sR) (hinter_s : sR * X = X * sL) :
    star X * sR = sL * star X := by
  have h := congrArg star hinter_s
  simpa [star_mul, hsR_star, hsL_star] using h

private theorem a_sq_sub_a_starX_X_a {X a sL : A}
    (hsL_sq : sL * sL = 1 - star X * X)
    (ha_sL : a * sL = 1) (hsL_a : sL * a = 1) :
    a * a - a * star X * (X * a) = 1 := by
  calc
    a * a - a * star X * (X * a)
        = a * (1 - star X * X) * a := by noncomm_ring
    _ = a * (sL * sL) * a := by rw [hsL_sq]
    _ = (a * sL) * (sL * a) := by noncomm_ring
    _ = 1 * 1 := by rw [ha_sL, hsL_a]
    _ = 1 := mul_one 1

private theorem d_X_starX_d_sub_d_sq {X d sR : A}
    (hsR_sq : sR * sR = 1 - X * star X)
    (hd_sR : d * sR = 1) (hsR_d : sR * d = 1) :
    d * X * (star X * d) - d * d = -1 := by
  calc
    d * X * (star X * d) - d * d
        = -(d * (1 - X * star X) * d) := by noncomm_ring
    _ = -(d * (sR * sR) * d) := by rw [hsR_sq]
    _ = -((d * sR) * (sR * d)) := by noncomm_ring
    _ = -(1 * 1) := by rw [hd_sR, hsR_d]
    _ = -1 := by norm_num

/-- Left `J`-unitarity: `V_Xᴴ * J * V_X = J`. -/
theorem kreinBoost_J_unitary_left {X a d sL sR : A}
    (hsL_sq : sL * sL = 1 - star X * X)
    (hsR_sq : sR * sR = 1 - X * star X)
    (ha_sL : a * sL = 1) (hsL_a : sL * a = 1)
    (hd_sR : d * sR = 1) (hsR_d : sR * d = 1)
    (ha_star : star a = a) (hd_star : star d = d) :
    (kreinBoost X a d)ᴴ * jSymm * kreinBoost X a d = jSymm := by
  have h1 := Matrix.two_mul_expl ((kreinBoost X a d)ᴴ * jSymm) (kreinBoost X a d)
  have h0 := Matrix.two_mul_expl (kreinBoost X a d)ᴴ jSymm
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.1, h0.1, h0.2.1]
    simp only [Matrix.conjTranspose_apply]
    simp [kreinBoost, jSymm]
    rw [ha_star]
    rw [show a * a + -(a * star X * (X * a)) = a * a - a * star X * (X * a) by noncomm_ring]
    exact a_sq_sub_a_starX_X_a hsL_sq ha_sL hsL_a
  · rw [h1.2.1, h0.1, h0.2.1]
    simp only [Matrix.conjTranspose_apply]
    simp [kreinBoost, jSymm]
    rw [ha_star]
    noncomm_ring
  · rw [h1.2.2.1, h0.2.2.1, h0.2.2.2]
    simp only [Matrix.conjTranspose_apply]
    simp [kreinBoost, jSymm]
    rw [hd_star]
    noncomm_ring
  · rw [h1.2.2.2, h0.2.2.1, h0.2.2.2]
    simp only [Matrix.conjTranspose_apply]
    simp [kreinBoost, jSymm]
    rw [hd_star]
    rw [show d * X * (star X * d) + -(d * d) = d * X * (star X * d) - d * d by noncomm_ring]
    exact d_X_starX_d_sub_d_sq hsR_sq hd_sR hsR_d

/-- Right `J`-unitarity: `V_X * J * V_Xᴴ = J`. -/
theorem kreinBoost_J_unitary_right {X a d sL sR : A}
    (hsL_sq : sL * sL = 1 - star X * X)
    (hsR_sq : sR * sR = 1 - X * star X)
    (ha_sL : a * sL = 1) (hsL_a : sL * a = 1)
    (hd_sR : d * sR = 1) (hsR_d : sR * d = 1)
    (hinter_ad : d * X = X * a)
    (ha_star : star a = a) (hd_star : star d = d) :
    kreinBoost X a d * jSymm * (kreinBoost X a d)ᴴ = jSymm := by
  have hstar_ad : star X * d = a * star X := star_intertwine_ad ha_star hd_star hinter_ad
  have h2_ad : d * (d * X) = X * (a * a) := by
    calc
      d * (d * X) = d * (X * a) := by rw [hinter_ad]
      _ = (d * X) * a := by noncomm_ring
      _ = X * (a * a) := by rw [hinter_ad]; noncomm_ring
  have h2_star : a * (a * star X) = star X * (d * d) := by
    calc
      a * (a * star X) = a * (star X * d) := by rw [← hstar_ad]
      _ = (a * star X) * d := by noncomm_ring
      _ = star X * (d * d) := by rw [← hstar_ad]; noncomm_ring
  have h1 := Matrix.two_mul_expl (kreinBoost X a d * jSymm) (kreinBoost X a d)ᴴ
  have h0 := Matrix.two_mul_expl (kreinBoost X a d) jSymm
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.1, h0.1, h0.2.1]
    simp only [Matrix.conjTranspose_apply]
    simp [kreinBoost, jSymm]
    rw [ha_star, hd_star, hstar_ad, hinter_ad]
    rw [show a * a + -(a * star X * (X * a)) = a * a - a * star X * (X * a) by noncomm_ring]
    exact a_sq_sub_a_starX_X_a hsL_sq ha_sL hsL_a
  · rw [h1.2.1, h0.1, h0.2.1]
    simp only [Matrix.conjTranspose_apply]
    simp [kreinBoost, jSymm]
    rw [ha_star, hd_star, h2_star, ← mul_assoc (star X) d d]
    exact add_neg_cancel _
  · rw [h1.2.2.1, h0.2.2.1, h0.2.2.2]
    simp only [Matrix.conjTranspose_apply]
    simp [kreinBoost, jSymm]
    rw [ha_star, hd_star, mul_assoc X a a, ← h2_ad]
    exact add_neg_cancel _
  · rw [h1.2.2.2, h0.2.2.1, h0.2.2.2]
    simp only [Matrix.conjTranspose_apply]
    simp [kreinBoost, jSymm]
    rw [ha_star, hd_star, ← hinter_ad, ← hstar_ad]
    rw [show d * X * (star X * d) + -(d * d) = d * X * (star X * d) - d * d by noncomm_ring]
    exact d_X_starX_d_sub_d_sq hsR_sq hd_sR hsR_d

/-- **Main Bridge Theorem**: `PG(V_X) = [[sL, X*], [-X, sR]]` (Julia unitary colligation). -/
theorem blockPG_kreinBoost_eq_julia {X a d sL sR : A}
    (hsL_sq : sL * sL = 1 - star X * X)
    (hsL_a : sL * a = 1)
    (hd_sR : d * sR = 1)
    (hinter_s : sR * X = X * sL) :
    blockPG (kreinBoost X a d) sR = juliaColligation X sL sR := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockPG, kreinBoost, juliaColligation]
  · calc
      a - star X * d * sR * (X * a)
          = a - star X * (d * sR) * (X * a) := by noncomm_ring
      _ = a - star X * 1 * (X * a) := by rw [hd_sR]
      _ = (1 - star X * X) * a := by noncomm_ring
      _ = sL * sL * a := by rw [hsL_sq]
      _ = sL * (sL * a) := by noncomm_ring
      _ = sL := by rw [hsL_a, mul_one]
  · calc
      star X * d * sR = star X * (d * sR) := by noncomm_ring
      _ = star X * 1 := by rw [hd_sR]
      _ = star X := mul_one _
  · calc
      sR * (X * a) = (sR * X) * a := by noncomm_ring
      _ = (X * sL) * a := by rw [hinter_s]
      _ = X * (sL * a) := by noncomm_ring
      _ = X * 1 := by rw [hsL_a]
      _ = X := mul_one _

/-- Left unitarity of the Julia colligation: `J_collᴴ * J_coll = 1`. -/
theorem juliaColligation_unitary_left {X sL sR : A}
    (hsL_sq : sL * sL = 1 - star X * X)
    (hsR_sq : sR * sR = 1 - X * star X)
    (hinter_s : sR * X = X * sL)
    (hsL_star : star sL = sL) (hsR_star : star sR = sR) :
    (juliaColligation X sL sR)ᴴ * juliaColligation X sL sR = 1 := by
  have hstar_s := star_intertwine_s hsL_star hsR_star hinter_s
  have h := Matrix.two_mul_expl (juliaColligation X sL sR)ᴴ (juliaColligation X sL sR)
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]
    simp only [Matrix.conjTranspose_apply]
    simp [juliaColligation]
    rw [hsL_star, hsL_sq]
    noncomm_ring
  · rw [h.2.1]
    simp only [Matrix.conjTranspose_apply]
    simp [juliaColligation]
    rw [hsL_star, hstar_s]
    exact add_neg_cancel _
  · rw [h.2.2.1]
    simp only [Matrix.conjTranspose_apply]
    simp [juliaColligation]
    rw [hsR_star, hinter_s]
    exact add_neg_cancel _
  · rw [h.2.2.2]
    simp only [Matrix.conjTranspose_apply]
    simp [juliaColligation]
    rw [hsR_star, hsR_sq]
    noncomm_ring

/-- Right unitarity of the Julia colligation: `J_coll * J_collᴴ = 1`. -/
theorem juliaColligation_unitary_right {X sL sR : A}
    (hsL_sq : sL * sL = 1 - star X * X)
    (hsR_sq : sR * sR = 1 - X * star X)
    (hinter_s : sR * X = X * sL)
    (hsL_star : star sL = sL) (hsR_star : star sR = sR) :
    juliaColligation X sL sR * (juliaColligation X sL sR)ᴴ = 1 := by
  have hstar_s := star_intertwine_s hsL_star hsR_star hinter_s
  have h := Matrix.two_mul_expl (juliaColligation X sL sR) (juliaColligation X sL sR)ᴴ
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]
    simp only [Matrix.conjTranspose_apply]
    simp [juliaColligation]
    rw [hsL_star, hsL_sq]
    noncomm_ring
  · rw [h.2.1]
    simp only [Matrix.conjTranspose_apply]
    simp [juliaColligation]
    rw [hsR_star, hstar_s]
    exact neg_add_cancel _
  · rw [h.2.2.1]
    simp only [Matrix.conjTranspose_apply]
    simp [juliaColligation]
    rw [hsL_star, hinter_s]
    exact neg_add_cancel _
  · rw [h.2.2.2]
    simp only [Matrix.conjTranspose_apply]
    simp [juliaColligation]
    rw [hsR_star, hsR_sq]
    noncomm_ring

end OperatorColligation

/-! ### Scalar Gudermannian specialization (`X = tanh η`) -/

section Gudermannian

private theorem sech_sq_eq (η : ℝ) :
    (Real.cosh η)⁻¹ * (Real.cosh η)⁻¹ = 1 - star (Real.tanh η) * Real.tanh η := by
  rw [star_trivial, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  have hsq : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  field_simp [hc]
  linarith

/-- Scalar Gudermannian instance: `PG(V_{tanh η}) = ![![sech η, tanh η], ![-tanh η, sech η]]`. -/
theorem blockPG_gudermannian (η : ℝ) :
    blockPG (kreinBoost (Real.tanh η) (Real.cosh η) (Real.cosh η)) (Real.cosh η)⁻¹ =
      juliaColligation (Real.tanh η) (Real.cosh η)⁻¹ (Real.cosh η)⁻¹ := by
  have hc : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  exact blockPG_kreinBoost_eq_julia (sech_sq_eq η) (inv_mul_cancel₀ hc)
    (mul_inv_cancel₀ hc) (mul_comm _ _)

/-- Orthogonality of the Gudermannian rotation matrix obtained under `PG`. -/
theorem gudermannian_orthogonal (η : ℝ) :
    (juliaColligation (Real.tanh η) (Real.cosh η)⁻¹ (Real.cosh η)⁻¹)ᴴ *
      juliaColligation (Real.tanh η) (Real.cosh η)⁻¹ (Real.cosh η)⁻¹ = 1 :=
  juliaColligation_unitary_left (sech_sq_eq η)
    (by simpa [star_trivial] using sech_sq_eq η) (mul_comm _ _)
    (star_trivial _) (star_trivial _)

/-- Explicit non-commutativity witness on `2 × 2` blocks over any nontrivial ring `A`
(OpenGauss T16). -/
theorem mat2_noncomm_of_ring {A : Type*} [Ring A] [Nontrivial A] :
    ∃ M N : Matrix (Fin 2) (Fin 2) A, M * N ≠ N * M := by
  let M : Matrix (Fin 2) (Fin 2) A := !![(1 : A), 0; 0, 0]
  let N : Matrix (Fin 2) (Fin 2) A := !![(0 : A), 1; 0, 0]
  refine ⟨M, N, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [M, N, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit non-commutativity witness on `2 × 2` blocks (OpenGauss T16):
`jSymm` does not commute with the scattering colligation `juliaColligation 1 0 0`. -/
theorem jSymm_juliaColligation_noncomm :
    ∃ M N : Matrix (Fin 2) (Fin 2) ℝ, M * N ≠ N * M := by
  refine ⟨jSymm, juliaColligation (1 : ℝ) 0 0, fun h => ?_⟩
  have hJ : jSymm = !![(1 : ℝ), 0; 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hU : juliaColligation (1 : ℝ) 0 0 = !![(0 : ℝ), 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [juliaColligation]
  have h01 := congrFun (congrFun h 0) 1
  rw [hJ, hU] at h01
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end Gudermannian

end InfoGeometry.OperatorAlgebra.KreinBoostJuliaColligation
