/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic
import InfoGeometry.Topology.SmoothUnknottingObstruction
set_option autoImplicit false

/-!
# The figure-eight character variety: trace coordinates

Source: the manuscript *A smoothly knotted two-sphere with infinite cyclic knot
group* (OpenAI, local LaTeX copy `K-characters.tex`, subsection "The
figure-eight factors").  The manuscript writes the figure-eight group as

`⟨B, D | B W = W D⟩`,  `W = D⁻¹ B D B⁻¹`,

and, for determinant-one matrices with `b = tr B = tr D` and `p = tr(BD)`,
records the Cayley--Hamilton identities

`B W - W D = f(b,p) (B - D)`,  `f(b,p) = p² - p - 1 + (2 - p) b²`,

`W = (b² - p) BD - b (B + D) + (p² - p b² + 2 b² - 1) I`.

This module formalizes those identities over an arbitrary commutative ring, and
derives the trace relation

`(p - 2) (p + 1 - b²) = -1`

on the nonabelian component (`B ≠ D`) of the representation variety.  It then
instantiates the result over a polynomial ring `K[X]` and feeds it into
`InfoGeometry.Topology.SmoothUnknottingObstruction.figureEight_rigidity`,
which concludes that both trace coordinates are constant.

## Formalized content

* `sq_eq_trace_smul_sub_det`: Cayley--Hamilton for `2 × 2` matrices.
* `det_add_eq`, `anticommutator_eq`: determinant and anticommutator identities.
* `inv_eq_trace_smul_one_sub`: `B⁻¹ = b • 1 - B` when `det B = 1`, `tr B = b`.
* `BDB_eq`, `DBD_eq`, `DBDB_eq`: reductions of the length-three and
  length-four words.
* `W_eq`: the manuscript's explicit expression for `W`.
* `B_mul_W_eq`, `W_mul_D_eq`, `commutator_eq`: the commutator identity
  `B W - W D = f(b,p) (B - D)`.
* `figureEight_root_iff`: `f(b,p) = 0` is equivalent to the factored relation
  `(p - 2) (p + 1 - b²) = -1`.
* `figureEight_abelian_iff`: `B = D` is equivalent to `B` and `D` commuting, so
  `B ≠ D` is the nonabelian case.
* `figureEight_trace_relation`: the trace relation on the nonabelian component.
* `figureEight_polynomial_rigidity`: the polynomial-family corollary.

## Not formalized

The group presentation itself, the construction of the representation `ρ` over
`ℂ(u)`, the irreducibility and uniqueness-up-to-diagonal-conjugation statements,
and the geometric/topological input of the manuscript are not encoded.  The
matrix hypotheses below are the algebraic shadow of that construction.  No
`sorry`, custom axiom, or `native_decide` is used.
-/

namespace InfoGeometry.Topology.FigureEightCharacterVariety

open Matrix Polynomial

/-! ## 1. Matrix identities -/

section MatrixAlgebra

variable {R : Type*} [CommRing R]

/-- Cayley--Hamilton for a `2 × 2` matrix:
`M² = tr(M) • M - det(M) • 1`. -/
theorem sq_eq_trace_smul_sub_det (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [pow_two, Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two,
      Fin.sum_univ_two]
    ring

/-- Determinant of a sum of two `2 × 2` matrices:
`det(A + B) = det A + det B + tr(A) tr(B) - tr(AB)`. -/
theorem det_add_eq (A B : Matrix (Fin 2) (Fin 2) R) :
    (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Anticommutator identity for two determinant-one matrices with equal trace
`b` and `tr(BD) = p`:
`BD + DB = b (B + D) - (b² - p) 1`. -/
theorem anticommutator_eq (B D : Matrix (Fin 2) (Fin 2) R) (b p : R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p) :
    B * D + D * B = b • (B + D) - (b ^ 2 - p) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hB2 : B ^ 2 = b • B - 1 := by
    rw [sq_eq_trace_smul_sub_det, hBdet, hBtr]
    simp
  have hD2 : D ^ 2 = b • D - 1 := by
    rw [sq_eq_trace_smul_sub_det, hDdet, hDtr]
    simp
  have hdiff_trace : (B - D).trace = 0 := by
    rw [Matrix.trace_sub, hBtr, hDtr, sub_self]
  have hdiff2 : (B - D) ^ 2 = (-(B - D).det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [sq_eq_trace_smul_sub_det, hdiff_trace]
    simp
  have hdet_diff : (B - D).det = p + 2 - b ^ 2 := by
    have h := det_add_eq B (-D)
    rw [sub_eq_add_neg, h]
    simp [hBdet, hDdet, hBtr, hDtr, hBDtr, Matrix.det_neg]
    ring
  have hexp : (B - D) ^ 2 = B ^ 2 - B * D - D * B + D ^ 2 := by
    noncomm_ring
  have hdiff_expanded : (B - D) ^ 2 =
      b • (B + D) - (2 : R) • (1 : Matrix (Fin 2) (Fin 2) R) - (B * D + D * B) := by
    rw [hexp, hB2, hD2]
    module
  have hmain : b • (B + D) - (2 : R) • (1 : Matrix (Fin 2) (Fin 2) R) - (B * D + D * B) =
      (b ^ 2 - p - 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [← hdiff_expanded, hdiff2, hdet_diff]
    congr 1
    abel
  have hA : b • (B + D) - (2 : R) • (1 : Matrix (Fin 2) (Fin 2) R) =
      (b ^ 2 - p - 2) • (1 : Matrix (Fin 2) (Fin 2) R) + (B * D + D * B) :=
    sub_eq_iff_eq_add.mp hmain
  have hS : B * D + D * B =
      (b • (B + D) - (2 : R) • (1 : Matrix (Fin 2) (Fin 2) R)) -
        (b ^ 2 - p - 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [hA]
    abel
  rw [hS]
  module

/-- If `det B = 1` and `tr B = b`, then `B⁻¹ = b • 1 - B`. -/
theorem inv_eq_trace_smul_one_sub (B : Matrix (Fin 2) (Fin 2) R) (b : R)
    (hdet : B.det = 1) (htr : B.trace = b) :
    B⁻¹ = b • (1 : Matrix (Fin 2) (Fin 2) R) - B := by
  apply Matrix.inv_eq_right_inv
  have hB2 : B ^ 2 = b • B - 1 := by
    rw [sq_eq_trace_smul_sub_det, hdet, htr]
    simp
  calc B * (b • (1 : Matrix (Fin 2) (Fin 2) R) - B) = b • B - B ^ 2 := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_two]
    _ = 1 := by
        rw [hB2]
        abel

/-- The word `B D B` in terms of the trace coordinates:
`B D B = p B + D - b 1`. -/
theorem BDB_eq (B D : Matrix (Fin 2) (Fin 2) R) (b p : R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p) :
    B * D * B = p • B + D - b • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hBDsum : B * D + D * B =
      b • (B + D) - (b ^ 2 - p) • (1 : Matrix (Fin 2) (Fin 2) R) :=
    anticommutator_eq B D b p hBdet hDdet hBtr hDtr hBDtr
  have hB2 : B ^ 2 = b • B - 1 := by
    rw [sq_eq_trace_smul_sub_det, hBdet, hBtr]
    simp
  have hDB : D * B =
      (b • (B + D) - (b ^ 2 - p) • (1 : Matrix (Fin 2) (Fin 2) R)) - B * D := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hBDsum
  calc B * D * B = B * (D * B) := by rw [Matrix.mul_assoc]
    _ = B * ((b • (B + D) - (b ^ 2 - p) • (1 : Matrix (Fin 2) (Fin 2) R)) - B * D) := by
          rw [hDB]
    _ = b • (B * (B + D)) - (b ^ 2 - p) • B - B * (B * D) := by
          rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.mul_one]
    _ = b • (B ^ 2 + B * D) - (b ^ 2 - p) • B - (B ^ 2) * D := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc B B D, ← pow_two]
    _ = p • B + D - b • (1 : Matrix (Fin 2) (Fin 2) R) := by
          rw [hB2, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
          module

/-- The word `D B D` in terms of the trace coordinates:
`D B D = p D + B - b 1`. -/
theorem DBD_eq (B D : Matrix (Fin 2) (Fin 2) R) (b p : R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p) :
    D * B * D = p • D + B - b • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hBDsum : B * D + D * B =
      b • (B + D) - (b ^ 2 - p) • (1 : Matrix (Fin 2) (Fin 2) R) :=
    anticommutator_eq B D b p hBdet hDdet hBtr hDtr hBDtr
  have hD2 : D ^ 2 = b • D - 1 := by
    rw [sq_eq_trace_smul_sub_det, hDdet, hDtr]
    simp
  have hBD : B * D =
      (b • (B + D) - (b ^ 2 - p) • (1 : Matrix (Fin 2) (Fin 2) R)) - D * B := by
    rw [eq_sub_iff_add_eq]
    exact hBDsum
  calc D * B * D = D * (B * D) := by rw [Matrix.mul_assoc]
    _ = D * ((b • (B + D) - (b ^ 2 - p) • (1 : Matrix (Fin 2) (Fin 2) R)) - D * B) := by
          rw [hBD]
    _ = b • (D * (B + D)) - (b ^ 2 - p) • D - D * (D * B) := by
          rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.mul_one]
    _ = b • (D * B + D ^ 2) - (b ^ 2 - p) • D - (D ^ 2) * B := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc D D B, ← pow_two]
    _ = p • D + B - b • (1 : Matrix (Fin 2) (Fin 2) R) := by
          rw [hD2, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
          module

/-- The word `D B D B`: `D B D B = p (D B) - 1`. -/
theorem DBDB_eq (B D : Matrix (Fin 2) (Fin 2) R) (b p : R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p) :
    D * B * D * B = p • (D * B) - 1 := by
  have hD2 : D ^ 2 = b • D - 1 := by
    rw [sq_eq_trace_smul_sub_det, hDdet, hDtr]
    simp
  calc D * B * D * B = D * (B * D * B) := by noncomm_ring
    _ = D * (p • B + D - b • (1 : Matrix (Fin 2) (Fin 2) R)) := by
          rw [BDB_eq B D b p hBdet hDdet hBtr hDtr hBDtr]
    _ = p • (D * B) + D ^ 2 - b • D := by
          rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.mul_one, ← pow_two]
    _ = p • (D * B) - 1 := by
          rw [hD2]
          module

/-- The manuscript's explicit expression for `W = D⁻¹ B D B⁻¹`:
`W = (b² - p) BD - b (B + D) + (p² - p b² + 2 b² - 1) 1`. -/
theorem W_eq (B D : Matrix (Fin 2) (Fin 2) R) (b p : R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p) :
    D⁻¹ * B * D * B⁻¹ =
      (b ^ 2 - p) • (B * D) - b • (B + D) +
        (p ^ 2 - p * b ^ 2 + 2 * b ^ 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hBinv : B⁻¹ = b • (1 : Matrix (Fin 2) (Fin 2) R) - B :=
    inv_eq_trace_smul_one_sub B b hBdet hBtr
  have hDinv : D⁻¹ = b • (1 : Matrix (Fin 2) (Fin 2) R) - D :=
    inv_eq_trace_smul_one_sub D b hDdet hDtr
  have hBDsum : B * D + D * B =
      b • (B + D) - (b ^ 2 - p) • (1 : Matrix (Fin 2) (Fin 2) R) :=
    anticommutator_eq B D b p hBdet hDdet hBtr hDtr hBDtr
  have hDB : D * B =
      (b • (B + D) - (b ^ 2 - p) • (1 : Matrix (Fin 2) (Fin 2) R)) - B * D := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hBDsum
  rw [hBinv, hDinv]
  calc (b • (1 : Matrix (Fin 2) (Fin 2) R) - D) * B * D *
        (b • (1 : Matrix (Fin 2) (Fin 2) R) - B)
      = b ^ 2 • (B * D) - b • (B * D * B) - b • (D * B * D) + D * B * D * B := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul]
          module
    _ = b ^ 2 • (B * D) - b • (p • B + D - b • (1 : Matrix (Fin 2) (Fin 2) R)) -
          b • (p • D + B - b • (1 : Matrix (Fin 2) (Fin 2) R)) +
          (p • (D * B) - 1) := by
          rw [DBDB_eq B D b p hBdet hDdet hBtr hDtr hBDtr,
            BDB_eq B D b p hBdet hDdet hBtr hDtr hBDtr,
            DBD_eq B D b p hBdet hDdet hBtr hDtr hBDtr]
    _ = (b ^ 2 - p) • (B * D) - b • (B + D) +
          (p ^ 2 - p * b ^ 2 + 2 * b ^ 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) R) := by
          rw [hDB]
          module

/-- Left multiplication of `W` by `B`, in trace coordinates. -/
theorem B_mul_W_eq (B D : Matrix (Fin 2) (Fin 2) R) (b p : R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p) :
    B * (D⁻¹ * B * D * B⁻¹) =
      (b * (b ^ 2 - p) - b) • (B * D) +
        ((p ^ 2 - p * b ^ 2 + 2 * b ^ 2 - 1) - b ^ 2) • B -
        (b ^ 2 - p) • D + b • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hW := W_eq B D b p hBdet hDdet hBtr hDtr hBDtr
  have hB2 : B ^ 2 = b • B - 1 := by
    rw [sq_eq_trace_smul_sub_det, hBdet, hBtr]
    simp
  rw [hW]
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one]
  rw [Matrix.mul_add, ← Matrix.mul_assoc B B D, ← pow_two]
  rw [hB2]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  module

/-- Right multiplication of `W` by `D`, in trace coordinates. -/
theorem W_mul_D_eq (B D : Matrix (Fin 2) (Fin 2) R) (b p : R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p) :
    (D⁻¹ * B * D * B⁻¹) * D =
      (b * (b ^ 2 - p) - b) • (B * D) -
        (b ^ 2 - p) • B +
        ((p ^ 2 - p * b ^ 2 + 2 * b ^ 2 - 1) - b ^ 2) • D +
        b • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hW := W_eq B D b p hBdet hDdet hBtr hDtr hBDtr
  have hD2 : D ^ 2 = b • D - 1 := by
    rw [sq_eq_trace_smul_sub_det, hDdet, hDtr]
    simp
  rw [hW]
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.one_mul]
  rw [Matrix.mul_assoc B D D, Matrix.add_mul, ← pow_two]
  rw [hD2]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  module

/-- The manuscript's commutator identity
`B W - W D = f(b,p) (B - D)`, where
`f(b,p) = p² - p - 1 + (2 - p) b²`. -/
theorem commutator_eq (B D : Matrix (Fin 2) (Fin 2) R) (b p : R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p) :
    B * (D⁻¹ * B * D * B⁻¹) - (D⁻¹ * B * D * B⁻¹) * D =
      (p ^ 2 - p - 1 + (2 - p) * b ^ 2) • (B - D) := by
  rw [B_mul_W_eq B D b p hBdet hDdet hBtr hDtr hBDtr,
    W_mul_D_eq B D b p hBdet hDdet hBtr hDtr hBDtr]
  module

end MatrixAlgebra

/-! ## 2. The trace relation -/

section TraceRelation

variable {R : Type*} [CommRing R]

/-- The quadratic `f(b,p) = p² - p - 1 + (2 - p) b²` vanishes exactly when the
factored relation `(p - 2) (p + 1 - b²) = -1` holds. -/
theorem figureEight_root_iff (b p : R) :
    p ^ 2 - p - 1 + (2 - p) * b ^ 2 = 0 ↔ (p - 2) * (p + 1 - b ^ 2) = -1 := by
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- In the figure-eight presentation, the two meridian images commute exactly
when they coincide.  Thus `B ≠ D` is precisely the nonabelian case of
`figureEight_trace_relation`. -/
theorem figureEight_abelian_iff (B D : Matrix (Fin 2) (Fin 2) R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hcomm : B * (D⁻¹ * B * D * B⁻¹) = (D⁻¹ * B * D * B⁻¹) * D) :
    B = D ↔ B * D = D * B := by
  have hBunit : IsUnit B.det := by rw [hBdet]; exact isUnit_one
  have hDunit : IsUnit D.det := by rw [hDdet]; exact isUnit_one
  constructor
  · intro h
    rw [h]
  · intro hcommute
    have hW : D⁻¹ * B * D * B⁻¹ = 1 := by
      calc D⁻¹ * B * D * B⁻¹ = D⁻¹ * (B * D) * B⁻¹ := by noncomm_ring
        _ = D⁻¹ * (D * B) * B⁻¹ := by rw [hcommute]
        _ = (D⁻¹ * D) * (B * B⁻¹) := by noncomm_ring
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul D hDunit, Matrix.mul_nonsing_inv B hBunit, one_mul]
    rw [hW, Matrix.mul_one, Matrix.one_mul] at hcomm
    exact hcomm

variable [IsDomain R]

/-- The figure-eight trace relation on the nonabelian component: if
`B W = W D` with `W = D⁻¹ B D B⁻¹`, `B ≠ D`, and the trace coordinates are
`b = tr B = tr D`, `p = tr(BD)`, then `(p - 2) (p + 1 - b²) = -1`.
By `figureEight_abelian_iff`, the hypothesis `B ≠ D` is exactly the
nonabelian case. -/
theorem figureEight_trace_relation (B D : Matrix (Fin 2) (Fin 2) R) (b p : R)
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p)
    (hne : B ≠ D)
    (hcomm : B * (D⁻¹ * B * D * B⁻¹) = (D⁻¹ * B * D * B⁻¹) * D) :
    (p - 2) * (p + 1 - b ^ 2) = -1 := by
  have hf : p ^ 2 - p - 1 + (2 - p) * b ^ 2 = 0 := by
    have h := commutator_eq B D b p hBdet hDdet hBtr hDtr hBDtr
    rw [hcomm, sub_self] at h
    rcases smul_eq_zero.mp h.symm with hf | hsub
    · exact hf
    · exact absurd (sub_eq_zero.mp hsub) hne
  exact (figureEight_root_iff b p).mp hf

end TraceRelation

/-! ## 3. Polynomial rigidity -/

section PolynomialRigidity

variable {K : Type*} [Field K]

/-- Polynomial rigidity read directly off the figure-eight representation: if a
polynomial family of determinant-one matrices satisfies the figure-eight
commutation relation and is nonconstant at the matrix level (`B ≠ D`), then both
trace coordinates are constant.  This is the conclusion of
`figureEight_rigidity`, now derived from the matrix hypotheses rather than
assumed. -/
theorem figureEight_polynomial_rigidity (B D : Matrix (Fin 2) (Fin 2) K[X]) (b p : K[X])
    (hBdet : B.det = 1) (hDdet : D.det = 1)
    (hBtr : B.trace = b) (hDtr : D.trace = b) (hBDtr : (B * D).trace = p)
    (hne : B ≠ D)
    (hcomm : B * (D⁻¹ * B * D * B⁻¹) = (D⁻¹ * B * D * B⁻¹) * D) :
    p.natDegree = 0 ∧ b.natDegree = 0 := by
  have hrel := figureEight_trace_relation B D b p hBdet hDdet hBtr hDtr hBDtr hne hcomm
  have h2 : (2 : K[X]) = C (2 : K) := (map_ofNat C 2).symm
  have h1 : (1 : K[X]) = C (1 : K) := (map_one C).symm
  rw [h2, h1] at hrel
  exact InfoGeometry.Topology.SmoothUnknottingObstruction.figureEight_rigidity
    (by simpa using hrel)

end PolynomialRigidity

theorem mat2_noncomm_witness {R : Type*} [Ring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem mat2_poly_noncomm_witness {K : Type*} [Field K] :
    ∃ A B : Matrix (Fin 2) (Fin 2) K[X], A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K[X] => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end InfoGeometry.Topology.FigureEightCharacterVariety
