/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Incidence, oriented cycles and the triple ratio

For three point-covector pairs the pairing matrix has zero diagonal exactly
when each point is incident to its own hyperplane. Its two length-three
cycle products give the triple ratio of flags. Their sum is a determinant,
while their difference is a trace of an ordered commutator. Independent
row and column rescalings cancel in the ratio.

The formulas use native matrices and outer products. They do not construct
the quotient flag variety or its contact distribution. Nonzero denominators
and the additional genericity condition are stated where required.
-/

namespace InfoGeometry.Geometry.IncidenceTripleRatio

open Matrix
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The oriented cycle through labels zero, one, two. -/
def forward (C : Matrix (Fin 3) (Fin 3) K) : K := C 0 1 * C 1 2 * C 2 0

/-- The same cycle with its direction reversed. -/
def reverse (C : Matrix (Fin 3) (Fin 3) K) : K := C 0 2 * C 2 1 * C 1 0

/-- The flag coordinate where the reverse cycle does not vanish. -/
def ratio (C : Matrix (Fin 3) (Fin 3) K) : K := forward C / reverse C

/-- The diagonal-free determinant retains both orientations with the same sign. -/
theorem det_eq_cycles (C : Matrix (Fin 3) (Fin 3) K) (hC : ∀ i, C i i = 0) :
    C.det = forward C + reverse C := by
  rw [Matrix.det_fin_three]
  simp only [hC, mul_zero, zero_mul, sub_zero, zero_add, sub_self]
  unfold forward reverse
  ring

/-- The additional puncture at minus one is forced by a nonzero pairing determinant. -/
theorem det_eq_ratio (C : Matrix (Fin 3) (Fin 3) K) (hC : ∀ i, C i i = 0)
    (hB : reverse C ≠ 0) : C.det = reverse C * (ratio C + 1) := by
  rw [det_eq_cycles C hC, ratio]
  field_simp [hB]

/-- This records the actual open chart used by a generic flag triple. -/
theorem ratio_avoids_punctures (C : Matrix (Fin 3) (Fin 3) K)
    (hC : ∀ i, C i i = 0) (hF : forward C ≠ 0) (hB : reverse C ≠ 0)
    (hd : C.det ≠ 0) : ratio C ≠ 0 ∧ ratio C ≠ -1 := by
  refine ⟨div_ne_zero hF hB, ?_⟩
  intro h
  apply hd
  rw [det_eq_ratio C hC hB, h, neg_add_cancel, mul_zero]

theorem transpose_cycles (C : Matrix (Fin 3) (Fin 3) K) :
    forward C.transpose = reverse C ∧ reverse C.transpose = forward C := by
  simp only [forward, reverse, transpose_apply]
  constructor <;> ac_rfl

/-- Reversal acts by inversion in the scalar formula. Values at a zero denominator
use totalized field division. The projective coordinate separately retains infinity. -/
theorem ratio_transpose (C : Matrix (Fin 3) (Fin 3) K) :
    ratio C.transpose = (ratio C)⁻¹ := by
  rw [ratio, (transpose_cycles C).1, (transpose_cycles C).2, ratio, inv_div]

/-- Row and column changes multiply both cycles by exactly the same weight. -/
theorem rescale_cycles (C : Matrix (Fin 3) (Fin 3) K) (r c : Fin 3 → K) :
    forward (diagonal r * C * diagonal c) =
      ((∏ i, r i) * (∏ i, c i)) * forward C ∧
    reverse (diagonal r * C * diagonal c) =
      ((∏ i, r i) * (∏ i, c i)) * reverse C := by
  simp only [forward, reverse, diagonal_mul, mul_diagonal, Fin.prod_univ_three]
  constructor <;> ac_rfl

theorem ratio_rescale (C : Matrix (Fin 3) (Fin 3) K) (r c : Fin 3 → K)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ i, c i ≠ 0) :
    ratio (diagonal r * C * diagonal c) = ratio C := by
  have hw : (∏ i, r i) * (∏ i, c i) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hr i))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i))
  rw [ratio, (rescale_cycles C r c).1, (rescale_cycles C r c).2,
    mul_div_mul_left _ _ hw, ratio]

/-- Composable root arrows need not commute before any cycle trace is taken. -/
theorem root_units_do_not_commute :
    (Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) K) * Matrix.single 1 2 1 ≠
      Matrix.single 1 2 1 * Matrix.single 0 1 1 := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 2) h
  simp at he

/-- A closed witness in the same three-dimensional matrix carrier as the cycle data. -/
theorem exists_noncommuting_root_arrows :
    ∃ A B : Matrix (Fin 3) (Fin 3) K, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 2 1, root_units_do_not_commute⟩

section OuterProducts

variable {n : Type*} [Fintype n]

/-- The nilpotence test is exactly point-hyperplane incidence when the
point vector and covector are nonzero. -/
theorem square_zero_iff_incident (v α : n → K) (hv : v ≠ 0) (hα : α ≠ 0) :
    vecMulVec v α * vecMulVec v α = 0 ↔ dotProduct α v = 0 := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_eq_zero]
  simp only [vecMulVec_eq_zero, hv, hα, or_self, or_false]

/-- This formula is valid for arbitrary finite dimension. -/
theorem trace_cycle (u v w α β γ : n → K) :
    (vecMulVec u α * vecMulVec v β * vecMulVec w γ).trace =
      dotProduct α v * dotProduct β w * dotProduct γ u := by
  simp only [vecMulVec_mul_vecMulVec, vecMulVec_smul, Matrix.smul_mul,
    trace_smul, trace_vecMulVec, smul_eq_mul]
  rw [dotProduct_comm u γ]
  ring

/-- Diagonal entries test the incidence of the three flags. -/
def pairingMatrix (v α : Fin 3 → n → K) : Matrix (Fin 3) (Fin 3) K :=
  fun i j => dotProduct (α i) (v j)

/-- The projective changes of point and covector representatives are exactly
independent column and row scalings of their incidence matrix. -/
theorem pairing_rescale (v α : Fin 3 → n → K) (r c : Fin 3 → K) :
    pairingMatrix (fun j => c j • v j) (fun i => r i • α i) =
      diagonal r * pairingMatrix v α * diagonal c := by
  ext i j
  simp only [pairingMatrix, diagonal_mul, mul_diagonal, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

/-- Alternation of the cycle order is a commutator before taking trace. -/
theorem trace_commutator (v α : Fin 3 → n → K) :
    (vecMulVec (v 0) (α 0) *
      (vecMulVec (v 1) (α 1) * vecMulVec (v 2) (α 2) -
        vecMulVec (v 2) (α 2) * vecMulVec (v 1) (α 1))).trace =
      forward (pairingMatrix v α) - reverse (pairingMatrix v α) := by
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_cycle, trace_cycle]
  rfl

/-- The determinant is the sum of the two ordered trace cycles. -/
theorem determinant_and_commutator (v α : Fin 3 → n → K)
    (h : ∀ i, dotProduct (α i) (v i) = 0) :
    (pairingMatrix v α).det =
      (vecMulVec (v 0) (α 0) * vecMulVec (v 1) (α 1) * vecMulVec (v 2) (α 2)).trace +
      (vecMulVec (v 0) (α 0) * vecMulVec (v 2) (α 2) * vecMulVec (v 1) (α 1)).trace := by
  rw [det_eq_cycles _ h, trace_cycle, trace_cycle]
  rfl

/-- The trace obstruction is the numerator of the displacement from one. -/
theorem ratio_sub_one (v α : Fin 3 → n → K) (hB : reverse (pairingMatrix v α) ≠ 0) :
    ratio (pairingMatrix v α) - 1 =
      (vecMulVec (v 0) (α 0) *
        (vecMulVec (v 1) (α 1) * vecMulVec (v 2) (α 2) -
          vecMulVec (v 2) (α 2) * vecMulVec (v 1) (α 1))).trace /
        reverse (pairingMatrix v α) := by
  rw [trace_commutator, ratio, sub_div, div_self hB]

end OuterProducts

end InfoGeometry.Geometry.IncidenceTripleRatio
