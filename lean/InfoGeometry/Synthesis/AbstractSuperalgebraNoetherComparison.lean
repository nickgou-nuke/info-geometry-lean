/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.SuperGrassmannian.GradedBracketComparison
import InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair
import Mathlib.Tactic.FinCases

/-!
# Finite 5-Graded Matrix Comparison and Trace-Dual Charges

This owner proves a specific comparison, not a classification of all
five-graded algebras in the repository:

* For the `3×3` Kantor–Tanaka matrices and one explicit `4×4` tripotent frame,
  the map extending matrices by zero to the `0,1,3` corner is injective,
  multiplicative, trace-preserving, and transports the displayed generators
  and parity-controlled bracket.
* For any tripotent frame, its Peirce components have even/odd signs under the
  induced parity conjugation. This is a statement about those defined Peirce
  components; it does not identify every unrelated five-grading with them.
* On a finite matrix carrier, `X ↦ Tr(ρ X)` is a linear functional, and the
  trace pairing intertwines the matrix commutator and its infinitesimal dual
  action. The corresponding weighted trace functional is also defined for an
  arbitrary fixed grading operator.

These results do not construct a group action, identify every listed algebra
with this matrix corner, or establish a physical Noether theorem for a nuclear
model. The trace identities are algebraic statements with their carriers and
hypotheses given below.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.AbstractSuperalgebraNoetherComparison

open Matrix
open InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian

section GenericTripotentParity

variable {A : Type*} [Ring A]

namespace TripotentFrameParity

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

/-- The parity involution induced by a tripotent frame's Peirce decomposition. -/
def gamma (F : TripotentFrame A) : A := F.Pp - F.P0 + F.Pm

theorem gamma_sq (F : TripotentFrame A) : gamma F * gamma F = 1 := by
  unfold gamma
  unfold InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.P0
  noncomm_ring [F.hpp, F.hmm, F.hpm, F.hmp]

theorem gamma_mul_Pp (F : TripotentFrame A) : gamma F * F.Pp = F.Pp := by
  unfold gamma
  noncomm_ring [F.hpp, F.hmp, F.P0_Pp]

theorem Pp_mul_gamma (F : TripotentFrame A) : F.Pp * gamma F = F.Pp := by
  unfold gamma
  noncomm_ring [F.hpp, F.hpm, F.Pp_P0]

theorem gamma_mul_P0 (F : TripotentFrame A) : gamma F * F.P0 = -F.P0 := by
  unfold gamma
  noncomm_ring [F.Pp_P0, F.P0_idem, F.Pm_P0]

theorem P0_mul_gamma (F : TripotentFrame A) : F.P0 * gamma F = -F.P0 := by
  unfold gamma
  noncomm_ring [F.P0_Pp, F.P0_idem, F.P0_Pm]

theorem gamma_mul_Pm (F : TripotentFrame A) : gamma F * F.Pm = F.Pm := by
  unfold gamma
  noncomm_ring [F.hmm, F.hpm, F.P0_Pm]

theorem Pm_mul_gamma (F : TripotentFrame A) : F.Pm * gamma F = F.Pm := by
  unfold gamma
  noncomm_ring [F.hmm, F.hmp, F.Pm_P0]

theorem conjugates_gradeP2 (F : TripotentFrame A) (X : A) :
    gamma F * F.gradeP2 X * gamma F = F.gradeP2 X := by
  unfold InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeP2
  calc gamma F * (F.Pp * X * F.Pm) * gamma F
      = (gamma F * F.Pp) * X * (F.Pm * gamma F) := by noncomm_ring
    _ = F.Pp * X * F.Pm := by rw [gamma_mul_Pp, Pm_mul_gamma]

theorem neg_conjugates_gradeP1 (F : TripotentFrame A) (X : A) :
    gamma F * F.gradeP1 X * gamma F = -F.gradeP1 X := by
  unfold InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeP1
  calc gamma F * (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * gamma F
      = (gamma F * F.Pp) * X * (F.P0 * gamma F) +
        (gamma F * F.P0) * X * (F.Pm * gamma F) := by noncomm_ring
    _ = F.Pp * X * (-F.P0) + (-F.P0) * X * F.Pm := by
          rw [gamma_mul_Pp, P0_mul_gamma, gamma_mul_P0, Pm_mul_gamma]
    _ = -(F.Pp * X * F.P0 + F.P0 * X * F.Pm) := by noncomm_ring

theorem conjugates_grade0 (F : TripotentFrame A) (X : A) :
    gamma F * F.grade0 X * gamma F = F.grade0 X := by
  unfold InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.grade0
  calc gamma F * (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm) * gamma F
      = (gamma F * F.Pp) * X * (F.Pp * gamma F) +
        (gamma F * F.P0) * X * (F.P0 * gamma F) +
        (gamma F * F.Pm) * X * (F.Pm * gamma F) := by noncomm_ring
    _ = F.Pp * X * F.Pp + (-F.P0) * X * (-F.P0) + F.Pm * X * F.Pm := by
          rw [gamma_mul_Pp, Pp_mul_gamma, gamma_mul_P0, P0_mul_gamma,
            gamma_mul_Pm, Pm_mul_gamma]
    _ = F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm := by noncomm_ring

theorem neg_conjugates_gradeM1 (F : TripotentFrame A) (X : A) :
    gamma F * F.gradeM1 X * gamma F = -F.gradeM1 X := by
  unfold InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeM1
  calc gamma F * (F.P0 * X * F.Pp + F.Pm * X * F.P0) * gamma F
      = (gamma F * F.P0) * X * (F.Pp * gamma F) +
        (gamma F * F.Pm) * X * (F.P0 * gamma F) := by noncomm_ring
    _ = (-F.P0) * X * F.Pp + F.Pm * X * (-F.P0) := by
          rw [gamma_mul_P0, Pp_mul_gamma, gamma_mul_Pm, P0_mul_gamma]
    _ = -(F.P0 * X * F.Pp + F.Pm * X * F.P0) := by noncomm_ring

theorem conjugates_gradeM2 (F : TripotentFrame A) (X : A) :
    gamma F * F.gradeM2 X * gamma F = F.gradeM2 X := by
  unfold InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeM2
  calc gamma F * (F.Pm * X * F.Pp) * gamma F
      = (gamma F * F.Pm) * X * (F.Pp * gamma F) := by noncomm_ring
    _ = F.Pm * X * F.Pp := by rw [gamma_mul_Pm, Pp_mul_gamma]

end TripotentFrameParity

end GenericTripotentParity

section FiveGradedAbstractComparison

variable {R : Type*} [CommRing R]

/-- Cartan generator `diag(1, 0, -1)` on the `3×3` Kantor–Tanaka carrier. -/
def cartanKT : Matrix (Fin 3) (Fin 3) R :=
  fun i j => if i = j then (if i = 0 then 1 else if i = 2 then -1 else 0) else 0

/-- Chiral parity involution `diag(1, -1, 1)` on the `3×3` Kantor–Tanaka carrier. -/
def parityKT : Matrix (Fin 3) (Fin 3) R :=
  fun i j => if i = j then (if i = 1 then -1 else 1) else 0

/-- Odd generator `Q₁ = E₀₁` on the `4×4` `(1|2|1)` Tripotent5 / Super-Poincaré carrier. -/
def q1T5 : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Odd conjugate generator `Q̄₁ = E₁₃` on the `4×4` `(1|2|1)` carrier. -/
def qb1T5 : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Grade `+2` generator `P₀ = E₀₃` on the `4×4` `(1|2|1)` carrier. -/
def p0T5 : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 1;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Cartan generator `diag(1, 0, 0, -1)` on the `4×4` `(1|2|1)` carrier. -/
def cartanT5 : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, -1]

/-- Chiral parity involution `diag(1, -1, -1, 1)` on the `4×4` `(1|2|1)` carrier. -/
def parityT5 : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, 1]

/-- The image of the negative root generator `F_gen = E₂₀` in the explicit
`4×4` carrier.  This is the grade `-2` matrix unit `E₃₀`. -/
def ospFImageT5 : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     1, 0, 0, 0]

/-- The image of the positive OSp supercharge `Q₊` is the sum of the two
displayed odd arrows in the `4×4` frame. -/
def ospQplusImageT5 : Matrix (Fin 4) (Fin 4) R := q1T5 + qb1T5

/-- The image of the negative OSp supercharge `Q₋ = E₁₀ - E₂₁` in the explicit
`4×4` carrier. -/
def ospQminusImageT5 : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, -1, 0, 0]

/-- **Kantor–Tanaka `3×3` Graded Relations:**
Odd-odd anticommutator, nilpotency, Cartan weights, and chiral parity involution. -/
theorem kantorTanaka_5graded_relations :
    (E 0 1 : Matrix (Fin 3) (Fin 3) R) * E 1 2 + E 1 2 * E 0 1 = E 0 2 ∧
    (E 0 1 : Matrix (Fin 3) (Fin 3) R) * E 0 1 = 0 ∧
    (E 1 2 : Matrix (Fin 3) (Fin 3) R) * E 1 2 = 0 ∧
    cartanKT * E 0 1 - E 0 1 * cartanKT = (E 0 1 : Matrix (Fin 3) (Fin 3) R) ∧
    cartanKT * E 1 2 - E 1 2 * cartanKT = (E 1 2 : Matrix (Fin 3) (Fin 3) R) ∧
    cartanKT * E 0 2 - E 0 2 * cartanKT = (2 : R) • (E 0 2 : Matrix (Fin 3) (Fin 3) R) ∧
    (parityKT : Matrix (Fin 3) (Fin 3) R) * parityKT = 1 ∧
    parityKT * E 0 1 * parityKT = -(E 0 1 : Matrix (Fin 3) (Fin 3) R) ∧
    parityKT * E 1 2 * parityKT = -(E 1 2 : Matrix (Fin 3) (Fin 3) R) ∧
    parityKT * E 0 2 * parityKT = (E 0 2 : Matrix (Fin 3) (Fin 3) R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, cartanKT, parityKT, Matrix.mul_apply, Fin.sum_univ_three, one_add_one_eq_two]

theorem tripotent5_noncommute [Nontrivial R] :
    (q1T5 : Matrix (Fin 4) (Fin 4) R) * qb1T5 ≠ qb1T5 * q1T5 := by
  intro h
  have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M 0 3) h
  simp [q1T5, qb1T5, Matrix.mul_apply, Fin.sum_univ_four] at h03

/-- **Tripotent5 / Super-Poincaré `4×4` Graded Relations:**
Identical odd-odd anticommutator, nilpotency, Cartan weights, and chiral parity involution. -/
theorem tripotent5_5graded_relations :
    (q1T5 : Matrix (Fin 4) (Fin 4) R) * qb1T5 + qb1T5 * q1T5 = p0T5 ∧
    (q1T5 : Matrix (Fin 4) (Fin 4) R) * q1T5 = 0 ∧
    (qb1T5 : Matrix (Fin 4) (Fin 4) R) * qb1T5 = 0 ∧
    cartanT5 * q1T5 - q1T5 * cartanT5 = (q1T5 : Matrix (Fin 4) (Fin 4) R) ∧
    cartanT5 * qb1T5 - qb1T5 * cartanT5 = (qb1T5 : Matrix (Fin 4) (Fin 4) R) ∧
    cartanT5 * p0T5 - p0T5 * cartanT5 = (2 : R) • (p0T5 : Matrix (Fin 4) (Fin 4) R) ∧
    (parityT5 : Matrix (Fin 4) (Fin 4) R) * parityT5 = 1 ∧
    parityT5 * q1T5 * parityT5 = -(q1T5 : Matrix (Fin 4) (Fin 4) R) ∧
    parityT5 * qb1T5 * parityT5 = -(qb1T5 : Matrix (Fin 4) (Fin 4) R) ∧
    parityT5 * p0T5 * parityT5 = (p0T5 : Matrix (Fin 4) (Fin 4) R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [q1T5, qb1T5, p0T5, cartanT5, parityT5,
          Matrix.mul_apply, Fin.sum_univ_four, one_add_one_eq_two]

/-- The two endpoint projections for the explicit `(1|2|1)` carrier. -/
def pPlusT5 : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

def pMinusT5 : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 1]

def pZeroT5 : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 0]

/-- The explicit four-dimensional carrier as an instance of the repository's
generic tripotent-frame owner. -/
def tripotentFrameT5 :
    InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame
      (Matrix (Fin 4) (Fin 4) R) where
  Pp := pPlusT5
  Pm := pMinusT5
  hpp := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPlusT5, Matrix.mul_apply, Fin.sum_univ_four]
  hmm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pMinusT5, Matrix.mul_apply, Fin.sum_univ_four]
  hpm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPlusT5, pMinusT5, Matrix.mul_apply, Fin.sum_univ_four]
  hmp := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPlusT5, pMinusT5, Matrix.mul_apply, Fin.sum_univ_four]

theorem tripotentFrameT5_P0_eq :
    (tripotentFrameT5 (R := R)).P0 = pZeroT5 (R := R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tripotentFrameT5,
      InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.P0,
      pPlusT5, pMinusT5, pZeroT5]

theorem tripotentFrameT5_J_eq :
    (tripotentFrameT5 (R := R)).J = cartanT5 (R := R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tripotentFrameT5,
      InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.J,
      pPlusT5, pMinusT5, cartanT5]

/-- The chiral parity matrix is the endpoint sum minus the middle projector. -/
theorem tripotentFrameT5_parity_eq :
    (tripotentFrameT5 (R := R)).Pp - (tripotentFrameT5 (R := R)).P0 +
      (tripotentFrameT5 (R := R)).Pm = parityT5 (R := R) := by
  rw [tripotentFrameT5_P0_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tripotentFrameT5, pPlusT5, pMinusT5, pZeroT5, parityT5]

/-- The displayed supercharges and translation have the expected positive
Peirce grades for the generic tripotent-frame structure. -/
theorem tripotentFrameT5_positive_grades :
    (tripotentFrameT5 (R := R)).gradeP1 (q1T5 (R := R)) = q1T5 (R := R) ∧
    (tripotentFrameT5 (R := R)).gradeP1 (qb1T5 (R := R)) = qb1T5 (R := R) ∧
    (tripotentFrameT5 (R := R)).gradeP2 (p0T5 (R := R)) = p0T5 (R := R) := by
  constructor
  · change pPlusT5 * q1T5 * tripotentFrameT5.P0 +
      tripotentFrameT5.P0 * q1T5 * pMinusT5 = q1T5
    rw [tripotentFrameT5_P0_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPlusT5, pMinusT5, pZeroT5, q1T5]
  constructor
  · change pPlusT5 * qb1T5 * tripotentFrameT5.P0 +
      tripotentFrameT5.P0 * qb1T5 * pMinusT5 = qb1T5
    rw [tripotentFrameT5_P0_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPlusT5, pMinusT5, pZeroT5, qb1T5]
  · change pPlusT5 * p0T5 * pMinusT5 = p0T5
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pPlusT5, pMinusT5, p0T5, Matrix.mul_apply, Fin.sum_univ_four]

/-! ### A genuine corner embedding between the two finite carriers

The relation packages above by themselves would not identify the two
representations.  The map below supplies the missing finite-stage structure:
it realizes `M₃(R)` on the `0,1,3` corner of `M₄(R)`.  It is multiplicative
and injective, but it is not unital as a map into all of `M₄(R)`; its unit is
the projection onto that corner.  The two full parity matrices also differ on
the unused index `2`.
-/

/-- The `M₃` basis index represented by an active `M₄` coordinate. -/
def cornerSource (i : Fin 4) : Fin 3 := by
  by_cases h3 : i.val = 3
  · exact 2
  · by_cases h2 : i.val = 2
    · exact 0
    · exact ⟨i.val, by omega⟩

/-- The active `M₄` coordinate corresponding to an `M₃` basis index. -/
def cornerIndex : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 3

/-- Extension by zero from `M₃(R)` to the `0,1,3` corner of `M₄(R)`. -/
def cornerEmbed (X : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => if i = 2 ∨ j = 2 then 0 else X (cornerSource i) (cornerSource j)

/-- The unit of the embedded corner, a projection rather than the `M₄` identity. -/
def cornerUnit : Matrix (Fin 4) (Fin 4) R :=
  cornerEmbed (R := R) (1 : Matrix (Fin 3) (Fin 3) R)

theorem cornerEmbed_add (X Y : Matrix (Fin 3) (Fin 3) R) :
    cornerEmbed (X + Y) = cornerEmbed X + cornerEmbed Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerEmbed, cornerSource]

theorem cornerEmbed_sub (X Y : Matrix (Fin 3) (Fin 3) R) :
    cornerEmbed (X - Y) = cornerEmbed X - cornerEmbed Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cornerEmbed, cornerSource]

theorem cornerEmbed_mul (X Y : Matrix (Fin 3) (Fin 3) R) :
    cornerEmbed (X * Y) = cornerEmbed X * cornerEmbed Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, cornerSource, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_three]

theorem cornerEmbed_injective : Function.Injective (cornerEmbed (R := R)) := by
  intro X Y h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M (cornerIndex i) (cornerIndex j)) h
  fin_cases i <;> fin_cases j <;>
    simpa [cornerEmbed, cornerSource, cornerIndex] using hij

theorem cornerEmbed_entry (X : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    cornerEmbed X (cornerIndex i) (cornerIndex j) = X i j := by
  fin_cases i <;> fin_cases j <;> simp [cornerEmbed, cornerSource, cornerIndex]

theorem cornerEmbed_trace (X : Matrix (Fin 3) (Fin 3) R) :
    Matrix.trace (cornerEmbed X) = Matrix.trace X := by
  simp [Matrix.trace, cornerEmbed, cornerSource,
    Fin.sum_univ_four, Fin.sum_univ_three]

theorem cornerUnit_idempotent :
    cornerUnit (R := R) * cornerUnit (R := R) = cornerUnit (R := R) := by
  calc cornerUnit (R := R) * cornerUnit (R := R) = cornerEmbed
        ((1 : Matrix (Fin 3) (Fin 3) R) * 1) := by
          rw [cornerUnit, cornerEmbed_mul]
    _ = cornerUnit := by rw [one_mul, cornerUnit]

theorem cornerUnit_ne_one [Nontrivial R] :
    cornerUnit (R := R) ≠ (1 : Matrix (Fin 4) (Fin 4) R) := by
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M 2 2) h
  simp [cornerUnit, cornerEmbed] at h22

theorem cornerEmbed_E01 :
    cornerEmbed (E 0 1 : Matrix (Fin 3) (Fin 3) R) = q1T5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, cornerSource, E, q1T5]

theorem cornerEmbed_E12 :
    cornerEmbed (E 1 2 : Matrix (Fin 3) (Fin 3) R) = qb1T5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, cornerSource, E, qb1T5]

theorem cornerEmbed_E02 :
    cornerEmbed (E 0 2 : Matrix (Fin 3) (Fin 3) R) = p0T5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, cornerSource, E, p0T5]

theorem cornerEmbed_E20 :
    cornerEmbed (E 2 0 : Matrix (Fin 3) (Fin 3) R) = ospFImageT5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, cornerSource, E, ospFImageT5]

theorem cornerEmbed_E10 :
    cornerEmbed (E 1 0 : Matrix (Fin 3) (Fin 3) R) =
      !![0, 0, 0, 0;
         1, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, cornerSource, E]

theorem cornerEmbed_E21 :
    cornerEmbed (E 2 1 : Matrix (Fin 3) (Fin 3) R) =
      !![0, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0;
         0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, cornerSource, E]

theorem cornerEmbed_cartanKT :
    cornerEmbed (R := R) (cartanKT (R := R)) = cartanT5 (R := R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, cornerSource, cartanKT, cartanT5]

/-- The three-sector Cartan matrix is the `H` used by the Kantor--Tanaka
owner.  This equality is a concrete matrix identity, independent of the
parity operator and of a Cartan involution. -/
theorem cartanKT_eq_KantorH : cartanKT (R := R) = H R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanKT, H, Matrix.diagonal]

/-- The corner map intertwines the commutator action of the Cartan grading
matrix. -/
theorem cornerEmbed_cartanAdjoint (X : Matrix (Fin 3) (Fin 3) R) :
    cornerEmbed (cartanKT * X - X * cartanKT) =
      cartanT5 * cornerEmbed X - cornerEmbed X * cartanT5 := by
  calc cornerEmbed (cartanKT * X - X * cartanKT)
      = cornerEmbed (cartanKT * X) - cornerEmbed (X * cartanKT) := cornerEmbed_sub _ _
    _ = cartanT5 * cornerEmbed X - cornerEmbed X * cartanT5 := by
      rw [cornerEmbed_mul, cornerEmbed_mul, cornerEmbed_cartanKT]

/-- The `3×3` parity generator maps to the restriction of the `4×4`
parity operator to the embedded corner.  It is not equal to the full `4×4`
parity matrix because that matrix is nonzero on the unused coordinate. -/
theorem cornerEmbed_parityKT :
    cornerEmbed (R := R) (parityKT (R := R)) =
      parityT5 (R := R) * cornerUnit (R := R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerEmbed, cornerSource, cornerUnit, parityKT, parityT5,
      Matrix.mul_apply, Fin.sum_univ_four]

theorem cornerEmbed_parityKT_ne_parityT5 [Nontrivial R] :
    cornerEmbed (parityKT (R := R)) ≠ parityT5 (R := R) := by
  intro h
  have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M 2 2) h
  simp [cornerEmbed, parityT5] at h22

theorem cornerUnit_mul_cornerEmbed (X : Matrix (Fin 3) (Fin 3) R) :
    cornerUnit * cornerEmbed X = cornerEmbed X := by
  calc cornerUnit * cornerEmbed X = cornerEmbed ((1 : Matrix (Fin 3) (Fin 3) R) * X) := by
        rw [cornerUnit, cornerEmbed_mul]
    _ = cornerEmbed X := by rw [one_mul]

theorem cornerEmbed_mul_cornerUnit (X : Matrix (Fin 3) (Fin 3) R) :
    cornerEmbed X * cornerUnit = cornerEmbed X := by
  calc cornerEmbed X * cornerUnit = cornerEmbed (X * (1 : Matrix (Fin 3) (Fin 3) R)) := by
        rw [cornerUnit, cornerEmbed_mul]
    _ = cornerEmbed X := by rw [mul_one]

theorem cornerUnit_mul_parityT5 :
    cornerUnit * (parityT5 (R := R)) = cornerEmbed (parityKT (R := R)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cornerUnit, cornerEmbed, cornerSource, parityKT, parityT5,
      Matrix.mul_apply, Fin.sum_univ_four]

theorem cornerEmbed_parity_left (X : Matrix (Fin 3) (Fin 3) R) :
    parityT5 * cornerEmbed X = cornerEmbed (parityKT * X) := by
  calc parityT5 * cornerEmbed X = parityT5 * (cornerUnit * cornerEmbed X) := by
        rw [cornerUnit_mul_cornerEmbed]
    _ = (parityT5 * cornerUnit) * cornerEmbed X := by noncomm_ring
    _ = cornerEmbed parityKT * cornerEmbed X := by rw [← cornerEmbed_parityKT]
    _ = cornerEmbed (parityKT * X) := (cornerEmbed_mul _ _).symm

theorem cornerEmbed_parity_right (X : Matrix (Fin 3) (Fin 3) R) :
    cornerEmbed X * parityT5 = cornerEmbed (X * parityKT) := by
  calc cornerEmbed X * parityT5 = (cornerEmbed X * cornerUnit) * parityT5 := by
        rw [cornerEmbed_mul_cornerUnit]
    _ = cornerEmbed X * (cornerUnit * parityT5) := by noncomm_ring
    _ = cornerEmbed X * cornerEmbed parityKT := by rw [cornerUnit_mul_parityT5]
    _ = cornerEmbed (X * parityKT) := (cornerEmbed_mul _ _).symm

/-- The parity conjugation action of the full `4×4` operator agrees with the
`3×3` parity action after embedding. -/
theorem cornerEmbed_parity_conjugation (X : Matrix (Fin 3) (Fin 3) R) :
    parityT5 * cornerEmbed X * parityT5 =
      cornerEmbed (parityKT * X * parityKT) := by
  calc parityT5 * cornerEmbed X * parityT5
      = cornerEmbed (parityKT * X) * parityT5 := by rw [cornerEmbed_parity_left]
    _ = cornerEmbed ((parityKT * X) * parityKT) := cornerEmbed_parity_right _
    _ = cornerEmbed (parityKT * X * parityKT) := rfl

theorem cornerEmbed_supertrace (X : Matrix (Fin 3) (Fin 3) R) :
    Matrix.trace (parityT5 * cornerEmbed X) = supertrace X := by
  calc Matrix.trace (parityT5 * cornerEmbed X)
      = Matrix.trace (cornerEmbed (parityKT * X)) := by rw [cornerEmbed_parity_left]
    _ = Matrix.trace (parityKT * X) := cornerEmbed_trace _
    _ = supertrace X := by
      simp [Matrix.trace, parityKT, supertrace,
        Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg]

/-- The embedding preserves the parity-controlled bracket.  In particular,
odd--odd remains the anticommutator, while mixed/even brackets remain
commutators; no ordinary-bracket replacement is made. -/
theorem cornerEmbed_ktSuperBracket (p q : Bool)
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    cornerEmbed (ktSuperBracket p q X Y) =
      InfoGeometry.Algebra.SupergradedBracket.superBracket p q
        (cornerEmbed X) (cornerEmbed Y) := by
  cases p <;> cases q <;>
    simp [ktSuperBracket,
      InfoGeometry.Algebra.SupergradedBracket.superBracket,
      InfoGeometry.Algebra.SupergradedBracket.anticommutator,
      InfoGeometry.Algebra.SupergradedBracket.commutator,
      cornerEmbed_add, cornerEmbed_sub, cornerEmbed_mul]

theorem cornerEmbed_smul (r : R) (X : Matrix (Fin 3) (Fin 3) R) :
    cornerEmbed (r • X) = r • cornerEmbed X := by
  ext i j
  by_cases h : i = 2 ∨ j = 2 <;> simp [cornerEmbed, h]

/-- The corner inclusion as a linear map; multiplicativity and bracket
preservation are proved by the adjacent lemmas. -/
def cornerEmbedLinear :
    Matrix (Fin 3) (Fin 3) R →ₗ[R] Matrix (Fin 4) (Fin 4) R where
  toFun := cornerEmbed
  map_add' := cornerEmbed_add
  map_smul' := cornerEmbed_smul

theorem cornerEmbedLinear_injective :
    Function.Injective (cornerEmbedLinear (R := R)) := cornerEmbed_injective

/-- The Cartan adjoint eigenvalue on each Kantor--Tanaka weight space is
preserved by the explicit corner inclusion. -/
theorem cornerEmbed_cartanAdjoint_on_grade (k : ℤ) (p : Bool)
    {X : Matrix (Fin 3) (Fin 3) R}
    (hX : X ∈ gradeSubmodule R k) :
    cartanT5 * cornerEmbed X - cornerEmbed X * cartanT5 =
      k • cornerEmbed X := by
  have had : ktAdH p X = cartanKT * X - X * cartanKT := by
    change InfoGeometry.Algebra.SupergradedBracket.superBracket false p (H R) X = _
    rw [InfoGeometry.Algebra.SupergradedBracket.superBracket_even_left,
      InfoGeometry.Algebra.SupergradedBracket.commutator, ← cartanKT_eq_KantorH]
  calc cartanT5 * cornerEmbed X - cornerEmbed X * cartanT5
      = cornerEmbed (cartanKT * X - X * cartanKT) :=
          (cornerEmbed_cartanAdjoint X).symm
    _ = cornerEmbed (ktAdH p X) := by rw [had]
    _ = cornerEmbed (k • X) := by rw [ktAdH_on_gradeSubmodule k p hX]
    _ = k • cornerEmbed X := map_zsmul (cornerEmbedLinear (R := R)) k X

theorem cornerEmbed_superBracket (p q : Bool)
    (X Y : Matrix (Fin 3) (Fin 3) R) :
    cornerEmbed (InfoGeometry.Algebra.SupergradedBracket.superBracket p q X Y) =
      InfoGeometry.Algebra.SupergradedBracket.superBracket p q
        (cornerEmbed X) (cornerEmbed Y) := by
  simpa [ktSuperBracket] using cornerEmbed_ktSuperBracket p q X Y

/-- The image of the three even generators in the finite OSp matrix span. -/
def ospEvenImageT5 : Submodule R (Matrix (Fin 4) (Fin 4) R) :=
  Submodule.map (cornerEmbedLinear (R := R))
    (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.MatrixSpans.evenSpan
      (R := R))

/-- The image of the two odd supercharges in the finite OSp matrix span. -/
def ospOddImageT5 : Submodule R (Matrix (Fin 4) (Fin 4) R) :=
  Submodule.map (cornerEmbedLinear (R := R))
    (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.MatrixSpans.oddSpan
      (R := R))

/-- Under the explicit corner map, the five finite OSp generator matrices
land at the displayed matrices of the `4×4` tripotent carrier.  The Cartan
generator maps to the frame's 5-grading Cartan; the odd basis elements map to
the indicated sums of arrows.  Here `p0T5` is the name of one grade-`+2`
matrix unit in that finite carrier; this identity alone does not identify it
with the time-translation generator in a full spacetime Poincaré
representation. -/
theorem cornerEmbed_ospGeneratorImages :
    cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.H_gen R) =
        cartanT5 ∧
    cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.E_gen R) =
        p0T5 ∧
    cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.F_gen R) =
        ospFImageT5 ∧
    cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.Q_plus R) =
        ospQplusImageT5 ∧
    cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.Q_minus R) =
        ospQminusImageT5 := by
  rcases InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.kt_generators_match_osp
      (R := R) with ⟨hH, hE, hF, hQp, hQm⟩
  have hcartan : H R = cartanKT (R := R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, cartanKT, Matrix.diagonal]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.H_gen R)
        = cornerEmbed (H R) := by rw [← hH]
      _ = cornerEmbed (cartanKT (R := R)) := by rw [hcartan]
      _ = cartanT5 := cornerEmbed_cartanKT
  · calc cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.E_gen R)
        = cornerEmbed (E 0 2 : Matrix (Fin 3) (Fin 3) R) := by rw [← hE]
      _ = p0T5 := cornerEmbed_E02
  · calc cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.F_gen R)
        = cornerEmbed (E 2 0 : Matrix (Fin 3) (Fin 3) R) := by rw [← hF]
      _ = ospFImageT5 := cornerEmbed_E20
  · calc cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.Q_plus R)
        = cornerEmbed ((E 0 1 + E 1 2 : Matrix (Fin 3) (Fin 3) R)) := by rw [← hQp]
      _ = cornerEmbed (E 0 1) + cornerEmbed (E 1 2) := cornerEmbed_add _ _
      _ = ospQplusImageT5 := by rw [cornerEmbed_E01, cornerEmbed_E12]; rfl
  · calc cornerEmbed (InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.Q_minus R)
        = cornerEmbed ((E 1 0 - E 2 1 : Matrix (Fin 3) (Fin 3) R)) := by rw [← hQm]
      _ = cornerEmbed (E 1 0) - cornerEmbed (E 2 1) := cornerEmbed_sub _ _
      _ = ospQminusImageT5 := by
        rw [cornerEmbed_E10, cornerEmbed_E21]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ospQminusImageT5]

/-- The image even span remains closed under the even-even superbracket. -/
theorem ospEvenImageT5_bracket_closed {X Y : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ ospEvenImageT5 (R := R)) (hY : Y ∈ ospEvenImageT5 (R := R)) :
    InfoGeometry.Algebra.SupergradedBracket.superBracket false false X Y ∈
      ospEvenImageT5 (R := R) := by
  rcases Submodule.mem_map.mp hX with ⟨x, hx, hxX⟩
  rcases Submodule.mem_map.mp hY with ⟨y, hy, hyY⟩
  subst X
  subst Y
  change InfoGeometry.Algebra.SupergradedBracket.superBracket false false
    (cornerEmbed x) (cornerEmbed y) ∈ ospEvenImageT5 (R := R)
  rw [← cornerEmbed_superBracket]
  exact Submodule.mem_map.mpr
    ⟨InfoGeometry.Algebra.SupergradedBracket.superBracket false false x y,
      InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.MatrixSpans.even_even_span_closed
        hx hy, rfl⟩

/-- The image even-odd bracket lands in the odd image span. -/
theorem ospEvenOddImageT5_bracket_closed {X Y : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ ospEvenImageT5 (R := R)) (hY : Y ∈ ospOddImageT5 (R := R)) :
    InfoGeometry.Algebra.SupergradedBracket.superBracket false true X Y ∈
      ospOddImageT5 (R := R) := by
  rcases Submodule.mem_map.mp hX with ⟨x, hx, hxX⟩
  rcases Submodule.mem_map.mp hY with ⟨y, hy, hyY⟩
  subst X
  subst Y
  change InfoGeometry.Algebra.SupergradedBracket.superBracket false true
    (cornerEmbed x) (cornerEmbed y) ∈ ospOddImageT5 (R := R)
  rw [← cornerEmbed_superBracket]
  exact Submodule.mem_map.mpr
    ⟨InfoGeometry.Algebra.SupergradedBracket.superBracket false true x y,
      InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.MatrixSpans.even_odd_span_closed
        hx hy, rfl⟩

/-- The image odd-even bracket lands in the odd image span. -/
theorem ospOddEvenImageT5_bracket_closed {X Y : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ ospOddImageT5 (R := R)) (hY : Y ∈ ospEvenImageT5 (R := R)) :
    InfoGeometry.Algebra.SupergradedBracket.superBracket true false X Y ∈
      ospOddImageT5 (R := R) := by
  rcases Submodule.mem_map.mp hX with ⟨x, hx, hxX⟩
  rcases Submodule.mem_map.mp hY with ⟨y, hy, hyY⟩
  subst X
  subst Y
  change InfoGeometry.Algebra.SupergradedBracket.superBracket true false
    (cornerEmbed x) (cornerEmbed y) ∈ ospOddImageT5 (R := R)
  rw [← cornerEmbed_superBracket]
  exact Submodule.mem_map.mpr
    ⟨InfoGeometry.Algebra.SupergradedBracket.superBracket true false x y,
      InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.MatrixSpans.odd_even_span_closed
        hx hy, rfl⟩

/-- The image odd-odd superbracket lands in the even image span. -/
theorem ospOddImageT5_bracket_closed {X Y : Matrix (Fin 4) (Fin 4) R}
    (hX : X ∈ ospOddImageT5 (R := R)) (hY : Y ∈ ospOddImageT5 (R := R)) :
    InfoGeometry.Algebra.SupergradedBracket.superBracket true true X Y ∈
      ospEvenImageT5 (R := R) := by
  rcases Submodule.mem_map.mp hX with ⟨x, hx, hxX⟩
  rcases Submodule.mem_map.mp hY with ⟨y, hy, hyY⟩
  subst X
  subst Y
  change InfoGeometry.Algebra.SupergradedBracket.superBracket true true
    (cornerEmbed x) (cornerEmbed y) ∈ ospEvenImageT5 (R := R)
  rw [← cornerEmbed_superBracket]
  exact Submodule.mem_map.mpr
    ⟨InfoGeometry.Algebra.SupergradedBracket.superBracket true true x y,
      InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.MatrixSpans.odd_odd_span_closed
        hx hy, rfl⟩

end FiveGradedAbstractComparison

section MatrixTraceDualCharges

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The trace pairing with a fixed matrix is a linear functional on the matrix
algebra, hence an element of its algebraic dual. -/
def traceDualFunctional (ρ : Matrix ι ι R) : Matrix ι ι R →ₗ[R] R where
  toFun X := Matrix.trace (ρ * X)
  map_add' X Y := by
    simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by
    simp [Matrix.mul_smul, Matrix.trace_smul]

/-- The trace-pairing charge is evaluation of the dual functional at `X`. -/
def noetherCharge (ρ X : Matrix ι ι R) : R :=
  traceDualFunctional ρ X

/-- An arbitrary fixed grading operator `Γ` gives a weighted trace functional
`X ↦ Tr(Γ ρ X)`. When `Γ` is a parity operator, this is the supertrace pairing
on the chosen matrix representation. -/
def gradedTraceDualFunctional (Γ ρ : Matrix ι ι R) : Matrix ι ι R →ₗ[R] R :=
  traceDualFunctional (Γ * ρ)

/-- Infinitesimal coadjoint equivariance of the matrix trace pairing. With the
convention `(ad*_X λ)(Y) = -λ([X,Y])`, the functional associated to
`Xρ - ρX` is `ad*_X` applied to the functional associated to `ρ`. -/
theorem traceDualFunctional_coadjoint (ρ X Y : Matrix ι ι R) :
    traceDualFunctional (X * ρ - ρ * X) Y =
      -traceDualFunctional ρ (X * Y - Y * X) := by
  change Matrix.trace ((X * ρ - ρ * X) * Y) =
    -Matrix.trace (ρ * (X * Y - Y * X))
  have hcyc : Matrix.trace (X * ρ * Y) = Matrix.trace (ρ * Y * X) := by
    calc Matrix.trace (X * ρ * Y)
        = Matrix.trace (X * (ρ * Y)) := by congr 1; noncomm_ring
      _ = Matrix.trace ((ρ * Y) * X) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (ρ * Y * X) := rfl
  calc Matrix.trace ((X * ρ - ρ * X) * Y)
      = Matrix.trace (X * ρ * Y) - Matrix.trace (ρ * X * Y) := by
          rw [Matrix.sub_mul, Matrix.trace_sub]
    _ = Matrix.trace (ρ * Y * X) - Matrix.trace (ρ * X * Y) := by rw [hcyc]
    _ = -(Matrix.trace (ρ * X * Y) - Matrix.trace (ρ * Y * X)) := by abel
    _ = -Matrix.trace (ρ * (X * Y - Y * X)) := by
          rw [Matrix.mul_assoc ρ X Y, Matrix.mul_assoc ρ Y X,
            Matrix.mul_sub, Matrix.trace_sub]

/-- **Infinitesimal trace-pairing identity:**
For the displayed matrix commutator vector field `δρ = K_mod * ρ - ρ * K_mod`,
the derivative pairing with `X` vanishes when `K_mod` commutes with `X`.
This is the algebraic identity for that vector field; it does not package a
group action or a trajectory. -/
theorem noetherCharge_commutator_invariant_of_commute
    (K_mod ρ X : Matrix ι ι R)
    (hcomm : Commute K_mod X) :
    Matrix.trace ((K_mod * ρ - ρ * K_mod) * X) = 0 := by
  rw [sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm K_mod (ρ * X), Matrix.mul_assoc ρ X K_mod,
    ← hcomm.eq, ← Matrix.mul_assoc, sub_self]

theorem traceDualFunctional_cornerEmbed (ρ X : Matrix (Fin 3) (Fin 3) R) :
    traceDualFunctional (cornerEmbed ρ) (cornerEmbed X) =
      traceDualFunctional ρ X := by
  change Matrix.trace (cornerEmbed ρ * cornerEmbed X) = Matrix.trace (ρ * X)
  rw [← cornerEmbed_mul, cornerEmbed_trace]

theorem gradedTraceDualFunctional_cornerEmbed (ρ X : Matrix (Fin 3) (Fin 3) R) :
    gradedTraceDualFunctional parityT5 (cornerEmbed ρ) (cornerEmbed X) =
      supertrace (ρ * X) := by
  change Matrix.trace ((parityT5 * cornerEmbed ρ) * cornerEmbed X) = _
  rw [Matrix.mul_assoc]
  calc Matrix.trace (parityT5 * (cornerEmbed ρ * cornerEmbed X))
      = Matrix.trace (parityT5 * cornerEmbed (ρ * X)) := by rw [← cornerEmbed_mul]
    _ = supertrace (ρ * X) := cornerEmbed_supertrace _

/-- The graded trace charge on the four-sector carrier is exactly the OSp
supertrace charge after restricting to the embedded `3×3` representation. -/
theorem ospGradedTraceDualFunctional_cornerEmbed
    (ρ X : Matrix (Fin 3) (Fin 3) R) :
    gradedTraceDualFunctional parityT5 (cornerEmbed ρ) (cornerEmbed X) =
      InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.supertrace (ρ * X) := by
  calc gradedTraceDualFunctional parityT5 (cornerEmbed ρ) (cornerEmbed X)
      = supertrace (ρ * X) := gradedTraceDualFunctional_cornerEmbed ρ X
    _ = InfoGeometry.SuperGrassmannian.SuperconformalOSpJordanPair.supertrace (ρ * X) :=
      InfoGeometry.SuperGrassmannian.KantorTanakaSuperGrassmannian.kt_supertrace_eq_osp _

/-- The ordinary trace-pairing Noether charge has the same infinitesimal
commutator conservation law after embedding the state and generators into the
four-sector carrier.  The commutation condition is explicit; this is not a
claim of group integration or trajectory existence. -/
theorem cornerEmbed_noetherCharge_commutator_invariant_of_commute
    (K_mod ρ X : Matrix (Fin 3) (Fin 3) R)
    (hcomm : Commute K_mod X) :
    Matrix.trace
      ((cornerEmbed K_mod * cornerEmbed ρ - cornerEmbed ρ * cornerEmbed K_mod) *
        cornerEmbed X) = 0 := by
  have hmatrix :
      (cornerEmbed K_mod * cornerEmbed ρ - cornerEmbed ρ * cornerEmbed K_mod) *
          cornerEmbed X = cornerEmbed ((K_mod * ρ - ρ * K_mod) * X) := by
    calc (cornerEmbed K_mod * cornerEmbed ρ - cornerEmbed ρ * cornerEmbed K_mod) *
            cornerEmbed X
        = (cornerEmbed (K_mod * ρ) - cornerEmbed (ρ * K_mod)) * cornerEmbed X := by
            rw [cornerEmbed_mul, cornerEmbed_mul]
      _ = cornerEmbed (K_mod * ρ - ρ * K_mod) * cornerEmbed X := by
            rw [← cornerEmbed_sub]
      _ = cornerEmbed ((K_mod * ρ - ρ * K_mod) * X) := by rw [cornerEmbed_mul]
  rw [hmatrix, cornerEmbed_trace]
  exact noetherCharge_commutator_invariant_of_commute K_mod ρ X hcomm

#print axioms kantorTanaka_5graded_relations
#print axioms tripotent5_5graded_relations
#print axioms noetherCharge_commutator_invariant_of_commute
#print axioms TripotentFrameParity.gamma_sq
#print axioms TripotentFrameParity.conjugates_gradeP2
#print axioms TripotentFrameParity.neg_conjugates_gradeP1
#print axioms TripotentFrameParity.conjugates_grade0
#print axioms TripotentFrameParity.neg_conjugates_gradeM1
#print axioms TripotentFrameParity.conjugates_gradeM2
#print axioms tripotentFrameT5_P0_eq
#print axioms tripotentFrameT5_J_eq
#print axioms tripotentFrameT5_parity_eq
#print axioms tripotentFrameT5_positive_grades
#print axioms cornerEmbed_injective
#print axioms cornerUnit_idempotent
#print axioms cornerUnit_ne_one
#print axioms cornerEmbed_ktSuperBracket
#print axioms cornerEmbed_parity_conjugation
#print axioms cornerEmbed_parityKT_ne_parityT5
#print axioms cornerEmbed_supertrace
#print axioms cartanKT_eq_KantorH
#print axioms cornerEmbed_cartanAdjoint
#print axioms cornerEmbed_cartanAdjoint_on_grade
#print axioms traceDualFunctional_cornerEmbed
#print axioms gradedTraceDualFunctional_cornerEmbed
#print axioms ospGradedTraceDualFunctional_cornerEmbed
#print axioms cornerEmbed_noetherCharge_commutator_invariant_of_commute
#print axioms traceDualFunctional_coadjoint

end MatrixTraceDualCharges

end InfoGeometry.Synthesis.AbstractSuperalgebraNoetherComparison
