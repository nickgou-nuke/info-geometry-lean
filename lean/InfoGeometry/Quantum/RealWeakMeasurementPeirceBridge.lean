/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.RealWeakMeasurementCore
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic

set_option autoImplicit false

/-!
# Peirce realization of the binary measurement parity split

For a symmetric involution `A`, the orthogonal projector `(1 + A) / 2`
realizes the even and odd components of conjugation by `A` as the repository's
native Peirce grades. The equalities are finite real-matrix identities.
-/

namespace InfoGeometry.Quantum.RealWeakMeasurementPeirceBridge

noncomputable section

open Matrix

variable {ι : Type*} [DecidableEq ι]

/-- The positive spectral projector associated with a symmetric involution. -/
def peirceProjector (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (1 + A)

/-- The complementary projector is `(1-A)/2`. -/
theorem peirceProjector_compl (A : Matrix ι ι ℝ) :
    1 - peirceProjector A = (1 / 2 : ℝ) • (1 - A) := by
  unfold peirceProjector
  ext i j
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp [hij]
    ring
  · simp [hij]

/-- A symmetric observable gives a symmetric Peirce projector. -/
theorem peirceProjector_isSymm [Fintype ι] (A : Matrix ι ι ℝ)
    (hA : A.IsSymm) : (peirceProjector A).IsSymm := by
  have hentry (i j : ι) : A j i = A i j := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hA.eq
    simpa using h
  ext i j
  by_cases hij : i = j
  · subst j
    simp [peirceProjector, Matrix.transpose_apply]
    ring
  · simp [peirceProjector, Matrix.transpose_apply, hentry, hij, ne_comm]

/-- The spectral half-space projection is idempotent for an involution. -/
theorem peirceProjector_idempotent [Fintype ι] (A : Matrix ι ι ℝ)
    (hA2 : A * A = 1) : peirceProjector A * peirceProjector A = peirceProjector A := by
  unfold peirceProjector
  calc
    ((1 / 2 : ℝ) • (1 + A)) * ((1 / 2 : ℝ) • (1 + A)) =
        ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • ((1 + A) * (1 + A)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • ((2 : ℝ) • (1 + A)) := by
          congr 1
          calc
            (1 + A) * (1 + A) = 1 + A + A + A * A := by noncomm_ring
            _ = (2 : ℝ) • (1 + A) := by
              rw [hA2]
              ext i j
              simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                Matrix.one_apply]
              by_cases hij : i = j <;> simp [hij] <;> ring
    _ = (1 / 2 : ℝ) • (1 + A) := by
          ext i j
          simp only [Matrix.smul_apply, smul_eq_mul]
          ring

/-- The diagonal Peirce grade is the conjugation-even part. -/
theorem evenGrade_eq_evenPart [Fintype ι] (A ρ : Matrix ι ι ℝ) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.evenGrade (peirceProjector A) ρ =
      InfoGeometry.Quantum.RealWeakMeasurement.evenPart A ρ := by
  rw [InfoGeometry.OperatorAlgebra.PeirceSpine.evenGrade,
    peirceProjector_compl]
  simp only [peirceProjector]
  unfold InfoGeometry.Quantum.RealWeakMeasurement.evenPart
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  noncomm_ring
  module

/-- The off-diagonal Peirce grade is the conjugation-odd part. -/
theorem oddGrade_eq_oddPart [Fintype ι] (A ρ : Matrix ι ι ℝ) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.oddGrade (peirceProjector A) ρ =
      InfoGeometry.Quantum.RealWeakMeasurement.oddPart A ρ := by
  rw [InfoGeometry.OperatorAlgebra.PeirceSpine.oddGrade,
    peirceProjector_compl]
  simp only [peirceProjector]
  unfold InfoGeometry.Quantum.RealWeakMeasurement.oddPart
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  noncomm_ring
  module

/-- For symmetric `A`, the channel equals the expression in the Peirce-grade
formulas. Interpreting these as grades of a projector additionally uses the
separate `peirceProjector_idempotent` theorem, whose hypothesis is `A²=1`. -/
theorem nonselective_peirce_grade_formula [Fintype ι]
    (A ρ : Matrix ι ι ℝ) (t : ℝ) (hA : A.IsSymm) :
    InfoGeometry.Quantum.RealWeakMeasurement.nonselective A t ρ =
      InfoGeometry.OperatorAlgebra.PeirceSpine.evenGrade
          (peirceProjector A) ρ +
        ((1 - t ^ 2) / (1 + t ^ 2)) •
          InfoGeometry.OperatorAlgebra.PeirceSpine.oddGrade
            (peirceProjector A) ρ := by
  rw [InfoGeometry.Quantum.RealWeakMeasurement.nonselective_even_odd
    A ρ t hA, ← evenGrade_eq_evenPart, ← oddGrade_eq_oddPart]

end

end InfoGeometry.Quantum.RealWeakMeasurementPeirceBridge
