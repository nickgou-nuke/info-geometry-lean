/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Orthogonal.O55CoordinateNormalization
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-! The normalized five-pair Witt frame on the native `(5,5)` carrier. -/

noncomputable section
namespace InfoGeometry.Orthogonal.O55Contact

def wittPlus : Fin 5 → Vector55 :=
  ![coordinateVector 0, coordinateVector 1,
    coordinateVector 2 + coordinateVector 5,
    coordinateVector 3 + coordinateVector 6,
    coordinateVector 4 + coordinateVector 7]

def wittMinus : Fin 5 → Vector55 :=
  ![coordinateVector 8, coordinateVector 9,
    (1 / 2 : ℝ) • (coordinateVector 2 - coordinateVector 5),
    (1 / 2 : ℝ) • (coordinateVector 3 - coordinateVector 6),
    (1 / 2 : ℝ) • (coordinateVector 4 - coordinateVector 7)]

@[simp] theorem wittPlus_null (i : Fin 5) :
    splitPairing (wittPlus i) (wittPlus i) = 0 := by
  fin_cases i <;>
    simp [wittPlus, splitPairing, coordinateVector] <;> norm_num

@[simp] theorem wittMinus_null (i : Fin 5) :
    splitPairing (wittMinus i) (wittMinus i) = 0 := by
  fin_cases i <;>
    simp [wittMinus, splitPairing, coordinateVector] <;> norm_num <;> ring

@[simp] theorem wittPlus_wittMinus (i j : Fin 5) :
    splitPairing (wittPlus i) (wittMinus j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [wittPlus, wittMinus, splitPairing, coordinateVector] <;>
    norm_num <;> ring

@[simp] theorem wittPlus_pairing (i j : Fin 5) :
    splitPairing (wittPlus i) (wittPlus j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [wittPlus, splitPairing, coordinateVector] <;> norm_num

@[simp] theorem wittMinus_pairing (i j : Fin 5) :
    splitPairing (wittMinus i) (wittMinus j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [wittMinus, splitPairing, coordinateVector] <;>
    norm_num <;> ring

def wittPlusCoefficient (x : Vector55) : Fin 5 → ℝ :=
  ![x 0, x 1, (x 2 + x 5) / 2,
    (x 3 + x 6) / 2, (x 4 + x 7) / 2]

def wittMinusCoefficient (x : Vector55) : Fin 5 → ℝ :=
  ![x 8, x 9, x 2 - x 5, x 3 - x 6, x 4 - x 7]

def wittSynthesis (a b : Fin 5 → ℝ) : Vector55 :=
  ∑ i : Fin 5, (a i • wittPlus i + b i • wittMinus i)

theorem witt_reconstruction (x : Vector55) :
    wittSynthesis (wittPlusCoefficient x) (wittMinusCoefficient x) = x := by
  funext j
  fin_cases j <;>
    simp [wittSynthesis, wittPlusCoefficient, wittMinusCoefficient,
      wittPlus, wittMinus, coordinateVector, Fin.sum_univ_succ] <;> ring

theorem wittPlusCoefficient_eq_pairing (x : Vector55) (i : Fin 5) :
    wittPlusCoefficient x i = splitPairing x (wittMinus i) := by
  fin_cases i <;>
    simp [wittPlusCoefficient, wittMinus, splitPairing,
      coordinateVector] <;> ring

theorem wittMinusCoefficient_eq_pairing (x : Vector55) (i : Fin 5) :
    wittMinusCoefficient x i = splitPairing x (wittPlus i) := by
  fin_cases i <;>
    simp [wittMinusCoefficient, wittPlus, splitPairing,
      coordinateVector] <;> ring

structure WittSheetLabel where
  index : Fin 5
  positive : Bool
  deriving DecidableEq, Repr, Inhabited

def WittSheetLabel.vector (q : WittSheetLabel) : Vector55 :=
  if q.positive then wittPlus q.index else wittMinus q.index

def WittSheetLabel.swap (q : WittSheetLabel) : WittSheetLabel :=
  ⟨q.index, !q.positive⟩

@[simp] theorem WittSheetLabel.swap_swap (q : WittSheetLabel) :
    q.swap.swap = q := by
  cases q
  simp [WittSheetLabel.swap]

structure FullMultiGrade where
  contact : ℤ
  witt : Fin 5
  positiveSheet : Bool

namespace FullMultiGrade

/-- The parity grade is the contact degree reduced modulo two. -/
def parity (d : FullMultiGrade) : ZMod 2 := (d.contact : ZMod 2)

@[simp] theorem parity_eq_contact (d : FullMultiGrade) :
    d.parity = (d.contact : ZMod 2) := rfl

end FullMultiGrade

def concreteFullMultiGrade : FullMultiGrade where
  contact := 0
  witt := 0
  positiveSheet := true

def FullMultiGrade.opposite (d : FullMultiGrade) : FullMultiGrade where
  contact := -d.contact
  witt := d.witt
  positiveSheet := !d.positiveSheet

@[simp] theorem FullMultiGrade.parity_opposite (d : FullMultiGrade) :
    d.opposite.parity = d.parity := by
  simp only [FullMultiGrade.opposite, FullMultiGrade.parity, Int.cast_neg]
  have htwo : (2 : ZMod 2) = 0 := rfl
  calc
    -(d.contact : ZMod 2) = (d.contact : ZMod 2) - (2 : ZMod 2) * (d.contact : ZMod 2) := by ring
    _ = (d.contact : ZMod 2) := by rw [htwo]; ring

@[simp] theorem FullMultiGrade.opposite_opposite (d : FullMultiGrade) :
    d.opposite.opposite = d := by
  cases d
  simp [FullMultiGrade.opposite]

theorem full_multigrading_packet (x : Vector55) :
    wittSynthesis (wittPlusCoefficient x) (wittMinusCoefficient x) = x ∧
      (∀ i : Fin 5, splitPairing (wittPlus i) (wittPlus i) = 0) ∧
      (∀ i : Fin 5, splitPairing (wittMinus i) (wittMinus i) = 0) ∧
      (∀ i : Fin 5, splitPairing (wittPlus i) (wittMinus i) = 1) := by
  exact ⟨witt_reconstruction x, wittPlus_null,
    wittMinus_null, fun i => by simp⟩

end InfoGeometry.Orthogonal.O55Contact
