/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.Mask
public import InfoGeometry.Restored436.Digit436.Synthesis
public import InfoGeometry.Restored436.Digit436.Virtual
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-!
# Rank of the indicator matrix of a finite observation

Rows are inputs and columns are the values that occur. Multiplication
by a column vector pulls the vector back along the observation. This
gives a single rank test for masking, arithmetic and Clifford projection.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.LabelRank

open PointCount CantorLattice Synthesis
open InfoGeometry.Algebra.WordClifford

variable {I A : Type*} [Fintype I] [DecidableEq A]
variable (K : Type*) [Field K]

def column (f : I → A) (i : I) : ↥(Finset.univ.image f) :=
  ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

def indicator (f : I → A) : Matrix I ↥(Finset.univ.image f) K :=
  Matrix.of (fun i j => if column f i = j then 1 else 0)

theorem pullback (f : I → A) (x : ↥(Finset.univ.image f) → K) (i : I) :
    (indicator K f).mulVec x i = x (column f i) := by
  simp [Matrix.mulVec, dotProduct, indicator, ite_mul]

theorem rank_indicator (f : I → A) :
    (indicator K f).rank = (Finset.univ.image f).card := by
  have hinj : Function.Injective (indicator K f).mulVecLin := by
    intro x y h
    funext j
    obtain ⟨a, ha⟩ := j
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (pullback K f x i).symm.trans ((congrFun h i).trans (pullback K f y i))
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_coe]

/-- The numerical rank also evaluates the virtual class of observed labels. -/
theorem rank_as_count (f : I → A) :
    ((indicator K f).rank : ℤ) = count (finiteClass ↥(Finset.univ.image f)) := by
  rw [rank_indicator, count_finiteClass, Fintype.card_coe]

/-- After removing the zero section, the remaining vectors have the same
virtual class as the whole base, even though pointwise counts differ. -/
theorem total_class (n : ℕ) :
    finiteClass (Total (n + 1)) - finiteClass ↥(CantorLattice.stage (n + 1)) =
      finiteClass ↥(CantorLattice.stage (n + 1)) := by
  apply countEquiv.injective
  change count _ = count _
  rw [total_excess, count_finiteClass, Fintype.card_coe, CantorLattice.stage_card]
  push_cast
  rfl

/-- Both computations are ranks over an arbitrary coefficient field. The
modulus need not be the characteristic of that field. -/
theorem mask_ranks (q m : ℕ) [NeZero q] :
    (indicator K (Mask.appendSignal (Mask.clear (q := q) (m := m)))).rank = q ^ (m + 1) ∧
    (indicator K (Mask.appendSignal (Mask.masked (q := q) (m := m)))).rank = q ^ (m + 2) := by
  rw [rank_indicator, rank_indicator]
  exact ⟨Mask.clear_count q m, Mask.masked_count q m⟩

theorem lattice_rank (n : ℕ) :
    (indicator K (CantorLattice.code n)).rank = 2 ^ n :=
  (rank_indicator K _).trans (CantorLattice.stage_card n)

theorem arithmetic_rank (n : ℕ) :
    (indicator K (fun w : Word (n + 1) =>
      Fintype.card (Fiber 3 (CantorLattice.code (n + 1) w)))).rank = 2 := by
  rw [rank_indicator]
  have h : (Finset.univ.image (fun w : Word (n + 1) =>
      Fintype.card (Fiber 3 (CantorLattice.code (n + 1) w)))) = {1, 3} := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, local_count,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl⟩
      split <;> simp
    · rintro (rfl | rfl)
      · exact ⟨fun _ => true, rfl⟩
      · exact ⟨fun _ => false, rfl⟩
  rw [h]
  decide

open scoped Classical in
theorem quotient_rank (n : ℕ) :
    (indicator K (fun w : Word n => project bitForm (address n w))).rank = 1 := by
  rw [rank_indicator]
  simp only [project_address]
  rw [Finset.image_const Finset.univ_nonempty, Finset.card_singleton]

end InfoGeometry.Arithmetic.LabelRank
