/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceGrading
import InfoGeometry.Core.IdempotencyDefect
import InfoGeometry.Algebra.ElementaryMatrixOperators
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# What survives a Peirce projection

The even part is always an idempotent observation for a cut. Its fibers are
translates of the two off-diagonal corners. A second observable is sufficient
precisely when it separates each such fiber. The commutator does this without
division, in every characteristic.
-/

namespace InfoGeometry.Core.PeirceObservation

open PeirceGrading PeirceDecomposition IdempotencyDefect

variable {A : Type*} [Ring A] {p : A}

/-- The exact ambiguity of the diagonal observation. -/
theorem same_observation_iff (hp : IsIdempotentElem p) (x y : A) :
    even p x = even p y ↔ p * (x-y) + (x-y) * p = x-y := by
  rw [← mem_odd_iff hp]
  have hk : LinearMap.ker (even p) = LinearMap.range (odd p) :=
    LinearMap.IsIdempotentElem.ker_eq_range (even_idempotent hp)
  rw [← hk, LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- Recovery of a target depends only on its behavior along the omitted corners. -/
theorem factors_iff {B : Type*} (hp : IsIdempotentElem p) (g : A → B) :
    Function.FactorsThrough g (even p) ↔
      ∀ x d : A, p * d + d * p = d → g (x + d) = g x := by
  constructor
  · intro h x d hd
    exact h ((same_observation_iff hp _ _).mpr (by simpa using hd))
  · intro h x y he
    simpa using h y (x-y) ((same_observation_iff hp x y).mp he)

/-- An auxiliary measurement need only separate points of the same fiber. -/
theorem joint_injective_iff {B : Type*} (hp : IsIdempotentElem p) (g : A → B) :
    Function.Injective (fun x => (even p x, g x)) ↔
      ∀ x d : A, p * d + d * p = d → g (x + d) = g x → d = 0 := by
  constructor
  · intro h x d hd hg
    have he : x + d = x := h (Prod.ext
      ((same_observation_iff hp _ _).mpr (by simpa using hd)) hg)
    exact add_left_cancel (he.trans (add_zero x).symm)
  · intro h x y he
    have hv := (same_observation_iff hp x y).mp (congrArg Prod.fst he)
    have hg : g x = g y := congrArg Prod.snd he
    exact sub_eq_zero.mp (h y (x-y) hv (by simpa using hg))

theorem reconstruct (hp : IsIdempotentElem p) (x : A) :
    even p x + reflection p * (p * x - x * p) = x := by
  rw [← (odd_reconstruction hp x).1, even_add_odd]

theorem joint_commutator_injective (hp : IsIdempotentElem p) :
    Function.Injective (fun x => (even p x, p * x - x * p)) := by
  intro x y he
  exact (reconstruct hp x).symm.trans
    ((congrArg (fun w : A × A => w.1 + reflection p * w.2) he).trans (reconstruct hp y))

/-- An idempotent observation can recover the whole input iff the cut is central. -/
theorem even_injective_iff (hp : IsIdempotentElem p) :
    Function.Injective (even p) ↔ ∀ x : A, Commute p x := by
  have fix (x : A) : even p x = x ↔ Commute p x := by
    rw [← LinearMap.IsIdempotentElem.mem_range_iff (even_idempotent hp), mem_even_iff hp]
    rfl
  constructor
  · intro hinj x
    exact (fix x).mp (hinj (DFunLike.congr_fun (even_idempotent hp).eq x))
  · intro h x y he
    exact ((fix x).mpr (h x)).symm.trans (he.trans ((fix y).mpr (h y)))

/-- Postprocessing the observed value cannot distinguish any additional points. -/
theorem no_postprocessing {B : Type*} (hp : IsIdempotentElem p)
    {x : A} (hx : ¬ Commute p x) (g : A → B) :
    ¬ Function.Injective (fun y => (even p y, g (even p y))) := by
  intro h
  apply hx
  apply (even_injective_iff hp).mp _ x
  exact fun _ _ he => h (Prod.ext he (congrArg g he))

/-- Failure to preserve multiplication is an ordered product of commutators.
It is independent of the vanishing idempotency defect of the observation. -/
theorem product_error (hp : IsIdempotentElem p) (x y : A) :
    even p (x*y) - even p x * even p y =
      -((p*x-x*p) * (p*y-y*p)) := by
  simp only [even_apply]
  noncomm_ring [hp.eq, idempotent_mul_nested p hp.eq]

/-- Concrete counterexample in every nonzero matrix coefficient ring. -/
theorem lost_with_zero_defect (R : Type*) [Ring R] [Nontrivial R] :
    ∃ P X : Matrix (Fin 2) (Fin 2) R, IsIdempotentElem P ∧
      defect (even P) = 0 ∧ even P X = even P 0 ∧ X ≠ 0 ∧ P * X ≠ X * P := by
  let P : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 0 1
  let X : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
  have hp : IsIdempotentElem P := by
    change P * P = P
    simp [P]
  have hx : P * X = X := by simp [P, X]
  have hy : X * P = 0 := by simp [P, X]
  have hn : X ≠ 0 := by
    intro h
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
    simp [X] at e
  exact ⟨P, X, hp, (defect_eq_zero_iff _).mpr (even_idempotent hp),
    (same_observation_iff hp _ _).mpr (by simp [hx, hy]), hn, by rwa [hx, hy]⟩

end InfoGeometry.Core.PeirceObservation
