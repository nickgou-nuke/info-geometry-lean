/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.IncidenceTripleRatio
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Projective incidence coordinates

A pair of directed cycle products determines a point of the projective
line provided at least one cycle survives. Swapping the cycles and
normalizing by their sum both descend from invertible linear maps. This
keeps the boundary values distinct even when an affine denominator vanishes.
-/

namespace InfoGeometry.Geometry.IncidenceProjectiveCoordinate

open Matrix
open scoped BigOperators
open InfoGeometry.Geometry.IncidenceTripleRatio

variable {K : Type*} [Field K]

/-- A finite point in homogeneous coordinates. -/
def affine (t : K) : Projectivization K (K × K) :=
  Projectivization.mk K (t, (1 : K)) (by
    intro h
    exact one_ne_zero (congrArg Prod.snd h))

/-- The point with vanishing second coordinate. -/
def infinity (K : Type*) [Field K] : Projectivization K (K × K) :=
  Projectivization.mk K ((1 : K), (0 : K)) (by
    intro h
    exact one_ne_zero (congrArg Prod.fst h))

/-- The finite chart has a division-free membership criterion. -/
theorem mk_eq_affine_iff (v : K × K) (hv : v ≠ 0) (t : K) :
    Projectivization.mk K v hv = affine t ↔ v.1 = v.2 * t := by
  rw [affine, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have h₁ : a * t = v.1 := congrArg Prod.fst ha
    have h₂ : a * 1 = v.2 := congrArg Prod.snd ha
    rw [← h₁, ← h₂, mul_one]
  · intro h
    refine ⟨v.2, Prod.ext ?_ ?_⟩
    · exact h.symm
    · exact mul_one v.2

theorem mk_eq_infinity_iff (v : K × K) (hv : v ≠ 0) :
    Projectivization.mk K v hv = infinity K ↔ v.2 = 0 := by
  rw [infinity, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have h₂ : a * 0 = v.2 := congrArg Prod.snd ha
    exact h₂.symm.trans (mul_zero a)
  · intro h
    refine ⟨v.1, Prod.ext ?_ ?_⟩
    · exact mul_one v.1
    · exact (mul_zero v.1).trans h.symm

/-- The affine chart is faithful on the field. -/
theorem affine_injective : Function.Injective (affine (K := K)) := by
  intro s t h
  unfold affine at h
  have he := (mk_eq_affine_iff (s, (1 : K)) (by
    intro hz
    exact one_ne_zero (congrArg Prod.snd hz)) t).mp h
  simpa using he

theorem affine_ne_infinity (t : K) : affine t ≠ infinity K := by
  unfold affine
  intro he
  exact one_ne_zero ((mk_eq_infinity_iff _ _).mp he)

/-- The representatives are the ordered cycle weights. -/
def cyclePair (C : Matrix (Fin 3) (Fin 3) K) : K × K := (forward C, reverse C)

theorem cyclePair_ne_zero_iff (C : Matrix (Fin 3) (Fin 3) K) :
    cyclePair C ≠ 0 ↔ forward C ≠ 0 ∨ reverse C ≠ 0 := by
  constructor
  · intro h
    by_cases hf : forward C = 0
    · exact Or.inr (fun hb => h (Prod.ext hf hb))
    · exact Or.inl hf
  · rintro (hf | hb) h
    · exact hf (congrArg Prod.fst h)
    · exact hb (congrArg Prod.snd h)

/-- Keep both weights until after the projective quotient is formed. -/
def coordinate (C : Matrix (Fin 3) (Fin 3) K) (h : cyclePair C ≠ 0) :
    Projectivization K (K × K) :=
  Projectivization.mk K (cyclePair C) h

theorem coordinate_eq_affine (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) (hb : reverse C ≠ 0) :
    coordinate C h = affine (ratio C) := by
  exact (mk_eq_affine_iff _ h _).mpr (mul_div_cancel₀ (forward C) hb).symm

theorem coordinate_eq_zero_iff (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) :
    coordinate C h = affine 0 ↔ forward C = 0 := by
  rw [coordinate, mk_eq_affine_iff]
  change forward C = reverse C * 0 ↔ forward C = 0
  rw [mul_zero]

theorem coordinate_eq_infinity_iff (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) :
    coordinate C h = infinity K ↔ reverse C = 0 :=
  mk_eq_infinity_iff _ h

/-- The determinant detects the third puncture, including points outside
the original affine ratio chart. -/
theorem coordinate_eq_neg_one_iff (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) (hd : ∀ i, C i i = 0) :
    coordinate C h = affine (-1) ↔ C.det = 0 := by
  rw [coordinate, mk_eq_affine_iff, det_eq_cycles C hd]
  change forward C = reverse C * (-1) ↔ forward C + reverse C = 0
  rw [mul_neg_one, eq_neg_iff_add_eq_zero]

theorem cyclePair_rescale (C : Matrix (Fin 3) (Fin 3) K) (r c : Fin 3 → K) :
    cyclePair (diagonal r * C * diagonal c) =
      ((∏ i, r i) * (∏ i, c i)) • cyclePair C :=
  Prod.ext (rescale_cycles C r c).1 (rescale_cycles C r c).2

theorem cyclePair_rescale_ne_zero (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) (r c : Fin 3 → K) (hr : ∀ i, r i ≠ 0)
    (hc : ∀ i, c i ≠ 0) : cyclePair (diagonal r * C * diagonal c) ≠ 0 := by
  have hw : (∏ i, r i) * (∏ i, c i) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hr i))
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i))
  rw [cyclePair_rescale]
  exact smul_ne_zero hw h

/-- Gauge invariance also holds at infinity. -/
theorem coordinate_rescale (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) (r c : Fin 3 → K) (hr : ∀ i, r i ≠ 0)
    (hc : ∀ i, c i ≠ 0) :
    coordinate (diagonal r * C * diagonal c) (cyclePair_rescale_ne_zero C h r c hr hc) =
      coordinate C h := by
  unfold coordinate
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  exact ⟨(∏ i, r i) * (∏ i, c i), (cyclePair_rescale C r c).symm⟩

/-- Inversion as a projective map defined on the entire line. -/
def projectiveSwap : Projectivization K (K × K) → Projectivization K (K × K) :=
  Projectivization.map (LinearEquiv.prodComm K K K).toLinearMap
    (LinearEquiv.prodComm K K K).injective

theorem projectiveSwap_involutive : Function.Involutive (projectiveSwap (K := K)) := by
  intro p
  induction p using Projectivization.ind with
  | h v hv => rfl

theorem cyclePair_transpose (C : Matrix (Fin 3) (Fin 3) K) :
    cyclePair C.transpose = (cyclePair C).swap :=
  Prod.ext (transpose_cycles C).1 (transpose_cycles C).2

theorem cyclePair_transpose_ne_zero (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) : cyclePair C.transpose ≠ 0 := by
  rw [cyclePair_transpose]
  exact (LinearEquiv.prodComm K K K).map_ne_zero_iff.mpr h

theorem coordinate_transpose (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) :
    coordinate C.transpose (cyclePair_transpose_ne_zero C h) =
      projectiveSwap (coordinate C h) := by
  unfold coordinate projectiveSwap
  rw [Projectivization.map_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  exact ⟨1, (one_smul K _).trans (cyclePair_transpose C).symm⟩

@[simp] theorem projectiveSwap_zero : projectiveSwap (affine (0 : K)) = infinity K := rfl

@[simp] theorem projectiveSwap_infinity :
    projectiveSwap (infinity K) = affine (0 : K) := rfl

/-- The projective normalization chart comes from an invertible shear. -/
def sumChartLinearEquiv (K : Type*) [Field K] : (K × K) ≃ₗ[K] K × K where
  toFun v := (v.1, v.1 + v.2)
  invFun v := (v.1, v.2 - v.1)
  left_inv v := by
    apply Prod.ext
    · rfl
    · exact add_sub_cancel_left v.1 v.2
  right_inv v := by
    apply Prod.ext
    · rfl
    · exact add_sub_cancel v.1 v.2
  map_add' v w := by
    apply Prod.ext
    · rfl
    · exact add_add_add_comm v.1 w.1 v.2 w.2
  map_smul' a v := by
    apply Prod.ext
    · rfl
    · exact (mul_add a v.1 v.2).symm

@[simp] theorem sumChartLinearEquiv_apply (v : K × K) :
    sumChartLinearEquiv K v = (v.1, v.1 + v.2) := rfl

@[simp] theorem sumChartLinearEquiv_symm_apply (v : K × K) :
    (sumChartLinearEquiv K).symm v = (v.1, v.2 - v.1) := rfl

def sumChart : Projectivization K (K × K) → Projectivization K (K × K) :=
  Projectivization.map (sumChartLinearEquiv K).toLinearMap (sumChartLinearEquiv K).injective

theorem sumChart_injective : Function.Injective (sumChart (K := K)) :=
  Projectivization.map_injective (τ := RingHom.id K)
    (sumChartLinearEquiv K).toLinearMap (sumChartLinearEquiv K).injective

theorem sumCyclePair_ne_zero (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) : (forward C, forward C + reverse C) ≠ 0 :=
  (sumChartLinearEquiv K).map_ne_zero_iff.mpr h

theorem sumChart_coordinate (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) :
    sumChart (coordinate C h) =
      Projectivization.mk K (forward C, forward C + reverse C) (sumCyclePair_ne_zero C h) :=
  rfl

theorem sumChart_zero : sumChart (affine (0 : K)) = affine 0 := by
  unfold sumChart affine
  rw [Projectivization.map_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨1, ?_⟩
  rw [one_smul]
  change ((0 : K), (1 : K)) = (0, 0 + 1)
  rw [zero_add]

theorem sumChart_neg_one : sumChart (affine (-1 : K)) = infinity K := by
  rw [sumChart, affine, Projectivization.map_mk, mk_eq_infinity_iff]
  exact neg_add_cancel 1

theorem sumChart_infinity : sumChart (infinity K) = affine 1 := by
  rw [sumChart, infinity, Projectivization.map_mk, mk_eq_affine_iff]
  change (1 : K) = (1 + 0) * 1
  simp

theorem sumChart_affine (t : K) (ht : t + 1 ≠ 0) :
    sumChart (affine t) = affine (t / (t + 1)) := by
  rw [sumChart, affine, Projectivization.map_mk, mk_eq_affine_iff]
  exact (mul_div_cancel₀ t ht).symm

/-- On the new affine chart the old point at infinity maps to one. -/
theorem sumChart_coordinate_eq_affine (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) (hs : forward C + reverse C ≠ 0) :
    sumChart (coordinate C h) = affine (forward C / (forward C + reverse C)) := by
  rw [sumChart_coordinate, mk_eq_affine_iff]
  exact (mul_div_cancel₀ (forward C) hs).symm

theorem sumChart_coordinate_eq_infinity_iff (C : Matrix (Fin 3) (Fin 3) K)
    (h : cyclePair C ≠ 0) (hd : ∀ i, C i i = 0) :
    sumChart (coordinate C h) = infinity K ↔ C.det = 0 := by
  rw [← sumChart_neg_one, sumChart_injective.eq_iff, coordinate_eq_neg_one_iff C h hd]

end InfoGeometry.Geometry.IncidenceProjectiveCoordinate
