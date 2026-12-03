/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.RealCelestialPunctureLorentz
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Real Minkowski causal order and radial null wavefronts

The carrier is the native real vector space `Fin 4 → ℝ`, in coordinate order
`(t,x,y,z)`.  Its interval is the existing signed Pauli/Pfaffian interval.
The spatial projection lands in the native Euclidean space, so its norm is
the square root of the sum of three squares.

The future cone defines an explicit native `PartialOrder` value.  It is not
installed as a global instance competing with the pointwise order.  The two
puncture Lorentz matrices preserve this causal order.  Time reflection
reverses it while retaining each spatial angular direction.

The radial-ray theorems describe null-wavefront kinematics: their radius is
the absolute value of the parameter, and a fixed-angle displacement is null.
No wave differential equation or propagation law is asserted here.
-/

noncomputable section

namespace InfoGeometry.Geometry.RealMinkowskiCausalOrder

open scoped Matrix
open InfoGeometry.Canonical.RealPauliPfaffianKernel
open InfoGeometry.Canonical.RealCelestialPunctureLorentz

/-- Spatial projection with the native Euclidean, rather than supremum, norm. -/
def spatialPart : (Fin 4 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun X := WithLp.toLp 2 ![X 1, X 2, X 3]
  map_add' X Y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  map_smul' c X := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

@[simp]
theorem spatialPart_apply (X : Fin 4 → ℝ) (i : Fin 3) :
    spatialPart X i = X i.succ := by
  fin_cases i <;> rfl

theorem spatialPart_norm_sq (X : Fin 4 → ℝ) :
    ‖spatialPart X‖ ^ 2 = (X 1) ^ 2 + (X 2) ^ 2 + (X 3) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ, add_assoc]

theorem intervalSq_eq_time_sq_sub_spatial_norm_sq (X : Fin 4 → ℝ) :
    intervalSq (X 0) (X 1) (X 2) (X 3) = (X 0) ^ 2 - ‖spatialPart X‖ ^ 2 := by
  rw [spatialPart_norm_sq]
  simp only [intervalSq]
  ring

theorem eq_of_time_spatialPart_eq {X Y : Fin 4 → ℝ}
    (ht : X 0 = Y 0) (hs : spatialPart X = spatialPart Y) : X = Y := by
  funext i
  fin_cases i
  · exact ht
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hs
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hs
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hs

/-- The closed future causal cone of the existing signed real interval. -/
def FutureCausal (X : Fin 4 → ℝ) : Prop :=
  0 ≤ X 0 ∧ 0 ≤ intervalSq (X 0) (X 1) (X 2) (X 3)

/-- Causal comparison is membership of the displacement in the future cone. -/
def CausalLE (X Y : Fin 4 → ℝ) : Prop := FutureCausal (Y - X)

theorem futureCausal_iff_norm_le (X : Fin 4 → ℝ) :
    FutureCausal X ↔ ‖spatialPart X‖ ≤ X 0 := by
  constructor
  · rintro ⟨ht, hq⟩
    apply (sq_le_sq₀ (norm_nonneg _) ht).1
    rw [intervalSq_eq_time_sq_sub_spatial_norm_sq] at hq
    linarith
  · intro h
    have ht : 0 ≤ X 0 := (norm_nonneg _).trans h
    refine ⟨ht, ?_⟩
    rw [intervalSq_eq_time_sq_sub_spatial_norm_sq]
    exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) ht).2 h)

theorem causalLE_iff_norm_sub_le (X Y : Fin 4 → ℝ) :
    CausalLE X Y ↔ ‖spatialPart Y - spatialPart X‖ ≤ Y 0 - X 0 := by
  change FutureCausal (Y - X) ↔ _
  rw [futureCausal_iff_norm_le, map_sub]
  rfl

theorem futureCausal_zero : FutureCausal 0 := by
  rw [futureCausal_iff_norm_le]
  simp

theorem futureCausal_add {X Y : Fin 4 → ℝ}
    (hX : FutureCausal X) (hY : FutureCausal Y) : FutureCausal (X + Y) := by
  rw [futureCausal_iff_norm_le] at hX hY ⊢
  calc
    ‖spatialPart (X + Y)‖ = ‖spatialPart X + spatialPart Y‖ := by rw [map_add]
    _ ≤ ‖spatialPart X‖ + ‖spatialPart Y‖ := norm_add_le _ _
    _ ≤ (X + Y) 0 := add_le_add hX hY

theorem causalLE_refl (X : Fin 4 → ℝ) : CausalLE X X := by
  simpa [CausalLE] using futureCausal_zero

theorem causalLE_trans {X Y Z : Fin 4 → ℝ}
    (hXY : CausalLE X Y) (hYZ : CausalLE Y Z) : CausalLE X Z := by
  have hsum : FutureCausal ((Z - Y) + (Y - X)) := futureCausal_add hYZ hXY
  have hvec : (Z - Y) + (Y - X) = Z - X := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  change FutureCausal (Z - X)
  simpa only [hvec] using hsum

theorem causalLE_antisymm {X Y : Fin 4 → ℝ}
    (hXY : CausalLE X Y) (hYX : CausalLE Y X) : X = Y := by
  have htXY : 0 ≤ Y 0 - X 0 := hXY.1
  have htYX : 0 ≤ X 0 - Y 0 := hYX.1
  have ht : X 0 = Y 0 := by linarith
  have hn := (futureCausal_iff_norm_le (Y - X)).1 hXY
  have hnle : ‖spatialPart (Y - X)‖ ≤ 0 := by
    simpa only [Pi.sub_apply, ht, sub_self] using hn
  have hsp0 : spatialPart (Y - X) = 0 :=
    norm_eq_zero.mp (le_antisymm hnle (norm_nonneg _))
  have hsp : spatialPart Y = spatialPart X := by
    apply sub_eq_zero.mp
    simpa only [map_sub] using hsp0
  exact eq_of_time_spatialPart_eq ht hsp.symm

/-- A native causal partial order, deliberately kept as an explicit value. -/
@[instance_reducible]
def causalPartialOrder : PartialOrder (Fin 4 → ℝ) where
  le := CausalLE
  lt X Y := CausalLE X Y ∧ ¬ CausalLE Y X
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl := causalLE_refl
  le_trans _ _ _ := causalLE_trans
  le_antisymm _ _ := causalLE_antisymm

theorem causalPartialOrder_le_iff (X Y : Fin 4 → ℝ) :
    @LE.le (Fin 4 → ℝ) causalPartialOrder.toLE X Y ↔ CausalLE X Y := Iff.rfl

theorem futureCausal_abs_spatial_coord_le_time {X : Fin 4 → ℝ}
    (h : FutureCausal X) (i : Fin 3) : |X i.succ| ≤ X 0 := by
  have hc := PiLp.norm_apply_le (spatialPart X) i
  have ht := (futureCausal_iff_norm_le X).1 h
  simpa only [spatialPart_apply, Real.norm_eq_abs] using hc.trans ht

theorem futureCausal_spatial_coord_le_time {X : Fin 4 → ℝ}
    (h : FutureCausal X) (i : Fin 3) : X i.succ ≤ X 0 :=
  (le_abs_self _).trans (futureCausal_abs_spatial_coord_le_time h i)

theorem inversionLorentz_futureCausal {X : Fin 4 → ℝ}
    (h : FutureCausal X) : FutureCausal (inversionLorentz.mulVec X) := by
  refine ⟨?_, ?_⟩
  · simpa [inversionLorentz_mulVec] using h.1
  · rw [inversionLorentz_intervalSq]
    exact h.2

theorem exchangeLorentz_futureCausal {X : Fin 4 → ℝ}
    (h : FutureCausal X) : FutureCausal (exchangeLorentz.mulVec X) := by
  have hx : X 1 ≤ X 0 := by
    simpa using futureCausal_spatial_coord_le_time h (0 : Fin 3)
  have hz : X 3 ≤ X 0 := by
    simpa using futureCausal_spatial_coord_le_time h (2 : Fin 3)
  refine ⟨?_, ?_⟩
  · rw [exchangeLorentz_mulVec]
    change 0 ≤ (3 / 2) * X 0 - X 1 - (1 / 2) * X 3
    linarith
  · rw [exchangeLorentz_intervalSq]
    exact h.2

theorem inversionLorentz_mulVec_involutive : Function.Involutive inversionLorentz.mulVec := by
  intro X
  rw [Matrix.mulVec_mulVec, inversionLorentz_sq, Matrix.one_mulVec]

theorem exchangeLorentz_mulVec_involutive : Function.Involutive exchangeLorentz.mulVec := by
  intro X
  rw [Matrix.mulVec_mulVec, exchangeLorentz_sq, Matrix.one_mulVec]

theorem inversionLorentz_futureCausal_iff (X : Fin 4 → ℝ) :
    FutureCausal (inversionLorentz.mulVec X) ↔ FutureCausal X := by
  constructor
  · intro h
    simpa only [inversionLorentz_mulVec_involutive X] using inversionLorentz_futureCausal h
  · exact inversionLorentz_futureCausal

theorem exchangeLorentz_futureCausal_iff (X : Fin 4 → ℝ) :
    FutureCausal (exchangeLorentz.mulVec X) ↔ FutureCausal X := by
  constructor
  · intro h
    simpa only [exchangeLorentz_mulVec_involutive X] using exchangeLorentz_futureCausal h
  · exact exchangeLorentz_futureCausal

theorem inversionLorentz_causalLE_iff (X Y : Fin 4 → ℝ) :
    CausalLE (inversionLorentz.mulVec X) (inversionLorentz.mulVec Y) ↔ CausalLE X Y := by
  change FutureCausal (inversionLorentz.mulVec Y - inversionLorentz.mulVec X) ↔
    FutureCausal (Y - X)
  rw [← Matrix.mulVec_sub]
  exact inversionLorentz_futureCausal_iff (Y - X)

theorem exchangeLorentz_causalLE_iff (X Y : Fin 4 → ℝ) :
    CausalLE (exchangeLorentz.mulVec X) (exchangeLorentz.mulVec Y) ↔ CausalLE X Y := by
  change FutureCausal (exchangeLorentz.mulVec Y - exchangeLorentz.mulVec X) ↔
    FutureCausal (Y - X)
  rw [← Matrix.mulVec_sub]
  exact exchangeLorentz_futureCausal_iff (Y - X)

/-- Outgoing radial parameterization, with the time coordinate equal to the parameter. -/
def futureRay (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  ![r, r * n 0, r * n 1, r * n 2]

/-- Time reflection of the outgoing ray, retaining the same angular direction. -/
def pastRay (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  ![-r, r * n 0, r * n 1, r * n 2]

theorem futureRay_spatialPart (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    spatialPart (futureRay r n) = r • n := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem pastRay_spatialPart (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    spatialPart (pastRay r n) = r • n := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem futureRay_spatialPart_norm (r : ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) : ‖spatialPart (futureRay r n)‖ = |r| := by
  rw [futureRay_spatialPart, norm_smul, hn, mul_one, Real.norm_eq_abs]

theorem pastRay_spatialPart_norm (r : ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) : ‖spatialPart (pastRay r n)‖ = |r| := by
  rw [pastRay_spatialPart, norm_smul, hn, mul_one, Real.norm_eq_abs]

theorem futureRay_radius (r : ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (hr : 0 ≤ r) : ‖spatialPart (futureRay r n)‖ = r := by
  rw [futureRay_spatialPart_norm r n hn, abs_of_nonneg hr]

theorem pastRay_radius (r : ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (hr : 0 ≤ r) : ‖spatialPart (pastRay r n)‖ = r := by
  rw [pastRay_spatialPart_norm r n hn, abs_of_nonneg hr]

theorem futureRay_intervalSq (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    intervalSq (futureRay r n 0) (futureRay r n 1)
      (futureRay r n 2) (futureRay r n 3) = 0 := by
  rw [intervalSq_eq_time_sq_sub_spatial_norm_sq, futureRay_spatialPart_norm r n hn]
  simp [futureRay, sq_abs]

theorem pastRay_intervalSq (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    intervalSq (pastRay r n 0) (pastRay r n 1)
      (pastRay r n 2) (pastRay r n 3) = 0 := by
  rw [intervalSq_eq_time_sq_sub_spatial_norm_sq, pastRay_spatialPart_norm r n hn]
  simp [pastRay, sq_abs]

theorem futureRay_sub (r s : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    futureRay s n - futureRay r n = futureRay (s - r) n := by
  funext i
  fin_cases i <;> simp [futureRay] <;> ring

theorem pastRay_sub (r s : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    pastRay s n - pastRay r n = pastRay (s - r) n := by
  funext i
  fin_cases i <;> simp [pastRay] <;> ring

theorem futureRay_sub_intervalSq (r s : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    intervalSq ((futureRay s n - futureRay r n) 0) ((futureRay s n - futureRay r n) 1)
      ((futureRay s n - futureRay r n) 2) ((futureRay s n - futureRay r n) 3) = 0 := by
  rw [futureRay_sub]
  exact futureRay_intervalSq (s - r) n hn

theorem pastRay_sub_intervalSq (r s : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    intervalSq ((pastRay s n - pastRay r n) 0) ((pastRay s n - pastRay r n) 1)
      ((pastRay s n - pastRay r n) 2) ((pastRay s n - pastRay r n) 3) = 0 := by
  rw [pastRay_sub]
  exact pastRay_intervalSq (s - r) n hn

theorem futureRay_futureCausal_iff (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    FutureCausal (futureRay r n) ↔ 0 ≤ r := by
  unfold FutureCausal
  rw [futureRay_intervalSq r n hn]
  simp [futureRay]

theorem pastRay_futureCausal_iff (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    FutureCausal (pastRay r n) ↔ r ≤ 0 := by
  unfold FutureCausal
  rw [pastRay_intervalSq r n hn]
  simp [pastRay]

theorem futureRay_causalLE_iff (r s : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    CausalLE (futureRay r n) (futureRay s n) ↔ r ≤ s := by
  change FutureCausal (futureRay s n - futureRay r n) ↔ r ≤ s
  rw [futureRay_sub, futureRay_futureCausal_iff _ _ hn]
  exact sub_nonneg

theorem pastRay_causalLE_iff (r s : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    CausalLE (pastRay r n) (pastRay s n) ↔ s ≤ r := by
  change FutureCausal (pastRay s n - pastRay r n) ↔ s ≤ r
  rw [pastRay_sub, pastRay_futureCausal_iff _ _ hn]
  exact sub_nonpos

/-- Time reflection keeps the angular point and reverses the causal orientation. -/
def timeReflection : Matrix4 :=
  !![-1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem timeReflection_mulVec (X : Fin 4 → ℝ) :
    timeReflection.mulVec X = ![-X 0, X 1, X 2, X 3] := by
  funext i
  fin_cases i <;>
    simp [timeReflection, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem timeReflection_sq : timeReflection * timeReflection = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [timeReflection, Matrix.mul_apply, Fin.sum_univ_four]

theorem timeReflection_intervalSq (X : Fin 4 → ℝ) :
    intervalSq (timeReflection.mulVec X 0) (timeReflection.mulVec X 1)
      (timeReflection.mulVec X 2) (timeReflection.mulVec X 3) =
        intervalSq (X 0) (X 1) (X 2) (X 3) := by
  rw [timeReflection_mulVec]
  simp [intervalSq]

theorem timeReflection_spatialPart (X : Fin 4 → ℝ) :
    spatialPart (timeReflection.mulVec X) = spatialPart X := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [spatialPart, timeReflection_mulVec]

theorem timeReflection_futureRay (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    timeReflection.mulVec (futureRay r n) = pastRay r n := by
  rw [timeReflection_mulVec]
  funext i
  fin_cases i <;> simp [futureRay, pastRay]

theorem timeReflection_pastRay (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    timeReflection.mulVec (pastRay r n) = futureRay r n := by
  rw [timeReflection_mulVec]
  funext i
  fin_cases i <;> simp [futureRay, pastRay]

theorem timeReflection_futureCausal_iff_neg (X : Fin 4 → ℝ) :
    FutureCausal (timeReflection.mulVec X) ↔ FutureCausal (-X) := by
  rw [futureCausal_iff_norm_le, futureCausal_iff_norm_le,
    timeReflection_spatialPart, map_neg, norm_neg]
  simp [timeReflection_mulVec]

theorem timeReflection_causalLE_iff (X Y : Fin 4 → ℝ) :
    CausalLE (timeReflection.mulVec X) (timeReflection.mulVec Y) ↔ CausalLE Y X := by
  change FutureCausal (timeReflection.mulVec Y - timeReflection.mulVec X) ↔
    FutureCausal (X - Y)
  rw [← Matrix.mulVec_sub, timeReflection_futureCausal_iff_neg, neg_sub]

end InfoGeometry.Geometry.RealMinkowskiCausalOrder

end
