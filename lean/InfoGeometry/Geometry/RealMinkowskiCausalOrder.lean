/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.RealCelestialPunctureLorentz
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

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

/-- Positive-time, nonzero null vectors are the punctured future null cone. -/
def FutureNull (X : Fin 4 → ℝ) : Prop :=
  0 < X 0 ∧ intervalSq (X 0) (X 1) (X 2) (X 3) = 0

/-- Normalized celestial direction of a positive-time four-vector. -/
def futureNullDirection (X : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / X 0) • spatialPart X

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

/-- The direction extracted from a future null vector has unit Euclidean norm. -/
theorem futureNullDirection_norm {X : Fin 4 → ℝ} (hX : FutureNull X) :
    ‖futureNullDirection X‖ = 1 := by
  rcases hX with ⟨ht, hnull⟩
  have hnormsq : ‖spatialPart X‖ ^ 2 = (X 0) ^ 2 := by
    rw [intervalSq_eq_time_sq_sub_spatial_norm_sq] at hnull
    nlinarith
  have hnorm : ‖spatialPart X‖ = X 0 := by
    nlinarith [norm_nonneg (spatialPart X)]
  rw [futureNullDirection, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr ht), hnorm]
  field_simp [ht.ne']

/-- Every positive-time null four-vector is exactly its radius times its
normalized unit celestial direction. -/
theorem futureNull_eq_futureRay {X : Fin 4 → ℝ} (hX : FutureNull X) :
    X = futureRay (X 0) (futureNullDirection X) := by
  rcases hX with ⟨ht, hnull⟩
  apply eq_of_time_spatialPart_eq
  · simp [futureRay]
  · rw [futureRay_spatialPart, futureNullDirection, smul_smul]
    have hscale : X 0 * (1 / X 0) = 1 := by
      field_simp [ht.ne']
    rw [hscale, one_smul]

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

/-- Radial dilation acts by scalar multiplication on the whole null ray. -/
theorem futureRay_dilation (c r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    futureRay (c * r) n = c • futureRay r n := by
  funext i
  fin_cases i <;> simp [futureRay, Pi.smul_apply] <;> ring

/-- The direction induced by a linear spacetime map, after normalizing the
image of a unit future ray to unit time.  This is defined when the image time
coordinate is positive. -/
def lorentzDirection (L : Matrix (Fin 4) (Fin 4) ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / (L.mulVec (futureRay 1 n)) 0) • spatialPart (L.mulVec (futureRay 1 n))

/-- The radial scale of the image of the unit future ray in direction `n`.
It depends on both the transformation and the direction. -/
def lorentzRadialFactor (L : Matrix (Fin 4) (Fin 4) ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (L.mulVec (futureRay 1 n)) 0

/-- Decomposition of a transformed ray into its time scale and normalized
spatial direction. -/
theorem lorentz_mulVec_futureRay_eq_futureRay_radialFactor_direction
    (L : Matrix (Fin 4) (Fin 4) ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hscale : lorentzRadialFactor L n ≠ 0) :
    L.mulVec (futureRay 1 n) =
      futureRay (lorentzRadialFactor L n) (lorentzDirection L n) := by
  apply eq_of_time_spatialPart_eq
  · simp [futureRay, lorentzRadialFactor]
  · rw [futureRay_spatialPart, lorentzDirection, smul_smul]
    rw [mul_comm]
    have h : 1 / (L.mulVec (futureRay 1 n)) 0 *
        lorentzRadialFactor L n = 1 := by
      change 1 / lorentzRadialFactor L n * lorentzRadialFactor L n = 1
      field_simp [hscale]
    rw [h, one_smul]

/-- Radial factors compose multiplicatively when the intermediate ray is
re-normalized by its positive time coordinate. -/
theorem lorentzRadialFactor_mul
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hA : lorentzRadialFactor A n ≠ 0) :
    lorentzRadialFactor (B * A) n =
      lorentzRadialFactor B (lorentzDirection A n) * lorentzRadialFactor A n := by
  have hdecomp := lorentz_mulVec_futureRay_eq_futureRay_radialFactor_direction A n hA
  have hscaled := congrArg (fun v : Fin 4 → ℝ => (B.mulVec v) 0) hdecomp
  have hscale1 : lorentzRadialFactor A n * 1 = lorentzRadialFactor A n := by ring
  change ((B * A).mulVec (futureRay 1 n)) 0 =
    (B.mulVec (futureRay 1 (lorentzDirection A n))) 0 *
      (A.mulVec (futureRay 1 n)) 0
  calc
    ((B * A).mulVec (futureRay 1 n)) 0 =
        (B.mulVec (A.mulVec (futureRay 1 n))) 0 := by
          rw [Matrix.mulVec_mulVec]
    _ = (B.mulVec (futureRay (lorentzRadialFactor A n)
          (lorentzDirection A n))) 0 :=
            congrArg (fun v : Fin 4 → ℝ => (B.mulVec v) 0) hdecomp
    _ = (B.mulVec (futureRay 1 (lorentzDirection A n))) 0 *
          lorentzRadialFactor A n := by
            rw [← hscale1, futureRay_dilation, Matrix.mulVec_smul]
            simp [Pi.smul_apply, mul_comm]

/-- Normalized spatial directions compose under matrix composition whenever
the two successive image-time factors are nonzero.  The order follows the
action on column vectors: `B * A` applies `A` first, then `B`. -/
theorem lorentzDirection_mul
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hA : lorentzRadialFactor A n ≠ 0)
    (hB : lorentzRadialFactor B (lorentzDirection A n) ≠ 0) :
    lorentzDirection (B * A) n =
      lorentzDirection B (lorentzDirection A n) := by
  let a := lorentzRadialFactor A n
  let b := lorentzRadialFactor B (lorentzDirection A n)
  let c := lorentzRadialFactor (B * A) n
  have ha : a ≠ 0 := hA
  have hb : b ≠ 0 := hB
  have hfactor := lorentzRadialFactor_mul A B n hA
  have hc : c ≠ 0 := by
    dsimp [c, a, b] at hfactor ⊢
    rw [hfactor]
    exact mul_ne_zero hB hA
  have hdecompA := lorentz_mulVec_futureRay_eq_futureRay_radialFactor_direction A n ha
  have hdecompB := lorentz_mulVec_futureRay_eq_futureRay_radialFactor_direction
    B (lorentzDirection A n) hb
  have hdecompC := lorentz_mulVec_futureRay_eq_futureRay_radialFactor_direction
    (B * A) n hc
  have hradA : futureRay a (lorentzDirection A n) =
      a • futureRay 1 (lorentzDirection A n) := by
    simpa using futureRay_dilation a 1 (lorentzDirection A n)
  have hsame : futureRay c (lorentzDirection (B * A) n) =
      futureRay c (lorentzDirection B (lorentzDirection A n)) := by
    calc
      futureRay c (lorentzDirection (B * A) n) =
          (B * A).mulVec (futureRay 1 n) := hdecompC.symm
      _ = B.mulVec (A.mulVec (futureRay 1 n)) := by
        rw [Matrix.mulVec_mulVec]
      _ = B.mulVec (futureRay a (lorentzDirection A n)) := by
        rw [hdecompA]
      _ = a • B.mulVec (futureRay 1 (lorentzDirection A n)) := by
        rw [hradA, Matrix.mulVec_smul]
      _ = a • futureRay b (lorentzDirection B (lorentzDirection A n)) := by
        rw [hdecompB]
      _ = futureRay (a * b) (lorentzDirection B (lorentzDirection A n)) := by
        rw [futureRay_dilation]
      _ = futureRay c (lorentzDirection B (lorentzDirection A n)) := by
        congr 1
        dsimp [c, a, b] at hfactor ⊢
        rw [hfactor]
        exact mul_comm _ _
  ext i
  have hcoord := congrArg (fun x : Fin 4 → ℝ => x i.succ) hsame
  dsimp [c] at hc
  fin_cases i <;> simp [futureRay] at hcoord <;> exact hcoord.resolve_right hc

/-- The logarithm of the positive radial factor is an additive cocycle along
composed transformations. -/
theorem realLog_lorentzRadialFactor_mul
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hA : 0 < lorentzRadialFactor A n)
    (hB : 0 < lorentzRadialFactor B (lorentzDirection A n)) :
    Real.log (lorentzRadialFactor (B * A) n) =
      Real.log (lorentzRadialFactor A n) +
        Real.log (lorentzRadialFactor B (lorentzDirection A n)) := by
  rw [lorentzRadialFactor_mul A B n (ne_of_gt hA), Real.log_mul
    (ne_of_gt hB) (ne_of_gt hA)]
  exact add_comm _ _

/-- A nonnegative radial dilation scales the spatial radius by exactly `c`. -/
theorem futureRay_radius_dilation (c r : ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ‖spatialPart (futureRay (c * r) n)‖ = c * r := by
  rw [futureRay_radius (c * r) n hn (mul_nonneg hc hr)]

/-- Every positive radial parameter can be normalized to unit radius by the
reciprocal dilation; this is an exact geometric rescaling identity. -/
theorem futureRay_normalized_radius (r : ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (hr : 0 < r) :
    ‖spatialPart (futureRay ((1 / r) * r) n)‖ = 1 := by
  rw [futureRay_radius_dilation (1 / r) r n hn (le_of_lt (one_div_pos.mpr hr))
    (le_of_lt hr)]
  field_simp

theorem pastRay_radius (r : ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (hr : 0 ≤ r) : ‖spatialPart (pastRay r n)‖ = r := by
  rw [pastRay_spatialPart_norm r n hn, abs_of_nonneg hr]

theorem futureRay_intervalSq (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    intervalSq (futureRay r n 0) (futureRay r n 1)
      (futureRay r n 2) (futureRay r n 3) = 0 := by
  rw [intervalSq_eq_time_sq_sub_spatial_norm_sq, futureRay_spatialPart_norm r n hn]
  simp [futureRay, sq_abs]

/-- Normalizing the direction of a positive-radius unit ray recovers its
original celestial direction. -/
theorem futureNullDirection_futureRay {r : ℝ} (hr : 0 < r)
    (n : EuclideanSpace ℝ (Fin 3)) :
    futureNullDirection (futureRay r n) = n := by
  change (1 / r) • spatialPart (futureRay r n) = n
  rw [futureRay_spatialPart, smul_smul]
  have hr' : r ≠ 0 := ne_of_gt hr
  rw [one_div_mul_cancel hr', one_smul]

/-- Polar coordinates identify the positive-time null cone with positive
radius times the unit celestial sphere. The carrier is the punctured future
null cone, not the apex and not a projective completion. -/
def futureNullPolarEquiv :
    {X : Fin 4 → ℝ // FutureNull X} ≃
      {r : ℝ // 0 < r} × {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1} where
  toFun X :=
    (⟨X.1 0, X.2.1⟩,
      ⟨futureNullDirection X.1, futureNullDirection_norm X.2⟩)
  invFun p :=
    ⟨futureRay p.1.1 p.2.1,
      ⟨p.1.2, futureRay_intervalSq p.1.1 p.2.1 p.2.2⟩⟩
  left_inv X := by
    apply Subtype.ext
    exact (futureNull_eq_futureRay X.2).symm
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      exact futureNullDirection_futureRay p.1.2 p.2.1

/-- Existential form of the polar-coordinate characterization of the
punctured future null cone. -/
theorem futureNull_iff_positiveRayDecomposition (X : Fin 4 → ℝ) :
    FutureNull X ↔ ∃ r : ℝ, 0 < r ∧ ∃ n : EuclideanSpace ℝ (Fin 3),
      ‖n‖ = 1 ∧ X = futureRay r n := by
  constructor
  · intro hX
    refine ⟨X 0, hX.1, futureNullDirection X, futureNullDirection_norm hX,
      futureNull_eq_futureRay hX⟩
  · rintro ⟨r, hr, n, hn, rfl⟩
    exact ⟨hr, futureRay_intervalSq r n hn⟩

/-- Positive rescaling of a punctured future-null vector leaves its celestial
direction unchanged. The carrier condition includes the needed positive-time
hypothesis. -/
theorem futureNullDirection_smul_pos {c : ℝ} (hc : 0 < c)
    {X : Fin 4 → ℝ} (hX : FutureNull X) :
    futureNullDirection (c • X) = futureNullDirection X := by
  calc
    futureNullDirection (c • X) =
        futureNullDirection (c • futureRay (X 0) (futureNullDirection X)) :=
      congrArg futureNullDirection
        (congrArg (fun z : Fin 4 → ℝ => c • z) (futureNull_eq_futureRay hX))
    _ = futureNullDirection (futureRay (c * X 0) (futureNullDirection X)) := by
      rw [← futureRay_dilation]
    _ = futureNullDirection X := by
      rw [futureNullDirection_futureRay (mul_pos hc hX.1)]

/-- Two points of the punctured future null cone represent the same positive
celestial ray exactly when one is a positive scalar multiple of the other. -/
def futureNullPositiveRayRel (X Y : {x : Fin 4 → ℝ // FutureNull x}) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Y.1 = c • X.1

def futureNullPositiveRaySetoid : Setoid {X : Fin 4 → ℝ // FutureNull X} where
  r := futureNullPositiveRayRel
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro X
      exact ⟨1, by norm_num, by simp⟩
    · intro X Y h
      obtain ⟨c, hc, hXY⟩ := h
      refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
      rw [hXY, smul_smul]
      simp [hc.ne']
    · intro X Y Z hXY hYZ
      obtain ⟨a, ha, hXY⟩ := hXY
      obtain ⟨b, hb, hYZ⟩ := hYZ
      refine ⟨b * a, mul_pos hb ha, ?_⟩
      rw [hYZ, hXY, smul_smul]

/-- The projective celestial carrier is the quotient of the punctured future
null cone by positive radial rescaling. -/
local notation "FutureCelestialRay" => Quotient futureNullPositiveRaySetoid

/-- Direction map on the projective ray quotient. -/
noncomputable def futureCelestialDirectionQuotientMap :
    FutureCelestialRay → {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1} :=
  Quotient.lift
    (fun X => ⟨futureNullDirection X.1, futureNullDirection_norm X.2⟩)
    (by
      intro X Y hXY
      change futureNullPositiveRayRel X Y at hXY
      dsimp [futureNullPositiveRayRel] at hXY
      obtain ⟨c, hc, hXY⟩ := hXY
      have hdir := congrArg futureNullDirection hXY
      apply Subtype.ext
      calc
        futureNullDirection X.1 = futureNullDirection (c • X.1) :=
          (futureNullDirection_smul_pos hc X.2).symm
        _ = futureNullDirection Y.1 := hdir.symm)

/-- Canonical representative of a unit celestial direction, at unit radius. -/
noncomputable def futureCelestialRayOfDirection
    (n : {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}) : FutureCelestialRay :=
  Quotient.mk futureNullPositiveRaySetoid
    ⟨futureRay 1 n.1,
      ⟨by norm_num [futureRay], futureRay_intervalSq 1 n.1 n.2⟩⟩

/-- The canonical equivalence from positive future-null rays modulo scale to
the Euclidean unit sphere of spatial directions. -/
noncomputable def futureCelestialRayEquivUnitSphere :
    FutureCelestialRay ≃ {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1} where
  toFun := futureCelestialDirectionQuotientMap
  invFun := futureCelestialRayOfDirection
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro X
    change futureCelestialRayOfDirection
        ⟨futureNullDirection X.1, futureNullDirection_norm X.2⟩ =
      Quotient.mk futureNullPositiveRaySetoid X
    apply Quotient.sound
    change ∃ c : ℝ, 0 < c ∧
      X.1 = c • futureRay 1 (futureNullDirection X.1)
    refine ⟨X.1 0, X.2.1, ?_⟩
    calc
      X.1 = futureRay (X.1 0) (futureNullDirection X.1) :=
        futureNull_eq_futureRay X.2
      _ = (X.1 0) • futureRay 1 (futureNullDirection X.1) := by
        simpa using futureRay_dilation (X.1 0) 1 (futureNullDirection X.1)
  right_inv := by
    intro n
    apply Subtype.ext
    exact futureNullDirection_futureRay (by norm_num [futureRay]) n.1

/-- Radial dilation preserves the null-cone equation, including contractions. -/
theorem futureRay_intervalSq_dilation (c r : ℝ) (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) :
    intervalSq (futureRay (c * r) n 0) (futureRay (c * r) n 1)
      (futureRay (c * r) n 2) (futureRay (c * r) n 3) = 0 :=
  futureRay_intervalSq (c * r) n hn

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

/-- Non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem minkowskiMatrix4_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_four] at h01

end InfoGeometry.Geometry.RealMinkowskiCausalOrder

end
