/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Geometry.RealMinkowskiCausalOrder
import InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
set_option autoImplicit false

/-!
# Three punctures on the real celestial sphere and radial null cone

The existing `CelestialSphere` is the normalized two-sphere in a real
four-dimensional Lorentz slice.  The chart below explicitly identifies its
complement of the three marked directions with the real coordinate plane
minus `(0,0)` and `(1,0)`.  Infinity is the north-pole direction omitted by
the finite chart.  Both inverse laws are proved, without selecting witnesses.

The polynomial sphere is also identified with Mathlib's native Euclidean
metric sphere.  The projective-null map is the existing injective map into
`TwistorSpace Q55`.  Positive-time null vectors away from infinity have a
unique positive homogeneous chart scale.  The final radial theorem connects
this same chart with the causal-order owner's genuine null rays.

The ambient dimension is four; the celestial sphere has dimension two.
These are algebraic, metric, projective and causal statements.  No wave PDE,
loop monodromy, or equivalence of independent complex Segre factors with
real Lorentz spacetime is asserted.
-/

noncomputable section

namespace InfoGeometry.Twistor.RealPuncturedCelestialCone

open InfoGeometry.Canonical.RealPauliPfaffianKernel
open InfoGeometry.Canonical.RealCelestialPunctureLorentz
open InfoGeometry.Geometry.RealMinkowskiCausalOrder
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice

theorem chartDenominator_pos (u v : ℝ) : 0 < 1 + u ^ 2 + v ^ 2 := by
  positivity

/-- Time normalization of the existing homogeneous real null chart. -/
def celestialDirection (u v : ℝ) : CelestialSphere :=
  ⟨![2 * u / (1 + u ^ 2 + v ^ 2),
      2 * v / (1 + u ^ 2 + v ^ 2),
      (u ^ 2 + v ^ 2 - 1) / (1 + u ^ 2 + v ^ 2)], by
    have hd := ne_of_gt (chartDenominator_pos u v)
    simp [Fin.sum_univ_succ]
    field_simp [hd]
    ring⟩

def zeroPuncture : CelestialSphere := ⟨![0, 0, -1], by simp [Fin.sum_univ_succ]⟩

def onePuncture : CelestialSphere := ⟨![1, 0, 0], by simp [Fin.sum_univ_succ]⟩

def infinityPuncture : CelestialSphere := ⟨![0, 0, 1], by simp [Fin.sum_univ_succ]⟩

theorem zeroPuncture_ne_onePuncture : zeroPuncture ≠ onePuncture := by
  intro h
  have hx := congrArg (fun n : CelestialSphere => n.1 0) h
  norm_num [zeroPuncture, onePuncture] at hx

theorem zeroPuncture_ne_infinityPuncture : zeroPuncture ≠ infinityPuncture := by
  intro h
  have hz := congrArg (fun n : CelestialSphere => n.1 2) h
  norm_num [zeroPuncture, infinityPuncture] at hz

theorem onePuncture_ne_infinityPuncture : onePuncture ≠ infinityPuncture := by
  intro h
  have hx := congrArg (fun n : CelestialSphere => n.1 0) h
  norm_num [onePuncture, infinityPuncture] at hx

@[simp] theorem celestialDirection_zero : celestialDirection 0 0 = zeroPuncture := by
  apply Subtype.ext
  funext i
  fin_cases i <;> norm_num [celestialDirection, zeroPuncture]

@[simp] theorem celestialDirection_one : celestialDirection 1 0 = onePuncture := by
  apply Subtype.ext
  funext i
  fin_cases i <;> norm_num [celestialDirection, onePuncture]

theorem celestialDirection_ne_infinity (u v : ℝ) :
    celestialDirection u v ≠ infinityPuncture := by
  intro h
  have hz := congrArg (fun n : CelestialSphere => n.1 2) h
  have hd := ne_of_gt (chartDenominator_pos u v)
  change (u ^ 2 + v ^ 2 - 1) / (1 + u ^ 2 + v ^ 2) = 1 at hz
  have he := (div_eq_iff hd).mp hz
  linarith

/-- The explicit affine coordinates, used away from the north pole. -/
def chartInverse (n : CelestialSphere) : ℝ × ℝ :=
  (n.1 0 / (1 - n.1 2), n.1 1 / (1 - n.1 2))

theorem chartInverse_celestialDirection (u v : ℝ) :
    chartInverse (celestialDirection u v) = (u, v) := by
  have hd := ne_of_gt (chartDenominator_pos u v)
  have hz : 1 - (u ^ 2 + v ^ 2 - 1) / (1 + u ^ 2 + v ^ 2) =
      2 / (1 + u ^ 2 + v ^ 2) := by
    field_simp [hd]
    ring
  apply Prod.ext
  · change (2 * u / (1 + u ^ 2 + v ^ 2)) /
        (1 - (u ^ 2 + v ^ 2 - 1) / (1 + u ^ 2 + v ^ 2)) = u
    rw [hz]
    field_simp [hd]
  · change (2 * v / (1 + u ^ 2 + v ^ 2)) /
        (1 - (u ^ 2 + v ^ 2 - 1) / (1 + u ^ 2 + v ^ 2)) = v
    rw [hz]
    field_simp [hd]

theorem celestialDirection_injective :
    Function.Injective (fun p : ℝ × ℝ => celestialDirection p.1 p.2) := by
  intro p q h
  have hi := congrArg chartInverse h
  simpa only [chartInverse_celestialDirection] using hi

theorem eq_infinity_of_third_eq_one (n : CelestialSphere) (hz : n.1 2 = 1) :
    n = infinityPuncture := by
  have hs : (n.1 0) ^ 2 + (n.1 1) ^ 2 + (n.1 2) ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using n.2
  have hx : n.1 0 = 0 := by nlinarith [sq_nonneg (n.1 1)]
  have hy : n.1 1 = 0 := by nlinarith [sq_nonneg (n.1 0)]
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [infinityPuncture, hx, hy, hz]

theorem chartInverse_denominator_ne_zero (n : CelestialSphere)
    (hn : n ≠ infinityPuncture) : 1 - n.1 2 ≠ 0 := by
  intro h
  apply hn
  apply eq_infinity_of_third_eq_one
  linarith

theorem celestialDirection_chartInverse (n : CelestialSphere)
    (hn : n ≠ infinityPuncture) :
    celestialDirection (chartInverse n).1 (chartInverse n).2 = n := by
  have hk := chartInverse_denominator_ne_zero n hn
  have hs : (n.1 0) ^ 2 + (n.1 1) ^ 2 + (n.1 2) ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using n.2
  have hd : 1 + (n.1 0 / (1 - n.1 2)) ^ 2 + (n.1 1 / (1 - n.1 2)) ^ 2 =
      2 / (1 - n.1 2) := by
    field_simp [hk]
    nlinarith [hs]
  have hz : (n.1 0 / (1 - n.1 2)) ^ 2 + (n.1 1 / (1 - n.1 2)) ^ 2 - 1 =
      2 / (1 - n.1 2) - 2 := by linarith [hd]
  apply Subtype.ext
  funext i
  fin_cases i
  · change (2 * (n.1 0 / (1 - n.1 2))) /
        (1 + (n.1 0 / (1 - n.1 2)) ^ 2 + (n.1 1 / (1 - n.1 2)) ^ 2) = n.1 0
    rw [hd]
    field_simp [hk]
  · change (2 * (n.1 1 / (1 - n.1 2))) /
        (1 + (n.1 0 / (1 - n.1 2)) ^ 2 + (n.1 1 / (1 - n.1 2)) ^ 2) = n.1 1
    rw [hd]
    field_simp [hk]
  · change ((n.1 0 / (1 - n.1 2)) ^ 2 + (n.1 1 / (1 - n.1 2)) ^ 2 - 1) /
        (1 + (n.1 0 / (1 - n.1 2)) ^ 2 + (n.1 1 / (1 - n.1 2)) ^ 2) = n.1 2
    rw [hz, hd]
    field_simp [hk]
    ring

abbrev PuncturedPlane := {p : ℝ × ℝ // p ≠ (0, 0) ∧ p ≠ (1, 0)}

abbrev ThreePuncturedSphere :=
  {n : CelestialSphere // n ≠ zeroPuncture ∧ n ≠ onePuncture ∧ n ≠ infinityPuncture}

theorem puncturedPlane_nonempty : Nonempty PuncturedPlane :=
  ⟨⟨(0, 1), by norm_num⟩⟩

/-- An explicit equivalence with the actual sphere minus the three marked points. -/
def puncturedCelestialEquiv : PuncturedPlane ≃ ThreePuncturedSphere where
  toFun p := ⟨celestialDirection p.1.1 p.1.2, by
    refine ⟨?_, ?_, celestialDirection_ne_infinity _ _⟩
    · intro h
      exact p.2.1 (celestialDirection_injective (h.trans celestialDirection_zero.symm))
    · intro h
      exact p.2.2 (celestialDirection_injective (h.trans celestialDirection_one.symm))⟩
  invFun n := ⟨chartInverse n.1, by
    constructor
    · intro h
      have he := congrArg (fun p : ℝ × ℝ => celestialDirection p.1 p.2) h
      rw [celestialDirection_chartInverse n.1 n.2.2.2, celestialDirection_zero] at he
      exact n.2.1 he
    · intro h
      have he := congrArg (fun p : ℝ × ℝ => celestialDirection p.1 p.2) h
      rw [celestialDirection_chartInverse n.1 n.2.2.2, celestialDirection_one] at he
      exact n.2.2.1 he⟩
  left_inv p := Subtype.ext (chartInverse_celestialDirection p.1.1 p.1.2)
  right_inv n := Subtype.ext (celestialDirection_chartInverse n.1 n.2.2.2)

/-- Place the polynomial sphere in the native Euclidean normed carrier. -/
def euclideanDirection (n : CelestialSphere) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 n.1

theorem euclideanDirection_norm (n : CelestialSphere) : ‖euclideanDirection n‖ = 1 := by
  have hsq : ‖euclideanDirection n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact n.2
  nlinarith [norm_nonneg (euclideanDirection n)]

/-- The existing celestial sphere is an actual Euclidean metric unit sphere. -/
def euclideanSphereEquiv : CelestialSphere ≃
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun n := ⟨euclideanDirection n, by
    simpa only [Metric.mem_sphere, dist_zero_right] using euclideanDirection_norm n⟩
  invFun n := ⟨fun i => n.1 i, by
    have hn : ‖n.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using n.2
    simpa only [hn, one_pow] using (EuclideanSpace.real_norm_sq_eq n.1).symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (by apply PiLp.ext; intro i; rfl)

/-- The concrete real Pauli interval is the interval of the existing Lorentz slice. -/
theorem Q55_minkowskiSlice_eq_intervalSq (X : Fin 4 → ℝ) :
    Q55 (minkowskiSlice (X 0, ![X 1, X 2, X 3])) =
      intervalSq (X 0) (X 1) (X 2) (X 3) := by
  rw [Q55_minkowskiSlice]
  simp [Fin.sum_univ_succ, intervalSq]
  ring

/-- Distinct affine coordinates remain distinct in the native projective null space. -/
theorem celestialNullPoint_chart_injective :
    Function.Injective (fun p : ℝ × ℝ =>
      celestialNullPoint (celestialDirection p.1 p.2)) :=
  celestialNullPoint_injective.comp celestialDirection_injective

theorem future_null_chart_denominator_pos (X : Fin 4 → ℝ) (ht : 0 < X 0)
    (hq : intervalSq (X 0) (X 1) (X 2) (X 3) = 0) (hn : X 0 ≠ X 3) :
    0 < X 0 - X 3 := by
  have hbound : |X 3| ≤ X 0 := by
    apply (sq_le_sq₀ (abs_nonneg _) (le_of_lt ht)).1
    rw [sq_abs]
    unfold intervalSq at hq
    nlinarith [sq_nonneg (X 1), sq_nonneg (X 2)]
  exact sub_pos.mpr (lt_of_le_of_ne ((le_abs_self _).trans hbound) hn.symm)

/-- Explicit homogeneous chart reconstruction, away from the omitted ray. -/
theorem null_chart_reconstruction (X : Fin 4 → ℝ)
    (hq : intervalSq (X 0) (X 1) (X 2) (X 3) = 0) (hk : X 0 - X 3 ≠ 0) :
    X = ((X 0 - X 3) / 2) •
      celestialLift (X 1 / (X 0 - X 3)) (X 2 / (X 0 - X 3)) := by
  unfold intervalSq at hq
  have hd : 1 + (X 1 / (X 0 - X 3)) ^ 2 + (X 2 / (X 0 - X 3)) ^ 2 =
      2 * X 0 / (X 0 - X 3) := by
    field_simp [hk]
    nlinarith [hq]
  have hz : (X 1 / (X 0 - X 3)) ^ 2 + (X 2 / (X 0 - X 3)) ^ 2 - 1 =
      2 * X 3 / (X 0 - X 3) := by
    field_simp [hk]
    nlinarith [hq]
  funext i
  fin_cases i
  · change X 0 = ((X 0 - X 3) / 2) *
        (1 + (X 1 / (X 0 - X 3)) ^ 2 + (X 2 / (X 0 - X 3)) ^ 2)
    rw [hd]
    field_simp [hk]
  · change X 1 = ((X 0 - X 3) / 2) * (2 * (X 1 / (X 0 - X 3)))
    field_simp [hk]
  · change X 2 = ((X 0 - X 3) / 2) * (2 * (X 2 / (X 0 - X 3)))
    field_simp [hk]
  · change X 3 = ((X 0 - X 3) / 2) *
        ((X 1 / (X 0 - X 3)) ^ 2 + (X 2 / (X 0 - X 3)) ^ 2 - 1)
    rw [hz]
    field_simp [hk]

/-- A future null vector away from infinity has unique positive real chart data. -/
theorem future_null_chart_unique (X : Fin 4 → ℝ) (ht : 0 < X 0)
    (hq : intervalSq (X 0) (X 1) (X 2) (X 3) = 0) (hn : X 0 ≠ X 3) :
    ∃! p : ℝ × (ℝ × ℝ), 0 < p.1 ∧ X = p.1 • celestialLift p.2.1 p.2.2 := by
  have hp := future_null_chart_denominator_pos X ht hq hn
  have hk := ne_of_gt hp
  refine ⟨((X 0 - X 3) / 2, (X 1 / (X 0 - X 3), X 2 / (X 0 - X 3))),
    ⟨by linarith, null_chart_reconstruction X hq hk⟩, ?_⟩
  rintro ⟨a, u, v⟩ ⟨_, hrep⟩
  have ht' : X 0 = a * (1 + u ^ 2 + v ^ 2) := congrFun hrep 0
  have hx' : X 1 = a * (2 * u) := congrFun hrep 1
  have hy' : X 2 = a * (2 * v) := congrFun hrep 2
  have hz' : X 3 = a * (u ^ 2 + v ^ 2 - 1) := congrFun hrep 3
  have ha : a = (X 0 - X 3) / 2 := by nlinarith [ht', hz']
  have hu : u = X 1 / (X 0 - X 3) := by
    apply (eq_div_iff hk).2
    rw [ha] at hx'
    nlinarith [hx']
  have hv : v = X 2 / (X 0 - X 3) := by
    apply (eq_div_iff hk).2
    rw [ha] at hy'
    nlinarith [hy']
  exact Prod.ext ha (Prod.ext hu hv)

/-- The homogeneous puncture chart lies on the same radial null generators. -/
theorem celestialLift_eq_futureRay (u v : ℝ) :
    celestialLift u v =
      futureRay (1 + u ^ 2 + v ^ 2) (euclideanDirection (celestialDirection u v)) := by
  have hd := ne_of_gt (chartDenominator_pos u v)
  funext i
  fin_cases i <;>
    simp [celestialLift, futureRay, euclideanDirection, celestialDirection] <;>
    field_simp [hd]

/-- Positive radius and a punctured angular direction give distinct cone points. -/
theorem positive_radial_parameterization_injective :
    Function.Injective (fun p : {r : ℝ // 0 < r} × ThreePuncturedSphere =>
      futureRay p.1.1 (euclideanDirection p.2.1)) := by
  intro p q h
  have hr : p.1.1 = q.1.1 := congrFun h 0
  have hp : p.1 = q.1 := Subtype.ext hr
  have hr0 : p.1.1 ≠ 0 := ne_of_gt p.1.2
  have hn : p.2.1 = q.2.1 := by
    apply Subtype.ext
    funext i
    have hi := congrFun h i.succ
    have hi' : p.1.1 * p.2.1.1 i = q.1.1 * q.2.1.1 i := by
      fin_cases i <;> simpa [futureRay, euclideanDirection] using hi
    rw [← hr] at hi'
    exact mul_left_cancel₀ hr0 hi'
  exact Prod.ext hp (Subtype.ext hn)

end InfoGeometry.Twistor.RealPuncturedCelestialCone

end
