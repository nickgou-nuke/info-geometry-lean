/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Nuclear.AndreevKleinHawkingHorizonBridge
import InfoGeometry.Nuclear.MajoranaConstellationMultipoles

set_option autoImplicit false

/-!
# Goldstone shear, Cayley boundary, and the Majorana equator

This module proves coordinate statements with explicit carriers and maps:
the square-zero Drazin flow acts as a shear on a length-two Goldstone chain;
the real projective chart maps to the unit circle by a Cayley transform; and
the existing stereographic map sends that circle to the sphere's equator.
Self-conjugate Bogoliubov coefficients also give a unit-circle ratio. These are
maps to a common circle/equator; no identification of the two coefficient
systems with a physical RHB state is assumed here.
-/

namespace InfoGeometry.Nuclear.PenroseMajoranaBogoliubovEquator

open InfoGeometry.Nuclear.MajoranaConstellationMultipoles
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin

/-- The unit circle is expressed by the squared complex norm. -/
def OnUnitCircle (z : ℂ) : Prop := Complex.normSq z = 1

/-- The affine spinor coordinate `v/u`, defined in the chart `u ≠ 0`. -/
noncomputable def bogoliubovRatio (u v : ℂ) : ℂ := v / u

/-- The Cayley coordinate from the upper-half-plane chart to the disk chart. -/
noncomputable def cayleyBoundaryCoordinate (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

/-- A finite affine coordinate on the real projective line. -/
noncomputable def realProjectiveCoordinate (a b : ℝ) : ℝ := a / b

/-- Homogeneous-coordinate Cayley map on the real projective line. Its value
is unchanged when `(a,b)` is rescaled by a nonzero real. -/
noncomputable def realProjectiveCayley (a b : ℝ) : ℂ :=
  ((a : ℂ) - Complex.I * (b : ℂ)) / ((a : ℂ) + Complex.I * (b : ℂ))

/-- Rescaling homogeneous coordinates leaves the Cayley image unchanged. -/
theorem realProjectiveCayley_scale (a b scale : ℝ) (hscale : scale ≠ 0) :
    realProjectiveCayley (scale * a) (scale * b) = realProjectiveCayley a b := by
  unfold realProjectiveCayley
  push_cast
  field_simp [hscale]

/-- Every real projective point, including the point at infinity `(1:0)`,
maps to the unit circle. -/
theorem realProjectiveCayley_onUnitCircle (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    OnUnitCircle (realProjectiveCayley a b) := by
  have hden : (a : ℂ) + Complex.I * (b : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    have ha : a = 0 := by simpa using hre
    have hb : b = 0 := by simpa using him
    rcases hab with ha' | hb'
    · exact ha' ha
    · exact hb' hb
  have hdenSq : Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) ≠ 0 := by
    intro h
    exact hden (Complex.normSq_eq_zero.mp h)
  have hconj : star ((a : ℂ) + Complex.I * (b : ℂ)) =
      (a : ℂ) - Complex.I * (b : ℂ) := by
    simp
    ring
  have hnumSq : Complex.normSq ((a : ℂ) - Complex.I * (b : ℂ)) =
      Complex.normSq ((a : ℂ) + Complex.I * (b : ℂ)) := by
    rw [← hconj, Complex.star_def, Complex.normSq_conj]
  unfold OnUnitCircle realProjectiveCayley
  rw [Complex.normSq_div, hnumSq, div_self hdenSq]

/-- In the existing stereographic map, the equator is exactly the unit circle
in the complex coordinate. -/
theorem stereographic_equator_iff_unitCircle (z : ℂ) :
    stereoS2 z 2 = 0 ↔ OnUnitCircle z := by
  unfold stereoS2 OnUnitCircle
  have hden : 1 + Complex.normSq z ≠ 0 :=
    (InfoGeometry.Nuclear.MajoranaConstellationMultipoles.one_add_normSq_pos z).ne'
  constructor
  · intro h
    have h' := h
    field_simp [hden] at h'
    linarith
  · intro h
    rw [h]
    norm_num

/-- The stereographic north hemisphere is the open unit disk in its affine
complex coordinate. -/
theorem stereographic_northHemisphere_iff_unitDisk (z : ℂ) :
    0 < stereoS2 z 2 ↔ Complex.normSq z < 1 := by
  unfold stereoS2
  rw [div_pos_iff_of_pos_right
    (InfoGeometry.Nuclear.MajoranaConstellationMultipoles.one_add_normSq_pos z)]
  constructor <;> intro h <;> linarith

/-- The stereographic south hemisphere is the exterior of the closed unit disk. -/
theorem stereographic_southHemisphere_iff_outsideUnitDisk (z : ℂ) :
    stereoS2 z 2 < 0 ↔ 1 < Complex.normSq z := by
  unfold stereoS2
  rw [div_lt_iff₀
    (InfoGeometry.Nuclear.MajoranaConstellationMultipoles.one_add_normSq_pos z), zero_mul]
  constructor <;> intro h <;> linarith

/-- The homogeneous Cayley map takes the projective point at infinity to the
unit circle. -/
theorem projectiveInfinity_cayley_onUnitCircle :
    OnUnitCircle (realProjectiveCayley 1 0) :=
  realProjectiveCayley_onUnitCircle 1 0 (Or.inl (by norm_num))

/-- The homogeneous Cayley map agrees with the affine Cayley formula at `(r:1)`. -/
theorem realProjectiveCayley_affine (r : ℝ) :
    realProjectiveCayley r 1 = cayleyBoundaryCoordinate (r : ℂ) := by
  simp [realProjectiveCayley, cayleyBoundaryCoordinate]

/-- The projective ratio is on the unit circle precisely when the two spinor
coefficients have equal squared norm. -/
theorem bogoliubovRatio_onUnitCircle_iff_normSq_eq (u v : ℂ) (hu : u ≠ 0) :
    OnUnitCircle (bogoliubovRatio u v) ↔ Complex.normSq v = Complex.normSq u := by
  have hden : Complex.normSq u ≠ 0 := by
    intro h
    exact hu (Complex.normSq_eq_zero.mp h)
  unfold OnUnitCircle bogoliubovRatio
  rw [Complex.normSq_div]
  constructor
  · intro h
    field_simp [hden] at h
    linarith
  · intro h
    rw [h, div_self hden]

/-- A self-conjugate coefficient pair `(u, star u)` gives a unit-circle ratio. -/
theorem selfConjugate_bogoliubovRatio_onUnitCircle (u : ℂ) (hu : u ≠ 0) :
    OnUnitCircle (bogoliubovRatio u (star u)) := by
  apply (bogoliubovRatio_onUnitCircle_iff_normSq_eq u (star u) hu).2
  simp [Complex.normSq_conj]

/-- The self-conjugate Bogoliubov ratio lies on the equator of the existing
stereographic sphere map. -/
theorem selfConjugate_bogoliubovRatio_stereographic_equator (u : ℂ) (hu : u ≠ 0) :
    stereoS2 (bogoliubovRatio u (star u)) 2 = 0 :=
  (stereographic_equator_iff_unitCircle _).2
    (selfConjugate_bogoliubovRatio_onUnitCircle u hu)

/-- Difference of Cayley squared radii, with the pole excluded explicitly. -/
theorem cayley_normSq_sub_one (z : ℂ) (hz : z + Complex.I ≠ 0) :
    Complex.normSq (cayleyBoundaryCoordinate z) - 1 =
      (-4 * z.im) / Complex.normSq (z + Complex.I) := by
  have hden : Complex.normSq (z + Complex.I) ≠ 0 := by
    intro h
    exact hz (Complex.normSq_eq_zero.mp h)
  have hnum : Complex.normSq (z - Complex.I) - Complex.normSq (z + Complex.I) =
      -4 * z.im := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
      Complex.I_re, Complex.I_im]
    ring
  unfold cayleyBoundaryCoordinate
  rw [Complex.normSq_div]
  calc
    Complex.normSq (z - Complex.I) / Complex.normSq (z + Complex.I) - 1 =
        (Complex.normSq (z - Complex.I) - Complex.normSq (z + Complex.I)) /
          Complex.normSq (z + Complex.I) := by
            field_simp [hden]
    _ = (-4 * z.im) / Complex.normSq (z + Complex.I) := by rw [hnum]

/-- A finite Cayley image is on the unit circle exactly when its input lies on
the real axis. -/
theorem cayley_onUnitCircle_iff_im_eq_zero (z : ℂ) (hz : z + Complex.I ≠ 0) :
    OnUnitCircle (cayleyBoundaryCoordinate z) ↔ z.im = 0 := by
  have hformula := cayley_normSq_sub_one z hz
  have hden : Complex.normSq (z + Complex.I) ≠ 0 := by
    intro h
    exact hz (Complex.normSq_eq_zero.mp h)
  constructor
  · intro hcircle
    change Complex.normSq (cayleyBoundaryCoordinate z) = 1 at hcircle
    have hzero : (-4 * z.im) / Complex.normSq (z + Complex.I) = 0 := by
      calc
        (-4 * z.im) / Complex.normSq (z + Complex.I) =
            Complex.normSq (cayleyBoundaryCoordinate z) - 1 := hformula.symm
        _ = 0 := by rw [hcircle]; ring
    field_simp [hden] at hzero
    linarith
  · intro him
    have hzero : Complex.normSq (cayleyBoundaryCoordinate z) - 1 = 0 := by
      rw [hformula, him]
      simp
    exact sub_eq_zero.mp hzero

private lemma cayley_denominator_ne_zero_of_im_pos (z : ℂ) (hz : 0 < z.im) :
    z + Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

/-- The open upper half-plane maps into the open unit disk. -/
theorem cayley_upperHalfPlane_maps_into_unitDisk (z : ℂ) (hz : 0 < z.im) :
    Complex.normSq (cayleyBoundaryCoordinate z) < 1 := by
  have hzden := cayley_denominator_ne_zero_of_im_pos z hz
  have hden : 0 < Complex.normSq (z + Complex.I) := Complex.normSq_pos.mpr hzden
  have hformula := cayley_normSq_sub_one z hzden
  have hneg : (-4 * z.im) / Complex.normSq (z + Complex.I) < 0 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  have hlt : Complex.normSq (cayleyBoundaryCoordinate z) - 1 < 0 := by
    rw [hformula]
    exact hneg
  linarith

/-- The upper half-plane maps into the north hemisphere of the stereographic
Majorana sphere. -/
theorem cayley_upperHalfPlane_maps_northHemisphere (z : ℂ) (hz : 0 < z.im) :
    0 < stereoS2 (cayleyBoundaryCoordinate z) 2 :=
  (stereographic_northHemisphere_iff_unitDisk _).2
    (cayley_upperHalfPlane_maps_into_unitDisk z hz)

/-- The open lower half-plane, away from the Cayley pole `-i`, maps outside
the closed unit disk. -/
theorem cayley_lowerHalfPlane_maps_outside_unitDisk (z : ℂ) (hz : z.im < 0) :
    z + Complex.I ≠ 0 → 1 < Complex.normSq (cayleyBoundaryCoordinate z) := by
  intro hzden
  have hden : 0 < Complex.normSq (z + Complex.I) := Complex.normSq_pos.mpr hzden
  have hformula := cayley_normSq_sub_one z hzden
  have hpos : 0 < (-4 * z.im) / Complex.normSq (z + Complex.I) := by
    exact div_pos (by nlinarith) hden
  have hgt : 0 < Complex.normSq (cayleyBoundaryCoordinate z) - 1 := by
    rw [hformula]
    exact hpos
  linarith

/-- The lower half-plane, away from the Cayley pole, maps into the south
hemisphere. -/
theorem cayley_lowerHalfPlane_maps_southHemisphere (z : ℂ) (hz : z.im < 0)
    (hzden : z + Complex.I ≠ 0) :
    stereoS2 (cayleyBoundaryCoordinate z) 2 < 0 :=
  (stereographic_southHemisphere_iff_outsideUnitDisk _).2
    (cayley_lowerHalfPlane_maps_outside_unitDisk z hz hzden)

/-- Finite real inputs map to the unit circle. -/
theorem realCayleyCoordinate_onUnitCircle (r : ℝ) :
    OnUnitCircle (cayleyBoundaryCoordinate (r : ℂ)) := by
  have hden : (r : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    norm_num at him
  exact (cayley_onUnitCircle_iff_im_eq_zero (r : ℂ) hden).2 (by simp)

/-- The real Cayley boundary is the Majorana sphere equator under the existing
stereographic coordinate map. -/
theorem realCayleyCoordinate_stereographic_equator (r : ℝ) :
    stereoS2 (cayleyBoundaryCoordinate (r : ℂ)) 2 = 0 :=
  (stereographic_equator_iff_unitCircle _).2 (realCayleyCoordinate_onUnitCircle r)

/-- A projective shear translates the affine coordinate `a / b`. -/
theorem realProjectiveCoordinate_shear (a b t : ℝ) (hb : b ≠ 0) :
    realProjectiveCoordinate (a + t * b) b = realProjectiveCoordinate a b + t := by
  unfold realProjectiveCoordinate
  field_simp [hb]

/-- A real projective parabolic shear preserves the unit-circle boundary. -/
theorem realProjectiveCayley_shear_onUnitCircle (a b t : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    OnUnitCircle (realProjectiveCayley (a + t * b) b) := by
  apply realProjectiveCayley_onUnitCircle
  rcases hab with ha | hb
  · by_cases hzero : b = 0
    · exact Or.inl (by simpa [hzero] using ha)
    · exact Or.inr hzero
  · exact Or.inr hb

/-- The sheared real projective point, including infinity, lies on the
stereographic sphere equator. -/
theorem realProjectiveCayley_shear_stereographic_equator (a b t : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    stereoS2 (realProjectiveCayley (a + t * b) b) 2 = 0 :=
  (stereographic_equator_iff_unitCircle _).2
    (realProjectiveCayley_shear_onUnitCircle a b t hab)

/-- The Drazin radical flow on a nonzero Goldstone–response chain is an exact
parabolic shear in its two chain coordinates, and the Cayley image of the
resulting real projective coordinate lies on the stereographic sphere equator.
The statement concerns this explicit coordinate map. -/
theorem goldstone_drazin_shear_cayley_equator
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.SymplecticIndex2Drazin ℝ V)
    (q u : V) (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0)
    (a b t : ℝ) (hb : b ≠ 0) :
    squareZeroLinearFlow S.Nrad t (a • q + b • u) = (a + t * b) • q + b • u ∧
    realProjectiveCoordinate (a + t * b) b = realProjectiveCoordinate a b + t ∧
    stereoS2 (cayleyBoundaryCoordinate
      (realProjectiveCoordinate (a + t * b) b : ℂ)) 2 = 0 := by
  refine ⟨S.goldstone_chain_radical_flow_shear q u hq hu hq_ne a b t,
    realProjectiveCoordinate_shear a b t hb, ?_⟩
  exact realCayleyCoordinate_stereographic_equator
    (realProjectiveCoordinate (a + t * b) b)

/-- The Drazin radical flow on a nonzero Goldstone chain is a shear, and its
homogeneous real Cayley image remains on the equator without choosing a finite
affine chart. -/
theorem goldstone_drazin_shear_projective_equator
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.SymplecticIndex2Drazin ℝ V)
    (q u : V) (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0)
    (a b t : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    squareZeroLinearFlow S.Nrad t (a • q + b • u) = (a + t * b) • q + b • u ∧
    stereoS2 (realProjectiveCayley (a + t * b) b) 2 = 0 := by
  exact ⟨S.goldstone_chain_radical_flow_shear q u hq hu hq_ne a b t,
    realProjectiveCayley_shear_stereographic_equator a b t hab⟩

/-- In the existing real-coefficient Andreev probability identity, normalized
equal-magnitude amplitudes make the normal channel vanish and the Andreev term
equal one. -/
theorem equalMagnitude_normalized_coefficients_saturate_andreev
    (u v : ℝ) (hnorm : u ^ 2 + v ^ 2 = 1) (heq : u ^ 2 = v ^ 2) :
    (u ^ 2 - v ^ 2) ^ 2 = 0 ∧ 4 * u ^ 2 * v ^ 2 = 1 := by
  have hunit := InfoGeometry.Nuclear.AndreevKleinHawkingHorizonBridge.andreev_bogoliubov_unitarity
    u v hnorm
  constructor
  · rw [heq]
    ring
  · have hu2 : u ^ 2 = (1 : ℝ) / 2 := by nlinarith [hnorm, heq]
    rw [← heq, hu2]
    norm_num

#print axioms goldstone_drazin_shear_cayley_equator
#print axioms goldstone_drazin_shear_projective_equator
#print axioms selfConjugate_bogoliubovRatio_stereographic_equator
#print axioms equalMagnitude_normalized_coefficients_saturate_andreev

end InfoGeometry.Nuclear.PenroseMajoranaBogoliubovEquator
