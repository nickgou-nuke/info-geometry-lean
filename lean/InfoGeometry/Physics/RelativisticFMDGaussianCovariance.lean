/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import InfoGeometry.Physics.LorentzBoostMinkowski
import InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import InfoGeometry.Physics.Candidates.HermitianPauliTubePositivityCandidate

open scoped ComplexOrder

set_option autoImplicit false

/-!
# Lorentz-covariant scalar hypersurface envelope

This owner defines an exponential envelope from a displacement's Minkowski-
orthogonal projection relative to a unit timelike normal. For positive width,
its restriction to the normal's orthogonal hyperplane is a three-dimensional
Gaussian. The formula is constant along the normal direction and is not a
normalized four-dimensional packet. A Lorentz transformation acts on the
event, packet center, and hypersurface normal together; the scalar profile is
invariant under that joint action.

This is the orbital-envelope part of a relativistic FMD ansatz. The companion
`RelativisticDiracFMDLorentzBridge` couples this scalar profile to the existing
real Dirac lift and proves covariance of a finite occupied blade. Neither
owner constructs a Dirac-current inner product on a hypersurface or an
interacting covariant variational principle. In particular, covariance here
transforms the foliation normal; it does not assert invariance after fixing a
preferred normal.
-/

noncomputable section

namespace InfoGeometry.Physics.RelativisticFMDGaussianCovariance

open InfoGeometry.Physics.LorentzBoostMinkowski

local notation "Event" => Fin 4 → ℝ
local notation "SpacetimeMatrix" => Matrix (Fin 4) (Fin 4) ℝ

/-- The `(+---)` Minkowski bilinear form in `(time,x,y,z)` coordinates. -/
def minkowskiPair (u v : Event) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

private lemma minkowskiPair_add_self (u v : Event) :
    minkowskiPair (u + v) (u + v) =
      minkowskiPair u u + 2 * minkowskiPair u v + minkowskiPair v v := by
  simp only [minkowskiPair, Pi.add_apply]
  ring

private lemma minkowskiPair_bilinear_of_quadratic_preservation
    (f : Event → Event)
    (hadd : ∀ u v, f (u + v) = f u + f v)
    (hquad : ∀ u, minkowskiPair (f u) (f u) = minkowskiPair u u)
    (u v : Event) :
    minkowskiPair (f u) (f v) = minkowskiPair u v := by
  have hsum := hquad (u + v)
  rw [hadd] at hsum
  rw [minkowskiPair_add_self, minkowskiPair_add_self,
    hquad u, hquad v] at hsum
  dsimp [minkowskiPair] at hsum ⊢
  linarith

def toFourVector (x : Event) : FourVector := ⟨x 0, x 1, x 2, x 3⟩

def fromFourVector (x : FourVector) : Event := ![x.t, x.x, x.y, x.z]

/-- Lorentz-invariant quadratic defect associated to `normal`. It is the
Minkowski square of the orthogonal spatial projection only when `normal` is
unit timelike; that hypothesis is made explicit below. -/
def hyperplaneQuadratic (normal displacement : Event) : ℝ :=
  minkowskiPair displacement displacement -
    minkowskiPair normal displacement ^ 2

/-- A normal is unit timelike in the `(+---)` convention when its Minkowski
square is one. The spatial-profile interpretation uses this condition. -/
def IsUnitTimelike (normal : Event) : Prop :=
  minkowskiPair normal normal = 1

/-- A unit timelike normal with the future orientation selected by its
positive time component in the chosen `(+---)` frame. The scalar Gaussian
itself does not distinguish this normal from its past-directed negative. -/
def IsFutureUnitTimelike (normal : Event) : Prop :=
  IsUnitTimelike normal ∧ 0 < normal 0

/-- The standard comoving normal is a future-directed unit timelike vector. -/
theorem restNormal_isFutureUnitTimelike :
    IsFutureUnitTimelike ![1, 0, 0, 0] := by
  constructor
  · simp [IsUnitTimelike, minkowskiPair]
  · norm_num

/-- A future unit timelike vector has time coordinate at least one in the
chosen `(+---)` frame. This makes the orientation condition quantitative. -/
theorem futureUnitTimelike_time_ge_one (normal : Event)
    (hnormal : IsFutureUnitTimelike normal) :
    1 ≤ normal 0 := by
  rcases hnormal with ⟨hunit, hfuture⟩
  have hsq : normal 0 ^ 2 = 1 + normal 1 ^ 2 + normal 2 ^ 2 + normal 3 ^ 2 := by
    dsimp [IsUnitTimelike, minkowskiPair] at hunit
    nlinarith
  nlinarith [sq_nonneg (normal 1), sq_nonneg (normal 2),
    sq_nonneg (normal 3)]

/-- Orthogonal projection of an event displacement onto the hyperplane normal
to a unit timelike vector. -/
def spacelikeProjection (normal displacement : Event) : Event :=
  displacement - minkowskiPair normal displacement • normal

theorem hyperplaneQuadratic_eq_projection (normal displacement : Event)
    (hn : IsUnitTimelike normal) :
    hyperplaneQuadratic normal displacement =
      minkowskiPair (spacelikeProjection normal displacement)
        (spacelikeProjection normal displacement) := by
  let c := minkowskiPair normal displacement
  have hsym : minkowskiPair displacement normal = c := by
    dsimp [c, minkowskiPair]
    ring
  have hproj :
      minkowskiPair (displacement - c • normal) (displacement - c • normal) =
        minkowskiPair displacement displacement - c * minkowskiPair normal displacement -
          c * minkowskiPair displacement normal + c ^ 2 * minkowskiPair normal normal := by
    simp only [minkowskiPair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc : c = minkowskiPair normal displacement := rfl
  change minkowskiPair displacement displacement -
      minkowskiPair normal displacement ^ 2 =
    minkowskiPair (displacement - minkowskiPair normal displacement • normal)
      (displacement - minkowskiPair normal displacement • normal)
  rw [← hc, hproj]
  have hn' : minkowskiPair normal normal = 1 := hn
  rw [hsym, hn']
  ring

theorem spacelikeProjection_orthogonal (normal displacement : Event)
    (hn : IsUnitTimelike normal) :
    minkowskiPair normal (spacelikeProjection normal displacement) = 0 := by
  have hbilin : minkowskiPair normal
      (displacement - minkowskiPair normal displacement • normal) =
        minkowskiPair normal displacement -
          minkowskiPair normal displacement * minkowskiPair normal normal := by
    simp only [minkowskiPair, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hn' : minkowskiPair normal normal = 1 := hn
  unfold spacelikeProjection
  rw [hbilin, hn']
  ring

/-- Orthogonal projection removes any displacement along a unit timelike
normal. -/
theorem spacelikeProjection_add_normal (normal displacement : Event) (t : ℝ)
    (hn : IsUnitTimelike normal) :
    spacelikeProjection normal (displacement + t • normal) =
      spacelikeProjection normal displacement := by
  have hpair : minkowskiPair normal (displacement + t • normal) =
      minkowskiPair normal displacement + t := by
    calc
      minkowskiPair normal (displacement + t • normal) =
          minkowskiPair normal displacement + minkowskiPair normal (t • normal) := by
            simp only [minkowskiPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
      _ = minkowskiPair normal displacement + t := by
            have hscale : minkowskiPair normal (t • normal) =
                t * minkowskiPair normal normal := by
              simp only [minkowskiPair, Pi.smul_apply, smul_eq_mul]
              ring
            rw [hscale, hn]
            ring
  unfold spacelikeProjection
  rw [hpair]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma minkowskiPair_hyperplane_lagrange
    (normal displacement : Event)
    (hnormal : IsUnitTimelike normal)
    (horth : minkowskiPair normal displacement = 0) :
    normal 0 ^ 2 * minkowskiPair displacement displacement =
      -(displacement 1 ^ 2 + displacement 2 ^ 2 + displacement 3 ^ 2) -
        ((normal 1 * displacement 2 - normal 2 * displacement 1) ^ 2 +
          (normal 2 * displacement 3 - normal 3 * displacement 2) ^ 2 +
          (normal 3 * displacement 1 - normal 1 * displacement 3) ^ 2) := by
  dsimp [IsUnitTimelike, minkowskiPair] at hnormal horth ⊢
  have htime : normal 0 ^ 2 = 1 + normal 1 ^ 2 + normal 2 ^ 2 + normal 3 ^ 2 := by
    nlinarith
  have horth0 : normal 0 * displacement 0 =
      normal 1 * displacement 1 + normal 2 * displacement 2 + normal 3 * displacement 3 := by
    linarith
  calc
    normal 0 ^ 2 * (displacement 0 * displacement 0 -
        displacement 1 * displacement 1 - displacement 2 * displacement 2 -
        displacement 3 * displacement 3) =
        (normal 0 * displacement 0) ^ 2 - normal 0 ^ 2 *
          (displacement 1 ^ 2 + displacement 2 ^ 2 + displacement 3 ^ 2) := by ring
    _ = (normal 1 * displacement 1 + normal 2 * displacement 2 + normal 3 * displacement 3) ^ 2 -
        (1 + normal 1 ^ 2 + normal 2 ^ 2 + normal 3 ^ 2) *
          (displacement 1 ^ 2 + displacement 2 ^ 2 + displacement 3 ^ 2) := by
      rw [horth0, htime]
    _ = _ := by ring

/-- The orthogonal complement of a unit timelike normal is negative definite
for the `(+---)` pairing. -/
theorem minkowskiPair_neg_of_orthogonal_ne_zero
    {normal displacement : Event}
    (hnormal : IsUnitTimelike normal)
    (horth : minkowskiPair normal displacement = 0)
    (hne : displacement ≠ 0) :
    minkowskiPair displacement displacement < 0 := by
  have hnormal0_sq : 1 ≤ normal 0 ^ 2 := by
    change normal 0 * normal 0 - normal 1 * normal 1 - normal 2 * normal 2 -
      normal 3 * normal 3 = 1 at hnormal
    nlinarith [sq_nonneg (normal 1), sq_nonneg (normal 2), sq_nonneg (normal 3)]
  have hnormal0_pos : 0 < normal 0 ^ 2 := lt_of_lt_of_le zero_lt_one hnormal0_sq
  have hlag := minkowskiPair_hyperplane_lagrange normal displacement hnormal horth
  have hprod : normal 0 ^ 2 * minkowskiPair displacement displacement ≤ 0 := by
    rw [hlag]
    nlinarith [sq_nonneg (displacement 1), sq_nonneg (displacement 2),
      sq_nonneg (displacement 3),
      sq_nonneg (normal 1 * displacement 2 - normal 2 * displacement 1),
      sq_nonneg (normal 2 * displacement 3 - normal 3 * displacement 2),
      sq_nonneg (normal 3 * displacement 1 - normal 1 * displacement 3)]
  have hq_ne : minkowskiPair displacement displacement ≠ 0 := by
    intro hq
    rw [hq, mul_zero] at hlag
    have hsp : displacement 1 ^ 2 + displacement 2 ^ 2 + displacement 3 ^ 2 = 0 := by
      nlinarith [sq_nonneg (normal 1 * displacement 2 - normal 2 * displacement 1),
        sq_nonneg (normal 2 * displacement 3 - normal 3 * displacement 2),
        sq_nonneg (normal 3 * displacement 1 - normal 1 * displacement 3)]
    have hd1 : displacement 1 = 0 := by
      nlinarith [sq_nonneg (displacement 2), sq_nonneg (displacement 3)]
    have hd2 : displacement 2 = 0 := by
      nlinarith [sq_nonneg (displacement 1), sq_nonneg (displacement 3)]
    have hd3 : displacement 3 = 0 := by
      nlinarith [sq_nonneg (displacement 1), sq_nonneg (displacement 2)]
    have hnormal0_ne : normal 0 ≠ 0 := by
      intro hzero
      rw [hzero] at hnormal0_sq
      norm_num at hnormal0_sq
    have hd0 : displacement 0 = 0 := by
      dsimp [minkowskiPair] at horth
      rw [hd1, hd2, hd3] at horth
      exact (mul_eq_zero.mp (by nlinarith : normal 0 * displacement 0 = 0)).resolve_left hnormal0_ne
    apply hne
    ext i
    fin_cases i <;> simp [hd0, hd1, hd2, hd3]
  have hq_nonpos : minkowskiPair displacement displacement ≤ 0 :=
    nonpos_of_mul_nonpos_right hprod hnormal0_pos
  exact lt_of_le_of_ne hq_nonpos hq_ne

theorem spacelikeProjection_sq_neg_of_ne_zero
    (normal displacement : Event)
    (hnormal : IsUnitTimelike normal)
    (hprojection : spacelikeProjection normal displacement ≠ 0) :
    minkowskiPair (spacelikeProjection normal displacement)
      (spacelikeProjection normal displacement) < 0 := by
  exact minkowskiPair_neg_of_orthogonal_ne_zero hnormal
    (spacelikeProjection_orthogonal normal displacement hnormal) hprojection

/-- A matrix is Lorentz when its action preserves the Minkowski pairing. -/
def IsLorentz (Λ : SpacetimeMatrix) : Prop :=
  ∀ u v, minkowskiPair (Λ.mulVec u) (Λ.mulVec v) = minkowskiPair u v

/-- The joint Lorentz action on a packet's spacetime event and foliation
normal. -/
def lorentzEvent (Λ : SpacetimeMatrix) (x : Event) : Event := Λ.mulVec x

/-- A Lorentz transformation preserves the unit-timelike condition. This
algebraic statement does not choose a time orientation. -/
theorem lorentz_preserves_unitTimelike (Λ : SpacetimeMatrix) (hΛ : IsLorentz Λ)
    (normal : Event) (hnormal : IsUnitTimelike normal) :
    IsUnitTimelike (lorentzEvent Λ normal) := by
  change minkowskiPair (Λ.mulVec normal) (Λ.mulVec normal) = 1
  rw [hΛ normal normal]
  exact hnormal

/-- The affine Poincaré action on events, with Lorentz-linear part `Λ` and
translation `a`. -/
def poincareEvent (Λ : SpacetimeMatrix) (a x : Event) : Event :=
  lorentzEvent Λ x + a

/-- Uniform spacetime dilation on events. -/
def dilatonEvent (lam : ℝ) (x : Event) : Event := Real.exp lam • x

/-- The inverse-square width weight that compensates a spacetime dilation. -/
def dilatonWidth (lam width : ℝ) : ℝ := Real.exp (-2 * lam) * width

/-- Matrix for the repository's existing Lorentz boost along the x axis. -/
def lorentzBoostXMatrix (rapidity : ℝ) : SpacetimeMatrix :=
  fun i j =>
    if i = 0 then
      if j = 0 then Real.cosh rapidity else if j = 1 then Real.sinh rapidity else 0
    else if i = 1 then
      if j = 0 then Real.sinh rapidity else if j = 1 then Real.cosh rapidity else 0
    else if i = 2 then
      if j = 2 then 1 else 0
    else if j = 3 then 1 else 0

theorem lorentzBoostXMatrix_mulVec (rapidity : ℝ) (x : Event) :
    (lorentzBoostXMatrix rapidity).mulVec x =
      fromFourVector (boostX rapidity (toFourVector x)) := by
  ext i
  fin_cases i <;>
    simp [lorentzBoostXMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, fromFourVector, toFourVector,
      boostX]

/-- The concrete boost used by the existing Lorentz kinematics owner satisfies
the pairing-preservation predicate used by the Gaussian covariance theorem. -/
theorem lorentzBoostXMatrix_isLorentz (rapidity : ℝ) :
    IsLorentz (lorentzBoostXMatrix rapidity) := by
  intro u v
  rw [lorentzBoostXMatrix_mulVec, lorentzBoostXMatrix_mulVec]
  have h := boostX_preserves_minkowskiPair rapidity (toFourVector u) (toFourVector v)
  simpa [minkowskiPair, LorentzBoostMinkowski.minkowskiPair,
    fromFourVector, toFourVector] using h

/-- The proper x-boost preserves the future sheet of the unit timelike
hyperboloid. The proof uses positivity of both null coordinates `t ± x`; a
Lorentz-form identity alone would only preserve the two-sheeted hyperboloid. -/
theorem lorentzBoostXMatrix_preserves_futureUnitTimelike
    (rapidity : ℝ) (normal : Event)
    (hnormal : IsFutureUnitTimelike normal) :
    IsFutureUnitTimelike ((lorentzBoostXMatrix rapidity).mulVec normal) := by
  have hunit := hnormal.1
  have hfuture := hnormal.2
  have hnullProduct :
      0 < (normal 0 + normal 1) * (normal 0 - normal 1) := by
    dsimp [IsUnitTimelike, minkowskiPair] at hunit
    nlinarith [sq_nonneg (normal 2), sq_nonneg (normal 3)]
  have hplus : 0 < normal 0 + normal 1 := by
    by_cases hsign : 0 ≤ normal 1
    · linarith [hfuture]
    · have hnegative : normal 1 < 0 := lt_of_not_ge hsign
      have hminus : 0 < normal 0 - normal 1 := by linarith
      by_contra h
      have hnonpos : normal 0 + normal 1 ≤ 0 := le_of_not_gt h
      have hproduct_nonpos :
          (normal 0 + normal 1) * (normal 0 - normal 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hnonpos (le_of_lt hminus)
      linarith
  have hminus : 0 < normal 0 - normal 1 := by
    by_cases hsign : normal 1 ≤ 0
    · linarith [hfuture]
    · have hpositive : 0 < normal 1 := lt_of_not_ge hsign
      have hplus : 0 < normal 0 + normal 1 := by linarith
      by_contra h
      have hnonpos : normal 0 - normal 1 ≤ 0 := le_of_not_gt h
      have hproduct_nonpos :
          (normal 0 + normal 1) * (normal 0 - normal 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hplus) hnonpos
      linarith
  have htime : 0 < Real.cosh rapidity * normal 0 + Real.sinh rapidity * normal 1 := by
    rw [Real.cosh_eq, Real.sinh_eq]
    have hfactor :
        (Real.exp rapidity * (normal 0 + normal 1) +
          Real.exp (-rapidity) * (normal 0 - normal 1)) / 2 > 0 := by
      positivity
    convert hfactor using 1
    ring
  have htimeCoord :
      ((lorentzBoostXMatrix rapidity).mulVec normal) 0 =
        Real.cosh rapidity * normal 0 + Real.sinh rapidity * normal 1 := by
    rw [lorentzBoostXMatrix_mulVec]
    simp [fromFourVector, toFourVector, LorentzBoostMinkowski.boostX]
  refine ⟨?_, ?_⟩
  · exact lorentz_preserves_unitTimelike (lorentzBoostXMatrix rapidity)
      (lorentzBoostXMatrix_isLorentz rapidity) normal hunit
  · rw [htimeCoord]
    exact htime

/-- The real four-vector action induced by an `SL(2,ℂ)` spin matrix is
Lorentz for the pairing used by this scalar FMD envelope. This connects the
existing Daviau--Bertrand spinorial double-cover owner to the envelope's
abstract Lorentz action. -/
theorem sl2cLorentz_isLorentz
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    IsLorentz
      (InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat M.1) := by
  intro u v
  have hdet : Complex.normSq M.1.det = 1 := by
    rw [M.prop, Complex.normSq_one]
  have hquad (x : Event) :
      minkowskiPair
          ((InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat
            M.1).mulVec x)
          ((InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat
            M.1).mulVec x) = minkowskiPair x x := by
    simpa [minkowskiPair,
      InfoGeometry.Clifford.LochakRodichevFierzKrein.minkowskiDot, hdet] using
        InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat_minkowskiDot
          M.1 x
  have hu := hquad u
  have hv := hquad v
  exact minkowskiPair_bilinear_of_quadratic_preservation
    (fun x => (InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat
      M.1).mulVec x)
    (by intro x y; exact Matrix.mulVec_add _ x y)
    hquad u v

/-- The `SL(2,ℂ)`-induced Lorentz action preserves the future timelike cone.
The proof transports positive definiteness of the Hermitian paravector through
the invertible matrix congruence `X ↦ M X Mᴴ`. -/
theorem sl2cLorentz_preserves_futureTimelike
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : Event)
    (hx : InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.futureTimelikeVec x) :
    InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.futureTimelikeVec
      ((InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat
        M.1).mulVec x) := by
  let paravector :=
    InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.paravectorMat
  have hxPos : (paravector x).PosDef :=
    (InfoGeometry.Physics.HermitianPauliTubePositivityCandidate.paravectorMat_posDef_iff_futureTimelike
      x).mpr hx
  have hdetUnit : IsUnit M.1.det := by
    rw [M.prop]
    exact isUnit_one
  have hMUnit : IsUnit M.1 := by
    exact (Matrix.isUnit_iff_isUnit_det (A := M.1)).mpr hdetUnit
  have hMInjective : Function.Injective M.1.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr hMUnit
  have hCongruence :
      (M.1 * paravector x * Matrix.conjTranspose M.1).PosDef :=
    Matrix.PosDef.mul_mul_conjTranspose_same hxPos hMInjective
  have hTransport :
      paravector
          ((InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat
            M.1).mulVec x) =
        M.1 * paravector x * Matrix.conjTranspose M.1 :=
    InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.paravectorMat_lorentzDilation
      M.1 x
  have hImagePos :
      (paravector
          ((InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat
            M.1).mulVec x)).PosDef := by
    rw [hTransport]
    exact hCongruence
  exact (InfoGeometry.Physics.HermitianPauliTubePositivityCandidate.paravectorMat_posDef_iff_futureTimelike
    _).mp hImagePos

/-- The scalar exponential kernel on hyperplane-normal data. It is a decaying
Gaussian orbital profile when `width > 0`, `normal` is unit timelike, and the
projected displacement has negative Minkowski square. In the rest frame
`normal = (1,0,0,0)`, its exponent is `-width * |x_spatial|² / 2`. -/
def covariantGaussian (width : ℝ) (normal center x : Event) : ℝ :=
  Real.exp ((width / 2) * hyperplaneQuadratic normal (x - center))

theorem hyperplaneQuadratic_lorentz (Λ : SpacetimeMatrix) (hΛ : IsLorentz Λ)
    (normal displacement : Event) :
    hyperplaneQuadratic (lorentzEvent Λ normal)
        (lorentzEvent Λ displacement) =
      hyperplaneQuadratic normal displacement := by
  simp only [hyperplaneQuadratic, lorentzEvent]
  rw [hΛ displacement displacement, hΛ normal displacement]

/-- The scalar profile is invariant under the affine Poincaré action when
its event, center, and hypersurface normal are transported together. The
translation cancels in the event-center displacement. -/
theorem covariantGaussian_poincare (Λ : SpacetimeMatrix) (hΛ : IsLorentz Λ)
    (a : Event) (width : ℝ) (normal center x : Event) :
    covariantGaussian width (lorentzEvent Λ normal)
        (poincareEvent Λ a center) (poincareEvent Λ a x) =
      covariantGaussian width normal center x := by
  unfold covariantGaussian
  have hsub : poincareEvent Λ a x - poincareEvent Λ a center =
      lorentzEvent Λ (x - center) := by
    ext i
    simp [poincareEvent, lorentzEvent, Matrix.mulVec_sub]
  rw [hsub, hyperplaneQuadratic_lorentz Λ hΛ]

/-- Uniform dilation multiplies the hyperplane quadratic by the square of
its length scale. The normal remains a dimensionless unit timelike direction. -/
theorem hyperplaneQuadratic_dilaton (lam : ℝ) (normal displacement : Event) :
    hyperplaneQuadratic normal (dilatonEvent lam displacement) =
      Real.exp (2 * lam) * hyperplaneQuadratic normal displacement := by
  simp only [hyperplaneQuadratic, dilatonEvent]
  have hpair (u v : Event) :
      minkowskiPair (Real.exp lam • u) (Real.exp lam • v) =
        Real.exp (2 * lam) * minkowskiPair u v := by
    simp only [minkowskiPair, Pi.smul_apply, smul_eq_mul]
    have he : Real.exp lam * Real.exp lam = Real.exp (2 * lam) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (Real.exp lam * u 0) * (Real.exp lam * v 0) -
          (Real.exp lam * u 1) * (Real.exp lam * v 1) -
          (Real.exp lam * u 2) * (Real.exp lam * v 2) -
          (Real.exp lam * u 3) * (Real.exp lam * v 3) =
          (Real.exp lam * Real.exp lam) * minkowskiPair u v := by
            simp only [minkowskiPair]
            ring
      _ = Real.exp (2 * lam) * minkowskiPair u v := by rw [he]
  rw [hpair displacement displacement]
  have hlinear :
      minkowskiPair normal (Real.exp lam • displacement) =
        Real.exp lam * minkowskiPair normal displacement := by
    simp only [minkowskiPair, Pi.smul_apply, smul_eq_mul]
    ring
  have hexp : Real.exp lam ^ 2 = Real.exp (2 * lam) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hlinear, mul_pow, hexp]
  ring

/-- Dilaton covariance of the scalar envelope: scaling events by `exp lam`
and inverse-square width by `exp (-2 * lam)` leaves the profile unchanged. -/
theorem covariantGaussian_dilaton (lam width : ℝ) (normal center x : Event) :
    covariantGaussian (dilatonWidth lam width) normal
        (dilatonEvent lam center) (dilatonEvent lam x) =
      covariantGaussian width normal center x := by
  unfold covariantGaussian dilatonWidth
  have hsub : dilatonEvent lam x - dilatonEvent lam center =
      dilatonEvent lam (x - center) := by
    ext i
    simp [dilatonEvent, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsub, hyperplaneQuadratic_dilaton]
  have hscale : Real.exp (-2 * lam) * Real.exp (2 * lam) = 1 := by
    rw [← Real.exp_add]
    simp
  congr 1
  calc
    (Real.exp (-2 * lam) * width / 2) *
        (Real.exp (2 * lam) * hyperplaneQuadratic normal (x - center)) =
        (width / 2) *
          ((Real.exp (-2 * lam) * Real.exp (2 * lam)) *
            hyperplaneQuadratic normal (x - center)) := by ring
    _ = (width / 2) * hyperplaneQuadratic normal (x - center) := by rw [hscale, one_mul]

/-- On the simultaneity hyperplane orthogonal to a unit timelike normal, the
profile exponent is the Minkowski square of the displacement. -/
theorem hyperplaneQuadratic_eq_minkowskiSq_of_on_hyperplane
    (normal displacement : Event)
    (hplane : minkowskiPair normal displacement = 0) :
    hyperplaneQuadratic normal displacement =
      minkowskiPair displacement displacement := by
  unfold hyperplaneQuadratic
  rw [hplane]
  ring

/-- The scalar profile is constant along the worldline direction determined
by its unit timelike normal. -/
theorem covariantGaussian_add_normal (width : ℝ) (normal center x : Event)
    (t : ℝ) (hnormal : IsUnitTimelike normal) :
    covariantGaussian width normal center (x + t • normal) =
      covariantGaussian width normal center x := by
  unfold covariantGaussian
  have hsub : x + t • normal - center = (x - center) + t • normal := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsub]
  rw [hyperplaneQuadratic_eq_projection normal (x - center + t • normal) hnormal]
  rw [hyperplaneQuadratic_eq_projection normal (x - center) hnormal]
  rw [spacelikeProjection_add_normal normal (x - center) t hnormal]

/-- The scalar kernel is invariant when the Lorentz transformation acts on the
event, center, and hypersurface normal simultaneously. -/
theorem covariantGaussian_lorentz (Λ : SpacetimeMatrix) (hΛ : IsLorentz Λ)
    (width : ℝ) (normal center x : Event) :
    covariantGaussian width (lorentzEvent Λ normal)
        (lorentzEvent Λ center) (lorentzEvent Λ x) =
      covariantGaussian width normal center x := by
  unfold covariantGaussian
  have hsub : lorentzEvent Λ x - lorentzEvent Λ center =
      lorentzEvent Λ (x - center) := by
    ext i
    simp [lorentzEvent, Matrix.mulVec_sub]
  rw [hsub, hyperplaneQuadratic_lorentz Λ hΛ]

/-- The scalar hypersurface profile cannot distinguish the two orientations
of a normal: it depends on the normal only through the square of its pairing
with the displacement. Future orientation is therefore additional geometric
data needed by a spinor or positive-energy sector, not by this scalar
envelope. -/
theorem covariantGaussian_normal_neg (width : ℝ) (normal center x : Event) :
    covariantGaussian width (-normal) center x =
      covariantGaussian width normal center x := by
  unfold covariantGaussian hyperplaneQuadratic minkowskiPair
  simp only [Pi.neg_apply]
  congr 1
  ring

/-- The scalar hypersurface envelope is invariant under the concrete proper
Lorentz transformations supplied by the `SL(2,ℂ)` spinorial double cover. -/
theorem covariantGaussian_sl2c
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (a : Event) (width : ℝ) (normal center x : Event) :
    covariantGaussian width
        (lorentzEvent
          (InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat M.1)
          normal)
        (poincareEvent
          (InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat M.1)
          a center)
        (poincareEvent
          (InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat M.1)
          a x) =
      covariantGaussian width normal center x := by
  exact covariantGaussian_poincare
    (InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation.lorentzDilationMat M.1)
    (sl2cLorentz_isLorentz M) a width normal center x

/-- Concrete x-boost covariance of the covariant Gaussian orbital profile. -/
theorem covariantGaussian_boostX (rapidity width : ℝ) (normal center x : Event) :
    covariantGaussian width
        (lorentzEvent (lorentzBoostXMatrix rapidity) normal)
        (lorentzEvent (lorentzBoostXMatrix rapidity) center)
        (lorentzEvent (lorentzBoostXMatrix rapidity) x) =
      covariantGaussian width normal center x :=
  covariantGaussian_lorentz (lorentzBoostXMatrix rapidity)
    (lorentzBoostXMatrix_isLorentz rapidity) width normal center x

/-- In the rest foliation, the hyperplane quadratic is the negative Euclidean
sum of spatial squares. -/
theorem hyperplaneQuadratic_rest (x : Event) :
    hyperplaneQuadratic ![1, 0, 0, 0] x =
      -(x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by
  simp [hyperplaneQuadratic, minkowskiPair]
  ring

/-- In the rest foliation the profile exponent is the negative spatial
quadratic, with the sign and decay rate determined by `width`. The identity
holds for every real width. -/
theorem covariantGaussian_rest (width : ℝ) (center x : Event) :
    covariantGaussian width ![1, 0, 0, 0] center x =
      Real.exp (-(width / 2) *
        ((x 1 - center 1) ^ 2 + (x 2 - center 2) ^ 2 +
          (x 3 - center 3) ^ 2)) := by
  unfold covariantGaussian
  rw [hyperplaneQuadratic_rest]
  simp only [Pi.sub_apply]
  ring_nf

/-- The explicit comoving profile is real and strictly positive. -/
theorem covariantGaussian_pos (width : ℝ) (normal center x : Event) :
    0 < covariantGaussian width normal center x :=
  Real.exp_pos _

/-- A positive width and unit timelike normal make the exponent a genuine
Gaussian in the projected spacelike displacement. Decay is strict whenever
that projected displacement has negative Minkowski square. -/
theorem covariantGaussian_lt_one_of_projection_spacelike
    (width : ℝ) (normal center x : Event)
    (hwidth : 0 < width) (hnormal : IsUnitTimelike normal)
    (hspace : minkowskiPair (spacelikeProjection normal (x - center))
        (spacelikeProjection normal (x - center)) < 0) :
    covariantGaussian width normal center x < 1 := by
  rw [covariantGaussian, hyperplaneQuadratic_eq_projection normal (x - center) hnormal]
  have hcoef : 0 < width / 2 := half_pos hwidth
  have hexp : (width / 2) * minkowskiPair
      (spacelikeProjection normal (x - center))
      (spacelikeProjection normal (x - center)) < 0 := by
    exact mul_neg_of_pos_of_neg hcoef hspace
  exact (Real.exp_lt_one_iff.mpr hexp)

/-- Positive-width envelope values are strictly below one away from the
normal worldline: any nonzero spacelike projection has negative Minkowski
square by `minkowskiPair_neg_of_orthogonal_ne_zero`. -/
theorem covariantGaussian_lt_one_of_ne_zero_projection
    (width : ℝ) (normal center x : Event)
    (hwidth : 0 < width) (hnormal : IsUnitTimelike normal)
    (hprojection : spacelikeProjection normal (x - center) ≠ 0) :
    covariantGaussian width normal center x < 1 := by
  exact covariantGaussian_lt_one_of_projection_spacelike width normal center x hwidth hnormal
    (spacelikeProjection_sq_neg_of_ne_zero normal (x - center) hnormal hprojection)

end InfoGeometry.Physics.RelativisticFMDGaussianCovariance

#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.hyperplaneQuadratic_lorentz
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.restNormal_isFutureUnitTimelike
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.futureUnitTimelike_time_ge_one
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.lorentzBoostXMatrix_preserves_futureUnitTimelike
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_lorentz
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_normal_neg
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_add_normal
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_poincare
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.hyperplaneQuadratic_dilaton
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_dilaton
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.hyperplaneQuadratic_eq_minkowskiSq_of_on_hyperplane
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_rest
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.spacelikeProjection_orthogonal
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.spacelikeProjection_add_normal
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.minkowskiPair_neg_of_orthogonal_ne_zero
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.spacelikeProjection_sq_neg_of_ne_zero
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.lorentzBoostXMatrix_isLorentz
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.lorentz_preserves_unitTimelike
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_boostX
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.sl2cLorentz_isLorentz
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_sl2c
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_lt_one_of_projection_spacelike
#print axioms InfoGeometry.Physics.RelativisticFMDGaussianCovariance.covariantGaussian_lt_one_of_ne_zero_projection
