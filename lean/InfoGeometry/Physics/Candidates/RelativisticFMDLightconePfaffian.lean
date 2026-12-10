/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import InfoGeometry.Canonical.RealPauliPfaffianKernel

/-!
# Lightcone-circular Lorentz form, Pfaffian, and tube-cone inequalities

This candidate makes three finite scalar/matrix contracts precise. A naive
real 2-by-2 replacement of the transverse imaginary Pauli unit has determinant
signature `(2,2)`, not `(1,3)`. A skew 4-by-4 matrix with the standard
Pfaffian polynomial recovers the unsquared Lorentz quadratic. The tube cone
inequalities are stated in lightcone/circular coordinates.

The Pfaffian matrix below is the fixed-orientation real phase lift of the
symmetric Pauli representative: it is equivalently the correctly ordered left
product `Ω X` for the realified spin complex structure `Ω`. The lower-left
block is `ε R`, not `R εᵀ`. No claim about Lorentz-group congruence covariance,
twistor incidence, or analytic tube integrability is made here.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.RelativisticFMDLightconePfaffian

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ

/-- The naive real 2-by-2 lightcone matrix with transverse coordinates
`x ± y`. -/
def naiveRealPauli (t x y z : ℝ) : M2 :=
  !![t + z, x - y; x + y, t - z]

def det2 (A : M2) : ℝ := A 0 0 * A 1 1 - A 0 1 * A 1 0

def lorentzQuadratic (t x y z : ℝ) : ℝ := t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2

/-- The same Lorentz quadratic in lightcone coordinates. -/
def lightconeInterval (yPlus yMinus y1 y2 : ℝ) : ℝ :=
  yPlus * yMinus - y1 ^ 2 - y2 ^ 2

def det2Naive (t x y z : ℝ) : ℝ :=
  (t + z) * (t - z) - (x - y) * (x + y)

theorem det2_naive_eq (t x y z : ℝ) :
    det2 (naiveRealPauli t x y z) = det2Naive t x y z := by
  simp [det2, naiveRealPauli, det2Naive]

theorem det2_naive_split_signature (t x y z : ℝ) :
    det2Naive t x y z = t ^ 2 + y ^ 2 - x ^ 2 - z ^ 2 := by
  simp [det2Naive]
  ring

theorem det2_naive_defect (t x y z : ℝ) :
    det2Naive t x y z - lorentzQuadratic t x y z = 2 * y ^ 2 := by
  simp [det2Naive, lorentzQuadratic]
  ring

/-- The corrected 4-by-4 real skew matrix whose Pfaffian is the exact
lightcone-coordinate Lorentz quadratic. -/
def lightconePfaffianMatrix (t x y z : ℝ) : M4 :=
  !![0, -(t + z), y, -x;
    t + z, 0, x, y;
    -y, -x, 0, -(t - z);
    x, -y, t - z, 0]

/-- This corrected coordinate matrix is the existing real Pauli phase lift,
so its Pfaffian carrier is the repository's established `Matrix4`, not a new
Clifford representation. -/
theorem lightconePfaffianMatrix_eq_phasePauli (t x y z : ℝ) :
    lightconePfaffianMatrix t x y z =
      InfoGeometry.Canonical.RealPauliPfaffianKernel.phasePauli t x y z := by
  rw [InfoGeometry.Canonical.RealPauliPfaffianKernel.phasePauli_eq_skewMatrix4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lightconePfaffianMatrix,
      InfoGeometry.Canonical.MajoranaPfaffian4.skewMatrix4]

/-- Standard Pfaffian polynomial for a skew 4-by-4 matrix. -/
def pfaffian4 (A : M4) : ℝ :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

theorem lightconePfaffianMatrix_skew (t x y z : ℝ) :
    Matrix.transpose (lightconePfaffianMatrix t x y z) =
      -lightconePfaffianMatrix t x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lightconePfaffianMatrix, Matrix.transpose_apply, Matrix.neg_apply]

theorem lightconePfaffian_eq (t x y z : ℝ) :
    pfaffian4 (lightconePfaffianMatrix t x y z) =
      (t + z) * (t - z) - x ^ 2 - y ^ 2 := by
  norm_num [pfaffian4, lightconePfaffianMatrix]
  ring

theorem lightconePfaffian_eq_lorentzQuadratic (t x y z : ℝ) :
    pfaffian4 (lightconePfaffianMatrix t x y z) = lorentzQuadratic t x y z := by
  rw [lightconePfaffian_eq]
  simp [lorentzQuadratic]
  ring

/-- The Pauli lightcone coordinates and circular transverse radius determine
the same Lorentz quadratic. -/
def tubeDeterminant (yPlus yMinus y1 y2 : ℝ) : ℝ :=
  yPlus * yMinus - (y1 ^ 2 + y2 ^ 2)

def InForwardTubeCone (yPlus yMinus y1 y2 : ℝ) : Prop :=
  0 < yPlus ∧ 0 < tubeDeterminant yPlus yMinus y1 y2

theorem forwardTubeCone_implies_yMinus_pos {yPlus yMinus y1 y2 : ℝ}
    (h : InForwardTubeCone yPlus yMinus y1 y2) : 0 < yMinus := by
  rcases h with ⟨hplus, hdet⟩
  by_contra hnot
  have hminus : yMinus ≤ 0 := le_of_not_gt hnot
  have hprod : yPlus * yMinus ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hplus) hminus
  have hrad : 0 ≤ y1 ^ 2 + y2 ^ 2 :=
    add_nonneg (sq_nonneg y1) (sq_nonneg y2)
  dsimp [tubeDeterminant] at hdet
  linarith

/-- The usual future timelike cone in `(t,x,y,z)` coordinates is exactly the
lightcone-coordinate condition `yPlus > 0` and positive Lorentz interval.
The second null coordinate is forced positive by the determinant inequality. -/
theorem futureTimelike_iff_lightconeCone (yPlus yMinus y1 y2 : ℝ) :
    (0 < (yPlus + yMinus) / 2 ∧
      0 < lorentzQuadratic ((yPlus + yMinus) / 2) y1 y2
        ((yPlus - yMinus) / 2)) ↔
      InForwardTubeCone yPlus yMinus y1 y2 := by
  have hinterval :
      lorentzQuadratic ((yPlus + yMinus) / 2) y1 y2
          ((yPlus - yMinus) / 2) =
        lightconeInterval yPlus yMinus y1 y2 := by
    dsimp [lorentzQuadratic, lightconeInterval]
    ring
  constructor
  · rintro ⟨ht, hq⟩
    have hq' : 0 < lightconeInterval yPlus yMinus y1 y2 := by
      rw [← hinterval]
      exact hq
    have hprod : 0 < yPlus * yMinus := by
      dsimp [lightconeInterval] at hq'
      nlinarith [sq_nonneg y1, sq_nonneg y2]
    have hplus : 0 < yPlus := by
      by_contra hnot
      have hple : yPlus ≤ 0 := le_of_not_gt hnot
      have hminus : yMinus < 0 := by
        by_contra hmnot
        have hmge : 0 ≤ yMinus := le_of_not_gt hmnot
        have hbad : yPlus * yMinus ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hple hmge
        linarith
      nlinarith
    have hdet : 0 < tubeDeterminant yPlus yMinus y1 y2 := by
      dsimp [tubeDeterminant, lightconeInterval] at hq' ⊢
      nlinarith
    exact ⟨hplus, hdet⟩
  · intro h
    rcases h with ⟨hplus, hdet⟩
    have hminus : 0 < yMinus := forwardTubeCone_implies_yMinus_pos ⟨hplus, hdet⟩
    have ht : 0 < (yPlus + yMinus) / 2 := by positivity
    have hq : 0 < lorentzQuadratic ((yPlus + yMinus) / 2) y1 y2
        ((yPlus - yMinus) / 2) := by
      rw [hinterval]
      dsimp [tubeDeterminant, lightconeInterval] at hdet ⊢
      nlinarith
    exact ⟨ht, hq⟩

theorem pureTransverse_tubeDet_negative (r : ℝ) (hr : r ≠ 0) :
    tubeDeterminant 0 0 r 0 < 0 := by
  simp [tubeDeterminant]
  nlinarith [sq_pos_of_ne_zero hr]

theorem pureTransverse_not_in_forwardTubeCone :
    ¬ InForwardTubeCone 0 0 1 0 := by
  intro h
  rcases h with ⟨hplus, _⟩
  exact (lt_irrefl 0) hplus

theorem nullBoundary_has_zeroDeterminant (yPlus yMinus y1 y2 : ℝ)
    (h : yPlus * yMinus = y1 ^ 2 + y2 ^ 2) :
    tubeDeterminant yPlus yMinus y1 y2 = 0 := by
  simp [tubeDeterminant, h]

/-- Real and imaginary parts of the upper-right entry of `X + iY`, in the
lightcone/circular Pauli coordinates. -/
def upperRightTubePlus (x1 x2 y1 y2 : ℝ) : ℝ × ℝ :=
  (x1 + y2, y1 - x2)

/-- Real and imaginary parts of the lower-left entry of `X + iY`. -/
def lowerLeftTubePlus (x1 x2 y1 y2 : ℝ) : ℝ × ℝ :=
  (x1 - y2, x2 + y1)

/-- The upper-right corner vanishes exactly on one transverse phase-lock
slice. This is a matrix-corner condition, independent of causal tube
membership. -/
theorem upperRightTubePlus_eq_zero_iff (x1 x2 y1 y2 : ℝ) :
    upperRightTubePlus x1 x2 y1 y2 = (0, 0) ↔
      y1 = x2 ∧ y2 = -x1 := by
  simp [upperRightTubePlus]
  constructor <;> intro h
  · constructor <;> linarith
  · rcases h with ⟨h1, h2⟩
    constructor <;> linarith

/-- The lower-left corner vanishes exactly on the opposite transverse
phase-lock slice, again without changing the cone condition on `Y`. -/
theorem lowerLeftTubePlus_eq_zero_iff (x1 x2 y1 y2 : ℝ) :
    lowerLeftTubePlus x1 x2 y1 y2 = (0, 0) ↔
      y1 = -x2 ∧ y2 = x1 := by
  simp [lowerLeftTubePlus]
  constructor <;> intro h
  · constructor <;> linarith
  · rcases h with ⟨h1, h2⟩
    constructor <;> linarith

/-- A point in the complexified lightcone Pauli chart, stored as real
coordinates for its Hermitian real and imaginary parts. -/
local notation "TubeCoordinates" => (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)

private def tcXPlus (z : TubeCoordinates) : ℝ := z.1.1
private def tcXMinus (z : TubeCoordinates) : ℝ := z.1.2.1
private def tcX1 (z : TubeCoordinates) : ℝ := z.1.2.2.1
private def tcX2 (z : TubeCoordinates) : ℝ := z.1.2.2.2
private def tcYPlus (z : TubeCoordinates) : ℝ := z.2.1
private def tcYMinus (z : TubeCoordinates) : ℝ := z.2.2.1
private def tcY1 (z : TubeCoordinates) : ℝ := z.2.2.2.1
private def tcY2 (z : TubeCoordinates) : ℝ := z.2.2.2.2

/-- Spatial parity swaps the two longitudinal null coordinates and reverses
the transverse coordinates in both real and imaginary parts. -/
def spatialParity (z : TubeCoordinates) : TubeCoordinates :=
  ((tcXMinus z, tcXPlus z, -tcX1 z, -tcX2 z),
    (tcYMinus z, tcYPlus z, -tcY1 z, -tcY2 z))

/-- Hermitian conjugation of `X + iY` fixes the Hermitian real part and
reverses the imaginary part. -/
def hermitianTubeConjugate (z : TubeCoordinates) : TubeCoordinates :=
  ((tcXPlus z, tcXMinus z, tcX1 z, tcX2 z), (-tcYPlus z, -tcYMinus z, -tcY1 z, -tcY2 z))

/-- The coordinate action corresponding to negating the whole complex tube
point, keeping it distinct from Hermitian conjugation. -/
def cptTubeNegation (z : TubeCoordinates) : TubeCoordinates :=
  ((-tcXPlus z, -tcXMinus z, -tcX1 z, -tcX2 z),
    (-tcYPlus z, -tcYMinus z, -tcY1 z, -tcY2 z))

def tubeCoordinatesForward (z : TubeCoordinates) : Prop :=
  InForwardTubeCone (tcYPlus z) (tcYMinus z) (tcY1 z) (tcY2 z)

def tubeCoordinatesBackward (z : TubeCoordinates) : Prop :=
  InForwardTubeCone (-tcYPlus z) (-tcYMinus z) (-tcY1 z) (-tcY2 z)

/-- Spatial parity preserves the forward cone. Positivity of the swapped
`yMinus` follows from the forward-cone hypotheses. -/
theorem spatialParity_preserves_forwardTube (z : TubeCoordinates)
    (h : tubeCoordinatesForward z) :
    tubeCoordinatesForward (spatialParity z) := by
  rcases h with ⟨hyPlus, hdet⟩
  have hyMinus : 0 < tcYMinus z :=
    forwardTubeCone_implies_yMinus_pos ⟨hyPlus, hdet⟩
  refine ⟨hyMinus, ?_⟩
  simpa [tubeCoordinatesForward, spatialParity, tubeDeterminant,
    tcYPlus, tcYMinus, tcY1, tcY2,
    add_comm, add_left_comm, add_assoc, mul_comm] using hdet

/-- Hermitian conjugation exchanges the forward and backward tube cones while
fixing all real-part coordinates. -/
theorem hermitianConjugate_forward_to_backward (z : TubeCoordinates)
    (h : tubeCoordinatesForward z) :
    tubeCoordinatesBackward (hermitianTubeConjugate z) := by
  simpa [tubeCoordinatesForward, tubeCoordinatesBackward,
    hermitianTubeConjugate, tcYPlus, tcYMinus, tcY1, tcY2] using h

/-- Negating the whole complex point also exchanges forward and backward
cones, but unlike Hermitian conjugation it negates the real part as well. -/
theorem cptNegation_forward_to_backward (z : TubeCoordinates)
    (h : tubeCoordinatesForward z) :
    tubeCoordinatesBackward (cptTubeNegation z) := by
  simpa [tubeCoordinatesForward, tubeCoordinatesBackward, cptTubeNegation,
    tcYPlus, tcYMinus, tcY1, tcY2] using h

/-- Coordinate-level audit: Hermitian conjugation fixes the real lightcone
part, while CPT negation reverses it. Both reverse the tube imaginary part. -/
theorem hermitian_and_cpt_real_part_audit (z : TubeCoordinates) :
    tcXPlus (hermitianTubeConjugate z) = tcXPlus z ∧
    tcXMinus (hermitianTubeConjugate z) = tcXMinus z ∧
    tcXPlus (cptTubeNegation z) = -tcXPlus z ∧
    tcXMinus (cptTubeNegation z) = -tcXMinus z ∧
    tcYPlus (hermitianTubeConjugate z) = -tcYPlus z ∧
    tcYPlus (cptTubeNegation z) = -tcYPlus z := by
  simp [hermitianTubeConjugate, cptTubeNegation, tcXPlus, tcXMinus, tcYPlus]

/-- The determinant of the imaginary Hermitian part depends on transverse
coordinates only through their squared radius, so reversing transverse
phase-locking leaves the tube cone unchanged. -/
theorem tubeDeterminant_transverse_negation (yPlus yMinus y1 y2 : ℝ) :
    tubeDeterminant yPlus yMinus (-y1) (-y2) =
      tubeDeterminant yPlus yMinus y1 y2 := by
  simp [tubeDeterminant]

/-- A forward-tube point can have a nonzero, full upper-right and lower-left
transverse entry: triangular shear is not equivalent to forward-tube
membership. -/
theorem forwardTube_not_forced_triangular :
    InForwardTubeCone 1 1 0 0 ∧
    upperRightTubePlus 1 0 0 0 = (1, 0) ∧
    lowerLeftTubePlus 1 0 0 0 = (1, 0) := by
  norm_num [InForwardTubeCone, tubeDeterminant, upperRightTubePlus,
    lowerLeftTubePlus]

/-- Reversing the transverse imaginary part flips which corner vanishes while
preserving a fixed forward-cone point (`yPlus = 1`, `yMinus = 2`). -/
theorem transverse_phase_lock_flip_same_tube :
    InForwardTubeCone 1 2 0 (-1) ∧
    InForwardTubeCone 1 2 0 1 ∧
    upperRightTubePlus 1 0 0 (-1) = (0, 0) ∧
    lowerLeftTubePlus 1 0 0 1 = (0, 0) := by
  norm_num [InForwardTubeCone, tubeDeterminant, upperRightTubePlus,
    lowerLeftTubePlus]

end InfoGeometry.Physics.RelativisticFMDLightconePfaffian
