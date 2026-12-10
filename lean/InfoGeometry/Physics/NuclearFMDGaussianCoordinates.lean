/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Real phase-space coordinates in an FMD Gaussian label

For a fixed complex Gaussian width `a` with positive real part, the standard
FMD complex centre `b = r + i * a * p` is equivalent to the real position and
momentum coordinates.  This is a finite-dimensional coordinate identity; it
does not identify the packet with a Penrose twistor or construct a Gaussian
wave function or its Hilbert-space inner product.
-/

namespace InfoGeometry.Physics.NuclearFMDGaussianCoordinates

noncomputable section

/-- Three real position coordinates (notation for `Fin 3 → ℝ`). -/
local notation "Position" => (Fin 3 → ℝ)

/-- Three real momentum coordinates (notation for `Fin 3 → ℝ`). -/
local notation "Momentum" => (Fin 3 → ℝ)

/-- The complex centre used to label a Gaussian packet at fixed width. -/
def complexCentre (a : ℂ) (r : Position) (p : Momentum) : Fin 3 → ℂ :=
  fun i => (r i : ℂ) + Complex.I * a * (p i : ℂ)

/-- Recover momentum from the imaginary part of the complex centre. -/
def recoverMomentum (a : ℂ) (b : Fin 3 → ℂ) : Momentum :=
  fun i => (b i).im / a.re

/-- Recover position after correcting for the imaginary part of the width. -/
def recoverPosition (a : ℂ) (b : Fin 3 → ℂ) : Position :=
  fun i => (b i).re + a.im * recoverMomentum a b i

/-- The imaginary coordinate of the FMD complex centre is `a.re * p`. -/
theorem complexCentre_im (a : ℂ) (r : Position) (p : Momentum) (i : Fin 3) :
    (complexCentre a r p i).im = a.re * p i := by
  simp [complexCentre, Complex.mul_re, Complex.mul_im]

/-- The real coordinate of the FMD complex centre is `r - a.im * p`. -/
theorem complexCentre_re (a : ℂ) (r : Position) (p : Momentum) (i : Fin 3) :
    (complexCentre a r p i).re = r i - a.im * p i := by
  simp [complexCentre, Complex.mul_re, Complex.mul_im]
  ring

/-- At fixed width with positive real part, the complex centre recovers the
original momentum exactly. -/
theorem recoverMomentum_complexCentre
    (a : ℂ) (r : Position) (p : Momentum) (ha : 0 < a.re) :
    recoverMomentum a (complexCentre a r p) = p := by
  funext i
  simp [recoverMomentum, complexCentre_im, ne_of_gt ha]

/-- At fixed width with positive real part, the complex centre recovers the
original position exactly. -/
theorem recoverPosition_complexCentre
    (a : ℂ) (r : Position) (p : Momentum) (ha : 0 < a.re) :
    recoverPosition a (complexCentre a r p) = r := by
  funext i
  rw [recoverPosition, recoverMomentum_complexCentre a r p ha, complexCentre_re]
  ring

/-- The published complex packet coordinate is injective in `(r,p)` when its
width is fixed and has positive real part. -/
theorem complexCentre_injective
    (a : ℂ) (ha : 0 < a.re) :
    Function.Injective (fun x : Position × Momentum =>
      complexCentre a x.1 x.2) := by
  intro x y h
  have hp := congrArg (recoverMomentum a) h
  have hr := congrArg (recoverPosition a) h
  simp only [recoverMomentum_complexCentre a _ _ ha,
    recoverPosition_complexCentre a _ _ ha] at hp hr
  exact Prod.ext hr hp

/-- A finite-coordinate Galilean boost of position and momentum.  This is an
affine action on the labels only; it makes no claim about time evolution of an
FMD state or invariance of its Hamiltonian. -/
def boostedCoordinates (t mass : ℝ) (velocity : Position)
    (r : Position) (p : Momentum) : Position × Momentum :=
  (fun i => r i + t * velocity i, fun i => p i + mass * velocity i)

/-- Under a position translation, the complex Gaussian centre translates by
the same real vector. -/
theorem complexCentre_positionTranslation (a : ℂ) (r : Position) (p : Momentum)
    (shift : Position) :
    complexCentre a (fun i => r i + shift i) p =
      fun i => complexCentre a r p i + (shift i : ℂ) := by
  funext i
  simp [complexCentre]
  ring

/-- A momentum translation adds the corresponding imaginary displacement to
the complex Gaussian centre. -/
theorem complexCentre_momentumTranslation (a : ℂ) (r : Position) (p : Momentum)
    (shift : Momentum) :
    complexCentre a r (fun i => p i + shift i) =
      fun i => complexCentre a r p i + Complex.I * a * (shift i : ℂ) := by
  funext i
  simp only [complexCentre]
  push_cast
  ring

/-- Exact covariance of the FMD complex-centre coordinate under the specified
finite-dimensional Galilean label boost. -/
theorem complexCentre_boostedCoordinates (a : ℂ) (t mass : ℝ)
    (velocity : Position) (r : Position) (p : Momentum) :
    complexCentre a (boostedCoordinates t mass velocity r p).1
        (boostedCoordinates t mass velocity r p).2 =
      fun i => complexCentre a r p i +
        (t * velocity i : ℂ) + Complex.I * a * (mass * velocity i : ℂ) := by
  funext i
  simp only [boostedCoordinates, complexCentre]
  push_cast
  ring

/-! ## Complex-width Gaussian exponent in real coordinates

These are finite-coordinate identities for the standard packet exponent
`-‖x - b‖²/(2a)` with `b = r + i a p`.  They do not assert a normalized
wavefunction or perform a Gaussian integral. -/

/-- One coordinate of the complex Gaussian exponent. -/
def gaussianExponentTerm (a : ℂ) (x r p : ℝ) : ℂ :=
  -(((x : ℂ) - ((r : ℂ) + Complex.I * a * (p : ℂ))) ^ 2) / (2 * a)

/-- The exact expansion separates the spatial Gaussian, linear momentum phase,
and the width-dependent constant. -/
theorem gaussianExponentTerm_expansion (a : ℂ) (x r p : ℝ) (ha : 0 < a.re) :
    gaussianExponentTerm a x r p =
      -(((x - r : ℝ) ^ 2 : ℂ) / (2 * a)) +
        Complex.I * (p * (x - r) : ℂ) + a * ((p ^ 2 : ℝ) : ℂ) / 2 := by
  have ha0 : a ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [ha]
  unfold gaussianExponentTerm
  push_cast
  field_simp [ha0]
  ring_nf
  rw [Complex.I_sq]
  ring_nf

/-- Effective real width for the spatial modulus of a packet with complex
width `a`; positivity of `a.re` makes it well-defined and positive. -/
def effectiveWidth (a : ℂ) : ℝ := (a.re ^ 2 + a.im ^ 2) / a.re

theorem effectiveWidth_pos (a : ℂ) (ha : 0 < a.re) : 0 < effectiveWidth a := by
  unfold effectiveWidth
  exact div_pos (by positivity) ha

/-- Taking the real part of the exponent expansion removes its linear phase
term.  The remaining momentum-dependent scalar is kept explicitly: it must
be accounted for when normalizing the packet modulus. -/
theorem gaussianExponentTerm_re_split (a : ℂ) (x r p : ℝ)
    (ha : 0 < a.re) :
    (gaussianExponentTerm a x r p).re =
      (-(((x - r : ℝ) ^ 2 : ℂ) / (2 * a))).re +
        (a * ((p ^ 2 : ℝ) : ℂ) / 2).re := by
  rw [gaussianExponentTerm_expansion a x r p ha]
  simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]

/-- The spatial term in the real part of the Gaussian exponent is exactly the
negative quadratic displacement divided by twice the effective width. -/
theorem gaussianExponentSpatial_re (a : ℂ) (x r : ℝ) (ha : 0 < a.re) :
    (-(((x - r : ℝ) ^ 2 : ℂ) / (2 * a))).re =
      -(x - r) ^ 2 / (2 * effectiveWidth a) := by
  let d : ℝ := x - r
  have hnorm : Complex.normSq (2 * a) =
      4 * (a.re ^ 2 + a.im ^ 2) := by
    rw [map_mul]
    simp [Complex.normSq_apply]
    ring
  have hsum : a.re ^ 2 + a.im ^ 2 ≠ 0 := by positivity
  rw [Complex.neg_re, Complex.div_re]
  have hre : ((d : ℂ) ^ 2).re = d ^ 2 := by
    change RCLike.re ((d : ℂ) ^ 2) = d ^ 2
    exact RCLike.re_ofReal_pow d 2
  have him : ((d : ℂ) ^ 2).im = 0 := by
    change RCLike.im ((d : ℂ) ^ 2) = 0
    exact RCLike.im_ofReal_pow d 2
  have hdenre : (2 * a).re = 2 * a.re := by
    simp
  have hdenim : (2 * a).im = 2 * a.im := by
    simp
  rw [hre, him, hdenre, hdenim, hnorm]
  dsimp [d, effectiveWidth]
  field_simp [hsum, ne_of_gt ha]
  ring

/-- The momentum-dependent scalar in the exponent contributes only through
the real part of the complex width. -/
theorem gaussianExponentTerm_momentum_re (a : ℂ) (p : ℝ) :
    (a * ((p ^ 2 : ℝ) : ℂ) / 2).re = a.re * p ^ 2 / 2 := by
  simp [Complex.mul_re]
  have hpRe : ((p : ℂ) ^ 2).re = p ^ 2 := by
    change RCLike.re ((p : ℂ) ^ 2) = p ^ 2
    exact RCLike.re_ofReal_pow p 2
  have hpIm : ((p : ℂ) ^ 2).im = 0 := by
    change RCLike.im ((p : ℂ) ^ 2) = 0
    exact RCLike.im_ofReal_pow p 2
  rw [hpRe, hpIm]
  ring

/-- Exact real-part formula for the complex-width FMD Gaussian exponent. The
spatial variance is `effectiveWidth a / 2`; the separate momentum term is the
normalization factor in the unnormalised packet modulus. -/
theorem gaussianExponentTerm_re_eq_effectiveWidth
    (a : ℂ) (x r p : ℝ) (ha : 0 < a.re) :
    (gaussianExponentTerm a x r p).re =
      -(x - r) ^ 2 / (2 * effectiveWidth a) + a.re * p ^ 2 / 2 := by
  rw [gaussianExponentTerm_re_split a x r p ha,
    gaussianExponentSpatial_re a x r ha,
    gaussianExponentTerm_momentum_re]

/-- Pointwise squared modulus of the unnormalised complex Gaussian packet.
The factor `exp (a.re * p^2)` is independent of position and is therefore
part of the normalization, while the position-dependent term has variance
`effectiveWidth a / 2`. -/
theorem gaussianExponentTerm_exp_norm_sq
    (a : ℂ) (x r p : ℝ) (ha : 0 < a.re) :
    ‖Complex.exp (gaussianExponentTerm a x r p)‖ ^ 2 =
      Real.exp (-(x - r) ^ 2 / effectiveWidth a + a.re * p ^ 2) := by
  rw [Complex.norm_exp, gaussianExponentTerm_re_eq_effectiveWidth a x r p ha]
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Normalizing the pointwise squared modulus by its value at the packet centre
cancels the momentum-dependent constant and leaves precisely the effective
real Gaussian envelope. -/
theorem gaussianExponentTerm_exp_norm_sq_center_ratio
    (a : ℂ) (x r p : ℝ) (ha : 0 < a.re) :
    ‖Complex.exp (gaussianExponentTerm a x r p)‖ ^ 2 /
        ‖Complex.exp (gaussianExponentTerm a r r p)‖ ^ 2 =
      Real.exp (-(x - r) ^ 2 / effectiveWidth a) := by
  rw [gaussianExponentTerm_exp_norm_sq a x r p ha,
    gaussianExponentTerm_exp_norm_sq a r r p ha]
  rw [← Real.exp_sub]
  congr 1
  ring

/-! ### Fisher score for the effective-width Gaussian model

The score and its Fisher moment are stated for a real Gaussian envelope
parameterized by `effectiveWidth a`.  The expectation theorem below makes the
centered second-moment law explicit rather than silently treating a formal
integral as evaluated.  `gaussianExponentTerm_exp_norm_sq` proves the
pointwise modulus profile, including its momentum-dependent constant. This
owner does not construct the probability law; separate owners prove those
analytic steps: `FMDGaussianMeasureMoments` constructs a normalized product
Gaussian measure and computes its moments, `FMDGaussianEnvelopeBridge` matches
packet intensity to its product PDF, and `FMDGaussianIntegralBridge` proves
the corresponding Fisher integral. These remain finite-packet results and do
not identify the measure with a many-body FMD state. -/

/-- Squared Euclidean distance from the FMD packet centre. -/
def spatialDistanceSq (r x : Position) : ℝ :=
  ∑ i : Fin 3, (x i - r i) ^ 2

/-- Coordinate score `∂ᵢ log ρ` for the real three-dimensional Gaussian envelope. -/
def fmdGaussianScore (a : ℂ) (r x : Position) (i : Fin 3) : ℝ :=
  -2 * (x i - r i) / effectiveWidth a

/-- The spatial Gaussian log-density up to an additive normalization constant. -/
def fmdGaussianLogDensity (a : ℂ) (r x : Position) : ℝ :=
  -spatialDistanceSq r x / effectiveWidth a

/-- Varying one coordinate of the log-density has derivative equal to the
corresponding score component. This connects the score used in the Fisher
integrand to an actual derivative of the Gaussian log-density. -/
theorem hasDerivAt_fmdGaussianLogDensity_coordinate
    (a : ℂ) (r x : Position) (ha : 0 < a.re) (i : Fin 3) :
    HasDerivAt (fun t : ℝ =>
      fmdGaussianLogDensity a r (Function.update x i t))
      (fmdGaussianScore a r x i) (x i) := by
  have hwidth : effectiveWidth a ≠ 0 := ne_of_gt (effectiveWidth_pos a ha)
  have hsplit (t : ℝ) :
      spatialDistanceSq r (Function.update x i t) =
        (t - r i) ^ 2 +
          ∑ j ∈ Finset.univ.erase i, (x j - r j) ^ 2 := by
    unfold spatialDistanceSq
    let f : Fin 3 → ℝ := fun j => (Function.update x i t j - r j) ^ 2
    let g : Fin 3 → ℝ := fun j => (x j - r j) ^ 2
    have hfg : ∀ j ∈ Finset.univ.erase i, f j = g j := by
      intro j hj
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [f, g, Function.update_of_ne hji]
    have hfgsum : (Finset.univ.erase i).sum f = (Finset.univ.erase i).sum g :=
      Finset.sum_congr rfl hfg
    have hf : (Finset.univ.erase i).sum f + f i = ∑ j : Fin 3, f j := by
      exact Finset.sum_erase_add (s := Finset.univ) (f := f) (a := i)
        (Finset.mem_univ i)
    change (∑ j : Fin 3, f j) = (t - r i) ^ 2 + (Finset.univ.erase i).sum g
    rw [← hf, hfgsum]
    calc
      (Finset.univ.erase i).sum g + f i =
          f i + (Finset.univ.erase i).sum g := by ring
      _ = (t - r i) ^ 2 + (Finset.univ.erase i).sum g := by
        simp [f, Function.update_self]
  let C : ℝ := ∑ j ∈ Finset.univ.erase i, (x j - r j) ^ 2
  have hderiv : HasDerivAt
      (fun t : ℝ => (-1 / effectiveWidth a) * ((t - r i) ^ 2 + C))
      ((-1 / effectiveWidth a) * (2 * (x i - r i))) (x i) := by
    have hlin : HasDerivAt (fun t : ℝ => t - r i) 1 (x i) :=
      (hasDerivAt_id (x i)).sub_const (r i)
    have hsq := hlin.pow 2
    have hadd := hsq.add_const C
    simpa [C] using hadd.const_mul (-1 / effectiveWidth a)
  convert hderiv using 1
  · funext t
    rw [fmdGaussianLogDensity, hsplit]
    dsimp [C]
    ring
  · dsimp [fmdGaussianScore]
    field_simp [hwidth]

/-- Squared Euclidean norm of the three-coordinate Gaussian score. -/
def fmdGaussianScoreSq (a : ℂ) (r x : Position) : ℝ :=
  ∑ i : Fin 3, (fmdGaussianScore a r x i) ^ 2

/-- Pointwise Fisher integrand is the squared displacement times `4 / a_eff²`. -/
theorem fmdGaussianScoreSq_eq (a : ℂ) (r x : Position) (ha : 0 < a.re) :
    fmdGaussianScoreSq a r x =
      (4 / effectiveWidth a ^ 2) * spatialDistanceSq r x := by
  unfold fmdGaussianScoreSq spatialDistanceSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hwidth : effectiveWidth a ≠ 0 := ne_of_gt (effectiveWidth_pos a ha)
  dsimp [fmdGaussianScore]
  field_simp [hwidth]; ring

/-- Exact three-dimensional Gaussian Fisher expectation, conditional on the
centered second-moment identity `E[|x-r|²] = 3 a_eff / 2`.  In particular,
the result does not assume or claim that an arbitrary linear functional is a
Gaussian integral; a concrete probability measure must establish `hMoment`. -/
theorem fmdGaussian_fisherExpectation
    (a : ℂ) (r : Position) (ha : 0 < a.re)
    (expectation : (Position → ℝ) →ₗ[ℝ] ℝ)
    (hMoment : expectation (fun x => spatialDistanceSq r x) =
      3 * effectiveWidth a / 2) :
    expectation (fmdGaussianScoreSq a r) = 6 / effectiveWidth a := by
  have hfun : fmdGaussianScoreSq a r =
      (4 / effectiveWidth a ^ 2) • (fun x => spatialDistanceSq r x) := by
    funext x
    rw [fmdGaussianScoreSq_eq a r x ha]
    simp [smul_eq_mul]
  rw [hfun, LinearMap.map_smul, hMoment]
  simp only [smul_eq_mul]
  have hwidth : effectiveWidth a ≠ 0 := ne_of_gt (effectiveWidth_pos a ha)
  field_simp [hwidth]; ring


end

end InfoGeometry.Physics.NuclearFMDGaussianCoordinates
