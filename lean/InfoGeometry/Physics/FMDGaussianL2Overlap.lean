/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.FMDGaussianWavefunction
import InfoGeometry.Analysis.RealGaussianPairIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.GramMatrix
set_option autoImplicit false

/-!
# FMD Gaussian packets as actual L² vectors

The normalized packet from `FMDGaussianWavefunction` has finite L² norm on
Lebesgue space. This file places it in Mathlib's L² carrier and defines the
actual one-particle overlap as the L² inner product. This is the carrier-level
input needed before Slater overlap determinants can be instantiated. It also
computes the overlap for real widths and zero momentum; general distinct complex
packets and many-body currents remain separate questions.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFMDGaussianCoordinates

local notation "Position" => (Fin 3 → ℝ)

open MeasureTheory
open scoped NNReal BigOperators ComplexConjugate
open scoped ComplexOrder MatrixOrder
open InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge

/-- The normalized FMD packet is square-integrable with respect to Lebesgue
volume. Its squared modulus has integral one, so the L² membership is proved
from the actual Gaussian packet rather than assumed. -/
theorem fmdGaussianWavefunction_memLp_two (a : ℂ) (r k : Position)
    (ha : 0 < a.re) :
    MemLp (fmdGaussianWavefunction a r k ha) 2 (volume : Measure Position) := by
  have hcont : Continuous (fmdGaussianWavefunction a r k ha) := by
    fun_prop [fmdGaussianWavefunction, fmdComplexExponent, complexCentre]
  have hint :
      Integrable (fun x : Position => ‖fmdGaussianWavefunction a r k ha x‖ ^ 2)
        (volume : Measure Position) := by
    apply Integrable.of_integral_ne_zero
    rw [fmdGaussianWavefunction_integral_norm_sq a r k ha]
    norm_num
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 hint

/-- The concrete normalized FMD packet, represented as an element of
Mathlib's complex L² space over three-dimensional Lebesgue position space. -/
def fmdGaussianWavefunctionL2 (a : ℂ) (r k : Position)
    (ha : 0 < a.re) : Position →₂[(volume : Measure Position)] ℂ :=
  (fmdGaussianWavefunction_memLp_two a r k ha).toLp
    (fmdGaussianWavefunction a r k ha)

@[simp] theorem fmdGaussianWavefunctionL2_ae (a : ℂ) (r k : Position)
    (ha : 0 < a.re) :
    fmdGaussianWavefunctionL2 a r k ha =ᵐ[volume]
      fmdGaussianWavefunction a r k ha :=
  (fmdGaussianWavefunction_memLp_two a r k ha).coeFn_toLp

/-- The actual one-particle FMD overlap: the complex L² inner product of the
two normalized Gaussian wavefunctions. -/
def fmdGaussianPacketOverlap (a₁ : ℂ) (r₁ k₁ : Position) (ha₁ : 0 < a₁.re)
    (a₂ : ℂ) (r₂ k₂ : Position) (ha₂ : 0 < a₂.re) : ℂ :=
  inner ℂ (fmdGaussianWavefunctionL2 a₁ r₁ k₁ ha₁)
    (fmdGaussianWavefunctionL2 a₂ r₂ k₂ ha₂)

/-- Normalization of the packet is reflected by the actual L² overlap:
the diagonal of the one-particle overlap kernel is exactly one. -/
theorem fmdGaussianPacketOverlap_self (a : ℂ) (r k : Position) (ha : 0 < a.re) :
    fmdGaussianPacketOverlap a r k ha a r k ha = 1 := by
  rw [fmdGaussianPacketOverlap, MeasureTheory.L2.inner_def]
  have hrep := fmdGaussianWavefunctionL2_ae a r k ha
  have hcongr : (fun x : Position =>
      inner ℂ (fmdGaussianWavefunctionL2 a r k ha x)
        (fmdGaussianWavefunctionL2 a r k ha x)) =ᵐ[volume]
      (fun x : Position => ‖fmdGaussianWavefunction a r k ha x‖ ^ 2) := by
    filter_upwards [hrep] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [integral_congr_ae hcongr]
  simp_rw [← Complex.ofReal_pow]
  calc
    ∫ x : Position, (↑(‖fmdGaussianWavefunction a r k ha x‖ ^ 2) : ℂ) ∂volume =
        (↑(∫ x : Position, ‖fmdGaussianWavefunction a r k ha x‖ ^ 2 ∂volume) : ℂ) := by
      exact integral_complex_ofReal
    _ = 1 := by rw [fmdGaussianWavefunction_integral_norm_sq a r k ha]; norm_num

/-- The width-only factor from the unnormalized three-dimensional Gaussian
integral, expressed over positive real widths. It is not by itself the overlap
of the normalized packet vectors. -/
def fmdRawGaussianOverlapWidthFactor (a₁ a₂ : ℝ) : ℝ :=
  (Real.sqrt (2 * a₁ * a₂ / (a₁ + a₂))) ^ 3

/-- At equal width `2`, the raw width factor is not the normalized packet
self-overlap. This is a concrete counterexample to using that raw factor as the
normalized FMD overlap without the packet normalization constants. -/
theorem fmdRawGaussianOverlapWidthFactor_two_ne_one :
    fmdRawGaussianOverlapWidthFactor 2 2 ≠ 1 := by
  have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hraw : fmdRawGaussianOverlapWidthFactor 2 2 = (Real.sqrt 2) ^ 3 := by
    norm_num [fmdRawGaussianOverlapWidthFactor]
  rw [hraw]
  intro h
  have hlinear : 2 * Real.sqrt 2 = 1 := by
    calc
      2 * Real.sqrt 2 = Real.sqrt 2 * (Real.sqrt 2) ^ 2 := by rw [hsquare]; ring
      _ = (Real.sqrt 2) ^ 3 := by ring
      _ = 1 := h
  nlinarith [hsquare, hlinear]

/-- The normalized FMD self-overlap and the raw width factor disagree in an
explicit real-width case, recording the missing normalization in the proposed
width-only formula. -/
theorem fmdGaussianPacketOverlap_two_self_not_rawWidthFactor (r : Position) :
    fmdGaussianPacketOverlap (2 : ℂ) r 0 (by norm_num)
        (2 : ℂ) r 0 (by norm_num) = 1 ∧
      fmdGaussianPacketOverlap (2 : ℂ) r 0 (by norm_num)
        (2 : ℂ) r 0 (by norm_num) ≠ fmdRawGaussianOverlapWidthFactor 2 2 := by
  constructor
  · exact fmdGaussianPacketOverlap_self (2 : ℂ) r 0 (by norm_num)
  · rw [fmdGaussianPacketOverlap_self (2 : ℂ) r 0 (by norm_num)]
    exact Ne.symm (by exact_mod_cast fmdRawGaussianOverlapWidthFactor_two_ne_one)

theorem fmdGaussianPacketOverlap_conj_symm
    (a₁ : ℂ) (r₁ k₁ : Position) (ha₁ : 0 < a₁.re)
    (a₂ : ℂ) (r₂ k₂ : Position) (ha₂ : 0 < a₂.re) :
    fmdGaussianPacketOverlap a₁ r₁ k₁ ha₁ a₂ r₂ k₂ ha₂ =
      star (fmdGaussianPacketOverlap a₂ r₂ k₂ ha₂ a₁ r₁ k₁ ha₁) := by
  unfold fmdGaussianPacketOverlap
  change inner ℂ (fmdGaussianWavefunctionL2 a₁ r₁ k₁ ha₁)
      (fmdGaussianWavefunctionL2 a₂ r₂ k₂ ha₂) =
    star (inner ℂ (fmdGaussianWavefunctionL2 a₂ r₂ k₂ ha₂)
      (fmdGaussianWavefunctionL2 a₁ r₁ k₁ ha₁))
  exact @inner_conj_symm ℂ (Position →₂[(volume : Measure Position)] ℂ)
    _ _ _ (fmdGaussianWavefunctionL2 a₁ r₁ k₁ ha₁)
      (fmdGaussianWavefunctionL2 a₂ r₂ k₂ ha₂) |>.symm

private theorem fmdComplexExponent_realWidth_zeroMomentum
    (a : ℝ) (ha : 0 < a) (x r : Position) :
    fmdComplexExponent (a : ℂ) x r 0 =
      (-(∑ i : Fin 3, (x i - r i) ^ 2) / (2 * a) : ℝ) := by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have hwidth : fmdEffWidth (a : ℂ) = a := by
    simp [fmdEffWidth]
    field_simp [ha.ne']
  apply Complex.ext
  · rw [Complex.ofReal_re, fmdComplexExponent_re (a : ℂ) haC x r (0 : Position), hwidth]
    simp
  · rw [Complex.ofReal_im, fmdComplexExponent_im (a : ℂ) haC x r (0 : Position)]
    simp

private theorem realGaussianExponent_eq_productEnvelope
    (a : ℝ) (ha : 0 < a) (x r : Position) :
    Real.exp (-(∑ i : Fin 3, (x i - r i) ^ 2) / (2 * a)) =
      InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
        (fun _ : Fin 3 => a⁻¹) r x := by
  have hsum :
      -(∑ i : Fin 3, (x i - r i) ^ 2) / (2 * a) =
        ∑ i : Fin 3, (-(a⁻¹) * (x i - r i) ^ 2 / 2) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [ha.ne']
  rw [hsum, Real.exp_sum,
    InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope]
  simp [InfoGeometry.Analysis.RealGaussianPairIntegrals.envelope]

/-- At real width and zero momentum, the normalized packet is its scalar
normalization times the real product-Gaussian envelope. -/
theorem fmdGaussianWavefunction_realWidth_zeroMomentum
    (a : ℝ) (ha : 0 < a) (r x : Position) :
    fmdGaussianWavefunction (a : ℂ) r 0 (by simpa using ha) x =
      ((fmdGaussianWaveNormalization (a : ℂ) r 0 (by simpa using ha) *
        InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
          (fun _ : Fin 3 => a⁻¹) r x : ℝ) : ℂ) := by
  rw [fmdGaussianWavefunction,
    fmdComplexExponent_realWidth_zeroMomentum a ha x r]
  rw [← Complex.ofReal_exp]
  rw [realGaussianExponent_eq_productEnvelope a ha x r]
  push_cast
  ring

/-- Closed-form L² overlap of two normalized Gaussian packets with real
widths and zero momenta, expressed through the repository's product-Gaussian
overlap integral. -/
theorem fmdGaussianPacketOverlap_realWidth_zeroMomentum
    (a₁ a₂ : ℝ) (r₁ r₂ : Position) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    fmdGaussianPacketOverlap (a₁ : ℂ) r₁ 0 (by simpa using ha₁)
      (a₂ : ℂ) r₂ 0 (by simpa using ha₂) =
      ((fmdGaussianWaveNormalization (a₁ : ℂ) r₁ 0 (by simpa using ha₁) *
        fmdGaussianWaveNormalization (a₂ : ℂ) r₂ 0 (by simpa using ha₂) *
        InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
          (fun _ : Fin 3 => a₁⁻¹) (fun _ : Fin 3 => a₂⁻¹) r₁ r₂ : ℝ) : ℂ) := by
  let h₁ : 0 < (a₁ : ℂ).re := by simpa using ha₁
  let h₂ : 0 < (a₂ : ℂ).re := by simpa using ha₂
  let n₁ := fmdGaussianWaveNormalization (a₁ : ℂ) r₁ 0 h₁
  let n₂ := fmdGaussianWaveNormalization (a₂ : ℂ) r₂ 0 h₂
  rw [fmdGaussianPacketOverlap, MeasureTheory.L2.inner_def]
  have hrep₁ := fmdGaussianWavefunctionL2_ae (a₁ : ℂ) r₁ 0 h₁
  have hrep₂ := fmdGaussianWavefunctionL2_ae (a₂ : ℂ) r₂ 0 h₂
  have hpoint :
      (fun x : Position => inner ℂ
        (fmdGaussianWavefunctionL2 (a₁ : ℂ) r₁ 0 h₁ x)
        (fmdGaussianWavefunctionL2 (a₂ : ℂ) r₂ 0 h₂ x)) =ᵐ[volume]
      (fun x : Position =>
        ((n₁ * n₂ *
          (InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
            (fun _ : Fin 3 => a₁⁻¹) r₁ x *
           InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
            (fun _ : Fin 3 => a₂⁻¹) r₂ x) : ℝ) : ℂ)) := by
    filter_upwards [hrep₁, hrep₂] with x hx₁ hx₂
    rw [hx₁, hx₂,
      fmdGaussianWavefunction_realWidth_zeroMomentum a₁ ha₁ r₁ x,
      fmdGaussianWavefunction_realWidth_zeroMomentum a₂ ha₂ r₂ x]
    simp [RCLike.inner_apply, Complex.conj_ofReal, n₁, n₂]; ring
  rw [integral_congr_ae hpoint, integral_complex_ofReal, integral_const_mul]
  rw [InfoGeometry.Analysis.RealGaussianPairIntegrals.integral_product_pair
    (a := fun _ : Fin 3 => a₁⁻¹)
    (b := fun _ : Fin 3 => a₂⁻¹)
    (by intro i; exact inv_pos.mpr ha₁)
    (by intro i; exact inv_pos.mpr ha₂) r₁ r₂]

/-- The finite Gram matrix of an actual family of normalized FMD packets.
Its entries are L² overlaps, so this is a concrete matrix carrier that can
be passed to determinant and generalized-eigenproblem results. -/
def fmdGaussianPacketGram (n : ℕ) (a : Fin n → ℂ) (r k : Fin n → Position)
    (ha : ∀ i, 0 < (a i).re) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => fmdGaussianPacketOverlap (a i) (r i) (k i) (ha i)
    (a j) (r j) (k j) (ha j)

/-- Gram symmetry for the finite family of actual Gaussian packets. -/
theorem fmdGaussianPacketGram_isHermitian (n : ℕ) (a : Fin n → ℂ)
    (r k : Fin n → Position)
    (ha : ∀ i, 0 < (a i).re) :
    Matrix.conjTranspose (fmdGaussianPacketGram n a r k ha) =
      fmdGaussianPacketGram n a r k ha := by
  ext i j
  change star (fmdGaussianPacketOverlap (a j) (r j) (k j) (ha j)
      (a i) (r i) (k i) (ha i)) =
    fmdGaussianPacketOverlap (a i) (r i) (k i) (ha i)
      (a j) (r j) (k j) (ha j)
  exact (fmdGaussianPacketOverlap_conj_symm
    (a i) (r i) (k i) (ha i) (a j) (r j) (k j) (ha j)).symm

/-- Every packet contributes unit diagonal to the actual FMD Gram matrix. -/
theorem fmdGaussianPacketGram_diagonal (n : ℕ) (a : Fin n → ℂ)
    (r k : Fin n → Position)
    (ha : ∀ i, 0 < (a i).re) (i : Fin n) :
    fmdGaussianPacketGram n a r k ha i i = 1 := by
  exact fmdGaussianPacketOverlap_self (a i) (r i) (k i) (ha i)

/-- Positivity of the finite packet Gram matrix, inherited from the native
Hilbert-space Gram matrix theorem for the actual `L²` packet vectors. -/
theorem fmdGaussianPacketGram_posSemidef (n : ℕ) (a : Fin n → ℂ)
    (r k : Fin n → Position) (ha : ∀ i, 0 < (a i).re) :
    @Matrix.PosSemidef (Fin n) ℂ Complex.instRCLike.toDivisionRing.toRing
      RCLike.toPartialOrder Complex.instRCLike.toStarRing
      (fmdGaussianPacketGram n a r k ha) := by
  change @Matrix.PosSemidef (Fin n) ℂ Complex.instRCLike.toDivisionRing.toRing
      RCLike.toPartialOrder Complex.instRCLike.toStarRing
      (Matrix.gram ℂ (fun i : Fin n =>
        fmdGaussianWavefunctionL2 (a i) (r i) (k i) (ha i)))
  exact Matrix.posSemidef_gram ℂ
    (fun i : Fin n => fmdGaussianWavefunctionL2 (a i) (r i) (k i) (ha i))

/-- The determinant of the actual packet overlap matrix is nonzero exactly
when the normalized packet vectors are linearly independent in L². This is
the Slater-overlap nondegeneracy criterion for this concrete packet family. -/
theorem fmdGaussianPacketGram_det_ne_zero_iff_linearIndependent
    (n : ℕ) (a : Fin n → ℂ) (r k : Fin n → Position)
    (ha : ∀ i, 0 < (a i).re) :
    (fmdGaussianPacketGram n a r k ha).det ≠ 0 ↔
      LinearIndependent ℂ (fun i : Fin n =>
        fmdGaussianWavefunctionL2 (a i) (r i) (k i) (ha i)) := by
  change (Matrix.gram ℂ (fun i : Fin n =>
      fmdGaussianWavefunctionL2 (a i) (r i) (k i) (ha i))).det ≠ 0 ↔ _
  exact Matrix.det_gram_ne_zero_iff_linearIndependent

private lemma hasDerivAt_cexp_comp {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => Complex.exp (g s)) (Complex.exp (g t) * g') t :=
  (Complex.hasDerivAt_exp (g t)).comp t hg

/-- The pointwise probability current of the normalized, actual FMD Gaussian
packet is its density times the derivative of its phase. The derivative is
computed from the complex packet itself; the right hand side is the exact
Galilean momentum-plus-chirp factor. -/
theorem fmdGaussianWavefunction_current_density
    (a : ℂ) (ha : 0 < a.re) (r k : Position) (x : Position) (i : Fin 3) :
    (star (fmdGaussianWavefunction a r k ha x) *
      deriv (fun t : ℝ =>
        fmdGaussianWavefunction a r k ha (Function.update x i t)) (x i)).im =
      fmdGaussianProductPDF a r x ha *
        (k i + (a.im / (a.re ^ 2 + a.im ^ 2)) * (x i - r i)) := by
  let phaseSlope := k i + (a.im / (a.re ^ 2 + a.im ^ 2)) * (x i - r i)
  have hExponent := fmdComplexExponent_hasDerivAt_realCoordinate a ha x r k i
  have hPacket : HasDerivAt
      (fun t : ℝ => fmdGaussianWavefunction a r k ha (Function.update x i t))
      (fmdGaussianWavefunction a r k ha x *
        (-(x i - r i) / fmdEffWidth a + Complex.I * phaseSlope)) (x i) := by
    have hexp : HasDerivAt
        (fun t : ℝ => Complex.exp
          (fmdComplexExponent a (Function.update x i t) r k))
        (Complex.exp (fmdComplexExponent a x r k) *
          (-(x i - r i) / fmdEffWidth a + Complex.I * phaseSlope)) (x i) := by
      have h0 := hasDerivAt_cexp_comp hExponent
      rw [Function.update_eq_self] at h0
      exact h0.congr_deriv (by simp [phaseSlope])
    have hnorm := hexp.const_mul (fmdGaussianWaveNormalization a r k ha : ℂ)
    have hfn : (fun t : ℝ => fmdGaussianWavefunction a r k ha (Function.update x i t)) =
        fun t => (fmdGaussianWaveNormalization a r k ha : ℂ) *
          Complex.exp (fmdComplexExponent a (Function.update x i t) r k) := rfl
    rw [hfn]
    exact hnorm.congr_deriv (by
      simp only [fmdGaussianWavefunction]; ring)
  have hCurrent :
      (star (fmdGaussianWavefunction a r k ha x) *
        deriv (fun t : ℝ => fmdGaussianWavefunction a r k ha
          (Function.update x i t)) (x i)).im =
        Complex.normSq (fmdGaussianWavefunction a r k ha x) * phaseSlope := by
    rw [hPacket.deriv]
    have halg (z d : ℂ) : (star z * (z * d)).im =
        Complex.normSq z * d.im := by
      have hnorm : (Complex.normSq z : ℂ) = star z * z :=
        Complex.normSq_eq_conj_mul_self
      calc
        (star z * (z * d)).im = ((star z * z) * d).im := by rw [← mul_assoc]
        _ = ((Complex.normSq z : ℂ) * d).im := by rw [← hnorm]
        _ = Complex.normSq z * d.im := by simp [Complex.mul_im]
    rw [halg]
    have him : (-(x i - r i) / fmdEffWidth a + Complex.I * phaseSlope).im =
        phaseSlope := by
      rw [Complex.add_im]
      simp [Complex.mul_im]
    rw [him]
  rw [hCurrent, Complex.normSq_eq_norm_sq,
    fmdGaussianWavefunction_norm_sq a r k ha x]

/-- The physical probability-current component `(ℏ/m) Im(conj ψ ∂ᵢψ)` of
the actual normalized packet is exactly its density times the repository's
Galilean FMD velocity. This identifies the pointwise wavefunction current,
not only the phase-gradient formula. -/
theorem fmdGaussianProbabilityCurrent_eq_density_mul_velocity
    (ℏ m : ℝ) (a : ℂ) (ha : 0 < a.re) (r k : Position)
    (x : Position) (i : Fin 3) :
    (ℏ / m) *
      (star (fmdGaussianWavefunction a r k ha x) *
        deriv (fun t : ℝ =>
          fmdGaussianWavefunction a r k ha (Function.update x i t)) (x i)).im =
      fmdGaussianProductPDF a r x ha * fmdGaussianVelocity ℏ m a x r k i := by
  rw [fmdGaussianWavefunction_current_density]
  simp [InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge.fmdGaussianVelocity]
  ring

end InfoGeometry.Physics.NuclearFMDGaussianCoordinates

end noncomputable section
