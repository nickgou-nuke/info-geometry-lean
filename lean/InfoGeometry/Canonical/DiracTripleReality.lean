/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EmergentGravity
import InfoGeometry.Canonical.TorsionSpinorEinsteinFinite
import InfoGeometry.CliffordWeyl.DiracTraceCovariance
import Mathlib.Tactic

/-!
# The reality obstruction for a raw gamma trivector

The gamma convention is the existing Pauli-Dirac `(+---)` convention.  The
fully alternating triple has the factor `1/6`.  Its Dirac adjoint is its
negative, so the real part of `bar psi gamma^[a gamma^b gamma^c] psi` is zero.
The nonzero real source below uses the imaginary part, equivalently the
real expectation of the Dirac-self-adjoint operator `-i gamma^[abc]`.

This source is also related, with an explicit factor and sign, to the
existing `EmergentGravity.condensateTorsionBilinear`.  No existing definition
is replaced.  The final frame theorem uses the existing general metric
transport theorem; the actual real-eight-dimensional `SL(2,C)` instance
is provided separately in `TorsionSpinorCurrent`.
-/

noncomputable section

namespace InfoGeometry.Canonical.DiracTripleReality

open Matrix
open scoped BigOperators
open InfoGeometry.Clifford.DiracPauliGamma

set_option maxHeartbeats 2000000

/-- Normalized complete alternation in a noncommutative matrix algebra. -/
def alternatingTriple (A B C : DiracMatrix) : DiracMatrix :=
  (1 / 6 : ℂ) •
    (A * B * C + B * C * A + C * A * B -
      A * C * B - C * B * A - B * A * C)

theorem alternatingTriple_swap12 (A B C : DiracMatrix) :
    alternatingTriple B A C = -alternatingTriple A B C := by
  unfold alternatingTriple
  module

theorem alternatingTriple_swap23 (A B C : DiracMatrix) :
    alternatingTriple A C B = -alternatingTriple A B C := by
  unfold alternatingTriple
  module

def gammaTrivector (a b c : Fin 4) : DiracMatrix :=
  alternatingTriple (gamma a) (gamma b) (gamma c)

private theorem gamma0_conjTranspose : gamma0.conjTranspose = gamma0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma0, Matrix.conjTranspose_apply]

/-- Every spacetime gamma is self-adjoint for the Dirac metric. -/
theorem gamma_conjTranspose (a : Fin 4) :
    (gamma a).conjTranspose = gamma0 * gamma a * gamma0 := by
  fin_cases a <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [gamma, gamma0, gamma1, gamma2, gamma3,
        Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem gamma0_cancel_left (A : DiracMatrix) :
    gamma0 * (gamma0 * A) = A := by
  rw [← mul_assoc, gamma0_mul_self, one_mul]

/-- Conjugate transpose reverses the word after the Dirac metric insertion. -/
theorem gamma_word_three_adjoint (a b c : Fin 4) :
    (gamma0 * (gamma a * gamma b * gamma c)).conjTranspose =
      gamma0 * (gamma c * gamma b * gamma a) := by
  simp only [Matrix.conjTranspose_mul, gamma_conjTranspose, gamma0_conjTranspose]
  simp only [mul_assoc, gamma0_cancel_left, gamma0_mul_self, mul_one]

/-- Grade three is Dirac anti-adjoint; the metric-inserted operator is skew
Hermitian in the ordinary matrix sense. -/
theorem gammaTrivector_dirac_skew (a b c : Fin 4) :
    (gamma0 * gammaTrivector a b c).conjTranspose =
      -(gamma0 * gammaTrivector a b c) := by
  have hscale : star (1 / 6 : ℂ) = (1 / 6 : ℂ) := by norm_num
  simp only [gammaTrivector, alternatingTriple, Matrix.mul_smul, mul_add, mul_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    hscale, gamma_word_three_adjoint]
  module

/-- The phase-normalized gamma trivector is Dirac self-adjoint. -/
theorem phase_gammaTrivector_dirac_selfAdjoint (a b c : Fin 4) :
    (gamma0 * ((-Complex.I) • gammaTrivector a b c)).conjTranspose =
      gamma0 * ((-Complex.I) • gammaTrivector a b c) := by
  simp only [Matrix.mul_smul, Matrix.conjTranspose_smul,
    gammaTrivector_dirac_skew]
  simp

theorem star_spinorExpectation (A : DiracMatrix) (psi : DiracSpinor) :
    star (spinorExpectation A psi) = spinorExpectation A.conjTranspose psi := by
  simp only [spinorExpectation, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, star_sum, star_mul, star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem spinorExpectation_smul (z : ℂ) (A : DiracMatrix) (psi : DiracSpinor) :
    spinorExpectation (z • A) psi = z * spinorExpectation A psi := by
  simp only [spinorExpectation, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def rawTripleBilinear (psi : DiracSpinor) (a b c : Fin 4) : ℂ :=
  spinorExpectation (gamma0 * gammaTrivector a b c) psi

theorem rawTripleBilinear_conjugate (psi : DiracSpinor) (a b c : Fin 4) :
    star (rawTripleBilinear psi a b c) = -rawTripleBilinear psi a b c := by
  simp only [rawTripleBilinear, star_spinorExpectation, gammaTrivector_dirac_skew,
    InfoGeometry.Canonical.EmergentGravity.spinorExpectation_neg]

/-- Refutation of the unphased real-part proposal, for every spinor and
every triple of indices. -/
theorem rawTripleBilinear_realPart_zero (psi : DiracSpinor) (a b c : Fin 4) :
    (rawTripleBilinear psi a b c).re = 0 := by
  have h : (rawTripleBilinear psi a b c).re =
      -(rawTripleBilinear psi a b c).re := by
    simpa [Complex.star_def] using
      congrArg Complex.re (rawTripleBilinear_conjugate psi a b c)
  linarith

/-- The imaginary component is the real coefficient of the phased
Dirac-self-adjoint grade-three observable. -/
def imaginarySpinCurrent (psi : DiracSpinor) (a b c : Fin 4) : ℝ :=
  (rawTripleBilinear psi a b c).im

theorem imaginarySpinCurrent_eq_phase_expectation (psi : DiracSpinor)
    (a b c : Fin 4) :
    imaginarySpinCurrent psi a b c =
      (spinorExpectation
        (gamma0 * ((-Complex.I) • gammaTrivector a b c)) psi).re := by
  rw [Matrix.mul_smul, spinorExpectation_smul]
  simp [imaginarySpinCurrent, rawTripleBilinear, Complex.mul_re]

theorem rawTripleBilinear_swap12 (psi : DiracSpinor) (a b c : Fin 4) :
    rawTripleBilinear psi b a c = -rawTripleBilinear psi a b c := by
  unfold rawTripleBilinear gammaTrivector
  rw [alternatingTriple_swap12 (gamma a) (gamma b) (gamma c), Matrix.mul_neg,
    InfoGeometry.Canonical.EmergentGravity.spinorExpectation_neg]

theorem rawTripleBilinear_swap23 (psi : DiracSpinor) (a b c : Fin 4) :
    rawTripleBilinear psi a c b = -rawTripleBilinear psi a b c := by
  unfold rawTripleBilinear gammaTrivector
  rw [alternatingTriple_swap23 (gamma a) (gamma b) (gamma c), Matrix.mul_neg,
    InfoGeometry.Canonical.EmergentGravity.spinorExpectation_neg]

theorem imaginarySpinCurrent_swap12 (psi : DiracSpinor) (a b c : Fin 4) :
    imaginarySpinCurrent psi b a c = -imaginarySpinCurrent psi a b c := by
  unfold imaginarySpinCurrent
  rw [rawTripleBilinear_swap12 psi a b c, Complex.neg_im]

theorem imaginarySpinCurrent_swap23 (psi : DiracSpinor) (a b c : Fin 4) :
    imaginarySpinCurrent psi a c b = -imaginarySpinCurrent psi a b c := by
  unfold imaginarySpinCurrent
  rw [rawTripleBilinear_swap23 psi a b c, Complex.neg_im]

theorem imaginarySpinCurrent_swap13 (psi : DiracSpinor) (a b c : Fin 4) :
    imaginarySpinCurrent psi c b a = -imaginarySpinCurrent psi a b c := by
  calc
    imaginarySpinCurrent psi c b a = -imaginarySpinCurrent psi b c a :=
      imaginarySpinCurrent_swap12 psi b c a
    _ = imaginarySpinCurrent psi b a c := by
      rw [imaginarySpinCurrent_swap23 psi b a c, neg_neg]
    _ = -imaginarySpinCurrent psi a b c := imaginarySpinCurrent_swap12 psi a b c

@[simp] theorem imaginarySpinCurrent_repeat12 (psi : DiracSpinor) (a c : Fin 4) :
    imaginarySpinCurrent psi a a c = 0 := by
  have h := imaginarySpinCurrent_swap12 psi a a c
  linarith

def imaginarySpinorSource (psi : DiracSpinor) :
    InfoGeometry.Canonical.TorsionSpinorEinsteinFinite.SpinorSourcePacket where
  S := imaginarySpinCurrent psi
  antisymm := fun a b c => imaginarySpinCurrent_swap23 psi a c b

def tripleWitness : DiracSpinor := ![1, 0, 0, 0]

theorem imaginarySpinCurrent_witness :
    imaginarySpinCurrent tripleWitness 0 1 2 = -1 := by
  norm_num [imaginarySpinCurrent, rawTripleBilinear, gammaTrivector,
    alternatingTriple, spinorExpectation, tripleWitness, gamma, gamma0,
    gamma1, gamma2, Matrix.mul_apply, Matrix.smul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im]

theorem imaginarySpinCurrent_first_index_changes :
    imaginarySpinCurrent tripleWitness 0 1 2 ≠
      imaginarySpinCurrent tripleWitness 1 1 2 := by
  rw [imaginarySpinCurrent_witness, imaginarySpinCurrent_repeat12]
  norm_num

/-! ## Existing three-index condensate convention -/

set_option maxHeartbeats 8000000 in
/-- The existing `gamma^a Sigma^{bc}` current already contains a phase.
Its real part is exactly `-1/2` times this imaginary grade-three current;
the factor comes from `Sigma^{bc}=(i/4)[gamma^b,gamma^c]`. -/
theorem condensateTorsionBilinear_realPart (psi : DiracSpinor) (a b c : Fin 4) :
    (InfoGeometry.Canonical.EmergentGravity.condensateTorsionBilinear
      a b c psi).re = -(1 / 2 : ℝ) * imaginarySpinCurrent psi a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [InfoGeometry.Canonical.EmergentGravity.condensateTorsionBilinear,
      InfoGeometry.Canonical.EmergentGravity.gammaMatrix,
      InfoGeometry.Canonical.EmergentGravity.spinLorentzGenerator,
      imaginarySpinCurrent, rawTripleBilinear, gammaTrivector, alternatingTriple,
      spinorExpectation, lorentzGenerator, gamma, gamma0, gamma1, gamma2, gamma3,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.star_def,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- A source on the same complex spinor carrier as the original gamma
bridge, reusing the existing three-index condensate bilinear verbatim. -/
def condensateSpinorSource (psi : DiracSpinor) :
    InfoGeometry.Canonical.TorsionSpinorEinsteinFinite.SpinorSourcePacket where
  S := fun a b c =>
    (InfoGeometry.Canonical.EmergentGravity.condensateTorsionBilinear a b c psi).re
  antisymm := by
    intro a b c
    rw [condensateTorsionBilinear_realPart, condensateTorsionBilinear_realPart,
      imaginarySpinCurrent_swap23 psi a b c]
    ring

theorem condensateSpinorSource_swap12 (psi : DiracSpinor) (a b c : Fin 4) :
    (condensateSpinorSource psi).S b a c = -(condensateSpinorSource psi).S a b c := by
  change (InfoGeometry.Canonical.EmergentGravity.condensateTorsionBilinear b a c psi).re =
    -(InfoGeometry.Canonical.EmergentGravity.condensateTorsionBilinear a b c psi).re
  rw [condensateTorsionBilinear_realPart, condensateTorsionBilinear_realPart,
    imaginarySpinCurrent_swap12 psi a b c]
  ring

theorem condensateSpinorSource_swap13 (psi : DiracSpinor) (a b c : Fin 4) :
    (condensateSpinorSource psi).S c b a = -(condensateSpinorSource psi).S a b c := by
  change (InfoGeometry.Canonical.EmergentGravity.condensateTorsionBilinear c b a psi).re =
    -(InfoGeometry.Canonical.EmergentGravity.condensateTorsionBilinear a b c psi).re
  rw [condensateTorsionBilinear_realPart, condensateTorsionBilinear_realPart,
    imaginarySpinCurrent_swap13 psi a b c]
  ring

theorem condensateSpinorSource_nonzero_witness :
    (condensateSpinorSource tripleWitness).S 0 1 2 = 1 / 2 := by
  change (InfoGeometry.Canonical.EmergentGravity.condensateTorsionBilinear
    0 1 2 tripleWitness).re = 1 / 2
  rw [condensateTorsionBilinear_realPart, imaginarySpinCurrent_witness]
  norm_num

theorem condensateSpinorSource_first_index_changes :
    (condensateSpinorSource tripleWitness).S 0 1 2 ≠
      (condensateSpinorSource tripleWitness).S 1 1 2 := by
  rw [condensateSpinorSource_nonzero_witness]
  change (1 / 2 : ℝ) ≠
    (InfoGeometry.Canonical.EmergentGravity.condensateTorsionBilinear
      1 1 2 tripleWitness).re
  rw [condensateTorsionBilinear_realPart, imaginarySpinCurrent_repeat12]
  norm_num

/-! ## Covariance under an actual change of spinor frame -/

open InfoGeometry.CliffordWeyl.SpinorBilinearSoldering

theorem alternatingTriple_similarity (S T A B C : DiracMatrix)
    (hTS : T * S = 1) :
    alternatingTriple (S * A * T) (S * B * T) (S * C * T) =
      S * alternatingTriple A B C * T := by
  have h3 (X Y Z : DiracMatrix) :
      (S * X * T) * (S * Y * T) * (S * Z * T) =
        S * (X * Y * Z) * T := by
    rw [ring_conj_mul_change_basis S T X Y hTS,
      ring_conj_mul_change_basis S T (X * Y) Z hTS]
  simp only [alternatingTriple, h3, Matrix.mul_smul, Matrix.smul_mul,
    mul_add, mul_sub, add_mul, sub_mul]

def frameTripleReadout (eta : DiracMatrix) (G : Fin 4 → DiracMatrix)
    (psi : DiracSpinor) (a b c : Fin 4) : ℝ :=
  (bilinear eta (alternatingTriple (G a) (G b) (G c)) psi psi).im

theorem bilinear_eq_spinorExpectation (eta A : DiracMatrix) (psi : DiracSpinor) :
    bilinear eta A psi psi = spinorExpectation (eta * A) psi := by
  change (star psi ᵥ* eta) ⬝ᵥ (A *ᵥ psi) =
    star psi ⬝ᵥ ((eta * A) *ᵥ psi)
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem frameTripleReadout_gamma (psi : DiracSpinor) (a b c : Fin 4) :
    frameTripleReadout gamma0 gamma psi a b c = imaginarySpinCurrent psi a b c := by
  unfold frameTripleReadout
  rw [bilinear_eq_spinorExpectation]
  rfl

/-- The metric and gamma frame are transported, not merely the spinor.
The only frame hypothesis is the existing left-inverse law `T*S=1`. -/
theorem frameTripleReadout_change_basis (S T eta : DiracMatrix)
    (G : Fin 4 → DiracMatrix) (hTS : T * S = 1) (psi : DiracSpinor)
    (a b c : Fin 4) :
    frameTripleReadout (T.conjTranspose * eta * T)
        (fun i => S * G i * T) (S *ᵥ psi) a b c =
      frameTripleReadout eta G psi a b c := by
  unfold frameTripleReadout
  rw [alternatingTriple_similarity S T (G a) (G b) (G c) hTS,
    bilinear_change_basis S T eta (alternatingTriple (G a) (G b) (G c))
      hTS psi psi]

end InfoGeometry.Canonical.DiracTripleReality
