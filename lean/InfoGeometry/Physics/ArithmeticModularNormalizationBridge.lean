/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
import InfoGeometry.Physics.ArithmeticModularWeilRealization
import InfoGeometry.Physics.MellinPrimeJetSynthesis

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ArithmeticModularNormalizationBridge
open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.ArithmeticModularWeilRealization
open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open KuboMoriBogoliubov

variable {I L Test : Type*} {n : L → Type*}
  [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)]

/-- Concrete additive convolution expression. Analytic admissibility,
integrability, Fourier-Mellin product and explicit-formula identity are
separate obligations; a totalized integral alone proves none of them. -/
def convolutionSquare (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, g y * star (g (y-x))

/-- The non-prime contribution is split into archimedean, pole and residual
terms. The prime term is evaluated on the convolution square, not on g. -/
def arithmeticValue (s : Finset (ℕ × ℕ)) (g : ℝ → ℂ)
    (arch pole tail : ℝ) : ℝ :=
  (finitePrimeContribution s (convolutionSquare g)).re + arch + pole + tail

/-- The arithmetic correction is the difference of the prime term and the
observed BKM pairing, plus the archimedean, pole and tail terms. This constructor
isolates the actual analytic obligations: explicit formula and localization
with a small upper bound for this *specific* correction. -/
def ofArithmeticFormula
    (T : (I → ℂ) →ₗ[ℂ] (I → ℂ))
    (density : ∀ l, FaithfulDensityState (n l))
    (S : ∀ l, (I → ℂ) →ₗ[ℂ] Matrix (n l) (n l) ℂ)
    (Weil : Test → ℝ) (eval : Test → I → ℂ) (test : Test → ℝ → ℂ)
    (cutoff : L → Finset (ℕ × ℕ)) (arch pole tail : L → Test → ℝ)
    (hformula : ∀ l g, Weil g =
      arithmeticValue (cutoff l) (test g) (arch l g) (pole l g) (tail l g))
    (hlocal : ∀ l u, T u = -u → ∀ ε : ℝ, 0 < ε →
      ∃ g : Test, S l (eval g) = S l u ∧ S l (T (eval g)) = -(S l u) ∧
        arithmeticValue (cutoff l) (test g) (arch l g) (pole l g) (tail l g) -
          twisted (realBKM (density l)) (S l) T (eval g) ≤ ε) :
    OddTestRealization T S (fun l => realBKM (density l)) Weil where
  eval := eval
  correction l g :=
    arithmeticValue (cutoff l) (test g) (arch l g) (pole l g) (tail l g) -
      twisted (realBKM (density l)) (S l) T (eval g)
  formula l g := by rw [hformula l g]; abel
  localize := hlocal

/-- Matching the diagonal weights to multiplicity is an independent
normalization: positive energy allows a real positive scale. No assertion
that these features realize an arithmetic zero is made. -/
theorem positive_scale_for_weight (energy target : ℝ)
    (he : 0 < energy) (ht : 0 < target) :
    ∃ c : ℝ, 0 < c ∧ c^2 * energy = target := by
  refine ⟨Real.sqrt (target / energy), Real.sqrt_pos.2 (div_pos ht he), ?_⟩
  rw [Real.sq_sqrt (div_nonneg ht.le he.le)]
  field_simp [ne_of_gt he]

/-- Observable-level diagonal normalization in the native Hermitian BKM
pairing. Off-diagonal Gram entries still require orthogonality. -/
theorem real_rescale_energy {m : Type*} [Fintype m] [DecidableEq m]
    (density : FaithfulDensityState m) (X : Matrix m m ℂ) (c : ℝ) :
    realBKM density ((c : ℂ) • X) ((c : ℂ) • X) =
      c^2 * realBKM density X X := by
  change (hermitianBKM density ((c : ℂ) • X) ((c : ℂ) • X)).re =
    c^2 * (hermitianBKM density X X).re
  rw [hermitian_smul_left, hermitian_smul_right]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, sq, mul_assoc, mul_left_comm]

theorem normalize_multiplicity {m : Type*} [Fintype m] [DecidableEq m]
    (density : FaithfulDensityState m) (X : Matrix m m ℂ) (hx : X ≠ 0)
    (target : ℝ) (ht : 0 < target) :
    ∃ c : ℝ, 0 < c ∧
      realBKM density ((c : ℂ) • X) ((c : ℂ) • X) = target := by
  obtain ⟨c, hc, he⟩ := positive_scale_for_weight _ target
    (realBKM_pos density X hx) ht
  exact ⟨c, hc, (real_rescale_energy density X c).trans he⟩

/-- Conditional global reduction with actual BKM metric, actual reflection
on spectral evaluations, and the weaker odd-only test localization.
No complex-linearity of conjugation is assumed. -/
theorem arithmetic_explicit_formula_modular_susceptibility
    (sigma : I → I) (hs : Function.Involutive sigma)
    (rho : I → ℂ) (hr : ∀ i, rho (sigma i) = criticalMirror (rho i))
    (hi : Function.Injective rho)
    (density : ∀ l, FaithfulDensityState (n l))
    (S : ∀ l, (I → ℂ) →ₗ[ℂ] Matrix (n l) (n l) ℂ)
    (ht : FamilyTransverse S (spectralReflection sigma))
    (Weil : Test → ℝ)
    (E : OddTestRealization (spectralReflection sigma) S
      (fun l => realBKM (density l)) Weil)
    (hWeil : ∀ g, 0 ≤ Weil g) :
    ∀ i, (rho i).re = 1/2 := by
  apply (reflection_identity_iff_critical sigma rho hr hi).mp
  exact weil_positivity_implies_reflection_id (spectralReflection sigma)
    (spectralReflection_involutive sigma hs) S (fun l => realBKM (density l))
    Weil E (fun l => realBKM_neg_right (density l))
    (fun l => realBKM_pos (density l)) ht hWeil

end InfoGeometry.Physics.ArithmeticModularNormalizationBridge
