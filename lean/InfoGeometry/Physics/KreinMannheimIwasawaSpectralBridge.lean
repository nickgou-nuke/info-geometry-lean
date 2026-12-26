/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Krein.JordanOscillatorFlow
import InfoGeometry.Krein.SymmetricChainObstruction
import InfoGeometry.Krein.MannheimPseudoUnitaryFlow
import InfoGeometry.Quantum.OscillatorGaugeReduction
import InfoGeometry.NumberTheory.IwasawaTower
import InfoGeometry.NumberTheory.IwasawaArithmetic
import InfoGeometry.NumberTheory.IwasawaCharacters
import InfoGeometry.NumberTheory.IwasawaClassGroup
import InfoGeometry.NumberTheory.PadicCoherentTower
import InfoGeometry.Canonical.PrimeExponentialHessian
import InfoGeometry.Canonical.PrimeLegendreBerezinianCurvature
import InfoGeometry.Canonical.PrimeKleinCurvatureForms
import InfoGeometry.Canonical.PrimePairCurvatureExamples
import InfoGeometry.Canonical.ArithmeticKleinQuantizationDescent
import InfoGeometry.Physics.GeneralizedWeilBilinear
import InfoGeometry.Physics.MatrixWeilPositiveSemidefinite
import InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
import InfoGeometry.Canonical.HermitianBKMSynthesis
import InfoGeometry.Physics.PrimeOperatorCurvatureJet
import InfoGeometry.Physics.ArithmeticModularWeilRealization

/-!
# Krein, Mannheim, Iwasawa, and Arithmetic Spectral Bridge

Unifies the indefinite Krein/Mannheim Jordan oscillator lanes and `OscillatorGaugeReduction`
with the Iwasawa/p-adic coherent tower, prime exponential-family Hessian/Berezinian
Klein curvature, and the `HermitianBKMSynthesis` / `ArithmeticModularWeilRealization`
spectral faithfulness framework.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Physics.KreinMannheimIwasawaSpectralBridge

open scoped BigOperators nonZeroDivisors
open Matrix NormedSpace
open KuboMoriBogoliubov
open InfoGeometry.Krein.JordanOscillatorFlow
open InfoGeometry.Krein.SymmetricChainObstruction
open InfoGeometry.Krein.MannheimPseudoUnitaryFlow
open InfoGeometry.Quantum.OscillatorGaugeReduction
open InfoGeometry.NumberTheory.IwasawaTower
open InfoGeometry.NumberTheory.IwasawaArithmetic
open InfoGeometry.NumberTheory.IwasawaCharacters
open InfoGeometry.NumberTheory.IwasawaClassGroup
open InfoGeometry.NumberTheory.PadicCoherentTower
open InfoGeometry.Canonical.PrimeExponentialHessian
open InfoGeometry.Canonical.PrimeKleinCurvatureForms
open InfoGeometry.Canonical.PrimePairCurvatureExamples
open InfoGeometry.Canonical.ArithmeticKleinQuantizationDescent
open InfoGeometry.Physics.GeneralizedWeilBilinear
open InfoGeometry.Physics.MatrixWeilPositiveSemidefinite
open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open InfoGeometry.Physics.ArithmeticModularWeilRealization

section KreinJordanMannheimAndWeil

/-- Any real or complex inner-product operator admitting a nontrivial Jordan
chain (`H v = E • v`, `H w = E • w + v` with `v ≠ 0`) fails symmetry,
whereas `JordanOscillatorFlow.hamiltonian E` is symmetric with respect to
the indefinite Krein `pairing`. -/
theorem jordan_chain_obstructs_positive_symmetry
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (H : V →ₗ[ℝ] V) (E : ℝ) (v w : V) (hv0 : v ≠ 0)
    (hv : H v = E • v) (hw : H w = E • w + v) :
    ¬ H.IsSymmetric := by
  intro hs
  exact hv0 (symmetric_chain_trivial H hs E v w hv hw)

theorem complex_jordan_chain_obstructs_positive_symmetry
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (H : W →ₗ[ℂ] W) (E : ℝ) (v w : W) (hv0 : v ≠ 0)
    (hv : H v = (E : ℂ) • v) (hw : H w = (E : ℂ) • w + v) :
    ¬ H.IsSymmetric := by
  intro hs
  exact hv0 (complex_symmetric_chain_trivial H hs E v w hv hw)

/-- The real 2×2 swap matrix realizing the indefinite Krein pairing on `ℝ²`. -/
def kreinSwap2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem kreinSwap2_transpose : kreinSwap2ᵀ = kreinSwap2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kreinSwap2]

theorem kreinSwap2_sq : kreinSwap2 * kreinSwap2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kreinSwap2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit `M₂(ℝ)` non-commutativity witness for real Krein matrices. -/
theorem krein_matrix2_real_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h00
  exact one_ne_zero h00

/-- Explicit `M₂(ℂ)` non-commutativity witness reused from `MannheimPseudoUnitaryFlow`. -/
theorem krein_matrix2_complex_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Krein.MannheimPseudoUnitaryFlow.matrix2_noncommutative

/-- `JordanOscillatorFlow.pairing` on real vectors equals `matrixForm kreinSwap2`,
which violates the positive-semidefiniteness criterion (`signed_twisted_criterion`)
at `(1, -1)` with value `-2`, in sharp contrast to `HermitianBKMSynthesis.realBKM`. -/
theorem kreinSwap2_indefinite_signed_weil (rho : FaithfulDensityState (Fin 2)) :
    (InfoGeometry.Krein.JordanOscillatorFlow.pairing ((1 : ℂ), (-1 : ℂ)) ((1 : ℂ), (-1 : ℂ)) = -2) ∧
      (matrixForm kreinSwap2 ![1, -1] ![1, -1] = -2) ∧
      ¬ (∀ v : Fin 2 → ℝ, 0 ≤ twistForm (matrixForm kreinSwap2) LinearMap.id v) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, X ≠ 0 → 0 < realBKM rho X X) := by
  have hval : matrixForm kreinSwap2 ![1, -1] ![1, -1] = -2 := by
    rw [matrixForm_eval]
    simp [kreinSwap2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hnot : ¬ (∀ v : Fin 2 → ℝ, 0 ≤ twistForm (matrixForm kreinSwap2) LinearMap.id v) := by
    intro h
    have hv := h ![1, -1]
    change 0 ≤ matrixForm kreinSwap2 ![1, -1] ![1, -1] at hv
    rw [hval] at hv
    norm_num at hv
  exact ⟨pairing_negative, hval, hnot, fun X hX => realBKM_pos rho X hX⟩

/-- Combining `MatrixWeilPositiveSemidefinite.matrix_twisted_pd_iff` with
`kreinSwap2`: because `kreinSwap2 * kreinSwap2 = 1` and `kreinSwap2 ≠ 1`,
the identity-weighted twisted form `(1 * kreinSwap2)` cannot be positive semidefinite. -/
theorem kreinSwap2_twisted_pd_fails :
    ¬ (∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ) * kreinSwap2) *ᵥ v)) := by
  have hidT : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := Matrix.transpose_one
  have hidPD : ∀ v : Fin 2 → ℝ, v ≠ 0 →
      0 < v ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) := by
    intro v hv
    rw [Matrix.one_mulVec]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  rw [matrix_twisted_pd_iff (1 : Matrix (Fin 2) (Fin 2) ℝ) kreinSwap2 hidT hidPD kreinSwap2_sq]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [kreinSwap2] at h00

/-- `JordanOscillatorFlow.pairing` coincides with the `MannheimPseudoUnitaryFlow.exchange`
sesquilinear pairing, so both flows conserve the exact same exchange form, while
at the exceptional point `s = 1`, `model 1 - 1` is a nonzero nilpotent Jordan operator
whose `PrimeOperatorCurvatureJet` truncates identically at order `2`. -/
theorem mannheim_jordan_pairing_and_exceptional_jet
    (Gamma Omega Q : Matrix (Fin 2) (Fin 2) ℂ) (a : ℕ → ℂ)
    (v w : ℂ × ℂ) (E t : ℝ) (j r : ℕ) (hj : 2 ≤ j) :
    InfoGeometry.Krein.JordanOscillatorFlow.pairing v w =
        star ![v.1, v.2] ⬝ᵥ (exchange *ᵥ ![w.1, w.2]) ∧
      InfoGeometry.Krein.JordanOscillatorFlow.pairing
          (InfoGeometry.Krein.JordanOscillatorFlow.flow E t v.1 v.2)
          (InfoGeometry.Krein.JordanOscillatorFlow.flow E t w.1 w.2) =
        InfoGeometry.Krein.JordanOscillatorFlow.pairing v w ∧
      ((exp (((-Complex.I) * (t : ℂ)) • model 1))ᴴ * exchange *
          exp (((-Complex.I) * (t : ℂ)) • model 1) = exchange) ∧
      shiftedRadical (model 1) Q 1 = (model 1 - 1) * Q ∧
      jetFeature Gamma Omega (model 1 - 1) Q j = 0 ∧
      jetSynthesis Gamma Omega (model 1 - 1) Q a (2 + r) =
        jetSynthesis Gamma Omega (model 1 - 1) Q a 2 := by
  have hpair : InfoGeometry.Krein.JordanOscillatorFlow.pairing v w =
      star ![v.1, v.2] ⬝ᵥ (exchange *ᵥ ![w.1, w.2]) := by
    simp [InfoGeometry.Krein.JordanOscillatorFlow.pairing, exchange,
      InfoGeometry.Krein.BenderMannheimPTPaisUhlenbeckResonance.pauliX2,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨hpair, flow_pairing E t v.1 v.2 w.1 w.2, model_flow 1 t, ?_, ?_, ?_⟩
  · simp [shiftedRadical]
  · exact jetFeature_truncates Gamma Omega (model 1 - 1) Q 2 j model_exceptional_sq hj
  · exact jetSynthesis_stable Gamma Omega (model 1 - 1) Q a 2 model_exceptional_sq r

/-- Connects `OscillatorGaugeReduction` ground and generalized-chain solutions
with `JordanOscillatorFlow` derivatives and `MannheimPseudoUnitaryFlow`
Lorentzian resonance phase shifts. -/
theorem oscillator_jordan_and_lorentzian_resonance
    {f g g₁ g₂ : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (he : ∀ x, g₂ x - 2 * x * g₁ x = -2 * f x)
    (E₀ Γ x : ℝ) (hΓ : 0 < Γ) (z E a b : ℂ) :
    oscillator gaussian x = gaussian x / 2 ∧
      oscillator (gauged g) x = gauged g x / 2 + gauged f x ∧
      (∀ h : ℝ → ℝ, (∀ y, HasDerivAt h (Real.exp (y ^ 2)) y) →
        ∀ c : ℝ, gauged h ≠ fun y => c * gaussian y) ∧
      HasDerivAt (fun s => (InfoGeometry.Krein.JordanOscillatorFlow.flow E s a b).1)
        (-Complex.I *
          (hamiltonian E (InfoGeometry.Krein.JordanOscillatorFlow.flow E z a b)).1) z ∧
      HasDerivAt (fun y : ℝ => Real.arctan ((y - E₀) / Γ))
        (Γ / ((x - E₀) ^ 2 + Γ ^ 2)) x := by
  refine ⟨ground_gaussian x, generalized_ground (f₁ := f) (f₂ := f) hg hg₁ he x,
    fun h hh c => primitive_not_gaussian_multiple hh c,
    flow_first_deriv E z a b,
    resonance_phase_deriv x E₀ Γ hΓ⟩

end KreinJordanMannheimAndWeil

section IwasawaAndPadicCoherentTower

/-- Step transition map `ZMod (p ^ (n + 1)) →+ ZMod (p ^ n)` for the p-adic
residue tower. -/
def padicTransition (p : ℕ) (n : ℕ) : ZMod (p ^ (n + 1)) →+ ZMod (p ^ n) :=
  (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n))).toAddMonoidHom

private theorem padicLimit_cast_add (p : ℕ)
    (x : InfoGeometry.NumberTheory.IwasawaTower.Limit (fun n => ZMod (p ^ n)) (padicTransition p))
    (m k : ℕ) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m k)) (ZMod (p ^ m)) (x.1 (m + k)) = x.1 m := by
  induction k with
  | zero =>
    simp [ZMod.castHom_self]
  | succ k ih =>
    have hstep := x.2 (m + k)
    change ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + k))) (ZMod (p ^ (m + k)))
        (x.1 (m + k + 1)) = x.1 (m + k) at hstep
    have hcomp := ZMod.castHom_comp (n := p ^ m) (m := p ^ (m + k)) (d := p ^ (m + (k + 1)))
      (pow_dvd_pow p (Nat.le_add_right m k)) (pow_dvd_pow p (Nat.le_succ (m + k)))
    have hval := DFunLike.congr_fun hcomp (x.1 (m + (k + 1)))
    change ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m k)) (ZMod (p ^ m))
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (m + k))) (ZMod (p ^ (m + k)))
          (x.1 (m + k + 1))) =
      ZMod.castHom (pow_dvd_pow p (Nat.le_add_right m (k + 1))) (ZMod (p ^ m))
        (x.1 (m + (k + 1))) at hval
    rw [← hval, hstep, ih]

/-- `PadicCoherentTower.coherent p` is additively isomorphic to the explicit
`IwasawaTower.Limit` of `ZMod (p ^ n)` under `padicTransition p`. -/
def padicCoherentEquivIwasawaLimit (p : ℕ) [Fact p.Prime] :
    coherent p ≃+
      InfoGeometry.NumberTheory.IwasawaTower.Limit (fun n => ZMod (p ^ n)) (padicTransition p) where
  toFun x := ⟨x.1, fun n => x.2 n (n + 1) (Nat.le_succ n)⟩
  invFun x := ⟨x.1, by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact padicLimit_cast_add p x m k⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl
  map_add' x y := Subtype.ext rfl

/-- Combines the p-adic coherent ring isomorphism `ℤ_[p] ≃+* coherent p` with
`IwasawaTower.{projection, growth_parameters_unique}`, `IwasawaArithmetic`,
`IwasawaCharacters`, and `IwasawaClassGroup`. -/
theorem padic_iwasawa_arithmetic_characters_and_classGroup
    (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [IsDedekindDomain R]
    (μ lam c n u : ℕ) (hu : ¬ p ∣ u) (x : ℤ_[p]) :
    projection (fun k => ZMod (p ^ k)) (padicTransition p) n
        (padicCoherentEquivIwasawaLimit p
          (InfoGeometry.NumberTheory.PadicCoherentTower.equiv p x)) =
        PadicInt.toZModPow n x ∧
      (padicValNat p (p ^ (μ * p ^ n + lam * n + c) * u) : ℤ) =
        growth p μ lam (c : ℤ) n ∧
      IsUnit (InfoGeometry.NumberTheory.IwasawaCharacters.generator p) ∧
      (Subsingleton (ClassGroup R) ↔ ∀ I : (Ideal R)⁰, (I : Ideal R).IsPrincipal) := by
  refine ⟨rfl, valuation_growth p μ lam c n u hu, generator_unit p,
    trivial_iff_all_principal R⟩

end IwasawaAndPadicCoherentTower

section PrimeExponentialBKMAndWeilRealization

/-- The canonical Gibbs `FaithfulDensityState` supported on the finite prime
set `P.primes` at inverse temperature / parameter `t : ℝ`. -/
def primeFamilyDensity (P : PrimeFamily) (t : ℝ) :
    FaithfulDensityState {p : ℕ // p ∈ P.primes} where
  eigenvalues p := Real.exp (t * PrimeFamily.statistic p.1) / P.partition t
  p_pos p := div_pos (Real.exp_pos _) (P.partition_pos t)
  p_sum := by
    rw [Finset.sum_coe_sort P.primes
      (fun p => Real.exp (t * PrimeFamily.statistic p) / P.partition t)]
    rw [← Finset.sum_div]
    have hpart : (∑ p ∈ P.primes, Real.exp (t * PrimeFamily.statistic p)) = P.partition t := by
      simp [PrimeFamily.partition, PrimeFamily.raw]
    rw [hpart, div_self (ne_of_gt (P.partition_pos t))]

/-- The centered log-prime diagonal observable on `{p // p ∈ P.primes}`. -/
def centeredPrimeStatObs (P : PrimeFamily) (t : ℝ) :
    Matrix {p : ℕ // p ∈ P.primes} {p : ℕ // p ∈ P.primes} ℂ :=
  Matrix.diagonal (fun p => ((PrimeFamily.statistic p.1 - P.mean t : ℝ) : ℂ))

/-- The real Kubo–Mori–Bogoliubov susceptibility (`hermitianBKM`) of the
Gibbs prime density state evaluated on `centeredPrimeStatObs P t` equals
`P.hessian t`, hence equals `(P.dualHessian (P.mean t))⁻¹` and is strictly positive. -/
theorem primeFamily_hermitianBKM_eq_hessian_and_dualInverse (P : PrimeFamily) (t : ℝ) :
    (hermitianBKM (primeFamilyDensity P t) (centeredPrimeStatObs P t)
        (centeredPrimeStatObs P t)).re = P.hessian t ∧
      P.hessian t = (P.dualHessian (P.mean t))⁻¹ ∧
      0 < P.hessian t := by
  have hre : (hermitianBKM (primeFamilyDensity P t) (centeredPrimeStatObs P t)
      (centeredPrimeStatObs P t)).re = P.hessian t := by
    rw [hermitian_re]
    unfold realBKM
    have him : imMatrix (centeredPrimeStatObs P t) = 0 := by
      ext i j
      by_cases h : i = j
      · subst h; simp [imMatrix, centeredPrimeStatObs]
      · simp [imMatrix, centeredPrimeStatObs, Matrix.diagonal_apply_ne _ h]
    rw [him]
    simp only [FaithfulDensityState.bkmInnerProduct, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    have hdiag : ∀ i : {p : ℕ // p ∈ P.primes},
        (∑ j : {p : ℕ // p ∈ P.primes},
          reMatrix (centeredPrimeStatObs P t) j i *
            reMatrix (centeredPrimeStatObs P t) j i *
            (primeFamilyDensity P t).bkmWeight i j) =
          (PrimeFamily.statistic i.1 - P.mean t) ^ 2 *
            (Real.exp (t * PrimeFamily.statistic i.1) / P.partition t) := by
      intro i
      rw [Finset.sum_eq_single i]
      · have hw : (primeFamilyDensity P t).bkmWeight i i =
            Real.exp (t * PrimeFamily.statistic i.1) / P.partition t := by
          simp [FaithfulDensityState.bkmWeight, primeFamilyDensity]
        have hr : reMatrix (centeredPrimeStatObs P t) i i =
            PrimeFamily.statistic i.1 - P.mean t := by
          simp [reMatrix, centeredPrimeStatObs]
        rw [hr, hw, ← sq]
      · intro j _ hji
        have hr : reMatrix (centeredPrimeStatObs P t) j i = 0 := by
          simp [reMatrix, centeredPrimeStatObs, Matrix.diagonal_apply_ne _ hji]
        rw [hr, zero_mul, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp_rw [hdiag]
    rw [Finset.sum_coe_sort P.primes
      (fun p => (PrimeFamily.statistic p - P.mean t) ^ 2 *
        (Real.exp (t * PrimeFamily.statistic p) / P.partition t))]
    have hmul : ∀ p ∈ P.primes,
        (PrimeFamily.statistic p - P.mean t) ^ 2 *
            (Real.exp (t * PrimeFamily.statistic p) / P.partition t) =
          ((PrimeFamily.statistic p - P.mean t) ^ 2 *
            Real.exp (t * PrimeFamily.statistic p)) / P.partition t := by
      intro p _
      rw [mul_div_assoc']
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_div, ← P.hessian_variance t]
  have hinv : P.hessian t = (P.dualHessian (P.mean t))⁻¹ :=
    (inv_inv (P.hessian t)).symm.trans
      (congrArg Inv.inv (P.dual_hessian_inverse t).symm)
  exact ⟨hre, hinv, P.hessian_pos t⟩

/-- Unifies the `{2, 3}` vs `{2, 5}` prime cutoff benchmark (`benchmark_curvature_positive`,
`PrimePairCurvatureExamples`, `PrimeKleinCurvatureForms.curvatureForm`) with
`PrimeOperatorCurvatureJet.finitePrimeContribution_reflect` and the conditional
`ArithmeticModularWeilRealization` critical-line equivalence using `primeFamilyDensity`. -/
theorem primeCutoff_klein_curvature_and_weil_bridge
    {I Test : Type*} (P : PrimeFamily) (t : ℝ)
    (sigma : I → I) (hs : Function.Involutive sigma)
    (rho : I → ℂ) (hr : ∀ i, rho (sigma i) = criticalMirror (rho i))
    (hi : Function.Injective rho)
    (S : (I → ℂ) →ₗ[ℂ] Matrix {p : ℕ // p ∈ P.primes} {p : ℕ // p ∈ P.primes} ℂ)
    (ht : Transverse S (spectralReflection sigma))
    (eval : Test → I → ℂ) (he : Function.Surjective eval)
    (W : Test → ℝ)
    (hformula : ∀ g, W g =
      (hermitianBKM (primeFamilyDensity P t) (S (eval g))
        (S (spectralReflection sigma (eval g)))).re)
    (s : Finset (ℕ × ℕ)) (f : ℝ → ℂ) (x u v : Plane) :
    0 < berCurvature primes23 primes25 0 ∧
      curvatureForm primes23 primes25 x u v =
        berCurvature primes23 primes25 x.1 * (u.1 * v.2 - u.2 * v.1) ∧
      finitePrimeContribution s (fun y => f (-y)) = finitePrimeContribution s f ∧
      ((∀ g, 0 ≤ W g) ↔ ∀ i, (rho i).re = 1 / 2) := by
  refine ⟨benchmark_curvature_positive, curvature_form_comparison primes23 primes25 x u v,
    finitePrimeContribution_reflect s f, ?_⟩
  exact finite_arithmetic_modular_weil_realization sigma hs rho hr hi
    (primeFamilyDensity P t) S ht eval he W hformula

/-- Every `primeCutoff N hN` (`3 ≤ N`) yields a valid `primeFamilyDensity` whose
diagonal `hermitianBKM` susceptibility is strictly positive, while the two-prime
benchmark curvature is even (`pair_curvature_even`), satisfies `benchmark_glide_twisted`,
and fails nonzero translation periodicity (`pair_curvature_not_periodic`). -/
theorem primeCutoff_density_and_pair_symmetry (N : ℕ) (hN : 3 ≤ N) (t d : ℝ) (hd : d ≠ 0)
    (x : Plane) (u v : Plane) :
    0 < (hermitianBKM (primeFamilyDensity (primeCutoff N hN) t)
        (centeredPrimeStatObs (primeCutoff N hN) t)
        (centeredPrimeStatObs (primeCutoff N hN) t)).re ∧
      berCurvature primes23 primes25 (-t) = berCurvature primes23 primes25 t ∧
      curvatureForm primes23 primes25 (deckPoint InfoGeometry.Canonical.KleinBerezinianCocycle.a x)
          (deckTangent InfoGeometry.Canonical.KleinBerezinianCocycle.a u)
          (deckTangent InfoGeometry.Canonical.KleinBerezinianCocycle.a v) =
        (InfoGeometry.Canonical.KleinIntegralLatticeQuantization.orientation
            InfoGeometry.Canonical.KleinBerezinianCocycle.a : ℝ) *
          curvatureForm primes23 primes25 x u v ∧
      ¬ (∀ s : ℝ, primes23.curvature (s + d) = primes23.curvature s) := by
  refine ⟨?_, ?_, benchmark_glide_twisted x u v, ?_⟩
  · have h := primeFamily_hermitianBKM_eq_hessian_and_dualInverse (primeCutoff N hN) t
    rw [h.1]
    exact h.2.2
  · unfold berCurvature primes23 primes25
    rw [InfoGeometry.Canonical.PrimePairCurvatureExamples.pair_curvature_even,
      InfoGeometry.Canonical.PrimePairCurvatureExamples.pair_curvature_even]
  · exact InfoGeometry.Canonical.PrimePairCurvatureExamples.pair_curvature_not_periodic
      2 3 (by decide) (by decide) (by decide) d hd

end PrimeExponentialBKMAndWeilRealization

end InfoGeometry.Physics.KreinMannheimIwasawaSpectralBridge
