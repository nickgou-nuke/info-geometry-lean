/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteHermitianFactorization
import InfoGeometry.CausalFermion.FiniteDiscreteAction
import InfoGeometry.CausalFermion.FiniteActionMeasure
import InfoGeometry.CausalFermion.FiniteKappaActionBridge

set_option autoImplicit false

/-!
# Finite actions on empirical families of admissible CFS operators

The operator class itself is not a finite site type. This file instead starts
with an explicitly finite family of admissible operators, chooses the
fixed-signature evaluation representatives supplied by
`exists_admissible_fixed_signature_factorization`, and proves that the
pointwise closed-chain action is independent of every such representative.
It then applies the existing finite atomic measure identity to that family.
This remains a finite empirical model; it does not construct a measure on the
whole operator class or a continuum CFS spacetime.
-/

noncomputable section

namespace InfoGeometry.CausalFermion

open scoped BigOperators

variable {d n : ℕ}

/-- Choose one fixed-balanced-signature evaluation representative for an
admissible finite CFS operator. The choice is exposed together with its
reconstruction theorem below; no invariance claim is hidden in this choice. -/
def admissibleOperatorEvaluation (A : FiniteCFSOperator n d) :
    Matrix (Fin (2 * n)) (Fin d) ℂ :=
  Classical.choose
    (FixedSignatureSlots.exists_admissible_fixed_signature_factorization
      A.1 A.2).2

/-- The selected evaluation map reconstructs the operator in the fixed
balanced spin form. -/
theorem admissibleOperatorEvaluation_localCorrelation
    (A : FiniteCFSOperator n d) :
    complexLocalCorrelation (FixedSignatureSlots.balancedSpinForm n)
      (admissibleOperatorEvaluation A) = A.1 :=
  Classical.choose_spec
    (FixedSignatureSlots.exists_admissible_fixed_signature_factorization
      A.1 A.2).2

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- If two pairs of evaluation maps induce the same local-correlation
operators, their full-carrier closed chains may differ as matrices, but their
`2n`-padded root-modulus lists are identical through the intrinsic range
closed chain. -/
theorem finiteEvaluationPaddedModuli_eq_of_same_localCorrelations
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E₁ E₂ F₁ F₂ : Matrix (Fin (2 * n)) H ℂ)
    (hη : η.IsHermitian)
    (hE : complexLocalCorrelation η E₁ = complexLocalCorrelation η E₂)
    (hF : complexLocalCorrelation η F₁ = complexLocalCorrelation η F₂) :
    (finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E₁ F₁).map
        (fun z : ℂ => ‖z‖) =
      (finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E₂ F₂).map
        (fun z : ℂ => ‖z‖) := by
  have hprod : complexLocalCorrelation η E₁ * complexLocalCorrelation η F₁ =
      complexLocalCorrelation η E₂ * complexLocalCorrelation η F₂ := by
    rw [hE, hF]
  have hchar₁ := complex_charpoly_correlation_product_closed_chain η E₁ F₁
  have hchar₂ := complex_charpoly_correlation_product_closed_chain η E₂ F₂
  have hchar : (complexClosedChain η E₁ F₁).charpoly =
      (complexClosedChain η E₂ F₂).charpoly := by
    apply mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero)
    have hprodChar :
        (complexLocalCorrelation η E₁ * complexLocalCorrelation η F₁).charpoly =
          (complexLocalCorrelation η E₂ * complexLocalCorrelation η F₂).charpoly :=
      congrArg (fun A : Matrix H H ℂ => A.charpoly) hprod
    calc
      (Polynomial.X : Polynomial ℂ) ^ Fintype.card H *
          (complexClosedChain η E₁ F₁).charpoly =
        (Polynomial.X : Polynomial ℂ) ^ Fintype.card (Fin (2 * n)) *
          (complexLocalCorrelation η E₁ * complexLocalCorrelation η F₁).charpoly :=
            hchar₁.symm
      _ = (Polynomial.X : Polynomial ℂ) ^ Fintype.card (Fin (2 * n)) *
          (complexLocalCorrelation η E₂ * complexLocalCorrelation η F₂).charpoly :=
            congrArg (fun p : Polynomial ℂ =>
              (Polynomial.X : Polynomial ℂ) ^ Fintype.card (Fin (2 * n)) * p) hprodChar
      _ = (Polynomial.X : Polynomial ℂ) ^ Fintype.card H *
          (complexClosedChain η E₂ F₂).charpoly := hchar₂
  have hmod : algebraicSpectrumModuli (complexClosedChain η E₁ F₁) =
      algebraicSpectrumModuli (complexClosedChain η E₂ F₂) := by
    change (complexClosedChain η E₁ F₁).charpoly.roots.map
        (fun z : ℂ => ‖z‖) =
      (complexClosedChain η E₂ F₂).charpoly.roots.map
        (fun z : ℂ => ‖z‖)
    exact congrArg (fun p : Polynomial ℂ => p.roots.map
      (fun z : ℂ => ‖z‖)) hchar
  rw [finiteEvaluationClosedChainPaddedSpectrum_moduli_eq_algebraicSpectrumModuli_fin
      η E₁ F₁ hη,
    finiteEvaluationClosedChainPaddedSpectrum_moduli_eq_algebraicSpectrumModuli_fin
      η E₂ F₂ hη]
  exact hmod

/-- The finite pointwise `κ`-Lagrangian depends only on the two local
correlation operators when the spin form is Hermitian, even though its chosen
evaluation representatives need not be unique. -/
theorem finiteClosedChainKappaLagrangian_eq_of_same_localCorrelations
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E₁ E₂ F₁ F₂ : Matrix (Fin (2 * n)) H ℂ)
    (hη : η.IsHermitian)
    (hE : complexLocalCorrelation η E₁ = complexLocalCorrelation η E₂)
    (hF : complexLocalCorrelation η F₁ = complexLocalCorrelation η F₂) :
    finiteClosedChainKappaLagrangian n κ η E₁ F₁ =
      finiteClosedChainKappaLagrangian n κ η E₂ F₂ := by
  let actionOf (μ : Multiset ℝ) : ℝ :=
    (1 / (2 * (μ.card : ℝ))) *
        Multiset.sum (μ.map fun r => Multiset.sum (μ.map fun s => (r - s) ^ 2)) +
      κ * (Multiset.sum μ) ^ 2
  have hL₁ := finiteClosedChainKappaLagrangian_eq_paddedRangeModuli
    n κ η E₁ F₁ hη
  have hL₂ := finiteClosedChainKappaLagrangian_eq_paddedRangeModuli
    n κ η E₂ F₂ hη
  have hL₁' : finiteClosedChainKappaLagrangian n κ η E₁ F₁ =
      actionOf ((finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E₁ F₁).map
        (fun z : ℂ => ‖z‖)) := by
    simpa only [actionOf] using hL₁
  have hL₂' : finiteClosedChainKappaLagrangian n κ η E₂ F₂ =
      actionOf ((finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E₂ F₂).map
        (fun z : ℂ => ‖z‖)) := by
    simpa only [actionOf] using hL₂
  calc
    finiteClosedChainKappaLagrangian n κ η E₁ F₁ =
        actionOf ((finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E₁ F₁).map
          (fun z : ℂ => ‖z‖)) := hL₁'
    _ = actionOf ((finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E₂ F₂).map
          (fun z : ℂ => ‖z‖)) := congrArg actionOf
        (finiteEvaluationPaddedModuli_eq_of_same_localCorrelations
          η E₁ E₂ F₁ F₂ hη hE hF)
    _ = finiteClosedChainKappaLagrangian n κ η E₂ F₂ := hL₂'.symm

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The finite empirical action of an admissible operator family. Each site
is represented using the fixed `(n,n)` signature evaluation construction. -/
def finiteAdmissibleCausalAction
    (sites : M → FiniteCFSOperator n d) (κ : ℝ)
    (w : M → ℝ) : ℝ :=
  finiteDiscreteCausalAction n κ (FixedSignatureSlots.balancedSpinForm n)
    (fun x => admissibleOperatorEvaluation (sites x)) w

/-- The empirical action is unchanged if any other fixed-signature
representatives of the same admissible operators are used. -/
theorem finiteAdmissibleCausalAction_evalIndependent
    (sites : M → FiniteCFSOperator n d) (κ : ℝ) (w : M → ℝ)
    (E : M → Matrix (Fin (2 * n)) (Fin d) ℂ)
    (hE : ∀ x, complexLocalCorrelation (FixedSignatureSlots.balancedSpinForm n)
      (E x) = (sites x).1) :
    finiteDiscreteCausalAction n κ (FixedSignatureSlots.balancedSpinForm n)
        E w = finiteAdmissibleCausalAction sites κ w := by
  unfold finiteDiscreteCausalAction finiteAdmissibleCausalAction
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  exact congrArg (fun z => (w x * w y) * z)
    (finiteClosedChainKappaLagrangian_eq_of_same_localCorrelations
    κ (FixedSignatureSlots.balancedSpinForm n)
    (E x) (admissibleOperatorEvaluation (sites x))
    (E y) (admissibleOperatorEvaluation (sites y))
    (FixedSignatureSlots.balancedSpinForm_isHermitian n)
    ((hE x).trans (admissibleOperatorEvaluation_localCorrelation (sites x)).symm)
    ((hE y).trans (admissibleOperatorEvaluation_localCorrelation (sites y)).symm))

/-- The finite empirical action has a literal iterated-Bochner integral
realization under the existing finite atomic measure constructed from
nonnegative source weights. The operator family remains indexed by the finite
source type `M`; this is not a measure on the full admissible operator class. -/
theorem iterated_integral_finiteAdmissibleCausalAction
    [MeasurableSpace M] [MeasurableSingletonClass M]
    (sites : M → FiniteCFSOperator n d) (κ : ℝ) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    ∫ x, (∫ y, finiteDiscreteCausalKernel n κ
        (FixedSignatureSlots.balancedSpinForm n)
        (fun z => admissibleOperatorEvaluation (sites z)) x y
      ∂ finiteAtomicWeightMeasure w hw)
      ∂ finiteAtomicWeightMeasure w hw =
      finiteAdmissibleCausalAction sites κ w := by
  simpa [finiteAdmissibleCausalAction, finiteDiscreteCausalAction] using
    (iterated_integral_finiteAtomicWeightMeasure_eq_action n κ
      (FixedSignatureSlots.balancedSpinForm n)
      (fun x => admissibleOperatorEvaluation (sites x)) w hw)

end InfoGeometry.CausalFermion
