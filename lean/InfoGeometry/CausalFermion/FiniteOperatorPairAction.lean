/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteAlgebraicSpectrumCompactness
import InfoGeometry.CausalFermion.FiniteAdmissibleMeasure

set_option autoImplicit false

/-!
# Continuous intrinsic action built from an operator pair

For two finite complex matrices `X` and `Y`, the spectral data of `X * Y`
define a continuous finite action expression. Its normalization is an
explicit target length `2*n`, so this owner does not identify the ambient
matrix dimension with the spin dimension. A rectangular root-padding moment
lemma proves that, for positive `n`, this intrinsic action equals the existing
evaluation-map closed-chain action on admissible operators. This yields
measurability of the selected-representative kernel without assuming a
measurable representative choice.
-/

noncomputable section

namespace InfoGeometry.CausalFermion

variable {d n : ℕ}

/-- A dimension-padded characteristic-polynomial identity preserves the
first root-modulus moment: both polynomials acquire only extra zero roots. -/
theorem rootModulusSum_eq_of_padded_charpoly
    {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ)
    (hchar : (Polynomial.X : Polynomial ℂ) ^ b * A.charpoly =
      (Polynomial.X : Polynomial ℂ) ^ a * B.charpoly) :
    matrixRootModulusSum A = matrixRootModulusSum B := by
  have hroots := congrArg Polynomial.roots hchar
  rw [PolynomialHelpers.roots_X_pow_mul _ A.charpoly_monic.ne_zero,
    PolynomialHelpers.roots_X_pow_mul _ B.charpoly_monic.ne_zero] at hroots
  have hsum := congrArg (fun s : Multiset ℂ => (s.map fun z => ‖z‖).sum) hroots
  simpa [matrixRootModulusSum, algebraicSpectrumModuli, algebraicSpectrum] using hsum

/-- The same zero-padding identity preserves the second root-modulus
moment. -/
theorem rootModulusSquareSum_eq_of_padded_charpoly
    {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ)
    (hchar : (Polynomial.X : Polynomial ℂ) ^ b * A.charpoly =
      (Polynomial.X : Polynomial ℂ) ^ a * B.charpoly) :
    matrixRootModulusSquareSum A = matrixRootModulusSquareSum B := by
  have hroots := congrArg Polynomial.roots hchar
  rw [PolynomialHelpers.roots_X_pow_mul _ A.charpoly_monic.ne_zero,
    PolynomialHelpers.roots_X_pow_mul _ B.charpoly_monic.ne_zero] at hroots
  have hsum := congrArg
    (fun s : Multiset ℂ => (s.map fun z => ‖z‖ ^ 2).sum) hroots
  simpa [matrixRootModulusSquareSum, algebraicSpectrum] using hsum

local instance matrixSecondCountableTopology :
    SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) := by
  change SecondCountableTopology (Fin d → Fin d → ℂ)
  infer_instance

local instance admissibleSecondCountableTopology :
    SecondCountableTopology (FiniteCFSOperator n d) := by
  change SecondCountableTopology
    {A : Matrix (Fin d) (Fin d) ℂ // admissibleOperator n A}
  exact TopologicalSpace.secondCountableTopology_induced
    {A : Matrix (Fin d) (Fin d) ℂ // admissibleOperator n A}
    (Matrix (Fin d) (Fin d) ℂ) Subtype.val

/-- Operator-pair spectral action with CFS target-list normalization `2*n`.
The first and second root-modulus moments include algebraic multiplicity. -/
def finiteOperatorPairKappaAction (n : ℕ) (κ : ℝ)
    (X Y : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  matrixRootModulusSquareSum (X * Y) -
      (matrixRootModulusSum (X * Y)) ^ 2 / (2 * (n : ℝ)) +
    κ * (matrixRootModulusSum (X * Y)) ^ 2

/-- The operator-pair action is continuous in both matrix arguments. -/
theorem continuous_finiteOperatorPairKappaAction (n : ℕ) (κ : ℝ) :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ =>
      finiteOperatorPairKappaAction n κ p.1 p.2) := by
  have hprod : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ ×
      Matrix (Fin d) (Fin d) ℂ => p.1 * p.2) := by fun_prop
  have hs : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ ×
      Matrix (Fin d) (Fin d) ℂ => matrixRootModulusSum (p.1 * p.2)) :=
    continuous_matrixRootModulusSum.comp hprod
  have hss : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ ×
      Matrix (Fin d) (Fin d) ℂ => matrixRootModulusSquareSum (p.1 * p.2)) :=
    continuous_matrixRootModulusSquareSum.comp hprod
  have hsumSq : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ ×
      Matrix (Fin d) (Fin d) ℂ =>
        (matrixRootModulusSum (p.1 * p.2)) ^ 2) := hs.pow 2
  have hcont : Continuous (fun p : Matrix (Fin d) (Fin d) ℂ ×
      Matrix (Fin d) (Fin d) ℂ =>
    matrixRootModulusSquareSum (p.1 * p.2) -
      (matrixRootModulusSum (p.1 * p.2)) ^ 2 / (2 * (n : ℝ)) +
        κ * (matrixRootModulusSum (p.1 * p.2)) ^ 2) :=
    (hss.sub (hsumSq.div_const (2 * (n : ℝ)))).add
      (continuous_const.mul hsumSq)
  simpa only [finiteOperatorPairKappaAction] using hcont

/-- The intrinsic operator-pair action on the finite admissible subtype is
continuous in its inherited matrix topology. This is the intrinsic
product-root functional, not yet the selected evaluation-representative
kernel from `FiniteAdmissibleMeasure`. -/
theorem continuous_finiteAdmissibleIntrinsicActionKernel (κ : ℝ) :
    Continuous (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteOperatorPairKappaAction n κ p.1.1 p.2.1) := by
  have h := continuous_finiteOperatorPairKappaAction (d := d) n κ
  have hmap : Continuous (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      (p.1.1, p.2.1)) :=
    continuous_subtype_val.prodMap continuous_subtype_val
  simpa only [finiteOperatorPairKappaAction, Function.comp_def] using h.comp hmap

/-- The intrinsic operator-pair action on admissible operators is Borel
measurable without choosing evaluation representatives. -/
theorem measurable_finiteAdmissibleIntrinsicActionKernel (κ : ℝ) :
    Measurable (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteOperatorPairKappaAction n κ p.1.1 p.2.1) :=
  (continuous_finiteAdmissibleIntrinsicActionKernel (n := n) (d := d) κ).measurable

/-- The intrinsic operator-pair action is symmetric under endpoint exchange,
by Mathlib's native characteristic-polynomial identity for `X*Y` and `Y*X`.
-/
theorem finiteOperatorPairKappaAction_swap (n : ℕ) (κ : ℝ)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    finiteOperatorPairKappaAction n κ X Y =
      finiteOperatorPairKappaAction n κ Y X := by
  have hchar : (X * Y).charpoly = (Y * X).charpoly :=
    Matrix.charpoly_mul_comm X Y
  have hsum : matrixRootModulusSum (X * Y) = matrixRootModulusSum (Y * X) := by
    unfold matrixRootModulusSum algebraicSpectrumModuli algebraicSpectrum
    rw [hchar]
  have hsumSq : matrixRootModulusSquareSum (X * Y) =
      matrixRootModulusSquareSum (Y * X) := by
    unfold matrixRootModulusSquareSum algebraicSpectrum
    rw [hchar]
  unfold finiteOperatorPairKappaAction
  rw [hsum, hsumSq]

/-- When `X` and `Y` are the local correlations of an evaluation pair, the
intrinsic operator-product action equals the existing `2*n`-spin closed-chain
action. The positive-spin-dimension hypothesis is needed to rewrite pairwise
variance as the second-minus-first moment formula. -/
theorem finiteOperatorPairKappaAction_eq_closedChain
    (hn : 0 < n) (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E F : Matrix (Fin (2 * n)) (Fin d) ℂ) :
    finiteOperatorPairKappaAction n κ
        (complexLocalCorrelation η E) (complexLocalCorrelation η F) =
      finiteClosedChainKappaLagrangian n κ η E F := by
  let C := complexClosedChain η E F
  have hchar := complex_charpoly_correlation_product_closed_chain η E F
  have hchar' : (Polynomial.X : Polynomial ℂ) ^ (2 * n) *
      (complexLocalCorrelation η E * complexLocalCorrelation η F).charpoly =
        (Polynomial.X : Polynomial ℂ) ^ d * C.charpoly := by
    simpa [C] using hchar
  have hsum : matrixRootModulusSum
      (complexLocalCorrelation η E * complexLocalCorrelation η F) =
      matrixRootModulusSum C :=
    rootModulusSum_eq_of_padded_charpoly
      (complexLocalCorrelation η E * complexLocalCorrelation η F) C hchar'
  have hsumSq : matrixRootModulusSquareSum
      (complexLocalCorrelation η E * complexLocalCorrelation η F) =
      matrixRootModulusSquareSum C :=
    rootModulusSquareSum_eq_of_padded_charpoly
      (complexLocalCorrelation η E * complexLocalCorrelation η F) C hchar'
  have hvar := matrixRootModulusVariance_eq_moments C (Nat.mul_pos (by decide) hn)
  have hsumC : Multiset.sum ((algebraicSpectrum C).map fun z => ‖z‖) =
      matrixRootModulusSum C := rfl
  unfold finiteOperatorPairKappaAction finiteClosedChainKappaLagrangian
  rw [hvar, ← hsumSq, hsumC, ← hsum]
  norm_num [Nat.cast_mul]

/-- The selected fixed-signature kernel equals the intrinsic product-root
kernel on every admissible pair when the spin-dimension bound is positive. -/
theorem finiteAdmissibleOperatorActionKernel_eq_intrinsic
    (hn : 0 < n) (κ : ℝ)
    (A B : FiniteCFSOperator n d) :
    finiteAdmissibleOperatorActionKernel (n := n) κ A B =
      finiteOperatorPairKappaAction n κ A.1 B.1 := by
  unfold finiteAdmissibleOperatorActionKernel
  rw [← admissibleOperatorEvaluation_localCorrelation A,
    ← admissibleOperatorEvaluation_localCorrelation B]
  exact (finiteOperatorPairKappaAction_eq_closedChain hn κ
    (FixedSignatureSlots.balancedSpinForm n)
    (admissibleOperatorEvaluation A) (admissibleOperatorEvaluation B)).symm

/-- The evaluation-representative action kernel is Borel measurable on the
finite admissible operator-pair subtype. Measurability follows only after its
pointwise equality with the intrinsic product-root kernel is established. -/
theorem measurable_finiteAdmissibleOperatorActionKernel
    (hn : 0 < n) (κ : ℝ) :
    Measurable (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2) := by
  have hfun : (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2) =
    fun p => finiteOperatorPairKappaAction n κ p.1.1 p.2.1 := by
    funext p
    exact finiteAdmissibleOperatorActionKernel_eq_intrinsic hn κ p.1 p.2
  rw [hfun]
  exact measurable_finiteAdmissibleIntrinsicActionKernel (n := n) (d := d) κ

/-- At spin bound zero the closed-chain carrier is empty, so its root list
and the finite action both vanish. This handles the degenerate rank-zero case
without dividing by a positive target length. -/
theorem finiteClosedChainKappaLagrangian_zero_spin (κ : ℝ)
    (η : Matrix (Fin 0) (Fin 0) ℂ)
    {H : Type*} [Fintype H] [DecidableEq H]
    (E F : Matrix (Fin 0) H ℂ) :
    finiteClosedChainKappaLagrangian 0 κ η E F = 0 := by
  simp [finiteClosedChainKappaLagrangian, matrixRootModulusVariance,
    algebraicSpectrum, complexClosedChain]

/-- The selected-representative kernel is identically zero at spin bound
zero, hence Borel measurable on the full finite admissible subtype. -/
theorem measurable_finiteAdmissibleOperatorActionKernel_zero_spin
    (κ : ℝ) :
    Measurable (fun p : FiniteCFSOperator 0 d × FiniteCFSOperator 0 d =>
      finiteAdmissibleOperatorActionKernel (n := 0) κ p.1 p.2) := by
  have hzero : (fun p : FiniteCFSOperator 0 d × FiniteCFSOperator 0 d =>
      finiteAdmissibleOperatorActionKernel (n := 0) κ p.1 p.2) = fun _ => 0 := by
    funext p
    exact finiteClosedChainKappaLagrangian_zero_spin κ
      (FixedSignatureSlots.balancedSpinForm 0)
      (admissibleOperatorEvaluation p.1) (admissibleOperatorEvaluation p.2)
  rw [hzero]
  exact measurable_const

/-- The selected-representative action kernel is Borel measurable for every
spin bound, including the empty-spin case. -/
theorem measurable_finiteAdmissibleOperatorActionKernel_all
    (κ : ℝ) :
    Measurable (fun p : FiniteCFSOperator n d × FiniteCFSOperator n d =>
      finiteAdmissibleOperatorActionKernel (n := n) κ p.1 p.2) := by
  by_cases hn : 0 < n
  · exact measurable_finiteAdmissibleOperatorActionKernel hn κ
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact measurable_finiteAdmissibleOperatorActionKernel_zero_spin κ

end InfoGeometry.CausalFermion
