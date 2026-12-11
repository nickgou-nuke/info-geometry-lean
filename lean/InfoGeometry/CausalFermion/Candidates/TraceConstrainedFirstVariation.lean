/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.CausalFermion.FiniteFullSubtypeTraceMinimizer
import InfoGeometry.CausalFermion.FiniteFullSubtypeMeasureKKT
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Gershgorin

set_option autoImplicit false

noncomputable section

/-!
# Candidate: trace affinity under point mixtures

This candidate proves trace affinity for a probability measure whose real
trace function is integrable. A direct consequence is that a supplied
trace-constrained minimizer remains minimal against a same-trace point-mixture
competitor. No first-variation, KKT, multiplier, or potential inequality is
proved here. The current full-subtype KKT owner exposes its quadratic
point-mixture expansion only as a private theorem for compactly supported
measures.

## Source-backed integrability boundary

The current owners already prove
`finiteCFSMeasureAction_finite_implies_realifiedFrobenius_integrable` for a
finite-action probability measure, with no compact-support hypothesis. This
alone does not imply integrability of the fixed-A potential kernel: the
available pair-moment comparison is a *lower* bound of the pair spectral
weight by an ordered trace pairing, not an upper bound of the action kernel by
an integrable function of the B-variable.

A sufficient missing pointwise lemma, preserving the existing complex-matrix
carrier and algebraic root multiplicities, is the following chain (where
`F(A) = finiteCFSOperatorRealifiedFrobeniusSq A`):

* For `M : Matrix (Fin d) (Fin d) ℂ`,
  `matrixRootModulusSquareSum M ≤ d^2 * ∑ i j, ‖M i j‖^2`.
* By Cauchy on the multiplicity-retaining root multiset,
  `(matrixRootModulusSum M)^2 ≤ d * matrixRootModulusSquareSum M`.
* For `0 < n`, the intrinsic `κ = 1` action is consequently bounded above
  by `(d + 1) * matrixRootModulusSquareSum M`.
* Frobenius submultiplicativity then yields a dimension-only constant `C_d`
  with `finiteAdmissibleOperatorActionKernel 1 A B ≤ C_d * F(A) * F(B)`.

The first bullet is not currently present in the inspected source closure.
Mathlib's native `eigenvalue_mem_ball` (Gershgorin) and the existing
`algebraicSpectrum_card` provide a route to the coarser `d^2` bound while
retaining repeated roots: enumerate the full characteristic-root multiset,
bound each root by a row sum, apply finite Cauchy to that row, then sum over
all `d` root occurrences. Mathlib also supplies Frobenius norm
submultiplicativity. A bridge identifying the resulting complex entry-square
sum with the subtype's realified Frobenius square is still needed in the
candidate's imports.

Once this pointwise bound is proved, the existing finite-action Frobenius
integrability theorem and probability normalization suffice for fixed-A
kernel integrability. The product-measure identity for the point mixture can
then be integrated using the μ×μ, μ×δ_A, δ_A×μ, and δ_A×δ_A terms. Until that
bound and the corresponding integral rearrangements are checked, no
compact-support-free quadratic expansion or same-trace potential inequality
is claimed here.
-/

namespace InfoGeometry.CausalFermion.Candidates

open MeasureTheory
open scoped ENNReal

variable {n d : ℕ}

/-- Candidate estimate: squared moduli of the full characteristic-root
multiset are bounded by the squared Frobenius norm. Repeated roots remain
counted because the final sum uses an enumeration of `algebraicSpectrum`. -/
theorem matrixRootModulusSquareSum_le_frobeniusSq
    (M : Matrix (Fin d) (Fin d) ℂ) :
    matrixRootModulusSquareSum M ≤
      (d : ℝ) ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2 := by
  classical
  obtain ⟨r, hr⟩ := exists_algebraicSpectrum_enumeration M
  rw [matrixRootModulusSquareSum_eq_rootTupleModulusSquareSum M r hr]
  let F : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2
  have hF : 0 ≤ F := by
    dsimp [F]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hroot (z : ℂ) (hz : z ∈ algebraicSpectrum M) :
      ‖z‖ ^ 2 ≤ (d : ℝ) * F := by
    have hspectrum : z ∈ spectrum ℂ M := by
      apply Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      exact (show ¬M.charpoly = 0 ∧ Polynomial.eval z M.charpoly = 0 by
        simpa [algebraicSpectrum] using hz).2
    have heig : Module.End.HasEigenvalue (Matrix.toLin' M) z := by
      apply Module.End.HasEigenvalue.of_mem_spectrum
      rw [Matrix.spectrum_toLin']
      exact hspectrum
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
    rw [Metric.mem_closedBall, dist_eq_norm] at hk
    have htriangle : ‖z‖ ≤ ‖z - M k k‖ + ‖M k k‖ := by
      calc
        ‖z‖ = ‖(z - M k k) + M k k‖ := by congr 1 <;> ring
        _ ≤ ‖z - M k k‖ + ‖M k k‖ := norm_add_le _ _
    have hrow : ‖M k k‖ + ∑ j ∈ Finset.univ.erase k, ‖M k j‖ =
        ∑ j : Fin d, ‖M k j‖ := by
      rw [← Finset.sum_erase_add (s := Finset.univ)
        (f := fun j : Fin d => ‖M k j‖) (a := k) (Finset.mem_univ k)]
      simp [add_comm]
    have hrowBound : ‖z‖ ≤ ∑ j : Fin d, ‖M k j‖ := by
      calc
        ‖z‖ ≤ ‖z - M k k‖ + ‖M k k‖ := htriangle
        _ ≤ (∑ j ∈ Finset.univ.erase k, ‖M k j‖) + ‖M k k‖ := by
          exact add_le_add hk le_rfl
        _ = ∑ j : Fin d, ‖M k j‖ := by rw [add_comm, hrow]
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (Fin d))) (f := fun j => ‖M k j‖)
    have hrowsq : (∑ j : Fin d, ‖M k j‖) ^ 2 ≤
        (d : ℝ) * ∑ j : Fin d, ‖M k j‖ ^ 2 := by
      simpa using hcs
    have hrowF : (∑ j : Fin d, ‖M k j‖ ^ 2) ≤ F := by
      dsimp [F]
      exact Finset.single_le_sum
        (f := fun i : Fin d => ∑ j : Fin d, ‖M i j‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ k)
    have hnormSq : ‖z‖ ^ 2 ≤
        (∑ j : Fin d, ‖M k j‖) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _)
        (Finset.sum_nonneg fun j _ => norm_nonneg _)).2 hrowBound
    calc
      ‖z‖ ^ 2 ≤ (∑ j : Fin d, ‖M k j‖) ^ 2 := hnormSq
      _ ≤ (d : ℝ) * ∑ j : Fin d, ‖M k j‖ ^ 2 := hrowsq
      _ ≤ (d : ℝ) * F := mul_le_mul_of_nonneg_left hrowF (Nat.cast_nonneg _)
  have hsum : ∑ i : Fin d, ‖r i‖ ^ 2 ≤ ∑ i : Fin d, (d : ℝ) * F := by
    apply Finset.sum_le_sum
    intro i hi
    apply hroot
    rw [← hr]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  calc
    ∑ i : Fin d, ‖r i‖ ^ 2 ≤ ∑ i : Fin d, (d : ℝ) * F := hsum
    _ = (d : ℝ) ^ 2 * F := by simp [F, Finset.mul_sum, mul_assoc, pow_two]

/-- The real-trace moment is affine under point mixture, assuming only the
integrability needed to define the base integral. The inserted point is
automatically integrable against its Dirac measure. -/
theorem finiteCFSMeasureTraceMoment_pointMix_eq
    (μ : ProbabilityMeasure (FiniteCFSOperator n d))
    (htraceInt : Integrable finiteCFSOperatorRealTrace
      (μ : Measure (FiniteCFSOperator n d))) {τ : ℝ}
    (hμ : finiteCFSMeasureTraceMoment (n := n) (d := d) μ = τ)
    (A : FiniteCFSOperator n d)
    (hA : finiteCFSOperatorRealTrace A = τ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    finiteCFSMeasureTraceMoment (n := n) (d := d)
      (compactPointMix μ A t ht0 ht1) = τ := by
  let ν : ProbabilityMeasure (FiniteCFSOperator n d) :=
    compactPointMix μ A t ht0 ht1
  let a := compactPointMixLeftCoeff t ht1
  let b := compactPointMixRightCoeff t ht0
  have hab : (a : ℝ) = 1 - t := by
    dsimp [a, compactPointMixLeftCoeff]
    rfl
  have hbb : (b : ℝ) = t := by
    dsimp [b, compactPointMixRightCoeff]
    rfl
  have hdiracInt : Integrable finiteCFSOperatorRealTrace
      (Measure.dirac A) := integrable_dirac (by simp)
  have hmixIntLeft : Integrable finiteCFSOperatorRealTrace
      (a • (μ : Measure (FiniteCFSOperator n d))) :=
    htraceInt.smul_measure_nnreal
  have hmixIntRight : Integrable finiteCFSOperatorRealTrace
      (b • Measure.dirac A) := hdiracInt.smul_measure_nnreal
  have hmixInt : Integrable finiteCFSOperatorRealTrace
      (a • (μ : Measure (FiniteCFSOperator n d)) + b • Measure.dirac A) :=
    integrable_add_measure.mpr ⟨hmixIntLeft, hmixIntRight⟩
  have hmixMeasure : (ν : Measure (FiniteCFSOperator n d)) =
      a • (μ : Measure (FiniteCFSOperator n d)) + b • Measure.dirac A := by
    rfl
  have hμint : (∫ X, finiteCFSOperatorRealTrace X
      ∂(μ : Measure (FiniteCFSOperator n d))) = τ := by
    simpa [finiteCFSMeasureTraceMoment] using hμ
  change (∫ X, finiteCFSOperatorRealTrace X
    ∂(ν : Measure (FiniteCFSOperator n d))) = τ
  calc
    (∫ X, finiteCFSOperatorRealTrace X
        ∂(ν : Measure (FiniteCFSOperator n d))) =
      ∫ X, finiteCFSOperatorRealTrace X ∂
        (a • (μ : Measure (FiniteCFSOperator n d)) +
          b • Measure.dirac A) := by rw [hmixMeasure]
    _ = (∫ X, finiteCFSOperatorRealTrace X
          ∂(a • (μ : Measure (FiniteCFSOperator n d)))) +
        ∫ X, finiteCFSOperatorRealTrace X ∂(b • Measure.dirac A) :=
      integral_add_measure hmixIntLeft hmixIntRight
    _ = (a : ℝ) * (∫ X, finiteCFSOperatorRealTrace X
          ∂(μ : Measure (FiniteCFSOperator n d))) +
        (b : ℝ) * finiteCFSOperatorRealTrace A := by
      rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        integral_dirac]
      change ((a : ℝ) * (∫ X, finiteCFSOperatorRealTrace X
        ∂(μ : Measure (FiniteCFSOperator n d))) +
        (b : ℝ) * finiteCFSOperatorRealTrace A) = _
      rfl
    _ = τ := by rw [hab, hbb, hμint, hA]; ring

/-- Any trace-constrained minimizer is minimal against the point-mixture
competitor obtained by inserting an operator with the target trace. This is
the exact admissibility reduction for a trace-preserving point variation. -/
theorem finiteCFSMeasureTraceConstrained_minimal_on_pointMix
    (μstar : ProbabilityMeasure (FiniteCFSOperator n d))
    (τ : ℝ)
    (hmin : ∀ ν : ProbabilityMeasure (FiniteCFSOperator n d),
      finiteCFSMeasureTraceMoment (n := n) (d := d) ν = τ →
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μstar : Measure (FiniteCFSOperator n d))
        (μstar : Measure (FiniteCFSOperator n d)) ≤
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (ν : Measure (FiniteCFSOperator n d))
        (ν : Measure (FiniteCFSOperator n d)))
    (htrace : finiteCFSMeasureTraceMoment (n := n) (d := d) μstar = τ)
    (htraceInt : Integrable finiteCFSOperatorRealTrace
      (μstar : Measure (FiniteCFSOperator n d)))
    (A : FiniteCFSOperator n d)
    (hA : finiteCFSOperatorRealTrace A = τ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        (μstar : Measure (FiniteCFSOperator n d))
        (μstar : Measure (FiniteCFSOperator n d)) ≤
      finiteCFSMeasureAction (n := n) (d := d) 1 (by norm_num)
        ((compactPointMix μstar A t ht0 ht1 : ProbabilityMeasure
          (FiniteCFSOperator n d)) : Measure (FiniteCFSOperator n d))
        ((compactPointMix μstar A t ht0 ht1 : ProbabilityMeasure
          (FiniteCFSOperator n d)) : Measure (FiniteCFSOperator n d)) := by
  apply hmin
  exact finiteCFSMeasureTraceMoment_pointMix_eq μstar htraceInt
    htrace A hA t ht0 ht1

end InfoGeometry.CausalFermion.Candidates
