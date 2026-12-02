import InfoGeometry.Projective.BostConnesAmplituhedronSynthesis
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.PSeries

/-!
# Bost-Connes / Zeta Readouts and Finite-Cutoff Convergence for the Amplituhedron Lane

This file exposes:

* the `BostConnesPartitionData` and `AmplituhedronVolumeData` interfaces and
  pointwise/family/synthesis comparison readouts;
* the concrete finite-loop Dirichlet partition readout `projectiveDirichletPartition L β`,
  monotonicity in the loop cutoff `L`, antitone dependence on `β`, convergence to
  `Re ζ(β)` for `1 < β`, and the Basel bound `projectiveDirichletPartition L 2 ≤ π² / 6`
  via `hasSum_zeta_two`.
-/

namespace InfoGeometry.Projective.BostConnes

open InfoGeometry.Projective.BostConnesAmplituhedronSynthesis

/-- Historical name for an arithmetic partition-function readout. -/
abbrev BostConnesPartitionData (R : Type*) :=
  R → R

/-- Historical name for an amplituhedron volume/integrand readout. -/
abbrev AmplituhedronVolumeData (R : Type*) :=
  ℕ → R

/-- Pointwise zeta/volume readout from an explicit comparison premise. -/
theorem zeta_volume_eval_of_explicit_comparison
    {R : Type*}
    (Z : BostConnesPartitionData R)
    (Vol : AmplituhedronVolumeData R)
    (β : R) (L : ℕ)
    (hComparison : Z β = Vol L) :
    Z β = Vol L :=
  hComparison

/-- Family-level zeta/volume readout from an explicit comparison premise. -/
theorem zeta_volume_family_of_explicit_comparison
    {R : Type*}
    (Z : BostConnesPartitionData R)
    (Vol : AmplituhedronVolumeData R)
    (hComparison : ∀ (β : R) (L : ℕ), Z β = Vol L) :
    ∀ (β : R) (L : ℕ), Z β = Vol L :=
  hComparison

/-- The same pointwise readout routed through the projective synthesis interface. -/
theorem zeta_volume_eval_via_synthesis_interface
    {R : Type*}
    (Z : BostConnesPartitionData R)
    (Vol : AmplituhedronVolumeData R)
    (β : R) (L : ℕ)
    (hComparison : (fun Z' : BostConnesPartitionData R => Z' β) Z = Vol L) :
    (fun Z' : BostConnesPartitionData R => Z' β) Z = Vol L :=
  synthesis_readout_of_explicit_comparison
    (fun Z' : BostConnesPartitionData R => Z' β) Z (Vol L) hComparison

section FiniteCutoffDirichletVolume

/-- Concrete `L`-term Dirichlet partial partition function `∑_{k=1}^{L} k^{-β}`. -/
noncomputable def projectiveDirichletPartition (L : ℕ) (β : ℝ) : ℝ :=
  ∑ k ∈ Finset.range L, ((k + 1 : ℕ) : ℝ) ^ (-β)

/-- Every partial Dirichlet partition readout is nonnegative. -/
theorem projectiveDirichletPartition_nonneg (L : ℕ) (β : ℝ) :
    0 ≤ projectiveDirichletPartition L β := by
  unfold projectiveDirichletPartition
  exact Finset.sum_nonneg fun k _ => Real.rpow_nonneg (by positivity) _

/-- Adding loops strictly increases the Dirichlet partial partition function. -/
theorem projectiveDirichletPartition_strictMono (β : ℝ) :
    StrictMono (fun L => projectiveDirichletPartition L β) := by
  refine strictMono_nat_of_lt_succ fun L => ?_
  unfold projectiveDirichletPartition
  rw [Finset.sum_range_succ]
  have hpos : 0 < ((L + 1 : ℕ) : ℝ) ^ (-β) := Real.rpow_pos_of_pos (by positivity) _
  linarith

/-- Increasing inverse temperature `β₁ ≤ β₂` decreases `projectiveDirichletPartition L`. -/
theorem projectiveDirichletPartition_antitone_beta (L : ℕ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    projectiveDirichletPartition L β₂ ≤ projectiveDirichletPartition L β₁ := by
  unfold projectiveDirichletPartition
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  exact Real.rpow_le_rpow_of_exponent_le hk (neg_le_neg hβ)

/-- Convergence of the finite-cutoff Dirichlet partition readout to `Re ζ(β)` for `1 < β`. -/
theorem projectiveDirichletPartition_tendsto_zeta_re {β : ℝ} (hβ : 1 < β) :
    Filter.Tendsto (fun L => projectiveDirichletPartition L β)
      Filter.atTop (nhds (riemannZeta (β : ℂ)).re) := by
  have hs : 1 < (β : ℂ).re := by simpa using hβ
  have hsumC : Summable (fun n : ℕ => 1 / (n + 1 : ℂ) ^ (β : ℂ)) := by
    have hbase : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (β : ℂ)) :=
      Complex.summable_one_div_nat_cpow.mpr hs
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase
  have hsumR : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-β)) := by
    have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-β)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact (summable_nat_add_iff 1).mpr hbase
  have htsum : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-β)) = (riemannZeta (β : ℂ)).re := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, Complex.re_tsum hsumC]
    refine tsum_congr fun n => ?_
    have hcast : (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) := by norm_num
    rw [hcast, ← Complex.ofReal_cpow (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) β]
    norm_cast
    rw [one_div, ← Real.rpow_neg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ))]
  rw [← htsum]
  exact hsumR.hasSum.tendsto_sum_nat

/-- Exact Basel bound at `β = 2`: every finite-loop Dirichlet volume is bounded by `π² / 6`,
and its `L → ∞` limit equals `π² / 6`. -/
theorem projectiveDirichletPartition_at_two_tendsto_basel :
    Filter.Tendsto (fun L => projectiveDirichletPartition L 2)
      Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
  have hlim := projectiveDirichletPartition_tendsto_zeta_re (by norm_num : (1 : ℝ) < 2)
  have hbasel : (riemannZeta (2 : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [riemannZeta_two]
    norm_cast
  simpa [hbasel] using hlim

/-- Monotone Basel upper bound for every finite cutoff `L` at `β = 2`. -/
theorem projectiveDirichletPartition_at_two_le_basel (L : ℕ) :
    projectiveDirichletPartition L 2 ≤ Real.pi ^ 2 / 6 := by
  have hlim := projectiveDirichletPartition_at_two_tendsto_basel
  have hmono : Monotone (fun n => projectiveDirichletPartition n 2) :=
    (projectiveDirichletPartition_strictMono 2).monotone
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨L, fun _ hn => hmono hn⟩)

end FiniteCutoffDirichletVolume

end InfoGeometry.Projective.BostConnes
