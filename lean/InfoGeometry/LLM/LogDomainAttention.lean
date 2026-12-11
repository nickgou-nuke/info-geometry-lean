/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EntropicAttention
import InfoGeometry.Physics.SinkhornPythagorean
import InfoGeometry.Spectrometry.SpectralOrientation

/-!
# Rectangular log-domain attention and the actual alternating projections

The log potentials are dimensionless. Positive margins a, b contribute log a,
log b respectively. Full log plan k already includes a row and a column update.
-/

noncomputable section
open Filter
open scoped Topology
namespace InfoGeometry.BalancedAttention
open InfoGeometry.Physics.AmariSinkhornAlternatingProjections
open InfoGeometry.Thermodynamics.SinkhornBirkhoff
open InfoGeometry.Spectrometry.SpectralOrientation

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Exponentiated full plans, numbered from the first completed pass. -/
def logSinkhornPlan (L : TransportPlan I J) (a : I → ℝ) (b : J → ℝ)
    (k : ℕ) : TransportPlan I J :=
  fun i j => Real.exp (fullLogPlan L (Real.log ∘ a) (Real.log ∘ b) 0 k i j)

/-- The spectral convention counts a step from the first completed sweep.
The second component of the transport recurrence is the next column potential. -/
theorem logSinkhornPlan_eq_logIterate (L : TransportPlan I J) (a : I → ℝ) (b : J → ℝ)
    (k : ℕ) : logSinkhornPlan L a b k = logIterate L a b (k + 1) := by
  let v := columnPotential L (Real.log ∘ a) (Real.log ∘ b) 0
  have hv (t : ℕ) : (logPotentials L a b t).2 = v t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      exact congrArg (fun z => colLogGain L b (rowLogGain L a z)) ih
  funext i j
  change Real.exp (L i j + v (k + 1) j + rowLogGain L a (v k) i) =
    Real.exp (L i j + rowLogGain L a (logPotentials L a b k).2 i +
      (logPotentials L a b (k + 1)).2 j)
  rw [hv k, hv (k + 1), add_right_comm]

variable [Nonempty I] [Nonempty J]

/-- Row-first log normalization agrees with ordinary scaling at every step. -/
theorem logSinkhornPlan_eq_iterate (L : TransportPlan I J) (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (k : ℕ) :
    logSinkhornPlan L a b k =
      sinkhornIterates (fun i j => Real.exp (L i j)) a b (k + 1) := by
  rw [logSinkhornPlan_eq_logIterate, logIterate_eq_sinkhornIterates L a b ha hb]

/-- Convergence of the actual log-domain plan, with uniqueness against
nonnegative competitors. No limit of the potentials is required. -/
theorem logSinkhornPlan_converges (E : RegularizationParam) (C : TransportPlan I J)
    (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hm : ∑ i, a i = ∑ j, b j) :
    ∃ S : ScalingPotentials I J,
      (∀ i, rowMass (sinkhornCoupling E C S) i = a i) ∧
      (∀ j, colMass (sinkhornCoupling E C S) j = b j) ∧
      Tendsto (logSinkhornPlan (fun i j => -C i j / E.eps) a b)
        atTop (𝓝 (sinkhornCoupling E C S)) ∧
      ∀ P : TransportPlan I J, (∀ i j, 0 ≤ P i j) →
        (∀ i, rowMass P i = a i) → (∀ j, colMass P j = b j) →
        freeEnergy E C (sinkhornCoupling E C S) ≤ freeEnergy E C P ∧
          (freeEnergy E C P = freeEnergy E C (sinkhornCoupling E C S) ↔
            P = sinkhornCoupling E C S) := by
  obtain ⟨S, hr, hc, ht, hmin⟩ := exists_entropic_limit E C a b ha hb hm
  refine ⟨S, hr, hc, ?_, hmin⟩
  have heq : logSinkhornPlan (fun i j => -C i j / E.eps) a b =
      fun k => sinkhornIterates (gibbsKernel E C) a b (k + 1) :=
    funext (logSinkhornPlan_eq_iterate (fun i j => -C i j / E.eps) a b ha hb)
  rw [heq]
  exact (tendsto_add_atTop_iff_nat 1).mpr ht

end InfoGeometry.BalancedAttention
