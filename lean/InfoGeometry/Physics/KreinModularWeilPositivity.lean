/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.KreinPositiveMetricObstruction
import InfoGeometry.Physics.KleinFourBottlePinPullback
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.KreinModularWeilPositivity

open InfoGeometry.Canonical
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Physics.KreinFundamentalSymmetry
open InfoGeometry.Physics.KreinHodgeDiracDrazin
open InfoGeometry.Physics.KreinJordanCurvatureExample
open InfoGeometry.Physics.KreinPositiveMetricObstruction
open InfoGeometry.Physics.KleinFourPinCohomology
open InfoGeometry.Physics.KleinFourBottlePinPullback
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.OperatorWeightedWeilPositivity
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent
open InfoGeometry.Canonical.FiniteTomitaKuboMori
open Matrix

/-- **Unified Klein–Krein–Chiral–Pin–Drazin Positive Metric Restoration Correspondence:**
1. Local BKM susceptibility Gram positivity holds unconditionally for any faithful density `p > 0`.
2. Reflected operator-weighted Weil positivity holds iff every reflected feature pair agrees.
3. Any positive-definite metric making `D` self-adjoint forces the local Jordan obstruction `N = 0`.
4. Pulling back a `V₄` binary reflection multiplier `(α, β, γ)` to the Klein bottle group `𝒦`
   collapses the global Berezinian Pin anomaly to `parity * (β + γ)`. -/
theorem klein_krein_chiral_pin_drazin_correspondence
    {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (σ : I → I) (hσ : Function.Involutive σ)
    (KH : KreinHodgeDrazinTriple ι)
    (parity α β γ : ZMod 2) :
    (∀ v : I → ℝ, 0 ≤ gramForm p F v v) ∧
    ((∀ v : I → ℝ, 0 ≤ operatorWeil p F σ v) ↔ ∀ i : I, F (σ i) = F i) ∧
    ((∃ H : Matrix ι ι ℝ, IsPosDefMetric H ∧ KH.T.Dᵀ * H = H * KH.T.D) → KH.T.N = 0) ∧
    (parity * defect (pullback (canonicalV4 α β γ)) = parity * (β + γ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    exact gram_nonnegative p hp F v
  · exact operator_weil_positivity_iff_features p hp F σ hσ
  · rintro ⟨H, hH, hsa⟩
    exact radical_nilpotent_zero_of_posMetric KH.T H hH hsa
  · exact berezinian_pullback_anomaly_cancel parity α β γ

/-- Explicit 5D witness separating:
- positive BKM susceptibility (`> 0` on the higher even Jordan curvature feature `X₂`),
- failure of positive-metric restoration (`N ≠ 0`, no `H > 0` with `Dᵀ H = H D`),
- failure of CPT restoration (`J C > 0` with `[C, D] = 0`). -/
theorem example5_bkm_positive_yet_no_posMetric (p : Fin 5 → ℝ) (hp : ∀ i, 0 < p i) :
    0 < kuboPair p
          (chiralFeature kreinTriple5.T
            ChiralHodgeDrazinBerezinianJetExample.A
            ChiralHodgeDrazinBerezinianJetExample.B 2)
          (chiralFeature kreinTriple5.T
            ChiralHodgeDrazinBerezinianJetExample.A
            ChiralHodgeDrazinBerezinianJetExample.B 2) ∧
    (¬ ∃ H : Matrix (Fin 5) (Fin 5) ℝ,
      IsPosDefMetric H ∧ kreinTriple5.T.Dᵀ * H = H * kreinTriple5.T.D) ∧
    (¬ ∃ C : Matrix (Fin 5) (Fin 5) ℝ,
      C * C = 1 ∧ C * kreinTriple5.T.D = kreinTriple5.T.D * C ∧
        IsPosDefMetric (kreinTriple5.K.J * C)) :=
  ⟨jordan_second_gram_positive p hp, example5_no_posMetric, example5_no_cpt_restoration⟩

end InfoGeometry.Physics.KreinModularWeilPositivity
