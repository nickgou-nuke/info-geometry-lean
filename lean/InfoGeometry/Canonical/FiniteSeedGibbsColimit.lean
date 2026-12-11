/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlgebraicKMSStateColimitReadback
import InfoGeometry.Canonical.GibbsParityTower
import InfoGeometry.Canonical.MatrixGibbsEntropy
import Mathlib.Analysis.Matrix.Normed
set_option autoImplicit false

/-! Arbitrary finite Gibbs seeds on the existing algebraic matrix colimit.
This proves algebraic positivity and normalization; no completed C⋆ state or
analytic KMS assertion is made.
-/

noncomputable section
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace InfoGeometry.Canonical.AlgebraicKMSStateColimit

open InfoGeometry.Canonical.CuntzMatrixAlgebraicStarColimit
open InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
open InfoGeometry.Canonical.FiniteMatrixGibbsFunctional
open InfoGeometry.Canonical.MatrixGibbsEntropy
open InfoGeometry.Canonical.CuntzMatrixCompatibleStateNet
open InfoGeometry.Canonical.CuntzMatrixTraceTower

/-- Transporting the seed changes its representative, not its colimit unit. -/
theorem stageGibbsUnit_transport {k n : ℕ} (hkn : k ≤ n)
    (H : MatrixStage k) (Hn : MatrixStage n)
    (hH : H.IsHermitian) (hHn : Hn.IsHermitian)
    (htransport : Hn = rawMap hkn H) (β : ℝ) :
    stageUnitToColimit k (gibbsDensityUnit H hH β) =
      stageUnitToColimit n (gibbsDensityUnit Hn hHn β) := by
  apply Units.ext
  simp only [stageUnitToColimit_coe, gibbsDensityUnit_coe]
  rw [← CuntzMatrixCompatibleStateNet.gibbsDensity_rawMap hkn H Hn hH hHn htransport β]
  exact (stageInjection_transition hkn (gibbsDensity H hH β)).symm

/-- Readback holds for every later-stage observable, not only seed images. -/
theorem finiteSeedGibbs_later_stage {k n : ℕ} (hkn : k ≤ n)
    (H : MatrixStage k) (Hn : MatrixStage n)
    (hH : H.IsHermitian) (hHn : Hn.IsHermitian)
    (htransport : Hn = rawMap hkn H) (β : ℝ) (X : MatrixStage n) :
    normalizedDeltaWeightedFunctional
        (stageUnitToColimit k (gibbsDensityUnit H hH β))
        (stageInjection n X) = gibbsFunctional Hn hHn β X := by
  rw [stageGibbsUnit_transport hkn H Hn hH hHn htransport β]
  exact normalizedDeltaWeightedFunctional_stage_eq_gibbsFunctional Hn hHn β X

/-- Readback of the actual finite CFC log-difference along the Gibbs
exponential arc from the compatible algebraic state on the filtered matrix
colimit.  This is a finite-stage observable evaluated by a colimit state; it
does not assert existence of a continuous functional calculus or Araki
relative entropy on a von Neumann completion. -/
theorem finiteSeedGibbs_relativeLogTrace_later_stage
    {k n : ℕ} (hkn : k ≤ n)
    (H : MatrixStage k) (hH : H.IsHermitian) (β₁ β₂ : ℝ) :
    normalizedDeltaWeightedFunctional
        (stageUnitToColimit k (gibbsDensityUnit H hH β₁))
        (stageInjection n
          (CFC.log (normalizedGibbsDensity (rawMap hkn H)
              (rawMap_preserves_isHermitian hkn H hH) β₁) -
            CFC.log (normalizedGibbsDensity (rawMap hkn H)
              (rawMap_preserves_isHermitian hkn H hH) β₂))) =
      ((β₂ - β₁ : ℝ) : ℂ) *
          gibbsFunctional (rawMap hkn H)
            (rawMap_preserves_isHermitian hkn H hH) β₁ (rawMap hkn H) +
        ((Real.log (gibbsPartition (rawMap hkn H)
            (rawMap_preserves_isHermitian hkn H hH) β₂) -
          Real.log (gibbsPartition (rawMap hkn H)
            (rawMap_preserves_isHermitian hkn H hH) β₁) : ℝ) : ℂ) := by
  rw [finiteSeedGibbs_later_stage hkn H (rawMap hkn H) hH
    (rawMap_preserves_isHermitian hkn H hH) rfl β₁]
  exact gibbsFunctional_logDensityDifference (rawMap hkn H)
      (rawMap_preserves_isHermitian hkn H hH) β₁ β₂

/-- The two-temperature logarithmic observable is compatible with the
successor embedding, although either trace-normalized Gibbs density separately
acquires a dimension-dependent normalization.  The common `log 2` shift of
the partition functions cancels in their difference. -/
theorem relativeLogObservable_concreteStep
    (n : ℕ) (H : MatrixStage n) (hH : H.IsHermitian) (β₁ β₂ : ℝ) :
    concreteStep n
        (CFC.log (normalizedGibbsDensity H hH β₁) -
          CFC.log (normalizedGibbsDensity H hH β₂)) =
      CFC.log (normalizedGibbsDensity (concreteStep n H)
          (concreteStep_preserves_isHermitian n H hH) β₁) -
        CFC.log (normalizedGibbsDensity (concreteStep n H)
          (concreteStep_preserves_isHermitian n H hH) β₂) := by
  let hH' := concreteStep_preserves_isHermitian n H hH
  have hpart (β : ℝ) :
      gibbsPartition (concreteStep n H) hH' β =
        2 * gibbsPartition H hH β := by
    unfold gibbsPartition
    rw [← CuntzMatrixCompatibleStateNet.gibbsDensity_concreteStep n H
      (concreteStep n H) hH hH' rfl β,
      PolarFrameTraceDensity.traceMass,
      CuntzMatrixTraceTower.concreteStep_trace]
    simp [PolarFrameTraceDensity.traceMass, Complex.mul_re]
  have hlogpart :
      Real.log (gibbsPartition (concreteStep n H) hH' β₂) -
        Real.log (gibbsPartition (concreteStep n H) hH' β₁) =
      Real.log (gibbsPartition H hH β₂) -
        Real.log (gibbsPartition H hH β₁) := by
    rw [hpart β₂, hpart β₁,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (gibbsPartition_pos H hH β₂).ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (gibbsPartition_pos H hH β₁).ne']
    ring
  rw [log_normalizedGibbsDensity_sub H hH β₁ β₂,
    log_normalizedGibbsDensity_sub (concreteStep n H) hH' β₁ β₂]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [map_add, map_smul, map_smul, map_one, hlogpart]
  rfl

/-- The two-temperature log observable defines the same element of the
algebraic filtered colimit before and after a successor-stage transport. -/
theorem relativeLogObservable_stageInjection_succ
    (n : ℕ) (H : MatrixStage n) (hH : H.IsHermitian) (β₁ β₂ : ℝ) :
    stageInjection (n + 1)
        (CFC.log (normalizedGibbsDensity (concreteStep n H)
            (concreteStep_preserves_isHermitian n H hH) β₁) -
          CFC.log (normalizedGibbsDensity (concreteStep n H)
            (concreteStep_preserves_isHermitian n H hH) β₂)) =
      stageInjection n
        (CFC.log (normalizedGibbsDensity H hH β₁) -
          CFC.log (normalizedGibbsDensity H hH β₂)) := by
  rw [← relativeLogObservable_concreteStep n H hH β₁ β₂]
  rw [← CuntzMatrixAlgebraicStarColimit.concreteMap_succ_step n]
  exact stageInjection_concrete_transition (Nat.le_succ n) _

/-- The compatible colimit Gibbs state evaluates the finite-stage relative-log
observable with the same value after one successor transition. -/
theorem finiteSeedGibbs_relativeLogTrace_successor_compatible
    (n : ℕ) (H : MatrixStage n) (hH : H.IsHermitian) (β₁ β₂ : ℝ) :
    gibbsFunctional (concreteStep n H)
        (concreteStep_preserves_isHermitian n H hH)
        β₁
        (CFC.log (normalizedGibbsDensity (concreteStep n H)
            (concreteStep_preserves_isHermitian n H hH) β₁) -
          CFC.log (normalizedGibbsDensity (concreteStep n H)
            (concreteStep_preserves_isHermitian n H hH) β₂)) =
      gibbsFunctional H hH β₁
        (CFC.log (normalizedGibbsDensity H hH β₁) -
          CFC.log (normalizedGibbsDensity H hH β₂)) := by
  rw [← relativeLogObservable_concreteStep n H hH β₁ β₂]
  exact CuntzMatrixCompatibleStateNet.gibbsFunctional_concreteStep
    n H (concreteStep n H) hH (concreteStep_preserves_isHermitian n H hH) rfl β₁ _

/-- For the repository's propagated Hamiltonian diagram, the two-temperature
log observable has the same image in the algebraic filtered colimit at every
pair of stages.  This uses actual successor compatibility and induction on
the directed index order. -/
theorem propagatedHamiltonian_relativeLogObservable_stageInjection
    (H₀ : MatrixStage 0) (h₀ : H₀.IsHermitian) {i j : ℕ}
    (hij : i ≤ j) (β₁ β₂ : ℝ) :
    stageInjection j
        (CFC.log (normalizedGibbsDensity
            (propagatedHamiltonian H₀ j)
            (propagatedHamiltonian_isHermitian H₀ h₀ j) β₁) -
          CFC.log (normalizedGibbsDensity
            (propagatedHamiltonian H₀ j)
            (propagatedHamiltonian_isHermitian H₀ h₀ j) β₂)) =
      stageInjection i
        (CFC.log (normalizedGibbsDensity
            (propagatedHamiltonian H₀ i)
            (propagatedHamiltonian_isHermitian H₀ h₀ i) β₁) -
          CFC.log (normalizedGibbsDensity
            (propagatedHamiltonian H₀ i)
            (propagatedHamiltonian_isHermitian H₀ h₀ i) β₂)) := by
  induction hij with
  | refl => rfl
  | @step j hij ih =>
      have hnext := relativeLogObservable_stageInjection_succ j
        (propagatedHamiltonian H₀ j)
        (propagatedHamiltonian_isHermitian H₀ h₀ j)
        β₁ β₂
      calc
        stageInjection (j + 1)
            (CFC.log (normalizedGibbsDensity
                (propagatedHamiltonian H₀ (j + 1))
                (propagatedHamiltonian_isHermitian H₀ h₀ (j + 1)) β₁) -
              CFC.log (normalizedGibbsDensity
                (propagatedHamiltonian H₀ (j + 1))
                (propagatedHamiltonian_isHermitian H₀ h₀ (j + 1)) β₂)) =
          stageInjection j
            (CFC.log (normalizedGibbsDensity
                (propagatedHamiltonian H₀ j)
                (propagatedHamiltonian_isHermitian H₀ h₀ j) β₁) -
              CFC.log (normalizedGibbsDensity
                (propagatedHamiltonian H₀ j)
                (propagatedHamiltonian_isHermitian H₀ h₀ j) β₂)) := by
          simpa [CuntzMatrixCompatibleStateNet.propagatedHamiltonian] using hnext
        _ = stageInjection i
            (CFC.log (normalizedGibbsDensity
                (propagatedHamiltonian H₀ i)
                (propagatedHamiltonian_isHermitian H₀ h₀ i) β₁) -
              CFC.log (normalizedGibbsDensity
                (propagatedHamiltonian H₀ i)
                (propagatedHamiltonian_isHermitian H₀ h₀ i) β₂)) := ih

/-- Readback of the finite relative-log observable by the actual algebraic
colimit Gibbs state associated to the propagated Hamiltonian family.  Stage
independence is supplied by
`propagatedHamiltonian_relativeLogObservable_stageInjection`; this remains an
algebraic-colimit statement and makes no von Neumann normality or Araki
entropy claim. -/
theorem propagatedHamiltonian_relativeLogColimit_readback
    (H₀ : MatrixStage 0) (h₀ : H₀.IsHermitian) (n : ℕ)
    (β₁ β₂ : ℝ) :
    propagatedHamiltonianGibbsColimit H₀ h₀ β₁
        (stageInjection n
          (CFC.log (normalizedGibbsDensity
              (propagatedHamiltonian H₀ n)
              (propagatedHamiltonian_isHermitian H₀ h₀ n) β₁) -
            CFC.log (normalizedGibbsDensity
              (propagatedHamiltonian H₀ n)
              (propagatedHamiltonian_isHermitian H₀ h₀ n) β₂))) =
      ((β₂ - β₁ : ℝ) : ℂ) *
          gibbsFunctional (propagatedHamiltonian H₀ n)
            (propagatedHamiltonian_isHermitian H₀ h₀ n) β₁
            (propagatedHamiltonian H₀ n) +
        ((Real.log (gibbsPartition (propagatedHamiltonian H₀ n)
            (propagatedHamiltonian_isHermitian H₀ h₀ n) β₂) -
          Real.log (gibbsPartition (propagatedHamiltonian H₀ n)
            (propagatedHamiltonian_isHermitian H₀ h₀ n) β₁) : ℝ) : ℂ) := by
  change gibbsColimitFunctional (propagatedHamiltonian H₀)
      (propagatedHamiltonian_isHermitian H₀ h₀) β₁
      (gibbsStageFunctional_compatible (propagatedHamiltonian H₀)
        (propagatedHamiltonian_isHermitian H₀ h₀) β₁
        (propagatedHamiltonian_compatible H₀)) _ = _
  rw [gibbsColimitFunctional_stage]
  exact gibbsFunctional_logDensityDifference
    (propagatedHamiltonian H₀ n)
    (propagatedHamiltonian_isHermitian H₀ h₀ n) β₁ β₂

/-- An arbitrary finite seed normalizes the existing global functional. -/
theorem finiteSeedGibbs_one {k : ℕ}
    (H : MatrixStage k) (hH : H.IsHermitian) (β : ℝ) :
    normalizedDeltaWeightedFunctional
        (stageUnitToColimit k (gibbsDensityUnit H hH β)) 1 = 1 := by
  have h := normalizedDeltaWeightedFunctional_stage_eq_gibbsFunctional
    H hH β (1 : MatrixStage k)
  simpa only [map_one, gibbsFunctional_one] using h

/-- Positivity for every algebraic-colimit element, using a common finite stage. -/
theorem finiteSeedGibbs_positive {k : ℕ}
    (H : MatrixStage k) (hH : H.IsHermitian) (β : ℝ) (x : Carrier) :
    0 ≤ (normalizedDeltaWeightedFunctional
      (stageUnitToColimit k (gibbsDensityUnit H hH β)) (star x * x)).re := by
  induction x using DirectLimit.induction with
  | _ j a =>
      let m := max k j
      have hkm : k ≤ m := le_max_left k j
      have hjm : j ≤ m := le_max_right k j
      let Hm : MatrixStage m := rawMap hkm H
      have hHm : Hm.IsHermitian := by
        change star (rawMap hkm H) = rawMap hkm H
        rw [← map_star]
        exact congrArg (rawMap hkm) hH
      let b : MatrixStage m := rawMap hjm a
      have hx : (⟦⟨j, a⟩⟧ : Carrier) = stageInjection m b := by
        exact (stageInjection_transition hjm a).symm
      rw [hx, ← stageInjection_star, ← stageInjection_mul]
      rw [finiteSeedGibbs_later_stage hkm H Hm hH hHm rfl β]
      exact gibbsFunctional_positive Hm hHm β b

/-- Seed odd cancellation is a genuine readout of the global functional. -/
theorem finiteSeedGibbs_seed_odd_zero {k : ℕ}
    (H Γ X : MatrixStage k) (hH : H.IsHermitian)
    (hcomm : Commute H Γ) (hΓ : Γ * Γ = 1)
    (hodd : X * Γ = -(Γ * X)) (β : ℝ) :
    normalizedDeltaWeightedFunctional
        (stageUnitToColimit k (gibbsDensityUnit H hH β))
        (stageInjection k X) = 0 := by
  rw [normalizedDeltaWeightedFunctional_stage_eq_gibbsFunctional]
  exact gibbsFunctional_odd_zero H Γ X hH hcomm hΓ hodd β

end InfoGeometry.Canonical.AlgebraicKMSStateColimit
