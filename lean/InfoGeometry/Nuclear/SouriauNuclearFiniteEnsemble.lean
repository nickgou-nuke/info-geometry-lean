/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization
import InfoGeometry.Canonical.SO3FenchelDuality
import InfoGeometry.Canonical.SouriauKKSForm
import InfoGeometry.Canonical.SouriauMassieuLogSumExpFisher
import Mathlib.Tactic.Ring

/-!
# Finite six-charge Souriau thermodynamics for nuclear configuration catalogues

This owner specializes the existing finite log-sum-exp Souriau calculus to the
six natural nuclear charges `(E, Jx, Jy, Jz, Np, Nn)`. A catalogue is a finite
set of supplied configurations with positive multiplicities encoded by their
real logarithms. The results below are finite-catalogue statements; they do
not identify such a catalogue with a full RHB Fock-space trace.

The formalized core is the natural-parameter pairing, Gibbs normalization,
the directional first and second derivatives of the Massieu potential, the
full finite covariance quadratic form, and the finite nuclear Lie algebra
`so(3) ⊕ ℝ³` with its algebraic KKS form. This does not claim that the supplied
catalogue is a full RHB Fock-space trace or is invariant under rotations.
The noncommutative matrix BKM metric and RHB solver adaptation remain separate
computational surfaces.
-/

noncomputable section

namespace InfoGeometry.Nuclear.SouriauNuclearFiniteEnsemble

open scoped BigOperators
open Finset
open InfoGeometry.Analytic

structure NuclearCharges where
  energy : ℝ
  jx : ℝ
  jy : ℝ
  jz : ℝ
  protons : ℝ
  neutrons : ℝ

structure NuclearThermalControls where
  beta : ℝ
  omegaX : ℝ
  omegaY : ℝ
  omegaZ : ℝ
  muProton : ℝ
  muNeutron : ℝ

def nuclearChargeCoordinates (q : NuclearCharges) : Fin 6 → ℝ := fun a =>
  match a.val with
  | 0 => q.energy
  | 1 => q.jx
  | 2 => q.jy
  | 3 => q.jz
  | 4 => q.protons
  | _ => q.neutrons

def nuclearNaturalCoordinates (t : NuclearThermalControls) : Fin 6 → ℝ := fun a =>
  match a.val with
  | 0 => t.beta
  | 1 => -t.beta * t.omegaX
  | 2 => -t.beta * t.omegaY
  | 3 => -t.beta * t.omegaZ
  | 4 => -t.beta * t.muProton
  | _ => -t.beta * t.muNeutron

/-- The six-coordinate pairing in explicit `(E,Jx,Jy,Jz,Np,Nn)` order. -/
def dot6 (x y : Fin 6 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 + x 5 * y 5

theorem nuclear_pairing_eq_cranked_energy (t : NuclearThermalControls)
    (q : NuclearCharges) :
    dot6 (nuclearNaturalCoordinates t) (nuclearChargeCoordinates q) =
      t.beta * (q.energy - t.omegaX * q.jx - t.omegaY * q.jy -
        t.omegaZ * q.jz - t.muProton * q.protons - t.muNeutron * q.neutrons) := by
  simp [dot6, nuclearNaturalCoordinates, nuclearChargeCoordinates]
  ring

structure Catalogue (ι : Type*) where
  charge : ι → NuclearCharges
  logMultiplicity : ι → ℝ

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def naturalEnergy (F : Catalogue ι) (β : Fin 6 → ℝ) (i : ι) : ℝ :=
  dot6 β (nuclearChargeCoordinates (F.charge i))

def unnormalizedWeight (F : Catalogue ι) (β : Fin 6 → ℝ) (i : ι) : ℝ :=
  Real.exp (F.logMultiplicity i - naturalEnergy F β i)

def partition (F : Catalogue ι) (β : Fin 6 → ℝ) : ℝ :=
  ∑ i, unnormalizedWeight F β i

def massieu (F : Catalogue ι) (β : Fin 6 → ℝ) : ℝ :=
  Real.log (partition F β)

def probability (F : Catalogue ι) (β : Fin 6 → ℝ) (i : ι) : ℝ :=
  unnormalizedWeight F β i / partition F β

def chargeMean (F : Catalogue ι) (β : Fin 6 → ℝ) (a : Fin 6) : ℝ :=
  ∑ i, probability F β i * nuclearChargeCoordinates (F.charge i) a

def directionalCharge (F : Catalogue ι) (v : Fin 6 → ℝ) (i : ι) : ℝ :=
  dot6 v (nuclearChargeCoordinates (F.charge i))

def directionalMean (F : Catalogue ι) (β v : Fin 6 → ℝ) : ℝ :=
  ∑ i, probability F β i * directionalCharge F v i

def directionalFisher (F : Catalogue ι) (β v : Fin 6 → ℝ) : ℝ :=
  ∑ i, probability F β i *
    (directionalCharge F v i - directionalMean F β v) ^ (2 : ℕ)

def coordinateDirection (a : Fin 6) : Fin 6 → ℝ :=
  fun b => if b = a then 1 else 0

def centeredNuclearCharge (F : Catalogue ι) (β : Fin 6 → ℝ) (i : ι)
    (a : Fin 6) : ℝ :=
  nuclearChargeCoordinates (F.charge i) a - chargeMean F β a

def chargeCovariance (F : Catalogue ι) (β : Fin 6 → ℝ) (a b : Fin 6) : ℝ :=
  ∑ i, probability F β i * centeredNuclearCharge F β i a *
    centeredNuclearCharge F β i b

def meanNaturalEnergy (F : Catalogue ι) (β : Fin 6 → ℝ) : ℝ :=
  ∑ i, probability F β i * naturalEnergy F β i

def meanLogMultiplicity (F : Catalogue ι) (β : Fin 6 → ℝ) : ℝ :=
  ∑ i, probability F β i * F.logMultiplicity i

def shannonEntropy (F : Catalogue ι) (β : Fin 6 → ℝ) : ℝ :=
  -∑ i, probability F β i * Real.log (probability F β i)

theorem unnormalizedWeight_pos (F : Catalogue ι) (β : Fin 6 → ℝ) (i : ι) :
    0 < unnormalizedWeight F β i := by
  unfold unnormalizedWeight
  exact Real.exp_pos _

theorem partition_pos (F : Catalogue ι) (β : Fin 6 → ℝ) :
    0 < partition F β := by
  unfold partition
  exact Finset.sum_pos (fun i _hi => unnormalizedWeight_pos F β i)
    Finset.univ_nonempty

theorem probability_pos (F : Catalogue ι) (β : Fin 6 → ℝ) (i : ι) :
    0 < probability F β i := by
  unfold probability
  exact div_pos (unnormalizedWeight_pos F β i) (partition_pos F β)

theorem probability_sum_one (F : Catalogue ι) (β : Fin 6 → ℝ) :
    ∑ i, probability F β i = 1 := by
  unfold probability partition
  have hne : (∑ i, unnormalizedWeight F β i) ≠ 0 :=
    (partition_pos F β).ne'
  calc
    ∑ i, unnormalizedWeight F β i / ∑ j, unnormalizedWeight F β j =
        (∑ i, unnormalizedWeight F β i) / (∑ j, unnormalizedWeight F β j) := by
          symm
          simpa using
            (Finset.sum_div
              (s := (Finset.univ : Finset ι))
              (f := fun i => unnormalizedWeight F β i)
              (a := ∑ j, unnormalizedWeight F β j))
    _ = 1 := div_self hne

private theorem dot6_line (β v q : Fin 6 → ℝ) (t : ℝ) :
    dot6 (fun a => β a + t * v a) q = dot6 β q + t * dot6 v q := by
  unfold dot6
  ring

private theorem partition_line_eq_logSumExpPartition (F : Catalogue ι)
    (β v : Fin 6 → ℝ) (t : ℝ) :
    partition F (fun a => β a + t * v a) =
      InfoGeometry.Analytic.logSumExpPartition
        (fun i => unnormalizedWeight F β i)
        (fun i => -directionalCharge F v i) t := by
  unfold partition InfoGeometry.Analytic.logSumExpPartition
  refine Finset.sum_congr rfl ?_
  intro i _hi
  have harg : F.logMultiplicity i -
      dot6 (fun a => β a + t * v a) (nuclearChargeCoordinates (F.charge i)) =
      (F.logMultiplicity i -
        dot6 β (nuclearChargeCoordinates (F.charge i))) +
        t * (-directionalCharge F v i) := by
    rw [dot6_line]
    unfold directionalCharge
    ring
  rw [unnormalizedWeight, naturalEnergy, harg, Real.exp_add]
  rfl

theorem massieu_line_eq_logSumExp (F : Catalogue ι) (β v : Fin 6 → ℝ) (t : ℝ) :
    massieu F (fun a => β a + t * v a) =
      InfoGeometry.Analytic.logSumExp
        (fun i => unnormalizedWeight F β i)
        (fun i => -directionalCharge F v i) t := by
  unfold massieu InfoGeometry.Analytic.logSumExp
  rw [partition_line_eq_logSumExpPartition]

private theorem logSumExpWeight_zero_eq_probability (F : Catalogue ι)
    (β v : Fin 6 → ℝ) (i : ι) :
    InfoGeometry.Analytic.logSumExpWeight
      (fun j => unnormalizedWeight F β j)
      (fun j => -directionalCharge F v j) 0 i = probability F β i := by
  unfold InfoGeometry.Analytic.logSumExpWeight
    InfoGeometry.Analytic.logSumExpPartition probability partition
  simp [unnormalizedWeight]

private theorem logSumExpMean_zero_eq_neg_directionalMean (F : Catalogue ι)
    (β v : Fin 6 → ℝ) :
    InfoGeometry.Analytic.logSumExpMean
      (fun i => unnormalizedWeight F β i)
      (fun i => -directionalCharge F v i) 0 = -directionalMean F β v := by
  rw [InfoGeometry.Analytic.logSumExpMean_eq_weighted_sum
    (w := fun i => unnormalizedWeight F β i)
    (a := fun i => -directionalCharge F v i)
    (hw := fun i => unnormalizedWeight_pos F β i) 0]
  calc
    ∑ i, InfoGeometry.Analytic.logSumExpWeight
        (fun j => unnormalizedWeight F β j)
        (fun j => -directionalCharge F v j) 0 i *
        (-directionalCharge F v i) =
      ∑ i, -(probability F β i * directionalCharge F v i) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [logSumExpWeight_zero_eq_probability]
        ring
    _ = -directionalMean F β v := by
      unfold directionalMean
      rw [Finset.sum_neg_distrib]

theorem massieu_directional_deriv (F : Catalogue ι) (β v : Fin 6 → ℝ) :
    deriv (fun t => massieu F (fun a => β a + t * v a)) 0 =
      -directionalMean F β v := by
  have hpath : (fun t => massieu F (fun a => β a + t * v a)) =
      InfoGeometry.Analytic.logSumExp
        (fun i => unnormalizedWeight F β i)
        (fun i => -directionalCharge F v i) := by
    funext t
    exact massieu_line_eq_logSumExp F β v t
  rw [hpath, InfoGeometry.Analytic.logSumExp_deriv_eq_mean
    (w := fun i => unnormalizedWeight F β i)
    (a := fun i => -directionalCharge F v i)
    (hw := fun i => unnormalizedWeight_pos F β i) 0]
  exact logSumExpMean_zero_eq_neg_directionalMean F β v

theorem massieu_directional_secondDeriv_eq_fisher (F : Catalogue ι)
    (β v : Fin 6 → ℝ) :
    deriv (fun s => deriv (fun t => massieu F (fun a => β a + t * v a)) s) 0 =
      directionalFisher F β v := by
  have hpath : (fun t => massieu F (fun a => β a + t * v a)) =
      InfoGeometry.Analytic.logSumExp
        (fun i => unnormalizedWeight F β i)
        (fun i => -directionalCharge F v i) := by
    funext t
    exact massieu_line_eq_logSumExp F β v t
  rw [hpath, InfoGeometry.Analytic.logSumExp_secondDeriv_eq_variance
    (w := fun i => unnormalizedWeight F β i)
    (a := fun i => -directionalCharge F v i)
    (hw := fun i => unnormalizedWeight_pos F β i) 0]
  rw [InfoGeometry.Analytic.logSumExpVariance_eq_centered
    (w := fun i => unnormalizedWeight F β i)
    (a := fun i => -directionalCharge F v i)
    (hw := fun i => unnormalizedWeight_pos F β i) 0]
  have hmean :
      (∑ j, InfoGeometry.Analytic.logSumExpWeight
        (fun k => unnormalizedWeight F β k)
        (fun k => -directionalCharge F v k) 0 j *
        (-directionalCharge F v j)) = -directionalMean F β v := by
    have h := logSumExpMean_zero_eq_neg_directionalMean F β v
    rw [← h]
    unfold InfoGeometry.Analytic.logSumExpMean InfoGeometry.Analytic.logSumExpMoment1
      InfoGeometry.Analytic.logSumExpWeight
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc
    ∑ i, InfoGeometry.Analytic.logSumExpWeight
        (fun j => unnormalizedWeight F β j)
        (fun j => -directionalCharge F v j) 0 i *
        (-directionalCharge F v i -
          ∑ j, InfoGeometry.Analytic.logSumExpWeight
            (fun k => unnormalizedWeight F β k)
            (fun k => -directionalCharge F v k) 0 j *
            (-directionalCharge F v j)) ^ (2 : ℕ) =
      ∑ i, probability F β i *
        (directionalCharge F v i - directionalMean F β v) ^ (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro i _hi
          rw [logSumExpWeight_zero_eq_probability, hmean]
          ring
    _ = directionalFisher F β v := rfl

theorem massieu_directional_secondDeriv_nonneg (F : Catalogue ι)
    (β v : Fin 6 → ℝ) :
    0 ≤ deriv (fun s => deriv (fun t => massieu F (fun a => β a + t * v a)) s) 0 := by
  rw [massieu_directional_secondDeriv_eq_fisher]
  unfold directionalFisher
  exact Finset.sum_nonneg fun i _hi =>
    mul_nonneg (le_of_lt (probability_pos F β i)) (sq_nonneg _)

theorem dot6_coordinateDirection (a : Fin 6) (q : Fin 6 → ℝ) :
    dot6 (coordinateDirection a) q = q a := by
  fin_cases a <;> simp [coordinateDirection, dot6]

theorem directionalCharge_coordinate (F : Catalogue ι) (a : Fin 6) (i : ι) :
    directionalCharge F (coordinateDirection a) i =
      nuclearChargeCoordinates (F.charge i) a := by
  unfold directionalCharge
  exact dot6_coordinateDirection a _

theorem directionalMean_coordinate (F : Catalogue ι) (β : Fin 6 → ℝ) (a : Fin 6) :
    directionalMean F β (coordinateDirection a) = chargeMean F β a := by
  unfold directionalMean chargeMean
  apply Finset.sum_congr rfl
  intro i _hi
  rw [directionalCharge_coordinate]

theorem massieu_coordinate_deriv (F : Catalogue ι) (β : Fin 6 → ℝ) (a : Fin 6) :
    deriv (fun t => massieu F (fun b => β b + t * coordinateDirection a b)) 0 =
      -chargeMean F β a := by
  calc
    deriv (fun t => massieu F (fun b => β b + t * coordinateDirection a b)) 0 =
        -directionalMean F β (coordinateDirection a) :=
          massieu_directional_deriv F β (coordinateDirection a)
    _ = -chargeMean F β a := by rw [directionalMean_coordinate]

theorem massieu_coordinate_secondDeriv_eq_covariance (F : Catalogue ι)
    (β : Fin 6 → ℝ) (a : Fin 6) :
    deriv (fun s => deriv
      (fun t => massieu F (fun b => β b + t * coordinateDirection a b)) s) 0 =
        chargeCovariance F β a a := by
  rw [massieu_directional_secondDeriv_eq_fisher]
  unfold directionalFisher chargeCovariance centeredNuclearCharge
  apply Finset.sum_congr rfl
  intro i _hi
  rw [directionalCharge_coordinate, directionalMean_coordinate]
  ring

theorem chargeCovariance_diagonal_nonneg (F : Catalogue ι)
    (β : Fin 6 → ℝ) (a : Fin 6) : 0 ≤ chargeCovariance F β a a := by
  unfold chargeCovariance centeredNuclearCharge
  refine Finset.sum_nonneg fun i _hi => ?_
  have hp : 0 ≤ probability F β i := le_of_lt (probability_pos F β i)
  convert mul_nonneg hp
    (sq_nonneg (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a)) using 1 <;> ring

private theorem dot6_eq_sum (x y : Fin 6 → ℝ) :
    dot6 x y = ∑ a : Fin 6, x a * y a := by
  simp [dot6, Fin.sum_univ_succ]
  ring

theorem chargeCovariance_quadratic_eq_directionalFisher (F : Catalogue ι)
    (β v : Fin 6 → ℝ) :
    (∑ a : Fin 6, ∑ b : Fin 6,
      v a * chargeCovariance F β a b * v b) =
      directionalFisher F β v := by
  have hmean : directionalMean F β v =
      dot6 v (fun a => chargeMean F β a) := by
    rw [dot6_eq_sum]
    unfold directionalMean directionalCharge
    calc
      (∑ i, probability F β i * dot6 v
          (nuclearChargeCoordinates (F.charge i))) =
        ∑ i, ∑ a : Fin 6, probability F β i *
          (v a * nuclearChargeCoordinates (F.charge i) a) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [dot6_eq_sum, Finset.mul_sum]
      _ = ∑ a : Fin 6, ∑ i, probability F β i *
          (v a * nuclearChargeCoordinates (F.charge i) a) := by
            rw [Finset.sum_comm]
      _ = ∑ a : Fin 6, v a *
          (∑ i, probability F β i * nuclearChargeCoordinates (F.charge i) a) := by
            apply Finset.sum_congr rfl
            intro a _ha
            calc
              (∑ i, probability F β i *
                  (v a * nuclearChargeCoordinates (F.charge i) a)) =
                ∑ i, v a * (probability F β i *
                  nuclearChargeCoordinates (F.charge i) a) := by
                    apply Finset.sum_congr rfl
                    intro i _hi
                    ring
              _ = v a *
                  (∑ i, probability F β i * nuclearChargeCoordinates (F.charge i) a) :=
                    (Finset.mul_sum _ _ _).symm
      _ = ∑ a : Fin 6, v a * chargeMean F β a := rfl
  have hcenter (i : ι) :
      directionalCharge F v i - directionalMean F β v =
        ∑ a : Fin 6, v a * centeredNuclearCharge F β i a := by
    rw [hmean]
    unfold directionalCharge centeredNuclearCharge
    simp_rw [dot6_eq_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    ring
  unfold chargeCovariance centeredNuclearCharge directionalFisher
  calc
    (∑ a : Fin 6, ∑ b : Fin 6,
      v a * (∑ i : ι, probability F β i *
        (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a) *
        (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b)) * v b) =
      ∑ a : Fin 6, ∑ b : Fin 6, ∑ i : ι,
        probability F β i *
          (v a * (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a)) *
          (v b * (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b)) := by
      apply Finset.sum_congr rfl
      intro a _ha
      apply Finset.sum_congr rfl
      intro b _hb
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = ∑ a : Fin 6, ∑ i : ι, ∑ b : Fin 6,
        probability F β i *
          (v a * (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a)) *
          (v b * (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b)) := by
      apply Finset.sum_congr rfl
      intro a _ha
      rw [Finset.sum_comm]
    _ = ∑ i : ι, ∑ a : Fin 6, ∑ b : Fin 6,
        probability F β i *
          (v a * (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a)) *
          (v b * (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b)) := by
      rw [Finset.sum_comm]
    _ = ∑ i : ι, probability F β i *
        (∑ a : Fin 6, v a * centeredNuclearCharge F β i a) ^ (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _hi
      calc
        (∑ a : Fin 6, ∑ b : Fin 6,
            probability F β i *
              (v a * (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a)) *
              (v b * (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b))) =
          ∑ a : Fin 6, probability F β i *
            (v a * (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a)) *
            (∑ b : Fin 6, v b *
              (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b)) := by
                apply Finset.sum_congr rfl
                intro a _ha
                exact (Finset.mul_sum (s := (Finset.univ : Finset (Fin 6)))
                  (a := probability F β i *
                    (v a * (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a)))
                  (f := fun b => v b *
                    (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b))).symm
        _ = ∑ a : Fin 6, probability F β i *
            ((∑ b : Fin 6, v b *
              (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b)) *
              (v a * (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a))) := by
                apply Finset.sum_congr rfl
                intro a _ha
                ring
        _ = probability F β i *
            ((∑ b : Fin 6, v b *
              (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b)) *
              (∑ a : Fin 6, v a *
                (nuclearChargeCoordinates (F.charge i) a - chargeMean F β a))) := by
                rw [← Finset.mul_sum]
                congr 1
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro a _ha
                ring
        _ = probability F β i *
            (∑ a : Fin 6, v a * centeredNuclearCharge F β i a) ^ (2 : ℕ) := by
                have hsum :
                    (∑ b : Fin 6, v b *
                      (nuclearChargeCoordinates (F.charge i) b - chargeMean F β b)) =
                    ∑ a : Fin 6, v a * centeredNuclearCharge F β i a := rfl
                rw [hsum]
                ring
    _ = ∑ i : ι, probability F β i *
        (directionalCharge F v i - directionalMean F β v) ^ (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [← hcenter i]
    _ = directionalFisher F β v := by
      unfold directionalFisher
      exact Finset.sum_congr rfl fun i _ => by ring

theorem chargeCovariance_posSemidefinite (F : Catalogue ι)
    (β v : Fin 6 → ℝ) :
    0 ≤ ∑ a : Fin 6, ∑ b : Fin 6,
      v a * chargeCovariance F β a b * v b := by
  rw [chargeCovariance_quadratic_eq_directionalFisher]
  unfold directionalFisher
  exact Finset.sum_nonneg fun i _hi =>
    mul_nonneg (le_of_lt (probability_pos F β i)) (sq_nonneg _)

theorem chargeCovariance_symm (F : Catalogue ι) (β : Fin 6 → ℝ)
    (a b : Fin 6) : chargeCovariance F β a b = chargeCovariance F β b a := by
  unfold chargeCovariance
  apply Finset.sum_congr rfl
  intro i _hi
  ring

theorem massieu_directional_secondDeriv_eq_covariance_quadratic
    (F : Catalogue ι) (β v : Fin 6 → ℝ) :
    deriv (fun s => deriv
      (fun t => massieu F (fun a => β a + t * v a)) s) 0 =
      ∑ a : Fin 6, ∑ b : Fin 6,
        v a * chargeCovariance F β a b * v b := by
  rw [massieu_directional_secondDeriv_eq_fisher,
    ← chargeCovariance_quadratic_eq_directionalFisher]

theorem log_probability_eq (F : Catalogue ι) (β : Fin 6 → ℝ) (i : ι) :
    Real.log (probability F β i) =
      F.logMultiplicity i - naturalEnergy F β i - massieu F β := by
  unfold probability unnormalizedWeight massieu
  rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (partition_pos F β)),
      Real.log_exp]

private theorem weighted_log_probability_eq (F : Catalogue ι) (β : Fin 6 → ℝ) :
    (∑ i, probability F β i * Real.log (probability F β i)) =
      meanLogMultiplicity F β - meanNaturalEnergy F β - massieu F β := by
  calc
    (∑ i, probability F β i * Real.log (probability F β i)) =
        ∑ i, probability F β i *
          (F.logMultiplicity i - naturalEnergy F β i - massieu F β) := by
            apply Finset.sum_congr rfl
            intro i _hi
            rw [log_probability_eq]
    _ = (∑ i, probability F β i * F.logMultiplicity i) -
          (∑ i, probability F β i * naturalEnergy F β i) -
          (∑ i, probability F β i * massieu F β) := by
            rw [show (∑ i, probability F β i *
                (F.logMultiplicity i - naturalEnergy F β i - massieu F β)) =
              ∑ i, (probability F β i * F.logMultiplicity i -
                (probability F β i * naturalEnergy F β i +
                  probability F β i * massieu F β)) by
                    apply Finset.sum_congr rfl
                    intro i _hi
                    ring]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            ring
    _ = meanLogMultiplicity F β - meanNaturalEnergy F β - massieu F β := by
          unfold meanLogMultiplicity meanNaturalEnergy
          rw [← Finset.sum_mul, probability_sum_one]
          simp

theorem shannonEntropy_eq_massieu_legendre (F : Catalogue ι) (β : Fin 6 → ℝ) :
    shannonEntropy F β =
      massieu F β + meanNaturalEnergy F β - meanLogMultiplicity F β := by
  unfold shannonEntropy
  rw [weighted_log_probability_eq]
  ring

/-! ## Finite nuclear symmetry algebra and its KKS form -/

open InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization

@[ext]
structure NuclearLieAlgebra where
  angular : SO3Vec
  central : Fin 3 → ℝ

instance : Zero NuclearLieAlgebra := ⟨⟨0, 0⟩⟩
instance : Add NuclearLieAlgebra := ⟨fun x y => ⟨x.angular + y.angular, x.central + y.central⟩⟩
instance : Neg NuclearLieAlgebra := ⟨fun x => ⟨-x.angular, -x.central⟩⟩
instance : SMul ℝ NuclearLieAlgebra := ⟨fun a x => ⟨a • x.angular, a • x.central⟩⟩

@[simp] private theorem nla_zero_angular : (0 : NuclearLieAlgebra).angular = 0 := rfl
@[simp] private theorem nla_zero_central : (0 : NuclearLieAlgebra).central = 0 := rfl
@[simp] private theorem nla_add_angular (x y : NuclearLieAlgebra) : (x + y).angular = x.angular + y.angular := rfl
@[simp] private theorem nla_add_central (x y : NuclearLieAlgebra) : (x + y).central = x.central + y.central := rfl
@[simp] private theorem nla_neg_angular (x : NuclearLieAlgebra) : (-x).angular = -x.angular := rfl
@[simp] private theorem nla_neg_central (x : NuclearLieAlgebra) : (-x).central = -x.central := rfl
@[simp] private theorem nla_smul_angular (a : ℝ) (x : NuclearLieAlgebra) : (a • x).angular = a • x.angular := rfl
@[simp] private theorem nla_smul_central (a : ℝ) (x : NuclearLieAlgebra) : (a • x).central = a • x.central := rfl

instance : AddCommGroup NuclearLieAlgebra where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]

instance : Module ℝ NuclearLieAlgebra where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [smul_add, mul_add]
  add_smul a b x := by ext <;> simp [add_smul, add_mul]
  zero_smul x := by ext <;> simp

instance : Bracket NuclearLieAlgebra NuclearLieAlgebra :=
  ⟨fun x y => ⟨⟨so3Bracket x.angular.val y.angular.val⟩, 0⟩⟩

@[simp] private theorem nla_bracket_angular (x y : NuclearLieAlgebra) :
    (⁅x, y⁆ : NuclearLieAlgebra).angular = ⟨so3Bracket x.angular.val y.angular.val⟩ := rfl
@[simp] private theorem nla_bracket_central (x y : NuclearLieAlgebra) :
    (⁅x, y⁆ : NuclearLieAlgebra).central = 0 := rfl

instance : LieRing NuclearLieAlgebra where
  add_lie x y z := by
    apply NuclearLieAlgebra.ext
    · apply SO3Vec.ext
      exact so3Bracket_add_left x.angular.val y.angular.val z.angular.val
    · simp
  lie_add x y z := by
    apply NuclearLieAlgebra.ext
    · apply SO3Vec.ext
      exact so3Bracket_add_right x.angular.val y.angular.val z.angular.val
    · simp
  lie_self x := by
    apply NuclearLieAlgebra.ext
    · apply SO3Vec.ext
      exact so3Bracket_self x.angular.val
    · simp
  leibniz_lie x y z := by
    apply NuclearLieAlgebra.ext
    · apply SO3Vec.ext
      exact congrArg SO3Vec.val (leibniz_lie x.angular y.angular z.angular)
    · simp

instance : LieAlgebra ℝ NuclearLieAlgebra where
  lie_smul a x y := by
    apply NuclearLieAlgebra.ext
    · apply SO3Vec.ext
      exact so3Bracket_smul_right a x.angular.val y.angular.val
    · simp

def nuclearChargeAngular (q : NuclearCharges) : Fin 3 → ℝ := fun i =>
  match i.val with
  | 0 => q.jx
  | 1 => q.jy
  | _ => q.jz

def nuclearChargeCentral (q : NuclearCharges) : Fin 3 → ℝ := fun i =>
  match i.val with
  | 0 => q.energy
  | 1 => q.protons
  | _ => q.neutrons

def nuclearControlAngular (t : NuclearThermalControls) : Fin 3 → ℝ := fun i =>
  match i.val with
  | 0 => -t.beta * t.omegaX
  | 1 => -t.beta * t.omegaY
  | _ => -t.beta * t.omegaZ

def nuclearControlCentral (t : NuclearThermalControls) : Fin 3 → ℝ := fun i =>
  match i.val with
  | 0 => t.beta
  | 1 => -t.beta * t.muProton
  | _ => -t.beta * t.muNeutron

def nuclearThermalElement (t : NuclearThermalControls) : NuclearLieAlgebra :=
  ⟨⟨nuclearControlAngular t⟩, nuclearControlCentral t⟩

def nuclearChargeDual (q : NuclearCharges) : Module.Dual ℝ NuclearLieAlgebra where
  toFun x := dotProduct (nuclearChargeAngular q) x.angular.val +
    dotProduct (nuclearChargeCentral q) x.central
  map_add' x y := by
    change dotProduct (nuclearChargeAngular q) (x.angular.val + y.angular.val) +
        dotProduct (nuclearChargeCentral q) (x.central + y.central) = _
    rw [dotProduct_add, dotProduct_add]
    ring
  map_smul' a x := by
    change dotProduct (nuclearChargeAngular q) (a • x.angular.val) +
        dotProduct (nuclearChargeCentral q) (a • x.central) =
      a • (dotProduct (nuclearChargeAngular q) x.angular.val +
        dotProduct (nuclearChargeCentral q) x.central)
    rw [dotProduct_smul, dotProduct_smul]
    simp [smul_eq_mul]
    ring

def nuclearLiePairing (t : NuclearThermalControls) (q : NuclearCharges) : ℝ :=
  nuclearChargeDual q (nuclearThermalElement t)

theorem nuclearLiePairing_eq_sixCoordinatePairing (t : NuclearThermalControls)
    (q : NuclearCharges) :
    nuclearLiePairing t q =
      dot6 (nuclearNaturalCoordinates t) (nuclearChargeCoordinates q) := by
  simp [nuclearLiePairing, nuclearChargeDual, nuclearThermalElement,
    nuclearChargeAngular, nuclearChargeCentral, nuclearControlAngular,
    nuclearControlCentral, nuclearNaturalCoordinates, nuclearChargeCoordinates,
    dot6, dotProduct, Fin.sum_univ_succ]
  ring

theorem nuclearLiePairing_eq_cranked_energy (t : NuclearThermalControls)
    (q : NuclearCharges) :
    nuclearLiePairing t q = t.beta *
      (q.energy - t.omegaX * q.jx - t.omegaY * q.jy - t.omegaZ * q.jz -
        t.muProton * q.protons - t.muNeutron * q.neutrons) := by
  rw [nuclearLiePairing_eq_sixCoordinatePairing]
  exact nuclear_pairing_eq_cranked_energy t q

def nuclearKKS (q : NuclearCharges) (X Y : NuclearLieAlgebra) : ℝ :=
  SouriauKKS.kksForm (nuclearChargeDual q) X Y

theorem nuclearKKS_skew (q : NuclearCharges) (X Y : NuclearLieAlgebra) :
    nuclearKKS q X Y = -nuclearKKS q Y X :=
  SouriauKKS.kksForm_skew (nuclearChargeDual q) X Y

theorem nuclearKKS_jacobi (q : NuclearCharges) (X Y Z : NuclearLieAlgebra) :
    nuclearKKS q X ⁅Y, Z⁆ + nuclearKKS q Y ⁅Z, X⁆ +
      nuclearKKS q Z ⁅X, Y⁆ = 0 :=
  SouriauKKS.kksForm_jacobi (nuclearChargeDual q) X Y Z

def nuclearCentralElement (c : Fin 3 → ℝ) : NuclearLieAlgebra := ⟨0, c⟩

theorem nuclearCentralElement_bracket_left (c : Fin 3 → ℝ)
    (X : NuclearLieAlgebra) : ⁅nuclearCentralElement c, X⁆ = 0 := by
  apply NuclearLieAlgebra.ext
  · apply SO3Vec.ext
    ext i
    simp [nuclearCentralElement]
    change so3Bracket 0 X.angular.val i = 0
    fin_cases i <;> simp [so3Bracket]
  · simp

theorem nuclearKKS_vanishes_on_central (q : NuclearCharges) (c : Fin 3 → ℝ)
    (X : NuclearLieAlgebra) : nuclearKKS q (nuclearCentralElement c) X = 0 := by
  unfold nuclearKKS SouriauKKS.kksForm
  rw [nuclearCentralElement_bracket_left]
  simp

theorem nuclearKKS_angular_restriction (q : NuclearCharges)
    (A B : SO3Vec) :
    nuclearKKS q ⟨A, 0⟩ ⟨B, 0⟩ =
      so3KKS (nuclearChargeAngular q) A.val B.val := by
  simp [nuclearKKS, SouriauKKS.kksForm, nuclearChargeDual,
    nuclearChargeCentral, so3KKS, so3Bracket, dotProduct, Fin.sum_univ_three]

def nuclearAngularCasimir (q : NuclearCharges) : ℝ :=
  InfoGeometry.Canonical.SO3FenchelDuality.casimir (nuclearChargeAngular q)

def nuclearCoadjointAction
    (R : InfoGeometry.Canonical.SO3FenchelDuality.SO3)
    (q : NuclearCharges) : NuclearCharges :=
  let J := InfoGeometry.Canonical.SO3FenchelDuality.so3Action R
    (nuclearChargeAngular q)
  { energy := q.energy
    jx := J 0
    jy := J 1
    jz := J 2
    protons := q.protons
    neutrons := q.neutrons }

theorem nuclearCoadjointAction_central_coordinates
    (R : InfoGeometry.Canonical.SO3FenchelDuality.SO3) (q : NuclearCharges) :
    (nuclearCoadjointAction R q).energy = q.energy ∧
    (nuclearCoadjointAction R q).protons = q.protons ∧
    (nuclearCoadjointAction R q).neutrons = q.neutrons := by
  simp [nuclearCoadjointAction]

theorem nuclearAngularCasimir_coadjoint_invariant
    (R : InfoGeometry.Canonical.SO3FenchelDuality.SO3) (q : NuclearCharges) :
    nuclearAngularCasimir (nuclearCoadjointAction R q) = nuclearAngularCasimir q := by
  change InfoGeometry.Canonical.SO3FenchelDuality.casimir
      (InfoGeometry.Canonical.SO3FenchelDuality.so3Action R (nuclearChargeAngular q)) =
    InfoGeometry.Canonical.SO3FenchelDuality.casimir (nuclearChargeAngular q)
  exact InfoGeometry.Canonical.SO3FenchelDuality.casimir_invariant_on_orbit
    (nuclearChargeAngular q) R

end InfoGeometry.Nuclear.SouriauNuclearFiniteEnsemble
