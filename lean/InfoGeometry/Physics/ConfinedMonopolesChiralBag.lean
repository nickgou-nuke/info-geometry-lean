/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace ConfinedMonopolesChiralBag

open Matrix

section BagBoundaryAndWittenVenezianoBranches

def eps3 : Fin 3 → Fin 3 → Fin 3 → ℂ
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

def eps3Real : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

def NormalColorElectricZero {nc : ℕ} (n : Fin 3 → ℝ) (E : Fin nc → Fin 3 → ℝ) : Prop :=
  ∀ a : Fin nc, ∑ i : Fin 3, n i * E a i = 0

def TangentialColorMagneticZero {nc : ℕ} (n : Fin 3 → ℝ) (B : Fin nc → Fin 3 → ℝ) : Prop :=
  ∀ a : Fin nc, ∀ i j : Fin 3, n i * B a j - n j * B a i = 0

def colorPoyntingNormalFlux {nc : ℕ} (n : Fin 3 → ℝ) (E B : Fin nc → Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin nc, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    eps3Real i j k * n i * E a j * B a k

theorem bagBoundary_colorPoyntingNormalFlux_zero {nc : ℕ}
    (n : Fin 3 → ℝ) (hn : ∑ i : Fin 3, n i ^ 2 = 1)
    (E B : Fin nc → Fin 3 → ℝ)
    (hB : TangentialColorMagneticZero n B) :
    colorPoyntingNormalFlux n E B = 0 := by
  have hBrad : ∀ a : Fin nc, ∀ k : Fin 3,
      B a k = n k * (∑ l : Fin 3, n l * B a l) := by
    intro a k
    have hsum : ∑ l : Fin 3, n l * (n k * B a l) =
        (∑ l : Fin 3, n l ^ 2) * B a k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hkl : n k * B a l = n l * B a k := sub_eq_zero.mp (hB a k l)
      rw [hkl]
      ring
    calc B a k = 1 * B a k := (one_mul _).symm
      _ = (∑ l : Fin 3, n l ^ 2) * B a k := by rw [hn]
      _ = ∑ l : Fin 3, n l * (n k * B a l) := hsum.symm
      _ = n k * (∑ l : Fin 3, n l * B a l) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
  unfold colorPoyntingNormalFlux
  refine Finset.sum_eq_zero fun a _ => ?_
  let β : ℝ := ∑ l : Fin 3, n l * B a l
  have hB0 : B a 0 = n 0 * β := hBrad a 0
  have hB1 : B a 1 = n 1 * β := hBrad a 1
  have hB2 : B a 2 = n 2 * β := hBrad a 2
  simp only [Fin.sum_univ_three, eps3Real, hB0, hB1, hB2]
  ring

def etaPrimeBranchPotential (fPi mEta : ℝ) (nf : ℕ) (eta θ : ℝ) (n : ℤ) : ℝ :=
  (fPi ^ 2 * mEta ^ 2) / (8 * (nf : ℝ)) * ((nf : ℝ) * eta + θ - 2 * Real.pi * (n : ℝ)) ^ 2

theorem etaPrimeBranchPotential_nonneg {fPi mEta : ℝ} {nf : ℕ} (hnf : 0 < nf)
    (eta θ : ℝ) (n : ℤ) :
    0 ≤ etaPrimeBranchPotential fPi mEta nf eta θ n := by
  unfold etaPrimeBranchPotential
  have hnfR : (0 : ℝ) < (nf : ℝ) := Nat.cast_pos.mpr hnf
  exact mul_nonneg
    (div_nonneg (mul_nonneg (sq_nonneg fPi) (sq_nonneg mEta)) (mul_nonneg (by norm_num) hnfR.le))
    (sq_nonneg _)

theorem etaPrimeBranchPotential_domainWall_shift (fPi mEta : ℝ) (nf : ℕ)
    (eta θ : ℝ) (n : ℤ) :
    etaPrimeBranchPotential fPi mEta nf (eta + 2 * Real.pi) θ (n + (nf : ℤ)) =
      etaPrimeBranchPotential fPi mEta nf eta θ n := by
  unfold etaPrimeBranchPotential
  congr 2
  push_cast
  ring

theorem etaPrime_counterterm_chernSimons_level {nf : ℕ} {etaIn etaSigma : ℝ}
    (hwall : etaSigma - etaIn = 2 * Real.pi) :
    ((etaSigma - etaIn) / (2 * Real.pi)) * (nf : ℝ) = (nf : ℝ) := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  rw [hwall, div_self hpi, one_mul]

end BagBoundaryAndWittenVenezianoBranches

section MonopoleCondensationAndOneFormAnomalyInflow

def monopoleCovariantPhase (nc : ℕ) (dφ Atilde : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  dφ i - (nc : ℝ) * Atilde i

theorem monopole_pureGauge_iff {nc : ℕ} (hnc : nc ≠ 0) (dφ Atilde : Fin 3 → ℝ) :
    (∀ i : Fin 3, monopoleCovariantPhase nc dφ Atilde i = 0) ↔
      ∀ i : Fin 3, Atilde i = dφ i / (nc : ℝ) := by
  have hncR : (nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc
  constructor
  · intro h i
    have hi : dφ i = (nc : ℝ) * Atilde i := sub_eq_zero.mp (h i)
    rw [hi, mul_div_cancel_left₀ _ hncR]
  · intro h i
    unfold monopoleCovariantPhase
    rw [h i, mul_div_cancel₀ _ hncR, sub_self]

def monopoleChargeShift (nc : ℤ) (m j : ℤ) : ℤ :=
  m + j * nc

theorem monopoleCharge_mod_nc_invariant (nc m j : ℤ) :
    monopoleChargeShift nc m j % nc = m % nc := by
  unfold monopoleChargeShift
  exact Int.add_mul_emod_self_right m j nc

abbrev ScalarForm1 := Fin 3 → ℂ
abbrev ScalarDeriv1 := Fin 3 → Fin 3 → ℂ
abbrev MatForm1 (nf : ℕ) := Fin 3 → Matrix (Fin nf) (Fin nf) ℂ
abbrev MatDeriv1 (nf : ℕ) := Fin 3 → Fin 3 → Matrix (Fin nf) (Fin nf) ℂ

def wedge1d1 (α : ScalarForm1) (dβ : ScalarDeriv1) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * α i * dβ j k

def totalDivWedge11 (lam ω : ScalarForm1) (dlam dω : ScalarDeriv1) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    eps3 i j k * (dlam i j * ω k + lam j * dω i k)

theorem totalDivWedge11_leibniz (lam ω : ScalarForm1) (dlam dω : ScalarDeriv1) :
    totalDivWedge11 lam ω dlam dω = wedge1d1 ω dlam - wedge1d1 lam dω := by
  unfold totalDivWedge11 wedge1d1
  simp only [Fin.sum_univ_three, eps3]
  ring

def csCubicTrace {nf : ℕ} (A : MatForm1 nf) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    eps3 i j k * (A i * A j * A k).trace

def csKineticTrace {nf : ℕ} (A : MatForm1 nf) (dA : MatDeriv1 nf) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    eps3 i j k * (A i * dA j k).trace

private theorem csCubic_scalar_cancel
    (c012 c120 c201 c021 c210 c102
     p01 p02 p12 t0 t1 t2 l0 l1 l2 tr1 : ℂ) :
    (c012 - l0 * p12 - l1 * p02 - l2 * p01 + l0 * l1 * t2 + l0 * l2 * t1 + l1 * l2 * t0 - l0 * l1 * l2 * tr1) +
      (-(c021 - l0 * p12 - l2 * p01 - l1 * p02 + l0 * l2 * t1 + l0 * l1 * t2 + l2 * l1 * t0 - l0 * l2 * l1 * tr1)) +
      (-(c102 - l1 * p02 - l0 * p12 - l2 * p01 + l1 * l0 * t2 + l1 * l2 * t0 + l0 * l2 * t1 - l1 * l0 * l2 * tr1) +
        (c120 - l1 * p02 - l2 * p01 - l0 * p12 + l1 * l2 * t0 + l1 * l0 * t2 + l2 * l0 * t1 - l1 * l2 * l0 * tr1)) +
      ((c201 - l2 * p01 - l0 * p12 - l1 * p02 + l2 * l0 * t1 + l2 * l1 * t0 + l0 * l1 * t2 - l2 * l0 * l1 * tr1) +
        (-(c210 - l2 * p01 - l1 * p02 - l0 * p12 + l2 * l1 * t0 + l2 * l0 * t1 + l1 * l0 * t2 - l2 * l1 * l0 * tr1))) =
    c012 + -c021 + (-c102 + c120) + (c201 + -c210) := by
  ring

private theorem trace_triple_shift {nf : ℕ}
    (X Y Z : Matrix (Fin nf) (Fin nf) ℂ) (x y z : ℂ) :
    ((X - x • (1 : Matrix (Fin nf) (Fin nf) ℂ)) *
        (Y - y • (1 : Matrix (Fin nf) (Fin nf) ℂ)) *
        (Z - z • (1 : Matrix (Fin nf) (Fin nf) ℂ))).trace =
      (X * Y * Z).trace - x * (Y * Z).trace - y * (X * Z).trace - z * (X * Y).trace +
        x * y * Z.trace + x * z * Y.trace + y * z * X.trace -
        x * y * z * (1 : Matrix (Fin nf) (Fin nf) ℂ).trace := by
  have h1 : x * (y * Z.trace) = y * (x * Z.trace) := by ring
  have h2 : x * (z * Y.trace) = z * (x * Y.trace) := by ring
  have h3 : y * (z * X.trace) = z * (y * X.trace) := by ring
  have h4 : x * (y * (z * (1 : Matrix (Fin nf) (Fin nf) ℂ).trace)) =
      z * (y * (x * (1 : Matrix (Fin nf) (Fin nf) ℂ).trace)) := by ring
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, mul_assoc, h1, h2, h3, h4]
  abel

theorem csCubicTrace_shift_scalar_invariant {nf : ℕ}
    (A : MatForm1 nf) (lam : ScalarForm1) :
    csCubicTrace (fun i => A i - lam i • (1 : Matrix (Fin nf) (Fin nf) ℂ)) =
      csCubicTrace A := by
  have htr01 : (A 1 * A 0).trace = (A 0 * A 1).trace := Matrix.trace_mul_comm _ _
  have htr02 : (A 2 * A 0).trace = (A 0 * A 2).trace := Matrix.trace_mul_comm _ _
  have htr12 : (A 2 * A 1).trace = (A 1 * A 2).trace := Matrix.trace_mul_comm _ _
  have h012 := trace_triple_shift (A 0) (A 1) (A 2) (lam 0) (lam 1) (lam 2)
  have h021 := trace_triple_shift (A 0) (A 2) (A 1) (lam 0) (lam 2) (lam 1)
  have h102 := trace_triple_shift (A 1) (A 0) (A 2) (lam 1) (lam 0) (lam 2)
  have h120 := trace_triple_shift (A 1) (A 2) (A 0) (lam 1) (lam 2) (lam 0)
  have h201 := trace_triple_shift (A 2) (A 0) (A 1) (lam 2) (lam 0) (lam 1)
  have h210 := trace_triple_shift (A 2) (A 1) (A 0) (lam 2) (lam 1) (lam 0)
  unfold csCubicTrace
  simp only [Fin.sum_univ_three, eps3, zero_mul, one_mul, neg_one_mul, zero_add, add_zero]
  rw [h012, h021, h102, h120, h201, h210, htr01, htr02, htr12]
  exact csCubic_scalar_cancel
    (A 0 * A 1 * A 2).trace (A 1 * A 2 * A 0).trace (A 2 * A 0 * A 1).trace
    (A 0 * A 2 * A 1).trace (A 2 * A 1 * A 0).trace (A 1 * A 0 * A 2).trace
    (A 0 * A 1).trace (A 0 * A 2).trace (A 1 * A 2).trace
    (A 0).trace (A 1).trace (A 2).trace
    (lam 0) (lam 1) (lam 2)
    (1 : Matrix (Fin nf) (Fin nf) ℂ).trace

def surfaceCSIntegrand {nf : ℕ} (nc : ℕ)
    (A : MatForm1 nf) (dA : MatDeriv1 nf)
    (dAbulk : ScalarDeriv1) : ℂ :=
  (nc : ℂ) * (csKineticTrace A dA - (2 * Complex.I / 3) * csCubicTrace A) +
    2 * wedge1d1 (fun i => (A i).trace) dAbulk

def bulkInflowIntegrand (nc nf : ℕ) (lam : ScalarForm1)
    (dlam dAbulk : ScalarDeriv1) : ℂ :=
  (nf : ℂ) * (2 * wedge1d1 lam dAbulk + (nc : ℂ) * wedge1d1 lam dlam)

theorem surfaceCS_oneForm_anomaly_cancellation {nf : ℕ} (nc : ℕ)
    (A : MatForm1 nf) (dA : MatDeriv1 nf)
    (lam : ScalarForm1) (dlam dAbulk : ScalarDeriv1) :
    let Ashifted : MatForm1 nf := fun i => A i - lam i • 1
    let dAshifted : MatDeriv1 nf := fun j k => dA j k - dlam j k • 1
    let dAbulkShifted : ScalarDeriv1 := fun j k => dAbulk j k + (nc : ℂ) * dlam j k
    surfaceCSIntegrand nc Ashifted dAshifted dAbulkShifted -
        surfaceCSIntegrand nc A dA dAbulk +
      bulkInflowIntegrand nc nf lam dlam dAbulk =
      (nc : ℂ) * totalDivWedge11 lam (fun i => (A i).trace)
        dlam (fun j k => (dA j k).trace) := by
  intro Ashifted dAshifted dAbulkShifted
  have hcubic : csCubicTrace Ashifted = csCubicTrace A :=
    csCubicTrace_shift_scalar_invariant A lam
  have htr1 : ((1 : Matrix (Fin nf) (Fin nf) ℂ)).trace = (nf : ℂ) := by
    simp [Matrix.trace_one, Fintype.card_fin]
  have hkin : csKineticTrace Ashifted dAshifted =
      csKineticTrace A dA -
        wedge1d1 (fun i => (A i).trace) dlam -
        wedge1d1 lam (fun j k => (dA j k).trace) +
        (nf : ℂ) * wedge1d1 lam dlam := by
    unfold csKineticTrace wedge1d1
    dsimp [Ashifted, dAshifted]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.trace_sub, Matrix.trace_smul,
      htr1, smul_eq_mul]
    simp only [Fin.sum_univ_three, eps3]
    ring
  have hbf : wedge1d1 (fun i => (Ashifted i).trace) dAbulkShifted =
      wedge1d1 (fun i => (A i).trace) dAbulk +
        (nc : ℂ) * wedge1d1 (fun i => (A i).trace) dlam -
        (nf : ℂ) * wedge1d1 lam dAbulk -
        (nc : ℂ) * (nf : ℂ) * wedge1d1 lam dlam := by
    unfold wedge1d1
    dsimp [Ashifted, dAbulkShifted]
    simp only [Matrix.trace_sub, Matrix.trace_smul, htr1, smul_eq_mul]
    simp only [Fin.sum_univ_three, eps3]
    ring
  unfold surfaceCSIntegrand bulkInflowIntegrand
  rw [hcubic, hkin, hbf, totalDivWedge11_leibniz]
  ring

end MonopoleCondensationAndOneFormAnomalyInflow

section FluxBlockingWittenEffectAndCheshireCatBaryon

theorem surface_gaussLaw_flux_blocking {nc nf : ℕ} (hnc : nc ≠ 0) (hnf : nf ≠ 0)
    {fluxA trFluxMatA : ℝ}
    (hgauss : trFluxMatA = -(((nf : ℝ) / (nc : ℝ)) * fluxA)) :
    trFluxMatA / (2 * Real.pi * (nf : ℝ)) =
      -(fluxA / (2 * Real.pi * (nc : ℝ))) := by
  have hncR : (nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc
  have hnfR : (nf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnf
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [hgauss]
  field_simp [hncR, hnfR, hpi]

def wittenInducedChargeRate (magneticFlux : ℝ) : ℝ :=
  magneticFlux / (8 * Real.pi ^ 2)

theorem witten_leakage_exact_cancellation {nc nf : ℕ} (hnc : nc ≠ 0) (hnf : nf ≠ 0)
    {fluxA trFluxMatA : ℝ}
    (hgauss : trFluxMatA = -(((nf : ℝ) / (nc : ℝ)) * fluxA)) :
    let BA := fluxA / (nc : ℝ)
    let BMatA := trFluxMatA / (nf : ℝ)
    wittenInducedChargeRate BA + wittenInducedChargeRate BMatA = 0 := by
  intro BA BMatA
  have hncR : (nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc
  have hnfR : (nf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnf
  have hB : BMatA = -BA := by
    dsimp [BMatA, BA]
    rw [hgauss]
    field_simp [hncR, hnfR]
  unfold wittenInducedChargeRate
  rw [hB]
  ring

def vectorMesonFlux (nc nf : ℕ) (int_dA : ℝ) : ℝ :=
  ((nf : ℝ) / (nc : ℝ)) * int_dA

def baryonNumberIn (nc nf : ℕ) (etaIn etaSigma int_dA : ℝ) : ℝ :=
  ((etaSigma - etaIn) / (2 * Real.pi)) * (vectorMesonFlux nc nf int_dA / (2 * Real.pi))

def baryonNumberOut (nc nf : ℕ) (etaSigma etaOut int_dA : ℝ) : ℝ :=
  ((etaOut - etaSigma) / (2 * Real.pi)) * (vectorMesonFlux nc nf int_dA / (2 * Real.pi))

theorem cheshireCat_baryonNumber_wall_independent (nc nf : ℕ)
    (etaIn etaSigma etaOut int_dA : ℝ) :
    baryonNumberIn nc nf etaIn etaSigma int_dA +
        baryonNumberOut nc nf etaSigma etaOut int_dA =
      ((etaOut - etaIn) / (2 * Real.pi)) *
        ((nf : ℝ) * (int_dA / (2 * Real.pi * (nc : ℝ)))) := by
  unfold baryonNumberIn baryonNumberOut vectorMesonFlux
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  by_cases hnc : (nc : ℝ) = 0
  · simp [hnc]
  · field_simp [hpi, hnc]
    ring

theorem oneFlavor_monopoleCondensate_unit_baryon {nc : ℕ} (hnc : nc ≠ 0)
    (etaSigma : ℝ) :
    let int_dA := 2 * Real.pi * (nc : ℝ)
    baryonNumberIn nc 1 0 etaSigma int_dA +
      baryonNumberOut nc 1 etaSigma (2 * Real.pi) int_dA = 1 := by
  intro int_dA
  rw [cheshireCat_baryonNumber_wall_independent]
  have hncR : (nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  dsimp [int_dA]
  field_simp [hpi, hncR]
  ring

theorem singleMonopole_fractional_baryon_charge {nc : ℕ} (hnc : nc ≠ 0)
    (etaSigma : ℝ) :
    let int_dA := 2 * Real.pi
    baryonNumberIn nc 1 0 etaSigma int_dA +
      baryonNumberOut nc 1 etaSigma (2 * Real.pi) int_dA = 1 / (nc : ℝ) := by
  intro int_dA
  rw [cheshireCat_baryonNumber_wall_independent]
  have hncR : (nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnc
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_pos.ne'
  dsimp [int_dA]
  field_simp [hpi, hncR]
  norm_num

def chernSimonsHiggsVortexSpin (nc : ℕ) (winding : ℤ) : ℝ :=
  ((nc : ℝ) / 2) * (winding : ℝ) ^ 2

theorem unitVortex_baryon_spin_nc_half (nc : ℕ) :
    chernSimonsHiggsVortexSpin nc 1 = (nc : ℝ) / 2 ∧
      chernSimonsHiggsVortexSpin 3 1 = 3 / 2 := by
  unfold chernSimonsHiggsVortexSpin
  norm_num

end FluxBlockingWittenEffectAndCheshireCatBaryon

end ConfinedMonopolesChiralBag
