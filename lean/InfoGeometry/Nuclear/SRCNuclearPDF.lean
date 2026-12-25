/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace SRCNuclearPDF

open MeasureTheory

/-!
# Short-Range Correlated (SRC) Nuclear Parton Distributions

Formalizes nuclear parton distribution functions with nucleon-nucleon short-range
correlations (SRCs), including parton flavor sum rules, microscopic and
phenomenological SRC mixtures, linear DGLAP evolution, `pn`-pair dominance,
gluon and EMC nuclear observables, DIS kinematic cuts, `nCTEQ` `A`-dependence,
and normalized Gaussian Fermi smearing.
-/

section PartonSumRules

abbrev PartonFlavor := Fin 7

def uFlavor : PartonFlavor := 0
def ubarFlavor : PartonFlavor := 1
def dFlavor : PartonFlavor := 2
def dbarFlavor : PartonFlavor := 3
def sFlavor : PartonFlavor := 4
def sbarFlavor : PartonFlavor := 5
def gFlavor : PartonFlavor := 6

def quarkChargeSq : PartonFlavor → ℝ
  | 0 => 4 / 9
  | 1 => 4 / 9
  | 2 => 1 / 9
  | 3 => 1 / 9
  | 4 => 1 / 9
  | 5 => 1 / 9
  | 6 => 0

def isospinFlavor : PartonFlavor → PartonFlavor
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | 4 => 4
  | 5 => 5
  | 6 => 6

@[simp]
theorem isospinFlavor_involutive (i : PartonFlavor) : isospinFlavor (isospinFlavor i) = i := by
  fin_cases i <;> rfl

theorem isospinFlavor_bijective : Function.Bijective isospinFlavor :=
  Function.Involutive.bijective isospinFlavor_involutive

def isospinSwap (f : PartonFlavor → ℝ → ℝ) : PartonFlavor → ℝ → ℝ :=
  fun i x => f (isospinFlavor i) x

theorem isospinSwap_involutive (f : PartonFlavor → ℝ → ℝ) :
    isospinSwap (isospinSwap f) = f := by
  ext i x
  simp [isospinSwap]

structure IntegrablePDF (f : PartonFlavor → ℝ → ℝ) : Prop where
  int_f : ∀ i : PartonFlavor, IntervalIntegrable (f i) volume 0 1
  int_xf : ∀ i : PartonFlavor, IntervalIntegrable (fun x => x * f i x) volume 0 1

theorem integrablePDF_isospinSwap {f : PartonFlavor → ℝ → ℝ} (hf : IntegrablePDF f) :
    IntegrablePDF (isospinSwap f) :=
  ⟨fun i => hf.int_f (isospinFlavor i), fun i => hf.int_xf (isospinFlavor i)⟩

theorem integrablePDF_add {f g : PartonFlavor → ℝ → ℝ}
    (hf : IntegrablePDF f) (hg : IntegrablePDF g) :
    IntegrablePDF (fun i x => f i x + g i x) := by
  refine ⟨fun i => (hf.int_f i).add (hg.int_f i), fun i => ?_⟩
  have h : (fun x => x * (f i x + g i x)) = fun x => x * f i x + x * g i x := by
    funext x; ring
  rw [h]
  exact (hf.int_xf i).add (hg.int_xf i)

theorem integrablePDF_smul (c : ℝ) {f : PartonFlavor → ℝ → ℝ} (hf : IntegrablePDF f) :
    IntegrablePDF (fun i x => c * f i x) := by
  refine ⟨fun i => (hf.int_f i).const_mul c, fun i => ?_⟩
  have h : (fun x => x * (c * f i x)) = fun x => c * (x * f i x) := by
    funext x; ring
  rw [h]
  exact (hf.int_xf i).const_mul c

theorem zeroIntegrablePDF : IntegrablePDF (fun _ _ => 0) :=
  { int_f := fun _ => intervalIntegrable_const
    int_xf := fun _ => by
      have h : (fun x : ℝ => x * (0 : ℝ)) = fun _ => 0 := by funext x; ring
      rw [h]
      exact intervalIntegrable_const }

def NumberSumRulesProton (f : PartonFlavor → ℝ → ℝ) : Prop :=
  (∫ x in (0 : ℝ)..1, f uFlavor x - f ubarFlavor x) = 2 ∧
    (∫ x in (0 : ℝ)..1, f dFlavor x - f dbarFlavor x) = 1

def NumberSumRulesNeutron (f : PartonFlavor → ℝ → ℝ) : Prop :=
  (∫ x in (0 : ℝ)..1, f uFlavor x - f ubarFlavor x) = 1 ∧
    (∫ x in (0 : ℝ)..1, f dFlavor x - f dbarFlavor x) = 2

def MomentumSumRule (f : PartonFlavor → ℝ → ℝ) : Prop :=
  (∑ i : PartonFlavor, ∫ x in (0 : ℝ)..1, x * f i x) = 1

theorem isospin_neutron_numberSumRules {f : PartonFlavor → ℝ → ℝ}
    (hp : NumberSumRulesProton f) : NumberSumRulesNeutron (isospinSwap f) := by
  refine ⟨?_, ?_⟩
  · simpa [isospinSwap, uFlavor, ubarFlavor, dFlavor, dbarFlavor, isospinFlavor] using hp.2
  · simpa [isospinSwap, uFlavor, ubarFlavor, dFlavor, dbarFlavor, isospinFlavor] using hp.1

theorem isospin_momentumSumRule {f : PartonFlavor → ℝ → ℝ} (hm : MomentumSumRule f) :
    MomentumSumRule (isospinSwap f) := by
  unfold MomentumSumRule at hm ⊢
  simp only [isospinSwap]
  rw [Fintype.sum_equiv (Equiv.ofBijective isospinFlavor isospinFlavor_bijective)
    (fun i => ∫ x in (0 : ℝ)..1, x * f (isospinFlavor i) x)
    (fun j => ∫ x in (0 : ℝ)..1, x * f j x)
    (fun _ => rfl)]
  exact hm

end PartonSumRules

section SRCNuclearParametrization

def mellinConv (P f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in x..1, (P (x / z) * f z) / z

theorem mellinConv_add_right {P f₁ f₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : IntervalIntegrable (fun z => (P (x / z) * f₁ z) / z) volume x 1)
    (h₂ : IntervalIntegrable (fun z => (P (x / z) * f₂ z) / z) volume x 1) :
    mellinConv P (fun z => f₁ z + f₂ z) x = mellinConv P f₁ x + mellinConv P f₂ x := by
  have hfun : (fun z => (P (x / z) * (f₁ z + f₂ z)) / z) =
      fun z => (P (x / z) * f₁ z) / z + (P (x / z) * f₂ z) / z := by
    funext z; ring
  unfold mellinConv
  rw [hfun, intervalIntegral.integral_add h₁ h₂]

theorem mellinConv_smul_right (c : ℝ) {P f : ℝ → ℝ} {x : ℝ} :
    mellinConv P (fun z => c * f z) x = c * mellinConv P f x := by
  have hfun : (fun z => (P (x / z) * (c * f z)) / z) =
      fun z => c * ((P (x / z) * f z) / z) := by
    funext z; ring
  unfold mellinConv
  rw [hfun, intervalIntegral.integral_const_mul]

def microscopicSRCNuclearPDF (Z N A Cpp Cpn Cnn : ℝ)
    (fp fn : PartonFlavor → ℝ → ℝ) (fpp fpnP fnn fpnN : ℝ → ℝ) : PartonFlavor → ℝ → ℝ :=
  fun i x =>
    (Z / A) * ((1 - (Cpp + Cpn)) * fp i x +
        Cpp * mellinConv fpp (fp i) x + Cpn * mellinConv fpnP (fp i) x) +
      (N / A) * ((1 - (Cnn + Cpn)) * fn i x +
        Cnn * mellinConv fnn (fn i) x + Cpn * mellinConv fpnN (fn i) x)

def boundNucleonPDF (C : ℝ) (f fSRC : PartonFlavor → ℝ → ℝ) : PartonFlavor → ℝ → ℝ :=
  fun i x => (1 - C) * f i x + C * fSRC i x

def phenomenologicalSRCNuclearPDF (Z N A Cp Cn : ℝ)
    (fp fpSRC fn fnSRC : PartonFlavor → ℝ → ℝ) : PartonFlavor → ℝ → ℝ :=
  fun i x =>
    (Z / A) * boundNucleonPDF Cp fp fpSRC i x +
      (N / A) * boundNucleonPDF Cn fn fnSRC i x

theorem microscopic_reduces_to_phenomenological (Z N A Cpp Cpn Cnn : ℝ)
    (fp fn : PartonFlavor → ℝ → ℝ) (fpp fpnP fnn fpnN : ℝ → ℝ)
    (Cp Cn : ℝ) (hCp : Cp = Cpp + Cpn) (hCn : Cn = Cnn + Cpn)
    (fpSRC fnSRC : PartonFlavor → ℝ → ℝ)
    (hfp : ∀ i x, Cp * fpSRC i x = Cpp * mellinConv fpp (fp i) x + Cpn * mellinConv fpnP (fp i) x)
    (hfn : ∀ i x, Cn * fnSRC i x = Cnn * mellinConv fnn (fn i) x + Cpn * mellinConv fpnN (fn i) x) :
    microscopicSRCNuclearPDF Z N A Cpp Cpn Cnn fp fn fpp fpnP fnn fpnN =
      phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC := by
  ext i x
  dsimp only [microscopicSRCNuclearPDF, phenomenologicalSRCNuclearPDF, boundNucleonPDF]
  rw [← hCp, ← hCn, hfp i x, hfn i x]
  ring

theorem boundNucleon_momentumSumRule (C : ℝ) {f fSRC : PartonFlavor → ℝ → ℝ}
    (hf_int : IntegrablePDF f) (hSRC_int : IntegrablePDF fSRC)
    (hf : MomentumSumRule f) (hSRC : MomentumSumRule fSRC) :
    MomentumSumRule (boundNucleonPDF C f fSRC) := by
  unfold MomentumSumRule boundNucleonPDF at *
  have hterm : ∀ i : PartonFlavor,
      (∫ x in (0 : ℝ)..1, x * ((1 - C) * f i x + C * fSRC i x)) =
        (1 - C) * (∫ x in (0 : ℝ)..1, x * f i x) +
          C * (∫ x in (0 : ℝ)..1, x * fSRC i x) := by
    intro i
    have hfun : (fun x => x * ((1 - C) * f i x + C * fSRC i x)) =
        fun x => (1 - C) * (x * f i x) + C * (x * fSRC i x) := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_add ((hf_int.int_xf i).const_mul (1 - C))
      ((hSRC_int.int_xf i).const_mul C), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hf, hSRC]
  ring

theorem boundNucleon_protonNumberSumRules (C : ℝ) {fp fpSRC : PartonFlavor → ℝ → ℝ}
    (hfp_int : IntegrablePDF fp) (hSRC_int : IntegrablePDF fpSRC)
    (hfp : NumberSumRulesProton fp) (hSRC : NumberSumRulesProton fpSRC) :
    NumberSumRulesProton (boundNucleonPDF C fp fpSRC) := by
  refine ⟨?_, ?_⟩
  · have hfun : (fun x => boundNucleonPDF C fp fpSRC uFlavor x -
          boundNucleonPDF C fp fpSRC ubarFlavor x) =
        fun x => (1 - C) * (fp uFlavor x - fp ubarFlavor x) +
          C * (fpSRC uFlavor x - fpSRC ubarFlavor x) := by
      funext x; dsimp [boundNucleonPDF]; ring
    rw [hfun, intervalIntegral.integral_add
        (((hfp_int.int_f uFlavor).sub (hfp_int.int_f ubarFlavor)).const_mul (1 - C))
        (((hSRC_int.int_f uFlavor).sub (hSRC_int.int_f ubarFlavor)).const_mul C),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hfp.1, hSRC.1]
    ring
  · have hfun : (fun x => boundNucleonPDF C fp fpSRC dFlavor x -
          boundNucleonPDF C fp fpSRC dbarFlavor x) =
        fun x => (1 - C) * (fp dFlavor x - fp dbarFlavor x) +
          C * (fpSRC dFlavor x - fpSRC dbarFlavor x) := by
      funext x; dsimp [boundNucleonPDF]; ring
    rw [hfun, intervalIntegral.integral_add
        (((hfp_int.int_f dFlavor).sub (hfp_int.int_f dbarFlavor)).const_mul (1 - C))
        (((hSRC_int.int_f dFlavor).sub (hSRC_int.int_f dbarFlavor)).const_mul C),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hfp.2, hSRC.2]
    ring

theorem nuclear_momentumSumRule {Z N A Cp Cn : ℝ} (hA : A ≠ 0) (hZNA : Z + N = A)
    {fp fpSRC fn fnSRC : PartonFlavor → ℝ → ℝ}
    (hfp_int : IntegrablePDF fp) (hpSRC_int : IntegrablePDF fpSRC)
    (hfn_int : IntegrablePDF fn) (hnSRC_int : IntegrablePDF fnSRC)
    (hfp_m : MomentumSumRule fp) (hpSRC_m : MomentumSumRule fpSRC)
    (hfn_m : MomentumSumRule fn) (hnSRC_m : MomentumSumRule fnSRC) :
    MomentumSumRule (phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC) := by
  let bp := boundNucleonPDF Cp fp fpSRC
  let bn := boundNucleonPDF Cn fn fnSRC
  have hbp_int : IntegrablePDF bp :=
    integrablePDF_add (integrablePDF_smul (1 - Cp) hfp_int) (integrablePDF_smul Cp hpSRC_int)
  have hbn_int : IntegrablePDF bn :=
    integrablePDF_add (integrablePDF_smul (1 - Cn) hfn_int) (integrablePDF_smul Cn hnSRC_int)
  have hbp_m : MomentumSumRule bp :=
    boundNucleon_momentumSumRule Cp hfp_int hpSRC_int hfp_m hpSRC_m
  have hbn_m : MomentumSumRule bn :=
    boundNucleon_momentumSumRule Cn hfn_int hnSRC_int hfn_m hnSRC_m
  unfold MomentumSumRule phenomenologicalSRCNuclearPDF
  have hterm : ∀ i : PartonFlavor,
      (∫ x in (0 : ℝ)..1, x * ((Z / A) * bp i x + (N / A) * bn i x)) =
        (Z / A) * (∫ x in (0 : ℝ)..1, x * bp i x) +
          (N / A) * (∫ x in (0 : ℝ)..1, x * bn i x) := by
    intro i
    have hfun : (fun x => x * ((Z / A) * bp i x + (N / A) * bn i x)) =
        fun x => (Z / A) * (x * bp i x) + (N / A) * (x * bn i x) := by
      funext x; ring
    rw [hfun, intervalIntegral.integral_add ((hbp_int.int_xf i).const_mul (Z / A))
        ((hbn_int.int_xf i).const_mul (N / A)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hbp_m, hbn_m, mul_one, mul_one]
  rw [← add_div, hZNA, div_self hA]

theorem nuclear_uValenceSumRule {Z N A Cp Cn : ℝ} (hZNA : Z + N = A)
    {fp fpSRC : PartonFlavor → ℝ → ℝ}
    (hfp_int : IntegrablePDF fp) (hpSRC_int : IntegrablePDF fpSRC)
    (hfp_num : NumberSumRulesProton fp) (hpSRC_num : NumberSumRulesProton fpSRC) :
    let fn := isospinSwap fp
    let fnSRC := isospinSwap fpSRC
    (∫ x in (0 : ℝ)..1,
      phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC uFlavor x -
        phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC ubarFlavor x) =
      (A + Z) / A := by
  intro fn fnSRC
  let bp := boundNucleonPDF Cp fp fpSRC
  let bn := boundNucleonPDF Cn fn fnSRC
  have hbp_int : IntegrablePDF bp :=
    integrablePDF_add (integrablePDF_smul (1 - Cp) hfp_int) (integrablePDF_smul Cp hpSRC_int)
  have hfn_int : IntegrablePDF fn := integrablePDF_isospinSwap hfp_int
  have hnSRC_int : IntegrablePDF fnSRC := integrablePDF_isospinSwap hpSRC_int
  have hbn_int : IntegrablePDF bn :=
    integrablePDF_add (integrablePDF_smul (1 - Cn) hfn_int) (integrablePDF_smul Cn hnSRC_int)
  have hbp_num := boundNucleon_protonNumberSumRules Cp hfp_int hpSRC_int hfp_num hpSRC_num
  have hbn_num : NumberSumRulesNeutron bn := by
    have hbn_eq : bn = isospinSwap (boundNucleonPDF Cn fp fpSRC) := by
      ext i x; simp [bn, fn, fnSRC, boundNucleonPDF, isospinSwap]
    rw [hbn_eq]
    exact isospin_neutron_numberSumRules
      (boundNucleon_protonNumberSumRules Cn hfp_int hpSRC_int hfp_num hpSRC_num)
  have hfun : (fun x =>
        phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC uFlavor x -
          phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC ubarFlavor x) =
      fun x => (Z / A) * (bp uFlavor x - bp ubarFlavor x) +
        (N / A) * (bn uFlavor x - bn ubarFlavor x) := by
    funext x; dsimp [phenomenologicalSRCNuclearPDF, bp, bn]; ring
  rw [hfun, intervalIntegral.integral_add
      (((hbp_int.int_f uFlavor).sub (hbp_int.int_f ubarFlavor)).const_mul (Z / A))
      (((hbn_int.int_f uFlavor).sub (hbn_int.int_f ubarFlavor)).const_mul (N / A)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hbp_num.1, hbn_num.1]
  calc (Z / A) * 2 + (N / A) * 1 = (Z + N + Z) / A := by ring
    _ = (A + Z) / A := by rw [hZNA]

theorem nuclear_dValenceSumRule {Z N A Cp Cn : ℝ} (hZNA : Z + N = A)
    {fp fpSRC : PartonFlavor → ℝ → ℝ}
    (hfp_int : IntegrablePDF fp) (hpSRC_int : IntegrablePDF fpSRC)
    (hfp_num : NumberSumRulesProton fp) (hpSRC_num : NumberSumRulesProton fpSRC) :
    let fn := isospinSwap fp
    let fnSRC := isospinSwap fpSRC
    (∫ x in (0 : ℝ)..1,
      phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC dFlavor x -
        phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC dbarFlavor x) =
      (A + N) / A := by
  intro fn fnSRC
  let bp := boundNucleonPDF Cp fp fpSRC
  let bn := boundNucleonPDF Cn fn fnSRC
  have hbp_int : IntegrablePDF bp :=
    integrablePDF_add (integrablePDF_smul (1 - Cp) hfp_int) (integrablePDF_smul Cp hpSRC_int)
  have hfn_int : IntegrablePDF fn := integrablePDF_isospinSwap hfp_int
  have hnSRC_int : IntegrablePDF fnSRC := integrablePDF_isospinSwap hpSRC_int
  have hbn_int : IntegrablePDF bn :=
    integrablePDF_add (integrablePDF_smul (1 - Cn) hfn_int) (integrablePDF_smul Cn hnSRC_int)
  have hbp_num := boundNucleon_protonNumberSumRules Cp hfp_int hpSRC_int hfp_num hpSRC_num
  have hbn_num : NumberSumRulesNeutron bn := by
    have hbn_eq : bn = isospinSwap (boundNucleonPDF Cn fp fpSRC) := by
      ext i x; simp [bn, fn, fnSRC, boundNucleonPDF, isospinSwap]
    rw [hbn_eq]
    exact isospin_neutron_numberSumRules
      (boundNucleon_protonNumberSumRules Cn hfp_int hpSRC_int hfp_num hpSRC_num)
  have hfun : (fun x =>
        phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC dFlavor x -
          phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC dbarFlavor x) =
      fun x => (Z / A) * (bp dFlavor x - bp dbarFlavor x) +
        (N / A) * (bn dFlavor x - bn dbarFlavor x) := by
    funext x; dsimp [phenomenologicalSRCNuclearPDF, bp, bn]; ring
  rw [hfun, intervalIntegral.integral_add
      (((hbp_int.int_f dFlavor).sub (hbp_int.int_f dbarFlavor)).const_mul (Z / A))
      (((hbn_int.int_f dFlavor).sub (hbn_int.int_f dbarFlavor)).const_mul (N / A)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hbp_num.2, hbn_num.2]
  calc (Z / A) * 1 + (N / A) * 2 = (Z + N + N) / A := by ring
    _ = (A + N) / A := by rw [hZNA]

theorem nuclear_totalValenceSumRule {Z N A Cp Cn : ℝ} (hA : A ≠ 0) (hZNA : Z + N = A)
    {fp fpSRC : PartonFlavor → ℝ → ℝ}
    (hfp_int : IntegrablePDF fp) (hpSRC_int : IntegrablePDF fpSRC)
    (hfp_num : NumberSumRulesProton fp) (hpSRC_num : NumberSumRulesProton fpSRC) :
    let fn := isospinSwap fp
    let fnSRC := isospinSwap fpSRC
    let fA := phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC
    (∫ x in (0 : ℝ)..1,
      (fA uFlavor x - fA ubarFlavor x) + (fA dFlavor x - fA dbarFlavor x)) = 3 := by
  intro fn fnSRC fA
  have hfn_int : IntegrablePDF fn := integrablePDF_isospinSwap hfp_int
  have hnSRC_int : IntegrablePDF fnSRC := integrablePDF_isospinSwap hpSRC_int
  have hfA_int : IntegrablePDF fA := by
    refine integrablePDF_add (integrablePDF_smul (Z / A) (integrablePDF_add
      (integrablePDF_smul (1 - Cp) hfp_int) (integrablePDF_smul Cp hpSRC_int)))
      (integrablePDF_smul (N / A) (integrablePDF_add
      (integrablePDF_smul (1 - Cn) hfn_int) (integrablePDF_smul Cn hnSRC_int)))
  rw [intervalIntegral.integral_add
      ((hfA_int.int_f uFlavor).sub (hfA_int.int_f ubarFlavor))
      ((hfA_int.int_f dFlavor).sub (hfA_int.int_f dbarFlavor)),
    nuclear_uValenceSumRule hZNA hfp_int hpSRC_int hfp_num hpSRC_num,
    nuclear_dValenceSumRule hZNA hfp_int hpSRC_int hfp_num hpSRC_num,
    ← add_div]
  calc (A + Z + (A + N)) / A = (2 * A + (Z + N)) / A := by ring
    _ = (3 * A) / A := by rw [hZNA]; ring
    _ = 3 := mul_div_cancel_right₀ 3 hA

end SRCNuclearParametrization

section DGLAPEvolution

def SatisfiesDGLAP (αs : ℝ → ℝ) (P : PartonFlavor → PartonFlavor → ℝ → ℝ)
    (f : PartonFlavor → ℝ → ℝ → ℝ) (x μ2 : ℝ) : Prop :=
  (∀ i j : PartonFlavor, IntervalIntegrable (fun z => (P i j (x / z) * f j z μ2) / z) volume x 1) ∧
    ∀ i : PartonFlavor, ∃ d : ℝ,
      HasDerivAt (fun s => f i x s) d μ2 ∧
        μ2 * d = ∑ j : PartonFlavor,
          (αs μ2 / (2 * Real.pi)) * mellinConv (P i j) (fun z => f j z μ2) x

theorem nuclearPDF_satisfiesDGLAP (Z N A Cp Cn : ℝ)
    (αs : ℝ → ℝ) (P : PartonFlavor → PartonFlavor → ℝ → ℝ)
    (fp fpSRC fn fnSRC : PartonFlavor → ℝ → ℝ → ℝ) (x μ2 : ℝ)
    (hfp : SatisfiesDGLAP αs P fp x μ2)
    (hpSRC : SatisfiesDGLAP αs P fpSRC x μ2)
    (hfn : SatisfiesDGLAP αs P fn x μ2)
    (hnSRC : SatisfiesDGLAP αs P fnSRC x μ2) :
    SatisfiesDGLAP αs P
      (fun i y s => phenomenologicalSRCNuclearPDF Z N A Cp Cn
        (fun a b => fp a b s) (fun a b => fpSRC a b s)
        (fun a b => fn a b s) (fun a b => fnSRC a b s) i y) x μ2 := by
  let fA : PartonFlavor → ℝ → ℝ → ℝ := fun i y s =>
    phenomenologicalSRCNuclearPDF Z N A Cp Cn
      (fun a b => fp a b s) (fun a b => fpSRC a b s)
      (fun a b => fn a b s) (fun a b => fnSRC a b s) i y
  have hint : ∀ i j : PartonFlavor,
      IntervalIntegrable (fun z => (P i j (x / z) * fA j z μ2) / z) volume x 1 := by
    intro i j
    have hfun : (fun z => (P i j (x / z) * fA j z μ2) / z) =
        fun z => ((Z / A) * (1 - Cp)) * ((P i j (x / z) * fp j z μ2) / z) +
          ((Z / A) * Cp) * ((P i j (x / z) * fpSRC j z μ2) / z) +
          (((N / A) * (1 - Cn)) * ((P i j (x / z) * fn j z μ2) / z) +
          ((N / A) * Cn) * ((P i j (x / z) * fnSRC j z μ2) / z)) := by
      funext z
      dsimp [fA, phenomenologicalSRCNuclearPDF, boundNucleonPDF]
      ring
    rw [hfun]
    exact (((hfp.1 i j).const_mul _).add ((hpSRC.1 i j).const_mul _)).add
      (((hfn.1 i j).const_mul _).add ((hnSRC.1 i j).const_mul _))
  refine ⟨hint, fun i => ?_⟩
  obtain ⟨dp, hdp_deriv, hdp_eq⟩ := hfp.2 i
  obtain ⟨dpS, hdpS_deriv, hdpS_eq⟩ := hpSRC.2 i
  obtain ⟨dn, hdn_deriv, hdn_eq⟩ := hfn.2 i
  obtain ⟨dnS, hdnS_deriv, hdnS_eq⟩ := hnSRC.2 i
  refine ⟨(Z / A) * ((1 - Cp) * dp + Cp * dpS) + (N / A) * ((1 - Cn) * dn + Cn * dnS), ?_, ?_⟩
  · have hfn_s : (fun s => fA i x s) =
        fun s => (Z / A) * ((1 - Cp) * fp i x s + Cp * fpSRC i x s) +
          (N / A) * ((1 - Cn) * fn i x s + Cn * fnSRC i x s) := by
      funext s; rfl
    rw [hfn_s]
    exact (((hdp_deriv.const_mul (1 - Cp)).add (hdpS_deriv.const_mul Cp)).const_mul (Z / A)).add
      (((hdn_deriv.const_mul (1 - Cn)).add (hdnS_deriv.const_mul Cn)).const_mul (N / A))
  · have hmell : ∀ j : PartonFlavor,
        mellinConv (P i j) (fun z => fA j z μ2) x =
          (Z / A) * ((1 - Cp) * mellinConv (P i j) (fun z => fp j z μ2) x +
            Cp * mellinConv (P i j) (fun z => fpSRC j z μ2) x) +
          (N / A) * ((1 - Cn) * mellinConv (P i j) (fun z => fn j z μ2) x +
            Cn * mellinConv (P i j) (fun z => fnSRC j z μ2) x) := by
      intro j
      have h1 : (fun z => fA j z μ2) =
          fun z => ((1 - Cp) * fp j z μ2 + Cp * fpSRC j z μ2) * (Z / A) +
            ((1 - Cn) * fn j z μ2 + Cn * fnSRC j z μ2) * (N / A) := by
        funext z
        dsimp [fA, phenomenologicalSRCNuclearPDF, boundNucleonPDF]
        ring
      have hfun_p : IntervalIntegrable
          (fun z => (P i j (x / z) * (((1 - Cp) * fp j z μ2 + Cp * fpSRC j z μ2) * (Z / A))) / z)
          volume x 1 := by
        have h : (fun z =>
            (P i j (x / z) * (((1 - Cp) * fp j z μ2 + Cp * fpSRC j z μ2) * (Z / A))) / z) =
            fun z => ((Z / A) * (1 - Cp)) * ((P i j (x / z) * fp j z μ2) / z) +
              ((Z / A) * Cp) * ((P i j (x / z) * fpSRC j z μ2) / z) := by
          funext z; ring
        rw [h]
        exact ((hfp.1 i j).const_mul _).add ((hpSRC.1 i j).const_mul _)
      have hfun_n : IntervalIntegrable
          (fun z => (P i j (x / z) * (((1 - Cn) * fn j z μ2 + Cn * fnSRC j z μ2) * (N / A))) / z)
          volume x 1 := by
        have h : (fun z =>
            (P i j (x / z) * (((1 - Cn) * fn j z μ2 + Cn * fnSRC j z μ2) * (N / A))) / z) =
            fun z => ((N / A) * (1 - Cn)) * ((P i j (x / z) * fn j z μ2) / z) +
              ((N / A) * Cn) * ((P i j (x / z) * fnSRC j z μ2) / z) := by
          funext z; ring
        rw [h]
        exact ((hfn.1 i j).const_mul _).add ((hnSRC.1 i j).const_mul _)
      rw [h1, mellinConv_add_right hfun_p hfun_n]
      have h2 : (fun z => ((1 - Cp) * fp j z μ2 + Cp * fpSRC j z μ2) * (Z / A)) =
          fun z => (Z / A) * ((1 - Cp) * fp j z μ2 + Cp * fpSRC j z μ2) := by
        funext z; ring
      have h3 : (fun z => ((1 - Cn) * fn j z μ2 + Cn * fnSRC j z μ2) * (N / A)) =
          fun z => (N / A) * ((1 - Cn) * fn j z μ2 + Cn * fnSRC j z μ2) := by
        funext z; ring
      have hsmul_int : ∀ (c : ℝ) (g : ℝ → ℝ),
          IntervalIntegrable (fun z => (P i j (x / z) * g z) / z) volume x 1 →
          IntervalIntegrable (fun z => (P i j (x / z) * (c * g z)) / z) volume x 1 := by
        intro c g hg
        have h : (fun z => (P i j (x / z) * (c * g z)) / z) =
            fun z => c * ((P i j (x / z) * g z) / z) := by funext z; ring
        rw [h]
        exact hg.const_mul c
      rw [h2, h3, mellinConv_smul_right (Z / A), mellinConv_smul_right (N / A),
        mellinConv_add_right (hsmul_int (1 - Cp) _ (hfp.1 i j)) (hsmul_int Cp _ (hpSRC.1 i j)),
        mellinConv_add_right (hsmul_int (1 - Cn) _ (hfn.1 i j)) (hsmul_int Cn _ (hnSRC.1 i j)),
        mellinConv_smul_right (1 - Cp), mellinConv_smul_right Cp,
        mellinConv_smul_right (1 - Cn), mellinConv_smul_right Cn]
    have hsum_eq :
        (∑ j : PartonFlavor, (αs μ2 / (2 * Real.pi)) *
          mellinConv (P i j) (fun z => phenomenologicalSRCNuclearPDF Z N A Cp Cn
            (fun a b => fp a b μ2) (fun a b => fpSRC a b μ2)
            (fun a b => fn a b μ2) (fun a b => fnSRC a b μ2) j z) x) =
          (Z / A) * ((1 - Cp) *
            ∑ j, (αs μ2 / (2 * Real.pi)) * mellinConv (P i j) (fun z => fp j z μ2) x +
            Cp * ∑ j, (αs μ2 / (2 * Real.pi)) * mellinConv (P i j) (fun z => fpSRC j z μ2) x) +
          (N / A) * ((1 - Cn) *
            ∑ j, (αs μ2 / (2 * Real.pi)) * mellinConv (P i j) (fun z => fn j z μ2) x +
            Cn * ∑ j, (αs μ2 / (2 * Real.pi)) * mellinConv (P i j) (fun z => fnSRC j z μ2) x) := by
      have hcongr :
          (∑ j : PartonFlavor, (αs μ2 / (2 * Real.pi)) *
            mellinConv (P i j) (fun z => phenomenologicalSRCNuclearPDF Z N A Cp Cn
              (fun a b => fp a b μ2) (fun a b => fpSRC a b μ2)
              (fun a b => fn a b μ2) (fun a b => fnSRC a b μ2) j z) x) =
            ∑ j : PartonFlavor,
              (αs μ2 / (2 * Real.pi)) * mellinConv (P i j) (fun z => fA j z μ2) x := rfl
      rw [hcongr]
      simp_rw [hmell, mul_add, Finset.sum_add_distrib]
      have hfactor : ∀ (c : ℝ) (g : PartonFlavor → ℝ),
          (∑ j : PartonFlavor, (αs μ2 / (2 * Real.pi)) * (c * g j)) =
            c * ∑ j : PartonFlavor, (αs μ2 / (2 * Real.pi)) * g j := fun c g => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hfactor]
    rw [hsum_eq, ← hdp_eq, ← hdpS_eq, ← hdn_eq, ← hdnS_eq]
    ring

end DGLAPEvolution

section PNDominanceAndIsospinBridge

structure SRCPairCounts where
  Z : ℝ
  N : ℝ
  Npp : ℝ
  Nnn : ℝ
  Npn : ℝ
  hZ : 0 < Z
  hN : 0 < N

def deuteronPairCounts : SRCPairCounts where
  Z := 1
  N := 1
  Npp := 0
  Nnn := 0
  Npn := 1
  hZ := one_pos
  hN := one_pos

def SRCPairCounts.Cp (P : SRCPairCounts) : ℝ :=
  (2 * P.Npp + P.Npn) / P.Z

def SRCPairCounts.Cn (P : SRCPairCounts) : ℝ :=
  (2 * P.Nnn + P.Npn) / P.N

theorem equal_paired_nucleons_iff {Z N Cp Cn : ℝ} (hN : N ≠ 0) :
    Z * Cp = N * Cn ↔ Cn = (Z / N) * Cp := by
  constructor
  · intro h
    calc Cn = (N * Cn) / N := (mul_div_cancel_left₀ Cn hN).symm
      _ = (Z * Cp) / N := by rw [← h]
      _ = (Z / N) * Cp := by ring
  · intro h
    rw [h]
    field_simp [hN]

theorem pn_dominance_yields_ratio (P : SRCPairCounts) (hpp : P.Npp = 0) (hnn : P.Nnn = 0) :
    P.Z * P.Cp = P.Npn ∧ P.N * P.Cn = P.Npn ∧ P.Cn = (P.Z / P.N) * P.Cp := by
  have h1 : P.Z * P.Cp = P.Npn := by
    unfold SRCPairCounts.Cp
    rw [hpp, mul_zero, zero_add, mul_div_cancel₀ _ P.hZ.ne']
  have h2 : P.N * P.Cn = P.Npn := by
    unfold SRCPairCounts.Cn
    rw [hnn, mul_zero, zero_add, mul_div_cancel₀ _ P.hN.ne']
  have h3 : P.Cn = (P.Z / P.N) * P.Cp :=
    (equal_paired_nucleons_iff P.hN.ne').mp (h1.trans h2.symm)
  exact ⟨h1, h2, h3⟩

theorem src_unpaired_isospin_excess (P : SRCPairCounts) (hpp : P.Npp = 0) (hnn : P.Nnn = 0) :
    P.N * (1 - P.Cn) - P.Z * (1 - P.Cp) = P.N - P.Z := by
  have h := pn_dominance_yields_ratio P hpp hnn
  linarith

theorem pnSRC_nuclearPDF_expansion {Z N A Cp Cn : ℝ} (hN : N ≠ 0) (hpn : Cn = (Z / N) * Cp)
    (fp fpSRC fn fnSRC : PartonFlavor → ℝ → ℝ) (i : PartonFlavor) (x : ℝ) :
    phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC i x =
      ((Z / A) * fp i x + (N / A) * fn i x) +
        (Z / A) * Cp * ((fpSRC i x - fp i x) + (fnSRC i x - fn i x)) := by
  unfold phenomenologicalSRCNuclearPDF boundNucleonPDF
  rw [hpn]
  field_simp [hN]
  ring

end PNDominanceAndIsospinBridge

section GluonAndEMCObservables

def gluonMomentumFraction (f : PartonFlavor → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * f gFlavor x

def partonMomentumFraction (f : PartonFlavor → ℝ → ℝ) (i : PartonFlavor) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * f i x

theorem nuclear_gluonMomentumFraction_eq {Z N A Cp Cn : ℝ} (hN : N ≠ 0)
    (hpn : Cn = (Z / N) * Cp)
    {fp fpSRC fn fnSRC : PartonFlavor → ℝ → ℝ}
    (hfp_int : IntegrablePDF fp) (hpSRC_int : IntegrablePDF fpSRC)
    (hfn_int : IntegrablePDF fn) (hnSRC_int : IntegrablePDF fnSRC) :
    gluonMomentumFraction (phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC) -
        ((Z / A) * gluonMomentumFraction fp + (N / A) * gluonMomentumFraction fn) =
      (Z / A) * Cp *
        ((gluonMomentumFraction fpSRC - gluonMomentumFraction fp) +
          (gluonMomentumFraction fnSRC - gluonMomentumFraction fn)) := by
  have hfun : (fun x => x * phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC gFlavor x) =
      fun x => ((Z / A) * (x * fp gFlavor x) + (N / A) * (x * fn gFlavor x)) +
        ((Z / A) * Cp) * ((x * fpSRC gFlavor x - x * fp gFlavor x) +
          (x * fnSRC gFlavor x - x * fn gFlavor x)) := by
    funext x
    rw [pnSRC_nuclearPDF_expansion hN hpn]
    ring
  have h1 : IntervalIntegrable
      (fun x => (Z / A) * (x * fp gFlavor x) + (N / A) * (x * fn gFlavor x))
      volume 0 1 :=
    ((hfp_int.int_xf gFlavor).const_mul _).add ((hfn_int.int_xf gFlavor).const_mul _)
  have h2 : IntervalIntegrable
      (fun x => ((Z / A) * Cp) * ((x * fpSRC gFlavor x - x * fp gFlavor x) +
      (x * fnSRC gFlavor x - x * fn gFlavor x))) volume 0 1 :=
    (((hpSRC_int.int_xf gFlavor).sub (hfp_int.int_xf gFlavor)).add
      ((hnSRC_int.int_xf gFlavor).sub (hfn_int.int_xf gFlavor))).const_mul _
  unfold gluonMomentumFraction
  rw [hfun, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_add ((hfp_int.int_xf gFlavor).const_mul _)
      ((hfn_int.int_xf gFlavor).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hpSRC_int.int_xf gFlavor).sub (hfp_int.int_xf gFlavor))
      ((hnSRC_int.int_xf gFlavor).sub (hfn_int.int_xf gFlavor)),
    intervalIntegral.integral_sub (hpSRC_int.int_xf gFlavor) (hfp_int.int_xf gFlavor),
    intervalIntegral.integral_sub (hnSRC_int.int_xf gFlavor) (hfn_int.int_xf gFlavor)]
  ring

theorem sumRule_gluon_quark_balance {fA fN : PartonFlavor → ℝ → ℝ}
    (hmA : MomentumSumRule fA) (hmN : MomentumSumRule fN) :
    (gluonMomentumFraction fA - gluonMomentumFraction fN) +
      ∑ i ∈ Finset.univ.erase gFlavor,
        (partonMomentumFraction fA i - partonMomentumFraction fN i) = 0 := by
  have hsum : ∀ f : PartonFlavor → ℝ → ℝ, MomentumSumRule f →
      gluonMomentumFraction f +
        ∑ i ∈ Finset.univ.erase gFlavor, partonMomentumFraction f i = 1 := by
    intro f hf
    unfold MomentumSumRule at hf
    rw [← hf, gluonMomentumFraction]
    exact Finset.add_sum_erase Finset.univ
      (fun i => partonMomentumFraction f i) (Finset.mem_univ gFlavor)
  have hA := hsum fA hmA
  have hN := hsum fN hmN
  rw [Finset.sum_sub_distrib]
  linarith

theorem gluonRatio_isoscalar_linear_in_C {A CA : ℝ} (hA : A ≠ 0)
    (fp fpSRC fn fnSRC : PartonFlavor → ℝ → ℝ) (x : ℝ)
    (hfree : fp gFlavor x + fn gFlavor x ≠ 0) :
    let Z := A / 2
    let N := A / 2
    let fgA := phenomenologicalSRCNuclearPDF Z N A CA CA fp fpSRC fn fnSRC gFlavor x
    let fgN := (1 / 2 : ℝ) * (fp gFlavor x + fn gFlavor x)
    let fgSRC := (1 / 2 : ℝ) * (fpSRC gFlavor x + fnSRC gFlavor x)
    fgA / fgN = 1 + CA * (fgSRC / fgN - 1) := by
  intro Z N fgA fgN fgSRC
  have hZdiv : Z / A = 1 / 2 := by dsimp [Z]; field_simp [hA]
  have hN : N ≠ 0 := by dsimp [N]; exact div_ne_zero hA (by norm_num)
  have hexp := @pnSRC_nuclearPDF_expansion Z N A CA CA hN
    (show CA = (Z / N) * CA by dsimp [Z, N]; rw [div_self hN, one_mul])
    fp fpSRC fn fnSRC gFlavor x
  have hfgA : fgA = fgN + CA * (fgSRC - fgN) := by
    dsimp [fgA, fgN, fgSRC]
    rw [hexp, hZdiv]
    ring
  have hfgN : fgN ≠ 0 := mul_ne_zero (by norm_num) hfree
  rw [hfgA]
  field_simp [hfgN]

def structureF2 (f : PartonFlavor → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : PartonFlavor, quarkChargeSq i * x * f i x

theorem structureF2_add {f g : PartonFlavor → ℝ → ℝ} (x : ℝ) :
    structureF2 (fun i y => f i y + g i y) x = structureF2 f x + structureF2 g x := by
  simp only [structureF2, mul_add, Finset.sum_add_distrib]

theorem structureF2_smul (c : ℝ) (f : PartonFlavor → ℝ → ℝ) (x : ℝ) :
    structureF2 (fun i y => c * f i y) x = c * structureF2 f x := by
  simp only [structureF2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem structureF2_phenomenological_modification (Z N A Cp Cn : ℝ)
    (fp fpSRC fn fnSRC : PartonFlavor → ℝ → ℝ) (x : ℝ) :
    structureF2 (phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC) x -
        ((Z / A) * structureF2 fp x + (N / A) * structureF2 fn x) =
      (Z / A) * Cp * (structureF2 fpSRC x - structureF2 fp x) +
        (N / A) * Cn * (structureF2 fnSRC x - structureF2 fn x) := by
  have h1 : phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC =
      fun i y => (Z / A) * ((1 - Cp) * fp i y + Cp * fpSRC i y) +
        (N / A) * ((1 - Cn) * fn i y + Cn * fnSRC i y) := rfl
  rw [h1, structureF2_add, structureF2_smul, structureF2_smul,
    structureF2_add, structureF2_add, structureF2_smul, structureF2_smul,
    structureF2_smul, structureF2_smul]
  ring

theorem structureF2_pnSRC_modification {Z N A Cp Cn : ℝ} (hN : N ≠ 0) (hpn : Cn = (Z / N) * Cp)
    (fp fpSRC fn fnSRC : PartonFlavor → ℝ → ℝ) (x : ℝ) :
    structureF2 (phenomenologicalSRCNuclearPDF Z N A Cp Cn fp fpSRC fn fnSRC) x -
        ((Z / A) * structureF2 fp x + (N / A) * structureF2 fn x) =
      (Z / A) * Cp *
        ((structureF2 fpSRC x - structureF2 fp x) + (structureF2 fnSRC x - structureF2 fn x)) := by
  rw [structureF2_phenomenological_modification, hpn]
  field_simp [hN]

theorem emcRatio_isoscalar_linear_in_C {A CA : ℝ} (hA : A ≠ 0)
    (fp fpSRC fn fnSRC : PartonFlavor → ℝ → ℝ) (x : ℝ)
    (hfree : structureF2 fp x + structureF2 fn x ≠ 0) :
    let Z := A / 2
    let N := A / 2
    let F2A := structureF2 (phenomenologicalSRCNuclearPDF Z N A CA CA fp fpSRC fn fnSRC) x
    let F2N := (1 / 2 : ℝ) * (structureF2 fp x + structureF2 fn x)
    let F2SRC := (1 / 2 : ℝ) * (structureF2 fpSRC x + structureF2 fnSRC x)
    F2A / F2N = 1 + CA * (F2SRC / F2N - 1) := by
  intro Z N F2A F2N F2SRC
  have hN : N ≠ 0 := by dsimp [N]; exact div_ne_zero hA (by norm_num)
  have hmod := @structureF2_pnSRC_modification Z N A CA CA hN
    (show CA = (Z / N) * CA by dsimp [Z, N]; rw [div_self hN, one_mul])
    fp fpSRC fn fnSRC x
  have hZdiv : Z / A = 1 / 2 := by dsimp [Z]; field_simp [hA]
  have hNdiv : N / A = 1 / 2 := by dsimp [N]; field_simp [hA]
  have hF2A : F2A = F2N + CA * (F2SRC - F2N) := by
    have hsub := hmod
    rw [hZdiv] at hsub
    dsimp [F2A, F2N, F2SRC]
    linarith
  have hF2N : F2N ≠ 0 := mul_ne_zero (by norm_num) hfree
  rw [hF2A]
  field_simp [hF2N]

theorem emcSlope_linear_in_a2 {CA Cd dR_A dR_d : ℝ}
    (hslope : dR_A = (CA / Cd) * dR_d) :
    -dR_A = (CA / Cd) * (-dR_d) := by
  rw [hslope]
  ring

theorem emcRatio_deriv_from_SRC {CA : ℝ} {x : ℝ} (rSRC : ℝ → ℝ) {dr : ℝ}
    (hr : HasDerivAt rSRC dr x) :
    HasDerivAt (fun y => 1 + CA * (rSRC y - 1)) (CA * dr) x := by
  have h1 : HasDerivAt (fun y => rSRC y - 1) dr x := hr.sub_const 1
  have h2 : HasDerivAt (fun y => CA * (rSRC y - 1)) (CA * dr) x := h1.const_mul CA
  simpa using h2.const_add 1

end GluonAndEMCObservables

section KinematicsAndGlobalFit

def bjorkenW2 (Q2 x MN : ℝ) : ℝ :=
  Q2 * ((1 - x) / x) + MN ^ 2

theorem bjorkenW2_gt_iff {Q2 x MN Wmin : ℝ}
    (hx : 0 < x) (hW : MN ^ 2 < Wmin ^ 2) (hQ : 0 < Q2 + (Wmin ^ 2 - MN ^ 2)) :
    Wmin ^ 2 < bjorkenW2 Q2 x MN ↔ x < Q2 / (Q2 + (Wmin ^ 2 - MN ^ 2)) := by
  have _ : 0 < Wmin ^ 2 - MN ^ 2 := sub_pos.mpr hW
  unfold bjorkenW2
  constructor
  · intro hlt
    have hmul : Wmin ^ 2 * x < Q2 * (1 - x) + MN ^ 2 * x := by
      have h2 := mul_lt_mul_of_pos_right hlt hx
      calc Wmin ^ 2 * x < (Q2 * ((1 - x) / x) + MN ^ 2) * x := h2
        _ = Q2 * (1 - x) + MN ^ 2 * x := by field_simp [hx.ne']
    have hx_mul : x * (Q2 + (Wmin ^ 2 - MN ^ 2)) < Q2 := by linarith [hW]
    exact (lt_div_iff₀ hQ).mpr hx_mul
  · intro hx_lt
    have hx_mul : x * (Q2 + (Wmin ^ 2 - MN ^ 2)) < Q2 := (lt_div_iff₀ hQ).mp hx_lt
    have hmul : Wmin ^ 2 * x < Q2 * (1 - x) + MN ^ 2 * x := by linarith
    have hdiv := div_lt_div_of_pos_right hmul hx
    calc Wmin ^ 2 = (Wmin ^ 2 * x) / x := (mul_div_cancel_right₀ _ hx.ne').symm
      _ < (Q2 * (1 - x) + MN ^ 2 * x) / x := hdiv
      _ = Q2 * ((1 - x) / x) + MN ^ 2 := by field_simp [hx.ne']

def inKinematicCuts (Qmin Wmin MN Q x : ℝ) : Prop :=
  0 < x ∧ x ≤ 1 ∧ Qmin < Q ∧ Wmin < Real.sqrt (bjorkenW2 (Q ^ 2) x MN)

theorem nCTEQ15HIX_extends_nCTEQ15 (MN Q x : ℝ)
    (h15 : inKinematicCuts 2 3.5 MN Q x) :
    inKinematicCuts 1.3 1.7 MN Q x := by
  rcases h15 with ⟨hx0, hx1, hQ, hW⟩
  exact ⟨hx0, hx1, by linarith, by linarith⟩

def nCTEQAdep (pk ak bk A : ℝ) : ℝ :=
  pk + ak * (1 - A ^ (-bk))

theorem nCTEQAdep_at_one (pk ak bk : ℝ) : nCTEQAdep pk ak bk 1 = pk := by
  simp [nCTEQAdep]

theorem nCTEQAdep_tendsto_asymptotic (pk ak : ℝ) {bk : ℝ} (hbk : 0 < bk) :
    Filter.Tendsto (fun A : ℝ => nCTEQAdep pk ak bk A)
      Filter.atTop (nhds (pk + ak)) := by
  have hexp : Filter.Tendsto (fun A : ℝ => Real.exp (-(bk * Real.log A)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hbk Real.tendsto_log_atTop))
  have hrpow : Filter.Tendsto (fun A : ℝ => A ^ (-bk)) Filter.atTop (nhds 0) := by
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with A hA
    have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
    rw [Real.rpow_def_of_pos hA0]
    congr 1
    ring
  have h1 : Filter.Tendsto (fun A : ℝ => pk + ak * (1 - A ^ (-bk)))
      Filter.atTop (nhds (pk + ak * (1 - 0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hrpow))
  simpa [nCTEQAdep] using h1

def srcParam (c₁ c₂ c₃ c₄ c₅ x : ℝ) : ℝ :=
  x ^ c₁ * (1 - x) ^ c₂ * Real.exp (c₃ * x) * (1 + Real.exp (c₄ * x)) ^ c₅

theorem srcParam_pos (c₁ c₂ c₃ c₄ c₅ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < srcParam c₁ c₂ c₃ c₄ c₅ x := by
  unfold srcParam
  have h1 : 0 < x ^ c₁ := Real.rpow_pos_of_pos hx0 c₁
  have h2 : 0 < (1 - x) ^ c₂ := Real.rpow_pos_of_pos (sub_pos.mpr hx1) c₂
  have h3 : 0 < Real.exp (c₃ * x) := Real.exp_pos _
  have h4 : 0 < (1 + Real.exp (c₄ * x)) ^ c₅ :=
    Real.rpow_pos_of_pos (by linarith [Real.exp_pos (c₄ * x)]) c₅
  positivity

def chiSq {ι : Type*} (s : Finset ι) (data theory σ : ι → ℝ) : ℝ :=
  ∑ k ∈ s, ((data k - theory k) / σ k) ^ 2

theorem chiSq_nonneg {ι : Type*} (s : Finset ι) (data theory σ : ι → ℝ) :
    0 ≤ chiSq s data theory σ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem chiSq_eq_zero_iff {ι : Type*} (s : Finset ι) (data theory σ : ι → ℝ)
    (hσ : ∀ k ∈ s, σ k ≠ 0) :
    chiSq s data theory σ = 0 ↔ ∀ k ∈ s, theory k = data k := by
  rw [chiSq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h k hk
    have hsq := h k hk
    have hdiv := sq_eq_zero_iff.mp hsq
    have hsub := (div_eq_zero_iff.mp hdiv).resolve_right (hσ k hk)
    exact (sub_eq_zero.mp hsub).symm
  · intro h k hk
    rw [h k hk, sub_self, zero_div, zero_pow (by norm_num)]

def chiSqPerDof (chi2 : ℝ) (nData nParams : ℕ) : ℝ :=
  chi2 / ((nData - nParams : ℕ) : ℝ)

theorem paper_fit_comparison :
    chiSqPerDof 1300 1684 54 < chiSqPerDof 1350 1684 43 ∧
      chiSqPerDof 1350 1684 43 < chiSqPerDof 1408 1684 22 := by
  unfold chiSqPerDof
  norm_num

end KinematicsAndGlobalFit

section FermiSmearingAndRescaling

def gaussianSmearingKernel (ΔA δA y : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * ΔA)) *
    Real.exp (-((y - (1 - δA)) ^ 2) / (2 * ΔA ^ 2))

theorem gaussianSmearingKernel_pos {ΔA : ℝ} (hΔ : 0 < ΔA) (δA y : ℝ) :
    0 < gaussianSmearingKernel ΔA δA y := by
  unfold gaussianSmearingKernel
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) * ΔA :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos hpi)) hΔ
  have hexp : 0 < Real.exp (-((y - (1 - δA)) ^ 2) / (2 * ΔA ^ 2)) := Real.exp_pos _
  exact mul_pos (one_div_pos.mpr hsqrt) hexp

theorem gaussianSmearingKernel_integral_eq_one {ΔA : ℝ} (hΔ : 0 < ΔA) (δA : ℝ) :
    ∫ y : ℝ, gaussianSmearingKernel ΔA δA y = 1 := by
  have htrans :
      (∫ y : ℝ, Real.exp (-((y - (1 - δA)) ^ 2) / (2 * ΔA ^ 2))) =
        ∫ y : ℝ, Real.exp (-(y ^ 2) / (2 * ΔA ^ 2)) :=
    MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => Real.exp (-(y ^ 2) / (2 * ΔA ^ 2))) (1 - δA)
  have hgauss :
      (∫ y : ℝ, Real.exp (-(y ^ 2) / (2 * ΔA ^ 2))) = Real.sqrt (2 * Real.pi) * ΔA := by
    have hfun : (fun y : ℝ => Real.exp (-(y ^ 2) / (2 * ΔA ^ 2))) =
        fun y : ℝ => Real.exp (-((2 * ΔA ^ 2)⁻¹) * y ^ 2) := by
      funext y
      congr 1
      ring
    rw [hfun, integral_gaussian (2 * ΔA ^ 2)⁻¹]
    have hdiv : Real.pi / (2 * ΔA ^ 2)⁻¹ = (2 * Real.pi) * ΔA ^ 2 := by
      rw [div_inv_eq_mul]
      ring
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq hΔ.le]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold gaussianSmearingKernel
  rw [MeasureTheory.integral_const_mul, htrans, hgauss]
  field_simp [hsqrt, hΔ.ne']

def fermiSmearedPDF (ΔA δA A : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in x..A, (gaussianSmearingKernel ΔA δA y * f (x / y)) / y

def xRescaled (ε κ A x : ℝ) : ℝ :=
  x - ε * x ^ κ * Real.logb 10 A

theorem xRescaled_lt_self {ε κ A x : ℝ}
    (hε : 0 < ε) (hA : 1 < A) (hx : 0 < x) :
    xRescaled ε κ A x < x := by
  have hlog : 0 < Real.logb 10 A := by
    change 0 < Real.log A / Real.log 10
    exact div_pos (Real.log_pos hA) (Real.log_pos (by norm_num))
  have hpow : 0 < x ^ κ := Real.rpow_pos_of_pos hx κ
  have hshift : 0 < ε * x ^ κ * Real.logb 10 A := mul_pos (mul_pos hε hpow) hlog
  unfold xRescaled
  linarith

theorem xRescaled_ratio_ge_one {ε κ A x : ℝ} {f : ℝ → ℝ}
    (hε : 0 < ε) (hA : 1 < A) (hx : 0 < x) (hx1 : x < 1)
    (hx'_pos : 0 < xRescaled ε κ A x)
    (hanti : AntitoneOn f (Set.Ioo 0 1))
    (hfx : 0 < f x) :
    1 ≤ f (xRescaled ε κ A x) / f x := by
  have hlt : xRescaled ε κ A x < x := xRescaled_lt_self hε hA hx
  have hx'_mem : xRescaled ε κ A x ∈ Set.Ioo 0 1 := ⟨hx'_pos, lt_trans hlt hx1⟩
  have hx_mem : x ∈ Set.Ioo 0 1 := ⟨hx, hx1⟩
  have hle : f x ≤ f (xRescaled ε κ A x) := hanti hx'_mem hx_mem hlt.le
  exact (one_le_div hfx).mpr hle

end FermiSmearingAndRescaling

end SRCNuclearPDF
