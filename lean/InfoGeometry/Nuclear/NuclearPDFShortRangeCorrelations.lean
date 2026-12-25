/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nuclear Parton Distributions and Short-Range Correlations (SRC)

Formalizes the algebraic and analytic structure of P. Duwentäster (LHCP 2024,
arXiv:2312.16293, nCTEQ + Hen/Piasetzky), *"Evidence for Modified Quark-Gluon
Distributions in Nuclei by Correlated Nucleon Pairs"*:

1. **Parton Flavors, Isospin Involution, and PDF Sum Rules**:
   - Seven active light/gluon channels `(u, ū, d, d̄, s, s̄, g)` with the exact
     isospin involution `isospinSwap` (`u ↔ d`, `ū ↔ d̄`, fixing `s, s̄, g`).
   - Interval-integral valence number sum rules (`∫₀¹ (u - ū) = 2`,
     `∫₀¹ (d - d̄) = 1`) and total momentum sum rule (`∑ᵢ ∫₀¹ x fᵢ(x) = 1`),
     transported exactly to the neutron via `isospinSwapEquiv`.
2. **Nuclear `baseSRC` Mixture & Exact Sum-Rule Conservation**:
   - Defines `freeNucleusPDF` and `srcNPDF` weighted by `(Z / A, N / A)` and
     nuclear SRC pair fractions `(C_A^p, C_A^n)`.
   - Proves exact decomposition `srcNPDF = freeNucleusPDF + Δ_SRC`, pointwise
     non-negativity on the simplex `0 ≤ C_A^{p,n} ≤ 1`, momentum sum rule `= 1`,
     and valence sum rules `(A + Z) / A`, `(A + N) / A`, totaling `3`.
3. **`pn`-Dominance (`pnSRC`), Linear EMC–SRC Slope Law & Exaggeration**:
   - Formalizes `IsPnDominant nuc w` (`N C_A^n = Z C_A^p`), proving the reduced
     `C_A^n = (Z / N) C_A^p` factorization.
   - Proves the linear EMC–SRC derivative law
     `d/dx [(1 - C) + C R_SRC(x)] = C · dR_SRC/dx` and the strict exaggeration
     bound `|R_A(x) - 1| < |R_SRC(x) - 1|` for `0 < C < 1`, `R_SRC(x) ≠ 1`.
4. **DGLAP Linearity & Scale-Invariance of `(C_A^p, C_A^n)`**:
   - Shows that any linear, isospin-equivariant DGLAP evolution kernel `K`
     preserves the `srcNPDF` ansatz with `t`-independent SRC fractions.
5. **Kinematic Cuts, nCTEQ `A`-Dependence & High-`x` Fermi Rescaling**:
   - Formalizes `disInvariantMassSq Q2 x MN = Q2 * ((1 - x) / x) + MN^2`, its
     strict antitonicity in `x`, and its equivalence to a `Q2` lower bound.
   - Formalizes `ncteqParam` and `fermiRescaledX`, proving free-proton/nucleon
     reduction at `A = 1` and strict downward shift of `x` for `A > 1`.
6. **Non-Trivial Polynomial PDF Witnesses & Empirical Slide Values**:
   - Constructs distinct polynomial proton PDFs `witnessFreeProton` and
     `witnessSRCProton`, proves both satisfy `SatisfiesIsProtonSumRules` and
     non-negativity on `[0, 1]`, and verifies the exact Slide 13/14 rational
     checks for `¹⁹⁷Au`, `²⁰⁸Pb`, and `χ²/ndof`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.NuclearPDFShortRangeCorrelations

open scoped BigOperators
open MeasureTheory

/-! ## Section 1: Parton Flavors, Isospin Involution, and Sum Rules -/

/-- Light quark, antiquark, and gluon flavor channels entering nPDF fits. -/
inductive PartonFlavor where
  | u
  | ubar
  | d
  | dbar
  | s
  | sbar
  | g
  deriving DecidableEq

/-- Explicit finite enumeration of `PartonFlavor`. -/
instance : Fintype PartonFlavor where
  elems := {.u, .ubar, .d, .dbar, .s, .sbar, .g}
  complete := by
    intro i
    cases i <;> simp

/-- Exact strong-isospin exchange (`u ↔ d`, `ū ↔ d̄`, fixing `s, s̄, g`). -/
def isospinSwap : PartonFlavor → PartonFlavor
  | .u => .d
  | .ubar => .dbar
  | .d => .u
  | .dbar => .ubar
  | .s => .s
  | .sbar => .sbar
  | .g => .g

@[simp]
theorem isospinSwap_involutive (i : PartonFlavor) :
    isospinSwap (isospinSwap i) = i := by
  cases i <;> rfl

/-- `isospinSwap` packaged as a self-inverse permutation of `PartonFlavor`. -/
def isospinSwapEquiv : PartonFlavor ≃ PartonFlavor where
  toFun := isospinSwap
  invFun := isospinSwap
  left_inv := isospinSwap_involutive
  right_inv := isospinSwap_involutive

/-- Neutron PDF constructed from a proton PDF via strong-isospin symmetry. -/
def neutronPDF (f : PartonFlavor → ℝ → ℝ) : PartonFlavor → ℝ → ℝ :=
  fun i x => f (isospinSwap i) x

@[simp]
theorem neutronPDF_involutive (f : PartonFlavor → ℝ → ℝ) :
    neutronPDF (neutronPDF f) = f := by
  funext i x
  simp [neutronPDF]

/-- Up-valence number integral `∫₀¹ (f_u(x) - f_{ū}(x)) dx`. -/
def uValenceIntegral (f : PartonFlavor → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (f .u x - f .ubar x)

/-- Down-valence number integral `∫₀¹ (f_d(x) - f_{d̄}(x)) dx`. -/
def dValenceIntegral (f : PartonFlavor → ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (f .d x - f .dbar x)

/-- Total momentum fraction integral `∑ᵢ ∫₀¹ x fᵢ(x) dx`. -/
def momentumIntegral (f : PartonFlavor → ℝ → ℝ) : ℝ :=
  ∑ i : PartonFlavor, ∫ x in (0 : ℝ)..1, x * f i x

/-- Integrability and standard valence/momentum sum rules for a proton-like PDF. -/
structure IsProtonSumRules (f : PartonFlavor → ℝ → ℝ) : Prop where
  integrable_flavor : ∀ i : PartonFlavor, IntervalIntegrable (f i) volume (0 : ℝ) 1
  integrable_momentum :
    ∀ i : PartonFlavor, IntervalIntegrable (fun x => x * f i x) volume (0 : ℝ) 1
  u_valence : uValenceIntegral f = 2
  d_valence : dValenceIntegral f = 1
  momentum : momentumIntegral f = 1

theorem neutronPDF_integrable_flavor {f : PartonFlavor → ℝ → ℝ}
    (hf : IsProtonSumRules f) (i : PartonFlavor) :
    IntervalIntegrable (neutronPDF f i) volume (0 : ℝ) 1 :=
  hf.integrable_flavor (isospinSwap i)

theorem neutronPDF_integrable_momentum {f : PartonFlavor → ℝ → ℝ}
    (hf : IsProtonSumRules f) (i : PartonFlavor) :
    IntervalIntegrable (fun x => x * neutronPDF f i x) volume (0 : ℝ) 1 :=
  hf.integrable_momentum (isospinSwap i)

theorem neutronPDF_uValenceIntegral {f : PartonFlavor → ℝ → ℝ}
    (hf : IsProtonSumRules f) : uValenceIntegral (neutronPDF f) = 1 := by
  simpa [uValenceIntegral, dValenceIntegral, neutronPDF, isospinSwap] using hf.d_valence

theorem neutronPDF_dValenceIntegral {f : PartonFlavor → ℝ → ℝ}
    (hf : IsProtonSumRules f) : dValenceIntegral (neutronPDF f) = 2 := by
  simpa [uValenceIntegral, dValenceIntegral, neutronPDF, isospinSwap] using hf.u_valence

theorem neutronPDF_momentumIntegral {f : PartonFlavor → ℝ → ℝ}
    (hf : IsProtonSumRules f) : momentumIntegral (neutronPDF f) = 1 := by
  unfold momentumIntegral
  have hsum :
      (∑ i : PartonFlavor, ∫ x in (0 : ℝ)..1, x * neutronPDF f i x) =
        ∑ i : PartonFlavor, ∫ x in (0 : ℝ)..1, x * f i x := by
    refine Fintype.sum_equiv isospinSwapEquiv _ _ ?_
    intro i
    rfl
  rw [hsum]
  exact hf.momentum

/-! ## Section 2: Nucleus Configuration, `baseSRC` Mixture, and Sum Rules -/

/-- Nuclear charge and neutron counts `(Z, N)` with positive mass number `A = Z + N`. -/
structure NucleusConfig where
  Z : ℝ
  N : ℝ
  hZ : 0 ≤ Z
  hN : 0 ≤ N
  hA : 0 < Z + N

/-- Mass number `A = Z + N`. -/
def NucleusConfig.A (nuc : NucleusConfig) : ℝ := nuc.Z + nuc.N

theorem NucleusConfig.A_pos (nuc : NucleusConfig) : 0 < nuc.A := nuc.hA

theorem NucleusConfig.A_ne_zero (nuc : NucleusConfig) : nuc.A ≠ 0 := ne_of_gt nuc.hA

/-- Deuteron (`Z = 1, N = 1, A = 2`). -/
def deuteronConfig : NucleusConfig :=
  { Z := 1, N := 1, hZ := by norm_num, hN := by norm_num, hA := by norm_num }

/-- Gold-197 (`Z = 79, N = 118, A = 197`). -/
def gold197Config : NucleusConfig :=
  { Z := 79, N := 118, hZ := by norm_num, hN := by norm_num, hA := by norm_num }

/-- Lead-208 (`Z = 82, N = 126, A = 208`). -/
def lead208Config : NucleusConfig :=
  { Z := 82, N := 126, hZ := by norm_num, hN := by norm_num, hA := by norm_num }

/-- Effective SRC-paired fractions `(C_A^p, C_A^n)` for protons and neutrons. -/
structure SRCWeights where
  Cp : ℝ
  Cn : ℝ

/-- Zero SRC fraction baseline (`C_A^p = 0, C_A^n = 0`). -/
def zeroSRCWeights : SRCWeights := ⟨0, 0⟩

/-- Unmodified free-nucleon mixture `(Z/A) f_{i/p} + (N/A) f_{i/n}`. -/
def freeNucleusPDF (nuc : NucleusConfig) (fp : PartonFlavor → ℝ → ℝ)
    (i : PartonFlavor) (x : ℝ) : ℝ :=
  (nuc.Z / nuc.A) * fp i x + (nuc.N / nuc.A) * neutronPDF fp i x

/-- Phenomenological `baseSRC` nuclear PDF parameterization (LHCP 2024, Slide 10). -/
def srcNPDF (nuc : NucleusConfig) (w : SRCWeights)
    (fp fsrc : PartonFlavor → ℝ → ℝ) (i : PartonFlavor) (x : ℝ) : ℝ :=
  (nuc.Z / nuc.A) * ((1 - w.Cp) * fp i x + w.Cp * fsrc i x) +
    (nuc.N / nuc.A) * ((1 - w.Cn) * neutronPDF fp i x + w.Cn * neutronPDF fsrc i x)

@[simp]
theorem srcNPDF_zero (nuc : NucleusConfig) (fp fsrc : PartonFlavor → ℝ → ℝ)
    (i : PartonFlavor) (x : ℝ) :
    srcNPDF nuc zeroSRCWeights fp fsrc i x = freeNucleusPDF nuc fp i x := by
  simp [srcNPDF, zeroSRCWeights, freeNucleusPDF]

/-- Exact separation into the free-nucleon baseline plus the SRC modification term. -/
theorem srcNPDF_eq_free_add_modification (nuc : NucleusConfig) (w : SRCWeights)
    (fp fsrc : PartonFlavor → ℝ → ℝ) (i : PartonFlavor) (x : ℝ) :
    srcNPDF nuc w fp fsrc i x =
      freeNucleusPDF nuc fp i x +
        (nuc.Z / nuc.A) * w.Cp * (fsrc i x - fp i x) +
        (nuc.N / nuc.A) * w.Cn * (neutronPDF fsrc i x - neutronPDF fp i x) := by
  unfold srcNPDF freeNucleusPDF
  ring

/-- Non-negativity of `srcNPDF` whenever `C_A^p, C_A^n ∈ [0, 1]` and base PDFs are non-negative. -/
theorem srcNPDF_nonneg (nuc : NucleusConfig) (w : SRCWeights)
    (fp fsrc : PartonFlavor → ℝ → ℝ) (i : PartonFlavor) (x : ℝ)
    (hCp0 : 0 ≤ w.Cp) (hCp1 : w.Cp ≤ 1)
    (hCn0 : 0 ≤ w.Cn) (hCn1 : w.Cn ≤ 1)
    (hfp : ∀ j, 0 ≤ fp j x) (hfsrc : ∀ j, 0 ≤ fsrc j x) :
    0 ≤ srcNPDF nuc w fp fsrc i x := by
  unfold srcNPDF neutronPDF
  have hZA : 0 ≤ nuc.Z / nuc.A := div_nonneg nuc.hZ (le_of_lt nuc.A_pos)
  have hNA : 0 ≤ nuc.N / nuc.A := div_nonneg nuc.hN (le_of_lt nuc.A_pos)
  have hp1 : 0 ≤ (1 - w.Cp) * fp i x + w.Cp * fsrc i x :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hCp1) (hfp i)) (mul_nonneg hCp0 (hfsrc i))
  have hn1 : 0 ≤ (1 - w.Cn) * fp (isospinSwap i) x + w.Cn * fsrc (isospinSwap i) x :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hCn1) (hfp (isospinSwap i)))
      (mul_nonneg hCn0 (hfsrc (isospinSwap i)))
  exact add_nonneg (mul_nonneg hZA hp1) (mul_nonneg hNA hn1)

private theorem srcNPDF_flavor_integral_linear (nuc : NucleusConfig) (w : SRCWeights)
    {fp fsrc : PartonFlavor → ℝ → ℝ}
    (hfp : IsProtonSumRules fp) (hfsrc : IsProtonSumRules fsrc)
    (i : PartonFlavor) :
    (∫ x in (0 : ℝ)..1, srcNPDF nuc w fp fsrc i x) =
      (nuc.Z / nuc.A) *
          ((1 - w.Cp) * (∫ x in (0 : ℝ)..1, fp i x) +
            w.Cp * (∫ x in (0 : ℝ)..1, fsrc i x)) +
        (nuc.N / nuc.A) *
          ((1 - w.Cn) * (∫ x in (0 : ℝ)..1, neutronPDF fp i x) +
            w.Cn * (∫ x in (0 : ℝ)..1, neutronPDF fsrc i x)) := by
  have hp_int :
      IntervalIntegrable (fun x => (1 - w.Cp) * fp i x + w.Cp * fsrc i x) volume 0 1 :=
    ((hfp.integrable_flavor i).const_mul (1 - w.Cp)).add
      ((hfsrc.integrable_flavor i).const_mul w.Cp)
  have hn_int :
      IntervalIntegrable
        (fun x => (1 - w.Cn) * neutronPDF fp i x + w.Cn * neutronPDF fsrc i x) volume 0 1 :=
    ((neutronPDF_integrable_flavor hfp i).const_mul (1 - w.Cn)).add
      ((neutronPDF_integrable_flavor hfsrc i).const_mul w.Cn)
  unfold srcNPDF
  rw [intervalIntegral.integral_add (hp_int.const_mul (nuc.Z / nuc.A))
        (hn_int.const_mul (nuc.N / nuc.A)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((hfp.integrable_flavor i).const_mul (1 - w.Cp))
        ((hfsrc.integrable_flavor i).const_mul w.Cp),
      intervalIntegral.integral_add
        ((neutronPDF_integrable_flavor hfp i).const_mul (1 - w.Cn))
        ((neutronPDF_integrable_flavor hfsrc i).const_mul w.Cn),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]

private theorem srcNPDF_integrable_flavor (nuc : NucleusConfig) (w : SRCWeights)
    {fp fsrc : PartonFlavor → ℝ → ℝ}
    (hfp : IsProtonSumRules fp) (hfsrc : IsProtonSumRules fsrc)
    (i : PartonFlavor) :
    IntervalIntegrable (srcNPDF nuc w fp fsrc i) volume (0 : ℝ) 1 := by
  unfold srcNPDF
  exact ((((hfp.integrable_flavor i).const_mul (1 - w.Cp)).add
      ((hfsrc.integrable_flavor i).const_mul w.Cp)).const_mul (nuc.Z / nuc.A)).add
    ((((neutronPDF_integrable_flavor hfp i).const_mul (1 - w.Cn)).add
      ((neutronPDF_integrable_flavor hfsrc i).const_mul w.Cn)).const_mul (nuc.N / nuc.A))

/-- Exact up-valence number sum rule: `∫₀¹ f_{uv}^A(x) dx = (A + Z) / A`. -/
theorem srcNPDF_u_valence_sum_rule (nuc : NucleusConfig) (w : SRCWeights)
    {fp fsrc : PartonFlavor → ℝ → ℝ}
    (hfp : IsProtonSumRules fp) (hfsrc : IsProtonSumRules fsrc) :
    uValenceIntegral (srcNPDF nuc w fp fsrc) = (nuc.A + nuc.Z) / nuc.A := by
  unfold uValenceIntegral
  rw [intervalIntegral.integral_sub
        (srcNPDF_integrable_flavor nuc w hfp hfsrc .u)
        (srcNPDF_integrable_flavor nuc w hfp hfsrc .ubar),
      srcNPDF_flavor_integral_linear nuc w hfp hfsrc .u,
      srcNPDF_flavor_integral_linear nuc w hfp hfsrc .ubar]
  have hfp_u : (∫ x in (0 : ℝ)..1, fp .u x) - (∫ x in (0 : ℝ)..1, fp .ubar x) = 2 := by
    rw [← intervalIntegral.integral_sub (hfp.integrable_flavor .u) (hfp.integrable_flavor .ubar)]
    exact hfp.u_valence
  have hfsrc_u : (∫ x in (0 : ℝ)..1, fsrc .u x) - (∫ x in (0 : ℝ)..1, fsrc .ubar x) = 2 := by
    rw [← intervalIntegral.integral_sub (hfsrc.integrable_flavor .u) (hfsrc.integrable_flavor .ubar)]
    exact hfsrc.u_valence
  have hfp_nu :
      (∫ x in (0 : ℝ)..1, neutronPDF fp .u x) - (∫ x in (0 : ℝ)..1, neutronPDF fp .ubar x) = 1 := by
    rw [← intervalIntegral.integral_sub (neutronPDF_integrable_flavor hfp .u)
          (neutronPDF_integrable_flavor hfp .ubar)]
    exact neutronPDF_uValenceIntegral hfp
  have hfsrc_nu :
      (∫ x in (0 : ℝ)..1, neutronPDF fsrc .u x) -
        (∫ x in (0 : ℝ)..1, neutronPDF fsrc .ubar x) = 1 := by
    rw [← intervalIntegral.integral_sub (neutronPDF_integrable_flavor hfsrc .u)
          (neutronPDF_integrable_flavor hfsrc .ubar)]
    exact neutronPDF_uValenceIntegral hfsrc
  have hA : nuc.A ≠ 0 := nuc.A_ne_zero
  calc
    (nuc.Z / nuc.A) *
          ((1 - w.Cp) * (∫ x in (0 : ℝ)..1, fp .u x) + w.Cp * (∫ x in (0 : ℝ)..1, fsrc .u x)) +
        (nuc.N / nuc.A) *
          ((1 - w.Cn) * (∫ x in (0 : ℝ)..1, neutronPDF fp .u x) +
            w.Cn * (∫ x in (0 : ℝ)..1, neutronPDF fsrc .u x)) -
        ((nuc.Z / nuc.A) *
            ((1 - w.Cp) * (∫ x in (0 : ℝ)..1, fp .ubar x) +
              w.Cp * (∫ x in (0 : ℝ)..1, fsrc .ubar x)) +
          (nuc.N / nuc.A) *
            ((1 - w.Cn) * (∫ x in (0 : ℝ)..1, neutronPDF fp .ubar x) +
              w.Cn * (∫ x in (0 : ℝ)..1, neutronPDF fsrc .ubar x)))
      = (nuc.Z / nuc.A) *
          ((1 - w.Cp) * ((∫ x in (0 : ℝ)..1, fp .u x) - (∫ x in (0 : ℝ)..1, fp .ubar x)) +
            w.Cp * ((∫ x in (0 : ℝ)..1, fsrc .u x) - (∫ x in (0 : ℝ)..1, fsrc .ubar x))) +
        (nuc.N / nuc.A) *
          ((1 - w.Cn) *
              ((∫ x in (0 : ℝ)..1, neutronPDF fp .u x) -
                (∫ x in (0 : ℝ)..1, neutronPDF fp .ubar x)) +
            w.Cn *
              ((∫ x in (0 : ℝ)..1, neutronPDF fsrc .u x) -
                (∫ x in (0 : ℝ)..1, neutronPDF fsrc .ubar x))) := by ring
    _ = (nuc.Z / nuc.A) * ((1 - w.Cp) * 2 + w.Cp * 2) +
          (nuc.N / nuc.A) * ((1 - w.Cn) * 1 + w.Cn * 1) := by
          rw [hfp_u, hfsrc_u, hfp_nu, hfsrc_nu]
    _ = (nuc.A + nuc.Z) / nuc.A := by
          unfold NucleusConfig.A at hA ⊢
          field_simp [hA]
          ring

/-- Exact down-valence number sum rule: `∫₀¹ f_{dv}^A(x) dx = (A + N) / A`. -/
theorem srcNPDF_d_valence_sum_rule (nuc : NucleusConfig) (w : SRCWeights)
    {fp fsrc : PartonFlavor → ℝ → ℝ}
    (hfp : IsProtonSumRules fp) (hfsrc : IsProtonSumRules fsrc) :
    dValenceIntegral (srcNPDF nuc w fp fsrc) = (nuc.A + nuc.N) / nuc.A := by
  unfold dValenceIntegral
  rw [intervalIntegral.integral_sub
        (srcNPDF_integrable_flavor nuc w hfp hfsrc .d)
        (srcNPDF_integrable_flavor nuc w hfp hfsrc .dbar),
      srcNPDF_flavor_integral_linear nuc w hfp hfsrc .d,
      srcNPDF_flavor_integral_linear nuc w hfp hfsrc .dbar]
  have hfp_d : (∫ x in (0 : ℝ)..1, fp .d x) - (∫ x in (0 : ℝ)..1, fp .dbar x) = 1 := by
    rw [← intervalIntegral.integral_sub (hfp.integrable_flavor .d) (hfp.integrable_flavor .dbar)]
    exact hfp.d_valence
  have hfsrc_d : (∫ x in (0 : ℝ)..1, fsrc .d x) - (∫ x in (0 : ℝ)..1, fsrc .dbar x) = 1 := by
    rw [← intervalIntegral.integral_sub (hfsrc.integrable_flavor .d) (hfsrc.integrable_flavor .dbar)]
    exact hfsrc.d_valence
  have hfp_nd :
      (∫ x in (0 : ℝ)..1, neutronPDF fp .d x) - (∫ x in (0 : ℝ)..1, neutronPDF fp .dbar x) = 2 := by
    rw [← intervalIntegral.integral_sub (neutronPDF_integrable_flavor hfp .d)
          (neutronPDF_integrable_flavor hfp .dbar)]
    exact neutronPDF_dValenceIntegral hfp
  have hfsrc_nd :
      (∫ x in (0 : ℝ)..1, neutronPDF fsrc .d x) -
        (∫ x in (0 : ℝ)..1, neutronPDF fsrc .dbar x) = 2 := by
    rw [← intervalIntegral.integral_sub (neutronPDF_integrable_flavor hfsrc .d)
          (neutronPDF_integrable_flavor hfsrc .dbar)]
    exact neutronPDF_dValenceIntegral hfsrc
  have hA : nuc.A ≠ 0 := nuc.A_ne_zero
  calc
    (nuc.Z / nuc.A) *
          ((1 - w.Cp) * (∫ x in (0 : ℝ)..1, fp .d x) + w.Cp * (∫ x in (0 : ℝ)..1, fsrc .d x)) +
        (nuc.N / nuc.A) *
          ((1 - w.Cn) * (∫ x in (0 : ℝ)..1, neutronPDF fp .d x) +
            w.Cn * (∫ x in (0 : ℝ)..1, neutronPDF fsrc .d x)) -
        ((nuc.Z / nuc.A) *
            ((1 - w.Cp) * (∫ x in (0 : ℝ)..1, fp .dbar x) +
              w.Cp * (∫ x in (0 : ℝ)..1, fsrc .dbar x)) +
          (nuc.N / nuc.A) *
            ((1 - w.Cn) * (∫ x in (0 : ℝ)..1, neutronPDF fp .dbar x) +
              w.Cn * (∫ x in (0 : ℝ)..1, neutronPDF fsrc .dbar x)))
      = (nuc.Z / nuc.A) *
          ((1 - w.Cp) * ((∫ x in (0 : ℝ)..1, fp .d x) - (∫ x in (0 : ℝ)..1, fp .dbar x)) +
            w.Cp * ((∫ x in (0 : ℝ)..1, fsrc .d x) - (∫ x in (0 : ℝ)..1, fsrc .dbar x))) +
        (nuc.N / nuc.A) *
          ((1 - w.Cn) *
              ((∫ x in (0 : ℝ)..1, neutronPDF fp .d x) -
                (∫ x in (0 : ℝ)..1, neutronPDF fp .dbar x)) +
            w.Cn *
              ((∫ x in (0 : ℝ)..1, neutronPDF fsrc .d x) -
                (∫ x in (0 : ℝ)..1, neutronPDF fsrc .dbar x))) := by ring
    _ = (nuc.Z / nuc.A) * ((1 - w.Cp) * 1 + w.Cp * 1) +
          (nuc.N / nuc.A) * ((1 - w.Cn) * 2 + w.Cn * 2) := by
          rw [hfp_d, hfsrc_d, hfp_nd, hfsrc_nd]
    _ = (nuc.A + nuc.N) / nuc.A := by
          unfold NucleusConfig.A at hA ⊢
          field_simp [hA]
          ring

/-- Total valence quark number per nucleon is identically `3` for every `(Z, N, C_A^p, C_A^n)`. -/
theorem srcNPDF_total_valence_sum_rule (nuc : NucleusConfig) (w : SRCWeights)
    {fp fsrc : PartonFlavor → ℝ → ℝ}
    (hfp : IsProtonSumRules fp) (hfsrc : IsProtonSumRules fsrc) :
    uValenceIntegral (srcNPDF nuc w fp fsrc) +
      dValenceIntegral (srcNPDF nuc w fp fsrc) = 3 := by
  rw [srcNPDF_u_valence_sum_rule nuc w hfp hfsrc,
      srcNPDF_d_valence_sum_rule nuc w hfp hfsrc]
  have hA : nuc.A ≠ 0 := nuc.A_ne_zero
  unfold NucleusConfig.A at hA ⊢
  field_simp [hA]
  ring

/-- Exact nuclear momentum sum rule: `∑ᵢ ∫₀¹ x f_i^A(x) dx = 1`. -/
theorem srcNPDF_momentum_sum_rule (nuc : NucleusConfig) (w : SRCWeights)
    {fp fsrc : PartonFlavor → ℝ → ℝ}
    (hfp : IsProtonSumRules fp) (hfsrc : IsProtonSumRules fsrc) :
    momentumIntegral (srcNPDF nuc w fp fsrc) = 1 := by
  have hpoint : ∀ i : PartonFlavor,
      (∫ x in (0 : ℝ)..1, x * srcNPDF nuc w fp fsrc i x) =
        (nuc.Z / nuc.A) *
            ((1 - w.Cp) * (∫ x in (0 : ℝ)..1, x * fp i x) +
              w.Cp * (∫ x in (0 : ℝ)..1, x * fsrc i x)) +
          (nuc.N / nuc.A) *
            ((1 - w.Cn) * (∫ x in (0 : ℝ)..1, x * neutronPDF fp i x) +
              w.Cn * (∫ x in (0 : ℝ)..1, x * neutronPDF fsrc i x)) := by
    intro i
    have hfun :
        (fun x => x * srcNPDF nuc w fp fsrc i x) =
          fun x =>
            (nuc.Z / nuc.A) * ((1 - w.Cp) * (x * fp i x) + w.Cp * (x * fsrc i x)) +
              (nuc.N / nuc.A) *
                ((1 - w.Cn) * (x * neutronPDF fp i x) + w.Cn * (x * neutronPDF fsrc i x)) := by
      funext x
      unfold srcNPDF
      ring
    rw [hfun]
    have hp_int :
        IntervalIntegrable
          (fun x => (1 - w.Cp) * (x * fp i x) + w.Cp * (x * fsrc i x)) volume 0 1 :=
      ((hfp.integrable_momentum i).const_mul (1 - w.Cp)).add
        ((hfsrc.integrable_momentum i).const_mul w.Cp)
    have hn_int :
        IntervalIntegrable
          (fun x => (1 - w.Cn) * (x * neutronPDF fp i x) + w.Cn * (x * neutronPDF fsrc i x))
          volume 0 1 :=
      ((neutronPDF_integrable_momentum hfp i).const_mul (1 - w.Cn)).add
        ((neutronPDF_integrable_momentum hfsrc i).const_mul w.Cn)
    rw [intervalIntegral.integral_add (hp_int.const_mul (nuc.Z / nuc.A))
          (hn_int.const_mul (nuc.N / nuc.A)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          ((hfp.integrable_momentum i).const_mul (1 - w.Cp))
          ((hfsrc.integrable_momentum i).const_mul w.Cp),
        intervalIntegral.integral_add
          ((neutronPDF_integrable_momentum hfp i).const_mul (1 - w.Cn))
          ((neutronPDF_integrable_momentum hfsrc i).const_mul w.Cn),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
  unfold momentumIntegral
  simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change
    (nuc.Z / nuc.A) *
        ((1 - w.Cp) * momentumIntegral fp + w.Cp * momentumIntegral fsrc) +
      (nuc.N / nuc.A) *
        ((1 - w.Cn) * momentumIntegral (neutronPDF fp) +
          w.Cn * momentumIntegral (neutronPDF fsrc)) = 1
  rw [hfp.momentum, hfsrc.momentum,
      neutronPDF_momentumIntegral hfp, neutronPDF_momentumIntegral hfsrc]
  have hA : nuc.A ≠ 0 := nuc.A_ne_zero
  unfold NucleusConfig.A at hA ⊢
  field_simp [hA]
  ring

/-! ## Section 3: `pn`-Dominance (`pnSRC`), EMC–SRC Slope Law, and Exaggeration -/

/-- Exact proton–neutron SRC pair dominance: `N C_A^n = Z C_A^p`. -/
def IsPnDominant (nuc : NucleusConfig) (w : SRCWeights) : Prop :=
  nuc.N * w.Cn = nuc.Z * w.Cp

theorem pnSRC_cn_eq {nuc : NucleusConfig} {w : SRCWeights}
    (hN : nuc.N ≠ 0) (hpn : IsPnDominant nuc w) :
    w.Cn = (nuc.Z / nuc.N) * w.Cp := by
  unfold IsPnDominant at hpn
  field_simp [hN]
  linarith

/-- Under `pn`-dominance, the SRC modification couples identically to the isoscalar `p + n` sum. -/
theorem pnSRC_npdf_factorization (nuc : NucleusConfig) (w : SRCWeights)
    (fp fsrc : PartonFlavor → ℝ → ℝ) (i : PartonFlavor) (x : ℝ)
    (hpn : IsPnDominant nuc w) :
    srcNPDF nuc w fp fsrc i x =
      freeNucleusPDF nuc fp i x +
        (nuc.Z / nuc.A) * w.Cp *
          ((fsrc i x + neutronPDF fsrc i x) - (fp i x + neutronPDF fp i x)) := by
  rw [srcNPDF_eq_free_add_modification]
  have hcoef : (nuc.N / nuc.A) * w.Cn = (nuc.Z / nuc.A) * w.Cp := by
    unfold IsPnDominant at hpn
    have hA : nuc.A ≠ 0 := nuc.A_ne_zero
    field_simp [hA]
    linarith
  rw [hcoef]
  ring

/-- Isoscalar EMC structure-function ratio `R_A(x) = (1 - C) + C R_SRC(x)`. -/
def isoscalarEMCRatio (C : ℝ) (Rsrc : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - C) + C * Rsrc x

theorem isoscalarEMCRatio_sub_one (C : ℝ) (Rsrc : ℝ → ℝ) (x : ℝ) :
    isoscalarEMCRatio C Rsrc x - 1 = C * (Rsrc x - 1) := by
  unfold isoscalarEMCRatio
  ring

/-- Linear EMC–SRC slope law: `dR_A/dx = C · dR_SRC/dx`. -/
theorem isoscalarEMCRatio_hasDerivAt (C : ℝ) {Rsrc : ℝ → ℝ} {d x : ℝ}
    (h : HasDerivAt Rsrc d x) :
    HasDerivAt (isoscalarEMCRatio C Rsrc) (C * d) x := by
  unfold isoscalarEMCRatio
  exact (h.const_mul C).const_add (1 - C)

/-- Pure-SRC modification is strictly larger than the diluted nuclear ratio whenever `0 < C < 1`. -/
theorem pure_src_modification_exaggerated (C : ℝ) (Rsrc : ℝ → ℝ) (x : ℝ)
    (hC0 : 0 < C) (hC1 : C < 1) (hne : Rsrc x ≠ 1) :
    |isoscalarEMCRatio C Rsrc x - 1| < |Rsrc x - 1| := by
  rw [isoscalarEMCRatio_sub_one, abs_mul, abs_of_pos hC0]
  have hpos : 0 < |Rsrc x - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h1mC : 0 < 1 - C := sub_pos.mpr hC1
  have hprod : 0 < (1 - C) * |Rsrc x - 1| := mul_pos h1mC hpos
  linarith

/-! ## Section 4: Linearity of DGLAP Evolution and RG Invariance of `(C_A^p, C_A^n)` -/

/-- A DGLAP-like evolution operator: linear in the PDF bundle and isospin-equivariant. -/
structure LinearIsospinDGLAP where
  op : (PartonFlavor → ℝ → ℝ) → PartonFlavor → ℝ → ℝ
  map_add : ∀ g h i x, op (fun j y => g j y + h j y) i x = op g i x + op h i x
  map_smul : ∀ (a : ℝ) g i x, op (fun j y => a * g j y) i x = a * op g i x
  map_isospin : ∀ g i x, op (neutronPDF g) i x = op g (isospinSwap i) x

/-- Trivial zero evolution operator inhabiting `LinearIsospinDGLAP`. -/
def zeroDGLAP : LinearIsospinDGLAP where
  op := fun _ _ _ => 0
  map_add := by intros; ring
  map_smul := by intros; ring
  map_isospin := by intros; rfl

/-- Scale-independent SRC weights preserve the DGLAP equation for `srcNPDF`. -/
theorem srcNPDF_satisfies_dglap (K : LinearIsospinDGLAP)
    (nuc : NucleusConfig) (w : SRCWeights)
    (fp fsrc : ℝ → PartonFlavor → ℝ → ℝ) (t : ℝ) (i : PartonFlavor) (x : ℝ)
    (hfp : ∀ j, HasDerivAt (fun s => fp s j x) (K.op (fp t) j x) t)
    (hfsrc : ∀ j, HasDerivAt (fun s => fsrc s j x) (K.op (fsrc t) j x) t) :
    HasDerivAt (fun s => srcNPDF nuc w (fp s) (fsrc s) i x)
      (K.op (srcNPDF nuc w (fp t) (fsrc t)) i x) t := by
  have hp_deriv :
      HasDerivAt (fun s => (1 - w.Cp) * fp s i x + w.Cp * fsrc s i x)
        ((1 - w.Cp) * K.op (fp t) i x + w.Cp * K.op (fsrc t) i x) t :=
    ((hfp i).const_mul (1 - w.Cp)).add ((hfsrc i).const_mul w.Cp)
  have hn_deriv :
      HasDerivAt
        (fun s => (1 - w.Cn) * neutronPDF (fp s) i x + w.Cn * neutronPDF (fsrc s) i x)
        ((1 - w.Cn) * K.op (fp t) (isospinSwap i) x +
          w.Cn * K.op (fsrc t) (isospinSwap i) x) t :=
    ((hfp (isospinSwap i)).const_mul (1 - w.Cn)).add
      ((hfsrc (isospinSwap i)).const_mul w.Cn)
  have htot :=
    (hp_deriv.const_mul (nuc.Z / nuc.A)).add (hn_deriv.const_mul (nuc.N / nuc.A))
  have hKeq :
      K.op (srcNPDF nuc w (fp t) (fsrc t)) i x =
        (nuc.Z / nuc.A) * ((1 - w.Cp) * K.op (fp t) i x + w.Cp * K.op (fsrc t) i x) +
          (nuc.N / nuc.A) *
            ((1 - w.Cn) * K.op (fp t) (isospinSwap i) x +
              w.Cn * K.op (fsrc t) (isospinSwap i) x) := by
    unfold srcNPDF
    rw [K.map_add, K.map_smul, K.map_smul, K.map_add, K.map_add,
        K.map_smul, K.map_smul, K.map_smul, K.map_smul,
        K.map_isospin, K.map_isospin]
  rw [hKeq]
  exact htot

/-! ## Section 5: Kinematic Cuts, nCTEQ `A`-Dependence, and Fermi Rescaling -/

/-- Hadronic invariant mass squared `W² = Q² (1 - x) / x + M_N²` (LHCP 2024, Slide 7). -/
def disInvariantMassSq (Q2 x MN : ℝ) : ℝ :=
  Q2 * ((1 - x) / x) + MN ^ 2

/-- For fixed `Q² > 0`, `W²` decreases strictly as Bjorken `x > 0` increases. -/
theorem disInvariantMassSq_strictAnti {Q2 x₁ x₂ MN : ℝ}
    (hQ2 : 0 < Q2) (hx1 : 0 < x₁) (h12 : x₁ < x₂) :
    disInvariantMassSq Q2 x₂ MN < disInvariantMassSq Q2 x₁ MN := by
  unfold disInvariantMassSq
  have hx2 : 0 < x₂ := lt_trans hx1 h12
  have hfrac : (1 - x₂) / x₂ < (1 - x₁) / x₁ := by
    rw [div_lt_div_iff₀ hx2 hx1]
    nlinarith
  have hmul : Q2 * ((1 - x₂) / x₂) < Q2 * ((1 - x₁) / x₁) :=
    mul_lt_mul_of_pos_left hfrac hQ2
  linarith

/-- Kinematic `W² > W²_min` cut rewritten as an explicit `Q²` lower bound on `0 < x < 1`. -/
theorem disInvariantMassSq_gt_iff {Q2 x MN W2_min : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    W2_min < disInvariantMassSq Q2 x MN ↔ (x / (1 - x)) * (W2_min - MN ^ 2) < Q2 := by
  unfold disInvariantMassSq
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  constructor
  · intro h
    have hmul : W2_min - MN ^ 2 < Q2 * ((1 - x) / x) := by linarith
    have hpos : 0 < x / (1 - x) := div_pos hx0 h1mx
    have hstep : (x / (1 - x)) * (W2_min - MN ^ 2) < (x / (1 - x)) * (Q2 * ((1 - x) / x)) :=
      mul_lt_mul_of_pos_left hmul hpos
    have hsimp : (x / (1 - x)) * (Q2 * ((1 - x) / x)) = Q2 := by
      field_simp [ne_of_gt hx0, ne_of_gt h1mx]
    linarith
  · intro h
    have hpos : 0 < (1 - x) / x := div_pos h1mx hx0
    have hstep : ((1 - x) / x) * ((x / (1 - x)) * (W2_min - MN ^ 2)) < ((1 - x) / x) * Q2 :=
      mul_lt_mul_of_pos_left h hpos
    have hsimp : ((1 - x) / x) * ((x / (1 - x)) * (W2_min - MN ^ 2)) = W2_min - MN ^ 2 := by
      field_simp [ne_of_gt hx0, ne_of_gt h1mx]
    linarith

/-- Standard nCTEQ nuclear `A`-dependence `c_k(A) = p_k + a_k (1 - A^{-b_k})`. -/
def ncteqParam (pk ak bk A : ℝ) : ℝ :=
  pk + ak * (1 - A ^ (-bk))

@[simp]
theorem ncteqParam_free_proton (pk ak bk : ℝ) :
    ncteqParam pk ak bk 1 = pk := by
  simp [ncteqParam]

/-- High-`x` Fermi-motion `x`-rescaling `x'_A = x - ε x^κ log₁₀(A)` (LHCP 2024, Slide 49). -/
def fermiRescaledX (eps kappa A x : ℝ) : ℝ :=
  x - eps * (x ^ kappa) * (Real.log A / Real.log 10)

@[simp]
theorem fermiRescaledX_free_nucleon (eps kappa x : ℝ) :
    fermiRescaledX eps kappa 1 x = x := by
  simp [fermiRescaledX]

/-- For `A > 1`, `ε > 0`, and `x > 0`, Fermi rescaling shifts Bjorken `x` strictly downward. -/
theorem fermiRescaledX_lt_self {eps kappa A x : ℝ}
    (heps : 0 < eps) (hx : 0 < x) (hA : 1 < A) :
    fermiRescaledX eps kappa A x < x := by
  unfold fermiRescaledX
  have hlogA : 0 < Real.log A := Real.log_pos hA
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hpow : 0 < x ^ kappa := Real.rpow_pos_of_pos hx kappa
  have hterm : 0 < eps * (x ^ kappa) * (Real.log A / Real.log 10) :=
    mul_pos (mul_pos heps hpow) (div_pos hlogA hlog10)
  linarith

/-! ## Section 6: Concrete Polynomial PDF Witnesses & Empirical Slide Checks -/

/-- Simple polynomial free-proton PDF witness on `[0, 1]`. -/
def witnessFreeProton : PartonFlavor → ℝ → ℝ
  | .u, x => 6 * (1 - x) ^ 2
  | .ubar, _ => 0
  | .d, x => 3 * (1 - x) ^ 2
  | .dbar, _ => 0
  | .s, _ => 0
  | .sbar, _ => 0
  | .g, x => 3 * (1 - x) ^ 2

/-- Distinct polynomial SRC-proton PDF witness on `[0, 1]` with non-zero sea. -/
def witnessSRCProton : PartonFlavor → ℝ → ℝ
  | .u, x => 8 * (1 - x) ^ 3 + (1 - x)
  | .ubar, x => 1 - x
  | .d, x => 4 * (1 - x) ^ 3
  | .dbar, _ => 0
  | .s, _ => 0
  | .sbar, _ => 0
  | .g, x => (4 / 5 : ℝ) * (1 - x) ^ 2

theorem witness_pdfs_distinct : witnessSRCProton ≠ witnessFreeProton := by
  intro h
  have h0 := congrFun (congrFun h .u) 0
  norm_num [witnessSRCProton, witnessFreeProton] at h0

theorem witnessFreeProton_nonneg (i : PartonFlavor) (x : ℝ) :
    0 ≤ witnessFreeProton i x := by
  cases i <;> simp only [witnessFreeProton] <;> positivity

theorem witnessSRCProton_nonneg (i : PartonFlavor) {x : ℝ} (hx : x ≤ 1) :
    0 ≤ witnessSRCProton i x := by
  have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx
  cases i <;> simp only [witnessSRCProton] <;> positivity

private theorem sum_partonFlavor (g : PartonFlavor → ℝ) :
    (∑ i : PartonFlavor, g i) =
      g .u + g .ubar + g .d + g .dbar + g .s + g .sbar + g .g := by
  change (Finset.sum {.u, .ubar, .d, .dbar, .s, .sbar, .g} g) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
  ring

private theorem int_pow_zero_one (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ n) = 1 / ((n : ℝ) + 1) := by
  rw [integral_pow]
  norm_num

private theorem int_one_sub_sq :
    (∫ x in (0 : ℝ)..1, (1 - x) ^ 2) = 1 / 3 := by
  have heq : (fun x : ℝ => (1 - x) ^ 2) = fun x => (1 : ℝ) - 2 * x ^ 1 + x ^ 2 := by
    funext x; ring
  rw [heq,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => (1 : ℝ) - 2 * x ^ 1).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable 0 1),
      intervalIntegral.integral_sub
        (intervalIntegrable_const)
        ((by fun_prop : Continuous fun x : ℝ => 2 * x ^ 1).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      int_pow_zero_one 1, int_pow_zero_one 2]
  norm_num

private theorem int_x_one_sub_sq :
    (∫ x in (0 : ℝ)..1, x * (1 - x) ^ 2) = 1 / 12 := by
  have heq : (fun x : ℝ => x * (1 - x) ^ 2) = fun x => x ^ 1 - 2 * x ^ 2 + x ^ 3 := by
    funext x; ring
  rw [heq,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => x ^ 1 - 2 * x ^ 2).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ => x ^ 3).intervalIntegrable 0 1),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => x ^ 1).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ => 2 * x ^ 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      int_pow_zero_one 1, int_pow_zero_one 2, int_pow_zero_one 3]
  norm_num

private theorem int_one_sub_cube :
    (∫ x in (0 : ℝ)..1, (1 - x) ^ 3) = 1 / 4 := by
  have heq : (fun x : ℝ => (1 - x) ^ 3) = fun x => (1 : ℝ) - 3 * x ^ 1 + 3 * x ^ 2 - x ^ 3 := by
    funext x; ring
  rw [heq,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => (1 : ℝ) - 3 * x ^ 1 + 3 * x ^ 2).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ => x ^ 3).intervalIntegrable 0 1),
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => (1 : ℝ) - 3 * x ^ 1).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).intervalIntegrable 0 1),
      intervalIntegral.integral_sub
        intervalIntegrable_const
        ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 1).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      int_pow_zero_one 1, int_pow_zero_one 2, int_pow_zero_one 3]
  norm_num

private theorem int_x_one_sub_cube :
    (∫ x in (0 : ℝ)..1, x * (1 - x) ^ 3) = 1 / 20 := by
  have heq : (fun x : ℝ => x * (1 - x) ^ 3) =
      fun x => x ^ 1 - 3 * x ^ 2 + 3 * x ^ 3 - x ^ 4 := by
    funext x; ring
  rw [heq,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => x ^ 1 - 3 * x ^ 2 + 3 * x ^ 3).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ => x ^ 4).intervalIntegrable 0 1),
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x : ℝ => x ^ 1 - 3 * x ^ 2).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 3).intervalIntegrable 0 1),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => x ^ 1).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ => 3 * x ^ 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_pow_zero_one 1, int_pow_zero_one 2, int_pow_zero_one 3, int_pow_zero_one 4]
  norm_num

private theorem int_x_one_sub :
    (∫ x in (0 : ℝ)..1, x * (1 - x)) = 1 / 6 := by
  have heq : (fun x : ℝ => x * (1 - x)) = fun x => x ^ 1 - x ^ 2 := by
    funext x; ring
  rw [heq,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => x ^ 1).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable 0 1),
      int_pow_zero_one 1, int_pow_zero_one 2]
  norm_num

theorem witnessFreeProton_sum_rules : IsProtonSumRules witnessFreeProton where
  integrable_flavor := by
    intro i
    cases i
    · exact (by fun_prop : Continuous fun x : ℝ => 6 * (1 - x) ^ 2).intervalIntegrable 0 1
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun x : ℝ => 3 * (1 - x) ^ 2).intervalIntegrable 0 1
    · exact intervalIntegrable_const
    · exact intervalIntegrable_const
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun x : ℝ => 3 * (1 - x) ^ 2).intervalIntegrable 0 1
  integrable_momentum := by
    intro i
    cases i
    · exact (by fun_prop : Continuous fun x : ℝ => x * (6 * (1 - x) ^ 2)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * 0).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * (3 * (1 - x) ^ 2)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * 0).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * 0).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * 0).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * (3 * (1 - x) ^ 2)).intervalIntegrable 0 1
  u_valence := by
    unfold uValenceIntegral
    simp only [witnessFreeProton, sub_zero, intervalIntegral.integral_const_mul, int_one_sub_sq]
    norm_num
  d_valence := by
    unfold dValenceIntegral
    simp only [witnessFreeProton, sub_zero, intervalIntegral.integral_const_mul, int_one_sub_sq]
    norm_num
  momentum := by
    unfold momentumIntegral
    rw [sum_partonFlavor]
    simp only [witnessFreeProton, mul_zero, intervalIntegral.integral_zero]
    have hm : ∀ c : ℝ, (∫ x in (0 : ℝ)..1, x * (c * (1 - x) ^ 2)) = c * (1 / 12) := by
      intro c
      have heq : (fun x : ℝ => x * (c * (1 - x) ^ 2)) = fun x => c * (x * (1 - x) ^ 2) := by
        funext x; ring
      rw [heq, intervalIntegral.integral_const_mul, int_x_one_sub_sq]
    rw [hm 6, hm 3]
    norm_num

theorem witnessSRCProton_sum_rules : IsProtonSumRules witnessSRCProton where
  integrable_flavor := by
    intro i
    cases i
    · exact (by fun_prop : Continuous fun x : ℝ => 8 * (1 - x) ^ 3 + (1 - x)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => 1 - x).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => 4 * (1 - x) ^ 3).intervalIntegrable 0 1
    · exact intervalIntegrable_const
    · exact intervalIntegrable_const
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun x : ℝ => (4 / 5 : ℝ) * (1 - x) ^ 2).intervalIntegrable 0 1
  integrable_momentum := by
    intro i
    cases i
    · exact (by fun_prop : Continuous fun x : ℝ => x * (8 * (1 - x) ^ 3 + (1 - x))).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * (1 - x)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * (4 * (1 - x) ^ 3)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * 0).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * 0).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * 0).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun x : ℝ => x * ((4 / 5 : ℝ) * (1 - x) ^ 2)).intervalIntegrable 0 1
  u_valence := by
    unfold uValenceIntegral
    have heq : (fun x : ℝ => witnessSRCProton .u x - witnessSRCProton .ubar x) =
        fun x => 8 * (1 - x) ^ 3 := by
      funext x
      simp [witnessSRCProton]
    rw [heq, intervalIntegral.integral_const_mul, int_one_sub_cube]
    norm_num
  d_valence := by
    unfold dValenceIntegral
    simp only [witnessSRCProton, sub_zero, intervalIntegral.integral_const_mul, int_one_sub_cube]
    norm_num
  momentum := by
    unfold momentumIntegral
    rw [sum_partonFlavor]
    simp only [witnessSRCProton, mul_zero, intervalIntegral.integral_zero]
    have hu : (∫ x in (0 : ℝ)..1, x * (8 * (1 - x) ^ 3 + (1 - x))) = 8 * (1 / 20) + 1 / 6 := by
      have heq :
          (fun x : ℝ => x * (8 * (1 - x) ^ 3 + (1 - x))) =
            fun x => 8 * (x * (1 - x) ^ 3) + x * (1 - x) := by
        funext x; ring
      rw [heq, intervalIntegral.integral_add
            ((by fun_prop : Continuous fun x : ℝ => 8 * (x * (1 - x) ^ 3)).intervalIntegrable 0 1)
            ((by fun_prop : Continuous fun x : ℝ => x * (1 - x)).intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul, int_x_one_sub_cube, int_x_one_sub]
    have hd : (∫ x in (0 : ℝ)..1, x * (4 * (1 - x) ^ 3)) = 4 * (1 / 20) := by
      have heq : (fun x : ℝ => x * (4 * (1 - x) ^ 3)) = fun x => 4 * (x * (1 - x) ^ 3) := by
        funext x; ring
      rw [heq, intervalIntegral.integral_const_mul, int_x_one_sub_cube]
    have hg : (∫ x in (0 : ℝ)..1, x * ((4 / 5 : ℝ) * (1 - x) ^ 2)) = (4 / 5 : ℝ) * (1 / 12) := by
      have heq :
          (fun x : ℝ => x * ((4 / 5 : ℝ) * (1 - x) ^ 2)) =
            fun x => (4 / 5 : ℝ) * (x * (1 - x) ^ 2) := by
        funext x; ring
      rw [heq, intervalIntegral.integral_const_mul, int_x_one_sub_sq]
    rw [hu, int_x_one_sub, hd, hg]
    norm_num

/-- Slide 14 arithmetic check for `¹⁹⁷Au`: `79 × 0.256 = 20.224` vs `118 × 0.178 = 21.004`. -/
theorem au197_pn_pair_balance :
    gold197Config.Z * (256 / 1000 : ℝ) = 20.224 ∧
      gold197Config.N * (178 / 1000 : ℝ) = 21.004 ∧
      |gold197Config.Z * (256 / 1000 : ℝ) - gold197Config.N * (178 / 1000 : ℝ)| < 1 := by
  norm_num [gold197Config]

/-- Slide 14 arithmetic check for `²⁰⁸Pb`: `82 × 0.295 = 24.19` vs `126 × 0.202 = 25.452`. -/
theorem pb208_pn_pair_balance :
    lead208Config.Z * (295 / 1000 : ℝ) = 24.19 ∧
      lead208Config.N * (202 / 1000 : ℝ) = 25.452 ∧
      |lead208Config.Z * (295 / 1000 : ℝ) - lead208Config.N * (202 / 1000 : ℝ)| < 2 := by
  norm_num [lead208Config]

/-- Slide 13 reported `χ²/ndof` ordering: `baseSRC (0.80) < pnSRC (0.82) < Reference (0.85)`. -/
theorem lhcp2024_chi2_ndof_ordering :
    (0.80 : ℝ) < 0.82 ∧ (0.82 : ℝ) < 0.85 := by
  norm_num

end InfoGeometry.Nuclear.NuclearPDFShortRangeCorrelations
