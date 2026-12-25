/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ChiralBag2SCColorBreaking
import InfoGeometry.Physics.ColorSuperconductivity2SC
import InfoGeometry.Nuclear.NuclearPDFShortRangeCorrelations
import InfoGeometry.Nuclear.SRCNuclearPDF

/-!
# Synthesis Bridge: 2SC Color Superconductivity, Chiral Helical Instability & SRC nPDFs

Unifies three repository modules without duplicating their definitions:
- `InfoGeometry.Canonical.ChiralBag2SCColorBreaking` (anti-Hermitian Gell-Mann basis `gellMann1..8`,
  `su2ColorStabilizer`, `brokenIndices`, `gluonMassSqEntry`, and `diquarkEps3`),
- `InfoGeometry.Physics.ColorSuperconductivity2SC` (Hermitian `lambda2`, `diquarkOrderTensor`,
  `MixedPhaseState`, and `mixedPhase_exact_volume_fraction`),
- `InfoGeometry.Nuclear.NuclearPDFShortRangeCorrelations` (`NucleusConfig`, `SRCWeights`,
  `IsPnDominant`, and `pnSRC_npdf_factorization`).

## Main Results
1. **Carrier Alignment**: Exact identification `color3Vec = color3Preferred`,
   `gellMann2Mat = (-Complex.I) • lambda2`, and `diquarkEps3 a b = epsColor3 a b`.
2. **2SC Meissner-Mass vs. Chiral Helical Instability Dichotomy**:
   - Unbroken `su(2)_c` modes (`T ∈ su2ColorStabilizer`) have vanishing effective Meissner mass
     `meissnerMass2SC Δ T.val = 0` and suffer a helical instability (`chiralDispSq < 0`) for
     `0 < k < |κ|`.
   - Broken modes (`a ∈ brokenIndices`) with `Δ ≠ 0` have strictly positive Meissner mass
     scaling linearly in `|c|` under `Δ ↦ c * Δ`; above the threshold `|κ| < 2 * m`, both
     circular polarizations `s = ±1` are stabilized (`> 0`) for all `k : ℝ` while remaining
     strictly birefringent for `k ≠ 0, κ ≠ 0`.
3. **Nuclear Isospin Asymmetry & `pn`-Dominant SRC / 2SC Mixed-Phase Coexistence**:
   - Bounds `nuclearIsospinAsymmetry nuc = (Z - N) / A ∈ [-1, 1]` with zero asymmetry on
     `deuteronConfig`, links `IsPnDominant` to `pnSRC_npdf_factorization`, and constructs the
     exact unique mixed-phase volume fraction matching a nucleus's isospin asymmetry.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge

open Matrix
open InfoGeometry.Algebra
open InfoGeometry.Algebra.GellMann
open InfoGeometry.Canonical.ChiralBag2SCColorBreaking
open InfoGeometry.Nuclear.NuclearPDFShortRangeCorrelations

/-! ## Bridge 1: Gell-Mann ↔ 2SC Thermodynamics Carrier Alignment -/

/-- Exact identification of the two color-3 reference vectors. -/
theorem color3Vec_eq_color3Preferred :
    color3Vec = ColorSuperconductivity2SC.color3Preferred := rfl

/-- Exact phase relation between anti-Hermitian `gellMann2Mat` and Hermitian `lambda2`. -/
theorem gellMann2Mat_eq_neg_I_smul_lambda2 :
    gellMann2Mat = (-Complex.I) • ColorSuperconductivity2SC.lambda2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gellMann2Mat, gellMann2, ColorSuperconductivity2SC.lambda2]

/-- Exact entrywise identification of the antisymmetric color-3 diquark tensor. -/
theorem diquarkEps3_eq_epsColor3 (a b : Fin 3) :
    diquarkEps3 a b = ColorSuperconductivity2SC.epsColor3 a b := by
  fin_cases a <;> fin_cases b <;>
    simp [diquarkEps3, ColorSuperconductivity2SC.epsColor3]

/-- T16 explicit non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem bridge_su3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  su3_matrix_noncomm_witness

/-! ## Bridge 2: 2SC Meissner-Mass vs. Chiral Helical Instability Dichotomy -/

/-- Effective Meissner mass induced on a color matrix `T` by a diquark condensate `Δ e₃`. -/
def meissnerMass2SC (Δ : ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin 3,
    Complex.normSq ((T *ᵥ (Δ • ColorSuperconductivity2SC.color3Preferred)) i))

/-- Circular-polarization chiral dispersion squared `ω_s²(k) = k² + m² - s κ k`. -/
def chiralDispSq (k m κ s : ℝ) : ℝ :=
  k ^ 2 + m ^ 2 - s * κ * k

theorem meissnerMass2SC_nonneg (Δ : ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    0 ≤ meissnerMass2SC Δ T :=
  Real.sqrt_nonneg _

theorem meissnerMass2SC_scale_real (c : ℝ) (Δ : ℂ) (T : Matrix (Fin 3) (Fin 3) ℂ) :
    meissnerMass2SC ((c : ℂ) * Δ) T = |c| * meissnerMass2SC Δ T := by
  unfold meissnerMass2SC
  have hsum :
      (∑ i : Fin 3,
          Complex.normSq ((T *ᵥ (((c : ℂ) * Δ) • ColorSuperconductivity2SC.color3Preferred)) i)) =
        c ^ 2 * ∑ i : Fin 3,
          Complex.normSq ((T *ᵥ (Δ • ColorSuperconductivity2SC.color3Preferred)) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul :
        (T *ᵥ (((c : ℂ) * Δ) • ColorSuperconductivity2SC.color3Preferred)) i =
          (c : ℂ) * (T *ᵥ (Δ • ColorSuperconductivity2SC.color3Preferred)) i := by
      rw [mul_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hmul, Complex.normSq_mul, Complex.normSq_ofReal, sq]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem meissnerMass2SC_eq_zero_of_su2_stabilizer (Δ : ℂ)
    {T : su (Fin 3)} (hT : T ∈ su2ColorStabilizer) :
    meissnerMass2SC Δ T.val = 0 := by
  change T.val.mulVec color3Vec = 0 at hT
  rw [color3Vec_eq_color3Preferred] at hT
  unfold meissnerMass2SC
  have hv : T.val *ᵥ (Δ • ColorSuperconductivity2SC.color3Preferred) = 0 := by
    rw [Matrix.mulVec_smul, hT, smul_zero]
  simp [hv]

/-- Unbroken `su(2)_c` gluons remain massless and exhibit a chiral helical instability
for every `0 < k < |κ|`. -/
theorem unbroken_su2_helical_instability (Δ : ℂ) {T : su (Fin 3)}
    (hT : T ∈ su2ColorStabilizer) {k κ : ℝ} (hk : 0 < k) (hκ : k < |κ|) :
    meissnerMass2SC Δ T.val = 0 ∧
      ∃ s ∈ ({(1 : ℝ), -1} : Finset ℝ),
        chiralDispSq k (meissnerMass2SC Δ T.val) κ s < 0 := by
  have hm0 := meissnerMass2SC_eq_zero_of_su2_stabilizer Δ hT
  refine ⟨hm0, ?_⟩
  rw [hm0]
  rcases le_or_gt 0 κ with hκ0 | hκ0
  · refine ⟨1, by simp, ?_⟩
    unfold chiralDispSq
    rw [abs_of_nonneg hκ0] at hκ
    have hmul : k * k < κ * k := mul_lt_mul_of_pos_right hκ hk
    nlinarith
  · refine ⟨-1, by simp, ?_⟩
    unfold chiralDispSq
    rw [abs_of_neg hκ0] at hκ
    have hmul : k * k < (-κ) * k := mul_lt_mul_of_pos_right hκ hk
    nlinarith

/-- Broken Gell-Mann generators (`a ∈ brokenIndices`) acquire a strictly positive
Meissner mass proportional to `|Δ|` in the 2SC phase. -/
theorem meissnerMass2SC_broken_gellMann_pos {Δ : ℂ} (hΔ : Δ ≠ 0)
    {a : Fin 8} (ha : a ∈ brokenIndices) :
    0 < meissnerMass2SC Δ (gellMann a).val := by
  have hdiag : 0 < gluonMassSqEntry a a := by
    rw [(gluon_mass_sq_entry_diag_spectrum a a).1]
    have hnot : a ∉ unbrokenIndices := by
      intro hu
      exact Finset.disjoint_left.mp two_sc_three_plus_five_split.2.2.2.1 hu ha
    simp only [hnot, ↓reduceIte]
    split_ifs <;> norm_num
  have hsum_eq :
      (∑ i : Fin 3,
          Complex.normSq
            (((gellMann a).val *ᵥ (Δ • ColorSuperconductivity2SC.color3Preferred)) i)) =
        Complex.normSq Δ * gluonMassSqEntry a a := by
    have hnorm :
        gluonMassSqEntry a a =
          ∑ i : Fin 3, Complex.normSq (((gellMann a).val *ᵥ color3Vec) i) := by
      unfold gluonMassSqEntry dotProduct
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hnorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← color3Vec_eq_color3Preferred, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      Complex.normSq_mul]
  unfold meissnerMass2SC
  rw [hsum_eq]
  exact Real.sqrt_pos.mpr (mul_pos (Complex.normSq_pos.mpr hΔ) hdiag)

/-- Above the Meissner threshold `|κ| < 2 * m`, both circular polarizations are
strictly positive for all momenta `k` and remain strictly birefringent for `k ≠ 0, κ ≠ 0`. -/
theorem meissner_mass_stabilizes_and_splits {m κ : ℝ} (hstab : |κ| < 2 * m) :
    (∀ k : ℝ, 0 < chiralDispSq k m κ 1 ∧ 0 < chiralDispSq k m κ (-1)) ∧
      (∀ k : ℝ, k ≠ 0 → κ ≠ 0 → chiralDispSq k m κ 1 ≠ chiralDispSq k m κ (-1)) := by
  have hκ2 : κ ^ 2 < 4 * m ^ 2 := by
    have habs : 0 ≤ |κ| := abs_nonneg κ
    have h1 : |κ| ^ 2 < (2 * m) ^ 2 := by
      have hm : 0 < 2 * m := lt_of_le_of_lt habs hstab
      nlinarith
    rw [sq_abs] at h1
    linarith
  refine ⟨fun k => ⟨?_, ?_⟩, fun k hk hκ heq => ?_⟩
  · have hid : chiralDispSq k m κ 1 = (k - κ / 2) ^ 2 + (m ^ 2 - κ ^ 2 / 4) := by
      unfold chiralDispSq; ring
    rw [hid]
    linarith [sq_nonneg (k - κ / 2)]
  · have hid : chiralDispSq k m κ (-1) = (k + κ / 2) ^ 2 + (m ^ 2 - κ ^ 2 / 4) := by
      unfold chiralDispSq; ring
    rw [hid]
    linarith [sq_nonneg (k + κ / 2)]
  · unfold chiralDispSq at heq
    have h0 : 2 * κ * k = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (by norm_num) hκ) hk h0

/-! ## Bridge 3: Nuclear Isospin Asymmetry, `pnSRC`, and 2SC Mixed-Phase Coexistence -/

/-- Normalized proton–neutron isospin asymmetry `(Z - N) / A` of a nucleus. -/
def nuclearIsospinAsymmetry (nuc : NucleusConfig) : ℝ :=
  (nuc.Z - nuc.N) / nuc.A

theorem nuclearIsospinAsymmetry_deuteron :
    nuclearIsospinAsymmetry deuteronConfig = 0 := by
  norm_num [nuclearIsospinAsymmetry, deuteronConfig, NucleusConfig.A]

theorem nuclearIsospinAsymmetry_mem_Icc (nuc : NucleusConfig) :
    -1 ≤ nuclearIsospinAsymmetry nuc ∧ nuclearIsospinAsymmetry nuc ≤ 1 := by
  unfold nuclearIsospinAsymmetry NucleusConfig.A
  have hA : 0 < nuc.Z + nuc.N := nuc.hA
  have hZ := nuc.hZ
  have hN := nuc.hN
  constructor
  · rw [le_div_iff₀ hA]; linarith
  · rw [div_le_iff₀ hA]; linarith

/-- Under `pn`-dominance, both `srcNPDF` factorization and exact mixed-phase volume-fraction
matching hold whenever the nucleus's asymmetry lies between the 2SC and normal-phase ratios. -/
theorem pnSRC_and_mixedPhase_coexistence (nuc : NucleusConfig) (w : SRCWeights)
    (fp fsrc : PartonFlavor → ℝ → ℝ) (i : PartonFlavor) (x : ℝ)
    (hpn : IsPnDominant nuc w)
    {nBS nIS nBN nIN : ℝ} (hnBS : 0 < nBS) (hnBN : 0 < nBN)
    (hlt : nIS / nBS < nIN / nBN)
    (hr1 : nIS / nBS ≤ nuclearIsospinAsymmetry nuc)
    (hr2 : nuclearIsospinAsymmetry nuc ≤ nIN / nBN) :
    srcNPDF nuc w fp fsrc i x =
        freeNucleusPDF nuc fp i x +
          (nuc.Z / nuc.A) * w.Cp *
            ((fsrc i x + neutronPDF fsrc i x) - (fp i x + neutronPDF fp i x)) ∧
      ∃! χ : ℝ, 0 ≤ χ ∧ χ ≤ 1 ∧
        ((1 - χ) * nIS + χ * nIN) / ((1 - χ) * nBS + χ * nBN) =
          nuclearIsospinAsymmetry nuc :=
  ⟨pnSRC_npdf_factorization nuc w fp fsrc i x hpn,
    ColorSuperconductivity2SC.mixedPhase_exact_volume_fraction hnBS hnBN hlt hr1 hr2⟩

/-- Concrete 0-argument mixed-phase state inhabiting `ColorSuperconductivity2SC.MixedPhaseState`
matching the isospin asymmetry of `lead208Config`. -/
def witnessColor2SCAndSRCState : ColorSuperconductivity2SC.MixedPhaseState where
  nBS := 1
  nIS := -1
  nBN := 1
  nIN := 1
  χ := (1 + nuclearIsospinAsymmetry lead208Config) / 2
  hnBS := by norm_num
  hnBN := by norm_num
  hχ0 := by
    have h := (nuclearIsospinAsymmetry_mem_Icc lead208Config).1
    linarith
  hχ1 := by
    have h := (nuclearIsospinAsymmetry_mem_Icc lead208Config).2
    linarith

theorem witnessColor2SCAndSRCState_asymmetry :
    witnessColor2SCAndSRCState.nI / witnessColor2SCAndSRCState.nB =
      nuclearIsospinAsymmetry lead208Config := by
  unfold ColorSuperconductivity2SC.MixedPhaseState.nI
    ColorSuperconductivity2SC.MixedPhaseState.nB witnessColor2SCAndSRCState
  ring

/-! ## Bridge 4: Unification with `SRCNuclearPDF` -/

/-- Exact equivalence between the inductive `PartonFlavor` carrier and `SRCNuclearPDF`'s
`Fin 7` parton channel carrier. -/
def src_parton_flavor_equiv : PartonFlavor ≃ SRCNuclearPDF.PartonFlavor where
  toFun
    | .u => 0
    | .ubar => 1
    | .d => 2
    | .dbar => 3
    | .s => 4
    | .sbar => 5
    | .g => 6
  invFun
    | 0 => .u
    | 1 => .ubar
    | 2 => .d
    | 3 => .dbar
    | 4 => .s
    | 5 => .sbar
    | 6 => .g
  left_inv := by
    intro i
    cases i <;> rfl
  right_inv := by
    intro j
    fin_cases j <;> rfl

/-- `src_parton_flavor_equiv` intertwines `isospinSwap` with `SRCNuclearPDF.isospinFlavor`. -/
theorem src_parton_flavor_equiv_isospin_swap (i : PartonFlavor) :
    src_parton_flavor_equiv (isospinSwap i) =
      SRCNuclearPDF.isospinFlavor (src_parton_flavor_equiv i) := by
  cases i <;> rfl

/-- Exact pointwise identification between `SRCNuclearPDF.phenomenologicalSRCNuclearPDF` and
`srcNPDF` under `src_parton_flavor_equiv`. -/
theorem phenomenological_src_nuclear_pdf_eq_src_npdf (nuc : NucleusConfig) (w : SRCWeights)
    (fp fpSRC : SRCNuclearPDF.PartonFlavor → ℝ → ℝ) (i : PartonFlavor) (x : ℝ) :
    SRCNuclearPDF.phenomenologicalSRCNuclearPDF nuc.Z nuc.N nuc.A w.Cp w.Cn fp fpSRC
        (SRCNuclearPDF.isospinSwap fp) (SRCNuclearPDF.isospinSwap fpSRC)
        (src_parton_flavor_equiv i) x =
      srcNPDF nuc w (fun j y => fp (src_parton_flavor_equiv j) y)
        (fun j y => fpSRC (src_parton_flavor_equiv j) y) i x := by
  dsimp only [SRCNuclearPDF.phenomenologicalSRCNuclearPDF, SRCNuclearPDF.boundNucleonPDF,
    SRCNuclearPDF.isospinSwap, srcNPDF, neutronPDF]
  rw [← src_parton_flavor_equiv_isospin_swap i]

/-- Convert `SRCNuclearPDF.SRCPairCounts` into a `NucleusConfig`. -/
def src_pair_counts_to_nucleus_config (P : SRCNuclearPDF.SRCPairCounts) : NucleusConfig where
  Z := P.Z
  N := P.N
  hZ := P.hZ.le
  hN := P.hN.le
  hA := add_pos P.hZ P.hN

/-- Extract `SRCWeights` `(C_A^p, C_A^n)` from `SRCNuclearPDF.SRCPairCounts`. -/
def src_pair_counts_to_weights (P : SRCNuclearPDF.SRCPairCounts) : SRCWeights :=
  ⟨P.Cp, P.Cn⟩

/-- Vanishing `pp` and `nn` pair counts imply `IsPnDominant`. -/
theorem src_pair_counts_is_pn_dominant (P : SRCNuclearPDF.SRCPairCounts)
    (hpp : P.Npp = 0) (hnn : P.Nnn = 0) :
    IsPnDominant (src_pair_counts_to_nucleus_config P) (src_pair_counts_to_weights P) := by
  have h := SRCNuclearPDF.pn_dominance_yields_ratio P hpp hnn
  unfold IsPnDominant src_pair_counts_to_nucleus_config src_pair_counts_to_weights
  exact h.2.1.trans h.1.symm

/-- Under `pn`-dominance, the unpaired nucleon excess equals `-A * nuclearIsospinAsymmetry`. -/
theorem src_unpaired_excess_eq_neg_mass_mul_asymmetry (P : SRCNuclearPDF.SRCPairCounts)
    (hpp : P.Npp = 0) (hnn : P.Nnn = 0) :
    P.N * (1 - P.Cn) - P.Z * (1 - P.Cp) =
      -(src_pair_counts_to_nucleus_config P).A *
        nuclearIsospinAsymmetry (src_pair_counts_to_nucleus_config P) := by
  rw [SRCNuclearPDF.src_unpaired_isospin_excess P hpp hnn]
  unfold nuclearIsospinAsymmetry src_pair_counts_to_nucleus_config NucleusConfig.A
  have hA : P.Z + P.N ≠ 0 := (add_pos P.hZ P.hN).ne'
  field_simp [hA]
  ring

/-- Coexistence of `pn`-dominant SRC pairs and exact 2SC mixed-phase volume-fraction matching
from `SRCNuclearPDF.SRCPairCounts`. -/
theorem src_pair_counts_pn_src_and_mixed_phase_coexistence (P : SRCNuclearPDF.SRCPairCounts)
    (hpp : P.Npp = 0) (hnn : P.Nnn = 0)
    {nBS nIS nBN nIN : ℝ} (hnBS : 0 < nBS) (hnBN : 0 < nBN)
    (hlt : nIS / nBS < nIN / nBN)
    (hr1 : nIS / nBS ≤ nuclearIsospinAsymmetry (src_pair_counts_to_nucleus_config P))
    (hr2 : nuclearIsospinAsymmetry (src_pair_counts_to_nucleus_config P) ≤ nIN / nBN) :
    IsPnDominant (src_pair_counts_to_nucleus_config P) (src_pair_counts_to_weights P) ∧
      ∃! χ : ℝ, 0 ≤ χ ∧ χ ≤ 1 ∧
        ((1 - χ) * nIS + χ * nIN) / ((1 - χ) * nBS + χ * nBN) =
          nuclearIsospinAsymmetry (src_pair_counts_to_nucleus_config P) :=
  ⟨src_pair_counts_is_pn_dominant P hpp hnn,
    ColorSuperconductivity2SC.mixedPhase_exact_volume_fraction hnBS hnBN hlt hr1 hr2⟩

end InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge
