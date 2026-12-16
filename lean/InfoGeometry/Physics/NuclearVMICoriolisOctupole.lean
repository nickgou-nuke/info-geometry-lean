/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# VMI Variational Cubic, 2x2 Coriolis Mixing, Level Repulsion, and Alaga Branching Ratios

This module formalizes the exact variational, spectral, and angular-momentum mathematics of the
VMI + Coriolis-coupled inverting octupole rotor model (e.g. for `⁶⁴Ge` α–`⁵⁶Ni`–α bands):

1. **Variable Moment of Inertia (VMI) Variational Principle & Equilibrium Cubic**:
   - Variational energy `vmiEnergy J0 C s I = s / (2 * I) + (C / 2) * (I - J0)^2`, scalar
     derivative `hasDerivAt_vmiEnergy`, equivalence to Mariscotti's cubic
     `vmiEnergy_deriv_eq_zero_iff`, and dimensionless softness law `vmiCubic_softness_ratio`.
   - Existence and uniqueness of a positive root (`existsUnique_vmiCubic_root`) lying in `[J0, ∞)`,
     strict global minimality via exact sum-of-squares decomposition (`vmiEnergy_sub_eq_of_root`,
     `vmiEnergy_gt_of_ne_root`), and strict monotonicity in spin `s` (`vmiCubic_root_strictMono`).
   - **Self-consistent octupole VMI minimization** (`octVmiEnergy`, `octVmiCubic`,
     `existsUnique_octVmiCubic_root`) with cluster increment `dJ > 0`, proving that cluster
     inertia strictly reduces core stretching (`octVmiCubic_root_lt_core`).

2. **Symmetric Bent `A - B - A` Cluster Inertia Tensor (`α - ⁵⁶Ni - α`)**:
   - Center-of-mass shift `clusterYCM`, closed-form reduced-mass in-plane moment
     `clusterI2_raw_eq`, `mB = 14 mA` specializations (`clusterYCM_alpha_Ni56`,
     `clusterI2_alpha_Ni56`), and planar perpendicular-axis ordering `clusterI3_ge_clusterI1`.

3. **Exact 2x2 Coriolis Doublet Diagonalization, Level Repulsion, and Mixing-Angle Bounds**:
   - Real symmetric 2x2 Coriolis matrix `coriolisMatrix E0 E1 V = !![E0, -V; -V, E1]`,
     eigenvalues `eigLow`, `eigHigh`, trace/determinant identities, and exact level splitting
     `coriolis_level_splitting : eigHigh - eigLow = Real.sqrt ((E0 - E1)^2 + 4 * V^2)`.
   - **Level repulsion**: `eigLow ≤ min E0 E1`, `max E0 E1 ≤ eigHigh`,
     `|E0 - E1| ≤ eigHigh - eigLow` (`<` when `V ≠ 0`), and `2 * |V| ≤ eigHigh - eigLow`.
   - **Exact eigenvectors, orthogonality & mixing-angle decay** (`coriolisMatrix_mulVec_eigLow`,
     `coriolis_eigenvector_low_unnorm`, `coriolis_eigenvector_high`,
     `coriolis_eigenvectors_orthogonal`, `four_mul_mixWeight0_mul_mixWeight1`) plus
     **asymptotic maximal-mixing deviation bound** (`abs_mixWeight0_sub_half_le`,
     `abs_mixWeight0_sub_half_spin_le`).

4. **Exact Alaga-Rule B(E1) and B(M2) Branching Ratios & `K`-Selection (`J_i = 3⁻`)**:
   - Exact squared Clebsch–Gordan Alaga factors (`3/7`, `4/7`, `2/7`, `3/14`, `1/21` for `E1`;
     `0`, `0`, `1/14`, `1/7`, `5/14`, `3/14` for `M2`), proving K-forbiddenness of `3⁻(K=0) → 2⁺(K=2)`
     for `E1`, exact `K`-pure `4⁺₁/2⁺₁` `B(E1)` ratios `4/3` (`K=0`) and `3/4` (`K=1`), and exact
     vanishing of `K=0 → 0` `M2` leaving a universal mixing-independent ratio `B(M2; 4⁺₁/2⁺₁) = 5/2`.
   - Multipole phase-space scaling (`multipoleRate`, `e1_branching_ratio`, `m2_branching_ratio`) and
     axial `K`-selection admissibility (`kAllowed`, `e1_k0_to_k2_forbidden`, `e1_k1_to_k2_allowed`).
-/

namespace InfoGeometry.Physics.NuclearVMICoriolisOctupole

noncomputable section

section VMIModel

/-- Ground-state VMI variational energy `E(I) = s / (2 I) + (C / 2) (I - J₀)²`, where `s = J(J+1)`. -/
def vmiEnergy (J0 C s I : ℝ) : ℝ :=
  s / (2 * I) + (C / 2) * (I - J0) ^ 2

/-- Stationarity cubic `2 C I³ - 2 C J₀ I² - s = 0` of the VMI energy. -/
def vmiCubic (J0 C s I : ℝ) : ℝ :=
  2 * C * I ^ 3 - 2 * C * J0 * I ^ 2 - s

lemma vmiCubic_factor (J0 C s I : ℝ) :
    vmiCubic J0 C s I = 2 * C * I ^ 2 * (I - J0) - s := by
  unfold vmiCubic
  ring

lemma vmiCubic_strictMonoOn {J0 C s : ℝ} (hJ0 : 0 ≤ J0) (hC : 0 < C) :
    StrictMonoOn (vmiCubic J0 C s) (Set.Ici J0) := by
  intro I₁ hI₁ I₂ hI₂ hlt
  have h1 : J0 ≤ I₁ := hI₁
  have h2 : J0 < I₂ := lt_of_le_of_lt h1 hlt
  have hI1_nonneg : 0 ≤ I₁ := le_trans hJ0 h1
  have hdiff : vmiCubic J0 C s I₂ - vmiCubic J0 C s I₁ =
      2 * C * (I₂ - I₁) * (I₂ * (I₂ - J0) + I₁ * (I₂ - J0) + I₁ ^ 2) := by
    unfold vmiCubic
    ring
  have hpos_factor : 0 < I₂ * (I₂ - J0) + I₁ * (I₂ - J0) + I₁ ^ 2 := by
    have hI2_pos : 0 < I₂ := lt_of_le_of_lt hI1_nonneg hlt
    have hsub_pos : 0 < I₂ - J0 := sub_pos.mpr h2
    have hterm1 : 0 < I₂ * (I₂ - J0) := mul_pos hI2_pos hsub_pos
    have hterm2 : 0 ≤ I₁ * (I₂ - J0) := mul_nonneg hI1_nonneg (le_of_lt hsub_pos)
    have hterm3 : 0 ≤ I₁ ^ 2 := sq_nonneg I₁
    linarith
  have hpos : 0 < 2 * C * (I₂ - I₁) * (I₂ * (I₂ - J0) + I₁ * (I₂ - J0) + I₁ ^ 2) :=
    mul_pos (mul_pos (by positivity) (sub_pos.mpr hlt)) hpos_factor
  linarith

lemma vmiCubic_neg_of_lt_J0 {J0 C s I : ℝ} (hC : 0 < C) (hs : 0 ≤ s)
    (hI_pos : 0 < I) (hI_lt : I < J0) :
    vmiCubic J0 C s I < 0 := by
  rw [vmiCubic_factor]
  have hterm : 2 * C * I ^ 2 * (I - J0) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by positivity) (sq_pos_of_pos hI_pos)) (sub_neg.mpr hI_lt)
  linarith

/-- Any positive root of `vmiCubic` satisfies `J₀ ≤ I` when `C > 0` and `s ≥ 0`. -/
theorem vmiCubic_root_ge_J0 {J0 C s I : ℝ} (hC : 0 < C) (hs : 0 ≤ s)
    (hI_pos : 0 < I) (hroot : vmiCubic J0 C s I = 0) : J0 ≤ I := by
  by_contra hlt
  push Not at hlt
  exact absurd hroot (ne_of_lt (vmiCubic_neg_of_lt_J0 hC hs hI_pos hlt))

/-- **Existence and uniqueness of the VMI equilibrium inertia**: for any `J₀ > 0`, `C > 0`,
and `s ≥ 0`, there is a unique positive solution `I > 0` to `2 C I³ - 2 C J₀ I² - s = 0`,
and it satisfies `J₀ ≤ I`. -/
theorem existsUnique_vmiCubic_root {J0 C s : ℝ} (hJ0 : 0 < J0) (hC : 0 < C) (hs : 0 ≤ s) :
    ∃! I : ℝ, 0 < I ∧ vmiCubic J0 C s I = 0 := by
  let R : ℝ := J0 + s / (2 * C * J0 ^ 2) + 1
  have hJR : J0 ≤ R := by
    have hdiv : 0 ≤ s / (2 * C * J0 ^ 2) := div_nonneg hs (by positivity)
    dsimp only [R]
    linarith
  have hcont : ContinuousOn (vmiCubic J0 C s) (Set.Icc J0 R) := by
    unfold vmiCubic
    fun_prop
  have hfa : vmiCubic J0 C s J0 ≤ 0 := by
    rw [vmiCubic_factor, sub_self, mul_zero, zero_sub]
    linarith
  have hfb : 0 ≤ vmiCubic J0 C s R := by
    rw [vmiCubic_factor]
    have hR_ge : J0 ^ 2 ≤ R ^ 2 := by
      have : 0 ≤ J0 := le_of_lt hJ0
      nlinarith
    have hR_sub : R - J0 = s / (2 * C * J0 ^ 2) + 1 := by
      dsimp only [R]; ring
    have hstep1 : 2 * C * J0 ^ 2 * (R - J0) ≤ 2 * C * R ^ 2 * (R - J0) := by
      have hsub_nonneg : 0 ≤ R - J0 := sub_nonneg.mpr hJR
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR_ge (by positivity)) hsub_nonneg
    have hstep2 : 2 * C * J0 ^ 2 * (R - J0) = s + 2 * C * J0 ^ 2 := by
      rw [hR_sub, mul_add, mul_one]
      have hden : 2 * C * J0 ^ 2 ≠ 0 := by positivity
      field_simp [hden]
    have hc_pos : 0 ≤ 2 * C * J0 ^ 2 := by positivity
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (vmiCubic J0 C s J0) (vmiCubic J0 C s R) := ⟨hfa, hfb⟩
  obtain ⟨I, hI_mem, hI_root⟩ := intermediate_value_Icc hJR hcont h0_mem
  have hI_pos : 0 < I := lt_of_lt_of_le hJ0 hI_mem.1
  refine ⟨I, ⟨hI_pos, hI_root⟩, ?_⟩
  intro I' ⟨hI'_pos, hI'_root⟩
  have hI'_ge : J0 ≤ I' := vmiCubic_root_ge_J0 hC hs hI'_pos hI'_root
  exact (vmiCubic_strictMonoOn (le_of_lt hJ0) hC).injOn hI'_ge hI_mem.1 (hI'_root.trans hI_root.symm)

/-- **Exact sum-of-squares energy difference identity** around the VMI cubic root `I₀`:
`E(I) - E(I₀) = (C / (2 I)) * (I - I₀)² * (I + 2 I₀ - 2 J₀)`. -/
theorem vmiEnergy_sub_eq_of_root {J0 C s I₀ I : ℝ}
    (_hI₀ : I₀ ≠ 0) (hI : I ≠ 0) (hroot : vmiCubic J0 C s I₀ = 0) :
    vmiEnergy J0 C s I - vmiEnergy J0 C s I₀ =
      (C / (2 * I)) * (I - I₀) ^ 2 * (I + 2 * I₀ - 2 * J0) := by
  have hs_eq : s = 2 * C * I₀ ^ 2 * (I₀ - J0) := by
    rw [vmiCubic_factor] at hroot
    linarith
  unfold vmiEnergy
  rw [hs_eq]
  field_simp [hI]
  ring

/-- **Strict global minimality**: the unique positive root `I₀` of `vmiCubic` strictly minimizes
`vmiEnergy` over all `I > 0`. -/
theorem vmiEnergy_gt_of_ne_root {J0 C s I₀ I : ℝ}
    (hC : 0 < C) (hs : 0 ≤ s) (hI₀_pos : 0 < I₀) (hroot : vmiCubic J0 C s I₀ = 0)
    (hI_pos : 0 < I) (hne : I ≠ I₀) :
    vmiEnergy J0 C s I₀ < vmiEnergy J0 C s I := by
  have hI₀_ge : J0 ≤ I₀ := vmiCubic_root_ge_J0 hC hs hI₀_pos hroot
  rw [← sub_pos, vmiEnergy_sub_eq_of_root (ne_of_gt hI₀_pos) (ne_of_gt hI_pos) hroot]
  have hpos1 : 0 < C / (2 * I) := div_pos hC (by positivity)
  have hpos2 : 0 < (I - I₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hpos3 : 0 < I + 2 * I₀ - 2 * J0 := by linarith
  exact mul_pos (mul_pos hpos1 hpos2) hpos3

/-- **Monotonicity of effective VMI inertia with spin**: larger angular momentum `s₁ < s₂`
strictly increases the equilibrium moment of inertia `I₁ < I₂`. -/
theorem vmiCubic_root_strictMono {J0 C s₁ s₂ I₁ I₂ : ℝ}
    (hJ0 : 0 ≤ J0) (hC : 0 < C) (hs₁ : 0 ≤ s₁) (hI₁_pos : 0 < I₁) (hI₂_pos : 0 < I₂)
    (hroot₁ : vmiCubic J0 C s₁ I₁ = 0) (hroot₂ : vmiCubic J0 C s₂ I₂ = 0) (hs_lt : s₁ < s₂) :
    I₁ < I₂ := by
  have hs₂ : 0 ≤ s₂ := le_trans hs₁ (le_of_lt hs_lt)
  have hge₁ : J0 ≤ I₁ := vmiCubic_root_ge_J0 hC hs₁ hI₁_pos hroot₁
  have hge₂ : J0 ≤ I₂ := vmiCubic_root_ge_J0 hC hs₂ hI₂_pos hroot₂
  have hcubic_lt : vmiCubic J0 C s₂ I₁ < vmiCubic J0 C s₂ I₂ := by
    rw [hroot₂]
    have hdiff : vmiCubic J0 C s₂ I₁ = vmiCubic J0 C s₁ I₁ - (s₂ - s₁) := by
      unfold vmiCubic; ring
    rw [hdiff, hroot₁]
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hcubic_lt
    exact lt_irrefl _ hcubic_lt
  · have := (vmiCubic_strictMonoOn (s := s₂) hJ0 hC) hge₂ hge₁ hlt
    linarith

section SelfConsistentOctupoleVMI

/-- Self-consistent octupole VMI energy minimizing over the core inertia `I` with fixed
cluster moment increment `dJ`: `s / (2 (I + dJ)) + (C / 2) (I - J₀)²`. -/
def octVmiEnergy (J0 C dJ s I : ℝ) : ℝ :=
  s / (2 * (I + dJ)) + (C / 2) * (I - J0) ^ 2

/-- Stationarity cubic `2 C (I - J₀) (I + dJ)² - s = 0` of the self-consistent octupole VMI model. -/
def octVmiCubic (J0 C dJ s I : ℝ) : ℝ :=
  2 * C * (I - J0) * (I + dJ) ^ 2 - s

lemma octVmiCubic_strictMonoOn {J0 C dJ s : ℝ} (hJ0 : 0 < J0) (hC : 0 < C) (hdJ : 0 ≤ dJ) :
    StrictMonoOn (octVmiCubic J0 C dJ s) (Set.Ici J0) := by
  intro I₁ hI₁ I₂ hI₂ hlt
  have h1 : 0 ≤ I₁ - J0 := sub_nonneg.mpr hI₁
  have h2 : 0 < I₂ - J0 := sub_pos.mpr (lt_of_le_of_lt hI₁ hlt)
  have h1_tot : 0 < I₁ + dJ := by
    have : J0 ≤ I₁ := hI₁
    linarith
  have h2_tot : 0 < I₂ + dJ := by linarith
  have hstep : (I₁ - J0) * (I₁ + dJ) ^ 2 < (I₂ - J0) * (I₂ + dJ) ^ 2 := by
    calc (I₁ - J0) * (I₁ + dJ) ^ 2
        ≤ (I₁ - J0) * (I₂ + dJ) ^ 2 := by gcongr
      _ < (I₂ - J0) * (I₂ + dJ) ^ 2 := by gcongr
  unfold octVmiCubic
  nlinarith

theorem octVmiCubic_root_ge_J0 {J0 C dJ s I : ℝ} (hC : 0 < C) (hdJ : 0 ≤ dJ) (hs : 0 ≤ s)
    (hI_pos : 0 < I) (hroot : octVmiCubic J0 C dJ s I = 0) : J0 ≤ I := by
  by_contra hlt
  push Not at hlt
  have htot_nonneg : 0 ≤ (I + dJ) ^ 2 := sq_nonneg _
  have h1 : 2 * C * (I - J0) * (I + dJ) ^ 2 ≤ 0 := by
    have hmul : 2 * C * (I - J0) ≤ 0 := by
      have : I - J0 ≤ 0 := le_of_lt (sub_neg.mpr hlt)
      nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg hmul htot_nonneg
  have hneg : octVmiCubic J0 C dJ s I ≤ 0 := by
    unfold octVmiCubic; linarith
  rcases eq_or_lt_of_le hneg with heq | hstrict
  · have hsum_pos : 0 < I + dJ := by linarith
    have hstrict2 : 2 * C * (I - J0) * (I + dJ) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt))
        (sq_pos_of_pos hsum_pos)
    unfold octVmiCubic at hroot
    linarith
  · exact absurd hroot (ne_of_lt hstrict)

/-- **Existence and uniqueness of the self-consistent octupole VMI core inertia**. -/
theorem existsUnique_octVmiCubic_root {J0 C dJ s : ℝ}
    (hJ0 : 0 < J0) (hC : 0 < C) (hdJ : 0 ≤ dJ) (hs : 0 ≤ s) :
    ∃! I : ℝ, 0 < I ∧ octVmiCubic J0 C dJ s I = 0 := by
  let R : ℝ := J0 + s / (2 * C * J0 ^ 2) + 1
  have hJR : J0 ≤ R := by
    have hdiv : 0 ≤ s / (2 * C * J0 ^ 2) := div_nonneg hs (by positivity)
    dsimp only [R]; linarith
  have hcont : ContinuousOn (octVmiCubic J0 C dJ s) (Set.Icc J0 R) := by
    unfold octVmiCubic
    fun_prop
  have hfa : octVmiCubic J0 C dJ s J0 ≤ 0 := by
    unfold octVmiCubic
    rw [sub_self, mul_zero, zero_mul, zero_sub]
    linarith
  have hfb : 0 ≤ octVmiCubic J0 C dJ s R := by
    unfold octVmiCubic
    have hJR_sq : J0 ^ 2 ≤ (R + dJ) ^ 2 := by
      have : 0 ≤ J0 := le_of_lt hJ0
      nlinarith
    have hR_sub : R - J0 = s / (2 * C * J0 ^ 2) + 1 := by
      dsimp only [R]; ring
    have hstep1 : 2 * C * J0 ^ 2 * (R - J0) ≤ 2 * C * (R - J0) * (R + dJ) ^ 2 := by
      have hsub_nonneg : 0 ≤ R - J0 := sub_nonneg.mpr hJR
      calc 2 * C * J0 ^ 2 * (R - J0)
          = 2 * C * (R - J0) * J0 ^ 2 := by ring
        _ ≤ 2 * C * (R - J0) * (R + dJ) ^ 2 :=
            mul_le_mul_of_nonneg_left hJR_sq (mul_nonneg (by positivity) hsub_nonneg)
    have hstep2 : 2 * C * J0 ^ 2 * (R - J0) = s + 2 * C * J0 ^ 2 := by
      rw [hR_sub, mul_add, mul_one]
      have hden : 2 * C * J0 ^ 2 ≠ 0 := by positivity
      field_simp [hden]
    have hc_pos : 0 ≤ 2 * C * J0 ^ 2 := by positivity
    linarith
  obtain ⟨I, hI_mem, hI_root⟩ := intermediate_value_Icc hJR hcont ⟨hfa, hfb⟩
  have hI_pos : 0 < I := lt_of_lt_of_le hJ0 hI_mem.1
  refine ⟨I, ⟨hI_pos, hI_root⟩, ?_⟩
  intro I' ⟨hI'_pos, hI'_root⟩
  have hI'_ge : J0 ≤ I' := octVmiCubic_root_ge_J0 hC hdJ hs hI'_pos hI'_root
  exact (octVmiCubic_strictMonoOn hJ0 hC hdJ).injOn hI'_ge hI_mem.1 (hI'_root.trans hI_root.symm)

/-- **Cluster-suppression of core stretching**: when `dJ > 0` and `s > 0`, self-consistent
minimization yields strictly smaller core stretching `I_oct < I_core` than the bare `0⁺` VMI core. -/
theorem octVmiCubic_root_lt_core {J0 C dJ s I_oct I_core : ℝ}
    (hJ0 : 0 < J0) (hC : 0 < C) (hdJ : 0 < dJ) (hs : 0 < s)
    (hIo_pos : 0 < I_oct) (hIc_pos : 0 < I_core)
    (hroot_o : octVmiCubic J0 C dJ s I_oct = 0)
    (hroot_c : vmiCubic J0 C s I_core = 0) :
    I_oct < I_core := by
  have hge_o : J0 ≤ I_oct := octVmiCubic_root_ge_J0 hC (le_of_lt hdJ) (le_of_lt hs) hIo_pos hroot_o
  have hge_c : J0 ≤ I_core := vmiCubic_root_ge_J0 hC (le_of_lt hs) hIc_pos hroot_c
  have hgt_c : J0 < I_core := by
    rcases eq_or_lt_of_le hge_c with heq | hlt
    · rw [← heq, vmiCubic_factor, sub_self, mul_zero, zero_sub] at hroot_c
      linarith
    · exact hlt
  have hpos_diff : 0 < octVmiCubic J0 C dJ s I_core := by
    have hs_eq : s = 2 * C * I_core ^ 2 * (I_core - J0) := by
      rw [vmiCubic_factor] at hroot_c; linarith
    have hid : octVmiCubic J0 C dJ s I_core =
        2 * C * (I_core - J0) * dJ * (2 * I_core + dJ) := by
      unfold octVmiCubic
      rw [hs_eq]
      ring
    rw [hid]
    have hIc_diff : 0 < I_core - J0 := sub_pos.mpr hgt_c
    have hsum : 0 < 2 * I_core + dJ := by linarith
    positivity
  have hlt_cub : octVmiCubic J0 C dJ s I_oct < octVmiCubic J0 C dJ s I_core := by
    rw [hroot_o]; exact hpos_diff
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hlt_cub; exact lt_irrefl _ hlt_cub
  · have := (octVmiCubic_strictMonoOn (s := s) hJ0 hC (le_of_lt hdJ)) hge_c hge_o hlt
    linarith

end SelfConsistentOctupoleVMI

/-- VMI softness parameter `σ = 1 / (2 C J₀³)`. -/
def vmiSoftness (J0 C : ℝ) : ℝ :=
  1 / (2 * C * J0 ^ 3)

/-- Exact Fréchet/scalar derivative of `vmiEnergy J0 C s` with respect to effective inertia `I`. -/
theorem hasDerivAt_vmiEnergy (J0 C s I : ℝ) (hI : I ≠ 0) :
    HasDerivAt (fun x => vmiEnergy J0 C s x)
      (-s / (2 * I ^ 2) + C * (I - J0)) I := by
  have h1 : HasDerivAt (fun x : ℝ => (s / 2) * x⁻¹) ((s / 2) * (-(I ^ 2)⁻¹)) I :=
    (hasDerivAt_inv hI).const_mul (s / 2)
  have h2 : HasDerivAt (fun x : ℝ => (C / 2) * (x - J0) ^ 2)
      ((C / 2) * (((2 : ℕ) : ℝ) * (I - J0) ^ (2 - 1) * 1)) I :=
    (((hasDerivAt_id I).sub_const J0).pow 2).const_mul (C / 2)
  have hfun : (fun x : ℝ => vmiEnergy J0 C s x) =
      fun x : ℝ => (s / 2) * x⁻¹ + (C / 2) * (x - J0) ^ 2 := by
    ext x
    unfold vmiEnergy
    ring
  have hsum : HasDerivAt (fun x : ℝ => (s / 2) * x⁻¹ + (C / 2) * (x - J0) ^ 2)
      (-s / (2 * I ^ 2) + C * (I - J0)) I := by
    convert h1.add h2 using 1
    field_simp [hI]
    ring
  simpa only [hfun] using hsum

/-- Derivative vanishing of `vmiEnergy` is equivalent to Mariscotti's equilibrium cubic `vmiCubic = 0`. -/
theorem vmiEnergy_deriv_eq_zero_iff (J0 C s I : ℝ) (hI : I ≠ 0) :
    -s / (2 * I ^ 2) + C * (I - J0) = 0 ↔ vmiCubic J0 C s I = 0 := by
  unfold vmiCubic
  have hI2 : 2 * I ^ 2 ≠ 0 := by positivity
  rw [← mul_left_inj' hI2, zero_mul]
  have hid : (-s / (2 * I ^ 2) + C * (I - J0)) * (2 * I ^ 2) =
      2 * C * I ^ 3 - 2 * C * J0 * I ^ 2 - s := by
    field_simp
    ring
  rw [hid]

/-- Dimensionless softness scaling law `(I / J₀)² (I / J₀ - 1) = σ · s` at the VMI root. -/
theorem vmiCubic_softness_ratio (J0 C s I : ℝ)
    (hC : C ≠ 0) (hJ0 : J0 ≠ 0) (hroot : vmiCubic J0 C s I = 0) :
    (I / J0) ^ 2 * (I / J0 - 1) = vmiSoftness J0 C * s := by
  unfold vmiSoftness
  unfold vmiCubic at hroot
  field_simp
  linear_combination hroot

end VMIModel

section BentClusterInertiaTensor

/-- Center-of-mass coordinate `y_cm` along the symmetry axis for a symmetric bent `A - B - A`
molecule (`m_A`, `m_B`, bond length `R₀`, bending angle `θ`). -/
def clusterYCM (mA mB R0 θ : ℝ) : ℝ :=
  (2 * mA * R0 * Real.cos (θ / 2)) / (mB + 2 * mA)

/-- Principal moment of inertia `I₁` around the symmetry `z`-axis. -/
def clusterI1 (mA R0 θ : ℝ) : ℝ :=
  2 * mA * R0 ^ 2 * (Real.sin (θ / 2)) ^ 2

/-- Unsimplified in-plane moment of inertia `I₂` about the center of mass. -/
def clusterI2_raw (mA mB R0 θ : ℝ) : ℝ :=
  mB * (clusterYCM mA mB R0 θ) ^ 2 +
    2 * mA * (R0 * Real.cos (θ / 2) - clusterYCM mA mB R0 θ) ^ 2

/-- Reduced-mass closed form of the in-plane principal moment of inertia `I₂`. -/
def clusterI2 (mA mB R0 θ : ℝ) : ℝ :=
  (2 * mA * mB / (mB + 2 * mA)) * R0 ^ 2 * (Real.cos (θ / 2)) ^ 2

/-- Out-of-plane principal moment of inertia `I₃ = I₁ + I₂` (planar perpendicular-axis law). -/
def clusterI3 (mA mB R0 θ : ℝ) : ℝ :=
  clusterI1 mA R0 θ + clusterI2 mA mB R0 θ

theorem clusterI2_raw_eq (mA mB R0 θ : ℝ) (hM : mB + 2 * mA ≠ 0) :
    clusterI2_raw mA mB R0 θ = clusterI2 mA mB R0 θ := by
  unfold clusterI2_raw clusterI2 clusterYCM
  field_simp
  ring

theorem clusterYCM_alpha_Ni56 (mA R0 θ : ℝ) (hmA : mA ≠ 0) :
    clusterYCM mA (14 * mA) R0 θ = (1 / 8) * R0 * Real.cos (θ / 2) := by
  unfold clusterYCM
  field_simp
  ring

theorem clusterI2_alpha_Ni56 (mA R0 θ : ℝ) (hmA : mA ≠ 0) :
    clusterI2 mA (14 * mA) R0 θ = (7 / 4) * mA * R0 ^ 2 * (Real.cos (θ / 2)) ^ 2 := by
  unfold clusterI2
  field_simp
  ring

theorem clusterI3_ge_clusterI1 (mA mB R0 θ : ℝ) (hmA : 0 ≤ mA) (hmB : 0 ≤ mB) :
    clusterI1 mA R0 θ ≤ clusterI3 mA mB R0 θ := by
  unfold clusterI3 clusterI2
  have hnonneg : 0 ≤ (2 * mA * mB / (mB + 2 * mA)) * R0 ^ 2 * (Real.cos (θ / 2)) ^ 2 := by
    positivity
  linarith

end BentClusterInertiaTensor

section CoriolisDiagonalization

open Matrix

/-- Real symmetric `2 × 2` Coriolis mixing matrix between `K = 0⁻` (energy `E0`) and
`K = 1⁻` (energy `E1`) with off-diagonal coupling `-V`. -/
def coriolisMatrix (E0 E1 V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E0, -V; -V, E1]

/-- Lower (yrast) eigenvalue of `coriolisMatrix E0 E1 V`. -/
noncomputable def eigLow (E0 E1 V : ℝ) : ℝ :=
  (E0 + E1 - Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2)) / 2

/-- Upper (Coriolis partner) eigenvalue of `coriolisMatrix E0 E1 V`. -/
noncomputable def eigHigh (E0 E1 V : ℝ) : ℝ :=
  (E0 + E1 + Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2)) / 2

lemma eigLow_add_eigHigh (E0 E1 V : ℝ) :
    eigLow E0 E1 V + eigHigh E0 E1 V = E0 + E1 := by
  unfold eigLow eigHigh; ring

lemma eigLow_mul_eigHigh (E0 E1 V : ℝ) :
    eigLow E0 E1 V * eigHigh E0 E1 V = E0 * E1 - V ^ 2 := by
  unfold eigLow eigHigh
  have hsq : Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2) ^ 2 = (E0 - E1) ^ 2 + 4 * V ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc ((E0 + E1 - Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2)) / 2) *
        ((E0 + E1 + Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2)) / 2)
      = ((E0 + E1) ^ 2 - Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2) ^ 2) / 4 := by ring
    _ = ((E0 + E1) ^ 2 - ((E0 - E1) ^ 2 + 4 * V ^ 2)) / 4 := by rw [hsq]
    _ = E0 * E1 - V ^ 2 := by ring

theorem coriolis_level_splitting (E0 E1 V : ℝ) :
    eigHigh E0 E1 V - eigLow E0 E1 V = Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2) := by
  unfold eigHigh eigLow; ring

/-- **Level repulsion (diagonal splitting lower bound)**: Coriolis mixing always pushes the two
levels at least as far apart as their uncoupled splitting `|E₀ - E₁|`. -/
theorem coriolis_level_repulsion_ge_diag (E0 E1 V : ℝ) :
    |E0 - E1| ≤ eigHigh E0 E1 V - eigLow E0 E1 V := by
  rw [coriolis_level_splitting, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg V])

/-- **Strict level repulsion**: whenever `V ≠ 0`, Coriolis coupling strictly widens the
doublet gap beyond the unperturbed separation `|E₀ - E₁|`. -/
theorem coriolis_level_repulsion_gt_diag {E0 E1 V : ℝ} (hV : V ≠ 0) :
    |E0 - E1| < eigHigh E0 E1 V - eigLow E0 E1 V := by
  rw [coriolis_level_splitting, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_ne_zero hV])

/-- **Level repulsion (coupling lower bound)**: the level splitting is bounded below by `2 |V|`. -/
theorem coriolis_level_repulsion_ge_coupling (E0 E1 V : ℝ) :
    2 * |V| ≤ eigHigh E0 E1 V - eigLow E0 E1 V := by
  rw [coriolis_level_splitting]
  have h2V : 2 * |V| = Real.sqrt (4 * V ^ 2) := by
    calc 2 * |V| = Real.sqrt (2 ^ 2) * Real.sqrt (V ^ 2) := by
          rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq_eq_abs]
      _ = Real.sqrt (4 * V ^ 2) := by
          rw [← Real.sqrt_mul (by norm_num)]; ring_nf
  rw [h2V]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (E0 - E1)])

lemma eigLow_charpoly (E0 E1 V : ℝ) :
    (E0 - eigLow E0 E1 V) * (E1 - eigLow E0 E1 V) = V ^ 2 := by
  have hsq : Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2) ^ 2 = (E0 - E1) ^ 2 + 4 * V ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc (E0 - eigLow E0 E1 V) * (E1 - eigLow E0 E1 V)
      = (Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2) ^ 2 - (E0 - E1) ^ 2) / 4 := by
          unfold eigLow; ring
    _ = (((E0 - E1) ^ 2 + 4 * V ^ 2) - (E0 - E1) ^ 2) / 4 := by rw [hsq]
    _ = V ^ 2 := by ring

lemma eigHigh_charpoly (E0 E1 V : ℝ) :
    (E0 - eigHigh E0 E1 V) * (E1 - eigHigh E0 E1 V) = V ^ 2 := by
  have hsq : Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2) ^ 2 = (E0 - E1) ^ 2 + 4 * V ^ 2 :=
    Real.sq_sqrt (by positivity)
  calc (E0 - eigHigh E0 E1 V) * (E1 - eigHigh E0 E1 V)
      = (Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2) ^ 2 - (E0 - E1) ^ 2) / 4 := by
          unfold eigHigh; ring
    _ = (((E0 - E1) ^ 2 + 4 * V ^ 2) - (E0 - E1) ^ 2) / 4 := by rw [hsq]
    _ = V ^ 2 := by ring

theorem coriolis_eigenvector_low_unnorm (E0 E1 V : ℝ) :
    coriolisMatrix E0 E1 V *ᵥ ![V, E0 - eigLow E0 E1 V] =
      eigLow E0 E1 V • ![V, E0 - eigLow E0 E1 V] := by
  ext i
  fin_cases i
  · simp [coriolisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [coriolisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination eigLow_charpoly E0 E1 V

theorem coriolis_eigenvector_high (E0 E1 V : ℝ) :
    coriolisMatrix E0 E1 V *ᵥ ![V, E0 - eigHigh E0 E1 V] =
      eigHigh E0 E1 V • ![V, E0 - eigHigh E0 E1 V] := by
  ext i
  fin_cases i
  · simp [coriolisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [coriolisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination eigHigh_charpoly E0 E1 V

theorem coriolis_eigenvectors_orthogonal (E0 E1 V : ℝ) :
    dotProduct ![V, E0 - eigLow E0 E1 V] ![V, E0 - eigHigh E0 E1 V] = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have htr := eigLow_add_eigHigh E0 E1 V
  have hdt := eigLow_mul_eigHigh E0 E1 V
  linear_combination hdt - E0 * htr

theorem eigLow_le_min (E0 E1 V : ℝ) : eigLow E0 E1 V ≤ min E0 E1 := by
  unfold eigLow
  have h1 : |E0 - E1| ≤ Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg V])
  rw [le_min_iff]
  rcases abs_cases (E0 - E1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> constructor <;> linarith

theorem max_le_eigHigh (E0 E1 V : ℝ) : max E0 E1 ≤ eigHigh E0 E1 V := by
  unfold eigHigh
  have h1 : |E0 - E1| ≤ Real.sqrt ((E0 - E1) ^ 2 + 4 * V ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg V])
  rw [max_le_iff]
  rcases abs_cases (E0 - E1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> constructor <;> linarith

/-- Lower-eigenstate probability weight `|c₀|² = (1/2) (1 - δ / √(δ² + 4 V²))` in `K = 0⁻`,
where `δ = E₀ - E₁`. -/
noncomputable def mixWeight0 (δ V : ℝ) : ℝ :=
  (1 / 2) * (1 - δ / Real.sqrt (δ ^ 2 + 4 * V ^ 2))

/-- Lower-eigenstate probability weight `|c₁|² = (1/2) (1 + δ / √(δ² + 4 V²))` in `K = 1⁻`,
where `δ = E₀ - E₁`. -/
noncomputable def mixWeight1 (δ V : ℝ) : ℝ :=
  (1 / 2) * (1 + δ / Real.sqrt (δ ^ 2 + 4 * V ^ 2))

/-- Squared sine of twice the mixing angle, `sin²(2θ) = 4 V² / (δ² + 4 V²)`. -/
noncomputable def sinSqTwoTheta (δ V : ℝ) : ℝ :=
  4 * V ^ 2 / (δ ^ 2 + 4 * V ^ 2)

lemma mixWeight0_add_mixWeight1 (δ V : ℝ) :
    mixWeight0 δ V + mixWeight1 δ V = 1 := by
  unfold mixWeight0 mixWeight1; ring

lemma abs_div_sqrt_le_one (δ V : ℝ) :
    |δ / Real.sqrt (δ ^ 2 + 4 * V ^ 2)| ≤ 1 := by
  by_cases hD : Real.sqrt (δ ^ 2 + 4 * V ^ 2) = 0
  · simp [hD]
  · have hD_pos : 0 < Real.sqrt (δ ^ 2 + 4 * V ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hD)
    rw [abs_div, abs_of_pos hD_pos, div_le_one hD_pos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg V])

lemma mixWeight0_nonneg (δ V : ℝ) : 0 ≤ mixWeight0 δ V := by
  unfold mixWeight0
  have h := (abs_le.mp (abs_div_sqrt_le_one δ V)).2
  linarith

lemma mixWeight1_nonneg (δ V : ℝ) : 0 ≤ mixWeight1 δ V := by
  unfold mixWeight1
  have h := (abs_le.mp (abs_div_sqrt_le_one δ V)).1
  linarith

lemma mixWeight0_le_one (δ V : ℝ) : mixWeight0 δ V ≤ 1 := by
  have h1 := mixWeight1_nonneg δ V
  linarith [mixWeight0_add_mixWeight1 δ V]

lemma mixWeight1_le_one (δ V : ℝ) : mixWeight1 δ V ≤ 1 := by
  have h0 := mixWeight0_nonneg δ V
  linarith [mixWeight0_add_mixWeight1 δ V]

theorem four_mul_mixWeight0_mul_mixWeight1 {δ V : ℝ} (hnonzero : δ ^ 2 + 4 * V ^ 2 ≠ 0) :
    4 * mixWeight0 δ V * mixWeight1 δ V = sinSqTwoTheta δ V := by
  unfold mixWeight0 mixWeight1 sinSqTwoTheta
  have hsq : Real.sqrt (δ ^ 2 + 4 * V ^ 2) ^ 2 = δ ^ 2 + 4 * V ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hD : Real.sqrt (δ ^ 2 + 4 * V ^ 2) ≠ 0 := by
    intro h0
    apply hnonzero
    calc δ ^ 2 + 4 * V ^ 2 = Real.sqrt (δ ^ 2 + 4 * V ^ 2) ^ 2 := hsq.symm
      _ = 0 := by rw [h0]; norm_num
  calc 4 * ((1 / 2) * (1 - δ / Real.sqrt (δ ^ 2 + 4 * V ^ 2))) *
        ((1 / 2) * (1 + δ / Real.sqrt (δ ^ 2 + 4 * V ^ 2)))
      = 1 - δ ^ 2 / Real.sqrt (δ ^ 2 + 4 * V ^ 2) ^ 2 := by ring
    _ = 1 - δ ^ 2 / (δ ^ 2 + 4 * V ^ 2) := by rw [hsq]
    _ = 4 * V ^ 2 / (δ ^ 2 + 4 * V ^ 2) := by field_simp [hnonzero]; ring

/-- **Exact lower-eigenstate eigenvector equation**: for `V ≥ 0`, the normalized Coriolis
doublet amplitudes `c₀ = √(mixWeight0 (E₀ - E₁) V)`, `c₁ = √(mixWeight1 (E₀ - E₁) V)` solve
`coriolisMatrix E0 E1 V *ᵥ ![c₀, c₁] = eigLow E0 E1 V • ![c₀, c₁]`. -/
theorem coriolisMatrix_mulVec_eigLow {E0 E1 V : ℝ} (hV : 0 ≤ V) :
    let δ := E0 - E1
    let c₀ := Real.sqrt (mixWeight0 δ V)
    let c₁ := Real.sqrt (mixWeight1 δ V)
    coriolisMatrix E0 E1 V *ᵥ ![c₀, c₁] = eigLow E0 E1 V • ![c₀, c₁] := by
  intro δ c₀ c₁
  ext i
  by_cases hV0 : V = 0
  · subst hV0
    have hsqrt : Real.sqrt (δ ^ 2 + 4 * (0 : ℝ) ^ 2) = |δ| := by
      simp [Real.sqrt_sq_eq_abs]
    rcases lt_trichotomy δ 0 with hlt | heq | hgt
    · have habs : |δ| = -δ := abs_of_neg hlt
      have hw0 : mixWeight0 δ 0 = 1 := by
        unfold mixWeight0; rw [hsqrt, habs, div_neg, div_self (ne_of_lt hlt)]; norm_num
      have hw1 : mixWeight1 δ 0 = 0 := by
        unfold mixWeight1; rw [hsqrt, habs, div_neg, div_self (ne_of_lt hlt)]; norm_num
      have heig : eigLow E0 E1 0 = E0 := by
        unfold eigLow; rw [show E0 - E1 = δ from rfl, hsqrt, habs]; linarith
      fin_cases i
      · simp [coriolisMatrix, Matrix.mulVec, dotProduct, c₀, c₁, hw0, hw1, heig]
      · simp [coriolisMatrix, Matrix.mulVec, dotProduct, c₀, c₁, hw0, hw1]
    · have hE : E0 = E1 := sub_eq_zero.mp heq
      fin_cases i
      · simp [coriolisMatrix, Matrix.mulVec, dotProduct, eigLow, hE]
      · simp [coriolisMatrix, Matrix.mulVec, dotProduct, eigLow, hE]
    · have habs : |δ| = δ := abs_of_pos hgt
      have hw0 : mixWeight0 δ 0 = 0 := by
        unfold mixWeight0; rw [hsqrt, habs, div_self (ne_of_gt hgt)]; norm_num
      have hw1 : mixWeight1 δ 0 = 1 := by
        unfold mixWeight1; rw [hsqrt, habs, div_self (ne_of_gt hgt)]; norm_num
      have heig : eigLow E0 E1 0 = E1 := by
        unfold eigLow; rw [show E0 - E1 = δ from rfl, hsqrt, habs]; linarith
      fin_cases i
      · simp [coriolisMatrix, Matrix.mulVec, dotProduct, c₀, c₁, hw0, hw1]
      · simp [coriolisMatrix, Matrix.mulVec, dotProduct, c₀, c₁, hw0, hw1, heig]
  · have hV_pos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
    set D : ℝ := Real.sqrt (δ ^ 2 + 4 * V ^ 2)
    have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hD_sq : D ^ 2 = δ ^ 2 + 4 * V ^ 2 := Real.sq_sqrt (by positivity)
    have habs_lt : |δ| < D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_of_pos hV_pos])
    have hw0_pos : 0 < mixWeight0 δ V := by
      unfold mixWeight0
      have hdiv : δ / D < 1 := (div_lt_one hD_pos).mpr (lt_of_le_of_lt (le_abs_self _) habs_lt)
      linarith
    have hw1_pos : 0 < mixWeight1 δ V := by
      unfold mixWeight1
      have hdiv : -1 < δ / D := (lt_div_iff₀ hD_pos).mpr (by linarith [neg_abs_le δ])
      linarith
    have hc0_pos : 0 < c₀ := Real.sqrt_pos.mpr hw0_pos
    have hc1_pos : 0 < c₁ := Real.sqrt_pos.mpr hw1_pos
    have hc01 : c₀ * c₁ = V / D := by
      have hprod : mixWeight0 δ V * mixWeight1 δ V = (V / D) ^ 2 := by
        have hnz : δ ^ 2 + 4 * V ^ 2 ≠ 0 := by positivity
        have h4 := four_mul_mixWeight0_mul_mixWeight1 hnz
        unfold sinSqTwoTheta at h4
        rw [← hD_sq] at h4
        linarith [show 4 * (V / D) ^ 2 = 4 * V ^ 2 / D ^ 2 by ring]
      calc c₀ * c₁ = Real.sqrt (mixWeight0 δ V * mixWeight1 δ V) :=
            (Real.sqrt_mul (le_of_lt hw0_pos) _).symm
        _ = Real.sqrt ((V / D) ^ 2) := by rw [hprod]
        _ = V / D := Real.sqrt_sq (div_nonneg hV (le_of_lt hD_pos))
    fin_cases i
    · simp only [coriolisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ (ne_of_gt hc1_pos)
      have hc1_sq : c₁ * c₁ = mixWeight1 δ V := Real.mul_self_sqrt (le_of_lt hw1_pos)
      calc (E0 * c₀ + -V * c₁) * c₁
          = E0 * (c₀ * c₁) - V * (c₁ * c₁) := by ring
        _ = E0 * (V / D) - V * mixWeight1 δ V := by rw [hc01, hc1_sq]
        _ = eigLow E0 E1 V * (V / D) := by
              unfold eigLow mixWeight1
              change E0 * (V / D) - V * ((1 / 2) * (1 + (E0 - E1) / D)) =
                ((E0 + E1 - D) / 2) * (V / D)
              field_simp [hD_ne]
              ring
        _ = (eigLow E0 E1 V * c₀) * c₁ := by rw [← hc01]; ring
    · simp only [coriolisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ (ne_of_gt hc0_pos)
      have hc0_sq : c₀ * c₀ = mixWeight0 δ V := Real.mul_self_sqrt (le_of_lt hw0_pos)
      calc (-V * c₀ + E1 * c₁) * c₀
          = -V * (c₀ * c₀) + E1 * (c₀ * c₁) := by ring
        _ = -V * mixWeight0 δ V + E1 * (V / D) := by rw [hc0_sq, hc01]
        _ = eigLow E0 E1 V * (V / D) := by
              unfold eigLow mixWeight0
              change -V * ((1 / 2) * (1 - (E0 - E1) / D)) + E1 * (V / D) =
                ((E0 + E1 - D) / 2) * (V / D)
              field_simp [hD_ne]
              ring
        _ = (eigLow E0 E1 V * c₁) * c₀ := by rw [← hc01]; ring

/-- **Maximal-mixing deviation bound**: `||c₀|² - 1/2| ≤ |δ| / (4 |V|)` for any nonzero
Coriolis matrix element `V`. -/
theorem abs_mixWeight0_sub_half_le (δ : ℝ) {V : ℝ} (hV : V ≠ 0) :
    |mixWeight0 δ V - 1 / 2| ≤ |δ| / (4 * |V|) := by
  have hdiff : mixWeight0 δ V - 1 / 2 = -(δ / (2 * Real.sqrt (δ ^ 2 + 4 * V ^ 2))) := by
    unfold mixWeight0; ring
  have hD_pos : 0 < Real.sqrt (δ ^ 2 + 4 * V ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2V_le_D : 2 * |V| ≤ Real.sqrt (δ ^ 2 + 4 * V ^ 2) := by
    have h2V : 2 * |V| = Real.sqrt (4 * V ^ 2) := by
      calc 2 * |V| = Real.sqrt (2 ^ 2) * Real.sqrt (V ^ 2) := by
            rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq_eq_abs]
        _ = Real.sqrt (4 * V ^ 2) := by
            rw [← Real.sqrt_mul (by norm_num)]; ring_nf
    rw [h2V]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  rw [hdiff, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hD_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg δ) (by positivity) (by linarith)

/-- **Spin-asymptotic mixing-angle bound**: for `V(J) = V_Cor * √(J(J+1))` (`J > 0`, `V_Cor ≠ 0`),
the deviation from exact 50%–50% `K=0⁻`/`K=1⁻` mixing decays as `|δ| / (4 |V_Cor| √(J(J+1)))`. -/
theorem abs_mixWeight0_sub_half_spin_le (δ V_Cor J : ℝ) (hV : V_Cor ≠ 0) (hJ : 0 < J) :
    |mixWeight0 δ (V_Cor * Real.sqrt (J * (J + 1))) - 1 / 2| ≤
      |δ| / (4 * |V_Cor| * Real.sqrt (J * (J + 1))) := by
  have hsqrt_pos : 0 < Real.sqrt (J * (J + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hV_ne : V_Cor * Real.sqrt (J * (J + 1)) ≠ 0 :=
    mul_ne_zero hV (ne_of_gt hsqrt_pos)
  have h := abs_mixWeight0_sub_half_le δ hV_ne
  have habs : |V_Cor * Real.sqrt (J * (J + 1))| = |V_Cor| * Real.sqrt (J * (J + 1)) := by
    rw [abs_mul, abs_of_pos hsqrt_pos]
  rw [habs] at h
  exact le_trans h (le_of_eq (by rw [mul_assoc]))

end CoriolisDiagonalization

section AlagaBranchingRatios

/-! Exact Clebsch–Gordan Alaga factors for `3⁻ (w₀ K=0⁻ + w₁ K=1⁻)` decays (`w₀ + w₁ = 1`),
as verified via Racah's exact factorial formula:
- `E1 (λ = 1)`:
  `⟨3 0 1 0 | 2 0⟩² = 3/7`, `⟨3 0 1 0 | 4 0⟩² = 4/7`, `⟨3 0 1 2 | 2 2⟩² = 0`,
  symmetrized `2 * ⟨3 1 1 -1 | 2 0⟩² = 4/7`, `2 * ⟨3 1 1 -1 | 4 0⟩² = 3/7`,
  `⟨3 1 1 1 | 2 2⟩² = 1/21`.
- `M2 (λ = 2)`:
  `⟨3 0 2 0 | 2 0⟩² = 0`, `⟨3 0 2 0 | 4 0⟩² = 0`, `⟨3 0 2 2 | 2 2⟩² = 1/14`,
  symmetrized `2 * ⟨3 1 2 -1 | 2 0⟩² = 2/7`, `2 * ⟨3 1 2 -1 | 4 0⟩² = 5/7`,
  `⟨3 1 2 1 | 2 2⟩² = 3/14`.
-/

/-- Incoherent Alaga `B(E1; 3⁻ → 2⁺₁)` for weights `(w₀, w₁)` and intrinsic moments `M0, M1`. -/
def alagaBE1_3_to_2_0 (w0 w1 M0 M1 : ℝ) : ℝ :=
  w0 * (3 / 7 : ℝ) * M0 ^ 2 + w1 * (4 / 7 : ℝ) * M1 ^ 2

/-- Incoherent Alaga `B(E1; 3⁻ → 4⁺₁)` for weights `(w₀, w₁)` and intrinsic moments `M0, M1`. -/
def alagaBE1_3_to_4_0 (w0 w1 M0 M1 : ℝ) : ℝ :=
  w0 * (4 / 7 : ℝ) * M0 ^ 2 + w1 * (3 / 7 : ℝ) * M1 ^ 2

/-- Alaga `B(E1; 3⁻ → 2⁺₂, K=2⁺)`: `K = 0⁻` is strictly forbidden, so the transition unlocks
linearly with the `K = 1⁻` weight `w₁`. -/
def alagaBE1_3_to_2_2 (_w0 w1 M12 : ℝ) : ℝ :=
  w1 * (1 / 21 : ℝ) * M12 ^ 2

/-- For pure `K = 0⁻` (`w₁ = 0`), `3⁻₁ → 2⁺₂` is strictly K-forbidden for `E1`. -/
theorem alagaBE1_3_to_2_2_pureK0 (w0 M12 : ℝ) :
    alagaBE1_3_to_2_2 w0 0 M12 = 0 := by
  simp [alagaBE1_3_to_2_2]

/-- Pure `K = 0⁻` Alaga `B(E1; 4⁺₁) / B(E1; 2⁺₁) = 4 / 3`. -/
theorem alagaBE1_ratio_4_to_2_pureK0 {w0 M0 M1 : ℝ} (hw0 : w0 ≠ 0) (hM0 : M0 ≠ 0) :
    alagaBE1_3_to_4_0 w0 0 M0 M1 / alagaBE1_3_to_2_0 w0 0 M0 M1 = (4 / 3 : ℝ) := by
  unfold alagaBE1_3_to_4_0 alagaBE1_3_to_2_0
  simp only [zero_mul, add_zero]
  field_simp [hw0, hM0]

/-- Pure `K = 1⁻` Alaga `B(E1; 4⁺₁) / B(E1; 2⁺₁) = 3 / 4`. -/
theorem alagaBE1_ratio_4_to_2_pureK1 {w1 M0 M1 : ℝ} (hw1 : w1 ≠ 0) (hM1 : M1 ≠ 0) :
    alagaBE1_3_to_4_0 0 w1 M0 M1 / alagaBE1_3_to_2_0 0 w1 M0 M1 = (3 / 4 : ℝ) := by
  unfold alagaBE1_3_to_4_0 alagaBE1_3_to_2_0
  simp only [zero_mul, zero_add]
  field_simp [hw1, hM1]

/-- For equal `50%–50%` mixing (`w0 = w1`) and equal incoherent intrinsic strengths (`M0 = M1`),
`B(E1; 4⁺₁) = B(E1; 2⁺₁)` identically (`(4/7 + 3/7)/2 = 1/2`), so phase space `E_γ³` alone
controls the incoherent intensity ratio. -/
theorem alagaBE1_4_eq_2_at_half_equal {w M : ℝ} :
    alagaBE1_3_to_4_0 w w M M = alagaBE1_3_to_2_0 w w M M := by
  unfold alagaBE1_3_to_4_0 alagaBE1_3_to_2_0
  ring

/-- Alaga `B(M2; 3⁻ → 2⁺₁)`: `K = 0⁻ → 0⁺` vanishes by CG parity `(-1)^(3+2+2) = -1`. -/
def alagaBM2_3_to_2_0 (_w0 w1 Q1 : ℝ) : ℝ :=
  w1 * (2 / 7 : ℝ) * Q1 ^ 2

/-- Alaga `B(M2; 3⁻ → 4⁺₁)`: `K = 0⁻ → 0⁺` vanishes by CG parity `(-1)^(3+2+4) = -1`. -/
def alagaBM2_3_to_4_0 (_w0 w1 Q1 : ℝ) : ℝ :=
  w1 * (5 / 7 : ℝ) * Q1 ^ 2

/-- Incoherent Alaga `B(M2; 3⁻ → 2⁺₂, K=2⁺)` receiving both `K = 0⁻` (`1/14`) and `K = 1⁻` (`3/14`). -/
def alagaBM2_3_to_2_2 (w0 w1 Q02 Q12 : ℝ) : ℝ :=
  w0 * (1 / 14 : ℝ) * Q02 ^ 2 + w1 * (3 / 14 : ℝ) * Q12 ^ 2

/-- Because the `K = 0⁻ → 0⁺` `M2` matrix element vanishes identically, the Alaga `B(M2)` ratio
`B(M2; 3⁻₁ → 4⁺₁) / B(M2; 3⁻₁ → 2⁺₁) = 5 / 2` is universal, independent of both the Coriolis
mixing weight `w₁` and the intrinsic `M2` strength `Q₁`. -/
theorem alagaBM2_ratio_4_to_2_universal {w0 w1 Q1 : ℝ} (hw1 : w1 ≠ 0) (hQ1 : Q1 ≠ 0) :
    alagaBM2_3_to_4_0 w0 w1 Q1 / alagaBM2_3_to_2_0 w0 w1 Q1 = (5 / 2 : ℝ) := by
  unfold alagaBM2_3_to_4_0 alagaBM2_3_to_2_0
  field_simp [hw1, hQ1]

/-- Electromagnetic partial decay width `T(λ) = c_λ E_γ^(2λ + 1) B(λ)`. -/
def multipoleRate (c_lam : ℝ) (lam : ℕ) (E_gamma B_lam : ℝ) : ℝ :=
  c_lam * E_gamma ^ (2 * lam + 1) * B_lam

theorem e1_branching_ratio (c1 E1 E2 B1 B2 : ℝ)
    (hc1 : c1 ≠ 0) (hE2 : E2 ≠ 0) (hB2 : B2 ≠ 0) :
    multipoleRate c1 1 E1 B1 / multipoleRate c1 1 E2 B2 =
      (E1 / E2) ^ 3 * (B1 / B2) := by
  unfold multipoleRate
  norm_num
  field_simp

theorem m2_branching_ratio (c2 E1 E2 B1 B2 : ℝ)
    (hc2 : c2 ≠ 0) (hE2 : E2 ≠ 0) (hB2 : B2 ≠ 0) :
    multipoleRate c2 2 E1 B1 / multipoleRate c2 2 E2 B2 =
      (E1 / E2) ^ 5 * (B1 / B2) := by
  unfold multipoleRate
  norm_num
  field_simp

/-- Axial `K`-selection admissibility `|K_i - K_f| ≤ λ` for multipolarity `λ`. -/
def kAllowed (lam : ℕ) (Ki Kf : ℤ) : Prop :=
  |Ki - Kf| ≤ (lam : ℤ)

theorem e1_k0_to_k2_forbidden : ¬ kAllowed 1 0 2 := by
  unfold kAllowed
  norm_num

theorem e1_k1_to_k2_allowed : kAllowed 1 1 2 := by
  unfold kAllowed
  norm_num

end AlagaBranchingRatios

end

end InfoGeometry.Physics.NuclearVMICoriolisOctupole
