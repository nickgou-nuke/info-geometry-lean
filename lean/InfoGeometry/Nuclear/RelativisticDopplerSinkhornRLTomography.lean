/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace InfoGeometry.Nuclear.RelativisticDopplerSinkhornRLTomography

/-!
# Relativistic Doppler Boost, Stopped-Cascade Sinkhorn, and Richardson–Lucy Tomography

Formalizes the three analytical pillars of the AGATA 3D/4D Doppler-tomography pipeline:

1. **`RelativisticDoppler`**:
   - Relativistic Doppler factor $D(\beta, c) = \frac{\sqrt{1 - \beta^2}}{1 - \beta c} > 0$
     for $|\beta| < 1$ and $c = \cos\theta_{\mathrm{obs}} \in [-1, 1]$,
   - Forward/backward asymmetry $D(\beta, -c) < D(\beta, c)$ and forward–backward product
     $D(\beta, c) D(\beta, -c) = \frac{1 - \beta^2}{1 - (\beta c)^2} \le 1$,
   - Squared Lorentz solid-angle boost asymmetry ("Trap-1" headlighting ratio)
     $\big(D(\beta, c) / D(\beta, -c)\big)^2 = \big((1 + \beta c)/(1 - \beta c)\big)^2$.

2. **`StoppedCascadeSinkhorn`**:
   - Geometric-mean coincidence efficiency Sinkhorn iteration
     $\varepsilon^{\mathrm{next}}_i = \sqrt{\varepsilon^{\mathrm{prev}}_i \cdot
       \frac{\sum_j \varepsilon_{\mathrm{true}, i} W_{ij} \varepsilon_{\mathrm{true}, j}}{\sum_j W_{ij} \varepsilon^{\mathrm{prev}}_j}}$,
   - Fixed-point property at $\varepsilon_{\mathrm{true}}$,
   - Exact one-step global scale recovery from any rescaled iterate $\lambda \varepsilon_{\mathrm{true}}$ ($\lambda > 0$).

3. **`RichardsonLucyBregman`**:
   - Bregman / Kullback–Leibler multiplicative EM update `rlUpdate A y f v`,
   - Nonnegativity preservation, weighted and unit-column mass conservation,
   - Exact-data fixed-point invariance.
-/

section RelativisticDoppler

/-- Relativistic Doppler frequency factor `D(β, c) = √(1 - β²) / (1 - β * c)` for `c = cos θ`. -/
noncomputable def dopplerFactor (β c : ℝ) : ℝ :=
  Real.sqrt (1 - β ^ 2) / (1 - β * c)

private theorem one_sub_beta_sq_pos {β : ℝ} (hβ : |β| < 1) : 0 < 1 - β ^ 2 := by
  have hb : -1 < β ∧ β < 1 := abs_lt.mp hβ
  nlinarith

private theorem one_sub_beta_cos_pos {β c : ℝ} (hβ : |β| < 1) (hc : |c| ≤ 1) :
    0 < 1 - β * c := by
  have h1 : |β * c| ≤ |β| * 1 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg β)
  have h2 : |β * c| < 1 := by linarith [h1, hβ]
  linarith [(abs_lt.mp h2).2]

/-- Positivity of the relativistic Doppler factor whenever `|β| < 1` and `|cos θ| ≤ 1`. -/
theorem dopplerFactor_pos {β c : ℝ} (hβ : |β| < 1) (hc : |c| ≤ 1) :
    0 < dopplerFactor β c := by
  unfold dopplerFactor
  exact div_pos (Real.sqrt_pos.mpr (one_sub_beta_sq_pos hβ)) (one_sub_beta_cos_pos hβ hc)

/-- Forward detector emission (`c > 0`) strictly blue-shifts above backward emission (`-c`). -/
theorem doppler_forward_gt_backward {β c : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < 1) (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    dopplerFactor β (-c) < dopplerFactor β c := by
  have hβ_abs : |β| < 1 := abs_lt.mpr ⟨by linarith, hβ_lt⟩
  have hnum : 0 < Real.sqrt (1 - β ^ 2) := Real.sqrt_pos.mpr (one_sub_beta_sq_pos hβ_abs)
  have hf : 0 < 1 - β * c := one_sub_beta_cos_pos hβ_abs (abs_le.mpr ⟨by linarith, hc_le⟩)
  have hb : 0 < 1 - β * (-c) := one_sub_beta_cos_pos hβ_abs (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hbc : 0 < β * c := mul_pos hβ_pos hc_pos
  unfold dopplerFactor
  have hdiff :
      Real.sqrt (1 - β ^ 2) / (1 - β * c) - Real.sqrt (1 - β ^ 2) / (1 - β * (-c)) =
        Real.sqrt (1 - β ^ 2) * (2 * (β * c)) / ((1 - β * c) * (1 - β * (-c))) := by
    have hadd : 1 - β * (-c) = 1 + β * c := by ring
    have hbp : 0 < 1 + β * c := by linarith [hb, hadd]
    rw [hadd]
    field_simp [hf.ne', hbp.ne']
    ring
  have hpos : 0 < Real.sqrt (1 - β ^ 2) / (1 - β * c) - Real.sqrt (1 - β ^ 2) / (1 - β * (-c)) := by
    rw [hdiff]
    exact div_pos (mul_pos hnum (by linarith)) (mul_pos hf hb)
  linarith

/--
Symmetric forward–backward Doppler product equals `(1 - β²) / (1 - (β c)²)` and is at most `1`
(transverse Lorentz time-dilation redshift at `c = 0`).
-/
theorem doppler_forward_backward_product {β c : ℝ} (hβ : |β| < 1) (hc : |c| ≤ 1) :
    dopplerFactor β c * dopplerFactor β (-c) = (1 - β ^ 2) / (1 - (β * c) ^ 2) ∧
      dopplerFactor β c * dopplerFactor β (-c) ≤ 1 := by
  have hf : 0 < 1 - β * c := one_sub_beta_cos_pos hβ hc
  have hcn : |(-c)| ≤ 1 := by simpa [abs_neg] using hc
  have hb : 0 < 1 - β * (-c) := one_sub_beta_cos_pos hβ hcn
  have hden : 0 < 1 - (β * c) ^ 2 := by
    have hmul : 0 < (1 - β * c) * (1 - β * (-c)) := mul_pos hf hb
    linarith
  have hsqrt : Real.sqrt (1 - β ^ 2) * Real.sqrt (1 - β ^ 2) = 1 - β ^ 2 :=
    Real.mul_self_sqrt (le_of_lt (one_sub_beta_sq_pos hβ))
  have hprod :
      dopplerFactor β c * dopplerFactor β (-c) = (1 - β ^ 2) / (1 - (β * c) ^ 2) := by
    unfold dopplerFactor
    have hmul :
        (Real.sqrt (1 - β ^ 2) / (1 - β * c)) * (Real.sqrt (1 - β ^ 2) / (1 - β * (-c))) =
          (Real.sqrt (1 - β ^ 2) * Real.sqrt (1 - β ^ 2)) / ((1 - β * c) * (1 - β * (-c))) :=
      div_mul_div_comm _ _ _ _
    rw [hmul, hsqrt]
    have hpoly : (1 - β * c) * (1 - β * (-c)) = 1 - (β * c) ^ 2 := by ring
    rw [hpoly]
  refine ⟨hprod, ?_⟩
  rw [hprod]
  have hcb : -1 ≤ c ∧ c ≤ 1 := abs_le.mp hc
  have hnum_le : 1 - β ^ 2 ≤ 1 - (β * c) ^ 2 := by
    have hcsq : c ^ 2 ≤ 1 := by nlinarith
    have hdiff : (1 - (β * c) ^ 2) - (1 - β ^ 2) = β ^ 2 * (1 - c ^ 2) := by ring
    have hnonneg : 0 ≤ β ^ 2 * (1 - c ^ 2) := mul_nonneg (sq_nonneg β) (by linarith)
    linarith
  exact (div_le_one hden).mpr hnum_le

/--
Trap-1 solid-angle boost asymmetry: squaring the Lorentz solid-angle Jacobian `D(β, c)²` strictly
amplifies forward detection over backward detection with exact squared ratio `((1 + β c)/(1 - β c))²`.
-/
theorem doppler_solid_angle_boost_asymmetry {β c : ℝ}
    (hβ_pos : 0 < β) (hβ_lt : β < 1) (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    (dopplerFactor β (-c)) ^ 2 < (dopplerFactor β c) ^ 2 ∧
      (dopplerFactor β c) ^ 2 / (dopplerFactor β (-c)) ^ 2 = ((1 + β * c) / (1 - β * c)) ^ 2 := by
  have hβ_abs : |β| < 1 := abs_lt.mpr ⟨by linarith, hβ_lt⟩
  have hcp : |c| ≤ 1 := abs_le.mpr ⟨by linarith, hc_le⟩
  have hcn : |(-c)| ≤ 1 := by simpa [abs_neg] using hcp
  have hdf : 0 < dopplerFactor β c := dopplerFactor_pos hβ_abs hcp
  have hdb : 0 < dopplerFactor β (-c) := dopplerFactor_pos hβ_abs hcn
  have hlt : dopplerFactor β (-c) < dopplerFactor β c :=
    doppler_forward_gt_backward hβ_pos hβ_lt hc_pos hc_le
  constructor
  · nlinarith
  · have h1m : 1 - β * c ≠ 0 := (one_sub_beta_cos_pos hβ_abs hcp).ne'
    have h1p : 1 - β * (-c) ≠ 0 := (one_sub_beta_cos_pos hβ_abs hcn).ne'
    have hsqrt_sq : (Real.sqrt (1 - β ^ 2)) ^ 2 = 1 - β ^ 2 :=
      Real.sq_sqrt (le_of_lt (one_sub_beta_sq_pos hβ_abs))
    have hsq_ne : 1 - β ^ 2 ≠ 0 := (one_sub_beta_sq_pos hβ_abs).ne'
    unfold dopplerFactor
    rw [div_pow, div_pow, hsqrt_sq]
    have hpolyp : 1 - β * (-c) = 1 + β * c := by ring
    rw [hpolyp] at h1p ⊢
    field_simp [h1m, h1p, hsq_ne]

end RelativisticDoppler

section StoppedCascadeSinkhorn

/--
Symmetric geometric-mean Sinkhorn update for stopped-cascade efficiency calibration from
coincidence matrix `M_ij = ε_true_i * W_ij * ε_true_j`.
-/
noncomputable def sinkhornGeoStep {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (ε_prev ε_true : ι → ℝ) (i : ι) : ℝ :=
  Real.sqrt (ε_prev i * ((∑ j : ι, ε_true i * W i j * ε_true j) / (∑ j : ι, W i j * ε_prev j)))

/-- The true channel efficiency profile is an exact fixed point of `sinkhornGeoStep`. -/
theorem sinkhornGeoStep_fixed_point {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (ε_true : ι → ℝ)
    (hε : ∀ i, 0 < ε_true i) (hrow : ∀ i, ∑ j : ι, W i j * ε_true j ≠ 0) (i : ι) :
    sinkhornGeoStep W ε_true ε_true i = ε_true i := by
  unfold sinkhornGeoStep
  have hnum : (∑ j : ι, ε_true i * W i j * ε_true j) = ε_true i * (∑ j : ι, W i j * ε_true j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hnum, mul_div_cancel_right₀ _ (hrow i), ← sq]
  exact Real.sqrt_sq (le_of_lt (hε i))

/--
Any positive global scale error `ε_prev = λ • ε_true` (`λ > 0`) is eliminated in a single
symmetric geometric-mean Sinkhorn step, recovering `ε_true i` exactly.
-/
theorem sinkhornGeoStep_one_step_global_scale_recovery {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (ε_true : ι → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hε : ∀ i, 0 < ε_true i) (hrow : ∀ i, ∑ j : ι, W i j * ε_true j ≠ 0) (i : ι) :
    sinkhornGeoStep W (fun j => lam * ε_true j) ε_true i = ε_true i := by
  unfold sinkhornGeoStep
  set S : ℝ := ∑ j : ι, W i j * ε_true j
  have hS : S ≠ 0 := hrow i
  have hnum : (∑ j : ι, ε_true i * W i j * ε_true j) = ε_true i * S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hden : (∑ j : ι, W i j * (lam * ε_true j)) = lam * S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hnum, hden]
  have hid : (lam * ε_true i) * (ε_true i * S / (lam * S)) = (ε_true i) ^ 2 := by
    field_simp [hlam.ne', hS]
  rw [hid]
  exact Real.sqrt_sq (le_of_lt (hε i))

end StoppedCascadeSinkhorn

section RichardsonLucyBregman

/--
Multiplicative Richardson–Lucy (Bregman/KL) deconvolution update for forward operator `A`,
measured spectrum `y`, and current velocity density iterate `f`.
-/
noncomputable def rlUpdate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (y : ι → ℝ) (f : κ → ℝ) (v : κ) : ℝ :=
  (f v / (∑ i : ι, A i v)) * (∑ i : ι, A i v * (y i / (∑ u : κ, A i u * f u)))

/-- Nonnegativity preservation of the Richardson–Lucy update on nonnegative inputs. -/
theorem rlUpdate_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (y : ι → ℝ) (f : κ → ℝ)
    (hA : ∀ i v, 0 ≤ A i v) (hy : ∀ i, 0 ≤ y i) (hf : ∀ v, 0 ≤ f v) (v : κ) :
    0 ≤ rlUpdate A y f v := by
  unfold rlUpdate
  refine mul_nonneg (div_nonneg (hf v) (Finset.sum_nonneg fun i _ => hA i v)) ?_
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hA i v) ?_
  exact div_nonneg (hy i) (Finset.sum_nonneg fun u _ => mul_nonneg (hA i u) (hf u))

/--
Exact sensitivity-weighted total mass conservation of the Richardson–Lucy update:
`∑ v, (∑ i, A i v) * rlUpdate A y f v = ∑ i, y i`.
-/
theorem rlUpdate_weighted_mass_conservation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (y : ι → ℝ) (f : κ → ℝ)
    (hcol : ∀ v, ∑ i : ι, A i v ≠ 0)
    (hproj : ∀ i, ∑ u : κ, A i u * f u ≠ 0) :
    ∑ v : κ, (∑ i : ι, A i v) * rlUpdate A y f v = ∑ i : ι, y i := by
  have hterm : ∀ v : κ,
      (∑ i : ι, A i v) * rlUpdate A y f v =
        ∑ i : ι, (y i / (∑ u : κ, A i u * f u)) * (A i v * f v) := by
    intro v
    unfold rlUpdate
    rw [← mul_assoc, mul_div_cancel₀ _ (hcol v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  exact div_mul_cancel₀ (y i) (hproj i)

/-- Unit-column specialization of mass conservation (`∑ v, rlUpdate A y f v = ∑ i, y i`). -/
theorem rlUpdate_unit_column_mass_conservation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (y : ι → ℝ) (f : κ → ℝ)
    (hunit : ∀ v, ∑ i : ι, A i v = 1)
    (hproj : ∀ i, ∑ u : κ, A i u * f u ≠ 0) :
    ∑ v : κ, rlUpdate A y f v = ∑ i : ι, y i := by
  have hcol : ∀ v, ∑ i : ι, A i v ≠ 0 := fun v => by rw [hunit v]; exact one_ne_zero
  have hcons := rlUpdate_weighted_mass_conservation A y f hcol hproj
  simpa [hunit] using hcons

/-- Any strictly consistent solution `A f = y` (`y i ≠ 0`) is a fixed point of `rlUpdate`. -/
theorem rlUpdate_fixed_point_of_exact_data {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (y : ι → ℝ) (f : κ → ℝ)
    (hcol : ∀ v, ∑ i : ι, A i v ≠ 0)
    (hexact : ∀ i, y i = ∑ u : κ, A i u * f u)
    (hy : ∀ i, y i ≠ 0) (v : κ) :
    rlUpdate A y f v = f v := by
  unfold rlUpdate
  have hratio : (∑ i : ι, A i v * (y i / ∑ u : κ, A i u * f u)) = ∑ i : ι, A i v := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hexact i, div_self (hy i), mul_one]
  rw [hratio, div_mul_cancel₀ _ (hcol v)]

end RichardsonLucyBregman

end InfoGeometry.Nuclear.RelativisticDopplerSinkhornRLTomography
