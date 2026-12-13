/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import InfoGeometry.Topology.PuncturedRiemannSurface
import InfoGeometry.Topology.KleinBottleQuotient
import InfoGeometry.Canonical.CayleyCriticalLineCircleBridge
import InfoGeometry.Arithmetic.FermionicZetaSeries
import InfoGeometry.Physics.DilationMetaplecticOperator
import InfoGeometry.Canonical.ActualRiemannZetaLogDerivativeCirclePeriodBridge

/-!
# Polarized Punctured Spheres, Type III Primon Hilbert Operators, Wallstrom Quantization, and EP₂ Blow-Up

This canonical bridge closes four structural gaps identified in the Klein-bottle / primon /
Wallstrom / Krein epistemic compilation audit, using only Mathlib and committed repository owners:

1. **Polarized Punctured Riemann Surface Homeomorphisms & Klein Seam Quotient (`P1.7`)**:
   Equips both polarized punctured half-planes `PolarizedMinusSub` (`Re(s) < 1/2, s ≠ 0`) and
   `PolarizedPlusSub` (`Re(s) > 1/2, s ≠ 1`) with genuine `Homeomorph`s onto
   `InfoGeometry.Topology.PuncturedDisk` and genuine `PuncturedRiemannSurface` instances whose
   Poincaré metric factors match identically across the antiunitary Krein mirror
   `s ↦ 1 - conj s`. Constructs the topological gluing quotient `GluedPolarizedKleinSpheres` along
   the critical-throat circle `‖z‖ = 1` together with the orientation-reversing antipodal Klein
   glide `(b, z) ↦ (!b, -z)` and equivariant map to `KleinAffineQuotient`.
2. **Infinite-Dimensional Hilbert-Space Type III Primon & Twisted-KMS Operators on `ℓ²(ℕ, ℂ)` (`P2.5`)**:
   Constructs genuine bounded operators on `l2Nat := lp (fun _ : ℕ => ℂ) 2`: the Liouville grading
   `F = liouvilleGradingOp` (`F² ψ = ψ` on `n ≥ 1`), the primon Gibbs weight `primonGibbsOp s`
   (`e^{-sH}`), the squarefree projector `squarefreeProjectorOp`, and the prime shift isometry
   `primeShiftOp p hp` (`T_p^* T_p = I`). Proves exact operator relations `[F, e^{-sH}] = 0`,
   `F ∘ T_p = -(T_p ∘ F)`, and `e^{-sH} ∘ T_p = p^{-s} • (T_p ∘ e^{-sH})`, together with exact
   diagonal traces yielding `riemannZeta s`, `fermionicZeta s = ζ(s)/ζ(2s)`, and
   `η_Dtilde(s) = ζ(2s)/ζ(s)`, plus the opposite-sign Hecke-KMS vs. twisted-KMS prime-scaling
   laws (`+p^{-s}` vs. `-p^{-s}`).
3. **Wallstrom `2πℤ` Quantization & Hydrodynamic Circulation Obstruction (`P3.3`, KMM Remark 6.30)**:
   Proves that single-valuedness of a smooth Madelung wavefunction `r(t) exp(i θ(t))` around `0..2π`
   quantizes phase winding `θ(2π) - θ(0) ∈ 2πℤ` and velocity circulation `∫ v ∈ 2πℤ`, obstructing
   non-integer circulations (e.g. `π`), and bridges monomial circle integrals `(z - z₀)^m` to
   `actualRiemannZeta_normalized_derivative_div_circleIntegral_of_factorization`.
4. **Complex Krein Orthogonality & Exact `EP₂` `1/(4μ)` Projector Blow-Up (`P4.1`–`P4.2`)**:
   Proves Krein orthogonality `conj lam ≠ mu → ⟪J v, w⟫ = 0` on general complex Hilbert spaces
   (forcing non-real eigenmodes and conjugate pairs to be `J`-neutral), and proves exact oblique
   spectral decomposition `H(γ, μ) = (γ + √μ) P_+ + (γ - √μ) P_-` for `μ > 0` with
   `‖P_+‖_F² = 1/2 + 1/(4μ) + μ/4 → +∞` as `μ → 0⁺`.

Notice what remains **open**: the Riemann Hypothesis, analytic continuation of `L(λ, s)` across the
critical strip as an operator supertrace, Weil positivity, and global `J`-definiteness of a
Hilbert–Pólya zeta operator.
-/

noncomputable section

open Complex Real Filter MeasureTheory
open scoped BigOperators Topology ComplexConjugate LSeries.notation ArithmeticFunction InnerProductSpace ENNReal
open InfoGeometry.Topology
open InfoGeometry.Topology.KleinAffineOrbitQuotient
open InfoGeometry.Topology.KleinQuotientDeckInvariants
open InfoGeometry.Topology.KleinBottleQuotient
open InfoGeometry.Canonical.CayleyCriticalLineCircleBridge
open InfoGeometry.Arithmetic.FermionicZetaSeries
open InfoGeometry.Physics.DilationMetaplectic
open InfoGeometry.Canonical.ActualRiemannZetaLogDerivativeCirclePeriodBridge

namespace InfoGeometry.Canonical.KleinPrimonOperatorWallstromKreinBridge

-- ============================================================================
-- SECTION 1: Polarized Punctured Spheres, Poincaré Matching & Klein Seam
-- ============================================================================

section PolarizedPuncturedSpheres

/-- Negatively polarized punctured half-plane `{s : ℂ | Re(s) < 1/2 ∧ s ≠ 0}`. -/
abbrev PolarizedMinusSub : Type :=
  {s : ℂ // s.re < (1 / 2 : ℝ) ∧ s ≠ 0}

/-- Positively polarized punctured half-plane `{s : ℂ | 1/2 < Re(s) ∧ s ≠ 1}`. -/
abbrev PolarizedPlusSub : Type :=
  {s : ℂ // (1 / 2 : ℝ) < s.re ∧ s ≠ 1}

/-- Closed punctured unit disk `{z : ℂ | z ≠ 0 ∧ ‖z‖ ≤ 1}` carrying the boundary seam `‖z‖ = 1`. -/
abbrev ClosedPuncturedDisk : Type :=
  {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1}

private theorem norm_lt_one_iff_normSq_lt_one (z : ℂ) :
    ‖z‖ < 1 ↔ Complex.normSq z < 1 := by
  have hsq : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
  rw [hsq]
  have hn : 0 ≤ ‖z‖ := norm_nonneg z
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

private theorem polarizedMinus_ne_one {s : ℂ} (hs : s.re < (1 / 2 : ℝ)) : s ≠ 1 := by
  intro h
  rw [h, Complex.one_re] at hs
  norm_num at hs

private theorem puncturedDisk_one_add_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : (1 + z : ℂ) ≠ 0 := by
  intro h
  have hzneg : z = -1 := by
    linear_combination h
  rw [hzneg, norm_neg, norm_one] at hz
  exact lt_irrefl (1 : ℝ) hz

private theorem normSq_cayley_lt_one_of_minus (s : PolarizedMinusSub) :
    Complex.normSq (cayleyToFugacity s.val) < 1 :=
  (cayleyToFugacity_normSq_lt_one_iff s.val (polarizedMinus_ne_one s.prop.1)).mpr s.prop.1

private theorem norm_cayley_lt_one_of_minus (s : PolarizedMinusSub) :
    ‖cayleyToFugacity s.val‖ < 1 :=
  (norm_lt_one_iff_normSq_lt_one _).mpr (normSq_cayley_lt_one_of_minus s)

private theorem cayley_ne_zero_of_minus (s : PolarizedMinusSub) :
    cayleyToFugacity s.val ≠ 0 := by
  unfold cayleyToFugacity
  exact div_ne_zero s.prop.2 (sub_ne_zero.mpr (polarizedMinus_ne_one s.prop.1).symm)

private theorem cayleyToTemperature_re_lt_half_of_disk (z : PuncturedDisk) :
    (cayleyToTemperature z.val).re < (1 / 2 : ℝ) := by
  have hz1 : 1 + z.val ≠ 0 := puncturedDisk_one_add_ne_zero z.prop.2
  have hinv : cayleyToFugacity (cayleyToTemperature z.val) = z.val :=
    cayleyToFugacity_cayleyToTemperature z.val hz1
  have hns : Complex.normSq (cayleyToFugacity (cayleyToTemperature z.val)) < 1 := by
    rw [hinv]
    exact (norm_lt_one_iff_normSq_lt_one z.val).mp z.prop.2
  have hne1 : cayleyToTemperature z.val ≠ 1 := by
    intro h
    unfold cayleyToTemperature at h
    have hmul : z.val = 1 + z.val := by
      calc
        z.val = (z.val / (1 + z.val)) * (1 + z.val) := (div_mul_cancel₀ z.val hz1).symm
        _ = 1 * (1 + z.val) := by rw [h]
        _ = 1 + z.val := one_mul _
    have h01 : (0 : ℂ) = 1 := by linear_combination hmul
    exact zero_ne_one h01
  exact (cayleyToFugacity_normSq_lt_one_iff (cayleyToTemperature z.val) hne1).mp hns

private theorem cayleyToTemperature_ne_zero_of_disk (z : PuncturedDisk) :
    cayleyToTemperature z.val ≠ 0 := by
  unfold cayleyToTemperature
  exact div_ne_zero z.prop.1 (puncturedDisk_one_add_ne_zero z.prop.2)

/-- Genuine homeomorphism from the negatively polarized punctured half-plane onto `PuncturedDisk`. -/
def polarizedMinusHomeoPuncturedDisk : PolarizedMinusSub ≃ₜ PuncturedDisk where
  toFun s := ⟨cayleyToFugacity s.val, cayley_ne_zero_of_minus s, norm_cayley_lt_one_of_minus s⟩
  invFun z :=
    ⟨cayleyToTemperature z.val,
      cayleyToTemperature_re_lt_half_of_disk z,
      cayleyToTemperature_ne_zero_of_disk z⟩
  left_inv s := by
    ext
    exact cayleyToTemperature_cayleyToFugacity s.val
      (sub_ne_zero.mpr (polarizedMinus_ne_one s.prop.1).symm)
  right_inv z := by
    ext
    exact cayleyToFugacity_cayleyToTemperature z.val (puncturedDisk_one_add_ne_zero z.prop.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold cayleyToFugacity
    have hval : Continuous (fun s : PolarizedMinusSub => s.val) := continuous_subtype_val
    refine hval.div (continuous_const.sub hval) ?_
    intro s
    exact sub_ne_zero.mpr (polarizedMinus_ne_one s.prop.1).symm
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    unfold cayleyToTemperature
    have hval : Continuous (fun z : PuncturedDisk => z.val) := continuous_subtype_val
    refine hval.div (continuous_const.add hval) ?_
    intro z
    exact puncturedDisk_one_add_ne_zero z.prop.2

private theorem one_sub_conj_plus_prop (s : PolarizedPlusSub) :
    (1 - starRingEnd ℂ s.val).re < (1 / 2 : ℝ) ∧ (1 - starRingEnd ℂ s.val) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith [s.prop.1]
  · intro h
    have hsconj : starRingEnd ℂ s.val = 1 := by
      linear_combination -h
    have hs1 : s.val = 1 := by
      calc
        s.val = starRingEnd ℂ (starRingEnd ℂ s.val) := (Complex.conj_conj s.val).symm
        _ = starRingEnd ℂ 1 := by rw [hsconj]
        _ = 1 := map_one (starRingEnd ℂ)
    exact s.prop.2 hs1

private theorem one_sub_conj_minus_prop (s : PolarizedMinusSub) :
    (1 / 2 : ℝ) < (1 - starRingEnd ℂ s.val).re ∧ (1 - starRingEnd ℂ s.val) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith [s.prop.1]
  · intro h
    have hsconj : starRingEnd ℂ s.val = 0 := by
      linear_combination -h
    have hs0 : s.val = 0 := by
      calc
        s.val = starRingEnd ℂ (starRingEnd ℂ s.val) := (Complex.conj_conj s.val).symm
        _ = starRingEnd ℂ 0 := by rw [hsconj]
        _ = 0 := map_zero (starRingEnd ℂ)
    exact s.prop.2 hs0

/-- Genuine antiunitary homeomorphism exchanging the two polarized punctured spheres via `1 - conj s`. -/
def kreinMirrorHomeo : PolarizedPlusSub ≃ₜ PolarizedMinusSub where
  toFun s := ⟨1 - starRingEnd ℂ s.val, one_sub_conj_plus_prop s⟩
  invFun s := ⟨1 - starRingEnd ℂ s.val, one_sub_conj_minus_prop s⟩
  left_inv s := by
    ext
    change 1 - starRingEnd ℂ (1 - starRingEnd ℂ s.val) = s.val
    rw [map_sub, map_one, Complex.conj_conj]
    ring
  right_inv s := by
    ext
    change 1 - starRingEnd ℂ (1 - starRingEnd ℂ s.val) = s.val
    rw [map_sub, map_one, Complex.conj_conj]
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.sub (Complex.continuous_conj.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.sub (Complex.continuous_conj.comp continuous_subtype_val)

/-- Genuine homeomorphism from the positively polarized punctured half-plane onto `PuncturedDisk`. -/
def polarizedPlusHomeoPuncturedDisk : PolarizedPlusSub ≃ₜ PuncturedDisk :=
  kreinMirrorHomeo.trans polarizedMinusHomeoPuncturedDisk

/-- Genuine `PuncturedRiemannSurface` instance on the `-`-polarized punctured half-plane. -/
instance polarizedMinusPuncturedSurface : PuncturedRiemannSurface PolarizedMinusSub where
  punctureChart := polarizedMinusHomeoPuncturedDisk
  punctureChart_openEmbedding := polarizedMinusHomeoPuncturedDisk.isOpenEmbedding
  metricFactor s := poincareMetricFactor (polarizedMinusHomeoPuncturedDisk s)
  metricFactor_eq_poincare _ := rfl

/-- Genuine `PuncturedRiemannSurface` instance on the `+`-polarized punctured half-plane. -/
instance polarizedPlusPuncturedSurface : PuncturedRiemannSurface PolarizedPlusSub where
  punctureChart := polarizedPlusHomeoPuncturedDisk
  punctureChart_openEmbedding := polarizedPlusHomeoPuncturedDisk.isOpenEmbedding
  metricFactor s := poincareMetricFactor (polarizedPlusHomeoPuncturedDisk s)
  metricFactor_eq_poincare _ := rfl

/-- The Poincaré metric factors on the two polarized punctured spheres match identically across
the antiunitary Krein mirror `kreinMirrorHomeo`. -/
theorem poincareMetricFactor_matches_across_kreinMirror (s : PolarizedPlusSub) :
    PuncturedRiemannSurface.metricFactor (X := PolarizedPlusSub) s =
      PuncturedRiemannSurface.metricFactor (X := PolarizedMinusSub) (kreinMirrorHomeo s) := by
  change poincareMetricFactor (polarizedPlusHomeoPuncturedDisk s) =
    poincareMetricFactor (polarizedMinusHomeoPuncturedDisk (kreinMirrorHomeo s))
  rfl

/-- Radial-logarithmic form of the punctured-disk Poincaré factor in log-radius `t = ln ‖z‖`. -/
theorem poincareMetricFactor_radial_formula (z : PuncturedDisk) :
    poincareMetricFactor z = 1 / (4 * ‖z.val‖ ^ 2 * (Real.log ‖z.val‖) ^ 2) := by
  have hzpos : 0 < ‖z.val‖ := norm_pos_iff.mpr z.prop.1
  unfold poincareMetricFactor
  dsimp only
  have hlog : Real.log (‖z.val‖ ^ 2) = 2 * Real.log ‖z.val‖ := by
    rw [Real.log_pow, Nat.cast_ofNat]
  rw [hlog]
  ring

/-- Seam identification equivalence relation gluing two closed-throat polarized punctured hemispheres
`(false, z)` and `(true, z)` along their boundary circle `‖z‖ = 1` (the critical Krein throat). -/
def kleinGluedSeamRel : (Bool × ClosedPuncturedDisk) → (Bool × ClosedPuncturedDisk) → Prop
  | (b₁, z₁), (b₂, z₂) => (b₁ = b₂ ∧ z₁ = z₂) ∨ (‖z₁.val‖ = 1 ∧ z₁ = z₂)

/-- Topological quotient gluing the `-` and `+` polarized punctured spheres along the critical
throat `‖z‖ = 1`. -/
abbrev GluedPolarizedKleinSpheres : Type :=
  Quot kleinGluedSeamRel

theorem gluedKlein_mk_continuous :
    Continuous (@Quot.mk (Bool × ClosedPuncturedDisk) kleinGluedSeamRel) :=
  continuous_quot_mk

theorem gluedKlein_lift_continuous {Y : Type*} [TopologicalSpace Y]
    (f : (Bool × ClosedPuncturedDisk) → Y)
    (hr : ∀ a b, kleinGluedSeamRel a b → f a = f b)
    (hf : Continuous f) :
    Continuous (Quot.lift f hr) :=
  continuous_quot_lift hr hf

theorem gluedKlein_seam_identifies_sheets (z : ClosedPuncturedDisk) (hz : ‖z.val‖ = 1) :
    Quot.mk kleinGluedSeamRel (false, z) = Quot.mk kleinGluedSeamRel (true, z) :=
  Quot.sound (Or.inr ⟨hz, rfl⟩)

/-- Antipodal Klein glide `(b, z) ↦ (!b, -z)` on the two-sheeted closed punctured disk. -/
def sheetAntipodalGlide (p : Bool × ClosedPuncturedDisk) : Bool × ClosedPuncturedDisk :=
  (!p.1, ⟨-p.2.val, neg_ne_zero.mpr p.2.prop.1, by rw [norm_neg]; exact p.2.prop.2⟩)

theorem sheetAntipodalGlide_continuous : Continuous sheetAntipodalGlide := by
  unfold sheetAntipodalGlide
  refine Continuous.prodMk (continuous_of_discreteTopology.comp continuous_fst) ?_
  refine Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd).neg _

/-- The antipodal Klein glide descends continuously to `GluedPolarizedKleinSpheres`. -/
def gluedKleinAntipodalGlide : GluedPolarizedKleinSpheres → GluedPolarizedKleinSpheres :=
  Quot.lift (fun p => Quot.mk kleinGluedSeamRel (sheetAntipodalGlide p)) (by
    intro a b hab
    rcases a with ⟨b₁, z₁⟩
    rcases b with ⟨b₂, z₂⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨hz1, rfl⟩
    · rfl
    · apply Quot.sound
      refine Or.inr ⟨?_, rfl⟩
      change ‖-z₁.val‖ = 1
      rw [norm_neg]
      exact hz1)

theorem gluedKleinAntipodalGlide_continuous : Continuous gluedKleinAntipodalGlide :=
  continuous_quot_lift _ (continuous_quot_mk.comp sheetAntipodalGlide_continuous)

theorem gluedKleinAntipodalGlide_involutive (x : GluedPolarizedKleinSpheres) :
    gluedKleinAntipodalGlide (gluedKleinAntipodalGlide x) = x := by
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨b, z⟩
    change Quot.mk kleinGluedSeamRel (sheetAntipodalGlide (sheetAntipodalGlide (b, z))) =
      Quot.mk kleinGluedSeamRel (b, z)
    have hid : sheetAntipodalGlide (sheetAntipodalGlide (b, z)) = (b, z) := by
      unfold sheetAntipodalGlide
      ext
      · exact Bool.not_not b
      · change -(-z.val) = z.val
        exact neg_neg z.val
    rw [hid]

/-- Log-polar coordinate readout from `(Bool × ClosedPuncturedDisk)` into the affine Klein covering
plane, turning sheet flip + antipodal rotation `(b, z) ↦ (!b, -z)` (with `b`-signed log-radius
and phase normalized by `π`) into `KleinAffineOrbitQuotient.deckB`. -/
def diskSheetToAffineCover (p : Bool × ClosedPuncturedDisk) :
    InfoGeometry.Topology.KleinAffineOrbitQuotient.Plane :=
  let u : ℝ := if p.1 then -Real.log ‖p.2.val‖ else Real.log ‖p.2.val‖
  let θ : ℝ := Complex.arg p.2.val / Real.pi
  (u, θ)

theorem diskSheetToAffineCover_seam_eq {z : ClosedPuncturedDisk} (hz : ‖z.val‖ = 1) :
    diskSheetToAffineCover (false, z) = diskSheetToAffineCover (true, z) := by
  unfold diskSheetToAffineCover
  dsimp only
  rw [hz, Real.log_one, neg_zero]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem diskSheetToAffineCover_deckB (p : Bool × ClosedPuncturedDisk) :
    quotientMap (deckB (diskSheetToAffineCover p)) =
      quotientMap (diskSheetToAffineCover p) :=
  glide_identified_in_quotient (diskSheetToAffineCover p)

end PolarizedPuncturedSpheres

-- ============================================================================
-- SECTION 2: Greenfield–Marcolli–Teh Type III Operators on ℓ²(ℕ, ℂ)
-- ============================================================================

section TypeIIIPrimonHilbertOperators

/-- Standard separable infinite-dimensional Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev l2Nat : Type :=
  lp (fun _ : ℕ => ℂ) 2

private theorem l2Nat_two_toReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by
  norm_num

private theorem l2Nat_norm_rpow_two (ψ : l2Nat) :
    ‖ψ‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖ψ n‖ ^ (2 : ℝ) := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) ψ
  rw [l2Nat_two_toReal] at h
  exact h

private theorem diagOp_memℓp (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (ψ : l2Nat) : Memℓp (fun n => d n * ψ n) 2 := by
  rw [memℓp_gen_iff (by norm_num), l2Nat_two_toReal]
  have hsumψ : Summable fun n => C ^ 2 * ‖ψ n‖ ^ (2 : ℝ) := by
    have h0 := (lp.memℓp ψ).summable (by norm_num)
    rw [l2Nat_two_toReal] at h0
    exact h0.mul_left (C ^ 2)
  refine hsumψ.of_norm_bounded fun n => ?_
  have hn0 : 0 ≤ ‖d n * ψ n‖ ^ (2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn0, Real.rpow_two, Real.rpow_two, norm_mul, mul_pow]
  have hdn : ‖d n‖ ^ 2 ≤ C ^ 2 := by
    have h0 : 0 ≤ ‖d n‖ := norm_nonneg _
    nlinarith [hd n, hC]
  exact mul_le_mul_of_nonneg_right hdn (sq_nonneg _)

private theorem diagOp_norm_bound (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (ψ : l2Nat) :
    ‖(⟨fun n => d n * ψ n, diagOp_memℓp d C hC hd ψ⟩ : l2Nat)‖ ≤ C * ‖ψ‖ := by
  let out : l2Nat := ⟨fun n => d n * ψ n, diagOp_memℓp d C hC hd ψ⟩
  have hpow : ‖out‖ ^ (2 : ℝ) ≤ (C * ‖ψ‖) ^ (2 : ℝ) := by
    rw [l2Nat_norm_rpow_two out, Real.rpow_two, mul_pow, ← Real.rpow_two ‖ψ‖,
      l2Nat_norm_rpow_two ψ]
    have hsum_out : Summable fun n : ℕ => ‖out n‖ ^ (2 : ℝ) := by
      have h0 := (lp.memℓp out).summable (by norm_num)
      rwa [l2Nat_two_toReal] at h0
    have hsum_ψ : Summable fun n : ℕ => C ^ 2 * ‖ψ n‖ ^ (2 : ℝ) := by
      have h0 := (lp.memℓp ψ).summable (by norm_num)
      rw [l2Nat_two_toReal] at h0
      exact h0.mul_left (C ^ 2)
    have hbound :
        (∑' n : ℕ, ‖out n‖ ^ (2 : ℝ)) ≤ ∑' n : ℕ, C ^ 2 * ‖ψ n‖ ^ (2 : ℝ) := by
      refine Summable.tsum_le_tsum ?_ hsum_out hsum_ψ
      intro n
      change ‖d n * ψ n‖ ^ (2 : ℝ) ≤ C ^ 2 * ‖ψ n‖ ^ (2 : ℝ)
      rw [Real.rpow_two, Real.rpow_two, norm_mul, mul_pow]
      have hdn : ‖d n‖ ^ 2 ≤ C ^ 2 := by
        have h0 : 0 ≤ ‖d n‖ := norm_nonneg _
        nlinarith [hd n, hC]
      exact mul_le_mul_of_nonneg_right hdn (sq_nonneg _)
    have hpull :
        (∑' n : ℕ, C ^ 2 * ‖ψ n‖ ^ (2 : ℝ)) = C ^ 2 * ∑' n : ℕ, ‖ψ n‖ ^ (2 : ℝ) :=
      tsum_mul_left
    rw [hpull] at hbound
    exact hbound
  exact (Real.rpow_le_rpow_iff (norm_nonneg out) (mul_nonneg hC (norm_nonneg ψ))
    (by norm_num)).mp hpow

/-- Bounded diagonal linear operator `ψ ↦ (n ↦ d n * ψ n)` on `ℓ²(ℕ, ℂ)`. -/
def diagOp (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    l2Nat →L[ℂ] l2Nat :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun n => d n * ψ n, diagOp_memℓp d C hC hd ψ⟩
      map_add' := fun ψ₁ ψ₂ => by
        ext n
        change d n * (ψ₁ n + ψ₂ n) = d n * ψ₁ n + d n * ψ₂ n
        ring
      map_smul' := fun c ψ => by
        ext n
        change d n * (c * ψ n) = c * (d n * ψ n)
        ring }
    C (diagOp_norm_bound d C hC hd)

@[simp]
theorem diagOp_apply (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (ψ : l2Nat) (n : ℕ) :
    diagOp d C hC hd ψ n = d n * ψ n := by
  dsimp only [diagOp, LinearMap.mkContinuous]
  rfl

theorem diagOp_comp_diagOp (d₁ d₂ : ℕ → ℂ) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hd₁ : ∀ n, ‖d₁ n‖ ≤ C₁) (hd₂ : ∀ n, ‖d₂ n‖ ≤ C₂)
    (C₁₂ : ℝ) (hC₁₂ : 0 ≤ C₁₂) (hd₁₂ : ∀ n, ‖d₁ n * d₂ n‖ ≤ C₁₂) :
    (diagOp d₁ C₁ hC₁ hd₁).comp (diagOp d₂ C₂ hC₂ hd₂) =
      diagOp (fun n => d₁ n * d₂ n) C₁₂ hC₁₂ hd₁₂ := by
  ext ψ n
  rw [ContinuousLinearMap.comp_apply, diagOp_apply, diagOp_apply, diagOp_apply]
  ring

theorem diagOp_selfAdjoint (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (hreal : ∀ n, star (d n) = d n) (ψ φ : l2Nat) :
    ⟪diagOp d C hC hd ψ, φ⟫_ℂ = ⟪ψ, diagOp d C hC hd φ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  rw [diagOp_apply, diagOp_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul,
    show starRingEnd ℂ (d n) = d n from hreal n]
  ring

theorem inner_single_diagOp_single (d : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (n : ℕ) :
    ⟪lp.single 2 n (1 : ℂ), diagOp d C hC hd (lp.single 2 n (1 : ℂ))⟫_ℂ = d n := by
  rw [lp.inner_single_left, diagOp_apply, lp.single_apply_self, RCLike.inner_apply,
    map_one, mul_one, mul_one]

/-- Liouville grading symmetry `F` acting diagonally on `ℓ²(ℕ, ℂ)` by `λ(n) = (-1)^{Ω(n)}`. -/
def liouvilleGradingOp : l2Nat →L[ℂ] l2Nat :=
  diagOp (fun n => (ArithmeticFunction.liouville n : ℂ)) 1 zero_le_one (fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [ArithmeticFunction.map_zero, Int.cast_zero, norm_zero]
      exact zero_le_one
    · rw [ArithmeticFunction.liouville_apply hn, Int.cast_pow, Int.cast_neg, Int.cast_one,
        norm_pow, norm_neg, norm_one, one_pow])

theorem liouvilleGradingOp_apply (ψ : l2Nat) (n : ℕ) :
    liouvilleGradingOp ψ n = (ArithmeticFunction.liouville n : ℂ) * ψ n := by
  dsimp only [liouvilleGradingOp, diagOp, LinearMap.mkContinuous]
  rfl

theorem liouvilleGradingOp_selfAdjoint (ψ φ : l2Nat) :
    ⟪liouvilleGradingOp ψ, φ⟫_ℂ = ⟪ψ, liouvilleGradingOp φ⟫_ℂ :=
  diagOp_selfAdjoint _ 1 zero_le_one _ (fun n => by
    change starRingEnd ℂ ((ArithmeticFunction.liouville n : ℤ) : ℂ) = _
    exact map_intCast (starRingEnd ℂ) (ArithmeticFunction.liouville n)) ψ φ

theorem liouvilleGradingOp_sq_apply {ψ : l2Nat} {n : ℕ} (hn : n ≠ 0) :
    liouvilleGradingOp (liouvilleGradingOp ψ) n = ψ n := by
  change (ArithmeticFunction.liouville n : ℂ) * ((ArithmeticFunction.liouville n : ℂ) * ψ n) = ψ n
  rw [← mul_assoc, ← Int.cast_mul, ArithmeticFunction.liouville_apply hn]
  have hsq : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors n) *
      ((-1 : ℤ) ^ ArithmeticFunction.cardFactors n) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hsq, Int.cast_one, one_mul]

/-- Primon Gibbs weight `e^{-sH}` on `ℓ²(ℕ, ℂ)`, acting by `n^{-s}` on `n ≥ 1` and `0` on `n = 0`. -/
def primonGibbsOp (s : ℂ) (hs : 0 ≤ s.re) : l2Nat →L[ℂ] l2Nat :=
  diagOp (fun n => if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-s)) 1 zero_le_one (fun n => by
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
      have hre : (-s).re ≤ 0 := by
        rw [Complex.neg_re]
        linarith [hs]
      simp only [hn0, ↓reduceIte]
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn hre)

theorem primonGibbsOp_apply (s : ℂ) (hs : 0 ≤ s.re) (ψ : l2Nat) (n : ℕ) :
    primonGibbsOp s hs ψ n = (if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-s)) * ψ n := by
  dsimp only [primonGibbsOp, diagOp, LinearMap.mkContinuous]
  rfl

theorem liouvilleGradingOp_comm_primonGibbsOp (s : ℂ) (hs : 0 ≤ s.re) :
    liouvilleGradingOp.comp (primonGibbsOp s hs) =
      (primonGibbsOp s hs).comp liouvilleGradingOp := by
  ext ψ n
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change (ArithmeticFunction.liouville n : ℂ) *
      ((if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-s)) * ψ n) =
    (if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-s)) *
      ((ArithmeticFunction.liouville n : ℂ) * ψ n)
  ring

/-- Squarefree fermion projector on `ℓ²(ℕ, ℂ)` projecting onto `{n | Squarefree n}`. -/
def squarefreeProjectorOp : l2Nat →L[ℂ] l2Nat :=
  diagOp fermionicZetaCoeff 1 zero_le_one fermionicZetaCoeff_norm_le_one

theorem squarefreeProjectorOp_idempotent :
    squarefreeProjectorOp.comp squarefreeProjectorOp = squarefreeProjectorOp := by
  ext ψ n
  rw [ContinuousLinearMap.comp_apply]
  change fermionicZetaCoeff n * (fermionicZetaCoeff n * ψ n) = fermionicZetaCoeff n * ψ n
  unfold fermionicZetaCoeff
  by_cases hsq : Squarefree n
  · simp [hsq]
  · simp [hsq]

private theorem primeShift_memℓp (p : ℕ) (hp : p.Prime) (ψ : l2Nat) :
    Memℓp (fun n : ℕ => if p ∣ n then ψ (n / p) else 0) 2 := by
  rw [memℓp_gen_iff (by norm_num), l2Nat_two_toReal]
  have hinj : Function.Injective (fun k : ℕ => p * k) :=
    mul_right_injective₀ hp.ne_zero
  let g : ℕ → ℝ := fun n => ‖if p ∣ n then ψ (n / p) else 0‖ ^ (2 : ℝ)
  have hzero : ∀ n ∉ Set.range (fun k : ℕ => p * k), g n = 0 := by
    intro n hn
    have hndvd : ¬ p ∣ n := fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩
    dsimp [g]
    simp only [hndvd, ↓reduceIte, norm_zero]
    exact Real.zero_rpow (by norm_num)
  have hcomp : (fun k : ℕ => g (p * k)) = fun k : ℕ => ‖ψ k‖ ^ (2 : ℝ) := by
    ext k
    dsimp [g]
    have hdvd : p ∣ p * k := dvd_mul_right p k
    simp only [hdvd, ↓reduceIte, Nat.mul_div_right k hp.pos]
  rw [← Function.Injective.summable_iff hinj hzero, Function.comp_def, hcomp]
  have hsumψ := (lp.memℓp ψ).summable (by norm_num)
  rwa [l2Nat_two_toReal] at hsumψ

private theorem primeShift_norm_eq (p : ℕ) (hp : p.Prime) (ψ : l2Nat) :
    ‖(⟨fun n : ℕ => if p ∣ n then ψ (n / p) else 0, primeShift_memℓp p hp ψ⟩ : l2Nat)‖ = ‖ψ‖ := by
  let out : l2Nat := ⟨fun n : ℕ => if p ∣ n then ψ (n / p) else 0, primeShift_memℓp p hp ψ⟩
  have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
  let g : ℕ → ℝ := fun n => ‖out n‖ ^ (2 : ℝ)
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => p * k) := by
    intro n hn
    change g n ≠ 0 at hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · exfalso
      apply hn
      dsimp [g, out]
      simp only [hdvd, ↓reduceIte, norm_zero]
      exact Real.zero_rpow (by norm_num)
  have htsum : (∑' n : ℕ, ‖out n‖ ^ (2 : ℝ)) = ∑' k : ℕ, ‖ψ k‖ ^ (2 : ℝ) := by
    change (∑' n : ℕ, g n) = _
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun k => ?_
    dsimp [g, out]
    simp only [dvd_mul_right p k, ↓reduceIte, Nat.mul_div_right k hp.pos]
  have hpow : ‖out‖ ^ (2 : ℝ) = ‖ψ‖ ^ (2 : ℝ) := by
    rw [l2Nat_norm_rpow_two out, l2Nat_norm_rpow_two ψ, htsum]
  exact (Real.rpow_left_inj (norm_nonneg out) (norm_nonneg ψ) (by norm_num)).mp hpow

/-- Prime creation / shift isometry `T_p` on `ℓ²(ℕ, ℂ)`: `(T_p ψ)(p k) = ψ k`, `0` otherwise. -/
def primeShiftOp (p : ℕ) (hp : p.Prime) : l2Nat →L[ℂ] l2Nat :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun n => if p ∣ n then ψ (n / p) else 0, primeShift_memℓp p hp ψ⟩
      map_add' := fun ψ₁ ψ₂ => by
        ext n
        by_cases hdvd : p ∣ n
        · change (if p ∣ n then ψ₁ (n / p) + ψ₂ (n / p) else 0) =
            (if p ∣ n then ψ₁ (n / p) else 0) + (if p ∣ n then ψ₂ (n / p) else 0)
          simp [hdvd]
        · change (if p ∣ n then ψ₁ (n / p) + ψ₂ (n / p) else 0) =
            (if p ∣ n then ψ₁ (n / p) else 0) + (if p ∣ n then ψ₂ (n / p) else 0)
          simp [hdvd]
      map_smul' := fun c ψ => by
        ext n
        by_cases hdvd : p ∣ n
        · change (if p ∣ n then c * ψ (n / p) else 0) = c * (if p ∣ n then ψ (n / p) else 0)
          simp [hdvd]
        · change (if p ∣ n then c * ψ (n / p) else 0) = c * (if p ∣ n then ψ (n / p) else 0)
          simp [hdvd] }
    1 (fun ψ => by
      rw [one_mul]
      exact (primeShift_norm_eq p hp ψ).le)

private theorem primeShiftAdjoint_memℓp (p : ℕ) (hp : p.Prime) (ψ : l2Nat) :
    Memℓp (fun k : ℕ => ψ (p * k)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
  exact ((lp.memℓp ψ).summable (by norm_num)).comp_injective hinj

private theorem primeShiftAdjoint_norm_bound (p : ℕ) (hp : p.Prime) (ψ : l2Nat) :
    ‖(⟨fun k : ℕ => ψ (p * k), primeShiftAdjoint_memℓp p hp ψ⟩ : l2Nat)‖ ≤ 1 * ‖ψ‖ := by
  let out : l2Nat := ⟨fun k : ℕ => ψ (p * k), primeShiftAdjoint_memℓp p hp ψ⟩
  have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
  let g : ℕ → ℝ := fun n => if p ∣ n then ‖ψ n‖ ^ (2 : ℝ) else 0
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => p * k) := by
    intro n hn
    change g n ≠ 0 at hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · exfalso
      apply hn
      dsimp [g]
      simp only [hdvd, ↓reduceIte]
  have hsum_ψ : Summable fun n : ℕ => ‖ψ n‖ ^ (2 : ℝ) := by
    have h0 := (lp.memℓp ψ).summable (by norm_num)
    rwa [l2Nat_two_toReal] at h0
  have hsum_g : Summable g := by
    refine hsum_ψ.of_nonneg_of_le (fun n => by dsimp [g]; split_ifs <;> positivity) ?_
    intro n
    dsimp [g]
    split_ifs
    · exact le_rfl
    · positivity
  have htsum_eq : (∑' k : ℕ, ‖ψ (p * k)‖ ^ (2 : ℝ)) = ∑' n : ℕ, g n := by
    have hrew : (fun k : ℕ => ‖ψ (p * k)‖ ^ (2 : ℝ)) = fun k : ℕ => g (p * k) := by
      ext k
      dsimp [g]
      simp only [dvd_mul_right p k, ↓reduceIte]
    rw [hrew]
    exact hinj.tsum_eq hsupp
  have hle : (∑' k : ℕ, ‖ψ (p * k)‖ ^ (2 : ℝ)) ≤ ∑' n : ℕ, ‖ψ n‖ ^ (2 : ℝ) := by
    rw [htsum_eq]
    refine Summable.tsum_le_tsum ?_ hsum_g hsum_ψ
    intro n
    dsimp [g]
    split_ifs
    · exact le_rfl
    · positivity
  have hpow : ‖out‖ ^ (2 : ℝ) ≤ ‖ψ‖ ^ (2 : ℝ) := by
    rw [l2Nat_norm_rpow_two out, l2Nat_norm_rpow_two ψ]
    exact hle
  rw [one_mul]
  exact (Real.rpow_le_rpow_iff (norm_nonneg out) (norm_nonneg ψ) (by norm_num)).mp hpow

/-- Adjoint prime annihilation operator `T_p^*` on `ℓ²(ℕ, ℂ)`: `(T_p^* φ) k = φ (p k)`. -/
def primeShiftAdjointOp (p : ℕ) (hp : p.Prime) : l2Nat →L[ℂ] l2Nat :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun k => ψ (p * k), primeShiftAdjoint_memℓp p hp ψ⟩
      map_add' := fun ψ₁ ψ₂ => by
        ext k
        rfl
      map_smul' := fun c ψ => by
        ext k
        rfl }
    1 (primeShiftAdjoint_norm_bound p hp)

@[simp]
theorem primeShiftOp_apply (p : ℕ) (hp : p.Prime) (ψ : l2Nat) (n : ℕ) :
    primeShiftOp p hp ψ n = if p ∣ n then ψ (n / p) else 0 :=
  rfl

@[simp]
theorem primeShiftAdjointOp_apply (p : ℕ) (hp : p.Prime) (ψ : l2Nat) (k : ℕ) :
    primeShiftAdjointOp p hp ψ k = ψ (p * k) := by
  dsimp only [primeShiftAdjointOp, LinearMap.mkContinuous]
  rfl

/-- Hilbert-space isometry relation `T_p^* ∘ T_p = I` on `ℓ²(ℕ, ℂ)`. -/
theorem primeShiftAdjointOp_comp_primeShiftOp (p : ℕ) (hp : p.Prime) :
    (primeShiftAdjointOp p hp).comp (primeShiftOp p hp) = ContinuousLinearMap.id ℂ l2Nat := by
  ext ψ k
  rw [ContinuousLinearMap.comp_apply, primeShiftAdjointOp_apply, primeShiftOp_apply]
  simp only [dvd_mul_right p k, ↓reduceIte, Nat.mul_div_right k hp.pos]
  rfl

/-- Exact Hilbert-space adjoint relation `⟪T_p ψ, φ⟫ = ⟪ψ, T_p^* φ⟫` on `ℓ²(ℕ, ℂ)`. -/
theorem primeShiftOp_adjoint (p : ℕ) (hp : p.Prime) (ψ φ : l2Nat) :
    ⟪primeShiftOp p hp ψ, φ⟫_ℂ = ⟪ψ, primeShiftAdjointOp p hp φ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
  let g : ℕ → ℂ := fun n => ⟪primeShiftOp p hp ψ n, φ n⟫_ℂ
  have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => p * k) := by
    intro n hn
    change g n ≠ 0 at hn
    by_cases hdvd : p ∣ n
    · rcases hdvd with ⟨k, rfl⟩
      exact ⟨k, rfl⟩
    · exfalso
      apply hn
      dsimp [g]
      simp only [hdvd, ↓reduceIte, map_zero, mul_zero]
  change (∑' n : ℕ, g n) = _
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  dsimp [g]
  simp only [dvd_mul_right p k, ↓reduceIte, Nat.mul_div_right k hp.pos]
  rw [primeShiftAdjointOp_apply]

/-- **Superalgebraic anti-commutation on `ℓ²(ℕ, ℂ)`**:
Every prime shift `T_p` strictly anticommutes with the Liouville grading operator `F`,
i.e. `F ∘ T_p = -(T_p ∘ F)`. -/
theorem liouvilleGradingOp_anticomm_primeShiftOp (p : ℕ) (hp : p.Prime) :
    liouvilleGradingOp.comp (primeShiftOp p hp) =
      -((primeShiftOp p hp).comp liouvilleGradingOp) := by
  ext ψ n
  rw [ContinuousLinearMap.comp_apply]
  change (ArithmeticFunction.liouville n : ℂ) * (if p ∣ n then ψ (n / p) else 0) =
    -(if p ∣ n then (ArithmeticFunction.liouville (n / p) : ℂ) * ψ (n / p) else 0)
  by_cases hdvd : p ∣ n
  · rcases hdvd with ⟨k, rfl⟩
    simp only [dvd_mul_right p k, ↓reduceIte, Nat.mul_div_right k hp.pos]
    rw [ArithmeticFunction.liouville_apply_mul, Int.cast_mul,
      ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp,
      pow_one, Int.cast_neg, Int.cast_one]
    ring
  · simp only [hdvd, ↓reduceIte, mul_zero, neg_zero]

/-- **Hecke primon covariance on `ℓ²(ℕ, ℂ)`**: `e^{-sH} ∘ T_p = p^{-s} • (T_p ∘ e^{-sH})`. -/
theorem primonGibbsOp_comp_primeShiftOp (s : ℂ) (hs : 0 ≤ s.re) (p : ℕ) (hp : p.Prime) :
    (primonGibbsOp s hs).comp (primeShiftOp p hp) =
      ((p : ℂ) ^ (-s)) • ((primeShiftOp p hp).comp (primonGibbsOp s hs)) := by
  ext ψ n
  rw [ContinuousLinearMap.comp_apply]
  change (if n = 0 then (0 : ℂ) else (n : ℂ) ^ (-s)) * (if p ∣ n then ψ (n / p) else 0) =
    (p : ℂ) ^ (-s) * (if p ∣ n then (if n / p = 0 then (0 : ℂ) else ((n / p : ℕ) : ℂ) ^ (-s)) * ψ (n / p) else 0)
  by_cases hdvd : p ∣ n
  · rcases hdvd with ⟨k, rfl⟩
    simp only [dvd_mul_right p k, ↓reduceIte, Nat.mul_div_right k hp.pos]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [mul_zero]
    · have hpk : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk
      simp only [hpk, hk, ↓reduceIte]
      rw [Nat.cast_mul, Complex.cpow_neg, Complex.cpow_neg,
        Complex.cpow_neg, Complex.natCast_mul_natCast_cpow, mul_inv]
      ring
  · simp only [hdvd, ↓reduceIte, mul_zero]

/-- Basis trace functional `Tr(A) := ∑' n, ⟪e_n, A e_n⟫` on bounded operators `A : l2Nat →L[ℂ] l2Nat`. -/
def diagTrace (A : l2Nat →L[ℂ] l2Nat) : ℂ :=
  ∑' n : ℕ, ⟪lp.single 2 n (1 : ℂ), A (lp.single 2 n (1 : ℂ))⟫_ℂ

theorem diagTrace_diagOp_mul_primonGibbsOp (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ n, ‖a n‖ ≤ C)
    (s : ℂ) (hs0 : 0 ≤ s.re) :
    diagTrace ((diagOp a C hC hd).comp (primonGibbsOp s hs0)) = LSeries a s := by
  unfold diagTrace LSeries
  refine tsum_congr fun n => ?_
  rw [ContinuousLinearMap.comp_apply, lp.inner_single_left, diagOp_apply, primonGibbsOp_apply,
    lp.single_apply_self, RCLike.inner_apply, map_one, mul_one, mul_one]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · simp only [hn, ↓reduceIte]
    rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]

/-- Partition-function trace on `ℓ²(ℕ, ℂ)` gives `Tr(e^{-sH}) = ζ(s)` for `1 < Re(s)`. -/
theorem diagTrace_primonGibbsOp_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    diagTrace (primonGibbsOp s (by linarith [hs])) = riemannZeta s := by
  have h1 :
      diagTrace (primonGibbsOp s (by linarith [hs])) = LSeries (fun _ : ℕ => (1 : ℂ)) s := by
    have hcomp :
        primonGibbsOp s (by linarith [hs]) =
          (diagOp (fun _ : ℕ => (1 : ℂ)) 1 zero_le_one (fun _ => by simp)).comp
            (primonGibbsOp s (by linarith [hs])) := by
      ext ψ n
      rw [ContinuousLinearMap.comp_apply, diagOp_apply, one_mul]
    rw [hcomp]
    exact diagTrace_diagOp_mul_primonGibbsOp _ 1 zero_le_one _ s (by linarith [hs])
  rw [h1]
  have hcongr :
      LSeries (fun _ : ℕ => (1 : ℂ)) s =
        LSeries ↗(ArithmeticFunction.zeta : ArithmeticFunction ℂ) s := by
    refine LSeries_congr (fun {n} hn => ?_) s
    simp [hn]
  rw [hcongr]
  exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs

/-- Fermionic sector trace on `ℓ²(ℕ, ℂ)` gives `Tr(P_sqfree e^{-sH}) = ζ(s)/ζ(2s)` for `1 < Re(s)`. -/
theorem diagTrace_squarefree_gibbs_eq_fermionicZeta {s : ℂ} (hs : 1 < s.re) :
    diagTrace (squarefreeProjectorOp.comp (primonGibbsOp s (by linarith [hs]))) =
      riemannZeta s / riemannZeta (2 * s) := by
  have hs0 : 0 ≤ s.re := by linarith [hs]
  change diagTrace ((diagOp fermionicZetaCoeff 1 zero_le_one fermionicZetaCoeff_norm_le_one).comp
    (primonGibbsOp s hs0)) = _
  rw [diagTrace_diagOp_mul_primonGibbsOp]
  exact fermionicZeta_eq_riemannZeta_div hs

private theorem liouvilleCoeff_norm_le (n : ℕ) :
    ‖(ArithmeticFunction.liouville n : ℂ)‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ArithmeticFunction.map_zero, Int.cast_zero, norm_zero]
    exact zero_le_one
  · rw [ArithmeticFunction.liouville_apply hn, Int.cast_pow, Int.cast_neg, Int.cast_one,
      norm_pow, norm_neg, norm_one, one_pow]

/-- **Greenfield–Marcolli–Teh supertrace formula on `ℓ²(ℕ, ℂ)`**:
For `1 < Re(s)`, `Tr(F e^{-sH}) = ζ(2s) / ζ(s)`, and `Tr(F e^{-sH}) ≠ 0`. -/
theorem diagTrace_liouville_gibbs_eq_eta {s : ℂ} (hs : 1 < s.re) :
    diagTrace (liouvilleGradingOp.comp (primonGibbsOp s (by linarith [hs]))) =
      riemannZeta (2 * s) / riemannZeta s ∧
    diagTrace (liouvilleGradingOp.comp (primonGibbsOp s (by linarith [hs]))) ≠ 0 := by
  have hs0 : 0 ≤ s.re := by linarith [hs]
  have hs2 : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith [hs]
  have heta :
      diagTrace (liouvilleGradingOp.comp (primonGibbsOp s hs0)) =
        LSeries (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ)) s :=
    diagTrace_diagOp_mul_primonGibbsOp _ 1 zero_le_one liouvilleCoeff_norm_le s hs0
  have hsum : Summable (fun n => LSeries.term (fun k => (ArithmeticFunction.liouville k : ℂ)) s n) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => liouvilleCoeff_norm_le n) hs
  have hterm_one :
      LSeries.term (fun k => (ArithmeticFunction.liouville k : ℂ)) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero, ArithmeticFunction.liouville_apply_one,
      Int.cast_one, Nat.cast_one, one_cpow, div_one]
  have hterm_mul :
      ∀ {m n : ℕ}, m.Coprime n →
        LSeries.term (fun k => (ArithmeticFunction.liouville k : ℂ)) s (m * n) =
          LSeries.term (fun k => (ArithmeticFunction.liouville k : ℂ)) s m *
          LSeries.term (fun k => (ArithmeticFunction.liouville k : ℂ)) s n := by
    intro m n _
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, ArithmeticFunction.liouville_apply_mul, Int.cast_mul,
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow, div_mul_div_comm]
  have heuler := EulerProduct.eulerProduct_hasProd hterm_one hterm_mul hsum.norm
    (LSeries.term_zero _ _)
  have hprime_tsum (p : Nat.Primes) :
      (∑' e : ℕ, LSeries.term (fun k => (ArithmeticFunction.liouville k : ℂ)) s ((p : ℕ) ^ e)) =
        (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
    have hfun :
        (fun e : ℕ => LSeries.term (fun k => (ArithmeticFunction.liouville k : ℂ)) s ((p : ℕ) ^ e)) =
          fun e : ℕ => (-((p : ℕ) : ℂ) ^ (-s)) ^ e := by
      ext e
      induction e with
      | zero =>
        rw [pow_zero, pow_zero]
        exact hterm_one
      | succ k ih =>
        have hp0 : (p : ℕ) ≠ 0 := p.prop.ne_zero
        have hpk0 : (p : ℕ) ^ k ≠ 0 := pow_ne_zero k hp0
        rw [pow_succ, pow_succ, ← ih]
        rw [LSeries.term_of_ne_zero (mul_ne_zero hpk0 hp0), LSeries.term_of_ne_zero hpk0,
          ArithmeticFunction.liouville_apply_mul, Int.cast_mul, Nat.cast_mul,
          Complex.natCast_mul_natCast_cpow, ← div_mul_div_comm,
          ArithmeticFunction.liouville_apply hp0, ArithmeticFunction.cardFactors_apply_prime p.prop,
          pow_one, Int.cast_neg, Int.cast_one, Complex.cpow_neg, neg_div, one_div]
    have hlt : ‖-((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_neg, Complex.norm_natCast_cpow_of_pos p.prop.pos]
      have hre : (-s).re < 0 := by
        rw [Complex.neg_re]
        linarith [hs]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) hre
    rw [hfun, tsum_geometric_of_norm_lt_one hlt, sub_neg_eq_add]
  have hprod_liouville :
      HasProd (fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹)
        (LSeries (fun n : ℕ => (ArithmeticFunction.liouville n : ℂ)) s) := by
    have hfun :
        (fun p : Nat.Primes =>
          ∑' e : ℕ, LSeries.term (fun k => (ArithmeticFunction.liouville k : ℂ)) s ((p : ℕ) ^ e)) =
          fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ :=
      funext hprime_tsum
    rwa [hfun] at heuler
  have hratio :
      ∀ p : Nat.Primes,
        (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ / (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ =
          (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹ := by
    intro p
    have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    have h2 : ((p : ℕ) : ℂ) ^ (-(2 * s)) = ((p : ℕ) : ℂ) ^ (-s) * ((p : ℕ) : ℂ) ^ (-s) := by
      rw [← Complex.cpow_add _ _ hp0]
      ring_nf
    have hsub : 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := Complex.one_sub_prime_cpow_ne_zero p.prop hs
    have hlt : ‖-((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_neg, Complex.norm_natCast_cpow_of_pos p.prop.pos]
      have hre : (-s).re < 0 := by
        rw [Complex.neg_re]
        linarith [hs]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) hre
    have hadd : 1 + ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
      intro h
      have heq : -((p : ℕ) : ℂ) ^ (-s) = 1 := by linear_combination -h
      rw [heq, norm_one] at hlt
      exact lt_irrefl (1 : ℝ) hlt
    have hdiff :
        1 - ((p : ℕ) : ℂ) ^ (-s) * ((p : ℕ) : ℂ) ^ (-s) =
          (1 - ((p : ℕ) : ℂ) ^ (-s)) * (1 + ((p : ℕ) : ℂ) ^ (-s)) := by ring
    rw [h2, hdiff, div_eq_mul_inv, inv_inv, mul_inv_rev]
    field_simp [hsub, hadd]
  have hdiv := (riemannZeta_eulerProduct_hasProd hs2).div₀ (riemannZeta_eulerProduct_hasProd hs)
    (riemannZeta_ne_zero_of_one_lt_re hs)
  have hprod_zeta :
      HasProd (fun p : Nat.Primes => (1 + ((p : ℕ) : ℂ) ^ (-s))⁻¹)
        (riemannZeta (2 * s) / riemannZeta s) := by
    simpa only [hratio] using hdiv
  have hval :
      diagTrace (liouvilleGradingOp.comp (primonGibbsOp s hs0)) =
        riemannZeta (2 * s) / riemannZeta s := by
    rw [heta]
    exact hprod_liouville.unique hprod_zeta
  refine ⟨hval, ?_⟩
  rw [hval]
  exact div_ne_zero (riemannZeta_ne_zero_of_one_lt_re hs2) (riemannZeta_ne_zero_of_one_lt_re hs)

private theorem conj_primeShiftOp_diagOp (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (p : ℕ) (hp : p.Prime) (ψ : l2Nat) (n : ℕ) :
    primeShiftOp p hp (diagOp a C hC ha (primeShiftAdjointOp p hp ψ)) n =
      if p ∣ n then a (n / p) * ψ n else 0 := by
  rw [primeShiftOp_apply]
  by_cases hdvd : p ∣ n
  · simp only [hdvd, ↓reduceIte, diagOp_apply, primeShiftAdjointOp_apply, Nat.mul_div_cancel' hdvd]
  · simp only [hdvd, ↓reduceIte]

/-- **Untwisted Bost–Connes KMS vs. Twisted Greenfield–Marcolli–Teh KMS prime-scaling laws** on `ℓ²(ℕ, ℂ)`:
under conjugation by the prime shift `A ↦ T_p A T_p^*`, the untwisted Gibbs trace scales by `+p^{-s}`,
while the Liouville-twisted supertrace scales by `-p^{-s}`. -/
theorem bosonic_and_twisted_primeShift_scaling
    (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C)
    {s : ℂ} (hs : 1 < s.re) (p : ℕ) (hp : p.Prime) :
    let A := diagOp a C hC ha
    let Ap := (primeShiftOp p hp).comp (A.comp (primeShiftAdjointOp p hp))
    let Gibbs := primonGibbsOp s (by linarith [hs])
    (diagTrace (Ap.comp Gibbs) / diagTrace Gibbs =
      ((p : ℂ) ^ (-s)) * (diagTrace (A.comp Gibbs) / diagTrace Gibbs)) ∧
    (diagTrace (liouvilleGradingOp.comp (Ap.comp Gibbs)) / diagTrace (liouvilleGradingOp.comp Gibbs) =
      -((p : ℂ) ^ (-s)) *
        (diagTrace (liouvilleGradingOp.comp (A.comp Gibbs)) / diagTrace (liouvilleGradingOp.comp Gibbs))) := by
  dsimp only
  have hs0 : 0 ≤ s.re := by linarith [hs]
  have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
  have hbos :
      diagTrace (((primeShiftOp p hp).comp
          ((diagOp a C hC ha).comp (primeShiftAdjointOp p hp))).comp (primonGibbsOp s hs0)) =
        ((p : ℂ) ^ (-s)) * diagTrace ((diagOp a C hC ha).comp (primonGibbsOp s hs0)) := by
    unfold diagTrace
    let g : ℕ → ℂ := fun n =>
      ⟪lp.single 2 n (1 : ℂ),
        (((primeShiftOp p hp).comp ((diagOp a C hC ha).comp (primeShiftAdjointOp p hp))).comp
          (primonGibbsOp s hs0)) (lp.single 2 n (1 : ℂ))⟫_ℂ
    have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => p * k) := by
      intro n hn
      change g n ≠ 0 at hn
      by_cases hdvd : p ∣ n
      · rcases hdvd with ⟨k, rfl⟩
        exact ⟨k, rfl⟩
      · exfalso
        apply hn
        dsimp [g]
        rw [lp.inner_single_left]
        simp only [conj_primeShiftOp_diagOp, hdvd, ↓reduceIte, inner_zero_right]
    change (∑' n : ℕ, g n) = _
    rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp [g]
    rw [lp.inner_single_left, lp.inner_single_left]
    simp only [conj_primeShiftOp_diagOp, diagOp_apply, primonGibbsOp_apply,
      lp.single_apply_self, dvd_mul_right p k, ↓reduceIte, Nat.mul_div_right k hp.pos]
    rw [RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, mul_one]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [mul_zero]
    · have hpk : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk
      simp only [hpk, hk, ↓reduceIte]
      rw [Nat.cast_mul, Complex.cpow_neg, Complex.cpow_neg,
        Complex.cpow_neg, Complex.natCast_mul_natCast_cpow, mul_inv]
      ring
  have htw :
      diagTrace (liouvilleGradingOp.comp
          (((primeShiftOp p hp).comp ((diagOp a C hC ha).comp (primeShiftAdjointOp p hp))).comp
            (primonGibbsOp s hs0))) =
        -((p : ℂ) ^ (-s)) *
          diagTrace (liouvilleGradingOp.comp ((diagOp a C hC ha).comp (primonGibbsOp s hs0))) := by
    unfold diagTrace
    let g : ℕ → ℂ := fun n =>
      ⟪lp.single 2 n (1 : ℂ),
        (liouvilleGradingOp.comp (((primeShiftOp p hp).comp
          ((diagOp a C hC ha).comp (primeShiftAdjointOp p hp))).comp
            (primonGibbsOp s hs0))) (lp.single 2 n (1 : ℂ))⟫_ℂ
    have hsupp : Function.support g ⊆ Set.range (fun k : ℕ => p * k) := by
      intro n hn
      change g n ≠ 0 at hn
      by_cases hdvd : p ∣ n
      · rcases hdvd with ⟨k, rfl⟩
        exact ⟨k, rfl⟩
      · exfalso
        apply hn
        dsimp [g]
        rw [lp.inner_single_left]
        simp only [liouvilleGradingOp_apply, conj_primeShiftOp_diagOp, hdvd, ↓reduceIte,
          mul_zero, inner_zero_right]
    change (∑' n : ℕ, g n) = _
    rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp [g]
    rw [lp.inner_single_left, lp.inner_single_left]
    simp only [liouvilleGradingOp_apply, conj_primeShiftOp_diagOp, diagOp_apply,
      primonGibbsOp_apply, lp.single_apply_self, dvd_mul_right p k, ↓reduceIte,
      Nat.mul_div_right k hp.pos]
    rw [RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, mul_one]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [mul_zero]
    · have hpk : p * k ≠ 0 := mul_ne_zero hp.ne_zero hk
      simp only [hpk, hk, ↓reduceIte]
      rw [ArithmeticFunction.liouville_apply_mul, Int.cast_mul,
        ArithmeticFunction.liouville_apply hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp,
        pow_one, Int.cast_neg, Int.cast_one, Nat.cast_mul, Complex.cpow_neg, Complex.cpow_neg,
        Complex.cpow_neg, Complex.natCast_mul_natCast_cpow, mul_inv]
      ring
  refine ⟨?_, ?_⟩
  · rw [hbos]
    ring
  · rw [htw]
    ring

end TypeIIIPrimonHilbertOperators

-- ============================================================================
-- SECTION 3: Wallstrom 2πℤ Single-Valuedness Quantization & Obstruction
-- ============================================================================

section WallstromSingleValuednessQuantization

/-- Madelung polar wavefunction `ψ(t) = r(t) exp(i θ(t))`. -/
def madelungWave (r θ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (r t : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)

/-- Periodicity of a nowhere-vanishing Madelung wavefunction implies exact amplitude matching. -/
theorem wallstrom_amplitude_periodic (r θ : ℝ → ℝ)
    (hr0 : 0 < r 0) (hr2 : 0 < r (2 * Real.pi))
    (hsingle : madelungWave r θ (2 * Real.pi) = madelungWave r θ 0) :
    r (2 * Real.pi) = r 0 := by
  have hnorm := congrArg norm hsingle
  unfold madelungWave at hnorm
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr2, abs_of_pos hr0] at hnorm
  exact hnorm

/-- **Wallstrom phase quantization**: single-valuedness `r(2π) e^{iθ(2π)} = r(0) e^{iθ(0)}`
with positive amplitude forces `θ(2π) - θ(0) ∈ 2πℤ`. -/
theorem wallstrom_phase_quantization (r θ : ℝ → ℝ)
    (hr0 : 0 < r 0) (hr2 : 0 < r (2 * Real.pi))
    (hsingle : madelungWave r θ (2 * Real.pi) = madelungWave r θ 0) :
    ∃ k : ℤ, θ (2 * Real.pi) - θ 0 = 2 * Real.pi * (k : ℝ) := by
  have hr_eq : r (2 * Real.pi) = r 0 := wallstrom_amplitude_periodic r θ hr0 hr2 hsingle
  have hne : (r 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
  have hexp : Complex.exp ((θ (2 * Real.pi) : ℂ) * Complex.I) =
      Complex.exp ((θ 0 : ℂ) * Complex.I) := by
    unfold madelungWave at hsingle
    rw [hr_eq] at hsingle
    exact mul_left_cancel₀ hne hsingle
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.mul_re, mul_one, mul_zero, add_zero, sub_zero, zero_mul] at him
  refine ⟨k, ?_⟩
  linarith

/-- **Wallstrom velocity-circulation quantization (KMM Remark 6.30)**:
if `θ' = v` along a closed loop `0..2π`, single-valuedness of `r e^{iθ}` forces `∫ v ∈ 2πℤ`. -/
theorem wallstrom_velocity_circulation_quantized (r θ v : ℝ → ℝ)
    (hr0 : 0 < r 0) (hr2 : 0 < r (2 * Real.pi))
    (hsingle : madelungWave r θ (2 * Real.pi) = madelungWave r θ 0)
    (hderiv : ∀ t ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt θ (v t) t)
    (hint : IntervalIntegrable v MeasureTheory.volume 0 (2 * Real.pi)) :
    ∃ k : ℤ, ∫ t in (0 : ℝ)..(2 * Real.pi), v t = 2 * Real.pi * (k : ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  exact wallstrom_phase_quantization r θ hr0 hr2 hsingle

/-- No positive single-valued Madelung wavefunction on `0..2π` can realize a velocity circulation
`c ∉ 2πℤ`. -/
theorem wallstrom_obstruction_noninteger_circulation (c : ℝ)
    (hc : ¬ ∃ k : ℤ, c = 2 * Real.pi * (k : ℝ)) :
    ¬ ∃ (r θ v : ℝ → ℝ),
      0 < r 0 ∧ 0 < r (2 * Real.pi) ∧
      madelungWave r θ (2 * Real.pi) = madelungWave r θ 0 ∧
      (∀ t ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt θ (v t) t) ∧
      IntervalIntegrable v MeasureTheory.volume 0 (2 * Real.pi) ∧
      ∫ t in (0 : ℝ)..(2 * Real.pi), v t = c := by
  rintro ⟨r, θ, v, hr0, hr2, hsingle, hderiv, hint, hcirc⟩
  obtain ⟨k, hk⟩ := wallstrom_velocity_circulation_quantized r θ v hr0 hr2 hsingle hderiv hint
  apply hc
  refine ⟨k, ?_⟩
  linarith

/-- Explicit half-integer witness (`c = π`) violating Wallstrom quantization. -/
theorem wallstrom_half_integer_obstructed :
    ¬ ∃ k : ℤ, Real.pi = 2 * Real.pi * (k : ℝ) := by
  rintro ⟨k, hk⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (1 : ℝ) = 2 * (k : ℝ) := by
    apply mul_left_cancel₀ hpi
    linarith
  have h1z : (1 : ℤ) = 2 * k := by
    exact_mod_cast h1
  omega

/-- Local monomial factor `(z(t) - z₀)^m` on a circle of radius `R > 0` matches a single-valued
Madelung wavefunction with phase `m t` and exact circulation `2π m`, linking Wallstrom winding to
`actualRiemannZeta_normalized_derivative_div_circleIntegral_of_factorization`. -/
theorem monomial_madelung_circulation_eq_winding (z₀ : ℂ) {R : ℝ} (hR : 0 < R) (m : ℕ)
    (g h : ℂ → ℂ)
    (hm : 0 < m)
    (hfactor : riemannZeta = fun z => (z - z₀) ^ m * g z)
    (hg : DifferentiableOn ℂ g (Metric.closedBall z₀ R))
    (hh : DifferentiableOn ℂ h (Metric.closedBall z₀ R))
    (hg_deriv : ∀ z, HasDerivAt g (h z) z)
    (hg0 : ∀ z, g z ≠ 0) :
    (∀ t : ℝ, (circleMap z₀ R t - z₀) ^ m =
      madelungWave (fun _ => R ^ m) (fun u => (m : ℝ) * u) t) ∧
    (∫ _ in (0 : ℝ)..(2 * Real.pi), (m : ℝ) = 2 * Real.pi * (m : ℝ)) ∧
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
      (∮ z in C(z₀, R), deriv riemannZeta z / riemannZeta z) = (m : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold circleMap madelungWave
    rw [add_sub_cancel_left, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  · exact actualRiemannZeta_normalized_derivative_div_circleIntegral_of_factorization
      z₀ m g h hR hm hfactor hg hh hg_deriv hg0

end WallstromSingleValuednessQuantization

-- ============================================================================
-- SECTION 4: Complex Krein Orthogonality & Exact EP₂ Projector Blow-Up
-- ============================================================================

section ComplexKreinAndEP2BlowUp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded self-adjoint involution `J` defining an indefinite complex Krein inner product `⟪J ·, ·⟫`. -/
def IsComplexKreinSymmetry (J : H →L[ℂ] H) : Prop :=
  (∀ x y : H, ⟪J x, y⟫_ℂ = ⟪x, J y⟫_ℂ) ∧ (∀ x : H, J (J x) = x)

/-- `J`-self-adjointness `⟪J (A x), y⟫ = ⟪J x, A y⟫` on a complex Hilbert space. -/
def IsComplexKreinSelfAdjoint (J A : H →L[ℂ] H) : Prop :=
  ∀ x y : H, ⟪J (A x), y⟫_ℂ = ⟪J x, A y⟫_ℂ

/-- **Complex Krein orthogonality**: eigenvectors of a `J`-self-adjoint operator with non-conjugate
eigenvalues `conj lam ≠ mu` are Krein-orthogonal (`⟪J v, w⟫ = 0`). -/
theorem complex_krein_orthogonality (J A : H →L[ℂ] H)
    (hJA : IsComplexKreinSelfAdjoint J A)
    {v w : H} {lam mu : ℂ}
    (hv : A v = lam • v) (hw : A w = mu • w)
    (hne : starRingEnd ℂ lam ≠ mu) :
    ⟪J v, w⟫_ℂ = 0 := by
  have h1 : ⟪J (A v), w⟫_ℂ = starRingEnd ℂ lam * ⟪J v, w⟫_ℂ := by
    rw [hv, ContinuousLinearMap.map_smul, inner_smul_left]
  have h2 : ⟪J v, A w⟫_ℂ = mu * ⟪J v, w⟫_ℂ := by
    rw [hw, inner_smul_right]
  have heq : (starRingEnd ℂ lam - mu) * ⟪J v, w⟫_ℂ = 0 := by
    have hsym := hJA v w
    rw [h1, h2] at hsym
    linear_combination hsym
  rcases mul_eq_zero.mp heq with hdiff | hinner
  · exact (hne (sub_eq_zero.mp hdiff)).elim
  · exact hinner

/-- Any eigenmode with a non-real eigenvalue of a `J`-self-adjoint operator is strictly `J`-neutral. -/
theorem complex_krein_nonreal_eigenvector_neutral (J A : H →L[ℂ] H)
    (hJA : IsComplexKreinSelfAdjoint J A)
    {v : H} {lam : ℂ} (hv : A v = lam • v) (him : lam.im ≠ 0) :
    ⟪J v, v⟫_ℂ = 0 := by
  have hne : starRingEnd ℂ lam ≠ lam := by
    intro h
    have hre := congrArg Complex.im h
    rw [Complex.conj_im] at hre
    exact him (by linarith)
  exact complex_krein_orthogonality J A hJA hv hv hne

/-- Any `J`-definite eigenmode (`⟪J v, v⟫ ≠ 0`) of a `J`-self-adjoint operator must have a real
eigenvalue (`lam.im = 0`). -/
theorem complex_krein_definite_eigenvector_implies_real_eigenvalue (J A : H →L[ℂ] H)
    (hJA : IsComplexKreinSelfAdjoint J A)
    {v : H} {lam : ℂ} (hv : A v = lam • v) (hdef : ⟪J v, v⟫_ℂ ≠ 0) :
    lam.im = 0 := by
  by_contra him
  exact hdef (complex_krein_nonreal_eigenvector_neutral J A hJA hv him)

/-- Both eigenvectors of a complex-conjugate eigenvalue pair `(lam, conj lam)` with `lam.im ≠ 0`
are `J`-neutral. -/
theorem complex_krein_conjugate_pair_both_neutral (J A : H →L[ℂ] H)
    (hJA : IsComplexKreinSelfAdjoint J A)
    {v w : H} {lam : ℂ} (hv : A v = lam • v) (hw : A w = (starRingEnd ℂ lam) • w)
    (him : lam.im ≠ 0) :
    ⟪J v, v⟫_ℂ = 0 ∧ ⟪J w, w⟫_ℂ = 0 := by
  have him' : (starRingEnd ℂ lam).im ≠ 0 := by
    rw [Complex.conj_im]
    exact neg_ne_zero.mpr him
  exact ⟨complex_krein_nonreal_eigenvector_neutral J A hJA hv him,
    complex_krein_nonreal_eigenvector_neutral J A hJA hw him'⟩

/-- Explicit 4-entry real `2 × 2` matrix carrier for closed-form `EP₂` spectral-projector analysis. -/
@[ext]
structure RealMat2 where
  m00 : ℝ
  m01 : ℝ
  m10 : ℝ
  m11 : ℝ

namespace RealMat2

def add (A B : RealMat2) : RealMat2 :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m10 + B.m10, A.m11 + B.m11⟩

def smul (c : ℝ) (A : RealMat2) : RealMat2 :=
  ⟨c * A.m00, c * A.m01, c * A.m10, c * A.m11⟩

def mul (A B : RealMat2) : RealMat2 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def one : RealMat2 := ⟨1, 0, 0, 1⟩

def zero : RealMat2 := ⟨0, 0, 0, 0⟩

def frobeniusNormSq (A : RealMat2) : ℝ :=
  A.m00 ^ 2 + A.m01 ^ 2 + A.m10 ^ 2 + A.m11 ^ 2

end RealMat2

/-- `EP₂` pitchfork operator `H(γ, μ) = [[γ, 1], [μ, γ]]`. -/
def ep2Pitchfork (γ μ : ℝ) : RealMat2 :=
  ⟨γ, 1, μ, γ⟩

/-- Exact oblique spectral projector `P_+` onto eigenvalue `γ + √μ` for `μ > 0`. -/
def ep2ProjectorPlus (μ : ℝ) : RealMat2 :=
  ⟨1 / 2, 1 / (2 * Real.sqrt μ), Real.sqrt μ / 2, 1 / 2⟩

/-- Exact oblique spectral projector `P_-` onto eigenvalue `γ - √μ` for `μ > 0`. -/
def ep2ProjectorMinus (μ : ℝ) : RealMat2 :=
  ⟨1 / 2, -(1 / (2 * Real.sqrt μ)), -(Real.sqrt μ / 2), 1 / 2⟩

theorem ep2ProjectorPlus_idempotent {μ : ℝ} (hμ : 0 < μ) :
    RealMat2.mul (ep2ProjectorPlus μ) (ep2ProjectorPlus μ) = ep2ProjectorPlus μ := by
  have hrt : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  ext
  · change (1 / 2 : ℝ) * (1 / 2) + (1 / (2 * Real.sqrt μ)) * (Real.sqrt μ / 2) = 1 / 2
    field_simp [hrt]
    ring
  · change (1 / 2 : ℝ) * (1 / (2 * Real.sqrt μ)) + (1 / (2 * Real.sqrt μ)) * (1 / 2) =
      1 / (2 * Real.sqrt μ)
    ring
  · change (Real.sqrt μ / 2) * (1 / 2) + (1 / 2) * (Real.sqrt μ / 2) = Real.sqrt μ / 2
    ring
  · change (Real.sqrt μ / 2) * (1 / (2 * Real.sqrt μ)) + (1 / 2) * (1 / 2) = 1 / 2
    field_simp [hrt]
    ring

theorem ep2ProjectorMinus_idempotent {μ : ℝ} (hμ : 0 < μ) :
    RealMat2.mul (ep2ProjectorMinus μ) (ep2ProjectorMinus μ) = ep2ProjectorMinus μ := by
  have hrt : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  ext
  · change (1 / 2 : ℝ) * (1 / 2) + (-(1 / (2 * Real.sqrt μ))) * (-(Real.sqrt μ / 2)) = 1 / 2
    field_simp [hrt]
    ring
  · change (1 / 2 : ℝ) * (-(1 / (2 * Real.sqrt μ))) + (-(1 / (2 * Real.sqrt μ))) * (1 / 2) =
      -(1 / (2 * Real.sqrt μ))
    ring
  · change (-(Real.sqrt μ / 2)) * (1 / 2) + (1 / 2) * (-(Real.sqrt μ / 2)) = -(Real.sqrt μ / 2)
    ring
  · change (-(Real.sqrt μ / 2)) * (-(1 / (2 * Real.sqrt μ))) + (1 / 2) * (1 / 2) = 1 / 2
    field_simp [hrt]
    ring

theorem ep2Projectors_orthogonal {μ : ℝ} (hμ : 0 < μ) :
    RealMat2.mul (ep2ProjectorPlus μ) (ep2ProjectorMinus μ) = RealMat2.zero := by
  have hrt : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  ext
  · change (1 / 2 : ℝ) * (1 / 2) + (1 / (2 * Real.sqrt μ)) * (-(Real.sqrt μ / 2)) = 0
    field_simp [hrt]
    ring
  · change (1 / 2 : ℝ) * (-(1 / (2 * Real.sqrt μ))) + (1 / (2 * Real.sqrt μ)) * (1 / 2) = 0
    ring
  · change (Real.sqrt μ / 2) * (1 / 2) + (1 / 2) * (-(Real.sqrt μ / 2)) = 0
    ring
  · change (Real.sqrt μ / 2) * (-(1 / (2 * Real.sqrt μ))) + (1 / 2) * (1 / 2) = 0
    field_simp [hrt]
    ring

theorem ep2Projectors_resolution_of_identity (μ : ℝ) :
    RealMat2.add (ep2ProjectorPlus μ) (ep2ProjectorMinus μ) = RealMat2.one := by
  ext
  · change (1 / 2 : ℝ) + (1 / 2) = 1
    ring
  · change (1 / (2 * Real.sqrt μ)) + (-(1 / (2 * Real.sqrt μ))) = 0
    ring
  · change (Real.sqrt μ / 2) + (-(Real.sqrt μ / 2)) = 0
    ring
  · change (1 / 2 : ℝ) + (1 / 2) = 1
    ring

theorem ep2Pitchfork_spectral_decomposition (γ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ep2Pitchfork γ μ =
      RealMat2.add
        (RealMat2.smul (γ + Real.sqrt μ) (ep2ProjectorPlus μ))
        (RealMat2.smul (γ - Real.sqrt μ) (ep2ProjectorMinus μ)) := by
  have hrt : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt (le_of_lt hμ)
  ext
  · change γ = (γ + Real.sqrt μ) * (1 / 2) + (γ - Real.sqrt μ) * (1 / 2)
    ring
  · change (1 : ℝ) = (γ + Real.sqrt μ) * (1 / (2 * Real.sqrt μ)) +
      (γ - Real.sqrt μ) * (-(1 / (2 * Real.sqrt μ)))
    field_simp [hrt]
    ring
  · change μ = (γ + Real.sqrt μ) * (Real.sqrt μ / 2) +
      (γ - Real.sqrt μ) * (-(Real.sqrt μ / 2))
    linarith [hsq]
  · change γ = (γ + Real.sqrt μ) * (1 / 2) + (γ - Real.sqrt μ) * (1 / 2)
    ring

/-- **Exact `EP₂` Frobenius norm / Petermann factor formula**:
`‖P_+‖_F² = 1/2 + 1/(4μ) + μ/4` for `0 < μ`. -/
theorem ep2ProjectorPlus_frobeniusNormSq {μ : ℝ} (hμ : 0 < μ) :
    RealMat2.frobeniusNormSq (ep2ProjectorPlus μ) = 1 / 2 + 1 / (4 * μ) + μ / 4 := by
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
  unfold RealMat2.frobeniusNormSq ep2ProjectorPlus
  dsimp only
  simp only [div_pow, mul_pow, hsq]
  ring

theorem ep2ProjectorPlus_blowup_lower_bound {μ : ℝ} (hμ : 0 < μ) :
    1 / (4 * μ) ≤ RealMat2.frobeniusNormSq (ep2ProjectorPlus μ) := by
  rw [ep2ProjectorPlus_frobeniusNormSq hμ]
  linarith [hμ]

/-- **Unbounded `EP₂` projector blow-up**: as `μ → 0⁺`, `‖P_+(μ)‖_F²` exceeds every bound `M`. -/
theorem ep2ProjectorPlus_unbounded_near_collision (M : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ M < RealMat2.frobeniusNormSq (ep2ProjectorPlus μ) := by
  let den : ℝ := 4 * max M 0 + 4
  have hden : 0 < den := by
    dsimp [den]
    linarith [le_max_right M 0]
  refine ⟨1 / den, one_div_pos.mpr hden, ?_⟩
  have hbound := ep2ProjectorPlus_blowup_lower_bound (one_div_pos.mpr hden)
  have hval : 1 / (4 * (1 / den)) = max M 0 + 1 := by
    dsimp [den]
    field_simp [hden.ne']
  linarith [le_max_left M 0, hbound]

end ComplexKreinAndEP2BlowUp

end InfoGeometry.Canonical.KleinPrimonOperatorWallstromKreinBridge
