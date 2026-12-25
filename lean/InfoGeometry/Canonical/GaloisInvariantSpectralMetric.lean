/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.GaloisSpectralTraceResolvent
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.GaloisInvariantSpectralMetric
open Matrix
open scoped ComplexOrder
open InfoGeometry.Canonical.GaloisPrimeEcho

theorem galoisInvariantMetric_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [A, B] at h01

def weylGaloisMetric {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ g : G, ((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)

theorem weylGaloisMetric_posDef_and_invariant {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) :
    (weylGaloisMetric ρ).PosDef ∧
      ∀ σ : G, ((ρ σ : Matrix (Fin d) (Fin d) ℂ))ᴴ * weylGaloisMetric ρ *
        (ρ σ : Matrix (Fin d) (Fin d) ℂ) = weylGaloisMetric ρ := by
  classical
  constructor
  · unfold weylGaloisMetric
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro g _
    exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit (ρ g).isUnit)
  · intro σ
    unfold weylGaloisMetric
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun g => ?_
    change _ = ((ρ (g * σ) : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ (g * σ) : Matrix (Fin d) (Fin d) ℂ)
    rw [map_mul, Units.val_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Metric-preserving up to a positive scale implies the corresponding spectral radius. -/
theorem metric_scaled_eigenvalue {d : ℕ}
    (H F : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (q : ℝ) (hF : Fᴴ * H * F = (q : ℂ) • H)
    {α : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0) (heig : F *ᵥ v = α • v) :
    ‖α‖ ^ 2 = q := by
  have h : star (F *ᵥ v) ⬝ᵥ (H *ᵥ (F *ᵥ v)) =
      star v ⬝ᵥ ((Fᴴ * H * F) *ᵥ v) := by
    simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul, mulVec_mulVec, Matrix.mul_assoc]
  rw [hF, heig, Matrix.smul_mulVec, Matrix.mulVec_smul, star_smul, smul_dotProduct,
      dotProduct_smul, smul_smul, dotProduct_smul] at h
  have hnorm : star α * α = (‖α‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  rw [hnorm] at h
  have hre := congrArg Complex.re h
  simp only [smul_eq_mul, Complex.re_ofReal_mul] at hre
  have hpos : 0 < (star v ⬝ᵥ (H *ᵥ v)).re := by
    simpa [RCLike.re_to_complex] using hH.re_dotProduct_pos hv
  exact mul_right_cancel₀ hpos.ne' hre

theorem artinGalois_eigenvalue_unit_circle {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G)
    {α : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (heig : (ρ σ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v = α • v) : ‖α‖ = 1 := by
  obtain ⟨hp, hi⟩ := weylGaloisMetric_posDef_and_invariant ρ
  have h := metric_scaled_eigenvalue _ _ hp 1 (by simpa using hi σ) hv heig
  have hsq := congrArg Real.sqrt h
  simpa [Real.sqrt_sq (norm_nonneg α)] using hsq

theorem frobenius_poincare_duality_eigenvalue_pairing
    {n : ℕ} (F J : Matrix (Fin n) (Fin n) ℂ) {q : ℂ}
    (hq : q ≠ 0) (hJ : J.det ≠ 0)
    (hdual : Fᵀ * J * F = q • J) :
    F.det ≠ 0 ∧
      ∀ {α : ℂ}, α ≠ 0 →
        ((α • (1 : Matrix (Fin n) (Fin n) ℂ) - F).det = 0 ↔
          ((q / α) • (1 : Matrix (Fin n) (Fin n) ℂ) - F).det = 0) := by
  have hdet_eq : F.det ^ 2 * J.det = q ^ n * J.det := by
    have hd := congrArg Matrix.det hdual
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Fintype.card_fin] at hd
    linear_combination hd
  have hF2 : F.det ^ 2 = q ^ n := mul_right_cancel₀ hJ hdet_eq
  have hFdet : F.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hF2
    exact pow_ne_zero n hq hF2.symm
  refine ⟨hFdet, fun {α} hα => ?_⟩
  have hmat : (α • (1 : Matrix (Fin n) (Fin n) ℂ) - Fᵀ) * J * F =
      (-α) • (J * ((q / α) • (1 : Matrix (Fin n) (Fin n) ℂ) - F)) := by
    calc (α • (1 : Matrix (Fin n) (Fin n) ℂ) - Fᵀ) * J * F
        = α • (J * F) - Fᵀ * J * F := by
            rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
              Matrix.smul_mul]
      _ = α • (J * F) - q • J := by rw [hdual]
      _ = (-α) • (J * ((q / α) • (1 : Matrix (Fin n) (Fin n) ℂ) - F)) := by
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul]
            have hqα : -α * (q / α) = -q := by field_simp [hα]
            rw [hqα, neg_smul, neg_smul, sub_neg_eq_add, add_comm]
            rfl
  have hdet_rel : (α • (1 : Matrix (Fin n) (Fin n) ℂ) - F).det * J.det * F.det =
      (-α) ^ n * J.det * ((q / α) • (1 : Matrix (Fin n) (Fin n) ℂ) - F).det := by
    have hd := congrArg Matrix.det hmat
    have hT : (α • (1 : Matrix (Fin n) (Fin n) ℂ) - Fᵀ) =
        (α • (1 : Matrix (Fin n) (Fin n) ℂ) - F)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    rw [hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Matrix.det_mul, Fintype.card_fin] at hd
    simpa [mul_assoc] using hd
  have hαn : (-α) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hα)
  constructor
  · intro h0
    rw [h0, zero_mul, zero_mul] at hdet_rel
    exact ((mul_eq_zero.mp hdet_rel.symm).resolve_left (mul_ne_zero hαn hJ))
  · intro h0
    rw [h0, mul_zero] at hdet_rel
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hdet_rel).resolve_right hFdet)).resolve_right hJ)


theorem weil_metric_frobenius_implies_criticalLine {d : ℕ} {q : ℝ} (hq : 1 < q)
    (H F : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (hF : Fᴴ * H * F = (q : ℂ) • H)
    {s : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (heig : F *ᵥ v = Complex.exp ((Real.log q : ℂ) * s) • v) :
    s.re = 1 / 2 := by
  have h := metric_scaled_eigenvalue H F hH q hF hv heig
  apply (weil_frobenius_norm_iff_criticalLine hq s).mp
  have hh := congrArg Real.sqrt h
  simpa [Real.sqrt_sq (norm_nonneg _)] using hh

theorem completedArtinL_hardyZ_real_on_criticalLine
    (L : CompletedArtinLSystem) {θ : ℝ}
    (hphase : Complex.exp (2 * (θ : ℂ) * Complex.I) = L.rootNumber) (t : ℝ) :
    let Z := fun τ : ℝ =>
      Complex.exp (-((θ : ℂ) * Complex.I)) * L.Λ ((1 / 2 : ℂ) + (τ : ℂ) * Complex.I)
    (Z t).im = 0 := by
  intro Z
  let s₀ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hfix : criticalMirror s₀ = s₀ := by
    apply Complex.ext <;> simp [criticalMirror, s₀] <;> norm_num
  have hmir := completedArtinL_criticalMirror L s₀
  rw [hfix, ← hphase] at hmir
  have hconj : star (Z t) = Z t := by
    dsimp [Z]
    change star (Complex.exp (-((θ : ℂ) * Complex.I)) * L.Λ s₀) =
      Complex.exp (-((θ : ℂ) * Complex.I)) * L.Λ s₀
    rw [star_mul', RCLike.star_def, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
    calc Complex.exp ((θ : ℂ) * Complex.I) * (starRingEnd ℂ) (L.Λ s₀)
        = Complex.exp (-((θ : ℂ) * Complex.I)) *
            (Complex.exp (2 * (θ : ℂ) * Complex.I) * star (L.Λ s₀)) := by
            rw [← mul_assoc, ← Complex.exp_add]
            congr 2; ring
      _ = Complex.exp (-((θ : ℂ) * Complex.I)) * L.Λ s₀ := by exact congrArg (fun z => Complex.exp (-((θ : ℂ) * Complex.I)) * z) hmir.symm
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  linarith


open GaloisSpectralTraceResolvent PrimeDrumScatteringAndConvexGenerator

/-- The arithmetic transfer is a scaled isometry in the Galois metric. -/
theorem transfer_metric_scale {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    (transfer ρ p s σ)ᴴ * weylGaloisMetric ρ * transfer ρ p s σ =
      ((‖primeRoundTripAmp p s‖ ^ 2 : ℝ) : ℂ) • weylGaloisMetric ρ := by
  obtain ⟨_, hi⟩ := weylGaloisMetric_posDef_and_invariant ρ
  unfold transfer
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hi σ]
  have h : star (primeRoundTripAmp p s) * primeRoundTripAmp p s =
      (‖primeRoundTripAmp p s‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  rw [h]

theorem transfer_eigenvalue_norm {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G)
    {α : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (heig : transfer ρ p s σ *ᵥ v = α • v) : ‖α‖ = ‖primeRoundTripAmp p s‖ := by
  have hp := (weylGaloisMetric_posDef_and_invariant ρ).1
  have h := metric_scaled_eigenvalue _ _ hp _ (transfer_metric_scale ρ p s σ) hv heig
  have hsq := congrArg Real.sqrt h
  simpa [Real.sqrt_sq (norm_nonneg α), Real.sqrt_sq (norm_nonneg (primeRoundTripAmp p s))] using hsq

theorem transfer_eigenvalue_strict_contraction {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) {p : ℕ} (hp : 2 ≤ p)
    {s : ℂ} (hs : 0 < s.re) (σ : G)
    {α : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (heig : transfer ρ p s σ *ᵥ v = α • v) : ‖α‖ < 1 := by
  rw [transfer_eigenvalue_norm ρ p s σ hv heig]
  exact primeRoundTripAmp_norm_lt_one hp hs

/-- Conditional zero correspondence: the positive metric only localizes zeros
that really are realized by the stated operator. -/
theorem spectral_RH_of_positive_metric {d : ℕ} {q : ℝ} (hq : 1 < q)
    (L : ℂ → ℂ) (nontrivial : ℂ → Prop)
    (H F : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (hF : Fᴴ * H * F = (q : ℂ) • H)
    (realization : ∀ s, L s = 0 → nontrivial s →
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log q : ℂ) * s) • v) :
    ∀ s, L s = 0 → nontrivial s → s.re = 1 / 2 := by
  intro s hz hn
  obtain ⟨v, hv, heig⟩ := realization s hz hn
  exact weil_metric_frobenius_implies_criticalLine hq H F hH hF hv heig

end InfoGeometry.Canonical.GaloisInvariantSpectralMetric
