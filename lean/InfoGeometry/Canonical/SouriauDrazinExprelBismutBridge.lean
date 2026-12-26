/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.SpectralErlangenResolventBerezinian
import InfoGeometry.Canonical.FiveGeneralizationsSynthesis
import InfoGeometry.Canonical.GrandCanonicalSouriauMetric
import InfoGeometry.Canonical.ModularDrazinApplicationsBridge
import InfoGeometry.Spectral.RelativeBirmanKreinSchurBerezinian
import InfoGeometry.Physics.BismutQuillenExprelFamilyIndex
import InfoGeometry.Canonical.ArithmeticDirichletSusceptibility
import InfoGeometry.Canonical.PrimeSouriauThermodynamics
import InfoGeometry.Canonical.PrimeGibbsModularGeometry
import InfoGeometry.Canonical.FaithfulModularDrazin
import InfoGeometry.Canonical.FiniteTomitaKuboMori
import InfoGeometry.Canonical.SouriauThermalSpectralPositivity
import InfoGeometry.Canonical.ChiralBernoulliToddSuperconnectionBridge
import InfoGeometry.Canonical.ChiralHodgePeircePerturbationBridge
import InfoGeometry.Physics.ExceptionalPointChiralCavity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge

open scoped BigOperators Matrix ComplexOrder
open Matrix

noncomputable section

/-! ## 0. Noncommutative Matrix Witnesses (Trap T16) & Constructive Clifford Inhabitants (Trap T17) -/

/-- Explicit non-commutativity witness over `ℝ` in `M₂(ℝ)` (Trap T16). -/
theorem souriau_drazin_noncomm_witness_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit non-commutativity witness over `ℂ` in `M₂(ℂ)` (Trap T16). -/
theorem souriau_drazin_noncomm_witness_complex :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Canonical.FiveGeneralizationsSynthesis.five_gen_noncomm_witness

/-- Constructive witness inhabitant for `SpectralErlangenResolventBerezinian.CliffordModularData 2`. -/
def witnessCliffordModularData2 : SpectralErlangenResolventBerezinian.CliffordModularData 2 where
  J := !![0, -1; 1, 0]
  ε := !![1, 0; 0, -1]
  H := !![2, 0; 0, 2]
  J_sq := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  ε_sq := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  J_ε_anticomm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  H_symm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  J_skew := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  J_H_comm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Embed any `CliffordModularData n` into `CliffordPQ 1 1 n` via `(cliffordK D, D.J)`. -/
def cliffordModularToPQ {n : ℕ}
    (D : SpectralErlangenResolventBerezinian.CliffordModularData n) :
    InfoGeometry.Canonical.FiveGeneralizationsSynthesis.CliffordPQ 1 1 n where
  γ := ![SpectralErlangenResolventBerezinian.cliffordK D, D.J]
  sq_pos := by
    intro i hi
    have hi0 : (i : ℕ) = 0 := Nat.lt_one_iff.mp hi
    have hi' : i = 0 := Fin.ext hi0
    subst hi'
    simpa using SpectralErlangenResolventBerezinian.cliffordK_sq_one D
  sq_neg := by
    intro i hi
    have hi1 : (i : ℕ) = 1 := by omega
    have hi' : i = 1 := Fin.ext hi1
    subst hi'
    simpa using D.J_sq
  anticomm := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · dsimp only [SpectralErlangenResolventBerezinian.cliffordK]
      calc
        (D.J * D.ε) * D.J = D.J * (D.ε * D.J) := by rw [Matrix.mul_assoc]
        _ = D.J * (-(D.J * D.ε)) := by
              have h : D.ε * D.J = -(D.J * D.ε) := by rw [D.J_ε_anticomm, neg_neg]
              rw [h]
        _ = -(D.J * (D.J * D.ε)) := by rw [Matrix.mul_neg]
    · dsimp only [SpectralErlangenResolventBerezinian.cliffordK]
      change D.J * (D.J * D.ε) = -((D.J * D.ε) * D.J)
      calc
        D.J * (D.J * D.ε) = D.J * -(D.ε * D.J) := by nth_rw 1 [D.J_ε_anticomm]
        _ = -(D.J * (D.ε * D.J)) := by rw [Matrix.mul_neg]
        _ = -((D.J * D.ε) * D.J) := by rw [Matrix.mul_assoc]
    · exact False.elim (hij rfl)

/-- Constructive witness inhabitant for `CliffordPQ 1 1 2`. -/
def witnessCliffordPQ112 :
    InfoGeometry.Canonical.FiveGeneralizationsSynthesis.CliffordPQ 1 1 2 :=
  cliffordModularToPQ witnessCliffordModularData2

/-! ## 1. M3 ↔ M4 ↔ M6 ↔ M2 Bridges -/

section SouriauBernoulliToddBKMUmegaki

/-- Each prime mode's generator density factorizes as `(dexpInv(eff * log p) * todd(eff * log p)) / eff²`,
    linking `M3`, `M4`'s `InfoGeometry.Modular.{dexpInv, todd}`, and `M6.prime_oscillator_bernoulli_mul_todd`. -/
theorem primeCavityGeneratorDensity_eq_dexpInv_mul_todd
    {p eff : ℝ} (hp : 1 < p) (heff : 0 < eff) :
    PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity p eff =
      (InfoGeometry.Modular.dexpInv (eff * Real.log p) *
        InfoGeometry.Modular.todd (eff * Real.log p)) / eff ^ 2 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hx : 0 < eff * Real.log p := mul_pos heff (Real.log_pos hp)
  have hbt := InfoGeometry.Spectral.RelativeBirmanKrein.prime_oscillator_bernoulli_mul_todd hp heff
  dsimp only at hbt
  have hdexp : InfoGeometry.Modular.dexpInv (eff * Real.log p) =
      (eff * Real.log p) / (Real.exp (eff * Real.log p) - 1) := by
    rw [InfoGeometry.Modular.dexpInv, InfoGeometry.Modular.exprel_of_ne_zero hx.ne', inv_div]
  have htodd : InfoGeometry.Modular.todd (eff * Real.log p) =
      Real.exp (eff * Real.log p) *
        ((eff * Real.log p) / (Real.exp (eff * Real.log p) - 1)) := by
    rw [InfoGeometry.Modular.todd, hdexp]
  rw [hdexp, htodd, hbt]
  have hpeff_gt1 : 1 < p ^ eff := Real.one_lt_rpow hp heff
  have hpeff_pos : 0 < p ^ eff := Real.rpow_pos_of_pos hp0 eff
  have hneg_lt1 : p ^ (-eff) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos heff)
  have h1 : p ^ (-eff) = (p ^ eff)⁻¹ := Real.rpow_neg hp0.le eff
  have hdens :
      ((Real.log p) ^ 2 * p ^ (-eff)) / (1 - p ^ (-eff)) ^ 2 =
        PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity p eff := by
    unfold PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity
    rw [h1]
    have hne1 : p ^ eff - 1 ≠ 0 := (sub_pos.mpr hpeff_gt1).ne'
    have hne2 : 1 - (p ^ eff)⁻¹ ≠ 0 := by
      rw [← h1]
      exact (sub_pos.mpr hneg_lt1).ne'
    field_simp [hpeff_pos.ne', hne1, hne2]
  rw [hdens, mul_div_cancel_left₀ _ (pow_ne_zero 2 heff.ne')]

/-- Grand-Canonical Bernoulli–Todd susceptibility factorization for `M3.directionalHessian`
    at any admissible `(β, ν)`. -/
theorem grandCanonical_directionalHessian_bernoulli_todd
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble) {β ν : ℝ}
    (h : InfoGeometry.Canonical.GrandCanonicalSouriauMetric.admissible P β ν) (a b : ℝ) :
    InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β ν a b =
      ∑ p ∈ P.primes,
        ((InfoGeometry.Modular.dexpInv
            (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν * Real.log p) *
          InfoGeometry.Modular.todd
            (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν * Real.log p)) /
          (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν) ^ 2) *
        (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.slope p a b) ^ 2 := by
  unfold InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [primeCavityGeneratorDensity_eq_dexpInv_mul_todd (P.prime_gt_one hp) (h p hp)]

/-- Specialization at zero chemical potential `ν = 0` and direction `(a, b) = (1, 0)`:
    `β² * directionalHessian P β 0 1 0 = ∑ p ∈ P.primes, dexpInv (β log p) * todd (β log p)`. -/
theorem grandCanonical_directionalHessian_zero_chem_bernoulli_todd
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble) {β : ℝ} (hβ : 0 < β) :
    β ^ 2 * InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0 =
      ∑ p ∈ P.primes,
        InfoGeometry.Modular.dexpInv (β * Real.log p) *
          InfoGeometry.Modular.todd (β * Real.log p) := by
  have hadm : InfoGeometry.Canonical.GrandCanonicalSouriauMetric.admissible P β 0 := by
    intro p _
    simpa [InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective] using hβ
  rw [grandCanonical_directionalHessian_bernoulli_todd P hadm 1 0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective,
    InfoGeometry.Canonical.GrandCanonicalSouriauMetric.slope, zero_div, sub_zero, one_pow, mul_one]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 hβ.ne')

/-- Diagonal BKM kernel inverse `(M4.bkmKernel p p (i, i))⁻¹ = (p i)⁻¹` matches the
    Kubo–Mori Fisher second-variation coefficient `f2 0 = h² / p i` in `M2.umegaki_kuboMori_amari_variations`. -/
theorem bkmKernel_diag_inv_eq_amari_kuboMori {ι : Type*} (p : ι → ℝ) (i : ι)
    (hp : 0 < p i) (h : ℝ) :
    (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p (i, i))⁻¹ = (p i)⁻¹ ∧
      let f : ℝ → ℝ :=
        fun t => p i * (Real.log (p i) - Real.log (p i + t * h)) - p i + (p i + t * h)
      let f1 : ℝ → ℝ := fun t => h - p i * h / (p i + t * h)
      HasDerivAt f (f1 0) 0 ∧
        HasDerivAt f1 (h ^ 2 *
          (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p (i, i))⁻¹) 0 := by
  have hdiag :
      (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p (i, i))⁻¹ = (p i)⁻¹ := by
    rw [InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel_diag p i]
  have hamari :=
    InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegaki_kuboMori_amari_variations hp h
  refine ⟨hdiag, hamari.1, ?_⟩
  rw [hdiag, ← div_eq_mul_inv, ← hamari.2.2.2.2]
  exact hamari.2.1

private lemma mat_mul_eq_one_comm {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {A B : Matrix n n 𝕜} (h : A * B = 1) : B * A = 1 := by
  have hdet : IsUnit A.det :=
    isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩
  have hBAinv : B = A⁻¹ := by
    calc
      B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hdet]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hBAinv]
  exact Matrix.nonsing_inv_mul A hdet

private lemma trace_diag_unitary_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1) (r : ι → ℝ) :
    Matrix.trace (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ) = ((∑ i : ι, r i : ℝ) : ℂ) := by
  have hUU : Uᴴ * U = 1 := mat_mul_eq_one_comm hU
  rw [Matrix.trace_mul_comm (U * Matrix.diagonal (fun i => (r i : ℂ))) Uᴴ,
      ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]

/-- Lift `M4.bkm_cramer_rao_bound` to unitarily diagonalized density matrices `U * diagonal p * Uᴴ`
    and `U * diagonal q * Uᴴ` paired with nonnegative Umegaki Bregman divergence. -/
theorem bkm_cramer_rao_umegaki_diagonalized
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U * Uᴴ = 1)
    {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hp_sum : ∑ i : ι, p i = 1) (hq_sum : ∑ i : ι, q i = 1)
    (v a : ι × ι → ℝ) (hunbiased : ∑ m : ι × ι, v m * a m = 1) :
    let ρ := U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ
    let σ := U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ
    ρ.IsHermitian ∧ σ.IsHermitian ∧
      Matrix.trace ρ = 1 ∧ Matrix.trace σ = 1 ∧
      0 ≤ ∑ i : ι, InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm (p i) (q i) ∧
      (∑ i : ι, InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm (p i) (q i) = 0 ↔
        p = q) ∧
      ∑ i : ι, InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm (p i) (q i) =
        ∑ i : ι, p i * (Real.log (p i) - Real.log (q i)) ∧
      1 ≤ (∑ m : ι × ι,
          InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p q m * (v m) ^ 2) *
        (∑ m : ι × ι,
          (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p q m)⁻¹ * (a m) ^ 2) := by
  intro ρ σ
  have herm_diag : ∀ r : ι → ℝ,
      (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ).IsHermitian := by
    intro r
    change (U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ)ᴴ =
      U * Matrix.diagonal (fun i => (r i : ℂ)) * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
  have htr_p : Matrix.trace ρ = 1 := by
    dsimp only [ρ]
    rw [trace_diag_unitary_aux U hU p, hp_sum, Complex.ofReal_one]
  have htr_q : Matrix.trace σ = 1 := by
    dsimp only [σ]
    rw [trace_diag_unitary_aux U hU q, hq_sum, Complex.ofReal_one]
  have hum_nn :
      0 ≤ ∑ i : ι, InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm (p i) (q i) :=
    Finset.sum_nonneg fun i _ =>
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm_nonneg (hp i) (hq i)
  have hum_zero :
      ∑ i : ι, InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm (p i) (q i) = 0 ↔
        p = q := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm_nonneg (hp i) (hq i))]
    constructor
    · intro hz
      funext i
      exact (InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm_eq_zero_iff
        (hp i) (hq i)).mp (hz i (Finset.mem_univ i))
    · intro hpq i _
      rw [hpq]
      exact (InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm_eq_zero_iff
        (hq i) (hq i)).mpr rfl
  have hum_kl :
      ∑ i : ι, InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm (p i) (q i) =
        ∑ i : ι, p i * (Real.log (p i) - Real.log (q i)) := by
    have hterm :
        (∑ i : ι, InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm (p i) (q i)) =
          ∑ i : ι, (p i * (Real.log (p i) - Real.log (q i)) - p i + q i) := rfl
    simp_rw [InfoGeometry.Canonical.FiveGeneralizationsSynthesis.umegakiTerm,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, hp_sum, hq_sum]
    ring
  exact ⟨herm_diag p, herm_diag q, htr_p, htr_q, hum_nn, hum_zero, hum_kl,
    InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkm_cramer_rao_bound hq v a hunbiased⟩

/-- Finite mode-cutoff energies `ε_p(m) = m * log p` on `Fin (M + 1)`. -/
def primeModeEnergies (p M : ℕ) : Fin (M + 1) → ℝ :=
  fun m => (m : ℝ) * Real.log p

/-- Exact geometric partial sum identity for `M4.partitionZ` on truncated prime-oscillator modes. -/
theorem partitionZ_primeMode_geom (p M : ℕ) (hp : 1 < (p : ℝ)) {β : ℝ} (hβ : 0 < β) :
    InfoGeometry.Canonical.ModularDrazinApplicationsBridge.partitionZ
        Finset.univ (primeModeEnergies p M) β =
      (1 - ((p : ℝ) ^ (-β)) ^ (M + 1)) / (1 - (p : ℝ) ^ (-β)) := by
  have hp0 : 0 < (p : ℝ) := lt_trans zero_lt_one hp
  have hr_lt : (p : ℝ) ^ (-β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hβ)
  have hne : (p : ℝ) ^ (-β) ≠ 1 := ne_of_lt hr_lt
  unfold InfoGeometry.Canonical.ModularDrazinApplicationsBridge.partitionZ primeModeEnergies
  have hterm :
      (∑ m : Fin (M + 1), Real.exp (-β * ((m : ℝ) * Real.log p))) =
        ∑ m ∈ Finset.range (M + 1), ((p : ℝ) ^ (-β)) ^ m := by
    rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ => ((p : ℝ) ^ (-β)) ^ m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Real.rpow_def_of_pos hp0, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hterm, geom_sum_eq hne]
  have hne' : 1 - (p : ℝ) ^ (-β) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hne'' : (p : ℝ) ^ (-β) - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hne', hne'']
  ring

/-- `M4.massieuΨ` on truncated prime-oscillator modes splits into finite-cutoff correction plus `M3`'s
    `primeCavityLogPotential`. -/
theorem massieuΨ_primeMode_eq (p M : ℕ) (hp : 1 < (p : ℝ)) {β : ℝ} (hβ : 0 < β) :
    InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
        Finset.univ (primeModeEnergies p M) β =
      Real.log (1 - ((p : ℝ) ^ (-β)) ^ (M + 1)) +
        PrimeDrumScatteringAndConvexGenerator.primeCavityLogPotential p β := by
  have hr_pos : 0 < (p : ℝ) ^ (-β) := Real.rpow_pos_of_pos (lt_trans zero_lt_one hp) (-β)
  have hr_lt : (p : ℝ) ^ (-β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hβ)
  have hpow_lt : ((p : ℝ) ^ (-β)) ^ (M + 1) < 1 :=
    pow_lt_one₀ hr_pos.le hr_lt (Nat.succ_ne_zero M)
  have hnum_pos : 0 < 1 - ((p : ℝ) ^ (-β)) ^ (M + 1) := sub_pos.mpr hpow_lt
  have hden_pos : 0 < 1 - (p : ℝ) ^ (-β) := sub_pos.mpr hr_lt
  unfold InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
    PrimeDrumScatteringAndConvexGenerator.primeCavityLogPotential
  rw [partitionZ_primeMode_geom p M hp hβ, Real.log_div hnum_pos.ne' hden_pos.ne']
  ring

/-- `M3 ↔ M4` finite-cutoff derivative & thermodynamic limit:
    every truncated prime mode obeys `M4.massieuΨ_hasDerivAt` and `M4.neg_meanE_hasDerivAt`,
    and as `M → ∞` the summed truncated Massieu potentials converge to `M3.massieu P β ν`. -/
theorem massieuΨ_primeMode_deriv_and_tendsto
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble) {β ν : ℝ}
    (h : InfoGeometry.Canonical.GrandCanonicalSouriauMetric.admissible P β ν) :
    (∀ M : ℕ, ∀ p ∈ P.primes,
      HasDerivAt
        (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
          Finset.univ (primeModeEnergies p M))
        (-InfoGeometry.Canonical.ModularDrazinApplicationsBridge.meanE
          Finset.univ (primeModeEnergies p M)
          (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν))
        (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν) ∧
      HasDerivAt
        (fun b => -InfoGeometry.Canonical.ModularDrazinApplicationsBridge.meanE
          Finset.univ (primeModeEnergies p M) b)
        (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.gibbsVariance
          Finset.univ (primeModeEnergies p M)
          (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν))
        (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν) ∧
      0 ≤ InfoGeometry.Canonical.ModularDrazinApplicationsBridge.gibbsVariance
          Finset.univ (primeModeEnergies p M)
          (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν)) ∧
    Filter.Tendsto
      (fun M : ℕ => ∑ p ∈ P.primes,
        InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
          Finset.univ (primeModeEnergies p M)
          (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν))
      Filter.atTop
      (nhds (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.massieu P β ν)) := by
  refine ⟨fun M p _ => ?_, ?_⟩
  · have hE : (Finset.univ : Finset (Fin (M + 1))).Nonempty := Finset.univ_nonempty
    exact ⟨InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ_hasDerivAt hE _ _,
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.neg_meanE_hasDerivAt hE _ _,
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.gibbsVariance_nonneg hE _ _⟩
  · unfold InfoGeometry.Canonical.GrandCanonicalSouriauMetric.massieu
    have hsum_lim : ∀ S : Finset ℕ,
        (∀ p ∈ S, p ∈ P.primes) →
        Filter.Tendsto
          (fun M : ℕ => ∑ p ∈ S,
            InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
              Finset.univ (primeModeEnergies p M)
              (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν))
          Filter.atTop
          (nhds (∑ p ∈ S,
            PrimeDrumScatteringAndConvexGenerator.primeCavityLogPotential p
              (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν))) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.sum_empty]
        exact tendsto_const_nhds
      | @insert p S hpS ih =>
        intro hmem
        simp only [Finset.sum_insert hpS]
        have hpP : p ∈ P.primes := hmem p (Finset.mem_insert_self p S)
        have hp1 := P.prime_gt_one hpP
        have heff := h p hpP
        let r := (p : ℝ) ^ (-InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν)
        have hr_pos : 0 < r := Real.rpow_pos_of_pos (lt_trans zero_lt_one hp1) _
        have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos heff)
        have hr_lim : Filter.Tendsto (fun M : ℕ => r ^ (M + 1)) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).comp (Filter.tendsto_add_atTop_nat 1)
        have h1r_lim : Filter.Tendsto (fun M : ℕ => 1 - r ^ (M + 1)) Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub hr_lim
        have hlog_lim :
            Filter.Tendsto (fun M : ℕ => Real.log (1 - r ^ (M + 1))) Filter.atTop (nhds 0) := by
          have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
          simpa [Function.comp_def, Real.log_one] using
            (Real.continuousAt_log h10).tendsto.comp h1r_lim
        have hhead :
            Filter.Tendsto
              (fun M : ℕ =>
                InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
                  Finset.univ (primeModeEnergies p M)
                  (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν))
              Filter.atTop
              (nhds (PrimeDrumScatteringAndConvexGenerator.primeCavityLogPotential p
                (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν))) := by
          have hlim :
              Filter.Tendsto
                (fun M : ℕ =>
                  Real.log (1 - r ^ (M + 1)) +
                    PrimeDrumScatteringAndConvexGenerator.primeCavityLogPotential p
                      (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν))
                Filter.atTop
                (nhds (PrimeDrumScatteringAndConvexGenerator.primeCavityLogPotential p
                  (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective p β ν))) := by
            simpa using hlog_lim.add tendsto_const_nhds
          exact hlim.congr fun M => (massieuΨ_primeMode_eq p M hp1 heff).symm
        exact hhead.add (ih fun q hq => hmem q (Finset.mem_insert_of_mem hq))
    exact hsum_lim P.primes fun _ hp => hp

end SouriauBernoulliToddBKMUmegaki

/-! ## 2. M4 ↔ M7 ↔ M1 ↔ M2 ↔ M6 Bridges -/

section NilpotentExprelCliffordBismutPeirce

private lemma algebraMap_rat_mul_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (q : ℚ) (M : Matrix n n 𝕜) :
    algebraMap ℚ (Matrix n n 𝕜) q * M = q • M := by
  rw [← Algebra.smul_def]

/-- Truncated nilpotent `matExprel` and `NormedSpace.exp` coincide with `InfoGeometry.Modular.nilpotentExprel`
    and `InfoGeometry.Modular.nilpotentExp` whenever `X ^ k = 0` (`1 ≤ k`). -/
theorem matExprel_eq_nilpotentExprel {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {X : Matrix n n 𝕜} {k : ℕ} (hk : 1 ≤ k) (hX : X ^ k = 0) :
    InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel X =
        InfoGeometry.Modular.nilpotentExprel X k ∧
      NormedSpace.exp X = InfoGeometry.Modular.nilpotentExp X k ∧
      X * InfoGeometry.Modular.nilpotentExprel X k = InfoGeometry.Modular.nilpotentExp X k - 1 := by
  have hpow0 : ∀ m : ℕ, m ∉ Finset.range k → X ^ m = 0 := by
    intro m hm
    have hkm : k ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
    exact InfoGeometry.Modular.pow_eq_zero_of_ge hX hkm
  have hexprel :
      InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel X =
        InfoGeometry.Modular.nilpotentExprel X k := by
    unfold InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.matExprel
      InfoGeometry.Modular.nilpotentExprel
    rw [tsum_eq_sum (s := Finset.range k)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [algebraMap_rat_mul_eq_smul, one_div]
    · intro m hm
      rw [hpow0 m hm, smul_zero]
  have hexp : NormedSpace.exp X = InfoGeometry.Modular.nilpotentExp X k := by
    rw [NormedSpace.exp_eq_tsum_rat]
    dsimp only
    unfold InfoGeometry.Modular.nilpotentExp
    rw [tsum_eq_sum (s := Finset.range k)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [algebraMap_rat_mul_eq_smul, one_div]
    · intro m hm
      rw [hpow0 m hm, smul_zero]
  exact ⟨hexprel, hexp, InfoGeometry.Modular.nilpotent_mul_exprel X hk hX⟩

/-- Apply `M4.lie_magnus_drazin_inversion` to `(-t) • T.N_Δ` in `M7.ChiralDiracDrazinTriple`,
    and localize both `nilpotentTodd` and `nilpotentBernoulli` supertraces onto `Tr(Γ Q) = Tr(Γ)`. -/
theorem chiral_triple_nilpotent_magnus_supertrace
    {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (T : InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple n 𝕜)
    (hk : 2 ≤ T.k) (t : 𝕜) :
    let N := (-t) • T.N_Δ
    N ^ T.k = 0 ∧
      InfoGeometry.Modular.nilpotentBernoulli N T.k * InfoGeometry.Modular.nilpotentExprel N T.k = 1 ∧
      InfoGeometry.Modular.nilpotentExprel N T.k * InfoGeometry.Modular.nilpotentBernoulli N T.k = 1 ∧
      InfoGeometry.Modular.nilpotentTodd N T.k - InfoGeometry.Modular.nilpotentBernoulli N T.k = N ∧
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentTodd N T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentBernoulli N T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q) ∧
      Matrix.trace (T.Γ * T.Q) = Matrix.trace T.Γ := by
  intro N
  have hnil : N ^ T.k = 0 := by
    dsimp only [N]
    rw [smul_pow, T.nilpotent_N_Δ, smul_zero]
  have hinv := InfoGeometry.Canonical.ModularDrazinApplicationsBridge.lie_magnus_drazin_inversion
    N hk hnil
  have hcoeff_kill : ∀ c : ℕ → ℚ, c 0 = 1 →
      Matrix.trace (T.Γ *
        ((∑ j ∈ Finset.range T.k, algebraMap ℚ (Matrix n n 𝕜) (c j) * N ^ j) * T.Q)) =
        Matrix.trace (T.Γ * T.Q) := by
    intro c hc0
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ T.k)
    rw [hm, Finset.sum_range_succ', pow_zero, hc0, map_one, one_mul, add_mul, one_mul,
        mul_add, Matrix.trace_add]
    have htail :
        Matrix.trace (T.Γ *
          ((∑ x ∈ Finset.range m, algebraMap ℚ (Matrix n n 𝕜) (c (x + 1)) * N ^ (x + 1)) *
            T.Q)) = 0 := by
      rw [Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hterm :
          T.Γ * ((algebraMap ℚ (Matrix n n 𝕜) (c (x + 1)) * N ^ (x + 1)) * T.Q) =
            (c (x + 1)) • ((-t) ^ (x + 1) • (T.Γ * (T.N_Δ ^ (x + 1) * T.Q))) := by
        simp only [N, smul_pow, algebraMap_rat_mul_eq_smul, Matrix.smul_mul, Matrix.mul_smul]
        rw [smul_comm]
      rw [hterm, Matrix.trace_smul, Matrix.trace_smul, T.supertrace_laplacian_radical_succ_pow_zero x,
          smul_zero, smul_zero]
    rw [htail, zero_add]
  have hTodd :
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentTodd N T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q) := by
    unfold InfoGeometry.Modular.nilpotentTodd
    exact hcoeff_kill (fun j => bernoulli' j / (j.factorial : ℚ)) (by simp)
  have hBern :
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentBernoulli N T.k * T.Q)) =
        Matrix.trace (T.Γ * T.Q) := by
    unfold InfoGeometry.Modular.nilpotentBernoulli
    exact hcoeff_kill (fun j => bernoulli j / (j.factorial : ℚ)) (by simp)
  exact ⟨hnil, hinv.1, hinv.2.1, hinv.2.2, hTodd, hBern, T.supertrace_harmonic_eq_supertrace⟩

/-- Chiral vs unweighted trace contrast (`M4.unweighted_todd_eq_bernoulli_trace` vs
    `M7.supertrace_harmonic_eq_supertrace` on `M7.witnessTriple3`):
    without chiral weighting `Γ`, relative generators and nilpotent radicals have zero trace,
    whereas chiral weighting preserves the nonzero topological index `Tr(Γ Q) = 1`. -/
theorem chiral_vs_unweighted_trace_contrast (f : Fin 3 → ℝ) (t : ℝ) :
    let T := InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3 ℝ
    (∑ i : Fin 3, ∑ j : Fin 3, (f i - f j) = 0) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, InfoGeometry.Modular.todd (f i - f j) =
        ∑ i : Fin 3, ∑ j : Fin 3, InfoGeometry.Modular.dexpInv (f i - f j)) ∧
      Matrix.trace T.N_Δ = 0 ∧
      Matrix.trace (InfoGeometry.Modular.nilpotentTodd ((-t) • T.N_Δ) T.k) =
        Matrix.trace (InfoGeometry.Modular.nilpotentBernoulli ((-t) • T.N_Δ) T.k) ∧
      Matrix.trace (T.Γ * T.Q) = 1 ∧
      Matrix.trace (T.Γ * T.Q) ≠ 0 ∧
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentTodd ((-t) • T.N_Δ) T.k * T.Q)) = 1 ∧
      Matrix.trace (T.Γ * (InfoGeometry.Modular.nilpotentBernoulli ((-t) • T.N_Δ) T.k * T.Q)) = 1 := by
  intro T
  have hT_nonvac := InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.witnessTriple3_nonvacuous ℝ
  have hmag := chiral_triple_nilpotent_magnus_supertrace T (by decide : 2 ≤ T.k) t
  have hN_Δ_tr : Matrix.trace T.N_Δ = 0 := by
    have h1 : T.N_Δ = T.Δ * T.Q := rfl
    have hd_eq : T.d = !![0, 0, 0; 1, 0, 0; 0, 0, 0] := rfl
    have hdelta_eq : T.δ = !![0, 0, 0; 0, 0, 0; 0, 1, 0] := rfl
    have hdd_eq : T.D_D = 0 := rfl
    have htr : Matrix.trace (T.Δ * T.Q) = 0 := by
      unfold InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.Δ
        InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.Q
        InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.D
      rw [hd_eq, hdelta_eq, hdd_eq]
      norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
    rw [h1, htr]
  have hunw_diff :
      Matrix.trace (InfoGeometry.Modular.nilpotentTodd ((-t) • T.N_Δ) T.k) =
        Matrix.trace (InfoGeometry.Modular.nilpotentBernoulli ((-t) • T.N_Δ) T.k) := by
    apply sub_eq_zero.mp
    rw [← Matrix.trace_sub, hmag.2.2.2.1, Matrix.trace_smul, hN_Δ_tr, smul_zero]
  have hΓQ : Matrix.trace (T.Γ * T.Q) = 1 :=
    T.supertrace_harmonic_eq_supertrace.trans hT_nonvac.1
  refine ⟨InfoGeometry.Canonical.ModularDrazinApplicationsBridge.unweighted_rel_generator_trace_zero f,
    InfoGeometry.Canonical.ModularDrazinApplicationsBridge.unweighted_todd_eq_bernoulli_trace f,
    hN_Δ_tr, hunw_diff, hΓQ, by rw [hΓQ]; exact one_ne_zero, ?_, ?_⟩
  · exact hmag.2.2.2.2.1.trans hΓQ
  · exact hmag.2.2.2.2.2.1.trans hΓQ

/-- Clifford modular orthogonal flow invariance (`M1 ↔ M7`):
    `M1.real_orthogonal_spectral_flow_unitary` preserves all chiral supertraces on `M7.ChiralDiracDrazinTriple`. -/
theorem clifford_orthogonal_flow_supertrace_invariant {n : ℕ}
    (D : SpectralErlangenResolventBerezinian.CliffordModularData n) (t : ℝ)
    (T : InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    let U := NormedSpace.exp (t • (D.J * D.H))
    Uᵀ * U = 1 ∧
      U * Uᵀ = 1 ∧
      Matrix.trace ((U * T.Γ * Uᵀ) * (U * X * Uᵀ)) = Matrix.trace (T.Γ * X) ∧
      Matrix.trace ((U * T.Γ * Uᵀ) * (U * T.Q * Uᵀ)) = Matrix.trace T.Γ ∧
      Matrix.trace ((U * T.Γ * Uᵀ) * (U * NormedSpace.exp ((-s) • T.Δ) * Uᵀ)) = Matrix.trace T.Γ := by
  intro U
  have hU_left : Uᵀ * U = 1 :=
    SpectralErlangenResolventBerezinian.real_orthogonal_spectral_flow_unitary D t
  have hU_right : U * Uᵀ = 1 := mat_mul_eq_one_comm hU_left
  have hconj : ∀ Y : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace ((U * T.Γ * Uᵀ) * (U * Y * Uᵀ)) = Matrix.trace (T.Γ * Y) := by
    intro Y
    have hprod : (U * T.Γ * Uᵀ) * (U * Y * Uᵀ) = U * (T.Γ * Y) * Uᵀ := by
      calc
        (U * T.Γ * Uᵀ) * (U * Y * Uᵀ)
            = U * T.Γ * (Uᵀ * U) * Y * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (T.Γ * Y) * Uᵀ := by rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm (U * (T.Γ * Y)) Uᵀ, ← Matrix.mul_assoc, hU_left, Matrix.one_mul]
  refine ⟨hU_left, hU_right, hconj X, ?_, ?_⟩
  · exact (hconj T.Q).trans T.supertrace_harmonic_eq_supertrace
  · exact (hconj (NormedSpace.exp ((-s) • T.Δ))).trans
      (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.supertrace_heat_eq_supertrace T s)

/-- Bismut–Peirce curvature ↔ Peirce moment laws (`M7 ↔ M6`):
    on `Q = fromBlocks 0 0 0 1` and two off-diagonal couplings `Hᵢ = coupledPeirceH 0 Bᵢ Cᵢ 0`,
    `M7.bismutPeirceCurvature Q H₁ H₂ = fromBlocks 0 0 0 (C₁ * B₂ - C₂ * B₁)` alongside `M6.peirce_moment_laws`. -/
theorem bismutPeirceCurvature_block_and_moment_laws
    {𝕜 nP nQ : Type*} [Field 𝕜] [CharZero 𝕜]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (B₁ B₂ : Matrix nP nQ 𝕜) (C₁ C₂ : Matrix nQ nP 𝕜) :
    let Q : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜 := Matrix.fromBlocks 0 0 0 1
    let H₁ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
      (0 : Matrix nP nP 𝕜) B₁ C₁ 0
    let H₂ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
      (0 : Matrix nP nP 𝕜) B₂ C₂ 0
    let H₀ := InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH
      (0 : Matrix nP nP 𝕜) (0 : Matrix nQ nQ 𝕜)
    InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature Q H₁ H₂ =
        Matrix.fromBlocks 0 0 0 (C₁ * B₂ - C₂ * B₁) ∧
      Matrix.trace (H₁ - H₀) = 0 ∧
      Matrix.trace (H₁ * H₁ - H₀ * H₀) = 2 * Matrix.trace (B₁ * C₁) ∧
      Matrix.trace (H₂ - H₀) = 0 ∧
      Matrix.trace (H₂ * H₂ - H₀ * H₀) = 2 * Matrix.trace (B₂ * C₂) := by
  intro Q H₁ H₂ H₀
  have h1Q : (1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - Q = Matrix.fromBlocks 1 0 0 0 := by
    dsimp only [Q]
    rw [← Matrix.fromBlocks_one]
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
  have hterm : ∀ (Bp : Matrix nP nQ 𝕜) (Cp : Matrix nQ nP 𝕜)
      (Bq : Matrix nP nQ 𝕜) (Cq : Matrix nQ nP 𝕜),
      Q * InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH (0 : Matrix nP nP 𝕜) Bp Cp 0 *
          ((1 : Matrix (nP ⊕ nQ) (nP ⊕ nQ) 𝕜) - Q) *
          InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH (0 : Matrix nP nP 𝕜) Bq Cq 0 * Q =
        Matrix.fromBlocks 0 0 0 (Cp * Bq) := by
    intro Bp Cp Bq Cq
    dsimp only [Q, InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH]
    rw [h1Q, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
      add_zero, zero_add]
  have hcurv :
      InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature Q H₁ H₂ =
        Matrix.fromBlocks 0 0 0 (C₁ * B₂ - C₂ * B₁) := by
    unfold InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature
    rw [hterm B₁ C₁ B₂ C₂, hterm B₂ C₂ B₁ C₁]
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
  have hm₁ := InfoGeometry.Spectral.RelativeBirmanKrein.peirce_moment_laws
    (0 : Matrix nP nP 𝕜) B₁ C₁ 0
  have hm₂ := InfoGeometry.Spectral.RelativeBirmanKrein.peirce_moment_laws
    (0 : Matrix nP nP 𝕜) B₂ C₂ 0
  exact ⟨hcurv, hm₁.2.1, hm₁.2.2, hm₂.2.1, hm₂.2.2⟩

/-- Complex Hermitian specialization pairing `M7.bismutPeirceCurvature` with `M6.peirce_second_moment_hs_nonneg`. -/
theorem bismutPeirceCurvature_hermitian_hs_nonneg
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (B₁ B₂ : Matrix nP nQ ℂ) :
    let Q : Matrix (nP ⊕ nQ) (nP ⊕ nQ) ℂ := Matrix.fromBlocks 0 0 0 1
    let H₁ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
      (0 : Matrix nP nP ℂ) B₁ B₁ᴴ 0
    let H₂ := InfoGeometry.Spectral.RelativeBirmanKrein.coupledPeirceH
      (0 : Matrix nP nP ℂ) B₂ B₂ᴴ 0
    InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.bismutPeirceCurvature Q H₁ H₂ =
        Matrix.fromBlocks 0 0 0 (B₁ᴴ * B₂ - B₂ᴴ * B₁) ∧
      0 ≤ (Matrix.trace (H₁ * H₁)).re ∧
      0 ≤ (Matrix.trace (H₂ * H₂)).re := by
  intro Q H₁ H₂
  have hb := bismutPeirceCurvature_block_and_moment_laws B₁ B₂ B₁ᴴ B₂ᴴ
  have hs₁ := InfoGeometry.Spectral.RelativeBirmanKrein.peirce_second_moment_hs_nonneg
    (0 : Matrix nP nP ℂ) B₁ 0
  have hs₂ := InfoGeometry.Spectral.RelativeBirmanKrein.peirce_second_moment_hs_nonneg
    (0 : Matrix nP nP ℂ) B₂ 0
  have hdec0 : InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH
      (0 : Matrix nP nP ℂ) (0 : Matrix nQ nQ ℂ) = 0 := by
    ext (i | i) (j | j) <;> simp [InfoGeometry.Spectral.RelativeBirmanKrein.decoupledPeirceH,
      Matrix.fromBlocks]
  dsimp only at hs₁ hs₂
  rw [hdec0, Matrix.mul_zero, sub_zero] at hs₁ hs₂
  exact ⟨hb.1, hs₁.2.1, hs₂.2.1⟩

end NilpotentExprelCliffordBismutPeirce

/-! ## 3. Repository Lane Extensions (Lanes 1, 2, 3) -/

section Lane1_ArithmeticSusceptibility

/-- Connect `ArithmeticDirichletSusceptibility.prime_oscillator_susceptibility` with
    `M3` (`primeCavityGeneratorDensity`) and `M4`/`M6` (`dexpInv * todd / β²`). -/
theorem prime_oscillator_susceptibility_eq_bernoulli_todd
    {p : ℕ} (hp : p.Prime) {β : ℝ} (hβ : 0 < β) :
    HasSum
      (fun m : ℕ => (m : ℝ) * Real.log (p : ℝ) ^ 2 *
        (Real.exp (-β * Real.log (p : ℝ))) ^ m)
      (PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity p β) ∧
    HasSum
      (fun m : ℕ => (m : ℝ) * Real.log (p : ℝ) ^ 2 *
        (Real.exp (-β * Real.log (p : ℝ))) ^ m)
      ((InfoGeometry.Modular.dexpInv (β * Real.log p) *
        InfoGeometry.Modular.todd (β * Real.log p)) / β ^ 2) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans zero_lt_one hp1
  have hsum :=
    InfoGeometry.Canonical.ArithmeticDirichletSusceptibility.prime_oscillator_susceptibility p hp β hβ
  have hlim_eq :
      Real.log (p : ℝ) ^ 2 * Real.exp (-β * Real.log (p : ℝ)) /
          (1 - Real.exp (-β * Real.log (p : ℝ))) ^ 2 =
        PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity p β := by
    have hpow_neg : Real.exp (-β * Real.log (p : ℝ)) = (p : ℝ) ^ (-β) := by
      rw [Real.rpow_def_of_pos hp0]
      congr 1
      ring
    have h1 : (p : ℝ) ^ (-β) = ((p : ℝ) ^ β)⁻¹ := Real.rpow_neg hp0.le β
    have hpeff_gt1 : 1 < (p : ℝ) ^ β := Real.one_lt_rpow hp1 hβ
    have hpeff_pos : 0 < (p : ℝ) ^ β := Real.rpow_pos_of_pos hp0 β
    have hneg_lt1 : (p : ℝ) ^ (-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hβ)
    rw [hpow_neg, h1]
    unfold PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity
    have hne1 : (p : ℝ) ^ β - 1 ≠ 0 := (sub_pos.mpr hpeff_gt1).ne'
    have hne2 : 1 - ((p : ℝ) ^ β)⁻¹ ≠ 0 := by
      rw [← h1]
      exact (sub_pos.mpr hneg_lt1).ne'
    field_simp [hpeff_pos.ne', hne1, hne2]
  rw [hlim_eq] at hsum
  refine ⟨hsum, ?_⟩
  rwa [primeCavityGeneratorDensity_eq_dexpInv_mul_todd hp1 hβ] at hsum

/-- Total `M3.directionalHessian P β 0 1 0` equals the infinite mode sum of
    `prime_oscillator_susceptibility` over `P.primes`. -/
theorem grandCanonical_hessian_eq_prime_oscillator_tsum
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble) {β : ℝ} (hβ : 0 < β) :
    HasSum
      (fun m : ℕ => ∑ p ∈ P.primes,
        (m : ℝ) * Real.log (p : ℝ) ^ 2 * (Real.exp (-β * Real.log (p : ℝ))) ^ m)
      (InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0) ∧
    β ^ 2 * (∑' m : ℕ, ∑ p ∈ P.primes,
        (m : ℝ) * Real.log (p : ℝ) ^ 2 * (Real.exp (-β * Real.log (p : ℝ))) ^ m) =
      ∑ p ∈ P.primes,
        InfoGeometry.Modular.dexpInv (β * Real.log p) *
          InfoGeometry.Modular.todd (β * Real.log p) := by
  have hsum :
      HasSum
        (fun m : ℕ => ∑ p ∈ P.primes,
          (m : ℝ) * Real.log (p : ℝ) ^ 2 * (Real.exp (-β * Real.log (p : ℝ))) ^ m)
        (∑ p ∈ P.primes,
          PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity p β) :=
    hasSum_sum fun p hp =>
      (prime_oscillator_susceptibility_eq_bernoulli_todd (P.prime_mem p hp) hβ).1
  have hhess :
      InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0 =
        ∑ p ∈ P.primes,
          PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity p β := by
    unfold InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective,
      InfoGeometry.Canonical.GrandCanonicalSouriauMetric.slope]
  rw [← hhess] at hsum
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq]
  exact grandCanonical_directionalHessian_zero_chem_bernoulli_todd P hβ

end Lane1_ArithmeticSusceptibility

section Lane2_SouriauTomitaBKMGibbs

/-- Identify `M3.directionalHessian P β 0 1 0` with `CavityThermo.heatCapacity P β / β²`. -/
theorem grandCanonical_hessian_eq_cavityThermo_heatCapacity_div
    (P : PrimeCavityEnsembleLegendre.CavityEnsemble) {β : ℝ} (hβ : 0 < β) :
    InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0 =
        InfoGeometry.Canonical.PrimeSouriauThermodynamics.CavityThermo.heatCapacity P β / β ^ 2 ∧
      InfoGeometry.Canonical.PrimeSouriauThermodynamics.CavityThermo.heatCapacity P β =
        ∑ p ∈ P.primes,
          InfoGeometry.Modular.dexpInv (β * Real.log p) *
            InfoGeometry.Modular.todd (β * Real.log p) := by
  have hhess :
      InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0 =
        P.hessian β := by
    unfold InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian
      PrimeCavityEnsembleLegendre.CavityEnsemble.hessian
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [InfoGeometry.Canonical.GrandCanonicalSouriauMetric.effective,
      InfoGeometry.Canonical.GrandCanonicalSouriauMetric.slope]
  have hcap :
      InfoGeometry.Canonical.PrimeSouriauThermodynamics.CavityThermo.heatCapacity P β =
        β ^ 2 * InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β 0 1 0 := by
    unfold InfoGeometry.Canonical.PrimeSouriauThermodynamics.CavityThermo.heatCapacity
    rw [hhess]
  refine ⟨?_, ?_⟩
  · rw [hcap, mul_div_cancel_left₀ _ (pow_ne_zero 2 hβ.ne')]
  · rw [hcap]
    exact grandCanonical_directionalHessian_zero_chem_bernoulli_todd P hβ

/-- Explicit extensional bridge between `InfoGeometry.Modular.exprel` and
    `ModularLogarithmicMean.exprel` (`dslope Real.exp 0`). -/
theorem modular_exprel_eq_logMean_exprel (x : ℝ) :
    InfoGeometry.Modular.exprel x =
      InfoGeometry.Canonical.ModularLogarithmicMean.exprel x := by
  by_cases hx : x = 0
  · subst hx
    rw [InfoGeometry.Modular.exprel_zero,
        InfoGeometry.Canonical.ModularLogarithmicMean.exprel_zero]
  · rw [InfoGeometry.Modular.exprel_of_ne_zero hx,
        InfoGeometry.Canonical.ModularLogarithmicMean.exprel_ne_zero_formula hx]

/-- Identify `M4.bkmKernel p p (i, j)` with `FaithfulModularDrazin.kuboMatrix p (i, j) (i, j)`
    and `ModularLogarithmicMean.logMean (p i) (p j)`. -/
theorem bkmKernel_self_eq_kuboMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (i j : ι) :
    InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p (i, j) =
        InfoGeometry.Canonical.FaithfulModularDrazin.kuboMatrix p (i, j) (i, j) ∧
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p (i, j) =
        InfoGeometry.Canonical.ModularLogarithmicMean.logMean (p i) (p j) := by
  have hlog :
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p (i, j) =
        InfoGeometry.Canonical.ModularLogarithmicMean.logMean (p i) (p j) := by
    unfold InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel
      InfoGeometry.Canonical.ModularLogarithmicMean.logMean
    rw [modular_exprel_eq_logMean_exprel]
  refine ⟨?_, hlog⟩
  rw [hlog]
  simp [InfoGeometry.Canonical.FaithfulModularDrazin.kuboMatrix]

/-- Relate `M4.bkm_cramer_rao_bound` directly to `FiniteTomitaKuboMori.kubo_pair_positive`. -/
theorem bkm_cramer_rao_kubo_pair_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (X A : Matrix ι ι ℝ)
    (hunbiased : ∑ ij : ι × ι, X ij.1 ij.2 * A ij.1 ij.2 = 1) :
    X ≠ 0 ∧
      0 < InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p X X ∧
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p X X =
        ∑ m : ι × ι,
          InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p m *
            (X m.1 m.2) ^ 2 ∧
      1 ≤ InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p X X *
        (∑ m : ι × ι,
          (InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p m)⁻¹ *
            (A m.1 m.2) ^ 2) := by
  have hXne : X ≠ 0 := by
    intro h0
    subst h0
    simp at hunbiased
  have hpos : 0 < InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p X X :=
    InfoGeometry.Canonical.FiniteTomitaKuboMori.kubo_pair_positive p hp X hXne
  have hkubo_eq :
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair p X X =
        ∑ m : ι × ι,
          InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkmKernel p p m *
            (X m.1 m.2) ^ 2 := by
    unfold InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair
      InfoGeometry.Canonical.FiniteTomitaKuboMori.hsPair
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboAction
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Matrix.of_apply]
    rw [← (bkmKernel_self_eq_kuboMatrix p m.1 m.2).2, mul_left_comm, sq]
  have hcr := InfoGeometry.Canonical.ModularDrazinApplicationsBridge.bkm_cramer_rao_bound
    (p := p) (q := p) hp (fun m => X m.1 m.2) (fun m => A m.1 m.2) hunbiased
  rw [← hkubo_eq] at hcr
  exact ⟨hXne, hpos, hkubo_eq, hcr⟩

/-- Align `M4`'s `partitionZ`, `massieuΨ`, `meanE`, `gibbsVariance` with
    `PrimeGibbsModularGeometry` and `SouriauThermalSpectralPositivity.fisherMatrix`. -/
theorem canonical_partition_gibbsVariance_eq_primeGibbs_fisher
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (n : ι → ℕ) (β : ℝ) :
    let ε := InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticEnergy n
    let C := InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost n β
    InfoGeometry.Canonical.ModularDrazinApplicationsBridge.partitionZ Finset.univ ε β =
        SouriauFiniteGibbsEquivariance.partition C ∧
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ Finset.univ ε β =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.massieu n β ∧
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.meanE Finset.univ ε β =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.mean n β ∧
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.gibbsVariance Finset.univ ε β =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility n β ∧
      InfoGeometry.Canonical.SouriauThermalSpectralPositivity.fisherMatrix
          C (fun _ : Fin 1 => ε) 0 0 =
        ((InfoGeometry.Canonical.ModularDrazinApplicationsBridge.gibbsVariance
          Finset.univ ε β : ℝ) : ℂ) := by
  intro ε C
  have hZ :
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.partitionZ Finset.univ ε β =
        SouriauFiniteGibbsEquivariance.partition C := by
    unfold InfoGeometry.Canonical.ModularDrazinApplicationsBridge.partitionZ
      SouriauFiniteGibbsEquivariance.partition
    dsimp only [ε, C, InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
  have hΨ :
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ Finset.univ ε β =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.massieu n β := by
    unfold InfoGeometry.Canonical.ModularDrazinApplicationsBridge.massieuΨ
      InfoGeometry.Canonical.PrimeGibbsModularGeometry.massieu
    rw [hZ]
  have hmean :
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.meanE Finset.univ ε β =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.mean n β := by
    unfold InfoGeometry.Canonical.ModularDrazinApplicationsBridge.meanE
      InfoGeometry.Canonical.PrimeGibbsModularGeometry.mean
      SouriauFiniteGibbsEquivariance.expectation
      SouriauFiniteGibbsEquivariance.probability
    rw [← hZ, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hCi : Real.exp (-C i) = Real.exp (-β * ε i) := by
      dsimp only [ε, C, InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost]
      ring_nf
    rw [hCi]
    ring
  have hvar :
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.gibbsVariance Finset.univ ε β =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility n β := by
    unfold InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility
    rw [InfoGeometry.Canonical.SouriauModularGibbs.covariance_centered]
    unfold SouriauFiniteGibbsEquivariance.expectation
      InfoGeometry.Canonical.SouriauModularGibbs.centered
      SouriauFiniteGibbsEquivariance.probability
      InfoGeometry.Canonical.ModularDrazinApplicationsBridge.gibbsVariance
    rw [← hZ, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hCi : Real.exp (-C i) = Real.exp (-β * ε i) := by
      dsimp only [ε, C, InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost]
      ring_nf
    have hexp_eq :
        SouriauFiniteGibbsEquivariance.expectation C ε =
          InfoGeometry.Canonical.ModularDrazinApplicationsBridge.meanE Finset.univ ε β :=
      hmean.symm
    rw [hCi, hexp_eq]
    ring
  have hfish :
      InfoGeometry.Canonical.SouriauThermalSpectralPositivity.fisherMatrix
          C (fun _ : Fin 1 => ε) 0 0 =
        ((InfoGeometry.Canonical.ModularDrazinApplicationsBridge.gibbsVariance
          Finset.univ ε β : ℝ) : ℂ) := by
    rw [InfoGeometry.Canonical.SouriauThermalSpectralPositivity.fisher_entry]
    change ((InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility n β : ℝ) : ℂ) = _
    rw [hvar]
  exact ⟨hZ, hΨ, hmean, hvar, hfish⟩

end Lane2_SouriauTomitaBKMGibbs

section Lane3_ChiralHodgePerturbationAndExceptionalCavity

/-- Connect `M7.ChiralDiracDrazinTriple` to `ChiralBernoulliToddSuperconnectionBridge`
    (`odd_chiral_curvature_jet_zero` and `chiral_todd_eq_bernoulli_curvature_jet`). -/
theorem chiral_triple_odd_jet_and_todd_eq_bernoulli
    {n : Type*} [Fintype n] [DecidableEq n]
    (T : InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple n ℝ)
    (Ω : Matrix n n ℝ) (hΩ : T.Γ * Ω = Ω * T.Γ) {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Matrix.trace (T.Γ * Ω * (T.N ^ (2 * m + 1) * T.Q)) = 0 ∧
      Matrix.trace (T.Γ * Ω * (InfoGeometry.Modular.nilpotentTodd T.N k * T.Q)) =
        Matrix.trace (T.Γ * Ω * (InfoGeometry.Modular.nilpotentBernoulli T.N k * T.Q)) := by
  have hΓN : T.Γ * T.N = -(T.N * T.Γ) := by
    unfold InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.N
    calc
      T.Γ * (T.D * T.Q) = (T.Γ * T.D) * T.Q := (mul_assoc _ _ _).symm
      _ = (-T.D * T.Γ) * T.Q := by rw [T.Γ_anti_D]
      _ = -(T.D * (T.Γ * T.Q)) := by noncomm_ring
      _ = -(T.D * (T.Q * T.Γ)) := by rw [T.Γ_comm_Q]
      _ = -((T.D * T.Q) * T.Γ) := by rw [mul_assoc]
  exact ⟨InfoGeometry.Canonical.ChiralBernoulliToddSuperconnectionBridge.odd_chiral_curvature_jet_zero
      T.Γ_sq hΩ hΓN T.Γ_comm_Q m,
    InfoGeometry.Canonical.ChiralBernoulliToddSuperconnectionBridge.chiral_todd_eq_bernoulli_curvature_jet
      hk T.Γ_sq hΩ hΓN T.Γ_comm_Q⟩

/-- Connect `M7.ChiralDiracDrazinTriple` to `ChiralHodgePeircePerturbationBridge.ChiralHodgePerturbation`:
    the odd first-order perturbation `V = d' + δ'` drives `M7.kato_drazin_harmonic_variation`
    and produces a chirally even harmonic variation `dQ` alongside `supertrace_Δ_pert_zero`. -/
theorem chiral_hodge_perturbation_drives_kato_drazin
    {n : Type*} [Fintype n] [DecidableEq n]
    (C : InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge.ChiralHodgeDrazin (Matrix n n ℝ))
    (pert : InfoGeometry.Canonical.ChiralHodgePeircePerturbationBridge.ChiralHodgePerturbation C)
    (dQ : Matrix n n ℝ)
    (hdQ :
      dQ = dQ * (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).Q +
        (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).Q * dQ)
    (hvarL :
      pert.V * (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).Q +
        (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).D * dQ = 0)
    (hvarR :
      dQ * (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).D +
        (InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C).Q * pert.V = 0) :
    let T := InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.ofCanonical C
    dQ = -T.D_D * pert.V * T.Q - T.Q * pert.V * T.D_D ∧
      T.Γ * dQ = dQ * T.Γ ∧
      Matrix.trace (T.Γ * pert.Δ_pert) = 0 := by
  intro T
  have hkato : dQ = -T.D_D * pert.V * T.Q - T.Q * pert.V * T.D_D :=
    InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.kato_drazin_harmonic_variation
      T.Q T.D T.D_D dQ pert.V T.Q_idem T.D_mul_D_D T.D_D_mul_D hdQ hvarL hvarR
  have heven : T.Γ * dQ = dQ * T.Γ := by
    rw [hkato]
    have hΓV : T.Γ * pert.V = -pert.V * T.Γ := by
      have h := pert.gamma_anticomm_V
      change T.Γ * pert.V = -(pert.V * T.Γ) at h
      simpa only [neg_mul] using h
    exact InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.kato_drazin_variation_even_of_odd_dD
      T.Γ T.Q T.D_D pert.V T.Γ_anti_D_D T.Γ_comm_Q hΓV
  exact ⟨hkato, heven, pert.supertrace_Δ_pert_zero⟩

/-- Construct a concrete `M7.ChiralDiracDrazinTriple (Fin k) ℂ` from the Hatano–Nelson
    exceptional-point chain (`hnEvenForward k`, `hnOddForward k`, `chainChirality k`, `D_D = 0`). -/
def hnChiralDiracDrazinTriple (k : ℕ) :
    InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple (Fin k) ℂ where
  d := InfoGeometry.Physics.ExceptionalPointChiralCavity.hnEvenForward k
  δ := InfoGeometry.Physics.ExceptionalPointChiralCavity.hnOddForward k
  Γ := InfoGeometry.Physics.ExceptionalPointChiralCavity.chainChirality k
  D_D := 0
  k := k
  d_sq := InfoGeometry.Physics.ExceptionalPointChiralCavity.hnEvenForward_sq k
  delta_sq := InfoGeometry.Physics.ExceptionalPointChiralCavity.hnOddForward_sq k
  Γ_sq := InfoGeometry.Physics.ExceptionalPointChiralCavity.chainChirality_sq k
  Γ_anti_d := InfoGeometry.Physics.ExceptionalPointChiralCavity.chainChirality_anticomm_even k
  Γ_anti_delta := InfoGeometry.Physics.ExceptionalPointChiralCavity.chainChirality_anticomm_odd k
  Γ_anti_D_D := by simp
  comm_D_D := by simp
  reflexive_D_D := by simp
  nilpotent_radical := by
    rw [← InfoGeometry.Physics.ExceptionalPointChiralCavity.hnDiracEP_eq_add k]
    simpa only [mul_zero, sub_zero, mul_one] using
      InfoGeometry.Physics.ExceptionalPointChiralCavity.hnDiracEP_pow_k_zero k

/-- Apply `M7.supertrace_heat_eq_supertrace` and `M4` nilpotent exponential truncation to the
    Hatano–Nelson exceptional-point `ChiralDiracDrazinTriple`. -/
theorem hnChiralDiracDrazinTriple_heat_supertrace_index (k : ℕ) (t : ℂ) :
    let T := hnChiralDiracDrazinTriple k
    T.D = InfoGeometry.Physics.ExceptionalPointChiralCavity.hnDiracEP k ∧
      T.Q = 1 ∧
      T.Δ ^ k = 0 ∧
      NormedSpace.exp ((-t) • T.Δ) = InfoGeometry.Modular.nilpotentExp ((-t) • T.Δ) k ∧
      Matrix.trace (T.Γ * NormedSpace.exp ((-t) • T.Δ)) =
        Matrix.trace (InfoGeometry.Physics.ExceptionalPointChiralCavity.chainChirality k) := by
  intro T
  have hD : T.D = InfoGeometry.Physics.ExceptionalPointChiralCavity.hnDiracEP k :=
    (InfoGeometry.Physics.ExceptionalPointChiralCavity.hnDiracEP_eq_add k).symm
  have hQ : T.Q = 1 := by
    unfold InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.Q
    simp [T, hnChiralDiracDrazinTriple]
  have hΔk : T.Δ ^ k = 0 := by
    have hN : T.N_Δ = T.Δ := by
      unfold InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.ChiralDiracDrazinTriple.N_Δ
      rw [hQ, mul_one]
    have hnil := T.nilpotent_N_Δ
    rw [hN] at hnil
    exact hnil
  have hnil_tΔ : ((-t) • T.Δ) ^ k = 0 := by
    rw [smul_pow, hΔk, smul_zero]
  have hexp :
      NormedSpace.exp ((-t) • T.Δ) = InfoGeometry.Modular.nilpotentExp ((-t) • T.Δ) k := by
    rw [NormedSpace.exp_eq_tsum_rat]
    dsimp only
    unfold InfoGeometry.Modular.nilpotentExp
    rw [tsum_eq_sum (s := Finset.range k)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [algebraMap_rat_mul_eq_smul, one_div]
    · intro m hm
      have hkm : k ≤ m := Nat.le_of_not_lt (Finset.mem_range.not.mp hm)
      rw [InfoGeometry.Modular.pow_eq_zero_of_ge hnil_tΔ hkm, smul_zero]
  exact ⟨hD, hQ, hΔk, hexp,
    InfoGeometry.Physics.BismutQuillenExprelFamilyIndex.supertrace_heat_eq_supertrace T t⟩

/-- Even-length Hatano–Nelson exceptional-point chain has vanishing heat supertrace `0`. -/
theorem hnChiralDiracDrazinTriple_heat_even (m : ℕ) (t : ℂ) :
    Matrix.trace
        ((hnChiralDiracDrazinTriple (2 * m)).Γ *
          NormedSpace.exp ((-t) • (hnChiralDiracDrazinTriple (2 * m)).Δ)) = 0 := by
  rw [(hnChiralDiracDrazinTriple_heat_supertrace_index (2 * m) t).2.2.2.2]
  exact InfoGeometry.Physics.ExceptionalPointChiralCavity.hn_chiral_index_even m

/-- Odd-length Hatano–Nelson exceptional-point chain has topological heat supertrace `1`. -/
theorem hnChiralDiracDrazinTriple_heat_odd (m : ℕ) (t : ℂ) :
    Matrix.trace
        ((hnChiralDiracDrazinTriple (2 * m + 1)).Γ *
          NormedSpace.exp ((-t) • (hnChiralDiracDrazinTriple (2 * m + 1)).Δ)) = 1 := by
  rw [(hnChiralDiracDrazinTriple_heat_supertrace_index (2 * m + 1) t).2.2.2.2]
  exact InfoGeometry.Physics.ExceptionalPointChiralCavity.hn_chiral_index_odd m

end Lane3_ChiralHodgePerturbationAndExceptionalCavity

end

end InfoGeometry.Canonical.SouriauDrazinExprelBismutBridge
