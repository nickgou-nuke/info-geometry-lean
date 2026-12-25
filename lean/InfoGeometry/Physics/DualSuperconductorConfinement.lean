/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace DualSuperconductorConfinement

open Matrix

private theorem smul_real_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A : Matrix m n ℂ) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

section ElectromagneticDuality

def emDualPair {V : Type*} [AddCommGroup V] (p : (Fin 3 → V) × (Fin 3 → V)) :
    (Fin 3 → V) × (Fin 3 → V) :=
  (p.2, -p.1)

theorem emDualPair_sq {V : Type*} [AddCommGroup V] (p : (Fin 3 → V) × (Fin 3 → V)) :
    emDualPair (emDualPair p) = (-p.1, -p.2) := by
  rcases p with ⟨E, B⟩
  simp [emDualPair]

theorem emDualPair_pow_four {V : Type*} [AddCommGroup V] (p : (Fin 3 → V) × (Fin 3 → V)) :
    emDualPair (emDualPair (emDualPair (emDualPair p))) = p := by
  rcases p with ⟨E, B⟩
  simp [emDualPair]

def vecEnergySq (v : Fin 3 → ℝ) : ℝ :=
  v ⬝ᵥ v

theorem vecEnergySq_neg (v : Fin 3 → ℝ) : vecEnergySq (-v) = vecEnergySq v := by
  simp [vecEnergySq, dotProduct]

def emFieldEnergy (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (vecEnergySq p.1 + vecEnergySq p.2)

theorem emFieldEnergy_duality_invariant (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    emFieldEnergy (emDualPair p) = emFieldEnergy p := by
  rcases p with ⟨E, B⟩
  simp only [emFieldEnergy, emDualPair, vecEnergySq_neg, add_comm]

theorem poynting_duality_invariant (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    crossProduct (emDualPair p).1 (emDualPair p).2 = crossProduct p.1 p.2 := by
  rcases p with ⟨E, B⟩
  dsimp [emDualPair]
  rw [map_neg, ← cross_anticomm, neg_neg]

end ElectromagneticDuality

section DualGinzburgLandauAndMeissner

def dualGLPotential (μ2 lam r2 : ℝ) : ℝ :=
  -μ2 * r2 + lam * r2 ^ 2

theorem dualGLPotential_min {μ2 lam : ℝ} (hlam : 0 < lam) (r2 : ℝ) :
    -(μ2 ^ 2 / (4 * lam)) ≤ dualGLPotential μ2 lam r2 ∧
      (dualGLPotential μ2 lam r2 = -(μ2 ^ 2 / (4 * lam)) ↔ r2 = μ2 / (2 * lam)) := by
  have hsq_id : dualGLPotential μ2 lam r2 =
      lam * (r2 - μ2 / (2 * lam)) ^ 2 - μ2 ^ 2 / (4 * lam) := by
    unfold dualGLPotential
    field_simp [hlam.ne']
    ring
  rw [hsq_id]
  have hnonneg : 0 ≤ lam * (r2 - μ2 / (2 * lam)) ^ 2 :=
    mul_nonneg hlam.le (sq_nonneg _)
  constructor
  · linarith
  · constructor
    · intro heq
      have h0 : lam * (r2 - μ2 / (2 * lam)) ^ 2 = 0 := by linarith
      have hsq0 : (r2 - μ2 / (2 * lam)) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hlam.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hr
      rw [hr, sub_self]
      ring

def dualCovariantDeriv (gm : ℝ) (C : ℝ) (dφ φ : ℂ) : ℂ :=
  dφ - Complex.I * (gm : ℂ) * (C : ℂ) * φ

theorem dualCovariantDeriv_gauge_covariant (gm C θ : ℝ) (dφ dθ : ℝ) (φ : ℂ) :
    let phase := Complex.exp (Complex.I * (θ : ℂ))
    let φ' := phase * φ
    let dφ' := phase * (dφ + Complex.I * (dθ : ℂ) * φ)
    let C' := C + dθ / gm
    gm ≠ 0 →
      dualCovariantDeriv gm C' dφ' φ' = phase * dualCovariantDeriv gm C dφ φ := by
  intro phase φ' dφ' C' hgm
  dsimp [dualCovariantDeriv, C', dφ', φ']
  have hgmC : (gm : ℂ) * ((C : ℂ) + (dθ : ℂ) / (gm : ℂ)) =
      (gm : ℂ) * (C : ℂ) + (dθ : ℂ) := by
    field_simp [Complex.ofReal_ne_zero.mpr hgm]
  push_cast [C']
  rw [mul_assoc Complex.I (gm : ℂ), hgmC]
  ring

def dualMeissnerMassSq (gm v : ℝ) : ℝ :=
  (gm * v) ^ 2

def dualPenetrationDepth (gm v : ℝ) : ℝ :=
  1 / (gm * v)

def dualCoherenceLength (μ2 : ℝ) : ℝ :=
  1 / Real.sqrt (2 * μ2)

def dualMeissnerField (E₀ lamE r : ℝ) : ℝ :=
  E₀ * Real.exp (-r / lamE)

theorem dualMeissnerField_hasDerivAt (E₀ lamE r : ℝ) :
    HasDerivAt (dualMeissnerField E₀ lamE) (-(1 / lamE) * dualMeissnerField E₀ lamE r) r := by
  have hlin : HasDerivAt (fun x : ℝ => -x / lamE) (-1 / lamE) r := by
    simpa using (hasDerivAt_id r).neg.div_const lamE
  have hmul := hlin.exp.const_mul E₀
  convert hmul using 1
  · funext x; rfl
  · unfold dualMeissnerField; ring

theorem dualMeissnerField_secondDeriv (E₀ lamE r : ℝ) :
    HasDerivAt (fun x => -(1 / lamE) * dualMeissnerField E₀ lamE x)
      ((1 / lamE ^ 2) * dualMeissnerField E₀ lamE r) r := by
  have h1 := (dualMeissnerField_hasDerivAt E₀ lamE r).const_mul (-(1 / lamE))
  convert h1 using 1
  ring

theorem dualMeissnerField_tendsto_zero (E₀ : ℝ) {lamE : ℝ} (hlam : 0 < lamE) :
    Filter.Tendsto (dualMeissnerField E₀ lamE) Filter.atTop (nhds 0) := by
  have hdiv : Filter.Tendsto (fun r : ℝ => r / lamE) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using
      (Filter.Tendsto.atTop_mul_const (inv_pos.mpr hlam) Filter.tendsto_id)
  have hexp : Filter.Tendsto (fun r : ℝ => Real.exp (-r / lamE)) Filter.atTop (nhds 0) :=
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hdiv)).congr
      (fun r => by simp [neg_div])
  unfold dualMeissnerField
  simpa [mul_zero] using (tendsto_const_nhds (x := E₀)).mul hexp

end DualGinzburgLandauAndMeissner

section FluxonBogomolnyAndCornellConfinement

def quantizedElectricFlux (gm : ℝ) (n : ℤ) : ℝ :=
  (2 * Real.pi * (n : ℝ)) / gm

theorem quantizedElectricFlux_add (gm : ℝ) (n₁ n₂ : ℤ) :
    quantizedElectricFlux gm (n₁ + n₂) =
      quantizedElectricFlux gm n₁ + quantizedElectricFlux gm n₂ := by
  unfold quantizedElectricFlux
  push_cast
  ring

def dualAHM2DDensity (Ez gm v : ℝ) (D₁φ D₂φ φ : ℂ) : ℝ :=
  (1 / 2 : ℝ) * Ez ^ 2 +
    (1 / 2 : ℝ) * (Complex.normSq D₁φ + Complex.normSq D₂φ) +
    (1 / 8 : ℝ) * gm ^ 2 * (Complex.normSq φ - v ^ 2) ^ 2

theorem dualAHM_bogomolny_identity (s : ℝ) (hs : s ^ 2 = 1)
    (Ez gm v : ℝ) (D₁φ D₂φ φ : ℂ) :
    dualAHM2DDensity Ez gm v D₁φ D₂φ φ =
      (1 / 2 : ℝ) * (Ez - s * (gm / 2) * (Complex.normSq φ - v ^ 2)) ^ 2 +
        (1 / 2 : ℝ) * Complex.normSq (D₁φ + ((s : ℂ) * Complex.I) * D₂φ) +
        (s / 2) * gm * (Complex.normSq φ - v ^ 2) * Ez +
        s * (D₁φ.re * D₂φ.im - D₁φ.im * D₂φ.re) := by
  have hnorm : Complex.normSq (D₁φ + ((s : ℂ) * Complex.I) * D₂φ) =
      Complex.normSq D₁φ + s ^ 2 * Complex.normSq D₂φ -
        2 * s * (D₁φ.re * D₂φ.im - D₁φ.im * D₂φ.re) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  unfold dualAHM2DDensity
  rw [hnorm]
  ring_nf
  simp only [hs]
  ring

theorem dualAHM_bogomolny_bound (s : ℝ) (hs : s ^ 2 = 1)
    (Ez gm v : ℝ) (D₁φ D₂φ φ : ℂ) :
    (s / 2) * gm * (Complex.normSq φ - v ^ 2) * Ez +
        s * (D₁φ.re * D₂φ.im - D₁φ.im * D₂φ.re) ≤
      dualAHM2DDensity Ez gm v D₁φ D₂φ φ := by
  rw [dualAHM_bogomolny_identity s hs Ez gm v D₁φ D₂φ φ]
  have h1 : 0 ≤ (1 / 2 : ℝ) * (Ez - s * (gm / 2) * (Complex.normSq φ - v ^ 2)) ^ 2 := by
    positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * Complex.normSq (D₁φ + ((s : ℂ) * Complex.I) * D₂φ) :=
    mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  linarith

theorem dualAHM_bps_saturation (s : ℝ) (hs : s ^ 2 = 1)
    (Ez gm v : ℝ) (D₁φ D₂φ φ : ℂ)
    (hE : Ez = s * (gm / 2) * (Complex.normSq φ - v ^ 2))
    (hD : D₁φ + ((s : ℂ) * Complex.I) * D₂φ = 0) :
    dualAHM2DDensity Ez gm v D₁φ D₂φ φ =
      (s / 2) * gm * (Complex.normSq φ - v ^ 2) * Ez +
        s * (D₁φ.re * D₂φ.im - D₁φ.im * D₂φ.re) := by
  rw [dualAHM_bogomolny_identity s hs Ez gm v D₁φ D₂φ φ, hE, hD]
  simp

def cornellPotential (σ α L : ℝ) : ℝ :=
  σ * L - α / L

theorem cornellPotential_confinement_diverges {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    Filter.Tendsto (cornellPotential σ α) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_atTop]
  refine ⟨max 1 ((b + |α|) / σ), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLb : (b + |α|) / σ ≤ L := le_trans (le_max_right _ _) hL
  have h1 : b + |α| ≤ σ * L := by
    calc b + |α| = σ * ((b + |α|) / σ) := by field_simp [hσ.ne']
      _ ≤ σ * L := mul_le_mul_of_nonneg_left hLb hσ.le
  have h2 : α / L ≤ |α| := by
    rw [div_le_iff₀ hL_pos]
    calc α ≤ |α| := le_abs_self α
      _ = |α| * 1 := (mul_one _).symm
      _ ≤ |α| * L := mul_le_mul_of_nonneg_left hL1 (abs_nonneg α)
  unfold cornellPotential
  linarith

theorem string_breaking_threshold {σ mq L : ℝ} (hσ : 0 < σ) :
    2 * mq ≤ σ * L ↔ 2 * mq / σ ≤ L := by
  rw [div_le_iff₀ hσ, mul_comm L σ]

end FluxonBogomolnyAndCornellConfinement

section MITBagBoundaryAndDuality

def NormalZero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : Fin 3 → ℝ) (F : Fin 3 → V) : Prop :=
  ∑ i : Fin 3, n i • F i = 0

def TangentialZero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : Fin 3 → ℝ) (F : Fin 3 → V) : Prop :=
  ∀ i j : Fin 3, n i • F j - n j • F i = 0

def IsOrdinarySuperconductorBC {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : Fin 3 → ℝ) (E B : Fin 3 → V) : Prop :=
  NormalZero n B ∧ TangentialZero n E

def IsMITBagDualBC {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : Fin 3 → ℝ) (E B : Fin 3 → V) : Prop :=
  NormalZero n E ∧ TangentialZero n B

theorem normalZero_neg_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : Fin 3 → ℝ) (F : Fin 3 → V) :
    NormalZero n (-F) ↔ NormalZero n F := by
  unfold NormalZero
  have hsum : (∑ i : Fin 3, n i • (-F) i) = -(∑ i : Fin 3, n i • F i) := by
    simp [smul_neg, Finset.sum_neg_distrib]
  rw [hsum, neg_eq_zero]

theorem mit_bag_iff_dual_ordinary_superconductor {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : Fin 3 → ℝ) (E B : Fin 3 → V) :
    IsMITBagDualBC n E B ↔
      IsOrdinarySuperconductorBC n (emDualPair (E, B)).1 (emDualPair (E, B)).2 := by
  dsimp [IsMITBagDualBC, IsOrdinarySuperconductorBC, emDualPair]
  rw [normalZero_neg_iff, and_comm]

theorem ordinary_superconductor_iff_dual_mit_bag {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : Fin 3 → ℝ) (E B : Fin 3 → V) :
    IsOrdinarySuperconductorBC n E B ↔
      IsMITBagDualBC n (emDualPair (E, B)).1 (emDualPair (E, B)).2 := by
  dsimp [IsMITBagDualBC, IsOrdinarySuperconductorBC, emDualPair]
  constructor
  · rintro ⟨hB, hE⟩
    refine ⟨hB, fun i j => ?_⟩
    have h := hE i j
    simp only [Pi.neg_apply, smul_neg, neg_sub_neg]
    rw [← neg_sub, h, neg_zero]
  · rintro ⟨hB, hE⟩
    refine ⟨hB, fun i j => ?_⟩
    have h := hE i j
    simp only [Pi.neg_apply, smul_neg, neg_sub_neg] at h
    rw [← neg_sub, neg_eq_zero] at h
    exact h

theorem tangentialZero_radial_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : Fin 3 → ℝ) (hunit : n ⬝ᵥ n = 1) (F : Fin 3 → V) :
    TangentialZero n F ↔ ∃ Frad : V, ∀ i : Fin 3, F i = n i • Frad := by
  constructor
  · intro htan
    refine ⟨∑ j : Fin 3, n j • F j, fun i => ?_⟩
    rw [Finset.smul_sum]
    have hsum : (∑ j : Fin 3, n i • (n j • F j)) = ∑ j : Fin 3, (n j * n j) • F i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hij : n i • F j = n j • F i := sub_eq_zero.mp (htan i j)
      rw [smul_comm (n i) (n j) (F j), hij, smul_smul, mul_comm]
    rw [hsum, ← Finset.sum_smul]
    have hdot : ∑ j : Fin 3, n j * n j = 1 := by simpa [dotProduct] using hunit
    rw [hdot, one_smul]
  · rintro ⟨Frad, hF⟩ i j
    rw [hF i, hF j, smul_smul, smul_smul, mul_comm (n i) (n j), sub_self]

def bagPoynting {V : Type*} (inner : V → V → ℝ) (E B : Fin 3 → V) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then
      inner (E j) (B k)
    else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 0) then
      -inner (E j) (B k)
    else 0

theorem mit_bag_zero_poynting_flux {V : Type*} [AddCommGroup V] [Module ℝ V]
    (inner : V → V → ℝ) (hinner_smul : ∀ (r : ℝ) (x y : V), inner x (r • y) = r * inner x y)
    (n : Fin 3 → ℝ) (hunit : n ⬝ᵥ n = 1) (E B : Fin 3 → V)
    (hB : TangentialZero n B) :
    ∑ i : Fin 3, n i * bagPoynting inner E B i = 0 := by
  obtain ⟨Brad, hBrad⟩ := (tangentialZero_radial_iff n hunit B).mp hB
  simp only [bagPoynting, Fin.sum_univ_three, hBrad]
  simp only [Fin.isValue, Fin.reduceEq, and_self, or_self, ↓reduceIte,
    and_true, true_and, true_or, or_true, hinner_smul, add_zero, zero_add]
  ring

end MITBagBoundaryAndDuality

section MaximalAbelianGaugeAndUnconfinedGluons

def suN (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | Aᴴ = -A ∧ A.trace = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add]
    · rw [Matrix.trace_add, hA.2, hB.2, add_zero]
  smul_mem' r A hA := by
    refine ⟨?_, ?_⟩
    · rw [smul_real_conjTranspose, hA.1, smul_neg]
    · rw [Matrix.trace_smul, hA.2, smul_zero]

def gluonBracket {n : ℕ} (A B : suN n) : suN n :=
  ⟨A.1 * B.1 - B.1 * A.1, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        A.2.1, B.2.1]
      noncomm_ring
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm A.1 B.1, sub_self]⟩

def gluonInner {n : ℕ} (A B : suN n) : ℝ :=
  -(A.1 * B.1).trace.re

theorem gluonInner_self_eq_sum_normSq {n : ℕ} (A : suN n) :
    gluonInner A A = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A.1 i j) := by
  have hneg : -(A.1 * A.1) = A.1ᴴ * A.1 := by rw [A.2.1, neg_mul]
  rw [gluonInner, ← Complex.neg_re, ← Matrix.trace_neg, hneg]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem gluonInner_self_nonneg {n : ℕ} (A : suN n) : 0 ≤ gluonInner A A := by
  rw [gluonInner_self_eq_sum_normSq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem gluonInner_self_eq_zero_iff {n : ℕ} (A : suN n) : gluonInner A A = 0 ↔ A = 0 := by
  rw [gluonInner_self_eq_sum_normSq]
  constructor
  · intro h
    apply Subtype.ext
    ext i j
    have hi : ∑ j : Fin n, Complex.normSq (A.1 i j) ≤
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A.1 i j) :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i)
    have hij : Complex.normSq (A.1 i j) ≤ ∑ j : Fin n, Complex.normSq (A.1 i j) :=
      Finset.single_le_sum (fun l _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    have h0 : Complex.normSq (A.1 i j) = 0 :=
      le_antisymm (le_trans hij (h ▸ hi)) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp h0
  · intro hA
    subst hA
    simp

def cartanSubalgebra (n : ℕ) : Submodule ℝ (suN n) where
  carrier := {H | ∀ i j : Fin n, i ≠ j → H.1 i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' {A B} hA hB i j hij := by
    change A.1 i j + B.1 i j = 0
    rw [hA i j hij, hB i j hij, add_zero]
  smul_mem' r A hA i j hij := by
    change (r : ℂ) * A.1 i j = 0
    rw [hA i j hij, mul_zero]

def offDiagSubspace (n : ℕ) : Submodule ℝ (suN n) where
  carrier := {X | ∀ i : Fin n, X.1 i i = 0}
  zero_mem' := fun _ => rfl
  add_mem' {A B} hA hB i := by
    change A.1 i i + B.1 i i = 0
    rw [hA i, hB i, add_zero]
  smul_mem' r A hA i := by
    change (r : ℂ) * A.1 i i = 0
    rw [hA i, mul_zero]

theorem cartan_killing_ortho_offDiag {n : ℕ} {H X : suN n}
    (hH : H ∈ cartanSubalgebra n) (hX : X ∈ offDiagSubspace n) :
    gluonInner H X = 0 := by
  have htr : (H.1 * X.1).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij; rw [hX i, mul_zero]
    · rw [hH i j hij, zero_mul]
  simp [gluonInner, htr]

def magProjection (n : ℕ) : suN n →ₗ[ℝ] suN n where
  toFun A :=
    ⟨Matrix.diagonal (fun i => A.1 i i), by
      refine ⟨?_, ?_⟩
      · ext i j
        by_cases hij : i = j
        · subst hij
          have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) A.2.1
          simpa [Matrix.conjTranspose_apply, Matrix.diagonal_apply] using h
        · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
      · simp only [Matrix.trace_diagonal]
        exact A.2.2⟩
  map_add' A B := by
    apply Subtype.ext
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  map_smul' r A := by
    apply Subtype.ext
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Complex.real_smul]
    · simp [hij]

theorem magProjection_mem_cartan {n : ℕ} (A : suN n) :
    magProjection n A ∈ cartanSubalgebra n := by
  intro i j hij
  simp [magProjection, hij]

theorem sub_magProjection_mem_offDiag {n : ℕ} (A : suN n) :
    A - magProjection n A ∈ offDiagSubspace n := by
  intro i
  change A.1 i i - (Matrix.diagonal (fun k => A.1 k k)) i i = 0
  simp

theorem cartan_isCompl_offDiag (n : ℕ) :
    IsCompl (cartanSubalgebra n) (offDiagSubspace n) := by
  constructor
  · rw [disjoint_iff]
    ext A
    constructor
    · rintro ⟨hC, hO⟩
      rw [Submodule.mem_bot]
      apply Subtype.ext
      ext i j
      by_cases hij : i = j
      · subst hij; exact hO i
      · exact hC i j hij
    · intro h0
      rw [Submodule.mem_bot] at h0
      subst h0
      exact ⟨(cartanSubalgebra n).zero_mem, (offDiagSubspace n).zero_mem⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro A _
    have hsum : A = magProjection n A + (A - magProjection n A) := by abel
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (magProjection_mem_cartan A))
      (Submodule.mem_sup_right (sub_magProjection_mem_offDiag A))

def magFunctional {n : ℕ} (A : Fin 4 → suN n) : ℝ :=
  ∑ μ : Fin 4, gluonInner (A μ - magProjection n (A μ)) (A μ - magProjection n (A μ))

theorem magFunctional_nonneg {n : ℕ} (A : Fin 4 → suN n) : 0 ≤ magFunctional A :=
  Finset.sum_nonneg fun _ _ => gluonInner_self_nonneg _

theorem magFunctional_eq_zero_iff_abelian {n : ℕ} (A : Fin 4 → suN n) :
    magFunctional A = 0 ↔ ∀ μ : Fin 4, A μ ∈ cartanSubalgebra n := by
  rw [magFunctional, Finset.sum_eq_zero_iff_of_nonneg (fun μ _ => gluonInner_self_nonneg _)]
  constructor
  · intro h μ
    have h0 := (gluonInner_self_eq_zero_iff _).mp (h μ (Finset.mem_univ μ))
    have hmem : A μ = magProjection n (A μ) := sub_eq_zero.mp h0
    rw [hmem]
    exact magProjection_mem_cartan (A μ)
  · intro h μ _
    rw [gluonInner_self_eq_zero_iff, sub_eq_zero]
    apply Subtype.ext
    ext i j
    by_cases hij : i = j
    · subst hij; simp [magProjection]
    · simp [magProjection, hij, h μ i j hij]

theorem ad_cartan_vanishes_on_cartan {n : ℕ} {H₁ H₂ : suN n}
    (h₁ : H₁ ∈ cartanSubalgebra n) (h₂ : H₂ ∈ cartanSubalgebra n) :
    gluonBracket H₁ H₂ = 0 := by
  apply Subtype.ext
  ext i j
  change (H₁.1 * H₂.1 - H₂.1 * H₁.1) i j = 0
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    have hprod1 : ∑ k : Fin n, H₁.1 i k * H₂.1 k i = H₁.1 i i * H₂.1 i i := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki; rw [h₁ i k hki.symm, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hprod2 : ∑ k : Fin n, H₂.1 i k * H₁.1 k i = H₂.1 i i * H₁.1 i i := by
      rw [Finset.sum_eq_single i]
      · intro k _ hki; rw [h₂ i k hki.symm, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod1, hprod2, mul_comm, sub_self]
  · have hprod1 : ∑ k : Fin n, H₁.1 i k * H₂.1 k j = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; rw [h₂ i j hij, mul_zero]
      · rw [h₁ i k hik, zero_mul]
    have hprod2 : ∑ k : Fin n, H₂.1 i k * H₁.1 k j = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; rw [h₁ i j hij, mul_zero]
      · rw [h₂ i k hik, zero_mul]
    rw [hprod1, hprod2, sub_self]

theorem ad_cartan_root_eigen {n : ℕ} {H : suN n} (hH : H ∈ cartanSubalgebra n)
    (a b : Fin n) :
    let Eab : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => if i = a ∧ j = b then 1 else 0
    H.1 * Eab - Eab * H.1 = (H.1 a a - H.1 b b) • Eab := by
  intro Eab
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Eab,
    Matrix.of_apply]
  have hL : (∑ k : Fin n, H.1 i k * (if k = a ∧ j = b then (1 : ℂ) else 0)) =
      if i = a ∧ j = b then H.1 a a else 0 := by
    by_cases hjb : j = b
    · rw [Finset.sum_eq_single a]
      · by_cases hia : i = a
        · subst hia; simp [hjb]
        · simp [hia, hH i a hia]
      · intro k _ hka; simp [hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · simp [hjb]
  have hR : (∑ k : Fin n, (if i = a ∧ k = b then (1 : ℂ) else 0) * H.1 k j) =
      if i = a ∧ j = b then H.1 b b else 0 := by
    by_cases hia : i = a
    · rw [Finset.sum_eq_single b]
      · by_cases hjb : j = b
        · subst hjb; simp [hia]
        · simp [hia, hjb, hH b j (Ne.symm hjb)]
      · intro k _ hkb; simp [hkb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · simp [hia]
  rw [hL, hR]
  by_cases hij : i = a ∧ j = b
  · simp [hij]
  · simp [hij]

theorem fundamental_quark_nonzero_cartan_charge {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    ∃ H : suN n, H ∈ cartanSubalgebra n ∧ H.1 *ᵥ Pi.single a (1 : ℂ) ≠ 0 := by
  have hn1 : 1 < n := Nat.lt_of_lt_of_le (by norm_num) hn
  have hb_ex : ∃ b : Fin n, b ≠ a := by
    by_cases ha0 : a = ⟨0, by omega⟩
    · refine ⟨⟨1, hn1⟩, ?_⟩
      rw [ha0]
      simp [Fin.ext_iff]
    · exact ⟨⟨0, by omega⟩, Ne.symm ha0⟩
  obtain ⟨b, hba⟩ := hb_ex
  let d : Fin n → ℂ := fun i => if i = a then Complex.I else if i = b then -Complex.I else 0
  let Hmat : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  have hHmem : Hmat ∈ suN n := by
    refine ⟨?_, ?_⟩
    · ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Hmat, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.neg_apply, d]
        by_cases hia : i = a
        · simp [hia]
        · by_cases hib : i = b <;> simp [hia, hib, hba]
      · simp [Hmat, Matrix.conjTranspose_apply, hij, Ne.symm hij]
    · simp only [Hmat, Matrix.trace_diagonal]
      have hsub : (Finset.univ : Finset (Fin n)).sum d =
          d a + d b + ∑ i ∈ (Finset.univ.erase a).erase b, d i := by
        have ha_mem : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
        have hb_mem : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
          Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ d ha_mem, ← Finset.add_sum_erase _ d hb_mem]
        ring
      have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, d i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [d, hia, hib]
      rw [hsub, hrest]
      simp [d, hba]
  let H : suN n := ⟨Hmat, hHmem⟩
  refine ⟨H, ?_, ?_⟩
  · intro i j hij
    simp [H, Hmat, hij]
  · intro h0
    have ha := congrFun h0 a
    simp only [H, Hmat, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one, d, ↓reduceIte,
      Pi.zero_apply] at ha
    exact Complex.I_ne_zero ha

theorem center_acts_trivially_on_adjoint {n : ℕ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (ζ • (1 : Matrix (Fin n) (Fin n) ℂ)) * M * (ζ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) = M := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  simp only [one_mul, mul_one, smul_smul, inv_mul_cancel₀ hζ, one_smul]

end MaximalAbelianGaugeAndUnconfinedGluons

end DualSuperconductorConfinement
