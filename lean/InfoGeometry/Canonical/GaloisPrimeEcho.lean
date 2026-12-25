/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeEchoVonMangoldt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.FieldTheory.KummerExtension

noncomputable section
namespace InfoGeometry.Canonical.GaloisPrimeEcho
open Matrix
open scoped BigOperators

private theorem norm_eq_one_of_pow_eq_one {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz, norm_one]
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exfalso
    have hlt' : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hlt hm.ne'
    linarith
  · exact heq
  · exfalso
    have hgt' : 1 < ‖z‖ ^ m := one_lt_pow₀ hgt hm.ne'
    linarith

private theorem norm_exp_eq (z : ℂ) : ‖Complex.exp z‖ = Real.exp z.re := by
  have hsq : ‖Complex.exp z‖ ^ 2 = (Real.exp z.re) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
    calc Real.exp z.re * Real.cos z.im * (Real.exp z.re * Real.cos z.im) +
          Real.exp z.re * Real.sin z.im * (Real.exp z.re * Real.sin z.im)
        = (Real.exp z.re) ^ 2 * (Real.cos z.im ^ 2 + Real.sin z.im ^ 2) := by ring
      _ = (Real.exp z.re) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.exp_pos z.re).le] at h

/-- A finite-group character takes values on the unit circle. -/
theorem finite_character_norm {G : Type*} [Group G] [Fintype G]
    (χ : G →* ℂ) (g : G) : ‖χ g‖ = 1 := by
  apply norm_eq_one_of_pow_eq_one (m := Fintype.card G) Fintype.card_pos
  rw [← map_pow, pow_card_eq_one, map_one]

def artinLocalInvEuler {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) : ℂ :=
  (1 - Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) • (ρ σ : Matrix (Fin d) (Fin d) ℂ)).det

def artinFrobeniusEchoTrace {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G) (m : ℕ) : ℂ :=
  ((ρ (σ ^ m) : Matrix (Fin d) (Fin d) ℂ)).trace

theorem artinLocalInvEuler_conj_invariant {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (g σ : G) :
    artinLocalInvEuler ρ p s (g * σ * g⁻¹) = artinLocalInvEuler ρ p s σ := by
  unfold artinLocalInvEuler
  let c : ℂ := Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))
  let Ug : Matrix (Fin d) (Fin d) ℂ := (ρ g : Matrix (Fin d) (Fin d) ℂ)
  let Uginv : Matrix (Fin d) (Fin d) ℂ := (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ)
  have hUg_inv : Ug * Uginv = 1 := by
    dsimp [Ug, Uginv]
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hconj : (1 : Matrix (Fin d) (Fin d) ℂ) - c • (ρ (g * σ * g⁻¹) : Matrix (Fin d) (Fin d) ℂ) =
      Ug * (1 - c • (ρ σ : Matrix (Fin d) (Fin d) ℂ)) * Uginv := by
    have hmap : (ρ (g * σ * g⁻¹) : Matrix (Fin d) (Fin d) ℂ) =
        Ug * (ρ σ : Matrix (Fin d) (Fin d) ℂ) * Uginv := by
      dsimp [Ug, Uginv]
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    rw [hmap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUg_inv,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm (Ug.det) _ (Uginv.det)]
  have hdet1 : Ug.det * Uginv.det = 1 := by
    rw [← Matrix.det_mul, hUg_inv, Matrix.det_one]
  rw [hdet1, one_mul]

theorem artinFrobeniusEchoTrace_conj_invariant {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (g σ : G) (m : ℕ) :
    artinFrobeniusEchoTrace ρ (g * σ * g⁻¹) m = artinFrobeniusEchoTrace ρ σ m := by
  unfold artinFrobeniusEchoTrace
  have hpow : (g * σ * g⁻¹) ^ m = g * σ ^ m * g⁻¹ := by
    simpa [mul_assoc] using conj_pow (a := g) (b := σ)
  rw [hpow, map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm]
  have hinv : ((ρ g⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) *
      ((ρ g : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

def regularGaloisMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G] (σ : G) :
    Matrix G G ℂ :=
  Matrix.of fun g h => if g = σ * h then 1 else 0

theorem regularGalois_echo_trace_dichotomy {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : G) (m : ℕ) :
    (regularGaloisMatrix (σ ^ m)).trace =
      if σ ^ m = 1 then (Fintype.card G : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, regularGaloisMatrix, Matrix.of_apply]
  by_cases h : σ ^ m = 1
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun g _ => ?_
    have hne : g ≠ σ ^ m * g := by
      intro heq
      apply h
      have h1 : (1 : G) * g = σ ^ m * g := by rw [one_mul]; exact heq
      exact (mul_right_cancel h1).symm
    simp [hne]

theorem cyclic_galois_character_echo_sum {ζ : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    (∑ j : Fin n, (ζ ^ m) ^ (j : ℕ)) = if n ∣ m then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (ζ ^ m) ^ j) n]
  by_cases hdvd : n ∣ m
  · rw [if_pos hdvd]
    have h1 : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).mpr hdvd
    simp [h1]
  · rw [if_neg hdvd]
    have hne1 : ζ ^ m ≠ 1 := fun h1 => hdvd ((hζ.pow_eq_one_iff_dvd m).mp h1)
    have hmul := geom_sum_mul (ζ ^ m) n
    have htop : (ζ ^ m) ^ n - 1 = 0 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    rw [htop] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)

theorem artin_eigenvalue_echo_hasSum {d : ℕ} (α : Fin d → ℂ)
    (hα : ∀ j, ‖α j‖ = 1) {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    let rp : ℂ := Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))
    ∀ j : Fin d,
      HasSum (fun m : ℕ => (Real.log (p : ℝ) : ℂ) * (α j * rp) ^ (m + 1))
        (((Real.log (p : ℝ) : ℂ) * α j * rp) / (1 - α j * rp)) := by
  intro rp j
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hnorm_lt : ‖α j * rp‖ < 1 := by
    rw [norm_mul, hα j, one_mul]
    dsimp [rp]
    rw [norm_exp_eq]
    have hre : (-((Real.log (p : ℝ) : ℂ) * s)).re = -(Real.log (p : ℝ) * s.re) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [Real.log_pos hp1]
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left
    ((Real.log (p : ℝ) : ℂ) * (α j * rp))
  rw [← div_eq_mul_inv, ← mul_assoc] at hgeom
  refine hgeom.congr_fun fun m => ?_
  rw [pow_succ']; ring

def criticalMirror (s : ℂ) : ℂ :=
  1 - star s

structure CompletedArtinLSystem where
  Λ : ℂ → ℂ
  Λdual : ℂ → ℂ
  rootNumber : ℂ
  rootNumber_unit : ‖rootNumber‖ = 1
  functional_eq : ∀ s : ℂ, Λ (1 - s) = rootNumber * Λdual s
  schwarz_dual : ∀ s : ℂ, Λdual (star s) = star (Λ s)

theorem completedArtinL_criticalMirror (L : CompletedArtinLSystem) (s : ℂ) :
    L.Λ (criticalMirror s) = L.rootNumber * star (L.Λ s) := by
  unfold criticalMirror
  rw [L.functional_eq (star s), L.schwarz_dual s]

theorem completedArtinL_potential_symmetric_and_zero_mirror
    (L : CompletedArtinLSystem) (s : ℂ) :
    ‖L.Λ (criticalMirror s)‖ = ‖L.Λ s‖ ∧
      (L.Λ s = 0 ↔ L.Λ (criticalMirror s) = 0) ∧
      (criticalMirror s = s ↔ s.re = 1 / 2) := by
  have hnorm : ‖L.Λ (criticalMirror s)‖ = ‖L.Λ s‖ := by
    rw [completedArtinL_criticalMirror, norm_mul, L.rootNumber_unit, one_mul, norm_star]
  have hzero : L.Λ s = 0 ↔ L.Λ (criticalMirror s) = 0 := by
    exact ⟨fun h => norm_eq_zero.mp (hnorm.trans (norm_eq_zero.mpr h)),
      fun h => norm_eq_zero.mp (hnorm.symm.trans (norm_eq_zero.mpr h))⟩
  have hfix : criticalMirror s = s ↔ s.re = 1 / 2 := by
    constructor
    · intro h
      have hr := congrArg Complex.re h
      simp only [criticalMirror, Complex.sub_re, Complex.one_re, Complex.star_def,
        Complex.conj_re] at hr
      linarith
    · intro hr
      apply Complex.ext <;> simp [criticalMirror, hr] <;> norm_num
  exact ⟨hnorm, hzero, hfix⟩

theorem weil_frobenius_norm_iff_criticalLine {q : ℝ} (hq : 1 < q) (s : ℂ) :
    let α : ℂ := Complex.exp ((Real.log q : ℂ) * s)
    ‖α‖ = Real.sqrt q ↔ s.re = 1 / 2 := by
  intro α
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hnorm_α : ‖α‖ = Real.exp (Real.log q * s.re) := by
    dsimp [α]
    rw [norm_exp_eq]
    simp
  have hsqrt_q : Real.sqrt q = Real.exp (Real.log q * (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0]
  rw [hnorm_α, hsqrt_q, Real.exp_eq_exp]
  exact ⟨mul_left_cancel₀ hlog.ne', fun h => by rw [h]⟩

theorem hasse_weil_point_count_bound {g m : ℕ} {q : ℝ} (hq : 0 < q)
    (α : Fin (2 * g) → ℂ) (hweil : ∀ j, ‖α j‖ = Real.sqrt q)
    (Nqm : ℝ)
    (hlefschetz : (Nqm : ℂ) = ((q ^ m + 1 : ℝ) : ℂ) - ∑ j : Fin (2 * g), (α j) ^ m) :
    |Nqm - (q ^ m + 1)| ≤ 2 * (g : ℝ) * (Real.sqrt q) ^ m := by
  have hdiff : (((Nqm - (q ^ m + 1) : ℝ) : ℂ)) = -(∑ j : Fin (2 * g), (α j) ^ m) := by
    rw [Complex.ofReal_sub, hlefschetz]
    ring
  have hnorm := congrArg norm hdiff
  rw [Complex.norm_real, Real.norm_eq_abs, norm_neg] at hnorm
  rw [hnorm]
  calc ‖∑ j : Fin (2 * g), (α j) ^ m‖
      ≤ ∑ j : Fin (2 * g), ‖(α j) ^ m‖ := norm_sum_le _ _
    _ = ∑ _j : Fin (2 * g), (Real.sqrt q) ^ m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_pow, hweil j]
    _ = 2 * (g : ℝ) * (Real.sqrt q) ^ m := by
        simp [Nat.cast_mul]


/-- The arithmetic progression projector uses actual mathlib Dirichlet characters. -/
theorem dirichlet_progression_echo (q : ℕ) [NeZero q]
    (a b : ZMod q) (ha : IsUnit a) (z : ℂ) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ b * z) =
      if a = b then (q.totient : ℂ) * z else 0 := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ Monoid.exponent_ne_zero_of_finite⟩,
      rootsOfUnity.isCyclic ℂ _⟩
  rw [← Finset.sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
  split_ifs <;> simp

theorem dirichlet_twisted_echo (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : (ZMod q)ˣ) {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun m : ℕ => (Real.log (p:ℝ):ℂ) *
      (χ (u : ZMod q) * PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s)^(m+1))
      ((Real.log (p:ℝ):ℂ) * χ (u : ZMod q) *
        PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s /
        (1 - χ (u : ZMod q) * PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s)) := by
  exact artin_eigenvalue_echo_hasSum (fun _ : Fin 1 => χ (u : ZMod q))
    (fun _ => χ.unit_norm_eq_one u) hp hs 0

/-- The actual twisted Euler factor for one spectral eigenchannel. -/
def twistedEuler (α : ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  (1-α*PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s)⁻¹

theorem twisted_log_derivative (α : ℂ) (ha : ‖α‖ = 1) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) :
    -deriv (twistedEuler α p) s / twistedEuler α p s =
      ∑' m : ℕ, (Real.log (p:ℝ):ℂ) *
        (α*PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s)^(m+1) := by
  let r := PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s
  have hn : ‖α*r‖ < 1 := by
    rw [norm_mul, ha, one_mul]
    exact PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp_norm_lt_one hp.two_le hs
  have hne : 1-α*r ≠ 0 := by
    intro h
    have hh := sub_eq_zero.mp h
    rw [← hh, norm_one] at hn
    exact (lt_irrefl _ hn)
  have hd : HasDerivAt (twistedEuler α p)
      (-((Real.log (p:ℝ):ℂ)*α*r)/(1-α*r)^2) s := by
    have hh := ((hasDerivAt_const s (1:ℂ)).sub
      ((PrimeEchoVonMangoldt.amplitude_derivative p s).const_mul α)).inv hne
    convert hh using 1
    · rfl
    · simp only [zero_sub, neg_neg]
      dsimp [r]
      ring
  have he := artin_eigenvalue_echo_hasSum (fun _ : Fin 1 => α) (fun _ => ha) hp.two_le hs 0
  have heq : (∑' m : ℕ, (Real.log (p:ℝ):ℂ)*(α*r)^(m+1)) =
      (Real.log (p:ℝ):ℂ)*α*r/(1-α*r) := he.tsum_eq
  change -deriv (twistedEuler α p) s / (1-α*r)⁻¹ = _
  rw [hd.deriv]
  change _ = (∑' m : ℕ, (Real.log (p:ℝ):ℂ)*(α*r)^(m+1))
  rw [heq]
  field_simp [hne]

/-- Cyclotomic Galois action, using the native automorphism equivalence. -/
def cyclotomicCharacter (q : ℕ) [NeZero q] (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {q} ℚ K] (χ : DirichletCharacter ℂ q)
    (σ : K ≃ₐ[ℚ] K) : ℂ :=
  χ ((IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q)) σ : (ZMod q)ˣ) : ZMod q)

theorem cyclotomicCharacter_mul (q : ℕ) [NeZero q] (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {q} ℚ K] (χ : DirichletCharacter ℂ q)
    (σ τ : K ≃ₐ[ℚ] K) :
    cyclotomicCharacter q K χ (σ * τ) =
      cyclotomicCharacter q K χ σ * cyclotomicCharacter q K χ τ := by
  unfold cyclotomicCharacter
  rw [map_mul, Units.val_mul, map_mul]

theorem cyclotomicCharacter_norm (q : ℕ) [NeZero q] (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {q} ℚ K] (χ : DirichletCharacter ℂ q) (σ : K ≃ₐ[ℚ] K) :
    ‖cyclotomicCharacter q K χ σ‖ = 1 := by
  apply χ.unit_norm_eq_one

/-- Exact local cycle product, the algebraic core of an unramified splitting factor. -/
theorem cyclic_euler_factor {f : ℕ} (hf : 0 < f) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ f) (z : ℂ) :
    (∏ j ∈ Finset.range f, (1 - ζ^j * z)) = 1-z^f := by
  have hh := X_pow_sub_C_eq_prod hζ hf (rfl : z^f = z^f)
  have he := congrArg (Polynomial.eval (1:ℂ)) hh
  simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Polynomial.eval_C, Polynomial.eval_prod] using he.symm

/-- Local splitting with g equal-length cycles; no claim about ramified factors. -/
theorem cyclic_splitting_factor {f : ℕ} (hf : 0 < f) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ f) (z : ℂ) (g : ℕ) :
    (∏ j ∈ Finset.range f, (1 - ζ^j * z))^g = (1-z^f)^g := by
  rw [cyclic_euler_factor hf hζ]

/-- Reflection-fixed zeros are exactly critical-line zeros, for any designated zero set. -/
theorem spectral_RH_iff_fixed (L : ℂ → ℂ) (nontrivial : ℂ → Prop) :
    (∀ s, L s = 0 → nontrivial s → s.re = 1/2) ↔
      (∀ s, L s = 0 → nontrivial s → criticalMirror s = s) := by
  have hfix (s : ℂ) : criticalMirror s = s ↔ s.re = 1/2 := by
    constructor
    · intro h
      have hr := congrArg Complex.re h
      simp only [criticalMirror, Complex.sub_re, Complex.one_re, Complex.star_def,
        Complex.conj_re] at hr
      linarith
    · intro hr
      apply Complex.ext <;> simp [criticalMirror, hr] <;> norm_num
  exact ⟨fun h s hz hn => (hfix s).mpr (h s hz hn),
    fun h s hz hn => (hfix s).mp (h s hz hn)⟩

/-- Conditional global spectral criterion: if all designated zeros admit
weight-one Frobenius spectral parameters, they satisfy the critical-line property. -/
theorem spectral_RH_of_weight_one (L : ℂ → ℂ) (nontrivial : ℂ → Prop) {q : ℝ}
    (hq : 1 < q)
    (hrealize : ∀ s, L s = 0 → nontrivial s →
      ‖Complex.exp ((Real.log q : ℂ)*s)‖ = Real.sqrt q) :
    ∀ s, L s = 0 → nontrivial s → s.re = 1/2 := by
  intro s hz hn
  exact (weil_frobenius_norm_iff_criticalLine hq s).mp (hrealize s hz hn)

/-- Pair symmetry alone does not force the fixed line. -/
theorem mirror_symmetry_not_RH :
    ∃ L : CompletedArtinLSystem, ∃ s : ℂ, L.Λ s = 0 ∧ 0 < s.re ∧ s.re < 1 ∧ s.re ≠ 1/2 := by
  let L : CompletedArtinLSystem :=
    { Λ := fun s => (s-1/4) * (s-3/4)
      Λdual := fun s => (s-1/4) * (s-3/4)
      rootNumber := 1
      rootNumber_unit := norm_one
      functional_eq := by intro s; ring
      schwarz_dual := by intro s; simp }
  refine ⟨L, (1/4 : ℂ), ?_, ?_, ?_, ?_⟩
  · simp [L]
  all_goals norm_num

end InfoGeometry.Canonical.GaloisPrimeEcho
