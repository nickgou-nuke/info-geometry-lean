/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Discrete Fourier Peirce Idempotents, Mixed-State Spectral Ensembles, Isospin Selection & Variational Envelopes

This module formalizes four noncommutative operator-algebraic and variational theorems backing the
nuclear structure and open-quantum-system pipeline:

1. **Discrete `ℤ_M` Fourier Peirce Idempotents (`fourierPeirce`)**:
   Over any field `K`, noncommutative `[Ring A] [Algebra K A]`, primitive `M`-th root of unity
   `ω : K`, and unitary/cyclic operator `U : A` satisfying `U ^ M = 1` with `(M : K) ≠ 0`,
   the discrete Fourier projectors `fourierPeirce U ω M a` form a complete orthogonal family of
   Peirce idempotents projecting onto the exact `ω ^ a`-eigenspaces of `U`.

2. **Mixed-State Spectral Peirce Ensemble & Jordan Metric Escape (`spectralPeirce`)**:
   For an orthogonal Peirce family `{e_k}` over `[Ring A] [Algebra ℝ A]`, any convex/spectral
   combination `R = ∑ k, p k • e k` satisfies `R * (1 - R) = ∑ k, (p k * (1 - p k)) • e k`,
   and is idempotent (`R² = R`) iff every nonzero branch has binary weight `p k ∈ {0, 1}`.
   Consequently, strict interior weights `0 < p k < 1` guarantee positive Jordan metric trace.

3. **Exact `N = Z` Isospin Selection Rule (`isospin_selection_rule_zero`)**:
   Over any 2-torsion-free noncommutative `[Ring A]` with involution `T * T = 1`, any operator `O`
   that is odd under conjugation (`T * O * T = -O`, e.g. an isovector E1 dipole) vanishes identically
   between eigenstates of matching `T`-parity (`P_f * O * P_i = 0`) and is purely off-diagonal
   between the `P₊` and `P₋` Peirce corners.

4. **Parametric Variational Envelope Theorem (`variational_envelope_hasDerivAt`)**:
   Along any stationary curve `x(θ)` satisfying `∂_x E(θ, x(θ)) = 0`, the total derivative
   of `θ ↦ E(θ, x(θ))` equals the partial derivative `∂_θ E(θ, x(θ))`.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceSymmetrySelectionAndEnsemble

open scoped BigOperators

section FourierPeirce

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Discrete `ℤ_M` Fourier Peirce projector onto the `ω ^ a`-eigenspace of `U : A`:
`P_a = M⁻¹ • ∑_{k=0}^{M-1} (ω ^ a)⁻ᵏ • U ^ k`. -/
def fourierPeirce (U : A) (ω : K) (M a : ℕ) : A :=
  (M : K)⁻¹ • ∑ k ∈ Finset.range M, ((ω ^ a)⁻¹) ^ k • U ^ k

private lemma fourierPeirce_sum_shift (U : A) (ω : K) (M a : ℕ)
    (hM : (M : K) ≠ 0) (hω : IsPrimitiveRoot ω M) (hU : U ^ M = 1) :
    ∑ k ∈ Finset.range M, ((ω ^ a)⁻¹) ^ (k + 1) • U ^ (k + 1) =
      ∑ k ∈ Finset.range M, ((ω ^ a)⁻¹) ^ k • U ^ k := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h => hM (by simp [h])
  let f : ℕ → A := fun k => ((ω ^ a)⁻¹) ^ k • U ^ k
  have hf0 : f 0 = 1 := by simp [f]
  have hfM : f M = 1 := by
    dsimp [f]
    rw [hU, inv_pow, ← pow_mul, mul_comm a M, pow_mul, hω.pow_eq_one, one_pow, inv_one, one_smul]
  have h1 := Finset.sum_range_succ f M
  have h2 := Finset.sum_range_succ' f M
  have hsum : ∑ k ∈ Finset.range M, f (k + 1) = ∑ k ∈ Finset.range M, f k := by
    calc
      ∑ k ∈ Finset.range M, f (k + 1)
          = ∑ k ∈ Finset.range M, f (k + 1) + f 0 - f 0 := (add_sub_cancel_right _ _).symm
      _ = ∑ k ∈ Finset.range (M + 1), f k - f 0 := by rw [← h2]
      _ = (∑ k ∈ Finset.range M, f k + f M) - f 0 := by rw [h1]
      _ = ∑ k ∈ Finset.range M, f k := by rw [hfM, hf0, add_sub_cancel_right]
  exact hsum

/-- `fourierPeirce U ω M a` is a right `ω ^ a`-eigenprojector of `U`:
`U * P_a = (ω ^ a) • P_a`. -/
theorem fourierPeirce_eigen_left (U : A) (ω : K) (M a : ℕ)
    (hM : (M : K) ≠ 0) (hω : IsPrimitiveRoot ω M) (hU : U ^ M = 1) :
    U * fourierPeirce U ω M a = (ω ^ a) • fourierPeirce U ω M a := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h => hM (by simp [h])
  have hω_ne : ω ≠ 0 := hω.ne_zero hM_pos.ne'
  have hωa_ne : ω ^ a ≠ 0 := pow_ne_zero a hω_ne
  unfold fourierPeirce
  rw [Algebra.mul_smul_comm, Finset.mul_sum]
  have hterm :
      (∑ k ∈ Finset.range M, U * (((ω ^ a)⁻¹) ^ k • U ^ k)) =
        (ω ^ a) • ∑ k ∈ Finset.range M, ((ω ^ a)⁻¹) ^ (k + 1) • U ^ (k + 1) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.mul_smul_comm, ← pow_succ', smul_smul]
    congr 1
    rw [pow_succ']
    field_simp [hωa_ne]
  rw [hterm, fourierPeirce_sum_shift U ω M a hM hω hU, smul_comm]

theorem fourierPeirce_pow_mul (U : A) (ω : K) (M a : ℕ)
    (hM : (M : K) ≠ 0) (hω : IsPrimitiveRoot ω M) (hU : U ^ M = 1) (k : ℕ) :
    U ^ k * fourierPeirce U ω M a = (ω ^ a) ^ k • fourierPeirce U ω M a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm,
      fourierPeirce_eigen_left U ω M a hM hω hU, smul_smul, ← pow_succ]

private lemma fourierPeirce_mul_eq (U : A) (ω : K) (M a b : ℕ)
    (hM : (M : K) ≠ 0) (hω : IsPrimitiveRoot ω M) (hU : U ^ M = 1) :
    fourierPeirce U ω M b * fourierPeirce U ω M a =
      ((M : K)⁻¹ * ∑ k ∈ Finset.range M, ((ω ^ b)⁻¹ * ω ^ a) ^ k) • fourierPeirce U ω M a := by
  conv_lhs =>
    rw [fourierPeirce, Algebra.smul_mul_assoc, Finset.sum_mul]
  have hterm :
      (∑ k ∈ Finset.range M, (((ω ^ b)⁻¹) ^ k • U ^ k) * fourierPeirce U ω M a) =
        (∑ k ∈ Finset.range M, ((ω ^ b)⁻¹ * ω ^ a) ^ k) • fourierPeirce U ω M a := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_mul_assoc, fourierPeirce_pow_mul U ω M a hM hω hU k, smul_smul, mul_pow]
  rw [hterm, smul_smul]

/-- **Idempotency** of discrete `ℤ_M` Fourier Peirce projectors: `P_a * P_a = P_a`. -/
theorem fourierPeirce_idem (U : A) (ω : K) (M a : ℕ)
    (hM : (M : K) ≠ 0) (hω : IsPrimitiveRoot ω M) (hU : U ^ M = 1) :
    fourierPeirce U ω M a * fourierPeirce U ω M a = fourierPeirce U ω M a := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h => hM (by simp [h])
  have hω_ne : ω ≠ 0 := hω.ne_zero hM_pos.ne'
  have hωa_ne : ω ^ a ≠ 0 := pow_ne_zero a hω_ne
  rw [fourierPeirce_mul_eq U ω M a a hM hω hU]
  have hsum : (∑ k ∈ Finset.range M, ((ω ^ a)⁻¹ * ω ^ a) ^ k) = (M : K) := by
    simp [inv_mul_cancel₀ hωa_ne]
  rw [hsum, inv_mul_cancel₀ hM, one_smul]

/-- **Mutual Orthogonality** of distinct `ℤ_M` Fourier Peirce projectors:
for `a, b < M` with `a ≠ b`, `P_b * P_a = 0`. -/
theorem fourierPeirce_orthog (U : A) (ω : K) (M a b : ℕ)
    (hM : (M : K) ≠ 0) (hω : IsPrimitiveRoot ω M) (hU : U ^ M = 1)
    (ha : a < M) (hb : b < M) (hab : a ≠ b) :
    fourierPeirce U ω M b * fourierPeirce U ω M a = 0 := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h => hM (by simp [h])
  have hω_ne : ω ≠ 0 := hω.ne_zero hM_pos.ne'
  have hωb_ne : ω ^ b ≠ 0 := pow_ne_zero b hω_ne
  rw [fourierPeirce_mul_eq U ω M a b hM hω hU]
  let ζ : K := (ω ^ b)⁻¹ * ω ^ a
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have heq : ω ^ a = ω ^ b := by
      have h' := congr_arg (ω ^ b * ·) h1
      simpa [ζ, mul_assoc, mul_inv_cancel_left₀ hωb_ne] using h'
    exact hab (hω.pow_inj ha hb heq)
  have hζ_pow : ζ ^ M = 1 := by
    dsimp [ζ]
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm b M, mul_comm a M,
      pow_mul, pow_mul, hω.pow_eq_one, one_pow, one_pow, inv_one, one_mul]
  have hgeom : (∑ k ∈ Finset.range M, ζ ^ k) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζ_pow, sub_self]
  have hsum : ∑ k ∈ Finset.range M, ζ ^ k = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
  dsimp [ζ] at hsum
  rw [hsum, mul_zero, zero_smul]

/-- **Completeness (Partition of Unity)** of discrete `ℤ_M` Fourier Peirce projectors:
`∑_{a=0}^{M-1} P_a = 1`. -/
theorem fourierPeirce_complete (U : A) (ω : K) (M : ℕ)
    (hM : (M : K) ≠ 0) (hω : IsPrimitiveRoot ω M) :
    ∑ a ∈ Finset.range M, fourierPeirce U ω M a = 1 := by
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h => hM (by simp [h])
  have hω_ne : ω ≠ 0 := hω.ne_zero hM_pos.ne'
  unfold fourierPeirce
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range M,
      (∑ a ∈ Finset.range M, ((ω ^ a)⁻¹) ^ k • U ^ k) =
        (if k = 0 then (M : K) else 0) • U ^ k := by
    intro k hk
    have hk_lt : k < M := Finset.mem_range.mp hk
    rw [← Finset.sum_smul]
    congr 1
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hrewrite :
          (∑ a ∈ Finset.range M, ((ω ^ a)⁻¹) ^ k) = ∑ a ∈ Finset.range M, ((ω ^ k)⁻¹) ^ a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a k]
      rw [hrewrite]
      simp only [hk0, ↓reduceIte]
      let ζ : K := (ω ^ k)⁻¹
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        have hpow : ω ^ k = ω ^ 0 := by
          have hinv := congr_arg Inv.inv h1
          simpa [ζ, pow_zero] using hinv
        exact hk0 (hω.pow_inj hk_lt hM_pos hpow)
      have hζ_pow : ζ ^ M = 1 := by
        dsimp [ζ]
        rw [inv_pow, ← pow_mul, mul_comm k M, pow_mul, hω.pow_eq_one, one_pow, inv_one]
      have hgeom : (∑ a ∈ Finset.range M, ζ ^ a) * (ζ - 1) = 0 := by
        rw [geom_sum_mul, hζ_pow, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
  rw [Finset.sum_congr rfl hinner]
  have hzero_mem : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr hM_pos
  rw [Finset.sum_eq_single 0]
  · simp [hM]
  · intro k _ hk0
    simp [hk0]
  · intro habs
    exact (habs hzero_mem).elim

end FourierPeirce

section SpectralPeirce

variable {A ι : Type*} [Ring A] [Algebra ℝ A] [Fintype ι]

/-- Complete family of mutually orthogonal Peirce idempotents `e k : A` indexed by `ι`. -/
structure OrthogonalPeirceFamily (A ι : Type*) [Ring A] [Fintype ι] where
  e : ι → A
  idem : ∀ k : ι, e k * e k = e k
  orthog : ∀ j k : ι, j ≠ k → e j * e k = 0
  complete : ∑ k : ι, e k = 1

/-- Mixed-state spectral Peirce ensemble `R = ∑ k, p k • e k` with occupation weights `p : ι → ℝ`. -/
def spectralPeirce (F : OrthogonalPeirceFamily A ι) (p : ι → ℝ) : A :=
  ∑ k : ι, p k • F.e k

theorem spectralPeirce_mul (F : OrthogonalPeirceFamily A ι) (p q : ι → ℝ) :
    spectralPeirce F p * spectralPeirce F q = spectralPeirce F (fun k => p k * q k) := by
  unfold spectralPeirce
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single j]
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, F.idem, smul_smul]
  · intro k _ hkj
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, F.orthog j k (Ne.symm hkj), smul_zero,
      smul_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

theorem spectralPeirce_one (F : OrthogonalPeirceFamily A ι) :
    spectralPeirce F (fun _ => 1) = 1 := by
  unfold spectralPeirce
  simp [F.complete]

theorem spectralPeirce_add (F : OrthogonalPeirceFamily A ι) (p q : ι → ℝ) :
    spectralPeirce F p + spectralPeirce F q = spectralPeirce F (fun k => p k + q k) := by
  unfold spectralPeirce
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_smul]

theorem spectralPeirce_sub (F : OrthogonalPeirceFamily A ι) (p q : ι → ℝ) :
    spectralPeirce F p - spectralPeirce F q = spectralPeirce F (fun k => p k - q k) := by
  unfold spectralPeirce
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sub_smul]

/-- **Spectral Jordan Metric Identity**:
`R * (1 - R) = ∑ k, (p k * (1 - p k)) • e k`. -/
theorem spectralPeirce_jordan (F : OrthogonalPeirceFamily A ι) (p : ι → ℝ) :
    spectralPeirce F p * (1 - spectralPeirce F p) =
      spectralPeirce F (fun k => p k * (1 - p k)) := by
  rw [← spectralPeirce_one F, spectralPeirce_sub, spectralPeirce_mul]

/-- **Pure-State Spectral Idempotency Characterization**:
`R² = R` iff every nonzero Peirce component `F.e k ≠ 0` has binary weight `p k ∈ {0, 1}`. -/
theorem spectralPeirce_pure_iff (F : OrthogonalPeirceFamily A ι) (p : ι → ℝ) :
    spectralPeirce F p * spectralPeirce F p = spectralPeirce F p ↔
      ∀ k : ι, F.e k ≠ 0 → p k = 0 ∨ p k = 1 := by
  constructor
  · intro hid k hne
    have hdiff : spectralPeirce F (fun j => p j * p j - p j) = 0 := by
      rw [← spectralPeirce_sub, ← spectralPeirce_mul, hid, sub_self]
    have hmul : F.e k * spectralPeirce F (fun j => p j * p j - p j) = 0 := by
      rw [hdiff, mul_zero]
    have hproj : F.e k * spectralPeirce F (fun j => p j * p j - p j) =
        (p k * p k - p k) • F.e k := by
      unfold spectralPeirce
      rw [Finset.mul_sum, Finset.sum_eq_single k]
      · rw [Algebra.mul_smul_comm, F.idem]
      · intro j _ hjk
        rw [Algebra.mul_smul_comm, F.orthog k j (Ne.symm hjk), smul_zero]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    rw [hproj] at hmul
    by_contra hnot
    have hnz : p k * p k - p k ≠ 0 := by
      intro h0
      have hfac : p k * (p k - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hp0 | hp1
      · exact hnot (Or.inl hp0)
      · exact hnot (Or.inr (sub_eq_zero.mp hp1))
    have hzero : F.e k = 0 := by
      have hinv := congr_arg ((p k * p k - p k)⁻¹ • ·) hmul
      simpa [smul_smul, inv_mul_cancel₀ hnz] using hinv
    exact hne hzero
  · intro hbin
    rw [spectralPeirce_mul]
    unfold spectralPeirce
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hke : F.e k = 0
    · simp [hke]
    · rcases hbin k hke with hp0 | hp1
      · simp [hp0]
      · simp [hp1]

/-- For a positive functional `τ : A →ₗ[ℝ] ℝ` on `[0, 1]` occupation weights, the Jordan metric
trace `τ (R * (1 - R))` is non-negative. -/
theorem spectralPeirce_jordan_trace_nonneg (F : OrthogonalPeirceFamily A ι) (p : ι → ℝ)
    (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ k : ι, 0 ≤ τ (F.e k))
    (hp0 : ∀ k : ι, 0 ≤ p k) (hp1 : ∀ k : ι, p k ≤ 1) :
    0 ≤ τ (spectralPeirce F p * (1 - spectralPeirce F p)) := by
  rw [spectralPeirce_jordan]
  unfold spectralPeirce
  rw [map_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [LinearMap.map_smul, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (hp0 k) (sub_nonneg.mpr (hp1 k))) (hτ k)

/-- **Strict Jordan Metric Escape**: If at least one mode `k₀` has strictly mixed occupation
`0 < p k₀ < 1` and `0 < τ (F.e k₀)`, then `0 < τ (R * (1 - R))`. -/
theorem spectralPeirce_jordan_trace_pos (F : OrthogonalPeirceFamily A ι) (p : ι → ℝ)
    (τ : A →ₗ[ℝ] ℝ) (hτ : ∀ k : ι, 0 ≤ τ (F.e k))
    (hp0 : ∀ k : ι, 0 ≤ p k) (hp1 : ∀ k : ι, p k ≤ 1)
    (k₀ : ι) (hk₀_gt : 0 < p k₀) (hk₀_lt : p k₀ < 1) (hτ₀ : 0 < τ (F.e k₀)) :
    0 < τ (spectralPeirce F p * (1 - spectralPeirce F p)) := by
  rw [spectralPeirce_jordan]
  unfold spectralPeirce
  rw [map_sum]
  refine Finset.sum_pos' ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · intro k _
    rw [LinearMap.map_smul, smul_eq_mul]
    exact mul_nonneg (mul_nonneg (hp0 k) (sub_nonneg.mpr (hp1 k))) (hτ k)
  · rw [LinearMap.map_smul, smul_eq_mul]
    exact mul_pos (mul_pos hk₀_gt (sub_pos.mpr hk₀_lt)) hτ₀

end SpectralPeirce

/-- Constructive 1-mode witness inhabiting `OrthogonalPeirceFamily A Unit` over any `[Ring A]`. -/
def unitOrthogonalPeirceFamily (A : Type*) [Ring A] :
    OrthogonalPeirceFamily A Unit where
  e _ := 1
  idem _ := mul_one 1
  orthog j k hjk := (hjk (Subsingleton.elim j k)).elim
  complete := by simp

section IsospinSelection

/-- **Exact `N = Z` Isospin Selection Rule (`B(E1) = 0`)**: Over any 2-torsion-free noncommutative
ring `A` with involution `T` (`T * T = 1`), any operator `O` odd under `T` (`T * O * T = -O`)
has vanishing matrix element `P_f * O * P_i = 0` between projectors of equal `T`-eigenvalue. -/
theorem isospin_selection_rule_zero {A : Type*} [Ring A]
    (h2 : ∀ x : A, x + x = 0 → x = 0)
    (T P_f P_i O : A) (s : A → A) (hs_eq : (∀ x : A, s x = x) ∨ (∀ x : A, s x = -x))
    (hPf : P_f * T = s P_f) (hPi : T * P_i = s P_i)
    (hO_odd : T * O * T = -O) :
    P_f * O * P_i = 0 := by
  apply h2
  have hneg : P_f * O * P_i = -(P_f * O * P_i) := by
    rcases hs_eq with hs | hs
    · calc
        P_f * O * P_i = s P_f * O * s P_i := by rw [hs P_f, hs P_i]
        _ = (P_f * T) * O * (T * P_i) := by rw [hPf, hPi]
        _ = P_f * (T * O * T) * P_i := by simp only [mul_assoc]
        _ = P_f * (-O) * P_i := by rw [hO_odd]
        _ = -(P_f * O * P_i) := by simp only [mul_neg, neg_mul]
    · calc
        P_f * O * P_i = (-s P_f) * O * (-s P_i) := by rw [hs P_f, hs P_i, neg_neg, neg_neg]
        _ = s P_f * O * s P_i := by simp only [neg_mul, mul_neg, neg_neg]
        _ = (P_f * T) * O * (T * P_i) := by rw [hPf, hPi]
        _ = P_f * (T * O * T) * P_i := by simp only [mul_assoc]
        _ = P_f * (-O) * P_i := by rw [hO_odd]
        _ = -(P_f * O * P_i) := by simp only [mul_neg, neg_mul]
  calc
    P_f * O * P_i + P_f * O * P_i = P_f * O * P_i + (-(P_f * O * P_i)) := by
      conv_rhs => rhs; rw [← hneg]
    _ = 0 := add_neg_cancel _

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Positive-eigenvalue Peirce projector `(1 + T) / 2` for an involution `T`. -/
noncomputable def isospinPlus (T : A) : A :=
  (2 : ℝ)⁻¹ • (1 + T)

/-- Negative-eigenvalue Peirce projector `(1 - T) / 2` for an involution `T`. -/
noncomputable def isospinMinus (T : A) : A :=
  (2 : ℝ)⁻¹ • (1 - T)

private lemma real_two_torsion_free (x : A) (hx : x + x = 0) : x = 0 := by
  have h1 : (2 : ℝ)⁻¹ • (x + x) = x := by
    have hsum : x + x = (2 : ℝ) • x := by rw [two_smul]
    rw [hsum, smul_smul]
    norm_num
  rw [← h1, hx, smul_zero]

theorem involution_peirce_idem_orthog_complete (T : A) (hT : T * T = 1) :
    isospinPlus T * isospinPlus T = isospinPlus T ∧
      isospinMinus T * isospinMinus T = isospinMinus T ∧
      isospinPlus T * isospinMinus T = 0 ∧
      isospinMinus T * isospinPlus T = 0 ∧
      isospinPlus T + isospinMinus T = 1 := by
  have hinv2 : ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ : ℝ) = (4 : ℝ)⁻¹ := by norm_num
  have hadd2 : ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ : ℝ) = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold isospinPlus
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hinv2]
    have hexp : (1 + T) * (1 + T) = (2 : ℝ) • (1 + T) := by
      simp only [add_mul, mul_add, one_mul, mul_one, hT, two_smul]
      abel
    rw [hexp, smul_smul]
    congr 1
    norm_num
  · unfold isospinMinus
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hinv2]
    have hexp : (1 - T) * (1 - T) = (2 : ℝ) • (1 - T) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, hT, two_smul]
      abel
    rw [hexp, smul_smul]
    congr 1
    norm_num
  · unfold isospinPlus isospinMinus
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hexp : (1 + T) * (1 - T) = 0 := by
      simp only [add_mul, mul_sub, one_mul, mul_one, hT]
      abel
    rw [hexp, smul_zero]
  · unfold isospinPlus isospinMinus
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hexp : (1 - T) * (1 + T) = 0 := by
      simp only [sub_mul, mul_add, one_mul, mul_one, hT]
      abel
    rw [hexp, smul_zero]
  · unfold isospinPlus isospinMinus
    rw [← smul_add]
    have hexp : (1 + T) + (1 - T) = (2 : ℝ) • (1 : A) := by
      rw [two_smul]
      abel
    rw [hexp, smul_smul]
    norm_num

theorem isovector_diagonal_vanish (T O : A) (hT : T * T = 1) (hO_odd : T * O * T = -O) :
    isospinPlus T * O * isospinPlus T = 0 ∧
      isospinMinus T * O * isospinMinus T = 0 := by
  have hPT : isospinPlus T * T = isospinPlus T := by
    unfold isospinPlus
    rw [Algebra.smul_mul_assoc, add_mul, one_mul, hT, add_comm]
  have hTP : T * isospinPlus T = isospinPlus T := by
    unfold isospinPlus
    rw [Algebra.mul_smul_comm, mul_add, mul_one, hT, add_comm]
  have hMT : isospinMinus T * T = -isospinMinus T := by
    unfold isospinMinus
    rw [Algebra.smul_mul_assoc, sub_mul, one_mul, hT, ← smul_neg]
    congr 1
    abel
  have hTM : T * isospinMinus T = -isospinMinus T := by
    unfold isospinMinus
    rw [Algebra.mul_smul_comm, mul_sub, mul_one, hT, ← smul_neg]
    congr 1
    abel
  exact ⟨isospin_selection_rule_zero real_two_torsion_free T (isospinPlus T) (isospinPlus T) O
      id (Or.inl fun _ => rfl) hPT hTP hO_odd,
    isospin_selection_rule_zero real_two_torsion_free T (isospinMinus T) (isospinMinus T) O
      Neg.neg (Or.inr fun _ => rfl) hMT hTM hO_odd⟩

theorem isovector_purely_off_diagonal (T O : A) (hT : T * T = 1) (hO_odd : T * O * T = -O) :
    O = isospinPlus T * O * isospinMinus T + isospinMinus T * O * isospinPlus T := by
  have hcomp := (involution_peirce_idem_orthog_complete T hT).2.2.2.2
  have hdiag := isovector_diagonal_vanish T O hT hO_odd
  calc
    O = (isospinPlus T + isospinMinus T) * O * (isospinPlus T + isospinMinus T) := by
      rw [hcomp, one_mul, mul_one]
    _ = (isospinPlus T * O * isospinPlus T + isospinMinus T * O * isospinMinus T) +
          (isospinPlus T * O * isospinMinus T + isospinMinus T * O * isospinPlus T) := by
        simp only [add_mul, mul_add]
        abel
    _ = isospinPlus T * O * isospinMinus T + isospinMinus T * O * isospinPlus T := by
        rw [hdiag.1, hdiag.2, zero_add, zero_add]

end IsospinSelection

section VariationalEnvelope

/-- **Parametric Variational Envelope Theorem (PI-KAN / VMI Calibration)**:
If `E : ℝ × ℝ → ℝ` has total Fréchet derivative `L` at `(θ, x θ)`, `x : ℝ → ℝ` has derivative `x'`
at `θ`, and `x θ` is a variational stationary point (`L (0, 1) = 0`, i.e., `∂_x E = 0`),
then `θ ↦ E (θ, x θ)` has exact derivative `L (1, 0)` (`∂_θ E`). -/
theorem variational_envelope_hasDerivAt
    (E : ℝ × ℝ → ℝ) (L : (ℝ × ℝ) →L[ℝ] ℝ)
    (x : ℝ → ℝ) (θ x' : ℝ)
    (hE : HasFDerivAt E L (θ, x θ))
    (hx : HasDerivAt x x' θ)
    (hstat : L (0, 1) = 0) :
    HasDerivAt (fun t : ℝ => E (t, x t)) (L (1, 0)) θ := by
  have hpath : HasDerivAt (fun t : ℝ => (t, x t)) (1, x') θ :=
    (hasDerivAt_id θ).prodMk hx
  have hcomp : HasDerivAt (fun t : ℝ => E (t, x t)) (L (1, x')) θ := by
    simpa [Function.comp_def] using (hE.comp θ hpath.hasFDerivAt).hasDerivAt
  have hdir : (1, x') = ((1 : ℝ), (0 : ℝ)) + x' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hderiv : L (1, x') = L (1, 0) := by
    rw [hdir, L.map_add, L.map_smul, smul_eq_mul, hstat, mul_zero, add_zero]
  rw [hderiv] at hcomp
  exact hcomp

end VariationalEnvelope

end InfoGeometry.OperatorAlgebra.PeirceSymmetrySelectionAndEnsemble
