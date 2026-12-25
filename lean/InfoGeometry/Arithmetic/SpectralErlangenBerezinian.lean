/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses

/-!
# The Spectral Erlangen Program: Graded Berezinian Log-Derivative & Modular Flow

This module implements the finite-dimensional algebraic and analytic core of
the Spectral Erlangen Program, bridging directly to
`InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses`:

1. **Arithmetic Length Spectrum & Local Prime Cavity Operator**:
   `primeLength p m = m * log p` and
   `localPrimeCavityOp ρ p s σ = exp(-s * log p) • ρ(σ)`, proving power law,
   echo-trace identity, and `det (1 - T_p(s)) = artinLocalInvEuler ρ p s σ`.
2. **Real Clifford Modular Spectral Structure**:
   For `J² = -1`, `ε² = 1`, `J ε = -ε J`, proves `K = J ε` is an involution
   anticommuting with both `J` and `ε`. For skew `J`, symmetric `H`, and
   `[J, H] = 0`, proves the real orthogonal spectral flow `U(t) = exp(t • (J * H))`
   satisfies `U(0) = 1`, `U(t + s) = U(t) * U(s)`, `U(t)ᵀ = U(-t)`, and
   `U(t)ᵀ * U(t) = 1`.
3. **Finite-Dimensional Jacobi Determinant Derivative & Resolvent Trace**:
   Proves `HasDerivAt (fun h => (1 + h • R).det) R.trace 0`, derives
   `HasDerivAt (fun w => (w • 1 - H).det) ((z • 1 - H).det * (z • 1 - H)⁻¹.trace) z`,
   and `HasDerivAt (fun w => log (w • 1 - H).det) ((z • 1 - H)⁻¹.trace) z`.
4. **Graded Spectral Berezinian & Centerpiece Log-Derivative Theorem**:
   Proves
   `HasDerivAt (fun w => log (gradedBerezinian (w • 1 - H₀) (w • 1 - H₁)))`
   `(gradedSupertrace (z • 1 - H₀)⁻¹ (z • 1 - H₁)⁻¹) z`,
   i.e., `d/dz log Ber(zI - H) = Str((zI - H)⁻¹)`, plus the odd-reflection sign
   flip on `gradedBerezinian`.
5. **Conditional Hilbert–Pólya Spectral Criterion**:
   Documents explicitly that constructing a self-adjoint operator realizing the
   completed zeta function remains open. Given a spectral realization with real
   zeros, deduces `_root_.RiemannHypothesis` and connects directly to
   `riemannHypothesis_collapses_virtual_mirror_and_minimizes_drum_envelope`.
6. **Non-Commutativity Witnesses**:
   Explicit `realCliffordJ`, `realCliffordEps` in `Matrix (Fin 2) (Fin 2) ℝ`
   and `complexSpectralE1`, `complexSpectralE2` in `Matrix (Fin 2) (Fin 2) ℂ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.SpectralErlangenBerezinian

open Matrix
open scoped BigOperators
open InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses

/-! ## 1. Arithmetic Length Spectrum & Local Prime Cavity Operator -/

section ArithmeticLengthSpectrum

/-- Logarithmic length `ℓ_{p,m} = m * log p` of the `m`-th prime-cavity echo. -/
def primeLength (p m : ℕ) : ℝ :=
  (m : ℝ) * Real.log (p : ℝ)

theorem primeLength_add (p m k : ℕ) :
    primeLength p (m + k) = primeLength p m + primeLength p k := by
  unfold primeLength
  push_cast
  ring

theorem primeLength_pos {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    0 < primeLength p m := by
  unfold primeLength
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact mul_pos hm0 (Real.log_pos hp1)

/-- Local prime cavity round-trip operator `T_p(s) = exp(-s * log p) • ρ(σ)`. -/
def localPrimeCavityOp {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    Matrix (Fin d) (Fin d) ℂ :=
  Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) • (ρ σ : Matrix (Fin d) (Fin d) ℂ)

private lemma exp_arg_pow_eq (p m : ℕ) (s : ℂ) :
    (m : ℂ) * (-((Real.log (p : ℝ) : ℂ) * s)) = -((primeLength p m : ℂ) * s) := by
  unfold primeLength
  push_cast
  ring

theorem localPrimeCavityOp_pow {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) (m : ℕ) :
    (localPrimeCavityOp ρ p s σ) ^ m =
      Complex.exp (-((primeLength p m : ℂ) * s)) • (ρ (σ ^ m) : Matrix (Fin d) (Fin d) ℂ) := by
  unfold localPrimeCavityOp
  rw [smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← Complex.exp_nat_mul, exp_arg_pow_eq]

theorem localPrimeCavityOp_trace_pow {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) (m : ℕ) :
    ((localPrimeCavityOp ρ p s σ) ^ m).trace =
      Complex.exp (-((primeLength p m : ℂ) * s)) * artinFrobeniusEchoTrace ρ σ m := by
  rw [localPrimeCavityOp_pow, Matrix.trace_smul, smul_eq_mul]
  rfl

theorem localPrimeCavityOp_det_one_sub {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    (1 - localPrimeCavityOp ρ p s σ).det = artinLocalInvEuler ρ p s σ := rfl

end ArithmeticLengthSpectrum

/-! ## 2. Real Clifford Modular Spectral Structure & Orthogonal Flow -/

section RealCliffordModularSpectrum

/-- Algebraic Klein–Clifford involution `K = J * ε` built from anticommuting
complex structure `J² = -1` and grading `ε² = 1`. -/
theorem real_clifford_K_laws {R : Type*} [Ring R] (J ε : R)
    (hJ : J * J = -1) (hε : ε * ε = 1) (hanti : J * ε = -(ε * J)) :
    let K := J * ε
    K * K = 1 ∧ K * ε = -(ε * K) ∧ K * J = -(J * K) := by
  intro K
  have hεJ : ε * J = -(J * ε) := by
    rw [hanti, neg_neg]
  have hK2 : K * K = 1 := by
    calc (J * ε) * (J * ε)
        = J * (ε * J) * ε := by simp only [mul_assoc]
      _ = J * (-(J * ε)) * ε := by rw [hεJ]
      _ = -((J * J) * (ε * ε)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-1) * 1) := by rw [hJ, hε]
      _ = 1 := by simp
  have hKε : K * ε = -(ε * K) := by
    calc (J * ε) * ε = J * (ε * ε) := by rw [mul_assoc]
      _ = J := by rw [hε, mul_one]
      _ = -(ε * (J * ε)) := by
            rw [← mul_assoc, hεJ, neg_mul, neg_neg, mul_assoc, hε, mul_one]
  have hKJ : K * J = -(J * K) := by
    calc (J * ε) * J = J * (ε * J) := by rw [mul_assoc]
      _ = J * (-(J * ε)) := by rw [hεJ]
      _ = -(J * (J * ε)) := by rw [mul_neg]
  exact ⟨hK2, hKε, hKJ⟩

local instance {n : Type*} [Fintype n] [DecidableEq n] :
    NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing

local instance {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.linftyOpNormedAlgebra

local instance {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℚ (Matrix n n ℝ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix n n ℝ)

/-- Doubled-real orthogonal modular flow `U(t) = exp(t • (J * H))`. -/
def realModularFlow {n : ℕ} (J H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t • (J * H))

theorem realModularFlow_zero {n : ℕ} (J H : Matrix (Fin n) (Fin n) ℝ) :
    realModularFlow J H 0 = 1 := by
  simp [realModularFlow]

theorem realModularFlow_add {n : ℕ} (J H : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    realModularFlow J H (t + s) = realModularFlow J H t * realModularFlow J H s := by
  unfold realModularFlow
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl (J * H)).smul_left t).smul_right s)

/-- Skew-symmetry of `J * H` gives exact orthogonality `U(t)ᵀ = U(-t)` and
`U(t)ᵀ * U(t) = 1` without introducing an imaginary scalar. -/
theorem realModularFlow_orthogonal {n : ℕ} (J H : Matrix (Fin n) (Fin n) ℝ)
    (hJskew : Jᵀ = -J) (hHsym : Hᵀ = H) (hcomm : J * H = H * J) (t : ℝ) :
    (realModularFlow J H t)ᵀ = realModularFlow J H (-t) ∧
      (realModularFlow J H t)ᵀ * realModularFlow J H t = 1 := by
  have hskew : (J * H)ᵀ = -(J * H) := by
    rw [Matrix.transpose_mul, hHsym, hJskew, Matrix.mul_neg, hcomm]
  have htr_exp : (realModularFlow J H t)ᵀ = realModularFlow J H (-t) := by
    unfold realModularFlow
    have hpow : ∀ m : ℕ, ((t • (J * H)) ^ m)ᵀ = ((t • (J * H))ᵀ) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, Matrix.transpose_mul, ih, ← pow_succ']
    have hcont : Continuous (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
      (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.continuous_of_finiteDimensional
    have hsum : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹) • (t • (J * H)) ^ m)
        (NormedSpace.exp (t • (J * H))) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • (J * H))
    have htr : (NormedSpace.exp (t • (J * H)))ᵀ = NormedSpace.exp (t • (J * H))ᵀ := by
      have hmap := hsum.map (Matrix.transposeAddEquiv (Fin n) (Fin n) ℝ).toAddMonoidHom hcont
      have hsum_tr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • (J * H))ᵀ
      exact (hmap.congr_fun fun m => by
        change ((m.factorial : ℝ)⁻¹) • ((t • (J * H))ᵀ) ^ m =
          (((m.factorial : ℝ)⁻¹) • (t • (J * H)) ^ m)ᵀ
        rw [← hpow m, Matrix.transpose_smul]).unique hsum_tr
    rw [htr, Matrix.transpose_smul, hskew, smul_neg, ← neg_smul]
  refine ⟨htr_exp, ?_⟩
  rw [htr_exp, ← realModularFlow_add, neg_add_cancel, realModularFlow_zero]

end RealCliffordModularSpectrum

/-! ## 3. Finite-Dimensional Jacobi Determinant Derivative & Resolvent Trace -/

section ArithmeticSpectralDeterminant

/-- Helper: if a permutation of `Fin n` fixes every element except possibly `k`,
then it is the identity permutation. -/
private lemma perm_eq_one_of_eq_on_erase {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n)
    (hfix : ∀ i ∈ Finset.univ.erase k, σ i = i) : σ = 1 := by
  ext i
  by_cases hi : i = k
  · have hσi : σ i = i := by
      by_contra hne
      have hne_k : σ i ≠ k := by rwa [← hi]
      have hmem : σ i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hne_k, Finset.mem_univ _⟩
      exact hne (σ.injective (hfix (σ i) hmem))
    simp [hσi]
  · simp [hfix i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)]

/-- **Jacobi determinant derivative at the identity**:
`d/dh|_{h=0} det(I + h R) = Tr(R)` for any finite complex matrix `R`. -/
theorem hasDerivAt_det_one_add_smul {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun h : ℂ => (1 + h • R).det) R.trace 0 := by
  have hfun : (fun h : ℂ => (1 + h • R).det) =
      fun h : ℂ => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + h * R (σ i) i) := by
    funext h
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
  rw [hfun]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt
        (fun h : ℂ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + h * R (σ i) i))
        (if σ = 1 then R.trace else 0) 0 := by
    intro σ
    have hprod :
        HasDerivAt
          (fun h : ℂ =>
            ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + h * R (σ i) i))
          (∑ k : Fin n,
            (∏ i ∈ Finset.univ.erase k, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) * R (σ k) k)
          0 := by
      have haux : ∀ s : Finset (Fin n),
          HasDerivAt
            (fun h : ℂ => ∏ i ∈ s, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + h * R (σ i) i))
            (∑ k ∈ s, (∏ i ∈ s.erase k, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) * R (σ k) k)
            0 := by
        classical
        intro s
        induction s using Finset.induction with
        | empty =>
          simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)
        | @insert a s ha ih =>
          have ha_deriv :
              HasDerivAt
                (fun h : ℂ => (1 : Matrix (Fin n) (Fin n) ℂ) (σ a) a + h * R (σ a) a)
                (R (σ a) a) 0 := by
            simpa [one_mul] using
              ((hasDerivAt_id (0 : ℂ)).mul_const (R (σ a) a)).const_add
                ((1 : Matrix (Fin n) (Fin n) ℂ) (σ a) a)
          have hmul_deriv := ha_deriv.mul ih
          have hfun_eq :
              (fun h : ℂ =>
                ∏ i ∈ insert a s, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + h * R (σ i) i)) =
              fun h : ℂ =>
                ((1 : Matrix (Fin n) (Fin n) ℂ) (σ a) a + h * R (σ a) a) *
                  ∏ i ∈ s, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + h * R (σ i) i) := by
            funext h
            rw [Finset.prod_insert ha]
          rw [hfun_eq]
          refine hmul_deriv.congr_deriv ?_
          rw [Finset.sum_insert ha, Finset.erase_insert ha]
          have hhead :
              R (σ a) a * ∏ i ∈ s, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + 0 * R (σ i) i) =
                (∏ i ∈ s, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) * R (σ a) a := by
            simp [mul_comm]
          have htail :
              ((1 : Matrix (Fin n) (Fin n) ℂ) (σ a) a + 0 * R (σ a) a) *
                  ∑ k ∈ s, (∏ i ∈ s.erase k, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) * R (σ k) k =
                ∑ k ∈ s,
                  (∏ i ∈ (insert a s).erase k, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) * R (σ k) k := by
            simp only [zero_mul, add_zero, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hka : a ≠ k := fun h => ha (h ▸ hk)
            rw [Finset.erase_insert_of_ne hka, Finset.prod_insert (by simp [ha])]
            ring
          rw [hhead, htail]
      exact haux Finset.univ
    have hmul := hprod.const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
    by_cases hσ : σ = 1
    · subst hσ
      rw [ite_eq_left rfl]
      refine hmul.congr_deriv ?_
      simp [Matrix.trace, Matrix.diag, Matrix.one_apply]
    · rw [ite_eq_right hσ]
      refine hmul.congr_deriv ?_
      have hsum0 :
          (∑ k : Fin n,
            (∏ i ∈ Finset.univ.erase k, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) *
              R (σ k) k) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hex : ∃ i ∈ Finset.univ.erase k, σ i ≠ i := by
          by_contra hall
          push Not at hall
          exact hσ (perm_eq_one_of_eq_on_erase σ k hall)
        rcases hex with ⟨i, hi, hne⟩
        have hprod0 :
            (∏ j ∈ Finset.univ.erase k, (1 : Matrix (Fin n) (Fin n) ℂ) (σ j) j) = 0 :=
          Finset.prod_eq_zero hi (by simp [hne])
        rw [hprod0, zero_mul]
      rw [hsum0, mul_zero]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => hterm σ
  refine hsum.congr_deriv ?_
  simp

/-- **Resolvent-determinant derivative**: at any resolvent point `z` where
`det(z I - H) ≠ 0`, `d/dw|_{w=z} det(w I - H) = det(z I - H) * Tr((z I - H)⁻¹)`. -/
theorem hasDerivAt_det_sub {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) {z : ℂ}
    (hdet : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det ≠ 0) :
    HasDerivAt (fun w : ℂ => (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det)
      ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det *
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹.trace) z := by
  let A : Matrix (Fin n) (Fin n) ℂ := z • 1 - H
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hmul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hfac : ∀ w : ℂ, (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det =
      A.det * (1 + (w - z) • A⁻¹).det := by
    intro w
    have hmat : w • (1 : Matrix (Fin n) (Fin n) ℂ) - H = A * (1 + (w - z) • A⁻¹) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hmul_inv]
      dsimp [A]
      rw [sub_smul]
      abel
    rw [hmat, Matrix.det_mul]
  have hshift : HasDerivAt (fun w : ℂ => w - z) 1 z := (hasDerivAt_id z).sub_const z
  have hcomp : HasDerivAt (fun w : ℂ => (1 + (w - z) • A⁻¹).det) (A⁻¹.trace * 1) z := by
    let g : ℂ → ℂ := fun h => (1 + h • A⁻¹).det
    let sfun : ℂ → ℂ := fun w => w - z
    have hshift' : HasDerivAt sfun 1 z := hshift
    have hg : HasDerivAt g A⁻¹.trace (sfun z) := by
      simpa [g, sfun, sub_self] using hasDerivAt_det_one_add_smul A⁻¹
    exact hg.comp z hshift'
  have htot := hcomp.const_mul A.det
  refine (htot.congr_deriv (by rw [mul_one])).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hfac)

/-- **Log-determinant resolvent identity**:
`d/dw|_{w=z} log det(w I - H) = Tr((z I - H)⁻¹)` on the principal branch slit plane. -/
theorem hasDerivAt_log_det_sub {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) {z : ℂ}
    (hslit : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ => Complex.log (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det)
      ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹.trace) z := by
  have hdet : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det ≠ 0 :=
    Complex.slitPlane_ne_zero hslit
  have hd := (hasDerivAt_det_sub H hdet).clog hslit
  refine hd.congr_deriv ?_
  field_simp [hdet]

end ArithmeticSpectralDeterminant

/-! ## 4. Graded Spectral Berezinian & Log-Derivative Centerpiece -/

section GradedSpectralBerezinian

/-- Body Berezinian `Ber(A ⊕ D) = det(A) / det(D)` of a `ℤ/2`-graded block operator. -/
def gradedBerezinian {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  A.det / D.det

/-- Supertrace `Str(A ⊕ D) = Tr(A) - Tr(D)` of a `ℤ/2`-graded block operator. -/
def gradedSupertrace {p q : ℕ}
    (A : Matrix (Fin p) (Fin p) ℂ) (D : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  A.trace - D.trace

/-- Derivative of the graded spectral Berezinian of `z I - (H₀ ⊕ H₁)`. -/
theorem hasDerivAt_gradedBerezinian_sub {p q : ℕ}
    (H₀ : Matrix (Fin p) (Fin p) ℂ) (H₁ : Matrix (Fin q) (Fin q) ℂ) {z : ℂ}
    (hdet₀ : (z • (1 : Matrix (Fin p) (Fin p) ℂ) - H₀).det ≠ 0)
    (hdet₁ : (z • (1 : Matrix (Fin q) (Fin q) ℂ) - H₁).det ≠ 0) :
    HasDerivAt
      (fun w : ℂ => gradedBerezinian (w • 1 - H₀) (w • 1 - H₁))
      (gradedBerezinian (z • 1 - H₀) (z • 1 - H₁) *
        gradedSupertrace (z • 1 - H₀)⁻¹ (z • 1 - H₁)⁻¹) z := by
  have hd₀ := hasDerivAt_det_sub H₀ hdet₀
  have hd₁ := hasDerivAt_det_sub H₁ hdet₁
  have hdiv := hd₀.div hd₁ hdet₁
  refine hdiv.congr_deriv ?_
  unfold gradedBerezinian gradedSupertrace
  field_simp [hdet₁]

/-- **Centerpiece Theorem (Graded Spectral Trace–Determinant–Resolvent Correspondence)**:
At any resolvent point `z` where both blocks are invertible and `Ber(zI - H)` lies
in the principal branch slit plane,
`d/dw|_{w=z} log Ber(w I - H) = Str((z I - H)⁻¹)`. -/
theorem hasDerivAt_log_gradedBerezinian_sub {p q : ℕ}
    (H₀ : Matrix (Fin p) (Fin p) ℂ) (H₁ : Matrix (Fin q) (Fin q) ℂ) {z : ℂ}
    (hdet₀ : (z • (1 : Matrix (Fin p) (Fin p) ℂ) - H₀).det ≠ 0)
    (hdet₁ : (z • (1 : Matrix (Fin q) (Fin q) ℂ) - H₁).det ≠ 0)
    (hslit : gradedBerezinian (z • 1 - H₀) (z • 1 - H₁) ∈ Complex.slitPlane) :
    HasDerivAt
      (fun w : ℂ => Complex.log (gradedBerezinian (w • 1 - H₀) (w • 1 - H₁)))
      (gradedSupertrace (z • 1 - H₀)⁻¹ (z • 1 - H₁)⁻¹) z := by
  have hber_ne : gradedBerezinian (z • 1 - H₀) (z • 1 - H₁) ≠ 0 :=
    Complex.slitPlane_ne_zero hslit
  have hd := (hasDerivAt_gradedBerezinian_sub H₀ H₁ hdet₀ hdet₁).clog hslit
  refine hd.congr_deriv ?_
  field_simp [hber_ne]

/-- Odd reflection gauge transformation flips the sign of `gradedBerezinian`. -/
theorem gradedBerezinian_odd_reflection_sign {p q : ℕ}
    (A U₀ : Matrix (Fin p) (Fin p) ℂ) (D U₁ : Matrix (Fin q) (Fin q) ℂ)
    (h₀ : U₀.det = -1) (h₁ : U₁.det = 1) :
    gradedBerezinian (A * U₀) (D * U₁) = -gradedBerezinian A D := by
  unfold gradedBerezinian
  rw [Matrix.det_mul, Matrix.det_mul, h₀, h₁, mul_neg_one, mul_one, neg_div]

end GradedSpectralBerezinian

/-! ## 5. Conditional Hilbert–Pólya Spectral Criterion -/

section HilbertPolyaSpectralCriterion

/-- **Conditional Hilbert–Pólya Criterion**:
If a spectral determinant `D : ℂ → ℂ` vanishes at every centered nontrivial zero
`(s - 1/2) / i` of `riemannZeta` and all zeros of `D` are real, then
`_root_.RiemannHypothesis` holds, collapsing the virtual mirror and minimizing
the prime-drum envelope. Constructing such an operator `H` with `D(t) = det_reg(tI - H)`
is open and is NOT asserted here. -/
theorem riemannHypothesis_of_real_spectral_realization
    (D : ℂ → ℂ)
    (hcorr : ∀ s : ℂ, riemannZeta s = 0 →
      (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 →
      D ((s - 1 / 2) / Complex.I) = 0)
    (hreal : ∀ t : ℂ, D t = 0 → t.im = 0) :
    _root_.RiemannHypothesis := by
  intro s hz htriv hs1
  have him : ((s - 1 / 2) / Complex.I).im = 0 := hreal _ (hcorr s hz htriv hs1)
  have hcalc : ((s - 1 / 2) / Complex.I).im = -(s.re - 1 / 2) := by
    rw [div_eq_mul_inv, Complex.inv_I]
    simp [Complex.mul_im]
  linarith

theorem real_spectral_realization_collapses_mirror
    (D : ℂ → ℂ)
    (hcorr : ∀ s : ℂ, riemannZeta s = 0 →
      (¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 →
      D ((s - 1 / 2) / Complex.I) = 0)
    (hreal : ∀ t : ℂ, D t = 0 → t.im = 0)
    {ρ : ℂ} (hzero : riemannZeta ρ = 0)
    (htrivial : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) (hone : ρ ≠ 1) :
    ρ.re = 1 / 2 ∧
      criticalMirror ρ = ρ ∧
      (∀ k : ℝ, (2 * ρ.re - 1) / ((1 / 2 - ρ.re) ^ 2 + (k - ρ.im) ^ 2) = 0) ∧
      (∀ x : ℝ, 1 < x → max (x ^ ρ.re) (x ^ (criticalMirror ρ).re) = Real.sqrt x) :=
  riemannHypothesis_collapses_virtual_mirror_and_minimizes_drum_envelope
    (riemannHypothesis_of_real_spectral_realization D hcorr hreal) hzero htrivial hone

end HilbertPolyaSpectralCriterion

/-! ## 6. Concrete Non-Commutativity Witnesses (T16) -/

section Witnesses

/-- Concrete real Clifford complex structure `J` (`J² = -1`) in `Mat₂(ℝ)`. -/
def realCliffordJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Concrete real Clifford grading `ε` (`ε² = 1`) in `Mat₂(ℝ)`. -/
def realCliffordEps : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem realClifford_relations_and_noncomm_witness :
    realCliffordJ * realCliffordJ = -1 ∧
      realCliffordEps * realCliffordEps = 1 ∧
      realCliffordJ * realCliffordEps = -(realCliffordEps * realCliffordJ) ∧
      realCliffordJ * realCliffordEps ≠ realCliffordEps * realCliffordJ := by
  have h1 : realCliffordJ * realCliffordJ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realCliffordJ, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : realCliffordEps * realCliffordEps = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realCliffordEps, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : realCliffordJ * realCliffordEps = -(realCliffordEps * realCliffordJ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [realCliffordJ, realCliffordEps, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : realCliffordJ * realCliffordEps ≠ realCliffordEps * realCliffordJ := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [realCliffordJ, realCliffordEps, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  exact ⟨h1, h2, h3, h4⟩

/-- Concrete non-commuting complex matrix witness pair in `Mat₂(ℂ)`. -/
def complexSpectralE1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def complexSpectralE2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem complexSpectral_noncomm_witness :
    complexSpectralE1 * complexSpectralE2 ≠ complexSpectralE2 * complexSpectralE1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [complexSpectralE1, complexSpectralE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

end Witnesses

end InfoGeometry.Arithmetic.SpectralErlangenBerezinian
