/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.Clifford.LogCftMonodromy
import InfoGeometry.Canonical.BostConnesKMS
import InfoGeometry.Arithmetic.PrimeParityLogit
import InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization
import InfoGeometry.Canonical.ArnoldCohenMatrixResidualTopological
import InfoGeometry.Canonical.GuinandWeilExplicitFormulaBridge
import InfoGeometry.Dynamics.MonodromyTraceExamples

/-!
# Cyclic / Shtuka Arithmetic Obstruction, Log de Rham Monodromy & Quantization

Formalizes the finite-algebraic and analytic core of Blocks 1 and 4 from the
cyclic-cohomology / `THH(ℤ)` / "absolute shtukas" epistemic compilation:

1. **Twin Obstruction of `ℤ` (`[kernel_verified]`)**:
   - `int_tensor_int_collapse : (ℤ ⊗[ℤ] ℤ) ≃ₐ[ℤ] ℤ`
   - `int_tensor_int_linear_collapse : (ℤ ⊗[ℤ] ℤ) ≃ₗ[ℤ] ℤ`
   - `int_tensor_self_diagonal (a b : ℤ) : Algebra.TensorProduct.lid ℤ ℤ (a ⊗ₜ[ℤ] b) = a * b`
   - `int_kaehler_differential_subsingleton : Subsingleton Ω[ℤ⁄ℤ]`
   - `int_kaehler_differential_eq_zero`, `int_derivation_eq_zero`

2. **Noncommutative Inner Derivation (`[kernel_verified]`, `[accepted_limited_scope]`)**:
   - `innerDeriv (D f : A) := D * f - f * D`
   - `innerDeriv_mul` (Leibniz rule over arbitrary associative `[Ring A]`)
   - `innerDeriv_sigmaZ_sigmaX_eq` (`= (2 : ℝ) • massJ`) and `innerDeriv_sigmaZ_sigmaX_ne_zero`
   *Scope*: algebraic commutator derivation on an associative ring / `Mat2R`;
   infinite-dimensional Connes spectral triples `(A, H, D)` and `THH(ℤ) = ℤ ∧_𝕊 ℤ`
   remain `[bucket_3_open_debt]`.

3. **Log de Rham Monodromy & Nilpotent Thickening (`[kernel_verified]`, `[accepted_limited_scope]`)**:
   - `monodromy_frobenius_pow`: `N * φ = (p : ℕ) • (φ * N) → N * φ ^ k = (p ^ k : ℕ) • (φ ^ k * N)`
   - `nilpotent_one_add_pow`: `N ^ 2 = 0 → (1 + t • N) ^ k = 1 + ((k : ℝ) * t) • N`
   - `logFrobeniusMat (p : ℝ) := !![1, 0; 0, p]` and `jordanNilpotent_mul_logFrobeniusMat`
   *Scope*: concrete ring/matrix monodromy laws; Fontaine `B_st` and Hyodo–Kato
   cohomology remain `[bucket_3_open_debt]`.

4. **Parabolic `ℝ₊ˣ` Orbit Lengths, Prime Damping & Bohr–Sommerfeld Balance
   (`[kernel_verified]`, `[accepted_limited_scope]`)**:
   - `prime_orbit_log_length`, `primeDampingFactor_eq_exp`
   - `bohrSommerfeld_finite_place_balance` (via `bohrSommerfeld_quantized_iff`)
   *Scope*: finite-place balance identity and real exponential prime damping;
   global Weil explicit formula contour integrals and Arakelov compactifications
   remain `[bucket_3_open_debt]`.

5. **Arnold Matrix Residual vs. Jordan Winding Readout (`[kernel_verified]`, `[accepted_limited_scope]`)**:
   - `arnold_residual_vs_jordan_winding` and `hadjiivanovMonodromy_trace_blind_to_winding`
   *Scope*: finite matrix Frobenius loss and rank-2 Jordan winding vs. trace
   collapse; Floer homology and Picard–Lefschetz theory remain `[bucket_3_open_debt]`.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.CyclicShtukaArithmeticObstruction

open scoped TensorProduct BigOperators
open Matrix
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Clifford.LogCftMonodromy
open InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization
open InfoGeometry.Canonical
open InfoGeometry.Canonical.GuinandWeil
open InfoGeometry.Dynamics.MonodromyTraceExamples

set_option autoImplicit false

/-! ## 1. Twin Obstruction of `ℤ`: Diagonal Tensor Collapse and Vanishing Kähler Differentials -/

/-- `[kernel_verified]` Classical commutative self-product diagonal collapse
`ℤ ⊗[ℤ] ℤ ≃ₐ[ℤ] ℤ`. In `THH(ℤ)`, replacing `⊗[ℤ]` by `∧_𝕊` avoids this collapse
(`[bucket_3_open_debt]`). -/
def int_tensor_int_collapse : (ℤ ⊗[ℤ] ℤ) ≃ₐ[ℤ] ℤ :=
  Algebra.TensorProduct.lid ℤ ℤ

/-- `[kernel_verified]` `ℤ`-linear form of the self-tensor collapse
`ℤ ⊗[ℤ] ℤ ≃ₗ[ℤ] ℤ`. -/
def int_tensor_int_linear_collapse : (ℤ ⊗[ℤ] ℤ) ≃ₗ[ℤ] ℤ :=
  TensorProduct.lid ℤ ℤ

/-- `[kernel_verified]` Explicit diagonal evaluation `a ⊗ₜ[ℤ] b ↦ a * b` under
the tensor collapse equivalence. -/
theorem int_tensor_self_diagonal (a b : ℤ) :
    Algebra.TensorProduct.lid ℤ ℤ (a ⊗ₜ[ℤ] b) = a * b := by
  simp [Algebra.TensorProduct.lid_tmul]

/-- `[kernel_verified]` The module of Kähler differentials `Ω[ℤ⁄ℤ]` is a
subsingleton because `algebraMap ℤ ℤ = id` is surjective. -/
theorem int_kaehler_differential_subsingleton : Subsingleton Ω[ℤ⁄ℤ] :=
  KaehlerDifferential.subsingleton_of_surjective ℤ ℤ Function.surjective_id

/-- `[kernel_verified]` Every Kähler 1-form over `ℤ / ℤ` vanishes identically. -/
theorem int_kaehler_differential_eq_zero (ω : Ω[ℤ⁄ℤ]) : ω = 0 :=
  @Subsingleton.elim _ int_kaehler_differential_subsingleton ω 0

/-- `[kernel_verified]` Every `ℤ`-linear derivation `D : Derivation ℤ ℤ M`
vanishes identically on `ℤ`. -/
theorem int_derivation_eq_zero {M : Type*} [AddCommMonoid M] [Module ℤ M]
    (D : Derivation ℤ ℤ M) (n : ℤ) : D n = 0 := by
  simpa using D.map_algebraMap n

/-! ## 2. Noncommutative Inner Derivation and Leibniz Rule -/

/-- `[kernel_verified]` Algebraic inner derivation `d_D(f) = [D, f] = D * f - f * D`
in an associative ring. -/
def innerDeriv {A : Type*} [Ring A] (D f : A) : A :=
  D * f - f * D

/-- `[kernel_verified]` `[accepted_limited_scope]` Exact Leibniz rule for the
algebraic inner derivation `innerDeriv D (f * g) = innerDeriv D f * g + f * innerDeriv D g`. -/
theorem innerDeriv_mul {A : Type*} [Ring A] (D f g : A) :
    innerDeriv D (f * g) = innerDeriv D f * g + f * innerDeriv D g := by
  simp only [innerDeriv]
  noncomm_ring

/-- `[kernel_verified]` Concrete `Mat2R` inner derivation `[sigmaZ, sigmaX] = 2 • massJ`. -/
theorem innerDeriv_sigmaZ_sigmaX_eq :
    innerDeriv sigmaZ sigmaX = (2 : ℝ) • massJ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [innerDeriv, sigmaZ, sigmaX, massJ, Matrix.mul_apply, Fin.sum_univ_two]

/-- `[kernel_verified]` `[accepted_limited_scope]` Non-vanishing of the finite
noncommutative differential `[sigmaZ, sigmaX] ≠ 0` in `Mat2R` (contrasted with
`Ω[ℤ⁄ℤ] = 0`). -/
theorem innerDeriv_sigmaZ_sigmaX_ne_zero :
    innerDeriv sigmaZ sigmaX ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [innerDeriv_sigmaZ_sigmaX_eq] at h01
  norm_num [massJ] at h01

/-! ## 3. Log de Rham Monodromy and Nilpotent Thickening -/

/-- `[kernel_verified]` `[accepted_limited_scope]` Inductive power scaling for the
log de Rham monodromy–Frobenius relation `N * φ = p • (φ * N) ⟹ N * φ^k = p^k • (φ^k * N)`. -/
theorem monodromy_frobenius_pow {A : Type*} [Ring A] (N φ : A) (p : ℕ)
    (h : N * φ = (p : ℕ) • (φ * N)) (k : ℕ) :
    N * φ ^ k = (p ^ k : ℕ) • (φ ^ k * N) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      calc
        N * φ ^ (k + 1) = (N * φ ^ k) * φ := by rw [pow_succ, mul_assoc]
        _ = ((p ^ k : ℕ) • (φ ^ k * N)) * φ := by rw [ih]
        _ = (p ^ k : ℕ) • (φ ^ k * (N * φ)) := by
            rw [smul_mul_assoc, mul_assoc]
        _ = (p ^ k : ℕ) • (φ ^ k * ((p : ℕ) • (φ * N))) := by rw [h]
        _ = (p ^ k : ℕ) • ((p : ℕ) • (φ ^ k * (φ * N))) := by
            rw [mul_smul_comm]
        _ = (p ^ (k + 1) : ℕ) • (φ ^ (k + 1) * N) := by
            rw [← mul_nsmul', ← pow_succ, ← mul_assoc, ← pow_succ]

/-- `[kernel_verified]` `[accepted_limited_scope]` First-order nilpotent thickening
binomial truncation: if `N ^ 2 = 0`, then `(1 + t • N) ^ k = 1 + (k * t) • N`. -/
theorem nilpotent_one_add_pow {A : Type*} [Ring A] [Algebra ℝ A] (N : A)
    (hN : N ^ 2 = 0) (t : ℝ) (k : ℕ) :
    (1 + t • N) ^ k = 1 + ((k : ℝ) * t) • N := by
  have hNN : N * N = 0 := by simpa [sq] using hN
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rw [pow_succ, ih]
      have hmul :
          (1 + ((k : ℝ) * t) • N) * (1 + t • N) =
            1 + (((k : ℝ) * t) • N + t • N) := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
          hNN, smul_zero, add_zero]
        abel
      rw [hmul, ← add_smul]
      push_cast
      ring_nf

/-- `[kernel_verified]` Concrete `2 × 2` Frobenius diagonal operator
`diag(1, p)` realizing `N φ = p φ N` with `jordanNilpotent`. -/
def logFrobeniusMat (p : ℝ) : Mat2R :=
  !![1, 0; 0, p]

/-- `[kernel_verified]` `[accepted_limited_scope]` Concrete `Mat2R` realization of
the log de Rham monodromy relation `N * φ = p • (φ * N)`. -/
theorem jordanNilpotent_mul_logFrobeniusMat (p : ℝ) :
    (jordanNilpotent : Mat2R) * logFrobeniusMat p =
      p • (logFrobeniusMat p * jordanNilpotent) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jordanNilpotent, logFrobeniusMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `[kernel_verified]` `[accepted_limited_scope]` Iterated `Mat2R` Frobenius
scaling `N * φ^k = p^k • (φ^k * N)` instantiated from `monodromy_frobenius_pow`. -/
theorem jordanNilpotent_mul_logFrobeniusMat_pow (p k : ℕ) :
    (jordanNilpotent : Mat2R) * (logFrobeniusMat (p : ℝ)) ^ k =
      (p ^ k : ℕ) • ((logFrobeniusMat (p : ℝ)) ^ k * jordanNilpotent) := by
  have h1 : (jordanNilpotent : Mat2R) * logFrobeniusMat (p : ℝ) =
      p • (logFrobeniusMat (p : ℝ) * jordanNilpotent) := by
    rw [jordanNilpotent_mul_logFrobeniusMat (p : ℝ), ← Nat.cast_smul_eq_nsmul ℝ]
  exact monodromy_frobenius_pow jordanNilpotent (logFrobeniusMat (p : ℝ)) p h1 k

/-! ## 4. Parabolic `ℝ₊ˣ` Orbit Lengths, Prime Damping & Bohr–Sommerfeld Balance -/

/-- `[kernel_verified]` Periodic orbit length `ln(p^n) = n * ln p` for prime-power
orbits along the scaling flow `ℝ₊ˣ`. -/
theorem prime_orbit_log_length (p n : ℕ) :
    Real.log ((p : ℝ) ^ n) = (n : ℝ) * Real.log p :=
  Real.log_pow (p : ℝ) n

/-- `[kernel_verified]` `[accepted_limited_scope]` Prime damping factor expressed
exponentially in terms of orbit length: `p^(-m/2) = exp(-(m * ln p) / 2)`. -/
theorem primeDampingFactor_eq_exp {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    primeDampingFactor p m = Real.exp (-((m : ℝ) * Real.log p) / 2) := by
  have hp_pos : (0 : ℝ) < p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [primeDampingFactor, Real.rpow_def_of_pos hp_pos]
  congr 1
  ring

/-- `[kernel_verified]` `[accepted_limited_scope]` Finite-place Bohr–Sommerfeld
action balance: combining an archimedean action `S_inf` with finitely many local
place contributions `∑ i ∈ s, S_p i` gives trivial `U(1)` holonomy iff the total
action lies in `2πℤ`. Reuses `bohrSommerfeld_quantized_iff`. -/
theorem bohrSommerfeld_finite_place_balance {ι : Type*} (s : Finset ι)
    (S_inf : ℝ) (S_p : ι → ℝ) :
    bohrSommerfeldHolonomy (S_inf + ∑ i ∈ s, S_p i) = 1 ↔
      ∃ k : ℤ, S_inf + ∑ i ∈ s, S_p i = 2 * Real.pi * k :=
  bohrSommerfeld_quantized_iff (S_inf + ∑ i ∈ s, S_p i)

/-- `[kernel_verified]` Exact cancellation (`S_inf + ∑ i ∈ s, S_p i = 0`)
forces trivial Bohr–Sommerfeld holonomy (`= 1`). -/
theorem bohrSommerfeld_finite_place_exact_balance {ι : Type*} (s : Finset ι)
    (S_inf : ℝ) (S_p : ι → ℝ) (hbal : S_inf + ∑ i ∈ s, S_p i = 0) :
    bohrSommerfeldHolonomy (S_inf + ∑ i ∈ s, S_p i) = 1 := by
  rw [bohrSommerfeld_finite_place_balance]
  exact ⟨0, by simpa using hbal⟩

/-! ## 5. Arnold Matrix Residual vs. Jordan Winding Readout -/

/-- `[kernel_verified]` `[accepted_limited_scope]` Joint invariant/loss contrast:
`arnoldCohenFrobeniusLoss` is nonnegative, `hadjiivanovMonodromy h ^ n` has trace
`2 * lcftPhase h ^ n` (forgetting the nilpotent shear), and the normalized `(0, 1)`
entry recovers the exact winding integer `n`. -/
theorem arnold_residual_vs_jordan_winding {dIn dE : ℕ}
    (Γ : BasisMatrix dIn dE) (i j k : Fin dIn) (h : ℂ) (n : ℕ) :
    0 ≤ arnoldCohenFrobeniusLoss Γ i j k ∧
      (hadjiivanovMonodromy h ^ n).trace = 2 * lcftPhase h ^ n ∧
      (hadjiivanovMonodromy h ^ n) 0 1 / (logShearBase * lcftPhase h ^ n) = (n : ℂ) :=
  ⟨arnoldCohenFrobeniusLoss_nonneg Γ i j k,
    hadjiivanovMonodromy_pow_trace h n,
    hadjiivanovMonodromy_winding_readout h n⟩

/-- `[kernel_verified]` `[countermodel_found]` At `h = 0`, all powers of
`hadjiivanovMonodromy 0` have identical trace `2`, while the `(0, 1)` winding
readouts at `n = 0` and `n = 1` are strictly distinct (`0 ≠ 1`). -/
theorem hadjiivanovMonodromy_trace_blind_to_winding :
    (hadjiivanovMonodromy 0 ^ 1).trace = (hadjiivanovMonodromy 0 ^ 0).trace ∧
      (hadjiivanovMonodromy 0 ^ 1) 0 1 / (logShearBase * lcftPhase 0 ^ 1) ≠
        (hadjiivanovMonodromy 0 ^ 0) 0 1 / (logShearBase * lcftPhase 0 ^ 0) := by
  rw [hadjiivanovMonodromy_pow_trace, hadjiivanovMonodromy_pow_trace,
    hadjiivanovMonodromy_winding_readout, hadjiivanovMonodromy_winding_readout]
  refine ⟨?_, ?_⟩
  · simp [lcftPhase]
  · norm_num

end InfoGeometry.Arithmetic.CyclicShtukaArithmeticObstruction
