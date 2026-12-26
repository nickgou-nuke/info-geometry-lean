/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian
import InfoGeometry.Canonical.CartanFrameCurvatureDeRhamBKMUnification
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Radon–Nikodym Log-Determinant Potential, Grothendieck Jet Ring, & Frame Deformation

This module formalizes the direct connection between:

1. **Radon–Nikodym–Maurer–Cartan score & exponential families:**
   - `neg_logDet_deriv_eq_neg_maurerCartan_trace`: along any entrywise-differentiable invertible
     complex matrix path `ρ`, `-d/dt log ‖det ρ(t)‖ = -Re Tr(ρ(t)⁻¹ ρ') = Re Tr(ρ(t) (-ρ(t)⁻¹ ρ' ρ(t)⁻¹))`.
   - `graded_neg_logBerezinian_deriv_eq_neg_maurerCartan_supertrace`: graded Berezinian form.
   - `modular_exp_family_neg_logDet_deriv`: for any unrestricted exponential family `ρ(z) = exp(-K(z))`,
     `-d/dt log ‖det exp(-K(t))‖ = Re Tr(K')`.
2. **Infinitesimal Grothendieck jet ring `𝕜[X] ⧸ (X^r)`:**
   - For ANY matrix `A : Matrix n n 𝕜` (no nilpotency assumed!), `I + ε A` is invertible in
     `Matrix n n (JetRing 𝕜 r)` with exact truncated Neumann inverse `∑_{j<r} (-1)^j ε^j A^j`.
   - Exact Maurer–Cartan trace jet and exact agreement with the formal derivative of
     `logDetJetPoly 𝕜 r A = ∑_{j<r} ((-1)^j / (j+1)) t^{j+1} Tr(A^{j+1})`.
3. **Global nilpotent deformation law & chiral odd-power vanishing:**
   - `nilpotent_log_norm_det_eq_trace_sum`: for any complex matrix `N` with `N^r = 0` and all `t : ℝ`,
     `log ‖det(I + t N)‖ = ∑_{j<r} ((-1)^j / (j+1)) t^{j+1} Re Tr(N^{j+1})`.
   - `chiral_supertrace_odd_pow_eq_zero`: for any chiral grading `Γ² = 1` with `Γ N = -N Γ` over a
     characteristic-zero field, `Tr(Γ N^{2k+1}) = 0`, so only even powers survive in the graded
     log-determinant jet.
-/

namespace InfoGeometry.Canonical.RadonNikodymJetDeformationBridge

noncomputable section

open InfoGeometry.Canonical.AdelicWeilCharacterMaurerCartanBerezinian
open InfoGeometry.Canonical.CartanFrameCurvatureDeRhamBKMUnification
open Polynomial
open scoped Matrix BigOperators

/-! ## 1. Radon–Nikodym–Maurer–Cartan Score & Exponential-Family Identities -/

/-- **Radon–Nikodym–Maurer–Cartan Score Identity:** for any entrywise-differentiable invertible
    complex matrix path `ρ`, both the Maurer–Cartan form `-Re Tr(ρ⁻¹ ρ')` and the Radon–Nikodym
    expectation form `Re Tr(ρ (-ρ⁻¹ ρ' ρ⁻¹))` equal the derivative of `-log ‖det ρ(z)‖`. -/
theorem neg_logDet_deriv_eq_neg_maurerCartan_trace {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : ℝ → Matrix n n ℂ} {ρ' : Matrix n n ℂ} {t : ℝ}
    (hρ : ∀ i j : n, HasDerivAt (fun z : ℝ => ρ z i j) (ρ' i j) t)
    (hunit : IsUnit (ρ t)) :
    HasDerivAt (fun z : ℝ => -Real.log ‖(ρ z).det‖) (-((ρ t)⁻¹ * ρ').trace.re) t ∧
      HasDerivAt (fun z : ℝ => -Real.log ‖(ρ z).det‖)
        (((ρ t) * (-(((ρ t)⁻¹ * ρ') * (ρ t)⁻¹))).trace.re) t := by
  have hd : HasDerivAt (fun z : ℝ => -Real.log ‖(ρ z).det‖) (-((ρ t)⁻¹ * ρ').trace.re) t := by
    have h := (hasDerivAt_log_norm_det_eq_maurerCartan_trace hρ hunit).fun_neg
    simpa [maurerCartanForm] using h
  refine ⟨hd, ?_⟩
  have hdet_u : IsUnit (ρ t).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have heq : (ρ t) * (-(((ρ t)⁻¹ * ρ') * (ρ t)⁻¹)) = -(ρ' * (ρ t)⁻¹) := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (ρ t) hdet_u, Matrix.one_mul]
  refine hd.congr_deriv ?_
  rw [heq, Matrix.trace_neg, Matrix.trace_mul_comm ρ' (ρ t)⁻¹, Complex.neg_re]

/-- Graded Radon–Nikodym–Maurer–Cartan supertrace identity. -/
theorem graded_neg_logBerezinian_deriv_eq_neg_maurerCartan_supertrace
    {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁]
    {ρ₀ : ℝ → Matrix n₀ n₀ ℂ} {ρ₀' : Matrix n₀ n₀ ℂ}
    {ρ₁ : ℝ → Matrix n₁ n₁ ℂ} {ρ₁' : Matrix n₁ n₁ ℂ} {t : ℝ}
    (hρ₀ : ∀ i j : n₀, HasDerivAt (fun z : ℝ => ρ₀ z i j) (ρ₀' i j) t)
    (hρ₁ : ∀ i j : n₁, HasDerivAt (fun z : ℝ => ρ₁ z i j) (ρ₁' i j) t)
    (hunit₀ : IsUnit (ρ₀ t)) (hunit₁ : IsUnit (ρ₁ t)) :
    HasDerivAt (fun z : ℝ => -gradedNegLogRadonNikodym (ρ₀ z) (ρ₁ z))
      (-(((maurerCartanForm (ρ₀ t) ρ₀').trace - (maurerCartanForm (ρ₁ t) ρ₁').trace).re)) t :=
  (gradedNegLogRadonNikodym_hasDerivAt_maurerCartan hρ₀ hρ₁ hunit₀ hunit₁).neg

/-- For any unrestricted exponential family `ρ(z) = exp(-K(z))`, the derivative of
    `-log ‖det ρ(z)‖` equals `Re Tr(K')`. -/
theorem modular_exp_family_neg_logDet_deriv {n : Type*} [Fintype n] [DecidableEq n]
    {K : ℝ → Matrix n n ℂ} {K' : Matrix n n ℂ} {t : ℝ}
    (hK : ∀ i j : n, HasDerivAt (fun z : ℝ => K z i j) (K' i j) t) :
    HasDerivAt (fun z : ℝ => -Real.log ‖(NormedSpace.exp (-K z)).det‖) (K'.trace.re) t := by
  have heq : (fun z : ℝ => -Real.log ‖(NormedSpace.exp (-K z)).det‖) =
      fun z : ℝ => ∑ i : n, (K z i i).re := by
    ext z
    rw [InfoGeometry.Cocycle.MatrixDetExpTrace.det_exp_eq_exp_trace (-K z),
      ← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Real.log_exp, Matrix.trace_neg,
      Complex.neg_re, neg_neg]
    simp [Matrix.trace, Matrix.diag, Complex.re_sum]
  rw [heq]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i z => (K z i i).re) (A' := fun i => (K' i i).re) (x := t)
    (fun i _ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hK i i))
  simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hsum

/-! ## 2. Infinitesimal Grothendieck Jet Ring `𝕜[X] ⧸ (X^r)` & Log-Determinant Jet -/

/-- The Artinian infinitesimal jet ring `𝕜[X] ⧸ (X^r)` parameterizing order-`r` deformations. -/
abbrev JetRing (𝕜 : Type*) [CommRing 𝕜] (r : ℕ) :=
  Polynomial 𝕜 ⧸ Ideal.span ({(Polynomial.X : Polynomial 𝕜) ^ r} : Set (Polynomial 𝕜))

/-- The nilpotent infinitesimal parameter `ε = X mod (X^r)`. -/
def jetEps (𝕜 : Type*) [CommRing 𝕜] (r : ℕ) : JetRing 𝕜 r :=
  Ideal.Quotient.mk _ Polynomial.X

/-- Nilpotency law `ε^r = 0` in `JetRing 𝕜 r`. -/
theorem jetEps_pow_eq_zero (𝕜 : Type*) [CommRing 𝕜] (r : ℕ) :
    jetEps 𝕜 r ^ r = 0 := by
  unfold jetEps
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- Constant lift of a matrix `A` into `Matrix n n (JetRing 𝕜 r)`. -/
def jetLift {𝕜 n : Type*} [CommRing 𝕜] (r : ℕ) (A : Matrix n n 𝕜) :
    Matrix n n (JetRing 𝕜 r) :=
  A.map ((Ideal.Quotient.mk _).comp Polynomial.C)

/-- Infinitesimal frame deformation `I + ε A` in `Matrix n n (JetRing 𝕜 r)`. -/
def jetDeform {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n 𝕜) : Matrix n n (JetRing 𝕜 r) :=
  1 + jetEps 𝕜 r • jetLift r A

/-- Truncated Neumann series `∑_{j<r} (-1)^j ε^j A^j` in `Matrix n n (JetRing 𝕜 r)`. -/
def jetNeumannInv {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n 𝕜) : Matrix n n (JetRing 𝕜 r) :=
  ∑ j ∈ Finset.range r,
    ((-1 : JetRing 𝕜 r) ^ j * jetEps 𝕜 r ^ j) • (jetLift r A) ^ j

private lemma jet_geom_telescope {R : Type*} [Ring R] (B : R) (r : ℕ) (hB : B ^ r = 0) :
    (1 + B) * (∑ j ∈ Finset.range r, (-1 : R) ^ j * B ^ j) = 1 := by
  have hsplit : ∀ m : ℕ, (1 + B) * (∑ j ∈ Finset.range m, (-1 : R) ^ j * B ^ j) =
      1 - (-1 : R) ^ m * B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, mul_add, ihk]
      have hterm : (1 + B) * ((-1 : R) ^ k * B ^ k) =
          (-1 : R) ^ k * B ^ k - (-1 : R) ^ (k + 1) * B ^ (k + 1) := by
        have hc : Commute B ((-1 : R) ^ k) := (Commute.neg_right (Commute.one_right B)).pow_right _
        calc (1 + B) * ((-1 : R) ^ k * B ^ k)
            = (-1 : R) ^ k * B ^ k + B * ((-1 : R) ^ k * B ^ k) := by rw [add_mul, one_mul]
          _ = (-1 : R) ^ k * B ^ k + (-1 : R) ^ k * (B * B ^ k) := by
                rw [← mul_assoc, hc.eq, mul_assoc]
          _ = (-1 : R) ^ k * B ^ k - (-1 : R) ^ (k + 1) * B ^ (k + 1) := by
                rw [← pow_succ' B k, pow_succ (-1 : R) k]
                noncomm_ring
      rw [hterm]
      abel
  rw [hsplit r, hB, mul_zero, sub_zero]

private lemma jet_geom_telescope_left {R : Type*} [Ring R] (B : R) (r : ℕ) (hB : B ^ r = 0) :
    (∑ j ∈ Finset.range r, (-1 : R) ^ j * B ^ j) * (1 + B) = 1 := by
  have hsplit : ∀ m : ℕ, (∑ j ∈ Finset.range m, (-1 : R) ^ j * B ^ j) * (1 + B) =
      1 - (-1 : R) ^ m * B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, add_mul, ihk]
      have hterm : (-1 : R) ^ k * B ^ k * (1 + B) =
          (-1 : R) ^ k * B ^ k - (-1 : R) ^ (k + 1) * B ^ (k + 1) := by
        rw [mul_add, mul_one, mul_assoc, ← pow_succ B k, pow_succ (-1 : R) k]
        noncomm_ring
      rw [hterm]
      abel
  rw [hsplit r, hB, mul_zero, sub_zero]

private lemma matrix_smul_mul {S n : Type*} [CommRing S] [Fintype n] [DecidableEq n]
    (c : S) (A B : Matrix n n S) : (c • A) * B = c • (A * B) := by
  ext i j
  simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

private lemma matrix_mul_smul {S n : Type*} [CommRing S] [Fintype n] [DecidableEq n]
    (A : Matrix n n S) (c : S) (B : Matrix n n S) : A * (c • B) = c • (A * B) := by
  ext i j
  simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]

private lemma matrix_zero_smul {S n : Type*} [CommRing S] [Fintype n] [DecidableEq n]
    (A : Matrix n n S) : (0 : S) • A = 0 := by
  ext i j; simp

private lemma neg_one_pow_matrix {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] (j : ℕ) :
    (-1 : Matrix n n R) ^ j = ((-1 : R) ^ j) • (1 : Matrix n n R) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, pow_succ, matrix_smul_mul, mul_neg, mul_one, smul_neg, ← neg_smul]
    congr 1
    simp

private lemma jetDeform_sub_one_pow {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n 𝕜) (j : ℕ) :
    (jetEps 𝕜 r • jetLift r A) ^ j = (jetEps 𝕜 r ^ j) • (jetLift r A) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, matrix_smul_mul, matrix_mul_smul, smul_smul, ← pow_succ, ← pow_succ]

private lemma jetNeumannInv_eq_geom {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n 𝕜) :
    jetNeumannInv r A =
      ∑ j ∈ Finset.range r, (-1 : Matrix n n (JetRing 𝕜 r)) ^ j * (jetEps 𝕜 r • jetLift r A) ^ j := by
  unfold jetNeumannInv
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jetDeform_sub_one_pow, neg_one_pow_matrix j, matrix_smul_mul, one_mul, smul_smul]

/-- Exact right-inverse law `(I + ε A) * (∑_{j<r} (-1)^j ε^j A^j) = I` in `JetRing 𝕜 r`. -/
theorem jetDeform_mul_jetNeumannInv {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n 𝕜) :
    jetDeform r A * jetNeumannInv r A = 1 := by
  have hpow : (jetEps 𝕜 r • jetLift r A) ^ r = 0 := by
    rw [jetDeform_sub_one_pow, jetEps_pow_eq_zero, matrix_zero_smul]
  rw [jetNeumannInv_eq_geom]
  exact jet_geom_telescope (jetEps 𝕜 r • jetLift r A) r hpow

/-- Exact left-inverse law `(∑_{j<r} (-1)^j ε^j A^j) * (I + ε A) = I` in `JetRing 𝕜 r`. -/
theorem jetNeumannInv_mul_jetDeform {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n 𝕜) :
    jetNeumannInv r A * jetDeform r A = 1 := by
  have hpow : (jetEps 𝕜 r • jetLift r A) ^ r = 0 := by
    rw [jetDeform_sub_one_pow, jetEps_pow_eq_zero, matrix_zero_smul]
  rw [jetNeumannInv_eq_geom]
  exact jet_geom_telescope_left (jetEps 𝕜 r • jetLift r A) r hpow

private lemma jetLift_pow {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n 𝕜) (j : ℕ) :
    (jetLift r A) ^ j = jetLift r (A ^ j) := by
  let f : 𝕜 →+* JetRing 𝕜 r := (Ideal.Quotient.mk _).comp Polynomial.C
  change (A.map f) ^ j = (A ^ j).map f
  exact (RingHom.map_pow (f.mapMatrix : Matrix n n 𝕜 →+* Matrix n n (JetRing 𝕜 r)) A j).symm

/-- Exact Maurer–Cartan trace expansion in the infinitesimal jet ring `𝕜[X] ⧸ (X^r)`. -/
theorem jet_maurerCartan_trace_eq {𝕜 n : Type*} [CommRing 𝕜] [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n 𝕜) :
    (jetNeumannInv r A * jetLift r A).trace =
      ∑ j ∈ Finset.range r,
        Ideal.Quotient.mk _ (Polynomial.C ((-1 : 𝕜) ^ j * (A ^ (j + 1)).trace) * Polynomial.X ^ j) := by
  unfold jetNeumannInv
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matrix_smul_mul, ← pow_succ, jetLift_pow, Matrix.trace_smul, smul_eq_mul]
  have htr : (jetLift r (A ^ (j + 1))).trace =
      Ideal.Quotient.mk _ (Polynomial.C (A ^ (j + 1)).trace) := by
    simp [jetLift, Matrix.trace, Matrix.diag, map_sum]
  rw [htr]
  simp only [jetEps, map_mul, map_pow, map_neg, map_one]
  ring

/-- Formal log-determinant jet polynomial `∑_{j<r} ((-1)^j / (j+1)) Tr(A^{j+1}) X^{j+1}`. -/
def logDetJetPoly (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℕ) (A : Matrix n n 𝕜) : Polynomial 𝕜 :=
  ∑ j ∈ Finset.range r,
    Polynomial.C (((-1 : 𝕜) ^ j / ((j + 1 : ℕ) : 𝕜)) * (A ^ (j + 1)).trace) * Polynomial.X ^ (j + 1)

/-- The formal derivative of `logDetJetPoly 𝕜 r A` modulo `(X^r)` equals the exact
    Maurer–Cartan trace `Tr((I + ε A)⁻¹ A)` in `JetRing 𝕜 r`. -/
theorem derivative_logDetJetPoly_mk (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜]
    {n : Type*} [Fintype n] [DecidableEq n] (r : ℕ) (A : Matrix n n 𝕜) :
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial 𝕜) ^ r} : Set (Polynomial 𝕜)))
      (Polynomial.derivative (logDetJetPoly 𝕜 r A)) =
      (jetNeumannInv r A * jetLift r A).trace := by
  rw [jet_maurerCartan_trace_eq]
  unfold logDetJetPoly
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow]
  have hj_ne : ((j + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [← mul_assoc]
  congr 1
  have h1 : (((-1 : 𝕜) ^ j / ((j + 1 : ℕ) : 𝕜)) * (A ^ (j + 1)).trace) * ((j + 1 : ℕ) : 𝕜) =
      (-1 : 𝕜) ^ j * (A ^ (j + 1)).trace := by
    field_simp [hj_ne]
  have hc : Polynomial.C (((-1 : 𝕜) ^ j / ((j + 1 : ℕ) : 𝕜)) * (A ^ (j + 1)).trace) *
      Polynomial.C ((j + 1 : ℕ) : 𝕜) =
      Polynomial.C ((-1 : 𝕜) ^ j * (A ^ (j + 1)).trace) := by
    rw [← map_mul, h1]
  exact hc

/-! ## 3. Global Nilpotent Log-Determinant Formula & Chiral Even-Power Survival -/

/-- Exact inverse of `I + t N` for any complex nilpotent matrix `N^r = 0` and any `t : ℂ`. -/
theorem nilpotent_one_add_smul_inv {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℂ) (r : ℕ) (hN : N ^ r = 0) (t : ℂ) :
    (1 + t • N) * (∑ j ∈ Finset.range r, ((-t) ^ j) • N ^ j) = 1 := by
  have hpow : (t • N) ^ r = 0 := by rw [_root_.smul_pow, hN, smul_zero]
  have hsum : (∑ j ∈ Finset.range r, ((-t) ^ j) • N ^ j) =
      ∑ j ∈ Finset.range r, (-1 : Matrix n n ℂ) ^ j * (t • N) ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.smul_pow, neg_one_pow_matrix j, smul_mul_assoc, one_mul, smul_smul, ← mul_pow]
    simp
  rw [hsum]
  exact jet_geom_telescope (t • N) r hpow

/-- **Global Nilpotent Log-Determinant Expansion:** for any complex nilpotent matrix `N^r = 0`
    and any `t : ℝ`, `log ‖det(I + t N)‖ = ∑_{j<r} ((-1)^j / (j+1)) t^{j+1} Re Tr(N^{j+1})`. -/
theorem nilpotent_log_norm_det_eq_trace_sum {n : Type*} [Fintype n] [DecidableEq n]
    (N : Matrix n n ℂ) (r : ℕ) (hN : N ^ r = 0) (t : ℝ) :
    Real.log ‖(1 + (t : ℂ) • N).det‖ =
      ∑ j ∈ Finset.range r,
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * t ^ (j + 1) * (N ^ (j + 1)).trace.re := by
  let g : ℝ → ℝ := fun z =>
    Real.log ‖(1 + (z : ℂ) • N).det‖ -
      ∑ j ∈ Finset.range r,
        ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * z ^ (j + 1) * (N ^ (j + 1)).trace.re
  have hg_deriv : ∀ z : ℝ, HasDerivAt g 0 z := by
    intro z
    let R : Matrix n n ℂ := ∑ j ∈ Finset.range r, ((-(z : ℂ)) ^ j) • N ^ j
    have hmul : (1 + (z : ℂ) • N) * R = 1 := nilpotent_one_add_smul_inv N r hN (z : ℂ)
    have hunit : IsUnit (1 + (z : ℂ) • N) := by
      have hdet_u : IsUnit (1 + (z : ℂ) • N).det :=
        isUnit_iff_ne_zero.mpr fun h0 => by
          have := congrArg Matrix.det hmul
          rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
          exact zero_ne_one this
      exact (Matrix.isUnit_iff_isUnit_det _).mpr hdet_u
    have hinv : (1 + (z : ℂ) • N)⁻¹ = R := by
      have hdet_u : IsUnit (1 + (z : ℂ) • N).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
      calc (1 + (z : ℂ) • N)⁻¹
          = (1 + (z : ℂ) • N)⁻¹ * ((1 + (z : ℂ) • N) * R) := by rw [hmul, Matrix.mul_one]
        _ = ((1 + (z : ℂ) • N)⁻¹ * (1 + (z : ℂ) • N)) * R := by rw [Matrix.mul_assoc]
        _ = R := by rw [Matrix.nonsing_inv_mul _ hdet_u, Matrix.one_mul]
    have hE : ∀ i j : n, HasDerivAt (fun x : ℝ => (1 + (x : ℂ) • N) i j) (N i j) z := by
      intro i j
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * N i j) (1 * N i j) z :=
        (Complex.ofRealCLM.hasDerivAt.mul_const (N i j))
      simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
        h1.const_add ((1 : Matrix n n ℂ) i j)
    have hd1 : HasDerivAt (fun x : ℝ => Real.log ‖(1 + (x : ℂ) • N).det‖)
        ((R * N).trace.re) z :=
      (hasDerivAt_log_norm_det_eq_maurerCartan_trace hE hunit).congr_deriv
        (by rw [maurerCartanForm, hinv])
    have htr : (R * N).trace.re =
        ∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * z ^ j * (N ^ (j + 1)).trace.re := by
      dsimp only [R]
      rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, ← pow_succ, Matrix.trace_smul, smul_eq_mul]
      have hz_eq : (-(z : ℂ)) ^ j = (((-1 : ℝ) ^ j * z ^ j : ℝ) : ℂ) := by
        push_cast; rw [← mul_pow]; simp
      rw [hz_eq, Complex.re_ofReal_mul]
    rw [htr] at hd1
    have hd2 : HasDerivAt
        (fun x : ℝ => ∑ j ∈ Finset.range r,
          ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) * x ^ (j + 1) * (N ^ (j + 1)).trace.re)
        (∑ j ∈ Finset.range r, (-1 : ℝ) ^ j * z ^ j * (N ^ (j + 1)).trace.re) z := by
      apply HasDerivAt.fun_sum
      intro j _
      have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      have hp := ((hasDerivAt_pow (j + 1) z).const_mul ((-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ))).mul_const
        (N ^ (j + 1)).trace.re
      refine hp.congr_deriv ?_
      rw [Nat.add_sub_cancel]
      field_simp [hj_ne]
    have hsub := hd1.fun_sub hd2
    simpa [g] using hsub
  have hconst := is_const_of_deriv_eq_zero (fun z => (hg_deriv z).differentiableAt)
    (fun z => (hg_deriv z).deriv) t 0
  have hg0 : g 0 = 0 := by
    simp [g, Matrix.det_one]
  exact sub_eq_zero.mp (hconst.trans hg0)

/-- **Chiral Even-Power Survival:** for any chiral grading `Γ² = 1` anticommuting with `N`
    (`Γ N = -N Γ`) over a characteristic-zero field, every odd-power supertrace `Tr(Γ N^{2k+1})`
    vanishes identically. -/
theorem chiral_supertrace_odd_pow_eq_zero {𝕜 n : Type*} [Field 𝕜] [CharZero 𝕜]
    [Fintype n] [DecidableEq n]
    (Γ N : Matrix n n 𝕜) (hΓ : Γ * Γ = 1) (hanti : Γ * N = -(N * Γ)) (k : ℕ) :
    (Γ * N ^ (2 * k + 1)).trace = 0 := by
  have hodd : ∀ m : ℕ, Γ * N ^ (2 * m + 1) = -(N ^ (2 * m + 1) * Γ) := by
    intro m
    induction m with
    | zero => simpa using hanti
    | succ m ih =>
      have hsq : Γ * (N * N) = (N * N) * Γ := by
        calc Γ * (N * N)
            = (Γ * N) * N := by rw [Matrix.mul_assoc]
          _ = (-(N * Γ)) * N := by rw [hanti]
          _ = -(N * (Γ * N)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
          _ = -(N * (-(N * Γ))) := by rw [hanti]
          _ = (N * N) * Γ := by rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
      have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [hexp, pow_add, pow_two, ← Matrix.mul_assoc, ih, Matrix.neg_mul,
        Matrix.mul_assoc (N ^ (2 * m + 1)) Γ (N * N), hsq,
        ← Matrix.mul_assoc (N ^ (2 * m + 1)) (N * N) Γ]
  have htr : (Γ * N ^ (2 * k + 1)).trace = -(Γ * N ^ (2 * k + 1)).trace := by
    have hconj : Γ * (Γ * N ^ (2 * k + 1)) * Γ = -(Γ * N ^ (2 * k + 1)) := by
      rw [← Matrix.mul_assoc, hΓ, Matrix.one_mul, hodd k, neg_neg]
    have h1 := congrArg Matrix.trace hconj
    rw [Matrix.trace_neg, Matrix.trace_mul_comm (Γ * (Γ * N ^ (2 * k + 1))) Γ,
      ← Matrix.mul_assoc, hΓ, Matrix.one_mul] at h1
    exact h1
  have h2 : (2 : 𝕜) * (Γ * N ^ (2 * k + 1)).trace = 0 := by
    rw [two_mul]
    conv_lhs => arg 2; rw [htr]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end

end InfoGeometry.Canonical.RadonNikodymJetDeformationBridge
