/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
  InfoGeometry/PureMath/LangerSpectralStructure.lean

  Pure-mathematics formalization of the order-1 definitizable spectral
  structure theorem for self-adjoint operators with respect to a Hermitian
  non-degenerate sesquilinear form on a complex vector space, together with
  exact degree bounds for real definitizing polynomials carrying hyperbolic
  and loxodromic factors:

  1. Complex sesquilinear radical lemma: for a Hermitian positive-semidefinite
     form `Q`, `Re(Q x x) = 0 → ∀ y, Q x y = 0`.
  2. Order-1 definitizable spectral theorems (`∀ x, 0 ≤ Re(B (A x) x)` and
     `Im(B (A x) x) = 0`):
     - `langer_order_one_eigenvalue_real` : every eigenvalue is strictly real.
     - `langer_order_one_nonzero_semisimple` : every non-zero eigenvalue has
       trivial Jordan index (`(A - λ I)² w = 0 → (A - λ I) w = 0`).
     - `langer_order_one_eigenvector_pos` / `_neg` : eigenvector sign matches
       eigenvalue sign (`λ > 0 → Re(B v v) > 0`, `λ < 0 → Re(B v v) < 0`).
     - `langer_distinct_eigenvalues_orthogonal` : `λ ≠ μ* → B v w = 0`.
  3. Exact real polynomial factorizations and degree bounds:
     - `hyperbolicQuad γ = X² + γ²` (monic, degree 2, complex roots `±iγ`).
     - `loxodromicQuartic ω γ = X⁴ + 2(γ² - ω²)X² + (ω² + γ²)²` (monic, degree 4,
       complex roots `±ω ± iγ`).
     - `hyperbolic_loxodromic_degree_bound` : `2 * kH + 4 * kL ≤ p.natDegree`.

  Zero sorry, zero custom axioms.
-/

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace InfoGeometry.PureMath.LangerSpectralStructure

open scoped BigOperators Polynomial

-- ============================================================================
-- Section 1: Complex Sesquilinear Order-1 Definitizable Spectral Theorems
-- ============================================================================

section ComplexLangerSpectral

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Right-additivity derived from left-additivity and Hermitian symmetry. -/
private lemma sesq_add_right (B : V → V → ℂ)
    (h_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (h_herm : ∀ x y, B x y = star (B y x))
    (x y z : V) : B x (y + z) = B x y + B x z := by
  calc B x (y + z) = star (B (y + z) x) := h_herm x (y + z)
    _ = star (B y x + B z x) := by rw [h_add]
    _ = star (B y x) + star (B z x) := star_add _ _
    _ = B x y + B x z := by rw [← h_herm x y, ← h_herm x z]

/-- Conjugate-linearity in the second slot derived from left-linearity and Hermitian symmetry. -/
private lemma sesq_smul_right (B : V → V → ℂ)
    (h_smul : ∀ (c : ℂ) x y, B (c • x) y = c * B x y)
    (h_herm : ∀ x y, B x y = star (B y x))
    (c : ℂ) (x y : V) : B x (c • y) = star c * B x y := by
  calc B x (c • y) = star (B (c • y) x) := h_herm x (c • y)
    _ = star (c * B y x) := by rw [h_smul]
    _ = star (B y x) * star c := star_mul c (B y x)
    _ = star c * star (B y x) := mul_comm _ _
    _ = star c * B x y := by rw [← h_herm x y]

private lemma sesq_zero_left (B : V → V → ℂ)
    (h_smul : ∀ (c : ℂ) x y, B (c • x) y = c * B x y) (y : V) : B 0 y = 0 := by
  have := h_smul 0 0 y
  simpa using this

private lemma sesq_zero_right (B : V → V → ℂ)
    (h_smul : ∀ (c : ℂ) x y, B (c • x) y = c * B x y)
    (h_herm : ∀ x y, B x y = star (B y x)) (x : V) : B x 0 = 0 := by
  rw [h_herm, sesq_zero_left B h_smul x, star_zero]

private lemma sesq_self_im_zero (B : V → V → ℂ)
    (h_herm : ∀ x y, B x y = star (B y x)) (x : V) : (B x x).im = 0 := by
  have h := congrArg Complex.im (h_herm x x)
  simp only [Complex.star_def, Complex.conj_im] at h
  linarith

/-- Sesquilinear positive-semidefinite radical lemma:
    if `Q` is Hermitian and `Re(Q z z) ≥ 0` everywhere, then `Q x x = 0 → ∀ y, Q x y = 0`. -/
theorem sesq_psd_radical_of_zero (Q : V → V → ℂ)
    (h_add : ∀ x y z, Q (x + y) z = Q x z + Q y z)
    (h_smul : ∀ (c : ℂ) x y, Q (c • x) y = c * Q x y)
    (h_herm : ∀ x y, Q x y = star (Q y x))
    (h_psd : ∀ z, 0 ≤ (Q z z).re)
    {x : V} (hx : (Q x x).re = 0) (y : V) : Q x y = 0 := by
  have hx0 : Q x x = 0 := by
    apply Complex.ext
    · exact hx
    · exact sesq_self_im_zero Q h_herm x
  by_contra hne
  let r : ℝ := (Q y y).re + 1
  let t : ℂ := -(r : ℂ) / (2 * Q x y)
  have h2 : (2 : ℂ) * Q x y ≠ 0 := mul_ne_zero (by norm_num) hne
  have ht_mul : t * Q x y = -((r / 2 : ℝ) : ℂ) := by
    dsimp [t]
    field_simp [h2]
    push_cast
    ring
  have h_expand : Q (y + t • x) (y + t • x) = Q y y + t * Q x y + star (t * Q x y) := by
    rw [h_add, sesq_add_right Q h_add h_herm, sesq_add_right Q h_add h_herm,
        h_smul, sesq_smul_right Q h_smul h_herm, sesq_smul_right Q h_smul h_herm,
        h_smul, hx0, mul_zero, mul_zero, add_zero]
    rw [h_herm y x, star_mul]
    ring
  have h_re : (Q (y + t • x) (y + t • x)).re = -1 := by
    rw [h_expand, ht_mul]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re,
               Complex.neg_re, Complex.ofReal_re, r]
    ring
  have h_nonneg : 0 ≤ (Q (y + t • x) (y + t • x)).re := h_psd (y + t • x)
  linarith

/-- Helper: `Q(x, y) := B(A x, y)` is Hermitian when `A` is `B`-self-adjoint. -/
private lemma sa_form_herm (B : V → V → ℂ)
    (h_herm : ∀ x y, B x y = star (B y x))
    (A : V →ₗ[ℂ] V) (h_sa : ∀ x y, B (A x) y = B x (A y))
    (x y : V) : B (A x) y = star (B (A y) x) := by
  calc B (A x) y = B x (A y) := h_sa x y
    _ = star (B (A y) x) := h_herm x (A y)

/-- Order-1 definitizable reality theorem: every eigenvalue of `A` is strictly real. -/
theorem langer_order_one_eigenvalue_real (B : V → V → ℂ)
    (h_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (h_smul : ∀ (c : ℂ) x y, B (c • x) y = c * B x y)
    (h_herm : ∀ x y, B x y = star (B y x))
    (h_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (A : V →ₗ[ℂ] V) (h_sa : ∀ x y, B (A x) y = B x (A y))
    (h_psd : ∀ z, 0 ≤ (B (A z) z).re)
    {lam : ℂ} {v : V} (hv_ne : v ≠ 0) (hv : A v = lam • v) : lam.im = 0 := by
  by_cases hvv : B v v = 0
  · have h_zero_re : (B (A v) v).re = 0 := by
      rw [hv, h_smul, hvv, mul_zero, Complex.zero_re]
    have h_rad := sesq_psd_radical_of_zero (fun x y => B (A x) y)
      (fun x y z => by rw [map_add, h_add])
      (fun c x y => by rw [map_smul, h_smul])
      (sa_form_herm B h_herm A h_sa) h_psd h_zero_re
    have hAv : A v = 0 := h_nondeg (A v) h_rad
    rw [hv] at hAv
    have hlam0 : lam = 0 := (smul_eq_zero.mp hAv).resolve_right hv_ne
    simp [hlam0]
  · have h_eq : lam * B v v = star lam * B v v := by
      calc lam * B v v = B (lam • v) v := (h_smul lam v v).symm
        _ = B (A v) v := by rw [hv]
        _ = B v (A v) := h_sa v v
        _ = B v (lam • v) := by rw [hv]
        _ = star lam * B v v := sesq_smul_right B h_smul h_herm lam v v
    have h_lam : lam = star lam := mul_right_cancel₀ hvv h_eq
    have him := congrArg Complex.im h_lam
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith

/-- Order-1 definitizable non-zero semisimplicity theorem:
    every non-zero real eigenvalue has no length-2 Jordan chain. -/
theorem langer_order_one_nonzero_semisimple (B : V → V → ℂ)
    (h_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (h_smul : ∀ (c : ℂ) x y, B (c • x) y = c * B x y)
    (h_herm : ∀ x y, B x y = star (B y x))
    (h_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (A : V →ₗ[ℂ] V) (h_sa : ∀ x y, B (A x) y = B x (A y))
    (h_psd : ∀ z, 0 ≤ (B (A z) z).re)
    {lam : ℂ} (hlam_ne : lam ≠ 0) (hlam_im : lam.im = 0)
    {w : V} (hw : ((A - lam • (1 : V →ₗ[ℂ] V)) ^ 2) w = 0) :
    (A - lam • (1 : V →ₗ[ℂ] V)) w = 0 := by
  let S : V →ₗ[ℂ] V := A - lam • (1 : V →ₗ[ℂ] V)
  let v : V := S w
  have hlam_real : star lam = lam := by
    apply Complex.ext
    · simp [Complex.star_def]
    · simp [Complex.star_def, hlam_im]
  have hS_sa : ∀ x y, B (S x) y = B x (S y) := by
    intro x y
    have hsub_l : ∀ p q r, B (p - q) r = B p r - B q r := by
      intro p q r
      rw [sub_eq_add_neg, h_add, ← neg_one_smul ℂ q, h_smul]
      ring
    have hsub_r : ∀ p q r, B p (q - r) = B p q - B p r := by
      intro p q r
      rw [sub_eq_add_neg, sesq_add_right B h_add h_herm, ← neg_one_smul ℂ r,
          sesq_smul_right B h_smul h_herm]
      simp [sub_eq_add_neg]
    dsimp [S]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [hsub_l, hsub_r, h_sa, h_smul, sesq_smul_right B h_smul h_herm, hlam_real]
  have hSv : S v = 0 := by
    have : (S ^ 2) w = S (S w) := by rw [pow_two]; rfl
    simpa [this, S, v] using hw
  have hBvv : B v v = 0 := by
    calc B v v = B (S w) v := rfl
      _ = B w (S v) := hS_sa w v
      _ = B w 0 := by rw [hSv]
      _ = 0 := sesq_zero_right B h_smul h_herm w
  have hAv : A v = lam • v := by
    have : A v - lam • v = 0 := by simpa [S] using hSv
    exact sub_eq_zero.mp this
  have h_zero_re : (B (A v) v).re = 0 := by
    rw [hAv, h_smul, hBvv, mul_zero, Complex.zero_re]
  have h_rad := sesq_psd_radical_of_zero (fun x y => B (A x) y)
    (fun x y z => by rw [map_add, h_add])
    (fun c x y => by rw [map_smul, h_smul])
    (sa_form_herm B h_herm A h_sa) h_psd h_zero_re
  have hAv0 : A v = 0 := h_nondeg (A v) h_rad
  rw [hAv] at hAv0
  exact (smul_eq_zero.mp hAv0).resolve_left hlam_ne

/-- Positive-eigenvalue sign law: `λ > 0` implies `Re(B v v) > 0`. -/
theorem langer_order_one_eigenvector_pos (B : V → V → ℂ)
    (h_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (h_smul : ∀ (c : ℂ) x y, B (c • x) y = c * B x y)
    (h_herm : ∀ x y, B x y = star (B y x))
    (h_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (A : V →ₗ[ℂ] V) (h_sa : ∀ x y, B (A x) y = B x (A y))
    (h_psd : ∀ z, 0 ≤ (B (A z) z).re)
    {lam : ℝ} (hlam : 0 < lam) {v : V} (hv_ne : v ≠ 0) (hv : A v = (lam : ℂ) • v) :
    0 < (B v v).re := by
  have hre : 0 ≤ lam * (B v v).re := by
    have := h_psd v
    rw [hv, h_smul] at this
    simpa [Complex.mul_re] using this
  have hnn : 0 ≤ (B v v).re := nonneg_of_mul_nonneg_right hre hlam
  have hne : (B v v).re ≠ 0 := by
    intro h0
    have hvv : B v v = 0 := Complex.ext h0 (sesq_self_im_zero B h_herm v)
    have h_zero_re : (B (A v) v).re = 0 := by
      rw [hv, h_smul, hvv, mul_zero, Complex.zero_re]
    have h_rad := sesq_psd_radical_of_zero (fun x y => B (A x) y)
      (fun x y z => by rw [map_add, h_add])
      (fun c x y => by rw [map_smul, h_smul])
      (sa_form_herm B h_herm A h_sa) h_psd h_zero_re
    have hAv0 : A v = 0 := h_nondeg (A v) h_rad
    rw [hv] at hAv0
    have hlam0 : (lam : ℂ) = 0 := (smul_eq_zero.mp hAv0).resolve_right hv_ne
    have : lam = 0 := Complex.ofReal_eq_zero.mp hlam0
    linarith
  exact lt_of_le_of_ne hnn hne.symm

/-- Negative-eigenvalue sign law: `λ < 0` implies `Re(B v v) < 0`. -/
theorem langer_order_one_eigenvector_neg (B : V → V → ℂ)
    (h_add : ∀ x y z, B (x + y) z = B x z + B y z)
    (h_smul : ∀ (c : ℂ) x y, B (c • x) y = c * B x y)
    (h_herm : ∀ x y, B x y = star (B y x))
    (h_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (A : V →ₗ[ℂ] V) (h_sa : ∀ x y, B (A x) y = B x (A y))
    (h_psd : ∀ z, 0 ≤ (B (A z) z).re)
    {lam : ℝ} (hlam : lam < 0) {v : V} (hv_ne : v ≠ 0) (hv : A v = (lam : ℂ) • v) :
    (B v v).re < 0 := by
  have hre : 0 ≤ lam * (B v v).re := by
    have := h_psd v
    rw [hv, h_smul] at this
    simpa [Complex.mul_re] using this
  have hnp : (B v v).re ≤ 0 := by nlinarith [hlam, hre]
  have hne : (B v v).re ≠ 0 := by
    intro h0
    have hvv : B v v = 0 := Complex.ext h0 (sesq_self_im_zero B h_herm v)
    have h_zero_re : (B (A v) v).re = 0 := by
      rw [hv, h_smul, hvv, mul_zero, Complex.zero_re]
    have h_rad := sesq_psd_radical_of_zero (fun x y => B (A x) y)
      (fun x y z => by rw [map_add, h_add])
      (fun c x y => by rw [map_smul, h_smul])
      (sa_form_herm B h_herm A h_sa) h_psd h_zero_re
    have hAv0 : A v = 0 := h_nondeg (A v) h_rad
    rw [hv] at hAv0
    have hlam0 : (lam : ℂ) = 0 := (smul_eq_zero.mp hAv0).resolve_right hv_ne
    have : lam = 0 := Complex.ofReal_eq_zero.mp hlam0
    linarith [hlam]
  exact lt_of_le_of_ne hnp hne

/-- Orthogonality of eigenvectors with `λ ≠ μ*`. -/
theorem langer_distinct_eigenvalues_orthogonal (B : V → V → ℂ)
    (h_smul : ∀ (c : ℂ) x y, B (c • x) y = c * B x y)
    (h_herm : ∀ x y, B x y = star (B y x))
    (A : V →ₗ[ℂ] V) (h_sa : ∀ x y, B (A x) y = B x (A y))
    {lam mu : ℂ} {v w : V} (hv : A v = lam • v) (hw : A w = mu • w)
    (hne : lam ≠ star mu) : B v w = 0 := by
  have heq : lam * B v w = star mu * B v w := by
    calc lam * B v w = B (lam • v) w := (h_smul lam v w).symm
      _ = B (A v) w := by rw [hv]
      _ = B v (A w) := h_sa v w
      _ = B v (mu • w) := by rw [hw]
      _ = star mu * B v w := sesq_smul_right B h_smul h_herm mu v w
  have hzero : (lam - star mu) * B v w = 0 := by
    rw [sub_mul, heq, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

end ComplexLangerSpectral

-- ============================================================================
-- Section 2: Hyperbolic & Loxodromic Definitizing-Polynomial Degree Bounds
-- ============================================================================

section DefinitizingDegreeBounds

/-- Quadratic real factor `X² + γ²` for an imaginary-conjugate pair `±iγ`. -/
noncomputable def hyperbolicQuad (γ : ℝ) : ℝ[X] :=
  Polynomial.X ^ 2 + Polynomial.C (γ ^ 2)

/-- Quartic real factor `X⁴ + 2(γ² - ω²)X² + (ω² + γ²)²` for a quartet `±ω ± iγ`. -/
noncomputable def loxodromicQuartic (ω γ : ℝ) : ℝ[X] :=
  Polynomial.X ^ 4 +
    Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 +
    Polynomial.C ((ω ^ 2 + γ ^ 2) ^ 2)

theorem hyperbolic_quad_nat_degree (γ : ℝ) :
    (hyperbolicQuad γ).natDegree = 2 := by
  unfold hyperbolicQuad
  have hlt : (Polynomial.C (γ ^ 2) : ℝ[X]).natDegree < (Polynomial.X ^ 2 : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    norm_num
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

theorem hyperbolic_quad_monic (γ : ℝ) :
    (hyperbolicQuad γ).Monic := by
  unfold hyperbolicQuad
  have hlt : (Polynomial.C (γ ^ 2) : ℝ[X]).natDegree < (Polynomial.X ^ 2 : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    norm_num
  exact (Polynomial.monic_X_pow 2).add_of_left (by
    exact_mod_cast (Polynomial.degree_lt_degree hlt))

theorem loxodromic_quartic_nat_degree (ω γ : ℝ) :
    (loxodromicQuartic ω γ).natDegree = 4 := by
  unfold loxodromicQuartic
  have h1 : (Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree <
      (Polynomial.X ^ 4 : ℝ[X]).natDegree := by
    have hle : (Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
      calc (Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree
          ≤ (Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) : ℝ[X]).natDegree +
            (Polynomial.X ^ 2 : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
        _ = 0 + 2 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ = 2 := by norm_num
    rw [Polynomial.natDegree_X_pow]
    omega
  have h12 : (Polynomial.X ^ 4 + Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree = 4 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have h2 : (Polynomial.C ((ω ^ 2 + γ ^ 2) ^ 2) : ℝ[X]).natDegree <
      (Polynomial.X ^ 4 + Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_C, h12]
    norm_num
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h12]

theorem loxodromic_quartic_monic (ω γ : ℝ) :
    (loxodromicQuartic ω γ).Monic := by
  unfold loxodromicQuartic
  have h1 : (Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree <
      (Polynomial.X ^ 4 : ℝ[X]).natDegree := by
    have hle : (Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
      calc (Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree
          ≤ (Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) : ℝ[X]).natDegree +
            (Polynomial.X ^ 2 : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
        _ = 0 + 2 := by rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        _ = 2 := by norm_num
    rw [Polynomial.natDegree_X_pow]
    omega
  have h1m : (Polynomial.X ^ 4 + Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).Monic :=
    (Polynomial.monic_X_pow 4).add_of_left (by exact_mod_cast (Polynomial.degree_lt_degree h1))
  have h12 : (Polynomial.X ^ 4 + Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree = 4 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
  have h2 : (Polynomial.C ((ω ^ 2 + γ ^ 2) ^ 2) : ℝ[X]).natDegree <
      (Polynomial.X ^ 4 + Polynomial.C (2 * (γ ^ 2 - ω ^ 2)) * Polynomial.X ^ 2 : ℝ[X]).natDegree := by
    rw [Polynomial.natDegree_C, h12]
    norm_num
  exact h1m.add_of_left (by exact_mod_cast (Polynomial.degree_lt_degree h2))

/-- Complex factorization of `hyperbolicQuad γ` into `(X - iγ)(X + iγ)`. -/
theorem hyperbolic_quad_complex_factor (γ : ℝ) :
    (hyperbolicQuad γ).map Complex.ofRealHom =
      (Polynomial.X - Polynomial.C ((γ : ℂ) * Complex.I)) *
      (Polynomial.X + Polynomial.C ((γ : ℂ) * Complex.I)) := by
  unfold hyperbolicQuad
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hc : Polynomial.C ((γ : ℂ) * Complex.I) ^ 2 = -Polynomial.C ((γ : ℂ) ^ 2) := by
    rw [← map_pow, ← map_neg]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  calc Polynomial.X ^ 2 + Polynomial.C (Complex.ofRealHom (γ ^ 2))
      = Polynomial.X ^ 2 + Polynomial.C ((γ : ℂ) ^ 2) := by simp [Complex.ofRealHom_eq_coe]
    _ = Polynomial.X ^ 2 - (-Polynomial.C ((γ : ℂ) ^ 2)) := by ring
    _ = Polynomial.X ^ 2 - Polynomial.C ((γ : ℂ) * Complex.I) ^ 2 := by rw [← hc]
    _ = (Polynomial.X - Polynomial.C ((γ : ℂ) * Complex.I)) *
        (Polynomial.X + Polynomial.C ((γ : ℂ) * Complex.I)) := by ring

/-- Complex factorization of `loxodromicQuartic ω γ` into all 4 roots `±ω ± iγ`. -/
theorem loxodromic_quartic_complex_factor (ω γ : ℝ) :
    (loxodromicQuartic ω γ).map Complex.ofRealHom =
      (Polynomial.X - Polynomial.C ((ω : ℂ) + (γ : ℂ) * Complex.I)) *
      (Polynomial.X - Polynomial.C ((ω : ℂ) - (γ : ℂ) * Complex.I)) *
      (Polynomial.X + Polynomial.C ((ω : ℂ) + (γ : ℂ) * Complex.I)) *
      (Polynomial.X + Polynomial.C ((ω : ℂ) - (γ : ℂ) * Complex.I)) := by
  unfold loxodromicQuartic
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
             Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
  have h1 : (Polynomial.C ((ω : ℂ) + (γ : ℂ) * Complex.I)) ^ 2 +
            (Polynomial.C ((ω : ℂ) - (γ : ℂ) * Complex.I)) ^ 2 =
            -Polynomial.C (2 * ((γ : ℂ) ^ 2 - (ω : ℂ) ^ 2)) := by
    simp only [← map_pow, ← map_add, ← map_neg]
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have h2 : (Polynomial.C ((ω : ℂ) + (γ : ℂ) * Complex.I)) ^ 2 *
            (Polynomial.C ((ω : ℂ) - (γ : ℂ) * Complex.I)) ^ 2 =
            Polynomial.C (((ω : ℂ) ^ 2 + (γ : ℂ) ^ 2) ^ 2) := by
    simp only [← map_pow, ← map_mul]
    congr 1
    ring_nf
    rw [Complex.I_sq, hI4]
    ring
  have hrhs :
      (Polynomial.X - Polynomial.C ((ω : ℂ) + (γ : ℂ) * Complex.I)) *
      (Polynomial.X - Polynomial.C ((ω : ℂ) - (γ : ℂ) * Complex.I)) *
      (Polynomial.X + Polynomial.C ((ω : ℂ) + (γ : ℂ) * Complex.I)) *
      (Polynomial.X + Polynomial.C ((ω : ℂ) - (γ : ℂ) * Complex.I)) =
      Polynomial.X ^ 4 -
        ((Polynomial.C ((ω : ℂ) + (γ : ℂ) * Complex.I)) ^ 2 +
         (Polynomial.C ((ω : ℂ) - (γ : ℂ) * Complex.I)) ^ 2) * Polynomial.X ^ 2 +
        (Polynomial.C ((ω : ℂ) + (γ : ℂ) * Complex.I)) ^ 2 *
        (Polynomial.C ((ω : ℂ) - (γ : ℂ) * Complex.I)) ^ 2 := by ring
  rw [hrhs, h1, h2]
  push_cast
  ring

/-- Exact degree bound: if a nonzero real polynomial `p` is divisible by
    `kH` hyperbolic quadratic factors and `kL` loxodromic quartic factors,
    then `2 * kH + 4 * kL ≤ p.natDegree`. -/
theorem hyperbolic_loxodromic_degree_bound
    {kH kL : ℕ} (hs : Fin kH → ℝ) (ls : Fin kL → ℝ × ℝ)
    {p : ℝ[X]} (hp : p ≠ 0)
    (hdvd : ((∏ i : Fin kH, hyperbolicQuad (hs i)) *
             (∏ j : Fin kL, loxodromicQuartic (ls j).1 (ls j).2)) ∣ p) :
    2 * kH + 4 * kL ≤ p.natDegree := by
  have hmH : (∏ i : Fin kH, hyperbolicQuad (hs i)).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => hyperbolic_quad_monic (hs i))
  have hmL : (∏ j : Fin kL, loxodromicQuartic (ls j).1 (ls j).2).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => loxodromic_quartic_monic (ls j).1 (ls j).2)
  have hdegH : (∏ i : Fin kH, hyperbolicQuad (hs i)).natDegree = 2 * kH := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => hyperbolic_quad_monic (hs i))]
    simp [hyperbolic_quad_nat_degree, mul_comm]
  have hdegL : (∏ j : Fin kL, loxodromicQuartic (ls j).1 (ls j).2).natDegree = 4 * kL := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => loxodromic_quartic_monic (ls j).1 (ls j).2)]
    simp [loxodromic_quartic_nat_degree, mul_comm]
  have hdeg_prod :
      ((∏ i : Fin kH, hyperbolicQuad (hs i)) *
       (∏ j : Fin kL, loxodromicQuartic (ls j).1 (ls j).2)).natDegree = 2 * kH + 4 * kL := by
    rw [Polynomial.natDegree_mul hmH.ne_zero hmL.ne_zero, hdegH, hdegL]
  rw [← hdeg_prod]
  exact Polynomial.natDegree_le_of_dvd hdvd hp

end DefinitizingDegreeBounds

#print axioms sesq_psd_radical_of_zero
#print axioms langer_order_one_eigenvalue_real
#print axioms langer_order_one_nonzero_semisimple
#print axioms langer_order_one_eigenvector_pos
#print axioms langer_order_one_eigenvector_neg
#print axioms langer_distinct_eigenvalues_orthogonal
#print axioms hyperbolic_quad_nat_degree
#print axioms hyperbolic_quad_monic
#print axioms loxodromic_quartic_nat_degree
#print axioms loxodromic_quartic_monic
#print axioms hyperbolic_quad_complex_factor
#print axioms loxodromic_quartic_complex_factor
#print axioms hyperbolic_loxodromic_degree_bound

end InfoGeometry.PureMath.LangerSpectralStructure
