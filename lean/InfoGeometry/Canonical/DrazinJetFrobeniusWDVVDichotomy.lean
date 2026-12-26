/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.RadonNikodymJetDeformationBridge
import InfoGeometry.Canonical.CartanFrameCurvatureDeRhamBKMUnification
import InfoGeometry.Canonical.ArtinSatakeWeilWeightAdelicDrazinBridge
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Drazin–Frobenius Algebra, WDVV Prepotential, Dubrovin Flatness, & Positive-Metric Obstruction

This module establishes the fundamental metric dichotomy of Erlangen 2.0:

1. **Abstract Frobenius invariance, coordinate-free WDVV, & positive-metric nilpotency obstruction:**
   - `FrobeniusInvariant g`: `∀ a b c, g (a * b) c = g a (b * c)` on an arbitrary commutative
     `ℝ`-algebra `A`.
   - `frobenius_wdvv`: `g (a * b) (c * d) = g (a * c) (b * d)`.
   - `frobeniusPrepotential τ x = (1 / 6) * τ (x ^ 3)` and its exact trilinear polarization
     recovering `τ (a * b * c)`.
   - `positive_frobenius_square_zero` & `positive_frobenius_no_nilpotents`: any positive-definite
     Frobenius-invariant bilinear form excludes all nonzero nilpotent elements.
2. **Truncated jet Frobenius algebra `JetRing ℝ r = ℝ[X] ⧸ (X^r)` (`r ≥ 1`):**
   - `jetTrace r hr` extracting the coefficient of `X^(r-1)`.
   - `jetFrobeniusForm r hr`: symmetric, Frobenius-invariant, antidiagonal on the monomial basis,
     and strictly nondegenerate.
   - `no_positive_frobenius_on_jetRing`: for `r ≥ 2`, `JetRing ℝ r` admits NO positive-definite
     Frobenius-invariant form (separating Frobenius–Krein duality from positive BKM metrics).
   - `jetPrepotential_three`: explicit length-3 cubic prepotential `(1/2) x₀² x₂ + (1/2) x₀ x₁²`.
3. **Flat Dubrovin connection vs. projected Peirce curvature & Weil semisimplicity:**
   - `dubrovin_connection_flat`: exact vanishing of `[z L_a, z L_b]` for every `z : ℝ`.
   - `weilPurity_vs_frobenius_dual_dichotomy`: packages Weil-pure radical vanishing alongside the
     nondegenerate-yet-never-positive Frobenius structure on `JetRing ℝ r` (`r ≥ 2`) and projected
     Cartan–Peirce curvature.
-/

namespace InfoGeometry.Canonical.DrazinJetFrobeniusWDVVDichotomy

noncomputable section

open InfoGeometry.Canonical.RadonNikodymJetDeformationBridge
open InfoGeometry.Canonical.CartanFrameCurvatureDeRhamBKMUnification
open InfoGeometry.Canonical.ArtinSatakeWeilWeightAdelicDrazinBridge
open InfoGeometry.Canonical.GLnArtinSatakeWeilPurity
open InfoGeometry.Canonical.PeirceQuantumGeometricTensor
open Polynomial
open scoped BigOperators

/-! ## 1. Abstract Frobenius Invariance, Coordinate-Free WDVV, & Nilpotency Obstruction -/

/-- Frobenius invariance of a bilinear form `g` on a commutative `ℝ`-algebra `A`. -/
def FrobeniusInvariant {A : Type*} [CommRing A] [Algebra ℝ A]
    (g : LinearMap.BilinForm ℝ A) : Prop :=
  ∀ a b c : A, g (a * b) c = g a (b * c)

/-- Coordinate-free algebraic WDVV identity from commutativity, associativity, and invariance. -/
theorem frobenius_wdvv {A : Type*} [CommRing A] [Algebra ℝ A]
    (g : LinearMap.BilinForm ℝ A) (hg : FrobeniusInvariant g) (a b c d : A) :
    g (a * b) (c * d) = g (a * c) (b * d) := by
  calc g (a * b) (c * d)
      = g a (b * (c * d)) := hg a b (c * d)
    _ = g a (c * (b * d)) := by
      congr 1
      calc
        b * (c * d) = (b * c) * d := (mul_assoc _ _ _).symm
        _ = (c * b) * d := by rw [mul_comm b c]
        _ = c * (b * d) := mul_assoc _ _ _
    _ = g (a * c) (b * d) := (hg a c (b * d)).symm

/-- Cubic Frobenius–WDVV prepotential `F(x) = (1 / 6) * τ(x³)`. -/
def frobeniusPrepotential {A : Type*} [CommRing A] [Algebra ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (x : A) : ℝ :=
  (1 / 6 : ℝ) * τ (x ^ 3)

/-- Exact third-order polarization recovers the cubic structure constants `τ(a b c)`. -/
theorem frobeniusPrepotential_trilinear_polarization {A : Type*} [CommRing A] [Algebra ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (a b c : A) :
    frobeniusPrepotential τ (a + b + c) -
      frobeniusPrepotential τ (a + b) -
      frobeniusPrepotential τ (a + c) -
      frobeniusPrepotential τ (b + c) +
      frobeniusPrepotential τ a +
      frobeniusPrepotential τ b +
      frobeniusPrepotential τ c = τ (a * b * c) := by
  have halg :
      (a + b + c) ^ 3 - (a + b) ^ 3 - (a + c) ^ 3 - (b + c) ^ 3 +
        a ^ 3 + b ^ 3 + c ^ 3 = (6 : ℝ) • (a * b * c) := by
    rw [Algebra.smul_def]
    simp only [map_ofNat]
    ring
  unfold frobeniusPrepotential
  have hlhs :
      (1 / 6 : ℝ) * τ ((a + b + c) ^ 3) - (1 / 6 : ℝ) * τ ((a + b) ^ 3) -
        (1 / 6 : ℝ) * τ ((a + c) ^ 3) - (1 / 6 : ℝ) * τ ((b + c) ^ 3) +
        (1 / 6 : ℝ) * τ (a ^ 3) + (1 / 6 : ℝ) * τ (b ^ 3) + (1 / 6 : ℝ) * τ (c ^ 3) =
      (1 / 6 : ℝ) * τ ((a + b + c) ^ 3 - (a + b) ^ 3 - (a + c) ^ 3 - (b + c) ^ 3 +
        a ^ 3 + b ^ 3 + c ^ 3) := by
    simp only [map_add, map_sub]
    ring
  rw [hlhs, halg, map_smul, smul_eq_mul]
  ring

/-- A positive-definite Frobenius-invariant form excludes nonzero square-zero elements. -/
theorem positive_frobenius_square_zero {A : Type*} [CommRing A] [Algebra ℝ A]
    (g : LinearMap.BilinForm ℝ A) (hg : FrobeniusInvariant g)
    (hpos : ∀ x : A, x ≠ 0 → 0 < g x x) (x : A) (hx : x * x = 0) :
    x = 0 := by
  by_contra hn
  have he := hg x x 1
  rw [hx, mul_one] at he
  have hz : g x x = 0 := by simpa using he.symm
  exact (hpos x hn).ne' hz

/-- A positive-definite Frobenius-invariant form excludes all nonzero nilpotent elements. -/
theorem positive_frobenius_no_nilpotents {A : Type*} [CommRing A] [Algebra ℝ A]
    (g : LinearMap.BilinForm ℝ A) (hg : FrobeniusInvariant g)
    (hpos : ∀ x : A, x ≠ 0 → 0 < g x x) :
    ∀ (k : ℕ) (x : A), x ^ k = 0 → x = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hx
    cases k with
    | zero =>
      simp at hx
      rw [← mul_one x, hx, mul_zero]
    | succ k =>
      cases k with
      | zero => simpa using hx
      | succ m =>
        let j : ℕ := (m + 2 + 1) / 2
        have hj_lt : j < m + 2 := by omega
        have hsq : x ^ j * x ^ j = 0 := by
          rw [← pow_add]
          have hle : m + 2 ≤ j + j := by omega
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
          rw [hd, pow_add, hx, zero_mul]
        have hj0 : x ^ j = 0 := positive_frobenius_square_zero g hg hpos (x ^ j) hsq
        exact ih j hj_lt x hj0

/-! ## 2. Truncated Jet Frobenius Algebra `JetRing ℝ r = ℝ[X] ⧸ (X^r)` -/

private lemma coeff_eq_zero_of_mem_span_X_pow {r : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ Ideal.span ({(Polynomial.X : Polynomial ℝ) ^ r} : Set (Polynomial ℝ)))
    {k : ℕ} (hk : k < r) :
    p.coeff k = 0 := by
  rw [Ideal.mem_span_singleton] at hp
  obtain ⟨q, rfl⟩ := hp
  rw [Polynomial.coeff_X_pow_mul']
  simp [not_le.mpr hk]

/-- The Frobenius linear trace `τ_r : ℝ[X] ⧸ (X^r) → ℝ` extracting the coefficient of `X^(r-1)`. -/
def jetTrace (r : ℕ) (hr : 1 ≤ r) : JetRing ℝ r →ₗ[ℝ] ℝ where
  toFun := Quotient.lift (fun p : Polynomial ℝ => p.coeff (r - 1)) (by
    intro p q hpq
    have hmem : p - q ∈ Ideal.span ({(Polynomial.X : Polynomial ℝ) ^ r} : Set (Polynomial ℝ)) :=
      (Submodule.quotientRel_def _).mp hpq
    have h0 := coeff_eq_zero_of_mem_span_X_pow hmem (by omega : r - 1 < r)
    rw [Polynomial.coeff_sub] at h0
    exact sub_eq_zero.mp h0)
  map_add' x y := by
    refine Quotient.inductionOn₂ x y fun p q => ?_
    change (p + q).coeff (r - 1) = p.coeff (r - 1) + q.coeff (r - 1)
    exact Polynomial.coeff_add p q (r - 1)
  map_smul' c x := by
    refine Quotient.inductionOn x fun p => ?_
    change (c • p).coeff (r - 1) = c * p.coeff (r - 1)
    exact AddMonoidAlgebra.coeff_smul_apply c p (r - 1)

theorem jetTrace_mk (r : ℕ) (hr : 1 ≤ r) (p : Polynomial ℝ) :
    jetTrace r hr (Ideal.Quotient.mk _ p) = p.coeff (r - 1) := rfl

/-- The invariant Frobenius bilinear form `η_r(a, b) = τ_r(a * b)` on `JetRing ℝ r`. -/
def jetFrobeniusForm (r : ℕ) (hr : 1 ≤ r) : LinearMap.BilinForm ℝ (JetRing ℝ r) :=
  LinearMap.mk₂ ℝ (fun a b => jetTrace r hr (a * b))
    (fun a b c => by rw [add_mul, map_add])
    (fun c a b => by rw [smul_mul_assoc, map_smul, smul_eq_mul])
    (fun a b c => by rw [mul_add, map_add])
    (fun c a b => by rw [mul_smul_comm, map_smul, smul_eq_mul])

theorem jetFrobeniusForm_symm (r : ℕ) (hr : 1 ≤ r) (a b : JetRing ℝ r) :
    jetFrobeniusForm r hr a b = jetFrobeniusForm r hr b a := by
  change jetTrace r hr (a * b) = jetTrace r hr (b * a)
  rw [mul_comm]

theorem jetFrobeniusForm_invariant (r : ℕ) (hr : 1 ≤ r) :
    FrobeniusInvariant (jetFrobeniusForm r hr) := by
  intro a b c
  change jetTrace r hr ((a * b) * c) = jetTrace r hr (a * (b * c))
  rw [mul_assoc]

/-- On the monomial basis `{1, ε, …, ε^(r-1)}`, `η_r` is the exact antidiagonal pairing
    `δ_{i+j, r-1}`. -/
theorem jetFrobeniusForm_basis_antidiagonal (r : ℕ) (hr : 1 ≤ r) (i j : ℕ) :
    jetFrobeniusForm r hr (jetEps ℝ r ^ i) (jetEps ℝ r ^ j) =
      if i + j = r - 1 then 1 else 0 := by
  change jetTrace r hr (jetEps ℝ r ^ i * jetEps ℝ r ^ j) = _
  rw [← pow_add]
  unfold jetEps
  rw [← map_pow, jetTrace_mk, Polynomial.coeff_X_pow]
  by_cases h : i + j = r - 1
  · simp [h]
  · have h' : r - 1 ≠ i + j := Ne.symm h
    simp [h, h']

/-- Strict nondegeneracy of the antidiagonal Frobenius form `η_r` on `JetRing ℝ r` (`r ≥ 1`). -/
theorem jetFrobeniusForm_nondegenerate (r : ℕ) (hr : 1 ≤ r)
    (a : JetRing ℝ r) (ha : ∀ b : JetRing ℝ r, jetFrobeniusForm r hr a b = 0) :
    a = 0 := by
  refine Quotient.inductionOn a (fun p => ?_) ha
  intro hp
  let q : Polynomial ℝ := p %ₘ ((Polynomial.X : Polynomial ℝ) ^ r)
  have hmon : ((Polynomial.X : Polynomial ℝ) ^ r).Monic := Polynomial.monic_X_pow r
  have hclass : Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial ℝ) ^ r} : Set (Polynomial ℝ))) p =
      Ideal.Quotient.mk _ q := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨p /ₘ ((Polynomial.X : Polynomial ℝ) ^ r), ?_⟩
    have hdiv := Polynomial.modByMonic_add_div p ((Polynomial.X : Polynomial ℝ) ^ r)
    dsimp [q]
    calc p - p %ₘ X ^ r
        = (p %ₘ X ^ r + X ^ r * (p /ₘ X ^ r)) - p %ₘ X ^ r := by rw [hdiv]
      _ = X ^ r * (p /ₘ X ^ r) := by ring
  have hq_zero : q = 0 := by
    by_contra hq_ne
    have hdeg : q.degree < ((Polynomial.X : Polynomial ℝ) ^ r).degree :=
      Polynomial.degree_modByMonic_lt p hmon
    rw [Polynomial.degree_X_pow] at hdeg
    have hnat : q.natDegree < r := by
      rw [Polynomial.degree_eq_natDegree hq_ne] at hdeg
      exact_mod_cast hdeg
    let k : ℕ := q.natDegree
    have hcoeff_ne : q.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have heval := hp (jetEps ℝ r ^ (r - 1 - k))
    change jetTrace r hr (Ideal.Quotient.mk _ p * jetEps ℝ r ^ (r - 1 - k)) = 0 at heval
    have hmk : Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial ℝ) ^ r} : Set (Polynomial ℝ))) p =
        Ideal.Quotient.mk _ q := hclass
    rw [hmk] at heval
    unfold jetEps at heval
    rw [← map_pow, ← map_mul, jetTrace_mk, Polynomial.coeff_mul_X_pow'] at heval
    have hle : r - 1 - k ≤ r - 1 := Nat.sub_le _ _
    have hsub : r - 1 - (r - 1 - k) = k := by omega
    rw [ite_eq_left hle, hsub] at heval
    exact hcoeff_ne heval
  show (Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial ℝ) ^ r} : Set (Polynomial ℝ))) p :
      JetRing ℝ r) = 0
  rw [hclass, hq_zero, map_zero]

/-- For every `r ≥ 2`, the truncated jet algebra `JetRing ℝ r` admits NO positive-definite
    Frobenius-invariant bilinear form. -/
theorem no_positive_frobenius_on_jetRing (r : ℕ) (hr : 2 ≤ r) :
    ¬ ∃ g : LinearMap.BilinForm ℝ (JetRing ℝ r),
      FrobeniusInvariant g ∧ ∀ x : JetRing ℝ r, x ≠ 0 → 0 < g x x := by
  rintro ⟨g, hg, hpos⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by decide) hr
  have heps_zero : jetEps ℝ r = 0 :=
    positive_frobenius_no_nilpotents g hg hpos r (jetEps ℝ r) (jetEps_pow_eq_zero ℝ r)
  have h1 : jetFrobeniusForm r hr0 (jetEps ℝ r) (jetEps ℝ r ^ (r - 2)) = 1 := by
    have h := jetFrobeniusForm_basis_antidiagonal r hr0 1 (r - 2)
    have hadd : 1 + (r - 2) = r - 1 := by omega
    simpa [hadd] using h
  rw [heps_zero, map_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- Explicit length-3 cubic Frobenius–WDVV prepotential on `JetRing ℝ 3`:
    `F(x₀ + x₁ ε + x₂ ε²) = (1/2) x₀² x₂ + (1/2) x₀ x₁²`. -/
theorem jetPrepotential_three (x₀ x₁ x₂ : ℝ) :
    let x : JetRing ℝ 3 :=
      Ideal.Quotient.mk _ (Polynomial.C x₀ + Polynomial.C x₁ * Polynomial.X +
        Polynomial.C x₂ * Polynomial.X ^ 2)
    frobeniusPrepotential (jetTrace 3 (by omega)) x =
      (1 / 2 : ℝ) * x₀ ^ 2 * x₂ + (1 / 2 : ℝ) * x₀ * x₁ ^ 2 := by
  dsimp only [frobeniusPrepotential]
  rw [← map_pow, jetTrace_mk]
  have hcube :
      (Polynomial.C x₀ + Polynomial.C x₁ * Polynomial.X + Polynomial.C x₂ * Polynomial.X ^ 2) ^ 3 =
        Polynomial.C (x₀ ^ 3) +
        Polynomial.C (3 * x₀ ^ 2 * x₁) * Polynomial.X +
        Polynomial.C (3 * x₀ ^ 2 * x₂ + 3 * x₀ * x₁ ^ 2) * Polynomial.X ^ 2 +
        Polynomial.X ^ 3 *
          (Polynomial.C (x₁ ^ 3 + 6 * x₀ * x₁ * x₂) +
           Polynomial.C (3 * x₁ ^ 2 * x₂ + 3 * x₀ * x₂ ^ 2) * Polynomial.X +
           Polynomial.C (3 * x₁ * x₂ ^ 2) * Polynomial.X ^ 2 +
           Polynomial.C (x₂ ^ 3) * Polynomial.X ^ 3) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hcube]
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_X,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
  norm_num
  ring

/-! ## 3. Flat Dubrovin Connection vs. Projected Peirce Curvature & Weil Semisimplicity -/

/-- Left-multiplication operator `L_a(b) = a * b` defining the Dubrovin quantum connection. -/
def dubrovinMulOp {A : Type*} [CommRing A] [Algebra ℝ A] (a : A) : A →ₗ[ℝ] A :=
  LinearMap.mulLeft ℝ a

/-- Exact flatness `C ∧ C = 0` of the constant Dubrovin connection `∇^(z) = d - z⁻¹ C` for every
    spectral parameter `z : ℝ`. -/
theorem dubrovin_connection_flat {A : Type*} [CommRing A] [Algebra ℝ A]
    (a b : A) (z : ℝ) :
    ((z • dubrovinMulOp a) ∘ₗ (z • dubrovinMulOp b)) -
      ((z • dubrovinMulOp b) ∘ₗ (z • dubrovinMulOp a)) = 0 := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    dubrovinMulOp, LinearMap.mulLeft_apply, LinearMap.zero_apply]
  rw [mul_smul_comm z b, mul_smul_comm z a, smul_smul, smul_smul]
  have h1 : a * (b * x) = b * (a * x) := by ring
  rw [h1, sub_self]

/-- **Dual Metric Dichotomy Theorem:** unites Weil-pure semisimplicity (vanishing Drazin radical),
    nondegenerate-yet-never-positive Frobenius duality on `JetRing ℝ r` (`r ≥ 2`), and
    projected Cartan–Peirce curvature from a flat connection. -/
theorem weilPurity_vs_frobenius_dual_dichotomy
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {F H Q : Matrix n n ℂ} {q w : ℝ} (hW : HasWeilWeight F H q w)
    (μ : ℂ) (hQ_idem : Q * Q = Q) (hcomm : (F - μ • 1) * Q = Q * (F - μ • 1))
    {k r : ℕ} (hk : 1 ≤ k) (hnilp : ((F - μ • 1) * Q) ^ k = 0) (hr : 2 ≤ r)
    (P dΘ ΘX ΘY : Matrix m m ℝ) (hP : P * P = P) (hflat : dΘ + bracket ΘX ΘY = 0) :
    (F - μ • 1) * Q = 0 ∧
      (∀ a : JetRing ℝ r, (∀ b : JetRing ℝ r, jetFrobeniusForm r (by omega) a b = 0) → a = 0) ∧
      (¬ ∃ g : LinearMap.BilinForm ℝ (JetRing ℝ r),
        FrobeniusInvariant g ∧ ∀ x : JetRing ℝ r, x ≠ 0 → 0 < g x x) ∧
      cartanProjectedCurvature P dΘ ΘX ΘY = -qgtCurvature P ΘX ΘY :=
  ⟨weilWeight_drazin_radical_zero hW μ hQ_idem hcomm hk hnilp,
    jetFrobeniusForm_nondegenerate r (by omega),
    no_positive_frobenius_on_jetRing r hr,
    cartan_projected_curvature_eq_neg_qgtCurvature P dΘ ΘX ΘY hP hflat⟩

end

end InfoGeometry.Canonical.DrazinJetFrobeniusWDVVDichotomy
