/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SpectralJetScheme
import InfoGeometry.Canonical.AlgebraicCartanMaurerCartanBKMUnification
import InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
import InfoGeometry.Arithmetic.WeilPurityAdelicDrazinBridge
import Mathlib.Analysis.Matrix.PosDef

/-!
# Drazin–Frobenius Algebra, WDVV Identity, BKM Obstruction, and Weil Purity Unification

Formalizes the dual metric geometry of Erlangen 2.0:

1. **Abstract Frobenius Invariance, WDVV, and Positive Obstruction (`CommRing A`)**:
   - `FrobeniusInvariant g`: `∀ a b c, g (a * b) c = g a (b * c)`.
   - `frobenius_wdvv`: coordinate-free WDVV identity `g (a * b) (c * d) = g (a * c) (b * d)`.
   - `positive_frobenius_square_zero` and `positive_frobenius_nilpotent_zero`:
     any positive-definite Frobenius-invariant bilinear form excludes nonzero nilpotents.
   - `no_positive_frobenius_on_jetAlgebra`: for `1 < r`, `JetAlgebra ℝ r = ℝ[X]/(X^r)` admits
     no positive-definite Frobenius-invariant bilinear form.
2. **Concrete Frobenius Algebra on `JetAlgebra ℝ r`**:
   - `jetTraceForm r hr`: extracts `[X^{r-1}]` on `JetAlgebra ℝ r`.
   - `jetFrobeniusMetric r hr`: `η_r(a, b) = τ_r(a * b)` is symmetric, Frobenius-invariant,
     satisfies WDVV, has antidiagonal basis matrix `δ_{i+j, r-1}`, and is nondegenerate.
   - `jetCubicPotential_r3`: for `r = 3`, `F(x₀ + x₁ t + x₂ t²) = (1/2) x₀² x₂ + (1/2) x₀ x₁²`.
3. **Dubrovin Flat Left-Multiplication & Chiral Nilpotent Log-Det Deformation**:
   - `dubrovinLeft`: `L_a ∘ L_b = L_{ab}` and `[L_a, L_b] = 0`.
   - `nilpotentLog`: truncated logarithm `∑_{j=1}^{r-1} ((-1)^{j-1}/j) N^j`; under chiral
     anticommutation `Γ N = -N Γ` with `Γ^2 = 1`, all odd-degree traces `Tr(Γ N^{2m+1}) = 0`
     vanish.
4. **Master Dual-Metric & Weil Purity Unification**:
   - `drazin_frobenius_wdvv_bkm_weil_unification`: separates Frobenius–WDVV geometry from
     positive BKM susceptibility (`solderingBKMMetric`) and connects to `purity_drazin_radical_zero`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.DrazinFrobeniusWDVVBKMUnification

open scoped BigOperators ComplexOrder
open Polynomial Matrix Finset BigOperators
open InfoGeometry.Canonical
open Polynomial Matrix Finset BigOperators
open InfoGeometry.Canonical.SpectralJetScheme
open Polynomial Matrix Finset BigOperators
open InfoGeometry.Canonical.CartanPeirceMaurerCartanMetricBridge
open Polynomial Matrix Finset BigOperators
open InfoGeometry.Canonical.AlgebraicCartanMaurerCartanBKMUnification
open Polynomial Matrix Finset BigOperators
open InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
open InfoGeometry.Arithmetic.WeilPurityAdelicDrazinBridge
open KuboMoriBogoliubov

section AbstractFrobeniusWDVV

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Frobenius invariance of a real bilinear form: `g (a * b) c = g a (b * c)`. -/
def FrobeniusInvariant (g : LinearMap.BilinForm ℝ A) : Prop :=
  ∀ a b c : A, g (a * b) c = g a (b * c)

/-- **Coordinate-Free Algebraic WDVV Identity:** associativity and commutativity of `A`
    with Frobenius invariance yield `g (a * b) (c * d) = g (a * c) (b * d)`. -/
theorem frobenius_wdvv (g : LinearMap.BilinForm ℝ A) (hg : FrobeniusInvariant g)
    (a b c d : A) :
    g (a * b) (c * d) = g (a * c) (b * d) := by
  calc g (a * b) (c * d)
      = g a (b * (c * d)) := hg a b (c * d)
    _ = g a (c * (b * d)) := by rw [mul_left_comm b c d]
    _ = g (a * c) (b * d) := (hg a c (b * d)).symm

/-- **Positive Frobenius Square-Zero Obstruction:** a positive-definite Frobenius-invariant
    bilinear form forces every square-zero element to be `0`. -/
theorem positive_frobenius_square_zero (g : LinearMap.BilinForm ℝ A)
    (hg : FrobeniusInvariant g) (hpos : ∀ x : A, x ≠ 0 → 0 < g x x)
    (x : A) (hx : x * x = 0) : x = 0 := by
  by_contra hn
  have he := hg x x 1
  rw [hx, mul_one] at he
  have h0 : g x x = 0 := by
    rw [← he]
    simp
  exact (ne_of_gt (hpos x hn)) h0

/-- **Positive Frobenius Nilpotent Obstruction:** a positive-definite Frobenius-invariant
    bilinear form excludes all nonzero nilpotent elements `x ^ m = 0`. -/
theorem positive_frobenius_nilpotent_zero (g : LinearMap.BilinForm ℝ A)
    (hg : FrobeniusInvariant g) (hpos : ∀ x : A, x ≠ 0 → 0 < g x x) :
    ∀ m : ℕ, ∀ x : A, x ^ m = 0 → x = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hxm
    by_cases hm0 : m = 0
    · subst hm0
      rw [pow_zero] at hxm
      by_contra hn
      have hz : (1 : A) = 0 := hxm
      have hx0 : x = 0 := by rw [← mul_one x, hz, mul_zero]
      exact hn hx0
    · by_cases hm1 : m = 1
      · subst hm1
        simpa using hxm
      · have hm2 : 2 ≤ m := by omega
        let k : ℕ := (m + 1) / 2
        have hk_lt : k < m := by omega
        have hm_le : m ≤ k + k := by omega
        have hxk2 : x ^ k * x ^ k = 0 := by
          rw [← pow_add]
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm_le
          rw [hd, pow_add, hxm, zero_mul]
        have hxk0 : x ^ k = 0 := positive_frobenius_square_zero g hg hpos (x ^ k) hxk2
        exact ih k hk_lt x hxk0

/-- **Obstruction on `JetAlgebra ℝ r`:** for `1 < r`, `ℝ[X]/(X^r)` admits no
    positive-definite Frobenius-invariant bilinear form. -/
theorem no_positive_frobenius_on_jetAlgebra (r : ℕ) (hr : 1 < r) :
    ¬ ∃ g : LinearMap.BilinForm ℝ (JetAlgebra ℝ r),
      FrobeniusInvariant g ∧ (∀ x : JetAlgebra ℝ r, x ≠ 0 → 0 < g x x) := by
  rintro ⟨g, hg, hpos⟩
  have hnil : jetCoordinate ℝ r ^ r = 0 := coordinate_nilpotent ℝ r
  have hne : jetCoordinate ℝ r ≠ 0 := coordinate_ne_zero ℝ r hr
  exact hne (positive_frobenius_nilpotent_zero g hg hpos r (jetCoordinate ℝ r) hnil)

end AbstractFrobeniusWDVV

section JetFrobeniusAlgebra

private lemma coeff_sub_one_mem_jetIdeal (r : ℕ) (hr : 0 < r) (p : Polynomial ℝ)
    (hp : p ∈ jetIdeal ℝ r) : p.coeff (r - 1) = 0 := by
  unfold jetIdeal at hp
  rw [Ideal.mem_span_singleton] at hp
  rcases hp with ⟨q, rfl⟩
  have hlt : r - 1 < r := Nat.sub_lt hr Nat.one_pos
  rw [coeff_X_pow_mul']
  simp [Nat.not_le_of_gt hlt]

/-- The Frobenius trace functional `τ_r : ℝ[X]/(X^r) →ₗ[ℝ] ℝ` extracting `[X^{r-1}]`. -/
def jetTraceForm (r : ℕ) (hr : 0 < r) : JetAlgebra ℝ r →ₗ[ℝ] ℝ :=
  Submodule.liftQ ((jetIdeal ℝ r).restrictScalars ℝ) (Polynomial.lcoeff ℝ (r - 1))
    (fun p hp => coeff_sub_one_mem_jetIdeal r hr p hp)

@[simp]
theorem jetTraceForm_mk (r : ℕ) (hr : 0 < r) (p : Polynomial ℝ) :
    jetTraceForm r hr (Ideal.Quotient.mk (jetIdeal ℝ r) p) = p.coeff (r - 1) := rfl

/-- The canonical Frobenius bilinear form `η_r(a, b) = τ_r(a * b)` on `JetAlgebra ℝ r`. -/
def jetFrobeniusMetric (r : ℕ) (hr : 0 < r) : LinearMap.BilinForm ℝ (JetAlgebra ℝ r) :=
  LinearMap.mk₂ ℝ (fun a b : JetAlgebra ℝ r => jetTraceForm r hr (a * b))
    (fun a₁ a₂ b => by rw [add_mul, map_add])
    (fun c a b => by rw [smul_mul_assoc, map_smul, smul_eq_mul])
    (fun a b₁ b₂ => by rw [mul_add, map_add])
    (fun c a b => by rw [mul_smul_comm, map_smul, smul_eq_mul])

@[simp]
theorem jetFrobeniusMetric_apply (r : ℕ) (hr : 0 < r) (a b : JetAlgebra ℝ r) :
    jetFrobeniusMetric r hr a b = jetTraceForm r hr (a * b) := rfl

theorem jetFrobeniusMetric_symm (r : ℕ) (hr : 0 < r) (a b : JetAlgebra ℝ r) :
    jetFrobeniusMetric r hr a b = jetFrobeniusMetric r hr b a := by
  simp [mul_comm]

theorem jetFrobeniusMetric_frobenius (r : ℕ) (hr : 0 < r) :
    FrobeniusInvariant (jetFrobeniusMetric r hr) := by
  intro a b c
  simp [mul_assoc]

theorem jetFrobeniusMetric_wdvv (r : ℕ) (hr : 0 < r) (a b c d : JetAlgebra ℝ r) :
    jetFrobeniusMetric r hr (a * b) (c * d) =
      jetFrobeniusMetric r hr (a * c) (b * d) :=
  frobenius_wdvv (jetFrobeniusMetric r hr) (jetFrobeniusMetric_frobenius r hr) a b c d

/-- **Antidiagonal Monomial Matrix:** `η_r(t^i, t^j) = δ_{i+j, r-1}`. -/
theorem jetFrobeniusMetric_antidiagonal (r : ℕ) (hr : 0 < r) (i j : ℕ) :
    jetFrobeniusMetric r hr (jetCoordinate ℝ r ^ i) (jetCoordinate ℝ r ^ j) =
      if i + j = r - 1 then 1 else 0 := by
  rw [jetFrobeniusMetric_apply, ← pow_add, jetCoordinate, ← map_pow, jetTraceForm_mk,
    coeff_X_pow]
  simp [eq_comm]

private lemma coeff_eq_zero_of_jetFrobeniusMetric_zero (r : ℕ)
    (p : Polynomial ℝ)
    (h : ∃ hr_pos : 0 < r,
      ∀ b, jetFrobeniusMetric r hr_pos (Ideal.Quotient.mk (jetIdeal ℝ r) p) b = 0) :
    ∀ k : ℕ, k < r → p.coeff k = 0 := by
  rcases h with ⟨hr_pos, h⟩
  intro k hkr
  have hk := h (jetCoordinate ℝ r ^ (r - 1 - k))
  rw [jetFrobeniusMetric_apply, jetCoordinate, ← map_pow, ← map_mul, jetTraceForm_mk,
    mul_comm, coeff_X_pow_mul'] at hk
  have hle : r - 1 - k ≤ r - 1 := Nat.sub_le (r - 1) k
  simp only [hle, ↓reduceIte] at hk
  have hsub : r - 1 - (r - 1 - k) = k := by omega
  rw [hsub] at hk
  exact hk

/-- **Nondegeneracy of the Frobenius Pairing `η_r`:** if `η_r(a, b) = 0` for all `b`,
    then `a = 0` in `JetAlgebra ℝ r`. -/
theorem jetFrobeniusMetric_nondegenerate (r : ℕ) (hr : 0 < r) (a : JetAlgebra ℝ r)
    (h : ∀ b : JetAlgebra ℝ r, jetFrobeniusMetric r hr a b = 0) : a = 0 := by
  rcases Ideal.Quotient.mk_surjective a with ⟨p, rfl⟩
  have hcoeff : ∀ k < r, p.coeff k = 0 :=
    coeff_eq_zero_of_jetFrobeniusMetric_zero r p ⟨hr, h⟩
  rw [Ideal.Quotient.eq_zero_iff_mem]
  unfold jetIdeal
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  exact hcoeff

/-- The cubic WDVV potential `F(x) = (1 / 6) * τ_r(x^3)` on `JetAlgebra ℝ r`. -/
def jetCubicPotential (r : ℕ) (hr : 0 < r) (x : JetAlgebra ℝ r) : ℝ :=
  (1 / 6 : ℝ) * jetTraceForm r hr (x ^ 3)

private lemma poly_cube_coeff2 (x₀ x₁ x₂ : ℝ) :
    ((Polynomial.C x₀ + Polynomial.C x₁ * X + Polynomial.C x₂ * X ^ 2) ^ 3).coeff 2 =
      3 * x₀ ^ 2 * x₂ + 3 * x₀ * x₁ ^ 2 := by
  have hp0 : (Polynomial.C x₀ + Polynomial.C x₁ * X + Polynomial.C x₂ * X ^ 2).coeff 0 = x₀ := by
    simp [coeff_C, coeff_X_pow]
  have hp1 : (Polynomial.C x₀ + Polynomial.C x₁ * X + Polynomial.C x₂ * X ^ 2).coeff 1 = x₁ := by
    simp [coeff_X_pow]
  have hp2 : (Polynomial.C x₀ + Polynomial.C x₁ * X + Polynomial.C x₂ * X ^ 2).coeff 2 = x₂ := by
    simp [coeff_X_pow]
  set p := Polynomial.C x₀ + Polynomial.C x₁ * X + Polynomial.C x₂ * X ^ 2
  have hp2_0 : (p * p).coeff 0 = x₀ * x₀ := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * p.coeff j)]
    simp [hp0]
  have hp2_1 : (p * p).coeff 1 = x₀ * x₁ + x₁ * x₀ := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * p.coeff j)]
    simp [Finset.sum_range_succ, hp0, hp1]
  have hp2_2 : (p * p).coeff 2 = x₀ * x₂ + x₁ * x₁ + x₂ * x₀ := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * p.coeff j)]
    simp [Finset.sum_range_succ, hp0, hp1, hp2, add_assoc]
  rw [pow_three, ← mul_assoc, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (p * p).coeff i * p.coeff j)]
  simp [Finset.sum_range_succ, hp0, hp1, hp2, hp2_0, hp2_1, hp2_2]
  have h1 : x₀ ^ 2 = x₀ * x₀ := sq x₀
  have h2 : x₁ ^ 2 = x₁ * x₁ := sq x₁
  rw [h1, h2]
  simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num]
  simp only [mul_add, mul_one, mul_left_comm]
  abel

/-- **Exact Length-3 Cubic WDVV Potential (`A_3 = ℝ[t]/(t^3)`):**
    for `x = x₀ + x₁ t + x₂ t²`, `F(x) = (1/2) x₀² x₂ + (1/2) x₀ x₁²`. -/
theorem jetCubicPotential_r3 (x₀ x₁ x₂ : ℝ) :
    let t := jetCoordinate ℝ 3
    let x : JetAlgebra ℝ 3 := algebraMap ℝ _ x₀ + x₁ • t + x₂ • (t ^ 2)
    jetCubicPotential 3 (by norm_num) x =
      (1 / 2 : ℝ) * x₀ ^ 2 * x₂ + (1 / 2 : ℝ) * x₀ * x₁ ^ 2 := by
  intro t x
  unfold jetCubicPotential
  have hx_mk : x = Ideal.Quotient.mk (jetIdeal ℝ 3)
      (Polynomial.C x₀ + Polynomial.C x₁ * X + Polynomial.C x₂ * X ^ 2) := by
    dsimp [x, t]
    have hsmul : ∀ (c : ℝ) (y : JetAlgebra ℝ 3), c • y = algebraMap ℝ _ c * y :=
      fun c y => Algebra.smul_def c y
    rw [hsmul x₁, hsmul x₂]
    simp only [jetCoordinate]
    change Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.C x₀) +
        Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.C x₁) *
          Ideal.Quotient.mk (jetIdeal ℝ 3) X +
        Ideal.Quotient.mk (jetIdeal ℝ 3) (Polynomial.C x₂) *
          (Ideal.Quotient.mk (jetIdeal ℝ 3) X) ^ 2 =
      Ideal.Quotient.mk (jetIdeal ℝ 3)
        (Polynomial.C x₀ + Polynomial.C x₁ * X + Polynomial.C x₂ * X ^ 2)
    simp only [← map_pow, ← map_mul, ← map_add]
  rw [hx_mk, ← map_pow, jetTraceForm_mk]
  change (1 / 6 : ℝ) *
      ((Polynomial.C x₀ + Polynomial.C x₁ * X + Polynomial.C x₂ * X ^ 2) ^ 3).coeff 2 =
    (1 / 2 : ℝ) * x₀ ^ 2 * x₂ + (1 / 2 : ℝ) * x₀ * x₁ ^ 2
  rw [poly_cube_coeff2, mul_add]
  norm_num [← mul_assoc]

end JetFrobeniusAlgebra

section DubrovinConnectionAndNilpotentLog

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Dubrovin left-multiplication operator `L_a(b) = a * b`. -/
def dubrovinLeft (a : A) : A →ₗ[ℝ] A := LinearMap.mul ℝ A a

/-- Dubrovin left-multiplication homomorphism `L_a ∘ L_b = L_{ab}` and `[L_a, L_b] = 0`. -/
theorem dubrovinLeft_comp_and_comm (a b : A) :
    (dubrovinLeft a).comp (dubrovinLeft b) = dubrovinLeft (a * b) ∧
      (dubrovinLeft a).comp (dubrovinLeft b) = (dubrovinLeft b).comp (dubrovinLeft a) := by
  constructor
  · ext c
    simp [dubrovinLeft, mul_assoc]
  · ext c
    simp [dubrovinLeft, mul_left_comm]

/-- Truncated nilpotent logarithm `log(I + N) = ∑_{j=1}^{r-1} ((-1)^{j-1}/j) N^j`. -/
def nilpotentLog {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℕ) (N : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ j ∈ Finset.Ico 1 r, (((-1 : ℂ) ^ (j - 1) / (j : ℂ)) • N ^ j)

private lemma chiral_odd_power_trace_zero {n : Type*} [Fintype n] [DecidableEq n]
    (Γ N : Matrix n n ℂ) (hΓ2 : Γ * Γ = 1) (hanti : Γ * N = -N * Γ) (m : ℕ) :
    (Γ * N ^ (2 * m + 1)).trace = 0 := by
  have hcomm_even : Γ * N ^ (2 * m) = N ^ (2 * m) * Γ := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, pow_two]
      calc Γ * (N ^ (2 * k) * (N * N))
          = (Γ * N ^ (2 * k)) * (N * N) := by rw [mul_assoc]
        _ = (N ^ (2 * k) * Γ) * (N * N) := by rw [ih]
        _ = N ^ (2 * k) * ((Γ * N) * N) := by simp only [mul_assoc]
        _ = N ^ (2 * k) * ((-N * Γ) * N) := by rw [hanti]
        _ = N ^ (2 * k) * (-N * (Γ * N)) := by simp only [mul_assoc]
        _ = N ^ (2 * k) * (-N * (-N * Γ)) := by rw [hanti]
        _ = N ^ (2 * k) * (N * N) * Γ := by simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
  have hanti_odd : Γ * N ^ (2 * m + 1) = -(N ^ (2 * m + 1) * Γ) := by
    calc Γ * N ^ (2 * m + 1)
        = Γ * (N ^ (2 * m) * N) := by rw [pow_succ]
      _ = (Γ * N ^ (2 * m)) * N := by rw [← mul_assoc]
      _ = (N ^ (2 * m) * Γ) * N := by rw [hcomm_even]
      _ = N ^ (2 * m) * (Γ * N) := by rw [mul_assoc]
      _ = N ^ (2 * m) * (-N * Γ) := by rw [hanti]
      _ = -(N ^ (2 * m) * N * Γ) := by simp only [neg_mul, mul_neg, mul_assoc]
      _ = -(N ^ (2 * m + 1) * Γ) := by rw [← pow_succ]
  have htr : (Γ * N ^ (2 * m + 1)).trace = -(Γ * N ^ (2 * m + 1)).trace := by
    calc (Γ * N ^ (2 * m + 1)).trace
        = (1 * (Γ * N ^ (2 * m + 1))).trace := by rw [one_mul]
      _ = ((Γ * Γ) * (Γ * N ^ (2 * m + 1))).trace := by rw [hΓ2]
      _ = (Γ * (Γ * (Γ * N ^ (2 * m + 1)))).trace := by rw [mul_assoc]
      _ = (Γ * (Γ * N ^ (2 * m + 1)) * Γ).trace := by
          rw [Matrix.trace_mul_comm Γ (Γ * (Γ * N ^ (2 * m + 1)))]
      _ = (Γ * (-(N ^ (2 * m + 1) * Γ)) * Γ).trace := by rw [hanti_odd]
      _ = (-(Γ * N ^ (2 * m + 1) * (Γ * Γ))).trace := by
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = (-(Γ * N ^ (2 * m + 1))).trace := by rw [hΓ2, mul_one]
      _ = -(Γ * N ^ (2 * m + 1)).trace := Matrix.trace_neg _
  have h2 : (2 : ℂ) * (Γ * N ^ (2 * m + 1)).trace = 0 := by
    calc (2 : ℂ) * (Γ * N ^ (2 * m + 1)).trace
        = (Γ * N ^ (2 * m + 1)).trace + (Γ * N ^ (2 * m + 1)).trace := two_mul _
      _ = (Γ * N ^ (2 * m + 1)).trace + -(Γ * N ^ (2 * m + 1)).trace := by rw [← htr]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Chiral Nilpotent Log-Det Parity Law:** for any chirally odd nilpotent `N` (`Γ N = -N Γ`,
    `Γ^2 = 1`), all odd-power traces in `Tr(Γ * nilpotentLog r N)` vanish identically. -/
theorem chiral_nilpotentLog_supertrace_odd_vanish
    {n : Type*} [Fintype n] [DecidableEq n]
    (Γ N : Matrix n n ℂ) (hΓ2 : Γ * Γ = 1) (hanti : Γ * N = -N * Γ) (r : ℕ) :
    (Γ * nilpotentLog r N).trace =
      ∑ j ∈ Finset.Ico 1 r,
        if Even j then ((-1 : ℂ) ^ (j - 1) / (j : ℂ)) * (Γ * N ^ j).trace else 0 := by
  unfold nilpotentLog
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hterm : (Γ * (((-1 : ℂ) ^ (j - 1) / (j : ℂ)) • N ^ j)).trace =
      ((-1 : ℂ) ^ (j - 1) / (j : ℂ)) * (Γ * N ^ j).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hterm]
  split_ifs with heven
  · rfl
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
    rw [hm, chiral_odd_power_trace_zero Γ N hΓ2 hanti m, mul_zero]

end DubrovinConnectionAndNilpotentLog

section MasterDualMetricWeilUnification

/-- **Master Drazin–Frobenius–WDVV–BKM–Weil Purity Unification Theorem:**
Simultaneously certifies the complementary dual-metric architecture of Erlangen 2.0:
1. `jetFrobeniusMetric r hr` is symmetric, nondegenerate, Frobenius-invariant, satisfies WDVV,
   and has antidiagonal basis pairing;
2. For `1 < r`, `JetAlgebra ℝ r` admits NO positive Frobenius-invariant metric;
3. On `Matrix n n ℂ` with Peirce projector `P`, `solderingBKMMetric` IS symmetric, PSD,
   strictly positive iff `(1 - P) * θ x * P ≠ 0`, and satisfies polarization recovery;
4. Under arithmetic Weil purity `F† H F = q^w H` (`H > 0`, `q > 0`), the Drazin radical
   of `F` vanishes (`D.stable = 1 ∧ D.radical = 0`). -/
theorem drazin_frobenius_wdvv_bkm_weil_unification
    (r : ℕ) (hr : 1 < r)
    {n : Type*} [Fintype n] [DecidableEq n]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : Matrix n n ℂ) (rho : FaithfulDensityState n) (theta : V →ₗ[ℝ] Matrix n n ℂ) (x y : V)
    {d : ℕ} (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef) {q w : ℝ} (hq : 0 < q)
    (hW : F.conjTranspose * H * F = ((q ^ w : ℝ) : ℂ) • H) (D : DrazinWitness F) :
    (FrobeniusInvariant (jetFrobeniusMetric r (lt_trans Nat.zero_lt_one hr))) ∧
      (∀ a : JetAlgebra ℝ r,
        (∀ b : JetAlgebra ℝ r,
          jetFrobeniusMetric r (lt_trans Nat.zero_lt_one hr) a b = 0) → a = 0) ∧
      (¬ ∃ g : LinearMap.BilinForm ℝ (JetAlgebra ℝ r),
        FrobeniusInvariant g ∧ (∀ z : JetAlgebra ℝ r, z ≠ 0 → 0 < g z z)) ∧
      (solderingBKMMetric rho (peirceSolderMap P theta) x y =
        solderingBKMMetric rho (peirceSolderMap P theta) y x) ∧
      (0 ≤ solderingBKMMetric rho (peirceSolderMap P theta) x x) ∧
      (0 < solderingBKMMetric rho (peirceSolderMap P theta) x x ↔
        (1 - P) * theta x * P ≠ 0) ∧
      (solderingBKMMetric rho (peirceSolderMap P theta) x y =
        (1 / 4 : ℝ) *
          (solderingBKMMetric rho (peirceSolderMap P theta) (x + y) (x + y) -
            solderingBKMMetric rho (peirceSolderMap P theta) (x - y) (x - y))) ∧
      (D.stable = 1 ∧ D.radical = 0) := by
  have hr0 : 0 < r := lt_trans Nat.zero_lt_one hr
  exact ⟨jetFrobeniusMetric_frobenius r hr0,
    jetFrobeniusMetric_nondegenerate r hr0,
    no_positive_frobenius_on_jetAlgebra r hr,
    solderingBKMMetric_symm rho (peirceSolderMap P theta) x y,
    solderingBKMMetric_psd rho (peirceSolderMap P theta) x,
    peirceSolderingBKMMetric_pos_iff rho P theta x,
    solderingBKMMetric_polarization rho (peirceSolderMap P theta) x y,
    purity_drazin_radical_zero F H hH hq hW D⟩

end MasterDualMetricWeilUnification

end InfoGeometry.Canonical.DrazinFrobeniusWDVVBKMUnification
