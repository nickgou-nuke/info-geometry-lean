/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import InfoGeometry.Algebra.SuperTraceBerezinian
import InfoGeometry.Canonical.Berezinian
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
import InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative
import InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra
import InfoGeometry.SuperGrassmannian.GradedGraphTransition

/-!
# Para-Kähler Exponential Chart, Finite-Mode Horizon Crossing, Momentum Map & Jacobi Deviation

This module formalizes the corrected mathematics of the split-signature `(5,5 | 32)`
para-Kähler super-Grassmannian matrix chart and its finite-mode horizon crossing statements:

1. **2-Step Nilpotent BCH Group, Maurer–Cartan Super-Vielbeins & Emergent Supertorsion:**
   - Exact associative group law on `TwoStepNilp V S` from an alternating pairing
     `Φ : S →ₗ[ℝ] S →ₗ[ℝ] V`.
   - Left-invariant Maurer–Cartan velocity `x' - (1/2) • Φ θ θ'` via `HasDerivAt`, plus the
     skew Cartan torsion 2-form and an explicit non-vanishing symplectic witness.
2. **Corrected Split-Signature Ambient Gram Matrix, `Pin(5,5)` Reflection & Berezinian:**
   - Proves `Z₀(X)ᵀ * diag(η, -η) * Z₀(X) = η - Xᵀ * η * X` (fixing the sign error
     `I + X‡ η X` in unverified prose), contrasted with `η + Xᵀ * η * X` for `diag(η, η)`.
   - Proves the exact `horizonReflection Γ` isometry / anti-isometry dichotomy
     (`Γᵀ * η * Γ = -η` vs. `Γᵀ * η * Γ = η`), verified concretely on `(5,5)`.
   - Connects Mathlib's `Matrix.det_fromBlocks₂₂` Schur-complement formula to
     `InfoGeometry.Canonical.Berezinian.ber`.
3. **Matrix Riccati Linearization, Split-Signature Trichotomy & Smooth Mode Crossing:**
   - Derives the noncommutative matrix Riccati geodesic equation on `X(t) = B(t) * (A(t))⁻¹`
     by reusing `OperatorRiccatiLogarithmicDerivative.hasDerivAt_ringInverse_curve`.
   - Fixes the initial-velocity homogeneous lift conjugation identity and proves the full
     split-signature normal-mode trichotomy (`cos/sin`, `cosh/sinh`, null linear shear),
     together with smooth one-mode horizon crossing at `τ_* = π / (2 * ω)` under
     `horizonReflection`. This is not a construction of global Bruhat cells or a
     chart atlas across all singular matrices.
4. **Homogeneous Momentum Map Conservation & Chart-Flip Equivariance:**
   - Defines the right-`P₀` gauge-invariant `G`-orthogonal projector `P(Z) = Z * GZ⁻¹ * Zᵀ * G`
     and Noether pairing `μ_Y(Z) = Tr(Y * P(Z))`, proving `R_{w₀}` equivariance across
     `U₀ ∩ U_{w₀}` and all-time conservation along `Z(τ) = exp(τ • H) * Z₀` when
     `Hᵀ * G + G * H = 0`.
5. **Jacobi Geodesic Deviation & Split-Signature Lyapunov Trichotomy:**
   - Exact `HasDerivAt` second-order solutions for compact (`ω² > 0`, bounded / zero Lyapunov),
     hyperbolic (`-κ² < 0`, positive Lyapunov growth bounds with exponent `κ`), and null
     (`K = 0`, linear deviation) sectors.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge

open scoped Matrix Matrix.Norms.Operator
open InfoGeometry.Canonical.Berezinian
open InfoGeometry.OperatorAlgebra.OperatorRiccatiLogarithmicDerivative

/-! ## Section 1: 2-Step Nilpotent BCH Group, Super-Vielbeins & Emergent Supertorsion -/

section NilpotentMaurerCartan

variable {V S : Type*}

/-- Carrier `V × S` of a 2-step nilpotent BCH chart parameterized by bosonic coordinate `x : V`
and odd/spinor coordinate `θ : S`. -/
local notation "TwoStepNilp" => Prod

section GroupLaws

variable [AddCommGroup V] [Module ℝ V] [AddCommGroup S] [Module ℝ S]
variable (Φ : S →ₗ[ℝ] S →ₗ[ℝ] V)

/-- Exact 2-step Baker–Campbell–Hausdorff multiplication law on `V × S`. -/
def twoStepMul (g₁ g₂ : TwoStepNilp V S) : TwoStepNilp V S :=
  (g₁.1 + g₂.1 + (1 / 2 : ℝ) • Φ g₁.2 g₂.2, g₁.2 + g₂.2)

/-- Group identity `(0, 0)` on `TwoStepNilp V S`. -/
def twoStepOne : TwoStepNilp V S := (0, 0)

/-- Group inverse `(-x, -θ)` on `TwoStepNilp V S` when `Φ` is alternating. -/
def twoStepInv (g : TwoStepNilp V S) : TwoStepNilp V S := (-g.1, -g.2)

@[simp] theorem twoStep_one_mul (g : TwoStepNilp V S) :
    twoStepMul Φ twoStepOne g = g := by
  ext <;> simp [twoStepMul, twoStepOne]

@[simp] theorem twoStep_mul_one (g : TwoStepNilp V S) :
    twoStepMul Φ g twoStepOne = g := by
  ext <;> simp [twoStepMul, twoStepOne]

/-- Associativity of the 2-step BCH product follows from bilinearity of `Φ` and centrality of `V`. -/
theorem twoStep_mul_assoc (g₁ g₂ g₃ : TwoStepNilp V S) :
    twoStepMul Φ (twoStepMul Φ g₁ g₂) g₃ = twoStepMul Φ g₁ (twoStepMul Φ g₂ g₃) := by
  ext
  · simp only [twoStepMul, map_add, LinearMap.add_apply, smul_add]
    abel
  · simp only [twoStepMul]
    abel

theorem twoStep_inv_mul (hAlt : ∀ s : S, Φ s s = 0) (g : TwoStepNilp V S) :
    twoStepMul Φ (twoStepInv g) g = twoStepOne := by
  ext
  · simp [twoStepMul, twoStepInv, twoStepOne, hAlt]
  · simp [twoStepMul, twoStepInv, twoStepOne]

theorem twoStep_mul_inv (hAlt : ∀ s : S, Φ s s = 0) (g : TwoStepNilp V S) :
    twoStepMul Φ g (twoStepInv g) = twoStepOne := by
  ext
  · simp [twoStepMul, twoStepInv, twoStepOne, hAlt]
  · simp [twoStepMul, twoStepInv, twoStepOne]

/-- Left-invariant bosonic Maurer–Cartan super-vielbein velocity `x' - (1/2) • Φ θ θ'`. -/
def bosonicSuperVielbein (θ θ' : S) (x' : V) : V :=
  x' - (1 / 2 : ℝ) • Φ θ θ'

/-- Left-invariant fermionic Maurer–Cartan super-vielbein velocity `θ'`. -/
def fermionicSuperVielbein (θ' : S) : S := θ'

/-- Cartan supertorsion 2-form `T((v₁, ξ₁), (v₂, ξ₂)) = - Φ ξ₁ ξ₂` associated with `de^A`. -/
def supertorsion2Form (u₁ u₂ : TwoStepNilp V S) : V :=
  -(Φ u₁.2 u₂.2)

theorem supertorsion2Form_skew (hAlt : ∀ s : S, Φ s s = 0) (u₁ u₂ : TwoStepNilp V S) :
    supertorsion2Form Φ u₂ u₁ = -supertorsion2Form Φ u₁ u₂ := by
  have hsum : Φ (u₁.2 + u₂.2) (u₁.2 + u₂.2) = 0 := hAlt (u₁.2 + u₂.2)
  simp only [map_add, LinearMap.add_apply, hAlt, zero_add, add_zero] at hsum
  have hskew : Φ u₂.2 u₁.2 = -Φ u₁.2 u₂.2 := eq_neg_of_add_eq_zero_left hsum
  simp [supertorsion2Form, hskew]

end GroupLaws

section MaurerCartanDeriv

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Pulling back the left-invariant Maurer–Cartan 1-form `g(τ)⁻¹ d g(τ)` along a differentiable
path `τ ↦ (x τ, θ τ)` yields the exact non-Abelian super-vielbein `(x' - (1/2) • Φ θ θ', θ')`. -/
theorem hasDerivAt_leftTranslate_twoStep
    (Φ : S →L[ℝ] S →L[ℝ] V)
    {x : ℝ → V} {θ : ℝ → S} {x' : V} {θ' : S} {τ : ℝ}
    (hx : HasDerivAt x x' τ) (hθ : HasDerivAt θ θ' τ) :
    HasDerivAt
      (fun t : ℝ => twoStepMul ((ContinuousLinearMap.coeLM ℝ).comp Φ.toLinearMap)
        (twoStepInv (x τ, θ τ)) (x t, θ t))
      (bosonicSuperVielbein ((ContinuousLinearMap.coeLM ℝ).comp Φ.toLinearMap) (θ τ) θ' x',
        fermionicSuperVielbein θ') τ := by
  have hpair :
      HasDerivAt
        (fun t : ℝ => (-x τ + x t + (1 / 2 : ℝ) • Φ (-θ τ) (θ t), -θ τ + θ t))
        (x' + (1 / 2 : ℝ) • Φ (-θ τ) θ', θ') τ := by
    refine HasDerivAt.prodMk ?_ ?_
    · have hx1 : HasDerivAt (fun t : ℝ => -x τ + x t) x' τ :=
        ((hasDerivAt_const τ (-x τ)).add hx).congr_deriv (zero_add x')
      have hφ : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) • Φ (-θ τ) (θ t))
          ((1 / 2 : ℝ) • Φ (-θ τ) θ') τ :=
        ((Φ (-θ τ)).hasFDerivAt.comp_hasDerivAt τ hθ).const_smul (1 / 2 : ℝ)
      exact hx1.add hφ
    · exact ((hasDerivAt_const τ (-θ τ)).add hθ).congr_deriv (zero_add θ')
  have hval :
      (x' + (1 / 2 : ℝ) • Φ (-θ τ) θ', θ') =
        (bosonicSuperVielbein ((ContinuousLinearMap.coeLM ℝ).comp Φ.toLinearMap) (θ τ) θ' x',
          fermionicSuperVielbein θ') := by
    ext
    · simp [bosonicSuperVielbein, map_neg, smul_neg, sub_eq_add_neg]
    · rfl
  rw [← hval]
  convert hpair using 1
  funext t
  simp [twoStepMul, twoStepInv]

end MaurerCartanDeriv

/-- Minimal alternating pairing on `ℝ²` (`(ξ₁, ξ₂) ↦ ξ₁ 0 * ξ₂ 1 - ξ₁ 1 * ξ₂ 0`) modeling
`ϵ_{αβ} Γ^A_{ṡ ṫ}`. -/
def sympSpinorPairing : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun ξ₁ :=
    { toFun := fun ξ₂ => ξ₁ 0 * ξ₂ 1 - ξ₁ 1 * ξ₂ 0
      map_add' := fun a b => by simp; ring
      map_smul' := fun c a => by simp; ring }
  map_add' a b := by
    ext x
    simp
    ring
  map_smul' c a := by
    ext x
    simp
    ring

theorem sympSpinorPairing_alt (s : Fin 2 → ℝ) : sympSpinorPairing s s = 0 := by
  simp [sympSpinorPairing]
  ring

/-- Non-vanishing emergent supertorsion witness: two orthogonal spinor excitations fuse into a
nonzero bosonic torsion flux. -/
theorem supertorsion2Form_ne_zero_witness :
    supertorsion2Form sympSpinorPairing ((0 : ℝ), ![1, 0]) ((0 : ℝ), ![0, 1]) ≠ 0 := by
  norm_num [supertorsion2Form, sympSpinorPairing]

end NilpotentMaurerCartan

/-! ## Section 2: Split-Signature Gram Matrix, `Pin(5,5)` Reflection & Berezinian -/

section BruhatGramAndReflection

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Indefinite split-signature ambient metric `diag(η, -η)` on `V₊ ⊕ V₋`. -/
def ambientMetric (η : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks η 0 0 (-η)

/-- Positive-pair ambient metric `diag(η, η)` (producing `+` instead of `-` in the Gram pullback). -/
def ambientMetricPlus (η : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks η 0 0 η

/-- Gauge-fixed homogeneous Bruhat section `Z₀(X) = [I; X]` in `V₊ ⊕ V₋`. -/
def bruhatFrame (X : Matrix n n ℝ) : Matrix (n ⊕ n) n ℝ :=
  fun i j => match i with
    | Sum.inl a => (1 : Matrix n n ℝ) a j
    | Sum.inr b => X b j

/-- **Correction Fix #1:** Evaluating `diag(η, -η)` on `Z₀(X) = [I; X]` produces `η - Xᵀ η X`
(not `I + Xᵀ η X`). -/
theorem bruhatFrame_gram_eq (η X : Matrix n n ℝ) :
    (bruhatFrame X)ᵀ * ambientMetric η * bruhatFrame X = η - Xᵀ * η * X := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ambientMetric, bruhatFrame,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    Matrix.sub_apply]
  have hL :
      (∑ x : n,
        ((∑ x₁ : n, (1 : Matrix n n ℝ) x₁ i * η x₁ x) +
          ∑ x₁ : n, X x₁ i * (0 : ℝ)) * (1 : Matrix n n ℝ) x j) = η i j := by
    simp [Matrix.one_apply]
  have hR :
      (∑ x : n,
        ((∑ x₁ : n, (1 : Matrix n n ℝ) x₁ i * (0 : ℝ)) +
          ∑ x₁ : n, X x₁ i * (-η x₁ x)) * X x j) =
        -(∑ x : n, (∑ x₁ : n, X x₁ i * η x₁ x) * X x j) := by
    simp only [mul_zero, Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib,
      neg_mul]
  rw [hL, hR, sub_eq_add_neg]

/-- Sign contrast: `η + Xᵀ η X` requires `diag(η, η)` instead of `diag(η, -η)`. -/
theorem bruhatFrame_gram_plus_eq (η X : Matrix n n ℝ) :
    (bruhatFrame X)ᵀ * ambientMetricPlus η * bruhatFrame X = η + Xᵀ * η * X := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ambientMetricPlus, bruhatFrame,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.add_apply]
  have hL :
      (∑ x : n,
        ((∑ x₁ : n, (1 : Matrix n n ℝ) x₁ i * η x₁ x) +
          ∑ x₁ : n, X x₁ i * (0 : ℝ)) * (1 : Matrix n n ℝ) x j) = η i j := by
    simp [Matrix.one_apply]
  have hR :
      (∑ x : n,
        ((∑ x₁ : n, (1 : Matrix n n ℝ) x₁ i * (0 : ℝ)) +
          ∑ x₁ : n, X x₁ i * η x₁ x) * X x j) =
        ∑ x : n, (∑ x₁ : n, X x₁ i * η x₁ x) * X x j := by
    simp only [mul_zero, Finset.sum_const_zero, zero_add]
  rw [hL, hR]

/-- Bruhat horizon Weyl reflection `R_{w₀}(Γ) = [[0, Γ], [Γ, 0]]`. -/
def horizonReflection (Γ : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 Γ Γ 0

/-- On the invertible chart overlap, the Weyl reflection sends the graph frame
`[I; X]` to `[X; I]`, which is the graph frame for `X⁻¹` multiplied on the
right by its change-of-frame matrix `X`.  The invertibility hypothesis is
essential: this formula does not identify a chart at a singular horizon point. -/
theorem horizonReflection_one_bruhatFrame_transition (X : Matrix n n ℝ)
    (hX : IsUnit X) :
    horizonReflection (1 : Matrix n n ℝ) * bruhatFrame X =
      bruhatFrame (Ring.inverse X) * X := by
  have hInv : Ring.inverse X * X = 1 := Ring.inverse_mul_cancel X hX
  have hInvEntry (b j : n) :
      (1 : Matrix n n ℝ) b j = ∑ k, Ring.inverse X b k * X k j := by
    simpa [Matrix.mul_apply] using
      (congrArg (fun M : Matrix n n ℝ => M b j) hInv).symm
  ext i j
  cases i with
  | inl a =>
      simp [horizonReflection, bruhatFrame, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply]
  | inr b =>
      simpa [horizonReflection, bruhatFrame, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply] using hInvEntry b j

theorem horizonReflection_sq_one {Γ : Matrix n n ℝ} (hΓ : Γ * Γ = 1) :
    horizonReflection Γ * horizonReflection Γ = 1 := by
  simp only [horizonReflection, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, hΓ]
  exact Matrix.fromBlocks_one

/-- **Correction Fix #6 (Isometry branch):** `R_{w₀}(Γ)` preserves `diag(η, -η)` whenever `Γ`
flips the signature of `η` (`Γᵀ η Γ = -η`). -/
theorem horizonReflection_isometry_of_neg {η Γ : Matrix n n ℝ}
    (hflip : Γᵀ * η * Γ = -η) :
    (horizonReflection Γ)ᵀ * ambientMetric η * horizonReflection Γ = ambientMetric η := by
  have hflip' : Γᵀ * (-η) * Γ = η := by
    calc
      Γᵀ * (-η) * Γ = -(Γᵀ * η * Γ) := by simp
      _ = -(-η) := by rw [hflip]
      _ = η := neg_neg η
  simp only [horizonReflection, ambientMetric, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, hflip, hflip']

/-- **Correction Fix #6 (Anti-isometry branch):** If `Γᵀ η Γ = η`, then `R_{w₀}(Γ)` reverses the
ambient form `diag(η, -η) ↦ -diag(η, -η)`. -/
theorem horizonReflection_antiIsometry_of_pos {η Γ : Matrix n n ℝ}
    (hpres : Γᵀ * η * Γ = η) :
    (horizonReflection Γ)ᵀ * ambientMetric η * horizonReflection Γ = -(ambientMetric η) := by
  have hpres' : Γᵀ * (-η) * Γ = -η := by
    calc
      Γᵀ * (-η) * Γ = -(Γᵀ * η * Γ) := by simp
      _ = -η := by rw [hpres]
  simp only [horizonReflection, ambientMetric, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero,
    Matrix.fromBlocks_neg, neg_zero, hpres, hpres', neg_neg]

/-- Concrete `(5,5)` twin-wave metric `η₅₅ = diag(+I₅, -I₅)` on `Fin 5 ⊕ Fin 5`. -/
def eta55 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Concrete `Pin⁻(5,5)` chirality/sheet reflection `Γ⁽⁵⁾` swapping the `+` and `-` sectors. -/
def gamma55 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks 0 1 1 0

theorem gamma55_sq : gamma55 * gamma55 = 1 := by
  simp only [gamma55, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.mul_one, zero_add, add_zero]
  exact Matrix.fromBlocks_one

theorem gamma55_flips_eta55 : gamma55ᵀ * eta55 * gamma55 = -eta55 := by
  simp [gamma55, eta55, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg]

/-- Concrete `(5,5)` horizon reflection `R_{w₀}(Γ⁽⁵⁾)` is an exact involutive `G`-isometry. -/
theorem horizonReflection_gamma55_isometry :
    (horizonReflection gamma55)ᵀ * ambientMetric eta55 * horizonReflection gamma55 =
      ambientMetric eta55 ∧
    horizonReflection gamma55 * horizonReflection gamma55 = 1 :=
  ⟨horizonReflection_isometry_of_neg gamma55_flips_eta55,
    horizonReflection_sq_one gamma55_sq⟩

/-- **Correction Fix #2 (Schur Berezinian link):** Connects Mathlib's block Schur determinant
`det(fromBlocks A B C D)` to `InfoGeometry.Canonical.Berezinian.ber`. -/
theorem schur_berezinian_eq {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix m m ℝ) (B : Matrix m k ℝ) (C : Matrix k m ℝ) (D : Matrix k k ℝ)
    [Invertible D] (hD : D.det ≠ 0) :
    ber (A - B * D⁻¹ * C).det D.det hD =
      (Matrix.fromBlocks A B C D).det / D.det ^ 2 := by
  have hinv : ⅟D = D⁻¹ := Matrix.inv_eq_right_inv (mul_invOf_self D) |>.symm
  rw [ber, Matrix.det_fromBlocks₂₂ A B C D, hinv, pow_two]
  field_simp [hD]

end BruhatGramAndReflection

/-! ## Section 3: Matrix Riccati Linearization & Split-Signature Horizon Crossing -/

section RiccatiAndBruhatHorizon

/-- Lower-triangular chart-shift matrix `L(X₀) = [[1, 0], [X₀, 1]]` lifting `X₀` to `[1; X₀]`. -/
def chartShiftBlock {n : Type*} [Fintype n] [DecidableEq n] (X₀ : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 1 0 X₀ 1

theorem chartShiftBlock_mul_neg {n : Type*} [Fintype n] [DecidableEq n] (X₀ : Matrix n n ℝ) :
    chartShiftBlock X₀ * chartShiftBlock (-X₀) = 1 := by
  simp only [chartShiftBlock, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, add_neg_cancel]
  exact Matrix.fromBlocks_one

theorem chartShiftBlock_neg_mul {n : Type*} [Fintype n] [DecidableEq n] (X₀ : Matrix n n ℝ) :
    chartShiftBlock (-X₀) * chartShiftBlock X₀ = 1 := by
  simp only [chartShiftBlock, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_add_cancel]
  exact Matrix.fromBlocks_one

theorem chartShiftBlock_bruhatFrame_zero {n : Type*} [Fintype n] [DecidableEq n]
    (X₀ : Matrix n n ℝ) :
    chartShiftBlock X₀ * bruhatFrame (0 : Matrix n n ℝ) = bruhatFrame X₀ := by
  ext i j
  rcases i with a | b <;>
    simp [chartShiftBlock, bruhatFrame, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- **Correction Fix #4 (Noncommutative Riccati Linearization):** If a homogeneous linear curve
`(A, B)` satisfies `(A', B') = (P A + Q B, R A + S B)` and `A t` is a unit, then the Bruhat chart
coordinate `X t = B t * (A t)⁻¹` satisfies the noncommutative matrix Riccati equation
`X' = R + S X - X P - X Q X`, using `OperatorRiccatiLogarithmicDerivative.hasDerivAt_ringInverse_curve`. -/
theorem hasDerivAt_bruhatChart_riccati
    {n : Type*} [Fintype n] [DecidableEq n]
    {A B : ℝ → Matrix n n ℝ} {P Q R S : Matrix n n ℝ} {t : ℝ}
    (hA : HasDerivAt A (P * A t + Q * B t) t)
    (hB : HasDerivAt B (R * A t + S * B t) t)
    (hAu : IsUnit (A t)) :
    HasDerivAt (fun u : ℝ => B u * Ring.inverse (A u))
      (R + S * (B t * Ring.inverse (A t)) - (B t * Ring.inverse (A t)) * P -
        (B t * Ring.inverse (A t)) * Q * (B t * Ring.inverse (A t))) t := by
  have hInv : HasDerivAt (fun u : ℝ => Ring.inverse (A u))
      (-(Ring.inverse (A t) * (P * A t + Q * B t) * Ring.inverse (A t))) t :=
    hasDerivAt_ringInverse_curve hA hAu
  have hProd := hB.mul hInv
  refine hProd.congr_deriv ?_
  have hAA : A t * Ring.inverse (A t) = 1 := Ring.mul_inverse_cancel _ hAu
  calc
    (R * A t + S * B t) * Ring.inverse (A t) +
        B t * -(Ring.inverse (A t) * (P * A t + Q * B t) * Ring.inverse (A t))
      = R * (A t * Ring.inverse (A t)) + S * (B t * Ring.inverse (A t)) -
          B t * Ring.inverse (A t) * P * (A t * Ring.inverse (A t)) -
          (B t * Ring.inverse (A t)) * Q * (B t * Ring.inverse (A t)) := by
        noncomm_ring
    _ = R + S * (B t * Ring.inverse (A t)) - (B t * Ring.inverse (A t)) * P -
          (B t * Ring.inverse (A t)) * Q * (B t * Ring.inverse (A t)) := by
        rw [hAA, mul_one, mul_one]

/-- **Correction Fix #4 (Corrected initial velocity):** Near `t = 0`, any Bruhat linear lift
`A(0) = 1`, `B(0) = X₀`, `A'(0) = P₀ + Q₀ X₀`, `B'(0) = V₀ + (P₀ + Q₀ X₀) ...` with `A'(0) = 0`
and `B'(0) = V₀` gives initial chart velocity `V₀` directly (rescaling `V₀ ↦ Ṽ₀` changes it). -/
theorem homogeneous_lift_initial_velocity
    {n : Type*} [Fintype n] [DecidableEq n]
    {A B : ℝ → Matrix n n ℝ} {X₀ A₀' V₀ : Matrix n n ℝ}
    (hA0 : A 0 = 1) (hB0 : B 0 = X₀)
    (hA : HasDerivAt A A₀' 0) (hB : HasDerivAt B (V₀ + X₀ * A₀') 0) :
    HasDerivAt (fun u : ℝ => B u * Ring.inverse (A u)) V₀ 0 := by
  have hAu : IsUnit (A 0) := by rw [hA0]; exact isUnit_one
  have hInv : HasDerivAt (fun u : ℝ => Ring.inverse (A u))
      (-(Ring.inverse (A 0) * A₀' * Ring.inverse (A 0))) 0 :=
    hasDerivAt_ringInverse_curve hA hAu
  refine (hB.mul hInv).congr_deriv ?_
  rw [hA0, hB0, Ring.inverse_one]
  noncomm_ring

/-! ### Split-Signature 1-Mode Trichotomy & Horizon Patching (`U₀ ↔ U_{w₀}`) -/

/-- Oscillatory mode denominator `A_osc ω τ = cos(ω τ)`. -/
def oscDenom (ω τ : ℝ) : ℝ := Real.cos (ω * τ)

/-- Oscillatory mode numerator `B_osc ω v τ = (v / ω) * sin(ω τ)`. -/
def oscNum (ω v τ : ℝ) : ℝ := (v / ω) * Real.sin (ω * τ)

theorem oscMode_linear_lift (ω v τ : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (oscDenom ω) (-(ω ^ 2 / v) * oscNum ω v τ) τ ∧
    HasDerivAt (oscNum ω v) (v * oscDenom ω τ) τ ∨
    (v = 0 ∧ HasDerivAt (oscDenom ω) (-ω * Real.sin (ω * τ)) τ) := by
  by_cases hv : v = 0
  · right
    refine ⟨hv, ?_⟩
    have hmul : HasDerivAt (fun t : ℝ => ω * t) ω τ := by
      simpa using (hasDerivAt_id τ).const_mul ω
    refine ((Real.hasDerivAt_cos (ω * τ)).comp τ hmul).congr_deriv ?_
    ring
  · left
    have hmul : HasDerivAt (fun t : ℝ => ω * t) ω τ := by
      simpa using (hasDerivAt_id τ).const_mul ω
    constructor
    · refine ((Real.hasDerivAt_cos (ω * τ)).comp τ hmul).congr_deriv ?_
      simp only [oscNum]
      field_simp [hω, hv]
    · refine (((Real.hasDerivAt_sin (ω * τ)).comp τ hmul).const_mul (v / ω)).congr_deriv ?_
      simp only [oscDenom]
      field_simp [hω]

/-- **Correction Fix #5:** Every positive-frequency oscillatory mode vanishes at `τ_* = π / (2 ω)`. -/
theorem oscMode_horizon_zero (ω : ℝ) (hω : ω ≠ 0) :
    oscDenom ω (Real.pi / (2 * ω)) = 0 := by
  have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by
    field_simp [hω]
  simp [oscDenom, harg]

/-- Under the Bruhat reflection `R_{w₀}(Γ)`, at the horizon `τ_* = π / (2 ω)`, the reflected
denominator `A'_osc(τ_*) = Γ * oscNum ω v τ_*` is invertible, `X'_osc(τ_*) = 0`, and its derivative
equals `-ω² / v`. -/
theorem oscMode_reflected_horizon_smooth (ω v Γ : ℝ)
    (hω : 0 < ω) (hv : v ≠ 0) (hΓ : Γ ≠ 0) :
    let τstar := Real.pi / (2 * ω)
    let A' := fun t : ℝ => Γ * oscNum ω v t
    let B' := fun t : ℝ => Γ * oscDenom ω t
    A' τstar = Γ * (v / ω) ∧
    A' τstar ≠ 0 ∧
    B' τstar / A' τstar = 0 ∧
    HasDerivAt (fun t : ℝ => B' t / A' t) (-(ω ^ 2 / v)) τstar := by
  dsimp
  have hωne : ω ≠ 0 := hω.ne'
  have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hωne]
  have hsin : Real.sin (ω * (Real.pi / (2 * ω))) = 1 := by rw [harg, Real.sin_pi_div_two]
  have hcos : Real.cos (ω * (Real.pi / (2 * ω))) = 0 := by rw [harg, Real.cos_pi_div_two]
  have hA'val : Γ * oscNum ω v (Real.pi / (2 * ω)) = Γ * (v / ω) := by
    simp [oscNum, hsin]
  have hA'ne : Γ * oscNum ω v (Real.pi / (2 * ω)) ≠ 0 := by
    rw [hA'val]
    exact mul_ne_zero hΓ (div_ne_zero hv hωne)
  have hB'val : Γ * oscDenom ω (Real.pi / (2 * ω)) = 0 := by
    simp [oscDenom, hcos]
  refine ⟨hA'val, hA'ne, by simp [hB'val], ?_⟩
  have hmul : HasDerivAt (fun t : ℝ => ω * t) ω (Real.pi / (2 * ω)) := by
    simpa using (hasDerivAt_id (Real.pi / (2 * ω))).const_mul ω
  have hdB' : HasDerivAt (fun t : ℝ => Γ * oscDenom ω t) (-Γ * ω) (Real.pi / (2 * ω)) := by
    have hc := ((Real.hasDerivAt_cos (ω * (Real.pi / (2 * ω)))).comp (Real.pi / (2 * ω)) hmul).const_mul Γ
    refine hc.congr_deriv ?_
    rw [hsin]
    ring
  have hdA' : HasDerivAt (fun t : ℝ => Γ * oscNum ω v t) 0 (Real.pi / (2 * ω)) := by
    have hs := (((Real.hasDerivAt_sin (ω * (Real.pi / (2 * ω)))).comp (Real.pi / (2 * ω)) hmul).const_mul (v / ω)).const_mul Γ
    refine hs.congr_deriv ?_
    rw [hcos]
    ring
  refine (hdB'.div hdA' hA'ne).congr_deriv ?_
  rw [hB'val, hA'val]
  field_simp [hωne, hv, hΓ]
  ring

/-- Overlap inversion law on `U₀ ∩ U_{w₀}`: `X'(τ) * X(τ) = 1` whenever both charts are defined. -/
theorem oscMode_overlap_inversion (ω v Γ τ : ℝ)
    (hc : oscDenom ω τ ≠ 0) (hs : oscNum ω v τ ≠ 0) (hΓ : Γ ≠ 0) :
    ((Γ * oscDenom ω τ) / (Γ * oscNum ω v τ)) * (oscNum ω v τ / oscDenom ω τ) = 1 := by
  field_simp [hc, hs, hΓ]

/-- Hyperbolic split-signature branch (`κ > 0`): `A_hyp κ τ = cosh(κ τ)` is strictly positive for
all `τ : ℝ`, so hyperbolic modes never hit a Bruhat horizon. -/
def hypDenom (κ τ : ℝ) : ℝ := Real.cosh (κ * τ)

def hypNum (κ v τ : ℝ) : ℝ := (v / κ) * Real.sinh (κ * τ)

theorem hypMode_denom_pos (κ τ : ℝ) : 0 < hypDenom κ τ :=
  Real.cosh_pos (κ * τ)

theorem hypMode_linear_lift (κ v τ : ℝ) (hκ : κ ≠ 0) :
    HasDerivAt (hypDenom κ) (κ * Real.sinh (κ * τ)) τ ∧
    HasDerivAt (hypNum κ v) (v * hypDenom κ τ) τ := by
  have hmul : HasDerivAt (fun t : ℝ => κ * t) κ τ := by
    simpa using (hasDerivAt_id τ).const_mul κ
  refine ⟨?_, ?_⟩
  · refine ((Real.hasDerivAt_cosh (κ * τ)).comp τ hmul).congr_deriv ?_
    ring
  · refine (((Real.hasDerivAt_sinh (κ * τ)).comp τ hmul).const_mul (v / κ)).congr_deriv ?_
    simp only [hypDenom]
    field_simp [hκ]

/-- Null / nilpotent split-signature branch (`ω = 0`): `A_null τ = 1`, `B_null τ = x₀ + τ v`,
exhibiting linear shear with no finite-time horizon. -/
theorem nullMode_linear_lift (x₀ v τ : ℝ) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 τ ∧
    HasDerivAt (fun t : ℝ => x₀ + t * v) v τ := by
  refine ⟨hasDerivAt_const τ 1, ?_⟩
  have h : HasDerivAt (fun t : ℝ => x₀ + t * v) (0 + 1 * v) τ :=
    (hasDerivAt_const τ x₀).add ((hasDerivAt_id τ).mul_const v)
  exact h.congr_deriv (by ring)

end RiccatiAndBruhatHorizon

/-! ## Section 4: Homogeneous Momentum Map Conservation & Chart-Flip Equivariance -/

section MomentumMap

variable {N k : Type*} [Fintype N] [DecidableEq N] [Fintype k] [DecidableEq k]

/-- Right-`P₀` invariant `G`-orthogonal projector `P(Z) = Z * GZ⁻¹ * Zᵀ * G` on `G/P`. -/
def gramProjector (G : Matrix N N ℝ) (Z : Matrix N k ℝ) (GZinv : Matrix k k ℝ) :
    Matrix N N ℝ :=
  Z * GZinv * Zᵀ * G

/-- Homogeneous momentum map pairing `μ_Y(Z) = Tr(Y * P(Z))`. -/
def momentumPairing (G : Matrix N N ℝ) (Z : Matrix N k ℝ) (GZinv : Matrix k k ℝ)
    (Y : Matrix N N ℝ) : ℝ :=
  Matrix.trace (Y * gramProjector G Z GZinv)

/-- `P(Z)` is an idempotent projector whenever `GZinv` is a left inverse of `Zᵀ * G * Z`. -/
theorem gramProjector_idem (G : Matrix N N ℝ) (Z : Matrix N k ℝ) (GZinv : Matrix k k ℝ)
    (hinv : GZinv * (Zᵀ * G * Z) = 1) :
    gramProjector G Z GZinv * gramProjector G Z GZinv = gramProjector G Z GZinv := by
  unfold gramProjector
  calc
    (Z * GZinv * Zᵀ * G) * (Z * GZinv * Zᵀ * G)
      = Z * (GZinv * (Zᵀ * G * Z)) * GZinv * Zᵀ * G := by
        simp only [Matrix.mul_assoc]
    _ = Z * (1 : Matrix k k ℝ) * GZinv * Zᵀ * G := by rw [hinv]
    _ = Z * GZinv * Zᵀ * G := by rw [Matrix.mul_one]

/-- **Right `P₀`-Gauge Invariance:** Right multiplication `Z ↦ Z * h` leaves `gramProjector`
unchanged, proving descent to `M = G/P`. -/
theorem gramProjector_right_gauge_inv (G : Matrix N N ℝ) (Z : Matrix N k ℝ)
    (GZinv h hInv : Matrix k k ℝ)
    (hh1 : h * hInv = 1) (hh2 : hInvᵀ * hᵀ = 1) :
    gramProjector G (Z * h) (hInv * GZinv * hInvᵀ) = gramProjector G Z GZinv := by
  unfold gramProjector
  rw [Matrix.transpose_mul]
  calc
    (Z * h) * (hInv * GZinv * hInvᵀ) * (hᵀ * Zᵀ) * G
      = Z * (h * hInv) * GZinv * (hInvᵀ * hᵀ) * Zᵀ * G := by
        simp only [Matrix.mul_assoc]
    _ = Z * (1 : Matrix k k ℝ) * GZinv * (1 : Matrix k k ℝ) * Zᵀ * G := by rw [hh1, hh2]
    _ = Z * GZinv * Zᵀ * G := by simp only [Matrix.mul_one]

/-- **Chart-Flip Equivariance Across `U₀ ∩ U_{w₀}`:** Any invertible `G`-isometry `R` conjugates
the projector and preserves the Noether pairing `μ_Y(Z)`. -/
theorem momentumPairing_isometry_equivariant (G : Matrix N N ℝ) (Z : Matrix N k ℝ)
    (GZinv : Matrix k k ℝ) (R RInv Y : Matrix N N ℝ)
    (hIso : Rᵀ * G * R = G) (hR1 : R * RInv = 1) (hR2 : RInv * R = 1) :
    gramProjector G (R * Z) GZinv = R * gramProjector G Z GZinv * RInv ∧
    momentumPairing G (R * Z) GZinv (R * Y * RInv) = momentumPairing G Z GZinv Y := by
  have hProj : gramProjector G (R * Z) GZinv = R * gramProjector G Z GZinv * RInv := by
    unfold gramProjector
    rw [Matrix.transpose_mul]
    calc
      (R * Z) * GZinv * (Zᵀ * Rᵀ) * G
        = (R * Z) * GZinv * (Zᵀ * Rᵀ) * (G * 1) := by rw [Matrix.mul_one]
      _ = (R * Z) * GZinv * (Zᵀ * Rᵀ) * (G * (R * RInv)) := by rw [hR1]
      _ = R * Z * GZinv * Zᵀ * (Rᵀ * G * R) * RInv := by
        simp only [Matrix.mul_assoc]
      _ = R * (Z * GZinv * Zᵀ * G) * RInv := by
        rw [hIso]
        simp only [Matrix.mul_assoc]
  refine ⟨hProj, ?_⟩
  unfold momentumPairing
  rw [hProj]
  have hinner :
      (R * Y * RInv) * (R * gramProjector G Z GZinv * RInv) =
        R * (Y * gramProjector G Z GZinv) * RInv := by
    calc
      (R * Y * RInv) * (R * gramProjector G Z GZinv * RInv)
        = R * Y * (RInv * R) * gramProjector G Z GZinv * RInv := by
          simp only [Matrix.mul_assoc]
      _ = R * Y * 1 * gramProjector G Z GZinv * RInv := by rw [hR2]
      _ = R * (Y * gramProjector G Z GZinv) * RInv := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hinner, Matrix.trace_mul_cycle R (Y * gramProjector G Z GZinv) RInv, hR2, Matrix.one_mul]

/-- If `Hᵀ * G + G * H = 0`, then `exp(τ H)` is an exact `G`-isometry for every `τ : ℝ`. -/
theorem exp_preserves_metric_of_skew (G H : Matrix N N ℝ)
    (hskew : Hᵀ * G + G * H = 0) (τ : ℝ) :
    (NormedSpace.exp (τ • H))ᵀ * G * NormedSpace.exp (τ • H) = G := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Hᵀ) * G * NormedSpace.exp (s • H)) 0 t := by
    intro t
    have hET := hasDerivAt_exp_smul_const (𝔸 := Matrix N N ℝ) (𝕂 := ℝ) Hᵀ t
    have hE := hasDerivAt_exp_smul_const' (𝔸 := Matrix N N ℝ) (𝕂 := ℝ) H t
    have hprod := (hET.mul_const G).mul hE
    refine hprod.congr_deriv ?_
    calc
      NormedSpace.exp (t • Hᵀ) * Hᵀ * G * NormedSpace.exp (t • H) +
          NormedSpace.exp (t • Hᵀ) * G * (H * NormedSpace.exp (t • H))
        = NormedSpace.exp (t • Hᵀ) * (Hᵀ * G + G * H) * NormedSpace.exp (t • H) := by
          noncomm_ring
      _ = NormedSpace.exp (t • Hᵀ) * 0 * NormedSpace.exp (t • H) := by rw [hskew]
      _ = 0 := by simp
  have hconst := is_const_of_deriv_eq_zero
    (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) τ 0
  have hF0 : NormedSpace.exp ((0 : ℝ) • Hᵀ) * G * NormedSpace.exp ((0 : ℝ) • H) = G := by
    simp [zero_smul, NormedSpace.exp_zero]
  have hExpT : (NormedSpace.exp (τ • H))ᵀ = NormedSpace.exp (τ • Hᵀ) := by
    rw [← Matrix.exp_transpose (τ • H), Matrix.transpose_smul]
  rw [hExpT]
  exact hconst.trans hF0

/-- **All-Time Noether Conservation Across Horizons:** For `Z(τ) = exp(τ • H) * Z₀` with
`Hᵀ * G + G * H = 0`, the Noether charge `μ_H(Z(τ))` is constant for all `τ : ℝ`. -/
theorem momentumPairing_conserved_along_flow (G H : Matrix N N ℝ)
    (Z₀ : Matrix N k ℝ) (GZinv : Matrix k k ℝ)
    (hskew : Hᵀ * G + G * H = 0) (τ : ℝ) :
    momentumPairing G (NormedSpace.exp (τ • H) * Z₀) GZinv H =
      momentumPairing G Z₀ GZinv H := by
  let E := NormedSpace.exp (τ • H)
  let EInv := NormedSpace.exp (-(τ • H))
  have hIso : Eᵀ * G * E = G := exp_preserves_metric_of_skew G H hskew τ
  have h1 : E * EInv = 1 := by
    have hcomm : Commute (τ • H) (-(τ • H)) := (Commute.refl (τ • H)).neg_right
    change NormedSpace.exp (τ • H) * NormedSpace.exp (-(τ • H)) = 1
    rw [← Matrix.exp_add_of_commute (τ • H) (-(τ • H)) hcomm, add_neg_cancel, NormedSpace.exp_zero]
  have h2 : EInv * E = 1 := by
    have hcomm : Commute (-(τ • H)) (τ • H) := (Commute.refl (τ • H)).neg_left
    change NormedSpace.exp (-(τ • H)) * NormedSpace.exp (τ • H) = 1
    rw [← Matrix.exp_add_of_commute (-(τ • H)) (τ • H) hcomm, neg_add_cancel, NormedSpace.exp_zero]
  have hcommH : NormedSpace.exp (τ • H) * H = H * NormedSpace.exp (τ • H) :=
    @Commute.exp_left (Matrix N N ℝ) _ _ _ _ _ _ ((Commute.refl H).smul_left τ)
  have hconjH : E * H * EInv = H := by
    calc
      E * H * EInv = (H * E) * EInv := by rw [show E * H = H * E from hcommH]
      _ = H * (E * EInv) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [h1, Matrix.mul_one]
  have hEq := (momentumPairing_isometry_equivariant G Z₀ GZinv E EInv H hIso h1 h2).2
  simpa [hconjH] using hEq

end MomentumMap

/-! ## Section 5: Jacobi Geodesic Deviation & Split-Signature Lyapunov Trichotomy -/

section JacobiDeviation

/-- Compact-sector Jacobi deviation solution `c₁ cos(ω τ) + c₂ sin(ω τ)`. -/
def jacobiCompact (c₁ c₂ ω τ : ℝ) : ℝ :=
  c₁ * Real.cos (ω * τ) + c₂ * Real.sin (ω * τ)

/-- Hyperbolic-sector Jacobi deviation solution `c₁ exp(κ τ) + c₂ exp(-κ τ)`. -/
def jacobiHyperbolic (c₁ c₂ κ τ : ℝ) : ℝ :=
  c₁ * Real.exp (κ * τ) + c₂ * Real.exp (-κ * τ)

/-- Null-sector Jacobi deviation solution `c₁ + c₂ τ`. -/
def jacobiNull (c₁ c₂ τ : ℝ) : ℝ :=
  c₁ + c₂ * τ

/-- Compact sector satisfies `J'' + ω² J = 0` at every `τ : ℝ`. -/
theorem jacobiCompact_ode (c₁ c₂ ω τ : ℝ) :
    HasDerivAt (fun t : ℝ => jacobiCompact c₁ c₂ ω t)
      (c₂ * ω * Real.cos (ω * τ) - c₁ * ω * Real.sin (ω * τ)) τ ∧
    HasDerivAt (fun t : ℝ => c₂ * ω * Real.cos (ω * t) - c₁ * ω * Real.sin (ω * t))
      (-(ω ^ 2 * jacobiCompact c₁ c₂ ω τ)) τ := by
  have h1 : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => jacobiCompact c₁ c₂ ω s)
        (c₂ * ω * Real.cos (ω * t) - c₁ * ω * Real.sin (ω * t)) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hc := ((Real.hasDerivAt_cos (ω * t)).comp t hmul).const_mul c₁
    have hs := ((Real.hasDerivAt_sin (ω * t)).comp t hmul).const_mul c₂
    refine (hc.add hs).congr_deriv ?_
    ring
  refine ⟨h1 τ, ?_⟩
  have hmul : HasDerivAt (fun s : ℝ => ω * s) ω τ := by
    simpa using (hasDerivAt_id τ).const_mul ω
  have hA := ((Real.hasDerivAt_cos (ω * τ)).comp τ hmul).const_mul (c₂ * ω)
  have hB := ((Real.hasDerivAt_sin (ω * τ)).comp τ hmul).const_mul (c₁ * ω)
  refine (hA.sub hB).congr_deriv ?_
  simp only [jacobiCompact]
  ring

/-- Compact sector stays uniformly bounded (`|J_comp| ≤ |c₁| + |c₂|`, zero Lyapunov exponent). -/
theorem jacobiCompact_bound (c₁ c₂ ω τ : ℝ) :
    |jacobiCompact c₁ c₂ ω τ| ≤ |c₁| + |c₂| := by
  have hcos : |c₁ * Real.cos (ω * τ)| ≤ |c₁| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c₁) (Real.abs_cos_le_one _)
  have hsin : |c₂ * Real.sin (ω * τ)| ≤ |c₂| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c₂) (Real.abs_sin_le_one _)
  calc
    |jacobiCompact c₁ c₂ ω τ|
      ≤ |c₁ * Real.cos (ω * τ)| + |c₂ * Real.sin (ω * τ)| := abs_add_le _ _
    _ ≤ |c₁| + |c₂| := add_le_add hcos hsin

/-- Hyperbolic sector satisfies `J'' - κ² J = 0` at every `τ : ℝ`. -/
theorem jacobiHyperbolic_ode (c₁ c₂ κ τ : ℝ) :
    HasDerivAt (fun t : ℝ => jacobiHyperbolic c₁ c₂ κ t)
      (c₁ * κ * Real.exp (κ * τ) - c₂ * κ * Real.exp (-κ * τ)) τ ∧
    HasDerivAt (fun t : ℝ => c₁ * κ * Real.exp (κ * t) - c₂ * κ * Real.exp (-κ * t))
      (κ ^ 2 * jacobiHyperbolic c₁ c₂ κ τ) τ := by
  have hmul1 : HasDerivAt (fun s : ℝ => κ * s) κ τ := by
    simpa using (hasDerivAt_id τ).const_mul κ
  have hmul2 : HasDerivAt (fun s : ℝ => -κ * s) (-κ) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-κ)
  refine ⟨?_, ?_⟩
  · have hA := ((Real.hasDerivAt_exp (κ * τ)).comp τ hmul1).const_mul c₁
    have hB := ((Real.hasDerivAt_exp (-κ * τ)).comp τ hmul2).const_mul c₂
    refine (hA.add hB).congr_deriv ?_
    simp only [neg_mul]
    ring
  · have hA := ((Real.hasDerivAt_exp (κ * τ)).comp τ hmul1).const_mul (c₁ * κ)
    have hB := ((Real.hasDerivAt_exp (-κ * τ)).comp τ hmul2).const_mul (c₂ * κ)
    refine (hA.sub hB).congr_deriv ?_
    simp only [jacobiHyperbolic, neg_mul]
    ring

/-- Hyperbolic Lyapunov lower bound: for `c₁ > 0, c₂ ≥ 0, τ > 0`, `(ln J_hyp τ) / τ ≥ κ + ln c₁ / τ`. -/
theorem jacobiHyperbolic_lyapunov_lower {c₁ c₂ κ τ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hτ : 0 < τ) :
    κ + Real.log c₁ / τ ≤ Real.log (jacobiHyperbolic c₁ c₂ κ τ) / τ := by
  have hterm : c₁ * Real.exp (κ * τ) ≤ jacobiHyperbolic c₁ c₂ κ τ := by
    unfold jacobiHyperbolic
    linarith [mul_nonneg hc₂ (Real.exp_pos (-κ * τ)).le]
  have hpos1 : 0 < c₁ * Real.exp (κ * τ) := mul_pos hc₁ (Real.exp_pos _)
  have hlog : Real.log (c₁ * Real.exp (κ * τ)) ≤ Real.log (jacobiHyperbolic c₁ c₂ κ τ) :=
    Real.log_le_log hpos1 hterm
  have hsplit : Real.log (c₁ * Real.exp (κ * τ)) = Real.log c₁ + κ * τ := by
    rw [Real.log_mul hc₁.ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [hsplit] at hlog
  have hdiv : (Real.log c₁ + κ * τ) / τ ≤ Real.log (jacobiHyperbolic c₁ c₂ κ τ) / τ :=
    div_le_div_of_nonneg_right hlog hτ.le
  have hEq : (Real.log c₁ + κ * τ) / τ = κ + Real.log c₁ / τ := by
    field_simp [hτ.ne']
    ring
  rwa [hEq] at hdiv

/-- Hyperbolic Lyapunov upper bound: for `c₁ > 0, c₂ ≥ 0, κ ≥ 0, τ > 0`,
`(ln J_hyp τ) / τ ≤ κ + ln(c₁ + c₂) / τ`. -/
theorem jacobiHyperbolic_lyapunov_upper {c₁ c₂ κ τ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hκ : 0 ≤ κ) (hτ : 0 < τ) :
    Real.log (jacobiHyperbolic c₁ c₂ κ τ) / τ ≤ κ + Real.log (c₁ + c₂) / τ := by
  have hexp : Real.exp (-κ * τ) ≤ Real.exp (κ * τ) := by
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ κ * τ := mul_nonneg hκ hτ.le
    linarith
  have hJ : jacobiHyperbolic c₁ c₂ κ τ ≤ (c₁ + c₂) * Real.exp (κ * τ) := by
    unfold jacobiHyperbolic
    calc
      c₁ * Real.exp (κ * τ) + c₂ * Real.exp (-κ * τ)
        ≤ c₁ * Real.exp (κ * τ) + c₂ * Real.exp (κ * τ) := by
          linarith [mul_le_mul_of_nonneg_left hexp hc₂]
      _ = (c₁ + c₂) * Real.exp (κ * τ) := by ring
  have hJpos : 0 < jacobiHyperbolic c₁ c₂ κ τ := by
    unfold jacobiHyperbolic
    linarith [mul_pos hc₁ (Real.exp_pos (κ * τ)), mul_nonneg hc₂ (Real.exp_pos (-κ * τ)).le]
  have hc12 : 0 < c₁ + c₂ := by linarith
  have hlog : Real.log (jacobiHyperbolic c₁ c₂ κ τ) ≤ Real.log ((c₁ + c₂) * Real.exp (κ * τ)) :=
    Real.log_le_log hJpos hJ
  have hsplit : Real.log ((c₁ + c₂) * Real.exp (κ * τ)) = Real.log (c₁ + c₂) + κ * τ := by
    rw [Real.log_mul hc12.ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [hsplit] at hlog
  have hdiv : Real.log (jacobiHyperbolic c₁ c₂ κ τ) / τ ≤ (Real.log (c₁ + c₂) + κ * τ) / τ :=
    div_le_div_of_nonneg_right hlog hτ.le
  have hEq : (Real.log (c₁ + c₂) + κ * τ) / τ = κ + Real.log (c₁ + c₂) / τ := by
    field_simp [hτ.ne']
    ring
  rwa [hEq] at hdiv

/-- Null-sector Jacobi deviation satisfies `J'' = 0` at every `τ : ℝ`. -/
theorem jacobiNull_ode (c₁ c₂ τ : ℝ) :
    HasDerivAt (fun t : ℝ => jacobiNull c₁ c₂ t) c₂ τ ∧
    HasDerivAt (fun _ : ℝ => c₂) 0 τ := by
  refine ⟨?_, hasDerivAt_const τ c₂⟩
  have h : HasDerivAt (fun t : ℝ => jacobiNull c₁ c₂ t) (0 + c₂ * 1) τ :=
    (hasDerivAt_const τ c₁).add ((hasDerivAt_id τ).const_mul c₂)
  exact h.congr_deriv (by ring)

end JacobiDeviation

end InfoGeometry.SuperGrassmannian.ParaKahlerBruhatHorizonBridge

end noncomputable section
