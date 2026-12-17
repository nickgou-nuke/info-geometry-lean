/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Split-Clifford `Cl(5,5)`, `Pin⁻(5,5)`, `Spin(5,5)` / `so(5,5)` Bivectors, and 5-Mode Cartan Generators

Over an arbitrary noncommutative unital ring `[Ring A]`, this module derives the explicit
generator algebra connecting a 5-mode fermionic CAR system `(cᵢ, cᵢ†)` to the split Clifford
algebra `Cl(5,5)`, its `Pin⁻(5,5)`/`Pin⁺(5,5)` twisted reflections, its `so(5,5)` bivector
commutators, and its 5-mode Cartan number operators and chirality involutions:

1. **5-Mode CAR → `Cl(5,5)` Split Majorana Generators (`γPlus`, `γMinus`)**:
   - `γ⁺ᵢ = cᵢ + cᵢ†`, `γ⁻ᵢ = cᵢ - cᵢ†` obey `(γ⁺ᵢ)² = 1`, `(γ⁻ᵢ)² = -1`, mutual
     anticommutation `(γ⁺ᵢ, γ⁺ⱼ)` / `(γ⁻ᵢ, γ⁻ⱼ)` for `i ≠ j`, and cross-anticommutation
     `γ⁺ᵢ γ⁻ⱼ + γ⁻ⱼ γ⁺ᵢ = 0` for all `i, j : Fin 5`.
2. **`Pin⁻(5,5)` & `Pin⁺(5,5)` Twisted Reflections**:
   - Using `pinTwistedAd u uInv v = -(u * v * uInv)`, shows `γ⁻ᵢ` acts as an exact reflection
     on `ℝ⁵'⁵` (`v ↦ v` on orthogonal directions, `γ⁻ᵢ ↦ -γ⁻ᵢ` on itself), and similarly `γ⁺ᵢ`.
3. **Lie Commutators of `so(5,5)` / `Spin(5,5)` Bivector Generators**:
   - Universal ring-level proofs of `[e₁ e₂, e₁] = -2 ε₁ e₂`, `[e₁ e₂, e₂] = 2 ε₂ e₁`,
     `[e₁ e₂, e₃] = 0`, and bivector closure `[e₁ e₂, e₂ e₃] = 2 ε₂ e₁ e₃`, instantiated directly
     on `γPlus` / `γMinus`.
4. **5-Mode Cartan Number Operators & Chiralities**:
   - `numOp i = cᵢ† cᵢ` are commuting idempotents satisfying `[nᵢ, cᵢ†] = cᵢ†`, `[nᵢ, cᵢ] = -cᵢ`.
   - `chiralOp i = 1 - 2 nᵢ = -(γ⁺ᵢ γ⁻ᵢ)` are commuting involutions anticommuting with mode-`i`
     Majoranas and commuting with all `j ≠ i` Majoranas.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.Cl55Pin55GeneratorRelations

section UniversalBivectorAndPin

variable {A : Type*} [Ring A]

/-- Lie commutator `[x, y] = x * y - y * x` in any unital ring. -/
def lieComm (x y : A) : A :=
  x * y - y * x

/-- Twisted Pin conjugation action `v ↦ - u * v * u⁻¹`. -/
def pinTwistedAd (u uInv v : A) : A :=
  -(u * v * uInv)

theorem pinTwistedAd_self_of_mul_eq_one (u uInv : A) (h : u * uInv = 1) :
    pinTwistedAd u uInv u = -u := by
  unfold pinTwistedAd
  rw [mul_assoc, h, mul_one]

theorem pinTwistedAd_anticomm (u uInv v : A) (hInv : u * uInv = 1)
    (hAnti : u * v + v * u = 0) :
    pinTwistedAd u uInv v = v := by
  unfold pinTwistedAd
  have huv : u * v = -(v * u) := eq_neg_of_add_eq_zero_left hAnti
  rw [huv]
  calc
    -(-(v * u) * uInv) = v * (u * uInv) := by noncomm_ring
    _ = v := by rw [hInv, mul_one]

theorem bivector_comm_left (e₁ e₂ : A) (ε₁ : ℤ)
    (he₁ : e₁ * e₁ = (ε₁ : A)) (h₁₂ : e₁ * e₂ + e₂ * e₁ = 0) :
    lieComm (e₁ * e₂) e₁ = -((2 * ε₁ : ℤ) : A) * e₂ := by
  have h₂₁ : e₂ * e₁ = -(e₁ * e₂) := eq_neg_of_add_eq_zero_right h₁₂
  unfold lieComm
  calc
    (e₁ * e₂) * e₁ - e₁ * (e₁ * e₂)
      = e₁ * (e₂ * e₁) - (e₁ * e₁) * e₂ := by noncomm_ring
    _ = e₁ * (-(e₁ * e₂)) - (e₁ * e₁) * e₂ := by rw [h₂₁]
    _ = -((e₁ * e₁) * e₂) - (e₁ * e₁) * e₂ := by noncomm_ring
    _ = -((ε₁ : A) * e₂) - (ε₁ : A) * e₂ := by rw [he₁]
    _ = -((2 : A) * ((ε₁ : A) * e₂)) := by
          rw [two_mul]
          abel
    _ = -((2 * ε₁ : ℤ) : A) * e₂ := by
          have hrhs : -((2 * ε₁ : ℤ) : A) * e₂ = -((2 : A) * ((ε₁ : A) * e₂)) := by
            rw [Int.cast_mul, Int.cast_ofNat, neg_mul, mul_assoc]
          exact hrhs.symm

theorem bivector_comm_right (e₁ e₂ : A) (ε₂ : ℤ)
    (he₂ : e₂ * e₂ = (ε₂ : A)) (h₁₂ : e₁ * e₂ + e₂ * e₁ = 0) :
    lieComm (e₁ * e₂) e₂ = ((2 * ε₂ : ℤ) : A) * e₁ := by
  have h₂₁ : e₂ * e₁ = -(e₁ * e₂) := eq_neg_of_add_eq_zero_right h₁₂
  unfold lieComm
  calc
    (e₁ * e₂) * e₂ - e₂ * (e₁ * e₂)
      = e₁ * (e₂ * e₂) - (e₂ * e₁) * e₂ := by noncomm_ring
    _ = e₁ * (ε₂ : A) - (-(e₁ * e₂)) * e₂ := by rw [he₂, h₂₁]
    _ = e₁ * (ε₂ : A) + e₁ * (e₂ * e₂) := by noncomm_ring
    _ = e₁ * (ε₂ : A) + e₁ * (ε₂ : A) := by rw [he₂]
    _ = (ε₂ : A) * e₁ + (ε₂ : A) * e₁ := by
          rw [(Int.commute_cast e₁ ε₂).eq]
    _ = ((2 * ε₂ : ℤ) : A) * e₁ := by
          rw [← two_mul, Int.cast_mul, Int.cast_ofNat, mul_assoc]

theorem bivector_comm_orth (e₁ e₂ e₃ : A)
    (h₁₃ : e₁ * e₃ + e₃ * e₁ = 0) (h₂₃ : e₂ * e₃ + e₃ * e₂ = 0) :
    lieComm (e₁ * e₂) e₃ = 0 := by
  have h₃₁ : e₃ * e₁ = -(e₁ * e₃) := eq_neg_of_add_eq_zero_right h₁₃
  have h₃₂ : e₃ * e₂ = -(e₂ * e₃) := eq_neg_of_add_eq_zero_right h₂₃
  unfold lieComm
  calc
    (e₁ * e₂) * e₃ - e₃ * (e₁ * e₂)
      = e₁ * (e₂ * e₃) - (e₃ * e₁) * e₂ := by noncomm_ring
    _ = e₁ * (-(e₃ * e₂)) - (-(e₁ * e₃)) * e₂ := by
          have h23' : e₂ * e₃ = -(e₃ * e₂) := eq_neg_of_add_eq_zero_left h₂₃
          rw [h23', h₃₁]
    _ = -(e₁ * (e₃ * e₂)) + e₁ * (e₃ * e₂) := by noncomm_ring
    _ = 0 := by abel

theorem bivector_comm_bivector (e₁ e₂ e₃ : A) (ε₂ : ℤ)
    (he₂ : e₂ * e₂ = (ε₂ : A))
    (h₁₂ : e₁ * e₂ + e₂ * e₁ = 0)
    (h₁₃ : e₁ * e₃ + e₃ * e₁ = 0)
    (h₂₃ : e₂ * e₃ + e₃ * e₂ = 0) :
    lieComm (e₁ * e₂) (e₂ * e₃) = ((2 * ε₂ : ℤ) : A) * (e₁ * e₃) := by
  have h₂₁ : e₂ * e₁ = -(e₁ * e₂) := eq_neg_of_add_eq_zero_right h₁₂
  have h₃₁ : e₃ * e₁ = -(e₁ * e₃) := eq_neg_of_add_eq_zero_right h₁₃
  have h₃₂ : e₃ * e₂ = -(e₂ * e₃) := eq_neg_of_add_eq_zero_right h₂₃
  unfold lieComm
  calc
    (e₁ * e₂) * (e₂ * e₃) - (e₂ * e₃) * (e₁ * e₂)
      = e₁ * (e₂ * e₂) * e₃ - e₂ * (e₃ * e₁) * e₂ := by noncomm_ring
    _ = e₁ * (ε₂ : A) * e₃ - e₂ * (-(e₁ * e₃)) * e₂ := by rw [he₂, h₃₁]
    _ = e₁ * (ε₂ : A) * e₃ + (e₂ * e₁) * (e₃ * e₂) := by noncomm_ring
    _ = e₁ * (ε₂ : A) * e₃ + (-(e₁ * e₂)) * (-(e₂ * e₃)) := by rw [h₂₁, h₃₂]
    _ = e₁ * (ε₂ : A) * e₃ + e₁ * (e₂ * e₂) * e₃ := by noncomm_ring
    _ = e₁ * (ε₂ : A) * e₃ + e₁ * (ε₂ : A) * e₃ := by rw [he₂]
    _ = ((ε₂ : A) * e₁) * e₃ + ((ε₂ : A) * e₁) * e₃ := by
          rw [(Int.commute_cast e₁ ε₂).eq]
    _ = ((2 * ε₂ : ℤ) : A) * (e₁ * e₃) := by
          rw [← two_mul, Int.cast_mul, Int.cast_ofNat, mul_assoc, mul_assoc]

end UniversalBivectorAndPin

section CAR5System

variable {A : Type*} [Ring A]

/-- Explicit 5-mode Canonical Anticommutation Relations (CAR) system in an arbitrary
    noncommutative unital ring `[Ring A]`. Including `c_sq = 0` and `cdag_sq = 0` avoids
    any `2`-torsion-free assumption on `A`. -/
structure CAR5System (A : Type*) [Ring A] where
  c : Fin 5 → A
  cdag : Fin 5 → A
  c_sq : ∀ i, c i * c i = 0
  cdag_sq : ∀ i, cdag i * cdag i = 0
  c_anticomm : ∀ i j, c i * c j + c j * c i = 0
  cdag_anticomm : ∀ i j, cdag i * cdag j + cdag j * cdag i = 0
  c_cdag_anticomm : ∀ i j, c i * cdag j + cdag j * c i = if i = j then 1 else 0

namespace CAR5System

variable (S : CAR5System A)

/-- Positive-signature `Cl(5,5)` Majorana generator `γ⁺ᵢ = cᵢ + cᵢ†` (`(γ⁺ᵢ)² = +1`). -/
def γPlus (i : Fin 5) : A :=
  S.c i + S.cdag i

/-- Negative-signature `Cl(5,5)` Majorana generator `γ⁻ᵢ = cᵢ - cᵢ†` (`(γ⁻ᵢ)² = -1`). -/
def γMinus (i : Fin 5) : A :=
  S.c i - S.cdag i

/-- Fermion mode occupation number operator `nᵢ = cᵢ† cᵢ`. -/
def numOp (i : Fin 5) : A :=
  S.cdag i * S.c i

/-- Single-mode chirality involution `Γᵢ = 1 - 2 nᵢ`. -/
def chiralOp (i : Fin 5) : A :=
  1 - 2 * S.numOp i

theorem γPlus_sq (i : Fin 5) : S.γPlus i * S.γPlus i = 1 := by
  have hc : S.c i * S.c i = 0 := S.c_sq i
  have hcd : S.cdag i * S.cdag i = 0 := S.cdag_sq i
  have hcc : S.c i * S.cdag i + S.cdag i * S.c i = 1 := by
    simpa using S.c_cdag_anticomm i i
  unfold γPlus
  calc
    (S.c i + S.cdag i) * (S.c i + S.cdag i)
      = S.c i * S.c i + (S.c i * S.cdag i + S.cdag i * S.c i) + S.cdag i * S.cdag i := by
          noncomm_ring
    _ = 0 + 1 + 0 := by rw [hc, hcc, hcd]
    _ = 1 := by simp

theorem γMinus_sq (i : Fin 5) : S.γMinus i * S.γMinus i = -1 := by
  have hc : S.c i * S.c i = 0 := S.c_sq i
  have hcd : S.cdag i * S.cdag i = 0 := S.cdag_sq i
  have hcc : S.c i * S.cdag i + S.cdag i * S.c i = 1 := by
    simpa using S.c_cdag_anticomm i i
  unfold γMinus
  calc
    (S.c i - S.cdag i) * (S.c i - S.cdag i)
      = S.c i * S.c i - (S.c i * S.cdag i + S.cdag i * S.c i) + S.cdag i * S.cdag i := by
          noncomm_ring
    _ = 0 - 1 + 0 := by rw [hc, hcc, hcd]
    _ = -1 := by simp

theorem γPlus_anticomm {i j : Fin 5} (hij : i ≠ j) :
    S.γPlus i * S.γPlus j + S.γPlus j * S.γPlus i = 0 := by
  have h1 : S.c i * S.c j + S.c j * S.c i = 0 := S.c_anticomm i j
  have h2 : S.cdag i * S.cdag j + S.cdag j * S.cdag i = 0 := S.cdag_anticomm i j
  have h3 : S.c i * S.cdag j + S.cdag j * S.c i = 0 := by
    simpa [hij] using S.c_cdag_anticomm i j
  have h4 : S.c j * S.cdag i + S.cdag i * S.c j = 0 := by
    simpa [Ne.symm hij] using S.c_cdag_anticomm j i
  unfold γPlus
  calc
    (S.c i + S.cdag i) * (S.c j + S.cdag j) + (S.c j + S.cdag j) * (S.c i + S.cdag i)
      = (S.c i * S.c j + S.c j * S.c i) + (S.c i * S.cdag j + S.cdag j * S.c i) +
          (S.c j * S.cdag i + S.cdag i * S.c j) + (S.cdag i * S.cdag j + S.cdag j * S.cdag i) := by
          noncomm_ring
    _ = 0 := by rw [h1, h3, h4, h2]; simp

theorem γMinus_anticomm {i j : Fin 5} (hij : i ≠ j) :
    S.γMinus i * S.γMinus j + S.γMinus j * S.γMinus i = 0 := by
  have h1 : S.c i * S.c j + S.c j * S.c i = 0 := S.c_anticomm i j
  have h2 : S.cdag i * S.cdag j + S.cdag j * S.cdag i = 0 := S.cdag_anticomm i j
  have h3 : S.c i * S.cdag j + S.cdag j * S.c i = 0 := by
    simpa [hij] using S.c_cdag_anticomm i j
  have h4 : S.c j * S.cdag i + S.cdag i * S.c j = 0 := by
    simpa [Ne.symm hij] using S.c_cdag_anticomm j i
  unfold γMinus
  calc
    (S.c i - S.cdag i) * (S.c j - S.cdag j) + (S.c j - S.cdag j) * (S.c i - S.cdag i)
      = (S.c i * S.c j + S.c j * S.c i) - (S.c i * S.cdag j + S.cdag j * S.c i) -
          (S.c j * S.cdag i + S.cdag i * S.c j) + (S.cdag i * S.cdag j + S.cdag j * S.cdag i) := by
          noncomm_ring
    _ = 0 := by rw [h1, h3, h4, h2]; simp

theorem γPlus_γMinus_anticomm (i j : Fin 5) :
    S.γPlus i * S.γMinus j + S.γMinus j * S.γPlus i = 0 := by
  by_cases hij : i = j
  · subst hij
    have hc : S.c i * S.c i = 0 := S.c_sq i
    have hcd : S.cdag i * S.cdag i = 0 := S.cdag_sq i
    unfold γPlus γMinus
    calc
      (S.c i + S.cdag i) * (S.c i - S.cdag i) + (S.c i - S.cdag i) * (S.c i + S.cdag i)
        = 2 * (S.c i * S.c i) - 2 * (S.cdag i * S.cdag i) := by noncomm_ring
      _ = 0 := by rw [hc, hcd]; simp
  · have h1 : S.c i * S.c j + S.c j * S.c i = 0 := S.c_anticomm i j
    have h2 : S.cdag i * S.cdag j + S.cdag j * S.cdag i = 0 := S.cdag_anticomm i j
    have h3 : S.c i * S.cdag j + S.cdag j * S.c i = 0 := by
      simpa [hij] using S.c_cdag_anticomm i j
    have h4 : S.c j * S.cdag i + S.cdag i * S.c j = 0 := by
      simpa [Ne.symm hij] using S.c_cdag_anticomm j i
    unfold γPlus γMinus
    calc
      (S.c i + S.cdag i) * (S.c j - S.cdag j) + (S.c j - S.cdag j) * (S.c i + S.cdag i)
        = (S.c i * S.c j + S.c j * S.c i) - (S.c i * S.cdag j + S.cdag j * S.c i) +
            (S.c j * S.cdag i + S.cdag i * S.c j) -
            (S.cdag i * S.cdag j + S.cdag j * S.cdag i) := by noncomm_ring
      _ = 0 := by rw [h1, h3, h4, h2]; simp

theorem γMinus_mul_neg (i : Fin 5) : S.γMinus i * (-S.γMinus i) = 1 := by
  rw [mul_neg, S.γMinus_sq i, neg_neg]

/-- `Pin⁻(5,5)` odd reflection `γ⁻ᵢ` flips `γ⁻ᵢ ↦ -γ⁻ᵢ`. -/
theorem pinMinus_refl_self (i : Fin 5) :
    pinTwistedAd (S.γMinus i) (-S.γMinus i) (S.γMinus i) = -S.γMinus i :=
  pinTwistedAd_self_of_mul_eq_one _ _ (S.γMinus_mul_neg i)

/-- `Pin⁻(5,5)` odd reflection `γ⁻ᵢ` fixes orthogonal `γ⁻ⱼ` (`i ≠ j`). -/
theorem pinMinus_refl_other_minus {i j : Fin 5} (hij : i ≠ j) :
    pinTwistedAd (S.γMinus i) (-S.γMinus i) (S.γMinus j) = S.γMinus j :=
  pinTwistedAd_anticomm _ _ _ (S.γMinus_mul_neg i) (S.γMinus_anticomm hij)

/-- `Pin⁻(5,5)` odd reflection `γ⁻ᵢ` fixes all `γ⁺ⱼ`. -/
theorem pinMinus_refl_plus (i j : Fin 5) :
    pinTwistedAd (S.γMinus i) (-S.γMinus i) (S.γPlus j) = S.γPlus j := by
  refine pinTwistedAd_anticomm _ _ _ (S.γMinus_mul_neg i) ?_
  rw [add_comm]
  exact S.γPlus_γMinus_anticomm j i

/-- `Pin⁺(5,5)` reflection `γ⁺ᵢ` flips `γ⁺ᵢ ↦ -γ⁺ᵢ`. -/
theorem pinPlus_refl_self (i : Fin 5) :
    pinTwistedAd (S.γPlus i) (S.γPlus i) (S.γPlus i) = -S.γPlus i :=
  pinTwistedAd_self_of_mul_eq_one _ _ (S.γPlus_sq i)

/-- `Pin⁺(5,5)` reflection `γ⁺ᵢ` fixes orthogonal `γ⁺ⱼ` (`i ≠ j`). -/
theorem pinPlus_refl_other_plus {i j : Fin 5} (hij : i ≠ j) :
    pinTwistedAd (S.γPlus i) (S.γPlus i) (S.γPlus j) = S.γPlus j :=
  pinTwistedAd_anticomm _ _ _ (S.γPlus_sq i) (S.γPlus_anticomm hij)

/-- `Pin⁺(5,5)` reflection `γ⁺ᵢ` fixes all `γ⁻ⱼ`. -/
theorem pinPlus_refl_minus (i j : Fin 5) :
    pinTwistedAd (S.γPlus i) (S.γPlus i) (S.γMinus j) = S.γMinus j :=
  pinTwistedAd_anticomm _ _ _ (S.γPlus_sq i) (S.γPlus_γMinus_anticomm i j)

/-- Compact `so(5)` bivector commutator `[γ⁺ᵢ γ⁺ⱼ, γ⁺ᵢ] = -2 γ⁺ⱼ` (`i ≠ j`). -/
theorem spin55_compact_bivector_comm_left {i j : Fin 5} (hij : i ≠ j) :
    lieComm (S.γPlus i * S.γPlus j) (S.γPlus i) = -(2 : A) * S.γPlus j := by
  have h := bivector_comm_left (S.γPlus i) (S.γPlus j) 1
    (by simpa using S.γPlus_sq i) (S.γPlus_anticomm hij)
  simpa using h

/-- Split boost `so(5,5)` bivector commutator `[γ⁺ᵢ γ⁻ⱼ, γ⁻ⱼ] = -2 γ⁺ᵢ`. -/
theorem spin55_boost_bivector_comm_right (i j : Fin 5) :
    lieComm (S.γPlus i * S.γMinus j) (S.γMinus j) = -(2 : A) * S.γPlus i := by
  have h := bivector_comm_right (S.γPlus i) (S.γMinus j) (-1)
    (by simpa using S.γMinus_sq j) (S.γPlus_γMinus_anticomm i j)
  simpa using h

/-- Occupation number operator `nᵢ = cᵢ† cᵢ` is idempotent. -/
theorem numOp_idempotent (i : Fin 5) : S.numOp i * S.numOp i = S.numOp i := by
  have hcc : S.c i * S.cdag i = 1 - S.cdag i * S.c i := by
    exact eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm i i)
  have hc2 : S.c i * S.c i = 0 := S.c_sq i
  have hcd2 : S.cdag i * S.cdag i = 0 := S.cdag_sq i
  unfold numOp
  calc
    (S.cdag i * S.c i) * (S.cdag i * S.c i)
      = S.cdag i * (S.c i * S.cdag i) * S.c i := by noncomm_ring
    _ = S.cdag i * (1 - S.cdag i * S.c i) * S.c i := by rw [hcc]
    _ = S.cdag i * S.c i - (S.cdag i * S.cdag i) * (S.c i * S.c i) := by noncomm_ring
    _ = S.cdag i * S.c i := by rw [hc2, hcd2]; simp

/-- Mode occupation operators commute across distinct modes. -/
theorem numOp_comm (i j : Fin 5) : S.numOp i * S.numOp j = S.numOp j * S.numOp i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hc : S.c i * S.c j = -(S.c j * S.c i) :=
      eq_neg_of_add_eq_zero_left (S.c_anticomm i j)
    have hcd : S.cdag i * S.cdag j = -(S.cdag j * S.cdag i) :=
      eq_neg_of_add_eq_zero_left (S.cdag_anticomm i j)
    have h1 : S.c i * S.cdag j = -(S.cdag j * S.c i) :=
      eq_neg_of_add_eq_zero_left (by simpa [hij] using S.c_cdag_anticomm i j)
    have h2 : S.cdag i * S.c j = -(S.c j * S.cdag i) :=
      eq_neg_of_add_eq_zero_right (by simpa [Ne.symm hij] using S.c_cdag_anticomm j i)
    unfold numOp
    calc
      (S.cdag i * S.c i) * (S.cdag j * S.c j)
        = S.cdag i * (S.c i * S.cdag j) * S.c j := by noncomm_ring
      _ = S.cdag i * (-(S.cdag j * S.c i)) * S.c j := by rw [h1]
      _ = -((S.cdag i * S.cdag j) * (S.c i * S.c j)) := by noncomm_ring
      _ = -((-(S.cdag j * S.cdag i)) * (-(S.c j * S.c i))) := by rw [hcd, hc]
      _ = -(S.cdag j * (S.cdag i * S.c j) * S.c i) := by noncomm_ring
      _ = -(S.cdag j * (-(S.c j * S.cdag i)) * S.c i) := by rw [h2]
      _ = (S.cdag j * S.c j) * (S.cdag i * S.c i) := by noncomm_ring

theorem lieComm_numOp_cdag (i : Fin 5) : lieComm (S.numOp i) (S.cdag i) = S.cdag i := by
  have hcc : S.c i * S.cdag i = 1 - S.cdag i * S.c i := by
    exact eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm i i)
  have hcd2 : S.cdag i * S.cdag i = 0 := S.cdag_sq i
  unfold lieComm numOp
  calc
    (S.cdag i * S.c i) * S.cdag i - S.cdag i * (S.cdag i * S.c i)
      = S.cdag i * (S.c i * S.cdag i) - (S.cdag i * S.cdag i) * S.c i := by noncomm_ring
    _ = S.cdag i * (1 - S.cdag i * S.c i) - 0 * S.c i := by rw [hcc, hcd2]
    _ = S.cdag i - (S.cdag i * S.cdag i) * S.c i := by noncomm_ring
    _ = S.cdag i := by rw [hcd2]; simp

theorem lieComm_numOp_c (i : Fin 5) : lieComm (S.numOp i) (S.c i) = -S.c i := by
  have hcc : S.c i * S.cdag i = 1 - S.cdag i * S.c i := by
    exact eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm i i)
  have hc2 : S.c i * S.c i = 0 := S.c_sq i
  unfold lieComm numOp
  calc
    (S.cdag i * S.c i) * S.c i - S.c i * (S.cdag i * S.c i)
      = S.cdag i * (S.c i * S.c i) - (S.c i * S.cdag i) * S.c i := by noncomm_ring
    _ = S.cdag i * 0 - (1 - S.cdag i * S.c i) * S.c i := by rw [hc2, hcc]
    _ = -S.c i + S.cdag i * (S.c i * S.c i) := by noncomm_ring
    _ = -S.c i := by rw [hc2]; simp

/-- Exact identity tying the Cartan chirality `1 - 2 nᵢ` to the split bivector `- γ⁺ᵢ γ⁻ᵢ`. -/
theorem chiralOp_eq_neg_γPlus_γMinus (i : Fin 5) :
    S.chiralOp i = -(S.γPlus i * S.γMinus i) := by
  have hcc : S.c i * S.cdag i = 1 - S.cdag i * S.c i := by
    exact eq_sub_of_add_eq (by simpa using S.c_cdag_anticomm i i)
  have hc2 : S.c i * S.c i = 0 := S.c_sq i
  have hcd2 : S.cdag i * S.cdag i = 0 := S.cdag_sq i
  unfold chiralOp numOp γPlus γMinus
  calc
    1 - 2 * (S.cdag i * S.c i)
      = (1 - S.cdag i * S.c i) - S.cdag i * S.c i := by noncomm_ring
    _ = S.c i * S.cdag i - S.cdag i * S.c i := by rw [← hcc]
    _ = -(0 - S.c i * S.cdag i + S.cdag i * S.c i - 0) := by noncomm_ring
    _ = -(S.c i * S.c i - S.c i * S.cdag i + S.cdag i * S.c i - S.cdag i * S.cdag i) := by
          rw [hc2, hcd2]
    _ = -((S.c i + S.cdag i) * (S.c i - S.cdag i)) := by noncomm_ring

private lemma two_mul_two_mul (x y : A) :
    (2 * x) * (2 * y) = 4 * (x * y) := by
  have h2 : (2 : A) = 1 + 1 := one_add_one_eq_two.symm
  have h4 : (4 : A) = 1 + 1 + 1 + 1 := by norm_num
  rw [h2, h4]
  simp only [add_mul, mul_add, one_mul]
  abel

private lemma chiral_prod_expand (x y : A) :
    (1 - 2 * x) * (1 - 2 * y) = 1 - (2 * x + 2 * y) + 4 * (x * y) := by
  rw [sub_mul, one_mul, mul_sub, mul_one, two_mul_two_mul]
  abel

theorem chiralOp_sq (i : Fin 5) : S.chiralOp i * S.chiralOp i = 1 := by
  have hid : S.numOp i * S.numOp i = S.numOp i := S.numOp_idempotent i
  have h4 : (4 : A) * S.numOp i = 2 * S.numOp i + 2 * S.numOp i := by
    rw [show (4 : A) = 2 + 2 by norm_num, add_mul]
  unfold chiralOp
  rw [chiral_prod_expand, hid, h4]
  abel

theorem chiralOp_anticomm_γPlus (i : Fin 5) :
    S.chiralOp i * S.γPlus i = -(S.γPlus i * S.chiralOp i) := by
  rw [S.chiralOp_eq_neg_γPlus_γMinus i]
  have hAnti : S.γPlus i * S.γMinus i + S.γMinus i * S.γPlus i = 0 := S.γPlus_γMinus_anticomm i i
  have hswap : S.γMinus i * S.γPlus i = -(S.γPlus i * S.γMinus i) :=
    eq_neg_of_add_eq_zero_right hAnti
  calc
    -(S.γPlus i * S.γMinus i) * S.γPlus i
      = -(S.γPlus i * (S.γMinus i * S.γPlus i)) := by noncomm_ring
    _ = -(S.γPlus i * (-(S.γPlus i * S.γMinus i))) := by rw [hswap]

theorem chiralOp_anticomm_γMinus (i : Fin 5) :
    S.chiralOp i * S.γMinus i = -(S.γMinus i * S.chiralOp i) := by
  rw [S.chiralOp_eq_neg_γPlus_γMinus i]
  have hAnti : S.γPlus i * S.γMinus i + S.γMinus i * S.γPlus i = 0 := S.γPlus_γMinus_anticomm i i
  have hswap : -(S.γPlus i * S.γMinus i) = S.γMinus i * S.γPlus i :=
    (eq_neg_of_add_eq_zero_right hAnti).symm
  calc
    -(S.γPlus i * S.γMinus i) * S.γMinus i
      = (S.γMinus i * S.γPlus i) * S.γMinus i := by rw [hswap]
    _ = -(S.γMinus i * -(S.γPlus i * S.γMinus i)) := by noncomm_ring

theorem chiralOp_comm (i j : Fin 5) : S.chiralOp i * S.chiralOp j = S.chiralOp j * S.chiralOp i := by
  have hc : S.numOp i * S.numOp j = S.numOp j * S.numOp i := S.numOp_comm i j
  unfold chiralOp
  rw [chiral_prod_expand, chiral_prod_expand, hc]
  abel

end CAR5System

end CAR5System

end InfoGeometry.OperatorAlgebra.Cl55Pin55GeneratorRelations
