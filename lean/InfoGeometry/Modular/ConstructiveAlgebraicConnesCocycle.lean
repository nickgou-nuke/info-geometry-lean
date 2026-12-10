/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.StarRingHom
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Constructive Algebraic Connes Cocycles, Modular Flows, and Discrete KMS Traces

This module develops a strictly constructive (`0 Classical.choice`, `0 sorryAx`,
`0 custom axioms`) algebraic theory of:
1. `AlgebraicModularFlow T A`: `[AddCommGroup T]`-indexed `StarRingEquiv` flows on a
   noncommutative `[Ring A] [StarRing A]`, with derived subtraction, negation, `ℕ`-smul,
   and `ℤ`-smul laws.
2. `AlgebraicConnesCocycle σ`: unitary 1-cocycles `u : T → A` for a modular flow `σ`,
   perturbed modular flows `perturbedFlow c`, dual cocycles, cocycle chain composition
   `chain_cocycles`, inner conjugation flows `conjInnerFlow` / `unitaryInnerFlow`, and
   inner cocycles `innerCocycle`.
3. `TomitaMirrorInvolution A` and `AlgebraicKMSTrace σ R`: anti-multiplicative involutions
   reflecting modular flows (`ReflectsModularFlow`) and discrete `ℤ`-indexed KMS-1 traces,
   including flow invariance, commutator defect, faithful fixed-point characterization,
   centralizer stability, and inner-cocycle KMS transport.
4. Explicit noncommuting integer `2 × 2` witnesses over `Matrix (Fin 2) (Fin 2) ℤ` and
   the choice-free `IntMat2` wrapper (bypassing Mathlib's `Finset.sum_comm'` choice leak
   in `Matrix.instRing` / `Matrix.trace_mul_comm` / `Matrix.mul` as well as `Rat.add` in
   `Init.Data.Rat.Basic` and `map_sub`), witnessing noncommutativity, non-tracial KMS state
   (`τ(X₀Y₀) = 1 ≠ 0 = τ(Y₀X₀)`), nontrivial unitary modular flow (`ρ = [[0, -1], [1, 0]]`),
   Tomita mirror reflection (`S = diag(1, -1)`), flow-reversing Connes cocycle (`w = [[0, 1], [1, 0]]`),
   and non-unitary `SL₂(ℤ)` shear conjugation flow (`ρ_shear = [[1, 1], [0, 1]]`).
-/

namespace InfoGeometry.Modular.ConstructiveAlgebraicConnesCocycle

-- ============================================================================
-- 1. Algebraic Modular Flows
-- ============================================================================

/-- An algebraic modular flow on a `*-ring A` indexed by an additive abelian group `T`:
a group homomorphism from `(T, +, 0)` to `A ≃⋆+* A` satisfying `act 0 = id` and
`act (s + t) = act s ∘ act t`. -/
structure AlgebraicModularFlow (T A : Type*) [AddCommGroup T] [Ring A] [StarRing A] where
  act : T → (A ≃⋆+* A)
  act_zero : ∀ x : A, act 0 x = x
  act_add : ∀ (s t : T) (x : A), act (s + t) x = act s (act t x)

instance (T A : Type*) [AddCommGroup T] [Ring A] [StarRing A] :
    CoeFun (AlgebraicModularFlow T A) (fun _ => T → (A ≃⋆+* A)) where
  coe := AlgebraicModularFlow.act

instance (T A : Type*) [AddCommGroup T] [Ring A] [StarRing A] :
    Inhabited (AlgebraicModularFlow T A) where
  default :=
    { act := fun _ => StarRingEquiv.refl
      act_zero := fun _ => rfl
      act_add := fun _ _ _ => rfl }

section ModularFlowLaws

variable {T A : Type*} [AddCommGroup T] [Ring A] [StarRing A]

@[simp]
theorem act_zero_eq_refl (σ : AlgebraicModularFlow T A) : σ.act 0 = StarRingEquiv.refl := StarRingEquiv.ext σ.act_zero

theorem act_comm (σ : AlgebraicModularFlow T A) (s t : T) (x : A) :
    σ s (σ t x) = σ t (σ s x) := by
  rw [← σ.act_add, add_comm s t, σ.act_add]

theorem act_neg_left (σ : AlgebraicModularFlow T A) (t : T) (x : A) :
    σ (-t) (σ t x) = x := by
  rw [← σ.act_add, neg_add_cancel, σ.act_zero]

theorem act_neg_right (σ : AlgebraicModularFlow T A) (t : T) (x : A) :
    σ t (σ (-t) x) = x := by
  rw [← σ.act_add, add_neg_cancel, σ.act_zero]

theorem act_neg_eq_symm (σ : AlgebraicModularFlow T A) (t : T) (x : A) :
    σ (-t) x = (σ t).symm x := by
  calc
    σ (-t) x = σ (-t) ((σ t) ((σ t).symm x)) := by rw [(σ t).apply_symm_apply x]
    _ = (σ t).symm x := act_neg_left σ t ((σ t).symm x)

theorem act_sub (σ : AlgebraicModularFlow T A) (s t : T) (x : A) :
    σ (s - t) x = σ s (σ (-t) x) := by
  rw [sub_eq_add_neg, σ.act_add]

theorem act_nsmul_zero (σ : AlgebraicModularFlow T A) (t : T) (x : A) :
    σ ((0 : ℕ) • t) x = x := by
  rw [zero_nsmul, σ.act_zero]

theorem act_nsmul_succ (σ : AlgebraicModularFlow T A) (n : ℕ) (t : T) (x : A) :
    σ ((n + 1) • t) x = σ t (σ (n • t) x) := by
  rw [succ_nsmul, add_comm (n • t) t, σ.act_add]

theorem act_nsmul_add (σ : AlgebraicModularFlow T A) (m n : ℕ) (t : T) (x : A) :
    σ ((m + n) • t) x = σ (m • t) (σ (n • t) x) := by
  rw [add_nsmul, σ.act_add]

theorem act_zsmul_zero (σ : AlgebraicModularFlow T A) (t : T) (x : A) :
    σ ((0 : ℤ) • t) x = x := by
  rw [zero_zsmul, σ.act_zero]

theorem act_zsmul_one (σ : AlgebraicModularFlow T A) (t : T) (x : A) :
    σ ((1 : ℤ) • t) x = σ t x := by
  rw [one_zsmul]

theorem act_zsmul_neg_one (σ : AlgebraicModularFlow T A) (t : T) (x : A) :
    σ ((-1 : ℤ) • t) x = σ (-t) x := by
  rw [neg_one_zsmul]

theorem act_zsmul_add (σ : AlgebraicModularFlow T A) (m n : ℤ) (t : T) (x : A) :
    σ ((m + n) • t) x = σ (m • t) (σ (n • t) x) := by
  rw [add_zsmul, σ.act_add]

theorem act_zsmul_sub (σ : AlgebraicModularFlow T A) (m n : ℤ) (t : T) (x : A) :
    σ ((m - n) • t) x = σ (m • t) (σ (-(n • t)) x) := by
  rw [sub_eq_add_neg m n, add_zsmul, neg_zsmul, σ.act_add]

end ModularFlowLaws

-- ============================================================================
-- 2. Algebraic Connes 1-Cocycles, Perturbed Flows, and Chain Composition
-- ============================================================================

/-- An algebraic Connes 1-cocycle `u : T → A` relative to a modular flow `σ`. -/
structure AlgebraicConnesCocycle {T A : Type*} [AddCommGroup T] [Ring A] [StarRing A]
    (σ : AlgebraicModularFlow T A) where
  u : T → A
  cocycle_id : ∀ (s t : T), u (s + t) = u s * σ s (u t)
  cocycle_zero : u 0 = 1
  unitary_left : ∀ (t : T), u t * star (u t) = 1
  unitary_right : ∀ (t : T), star (u t) * u t = 1

instance (T A : Type*) [AddCommGroup T] [Ring A] [StarRing A]
    (σ : AlgebraicModularFlow T A) : Inhabited (AlgebraicConnesCocycle σ) where
  default :=
    { u := fun _ => 1
      cocycle_id := fun s _ => by rw [map_one, mul_one]
      cocycle_zero := rfl
      unitary_left := fun _ => by rw [star_one, one_mul]
      unitary_right := fun _ => by rw [star_one, one_mul] }

section CocycleLaws

variable {T A : Type*} [AddCommGroup T] [Ring A] [StarRing A]

/-- Derived unit normalization at `t = 0` from `cocycle_id 0 0` and unitarity alone
(without reading the `cocycle_zero` field). -/
theorem cocycle_zero_eq_one {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) : c.u 0 = 1 := by
  have h0 : c.u 0 = c.u 0 * c.u 0 := by
    have h := c.cocycle_id 0 0
    rw [add_zero, σ.act_zero] at h
    exact h
  calc
    c.u 0 = 1 * c.u 0 := (one_mul (c.u 0)).symm
    _ = (star (c.u 0) * c.u 0) * c.u 0 := by rw [c.unitary_right 0]
    _ = star (c.u 0) * (c.u 0 * c.u 0) := mul_assoc _ _ _
    _ = star (c.u 0) * c.u 0 := by rw [← h0]
    _ = 1 := c.unitary_right 0

theorem cocycle_star_add {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (s t : T) :
    star (c.u (s + t)) = σ s (star (c.u t)) * star (c.u s) := by
  rw [c.cocycle_id s t, star_mul, map_star]

theorem cocycle_inv {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (t : T) :
    c.u (-t) = σ (-t) (star (c.u t)) := by
  have h0 : c.u t * σ t (c.u (-t)) = 1 := by
    rw [← c.cocycle_id t (-t), add_neg_cancel]
    exact cocycle_zero_eq_one c
  have h1 : σ t (c.u (-t)) = star (c.u t) := by
    calc
      σ t (c.u (-t)) = 1 * σ t (c.u (-t)) := (one_mul _).symm
      _ = (star (c.u t) * c.u t) * σ t (c.u (-t)) := by rw [c.unitary_right t]
      _ = star (c.u t) * (c.u t * σ t (c.u (-t))) := mul_assoc _ _ _
      _ = star (c.u t) * 1 := by rw [h0]
      _ = star (c.u t) := mul_one _
  calc
    c.u (-t) = σ (-t) (σ t (c.u (-t))) := (act_neg_left σ t (c.u (-t))).symm
    _ = σ (-t) (star (c.u t)) := by rw [h1]

theorem cocycle_neg {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (t : T) :
    c.u (-t) = σ (-t) (star (c.u t)) :=
  cocycle_inv c t

theorem cocycle_neg_eq_symm {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (t : T) :
    c.u (-t) = (σ t).symm (star (c.u t)) := by
  rw [cocycle_inv, act_neg_eq_symm]

theorem cocycle_star_neg {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (t : T) :
    star (c.u (-t)) = σ (-t) (c.u t) := by
  rw [cocycle_inv, map_star, star_star]

theorem cocycle_sub {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (s t : T) :
    c.u (s - t) = c.u s * σ s (c.u (-t)) := by
  rw [sub_eq_add_neg, c.cocycle_id s (-t)]

/-- The cocycle-perturbed modular flow `σᶜ_t(x) = u_t * σ_t(x) * star (u_t)`. -/
def perturbedFlow {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) : AlgebraicModularFlow T A where
  act t :=
    { toFun := fun x => c.u t * σ t x * star (c.u t)
      invFun := fun y => (σ t).symm (star (c.u t) * y * c.u t)
      left_inv := fun x => by
        dsimp only
        have hL : (star (c.u t) * (c.u t * σ t x * star (c.u t))) * c.u t = σ t x := by
          calc
            (star (c.u t) * (c.u t * σ t x * star (c.u t))) * c.u t
                = (star (c.u t) * c.u t) * σ t x * (star (c.u t) * c.u t) := by
                  simp only [mul_assoc]
            _ = 1 * σ t x * 1 := by rw [c.unitary_right t]
            _ = σ t x := by rw [one_mul, mul_one]
        rw [hL, (σ t).symm_apply_apply]
      right_inv := fun y => by
        dsimp only
        rw [(σ t).apply_symm_apply]
        calc
          c.u t * (star (c.u t) * y * c.u t) * star (c.u t)
              = (c.u t * star (c.u t)) * y * (c.u t * star (c.u t)) := by
                simp only [mul_assoc]
          _ = 1 * y * 1 := by rw [c.unitary_left t]
          _ = y := by rw [one_mul, mul_one]
      map_add' := fun x y => by
        rw [map_add, mul_add, add_mul]
      map_mul' := fun x y => by
        rw [map_mul]
        calc
          c.u t * (σ t x * σ t y) * star (c.u t)
              = c.u t * (σ t x * 1 * σ t y) * star (c.u t) := by rw [mul_one]
          _ = c.u t * (σ t x * (star (c.u t) * c.u t) * σ t y) * star (c.u t) := by
                rw [c.unitary_right t]
          _ = (c.u t * σ t x * star (c.u t)) * (c.u t * σ t y * star (c.u t)) := by
                simp only [mul_assoc]
      map_star' := fun x => by
        rw [map_star, star_mul, star_mul, star_star, mul_assoc] }
  act_zero x := by
    change c.u 0 * σ 0 x * star (c.u 0) = x
    rw [cocycle_zero_eq_one c, σ.act_zero, star_one, one_mul, mul_one]
  act_add s t x := by
    change c.u (s + t) * σ (s + t) x * star (c.u (s + t)) =
      c.u s * σ s (c.u t * σ t x * star (c.u t)) * star (c.u s)
    rw [c.cocycle_id s t, σ.act_add s t x, star_mul]
    simp only [map_mul, map_star, mul_assoc]

theorem perturbedFlow_apply {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (t : T) (x : A) :
    perturbedFlow c t x = c.u t * σ t x * star (c.u t) :=
  rfl

theorem perturbedFlow_zero {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (x : A) :
    perturbedFlow c 0 x = x :=
  (perturbedFlow c).act_zero x

theorem perturbedFlow_add {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (s t : T) (x : A) :
    perturbedFlow c (s + t) x = perturbedFlow c s (perturbedFlow c t x) :=
  (perturbedFlow c).act_add s t x

/-- The dual cocycle `t ↦ star (c.u t)` relative to `perturbedFlow c`, whose
perturbation restores the original flow `σ`. -/
def dualCocycle {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) : AlgebraicConnesCocycle (perturbedFlow c) where
  u t := star (c.u t)
  cocycle_id s t := by
    rw [perturbedFlow_apply, cocycle_star_add]
    calc
      σ s (star (c.u t)) * star (c.u s)
          = 1 * σ s (star (c.u t)) * star (c.u s) := by rw [one_mul]
      _ = (star (c.u s) * c.u s) * σ s (star (c.u t)) * star (c.u s) := by
            rw [c.unitary_right s]
      _ = star (c.u s) * (c.u s * σ s (star (c.u t)) * star (c.u s)) := by
            simp only [mul_assoc]
  cocycle_zero := by rw [cocycle_zero_eq_one c, star_one]
  unitary_left t := by rw [star_star]; exact c.unitary_right t
  unitary_right t := by rw [star_star]; exact c.unitary_left t

theorem perturbedFlow_dualCocycle {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ) (t : T) (x : A) :
    perturbedFlow (dualCocycle c) t x = σ t x := by
  change star (c.u t) * (c.u t * σ t x * star (c.u t)) * star (star (c.u t)) = σ t x
  rw [star_star]
  calc
    star (c.u t) * (c.u t * σ t x * star (c.u t)) * c.u t
        = (star (c.u t) * c.u t) * σ t x * (star (c.u t) * c.u t) := by
          simp only [mul_assoc]
    _ = 1 * σ t x * 1 := by rw [c.unitary_right t]
    _ = σ t x := by rw [one_mul, mul_one]

/-- Chain composition of Connes 1-cocycles across `σ` and `perturbedFlow c₁`. -/
def chain_cocycles {σ : AlgebraicModularFlow T A}
    (c₁ : AlgebraicConnesCocycle σ)
    (c₂ : AlgebraicConnesCocycle (perturbedFlow c₁)) : AlgebraicConnesCocycle σ where
  u t := c₂.u t * c₁.u t
  cocycle_id s t := by
    rw [c₂.cocycle_id s t, c₁.cocycle_id s t, perturbedFlow_apply, map_mul (σ s)]
    calc
      (c₂.u s * (c₁.u s * σ s (c₂.u t) * star (c₁.u s))) * (c₁.u s * σ s (c₁.u t))
          = c₂.u s * c₁.u s * σ s (c₂.u t) * (star (c₁.u s) * c₁.u s) * σ s (c₁.u t) := by
            simp only [mul_assoc]
      _ = c₂.u s * c₁.u s * σ s (c₂.u t) * 1 * σ s (c₁.u t) := by rw [c₁.unitary_right s]
      _ = (c₂.u s * c₁.u s) * (σ s (c₂.u t) * σ s (c₁.u t)) := by
            rw [mul_one]; simp only [mul_assoc]
  cocycle_zero := by rw [cocycle_zero_eq_one c₂, cocycle_zero_eq_one c₁, one_mul]
  unitary_left t := by
    rw [star_mul]
    calc
      (c₂.u t * c₁.u t) * (star (c₁.u t) * star (c₂.u t))
          = c₂.u t * (c₁.u t * star (c₁.u t)) * star (c₂.u t) := by simp only [mul_assoc]
      _ = c₂.u t * 1 * star (c₂.u t) := by rw [c₁.unitary_left t]
      _ = c₂.u t * star (c₂.u t) := by rw [mul_one]
      _ = 1 := c₂.unitary_left t
  unitary_right t := by
    rw [star_mul]
    calc
      (star (c₁.u t) * star (c₂.u t)) * (c₂.u t * c₁.u t)
          = star (c₁.u t) * (star (c₂.u t) * c₂.u t) * c₁.u t := by simp only [mul_assoc]
      _ = star (c₁.u t) * 1 * c₁.u t := by rw [c₂.unitary_right t]
      _ = star (c₁.u t) * c₁.u t := by rw [mul_one]
      _ = 1 := c₁.unitary_right t

theorem chain_cocycles_perturbedFlow {σ : AlgebraicModularFlow T A}
    (c₁ : AlgebraicConnesCocycle σ)
    (c₂ : AlgebraicConnesCocycle (perturbedFlow c₁)) (t : T) (x : A) :
    perturbedFlow (chain_cocycles c₁ c₂) t x = perturbedFlow c₂ t x := by
  change (c₂.u t * c₁.u t) * σ t x * star (c₂.u t * c₁.u t) =
    c₂.u t * (c₁.u t * σ t x * star (c₁.u t)) * star (c₂.u t)
  rw [star_mul]
  simp only [mul_assoc]

-- ============================================================================
-- 3. Inner Conjugation Flows and Inner Connes Cocycles
-- ============================================================================

/-- Inner conjugation ring automorphism `x ↦ u * x * u⁻¹` for an arbitrary unit `u : Aˣ`. -/
def conjInnerEquiv {B : Type*} [Ring B] (u : Bˣ) : B ≃+* B where
  toFun x := (u : B) * x * (↑u⁻¹ : B)
  invFun y := (↑u⁻¹ : B) * y * (u : B)
  left_inv x := by
    calc
      (↑u⁻¹ : B) * ((u : B) * x * (↑u⁻¹ : B)) * (u : B)
          = ((↑u⁻¹ : B) * (u : B)) * x * ((↑u⁻¹ : B) * (u : B)) := by
            simp only [mul_assoc]
      _ = 1 * x * 1 := by rw [Units.inv_mul]
      _ = x := by rw [one_mul, mul_one]
  right_inv y := by
    calc
      (u : B) * ((↑u⁻¹ : B) * y * (u : B)) * (↑u⁻¹ : B)
          = ((u : B) * (↑u⁻¹ : B)) * y * ((u : B) * (↑u⁻¹ : B)) := by
            simp only [mul_assoc]
      _ = 1 * y * 1 := by rw [Units.mul_inv]
      _ = y := by rw [one_mul, mul_one]
  map_add' x y := by rw [mul_add, add_mul]
  map_mul' x y := by
    calc
      (u : B) * (x * y) * (↑u⁻¹ : B)
          = (u : B) * (x * 1 * y) * (↑u⁻¹ : B) := by rw [mul_one]
      _ = (u : B) * (x * ((↑u⁻¹ : B) * (u : B)) * y) * (↑u⁻¹ : B) := by rw [Units.inv_mul]
      _ = ((u : B) * x * (↑u⁻¹ : B)) * ((u : B) * y * (↑u⁻¹ : B)) := by
            simp only [mul_assoc]

/-- Discrete `ℤ`-indexed inner conjugation flow `n ↦ conjInnerEquiv (u ^ n)`. -/
def conjInnerFlow {B : Type*} [Ring B] (u : Bˣ) : ℤ → (B ≃+* B) :=
  fun n => conjInnerEquiv (u ^ n)

theorem conjInnerFlow_zero {B : Type*} [Ring B] (u : Bˣ) (x : B) :
    conjInnerFlow u 0 x = x := by
  change (↑(u ^ (0 : ℤ)) : B) * x * (↑((u ^ (0 : ℤ))⁻¹) : B) = x
  rw [zpow_zero, inv_one, Units.val_one, one_mul, mul_one]

theorem conjInnerFlow_add {B : Type*} [Ring B] (u : Bˣ) (m n : ℤ) (x : B) :
    conjInnerFlow u (m + n) x = conjInnerFlow u m (conjInnerFlow u n x) := by
  change (↑(u ^ (m + n)) : B) * x * (↑((u ^ (m + n))⁻¹) : B) =
    (↑(u ^ m) : B) * ((↑(u ^ n) : B) * x * (↑((u ^ n)⁻¹) : B)) * (↑((u ^ m)⁻¹) : B)
  rw [zpow_add, Units.val_mul, mul_inv_rev, Units.val_mul]
  simp only [mul_assoc]

theorem unitary_star_eq_inv {B : Type*} [Ring B] [StarRing B]
    (u : Bˣ) (hL : (u : B) * star (u : B) = 1) :
    star (u : B) = (↑u⁻¹ : B) := by
  calc
    star (u : B) = 1 * star (u : B) := (one_mul _).symm
    _ = ((↑u⁻¹ : B) * (u : B)) * star (u : B) := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : B) * ((u : B) * star (u : B)) := mul_assoc _ _ _
    _ = (↑u⁻¹ : B) * 1 := by rw [hL]
    _ = (↑u⁻¹ : B) := mul_one _

theorem unitary_inv_eq_star {B : Type*} [Ring B] [StarRing B]
    (u : Bˣ) (hR : star (u : B) * (u : B) = 1) :
    (↑u⁻¹ : B) = star (u : B) := by
  calc
    (↑u⁻¹ : B) = 1 * (↑u⁻¹ : B) := (one_mul _).symm
    _ = (star (u : B) * (u : B)) * (↑u⁻¹ : B) := by rw [hR]
    _ = star (u : B) * ((u : B) * (↑u⁻¹ : B)) := mul_assoc _ _ _
    _ = star (u : B) * 1 := by rw [Units.mul_inv]
    _ = star (u : B) := mul_one _

private theorem star_pow_nat {B : Type*} [Ring B] [StarRing B] (a : B) :
    ∀ k : ℕ, star (a ^ k) = (star a) ^ k
  | 0 => by rw [pow_zero, pow_zero, star_one]
  | k + 1 => by rw [pow_succ, pow_succ', star_mul, star_pow_nat a k]

theorem unitary_zpow_star_left {B : Type*} [Ring B] [StarRing B]
    (u : Bˣ) (hL : (u : B) * star (u : B) = 1) (n : ℤ) :
    star (↑(u ^ n) : B) = (↑(u ^ (-n)) : B) := by
  have hstar : star (u : B) = (↑u⁻¹ : B) := unitary_star_eq_inv u hL
  have hstar_inv : star (↑u⁻¹ : B) = (u : B) := by
    rw [← hstar, star_star]
  cases n with
  | ofNat k =>
      change star (↑(u ^ (k : ℤ)) : B) = (↑(u ^ (-(k : ℤ))) : B)
      rw [zpow_natCast, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, star_pow_nat, hstar,
        ← inv_pow, Units.val_pow_eq_pow_val]
  | negSucc k =>
      rw [zpow_negSucc, Int.neg_negSucc, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
        star_pow_nat, hstar_inv, Units.val_pow_eq_pow_val]

theorem unitary_zpow_star {B : Type*} [Ring B] [StarRing B]
    (u : Bˣ) (hL : (u : B) * star (u : B) = 1) (hR : star (u : B) * (u : B) = 1)
    (n : ℤ) :
    star (↑(u ^ n) : B) = (↑(u ^ (-n)) : B) := by
  have hstar : star (u : B) = (↑u⁻¹ : B) := unitary_star_eq_inv u hL
  have hstar_inv : star (↑u⁻¹ : B) = (u : B) := by
    rw [unitary_inv_eq_star u hR, star_star]
  cases n with
  | ofNat k =>
      change star (↑(u ^ (k : ℤ)) : B) = (↑(u ^ (-(k : ℤ))) : B)
      rw [zpow_natCast, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, star_pow_nat, hstar,
        ← inv_pow, Units.val_pow_eq_pow_val]
  | negSucc k =>
      rw [zpow_negSucc, Int.neg_negSucc, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
        star_pow_nat, hstar_inv, Units.val_pow_eq_pow_val]

/-- Discrete `ℤ`-indexed unitary inner modular flow `n ↦ (x ↦ u^n * x * u^(-n))`.
The sign `u^n * x * u^(-n)` aligns with the KMS-1 boundary condition
`τ(x * σ 1 y) = τ(y * x)` for `τ(x) = tr(u * x)`. -/
def unitaryInnerFlow {B : Type*} [Ring B] [StarRing B]
    (u : Bˣ) (hL : (u : B) * star (u : B) = 1) (hR : star (u : B) * (u : B) = 1) :
    AlgebraicModularFlow ℤ B where
  act n :=
    { toRingEquiv :=
        { toFun := fun x => (↑(u ^ n) : B) * x * (↑(u ^ (-n)) : B)
          invFun := fun y => (↑(u ^ (-n)) : B) * y * (↑(u ^ n) : B)
          left_inv := fun x => by
            calc
              (↑(u ^ (-n)) : B) * ((↑(u ^ n) : B) * x * (↑(u ^ (-n)) : B)) * (↑(u ^ n) : B)
                  = (↑(u ^ (-n) * u ^ n) : B) * x * (↑(u ^ (-n) * u ^ n) : B) := by
                    rw [Units.val_mul]; simp only [mul_assoc]
              _ = 1 * x * 1 := by rw [← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
              _ = x := by rw [one_mul, mul_one]
          right_inv := fun y => by
            calc
              (↑(u ^ n) : B) * ((↑(u ^ (-n)) : B) * y * (↑(u ^ n) : B)) * (↑(u ^ (-n)) : B)
                  = (↑(u ^ n * u ^ (-n)) : B) * y * (↑(u ^ n * u ^ (-n)) : B) := by
                    rw [Units.val_mul]; simp only [mul_assoc]
              _ = 1 * y * 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
              _ = y := by rw [one_mul, mul_one]
          map_add' := fun x y => by rw [mul_add, add_mul]
          map_mul' := fun x y => by
            calc
              (↑(u ^ n) : B) * (x * y) * (↑(u ^ (-n)) : B)
                  = (↑(u ^ n) : B) * (x * 1 * y) * (↑(u ^ (-n)) : B) := by rw [mul_one]
              _ = (↑(u ^ n) : B) * (x * (↑(u ^ (-n) * u ^ n) : B) * y) * (↑(u ^ (-n)) : B) := by
                    rw [← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
              _ = ((↑(u ^ n) : B) * x * (↑(u ^ (-n)) : B)) *
                  ((↑(u ^ n) : B) * y * (↑(u ^ (-n)) : B)) := by
                    rw [Units.val_mul]; simp only [mul_assoc] }
      map_star' := fun x => by
        dsimp only
        rw [star_mul, star_mul, unitary_zpow_star u hL hR (-n), neg_neg,
          unitary_zpow_star_left u hL n, mul_assoc] }
  act_zero x := by
    change (↑(u ^ (0 : ℤ)) : B) * x * (↑(u ^ (-(0 : ℤ))) : B) = x
    rw [neg_zero, zpow_zero, Units.val_one, one_mul, mul_one]
  act_add m n x := by
    change (↑(u ^ (m + n)) : B) * x * (↑(u ^ (-(m + n))) : B) =
      (↑(u ^ m) : B) * ((↑(u ^ n) : B) * x * (↑(u ^ (-n)) : B)) * (↑(u ^ (-m)) : B)
    rw [zpow_add, Units.val_mul, neg_add, add_comm (-m) (-n), zpow_add, Units.val_mul]
    simp only [mul_assoc]

theorem unitaryInnerFlow_toRingEquiv {B : Type*} [Ring B] [StarRing B]
    (u : Bˣ) (hL : (u : B) * star (u : B) = 1) (hR : star (u : B) * (u : B) = 1)
    (n : ℤ) :
    (unitaryInnerFlow u hL hR n).toRingEquiv = conjInnerFlow u n := by
  ext x
  change (↑(u ^ n) : B) * x * (↑(u ^ (-n)) : B) = (↑(u ^ n) : B) * x * (↑((u ^ n)⁻¹) : B)
  rw [zpow_neg]

/-- Inner Connes 1-cocycle generated by a unitary `w : Aˣ`:
`v_t = w * σ_t(star w) = w * σ_t(w⁻¹)`. -/
def innerCocycle {σ : AlgebraicModularFlow T A}
    (w : Aˣ) (hwL : (w : A) * star (w : A) = 1) (hwR : star (w : A) * (w : A) = 1) :
    AlgebraicConnesCocycle σ where
  u t := (w : A) * σ t (star (w : A))
  cocycle_id s t := by
    rw [σ.act_add]
    calc
      (w : A) * σ s (σ t (star (w : A)))
          = (w : A) * σ s (1 * σ t (star (w : A))) := by rw [one_mul]
      _ = (w : A) * σ s ((star (w : A) * (w : A)) * σ t (star (w : A))) := by rw [hwR]
      _ = ((w : A) * σ s (star (w : A))) * σ s ((w : A) * σ t (star (w : A))) := by
            simp only [map_mul, mul_assoc]
  cocycle_zero := by rw [σ.act_zero, hwL]
  unitary_left t := by
    rw [star_mul, ← map_star (σ t), star_star]
    calc
      ((w : A) * σ t (star (w : A))) * (σ t (w : A) * star (w : A))
          = (w : A) * (σ t (star (w : A)) * σ t (w : A)) * star (w : A) := by
            simp only [mul_assoc]
      _ = (w : A) * σ t (star (w : A) * (w : A)) * star (w : A) := by rw [← map_mul (σ t)]
      _ = (w : A) * σ t 1 * star (w : A) := by rw [hwR]
      _ = (w : A) * star (w : A) := by rw [map_one, mul_one]
      _ = 1 := hwL
  unitary_right t := by
    rw [star_mul, ← map_star (σ t), star_star]
    calc
      (σ t (w : A) * star (w : A)) * ((w : A) * σ t (star (w : A)))
          = σ t (w : A) * (star (w : A) * (w : A)) * σ t (star (w : A)) := by
            simp only [mul_assoc]
      _ = σ t (w : A) * 1 * σ t (star (w : A)) := by rw [hwR]
      _ = σ t ((w : A) * star (w : A)) := by rw [mul_one, ← map_mul (σ t)]
      _ = σ t 1 := by rw [hwL]
      _ = 1 := map_one (σ t)

theorem innerCocycle_perturbedFlow {σ : AlgebraicModularFlow T A}
    (w : Aˣ) (hwL : (w : A) * star (w : A) = 1) (hwR : star (w : A) * (w : A) = 1)
    (t : T) (x : A) :
    perturbedFlow (innerCocycle (σ := σ) w hwL hwR) t x =
      (w : A) * σ t (star (w : A) * x * (w : A)) * star (w : A) := by
  change ((w : A) * σ t (star (w : A))) * σ t x * star ((w : A) * σ t (star (w : A))) =
    (w : A) * σ t (star (w : A) * x * (w : A)) * star (w : A)
  rw [star_mul, ← map_star (σ t), star_star, map_mul (σ t), map_mul (σ t)]
  simp only [mul_assoc]

end CocycleLaws

-- ============================================================================
-- 4. Tomita Mirror Involution & Discrete Algebraic KMS Traces
-- ============================================================================

/-- An algebraic Tomita mirror involution `J : A → A` (additive, anti-multiplicative,
and involutive). -/
structure TomitaMirrorInvolution (A : Type*) [Ring A] where
  toFun : A → A
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  map_mul_anti' : ∀ x y : A, toFun (x * y) = toFun y * toFun x
  involutive' : ∀ x : A, toFun (toFun x) = x

instance (A : Type*) [Ring A] :
    CoeFun (TomitaMirrorInvolution A) (fun _ => A → A) where
  coe := TomitaMirrorInvolution.toFun

/-- Canonical Tomita mirror involution induced by `star` on any `[Ring A] [StarRing A]`. -/
def starMirror (A : Type*) [Ring A] [StarRing A] : TomitaMirrorInvolution A where
  toFun := star
  map_add' := star_add
  map_mul_anti' := star_mul
  involutive' := star_star

instance (A : Type*) [Ring A] [StarRing A] : Inhabited (TomitaMirrorInvolution A) where
  default := starMirror A

section TomitaLaws

variable {T A : Type*} [AddCommGroup T] [Ring A] [StarRing A]

theorem TomitaMirrorInvolution.map_zero {B : Type*} [Ring B]
    (J : TomitaMirrorInvolution B) : J 0 = 0 := by
  have h : J 0 + J 0 = J 0 + 0 := by
    rw [← J.map_add', add_zero, add_zero]
  exact add_left_cancel h

theorem TomitaMirrorInvolution.map_one {B : Type*} [Ring B]
    (J : TomitaMirrorInvolution B) : J 1 = 1 := by
  calc
    J 1 = J 1 * 1 := (mul_one _).symm
    _ = J 1 * J (J 1) := by rw [J.involutive' 1]
    _ = J (J 1 * 1) := (J.map_mul_anti' (J 1) 1).symm
    _ = J (J 1) := by rw [mul_one]
    _ = 1 := J.involutive' 1

theorem TomitaMirrorInvolution.map_neg {B : Type*} [Ring B]
    (J : TomitaMirrorInvolution B) (x : B) : J (-x) = -J x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← J.map_add', neg_add_cancel, J.map_zero]

theorem TomitaMirrorInvolution.map_sub {B : Type*} [Ring B]
    (J : TomitaMirrorInvolution B) (x y : B) : J (x - y) = J x - J y := by
  rw [sub_eq_add_neg, J.map_add', J.map_neg, ← sub_eq_add_neg]

/-- Tomita mirror reflection property: `J(σ_t(x)) = σ_{-t}(J(x))`. -/
def ReflectsModularFlow (J : TomitaMirrorInvolution A) (σ : AlgebraicModularFlow T A) : Prop :=
  ∀ (t : T) (x : A), J (σ t x) = σ (-t) (J x)

/-- Compatibility of `J` with the `star` involution. -/
def CommutesWithStar (J : TomitaMirrorInvolution A) : Prop :=
  ∀ x : A, J (star x) = star (J x)

theorem reflects_symm {J : TomitaMirrorInvolution A} {σ : AlgebraicModularFlow T A}
    (hJ : ReflectsModularFlow J σ) (t : T) (x : A) :
    σ t (J x) = J (σ (-t) x) := by
  rw [hJ (-t) x, neg_neg]

theorem reflects_fixed_point {J : TomitaMirrorInvolution A} {σ : AlgebraicModularFlow T A}
    (hJ : ReflectsModularFlow J σ) {x : A} (hx : ∀ t : T, σ t x = x) (t : T) :
    σ t (J x) = J x := by
  rw [reflects_symm hJ, hx (-t)]

theorem reflects_perturbedFlow {J : TomitaMirrorInvolution A} {σ : AlgebraicModularFlow T A}
    (c : AlgebraicConnesCocycle σ)
    (hJ : ReflectsModularFlow J σ) (hstar : CommutesWithStar J)
    (hc : ∀ t : T, J (c.u t) = σ (-t) (c.u t)) :
    ReflectsModularFlow J (perturbedFlow c) := by
  intro t x
  rw [perturbedFlow_apply, perturbedFlow_apply, J.map_mul_anti', J.map_mul_anti', ← mul_assoc]
  have h1 : J (star (c.u t)) = c.u (-t) := by
    rw [hstar (c.u t), hc t, ← map_star (σ (-t)), ← cocycle_inv c t]
  have h2 : J (c.u t) = star (c.u (-t)) := by
    rw [hc t, ← cocycle_star_neg c t]
  rw [h1, hJ t x, h2]

end TomitaLaws

/-- A discrete `ℤ`-indexed algebraic KMS-1 trace relative to `σ : AlgebraicModularFlow ℤ A`:
an additive functional `τ : A →+ R` satisfying `τ(x * σ 1 y) = τ(y * x)`. -/
structure AlgebraicKMSTrace {A : Type*} [Ring A] [StarRing A]
    (σ : AlgebraicModularFlow ℤ A) (R : Type*) [AddCommGroup R] where
  toAddMonoidHom : A →+ R
  kms_one : ∀ x y : A, toAddMonoidHom (x * σ 1 y) = toAddMonoidHom (y * x)

instance {A : Type*} [Ring A] [StarRing A]
    (σ : AlgebraicModularFlow ℤ A) (R : Type*) [AddCommGroup R] :
    CoeFun (AlgebraicKMSTrace σ R) (fun _ => A → R) where
  coe τ := τ.toAddMonoidHom

instance {A : Type*} [Ring A] [StarRing A]
    (σ : AlgebraicModularFlow ℤ A) (R : Type*) [AddCommGroup R] :
    Inhabited (AlgebraicKMSTrace σ R) where
  default :=
    { toAddMonoidHom := 0
      kms_one := fun _ _ => rfl }

section KMSTraceLaws

variable {A R : Type*} [Ring A] [StarRing A] [AddCommGroup R]

theorem flow_invariant_one {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R) (x : A) : τ (σ 1 x) = τ x := by
  calc
    τ (σ 1 x) = τ.toAddMonoidHom (1 * σ 1 x) := by rw [one_mul]
    _ = τ.toAddMonoidHom (x * 1) := τ.kms_one 1 x
    _ = τ x := by rw [mul_one]

theorem flow_invariant_neg_one {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R) (x : A) : τ (σ (-1) x) = τ x := by
  have h := flow_invariant_one τ (σ (-1) x)
  rw [← σ.act_add 1 (-1) x, add_neg_cancel, σ.act_zero] at h
  exact h.symm

theorem flow_invariant_int {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R) (n : ℤ) (x : A) : τ (σ n x) = τ x := by
  induction n using Int.induction_on with
  | zero => rw [σ.act_zero]
  | succ k ih =>
      rw [add_comm (k : ℤ) 1, σ.act_add, flow_invariant_one, ih]
  | pred k ih =>
      rw [sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), σ.act_add, flow_invariant_neg_one, ih]

theorem kms_neg_one {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R) (x y : A) : τ (x * y) = τ (σ (-1) y * x) := by
  have h := τ.kms_one x (σ (-1) y)
  rw [← σ.act_add 1 (-1) y, add_neg_cancel, σ.act_zero] at h
  exact h

theorem kms_add_one {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R) (n : ℤ) (x y : A) :
    τ (x * σ (n + 1) y) = τ (σ n y * x) := by
  rw [add_comm n 1, σ.act_add]
  exact τ.kms_one x (σ n y)

theorem kms_commutator_defect {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R) (x y : A) :
    τ (x * y - y * x) = τ (x * (y - σ 1 y)) := by
  rw [mul_sub, sub_eq_add_neg (x * y) (y * x), map_add, map_neg, ← sub_eq_add_neg,
    sub_eq_add_neg (x * y) (x * σ 1 y), map_add, map_neg, ← sub_eq_add_neg, τ.kms_one x y]

theorem kms_tracial_on_fixed {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R) {y : A} (hy : σ 1 y = y) (x : A) :
    τ (x * y) = τ (y * x) := by
  calc
    τ (x * y) = τ.toAddMonoidHom (x * σ 1 y) := by rw [hy]
    _ = τ (y * x) := τ.kms_one x y

theorem kms_faithful_fixed_iff {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R)
    (hfaith : ∀ a : A, (∀ x : A, τ (x * a) = 0) → a = 0) (y : A) :
    σ 1 y = y ↔ ∀ x : A, τ (x * y) = τ (y * x) := by
  constructor
  · intro hy x
    exact kms_tracial_on_fixed τ hy x
  · intro hcomm
    apply eq_of_sub_eq_zero
    apply hfaith
    intro x
    change τ.toAddMonoidHom (x * (σ 1 y - y)) = 0
    rw [mul_sub, sub_eq_add_neg, map_add, map_neg, τ.kms_one x y, hcomm x, add_neg_cancel]

theorem kms_centralizer_stable {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R) {y : A}
    (hy : ∀ x : A, τ (x * y) = τ (y * x)) (x : A) :
    τ (x * σ 1 y) = τ (σ 1 y * x) := by
  have h1 : τ (σ 1 y * x) = τ (y * σ (-1) x) := by
    calc
      τ (σ 1 y * x) = τ (σ 1 (y * σ (-1) x)) := by
        rw [map_mul (σ 1), act_neg_right σ 1 x]
      _ = τ (y * σ (-1) x) := flow_invariant_one τ _
  have h2 : τ (σ (-1) x * y) = τ (x * σ 1 y) := by
    calc
      τ (σ (-1) x * y) = τ (σ (-1) (x * σ 1 y)) := by
        rw [map_mul (σ (-1)), act_neg_left σ 1 y]
      _ = τ (x * σ 1 y) := flow_invariant_neg_one τ _
  rw [h1, ← hy (σ (-1) x), h2]

theorem fixed_centralizer_stable (σ : AlgebraicModularFlow ℤ A) {k x : A}
    (hk : σ 1 k = k) (hcomm : k * x = x * k) :
    k * σ 1 x = σ 1 x * k := by
  calc
    k * σ 1 x = σ 1 k * σ 1 x := by rw [hk]
    _ = σ 1 (k * x) := (map_mul (σ 1) k x).symm
    _ = σ 1 (x * k) := by rw [hcomm]
    _ = σ 1 x * σ 1 k := map_mul (σ 1) x k
    _ = σ 1 x * k := by rw [hk]

/-- Transport an `AlgebraicKMSTrace` along an inner cocycle perturbation `innerCocycle σ w`
via `τ_w(x) := τ(star w * x * w)`. -/
def innerCocycle_kmsTrace {σ : AlgebraicModularFlow ℤ A}
    (τ : AlgebraicKMSTrace σ R) (w : Aˣ)
    (hwL : (w : A) * star (w : A) = 1) (hwR : star (w : A) * (w : A) = 1) :
    AlgebraicKMSTrace (perturbedFlow (innerCocycle (σ := σ) w hwL hwR)) R where
  toAddMonoidHom :=
    { toFun := fun x => τ (star (w : A) * x * (w : A))
      map_zero' := by
        rw [mul_zero, zero_mul]
        exact τ.toAddMonoidHom.map_zero
      map_add' := fun x y => by
        rw [mul_add, add_mul]
        exact τ.toAddMonoidHom.map_add _ _ }
  kms_one x y := by
    rw [innerCocycle_perturbedFlow]
    have hL :
        star (w : A) * (x * ((w : A) * σ 1 (star (w : A) * y * (w : A)) * star (w : A))) * (w : A) =
          (star (w : A) * x * (w : A)) * σ 1 (star (w : A) * y * (w : A)) := by
      calc
        star (w : A) * (x * ((w : A) * σ 1 (star (w : A) * y * (w : A)) * star (w : A))) * (w : A)
            = (star (w : A) * x * (w : A)) * σ 1 (star (w : A) * y * (w : A)) *
                (star (w : A) * (w : A)) := by simp only [mul_assoc]
        _ = (star (w : A) * x * (w : A)) * σ 1 (star (w : A) * y * (w : A)) * 1 := by rw [hwR]
        _ = (star (w : A) * x * (w : A)) * σ 1 (star (w : A) * y * (w : A)) := mul_one _
    have hR :
        (star (w : A) * y * (w : A)) * (star (w : A) * x * (w : A)) =
          star (w : A) * (y * x) * (w : A) := by
      calc
        (star (w : A) * y * (w : A)) * (star (w : A) * x * (w : A))
            = star (w : A) * (y * ((w : A) * star (w : A)) * x) * (w : A) := by
              simp only [mul_assoc]
        _ = star (w : A) * (y * 1 * x) * (w : A) := by rw [hwL]
        _ = star (w : A) * (y * x) * (w : A) := by rw [mul_one]
    change τ.toAddMonoidHom _ = τ.toAddMonoidHom _
    rw [hL, τ.kms_one, hR]

end KMSTraceLaws

-- ============================================================================
-- 5. Explicit Noncommuting Integer 2×2 KMS, Tomita, and Cocycle Witnesses
-- ============================================================================

/-- Construct a `2 × 2` integer matrix without `Matrix.Notation`, `Finset.sum`, or `fin_cases`. -/
def mat2 (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of (fun i j : Fin 2 =>
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d))

@[simp] theorem mat2_00 (a b c d : ℤ) : mat2 a b c d 0 0 = a := rfl
@[simp] theorem mat2_01 (a b c d : ℤ) : mat2 a b c d 0 1 = b := rfl
@[simp] theorem mat2_10 (a b c d : ℤ) : mat2 a b c d 1 0 = c := rfl
@[simp] theorem mat2_11 (a b c d : ℤ) : mat2 a b c d 1 1 = d := rfl

theorem mat2_matrix_ext {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  refine Fin.cases ?_ (Fin.cases ?_ finZeroElim) i
  · refine Fin.cases h00 (Fin.cases h01 finZeroElim) j
  · refine Fin.cases h10 (Fin.cases h11 finZeroElim) j

/-- Explicit choice-free `2 × 2` matrix multiplication (bypassing `Finset.sum` in `Matrix.mul`). -/
def matMul2 (A B : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of (fun i j => A i 0 * B 0 j + A i 1 * B 1 j)

/-- Upper-left and strictly-upper-triangular `2 × 2` integer matrix units. -/
def matX : Matrix (Fin 2) (Fin 2) ℤ := mat2 1 0 0 0
def matY : Matrix (Fin 2) (Fin 2) ℤ := mat2 0 1 0 0

/-- Direct noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2Z_noncomm : matMul2 matX matY ≠ matMul2 matY matX := by
  intro h
  have h01 : matMul2 matX matY 0 1 = matMul2 matY matX 0 1 := congrFun (congrFun h 0) 1
  exact absurd h01 (by decide)

/-- Choice-free `2 × 2` integer matrix algebra wrapper bypassing `Finset.sum_comm'`
in Mathlib's `Matrix.instRing` / `Matrix.trace_mul_comm` / `Matrix.mul`. -/
@[ext]
structure IntMat2 where
  toMatrix : Matrix (Fin 2) (Fin 2) ℤ

instance : Inhabited IntMat2 := ⟨⟨fun _ _ => 0⟩⟩
instance : Zero IntMat2 := ⟨⟨fun _ _ => 0⟩⟩
instance : One IntMat2 := ⟨⟨mat2 1 0 0 1⟩⟩
instance : Add IntMat2 := ⟨fun A B => ⟨fun i j => A.toMatrix i j + B.toMatrix i j⟩⟩
instance : Neg IntMat2 := ⟨fun A => ⟨fun i j => -A.toMatrix i j⟩⟩
instance : Sub IntMat2 := ⟨fun A B => ⟨fun i j => A.toMatrix i j - B.toMatrix i j⟩⟩
instance : Mul IntMat2 := ⟨fun A B => ⟨matMul2 A.toMatrix B.toMatrix⟩⟩
instance : Star IntMat2 := ⟨fun A => ⟨fun i j => A.toMatrix j i⟩⟩

theorem intMat2_ext {A B : IntMat2}
    (h00 : A.toMatrix 0 0 = B.toMatrix 0 0) (h01 : A.toMatrix 0 1 = B.toMatrix 0 1)
    (h10 : A.toMatrix 1 0 = B.toMatrix 1 0) (h11 : A.toMatrix 1 1 = B.toMatrix 1 1) :
    A = B :=
  IntMat2.ext (mat2_matrix_ext h00 h01 h10 h11)

@[simp]
theorem intMat2_zero_apply (i j : Fin 2) : (0 : IntMat2).toMatrix i j = 0 :=
  rfl

@[simp]
theorem intMat2_one_00 : (1 : IntMat2).toMatrix 0 0 = 1 := rfl
@[simp]
theorem intMat2_one_01 : (1 : IntMat2).toMatrix 0 1 = 0 := rfl
@[simp]
theorem intMat2_one_10 : (1 : IntMat2).toMatrix 1 0 = 0 := rfl
@[simp]
theorem intMat2_one_11 : (1 : IntMat2).toMatrix 1 1 = 1 := rfl

@[simp]
theorem intMat2_add_apply (A B : IntMat2) (i j : Fin 2) :
    (A + B).toMatrix i j = A.toMatrix i j + B.toMatrix i j :=
  rfl

@[simp]
theorem intMat2_neg_apply (A : IntMat2) (i j : Fin 2) :
    (-A).toMatrix i j = -A.toMatrix i j :=
  rfl

@[simp]
theorem intMat2_sub_apply (A B : IntMat2) (i j : Fin 2) :
    (A - B).toMatrix i j = A.toMatrix i j - B.toMatrix i j :=
  rfl

@[simp]
theorem intMat2_star_apply (A : IntMat2) (i j : Fin 2) :
    (star A).toMatrix i j = A.toMatrix j i :=
  rfl

@[simp]
theorem intMat2_mul_apply (A B : IntMat2) (i j : Fin 2) :
    (A * B).toMatrix i j = A.toMatrix i 0 * B.toMatrix 0 j + A.toMatrix i 1 * B.toMatrix 1 j :=
  rfl

private theorem int_mul_assoc_entry (a0 a1 b00 b01 b10 b11 c0 c1 : ℤ) :
    (a0 * b00 + a1 * b10) * c0 + (a0 * b01 + a1 * b11) * c1 =
      a0 * (b00 * c0 + b01 * c1) + a1 * (b10 * c0 + b11 * c1) := by
  rw [add_mul, add_mul, mul_add, mul_add, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  rw [add_assoc, add_left_comm (a1 * (b10 * c0)) (a0 * (b01 * c1)) (a1 * (b11 * c1)),
    ← add_assoc]

private theorem int_left_distrib_entry (a0 a1 b0 b1 c0 c1 : ℤ) :
    a0 * (b0 + c0) + a1 * (b1 + c1) = (a0 * b0 + a1 * b1) + (a0 * c0 + a1 * c1) := by
  rw [mul_add, mul_add, add_assoc, add_left_comm (a0 * c0) (a1 * b1) (a1 * c1), ← add_assoc]

private theorem int_right_distrib_entry (a0 a1 b0 b1 c0 c1 : ℤ) :
    (a0 + b0) * c0 + (a1 + b1) * c1 = (a0 * c0 + a1 * c1) + (b0 * c0 + b1 * c1) := by
  rw [add_mul, add_mul, add_assoc, add_left_comm (b0 * c0) (a1 * c1) (b1 * c1), ← add_assoc]

instance : Ring IntMat2 where
  add_assoc a b c := IntMat2.ext (funext fun i => funext fun j => add_assoc _ _ _)
  zero_add a := IntMat2.ext (funext fun i => funext fun j => zero_add _)
  add_zero a := IntMat2.ext (funext fun i => funext fun j => add_zero _)
  nsmul := nsmulRec
  add_comm a b := IntMat2.ext (funext fun i => funext fun j => add_comm _ _)
  neg_add_cancel a := IntMat2.ext (funext fun i => funext fun j => neg_add_cancel _)
  zsmul := zsmulRec
  sub_eq_add_neg a b := IntMat2.ext (funext fun i => funext fun j => sub_eq_add_neg _ _)
  mul_assoc a b c := by
    apply intMat2_ext <;> simp only [intMat2_mul_apply] <;> apply int_mul_assoc_entry
  zero_mul a := by
    apply intMat2_ext <;> simp only [intMat2_mul_apply, intMat2_zero_apply, zero_mul, add_zero]
  mul_zero a := by
    apply intMat2_ext <;> simp only [intMat2_mul_apply, intMat2_zero_apply, mul_zero, add_zero]
  one_mul a := by
    apply intMat2_ext <;>
      simp only [intMat2_mul_apply, intMat2_one_00, intMat2_one_01, intMat2_one_10,
        intMat2_one_11, one_mul, zero_mul, add_zero, zero_add]
  mul_one a := by
    apply intMat2_ext <;>
      simp only [intMat2_mul_apply, intMat2_one_00, intMat2_one_01, intMat2_one_10,
        intMat2_one_11, mul_one, mul_zero, add_zero, zero_add]
  left_distrib a b c := by
    apply intMat2_ext <;> simp only [intMat2_mul_apply, intMat2_add_apply] <;>
      apply int_left_distrib_entry
  right_distrib a b c := by
    apply intMat2_ext <;> simp only [intMat2_mul_apply, intMat2_add_apply] <;>
      apply int_right_distrib_entry

instance : StarRing IntMat2 where
  star_involutive a := IntMat2.ext (funext fun _ => funext fun _ => rfl)
  star_mul a b := by
    apply intMat2_ext <;> simp only [intMat2_star_apply, intMat2_mul_apply] <;>
      rw [mul_comm (a.toMatrix _ 0) (b.toMatrix 0 _), mul_comm (a.toMatrix _ 1) (b.toMatrix 1 _)]
  star_add a b := IntMat2.ext (funext fun _ => funext fun _ => rfl)

/-- Noncommutativity witness on `IntMat2` (Trap T16). -/
theorem intMat2_noncomm : (⟨matX⟩ : IntMat2) * ⟨matY⟩ ≠ ⟨matY⟩ * ⟨matX⟩ := by
  intro h
  exact mat2Z_noncomm (congrArg IntMat2.toMatrix h)

/-- Choice-free trace on `2 × 2` integer matrices (bypassing `Matrix.trace`). -/
def mat2Trace (A : IntMat2) : ℤ :=
  A.toMatrix 0 0 + A.toMatrix 1 1

theorem mat2Trace_add (A B : IntMat2) :
    mat2Trace (A + B) = mat2Trace A + mat2Trace B := by
  unfold mat2Trace
  simp only [intMat2_add_apply]
  rw [add_assoc, add_left_comm (B.toMatrix 0 0) (A.toMatrix 1 1) (B.toMatrix 1 1), ← add_assoc]

theorem mat2Trace_mul_comm (A B : IntMat2) :
    mat2Trace (A * B) = mat2Trace (B * A) := by
  unfold mat2Trace
  simp only [intMat2_mul_apply]
  rw [mul_comm (A.toMatrix 0 0) (B.toMatrix 0 0),
    mul_comm (A.toMatrix 0 1) (B.toMatrix 1 0),
    mul_comm (A.toMatrix 1 0) (B.toMatrix 0 1),
    mul_comm (A.toMatrix 1 1) (B.toMatrix 1 1),
    add_assoc,
    add_left_comm (B.toMatrix 1 0 * A.toMatrix 0 1) (B.toMatrix 0 1 * A.toMatrix 1 0)
      (B.toMatrix 1 1 * A.toMatrix 1 1),
    ← add_assoc,
    add_comm (B.toMatrix 1 0 * A.toMatrix 0 1) (B.toMatrix 1 1 * A.toMatrix 1 1)]

/-- Explicit `O(2, ℤ)` unitary rotation `ρ = [[0, -1], [1, 0]]`. -/
def ρ_mat : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 0 (-1) 1 0

def ρ : IntMat2ˣ where
  val := ⟨ρ_mat⟩
  inv := star ⟨ρ_mat⟩
  val_inv := by apply intMat2_ext <;> decide
  inv_val := by apply intMat2_ext <;> decide

theorem ρ_unitary_left : (ρ : IntMat2) * star (ρ : IntMat2) = 1 :=
  ρ.val_inv

theorem ρ_unitary_right : star (ρ : IntMat2) * (ρ : IntMat2) = 1 :=
  ρ.inv_val

/-- Discrete `ℤ`-indexed modular flow `σ_n(X) = ρ^n * X * ρ^(-n)`. -/
def mat2ModularFlow : AlgebraicModularFlow ℤ IntMat2 :=
  unitaryInnerFlow ρ ρ_unitary_left ρ_unitary_right

/-- Discrete KMS-1 state `τ(X) = Tr(ρ * X)` relative to `mat2ModularFlow`. -/
def mat2KMSTrace : AlgebraicKMSTrace mat2ModularFlow ℤ where
  toAddMonoidHom :=
    { toFun := fun X => mat2Trace ((ρ : IntMat2) * X)
      map_zero' := by rw [mul_zero]; rfl
      map_add' := fun X Y => by rw [mul_add, mat2Trace_add] }
  kms_one X Y := by
    change mat2Trace ((ρ : IntMat2) * (X * mat2ModularFlow 1 Y)) =
      mat2Trace ((ρ : IntMat2) * (Y * X))
    have hflow : mat2ModularFlow 1 Y = (ρ : IntMat2) * Y * (↑ρ⁻¹ : IntMat2) := by
      change (↑(ρ ^ (1 : ℤ)) : IntMat2) * Y * (↑(ρ ^ (-(1 : ℤ))) : IntMat2) = _
      rw [zpow_one, zpow_neg_one]
    rw [hflow]
    calc
      mat2Trace ((ρ : IntMat2) * (X * ((ρ : IntMat2) * Y * (↑ρ⁻¹ : IntMat2))))
          = mat2Trace (((ρ : IntMat2) * X * (ρ : IntMat2) * Y) * (↑ρ⁻¹ : IntMat2)) := by
            simp only [mul_assoc]
      _ = mat2Trace ((↑ρ⁻¹ : IntMat2) * ((ρ : IntMat2) * X * (ρ : IntMat2) * Y)) :=
            mat2Trace_mul_comm _ _
      _ = mat2Trace (((↑ρ⁻¹ : IntMat2) * (ρ : IntMat2)) * X * (ρ : IntMat2) * Y) := by
            simp only [mul_assoc]
      _ = mat2Trace (1 * X * (ρ : IntMat2) * Y) := by rw [Units.inv_mul]
      _ = mat2Trace ((X * (ρ : IntMat2)) * Y) := by rw [one_mul]
      _ = mat2Trace (Y * (X * (ρ : IntMat2))) := mat2Trace_mul_comm _ _
      _ = mat2Trace ((Y * X) * (ρ : IntMat2)) := by rw [mul_assoc]
      _ = mat2Trace ((ρ : IntMat2) * (Y * X)) := mat2Trace_mul_comm _ _

/-- `mat2KMSTrace` is genuinely non-tracial on noncommuting matrices (`1 ≠ 0`). -/
theorem mat2KMSTrace_nontracial :
    mat2KMSTrace (⟨matX⟩ * ⟨matY⟩) ≠ mat2KMSTrace (⟨matY⟩ * ⟨matX⟩) := by
  intro h
  have hv :
      mat2Trace ((ρ : IntMat2) * (⟨matX⟩ * ⟨matY⟩)) =
        mat2Trace ((ρ : IntMat2) * (⟨matY⟩ * ⟨matX⟩)) := h
  exact absurd hv (by decide)

/-- `mat2ModularFlow` acts nontrivially at `t = 1` (`0 ≠ 1`). -/
theorem mat2ModularFlow_nontrivial :
    mat2ModularFlow 1 ⟨matX⟩ ≠ ⟨matX⟩ := by
  intro h
  have h00 : (mat2ModularFlow 1 ⟨matX⟩).toMatrix 0 0 = (⟨matX⟩ : IntMat2).toMatrix 0 0 :=
    congrArg (fun M : IntMat2 => M.toMatrix 0 0) h
  change ((↑(ρ ^ (1 : ℤ)) : IntMat2) * ⟨matX⟩ * (↑(ρ ^ (-(1 : ℤ))) : IntMat2)).toMatrix 0 0 =
    (⟨matX⟩ : IntMat2).toMatrix 0 0 at h00
  rw [zpow_one, zpow_neg_one] at h00
  exact absurd h00 (by decide)

/-- Explicit Tomita reflection matrix `S = diag(1, -1)` satisfying `S² = 1` and `J(ρ) = ρ`. -/
def tomitaS : IntMat2 := ⟨mat2 1 0 0 (-1)⟩

theorem tomitaS_sq : tomitaS * tomitaS = 1 := by
  apply intMat2_ext <;> decide

/-- Explicit Tomita mirror involution `J(X) = S * star X * S` on `IntMat2`. -/
def mat2TomitaJ : TomitaMirrorInvolution IntMat2 where
  toFun X := tomitaS * star X * tomitaS
  map_add' X Y := by rw [star_add, mul_add, add_mul]
  map_mul_anti' X Y := by
    rw [star_mul]
    calc
      tomitaS * (star Y * star X) * tomitaS
          = tomitaS * (star Y * 1 * star X) * tomitaS := by rw [mul_one]
      _ = tomitaS * (star Y * (tomitaS * tomitaS) * star X) * tomitaS := by rw [tomitaS_sq]
      _ = (tomitaS * star Y * tomitaS) * (tomitaS * star X * tomitaS) := by
            simp only [mul_assoc]
  involutive' X := by
    have hSstar : star tomitaS = tomitaS := by
      apply intMat2_ext <;> decide
    rw [star_mul, star_mul, hSstar, star_star]
    calc
      tomitaS * (tomitaS * (X * tomitaS)) * tomitaS
          = (tomitaS * tomitaS) * X * (tomitaS * tomitaS) := by simp only [mul_assoc]
      _ = 1 * X * 1 := by rw [tomitaS_sq]
      _ = X := by rw [one_mul, mul_one]

theorem mat2TomitaJ_commutesWithStar : CommutesWithStar mat2TomitaJ := by
  intro X
  change tomitaS * star (star X) * tomitaS = star (tomitaS * star X * tomitaS)
  have hSstar : star tomitaS = tomitaS := by
    apply intMat2_ext <;> decide
  rw [star_mul, star_mul, hSstar, star_star, mul_assoc]

private theorem mat2TomitaJ_rho : mat2TomitaJ (ρ : IntMat2) = (ρ : IntMat2) := by
  change tomitaS * star (ρ : IntMat2) * tomitaS = (ρ : IntMat2)
  apply intMat2_ext <;> decide

private theorem mat2TomitaJ_unit_fixed (u : IntMat2ˣ)
    (hu : mat2TomitaJ (u : IntMat2) = (u : IntMat2)) :
    mat2TomitaJ (↑u⁻¹ : IntMat2) = (↑u⁻¹ : IntMat2) := by
  have hmul : mat2TomitaJ (↑u⁻¹ : IntMat2) * (u : IntMat2) = 1 := by
    calc
      mat2TomitaJ (↑u⁻¹ : IntMat2) * (u : IntMat2)
          = mat2TomitaJ (↑u⁻¹ : IntMat2) * mat2TomitaJ (u : IntMat2) := by rw [hu]
      _ = mat2TomitaJ ((u : IntMat2) * (↑u⁻¹ : IntMat2)) :=
            (mat2TomitaJ.map_mul_anti' _ _).symm
      _ = mat2TomitaJ 1 := by rw [Units.mul_inv]
      _ = 1 := mat2TomitaJ.map_one
  calc
    mat2TomitaJ (↑u⁻¹ : IntMat2)
        = mat2TomitaJ (↑u⁻¹ : IntMat2) * 1 := (mul_one _).symm
    _ = mat2TomitaJ (↑u⁻¹ : IntMat2) * ((u : IntMat2) * (↑u⁻¹ : IntMat2)) := by
          rw [Units.mul_inv]
    _ = (mat2TomitaJ (↑u⁻¹ : IntMat2) * (u : IntMat2)) * (↑u⁻¹ : IntMat2) :=
          (mul_assoc _ _ _).symm
    _ = 1 * (↑u⁻¹ : IntMat2) := by rw [hmul]
    _ = (↑u⁻¹ : IntMat2) := one_mul _

private theorem mat2TomitaJ_rho_pow :
    ∀ k : ℕ, mat2TomitaJ ((ρ : IntMat2) ^ k) = (ρ : IntMat2) ^ k
  | 0 => by rw [pow_zero, mat2TomitaJ.map_one]
  | k + 1 => by
      conv_lhs =>
        rw [pow_succ, mat2TomitaJ.map_mul_anti', mat2TomitaJ_rho, mat2TomitaJ_rho_pow k]
      rw [← pow_succ']

private theorem mat2TomitaJ_rho_zpow (n : ℤ) :
    mat2TomitaJ (↑(ρ ^ n) : IntMat2) = (↑(ρ ^ n) : IntMat2) := by
  cases n with
  | ofNat k =>
      change mat2TomitaJ ((ρ : IntMat2) ^ k) = (ρ : IntMat2) ^ k
      exact mat2TomitaJ_rho_pow k
  | negSucc k =>
      change mat2TomitaJ (↑((ρ ^ (k + 1))⁻¹) : IntMat2) = (↑((ρ ^ (k + 1))⁻¹) : IntMat2)
      apply mat2TomitaJ_unit_fixed (ρ ^ (k + 1))
      change mat2TomitaJ ((ρ : IntMat2) ^ (k + 1)) = (ρ : IntMat2) ^ (k + 1)
      exact mat2TomitaJ_rho_pow (k + 1)

/-- `mat2TomitaJ` reflects `mat2ModularFlow`: `J(σ_n(X)) = σ_{-n}(J(X))`. -/
theorem mat2TomitaJ_reflects : ReflectsModularFlow mat2TomitaJ mat2ModularFlow := by
  intro n X
  change mat2TomitaJ ((↑(ρ ^ n) : IntMat2) * X * (↑(ρ ^ (-n)) : IntMat2)) =
    (↑(ρ ^ (-n)) : IntMat2) * mat2TomitaJ X * (↑(ρ ^ (-(-n))) : IntMat2)
  rw [mat2TomitaJ.map_mul_anti', mat2TomitaJ.map_mul_anti', ← mul_assoc,
    mat2TomitaJ_rho_zpow (-n), mat2TomitaJ_rho_zpow n, neg_neg]

/-- Unitary swap matrix `w = [[0, 1], [1, 0]]` reversing `ρ` by conjugation. -/
def swapW : IntMat2ˣ where
  val := ⟨mat2 0 1 1 0⟩
  inv := ⟨mat2 0 1 1 0⟩
  val_inv := by apply intMat2_ext <;> decide
  inv_val := by apply intMat2_ext <;> decide

theorem swapW_unitary_left : (swapW : IntMat2) * star (swapW : IntMat2) = 1 := by
  apply intMat2_ext <;> decide

theorem swapW_unitary_right : star (swapW : IntMat2) * (swapW : IntMat2) = 1 := by
  apply intMat2_ext <;> decide

/-- Explicit nontrivial inner Connes cocycle on `mat2ModularFlow`. -/
def mat2InnerCocycle : AlgebraicConnesCocycle mat2ModularFlow :=
  innerCocycle (σ := mat2ModularFlow) swapW swapW_unitary_left swapW_unitary_right

theorem mat2InnerCocycle_nontrivial : mat2InnerCocycle.u 1 ≠ 1 := by
  intro h
  have h00 : (mat2InnerCocycle.u 1).toMatrix 0 0 = (1 : IntMat2).toMatrix 0 0 :=
    congrArg (fun M : IntMat2 => M.toMatrix 0 0) h
  change ((swapW : IntMat2) * ((↑(ρ ^ (1 : ℤ)) : IntMat2) * star (swapW : IntMat2) *
    (↑(ρ ^ (-(1 : ℤ))) : IntMat2))).toMatrix 0 0 = (1 : IntMat2).toMatrix 0 0 at h00
  rw [zpow_one, zpow_neg_one] at h00
  exact absurd h00 (by decide)

theorem mat2InnerCocycle_reverses_flow (X : IntMat2) :
    perturbedFlow mat2InnerCocycle 1 X = mat2ModularFlow (-1) X := by
  rw [mat2InnerCocycle, innerCocycle_perturbedFlow]
  have hstar : star (swapW : IntMat2) = (swapW : IntMat2) := by
    apply intMat2_ext <;> decide
  have hconj1 :
      (swapW : IntMat2) * (ρ : IntMat2) * (swapW : IntMat2) = (↑ρ⁻¹ : IntMat2) := by
    apply intMat2_ext <;> decide
  have hconj2 :
      (swapW : IntMat2) * (↑ρ⁻¹ : IntMat2) * (swapW : IntMat2) = (ρ : IntMat2) := by
    apply intMat2_ext <;> decide
  have hm1 : mat2ModularFlow 1 ((swapW : IntMat2) * X * (swapW : IntMat2)) =
      (ρ : IntMat2) * ((swapW : IntMat2) * X * (swapW : IntMat2)) * (↑ρ⁻¹ : IntMat2) := by
    change (↑(ρ ^ (1 : ℤ)) : IntMat2) * ((swapW : IntMat2) * X * (swapW : IntMat2)) *
      (↑(ρ ^ (-(1 : ℤ))) : IntMat2) = _
    rw [zpow_one, zpow_neg_one]
  have hmm1 : mat2ModularFlow (-1) X = (↑ρ⁻¹ : IntMat2) * X * (ρ : IntMat2) := by
    change (↑(ρ ^ (-(1 : ℤ))) : IntMat2) * X * (↑(ρ ^ (-(-(1 : ℤ)))) : IntMat2) = _
    rw [neg_neg, zpow_one, zpow_neg_one]
  rw [hstar, hm1, hmm1]
  calc
    (swapW : IntMat2) * ((ρ : IntMat2) * ((swapW : IntMat2) * X * (swapW : IntMat2)) *
        (↑ρ⁻¹ : IntMat2)) * (swapW : IntMat2)
        = ((swapW : IntMat2) * (ρ : IntMat2) * (swapW : IntMat2)) * X *
            ((swapW : IntMat2) * (↑ρ⁻¹ : IntMat2) * (swapW : IntMat2)) := by
          simp only [mul_assoc]
    _ = (↑ρ⁻¹ : IntMat2) * X * (ρ : IntMat2) := by rw [hconj1, hconj2]

/-- Concrete non-unitary `SL₂(ℤ)` shear matrix `[[1, 1], [0, 1]]` witnessing
`conjInnerFlow` on non-unitary elements. -/
def ρ_shear_mat : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 1 1 0 1

def ρ_shear : IntMat2ˣ where
  val := ⟨ρ_shear_mat⟩
  inv := ⟨mat2 1 (-1) 0 1⟩
  val_inv := by apply intMat2_ext <;> decide
  inv_val := by apply intMat2_ext <;> decide

theorem conjInnerFlow_nontrivial :
    conjInnerFlow ρ_shear 1 ⟨matX⟩ ≠ ⟨matX⟩ := by
  intro h
  have h01 : (conjInnerFlow ρ_shear 1 ⟨matX⟩).toMatrix 0 1 = (⟨matX⟩ : IntMat2).toMatrix 0 1 :=
    congrArg (fun M : IntMat2 => M.toMatrix 0 1) h
  change ((↑(ρ_shear ^ (1 : ℤ)) : IntMat2) * ⟨matX⟩ *
    (↑((ρ_shear ^ (1 : ℤ))⁻¹) : IntMat2)).toMatrix 0 1 = (⟨matX⟩ : IntMat2).toMatrix 0 1 at h01
  rw [zpow_one] at h01
  exact absurd h01 (by decide)

end InfoGeometry.Modular.ConstructiveAlgebraicConnesCocycle
