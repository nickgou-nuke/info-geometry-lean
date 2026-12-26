/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic

/-!
# Compatible arithmetic towers

The inverse limit of a sequence of additive groups with specified transition
maps. These constructions apply to norm-compatible class groups once their
norm maps have been provided.
-/

namespace InfoGeometry.NumberTheory.IwasawaTower

variable (G : ℕ → Type*) [∀ n, AddCommGroup (G n)]
variable (N : ∀ n, G (n + 1) →+ G n)

/-- The subgroup of compatible sequences for the transition maps. -/
def compatible : AddSubgroup (∀ n, G n) where
  carrier := {x | ∀ n, N n (x (n + 1)) = x n}
  zero_mem' := by intro n; exact map_zero (N n)
  add_mem' := by
    intro x y hx hy n
    exact (map_add (N n) _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
  neg_mem' := by
    intro x hx n
    exact (map_neg (N n) _).trans (congrArg Neg.neg (hx n))

/-- The inverse limit, as a group of compatible sequences. -/
abbrev Limit := (compatible G N)

/-- Projection onto a finite layer. -/
def projection (n : ℕ) : Limit G N →+ G n where
  toFun x := x.1 n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem projection_compat (x : Limit G N) (n : ℕ) :
    N n (projection G N (n + 1) x) = projection G N n x :=
  x.2 n

/-- A compatible family of homomorphisms induces a map into the limit. -/
def lift {A : Type*} [AddCommGroup A] (f : ∀ n, A →+ G n)
    (hf : ∀ n a, N n (f (n + 1) a) = f n a) : A →+ Limit G N where
  toFun a := ⟨fun n => f n a, fun n => hf n a⟩
  map_zero' := by ext n; exact map_zero (f n)
  map_add' a b := by ext n; exact map_add (f n) a b

@[simp] theorem projection_lift {A : Type*} [AddCommGroup A]
    (f : ∀ n, A →+ G n) (hf : ∀ n a, N n (f (n + 1) a) = f n a)
    (n : ℕ) (a : A) : projection G N n (lift G N f hf a) = f n a := rfl

theorem limit_ext {x y : Limit G N}
    (h : ∀ n, projection G N n x = projection G N n y) : x = y := by
  apply Subtype.ext
  funext n
  exact h n

/-- A family of endomorphisms commuting with the transition maps acts on
compatible sequences. This applies to Galois actions when norm equivariance
has been established for the chosen tower. -/
def mapLimit (f : ∀ n, G n →+ G n)
    (hf : ∀ n x, N n (f (n + 1) x) = f n (N n x)) :
    Limit G N →+ Limit G N :=
  lift G N (fun n => (f n).comp (projection G N n)) (by
    intro n x
    exact (hf n _).trans (congrArg (f n) (projection_compat G N x n)))

@[simp] theorem projection_mapLimit (f : ∀ n, G n →+ G n)
    (hf : ∀ n x, N n (f (n + 1) x) = f n (N n x))
    (n : ℕ) (x : Limit G N) :
    projection G N n (mapLimit G N f hf x) = f n (projection G N n x) := rfl

/-- The usual eventual valuation expression. The constant may be negative. -/
def growth (p : ℕ) (μ lam : ℕ) (ν : ℤ) (n : ℕ) : ℤ :=
  (μ : ℤ) * (p : ℤ)^n + (lam : ℤ) * n + ν

/-- The increment of the growth expression is independent of the constant. -/
theorem growth_step (p μ lam : ℕ) (ν : ℤ) (n : ℕ) :
    growth p μ lam ν (n + 1) - growth p μ lam ν n =
      (μ : ℤ) * (p : ℤ)^n * ((p : ℤ) - 1) + lam := by
  simp only [growth, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem growth_second_difference (p μ lam : ℕ) (ν : ℤ) (n : ℕ) :
    (growth p μ lam ν (n + 2) - growth p μ lam ν (n + 1)) -
      (growth p μ lam ν (n + 1) - growth p μ lam ν n) =
      (μ : ℤ) * (p : ℤ)^n * ((p : ℤ) - 1)^2 := by
  rw [show n + 2 = (n + 1) + 1 by omega, growth_step, growth_step]
  simp only [pow_succ]
  ring

/-- Three consecutive values determine the invariants when p is at least two. -/
theorem growth_parameters_unique (p : ℕ) (hp : 2 ≤ p)
    (μ lam : ℕ) (ν : ℤ) (μ' lam' : ℕ) (ν' : ℤ) (n : ℕ)
    (h₀ : growth p μ lam ν n = growth p μ' lam' ν' n)
    (h₁ : growth p μ lam ν (n + 1) = growth p μ' lam' ν' (n + 1))
    (h₂ : growth p μ lam ν (n + 2) = growth p μ' lam' ν' (n + 2)) :
    μ = μ' ∧ lam = lam' ∧ ν = ν' := by
  have hd := growth_second_difference p μ lam ν n
  have hd' := growth_second_difference p μ' lam' ν' n
  rw [h₀, h₁, h₂] at hd
  have he : (μ : ℤ) * ((p : ℤ)^n * ((p : ℤ) - 1)^2) =
      (μ' : ℤ) * ((p : ℤ)^n * ((p : ℤ) - 1)^2) := by
    calc
      _ = (μ : ℤ) * (p : ℤ)^n * ((p : ℤ) - 1)^2 := by ring
      _ = _ := hd.symm.trans hd'
      _ = _ := by ring
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hp1 : (p : ℤ) - 1 ≠ 0 := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp
    omega
  have hm : μ = μ' := by
    exact_mod_cast (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hp0)
      (pow_ne_zero _ hp1)) he)
  subst μ'
  have hl : lam = lam' := by
    have hs := growth_step p μ lam ν n
    have hs' := growth_step p μ lam' ν' n
    rw [h₀, h₁] at hs
    have : (lam : ℤ) = lam' := by linarith
    exact_mod_cast this
  subst lam'
  have hv : ν = ν' := by
    unfold growth at h₀
    linarith
  exact ⟨rfl, rfl, hv⟩

end InfoGeometry.NumberTheory.IwasawaTower
