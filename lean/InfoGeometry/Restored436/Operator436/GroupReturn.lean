/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Basic

@[expose] public section

/-!
# Twisted return for a finite sequence of group transports

The products multiply each new edge on the left. A sequence indexed by natural
numbers is restricted to the vertices 0 through n in every hypothesis.
-/

set_option autoImplicit false

namespace InfoGeometry.Arithmetic.Transport

variable {G : Type*} [Group G]

def orderedProduct (A : ℕ → G) : ℕ → G
  | 0 => 1
  | i + 1 => A i * orderedProduct A i

@[simp] theorem orderedProduct_zero (A : ℕ → G) : orderedProduct A 0 = 1 := rfl

@[simp] theorem orderedProduct_succ (A : ℕ → G) (i : ℕ) :
    orderedProduct A (i + 1) = A i * orderedProduct A i := rfl

/-- Transport reconstructed from the two ordered products. -/
def returnPath (A B : ℕ → G) (x : G) (i : ℕ) : G :=
  orderedProduct B i * x * (orderedProduct A i)⁻¹

@[simp] theorem returnPath_zero (A B : ℕ → G) (x : G) : returnPath A B x 0 = x := by
  simp [returnPath]

theorem returnPath_step (A B : ℕ → G) (x : G) (i : ℕ) :
    B i * returnPath A B x i = returnPath A B x (i + 1) * A i := by
  simp [returnPath, mul_assoc]

/-- Every compatible path has this formula at each of its vertices. -/
theorem compatible_path_unique (A B h : ℕ → G) (x : G) (n : ℕ)
    (hzero : h 0 = x) (hstep : ∀ i < n, B i * h i = h (i + 1) * A i) :
    ∀ i ≤ n, h i = returnPath A B x i := by
  intro i
  induction i with
  | zero => intro _; simpa using hzero
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have he := hstep i (by omega)
    calc
      h (i + 1) = B i * h i * (A i)⁻¹ := by rw [he]; simp [mul_assoc]
      _ = returnPath A B x (i + 1) := by
        rw [hprev, returnPath_step]
        simp [mul_assoc]

/-- The twist can be any set map. No homomorphism condition is required. -/
theorem twisted_return_iff (A B : ℕ → G) (σ : G → G) (x : G) (n : ℕ) :
    (∃ h : ℕ → G, h 0 = x ∧ h n = σ x ∧
      ∀ i < n, B i * h i = h (i + 1) * A i) ↔
      orderedProduct B n = σ x * orderedProduct A n * x⁻¹ := by
  constructor
  · rintro ⟨h, hz, hn, hs⟩
    have he := compatible_path_unique A B h x n hz hs n le_rfl
    rw [hn, returnPath] at he
    have hm := congrArg (fun t => t * orderedProduct A n * x⁻¹) he
    simpa [mul_assoc] using hm.symm
  · intro he
    refine ⟨returnPath A B x, returnPath_zero A B x, ?_, ?_⟩
    · simp [returnPath, he, mul_assoc]
    · intro i _
      exact returnPath_step A B x i

/-- Ordinary closed return is equality up to conjugation by the initial value. -/
theorem closed_return_iff (A B : ℕ → G) (x : G) (n : ℕ) :
    (∃ h : ℕ → G, h 0 = x ∧ h n = x ∧
      ∀ i < n, B i * h i = h (i + 1) * A i) ↔
      orderedProduct B n = x * orderedProduct A n * x⁻¹ :=
  twisted_return_iff A B id x n

end InfoGeometry.Arithmetic.Transport
