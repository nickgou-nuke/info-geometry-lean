/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Group.Units.Defs

set_option autoImplicit false

namespace InfoGeometry.Canonical

/-! ### 1. Connes Radon–Nikodym 1-Cocycle Identities in AlgEquiv (Zero New Types) -/

/-- Connes cocycle at t = 0 evaluates to 1:
    If u(s + t) = u(s) * σ(s)(u(t)) for all s, t ∈ ℝ, then u(0) = 1 -/
theorem connes_cocycle_zero {R : Type*} [Ring R] [Algebra ℂ R]
    (σ : ℝ → (R ≃ₐ[ℂ] R)) (u : ℝ → Rˣ)
    (h_cocycle : ∀ s t : ℝ, (u (s + t) : R) = (u s : R) * σ s (u t : R))
    (h_sigma_zero : ∀ x : R, σ 0 x = x) :
    (u 0 : R) = 1 := by
  have h00 := h_cocycle 0 0
  rw [zero_add, h_sigma_zero] at h00
  calc (u 0 : R)
    _ = ((u 0 : R) * (u 0 : R)) * (↑(u 0)⁻¹ : R) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
    _ = (u 0 : R) * (↑(u 0)⁻¹ : R) := by rw [← h00]
    _ = 1 := Units.mul_inv (u 0)

/-- Inverse cocycle shift formula: u(-t) = σ(-t)(u(t)⁻¹) -/
theorem connes_cocycle_neg {R : Type*} [Ring R] [Algebra ℂ R]
    (σ : ℝ → (R ≃ₐ[ℂ] R)) (u : ℝ → Rˣ)
    (h_cocycle : ∀ s t : ℝ, (u (s + t) : R) = (u s : R) * σ s (u t : R))
    (h_sigma_zero : ∀ x : R, σ 0 x = x) (t : ℝ) :
    (u (-t) : R) = σ (-t) (↑(u t)⁻¹ : R) := by
  have h0 := connes_cocycle_zero σ u h_cocycle h_sigma_zero
  have hneg := h_cocycle (-t) t
  rw [neg_add_cancel, h0] at hneg
  have h_inv_prod : σ (-t) (u t : R) * σ (-t) (↑(u t)⁻¹ : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc (u (-t) : R)
    _ = (u (-t) : R) * (σ (-t) (u t : R) * σ (-t) (↑(u t)⁻¹ : R)) := by rw [h_inv_prod, mul_one]
    _ = ((u (-t) : R) * σ (-t) (u t : R)) * σ (-t) (↑(u t)⁻¹ : R) := by rw [mul_assoc]
    _ = 1 * σ (-t) (↑(u t)⁻¹ : R) := by rw [← hneg]
    _ = σ (-t) (↑(u t)⁻¹ : R) := one_mul _

/-- Inner-equivalence of modular flows:
    For σ_ψ(t)(x) := u(t) * σ_ω(t)(x) * u(t)⁻¹, if σ_ω is a 1-parameter group of AlgEquivs
    and u satisfies Connes' 1-cocycle identity, then σ_ψ satisfies the 1-parameter group law:
        σ_ψ(s + t)(x) = σ_ψ(s)(σ_ψ(t)(x)) -/
theorem connes_twisted_flow_group_law {R : Type*} [Ring R] [Algebra ℂ R]
    (σ_ω : ℝ → (R ≃ₐ[ℂ] R)) (u : ℝ → Rˣ)
    (h_group : ∀ s t : ℝ, ∀ x : R, σ_ω (s + t) x = σ_ω s (σ_ω t x))
    (h_cocycle : ∀ s t : ℝ, (u (s + t) : R) = (u s : R) * σ_ω s (u t : R))
    (s t : ℝ) (x : R) :
    (u (s + t) : R) * σ_ω (s + t) x * (↑(u (s + t))⁻¹ : R) =
    (u s : R) * σ_ω s ((u t : R) * σ_ω t x * (↑(u t)⁻¹ : R)) * (↑(u s)⁻¹ : R) := by
  have h_inv_cocycle : (↑(u (s + t))⁻¹ : R) = σ_ω s (↑(u t)⁻¹ : R) * (↑(u s)⁻¹ : R) := by
    apply Units.inv_eq_of_mul_eq_one_right
    calc (u (s + t) : R) * (σ_ω s (↑(u t)⁻¹ : R) * (↑(u s)⁻¹ : R))
      _ = ((u s : R) * σ_ω s (u t : R)) * (σ_ω s (↑(u t)⁻¹ : R) * (↑(u s)⁻¹ : R)) := by
          rw [h_cocycle s t]
      _ = (u s : R) * ((σ_ω s (u t : R) * σ_ω s (↑(u t)⁻¹ : R)) * (↑(u s)⁻¹ : R)) := by
          simp only [mul_assoc]
      _ = (u s : R) * ((σ_ω s ((u t : R) * (↑(u t)⁻¹ : R))) * (↑(u s)⁻¹ : R)) := by
          rw [← map_mul]
      _ = (u s : R) * (1 * (↑(u s)⁻¹ : R)) := by
          rw [Units.mul_inv, map_one]
      _ = 1 := by rw [one_mul, Units.mul_inv]
  rw [h_cocycle s t, h_group s t x, h_inv_cocycle]
  simp only [map_mul, mul_assoc]

/-- Chain rule for Connes Radon–Nikodym cocycles:
    If v(t) = (Dφ : Dψ)_t is a 1-cocycle for the twisted flow σ_ψ(t)(x) = u(t) * σ_ω(t)(x) * u(t)⁻¹,
    and u(t) = (Dψ : Dω)_t is a 1-cocycle for σ_ω(t), then the product w(t) = v(t) * u(t)
    satisfies the exact 1-cocycle identity for σ_ω(t):
        w(s + t) = w(s) * σ_ω(s)(w(t)) -/
theorem connes_cocycle_chain_rule {R : Type*} [Ring R] [Algebra ℂ R]
    (σ_ω : ℝ → (R ≃ₐ[ℂ] R)) (u v : ℝ → Rˣ)
    (hu : ∀ s t : ℝ, (u (s + t) : R) = (u s : R) * σ_ω s (u t : R))
    (hv : ∀ s t : ℝ, (v (s + t) : R) =
      (v s : R) * ((u s : R) * σ_ω s (v t : R) * (↑(u s)⁻¹ : R)))
    (s t : ℝ) :
    ((v (s + t) * u (s + t) : Rˣ) : R) =
    ((v s * u s : Rˣ) : R) * σ_ω s ((v t * u t : Rˣ) : R) := by
  simp only [Units.val_mul]
  rw [hv s t, hu s t]
  calc (v s : R) * ((u s : R) * σ_ω s (v t : R) * (↑(u s)⁻¹ : R)) * ((u s : R) * σ_ω s (u t : R))
    _ = (v s : R) * ((u s : R) * (σ_ω s (v t : R) * (((↑(u s)⁻¹ : R) * (u s : R)) * σ_ω s (u t : R)))) := by
        simp only [mul_assoc]
    _ = (v s : R) * ((u s : R) * (σ_ω s (v t : R) * (1 * σ_ω s (u t : R)))) := by
        rw [Units.inv_mul]
    _ = ((v s : R) * (u s : R)) * (σ_ω s (v t : R) * σ_ω s (u t : R)) := by
        simp only [one_mul, mul_assoc]
    _ = ((v s : R) * (u s : R)) * σ_ω s ((v t : R) * (u t : R)) := by
        have h_map : ∀ {a b : R}, (σ_ω s : R →+* R) (a * b) = (σ_ω s : R →+* R) a * (σ_ω s : R →+* R) b := by
          intro a b
          exact RingHom.map_mul _ _ _
        calc
          ((v s : R) * (u s : R)) * (σ_ω s (v t : R) * σ_ω s (u t : R))
            = ((v s : R) * (u s : R)) * ((σ_ω s : R →+* R) (v t : R) * (σ_ω s : R →+* R) (u t : R)) := by rfl
          _ = ((v s : R) * (u s : R)) * (σ_ω s : R →+* R) ((v t : R) * (u t : R)) := by
            rw [h_map]
          _ = ((v s : R) * (u s : R)) * σ_ω s ((v t : R) * (u t : R)) := by rfl

/-- Transport of noncommutative Möbius/Cayley elements under Connes cocycle conjugation:
    Twisting by σ_ψ(t)(x) = u(t) * σ_ω(t)(x) * u(t)⁻¹ conjugates units cleanly -/
theorem connes_cocycle_conj_inverse {R : Type*} [Ring R] [Algebra ℂ R]
    (σ_ω : ℝ → (R ≃ₐ[ℂ] R)) (u : ℝ → Rˣ) (t : ℝ) (x : R) (hx : IsUnit x) :
    (u t : R) * σ_ω t (Ring.inverse x) * (↑(u t)⁻¹ : R) =
    Ring.inverse ((u t : R) * σ_ω t x * (↑(u t)⁻¹ : R)) := by
  rcases hx with ⟨w, rfl⟩
  rw [Ring.inverse_unit w]
  let a : Rˣ := u t * Units.map (σ_ω t).toMonoidHom w * (u t)⁻¹
  have ha : (a : R) = (u t : R) * σ_ω t (w : R) * (↑(u t)⁻¹ : R) := rfl
  calc
    (u t : R) * σ_ω t (↑w⁻¹ : R) * (↑(u t)⁻¹ : R) = (↑(a⁻¹) : R) := by
      simp [a, mul_assoc]
    _ = Ring.inverse (a : R) := (Ring.inverse_unit a).symm
    _ = Ring.inverse ((u t : R) * σ_ω t (w : R) * (↑(u t)⁻¹ : R)) := by rw [ha]

/-! ### 2. Concrete 2 x 2 Matrix Witness for Inner-Equivalence & Cocycle Twist -/

/-- Concrete 2x2 verification that a diagonal Connes cocycle u_1 = diag(1, -1)
    twists a tracial flow σ_ω = id into a non-trivial inner automorphism σ_ψ(X) = u_1 X u_1⁻¹
    satisfying the involutive cocycle law u_1 * u_1 = 1 -/
theorem matrix2_connes_cocycle_twist_witness :
    (let u1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1];
     let X : Matrix (Fin 2) (Fin 2) ℂ := !![2, 3; 5, 7];
     u1 * u1 = 1 ∧ u1 * X * u1 = !![2, -3; -5, 7]) := by
  dsimp
  constructor
  · ext i j
    match i, j with
    | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    match i, j with
    | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
    | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]

private def connesDiagC : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def connesShiftC : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem connes_matrix2_noncommute :
    connesDiagC * connesShiftC ≠ connesShiftC * connesDiagC := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [connesDiagC, connesShiftC, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hre : (1 : ℝ) = -1 := by simpa using congrArg Complex.re h01
  exact absurd hre (ne_of_gt ((neg_lt_zero.mpr zero_lt_one).trans zero_lt_one))

end InfoGeometry.Canonical
