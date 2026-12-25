/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Dually Flat BKM Midpoint Curvature, Tomita Modular Action, and Uhlmann Frame-Dragging

Purely noncommutative, representation-free formalization over arbitrary associative rings
`[Ring A]`, `[StarRing A]`, and `[Algebra ℝ A]` (zero `sorry`, `admit`, or custom axioms):

1. **Dually Flat Midpoint Curvature & Codazzi Symmetry (`R⁰ = -[K_X, K_Y]`)**:
   Given primal and dual flat connection operators `a_X, b_X`, their symmetric Levi-Civita
   midpoint `midConn a b = (1/2) • (a + b)` and Amari–Chentsov difference tensor
   `diffConn a b = (1/2) • (a - b)` obey exact commutator splitting identities.
   Whenever `comm a_X a_Y = 0` and `comm b_X b_Y = 0`, the Levi-Civita curvature satisfies
   `comm (midConn aX bX) (midConn aY bY) = -comm (diffConn aX bX) (diffConn aY bY)`
   together with automatic Codazzi symmetry.
2. **Tomita–Takesaki Modular Automorphism Action (`Δ(X) = ρ X ρ⁻¹`)**:
   Algebraic homomorphism, inverse symmetry, fixed-point characterization (`Δ(X) = X ↔ ρ X = X ρ`),
   and cyclic trace invariance for the relative modular action behind `f_BKM(Δ)`.
3. **Uhlmann Purification Bundle & Frame-Dragging Holonomy Curvature**:
   Right unitary gauge invariance of `purifyProj W = W * star W`, unit-conjugation
   covariance of non-abelian curvature `[D_X, D_Y]`, and the exact algebraic Bianchi identity.
-/

namespace InfoGeometry.OperatorAlgebra.DuallyFlatBKMCurvatureUhlmann

/-! ## Part 1: Dually Flat Midpoint Curvature `R⁰ = -[K_X, K_Y]` & Codazzi Symmetry -/

section DuallyFlatCurvature

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Operator commutator `[a, b] = a * b - b * a` representing covariant curvature/torsion brackets. -/
def comm (a b : A) : A := a * b - b * a

/-- Symmetric Levi-Civita midpoint connection `∇⁰ = (1/2) (∇ + ∇*)`. -/
noncomputable def midConn (a b : A) : A := (1 / 2 : ℝ) • (a + b)

/-- Amari–Chentsov / noncommutative connection mismatch tensor `K = (1/2) (∇ - ∇*)`. -/
noncomputable def diffConn (a b : A) : A := (1 / 2 : ℝ) • (a - b)

private lemma half_add_half_eq_one :
    algebraMap ℝ A (1 / 2 : ℝ) + algebraMap ℝ A (1 / 2 : ℝ) = 1 := by
  have h : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  rw [← map_add, h, map_one]

private lemma two_mul_quarter_eq_half :
    algebraMap ℝ A (1 / 2 : ℝ) * algebraMap ℝ A (1 / 2 : ℝ) +
      algebraMap ℝ A (1 / 2 : ℝ) * algebraMap ℝ A (1 / 2 : ℝ) =
      algebraMap ℝ A (1 / 2 : ℝ) := by
  have h : (1 / 2 : ℝ) * (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [← map_mul, ← map_add, h]

/-- **Exact Dually Flat Averaging Identity**:
`(1/2) • ([aX, aY] + [bX, bY]) = [mid(aX,bX), mid(aY,bY)] + [diff(aX,bX), diff(aY,bY)]`. -/
theorem duallyFlat_midpoint_identity (aX aY bX bY : A) :
    (1 / 2 : ℝ) • (comm aX aY + comm bX bY) =
      comm (midConn aX bX) (midConn aY bY) + comm (diffConn aX bX) (diffConn aY bY) := by
  let h : A := algebraMap ℝ A (1 / 2 : ℝ)
  have h2 : h * h + h * h = h := two_mul_quarter_eq_half
  have hc1 : ∀ x : A, x * h = h * x := fun x => (Algebra.commutes (1 / 2 : ℝ) x).symm
  dsimp only [comm, midConn, diffConn]
  simp only [Algebra.smul_def]
  change h * ((aX * aY - aY * aX) + (bX * bY - bY * bX)) =
    ((h * (aX + bX)) * (h * (aY + bY)) - (h * (aY + bY)) * (h * (aX + bX))) +
    ((h * (aX - bX)) * (h * (aY - bY)) - (h * (aY - bY)) * (h * (aX - bX)))
  have hexp :
      ((h * (aX + bX)) * (h * (aY + bY)) - (h * (aY + bY)) * (h * (aX + bX))) +
      ((h * (aX - bX)) * (h * (aY - bY)) - (h * (aY - bY)) * (h * (aX - bX))) =
        (h * h + h * h) * ((aX * aY - aY * aX) + (bX * bY - bY * bX)) := by
    calc
      ((h * (aX + bX)) * (h * (aY + bY)) - (h * (aY + bY)) * (h * (aX + bX))) +
          ((h * (aX - bX)) * (h * (aY - bY)) - (h * (aY - bY)) * (h * (aX - bX)))
          = (h * ((aX + bX) * h) * (aY + bY) - h * ((aY + bY) * h) * (aX + bX)) +
              (h * ((aX - bX) * h) * (aY - bY) - h * ((aY - bY) * h) * (aX - bX)) := by
            noncomm_ring
      _ = (h * (h * (aX + bX)) * (aY + bY) - h * (h * (aY + bY)) * (aX + bX)) +
            (h * (h * (aX - bX)) * (aY - bY) - h * (h * (aY - bY)) * (aX - bX)) := by
            rw [hc1 (aX + bX), hc1 (aY + bY), hc1 (aX - bX), hc1 (aY - bY)]
      _ = (h * h + h * h) * ((aX * aY - aY * aX) + (bX * bY - bY * bX)) := by noncomm_ring
  rw [hexp, h2]

/-- **Exact Dually Flat Codazzi Identity**:
`(1/2) • ([aX, aY] - [bX, bY]) = [mid(aX,bX), diff(aY,bY)] + [diff(aX,bX), mid(aY,bY)]`. -/
theorem duallyFlat_codazzi_identity (aX aY bX bY : A) :
    (1 / 2 : ℝ) • (comm aX aY - comm bX bY) =
      comm (midConn aX bX) (diffConn aY bY) + comm (diffConn aX bX) (midConn aY bY) := by
  let h : A := algebraMap ℝ A (1 / 2 : ℝ)
  have h2 : h * h + h * h = h := two_mul_quarter_eq_half
  have hc1 : ∀ x : A, x * h = h * x := fun x => (Algebra.commutes (1 / 2 : ℝ) x).symm
  dsimp only [comm, midConn, diffConn]
  simp only [Algebra.smul_def]
  change h * ((aX * aY - aY * aX) - (bX * bY - bY * bX)) =
    ((h * (aX + bX)) * (h * (aY - bY)) - (h * (aY - bY)) * (h * (aX + bX))) +
    ((h * (aX - bX)) * (h * (aY + bY)) - (h * (aY + bY)) * (h * (aX - bX)))
  have hexp :
      ((h * (aX + bX)) * (h * (aY - bY)) - (h * (aY - bY)) * (h * (aX + bX))) +
      ((h * (aX - bX)) * (h * (aY + bY)) - (h * (aY + bY)) * (h * (aX - bX))) =
        (h * h + h * h) * ((aX * aY - aY * aX) - (bX * bY - bY * bX)) := by
    calc
      ((h * (aX + bX)) * (h * (aY - bY)) - (h * (aY - bY)) * (h * (aX + bX))) +
          ((h * (aX - bX)) * (h * (aY + bY)) - (h * (aY + bY)) * (h * (aX - bX)))
          = (h * ((aX + bX) * h) * (aY - bY) - h * ((aY - bY) * h) * (aX + bX)) +
              (h * ((aX - bX) * h) * (aY + bY) - h * ((aY + bY) * h) * (aX - bX)) := by
            noncomm_ring
      _ = (h * (h * (aX + bX)) * (aY - bY) - h * (h * (aY - bY)) * (aX + bX)) +
            (h * (h * (aX - bX)) * (aY + bY) - h * (h * (aY + bY)) * (aX - bX)) := by
            rw [hc1 (aX + bX), hc1 (aY - bY), hc1 (aX - bX), hc1 (aY + bY)]
      _ = (h * h + h * h) * ((aX * aY - aY * aX) - (bX * bY - bY * bX)) := by noncomm_ring
  rw [hexp, h2]

/-- **Dually Flat Midpoint Curvature Theorem (`R⁰(X,Y) = -[K_X, K_Y]`)**:
If primal (`[aX, aY] = 0`) and dual (`[bX, bY] = 0`) connections are flat, then the
Levi-Civita midpoint curvature equals minus the commutator of the Amari–Chentsov tensor
`K = (1/2)(∇ - ∇*)`. -/
theorem duallyFlat_midpoint_curvature {aX aY bX bY : A}
    (ha : comm aX aY = 0) (hb : comm bX bY = 0) :
    comm (midConn aX bX) (midConn aY bY) = -comm (diffConn aX bX) (diffConn aY bY) := by
  have h := duallyFlat_midpoint_identity aX aY bX bY
  rw [ha, hb, add_zero, smul_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- **Automatic Codazzi Symmetry** from dual flatness (`[∇,∇] = [∇*,∇*] = 0`). -/
theorem duallyFlat_codazzi_symmetry {aX aY bX bY : A}
    (ha : comm aX aY = 0) (hb : comm bX bY = 0) :
    comm (midConn aX bX) (diffConn aY bY) + comm (diffConn aX bX) (midConn aY bY) = 0 := by
  have h := duallyFlat_codazzi_identity aX aY bX bY
  rw [ha, hb, sub_self, smul_zero] at h
  exact h.symm

end DuallyFlatCurvature

/-! ## Part 2: Tomita–Takesaki Modular Operator Action `Δ(X) = ρ X ρ⁻¹` -/

section ModularAction

variable {A : Type*} [Ring A]

/-- Relative modular automorphism action `Δ(X) = ρ * X * ρ_inv` on observable `X`. -/
def modAction (ρ ρ_inv X : A) : A := ρ * X * ρ_inv

theorem modAction_one (ρ ρ_inv : A) (hright : ρ * ρ_inv = 1) :
    modAction ρ ρ_inv 1 = 1 := by
  dsimp only [modAction]
  rw [mul_one, hright]

theorem modAction_mul (ρ ρ_inv X Y : A) (hinv : ρ_inv * ρ = 1) :
    modAction ρ ρ_inv (X * Y) = modAction ρ ρ_inv X * modAction ρ ρ_inv Y := by
  dsimp only [modAction]
  calc
    ρ * (X * Y) * ρ_inv = ρ * X * 1 * Y * ρ_inv := by simp only [mul_one, mul_assoc]
    _ = ρ * X * (ρ_inv * ρ) * Y * ρ_inv := by rw [hinv]
    _ = (ρ * X * ρ_inv) * (ρ * Y * ρ_inv) := by noncomm_ring

theorem modAction_inv (ρ ρ_inv X : A) (hleft : ρ_inv * ρ = 1) :
    modAction ρ_inv ρ (modAction ρ ρ_inv X) = X := by
  dsimp only [modAction]
  calc
    ρ_inv * (ρ * X * ρ_inv) * ρ = (ρ_inv * ρ) * X * (ρ_inv * ρ) := by noncomm_ring
    _ = 1 * X * 1 := by rw [hleft]
    _ = X := by simp

/-- Fixed points of the modular operator (`Δ(X) = X`) are precisely observables
commuting with the state `ρ` (trivial modular flow ↔ diagonal commutativity). -/
theorem modAction_fixed_iff_comm {ρ ρ_inv X : A}
    (hleft : ρ_inv * ρ = 1) (hright : ρ * ρ_inv = 1) :
    modAction ρ ρ_inv X = X ↔ ρ * X = X * ρ := by
  dsimp only [modAction]
  constructor
  · intro h
    calc
      ρ * X = (ρ * X) * 1 := by rw [mul_one]
      _ = (ρ * X) * (ρ_inv * ρ) := by rw [hleft]
      _ = (ρ * X * ρ_inv) * ρ := by rw [← mul_assoc]
      _ = X * ρ := by rw [h]
  · intro hcomm
    rw [hcomm, mul_assoc, hright, mul_one]

/-- Exact link between `Δ - I` (numerator of `f_BKM(Δ) = (Δ - I)/log Δ`) and `[ρ, X]`. -/
theorem modAction_sub_one_mul (ρ ρ_inv X : A) (hleft : ρ_inv * ρ = 1) :
    (modAction ρ ρ_inv X - X) * ρ = ρ * X - X * ρ := by
  dsimp only [modAction]
  calc
    (ρ * X * ρ_inv - X) * ρ = ρ * X * (ρ_inv * ρ) - X * ρ := by noncomm_ring
    _ = ρ * X - X * ρ := by rw [hleft, mul_one]

theorem trace_modAction {R : Type*} [AddCommGroup R] (τ : A →+ R)
    (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) {ρ ρ_inv : A} (hinv : ρ_inv * ρ = 1) (X : A) :
    τ (modAction ρ ρ_inv X) = τ X := by
  dsimp only [modAction]
  calc
    τ (ρ * X * ρ_inv) = τ (ρ_inv * (ρ * X)) := htrace _ _
    _ = τ ((ρ_inv * ρ) * X) := by rw [← mul_assoc]
    _ = τ X := by rw [hinv, one_mul]

end ModularAction

/-! ## Part 3: Uhlmann Purification Bundle & Frame-Dragging Holonomy Curvature -/

section UhlmannFrameDragging

/-- Unnormalized density carrier `ρ̃ = W * star W` induced by a forward–backward twin
purification frame `W ∈ H_fwd ⊗ H_back`. -/
def purifyProj {A : Type*} [Ring A] [StarRing A] (W : A) : A := W * star W

/-- Right unitary gauge invariance on the Uhlmann purification bundle (`(W u)(W u)^* = W W^*`). -/
theorem purifyProj_gauge_invariant {A : Type*} [Ring A] [StarRing A] (W u : A)
    (hu : u * star u = 1) :
    purifyProj (W * u) = purifyProj W := by
  dsimp only [purifyProj]
  simp only [star_mul]
  calc
    (W * u) * (star u * star W) = W * (u * star u) * star W := by noncomm_ring
    _ = W * star W := by rw [hu, mul_one]

theorem purifyProj_selfAdjoint {A : Type*} [Ring A] [StarRing A] (W : A) :
    star (purifyProj W) = purifyProj W := by
  dsimp only [purifyProj]
  simp only [star_mul, star_star]

variable {A : Type*} [Ring A]

/-- Non-abelian gauge covariance of frame-dragging curvature `F_{XY} = [D_X, D_Y]` under
purification bundle gauge transformations `D_X ↦ g D_X g⁻¹`. -/
theorem curv_gauge_covariant (g : Aˣ) (DX DY : A) :
    comm ((g : A) * DX * ((g⁻¹ : Aˣ) : A)) ((g : A) * DY * ((g⁻¹ : Aˣ) : A)) =
      (g : A) * comm DX DY * ((g⁻¹ : Aˣ) : A) := by
  have hinv : ((g⁻¹ : Aˣ) : A) * (g : A) = 1 := Units.inv_mul g
  dsimp only [comm]
  calc
    ((g : A) * DX * ((g⁻¹ : Aˣ) : A)) * ((g : A) * DY * ((g⁻¹ : Aˣ) : A)) -
        ((g : A) * DY * ((g⁻¹ : Aˣ) : A)) * ((g : A) * DX * ((g⁻¹ : Aˣ) : A))
        = (g : A) * DX * (((g⁻¹ : Aˣ) : A) * (g : A)) * DY * ((g⁻¹ : Aˣ) : A) -
            (g : A) * DY * (((g⁻¹ : Aˣ) : A) * (g : A)) * DX * ((g⁻¹ : Aˣ) : A) := by
          noncomm_ring
    _ = (g : A) * (DX * DY - DY * DX) * ((g⁻¹ : Aˣ) : A) := by
          rw [hinv, mul_one]
          noncomm_ring

/-- Exact algebraic Bianchi identity `∑_cyc [D_X, [D_Y, D_Z]] = 0` for non-abelian
Uhlmann / cranked frame-dragging connections. -/
theorem bianchi_jacobi (DX DY DZ : A) :
    comm DX (comm DY DZ) + comm DY (comm DZ DX) + comm DZ (comm DX DY) = 0 := by
  dsimp only [comm]
  noncomm_ring

end UhlmannFrameDragging

end InfoGeometry.OperatorAlgebra.DuallyFlatBKMCurvatureUhlmann
