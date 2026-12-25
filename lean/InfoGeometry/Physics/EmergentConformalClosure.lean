/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.SplitSignatureConformalChart
import InfoGeometry.CondensedMatter.KitaevFreeFermionKOSpectrumLocalGapPoset
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Int.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Emergent Conformal Closure

1. Kitaev honeycomb `Z₂` vertex parity and exact order-1 BCH Lang-Firsov decoupling.
2. Simply-laced ADE / Narain integer root-lattice Weyl reflections.
3. Homogeneous-to-projective-to-conformal exponential chart `expChartAct` and inversion
   `confInv`, bridged to `SplitSignatureConformalChart.conformalChart` and `splitQuadratic`.
-/

namespace InfoGeometry.Physics.EmergentConformalClosure

open InfoGeometry.Twistor.SplitSignatureConformalChart
open InfoGeometry.CondensedMatter.KitaevFreeFermionKOSpectrumLocalGapPoset
open InfoGeometry.OperatorAlgebra.PeirceSpine.ZornKitaevMajoranaChainFull

section LatticeFermionBoson

variable {A : Type*} [Ring A]

lemma anticomm_swap {u v : A} (h : u * v + v * u = 0) : u * v = -(v * u) := by
  calc u * v = (u * v + v * u) - v * u := by abel
    _ = 0 - v * u := by rw [h]
    _ = -(v * u) := by noncomm_ring

/-- Pauli spin-flip conjugation matches the Kitaev `ks1` bond-reversal step. -/
theorem kitaev_spin_flip_anticomm_bridge {σx σz B_left B_right P₁ P₂ A₁ C₁ A₂ C₂ X : A}
    (hσx : σx * σx = 1) (hAnti : σx * σz + σz * σx = 0)
    (h₁ : P₁ * P₁ = P₁) (h₂ : P₂ * P₂ = P₂)
    (h₁₂ : P₁ * P₂ = P₁) (h₂₁ : P₂ * P₁ = P₁) :
    σx * σz * σx = -σz ∧
    e1 P₁ + e2 P₁ P₂ + e3 P₂ = 1 ∧
    comm (phi13 P₁ P₂ A₁ C₁ A₂ C₂) (bulk P₁ P₂ X) = 0 := by
  have hks := ks1_transverse_field_ising_and_three_corner_domain_wall_algebra
    (B_left := B_left) (B_right := B_right) (A₁ := A₁) (C₁ := C₁) (A₂ := A₂) (C₂ := C₂) (X := X)
    hσx hAnti h₁ h₂ h₁₂ h₂₁
  exact ⟨hks.1, hks.2.2.2.1, hks.2.2.2.2⟩

/-- Kitaev honeycomb 4-Majorana vertex parity `D = b₁ b₂ b₃ c` satisfies `D² = 1`
and commutes with the link operator `b₁ * c`. -/
theorem kitaev_vertex_parity_sq_and_comm_link
    (b₁ b₂ b₃ c : A)
    (hb₁ : b₁ * b₁ = 1) (hb₂ : b₂ * b₂ = 1) (hb₃ : b₃ * b₃ = 1) (hc : c * c = 1)
    (h12 : b₁ * b₂ + b₂ * b₁ = 0) (h13 : b₁ * b₃ + b₃ * b₁ = 0) (h23 : b₂ * b₃ + b₃ * b₂ = 0)
    (h1c : b₁ * c + c * b₁ = 0) (h2c : b₂ * c + c * b₂ = 0) (h3c : b₃ * c + c * b₃ = 0) :
    let D := b₁ * b₂ * b₃ * c
    D * D = 1 ∧ D * (b₁ * c) = (b₁ * c) * D := by
  intro D
  have s_cb1 : c * b₁ = -(b₁ * c) := anticomm_swap (by rw [add_comm]; exact h1c)
  have s_cb2 : c * b₂ = -(b₂ * c) := anticomm_swap (by rw [add_comm]; exact h2c)
  have s_cb3 : c * b₃ = -(b₃ * c) := anticomm_swap (by rw [add_comm]; exact h3c)
  have s_b31 : b₃ * b₁ = -(b₁ * b₃) := anticomm_swap (by rw [add_comm]; exact h13)
  have s_b32 : b₃ * b₂ = -(b₂ * b₃) := anticomm_swap (by rw [add_comm]; exact h23)
  have s_b21 : b₂ * b₁ = -(b₁ * b₂) := anticomm_swap (by rw [add_comm]; exact h12)
  constructor
  · dsimp [D]
    calc (b₁ * b₂ * b₃ * c) * (b₁ * b₂ * b₃ * c)
        = b₁ * b₂ * b₃ * (c * b₁) * b₂ * b₃ * c := by noncomm_ring
      _ = -(b₁ * b₂ * b₃ * b₁ * (c * b₂) * b₃ * c) := by rw [s_cb1]; noncomm_ring
      _ = b₁ * b₂ * b₃ * b₁ * b₂ * (c * b₃) * c := by rw [s_cb2]; noncomm_ring
      _ = -(b₁ * b₂ * b₃ * b₁ * b₂ * b₃ * (c * c)) := by rw [s_cb3]; noncomm_ring
      _ = -(b₁ * b₂ * (b₃ * b₁) * b₂ * b₃) := by rw [hc]; noncomm_ring
      _ = b₁ * b₂ * b₁ * (b₃ * b₂) * b₃ := by rw [s_b31]; noncomm_ring
      _ = -(b₁ * b₂ * b₁ * b₂ * (b₃ * b₃)) := by rw [s_b32]; noncomm_ring
      _ = -(b₁ * (b₂ * b₁) * b₂) := by rw [hb₃]; noncomm_ring
      _ = b₁ * b₁ * (b₂ * b₂) := by rw [s_b21]; noncomm_ring
      _ = 1 := by rw [hb₁, hb₂]; noncomm_ring
  · dsimp [D]
    have hL : (b₁ * b₂ * b₃ * c) * (b₁ * c) = -(b₂ * b₃) := by
      calc (b₁ * b₂ * b₃ * c) * (b₁ * c)
          = b₁ * b₂ * b₃ * (c * b₁) * c := by noncomm_ring
        _ = -(b₁ * b₂ * (b₃ * b₁) * (c * c)) := by rw [s_cb1]; noncomm_ring
        _ = b₁ * (b₂ * b₁) * b₃ := by rw [hc, s_b31]; noncomm_ring
        _ = -((b₁ * b₁) * b₂ * b₃) := by rw [s_b21]; noncomm_ring
        _ = -(b₂ * b₃) := by rw [hb₁]; noncomm_ring
    have hR : (b₁ * c) * (b₁ * b₂ * b₃ * c) = -(b₂ * b₃) := by
      calc (b₁ * c) * (b₁ * b₂ * b₃ * c)
          = b₁ * (c * b₁) * b₂ * b₃ * c := by noncomm_ring
        _ = -((b₁ * b₁) * (c * b₂) * b₃ * c) := by rw [s_cb1]; noncomm_ring
        _ = b₂ * (c * b₃) * c := by rw [hb₁, s_cb2]; noncomm_ring
        _ = -(b₂ * b₃ * (c * c)) := by rw [s_cb3]; noncomm_ring
        _ = -(b₂ * b₃) := by rw [hc]; noncomm_ring
    rw [hL, hR]

/-- Each Kitaev bond operator `b₁ * c` squares to `-1` and commutes with `b₁ * b₂ * b₃ * c`. -/
theorem kitaev_link_operator_sq_neg_one
    (b₁ c : A) (hb₁ : b₁ * b₁ = 1) (hc : c * c = 1) (h1c : b₁ * c + c * b₁ = 0) :
    (b₁ * c) * (b₁ * c) = -1 := by
  have s_cb1 : c * b₁ = -(b₁ * c) := anticomm_swap (by rw [add_comm]; exact h1c)
  calc (b₁ * c) * (b₁ * c) = b₁ * (c * b₁) * c := by noncomm_ring
    _ = -((b₁ * b₁) * (c * c)) := by rw [s_cb1]; noncomm_ring
    _ = -1 := by rw [hb₁, hc]; noncomm_ring

/-- Exact Lang-Firsov fermion-boson polaron decoupling: order-1 BCH termination and
diagonalization of the linear coupling `g ω n (a† + a)` into `-g² ω n`. -/
theorem lang_firsov_bch_and_decoupling (n a a_dag : A) (g ω : A)
    (hn_idem : n * n = n)
    (hna : n * a = a * n)
    (hna_dag : n * a_dag = a_dag * n)
    (h_ccr : a * a_dag - a_dag * a = 1)
    (hg_comm : ∀ x : A, g * x = x * g)
    (hω_comm : ∀ x : A, ω * x = x * ω) :
    let X := n * (a_dag - a)
    (X * a - a * X = -n) ∧
    (X * (-n) - (-n) * X = 0) ∧
    (ω * ((a_dag - g * n) * (a - g * n)) - g * g * ω * n =
     ω * (a_dag * a) - g * ω * n * (a_dag + a)) := by
  intro X
  refine ⟨?_, ?_, ?_⟩
  · dsimp [X]
    calc n * (a_dag - a) * a - a * (n * (a_dag - a))
        = n * (a_dag * a - a * a) - (a * n) * (a_dag - a) := by noncomm_ring
      _ = n * (a_dag * a - a * a) - (n * a) * (a_dag - a) := by rw [← hna]
      _ = n * (-(a * a_dag - a_dag * a)) := by noncomm_ring
      _ = n * (-1) := by rw [h_ccr]
      _ = -n := by noncomm_ring
  · dsimp [X]
    calc n * (a_dag - a) * (-n) - (-n) * (n * (a_dag - a))
        = -(n * ((a_dag * n - a * n) - n * (a_dag - a))) := by noncomm_ring
      _ = -(n * ((n * a_dag - n * a) - n * (a_dag - a))) := by rw [← hna_dag, ← hna]
      _ = 0 := by noncomm_ring
  · calc ω * ((a_dag - g * n) * (a - g * n)) - g * g * ω * n
        = ω * (a_dag * a - a_dag * (g * n) - (g * n) * a + (g * n) * (g * n)) -
          g * g * ω * n := by noncomm_ring
      _ = ω * (a_dag * a) - ω * (g * (a_dag * n)) - ω * (g * (n * a)) +
          ω * ((g * g) * (n * n)) - g * g * ω * n := by
          have h1 : a_dag * (g * n) = g * (a_dag * n) := by
            calc a_dag * (g * n) = (a_dag * g) * n := by rw [← mul_assoc]
              _ = (g * a_dag) * n := by rw [← hg_comm a_dag]
              _ = g * (a_dag * n) := by rw [mul_assoc]
          have h2 : (g * n) * a = g * (n * a) := by rw [mul_assoc]
          have h3 : (g * n) * (g * n) = (g * g) * (n * n) := by
            calc (g * n) * (g * n) = g * (n * g) * n := by noncomm_ring
              _ = g * (g * n) * n := by rw [← hg_comm n]
              _ = (g * g) * (n * n) := by noncomm_ring
          rw [h1, h2, h3]
          noncomm_ring
      _ = ω * (a_dag * a) - (g * ω) * (n * a_dag) - (g * ω) * (n * a) +
          (g * g * ω) * n - g * g * ω * n := by
          rw [← hna_dag, hn_idem]
          simp only [← mul_assoc]
          rw [hω_comm g, mul_assoc g ω g, hω_comm g]
          noncomm_ring
      _ = ω * (a_dag * a) - g * ω * n * (a_dag + a) := by noncomm_ring

end LatticeFermionBoson

section RootLatticeWeyl

/-- Integer root-lattice pairing carrier using a `ℤ`-bilinear form `V →ₗ[ℤ] V →ₗ[ℤ] ℤ`. -/
structure IntRootLattice (V : Type*) [AddCommGroup V] where
  ip : V →ₗ[ℤ] V →ₗ[ℤ] ℤ

namespace IntRootLattice

variable {V : Type*} [AddCommGroup V] (L : IntRootLattice V)

/-- Simple Weyl reflection across a root `α` (with `L.ip α α = 2`). -/
def weylReflect (α β : V) : V :=
  β - (L.ip β α) • α

theorem weylReflect_involutive (α β : V) (h_root : L.ip α α = 2) :
    L.weylReflect α (L.weylReflect α β) = β := by
  dsimp [weylReflect]
  rw [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h_root]
  have hcoeff : L.ip β α - L.ip β α * 2 = -L.ip β α := by ring
  rw [hcoeff, neg_zsmul, sub_neg_eq_add, sub_add_cancel]

theorem weylReflect_preserves_inner (α β γ : V)
    (hsymm : ∀ u v : V, L.ip u v = L.ip v u) (h_root : L.ip α α = 2) :
    L.ip (L.weylReflect α β) (L.weylReflect α γ) = L.ip β γ := by
  dsimp [weylReflect]
  simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hsymm α γ, h_root]
  ring

end IntRootLattice

end RootLatticeWeyl

section ProjectiveAffineConformalExponentialChart

/-- Bilinear form carrier on an `R`-module `V` (`V →ₗ[R] V →ₗ[R] R`). -/
structure SymForm (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  B : V →ₗ[R] V →ₗ[R] R

/-- Homogeneous projective conformal vector `(a, v, b)` in the 3-graded quadric ambient space. -/
structure HomogVec (R V : Type*) where
  a : R
  v : V
  b : R

section ExponentialChartAndConformalInversion

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def nilpAct (F : SymForm R V) (x : V) (p : HomogVec R V) : HomogVec R V :=
  ⟨0, p.a • x, -F.B x p.v⟩

theorem nilpAct_cube_zero (F : SymForm R V) (x y z : V) (p : HomogVec R V) :
    nilpAct F x (nilpAct F y (nilpAct F z p)) = ⟨0, 0, 0⟩ := by
  dsimp [nilpAct]
  simp only [zero_smul, map_zero, neg_zero]

def expChartAct (F : SymForm R V) (half : R) (x : V) (p : HomogVec R V) : HomogVec R V :=
  let p1 := nilpAct F x p
  let p2 := nilpAct F x p1
  ⟨p.a + p1.a + half * p2.a, p.v + p1.v + half • p2.v, p.b + p1.b + half * p2.b⟩

theorem expChartAct_origin (F : SymForm R V) (half : R) (x : V) :
    expChartAct F half x ⟨1, 0, 0⟩ = ⟨1, x, -half * F.B x x⟩ := by
  dsimp [expChartAct, nilpAct]
  simp only [one_smul, zero_smul, zero_add, map_zero, smul_zero, add_zero, neg_zero]
  congr 1
  · ring
  · ring

theorem expChartAct_add (F : SymForm R V) (half : R)
    (hsymm : ∀ u v : V, F.B u v = F.B v u)
    (h_half : 2 * half = 1) (x y : V) (p : HomogVec R V) :
    expChartAct F half x (expChartAct F half y p) = expChartAct F half (x + y) p := by
  dsimp [expChartAct, nilpAct]
  simp only [zero_smul, smul_zero, mul_zero, add_zero]
  congr 1
  · rw [smul_add]
    abel
  · simp only [map_add, LinearMap.add_apply, map_smul, smul_eq_mul, hsymm y x]
    have hdiff :
        (p.b + -(F.B y p.v) + half * -(p.a * F.B y y) +
          -(F.B x p.v + p.a * F.B x y) + half * -(p.a * F.B x x)) -
        (p.b + -(F.B x p.v + F.B y p.v) +
          half * -(p.a * (F.B x x + F.B x y + (F.B x y + F.B y y)))) =
        (2 * half - 1) * (p.a * F.B x y) := by
      ring
    rw [h_half, sub_self, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff

def homogQuad (F : SymForm R V) (p : HomogVec R V) : R :=
  2 * p.a * p.b + F.B p.v p.v

def homogScale (c : R) (p : HomogVec R V) : HomogVec R V :=
  ⟨c * p.a, c • p.v, c * p.b⟩

def confInv (p : HomogVec R V) : HomogVec R V :=
  ⟨p.b, p.v, p.a⟩

omit [CommRing R] [AddCommGroup V] [Module R V] in
theorem confInv_involution (p : HomogVec R V) :
    confInv (confInv p) = p := by
  cases p
  rfl

theorem homogQuad_scale (F : SymForm R V) (c : R) (p : HomogVec R V) :
    homogQuad F (homogScale c p) = c ^ 2 * homogQuad F p := by
  dsimp [homogQuad, homogScale]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem homogQuad_confInv (F : SymForm R V) (p : HomogVec R V) :
    homogQuad F (confInv p) = homogQuad F p := by
  dsimp [homogQuad, confInv]
  ring

theorem confInv_origin_hits_horizon (F : SymForm R V) (half : R) :
    confInv (expChartAct F half 0 ⟨1, 0, 0⟩) = ⟨0, 0, 1⟩ := by
  rw [expChartAct_origin, map_zero]
  dsimp [confInv]
  congr 1
  ring

theorem confInv_rescales_to_conformal_inversion
    {K : Type*} [Field K] [Module K V]
    (F : SymForm K V) (h2 : (2 : K) ≠ 0) (x : V) (hx : F.B x x ≠ 0) :
    let c := -2 * (F.B x x)⁻¹
    homogScale c (confInv (expChartAct F (2⁻¹ : K) x ⟨1, 0, 0⟩)) =
    expChartAct F (2⁻¹ : K) (c • x) ⟨1, 0, 0⟩ := by
  intro c
  rw [expChartAct_origin, expChartAct_origin]
  dsimp [confInv, homogScale]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  congr 1
  · dsimp [c]
    calc (-2 * (F.B x x)⁻¹) * (-2⁻¹ * F.B x x)
        = (2 * 2⁻¹) * ((F.B x x)⁻¹ * F.B x x) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ h2, inv_mul_cancel₀ hx]
      _ = 1 := one_mul 1
  · dsimp [c]
    have h1 : (F.B x x)⁻¹ * F.B x x = 1 := inv_mul_cancel₀ hx
    have h2' : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    calc (-2 * (F.B x x)⁻¹) * 1
        = -2 * (F.B x x)⁻¹ * (2⁻¹ * 2) * ((F.B x x)⁻¹ * F.B x x) := by rw [h2', h1]; ring
      _ = (-2⁻¹) * ((-2 * (F.B x x)⁻¹) * ((-2 * (F.B x x)⁻¹) * F.B x x)) := by ring

end ExponentialChartAndConformalInversion

section SplitSignatureBridge

/-- Polarized determinant bilinear form on `Spacetime22 = Matrix (Fin 2) (Fin 2) ℝ`. -/
def spacetimeSymForm : SymForm ℝ Spacetime22 where
  B :=
    LinearMap.mk₂ ℝ
      (fun x y => x 0 0 * y 1 1 + x 1 1 * y 0 0 - x 0 1 * y 1 0 - x 1 0 * y 0 1)
      (fun x₁ x₂ y => by simp only [Matrix.add_apply]; ring)
      (fun r x y => by simp only [Matrix.smul_apply, smul_eq_mul]; ring)
      (fun x y₁ y₂ => by simp only [Matrix.add_apply]; ring)
      (fun r x y => by simp only [Matrix.smul_apply, smul_eq_mul]; ring)

theorem spacetimeSymForm_symm (x y : Spacetime22) :
    spacetimeSymForm.B x y = spacetimeSymForm.B y x := by
  dsimp [spacetimeSymForm, LinearMap.mk₂_apply]
  ring

theorem spacetimeSymForm_self (x : Spacetime22) :
    spacetimeSymForm.B x x = 2 * spacetimeQuadratic x := by
  dsimp [spacetimeSymForm, LinearMap.mk₂_apply, spacetimeQuadratic]
  ring

/-- Embed `HomogVec ℝ Spacetime22` into the 6-dimensional split-signature space `Split63`. -/
noncomputable def homogToSplit63 (p : HomogVec ℝ Spacetime22) : Split63 :=
  ![p.v 0 0, p.v 1 1, p.v 0 1, p.v 1 0, (p.a + p.b) / 2, (p.a - p.b) / 2]

theorem homogToSplit63_expChart_eq_conformalChart (x : Spacetime22) :
    homogToSplit63 (expChartAct spacetimeSymForm (2⁻¹ : ℝ) x ⟨1, 0, 0⟩) = conformalChart x := by
  rw [expChartAct_origin, spacetimeSymForm_self]
  funext i
  fin_cases i <;> dsimp [homogToSplit63, conformalChart] <;> ring

theorem splitQuadratic_homogToSplit63 (p : HomogVec ℝ Spacetime22) :
    splitQuadratic (homogToSplit63 p) = (1 / 2 : ℝ) * homogQuad spacetimeSymForm p := by
  rw [splitQuadratic_apply]
  dsimp [splitQuadraticFun, homogToSplit63, homogQuad, spacetimeSymForm, LinearMap.mk₂_apply]
  ring

theorem splitQuadratic_homogToSplit63_eq_zero_iff (p : HomogVec ℝ Spacetime22) :
    splitQuadratic (homogToSplit63 p) = 0 ↔ homogQuad spacetimeSymForm p = 0 := by
  rw [splitQuadratic_homogToSplit63]
  constructor
  · intro h
    linarith
  · intro h
    rw [h, mul_zero]

end SplitSignatureBridge

end ProjectiveAffineConformalExponentialChart

end InfoGeometry.Physics.EmergentConformalClosure
