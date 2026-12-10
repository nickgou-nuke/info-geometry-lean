/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
InfoGeometry.Canonical.ArchetypeFormalization

Pure mathematical archetypes formalized in native Mathlib (Lean 4).
Non-commutative matrix operator algebra over arbitrary rings.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.ArchetypeFormalization

open Matrix
open Fin
open Star
open LinearMap

-- 1. CasimirCenter: Central matrix C is fixed by conjugation u·C·v with u·v = 1

structure CasimirCenter (n : ℕ) (R : Type*) [Ring R] where
  C : Matrix (Fin n) (Fin n) R
  is_central : ∀ (X : Matrix (Fin n) (Fin n) R), C * X = X * C

namespace CasimirCenter

instance instInhabited (n : ℕ) (R : Type*) [Ring R] : Inhabited (CasimirCenter n R) :=
  ⟨⟨(1 : Matrix (Fin n) (Fin n) R), fun X => by simp⟩⟩

variable {n : ℕ} {R : Type*} [Ring R]
variable (K : CasimirCenter n R)

theorem central_fixed_under_conjugation
    {u v : Matrix (Fin n) (Fin n) R}
    (huv : u * v = 1) :
    u * K.C * v = K.C := by
  calc
    u * K.C * v = (K.C * u) * v := by
      have h : u * K.C = K.C * u := by
        have h₁ : K.C * u = u * K.C := K.is_central u
        rw [h₁]
      rw [h]
    _ = K.C * (u * v) := by rw [mul_assoc]
    _ = K.C * 1 := by rw [huv]
    _ = K.C := by simp

end CasimirCenter

-- 2. CliffordGenerators: γᵢγⱼ = −γⱼγᵢ (i≠j), γᵢ² = εᵢ·I

structure CliffordGenerators (n : ℕ) (R : Type*) [CommRing R] where
  gamma : Fin n → Matrix (Fin n) (Fin n) R
  epsilon : Fin n → R
  gamma_sq : ∀ (i : Fin n), gamma i * gamma i = epsilon i • 1
  gamma_anticomm : ∀ (i j : Fin n), i ≠ j → gamma i * gamma j = - gamma j * gamma i

namespace CliffordGenerators

instance instInhabited (n : ℕ) (R : Type*) [CommRing R] : Inhabited (CliffordGenerators n R) :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ _ _ => by simp⟩⟩

/-- Concrete non-degenerate `2 × 2` Pauli Clifford generators over any commutative ring. -/
def pauliCliffordGenerators (R : Type*) [CommRing R] : CliffordGenerators 2 R where
  gamma := ![!![(0 : R), 1; 1, 0], !![(1 : R), 0; 0, -1]]
  epsilon _ := 1
  gamma_sq i := by
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
  gamma_anticomm i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · ext a b; fin_cases a <;> fin_cases b <;> simp
    · ext a b; fin_cases a <;> fin_cases b <;> simp
    · exact absurd rfl hij

variable {n : ℕ} {R : Type*} [CommRing R]
variable (G : CliffordGenerators n R)

theorem gamma_sq_scalar (i : Fin n) : G.gamma i * G.gamma i = G.epsilon i • 1 :=
  G.gamma_sq i

theorem gamma_anticommute (i j : Fin n) (h : i ≠ j) :
    G.gamma i * G.gamma j = - G.gamma j * G.gamma i :=
  G.gamma_anticomm i j h

end CliffordGenerators

-- 3. CommutatorAlgebra: Jacobi identity and derivation property of [A,B] = AB − BA

def commutator {n : ℕ} {R : Type*} [Ring R]
    (A B : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  A * B - B * A

namespace commutator

variable {n : ℕ} {R : Type*} [Ring R]

theorem jacobi_identity
    (A B C : Matrix (Fin n) (Fin n) R) :
    commutator (commutator A B) C + commutator (commutator B C) A + commutator (commutator C A) B = 0 := by
  dsimp [commutator]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

theorem derivation
    (A B C : Matrix (Fin n) (Fin n) R) :
    commutator A (B * C) = commutator A B * C + B * commutator A C := by
  dsimp [commutator]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

end commutator

-- 4. OperatorRingAsBase: Operator ring as base coefficient ring
-- Scalars are lifted to operators: Mₙ(R) where R is a ring of operators.
-- Left multiplication by c : R acts on each matrix entry as an operator.
-- When R = Op (an operator ring like End(V) or Mₙ(K)), this becomes
-- genuinely noncommutative matrix algebra over operators.

structure OperatorRingAsBase (n : ℕ) (R : Type*) [Ring R] where
  op_action : R → Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R
  op_action_def : ∀ (c : R) (M : Matrix (Fin n) (Fin n) R), op_action c M = c • M

namespace OperatorRingAsBase

instance instInhabited (n : ℕ) (R : Type*) [Ring R] : Inhabited (OperatorRingAsBase n R) :=
  ⟨⟨fun c M => c • M, fun _ _ => rfl⟩⟩

variable {n : ℕ} {R : Type*} [Ring R]
variable (O : OperatorRingAsBase n R)

theorem op_action_mul (c₁ c₂ : R) (M : Matrix (Fin n) (Fin n) R) :
    O.op_action (c₁ * c₂) M = O.op_action c₁ (O.op_action c₂ M) := by
  calc
    O.op_action (c₁ * c₂) M = (c₁ * c₂) • M := by rw [O.op_action_def]
    _ = c₁ • (c₂ • M) := by simp [smul_smul]
    _ = O.op_action c₁ (O.op_action c₂ M) := by simp [O.op_action_def]

theorem op_action_add_matrix (c : R) (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    O.op_action c (M₁ + M₂) = O.op_action c M₁ + O.op_action c M₂ := by
  calc
    O.op_action c (M₁ + M₂) = c • (M₁ + M₂) := by rw [O.op_action_def]
    _ = c • M₁ + c • M₂ := by simp [smul_add]
    _ = O.op_action c M₁ + O.op_action c M₂ := by simp [O.op_action_def]

theorem op_action_add_operator (c₁ c₂ : R) (M : Matrix (Fin n) (Fin n) R) :
    O.op_action (c₁ + c₂) M = O.op_action c₁ M + O.op_action c₂ M := by
  calc
    O.op_action (c₁ + c₂) M = (c₁ + c₂) • M := by rw [O.op_action_def]
    _ = c₁ • M + c₂ • M := by simp [add_smul]
    _ = O.op_action c₁ M + O.op_action c₂ M := by simp [O.op_action_def]

end OperatorRingAsBase

-- 5. OperatorGrassmannian: Operator-valued Grassmannian
-- Points p : Matrix (Fin n) (Fin n) R are operators.
-- Tangent vectors t : Matrix (Fin n) (Fin n) R satisfy Jordan condition:
--   p*t + t*p = t

structure OperatorGrassmannian (n : ℕ) (R : Type*) [Ring R] where
  point : Matrix (Fin n) (Fin n) R
  tangent : Matrix (Fin n) (Fin n) R
  tangent_condition : point * tangent + tangent * point = tangent

namespace OperatorGrassmannian

instance instInhabited (n : ℕ) (R : Type*) [Ring R] : Inhabited (OperatorGrassmannian n R) :=
  ⟨⟨1, 0, by simp⟩⟩

/-- Non-trivial Peirce projector-tangent witness in `Mat₂(R)`. -/
def peirceTangentExample (R : Type*) [Ring R] : OperatorGrassmannian 2 R where
  point := !![(1 : R), 0; 0, 0]
  tangent := !![(0 : R), 1; 0, 0]
  tangent_condition := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp

variable {n : ℕ} {R : Type*} [Ring R]
variable (G : OperatorGrassmannian n R)

theorem tangent_linear_sum (t₁ t₂ : Matrix (Fin n) (Fin n) R)
    (h₁ : G.point * t₁ + t₁ * G.point = t₁)
    (h₂ : G.point * t₂ + t₂ * G.point = t₂) :
    G.point * (t₁ + t₂) + (t₁ + t₂) * G.point = t₁ + t₂ := by
  calc
    G.point * (t₁ + t₂) + (t₁ + t₂) * G.point
      = (G.point * t₁ + G.point * t₂) + (t₁ * G.point + t₂ * G.point) := by
        simp [Matrix.mul_add, Matrix.add_mul]
      _ = (G.point * t₁ + t₁ * G.point) + (G.point * t₂ + t₂ * G.point) := by
        simp [add_assoc, add_left_comm, add_comm]
      _ = t₁ + t₂ := by rw [h₁, h₂]

end OperatorGrassmannian

-- 6. OperatorDifferentialForms: Operator-valued differential forms
-- Zero-form: operator f : R. Exterior derivative along additive D : R → R is D(f).
-- One-form: R-linear map ω : R →ₗ[R] R.
-- dω(D₁,D₂) = D₁(ω(1)) − D₂(ω(1)) − ω([D₁,D₂](1))

variable {R : Type*} [Ring R]

def exteriorDerivativeZero (f : R) (D : R → R) (hD_add : ∀ a b : R, D (a + b) = D a + D b) : R := D f

def exteriorDerivativeOne
    (ω : R →ₗ[R] R)
    (D₁ D₂ : R → R)
    (hD₁_add : ∀ a b : R, D₁ (a + b) = D₁ a + D₁ b)
    (hD₂_add : ∀ a b : R, D₂ (a + b) = D₂ a + D₂ b) : R :=
  D₁ (ω 1) - D₂ (ω 1) - ω (D₁ (D₂ 1) - D₂ (D₁ 1))

theorem exteriorDerivativeOne_antisymmetric
    (ω : R →ₗ[R] R)
    (D₁ D₂ : R → R)
    (hD₁_add : ∀ a b : R, D₁ (a + b) = D₁ a + D₁ b)
    (hD₂_add : ∀ a b : R, D₂ (a + b) = D₂ a + D₂ b) :
    exteriorDerivativeOne ω D₂ D₁ hD₂_add hD₁_add = - exteriorDerivativeOne ω D₁ D₂ hD₁_add hD₂_add := by
  dsimp [exteriorDerivativeOne]
  rw [map_sub, map_sub]
  abel

-- 7. OperatorRing: Operator ring as base coefficient ring
-- When R = Op (e.g., End(V) or Mₙ(K)), all archetypes become operator-valued.
-- The determinant is a group homomorphism on units only (not a full ring homomorphism
-- since det is not defined for non-units in non-commutative rings).

structure OperatorRing (n : ℕ) (R : Type*) [DivisionRing R] where
  op_det : R → R
  op_det_one : op_det 1 = 1
  op_det_mul_unit : ∀ (u v : R), IsUnit u → IsUnit v → op_det (u * v) = op_det u * op_det v
  op_det_inv : ∀ (u : R), IsUnit u → op_det u⁻¹ = (op_det u)⁻¹

namespace OperatorRing

instance instInhabited (n : ℕ) (R : Type*) [DivisionRing R] : Inhabited (OperatorRing n R) :=
  ⟨⟨fun _ => 1, rfl, fun _ _ _ _ => (mul_one (1 : R)).symm, fun _ _ => inv_one.symm⟩⟩

/-- Concrete model witness of `OperatorRing` over `ℝ`. -/
def realOperatorRingExample : OperatorRing 2 ℝ :=
  ⟨fun _ => 1, rfl, fun _ _ _ _ => (mul_one (1 : ℝ)).symm, fun _ _ => inv_one.symm⟩

variable {n : ℕ} {R : Type*} [DivisionRing R]
variable (O : OperatorRing n R)

theorem op_det_mul_three (u v w : R) (hu : IsUnit u) (hv : IsUnit v) (hw : IsUnit w) :
    O.op_det (u * v * w) = O.op_det u * O.op_det v * O.op_det w := by
  rw [O.op_det_mul_unit (u * v) w (hu.mul hv) hw, O.op_det_mul_unit u v hu hv]

end OperatorRing

end InfoGeometry.Canonical.ArchetypeFormalization