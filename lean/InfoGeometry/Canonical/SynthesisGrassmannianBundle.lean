/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace InfoGeometry.Canonical

open Matrix

noncomputable section

section GrassmannianProjector

variable {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]

/-- **Certified Susceptibility-Weighted Synthesis Frame:**
Packages `A = K_ρ^{1/2} S : Matrix m r ℂ` together with a Moore–Penrose pseudoinverse `G_plus`
of the Gram matrix `G = Aᴴ * A`. -/
structure SusceptibilitySynthesisFrame (m r : Type*) [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] where
  A : Matrix m r ℂ
  G_plus : Matrix r r ℂ
  /-- Penrose condition 1: `A G⁺ Aᴴ A = A` (equivalent to `P_S A = A`). -/
  penrose_right : A * G_plus * Aᴴ * A = A
  /-- Penrose condition 2: `G⁺ (Aᴴ A) G⁺ = G⁺`. -/
  penrose_inner : G_plus * (Aᴴ * A) * G_plus = G_plus
  /-- Hermitian symmetry of the pseudoinverse `(G⁺)ᴴ = G⁺`. -/
  G_plus_hermitian : G_plusᴴ = G_plus

instance : Inhabited (SusceptibilitySynthesisFrame (Fin 1) (Fin 1)) where
  default :=
    { A := 1
      G_plus := 1
      penrose_right := by simp
      penrose_inner := by simp
      G_plus_hermitian := by simp }

/-- Explicit `2 × 2` complex matrix non-commutativity witness (`A * B ≠ B * A`). -/
theorem matrix2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

namespace SusceptibilitySynthesisFrame

variable (F : SusceptibilitySynthesisFrame m r)

/-- **Observable Grassmannian Projector `P_S = A (Aᴴ A)⁺ Aᴴ`:**
Projects orthogonally onto the thermodynamically observable feature subspace `im(K_ρ^{1/2} S)`. -/
def grassmannProj : Matrix m m ℂ :=
  F.A * F.G_plus * F.Aᴴ

/-- `P_S` is idempotent (`P_S² = P_S`), defining a point in the Grassmannian `Gr(rank A, ℂ^m)`. -/
theorem grassmannProj_idem : F.grassmannProj * F.grassmannProj = F.grassmannProj := by
  unfold grassmannProj
  calc
    (F.A * F.G_plus * F.Aᴴ) * (F.A * F.G_plus * F.Aᴴ)
        = F.A * (F.G_plus * (F.Aᴴ * F.A) * F.G_plus) * F.Aᴴ := by simp only [Matrix.mul_assoc]
    _ = F.A * F.G_plus * F.Aᴴ := by rw [F.penrose_inner]

/-- `P_S` is Hermitian (`P_Sᴴ = P_S`). -/
theorem grassmannProj_hermitian : F.grassmannProjᴴ = F.grassmannProj := by
  unfold grassmannProj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    F.G_plus_hermitian, Matrix.mul_assoc]

/-- `P_S` acts as the identity on all observable features (`P_S * A = A`). -/
theorem grassmannProj_mul_A : F.grassmannProj * F.A = F.A :=
  F.penrose_right

/-- **Complementary Projector `Q_S = I - P_S` (Thermodynamic Radical):**
Orthogonal complement projecting onto unobservable / radical directions. -/
def radicalProj : Matrix m m ℂ :=
  1 - F.grassmannProj

theorem radicalProj_idem : F.radicalProj * F.radicalProj = F.radicalProj := by
  unfold radicalProj
  rw [sub_mul, one_mul, mul_sub, mul_one, F.grassmannProj_idem, sub_self, sub_zero]

theorem grassmannProj_mul_radicalProj : F.grassmannProj * F.radicalProj = 0 := by
  unfold radicalProj
  rw [mul_sub, mul_one, F.grassmannProj_idem, sub_self]

theorem radicalProj_mul_grassmannProj : F.radicalProj * F.grassmannProj = 0 := by
  unfold radicalProj
  rw [sub_mul, one_mul, F.grassmannProj_idem, sub_self]

end SusceptibilitySynthesisFrame

/-- **Maurer–Cartan Grassmannian Curvature Identity:**
For any smooth family of projectors `P² = P` with first-order variation `dP` satisfying the
Leibniz projector constraint `dP = dP * P + P * dP`, the diagonal block `P * dP * P` vanishes
identically (`P * dP * P = 0`), and the Grassmannian curvature `F = P * dP * dP * P`
factorizes through the complementary radical `Q = I - P`:
`P * dP * dP * P = P * dP * (1 - P) * dP * P`. -/
theorem grassmann_maurer_cartan_curvature
    (P dP : Matrix m m ℂ)
    (hP : P * P = P)
    (hdP : dP = dP * P + P * dP) :
    P * dP * P = 0 ∧
    P * dP * dP * P = P * dP * (1 - P) * dP * P := by
  have hdiag : P * dP * P = 0 := by
    have hmul : P * dP * P = P * (dP * P + P * dP) * P := by
      conv_lhs => rw [hdP]
    rw [mul_add, add_mul] at hmul
    have h1 : P * (dP * P) * P = P * dP * P := by
      calc
        P * (dP * P) * P = P * dP * (P * P) := by simp only [mul_assoc]
        _ = P * dP * P := by rw [hP]
    have h2 : P * (P * dP) * P = P * dP * P := by
      calc
        P * (P * dP) * P = (P * P) * dP * P := by simp only [mul_assoc]
        _ = P * dP * P := by rw [hP]
    rw [h1, h2] at hmul
    calc
      P * dP * P = (P * dP * P + P * dP * P) - P * dP * P := by abel
      _ = P * dP * P - P * dP * P := by rw [← hmul]
      _ = 0 := sub_self _
  refine ⟨hdiag, Eq.symm ?_⟩
  calc
    P * dP * (1 - P) * dP * P
        = (P * dP - P * dP * P) * dP * P := by rw [mul_sub, mul_one]
    _ = (P * dP - 0) * dP * P := by rw [hdiag]
    _ = P * dP * dP * P := by rw [sub_zero]

end GrassmannianProjector

end

end InfoGeometry.Canonical
