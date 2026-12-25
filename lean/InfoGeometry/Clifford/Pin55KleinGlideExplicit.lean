/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Explicit Klein-Bottle Glide Reflection in `Pin(5,5) ⊂ Cl(5,5) ≅ Mat₃₂(ℝ)`

Constructs the 10 anticommuting `32 × 32` integer Dirac–Clifford generators
`γ₀, ..., γ₄` (`γ_i² = +1`) and `γ₅, ..., γ₉` (`γ_i² = -1`) of `Cl(5,5)` via
nested `2 × 2` Kronecker products (`⊗ₖ`), avoiding `32³` kernel `decide` expansion:
1. `kron5_mul`: exact `(A₁ ⊗ B₁ ⊗ C₁ ⊗ D₁ ⊗ E₁) * (A₂ ⊗ B₂ ⊗ C₂ ⊗ D₂ ⊗ E₂) = (A₁A₂) ⊗ ... ⊗ (E₁E₂)`.
2. `Cl(5,5)` signature `(5,5)` and anticommutation + volume involution `Γ₁₁ = γ₀ ⋯ γ₉`.
3. Explicit `Pin(5,5) \ Spin(5,5)` Klein-bottle glide reflection `glide5 = γ₁ * r₅`
   satisfying `glide5 * a₅ * glide5Inv = 25 • a₅⁻¹` (`g a g⁻¹ = a⁻¹`).
-/

namespace InfoGeometry.Clifford.Pin55KleinGlideExplicit

def kronProd {α β γ δ : Type*} (A : Matrix α β ℤ) (B : Matrix γ δ ℤ) :
    Matrix (α × γ) (β × δ) ℤ :=
  Matrix.of fun (i, k) (j, l) => A i j * B k l

local infixr:100 " ⊗ₖ " => kronProd

lemma kronProd_mul {α γ : Type*} [Fintype α] [Fintype γ]
    (A1 A2 : Matrix α α ℤ) (B1 B2 : Matrix γ γ ℤ) :
    (A1 ⊗ₖ B1) * (A2 ⊗ₖ B2) = (A1 * A2) ⊗ₖ (B1 * B2) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [kronProd, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma one_kronProd_one {α γ : Type*} [DecidableEq α] [DecidableEq γ] :
    ((1 : Matrix α α ℤ) ⊗ₖ (1 : Matrix γ γ ℤ)) = (1 : Matrix (α × γ) (α × γ) ℤ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases h1 : i = j <;> by_cases h2 : k = l <;>
    simp [kronProd, Matrix.one_apply, h1, h2]

@[simp] lemma neg_kronProd {α β γ δ : Type*} (A : Matrix α β ℤ) (B : Matrix γ δ ℤ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext ⟨i, k⟩ ⟨j, l⟩; simp [kronProd]

@[simp] lemma kronProd_neg {α β γ δ : Type*} (A : Matrix α β ℤ) (B : Matrix γ δ ℤ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by ext ⟨i, k⟩ ⟨j, l⟩; simp [kronProd]

abbrev M2Z := Matrix (Fin 2) (Fin 2) ℤ
abbrev M4Z := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ
abbrev M8Z := Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℤ
abbrev M16Z := Matrix (Fin 2 × (Fin 2 × (Fin 2 × Fin 2))) (Fin 2 × (Fin 2 × (Fin 2 × Fin 2))) ℤ
abbrev M32Z := Matrix (Fin 2 × (Fin 2 × (Fin 2 × (Fin 2 × Fin 2)))) (Fin 2 × (Fin 2 × (Fin 2 × (Fin 2 × Fin 2)))) ℤ

def matI2 : M2Z := !![1, 0; 0, 1]
def matX2 : M2Z := !![0, 1; 1, 0]
def matZ2 : M2Z := !![1, 0; 0, -1]
def matJ2 : M2Z := !![0, -1; 1, 0]

theorem m2z_noncomm : matX2 * matZ2 ≠ matZ2 * matX2 := by decide

def kron5 (A B C D E : M2Z) : M32Z :=
  A ⊗ₖ (B ⊗ₖ (C ⊗ₖ (D ⊗ₖ E)))

@[simp]
lemma kron5_mul (A1 B1 C1 D1 E1 A2 B2 C2 D2 E2 : M2Z) :
    kron5 A1 B1 C1 D1 E1 * kron5 A2 B2 C2 D2 E2 =
      kron5 (A1 * A2) (B1 * B2) (C1 * C2) (D1 * D2) (E1 * E2) := by
  simp only [kron5, kronProd_mul]

@[simp]
lemma kron5_one : kron5 matI2 matI2 matI2 matI2 matI2 = (1 : M32Z) := by
  have hI : matI2 = (1 : M2Z) := by ext i j; fin_cases i <;> fin_cases j <;> simp [matI2]
  rw [hI]
  simp only [kron5, one_kronProd_one]

@[simp]
lemma kron5_neg_left (A B C D E : M2Z) :
    kron5 (-A) B C D E = -kron5 A B C D E := by
  simp [kron5]

@[simp]
lemma kron5_neg_second (A B C D E : M2Z) :
    kron5 A (-B) C D E = -kron5 A B C D E := by
  simp [kron5]

@[simp]
lemma kron5_neg_third (A B C D E : M2Z) :
    kron5 A B (-C) D E = -kron5 A B C D E := by
  simp [kron5]

@[simp]
lemma kron5_neg_fourth (A B C D E : M2Z) :
    kron5 A B C (-D) E = -kron5 A B C D E := by
  simp [kron5]

@[simp]
lemma kron5_neg_fifth (A B C D E : M2Z) :
    kron5 A B C D (-E) = -kron5 A B C D E := by
  simp [kron5]

private lemma m2_rels :
    matX2 * matX2 = matI2 ∧ matZ2 * matZ2 = matI2 ∧ matJ2 * matJ2 = -matI2 ∧
    matX2 * matZ2 = -(matZ2 * matX2) ∧ matX2 * matJ2 = -(matJ2 * matX2) ∧
    matZ2 * matJ2 = -(matJ2 * matZ2) ∧
    matI2 * matX2 = matX2 ∧ matX2 * matI2 = matX2 ∧
    matI2 * matZ2 = matZ2 ∧ matZ2 * matI2 = matZ2 ∧
    matI2 * matJ2 = matJ2 ∧ matJ2 * matI2 = matJ2 ∧
    matI2 * matI2 = matI2 := by
  decide

def γ0 : M32Z := kron5 matX2 matI2 matI2 matI2 matI2
def γ1 : M32Z := kron5 matZ2 matX2 matI2 matI2 matI2
def γ2 : M32Z := kron5 matZ2 matZ2 matX2 matI2 matI2
def γ3 : M32Z := kron5 matZ2 matZ2 matZ2 matX2 matI2
def γ4 : M32Z := kron5 matZ2 matZ2 matZ2 matZ2 matX2
def γ5 : M32Z := kron5 matJ2 matI2 matI2 matI2 matI2
def γ6 : M32Z := kron5 matZ2 matJ2 matI2 matI2 matI2
def γ7 : M32Z := kron5 matZ2 matZ2 matJ2 matI2 matI2
def γ8 : M32Z := kron5 matZ2 matZ2 matZ2 matJ2 matI2
def γ9 : M32Z := kron5 matZ2 matZ2 matZ2 matZ2 matJ2

def Γ11 : M32Z :=
  γ0 * γ1 * γ2 * γ3 * γ4 * γ5 * γ6 * γ7 * γ8 * γ9

theorem cl55_noncommutative : γ0 * γ1 ≠ γ1 * γ0 := by
  intro h
  simp only [γ0, γ1, kron5_mul] at h
  have hval := congrArg (fun M : M32Z => M (0, (0, (0, (0, 0)))) (1, (1, (0, (0, 0))))) h
  simp [kron5, kronProd, matX2, matZ2, matI2] at hval

theorem cl55_active_clifford_relations :
    γ1 * γ1 = 1 ∧ γ2 * γ2 = 1 ∧ γ3 * γ3 = 1 ∧ γ4 * γ4 = 1 ∧
    γ5 * γ5 = -1 ∧ γ9 * γ9 = -1 ∧
    γ1 * γ2 = -(γ2 * γ1) ∧ γ1 * γ3 = -(γ3 * γ1) ∧
    γ1 * γ4 = -(γ4 * γ1) ∧ γ3 * γ4 = -(γ4 * γ3) := by
  have h := m2_rels
  simp [γ1, γ2, γ3, γ4, γ5, γ9, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2]

private lemma gamma11_eq_kron :
    Γ11 = kron5 matZ2 matZ2 matZ2 matZ2 matZ2 := by
  have h_eq : kron5 matZ2 (-matZ2) matZ2 (-matZ2) matZ2 = kron5 matZ2 matZ2 matZ2 matZ2 matZ2 := by
    simp only [kron5_neg_second, kron5_neg_fourth, neg_neg]
  rw [← h_eq]
  dsimp [Γ11, γ0, γ1, γ2, γ3, γ4, γ5, γ6, γ7, γ8, γ9]
  simp only [kron5_mul]
  congr 1 <;> decide

theorem chirality_involution_properties :
    Γ11 * Γ11 = 1 ∧
    Γ11 * γ1 = -(γ1 * Γ11) ∧
    Γ11 * γ3 = -(γ3 * Γ11) ∧
    Γ11 * γ4 = -(γ4 * Γ11) := by
  rw [gamma11_eq_kron]
  have hsq : matZ2 * matZ2 = matI2 := by decide
  have hcZ : matZ2 * matZ2 = matZ2 * matZ2 := rfl
  have hcX : matZ2 * matX2 = -(matX2 * matZ2) := by decide
  have hcI : matZ2 * matI2 = matI2 * matZ2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hsq]
  · simp only [γ1, kron5_mul, hcZ, hcX, hcI, kron5_neg_second]
  · simp only [γ3, kron5_mul, hcZ, hcX, hcI, kron5_neg_fourth]
  · simp only [γ4, kron5_mul, hcZ, hcX, hcI, kron5_neg_fifth]

def a5 : M32Z := 3 • (1 : M32Z) + 4 • (γ1 * γ2)
def a5Inv : M32Z := 3 • (1 : M32Z) - 4 • (γ1 * γ2)
def r5 : M32Z := 3 • (1 : M32Z) + 4 • (γ3 * γ4)
def r5Inv : M32Z := 3 • (1 : M32Z) - 4 • (γ3 * γ4)

def glide5 : M32Z := γ1 * r5
def glide5Inv : M32Z := r5Inv * γ1

private lemma γ1_comm_γ34 : γ1 * (γ3 * γ4) = (γ3 * γ4) * γ1 := by
  have h13 := cl55_active_clifford_relations.2.2.2.2.2.2.2.1
  have h14 := cl55_active_clifford_relations.2.2.2.2.2.2.2.2.1
  calc γ1 * (γ3 * γ4) = (γ1 * γ3) * γ4 := by noncomm_ring
    _ = (-(γ3 * γ1)) * γ4 := by rw [h13]
    _ = -(γ3 * (γ1 * γ4)) := by noncomm_ring
    _ = -(γ3 * (-(γ4 * γ1))) := by rw [h14]
    _ = (γ3 * γ4) * γ1 := by noncomm_ring

private lemma γ2_comm_γ34 : γ2 * (γ3 * γ4) = (γ3 * γ4) * γ2 := by
  have h23 : γ2 * γ3 = -(γ3 * γ2) := by
    simp only [γ2, γ3, kron5_mul, kron5_neg_third]
    congr 1 <;> decide
  have h24 : γ2 * γ4 = -(γ4 * γ2) := by
    simp only [γ2, γ4, kron5_mul, kron5_neg_third]
    congr 1 <;> decide
  calc γ2 * (γ3 * γ4) = (γ2 * γ3) * γ4 := by noncomm_ring
    _ = (-(γ3 * γ2)) * γ4 := by rw [h23]
    _ = -(γ3 * (γ2 * γ4)) := by noncomm_ring
    _ = -(γ3 * (-(γ4 * γ2))) := by rw [h24]
    _ = (γ3 * γ4) * γ2 := by noncomm_ring

theorem pin55_klein_glide_reflection_explicit :
    (a5 * a5Inv = 25 • (1 : M32Z)) ∧
    (a5 ≠ a5Inv) ∧
    (Γ11 * a5 = a5 * Γ11) ∧
    (Γ11 * glide5 = -(glide5 * Γ11)) ∧
    (Γ11 * (glide5 * glide5) = (glide5 * glide5) * Γ11) ∧
    (glide5 * glide5Inv = 25 • (1 : M32Z)) ∧
    (glide5 * a5 * glide5Inv = 25 • a5Inv) ∧
    (-(γ1 * γ1 * γ1) = -γ1) := by
  have h11 := cl55_active_clifford_relations.1
  have h22 := cl55_active_clifford_relations.2.1
  have h33 := cl55_active_clifford_relations.2.2.1
  have h44 := cl55_active_clifford_relations.2.2.2.1
  have h12 := cl55_active_clifford_relations.2.2.2.2.2.2.1
  have h34 := cl55_active_clifford_relations.2.2.2.2.2.2.2.2.2
  have h21 : γ2 * γ1 = -(γ1 * γ2) := (neg_eq_iff_eq_neg.mpr h12).symm
  have h43 : γ4 * γ3 = -(γ3 * γ4) := (neg_eq_iff_eq_neg.mpr h34).symm
  have h12_sq : (γ1 * γ2) * (γ1 * γ2) = -1 := by
    calc (γ1 * γ2) * (γ1 * γ2) = γ1 * (γ2 * γ1) * γ2 := by noncomm_ring
      _ = γ1 * (-(γ1 * γ2)) * γ2 := by rw [h21]
      _ = -((γ1 * γ1) * (γ2 * γ2)) := by noncomm_ring
      _ = -1 := by rw [h11, h22]; noncomm_ring
  have h34_sq : (γ3 * γ4) * (γ3 * γ4) = -1 := by
    calc (γ3 * γ4) * (γ3 * γ4) = γ3 * (γ4 * γ3) * γ4 := by noncomm_ring
      _ = γ3 * (-(γ3 * γ4)) * γ4 := by rw [h43]
      _ = -((γ3 * γ3) * (γ4 * γ4)) := by noncomm_ring
      _ = -1 := by rw [h33, h44]; noncomm_ring
  have ha25 : a5 * a5Inv = 25 • (1 : M32Z) := by
    dsimp [a5, a5Inv]
    calc (3 • (1 : M32Z) + 4 • (γ1 * γ2)) * (3 • (1 : M32Z) - 4 • (γ1 * γ2))
        = 9 • (1 : M32Z) - 16 • ((γ1 * γ2) * (γ1 * γ2)) := by noncomm_ring
      _ = 9 • (1 : M32Z) - 16 • (-1 : M32Z) := by rw [h12_sq]
      _ = 25 • (1 : M32Z) := by noncomm_ring
  have hr25 : r5 * r5Inv = 25 • (1 : M32Z) := by
    dsimp [r5, r5Inv]
    calc (3 • (1 : M32Z) + 4 • (γ3 * γ4)) * (3 • (1 : M32Z) - 4 • (γ3 * γ4))
        = 9 • (1 : M32Z) - 16 • ((γ3 * γ4) * (γ3 * γ4)) := by noncomm_ring
      _ = 9 • (1 : M32Z) - 16 • (-1 : M32Z) := by rw [h34_sq]
      _ = 25 • (1 : M32Z) := by noncomm_ring
  have ha_ne : a5 ≠ a5Inv := by
    intro heq
    have h8 : 8 • (γ1 * γ2) = (0 : M32Z) := by
      have := congrArg (fun M => M - a5Inv) heq
      dsimp [a5, a5Inv] at this
      calc 8 • (γ1 * γ2) = (3 • (1 : M32Z) + 4 • (γ1 * γ2)) - (3 • (1 : M32Z) - 4 • (γ1 * γ2)) := by noncomm_ring
        _ = (3 • (1 : M32Z) - 4 • (γ1 * γ2)) - (3 • (1 : M32Z) - 4 • (γ1 * γ2)) := this
        _ = 0 := sub_self _
    have h0 : 8 • ((γ1 * γ2) * (γ1 * γ2)) = 0 := by
      calc 8 • ((γ1 * γ2) * (γ1 * γ2)) = (8 • (γ1 * γ2)) * (γ1 * γ2) := by noncomm_ring
        _ = 0 := by rw [h8, zero_mul]
    rw [h12_sq] at h0
    have h00 := congrArg (fun M : M32Z => M (0, (0, (0, (0, 0)))) (0, (0, (0, (0, 0))))) h0
    norm_num at h00
  have hG_even12 : Γ11 * (γ1 * γ2) = (γ1 * γ2) * Γ11 := by
    have hG1 := chirality_involution_properties.2.1
    have hG2 : Γ11 * γ2 = -(γ2 * Γ11) := by
      rw [gamma11_eq_kron]
      have hcX : matZ2 * matX2 = -(matX2 * matZ2) := by decide
      have hcI : matZ2 * matI2 = matI2 * matZ2 := by decide
      simp only [γ2, kron5_mul, hcX, hcI, kron5_neg_third]
    calc Γ11 * (γ1 * γ2) = (Γ11 * γ1) * γ2 := by noncomm_ring
      _ = (-(γ1 * Γ11)) * γ2 := by rw [hG1]
      _ = -(γ1 * (Γ11 * γ2)) := by noncomm_ring
      _ = -(γ1 * (-(γ2 * Γ11))) := by rw [hG2]
      _ = (γ1 * γ2) * Γ11 := by noncomm_ring
  have hG_even34 : Γ11 * (γ3 * γ4) = (γ3 * γ4) * Γ11 := by
    have hG3 := chirality_involution_properties.2.2.1
    have hG4 := chirality_involution_properties.2.2.2
    calc Γ11 * (γ3 * γ4) = (Γ11 * γ3) * γ4 := by noncomm_ring
      _ = (-(γ3 * Γ11)) * γ4 := by rw [hG3]
      _ = -(γ3 * (Γ11 * γ4)) := by noncomm_ring
      _ = -(γ3 * (-(γ4 * Γ11))) := by rw [hG4]
      _ = (γ3 * γ4) * Γ11 := by noncomm_ring
  have hG_a5 : Γ11 * a5 = a5 * Γ11 := by
    dsimp [a5]; rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, hG_even12]
  have hG_r5 : Γ11 * r5 = r5 * Γ11 := by
    dsimp [r5]; rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, hG_even34]
  have hG_glide : Γ11 * glide5 = -(glide5 * Γ11) := by
    dsimp [glide5]
    calc Γ11 * (γ1 * r5) = (Γ11 * γ1) * r5 := by noncomm_ring
      _ = (-(γ1 * Γ11)) * r5 := by rw [chirality_involution_properties.2.1]
      _ = -(γ1 * (Γ11 * r5)) := by noncomm_ring
      _ = -(γ1 * (r5 * Γ11)) := by rw [hG_r5]
      _ = -((γ1 * r5) * Γ11) := by noncomm_ring
  have hG_glide2 : Γ11 * (glide5 * glide5) = (glide5 * glide5) * Γ11 := by
    calc Γ11 * (glide5 * glide5) = (Γ11 * glide5) * glide5 := by noncomm_ring
      _ = (-(glide5 * Γ11)) * glide5 := by rw [hG_glide]
      _ = -(glide5 * (Γ11 * glide5)) := by noncomm_ring
      _ = -(glide5 * (-(glide5 * Γ11))) := by rw [hG_glide]
      _ = (glide5 * glide5) * Γ11 := by noncomm_ring
  have h_glide_inv : glide5 * glide5Inv = 25 • (1 : M32Z) := by
    dsimp [glide5, glide5Inv]
    calc γ1 * r5 * (r5Inv * γ1) = γ1 * (r5 * r5Inv) * γ1 := by noncomm_ring
      _ = γ1 * (25 • (1 : M32Z)) * γ1 := by rw [hr25]
      _ = 25 • (γ1 * γ1) := by noncomm_ring
      _ = 25 • (1 : M32Z) := by rw [h11]
  have hr_comm_a5 : r5 * a5 = a5 * r5 := by
    have h1 : r5 * (γ1 * γ2) = (γ1 * γ2) * r5 := by
      dsimp [r5]
      have hcomm12 : (γ3 * γ4) * (γ1 * γ2) = (γ1 * γ2) * (γ3 * γ4) := by
        calc (γ3 * γ4) * (γ1 * γ2) = ((γ3 * γ4) * γ1) * γ2 := by noncomm_ring
          _ = (γ1 * (γ3 * γ4)) * γ2 := by rw [← γ1_comm_γ34]
          _ = γ1 * ((γ3 * γ4) * γ2) := by noncomm_ring
          _ = γ1 * (γ2 * (γ3 * γ4)) := by rw [← γ2_comm_γ34]
          _ = (γ1 * γ2) * (γ3 * γ4) := by noncomm_ring
      rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          one_mul, mul_one, hcomm12]
    dsimp [a5]
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, one_mul, h1]
  have hγ1_conj_a5 : γ1 * a5 * γ1 = a5Inv := by
    have h1 : γ1 * (γ1 * γ2) * γ1 = -(γ1 * γ2) := by
      calc γ1 * (γ1 * γ2) * γ1 = (γ1 * γ1) * (γ2 * γ1) := by noncomm_ring
        _ = 1 * (-(γ1 * γ2)) := by rw [h11, h21]
        _ = -(γ1 * γ2) := by noncomm_ring
    dsimp [a5, a5Inv]
    calc γ1 * (3 • (1 : M32Z) + 4 • (γ1 * γ2)) * γ1
        = 3 • (γ1 * γ1) + 4 • (γ1 * (γ1 * γ2) * γ1) := by noncomm_ring
      _ = 3 • (1 : M32Z) + 4 • (-(γ1 * γ2)) := by rw [h11, h1]
      _ = 3 • (1 : M32Z) - 4 • (γ1 * γ2) := by noncomm_ring
  have h_deck : glide5 * a5 * glide5Inv = 25 • a5Inv := by
    dsimp [glide5, glide5Inv]
    calc (γ1 * r5) * a5 * (r5Inv * γ1)
        = γ1 * (r5 * a5) * r5Inv * γ1 := by noncomm_ring
      _ = γ1 * (a5 * r5) * r5Inv * γ1 := by rw [hr_comm_a5]
      _ = γ1 * a5 * (r5 * r5Inv) * γ1 := by noncomm_ring
      _ = γ1 * a5 * (25 • (1 : M32Z)) * γ1 := by rw [hr25]
      _ = 25 • (γ1 * a5 * γ1) := by noncomm_ring
      _ = 25 • a5Inv := by rw [hγ1_conj_a5]
  have h_refl : -(γ1 * γ1 * γ1) = -γ1 := by
    rw [h11, one_mul]
  exact ⟨ha25, ha_ne, hG_a5, hG_glide, hG_glide2, h_glide_inv, h_deck, h_refl⟩

end InfoGeometry.Clifford.Pin55KleinGlideExplicit
