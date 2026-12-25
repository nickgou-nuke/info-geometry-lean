/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.KillingKostantPart3UniversalEnveloping

set_option autoImplicit false

namespace InfoGeometry.Canonical.KillingKostantCayleySiegelBridge

open Matrix
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

/-! ### Concrete Noncommutative `so(3)`, `(so(3), so(2))`, and `sl₂(ℝ)` Verifications -/

section KostantConcreteWitnesses

open scoped TensorProduct

private def leviCivita3 (a b c : Fin 3) : ℝ :=
  if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) then -1
  else 0

private lemma leviCivita3_h12 (a b c : Fin 3) : leviCivita3 a b c = -leviCivita3 b a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita3]

private lemma leviCivita3_h23 (a b c : Fin 3) : leviCivita3 a b c = -leviCivita3 a c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [leviCivita3]

private noncomputable def so3PauliE (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(Complex.I / 2 : ℂ) • (![pauli1, pauli2, pauli3] a)

private def so3PauliGamma (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![pauli1, pauli2, pauli3] a

private lemma complexI_cube : (Complex.I : ℂ) ^ 3 = -Complex.I := by
  calc
    Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [Complex.I_sq]; ring

private lemma pauli12_mul : pauli1 * pauli2 = Complex.I • pauli3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Complex.I_sq]

private lemma pauli21_mul : pauli2 * pauli1 = -(Complex.I • pauli3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Complex.I_sq]

private lemma pauli1_sq : pauli1 * pauli1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauli1, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauli2_sq : pauli2 * pauli2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauli2, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq]

private lemma so3PauliE_mul12 :
    so3PauliE 0 * so3PauliE 1 = -((1 / 4 : ℝ) • (Complex.I • pauli3)) := by
  let c : ℂ := -(Complex.I / 2)
  have hfactor (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      (c • A) * (c • B) = (c * c) • (A * B) := by
    calc
      (c • A) * (c • B) = c • (A * (c • B)) := by rw [Matrix.smul_mul]
      _ = c • (c • (A * B)) := by rw [Matrix.mul_smul]
      _ = (c * c) • (A * B) := by rw [smul_smul]
  have hc : c * c = (-1 / 4 : ℂ) := by
    dsimp [c]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hcoeff : -(c * c * Complex.I) = (1 / 4 : ℝ) • Complex.I := by
    rw [hc, Algebra.smul_def]
    push_cast
    ring
  have hnegcoeff : c * c * Complex.I = -((1 / 4 : ℝ) • Complex.I) := by
    calc
      c * c * Complex.I = -(-(c * c * Complex.I)) := by ring
      _ = -((1 / 4 : ℝ) • Complex.I) := by rw [hcoeff]
  change (c • pauli1) * (c • pauli2) = _
  calc
    (c • pauli1) * (c • pauli2) = (c * c) • (pauli1 * pauli2) := hfactor _ _
    _ = (c * c) • (Complex.I • pauli3) := by rw [pauli12_mul]
    _ = (c * c * Complex.I) • pauli3 := by rw [smul_smul]
    _ = -(((1 / 4 : ℝ) • Complex.I) • pauli3) := by rw [hnegcoeff, neg_smul]
    _ = -((1 / 4 : ℝ) • (Complex.I • pauli3)) := by rw [← smul_assoc]

private lemma so3PauliE_mul21 :
    so3PauliE 1 * so3PauliE 0 = (1 / 4 : ℝ) • (Complex.I • pauli3) := by
  let c : ℂ := -(Complex.I / 2)
  have hfactor (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      (c • A) * (c • B) = (c * c) • (A * B) := by
    calc
      (c • A) * (c • B) = c • (A * (c • B)) := by rw [Matrix.smul_mul]
      _ = c • (c • (A * B)) := by rw [Matrix.mul_smul]
      _ = (c * c) • (A * B) := by rw [smul_smul]
  have hc : c * c = (-1 / 4 : ℂ) := by
    dsimp [c]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hcoeff : -(c * c * Complex.I) = (1 / 4 : ℝ) • Complex.I := by
    rw [hc, Algebra.smul_def]
    push_cast
    ring
  change (c • pauli2) * (c • pauli1) = _
  calc
    (c • pauli2) * (c • pauli1) = (c * c) • (pauli2 * pauli1) := hfactor _ _
    _ = (c * c) • (-(Complex.I • pauli3)) := by rw [pauli21_mul]
    _ = -((c * c * Complex.I) • pauli3) := by rw [smul_neg, smul_smul]
    _ = (-(c * c * Complex.I)) • pauli3 := by rw [← neg_smul]
    _ = ((1 / 4 : ℝ) • Complex.I) • pauli3 := by rw [hcoeff]
    _ = (1 / 4 : ℝ) • (Complex.I • pauli3) := by rw [← smul_assoc]

private lemma so3PauliE_sq0 :
    so3PauliE 0 * so3PauliE 0 = (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let c : ℂ := -(Complex.I / 2)
  have hfactor (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      (c • A) * (c • B) = (c * c) • (A * B) := by
    calc
      (c • A) * (c • B) = c • (A * (c • B)) := by rw [Matrix.smul_mul]
      _ = c • (c • (A * B)) := by rw [Matrix.mul_smul]
      _ = (c * c) • (A * B) := by rw [smul_smul]
  have hc : c * c = (-1 / 4 : ℂ) := by
    dsimp [c]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  change (c • pauli1) * (c • pauli1) = _
  calc
    (c • pauli1) * (c • pauli1) = (c * c) • (pauli1 * pauli1) := hfactor _ _
    _ = (-1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hc, pauli1_sq]
    _ = (algebraMap ℝ ℂ (-1 / 4 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      norm_num
    _ = (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      IsScalarTower.algebraMap_smul ℂ (-1 / 4 : ℝ) _

private lemma so3PauliE_sq1 :
    so3PauliE 1 * so3PauliE 1 = (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let c : ℂ := -(Complex.I / 2)
  have hfactor (A B : Matrix (Fin 2) (Fin 2) ℂ) :
      (c • A) * (c • B) = (c * c) • (A * B) := by
    calc
      (c • A) * (c • B) = c • (A * (c • B)) := by rw [Matrix.smul_mul]
      _ = c • (c • (A * B)) := by rw [Matrix.mul_smul]
      _ = (c * c) • (A * B) := by rw [smul_smul]
  have hc : c * c = (-1 / 4 : ℂ) := by
    dsimp [c]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  change (c • pauli2) * (c • pauli2) = _
  calc
    (c • pauli2) * (c • pauli2) = (c * c) • (pauli2 * pauli2) := hfactor _ _
    _ = (-1 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hc, pauli2_sq]
    _ = (algebraMap ℝ ℂ (-1 / 4 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      norm_num
    _ = (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      IsScalarTower.algebraMap_smul ℂ (-1 / 4 : ℝ) _

private lemma so3Pauli_noncomm : so3PauliE 0 * so3PauliE 1 ≠ so3PauliE 1 * so3PauliE 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [so3PauliE, pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hI3half : (Complex.I : ℂ) ^ 3 * (1 / 2 : ℂ) = 0 := by
    linear_combination h00
  have hI3 : (Complex.I : ℂ) ^ 3 = 0 :=
    (mul_eq_zero.mp hI3half).resolve_right (by norm_num)
  rw [complexI_cube] at hI3
  exact Complex.I_ne_zero (neg_eq_zero.mp hI3)

private lemma so3Pauli_lie (a b : Fin 3) :
    so3PauliE a * so3PauliE b - so3PauliE b * so3PauliE a =
      ∑ c : Fin 3, ((((![1, 1, 1] : Fin 3 → ℝ) c)⁻¹ * leviCivita3 a b c)) • so3PauliE c := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [so3PauliE, pauli1, pauli2, pauli3, leviCivita3, Fin.sum_univ_three,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring_nf <;>
    simp only [Complex.I_sq, complexI_cube] <;> ring

private lemma so3Pauli_gamma_anticomm (a b : Fin 3) :
    so3PauliGamma a * so3PauliGamma b + so3PauliGamma b * so3PauliGamma a =
      (if a = b then 2 * ((![1, 1, 1] : Fin 3 → ℝ) a) else 0) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [so3PauliGamma, pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private lemma so3_jacobi (a b c x : Fin 3) :
    ∑ m : Fin 3, ((![1, 1, 1] : Fin 3 → ℝ) m)⁻¹ *
      (leviCivita3 a b m * leviCivita3 m c x + leviCivita3 b c m * leviCivita3 m a x +
        leviCivita3 c a m * leviCivita3 m b x) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;>
    simp [leviCivita3, Fin.sum_univ_three] <;> norm_num

set_option maxHeartbeats 400000 in
private lemma sl2_kostant_jacobi (a b c x : Fin 3) :
    ∑ m : Fin 3, ((![1, 1, -1] : Fin 3 → ℝ) m)⁻¹ *
      ((-leviCivita3 a b m) * (-leviCivita3 m c x) +
        (-leviCivita3 b c m) * (-leviCivita3 m a x) +
        (-leviCivita3 c a m) * (-leviCivita3 m b x)) = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;>
    norm_num [leviCivita3, Fin.sum_univ_three]

/-- Concrete `so(3)` Kostant cubic Dirac verification on `M₂(ℂ) ⊗[ℝ] M₂(ℂ)` with
noncommutative generators `e_a = -(i/2) σ_a`, `γ_a = σ_a`, `η = ![1,1,1]`:
`casimirG = (-3/4) I`, `weylNormSq = 1/4`, and `D(so(3))² = -(I ⊗ I)`. -/
theorem kostant_so3_sq_eq_neg_one :
    let D := kostantCubicDirac so3PauliE so3PauliGamma ![1, 1, 1] leviCivita3
    so3PauliE 0 * so3PauliE 1 ≠ so3PauliE 1 * so3PauliE 0 ∧
    casimirG so3PauliE ![1, 1, 1] = (-3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    weylNormSq leviCivita3 ![1, 1, 1] = (1 / 4 : ℝ) ∧
    D * D = -((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro D
  have hD := kostant_cubic_dirac_sq_eq so3PauliE so3PauliGamma ![1, 1, 1] leviCivita3
    (fun a => by fin_cases a <;> norm_num)
    leviCivita3_h12 leviCivita3_h23 so3Pauli_lie so3Pauli_gamma_anticomm so3_jacobi
  have hcas : casimirG so3PauliE ![1, 1, 1] = (-3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [casimirG, Fin.sum_univ_three, so3PauliE, pauli1, pauli2, pauli3,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> rw [Complex.I_sq] <;> norm_num
  have hweyl : weylNormSq leviCivita3 ![1, 1, 1] = (1 / 4 : ℝ) := by
    simp [weylNormSq, Fin.sum_univ_three, leviCivita3]
    norm_num
  refine ⟨so3Pauli_noncomm, hcas, hweyl, ?_⟩
  change D * D = _
  rw [hD, hcas, hweyl]
  rw [← TensorProduct.smul_tmul']
  rw [← sub_smul]
  norm_num

/-- Concrete `sl₂(ℝ)` Kostant cubic Dirac verification on `M₂(ℝ) ⊗[ℝ] M₂(ℝ)` with
indefinite metric `η = ![1, 1, -1]`, noncommutative `{H/2, E/2, K/2}`,
`casimirG = (3/4) I`, `weylNormSq = -1/4`, and `D(sl₂(ℝ))² = +(I ⊗ I)`. -/
theorem kostant_sl2_sq_eq_one :
    let e : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![((1 / 2 : ℝ) • sl2H), ((1 / 2 : ℝ) • sl2E), ((1 / 2 : ℝ) • sl2K)]
    let γ : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := ![sl2H, sl2E, sl2K]
    let η : Fin 3 → ℝ := ![1, 1, -1]
    let f : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c => -leviCivita3 a b c
    let D := kostantCubicDirac e γ η f
    e 0 * e 1 ≠ e 1 * e 0 ∧
    casimirG e η = (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    weylNormSq f η = (-1 / 4 : ℝ) ∧
    D * D = (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro e γ η f D
  have hnoncomm : e 0 * e 1 ≠ e 1 * e 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [e, sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hf12 : ∀ a b c, f a b c = -f b a c := fun a b c => by
    dsimp [f]; rw [leviCivita3_h12]
  have hf23 : ∀ a b c, f a b c = -f a c b := fun a b c => by
    dsimp [f]; rw [leviCivita3_h23]
  have hLie : ∀ a b : Fin 3, e a * e b - e b * e a = ∑ c : Fin 3, ((η c)⁻¹ * f a b c) • e c := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [e, η, f, sl2H, sl2E, sl2K, leviCivita3, Fin.sum_univ_three,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hγ : ∀ a b : Fin 3, γ a * γ b + γ b * γ a =
      (if a = b then 2 * η a else 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [γ, η, sl2H, sl2E, sl2K, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hJac : ∀ a b c x : Fin 3, ∑ m : Fin 3, (η m)⁻¹ *
      (f a b m * f m c x + f b c m * f m a x + f c a m * f m b x) = 0 := by
    intro a b c x
    dsimp [η, f]
    exact sl2_kostant_jacobi a b c x
  have hD := kostant_cubic_dirac_sq_eq e γ η f (fun a => by fin_cases a <;> simp [η] <;> norm_num)
    hf12 hf23 hLie hγ hJac
  have hcas : casimirG e η = (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [casimirG, Fin.sum_univ_three, e, η, sl2H, sl2E, sl2K,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hweyl : weylNormSq f η = (-1 / 4 : ℝ) := by
    simp [weylNormSq, f, η, Fin.sum_univ_three, leviCivita3]
    norm_num
  refine ⟨hnoncomm, hcas, hweyl, ?_⟩
  change D * D = _
  rw [hD, hcas, hweyl, ← TensorProduct.smul_tmul', ← sub_smul]
  norm_num

private def fin1PlusFin2EquivFin3 : Fin 1 ⊕ Fin 2 ≃ Fin 3 where
  toFun := Sum.elim (fun _ => 2) (fun a => ⟨a.1, by omega⟩)
  invFun x := match x with | 0 => .inr 0 | 1 => .inr 1 | 2 => .inl 0
  left_inv x := by
    rcases x with i | a
    · fin_cases i; simp
    · fin_cases a <;> simp
  right_inv x := by fin_cases x <;> simp

/-- Kronecker `ℝ`-algebra homomorphism `M₂(ℂ) ⊗[ℝ] M₂(ℂ) →ₐ[ℝ] M₄(ℂ)` (`Fin 2 × Fin 2`). -/
noncomputable def mat2ComplexKroneckerAlgHom :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Algebra.TensorProduct.lift
    { toFun := fun A : Matrix (Fin 2) (Fin 2) ℂ =>
          Matrix.kronecker A (1 : Matrix (Fin 2) (Fin 2) ℂ)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun A B => by
        calc
          Matrix.kronecker (A * B) (1 : Matrix (Fin 2) (Fin 2) ℂ)
              = Matrix.kronecker (A * B) (1 * 1) := by simp
          _ = Matrix.kronecker A 1 * Matrix.kronecker B 1 :=
                Matrix.mul_kronecker_mul A B 1 1
      map_zero' := by simpa using Matrix.zero_kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ)
      map_add' := fun A B => Matrix.add_kronecker A B 1
      commutes' := fun r => by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
          simp [Matrix.kronecker_apply, Matrix.one_apply, Matrix.algebraMap_matrix_apply,
            Prod.mk.injEq, h₁, h₂] }
    { toFun := fun B : Matrix (Fin 2) (Fin 2) ℂ =>
          Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) B
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun A B => by
        calc
          Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) (A * B)
              = Matrix.kronecker (1 * 1) (A * B) := by simp
          _ = Matrix.kronecker 1 A * Matrix.kronecker 1 B :=
                Matrix.mul_kronecker_mul 1 1 A B
      map_zero' := by simpa using Matrix.kronecker_zero (1 : Matrix (Fin 2) (Fin 2) ℂ)
      map_add' := fun A B => Matrix.kronecker_add 1 A B
      commutes' := fun r => by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        by_cases h₁ : i₁ = j₁ <;> by_cases h₂ : i₂ = j₂ <;>
          simp [Matrix.kronecker_apply, Matrix.one_apply, Matrix.algebraMap_matrix_apply,
            Prod.mk.injEq, h₁, h₂] }
    (fun A B => by
      change Matrix.kronecker A (1 : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) B =
        Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) B *
          Matrix.kronecker A (1 : Matrix (Fin 2) (Fin 2) ℂ)
      calc
        Matrix.kronecker A (1 : Matrix (Fin 2) (Fin 2) ℂ) *
              Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) B
            = Matrix.kronecker (A * 1) (1 * B) :=
                (Matrix.mul_kronecker_mul A 1 1 B).symm
        _ = Matrix.kronecker (1 * A) (B * 1) := by simp
        _ = Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) B *
              Matrix.kronecker A (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
                Matrix.mul_kronecker_mul 1 A B 1)

private lemma mat2ComplexKroneckerAlgHom_tmul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    mat2ComplexKroneckerAlgHom (A ⊗ₜ[ℝ] B) = Matrix.kronecker A B := by
  simp only [mat2ComplexKroneckerAlgHom, Algebra.TensorProduct.lift_tmul]
  change Matrix.kronecker A (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) B = Matrix.kronecker A B
  calc
    Matrix.kronecker A (1 : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) B =
      Matrix.kronecker (A * 1) (1 * B) :=
        (Matrix.mul_kronecker_mul A 1 1 B).symm
    _ = Matrix.kronecker A B := by simp

set_option maxHeartbeats 400000 in
/-- Concrete relative `(so(3), so(2))` Kostant Dirac square identity (`[Δ(e₃), D(so(3), so(2))] = 0`
and `D(so(3), so(2))² = -(1/2)(I ⊗ I) + (1/2)(σ₃ ⊗ σ₃)` on `M₄(ℂ)`). -/
theorem kostant_so3_rel_so2_sq :
    let k : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![so3PauliE 2]
    let p : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![so3PauliE 0, so3PauliE 1]
    let γ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![so3PauliGamma 0, so3PauliGamma 1]
    let ηk : Fin 1 → ℝ := ![1]
    let ηp : Fin 2 → ℝ := ![1, 1]
    let f : (Fin 1 ⊕ Fin 2) → (Fin 1 ⊕ Fin 2) → (Fin 1 ⊕ Fin 2) → ℝ :=
      fun x y z => leviCivita3 (fin1PlusFin2EquivFin3 x) (fin1PlusFin2EquivFin3 y) (fin1PlusFin2EquivFin3 z)
    let Drel := kostantRelCubicDirac p γ ηp f
    (diagK k γ ηp f 0 * Drel - Drel * diagK k γ ηp f 0 = 0) ∧
    (Drel * Drel =
      (-1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
        (1 / 2 : ℝ) • ((Complex.I • pauli3) ⊗ₜ[ℝ] (Complex.I • pauli3))) ∧
    (mat2ComplexKroneckerAlgHom (Drel * Drel) =
      (-1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        (1 / 2 : ℂ) • Matrix.kronecker pauli3 pauli3) := by
  intro k p γ ηk ηp f Drel
  have hred : ∀ i j : Fin 1, ∀ a : Fin 2, f (.inl i) (.inl j) (.inr a) = 0 := by
    intro i j a; fin_cases i; fin_cases j; fin_cases a <;> simp [f, fin1PlusFin2EquivFin3, leviCivita3]
  have hLie : ∀ x y : Fin 1 ⊕ Fin 2,
      Sum.elim k p x * Sum.elim k p y - Sum.elim k p y * Sum.elim k p x =
        ∑ z : Fin 1 ⊕ Fin 2, ((Sum.elim ηk ηp z)⁻¹ * f x y z) • Sum.elim k p z := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [k, p, ηk, ηp, f, fin1PlusFin2EquivFin3, so3PauliE, pauli1, pauli2, pauli3,
        leviCivita3, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.mul_apply,
        Algebra.algebraMap_eq_smul_one] <;>
      field_simp <;> ring_nf <;> simp only [Complex.I_sq, complexI_cube] <;> ring
  have hLieKP : ∀ i : Fin 1, ∀ a : Fin 2,
      k i * p a - p a * k i = ∑ b : Fin 2, ((ηp b)⁻¹ * f (.inl i) (.inr a) (.inr b)) • p b := by
    intro i a
    have hl := hLie (.inl i) (.inr a)
    rw [Fintype.sum_sum_type] at hl
    have hzero : (∑ j : Fin 1, ((Sum.elim ηk ηp (.inl j))⁻¹ * f (.inl i) (.inr a) (.inl j)) •
        Sum.elim k p (.inl j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      fin_cases i; fin_cases j; fin_cases a <;> simp [f, fin1PlusFin2EquivFin3, leviCivita3]
    rw [hzero, zero_add] at hl
    exact hl
  have hγ : ∀ a b : Fin 2, γ a * γ b + γ b * γ a =
      (if a = b then 2 * ηp a else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro a b; fin_cases a <;> fin_cases b <;>
      ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [γ, ηp, so3PauliGamma, pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hJac : ∀ w x y z : Fin 1 ⊕ Fin 2,
      ∑ m : Fin 1 ⊕ Fin 2, (Sum.elim ηk ηp m)⁻¹ *
        (f w x m * f m y z + f x y m * f m w z + f y w m * f m x z) = 0 := by
    intro w x y z
    have hη : ∀ m : Fin 1 ⊕ Fin 2, Sum.elim ηk ηp m = 1 := by
      intro m
      rcases m with i | a
      · fin_cases i <;> rfl
      · fin_cases a <;> rfl
    have hη3 : ∀ m : Fin 3, (![1, 1, 1] : Fin 3 → ℝ) m = 1 := by
      intro m
      fin_cases m <;> rfl
    simp_rw [hη, f]
    simp only [inv_one, one_mul]
    let g : Fin 3 → ℝ := fun m =>
      leviCivita3 (fin1PlusFin2EquivFin3 w) (fin1PlusFin2EquivFin3 x) m *
        leviCivita3 m (fin1PlusFin2EquivFin3 y) (fin1PlusFin2EquivFin3 z) +
      leviCivita3 (fin1PlusFin2EquivFin3 x) (fin1PlusFin2EquivFin3 y) m *
        leviCivita3 m (fin1PlusFin2EquivFin3 w) (fin1PlusFin2EquivFin3 z) +
      leviCivita3 (fin1PlusFin2EquivFin3 y) (fin1PlusFin2EquivFin3 w) m *
        leviCivita3 m (fin1PlusFin2EquivFin3 x) (fin1PlusFin2EquivFin3 z)
    change (∑ m : Fin 1 ⊕ Fin 2, g (fin1PlusFin2EquivFin3 m)) = 0
    rw [Equiv.sum_comp fin1PlusFin2EquivFin3]
    simpa [g, hη3, Fin.sum_univ_three] using so3_jacobi
      (fin1PlusFin2EquivFin3 w) (fin1PlusFin2EquivFin3 x)
      (fin1PlusFin2EquivFin3 y) (fin1PlusFin2EquivFin3 z)
  have hcomm := kostant_rel_cubic_dirac_comm_diagK k p γ ηk ηp f
    (fun a => by fin_cases a <;> simp [ηp])
    (fun x y z => leviCivita3_h12 _ _ _)
    (fun x y z => leviCivita3_h23 _ _ _)
    hred hLieKP hγ hJac 0
  have hD : Drel = p 0 ⊗ₜ[ℝ] γUp γ ηp 0 + p 1 ⊗ₜ[ℝ] γUp γ ηp 1 := by
    dsimp [Drel, kostantRelCubicDirac, kostantRelCubicCl]
    have hq0 : (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
        f (.inr a) (.inr b) (.inr c) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => ?_
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [f, fin1PlusFin2EquivFin3, leviCivita3]
    rw [hq0, smul_zero, TensorProduct.tmul_zero, add_zero, Fin.sum_univ_two]
  have hp01 : p 0 * p 1 = -((1 / 4 : ℝ) • (Complex.I • pauli3)) := by
    change so3PauliE 0 * so3PauliE 1 = _
    exact so3PauliE_mul12
  have hp10 : p 1 * p 0 = (1 / 4 : ℝ) • (Complex.I • pauli3) := by
    change so3PauliE 1 * so3PauliE 0 = _
    exact so3PauliE_mul21
  have hγ01 : γUp γ ηp 0 * γUp γ ηp 1 = Complex.I • pauli3 := by
    change ((1 : ℝ)⁻¹ • pauli1) * ((1 : ℝ)⁻¹ • pauli2) = Complex.I • pauli3
    simpa only [inv_one, one_smul] using pauli12_mul
  have hγ10 : γUp γ ηp 1 * γUp γ ηp 0 = -(Complex.I • pauli3) := by
    change ((1 : ℝ)⁻¹ • pauli2) * ((1 : ℝ)⁻¹ • pauli1) = -(Complex.I • pauli3)
    simpa only [inv_one, one_smul] using pauli21_mul
  have hp00 : p 0 * p 0 = (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change so3PauliE 0 * so3PauliE 0 = _
    exact so3PauliE_sq0
  have hp11 : p 1 * p 1 = (-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change so3PauliE 1 * so3PauliE 1 = _
    exact so3PauliE_sq1
  have hγ00 : γUp γ ηp 0 * γUp γ ηp 0 = 1 := by
    change ((1 : ℝ)⁻¹ • pauli1) * ((1 : ℝ)⁻¹ • pauli1) = 1
    simpa only [inv_one, one_smul] using pauli1_sq
  have hγ11 : γUp γ ηp 1 * γUp γ ηp 1 = 1 := by
    change ((1 : ℝ)⁻¹ • pauli2) * ((1 : ℝ)⁻¹ • pauli2) = 1
    simpa only [inv_one, one_smul] using pauli2_sq
  have hdiag :
      ((-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₜ[ℝ]
          (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₜ[ℝ]
          (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (-1 / 2 : ℝ) •
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ]
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hterm :
        ((-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₜ[ℝ]
            (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          (-1 / 4 : ℝ) •
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      simpa using (TensorProduct.smul_tmul_smul (-1 / 4 : ℝ) (1 : ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ))
    calc
      _ = (-1 / 4 : ℝ) •
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          (-1 / 4 : ℝ) •
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
            congrArg₂ (fun x y => x + y) hterm hterm
      _ = (-1 / 2 : ℝ) •
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [← add_smul]
            congr 1
            norm_num
  have hcrossFactor :
      -((1 / 4 : ℝ) • (Complex.I • pauli3)) =
        (-1 / 4 : ℝ) • (Complex.I • pauli3) := by
    calc
      -((1 / 4 : ℝ) • (Complex.I • pauli3)) =
          (-(1 / 4 : ℝ)) • (Complex.I • pauli3) :=
            (neg_smul (1 / 4 : ℝ) (Complex.I • pauli3)).symm
      _ = (-1 / 4 : ℝ) • (Complex.I • pauli3) := by
            rw [show -(1 / 4 : ℝ) = (-1 / 4 : ℝ) by norm_num]
  have hcrossTerm₁ :
      (-((1 / 4 : ℝ) • (Complex.I • pauli3))) ⊗ₜ[ℝ] (Complex.I • pauli3) =
        (-1 / 4 : ℝ) • ((Complex.I • pauli3) ⊗ₜ[ℝ] (Complex.I • pauli3)) := by
    rw [hcrossFactor]
    simpa using (TensorProduct.smul_tmul_smul (-1 / 4 : ℝ) (1 : ℝ)
      (Complex.I • pauli3) (Complex.I • pauli3))
  have hnegGamma :
      -(Complex.I • pauli3) = (-1 : ℝ) • (Complex.I • pauli3) := by
    simp
  have hcrossTerm₂ :
      ((1 / 4 : ℝ) • (Complex.I • pauli3)) ⊗ₜ[ℝ] (-(Complex.I • pauli3)) =
        (-1 / 4 : ℝ) • ((Complex.I • pauli3) ⊗ₜ[ℝ] (Complex.I • pauli3)) := by
    rw [hnegGamma]
    convert TensorProduct.smul_tmul_smul (1 / 4 : ℝ) (-1 : ℝ)
      (Complex.I • pauli3) (Complex.I • pauli3) using 1 <;> norm_num
  have hcross :
      (-((1 / 4 : ℝ) • (Complex.I • pauli3))) ⊗ₜ[ℝ] (Complex.I • pauli3) +
        ((1 / 4 : ℝ) • (Complex.I • pauli3)) ⊗ₜ[ℝ] (-(Complex.I • pauli3)) =
      (-1 / 2 : ℝ) • ((Complex.I • pauli3) ⊗ₜ[ℝ] (Complex.I • pauli3)) := by
    rw [hcrossTerm₁, hcrossTerm₂, ← add_smul]
    congr 1
    norm_num
  have hDsq : Drel * Drel =
      (-1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
        (1 / 2 : ℝ) • ((Complex.I • pauli3) ⊗ₜ[ℝ] (Complex.I • pauli3)) := by
    rw [hD, add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hp00, hp11, hγ00, hγ11, hp01, hp10, hγ01, hγ10]
    calc
      _ = (((-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₜ[ℝ]
            (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₜ[ℝ]
            (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          ((-((1 / 4 : ℝ) • (Complex.I • pauli3))) ⊗ₜ[ℝ] (Complex.I • pauli3) +
            ((1 / 4 : ℝ) • (Complex.I • pauli3)) ⊗ₜ[ℝ] (-(Complex.I • pauli3))) := by
              abel
      _ = (-1 / 2 : ℝ) •
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
          (1 / 2 : ℝ) • ((Complex.I • pauli3) ⊗ₜ[ℝ] (Complex.I • pauli3)) := by
              rw [hdiag, hcross]
              module
  refine ⟨hcomm, hDsq, ?_⟩
  rw [hDsq, map_sub, map_smul, map_smul]
  have hunit : mat2ComplexKroneckerAlgHom
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℝ] (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    simp [mat2ComplexKroneckerAlgHom, Matrix.mul_kronecker_mul]
  have hpauli : mat2ComplexKroneckerAlgHom
      ((Complex.I • pauli3) ⊗ₜ[ℝ] (Complex.I • pauli3)) =
        -Matrix.kronecker pauli3 pauli3 := by
    rw [mat2ComplexKroneckerAlgHom_tmul]
    calc
      Matrix.kronecker (Complex.I • pauli3) (Complex.I • pauli3) =
          Complex.I • Matrix.kronecker (Complex.I • pauli3) pauli3 :=
            Matrix.kronecker_smul Complex.I (Complex.I • pauli3) pauli3
      _ = Complex.I • (Complex.I • Matrix.kronecker pauli3 pauli3) :=
            congrArg (fun M => Complex.I • M)
              (Matrix.smul_kronecker Complex.I pauli3 pauli3)
      _ = -Matrix.kronecker pauli3 pauli3 := by
            rw [smul_smul]
            rw [show Complex.I * Complex.I = -1 by
              calc
                Complex.I * Complex.I = Complex.I ^ 2 := by rw [pow_two]
                _ = -1 := Complex.I_sq]
            simp
  rw [hunit, hpauli]
  simp only [smul_neg, sub_neg_eq_add]
  have hRtoC (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := rfl
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [Matrix.kronecker_apply, Matrix.algebraMap_matrix_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.one_apply, pauli3, Algebra.smul_def, hRtoC] <;> ring

end KostantConcreteWitnesses

private def part3Mat2RA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
private def part3Mat2RB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

theorem part3_sl2_noncomm_witness : part3Mat2RA * part3Mat2RB ≠ part3Mat2RB * part3Mat2RA := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [part3Mat2RA, part3Mat2RB, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

private def part3Mat2CA : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def part3Mat2CB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem part3_mat2C_noncomm_witness : part3Mat2CA * part3Mat2CB ≠ part3Mat2CB * part3Mat2CA := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [part3Mat2CA, part3Mat2CB, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem part3_mat2R_noncomm_witness {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

private def part3Mat4A : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private def part3Mat4B : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem part3_mat4_noncomm_witness : part3Mat4A * part3Mat4B ≠ part3Mat4B * part3Mat4A := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [part3Mat4A, part3Mat4B, Matrix.mul_apply, Fin.sum_univ_four] at h01
  norm_num at h01

end

end InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
