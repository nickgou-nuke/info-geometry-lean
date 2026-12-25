/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.DiracPauliGamma
import InfoGeometry.Canonical.DiracPauliCl13Bridge
import InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Cl(1,3) Dirac Homomorphism, γ⁰-Krein Adjoint, Cayley-Hestenes Rotor, and Discrete P, C, T_lin

Layer C1 formalization over `DiracMatrix := Matrix (Fin 4) (Fin 4) ℂ`:

1. Native Mathlib `CliffordAlgebra minkowskiQuadForm` with `(+,-,-,-)` signature and
   `cl13DiracHom : CliffordAlgebra minkowskiQuadForm →ₐ[ℂ] DiracMatrix` via `CliffordAlgebra.lift`,
   compatible with `diracPauliCl13`.
2. Exact Dirac adjoint `diracAdjoint gamma0 X = gamma0 * star X * gamma0` (where `star X = Xᴴ`),
   proving `(γ^μ)^# = γ^μ`, `(γ⁵)^2 = 1`, `(γ⁵)^# = -γ⁵`, `{γ⁵, γ^μ} = 0`,
   `(Σ^{μν})^# = Σ^{μν}`, `[Σ^{μν}, γ⁵] = 0`, and bivector properties.
3. Generic and concrete rational Cayley-Hestenes Lorentz rotor `cayleyRotor B = (1 - B) * (1 + B)⁻¹`
   satisfying `S† γ⁰ S = γ⁰`, `S γ⁰ S† = γ⁰`, `S^# S = 1`, `S S^# = 1`, and `[S, γ⁵] = 0`,
   instantiated at `B = (1/4) γ⁰ γ³ + (1/5) γ¹ γ²`.
4. Discrete symmetries `P = gamma0`, `C = i γ² γ⁰`, and `T_lin = i γ¹ γ³` (with Kramers
   `T_lin * T_lin^* = -1`, `C† γ⁰ C = -γ⁰`, `C (γ^μ)ᵀ C⁻¹ = -γ^μ`).
-/

noncomputable section

namespace InfoGeometry.Clifford.DiracCl13KreinCayleyCPT

open scoped Matrix
open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Canonical.DiracPauliCl13Bridge
open InfoGeometry.Twistor.CayleyMinkowskiCartanDomain

/-! ## Section 1: Native Mathlib `Cl(1,3)` Clifford Homomorphism & Dirac-Krein Closure -/

/-- Minkowski quadratic form on `Fin 4 → ℂ` with signature `(+, -, -, -)`. -/
def minkowskiQuadForm : QuadraticForm ℂ (Fin 4 → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (![1, -1, -1, -1] : Fin 4 → ℂ)

@[simp] theorem minkowskiQuadForm_apply (x : Fin 4 → ℂ) :
    minkowskiQuadForm x = x 0 * x 0 - x 1 * x 1 - x 2 * x 2 - x 3 * x 3 := by
  simp only [minkowskiQuadForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

@[simp] theorem minkowskiQuadForm_single (μ : Fin 4) :
    minkowskiQuadForm (Pi.single μ (1 : ℂ)) = eta μ μ := by
  fin_cases μ <;> simp [minkowskiQuadForm_apply, eta]

/-- Linear map sending a coordinate vector `v : Fin 4 → ℂ` to `∑ μ, v μ • gamma μ`. -/
def gammaLinear : (Fin 4 → ℂ) →ₗ[ℂ] DiracMatrix where
  toFun v := ∑ μ : Fin 4, v μ • gamma μ
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

@[simp] theorem gammaLinear_single (μ : Fin 4) :
    gammaLinear (Pi.single μ (1 : ℂ)) = gamma μ := by
  fin_cases μ <;> simp [gammaLinear, Fin.sum_univ_four]

theorem gammaLinear_sq (v : Fin 4 → ℂ) :
    gammaLinear v * gammaLinear v = algebraMap ℂ DiracMatrix (minkowskiQuadForm v) := by
  have h00 : gamma 0 * gamma 0 = 1 := gamma0_mul_self
  have h11 : gamma 1 * gamma 1 = -1 := gamma1_mul_self
  have h22 : gamma 2 * gamma 2 = -1 := gamma2_mul_self
  have h33 : gamma 3 * gamma 3 = -1 := gamma3_mul_self
  have h01 : gamma 0 * gamma 1 + gamma 1 * gamma 0 = 0 := gamma0_gamma1_anticomm
  have h02 : gamma 0 * gamma 2 + gamma 2 * gamma 0 = 0 := gamma0_gamma2_anticomm
  have h03 : gamma 0 * gamma 3 + gamma 3 * gamma 0 = 0 := gamma0_gamma3_anticomm
  have h12 : gamma 1 * gamma 2 + gamma 2 * gamma 1 = 0 := gamma1_gamma2_anticomm
  have h13 : gamma 1 * gamma 3 + gamma 3 * gamma 1 = 0 := gamma1_gamma3_anticomm
  have h23 : gamma 2 * gamma 3 + gamma 3 * gamma 2 = 0 := gamma2_gamma3_anticomm
  have h10 : gamma 1 * gamma 0 = -(gamma 0 * gamma 1) := eq_neg_of_add_eq_zero_right h01
  have h20 : gamma 2 * gamma 0 = -(gamma 0 * gamma 2) := eq_neg_of_add_eq_zero_right h02
  have h30 : gamma 3 * gamma 0 = -(gamma 0 * gamma 3) := eq_neg_of_add_eq_zero_right h03
  have h21 : gamma 2 * gamma 1 = -(gamma 1 * gamma 2) := eq_neg_of_add_eq_zero_right h12
  have h31 : gamma 3 * gamma 1 = -(gamma 1 * gamma 3) := eq_neg_of_add_eq_zero_right h13
  have h32 : gamma 3 * gamma 2 = -(gamma 2 * gamma 3) := eq_neg_of_add_eq_zero_right h23
  dsimp [gammaLinear]
  rw [Fin.sum_univ_four, add_mul, add_mul, add_mul, mul_add, mul_add, mul_add,
    mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add]
  simp only [smul_mul_smul_comm]
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  simp only [smul_neg, Algebra.algebraMap_eq_smul_one, minkowskiQuadForm_apply]
  module

/-- Native Mathlib Clifford algebra homomorphism `Cl(1,3) →ₐ[ℂ] DiracMatrix`. -/
def cl13DiracHom : CliffordAlgebra minkowskiQuadForm →ₐ[ℂ] DiracMatrix :=
  CliffordAlgebra.lift minkowskiQuadForm ⟨gammaLinear, gammaLinear_sq⟩

@[simp] theorem cl13DiracHom_ι (v : Fin 4 → ℂ) :
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm v) = gammaLinear v :=
  CliffordAlgebra.lift_ι_apply _ _ v

@[simp] theorem cl13DiracHom_ι_single (μ : Fin 4) :
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single μ (1 : ℂ))) = gamma μ := by
  rw [cl13DiracHom_ι, gammaLinear_single]

theorem cl13DiracHom_one : cl13DiracHom 1 = 1 :=
  map_one cl13DiracHom

theorem cl13DiracHom_mul (a b : CliffordAlgebra minkowskiQuadForm) :
    cl13DiracHom (a * b) = cl13DiracHom a * cl13DiracHom b :=
  map_mul cl13DiracHom a b

theorem cl13DiracHom_diracPauliCl13 :
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single 0 (1 : ℂ))) = diracPauliCl13.gamma0 ∧
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single 1 (1 : ℂ))) = diracPauliCl13.gamma1 ∧
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single 2 (1 : ℂ))) = diracPauliCl13.gamma2 ∧
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single 3 (1 : ℂ))) = diracPauliCl13.gamma3 := by
  simp [gamma]

@[simp] theorem star_gamma0 : star gamma0 = gamma0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma0, Matrix.star_apply]

@[simp] theorem star_gamma1 : star gamma1 = -gamma1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma1, Matrix.star_apply]

@[simp] theorem star_gamma2 : star gamma2 = -gamma2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma2, Matrix.star_apply]

@[simp] theorem star_gamma3 : star gamma3 = -gamma3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma3, Matrix.star_apply]

@[simp] theorem star_gamma5 : star gamma5 = gamma5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gamma5, Matrix.star_apply]

/-- Every Dirac gamma matrix is `γ⁰`-Krein self-adjoint: `(γ^μ)^# = γ^μ`. -/
theorem diracAdjoint_gamma (μ : Fin 4) :
    diracAdjoint gamma0 (gamma μ) = gamma μ := by
  unfold diracAdjoint
  fin_cases μ
  · simp [gamma, gamma0_mul_self]
  · have h10 : gamma1 * gamma0 = -(gamma0 * gamma1) :=
      eq_neg_of_add_eq_zero_right gamma0_gamma1_anticomm
    change gamma0 * star gamma1 * gamma0 = gamma1
    rw [star_gamma1, mul_neg, neg_mul, mul_assoc, h10, mul_neg, neg_neg, ← mul_assoc,
      gamma0_mul_self, one_mul]
  · have h20 : gamma2 * gamma0 = -(gamma0 * gamma2) :=
      eq_neg_of_add_eq_zero_right gamma0_gamma2_anticomm
    change gamma0 * star gamma2 * gamma0 = gamma2
    rw [star_gamma2, mul_neg, neg_mul, mul_assoc, h20, mul_neg, neg_neg, ← mul_assoc,
      gamma0_mul_self, one_mul]
  · have h30 : gamma3 * gamma0 = -(gamma0 * gamma3) :=
      eq_neg_of_add_eq_zero_right gamma0_gamma3_anticomm
    change gamma0 * star gamma3 * gamma0 = gamma3
    rw [star_gamma3, mul_neg, neg_mul, mul_assoc, h30, mul_neg, neg_neg, ← mul_assoc,
      gamma0_mul_self, one_mul]

/-- Generator image under `cl13DiracHom` is `γ⁰`-Krein self-adjoint. -/
theorem cl13DiracHom_diracAdjoint (μ : Fin 4) :
    diracAdjoint gamma0 (cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single μ (1 : ℂ)))) =
      cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single μ (1 : ℂ))) := by
  rw [cl13DiracHom_ι_single]
  exact diracAdjoint_gamma μ

theorem gamma5_sq : gamma5 * gamma5 = 1 :=
  gamma5_mul_self

/-- `{γ⁵, γ^μ} = 0` for all `μ : Fin 4`. -/
theorem gamma5_anticomm_gamma (μ : Fin 4) :
    gamma5 * gamma μ + gamma μ * gamma5 = 0 :=
  gamma5_anticomm μ

/-- `(γ⁵)^# = -γ⁵`. -/
theorem diracAdjoint_gamma5 :
    diracAdjoint gamma0 gamma5 = -gamma5 := by
  unfold diracAdjoint
  have h50 : gamma5 * gamma0 = -(gamma0 * gamma5) :=
    eq_neg_of_add_eq_zero_left (gamma5_anticomm_gamma 0)
  rw [star_gamma5]
  change gamma0 * gamma5 * gamma0 = -gamma5
  rw [mul_assoc, h50, mul_neg, ← mul_assoc, gamma0_mul_self, one_mul]

/-- Helper: `diracAdjoint` is unital, additive, negating, and conjugate-linear. -/
theorem diracAdjoint_one : diracAdjoint gamma0 (1 : DiracMatrix) = 1 := by
  unfold diracAdjoint
  simp [gamma0_mul_self]

theorem diracAdjoint_add (X Y : DiracMatrix) :
    diracAdjoint gamma0 (X + Y) = diracAdjoint gamma0 X + diracAdjoint gamma0 Y := by
  unfold diracAdjoint
  simp only [star_add, mul_add, add_mul]

theorem diracAdjoint_neg (X : DiracMatrix) :
    diracAdjoint gamma0 (-X) = -diracAdjoint gamma0 X := by
  unfold diracAdjoint
  simp only [star_neg, mul_neg, neg_mul]

theorem diracAdjoint_sub (X Y : DiracMatrix) :
    diracAdjoint gamma0 (X - Y) = diracAdjoint gamma0 X - diracAdjoint gamma0 Y := by
  rw [sub_eq_add_neg, diracAdjoint_add, diracAdjoint_neg, ← sub_eq_add_neg]

theorem diracAdjoint_smul (c : ℂ) (X : DiracMatrix) :
    diracAdjoint gamma0 (c • X) = star c • diracAdjoint gamma0 X := by
  unfold diracAdjoint
  simp only [star_smul, mul_smul_comm, smul_mul_assoc]

/-- `Spin(3,1)` Lorentz generators are `γ⁰`-Krein self-adjoint: `(Σ^{μν})^# = Σ^{μν}`. -/
theorem lorentzGenerator_diracAdjoint (μ ν : Fin 4) :
    diracAdjoint gamma0 (lorentzGenerator μ ν) = lorentzGenerator μ ν := by
  unfold lorentzGenerator
  rw [diracAdjoint_smul, diracAdjoint_sub,
    diracAdjoint_mul gamma0_mul_self, diracAdjoint_mul gamma0_mul_self,
    diracAdjoint_gamma μ, diracAdjoint_gamma ν]
  have hstar : star (Complex.I / 4) = -(Complex.I / 4) := by
    simp [star_div₀]
    ring
  rw [hstar, neg_smul, ← smul_neg, neg_sub]

/-- `[Σ^{μν}, γ⁵] = 0`. -/
theorem lorentzGenerator_comm_gamma5 (μ ν : Fin 4) :
    Commute (lorentzGenerator μ ν) gamma5 := by
  have hμ : gamma5 * gamma μ = -(gamma μ * gamma5) :=
    eq_neg_of_add_eq_zero_left (gamma5_anticomm_gamma μ)
  have hν : gamma5 * gamma ν = -(gamma ν * gamma5) :=
    eq_neg_of_add_eq_zero_left (gamma5_anticomm_gamma ν)
  have hcomm := cpt_commutes_lorentz_bivector gamma5 (gamma μ) (gamma ν) hμ hν
  change lorentzGenerator μ ν * gamma5 = gamma5 * lorentzGenerator μ ν
  unfold lorentzGenerator
  rw [smul_mul_assoc, mul_smul_comm, ← hcomm]

/-- Clifford bivector `γ^μ γ^ν`. -/
def gammaBivector (μ ν : Fin 4) : DiracMatrix :=
  gamma μ * gamma ν

theorem gammaBivector_comm_gamma5 (μ ν : Fin 4) :
    Commute (gammaBivector μ ν) gamma5 := by
  have hμ : gamma μ * gamma5 = -(gamma5 * gamma μ) :=
    eq_neg_of_add_eq_zero_right (gamma5_anticomm_gamma μ)
  have hν : gamma ν * gamma5 = -(gamma5 * gamma ν) :=
    eq_neg_of_add_eq_zero_right (gamma5_anticomm_gamma ν)
  change (gamma μ * gamma ν) * gamma5 = gamma5 * (gamma μ * gamma ν)
  rw [mul_assoc, hν, mul_neg, ← mul_assoc, hμ, neg_mul, neg_neg, mul_assoc]

theorem gammaBivector_diracAdjoint_of_ne {μ ν : Fin 4} (hne : μ ≠ ν) :
    diracAdjoint gamma0 (gammaBivector μ ν) = -gammaBivector μ ν := by
  unfold gammaBivector
  rw [diracAdjoint_mul gamma0_mul_self, diracAdjoint_gamma μ, diracAdjoint_gamma ν]
  have h := gamma_anticomm μ ν
  simp [eta, hne] at h
  exact eq_neg_of_add_eq_zero_right h

/-! ## Section 2: Generic & Rational Cayley-Hestenes Lorentz Rotor -/

/-- Cayley-Hestenes rotor `S = (1 - B) * (1 + B)⁻¹`. -/
def cayleyRotor (B : DiracMatrix) : DiracMatrix :=
  (1 - B) * (1 + B)⁻¹

private lemma diracMatrix_mul_inv_of_isUnit {U : DiracMatrix} (hU : IsUnit U) :
    U * U⁻¹ = 1 :=
  Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU)

private lemma diracMatrix_inv_mul_of_isUnit {U : DiracMatrix} (hU : IsUnit U) :
    U⁻¹ * U = 1 :=
  Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU)

private lemma commute_one_sub_one_add (B : DiracMatrix) :
    (1 - B) * (1 + B) = (1 + B) * (1 - B) := by
  rw [sub_mul, one_mul, mul_add, mul_sub, mul_one, mul_one, add_mul, one_mul, sub_add_eq_sub_sub,
    add_sub_assoc]

private lemma one_add_mul_one_sub {R : Type*} [Ring R] (x : R) :
    (1 + x) * (1 - x) = 1 - x * x := by
  noncomm_ring

private lemma add_add_add_swap {M : Type*} [AddCommMonoid M] (a b c d : M) :
    (a + b) + (c + d) = (a + d) + (b + c) := by
  abel

private lemma sub_add_cancel_pair {G : Type*} [AddCommGroup G] (a b c d : G) :
    (a + b) - (c + -d) = (a + d) + (b - c) := by
  abel

theorem cayleyRotor_eq_inv_mul (B : DiracMatrix) (hU : IsUnit (1 + B)) :
    cayleyRotor B = (1 + B)⁻¹ * (1 - B) := by
  unfold cayleyRotor
  have hL := diracMatrix_inv_mul_of_isUnit hU
  have hR := diracMatrix_mul_inv_of_isUnit hU
  calc (1 - B) * (1 + B)⁻¹
      = ((1 + B)⁻¹ * (1 + B)) * (1 - B) * (1 + B)⁻¹ := by rw [hL, one_mul]
    _ = (1 + B)⁻¹ * ((1 + B) * (1 - B)) * (1 + B)⁻¹ := by simp only [mul_assoc]
    _ = (1 + B)⁻¹ * ((1 - B) * (1 + B)) * (1 + B)⁻¹ := by rw [commute_one_sub_one_add]
    _ = (1 + B)⁻¹ * (1 - B) * ((1 + B) * (1 + B)⁻¹) := by simp only [mul_assoc]
    _ = (1 + B)⁻¹ * (1 - B) := by rw [hR, mul_one]

/-- Generic Cayley-Hestenes rotor `γ⁰`-Krein unitarity package:
    for any `B` with `B^# = -B` and `IsUnit (1 + B)`,
    `S^# S = 1`, `S S^# = 1`, `S† γ⁰ S = γ⁰`, and `S γ⁰ S† = γ⁰`. -/
theorem cayleyRotor_diracKreinUnitary (B : DiracMatrix)
    (hB : diracAdjoint gamma0 B = -B) (hU : IsUnit (1 + B)) :
    let S := cayleyRotor B
    diracAdjoint gamma0 S * S = 1 ∧
    S * diracAdjoint gamma0 S = 1 ∧
    star S * gamma0 * S = gamma0 ∧
    S * gamma0 * star S = gamma0 := by
  intro S
  have hL := diracMatrix_inv_mul_of_isUnit hU
  have hR := diracMatrix_mul_inv_of_isUnit hU
  have hU_adj : diracAdjoint gamma0 (1 + B) = 1 - B := by
    rw [diracAdjoint_add, diracAdjoint_one, hB, sub_eq_add_neg]
  have hUm_adj : diracAdjoint gamma0 (1 - B) = 1 + B := by
    rw [diracAdjoint_sub, diracAdjoint_one, hB, sub_neg_eq_add]
  have hinv_adj_left : diracAdjoint gamma0 (1 + B)⁻¹ * (1 - B) = 1 := by
    rw [← hU_adj, ← diracAdjoint_mul gamma0_mul_self, hR, diracAdjoint_one]
  have hinv_adj_right : (1 - B) * diracAdjoint gamma0 (1 + B)⁻¹ = 1 := by
    rw [← hU_adj, ← diracAdjoint_mul gamma0_mul_self, hL, diracAdjoint_one]
  have hS_adj : diracAdjoint gamma0 S = diracAdjoint gamma0 (1 + B)⁻¹ * (1 + B) := by
    dsimp [S, cayleyRotor]
    rw [diracAdjoint_mul gamma0_mul_self, hUm_adj]
  have hS_adj_alt : diracAdjoint gamma0 S = (1 + B) * diracAdjoint gamma0 (1 + B)⁻¹ := by
    have hS' : S = (1 + B)⁻¹ * (1 - B) := cayleyRotor_eq_inv_mul B hU
    rw [hS', diracAdjoint_mul gamma0_mul_self, hUm_adj]
  have hleft_unit : diracAdjoint gamma0 S * S = 1 := by
    rw [hS_adj]
    dsimp [S]
    rw [cayleyRotor_eq_inv_mul B hU]
    calc (diracAdjoint gamma0 (1 + B)⁻¹ * (1 + B)) * ((1 + B)⁻¹ * (1 - B))
        = diracAdjoint gamma0 (1 + B)⁻¹ * ((1 + B) * (1 + B)⁻¹) * (1 - B) := by
            simp only [mul_assoc]
      _ = diracAdjoint gamma0 (1 + B)⁻¹ * (1 - B) := by rw [hR, mul_one]
      _ = 1 := hinv_adj_left
  have hright_unit : S * diracAdjoint gamma0 S = 1 := by
    rw [hS_adj_alt]
    dsimp [S, cayleyRotor]
    calc ((1 - B) * (1 + B)⁻¹) * ((1 + B) * diracAdjoint gamma0 (1 + B)⁻¹)
        = (1 - B) * ((1 + B)⁻¹ * (1 + B)) * diracAdjoint gamma0 (1 + B)⁻¹ := by
            simp only [mul_assoc]
      _ = (1 - B) * diracAdjoint gamma0 (1 + B)⁻¹ := by rw [hL, mul_one]
      _ = 1 := hinv_adj_right
  have hKrein_left : star S * gamma0 * S = gamma0 :=
    (isDiracKreinUnitary_iff gamma0_mul_self S).mp hleft_unit
  have hKrein_right : S * gamma0 * star S = gamma0 := by
    have hr' : S * (gamma0 * star S * gamma0) = 1 := hright_unit
    calc S * gamma0 * star S
        = S * (gamma0 * (star S * 1)) := by simp only [mul_assoc, mul_one]
      _ = S * (gamma0 * (star S * (gamma0 * gamma0))) := by rw [gamma0_mul_self]
      _ = (S * (gamma0 * star S * gamma0)) * gamma0 := by simp only [mul_assoc]
      _ = 1 * gamma0 := by rw [hr']
      _ = gamma0 := one_mul gamma0
  exact ⟨hleft_unit, hright_unit, hKrein_left, hKrein_right⟩

/-- Exact defect formula for the Dirac-Krein Cayley map.  With `V = (1 + B)⁻¹` and
`S = (1 - B)V`,
`γ⁰ - S† γ⁰ S = 2 V† (B† γ⁰ + γ⁰ B) V`.
Thus the vanishing-defect boundary is precisely the Dirac-Krein skew-adjoint condition;
no positivity claim is made for the indefinite interior form. -/
theorem cayleyRotor_diracKrein_defect_identity (B : DiracMatrix)
    (hU : IsUnit (1 + B)) :
    gamma0 - star (cayleyRotor B) * gamma0 * cayleyRotor B =
      (2 : ℂ) •
        (star ((1 + B)⁻¹) * (star B * gamma0 + gamma0 * B) * (1 + B)⁻¹) := by
  let V : DiracMatrix := (1 + B)⁻¹
  let U : DiracMatrix := 1 + B
  have hV_left : V * U = 1 := by
    dsimp [V, U]
    exact diracMatrix_inv_mul_of_isUnit hU
  have hV_right : U * V = 1 := by
    dsimp [V, U]
    exact diracMatrix_mul_inv_of_isUnit hU
  have hVstar_left : star V * star U = 1 := by
    have h := congrArg star hV_right
    simpa only [star_mul, star_one] using h
  have hstarU : star U = 1 + star B := by
    dsimp [U]
    simp only [star_add, star_one]
  have hstarMinus : star (1 - B) = 1 - star B := by
    simp only [star_sub, star_one]
  have hS : cayleyRotor B = (1 - B) * V := rfl
  have hSstar : star (cayleyRotor B) = star V * star (1 - B) := by
    rw [hS, star_mul]
  have hform : star U * gamma0 * U - star (1 - B) * gamma0 * (1 - B) =
      (2 : ℂ) • (star B * gamma0 + gamma0 * B) := by
    rw [hstarU, hstarMinus]
    dsimp [U]
    rw [two_smul]
    noncomm_ring
  calc
    gamma0 - star (cayleyRotor B) * gamma0 * cayleyRotor B =
        (star V * star U) * gamma0 * (U * V) -
          (star V * star (1 - B)) * gamma0 * ((1 - B) * V) := by
            rw [hVstar_left, hV_right, one_mul, mul_one, hSstar, hS]
    _ = star V * (star U * gamma0 * U - star (1 - B) * gamma0 * (1 - B)) * V := by
          noncomm_ring
    _ = star V * ((2 : ℂ) • (star B * gamma0 + gamma0 * B)) * V := by rw [hform]
    _ = (2 : ℂ) • (star V * (star B * gamma0 + gamma0 * B) * V) := by
          rw [mul_smul_comm, smul_mul_assoc]

/-- If `[B, γ⁵] = 0` and `1 + B` is invertible, then `[cayleyRotor B, γ⁵] = 0`. -/
theorem cayleyRotor_comm_gamma5 (B : DiracMatrix)
    (h5 : Commute B gamma5) (hU : IsUnit (1 + B)) :
    Commute (cayleyRotor B) gamma5 := by
  have hB5 : B * gamma5 = gamma5 * B := h5.eq
  have hL := diracMatrix_inv_mul_of_isUnit hU
  have hR := diracMatrix_mul_inv_of_isUnit hU
  have hU5 : (1 + B) * gamma5 = gamma5 * (1 + B) := by
    rw [add_mul, mul_add, one_mul, mul_one, hB5]
  have hUinv5 : (1 + B)⁻¹ * gamma5 = gamma5 * (1 + B)⁻¹ := by
    calc (1 + B)⁻¹ * gamma5
        = (1 + B)⁻¹ * gamma5 * ((1 + B) * (1 + B)⁻¹) := by rw [hR, mul_one]
      _ = (1 + B)⁻¹ * (gamma5 * (1 + B)) * (1 + B)⁻¹ := by simp only [mul_assoc]
      _ = (1 + B)⁻¹ * ((1 + B) * gamma5) * (1 + B)⁻¹ := by rw [hU5]
      _ = ((1 + B)⁻¹ * (1 + B)) * gamma5 * (1 + B)⁻¹ := by simp only [mul_assoc]
      _ = gamma5 * (1 + B)⁻¹ := by rw [hL, one_mul]
  have hm5 : (1 - B) * gamma5 = gamma5 * (1 - B) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hB5]
  change cayleyRotor B * gamma5 = gamma5 * cayleyRotor B
  unfold cayleyRotor
  calc (1 - B) * (1 + B)⁻¹ * gamma5
      = (1 - B) * ((1 + B)⁻¹ * gamma5) := by rw [mul_assoc]
    _ = (1 - B) * (gamma5 * (1 + B)⁻¹) := by rw [hUinv5]
    _ = ((1 - B) * gamma5) * (1 + B)⁻¹ := by rw [← mul_assoc]
    _ = (gamma5 * (1 - B)) * (1 + B)⁻¹ := by rw [hm5]
    _ = gamma5 * ((1 - B) * (1 + B)⁻¹) := by rw [mul_assoc]

/-- Concrete rational Lorentz bivector `(1/4) γ⁰ γ³ + (1/5) γ¹ γ²` over `ℚ(i) ⊂ ℂ`. -/
def sampleRationalBivector : DiracMatrix :=
  ((1 : ℂ) / 4) • (gamma0 * gamma3) + ((1 : ℂ) / 5) • (gamma1 * gamma2)

theorem sampleRationalBivector_diracAdjoint :
    diracAdjoint gamma0 sampleRationalBivector = -sampleRationalBivector := by
  unfold sampleRationalBivector
  rw [diracAdjoint_add, diracAdjoint_smul, diracAdjoint_smul]
  have hstar14 : star ((1 : ℂ) / 4) = (1 : ℂ) / 4 := by norm_num
  have hstar15 : star ((1 : ℂ) / 5) = (1 : ℂ) / 5 := by norm_num
  have hg0 : gamma 0 = gamma0 := rfl
  have hg1 : gamma 1 = gamma1 := rfl
  have hg2 : gamma 2 = gamma2 := rfl
  have hg3 : gamma 3 = gamma3 := rfl
  have h03 := gammaBivector_diracAdjoint_of_ne (by decide : (0 : Fin 4) ≠ 3)
  dsimp [gammaBivector] at h03
  rw [hg0, hg3] at h03
  have h12 := gammaBivector_diracAdjoint_of_ne (by decide : (1 : Fin 4) ≠ 2)
  dsimp [gammaBivector] at h12
  rw [hg1, hg2] at h12
  rw [hstar14, hstar15, h03, h12, smul_neg, smul_neg, ← neg_add]

theorem sampleRationalBivector_comm_gamma5 :
    Commute sampleRationalBivector gamma5 := by
  unfold sampleRationalBivector
  have h03 : Commute (gamma0 * gamma3) gamma5 := gammaBivector_comm_gamma5 0 3
  have h12 : Commute (gamma1 * gamma2) gamma5 := gammaBivector_comm_gamma5 1 2
  exact ((h03.smul_left ((1 : ℂ) / 4)).add_left (h12.smul_left ((1 : ℂ) / 5)))

theorem sampleRationalBivector_isUnit :
    IsUnit (1 + sampleRationalBivector) := by
  let P : DiracMatrix := gamma0 * gamma3 * (gamma1 * gamma2)
  let c : ℂ := ((391 : ℂ) / 400) ^ 2 + ((1 : ℂ) / 10) ^ 2
  let Q : DiracMatrix := ((391 : ℂ) / 400) • (1 : DiracMatrix) + ((1 : ℂ) / 10) • P
  let invCandidate : DiracMatrix := c⁻¹ • ((1 - sampleRationalBivector) * Q)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    norm_num
  have h03_sq : (gamma0 * gamma3) * (gamma0 * gamma3) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gamma0, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]
  have h12_sq : (gamma1 * gamma2) * (gamma1 * gamma2) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gamma1, gamma2, Matrix.mul_apply, Fin.sum_univ_succ]
  have hcomm_03_12 : (gamma0 * gamma3) * (gamma1 * gamma2) = (gamma1 * gamma2) * (gamma0 * gamma3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gamma0, gamma1, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]
  have hP_sq : P * P = -1 := by
    dsimp [P]
    calc (gamma0 * gamma3 * (gamma1 * gamma2)) * (gamma0 * gamma3 * (gamma1 * gamma2))
        = (gamma0 * gamma3) * ((gamma1 * gamma2) * (gamma0 * gamma3)) * (gamma1 * gamma2) := by
          simp only [mul_assoc]
      _ = (gamma0 * gamma3) * ((gamma0 * gamma3) * (gamma1 * gamma2)) * (gamma1 * gamma2) := by
          rw [hcomm_03_12]
      _ = ((gamma0 * gamma3) * (gamma0 * gamma3)) * ((gamma1 * gamma2) * (gamma1 * gamma2)) := by
          simp only [mul_assoc]
      _ = 1 * (-1) := by rw [h03_sq, h12_sq]
      _ = -1 := by rw [one_mul]
  have hB_sq : sampleRationalBivector * sampleRationalBivector =
      ((9 : ℂ) / 400) • 1 + ((1 : ℂ) / 10) • P := by
    dsimp [sampleRationalBivector, P]
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, h03_sq, h12_sq, ← hcomm_03_12]
    have h1 : ((1 : ℂ) / 4 * ((1 : ℂ) / 4)) • (1 : DiracMatrix) +
        ((1 : ℂ) / 5 * ((1 : ℂ) / 5)) • (-1 : DiracMatrix) = ((9 : ℂ) / 400) • 1 := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      congr 1
      norm_num
    have h2 : ((1 : ℂ) / 4 * ((1 : ℂ) / 5)) • (gamma0 * gamma3 * (gamma1 * gamma2)) +
        ((1 : ℂ) / 5 * ((1 : ℂ) / 4)) • (gamma0 * gamma3 * (gamma1 * gamma2)) =
        ((1 : ℂ) / 10) • (gamma0 * gamma3 * (gamma1 * gamma2)) := by
      rw [← add_smul]
      congr 1
      norm_num
    rw [add_add_add_swap, h1, h2]
  have h1mB2 : (1 + sampleRationalBivector) * (1 - sampleRationalBivector) =
      ((391 : ℂ) / 400) • 1 - ((1 : ℂ) / 10) • P := by
    rw [one_add_mul_one_sub sampleRationalBivector, hB_sq]
    have hcoef : (1 : DiracMatrix) - ((9 : ℂ) / 400) • (1 : DiracMatrix) =
        ((391 : ℂ) / 400) • (1 : DiracMatrix) := by
      calc (1 : DiracMatrix) - ((9 : ℂ) / 400) • (1 : DiracMatrix)
          = (1 : ℂ) • (1 : DiracMatrix) - ((9 : ℂ) / 400) • (1 : DiracMatrix) := by
              rw [one_smul]
        _ = ((1 : ℂ) - (9 : ℂ) / 400) • (1 : DiracMatrix) := (sub_smul _ _ _).symm
        _ = ((391 : ℂ) / 400) • (1 : DiracMatrix) := by
              congr 1; norm_num
    rw [sub_add_eq_sub_sub, hcoef]
  have hquad : (((391 : ℂ) / 400) • (1 : DiracMatrix) - ((1 : ℂ) / 10) • P) * Q = c • 1 := by
    dsimp [Q]
    rw [sub_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, one_mul, mul_one, hP_sq, smul_neg]
    have hcancel : (((391 : ℂ) / 400 * ((1 : ℂ) / 10)) • P -
        ((1 : ℂ) / 10 * ((391 : ℂ) / 400)) • P) = 0 := by
      rw [mul_comm ((391 : ℂ) / 400) ((1 : ℂ) / 10), sub_self]
    rw [sub_add_cancel_pair, hcancel, add_zero, ← add_smul]
    dsimp [c]
    simp only [sq]
  have hmul_right : (1 + sampleRationalBivector) * invCandidate = 1 := by
    dsimp [invCandidate]
    rw [mul_smul_comm, ← mul_assoc, h1mB2, hquad, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have hmul_left : invCandidate * (1 + sampleRationalBivector) = 1 := by
    have hcomm_inv : (1 - sampleRationalBivector) * (1 + sampleRationalBivector) =
        (1 + sampleRationalBivector) * (1 - sampleRationalBivector) :=
      commute_one_sub_one_add sampleRationalBivector
    have hcomm_P : P * (1 + sampleRationalBivector) = (1 + sampleRationalBivector) * P := by
      dsimp [P, sampleRationalBivector]
      rw [mul_add, add_mul, mul_one, one_mul, mul_add, add_mul]
      simp only [mul_smul_comm, smul_mul_assoc]
      have hc1 : (gamma0 * gamma3 * (gamma1 * gamma2)) * (gamma0 * gamma3) =
          (gamma0 * gamma3) * (gamma0 * gamma3 * (gamma1 * gamma2)) := by
        calc (gamma0 * gamma3 * (gamma1 * gamma2)) * (gamma0 * gamma3)
            = (gamma0 * gamma3) * ((gamma1 * gamma2) * (gamma0 * gamma3)) := by
                simp only [mul_assoc]
          _ = (gamma0 * gamma3) * ((gamma0 * gamma3) * (gamma1 * gamma2)) := by rw [hcomm_03_12]
          _ = (gamma0 * gamma3) * (gamma0 * gamma3 * (gamma1 * gamma2)) := by
                simp only [mul_assoc]
      have hc2 : (gamma0 * gamma3 * (gamma1 * gamma2)) * (gamma1 * gamma2) =
          (gamma1 * gamma2) * (gamma0 * gamma3 * (gamma1 * gamma2)) := by
        calc (gamma0 * gamma3 * (gamma1 * gamma2)) * (gamma1 * gamma2)
            = ((gamma0 * gamma3) * (gamma1 * gamma2)) * (gamma1 * gamma2) := rfl
          _ = ((gamma1 * gamma2) * (gamma0 * gamma3)) * (gamma1 * gamma2) := by rw [hcomm_03_12]
          _ = (gamma1 * gamma2) * (gamma0 * gamma3 * (gamma1 * gamma2)) := by
                simp only [mul_assoc]
      rw [hc1, hc2]
    have hcomm_Q : Q * (1 + sampleRationalBivector) = (1 + sampleRationalBivector) * Q := by
      calc Q * (1 + sampleRationalBivector)
          = ((391 : ℂ) / 400) • (1 * (1 + sampleRationalBivector)) +
              ((1 : ℂ) / 10) • (P * (1 + sampleRationalBivector)) := by
              dsimp [Q]; rw [add_mul, smul_mul_assoc, smul_mul_assoc]
        _ = ((391 : ℂ) / 400) • ((1 + sampleRationalBivector) * 1) +
              ((1 : ℂ) / 10) • ((1 + sampleRationalBivector) * P) := by
              rw [one_mul, mul_one, hcomm_P]
        _ = (1 + sampleRationalBivector) * Q := by
              dsimp [Q]; rw [mul_add, mul_smul_comm, mul_smul_comm]
    dsimp [invCandidate]
    calc c⁻¹ • ((1 - sampleRationalBivector) * Q) * (1 + sampleRationalBivector)
        = c⁻¹ • ((1 - sampleRationalBivector) * (Q * (1 + sampleRationalBivector))) := by
            rw [smul_mul_assoc, mul_assoc]
      _ = c⁻¹ • ((1 - sampleRationalBivector) * ((1 + sampleRationalBivector) * Q)) := by
            rw [hcomm_Q]
      _ = c⁻¹ • (((1 - sampleRationalBivector) * (1 + sampleRationalBivector)) * Q) := by
            rw [← mul_assoc]
      _ = c⁻¹ • (((1 + sampleRationalBivector) * (1 - sampleRationalBivector)) * Q) := by
            rw [hcomm_inv]
      _ = c⁻¹ • ((1 + sampleRationalBivector) * ((1 - sampleRationalBivector) * Q)) := by
            rw [mul_assoc]
      _ = (1 + sampleRationalBivector) * (c⁻¹ • ((1 - sampleRationalBivector) * Q)) := by
            rw [mul_smul_comm]
      _ = 1 := hmul_right
  exact ⟨⟨1 + sampleRationalBivector, invCandidate, hmul_right, hmul_left⟩, rfl⟩

/-- Concrete rational Cayley-Hestenes Lorentz rotor for `B = (1/4) γ⁰ γ³ + (1/5) γ¹ γ²`. -/
def sampleRationalRotor : DiracMatrix :=
  cayleyRotor sampleRationalBivector

theorem sampleRationalRotor_diracKreinUnitary :
    diracAdjoint gamma0 sampleRationalRotor * sampleRationalRotor = 1 ∧
    sampleRationalRotor * diracAdjoint gamma0 sampleRationalRotor = 1 ∧
    star sampleRationalRotor * gamma0 * sampleRationalRotor = gamma0 ∧
    sampleRationalRotor * gamma0 * star sampleRationalRotor = gamma0 :=
  cayleyRotor_diracKreinUnitary sampleRationalBivector
    sampleRationalBivector_diracAdjoint sampleRationalBivector_isUnit

theorem sampleRationalRotor_comm_gamma5 :
    Commute sampleRationalRotor gamma5 :=
  cayleyRotor_comm_gamma5 sampleRationalBivector
    sampleRationalBivector_comm_gamma5 sampleRationalBivector_isUnit

/-! ## Section 3: Discrete `P, C, T_lin` Symmetries -/

private theorem gamma0_transpose : gamma0ᵀ = gamma0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma0]

private theorem gamma1_transpose : gamma1ᵀ = -gamma1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma1]

private theorem gamma2_transpose : gamma2ᵀ = gamma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma2]

private theorem gamma3_transpose : gamma3ᵀ = -gamma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma3]

private theorem gamma0_map_star : gamma0.map star = gamma0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma0]

private theorem gamma1_map_star : gamma1.map star = gamma1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma1]

private theorem gamma2_map_star : gamma2.map star = -gamma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma2]

private theorem gamma3_map_star : gamma3.map star = gamma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma3]

/-- Parity operator `P = γ⁰`. -/
def parityP : DiracMatrix := gamma0

theorem parityP_sq : parityP * parityP = 1 :=
  gamma0_mul_self

theorem parityP_diracAdjoint : diracAdjoint gamma0 parityP = parityP := by
  simpa [parityP, gamma] using diracAdjoint_gamma 0

theorem parityP_conj_gamma0 : parityP * gamma0 * parityP = gamma0 := by
  unfold parityP
  rw [gamma0_mul_self, one_mul]

theorem parityP_conj_gamma_spatial (i : Fin 3) :
    parityP * gamma i.succ * parityP = -gamma i.succ := by
  unfold parityP
  fin_cases i
  · have h : gamma0 * gamma1 = -(gamma1 * gamma0) :=
      eq_neg_of_add_eq_zero_left gamma0_gamma1_anticomm
    change gamma0 * gamma1 * gamma0 = -gamma1
    rw [h, neg_mul, mul_assoc, gamma0_mul_self, mul_one]
  · have h : gamma0 * gamma2 = -(gamma2 * gamma0) :=
      eq_neg_of_add_eq_zero_left gamma0_gamma2_anticomm
    change gamma0 * gamma2 * gamma0 = -gamma2
    rw [h, neg_mul, mul_assoc, gamma0_mul_self, mul_one]
  · have h : gamma0 * gamma3 = -(gamma3 * gamma0) :=
      eq_neg_of_add_eq_zero_left gamma0_gamma3_anticomm
    change gamma0 * gamma3 * gamma0 = -gamma3
    rw [h, neg_mul, mul_assoc, gamma0_mul_self, mul_one]

/-- Charge conjugation operator `C = i γ² γ⁰`. -/
def chargeConjC : DiracMatrix :=
  Complex.I • (gamma2 * gamma0)

theorem chargeConjC_sq : chargeConjC * chargeConjC = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chargeConjC, gamma2, gamma0, Matrix.mul_apply, Fin.sum_univ_succ]

theorem chargeConjC_krein_flip :
    star chargeConjC * gamma0 * chargeConjC = -gamma0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chargeConjC, gamma2, gamma0, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem chargeConjC_conj_gamma_transpose (μ : Fin 4) :
    chargeConjC * (gamma μ)ᵀ * (-chargeConjC) = -gamma μ := by
  fin_cases μ
  · change chargeConjC * gamma0ᵀ * (-chargeConjC) = -gamma0
    rw [gamma0_transpose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [chargeConjC, gamma2, gamma0, Matrix.mul_apply, Fin.sum_univ_succ]
  · change chargeConjC * gamma1ᵀ * (-chargeConjC) = -gamma1
    rw [gamma1_transpose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [chargeConjC, gamma2, gamma0, gamma1, Matrix.mul_apply, Fin.sum_univ_succ]
  · change chargeConjC * gamma2ᵀ * (-chargeConjC) = -gamma2
    rw [gamma2_transpose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [chargeConjC, gamma2, gamma0, Matrix.mul_apply, Fin.sum_univ_succ]
  · change chargeConjC * gamma3ᵀ * (-chargeConjC) = -gamma3
    rw [gamma3_transpose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [chargeConjC, gamma2, gamma0, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Linear time-reversal factor `T_lin = i γ¹ γ³` (with anti-unitary conjugation `M.map star`). -/
def timeRevLinearT : DiracMatrix :=
  Complex.I • (gamma1 * gamma3)

theorem timeRevLinearT_sq : timeRevLinearT * timeRevLinearT = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [timeRevLinearT, gamma1, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

theorem timeRevLinearT_kramers :
    timeRevLinearT * (timeRevLinearT.map star) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [timeRevLinearT, gamma1, gamma3, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem timeRevLinearT_krein_preserve :
    star timeRevLinearT * gamma0 * timeRevLinearT = gamma0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [timeRevLinearT, gamma1, gamma3, gamma0, Matrix.star_apply, Matrix.mul_apply,
      Fin.sum_univ_succ]

theorem timeRevLinearT_conj_gamma0 :
    timeRevLinearT * (gamma0.map star) * timeRevLinearT = gamma0 := by
  rw [gamma0_map_star]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [timeRevLinearT, gamma1, gamma3, gamma0, Matrix.mul_apply, Fin.sum_univ_succ]

theorem timeRevLinearT_conj_gamma_spatial (i : Fin 3) :
    timeRevLinearT * ((gamma i.succ).map star) * timeRevLinearT = -gamma i.succ := by
  fin_cases i
  · change timeRevLinearT * (gamma1.map star) * timeRevLinearT = -gamma1
    rw [gamma1_map_star]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [timeRevLinearT, gamma1, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]
  · change timeRevLinearT * (gamma2.map star) * timeRevLinearT = -gamma2
    rw [gamma2_map_star]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [timeRevLinearT, gamma1, gamma3, gamma2, Matrix.mul_apply, Fin.sum_univ_succ]
  · change timeRevLinearT * (gamma3.map star) * timeRevLinearT = -gamma3
    rw [gamma3_map_star]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [timeRevLinearT, gamma1, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

/-! ## Section 4: OpenGauss T16 Non-Commutativity Witnesses -/

/-- Explicit non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem diracMatrix_fin4_noncommutative :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  refine ⟨gamma0, gamma1, ?_⟩
  intro h
  have h03 := congrArg (fun M : DiracMatrix => M 0 3) h
  simp [gamma0, gamma1, Matrix.mul_apply, Fin.sum_univ_succ] at h03
  norm_num at h03

/-- Explicit non-commutativity witness on `DiracMatrix := Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem diracMatrix_noncommutative : ∃ A B : DiracMatrix, A * B ≠ B * A :=
  diracMatrix_fin4_noncommutative

/-- Explicit non-commutativity witness in `CliffordAlgebra minkowskiQuadForm`. -/
theorem cl13_cliffordAlgebra_noncommutative :
    ∃ a b : CliffordAlgebra minkowskiQuadForm, a * b ≠ b * a := by
  refine ⟨CliffordAlgebra.ι minkowskiQuadForm (Pi.single 0 (1 : ℂ)),
    CliffordAlgebra.ι minkowskiQuadForm (Pi.single 1 (1 : ℂ)), ?_⟩
  intro h
  have hmap := congrArg cl13DiracHom h
  simp only [cl13DiracHom_mul, cl13DiracHom_ι_single, gamma] at hmap
  have h03 := congrArg (fun M : DiracMatrix => M 0 3) hmap
  simp [gamma0, gamma1, Matrix.mul_apply, Fin.sum_univ_succ] at h03
  norm_num at h03

end InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
