/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge
import InfoGeometry.Canonical.BerezinianSuperBarrierBridge
import InfoGeometry.Canonical.SouriauKKSForm
import InfoGeometry.Thermo.RealPhaseSouriauMetriplectic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Part 2 Invariants for 5-Graded Superalgebras

This module formalizes the Part 2 invariants (R2.1–R2.3) over the native
Mathlib 5-graded superalgebra category and all five concrete families:

1. **R2.1 Generator ↔ Noether Charge (`g*`)**:
   - `noetherCharge ρ X := Matrix.trace (ρ * X)`
   - `superNoetherCharge Γ₅ ρ X := Matrix.trace (Γ₅ * ρ * X)` (proved equal to
     `supertraceThreeSector (ρ * X)` on `GLThreeSector`)
   - `momentumMapPairing` and `superMomentumMapPairing` with linearity, conjugation
     equivariance/invariance, coadjoint equivariance, stabilizer conservation, and
     concrete theorems across all 5 families (`sl41`, `superPoincare`, `osp14`,
     `osp24`, `so55`).

2. **R2.2 Modular Surprisal & KKS Conservation**:
   - `modularSurprisal K ψ := K - ψ • 1` in the commutant `Subalgebra.centralizer R {K}`
   - `matrixKKS μ A B := μ (A * B - B * A)` identified with `SouriauKKS.kksForm`
   - `kks_modularSurprisal_eq_zero_of_commute` (under `Commute ρ K`)
   - `superKKS_modularSurprisal_eq_zero_of_commute` (under `Commute ρ K` and
     `Commute K Γ₅` only)
   - `kks_modularSurprisal_eq_zero_of_H_comm` (under `Commute K H`)
   - Direct bridge to `RealMatrixGibbs.surprisal_eq_massieu_smul_one_sub` and
     `RealMatrixGibbs.gibbsSouriauForm_surprisal`.

3. **R2.3 Killing/Supertrace Split, Schur Berezinian `Φ₀`, and Casimirs `P², W²`**:
   - `g₀` vs `g₊₂` supertrace split (`STr(Z_grade²) = 4`, `STr(J3²) = 4`,
     `STr(K3²) = -4`, `sl41` Cartan Gram matrix `diag(4, 4, -4)` with `det = -64 ≠ 0`;
     and `gradeP2_supertrace_mul_eq_zero` across `sl41`, `osp14`, `osp24`, `so55`)
   - `{ι κ}`-parameterized `schurBerezinian` and `berezinianPotential0`, reducing to
     `BerezinianSuperBarrierBridge.canonicalBerezinian` / `superBerezinianBarrier`,
     right `H`-invariance, and multiplicative cocycle laws
   - Poincaré Casimirs `P²` and `W²` on `g₊₂`, local `lorentzBivectorOfSO13Matrix`,
     finite `SO(1,3)` invariance of `P²`, infinitesimal `so(1,3)` invariance of
     both `P²` and `W²`, and `noetherCharge` bridge to `sl41P` on `g₊₂`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.FiveGradedPart2Invariants

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.Algebra
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Physics.PoincarePauliLubanskiAlgebraBridge
open InfoGeometry.Canonical.BerezinianSuperBarrierBridge
open InfoGeometry.Thermo

/-! ## Section 1 (R2.1): Generator ↔ Noether Charge & Momentum Map -/

section NoetherCharges

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- Souriau Noether charge `Q_X(ρ) = Tr(ρ X)` in the algebraic dual `g*`. -/
def noetherCharge (ρ X : Matrix ι ι R) : R :=
  Matrix.trace (ρ * X)

/-- Supertrace-weighted Noether charge `Q_X^{STr}(ρ) = Tr(Γ₅ ρ X)`. -/
def superNoetherCharge (Γ₅ ρ X : Matrix ι ι R) : R :=
  Matrix.trace (Γ₅ * ρ * X)

/-- Trace dual linear functional `X ↦ Tr(ρ X)` on `Matrix ι ι R`. -/
def noetherDual (ρ : Matrix ι ι R) : Matrix ι ι R →ₗ[R] R where
  toFun X := noetherCharge ρ X
  map_add' X Y := by
    simp only [noetherCharge, mul_add, Matrix.trace_add]
  map_smul' c X := by
    simp only [noetherCharge, mul_smul_comm, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]

/-- Supertrace dual linear functional `X ↦ Tr(Γ₅ ρ X)` on `Matrix ι ι R`. -/
def superNoetherDual (Γ₅ ρ : Matrix ι ι R) : Matrix ι ι R →ₗ[R] R where
  toFun X := superNoetherCharge Γ₅ ρ X
  map_add' X Y := by
    simp only [superNoetherCharge, mul_add, Matrix.trace_add]
  map_smul' c X := by
    simp only [superNoetherCharge, mul_smul_comm, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul]

@[simp]
lemma noetherDual_apply (ρ X : Matrix ι ι R) :
    noetherDual ρ X = noetherCharge ρ X := rfl

@[simp]
lemma superNoetherDual_apply (Γ₅ ρ X : Matrix ι ι R) :
    superNoetherDual Γ₅ ρ X = superNoetherCharge Γ₅ ρ X := rfl

/-- On `GLThreeSector pPlus pZero pMinus R`, `superNoetherCharge (Gamma5 ...) ρ X` equals
`supertraceThreeSector (ρ * X)`. -/
theorem superNoetherCharge_eq_supertraceThreeSector
    {pPlus pZero pMinus : ℕ} (ρ X : GLThreeSector pPlus pZero pMinus R) :
    superNoetherCharge (Gamma5 pPlus pZero pMinus R) ρ X =
      supertraceThreeSector (ρ * X) := by
  unfold superNoetherCharge supertraceThreeSector Gamma5
  rw [mul_assoc]

/-- Momentum map pairing `∑ a, c_a Q_{X_a}(ρ)`. -/
def momentumMapPairing {k : ℕ}
    (ρ : Matrix ι ι R) (c : Fin k → R) (X : Fin k → Matrix ι ι R) : R :=
  ∑ a : Fin k, c a * noetherCharge ρ (X a)

/-- Supertrace momentum map pairing `∑ a, c_a Q^{STr}_{X_a}(ρ)`. -/
def superMomentumMapPairing {k : ℕ}
    (Γ₅ ρ : Matrix ι ι R) (c : Fin k → R) (X : Fin k → Matrix ι ι R) : R :=
  ∑ a : Fin k, c a * superNoetherCharge Γ₅ ρ (X a)

lemma noetherCharge_add_right (ρ X Y : Matrix ι ι R) :
    noetherCharge ρ (X + Y) = noetherCharge ρ X + noetherCharge ρ Y :=
  (noetherDual ρ).map_add X Y

lemma noetherCharge_smul_right (ρ : Matrix ι ι R) (c : R) (X : Matrix ι ι R) :
    noetherCharge ρ (c • X) = c * noetherCharge ρ X :=
  (noetherDual ρ).map_smul c X

lemma superNoetherCharge_add_right (Γ₅ ρ X Y : Matrix ι ι R) :
    superNoetherCharge Γ₅ ρ (X + Y) =
      superNoetherCharge Γ₅ ρ X + superNoetherCharge Γ₅ ρ Y :=
  (superNoetherDual Γ₅ ρ).map_add X Y

lemma superNoetherCharge_smul_right (Γ₅ ρ : Matrix ι ι R) (c : R) (X : Matrix ι ι R) :
    superNoetherCharge Γ₅ ρ (c • X) = c * superNoetherCharge Γ₅ ρ X :=
  (superNoetherDual Γ₅ ρ).map_smul c X

/-- Linearity of the momentum map pairing: `∑ a, c_a Q_{X_a}(ρ) = Q_{∑ a, c_a X_a}(ρ)`. -/
theorem momentumMapPairing_eq_noetherCharge_sum {k : ℕ}
    (ρ : Matrix ι ι R) (c : Fin k → R) (X : Fin k → Matrix ι ι R) :
    momentumMapPairing ρ c X = noetherCharge ρ (∑ a : Fin k, c a • X a) := by
  unfold momentumMapPairing noetherCharge
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Linearity of the supertrace momentum map pairing. -/
theorem superMomentumMapPairing_eq_superNoetherCharge_sum {k : ℕ}
    (Γ₅ ρ : Matrix ι ι R) (c : Fin k → R) (X : Fin k → Matrix ι ι R) :
    superMomentumMapPairing Γ₅ ρ c X =
      superNoetherCharge Γ₅ ρ (∑ a : Fin k, c a • X a) := by
  unfold superMomentumMapPairing superNoetherCharge
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Conjugation equivariance of `noetherCharge` under `ρ ↦ U ρ U⁻¹`. -/
theorem noetherCharge_conj_equivariant [DecidableEq ι] (U ρ X : Matrix ι ι R) :
    noetherCharge (U * ρ * U⁻¹) X = noetherCharge ρ (U⁻¹ * X * U) := by
  unfold noetherCharge
  calc
    Matrix.trace (U * ρ * U⁻¹ * X)
      = Matrix.trace (U * (ρ * U⁻¹ * X)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((ρ * U⁻¹ * X) * U) := Matrix.trace_mul_comm U (ρ * U⁻¹ * X)
    _ = Matrix.trace (ρ * (U⁻¹ * X * U)) := by simp only [Matrix.mul_assoc]

/-- Simultaneous conjugation invariance of `noetherCharge` for invertible `U` over a field. -/
theorem noetherCharge_conj_invariant [DecidableEq ι] {K : Type*} [Field K]
    (U ρ X : Matrix ι ι K) (hU : Matrix.det U ≠ 0) :
    noetherCharge (U * ρ * U⁻¹) (U * X * U⁻¹) = noetherCharge ρ X := by
  rw [noetherCharge_conj_equivariant]
  have hinvU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU)
  have hconj : U⁻¹ * (U * X * U⁻¹) * U = X := by
    calc
      U⁻¹ * (U * X * U⁻¹) * U
        = (U⁻¹ * U) * X * (U⁻¹ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * X * 1 := by rw [hinvU]
      _ = X := by rw [Matrix.one_mul, Matrix.mul_one]
  rw [hconj]

/-- Conjugation equivariance of `superNoetherCharge` when `U` commutes with `Γ₅`. -/
theorem superNoetherCharge_conj_equivariant [DecidableEq ι] (Γ₅ U ρ X : Matrix ι ι R)
    (hUΓ : Commute U Γ₅) :
    superNoetherCharge Γ₅ (U * ρ * U⁻¹) X =
      superNoetherCharge Γ₅ ρ (U⁻¹ * X * U) := by
  unfold superNoetherCharge
  calc
    Matrix.trace (Γ₅ * (U * ρ * U⁻¹) * X)
      = Matrix.trace ((Γ₅ * U) * (ρ * U⁻¹ * X)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((U * Γ₅) * (ρ * U⁻¹ * X)) := by rw [hUΓ.symm.eq]
    _ = Matrix.trace (U * (Γ₅ * ρ * U⁻¹ * X)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Γ₅ * ρ * U⁻¹ * X) * U) := Matrix.trace_mul_comm U (Γ₅ * ρ * U⁻¹ * X)
    _ = Matrix.trace (Γ₅ * ρ * (U⁻¹ * X * U)) := by simp only [Matrix.mul_assoc]

/-- Simultaneous conjugation invariance of `superNoetherCharge` for invertible `U`
commuting with `Γ₅`. -/
theorem superNoetherCharge_conj_invariant [DecidableEq ι] {K : Type*} [Field K]
    (Γ₅ U ρ X : Matrix ι ι K) (hU : Matrix.det U ≠ 0) (hUΓ : Commute U Γ₅) :
    superNoetherCharge Γ₅ (U * ρ * U⁻¹) (U * X * U⁻¹) =
      superNoetherCharge Γ₅ ρ X := by
  rw [superNoetherCharge_conj_equivariant Γ₅ U ρ (U * X * U⁻¹) hUΓ]
  have hinvU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU)
  have hconj : U⁻¹ * (U * X * U⁻¹) * U = X := by
    calc
      U⁻¹ * (U * X * U⁻¹) * U
        = (U⁻¹ * U) * X * (U⁻¹ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * X * 1 := by rw [hinvU]
      _ = X := by rw [Matrix.one_mul, Matrix.mul_one]
  rw [hconj]

/-- Coadjoint equivariance of `noetherCharge`. -/
theorem noetherCharge_coadjoint (ρ X Y : Matrix ι ι R) :
    noetherCharge (X * ρ - ρ * X) Y = -noetherCharge ρ (X * Y - Y * X) := by
  unfold noetherCharge
  have hcyc : Matrix.trace (X * ρ * Y) = Matrix.trace (ρ * Y * X) := by
    calc
      Matrix.trace (X * ρ * Y) = Matrix.trace (X * (ρ * Y)) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((ρ * Y) * X) := Matrix.trace_mul_comm X (ρ * Y)
      _ = Matrix.trace (ρ * Y * X) := rfl
  rw [sub_mul, Matrix.trace_sub, hcyc, Matrix.mul_sub, Matrix.trace_sub,
    ← Matrix.mul_assoc ρ X Y, ← Matrix.mul_assoc ρ Y X]
  abel

/-- Coadjoint equivariance of `superNoetherCharge` when `Commute X Γ₅`. -/
theorem superNoetherCharge_coadjoint (Γ₅ ρ X Y : Matrix ι ι R)
    (hXΓ : Commute X Γ₅) :
    superNoetherCharge Γ₅ (X * ρ - ρ * X) Y =
      -superNoetherCharge Γ₅ ρ (X * Y - Y * X) := by
  unfold superNoetherCharge
  have hcyc : Matrix.trace (Γ₅ * (X * ρ) * Y) = Matrix.trace (Γ₅ * ρ * Y * X) := by
    calc
      Matrix.trace (Γ₅ * (X * ρ) * Y)
        = Matrix.trace ((Γ₅ * X) * (ρ * Y)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((X * Γ₅) * (ρ * Y)) := by rw [hXΓ.symm.eq]
      _ = Matrix.trace (X * (Γ₅ * ρ * Y)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Γ₅ * ρ * Y) * X) := Matrix.trace_mul_comm X (Γ₅ * ρ * Y)
  rw [mul_sub, sub_mul, Matrix.trace_sub, hcyc, Matrix.mul_sub, Matrix.trace_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- Stabilizer conservation for `noetherCharge` under `δρ = [K_mod, ρ]` when `[K_mod, X] = 0`. -/
theorem noetherCharge_commutator_invariant_of_commute
    (K_mod ρ X : Matrix ι ι R) (hKX : Commute K_mod X) :
    noetherCharge (K_mod * ρ - ρ * K_mod) X = 0 := by
  unfold noetherCharge
  rw [sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm K_mod (ρ * X), Matrix.mul_assoc ρ X K_mod,
    ← hKX.eq, ← Matrix.mul_assoc, sub_self]

/-- Stabilizer conservation for `superNoetherCharge` under `δρ = [K_mod, ρ]`
when `Commute K_mod Γ₅` and `Commute K_mod X`. -/
theorem superNoetherCharge_commutator_invariant_of_commute
    (Γ₅ K_mod ρ X : Matrix ι ι R)
    (hKΓ : Commute K_mod Γ₅) (hKX : Commute K_mod X) :
    superNoetherCharge Γ₅ (K_mod * ρ - ρ * K_mod) X = 0 := by
  unfold superNoetherCharge
  have h1 : Matrix.trace (Γ₅ * (K_mod * ρ) * X) = Matrix.trace (Γ₅ * ρ * X * K_mod) := by
    calc
      Matrix.trace (Γ₅ * (K_mod * ρ) * X)
        = Matrix.trace ((Γ₅ * K_mod) * (ρ * X)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((K_mod * Γ₅) * (ρ * X)) := by rw [hKΓ.symm.eq]
      _ = Matrix.trace (K_mod * (Γ₅ * ρ * X)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Γ₅ * ρ * X) * K_mod) := Matrix.trace_mul_comm K_mod (Γ₅ * ρ * X)
  have h2 : Matrix.trace (Γ₅ * (ρ * K_mod) * X) = Matrix.trace (Γ₅ * ρ * X * K_mod) := by
    calc
      Matrix.trace (Γ₅ * (ρ * K_mod) * X)
        = Matrix.trace (Γ₅ * ρ * (K_mod * X)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Γ₅ * ρ * (X * K_mod)) := by rw [hKX.eq]
      _ = Matrix.trace (Γ₅ * ρ * X * K_mod) := by simp only [Matrix.mul_assoc]
  rw [mul_sub, sub_mul, Matrix.trace_sub, h1, h2, sub_self]

/-! ### Instantiated Noether Charge Theorems Across All 5 Families -/

private lemma commute_of_commutator_eq_zero {A : Type*} [Ring A] {X Y : A}
    (h : SupergradedBracket.commutator X Y = 0) : Commute X Y :=
  sub_eq_zero.mp h

private lemma gamma5_commute_of_grade0 {pPlus pZero pMinus : ℕ} {R₀ : Type*} [CommRing R₀]
    (X : GLThreeSector pPlus pZero pMinus R₀)
    (hX : X ∈ grade0Submodule pPlus pZero pMinus R₀) :
    Commute X (Gamma5 pPlus pZero pMinus R₀) := by
  have hp : parityCond (threeSectorFrame pPlus pZero pMinus R₀) false X := by
    have h0 := parityCond_grade0 (threeSectorFrame pPlus pZero pMinus R₀) X
    change (threeSectorFrame pPlus pZero pMinus R₀).grade0 X = X at hX
    rw [hX] at h0
    exact h0
  unfold parityCond at hp
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  have hGsq : (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 *
      (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 = 1 :=
    (threeSectorFrame pPlus pZero pMinus R₀).Gamma5_sq
  unfold Commute SemiconjBy Gamma5
  calc
    X * (threeSectorFrame pPlus pZero pMinus R₀).Gamma5
      = (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 *
          ((threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * X *
            (threeSectorFrame pPlus pZero pMinus R₀).Gamma5) := by
          rw [← mul_assoc (threeSectorFrame pPlus pZero pMinus R₀).Gamma5,
            ← mul_assoc (threeSectorFrame pPlus pZero pMinus R₀).Gamma5, hGsq, one_mul]
    _ = (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * X := by rw [hp]

/-- Family 1 (`sl(4|1)`): Cartan Noether charges `Z_grade, J3, K3` and supercharges
satisfy stabilizer conservation under Cartan modular generators, and `P_μ` is conserved
under `R_chiral` flow. -/
theorem sl41_noetherCharge_conserved
    (ρ : GLThreeSector 2 1 2 ℂ) (μ : Fin 4) :
    superNoetherCharge sl41Gamma5 (sl41Z_grade * ρ - ρ * sl41Z_grade) sl41J3 = 0 ∧
    superNoetherCharge sl41Gamma5 (sl41Z_grade * ρ - ρ * sl41Z_grade) sl41K3 = 0 ∧
    superNoetherCharge sl41Gamma5 (sl41J3 * ρ - ρ * sl41J3) sl41K3 = 0 ∧
    superNoetherCharge sl41Gamma5 (sl41R_chiral * ρ - ρ * sl41R_chiral) (sl41P μ) = 0 := by
  have hZG : Commute sl41Z_grade sl41Gamma5 :=
    gamma5_commute_of_grade0 sl41Z_grade sl41Z_grade_mem_grade0
  have hJG : Commute sl41J3 sl41Gamma5 :=
    gamma5_commute_of_grade0 sl41J3 sl41J3_mem_grade0
  have hRG : Commute sl41R_chiral sl41Gamma5 :=
    gamma5_commute_of_grade0 sl41R_chiral sl41R_chiral_mem_grade0
  have hZJ : Commute sl41Z_grade sl41J3 :=
    (commute_of_commutator_eq_zero sl41_J3_Z_grade_comm).symm
  have hZK : Commute sl41Z_grade sl41K3 :=
    (commute_of_commutator_eq_zero sl41_K3_Z_grade_comm).symm
  have hJK : Commute sl41J3 sl41K3 :=
    commute_of_commutator_eq_zero sl41_J3_K3_comm
  have hRP : Commute sl41R_chiral (sl41P μ) :=
    commute_of_commutator_eq_zero (sl41_R_chiral_P μ)
  exact ⟨superNoetherCharge_commutator_invariant_of_commute sl41Gamma5 sl41Z_grade ρ sl41J3 hZG hZJ,
    superNoetherCharge_commutator_invariant_of_commute sl41Gamma5 sl41Z_grade ρ sl41K3 hZG hZK,
    superNoetherCharge_commutator_invariant_of_commute sl41Gamma5 sl41J3 ρ sl41K3 hJG hJK,
    superNoetherCharge_commutator_invariant_of_commute sl41Gamma5 sl41R_chiral ρ (sl41P μ) hRG hRP⟩

/-- Family 1 (`sl(4|1)`): Linear momentum-map pairing of Cartan generators `(Z_grade, J3, K3)`
evaluates to the corresponding Noether and super-Noether charges. -/
theorem sl41_momentumMap_cartan_linearity
    (ρ : GLThreeSector 2 1 2 ℂ) (c : Fin 3 → ℂ) :
    let X : Fin 3 → GLThreeSector 2 1 2 ℂ := ![sl41Z_grade, sl41J3, sl41K3]
    momentumMapPairing ρ c X =
      noetherCharge ρ (c 0 • sl41Z_grade + c 1 • sl41J3 + c 2 • sl41K3) ∧
    superMomentumMapPairing sl41Gamma5 ρ c X =
      superNoetherCharge sl41Gamma5 ρ (c 0 • sl41Z_grade + c 1 • sl41J3 + c 2 • sl41K3) := by
  intro X
  have hsum : (∑ a : Fin 3, c a • X a) = c 0 • sl41Z_grade + c 1 • sl41J3 + c 2 • sl41K3 := by
    rw [Fin.sum_univ_three]
    simp [X, add_assoc]
  refine ⟨?_, ?_⟩
  · rw [momentumMapPairing_eq_noetherCharge_sum, hsum]
  · rw [superMomentumMapPairing_eq_superNoetherCharge_sum, hsum]

/-- Family 2 (`SuperPoincare`): Weyl Cartan generators `J3_weyl, K3_weyl` and translations
`sl41P μ, sl41P ν` satisfy stabilizer Noether conservation, and `noetherCharge` rescales
compatibly with `sl41J3 = 2 • J3_weyl`, `sl41K3 = -2 • K3_weyl`. -/
theorem superPoincare_noetherCharge_conserved
    (ρ : GLThreeSector 2 1 2 ℂ) (μ ν : Fin 4) :
    noetherCharge (J3_weyl * ρ - ρ * J3_weyl) K3_weyl = 0 ∧
    noetherCharge (sl41P μ * ρ - ρ * sl41P μ) (sl41P ν) = 0 ∧
    noetherCharge ρ sl41J3 = 2 * noetherCharge ρ J3_weyl ∧
    noetherCharge ρ sl41K3 = -2 * noetherCharge ρ K3_weyl := by
  have hJK : Commute J3_weyl K3_weyl := commute_of_commutator_eq_zero weyl_J3_K3_comm
  have hPP : Commute (sl41P μ) (sl41P ν) := by
    unfold Commute SemiconjBy
    rw [sl41_P_mul_eq_zero μ ν, sl41_P_mul_eq_zero ν μ]
  refine ⟨noetherCharge_commutator_invariant_of_commute J3_weyl ρ K3_weyl hJK,
    noetherCharge_commutator_invariant_of_commute (sl41P μ) ρ (sl41P ν) hPP, ?_, ?_⟩
  · rw [sl41J3_eq_two_smul_J3_weyl, noetherCharge_smul_right]
  · rw [sl41K3_eq_neg_two_smul_K3_weyl, noetherCharge_smul_right]

/-- Family 3 (`osp(1|4)`): Orthosymplectic Cartan generators `sl41Z_grade, J3_osp, sl41K3`
satisfy mutual stabilizer conservation for both `noetherCharge` and `superNoetherCharge`,
and `osp14Q a` decomposes linearly as `Q_a + Q̄_a`. -/
theorem osp14_noetherCharge_conserved
    (ρ : GLThreeSector 2 1 2 ℂ) (a : Fin 2) :
    superNoetherCharge sl41Gamma5 (sl41Z_grade * ρ - ρ * sl41Z_grade) J3_osp = 0 ∧
    superNoetherCharge sl41Gamma5 (J3_osp * ρ - ρ * J3_osp) sl41K3 = 0 ∧
    superNoetherCharge sl41Gamma5 (sl41Z_grade * ρ - ρ * sl41Z_grade) sl41K3 = 0 ∧
    noetherCharge ρ (osp14Q a) = noetherCharge ρ (sl41Q a) + noetherCharge ρ (sl41Qb a) := by
  have hZG : Commute sl41Z_grade sl41Gamma5 :=
    gamma5_commute_of_grade0 sl41Z_grade sl41Z_grade_mem_grade0
  have hJG : Commute J3_osp sl41Gamma5 := by
    apply gamma5_commute_of_grade0
    rw [J3_osp, mem_grade0Submodule_iff]
    simp
  have hZJ : Commute sl41Z_grade J3_osp :=
    (commute_of_commutator_eq_zero osp14_J3_Z_grade_comm).symm
  have hJK : Commute J3_osp sl41K3 :=
    commute_of_commutator_eq_zero osp14_J3_K3_comm
  have hZK : Commute sl41Z_grade sl41K3 :=
    (commute_of_commutator_eq_zero osp14_K3_Z_grade_comm).symm
  refine ⟨superNoetherCharge_commutator_invariant_of_commute sl41Gamma5 sl41Z_grade ρ J3_osp hZG hZJ,
    superNoetherCharge_commutator_invariant_of_commute sl41Gamma5 J3_osp ρ sl41K3 hJG hJK,
    superNoetherCharge_commutator_invariant_of_commute sl41Gamma5 sl41Z_grade ρ sl41K3 hZG hZK, ?_⟩
  rw [osp14Q, noetherCharge_add_right]

/-- Family 4 (`osp(2|4)`): Cartan generators `osp24Z_grade, J3_osp24, K3_osp24` and chiral
`osp24R_chiral` acting on `osp24P μ` satisfy `superNoetherCharge` conservation. -/
theorem osp24_noetherCharge_conserved
    (ρ : GLThreeSector 2 2 2 ℂ) (μ : Fin 3) :
    superNoetherCharge (Gamma5 2 2 2 ℂ) (osp24Z_grade * ρ - ρ * osp24Z_grade) J3_osp24 = 0 ∧
    superNoetherCharge (Gamma5 2 2 2 ℂ) (J3_osp24 * ρ - ρ * J3_osp24) K3_osp24 = 0 ∧
    superNoetherCharge (Gamma5 2 2 2 ℂ) (osp24Z_grade * ρ - ρ * osp24Z_grade) K3_osp24 = 0 ∧
    superNoetherCharge (Gamma5 2 2 2 ℂ) (osp24R_chiral * ρ - ρ * osp24R_chiral) (osp24P μ) = 0 := by
  have hZG : Commute osp24Z_grade (Gamma5 2 2 2 ℂ) := by
    apply gamma5_commute_of_grade0
    rw [osp24Z_grade, Z_grade_eq_block3, mem_grade0Submodule_iff]
    simp
  have hJG : Commute J3_osp24 (Gamma5 2 2 2 ℂ) := by
    apply gamma5_commute_of_grade0
    rw [J3_osp24, mem_grade0Submodule_iff]
    simp
  have hRG : Commute osp24R_chiral (Gamma5 2 2 2 ℂ) :=
    gamma5_commute_of_grade0 osp24R_chiral osp24R_chiral_mem_grade0
  have hZJ : Commute osp24Z_grade J3_osp24 :=
    (commute_of_commutator_eq_zero osp24_J3_Z_grade_comm).symm
  have hJK : Commute J3_osp24 K3_osp24 :=
    commute_of_commutator_eq_zero osp24_J3_K3_comm
  have hZK : Commute osp24Z_grade K3_osp24 :=
    (commute_of_commutator_eq_zero osp24_K3_Z_grade_comm).symm
  have hRP : Commute osp24R_chiral (osp24P μ) :=
    commute_of_commutator_eq_zero (osp24_R_chiral_P μ)
  exact ⟨superNoetherCharge_commutator_invariant_of_commute (Gamma5 2 2 2 ℂ) osp24Z_grade ρ J3_osp24 hZG hZJ,
    superNoetherCharge_commutator_invariant_of_commute (Gamma5 2 2 2 ℂ) J3_osp24 ρ K3_osp24 hJG hJK,
    superNoetherCharge_commutator_invariant_of_commute (Gamma5 2 2 2 ℂ) osp24Z_grade ρ K3_osp24 hZG hZK,
    superNoetherCharge_commutator_invariant_of_commute (Gamma5 2 2 2 ℂ) osp24R_chiral ρ (osp24P μ) hRG hRP⟩

/-- Family 5 (`so(5,5)`): Parabolic Cartan generators `so55Z_grade, so55J3, so55K3` and
`so55R_chiral` acting on null bivectors `so55P k` satisfy Noether and super-Noether
stabilizer conservation. -/
theorem so55_noetherCharge_conserved
    (ρ : GLThreeSector 4 2 4 ℝ) (k : Fin 6) :
    noetherCharge (so55Z_grade * ρ - ρ * so55Z_grade) so55J3 = 0 ∧
    noetherCharge (so55J3 * ρ - ρ * so55J3) so55K3 = 0 ∧
    noetherCharge (so55Z_grade * ρ - ρ * so55Z_grade) so55K3 = 0 ∧
    noetherCharge (so55R_chiral * ρ - ρ * so55R_chiral) (so55P k) = 0 ∧
    superNoetherCharge (Gamma5 4 2 4 ℝ) (so55R_chiral * ρ - ρ * so55R_chiral) (so55P k) = 0 := by
  have hZJ : Commute so55Z_grade so55J3 :=
    (commute_of_commutator_eq_zero so55_J3_Z_grade_comm).symm
  have hJK : Commute so55J3 so55K3 :=
    commute_of_commutator_eq_zero so55_J3_K3_comm
  have hZK : Commute so55Z_grade so55K3 :=
    (commute_of_commutator_eq_zero so55_K3_Z_grade_comm).symm
  have hRP : Commute so55R_chiral (so55P k) :=
    commute_of_commutator_eq_zero (so55_R_chiral_P k)
  have hRG : Commute so55R_chiral (Gamma5 4 2 4 ℝ) := by
    apply gamma5_commute_of_grade0
    rw [so55R_chiral, mem_grade0Submodule_iff]
    simp
  exact ⟨noetherCharge_commutator_invariant_of_commute so55Z_grade ρ so55J3 hZJ,
    noetherCharge_commutator_invariant_of_commute so55J3 ρ so55K3 hJK,
    noetherCharge_commutator_invariant_of_commute so55Z_grade ρ so55K3 hZK,
    noetherCharge_commutator_invariant_of_commute so55R_chiral ρ (so55P k) hRP,
    superNoetherCharge_commutator_invariant_of_commute (Gamma5 4 2 4 ℝ) so55R_chiral ρ (so55P k) hRG hRP⟩

/-- Non-triviality witness: Noether charges distinguish non-commuting generators via `Q_X(ρ) ≠ 0`. -/
theorem noetherCharge_nontrivial_witness :
    noetherCharge sl41Z_grade sl41Z_grade = (4 : ℂ) ∧
    superNoetherCharge sl41Gamma5 sl41Z_grade sl41Z_grade = (4 : ℂ) := by
  have hZsq : sl41Z_grade * sl41Z_grade =
      block3 (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 0 0 0 0 0 1 := by
    rw [sl41Z_grade, Z_grade_eq_block3, block3_mul]
    simp
  refine ⟨?_, ?_⟩
  · unfold noetherCharge
    rw [hZsq]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, block3, Matrix.of_apply,
      Matrix.one_apply, Matrix.zero_apply]
    norm_num
  · rw [sl41Gamma5, superNoetherCharge_eq_supertraceThreeSector, hZsq, supertraceThreeSector_block3]
    simp only [Matrix.trace_one, Fintype.card_fin, Matrix.trace_zero]
    norm_num

end NoetherCharges

/-! ## Section 2 (R2.2): Modular Surprisal & Exact KKS Conservation -/

section ModularSurprisalKKS

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- Modular surprisal operator `S_{mod} = K(β) - Ψ(β) · 1`. -/
def modularSurprisal [DecidableEq ι] (K : Matrix ι ι R) (ψ : R) : Matrix ι ι R :=
  K - ψ • (1 : Matrix ι ι R)

/-- `modularSurprisal K ψ` commutes with `K` and belongs to `Subalgebra.centralizer R {K}`. -/
theorem modularSurprisal_mem_commutant [DecidableEq ι] (K : Matrix ι ι R) (ψ : R) :
    Commute (modularSurprisal K ψ) K ∧
      modularSurprisal K ψ ∈ Subalgebra.centralizer R ({K} : Set (Matrix ι ι R)) := by
  have hcomm : Commute (modularSurprisal K ψ) K :=
    (Commute.refl K).sub_left ((Commute.one_left K).smul_left ψ)
  refine ⟨hcomm, fun z hz => ?_⟩
  rw [Set.mem_singleton_iff] at hz
  subst hz
  exact hcomm.symm.eq

/-- Algebraic Kirillov–Kostant–Souriau pairing on matrix observables:
`matrixKKS μ A B = μ (A * B - B * A)`. -/
def matrixKKS (μ : Matrix ι ι R →ₗ[R] R) (A B : Matrix ι ι R) : R :=
  μ (A * B - B * A)

/-- Compatibility with the repository owner `SouriauKKS.kksForm`: for the native
matrix Lie algebra bracket `⁅A, B⁆ = A * B - B * A`, `matrixKKS μ A B = SouriauKKS.kksForm μ A B`. -/
theorem matrixKKS_eq_souriauKKS [DecidableEq ι]
    (μ : Module.Dual R (Matrix ι ι R)) (A B : Matrix ι ι R) :
    matrixKKS μ A B = SouriauKKS.kksForm μ A B := by
  unfold matrixKKS SouriauKKS.kksForm
  rw [Ring.lie_def]

/-- Modular surprisal commutator simplifies to `[K, H]`. -/
lemma modularSurprisal_commutator [DecidableEq ι] (K H : Matrix ι ι R) (ψ : R) :
    modularSurprisal K ψ * H - H * modularSurprisal K ψ = K * H - H * K := by
  unfold modularSurprisal
  rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- Reversible KKS conservation for ordinary trace duals: whenever `Commute ρ K`,
`ω_{KKS, ρ}(S_{mod}, H) = 0` for every Hamiltonian `H`. -/
theorem kks_modularSurprisal_eq_zero_of_commute [DecidableEq ι]
    (ρ K H : Matrix ι ι R) (ψ : R) (hρK : Commute ρ K) :
    matrixKKS (noetherDual ρ) (modularSurprisal K ψ) H = 0 := by
  unfold matrixKKS
  rw [modularSurprisal_commutator, noetherDual_apply]
  unfold noetherCharge
  rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, hρK.eq,
    Matrix.mul_assoc K ρ H, Matrix.trace_mul_comm K (ρ * H),
    Matrix.mul_assoc ρ H K, sub_self]

/-- Reversible KKS conservation for supertrace duals: requires ONLY `Commute ρ K` and
`Commute K Γ₅` (no unused `Commute ρ Γ₅` hypothesis). -/
theorem superKKS_modularSurprisal_eq_zero_of_commute [DecidableEq ι]
    (Γ₅ ρ K H : Matrix ι ι R) (ψ : R)
    (hρK : Commute ρ K) (hKΓ : Commute K Γ₅) :
    matrixKKS (superNoetherDual Γ₅ ρ) (modularSurprisal K ψ) H = 0 := by
  unfold matrixKKS
  rw [modularSurprisal_commutator, superNoetherDual_apply]
  unfold superNoetherCharge
  have h1 : Matrix.trace (Γ₅ * ρ * (K * H)) = Matrix.trace (Γ₅ * ρ * (H * K)) := by
    calc
      Matrix.trace (Γ₅ * ρ * (K * H))
        = Matrix.trace (Γ₅ * (ρ * K) * H) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Γ₅ * (K * ρ) * H) := by rw [hρK.eq]
      _ = Matrix.trace ((Γ₅ * K) * (ρ * H)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((K * Γ₅) * (ρ * H)) := by rw [hKΓ.symm.eq]
      _ = Matrix.trace (K * (Γ₅ * ρ * H)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((Γ₅ * ρ * H) * K) := Matrix.trace_mul_comm K (Γ₅ * ρ * H)
      _ = Matrix.trace (Γ₅ * ρ * (H * K)) := by simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.trace_sub, h1, sub_self]

/-- For ANY dual functional `μ` and ANY Hamiltonian `H` commuting with `K`,
`ω_{KKS, μ}(S_{mod}, H) = 0`. -/
theorem kks_modularSurprisal_eq_zero_of_H_comm [DecidableEq ι]
    (μ : Matrix ι ι R →ₗ[R] R) (K H : Matrix ι ι R) (ψ : R) (hKH : Commute K H) :
    matrixKKS μ (modularSurprisal K ψ) H = 0 := by
  unfold matrixKKS
  rw [modularSurprisal_commutator, hKH.eq, sub_self, μ.map_zero]

/-! ### Bridge to `RealMatrixGibbs` (`RealPhaseSouriauMetriplectic`) -/

/-- Exact sign relation between `RealMatrixGibbs.surprisal` and `modularSurprisal`
via `RealMatrixGibbs.surprisal_eq_massieu_smul_one_sub`. -/
theorem realMatrixGibbs_surprisal_eq_neg_modularSurprisal
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (K : Matrix n n ℝ) (hK : IsSelfAdjoint K) :
    RealMatrixGibbs.surprisal K = -modularSurprisal K (RealMatrixGibbs.massieu K) := by
  rw [RealMatrixGibbs.surprisal_eq_massieu_smul_one_sub K hK, modularSurprisal, neg_sub]

/-- `RealMatrixGibbs.density K` commutes with `K` unconditionally. -/
theorem realMatrixGibbs_density_commute
    {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ) :
    Commute (RealMatrixGibbs.density K) K := by
  change Commute ((RealMatrixGibbs.partition K)⁻¹ • NormedSpace.exp K) K
  exact ((Commute.refl K).exp_left).smul_left (RealMatrixGibbs.partition K)⁻¹

/-- Exact KKS conservation for `modularSurprisal K ψ` under `RealMatrixGibbs.density K`. -/
theorem realMatrixGibbs_kks_modularSurprisal_eq_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    (K H : Matrix n n ℝ) (ψ : ℝ) :
    matrixKKS (noetherDual (RealMatrixGibbs.density K)) (modularSurprisal K ψ) H = 0 :=
  kks_modularSurprisal_eq_zero_of_commute
    (RealMatrixGibbs.density K) K H ψ (realMatrixGibbs_density_commute K)

/-- `RealMatrixGibbs.gibbsSouriauForm` agrees with `matrixKKS (noetherDual (density K))`
against the internal-phase generator `RealMatrixGibbs.generator J A`, and vanishes on
`surprisalObservable` in agreement with `gibbsSouriauForm_surprisal`. -/
theorem realMatrixGibbs_gibbsSouriauForm_eq_matrixKKS_modularSurprisal
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (K J : Matrix n n ℝ) (hJ : star J = -J) (hK : IsSelfAdjoint K)
    (hJK : Commute J K)
    (A : InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket.observables J) :
    RealMatrixGibbs.gibbsSouriauForm K J hJ
        (RealMatrixGibbs.surprisalObservable K J hK hJK) A =
      matrixKKS (noetherDual (RealMatrixGibbs.density K))
        (-modularSurprisal K (RealMatrixGibbs.massieu K))
        (InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (A : Matrix n n ℝ)) ∧
    matrixKKS (noetherDual (RealMatrixGibbs.density K))
        (-modularSurprisal K (RealMatrixGibbs.massieu K))
        (InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (A : Matrix n n ℝ)) = 0 := by
  have h1 : RealMatrixGibbs.gibbsSouriauForm K J hJ
      (RealMatrixGibbs.surprisalObservable K J hK hJK) A = 0 :=
    RealMatrixGibbs.gibbsSouriauForm_surprisal K J hJ hK hJK A
  have h2 : matrixKKS (noetherDual (RealMatrixGibbs.density K))
      (-modularSurprisal K (RealMatrixGibbs.massieu K))
      (InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (A : Matrix n n ℝ)) = 0 := by
    have hneg : (-modularSurprisal K (RealMatrixGibbs.massieu K)) *
        InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (A : Matrix n n ℝ) -
        InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (A : Matrix n n ℝ) *
        (-modularSurprisal K (RealMatrixGibbs.massieu K)) =
        -(modularSurprisal K (RealMatrixGibbs.massieu K) *
          InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (A : Matrix n n ℝ) -
          InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (A : Matrix n n ℝ) *
          modularSurprisal K (RealMatrixGibbs.massieu K)) := by
      noncomm_ring
    change noetherDual (RealMatrixGibbs.density K) _ = 0
    rw [hneg, (noetherDual (RealMatrixGibbs.density K)).map_neg]
    have hkks := realMatrixGibbs_kks_modularSurprisal_eq_zero K
      (InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation.generator J (A : Matrix n n ℝ))
      (RealMatrixGibbs.massieu K)
    change noetherDual (RealMatrixGibbs.density K) _ = 0 at hkks
    rw [hkks, neg_zero]
  exact ⟨h1.trans h2.symm, h2⟩

/-- Non-triviality witness: `matrixKKS` is nonzero on non-commuting observables
(`K = pauli3`, `H = pauli1`, `ρ = pauli2` gives `matrixKKS (noetherDual pauli2) pauli3 pauli1 = 4i ≠ 0`). -/
theorem matrixKKS_nonzero_witness :
    matrixKKS (noetherDual pauli2) pauli3 pauli1 = (4 * Complex.I : ℂ) ∧
    matrixKKS (noetherDual pauli2) pauli3 pauli1 ≠ 0 := by
  have hval : matrixKKS (noetherDual pauli2) pauli3 pauli1 = (4 * Complex.I : ℂ) := by
    change Matrix.trace (pauli2 * (pauli3 * pauli1 - pauli1 * pauli3)) = (4 * Complex.I : ℂ)
    have hcomm : pauli3 * pauli1 - pauli1 * pauli3 = !![(0 : ℂ), 2; -2, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauli3, pauli1] <;> norm_num
    rw [hcomm]
    simp only [pauli2, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

end ModularSurprisalKKS

/-! ## Section 3 (R2.3): Killing/Supertrace Split, Schur Berezinian `Φ₀`, and Casimirs `P², W²` -/

section SupertraceSplit

/-- Cartan Gram matrix on `(Z_grade, J3, K3)` for `sl(4|1)`. -/
def sl41CartanGramMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  let gen : Fin 3 → GLThreeSector 2 1 2 ℂ := ![sl41Z_grade, sl41J3, sl41K3]
  Matrix.of fun i j => supertraceThreeSector (gen i * gen j)

/-- `g₀` Cartan supertrace values and non-degenerate Gram matrix `diag(4, 4, -4)` (`det = -64 ≠ 0`)
for `sl(4|1)`. -/
theorem sl41_cartan_supertrace_values :
    supertraceThreeSector (sl41Z_grade * sl41Z_grade) = (4 : ℂ) ∧
    supertraceThreeSector (sl41J3 * sl41J3) = (4 : ℂ) ∧
    supertraceThreeSector (sl41K3 * sl41K3) = (-4 : ℂ) ∧
    supertraceThreeSector (sl41Z_grade * sl41J3) = 0 ∧
    supertraceThreeSector (sl41Z_grade * sl41K3) = 0 ∧
    supertraceThreeSector (sl41J3 * sl41K3) = 0 ∧
    sl41CartanGramMatrix = Matrix.diagonal ![4, 4, -4] ∧
    Matrix.det sl41CartanGramMatrix = (-64 : ℂ) ∧
    Matrix.det sl41CartanGramMatrix ≠ 0 := by
  have hZZ : supertraceThreeSector (sl41Z_grade * sl41Z_grade) = (4 : ℂ) := by
    rw [sl41Z_grade, Z_grade_eq_block3, block3_mul, supertraceThreeSector_block3]
    simp [Matrix.trace_one]
    norm_num
  have hJJ : supertraceThreeSector (sl41J3 * sl41J3) = (4 : ℂ) := by
    have hp3sq : pauli3 * pauli3 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
    rw [sl41J3, block3_mul, supertraceThreeSector_block3]
    simp [hp3sq]
    norm_num
  have hKK : supertraceThreeSector (sl41K3 * sl41K3) = (-4 : ℂ) := by
    have hp3sq : pauli3 * pauli3 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
    rw [sl41K3, block3_mul, supertraceThreeSector_block3]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hp3sq, Matrix.trace_smul, Matrix.trace_one,
      Matrix.trace_zero, Fintype.card_fin, smul_eq_mul, sub_zero]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (Complex.I * Complex.I) * 2 + ((-Complex.I) * (-Complex.I)) * 2
        = (Complex.I * Complex.I) * 4 := by ring
      _ = -4 := by rw [hI2]; norm_num
  have hZJ : supertraceThreeSector (sl41Z_grade * sl41J3) = 0 := by
    rw [sl41Z_grade, Z_grade_eq_block3, sl41J3, block3_mul, supertraceThreeSector_block3]
    simp [pauli3, Matrix.trace]
  have hZK : supertraceThreeSector (sl41Z_grade * sl41K3) = 0 := by
    rw [sl41Z_grade, Z_grade_eq_block3, sl41K3, block3_mul, supertraceThreeSector_block3]
    simp [pauli3, Matrix.trace]
  have hJK : supertraceThreeSector (sl41J3 * sl41K3) = 0 := by
    have hp3sq : pauli3 * pauli3 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
    rw [sl41J3, sl41K3, block3_mul, supertraceThreeSector_block3]
    simp [hp3sq]
  have hJZ : supertraceThreeSector (sl41J3 * sl41Z_grade) = 0 := by
    have hcomm := sl41_J3_Z_grade_comm
    have heq : sl41J3 * sl41Z_grade = sl41Z_grade * sl41J3 := sub_eq_zero.mp hcomm
    rw [heq, hZJ]
  have hKZ : supertraceThreeSector (sl41K3 * sl41Z_grade) = 0 := by
    have hcomm := sl41_K3_Z_grade_comm
    have heq : sl41K3 * sl41Z_grade = sl41Z_grade * sl41K3 := sub_eq_zero.mp hcomm
    rw [heq, hZK]
  have hKJ : supertraceThreeSector (sl41K3 * sl41J3) = 0 := by
    have hcomm := sl41_J3_K3_comm
    have heq : sl41K3 * sl41J3 = sl41J3 * sl41K3 := (sub_eq_zero.mp hcomm).symm
    rw [heq, hJK]
  have hgram : sl41CartanGramMatrix = Matrix.diagonal ![4, 4, -4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl41CartanGramMatrix, hZZ, hJJ, hKK, hZJ, hZK, hJK, hJZ, hKZ, hKJ]
  have hdet : Matrix.det sl41CartanGramMatrix = (-64 : ℂ) := by
    rw [hgram, Matrix.det_diagonal, Fin.prod_univ_three]
    norm_num
  have hdet_ne : Matrix.det sl41CartanGramMatrix ≠ 0 := by
    rw [hdet]
    norm_num
  exact ⟨hZZ, hJJ, hKK, hZJ, hZK, hJK, hgram, hdet, hdet_ne⟩

/-- `osp(1|4)` Cartan supertrace values: `STr(Z_grade²) = 4`, `STr(J3_osp²) = 4`, `STr(K3²) = -4`. -/
theorem osp14_cartan_supertrace_values :
    supertraceThreeSector (sl41Z_grade * sl41Z_grade) = (4 : ℂ) ∧
    supertraceThreeSector (J3_osp * J3_osp) = (4 : ℂ) ∧
    supertraceThreeSector (sl41K3 * sl41K3) = (-4 : ℂ) := by
  have hsl := sl41_cartan_supertrace_values
  have hJJ : supertraceThreeSector (J3_osp * J3_osp) = (4 : ℂ) := by
    have hp3sq : pauli3 * pauli3 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
    rw [J3_osp, block3_mul, supertraceThreeSector_block3]
    simp [hp3sq]
    norm_num
  exact ⟨hsl.1, hJJ, hsl.2.2.1⟩

/-- `osp(2|4)` Cartan supertrace values: `STr(Z_grade²) = 4`, `STr(J3_osp24²) = 4`,
`STr(K3_osp24²) = -4`. -/
theorem osp24_cartan_supertrace_values :
    supertraceThreeSector (osp24Z_grade * osp24Z_grade) = (4 : ℂ) ∧
    supertraceThreeSector (J3_osp24 * J3_osp24) = (4 : ℂ) ∧
    supertraceThreeSector (K3_osp24 * K3_osp24) = (-4 : ℂ) := by
  have hZZ : supertraceThreeSector (osp24Z_grade * osp24Z_grade) = (4 : ℂ) := by
    rw [osp24Z_grade, Z_grade_eq_block3, block3_mul, supertraceThreeSector_block3]
    simp [Matrix.trace_one]
    norm_num
  have hJJ : supertraceThreeSector (J3_osp24 * J3_osp24) = (4 : ℂ) := by
    have hp3sq : pauli3 * pauli3 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
    rw [J3_osp24, block3_mul, supertraceThreeSector_block3]
    simp [hp3sq]
    norm_num
  have hKK : supertraceThreeSector (K3_osp24 * K3_osp24) = (-4 : ℂ) := by
    have hp3sq : pauli3 * pauli3 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two]
    rw [K3_osp24, block3_mul, supertraceThreeSector_block3]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hp3sq, Matrix.trace_smul, Matrix.trace_one,
      Matrix.trace_zero, Fintype.card_fin, smul_eq_mul, sub_zero]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (Complex.I * Complex.I) * 2 + ((-Complex.I) * (-Complex.I)) * 2
        = (Complex.I * Complex.I) * 4 := by ring
      _ = -4 := by rw [hI2]; norm_num
  exact ⟨hZZ, hJJ, hKK⟩

/-- Universal vanishing of `supertraceThreeSector` on products of `gradeP2` elements. -/
theorem gradeP2_supertrace_mul_eq_zero
    {pPlus pZero pMinus : ℕ} {R₀ : Type*} [CommRing R₀]
    (X Y : GLThreeSector pPlus pZero pMinus R₀) :
    supertraceThreeSector
      ((threeSectorFrame pPlus pZero pMinus R₀).gradeP2 X *
       (threeSectorFrame pPlus pZero pMinus R₀).gradeP2 Y) = 0 := by
  rw [SplitPeirceFrame.gradeP2_mul_eq_zero, supertraceThreeSector_zero]

/-- Explicit `g₊₂` translation basis `osp14P` of `osp(1|4)` (`Sym²(ℂ²)`, dim 3). -/
def osp14P (i : Fin 3) : GLThreeSector 2 1 2 ℂ :=
  match i with
  | 0 => block3 0 0 !![1, 0; 0, 0] 0 0 0 0 0 0
  | 1 => block3 0 0 !![0, 0; 0, 1] 0 0 0 0 0 0
  | 2 => block3 0 0 !![0, 1; 1, 0] 0 0 0 0 0 0

theorem osp14P_mem_osp14 (i : Fin 3) : osp14P i ∈ osp14Submodule := by
  fin_cases i <;> dsimp [osp14P] <;> rw [mem_osp14Submodule_iff] <;>
    (simp only [blkmm_block3, blkpp_block3, blk00_block3, blkpm_block3, blkmp_block3,
      blkp0_block3, blk0m_block3, blkm0_block3, blk0p_block3,
      Matrix.transpose_zero, neg_zero, true_and, and_true];
     ext a b; fin_cases a <;> fin_cases b <;> simp)

theorem osp14P_mem_gradeP2 (i : Fin 3) : osp14P i ∈ gradeP2Submodule 2 1 2 ℂ := by
  fin_cases i <;> dsimp [osp14P] <;> rw [mem_gradeP2Submodule_iff] <;> simp

/-- Nilpotent ideal supertrace vanishing across `sl(4|1)`, `osp(1|4)`, `osp(2|4)`, and `so(5,5)`:
`STr(P_a * P_b) = 0` identically on `g₊₂`. -/
theorem gp2_supertrace_vanishing_all_families :
    (∀ μ ν : Fin 4, supertraceThreeSector (sl41P μ * sl41P ν) = 0) ∧
    (∀ i j : Fin 3, supertraceThreeSector (osp14P i * osp14P j) = 0) ∧
    (∀ i j : Fin 3, supertraceThreeSector (osp24P i * osp24P j) = 0) ∧
    (∀ a b : Fin 6, supertraceThreeSector (so55P a * so55P b) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ ν
    rw [sl41_P_mul_eq_zero μ ν, supertraceThreeSector_zero]
  · intro i j
    have hi : (threeSectorFrame 2 1 2 ℂ).gradeP2 (osp14P i) = osp14P i := osp14P_mem_gradeP2 i
    have hj : (threeSectorFrame 2 1 2 ℂ).gradeP2 (osp14P j) = osp14P j := osp14P_mem_gradeP2 j
    rw [← hi, ← hj]
    exact gradeP2_supertrace_mul_eq_zero (osp14P i) (osp14P j)
  · intro i j
    have hi : osp24P i ∈ gradeP2Submodule 2 2 2 ℂ := by
      fin_cases i <;> dsimp [osp24P] <;> rw [mem_gradeP2Submodule_iff] <;> simp
    have hj : osp24P j ∈ gradeP2Submodule 2 2 2 ℂ := by
      fin_cases j <;> dsimp [osp24P] <;> rw [mem_gradeP2Submodule_iff] <;> simp
    change (threeSectorFrame 2 2 2 ℂ).gradeP2 (osp24P i) = osp24P i at hi
    change (threeSectorFrame 2 2 2 ℂ).gradeP2 (osp24P j) = osp24P j at hj
    rw [← hi, ← hj]
    exact gradeP2_supertrace_mul_eq_zero (osp24P i) (osp24P j)
  · intro a b
    rw [so55_P_mul_eq_zero a b, supertraceThreeSector_zero]

end SupertraceSplit

section SchurBerezinianPotential

/-- `{ι κ}`-parameterized Schur-complement Berezinian `Ber(M) = det(A - B D⁻¹ C) / det(D)`
supporting unequal even/odd dimensions (e.g., `(4|1)`, `(4|2)`). -/
def schurBerezinian
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) : ℝ :=
  Matrix.det (A - B * D⁻¹ * C) / Matrix.det D

/-- Berezinian potential `Φ₀ = -ln Ber(M)` on `A^× / H`. -/
def berezinianPotential0
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) : ℝ :=
  -Real.log (schurBerezinian A B C D)

/-- Specialization `ι = κ`: `schurBerezinian` reduces to
`BerezinianSuperBarrierBridge.canonicalBerezinian` when `B = 0 ∨ C = 0`. -/
theorem schurBerezinian_eq_canonical
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A D B C : Matrix ι ι ℝ) (hBC : B = 0 ∨ C = 0) :
    schurBerezinian A B C D = canonicalBerezinian A D := by
  rcases hBC with rfl | rfl
  · simp [schurBerezinian, canonicalBerezinian]
  · simp [schurBerezinian, canonicalBerezinian]

/-- Specialization `ι = κ`: `berezinianPotential0` reduces to
`BerezinianSuperBarrierBridge.superBerezinianBarrier` when `B = 0 ∨ C = 0`. -/
theorem berezinianPotential0_eq_superBerezinianBarrier
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A D B C : Matrix ι ι ℝ) (hBC : B = 0 ∨ C = 0) :
    berezinianPotential0 A B C D = superBerezinianBarrier A D := by
  unfold berezinianPotential0 superBerezinianBarrier
  rw [schurBerezinian_eq_canonical A D B C hBC]

private lemma matrix_mul_inv_eq
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (D h_D : Matrix κ κ ℝ) (hD : Matrix.det D ≠ 0) (hhD : Matrix.det h_D ≠ 0) :
    (D * h_D)⁻¹ = h_D⁻¹ * D⁻¹ := by
  have hD_unit : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  have hhD_unit : IsUnit h_D.det := isUnit_iff_ne_zero.mpr hhD
  have hprod_unit : IsUnit (D * h_D).det := by
    rw [Matrix.det_mul]
    exact hD_unit.mul hhD_unit
  have hmul : (D * h_D) * (h_D⁻¹ * D⁻¹) = 1 := by
    calc
      (D * h_D) * (h_D⁻¹ * D⁻¹)
        = D * (h_D * h_D⁻¹) * D⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D * 1 * D⁻¹ := by rw [Matrix.mul_nonsing_inv h_D hhD_unit]
      _ = D * D⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv D hD_unit
  calc
    (D * h_D)⁻¹ = (D * h_D)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (D * h_D)⁻¹ * ((D * h_D) * (h_D⁻¹ * D⁻¹)) := by rw [hmul]
    _ = ((D * h_D)⁻¹ * (D * h_D)) * (h_D⁻¹ * D⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 * (h_D⁻¹ * D⁻¹) := by rw [Matrix.nonsing_inv_mul (D * h_D) hprod_unit]
    _ = h_D⁻¹ * D⁻¹ := Matrix.one_mul _

/-- General right multiplication of `(A, B; C, D)` by `diag(h_A, h_D)` multiplies
`schurBerezinian` by `det(h_A) / det(h_D)`. -/
theorem schurBerezinian_right_H_mul
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    (h_A : Matrix ι ι ℝ) (h_D : Matrix κ κ ℝ)
    (hD : Matrix.det D ≠ 0) (hhD : Matrix.det h_D ≠ 0) :
    schurBerezinian (A * h_A) (B * h_D) (C * h_A) (D * h_D) =
      schurBerezinian A B C D * (Matrix.det h_A / Matrix.det h_D) := by
  have hhD_unit : IsUnit h_D.det := isUnit_iff_ne_zero.mpr hhD
  have hinv : (D * h_D)⁻¹ = h_D⁻¹ * D⁻¹ := matrix_mul_inv_eq D h_D hD hhD
  have hschur : A * h_A - (B * h_D) * (D * h_D)⁻¹ * (C * h_A) = (A - B * D⁻¹ * C) * h_A := by
    rw [hinv]
    have hmulBD : (B * h_D) * (h_D⁻¹ * D⁻¹) = B * D⁻¹ := by
      calc
        (B * h_D) * (h_D⁻¹ * D⁻¹)
          = B * (h_D * h_D⁻¹) * D⁻¹ := by simp only [Matrix.mul_assoc]
        _ = B * (1 : Matrix κ κ ℝ) * D⁻¹ := by rw [Matrix.mul_nonsing_inv h_D hhD_unit]
        _ = B * D⁻¹ := by rw [Matrix.mul_one]
    calc
      A * h_A - (B * h_D) * (h_D⁻¹ * D⁻¹) * (C * h_A)
        = A * h_A - (B * D⁻¹) * (C * h_A) := by rw [hmulBD]
      _ = A * h_A - (B * D⁻¹ * C) * h_A := by rw [Matrix.mul_assoc (B * D⁻¹) C h_A]
      _ = (A - B * D⁻¹ * C) * h_A := (Matrix.sub_mul A (B * D⁻¹ * C) h_A).symm
  unfold schurBerezinian
  rw [hschur, Matrix.det_mul, Matrix.det_mul]
  field_simp [hD, hhD]

/-- Right `H`-invariance of `schurBerezinian` on `A^× / H` when `det h_A / det h_D = 1`. -/
theorem schurBerezinian_right_H_invariant
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    (h_A : Matrix ι ι ℝ) (h_D : Matrix κ κ ℝ)
    (hD : Matrix.det D ≠ 0) (hhD : Matrix.det h_D ≠ 0)
    (hBer : Matrix.det h_A / Matrix.det h_D = 1) :
    schurBerezinian (A * h_A) (B * h_D) (C * h_A) (D * h_D) =
      schurBerezinian A B C D := by
  rw [schurBerezinian_right_H_mul A B C D h_A h_D hD hhD, hBer, mul_one]

/-- Right `H`-invariance of `berezinianPotential0` on `A^× / H`. -/
theorem berezinianPotential0_right_H_invariant
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ)
    (h_A : Matrix ι ι ℝ) (h_D : Matrix κ κ ℝ)
    (hD : Matrix.det D ≠ 0) (hhD : Matrix.det h_D ≠ 0)
    (hBer : Matrix.det h_A / Matrix.det h_D = 1) :
    berezinianPotential0 (A * h_A) (B * h_D) (C * h_A) (D * h_D) =
      berezinianPotential0 A B C D := by
  unfold berezinianPotential0
  rw [schurBerezinian_right_H_invariant A B C D h_A h_D hD hhD hBer]

/-- Multiplicative cocycle law for upper block-triangular matrices:
`Φ₀(M₁ M₂) = Φ₀(M₁) + Φ₀(M₂)`. -/
theorem berezinianPotential0_mul_upper
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A₁ A₂ : Matrix ι ι ℝ) (B₁ B₂ : Matrix ι κ ℝ) (D₁ D₂ : Matrix κ κ ℝ)
    (h1 : schurBerezinian A₁ B₁ 0 D₁ ≠ 0) (h2 : schurBerezinian A₂ B₂ 0 D₂ ≠ 0) :
    berezinianPotential0 (A₁ * A₂) (A₁ * B₂ + B₁ * D₂) 0 (D₁ * D₂) =
      berezinianPotential0 A₁ B₁ 0 D₁ + berezinianPotential0 A₂ B₂ 0 D₂ := by
  have hdet1 : Matrix.det A₁ ≠ 0 ∧ Matrix.det D₁ ≠ 0 := by
    unfold schurBerezinian at h1
    simp only [Matrix.mul_zero, sub_zero] at h1
    exact ⟨left_ne_zero_of_mul h1, by intro hd; rw [hd, div_zero] at h1; exact h1 rfl⟩
  have hdet2 : Matrix.det A₂ ≠ 0 ∧ Matrix.det D₂ ≠ 0 := by
    unfold schurBerezinian at h2
    simp only [Matrix.mul_zero, sub_zero] at h2
    exact ⟨left_ne_zero_of_mul h2, by intro hd; rw [hd, div_zero] at h2; exact h2 rfl⟩
  have hmul : schurBerezinian (A₁ * A₂) (A₁ * B₂ + B₁ * D₂) 0 (D₁ * D₂) =
      schurBerezinian A₁ B₁ 0 D₁ * schurBerezinian A₂ B₂ 0 D₂ := by
    unfold schurBerezinian
    simp only [Matrix.mul_zero, sub_zero, Matrix.det_mul]
    field_simp [hdet1.2, hdet2.2]
  unfold berezinianPotential0
  rw [hmul, Real.log_mul h1 h2, neg_add]

/-- Multiplicative cocycle law for lower block-triangular matrices:
`Φ₀(M₁ M₂) = Φ₀(M₁) + Φ₀(M₂)`. -/
theorem berezinianPotential0_mul_lower
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A₁ A₂ : Matrix ι ι ℝ) (C₁ C₂ : Matrix κ ι ℝ) (D₁ D₂ : Matrix κ κ ℝ)
    (h1 : schurBerezinian A₁ 0 C₁ D₁ ≠ 0) (h2 : schurBerezinian A₂ 0 C₂ D₂ ≠ 0) :
    berezinianPotential0 (A₁ * A₂) 0 (C₁ * A₂ + D₁ * C₂) (D₁ * D₂) =
      berezinianPotential0 A₁ 0 C₁ D₁ + berezinianPotential0 A₂ 0 C₂ D₂ := by
  have hdet1 : Matrix.det A₁ ≠ 0 ∧ Matrix.det D₁ ≠ 0 := by
    unfold schurBerezinian at h1
    simp only [Matrix.zero_mul, sub_zero] at h1
    exact ⟨left_ne_zero_of_mul h1, by intro hd; rw [hd, div_zero] at h1; exact h1 rfl⟩
  have hdet2 : Matrix.det A₂ ≠ 0 ∧ Matrix.det D₂ ≠ 0 := by
    unfold schurBerezinian at h2
    simp only [Matrix.zero_mul, sub_zero] at h2
    exact ⟨left_ne_zero_of_mul h2, by intro hd; rw [hd, div_zero] at h2; exact h2 rfl⟩
  have hmul : schurBerezinian (A₁ * A₂) 0 (C₁ * A₂ + D₁ * C₂) (D₁ * D₂) =
      schurBerezinian A₁ 0 C₁ D₁ * schurBerezinian A₂ 0 C₂ D₂ := by
    unfold schurBerezinian
    simp only [Matrix.zero_mul, sub_zero, Matrix.det_mul]
    field_simp [hdet1.2, hdet2.2]
  unfold berezinianPotential0
  rw [hmul, Real.log_mul h1 h2, neg_add]

end SchurBerezinianPotential

section PoincareCasimirs

/-- Local `so(1,3)` bivector extraction from a `4×4` matrix (`J1 = -M 2 3`, `J2 = -M 3 1`,
`J3 = -M 1 2`, `K1 = M 0 1`, `K2 = M 0 2`, `K3 = M 0 3`). -/
def lorentzBivectorOfSO13Matrix (M : Matrix (Fin 4) (Fin 4) ℝ) : LorentzBivector where
  J1 := -M 2 3
  J2 := -M 3 1
  J3 := -M 1 2
  K1 := M 0 1
  K2 := M 0 2
  K3 := M 0 3

private lemma minkowskiEtaMat_apply (i j : Fin 4) :
    minkowskiEtaMat i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [minkowskiEtaMat]

lemma pairDot_minkowskiLower_eq_dotProduct (U V : FourVector) :
    pairDot (minkowskiLower U) V = U ⬝ᵥ (minkowskiEtaMat *ᵥ V) := by
  dsimp [pairDot, minkowskiLower, dotProduct, Matrix.mulVec]
  simp only [minkowskiEtaMat_apply, Fin.sum_univ_four, Fin.isValue]
  norm_num

/-- Finite Lorentz invariance of the Minkowski pairing under `Λᵀ * η * Λ = η`. -/
theorem lorentz_preserves_minkowskiDot
    (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hΛ : Λᵀ * minkowskiEtaMat * Λ = minkowskiEtaMat)
    (U V : FourVector) :
    pairDot (minkowskiLower (Λ *ᵥ U)) (Λ *ᵥ V) = pairDot (minkowskiLower U) V := by
  rw [pairDot_minkowskiLower_eq_dotProduct, pairDot_minkowskiLower_eq_dotProduct,
    Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hΛ]

/-- Finite Lorentz invariance of the first Poincaré Casimir `P² = η^{μν} P_μ P_ν`. -/
theorem lorentz_preserves_firstCasimir
    (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hΛ : Λᵀ * minkowskiEtaMat * Λ = minkowskiEtaMat)
    (P : FourVector) :
    firstCasimir (Λ *ᵥ P) = firstCasimir P :=
  lorentz_preserves_minkowskiDot Λ hΛ P P

private lemma isInSO13Mat_entries {X : Matrix (Fin 4) (Fin 4) ℝ} (hX : IsInSO13Mat X) :
    X 0 0 = 0 ∧ X 1 1 = 0 ∧ X 2 2 = 0 ∧ X 3 3 = 0 ∧
    X 1 0 = X 0 1 ∧ X 2 0 = X 0 2 ∧ X 3 0 = X 0 3 ∧
    X 2 1 = -X 1 2 ∧ X 3 1 = -X 1 3 ∧ X 3 2 = -X 2 3 := by
  have h00 := congrFun (congrFun hX 0) 0
  have h01 := congrFun (congrFun hX 0) 1
  have h02 := congrFun (congrFun hX 0) 2
  have h03 := congrFun (congrFun hX 0) 3
  have h11 := congrFun (congrFun hX 1) 1
  have h12 := congrFun (congrFun hX 1) 2
  have h13 := congrFun (congrFun hX 1) 3
  have h22 := congrFun (congrFun hX 2) 2
  have h23 := congrFun (congrFun hX 2) 3
  have h33 := congrFun (congrFun hX 3) 3
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    minkowskiEtaMat_apply, Fin.isValue, Matrix.zero_apply] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  norm_num at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma so13_dot_cancel (v0 v1 v2 v3 x01 x02 x03 x12 x13 x23 : ℝ) :
    v0 * (0 * v0 + x01 * v1 + x02 * v2 + x03 * v3) +
    -v1 * (x01 * v0 + 0 * v1 + x12 * v2 + x13 * v3) +
    -v2 * (x02 * v0 + -x12 * v1 + 0 * v2 + x23 * v3) +
    -v3 * (x03 * v0 + -x13 * v1 + -x23 * v2 + 0 * v3) = 0 := by
  ring

/-- Infinitesimal `so(1,3)` orthogonality: `⟨V, X *ᵥ V⟩_η = 0` for `Xᵀ η + η X = 0`. -/
theorem so13_minkowski_orthogonal
    (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : IsInSO13Mat X) (V : FourVector) :
    pairDot (minkowskiLower V) (X *ᵥ V) = 0 := by
  rcases isInSO13Mat_entries hX with ⟨h00, h11, h22, h33, h10, h20, h30, h21, h31, h32⟩
  dsimp [pairDot, minkowskiLower, Matrix.mulVec, dotProduct]
  simp only [Fin.sum_univ_four]
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  exact so13_dot_cancel (V 0) (V 1) (V 2) (V 3)
    (X 0 1) (X 0 2) (X 0 3) (X 1 2) (X 1 3) (X 2 3)

/-- Infinitesimal `so(1,3)` invariance of the first Casimir `P²`:
`⟨P, X *ᵥ P⟩_η = 0`. -/
theorem so13_infinitesimal_preserves_firstCasimir
    (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : IsInSO13Mat X) (P : FourVector) :
    pairDot (minkowskiLower P) (X *ᵥ P) = 0 :=
  so13_minkowski_orthogonal X hX P

/-- Exact equivariance of the Pauli–Lubanski 4-vector under `so(1,3)`:
`W(X *ᵥ P, M) + W(P, [X, M]) = X *ᵥ W(P, M)`. -/
theorem so13_pauliLubanski_equivariant
    (X M : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : IsInSO13Mat X) (hM : IsInSO13Mat M) (P : FourVector) :
    pauliLubanski (X *ᵥ P) (lorentzBivectorOfSO13Matrix M) +
      pauliLubanski P (lorentzBivectorOfSO13Matrix (X * M - M * X)) =
      X *ᵥ pauliLubanski P (lorentzBivectorOfSO13Matrix M) := by
  rcases isInSO13Mat_entries hX with ⟨x00, x11, x22, x33, x10, x20, x30, x21, x31, x32⟩
  rcases isInSO13Mat_entries hM with ⟨m00, m11, m22, m33, m10, m20, m30, m21, m31, m32⟩
  ext μ
  fin_cases μ <;>
  · dsimp [Pi.add_apply, pauliLubanski, lorentzBivectorOfSO13Matrix, Matrix.mulVec, dotProduct]
    simp only [Matrix.mul_apply, Fin.sum_univ_four,
      x00, x11, x22, x33, x10, x20, x30, x21, x31, x32,
      m00, m11, m22, m33, m10, m20, m30, m21, m31, m32]
    ring

/-- Infinitesimal `so(1,3)` invariance of the second Casimir `W² = η^{μν} W_μ W_ν`:
`⟨W(P, M), W(X *ᵥ P, M) + W(P, [X, M])⟩_η = 0`. -/
theorem so13_infinitesimal_preserves_secondCasimir
    (X M : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : IsInSO13Mat X) (hM : IsInSO13Mat M) (P : FourVector) :
    pairDot (minkowskiLower (pauliLubanski P (lorentzBivectorOfSO13Matrix M)))
      (pauliLubanski (X *ᵥ P) (lorentzBivectorOfSO13Matrix M) +
        pauliLubanski P (lorentzBivectorOfSO13Matrix (X * M - M * X))) = 0 := by
  rw [so13_pauliLubanski_equivariant X M hX hM P]
  exact so13_minkowski_orthogonal X hX (pauliLubanski P (lorentzBivectorOfSO13Matrix M))

/-! ### Connecting `sl41P` on `g₊₂` to `noetherCharge` & `firstCasimir` -/

/-- Dual momentum state in `g₋₂` reconstructing `P : FourVector` via `noetherCharge ρ (sl41P μ)`. -/
def sl41MomentumDualState (P : FourVector) : GLThreeSector 2 1 2 ℂ :=
  let mat2 : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 2 : ℂ) • ∑ ν : Fin 4, (P ν : ℂ) • pauli ν
  block3 0 0 0 0 0 0 mat2 0 0

/-- Momentum expectation vector `P_μ(ρ) = Tr(ρ P_μ)` extracted from `sl41P` on `g₊₂`. -/
def sl41MomentumVector (ρ : GLThreeSector 2 1 2 ℂ) : Fin 4 → ℂ :=
  fun μ => noetherCharge ρ (sl41P μ)

/-- Real momentum 4-vector extracted from `sl41P` on `g₊₂`. -/
def sl41RealMomentumVector (ρ : GLThreeSector 2 1 2 ℂ) : FourVector :=
  fun μ => (noetherCharge ρ (sl41P μ)).re

private lemma pauli_trace_mul (μ ν : Fin 4) :
    Matrix.trace (pauli μ * pauli ν) = if μ = ν then (2 : ℂ) else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    (simp [pauli, pauli0, pauli1, pauli2, pauli3, Matrix.trace, Fin.sum_univ_two];
     first | done | norm_num)

/-- `noetherCharge (sl41MomentumDualState P) (sl41P μ) = P_μ`, identifying `sl41P` on `g₊₂`
with momentum components in `g*`. -/
theorem sl41_noetherCharge_momentum_reconstruction (P : FourVector) (μ : Fin 4) :
    noetherCharge (sl41MomentumDualState P) (sl41P μ) = (P μ : ℂ) ∧
    sl41RealMomentumVector (sl41MomentumDualState P) μ = P μ := by
  have hq : noetherCharge (sl41MomentumDualState P) (sl41P μ) = (P μ : ℂ) := by
    unfold noetherCharge sl41MomentumDualState sl41P
    rw [block3_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
    have htr : Matrix.trace (block3 (p := 2) (q := 1) (r := 2) (R := ℂ) 0 0 0 0 0 0 0 0
        (((1 / 2 : ℂ) • ∑ ν : Fin 4, (P ν : ℂ) • pauli ν) * pauli μ)) =
        Matrix.trace (((1 / 2 : ℂ) • ∑ ν : Fin 4, (P ν : ℂ) • pauli ν) * pauli μ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, block3, Matrix.of_apply,
        Matrix.zero_apply, Finset.sum_const_zero, zero_add]
    rw [htr, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum]
    have hsum : (∑ ν : Fin 4, Matrix.trace (((P ν : ℂ) • pauli ν) * pauli μ)) =
        (2 : ℂ) * (P μ : ℂ) := by
      have hterm : ∀ ν : Fin 4,
          Matrix.trace (((P ν : ℂ) • pauli ν) * pauli μ) =
            if ν = μ then (2 : ℂ) * (P μ : ℂ) else 0 := by
        intro ν
        rw [Matrix.smul_mul, Matrix.trace_smul, pauli_trace_mul ν μ, smul_eq_mul]
        by_cases h : ν = μ
        · subst h; simp [mul_comm]
        · simp [h]
      simp_rw [hterm]
      simp
    rw [hsum, smul_eq_mul]
    ring
  refine ⟨hq, ?_⟩
  unfold sl41RealMomentumVector
  rw [hq, Complex.ofReal_re]

/-- Determinant of the `g₊₂` Pauli linear combination `∑ μ, P_μ σ_μ` equals the first
Poincaré Casimir `firstCasimir P = P₀² - (P₁² + P₂² + P₃²)`. -/
theorem sl41_momentum_det_eq_firstCasimir (P : FourVector) :
    Matrix.det (∑ μ : Fin 4, (P μ : ℂ) • pauli μ) = (firstCasimir P : ℂ) := by
  rw [Fin.sum_univ_four]
  have hmat : ((P 0 : ℂ) • pauli 0 + (P 1 : ℂ) • pauli 1 +
      (P 2 : ℂ) • pauli 2 + (P 3 : ℂ) • pauli 3) =
      !![(P 0 : ℂ) + (P 3 : ℂ), (P 1 : ℂ) - Complex.I * (P 2 : ℂ);
         (P 1 : ℂ) + Complex.I * (P 2 : ℂ), (P 0 : ℂ) - (P 3 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli, pauli0, pauli1, pauli2, pauli3] <;> ring
  rw [hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [firstCasimir_dispersion]
  push_cast
  calc
    ((P 0 : ℂ) + (P 3 : ℂ)) * ((P 0 : ℂ) - (P 3 : ℂ)) -
        ((P 1 : ℂ) - Complex.I * (P 2 : ℂ)) * ((P 1 : ℂ) + Complex.I * (P 2 : ℂ))
      = (P 0 : ℂ) ^ 2 - (P 3 : ℂ) ^ 2 - (P 1 : ℂ) ^ 2 +
          (Complex.I * Complex.I) * (P 2 : ℂ) ^ 2 := by ring
    _ = (P 0 : ℂ) ^ 2 - ((P 1 : ℂ) ^ 2 + (P 2 : ℂ) ^ 2 + (P 3 : ℂ) ^ 2) := by
          rw [Complex.I_mul_I]; ring

/-- Non-triviality witness for Casimir invariants: on `P = ![5, 3, 0, 0]` and `M = lorRot12`,
`firstCasimir P = 16 ≠ 0` and `secondCasimir P (lorentzBivectorOfSO13Matrix M) = -25 ≠ 0`. -/
theorem casimir_nontrivial_witness :
    let P : FourVector := ![5, 3, 0, 0]
    let M := lorentzBivectorOfSO13Matrix lorRot12
    firstCasimir P = 16 ∧ secondCasimir P M = -25 ∧
      pairDot (minkowskiLower P) (pauliLubanski P M) = 0 := by
  intro P M
  have h1 : firstCasimir P = 16 := by
    rw [firstCasimir_dispersion]
    simp [P]
    norm_num
  have h2 : secondCasimir P M = -25 := by
    simp [secondCasimir, pairDot, minkowskiLower, pauliLubanski, M,
      lorentzBivectorOfSO13Matrix, lorRot12, P]
    norm_num
  exact ⟨h1, h2, pauliLubanski_orthogonal P M⟩

end PoincareCasimirs

end InfoGeometry.Synthesis.FiveGradedPart2Invariants
