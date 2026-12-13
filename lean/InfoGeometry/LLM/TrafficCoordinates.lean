/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.TrafficFactor
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Certified Spectral Inverse and Orthonormal Support Coordinates

Constructs internally via the real spectral theorem (`Matrix.IsHermitian.spectral_theorem`):

1. `rightGramPinv`: the certified spectral Moore–Penrose inverse `R⁺` of `R = Pᵀ * P`,
   together with `rightGramPinv_isMoorePenrose` (`IsMoorePenroseInverse R R⁺`) and
   commutativity `rightGram P * rightGramPinv P = rightGramPinv P * rightGram P`.
2. `modularOp_mem_support`: invariance of the Gram support `S_P = {L * Y * R}` under `Δ_P`.
3. `toFrobVec` & `supportSubmodule`: isometric identification of `(Matrix I J ℝ, frobInner)`
   with `EuclideanSpace ℝ (I × J)` and the finite-dimensional support subspace `S_P`.
4. `supportedModularMap`, `supportedBasis`, and `supportedEigenvalues`: orthonormal
   eigenbasis and strictly positive eigenvalues (`0 < supportedEigenvalues P k`) on `S_P`.
-/

namespace InfoGeometry.LLM.TrafficCoordinates

open scoped Matrix RealInnerProductSpace
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficFactor

section SpectralPseudoinverse

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

private theorem real_matrix_star_eq_transpose {n : Type*} (M : Matrix n n ℝ) :
    star M = Mᵀ :=
  Matrix.conjTranspose_eq_transpose_of_trivial M

private noncomputable def pinvOfHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.IsHermitian) : Matrix n n ℝ :=
  let U : Matrix n n ℝ := (hR.eigenvectorUnitary : Matrix n n ℝ)
  let μ := hR.eigenvalues
  U * Matrix.diagonal (fun j => if μ j = 0 then 0 else (μ j)⁻¹) * star U

/-- Spectral Moore–Penrose inverse `R⁺` built from `spectral_theorem` on `R = Pᵀ * P`. -/
noncomputable def rightGramPinv (P : Matrix I J ℝ) : Matrix J J ℝ :=
  pinvOfHermitian (rightGram_isHermitian P)

private theorem pinvOfHermitian_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.IsHermitian) :
    (pinvOfHermitian hR)ᵀ = pinvOfHermitian hR := by
  let U : Matrix n n ℝ := (hR.eigenvectorUnitary : Matrix n n ℝ)
  let D := Matrix.diagonal (fun j => if hR.eigenvalues j = 0 then 0 else (hR.eigenvalues j)⁻¹)
  change (U * D * star U)ᵀ = U * D * star U
  rw [← real_matrix_star_eq_transpose (U * D * star U), star_mul, star_mul, star_star]
  have hD : star D = D := by
    rw [real_matrix_star_eq_transpose]
    exact Matrix.diagonal_transpose _
  rw [hD, Matrix.mul_assoc]

/-- Over `ℝ`, unitary conjugation reduces to transpose conjugation, so `rightGramPinv` is symmetric. -/
theorem rightGramPinv_transpose (P : Matrix I J ℝ) :
    (rightGramPinv P)ᵀ = rightGramPinv P :=
  pinvOfHermitian_transpose (rightGram_isHermitian P)

private theorem diag_triple_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (hU : star U * U = 1) (a b c : n → ℝ) :
    (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U) *
        (U * Matrix.diagonal c * star U) =
      U * Matrix.diagonal (fun j => a j * b j * c j) * star U := by
  have h12 :
      (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U) =
        U * Matrix.diagonal (fun j => a j * b j) * star U := by
    calc
      (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U)
          = U * Matrix.diagonal a * (star U * U) * Matrix.diagonal b * star U := by
              simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal a * Matrix.diagonal b) * star U := by
            rw [hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => a j * b j) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
  calc
    ((U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U)) *
        (U * Matrix.diagonal c * star U)
        = (U * Matrix.diagonal (fun j => a j * b j) * star U) *
            (U * Matrix.diagonal c * star U) := by rw [h12]
    _ = U * Matrix.diagonal (fun j => a j * b j) * (star U * U) *
          Matrix.diagonal c * star U := by simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun j => a j * b j) * Matrix.diagonal c) * star U := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun j => a j * b j * c j) * star U := by
          rw [Matrix.diagonal_mul_diagonal]

private theorem diag_pair_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (hU : star U * U = 1) (a b : n → ℝ) :
    (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U) =
      U * Matrix.diagonal (fun j => a j * b j) * star U := by
  calc
    (U * Matrix.diagonal a * star U) * (U * Matrix.diagonal b * star U)
        = U * Matrix.diagonal a * (star U * U) * Matrix.diagonal b * star U := by
            simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal a * Matrix.diagonal b) * star U := by
          rw [hU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun j => a j * b j) * star U := by
          rw [Matrix.diagonal_mul_diagonal]

private theorem pinvOfHermitian_isMoorePenrose {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (hR : R.IsHermitian) :
    IsMoorePenroseInverse R (pinvOfHermitian hR) := by
  let U : Matrix n n ℝ := (hR.eigenvectorUnitary : Matrix n n ℝ)
  let μ := hR.eigenvalues
  let μinv : n → ℝ := fun j => if μ j = 0 then 0 else (μ j)⁻¹
  have hspec : R = U * Matrix.diagonal μ * star U := hR.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hR.eigenvectorUnitary
  have hRpinv : pinvOfHermitian hR = U * Matrix.diagonal μinv * star U := rfl
  have hRT : Rᵀ = R := by
    rw [← real_matrix_star_eq_transpose R]
    exact hR.eq
  refine IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_
  · rw [hRpinv, hspec, diag_triple_mul U hU μ μinv μ]
    refine congrArg (fun d => U * Matrix.diagonal d * star U) (funext fun j => ?_)
    by_cases hj : μ j = 0
    · simp [μinv, hj]
    · simp [μinv, hj]
  · rw [hRpinv, hspec, diag_triple_mul U hU μinv μ μinv]
    refine congrArg (fun d => U * Matrix.diagonal d * star U) (funext fun j => ?_)
    by_cases hj : μ j = 0
    · simp [μinv, hj]
    · simp [μinv, hj]
  · change star (R * pinvOfHermitian hR) = R * pinvOfHermitian hR
    rw [star_mul, real_matrix_star_eq_transpose (pinvOfHermitian hR), pinvOfHermitian_transpose hR,
      real_matrix_star_eq_transpose R, hRT]
    rw [hRpinv, hspec, diag_pair_mul U hU μinv μ, diag_pair_mul U hU μ μinv]
    exact congrArg (fun d => U * Matrix.diagonal d * star U)
      (funext fun j => mul_comm (μinv j) (μ j))
  · change star (pinvOfHermitian hR * R) = pinvOfHermitian hR * R
    rw [star_mul, real_matrix_star_eq_transpose (pinvOfHermitian hR), pinvOfHermitian_transpose hR,
      real_matrix_star_eq_transpose R, hRT]
    rw [hRpinv, hspec, diag_pair_mul U hU μ μinv, diag_pair_mul U hU μinv μ]
    exact congrArg (fun d => U * Matrix.diagonal d * star U)
      (funext fun j => mul_comm (μ j) (μinv j))

/-- Internal certification that `rightGramPinv P` satisfies all four Penrose equations. -/
theorem rightGramPinv_isMoorePenrose (P : Matrix I J ℝ) :
    IsMoorePenroseInverse (rightGram P) (rightGramPinv P) :=
  pinvOfHermitian_isMoorePenrose (rightGram P) (rightGram_isHermitian P)

private theorem mul_pinvOfHermitian_comm {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (hR : R.IsHermitian) :
    R * pinvOfHermitian hR = pinvOfHermitian hR * R := by
  let U : Matrix n n ℝ := (hR.eigenvectorUnitary : Matrix n n ℝ)
  let μ := hR.eigenvalues
  let μinv : n → ℝ := fun j => if μ j = 0 then 0 else (μ j)⁻¹
  have hspec : R = U * Matrix.diagonal μ * star U := hR.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hR.eigenvectorUnitary
  have hRpinv : pinvOfHermitian hR = U * Matrix.diagonal μinv * star U := rfl
  rw [hRpinv, hspec, diag_pair_mul U hU μ μinv, diag_pair_mul U hU μinv μ]
  exact congrArg (fun d => U * Matrix.diagonal d * star U)
    (funext fun j => mul_comm (μ j) (μinv j))

/-- For the spectral pseudoinverse, `R * R⁺ = R⁺ * R`. -/
theorem rightGram_mul_rightGramPinv_comm (P : Matrix I J ℝ) :
    rightGram P * rightGramPinv P = rightGramPinv P * rightGram P :=
  mul_pinvOfHermitian_comm (rightGram P) (rightGram_isHermitian P)

private theorem mul_pinvOfHermitian_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (hR : R.IsHermitian) :
    R * pinvOfHermitian hR =
      (hR.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun j => if hR.eigenvalues j = 0 then 0 else 1) *
        star (hR.eigenvectorUnitary : Matrix n n ℝ) := by
  let U : Matrix n n ℝ := (hR.eigenvectorUnitary : Matrix n n ℝ)
  let μ := hR.eigenvalues
  let μinv : n → ℝ := fun j => if μ j = 0 then 0 else (μ j)⁻¹
  have hspec : R = U * Matrix.diagonal μ * star U := hR.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hR.eigenvectorUnitary
  have hRpinv : pinvOfHermitian hR = U * Matrix.diagonal μinv * star U := rfl
  conv_lhs => rw [hRpinv, hspec]
  rw [diag_pair_mul U hU μ μinv]
  refine congrArg (fun d => U * Matrix.diagonal d * star U) (funext fun j => ?_)
  by_cases hj : μ j = 0
  · simp [μinv, μ, hj]
  · simp [μinv, μ, hj]

/-- The spectral support projector `E = R * R⁺` in the eigenvector basis of `R`. -/
theorem rightProj_spectral (P : Matrix I J ℝ) :
    rightGram P * rightGramPinv P =
      ((rightGram_isHermitian P).eigenvectorUnitary : Matrix J J ℝ) *
        Matrix.diagonal (fun j => if (rightGram_isHermitian P).eigenvalues j = 0 then 0 else 1) *
        star ((rightGram_isHermitian P).eigenvectorUnitary : Matrix J J ℝ) :=
  mul_pinvOfHermitian_spectral (rightGram P) (rightGram_isHermitian P)

/-- The support subspace `S_P = {L * Y * R}` is invariant under `Δ_P` when using `rightGramPinv P`. -/
theorem modularOp_mem_support (P : Matrix I J ℝ) {X : Matrix I J ℝ} (hX : InSupport P X) :
    InSupport P (modularOp P (rightGramPinv P) X) := by
  rcases hX with ⟨Y, rfl⟩
  refine ⟨leftGram P * Y * rightGramPinv P, ?_⟩
  unfold modularOp
  calc
    leftGram P * (leftGram P * Y * rightGramPinv P) * rightGram P
        = leftGram P * (leftGram P * Y) * (rightGramPinv P * rightGram P) := by
            simp only [Matrix.mul_assoc]
    _ = leftGram P * (leftGram P * Y) * (rightGram P * rightGramPinv P) := by
          rw [rightGram_mul_rightGramPinv_comm]
    _ = leftGram P * (leftGram P * Y * rightGram P) * rightGramPinv P := by
          simp only [Matrix.mul_assoc]

end SpectralPseudoinverse

section OrthonormalSupportCoordinates

/-- Linear equivalence identifying `Matrix I J ℝ` with `EuclideanSpace ℝ (I × J)`. -/
def toFrobVec {I J : Type*} : Matrix I J ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (I × J) where
  toFun A := WithLp.toLp 2 (fun p => A p.1 p.2)
  map_add' A B := by ext p; simp
  map_smul' c A := by ext p; simp
  invFun v i j := v (i, j)
  left_inv A := by ext i j; rfl
  right_inv v := by ext p; rfl

@[simp]
theorem toFrobVec_apply {I J : Type*} (A : Matrix I J ℝ) (p : I × J) :
    toFrobVec A p = A p.1 p.2 := rfl

@[simp]
theorem toFrobVec_symm_apply {I J : Type*} (v : EuclideanSpace ℝ (I × J)) (i : I) (j : J) :
    toFrobVec.symm v i j = v (i, j) := rfl

/-- The Euclidean inner product on `toFrobVec` equals `frobInner`. -/
theorem inner_toFrobVec {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    inner ℝ (toFrobVec A) (toFrobVec B) = frobInner A B := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, toFrobVec_apply, mul_comm (B i j) (A i j)]

/-- Linear map sending `Y ↦ L * Y * R` in `EuclideanSpace ℝ (I × J)`. -/
def supportProjMap {I J : Type*} [Fintype I] [Fintype J] (P : Matrix I J ℝ) :
    EuclideanSpace ℝ (I × J) →ₗ[ℝ] EuclideanSpace ℝ (I × J) where
  toFun v := toFrobVec (leftGram P * toFrobVec.symm v * rightGram P)
  map_add' u v := by
    simp only [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c v := by
    simp only [RingHom.id_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- The operator support subspace `S_P` inside `EuclideanSpace ℝ (I × J)`. -/
def supportSubmodule {I J : Type*} [Fintype I] [Fintype J] (P : Matrix I J ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (I × J)) :=
  LinearMap.range (supportProjMap P)

theorem mem_supportSubmodule_iff {I J : Type*} [Fintype I] [Fintype J]
    (P : Matrix I J ℝ) (v : EuclideanSpace ℝ (I × J)) :
    v ∈ supportSubmodule P ↔ InSupport P (toFrobVec.symm v) := by
  unfold supportSubmodule InSupport
  simp only [LinearMap.mem_range, supportProjMap, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨toFrobVec.symm w, ?_⟩
    exact congrArg toFrobVec.symm hw
  · rintro ⟨Y, hY⟩
    refine ⟨toFrobVec Y, ?_⟩
    apply toFrobVec.symm.injective
    simpa [toFrobVec.symm_apply_apply] using hY

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Linear endomorphism `Δ_P` on `EuclideanSpace ℝ (I × J)`. -/
noncomputable def modularEnd (P : Matrix I J ℝ) :
    EuclideanSpace ℝ (I × J) →ₗ[ℝ] EuclideanSpace ℝ (I × J) where
  toFun v := toFrobVec (modularOp P (rightGramPinv P) (toFrobVec.symm v))
  map_add' u v := by
    simp only [modularOp, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c v := by
    simp only [modularOp, RingHom.id_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem modularEnd_isSymmetric (P : Matrix I J ℝ) : (modularEnd P).IsSymmetric := by
  intro u v
  change inner ℝ (toFrobVec (modularOp P (rightGramPinv P) (toFrobVec.symm u))) v =
    inner ℝ u (toFrobVec (modularOp P (rightGramPinv P) (toFrobVec.symm v)))
  conv_lhs => rhs; rw [← toFrobVec.apply_symm_apply v]
  conv_rhs => lhs; rw [← toFrobVec.apply_symm_apply u]
  rw [inner_toFrobVec, inner_toFrobVec]
  exact modularOp_frobInner_symm P (rightGramPinv P) (rightGramPinv_isMoorePenrose P) _ _

/-- Restriction of `Δ_P` as a linear endomorphism of `supportSubmodule P`. -/
noncomputable def supportedModularMap (P : Matrix I J ℝ) :
    supportSubmodule P →ₗ[ℝ] supportSubmodule P :=
  LinearMap.restrict (modularEnd P) fun v hv => by
    rw [mem_supportSubmodule_iff] at hv ⊢
    change InSupport P (modularOp P (rightGramPinv P) (toFrobVec.symm v))
    exact modularOp_mem_support P hv

theorem supportedModularMap_isSymmetric (P : Matrix I J ℝ) :
    (supportedModularMap P).IsSymmetric := by
  intro x y
  simpa [supportedModularMap] using modularEnd_isSymmetric P x.1 y.1

/-- Strict positivity of `supportedModularMap P` on nonzero vectors of `supportSubmodule P`. -/
theorem supportedModularMap_inner_pos (P : Matrix I J ℝ)
    {x : supportSubmodule P} (hx : x ≠ 0) :
    0 < inner ℝ x (supportedModularMap P x) := by
  have hx_mem : InSupport P (toFrobVec.symm x.1) :=
    (mem_supportSubmodule_iff P x.1).mp x.2
  have hx_ne : toFrobVec.symm x.1 ≠ 0 := by
    intro h0
    apply hx
    apply Subtype.ext
    exact toFrobVec.symm.injective (by simpa using h0)
  have hinner :
      inner ℝ x (supportedModularMap P x) =
        frobInner (toFrobVec.symm x.1)
          (modularOp P (rightGramPinv P) (toFrobVec.symm x.1)) := by
    change inner ℝ x.1 (toFrobVec (modularOp P (rightGramPinv P) (toFrobVec.symm x.1))) = _
    conv_lhs => lhs; rw [← toFrobVec.apply_symm_apply x.1]
    exact inner_toFrobVec _ _
  rw [hinner]
  exact frobInner_modularOp_self_pos P (rightGramPinv P) (rightGramPinv_isMoorePenrose P)
    hx_mem hx_ne

/-- Orthonormal eigenbasis of `Δ_P` on the Frobenius support subspace `S_P`. -/
noncomputable def supportedBasis (P : Matrix I J ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (supportSubmodule P))) ℝ (supportSubmodule P) :=
  (supportedModularMap_isSymmetric P).eigenvectorBasis rfl

/-- Eigenvalues of `Δ_P|_{S_P}` in Frobenius-orthonormal support coordinates. -/
noncomputable def supportedEigenvalues (P : Matrix I J ℝ) :
    Fin (Module.finrank ℝ (supportSubmodule P)) → ℝ :=
  (supportedModularMap_isSymmetric P).eigenvalues rfl

theorem supportedModularMap_apply_basis (P : Matrix I J ℝ)
    (k : Fin (Module.finrank ℝ (supportSubmodule P))) :
    supportedModularMap P (supportedBasis P k) =
      supportedEigenvalues P k • supportedBasis P k :=
  (supportedModularMap_isSymmetric P).apply_eigenvectorBasis rfl k

/-- Every eigenvalue of `Δ_P|_{S_P}` is strictly positive. -/
theorem supportedEigenvalues_pos (P : Matrix I J ℝ)
    (k : Fin (Module.finrank ℝ (supportSubmodule P))) :
    0 < supportedEigenvalues P k := by
  have hb_ne : supportedBasis P k ≠ 0 :=
    (supportedBasis P).orthonormal.ne_zero k
  have hpos := supportedModularMap_inner_pos P hb_ne
  have heq :
      inner ℝ (supportedBasis P k) (supportedModularMap P (supportedBasis P k)) =
        supportedEigenvalues P k := by
    rw [supportedModularMap_apply_basis]
    change inner ℝ (supportedBasis P k : EuclideanSpace ℝ (I × J))
        (supportedEigenvalues P k • (supportedBasis P k : EuclideanSpace ℝ (I × J))) =
      supportedEigenvalues P k
    rw [real_inner_smul_right]
    have hnorm : inner ℝ (supportedBasis P k) (supportedBasis P k) = 1 := by
      rw [real_inner_self_eq_norm_mul_norm, (supportedBasis P).orthonormal.1 k, mul_one]
    change supportedEigenvalues P k * inner ℝ (supportedBasis P k) (supportedBasis P k) = _
    rw [hnorm, mul_one]
  rwa [heq] at hpos

end OrthonormalSupportCoordinates

end InfoGeometry.LLM.TrafficCoordinates
