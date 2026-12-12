/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.TrafficCoordinates
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Real Modular Logarithm on Support and Zero-Logarithm Criterion

Defines `logModularMap P : supportSubmodule P →ₗ[ℝ] supportSubmodule P` in the
orthonormal Frobenius eigenbasis of `Δ_P|_{S_P}` and proves:

1. `logModularMap_eq_zero_iff_id`: `log Δ_P|_{S_P} = 0 ↔ Δ_P|_{S_P} = id`.
2. `supportedModularMap_eq_id_iff`: bridges `Δ_P|_{S_P} = id` as a linear map on
   `supportSubmodule P` with `∀ X ∈ S_P, Δ_P X = X`.
3. `rightGram_idem_iff_eigenvalues_zero_or_one` / `rightGram_idem_iff_spectrum_subset`:
   `R * R = R ↔ spectrum ℝ (Pᵀ * P) ⊆ {0, 1}`.
-/

namespace InfoGeometry.LLM.TrafficLogarithm

open scoped Matrix RealInnerProductSpace
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficCoordinates

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Real logarithm `log Δ_P|_{S_P}` constructed in the orthonormal eigenbasis
`supportedBasis P`, using the proved strict positivity `0 < supportedEigenvalues P k`. -/
noncomputable def logModularMap (P : Matrix I J ℝ) :
    supportSubmodule P →ₗ[ℝ] supportSubmodule P where
  toFun v := ∑ k, (Real.log (supportedEigenvalues P k) * (supportedBasis P).repr v k) •
    supportedBasis P k
  map_add' u v := by
    simp only [map_add, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
      smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm]

theorem logModularMap_apply_basis (P : Matrix I J ℝ)
    (k : Fin (Module.finrank ℝ (supportSubmodule P))) :
    logModularMap P (supportedBasis P k) =
      Real.log (supportedEigenvalues P k) • supportedBasis P k := by
  unfold logModularMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, OrthonormalBasis.repr_self,
    PiLp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp only [↓reduceIte, mul_one]
  · intro j _ hj
    simp only [hj, ↓reduceIte, mul_zero, zero_smul]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Zero-logarithm criterion on `S_P`: `log Δ_P|_{S_P} = 0 ↔ Δ_P|_{S_P} = id`. -/
theorem logModularMap_eq_zero_iff_id (P : Matrix I J ℝ) :
    logModularMap P = 0 ↔ supportedModularMap P = LinearMap.id := by
  constructor
  · intro hlog
    have heig : ∀ k, supportedEigenvalues P k = 1 := by
      intro k
      have hk := congrArg (fun f => f (supportedBasis P k)) hlog
      rw [LinearMap.zero_apply, logModularMap_apply_basis] at hk
      have hne : supportedBasis P k ≠ 0 := (supportedBasis P).orthonormal.ne_zero k
      have hlogk : Real.log (supportedEigenvalues P k) = 0 := (smul_eq_zero.mp hk).resolve_right hne
      have hpos : 0 < supportedEigenvalues P k := supportedEigenvalues_pos P k
      rcases Real.log_eq_zero.mp hlogk with h0 | h1 | hm1
      · exact (hpos.ne' h0).elim
      · exact h1
      · linarith [hpos, hm1]
    refine LinearMap.ext fun v => ?_
    have hv : ∑ k, (supportedBasis P).repr v k • supportedBasis P k = v :=
      (supportedBasis P).sum_repr v
    rw [LinearMap.id_apply]
    conv_lhs => rw [← hv]
    rw [map_sum]
    conv_rhs => rw [← hv]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, supportedModularMap_apply_basis, heig k, one_smul]
  · intro hid
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.zero_apply]
    have heig : ∀ k, supportedEigenvalues P k = 1 := by
      intro k
      have hk := congrArg (fun f => f (supportedBasis P k)) hid
      rw [supportedModularMap_apply_basis, LinearMap.id_apply] at hk
      have hsub : (supportedEigenvalues P k - 1) • supportedBasis P k = 0 := by
        rw [sub_smul, one_smul, hk, sub_self]
      have hne : supportedBasis P k ≠ 0 := (supportedBasis P).orthonormal.ne_zero k
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
    unfold logModularMap
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [heig k, Real.log_one, zero_mul, zero_smul]

/-- Bridge between `supportedModularMap P = id` on `supportSubmodule P` and matrix action
`Δ_P X = X` for all `X ∈ S_P`. -/
theorem supportedModularMap_eq_id_iff (P : Matrix I J ℝ) :
    supportedModularMap P = LinearMap.id ↔
      ∀ X : Matrix I J ℝ, InSupport P X → modularOp P (rightGramPinv P) X = X := by
  constructor
  · intro hid X hX
    have hv : toFrobVec X ∈ supportSubmodule P := by
      rw [mem_supportSubmodule_iff]
      simpa using hX
    have hact : toFrobVec.symm (modularEnd P (toFrobVec X)) = toFrobVec.symm (toFrobVec X) :=
      congrArg (fun x : supportSubmodule P => toFrobVec.symm x.1)
        (congrArg (fun f => f ⟨toFrobVec X, hv⟩) hid)
    exact hact
  · intro hact
    refine LinearMap.ext fun v => Subtype.ext ?_
    have hv : InSupport P (toFrobVec.symm v.1) := (mem_supportSubmodule_iff P v.1).mp v.2
    have hmod := hact (toFrobVec.symm v.1) hv
    change modularEnd P v.1 = v.1
    calc
      modularEnd P v.1
          = toFrobVec (modularOp P (rightGramPinv P) (toFrobVec.symm v.1)) := rfl
      _ = toFrobVec (toFrobVec.symm v.1) := by rw [hmod]
      _ = v.1 := toFrobVec.apply_symm_apply v.1

/-- Matrix-level zero-logarithm equivalence: `log Δ_P|_{S_P} = 0` iff `Δ_P X = X` on `S_P`. -/
theorem logModularMap_eq_zero_iff_modularOp_eq_id (P : Matrix I J ℝ) :
    logModularMap P = 0 ↔
      ∀ X : Matrix I J ℝ, InSupport P X → modularOp P (rightGramPinv P) X = X :=
  (logModularMap_eq_zero_iff_id P).trans (supportedModularMap_eq_id_iff P)

private theorem diag_sq_eq {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (hU : star U * U = 1) (μ : n → ℝ) :
    (U * Matrix.diagonal μ * star U) * (U * Matrix.diagonal μ * star U) =
      U * Matrix.diagonal μ * star U ↔ ∀ j, μ j = 0 ∨ μ j = 1 := by
  have hmul :
      (U * Matrix.diagonal μ * star U) * (U * Matrix.diagonal μ * star U) =
        U * Matrix.diagonal (fun j => μ j * μ j) * star U := by
    calc
      (U * Matrix.diagonal μ * star U) * (U * Matrix.diagonal μ * star U)
          = U * Matrix.diagonal μ * (star U * U) * Matrix.diagonal μ * star U := by
              simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal μ * Matrix.diagonal μ) * star U := by
            rw [hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => μ j * μ j) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
  rw [hmul]
  constructor
  · intro heq j
    have hconj :
        star U * (U * Matrix.diagonal (fun j => μ j * μ j) * star U) * U =
          star U * (U * Matrix.diagonal μ * star U) * U := by
      rw [heq]
    have hdiag : Matrix.diagonal (fun j => μ j * μ j) = Matrix.diagonal μ := by
      calc
        Matrix.diagonal (fun j => μ j * μ j)
            = (star U * U) * Matrix.diagonal (fun j => μ j * μ j) * (star U * U) := by
                rw [hU, Matrix.one_mul, Matrix.mul_one]
        _ = star U * (U * Matrix.diagonal (fun j => μ j * μ j) * star U) * U := by
              simp only [Matrix.mul_assoc]
        _ = star U * (U * Matrix.diagonal μ * star U) * U := hconj
        _ = (star U * U) * Matrix.diagonal μ * (star U * U) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal μ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    have hj : μ j * μ j = μ j := by
      simpa using congrArg (fun M : Matrix n n ℝ => M j j) hdiag
    have hfac : μ j * (μ j - 1) = 0 := by linarith [hj]
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · intro h
    refine congrArg (fun d => U * Matrix.diagonal d * star U) (funext fun j => ?_)
    rcases h j with hj | hj <;> simp [hj]

/-- Spectral `{0, 1}` characterization of `P * Pᵀ * P = P` via `spec(Pᵀ * P) ⊆ {0, 1}`. -/
theorem partialIsometry_iff_eigenvalues_zero_or_one (P : Matrix I J ℝ) :
    IsPartialIsometry P ↔
      ∀ j : J, (rightGram_isHermitian P).eigenvalues j = 0 ∨
        (rightGram_isHermitian P).eigenvalues j = 1 := by
  let hR := rightGram_isHermitian P
  let U : Matrix J J ℝ := (hR.eigenvectorUnitary : Matrix J J ℝ)
  have hspec : rightGram P = U * Matrix.diagonal hR.eigenvalues * star U := hR.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hR.eigenvectorUnitary
  rw [partialIsometry_iff_rightGram_idem]
  conv_lhs => rw [hspec]
  exact diag_sq_eq U hU hR.eigenvalues

/-- Real spectrum formulation: `P * Pᵀ * P = P ↔ spectrum ℝ (Pᵀ * P) ⊆ {0, 1}`. -/
theorem partialIsometry_iff_spectrum_subset (P : Matrix I J ℝ) :
    IsPartialIsometry P ↔ ∀ x ∈ spectrum ℝ (rightGram P), x = (0 : ℝ) ∨ x = 1 := by
  rw [partialIsometry_iff_eigenvalues_zero_or_one,
    (rightGram_isHermitian P).spectrum_real_eq_range_eigenvalues]
  constructor
  · rintro h x ⟨j, rfl⟩
    exact h j
  · intro h j
    exact h _ ⟨j, rfl⟩

end InfoGeometry.LLM.TrafficLogarithm
