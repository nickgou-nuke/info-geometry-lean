/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith

/-!
# Certified Static Response and Symplectic Index-2 Drazin Bridge

Formalizes finite-matrix static response in native Mathlib v4.36.0 and connects
it directly to `Index2Drazin` and
`SymplecticIndex2Drazin` in `InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin`:

1. **Gauge-Independent Static Response (`StaticResponse`):**
   - `source_orthogonal_kernel`, `response_gauge_invariant`, `response_unique`,
     `response_reciprocity`, `responseTensor_isSymm`, `projected_solution`,
     `projected_response_unique`, `response_error_identity`,
     `response_nonnegative`, `quadraticEnergy_completion`, and the exact
     minimum of the sourced quadratic energy.
2. **Drazin Core vs. Radical Source Compatibility:**
   - Connects `projected_solution` to `Index2Drazin.Pcore` and `Qrad`:
     a vector `b` is `Pcore`-compatible (`D.Qrad b = 0`) iff `D.Pcore b = b`,
     giving an exact core solution `D.M (D.MD b) = b`; conversely, any nonzero
     Goldstone vector `q ∈ ker M` (`D.Qrad q = q`, `q ≠ 0`) is annihilated by
     `D.MD`, so `D.M (D.MD q) ≠ q`.
No `sorry`, `admit`, `native_decide`, or custom axioms are used.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode

open Matrix
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin

section StaticResponse

variable {n : Type*} [Fintype n]

/-- A source-contracted static response `b ⬝ᵥ x`. Physical normalization is external. -/
def responseValue (b x : n → ℝ) : ℝ := b ⬝ᵥ x

/-- The residual `b - S *ᵥ x` of a proposed static response. -/
def residual (S : Matrix n n ℝ) (b x : n → ℝ) : n → ℝ := b - S *ᵥ x

/-- A consistent source is orthogonal to every exact zero vector of a symmetric Hessian. -/
theorem source_orthogonal_kernel {S : Matrix n n ℝ} (hS : S.IsSymm)
    {b x z : n → ℝ} (hx : S *ᵥ x = b) (hz : S *ᵥ z = 0) :
    b ⬝ᵥ z = 0 := by
  have h := hS.dotProduct_mulVec_comm (x := z) (y := x)
  simpa [hx, hz, dotProduct_comm] using h

/-- Adding a null vector does not change the contracted response observable. -/
theorem response_gauge_invariant {S : Matrix n n ℝ} (hS : S.IsSymm)
    {b x z : n → ℝ} (hx : S *ᵥ x = b) (hz : S *ᵥ z = 0) :
    responseValue b (x + z) = responseValue b x := by
  simp [responseValue, dotProduct_add, source_orthogonal_kernel hS hx hz]

/-- Any two exact solutions give the same scalar response. -/
theorem response_unique {S : Matrix n n ℝ} (hS : S.IsSymm)
    {b x y : n → ℝ} (hx : S *ᵥ x = b) (hy : S *ᵥ y = b) :
    responseValue b x = responseValue b y := by
  have h := hS.dotProduct_mulVec_comm (x := x) (y := y)
  simpa [responseValue, hx, hy, dotProduct_comm] using h

/-- Reciprocity for different sources of the same symmetric response problem. -/
theorem response_reciprocity {S : Matrix n n ℝ} (hS : S.IsSymm)
    {b c x y : n → ℝ} (hx : S *ᵥ x = b) (hy : S *ᵥ y = c) :
    responseValue b y = responseValue c x := by
  have h := hS.dotProduct_mulVec_comm (x := y) (y := x)
  simpa [responseValue, hx, hy, dotProduct_comm] using h

/-- A family of source-contracted solutions; no inverse is hidden in the definition. -/
def responseTensor {ι : Type*} (b x : ι → n → ℝ) : Matrix ι ι ℝ :=
  fun i j => responseValue (b i) (x j)

theorem responseTensor_isSymm {ι : Type*} {S : Matrix n n ℝ} (hS : S.IsSymm)
    {b x : ι → n → ℝ} (hx : ∀ i, S *ᵥ x i = b i) :
    (responseTensor b x).IsSymm := by
  ext i j
  exact response_reciprocity hS (hx j) (hx i)

/-- A verified active inverse and source compatibility give an exact solution. -/
theorem projected_solution {S G P : Matrix n n ℝ} {b : n → ℝ}
    (hSG : S * G = P) (hb : P *ᵥ b = b) :
    S *ᵥ (G *ᵥ b) = b := by
  rw [mulVec_mulVec, hSG, hb]

/-- The value delivered by any compatible certified inverse agrees with every
exact solution, regardless of null-space gauge. -/
theorem projected_response_unique {S G P : Matrix n n ℝ} (hS : S.IsSymm)
    {b x : n → ℝ} (hSG : S * G = P) (hb : P *ᵥ b = b)
    (hx : S *ᵥ x = b) : responseValue b (G *ᵥ b) = responseValue b x :=
  response_unique hS (projected_solution hSG hb) hx

theorem residual_zero_iff {S : Matrix n n ℝ} {b x : n → ℝ} :
    residual S b x = 0 ↔ S *ᵥ x = b := by
  simp only [residual, sub_eq_zero, eq_comm]

/-- Exact a posteriori identity: the observable error is the exact response
paired with the residual. -/
theorem response_error_identity {S : Matrix n n ℝ} (hS : S.IsSymm)
    {b x y : n → ℝ} (hx : S *ᵥ x = b) :
    responseValue b x - responseValue b y = x ⬝ᵥ residual S b y := by
  have h := hS.dotProduct_mulVec_comm (x := x) (y := y)
  simp only [hx] at h
  simp only [responseValue, residual, dotProduct_sub, h]
  rw [dotProduct_comm b x, dotProduct_comm b y]

/-- Positive semidefiniteness of the Hessian implies nonnegative consistent susceptibility. -/
theorem response_nonnegative {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {b x : n → ℝ} (hx : S *ᵥ x = b) : 0 ≤ responseValue b x := by
  have h := hS.dotProduct_mulVec_nonneg x
  simpa [responseValue, hx, dotProduct_comm] using h

/-- Quadratic energy with a source of amplitude `ω`. -/
def quadraticEnergy (S : Matrix n n ℝ) (b : n → ℝ) (ω : ℝ) (v : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v ⬝ᵥ (S *ᵥ v)) - ω * responseValue b v

/-- Completion of the square around the exact static response. -/
theorem quadraticEnergy_completion {S : Matrix n n ℝ} (hS : S.IsSymm)
    {b x : n → ℝ} (hx : S *ᵥ x = b) (ω : ℝ) (v : n → ℝ) :
    quadraticEnergy S b ω v + (ω ^ 2 / 2) * responseValue b x =
      (1 / 2 : ℝ) * ((v - ω • x) ⬝ᵥ (S *ᵥ (v - ω • x))) := by
  have hcross : x ⬝ᵥ (S *ᵥ v) = v ⬝ᵥ b := by
    simpa [hx] using hS.dotProduct_mulVec_comm (x := x) (y := v)
  simp only [quadraticEnergy, responseValue, mulVec_sub, mulVec_smul,
    hx, dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hcross]
  rw [dotProduct_comm b v, dotProduct_comm b x]
  have h12 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have hω : ω * (v ⬝ᵥ b) = (2 : ℝ) * (1 / 2 : ℝ) * (ω * (v ⬝ᵥ b)) := by rw [h12, one_mul]
  have hdiv2 : ω * ω / 2 = ω * (ω * (1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← one_div, mul_assoc]
  rw [pow_two, hdiv2]
  nth_rw 1 [hω]
  simp only [mul_sub, add_mul, two_mul, mul_assoc, mul_left_comm (1 / 2 : ℝ)]
  abel_nf

/-- A positive-semidefinite response Hessian bounds the sourced quadratic energy
below by the value determined by the exact static response. -/
theorem quadraticEnergy_lower_bound {S : Matrix n n ℝ} (hS : S.IsSymm)
    (hSpsd : S.PosSemidef) {b x : n → ℝ} (hx : S *ᵥ x = b)
    (ω : ℝ) (v : n → ℝ) :
    -((ω ^ 2 / 2) * responseValue b x) ≤ quadraticEnergy S b ω v := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) *
      ((v - ω • x) ⬝ᵥ (S *ᵥ (v - ω • x))) :=
    mul_nonneg (by norm_num) (hSpsd.dotProduct_mulVec_nonneg _)
  have hcomp := quadraticEnergy_completion hS hx ω v
  exact le_of_sub_nonneg (by rw [sub_neg_eq_add, hcomp]; exact hnonneg)

/-- The lower bound is attained at the scaled exact static response `ω • x`. -/
theorem quadraticEnergy_at_response {S : Matrix n n ℝ} (hS : S.IsSymm)
    {b x : n → ℝ} (hx : S *ᵥ x = b) (ω : ℝ) :
    quadraticEnergy S b ω (ω • x) = -((ω ^ 2 / 2) * responseValue b x) := by
  have h := quadraticEnergy_completion hS hx ω (ω • x)
  have hzero : ω • x - ω • x = (0 : n → ℝ) := sub_self _
  rw [hzero, Matrix.mulVec_zero, dotProduct_zero, mul_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The scaled exact static response globally minimizes the sourced quadratic
energy whenever the response Hessian is positive semidefinite. -/
theorem quadraticEnergy_minimal {S : Matrix n n ℝ} (hS : S.IsSymm)
    (hSpsd : S.PosSemidef) {b x : n → ℝ} (hx : S *ᵥ x = b)
    (ω : ℝ) (v : n → ℝ) :
    quadraticEnergy S b ω (ω • x) ≤ quadraticEnergy S b ω v := by
  rw [quadraticEnergy_at_response hS hx ω]
  exact quadraticEnergy_lower_bound hS hSpsd hx ω v

end StaticResponse

section DrazinCompatibility

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A vector `b` is core-compatible for `Index2Drazin` iff `D.Qrad b = 0`,
in which case `D.MD b` is an exact solution `D.M (D.MD b) = b`. -/
theorem drazin_core_solution_of_Qrad_eq_zero (D : Index2Drazin ℝ V) {b : V}
    (hb : D.Qrad b = 0) : D.M (D.MD b) = b := by
  have hsum : D.Pcore b + D.Qrad b = b := by
    have h := congrArg (fun f : V →ₗ[ℝ] V => f b) D.Pcore_add_Qrad
    simpa using h
  rw [hb, add_zero] at hsum
  simpa [Index2Drazin.Pcore, LinearMap.comp_apply] using hsum

/-- Any nonzero radical vector `q` (`D.Qrad q = q`, `q ≠ 0`) is annihilated by
`D.MD`, so `D.M (D.MD q) ≠ q`: the Drazin inverse cannot solve a radical source. -/
theorem drazin_MD_fails_on_nonzero_radical (D : Index2Drazin ℝ V) {q : V}
    (hq : D.Qrad q = q) (hq_ne : q ≠ 0) :
    D.M (D.MD q) ≠ q := by
  have hP : D.Pcore q = 0 := by
    have h := congrArg (fun f : V →ₗ[ℝ] V => f q) D.Pcore_comp_Qrad
    simpa [LinearMap.comp_apply, hq] using h
  have hM : D.M (D.MD q) = 0 := by
    simpa [Index2Drazin.Pcore, LinearMap.comp_apply] using hP
  rw [hM]
  exact hq_ne.symm

/-- A nonzero static zero mode `v` and solution of `H *ᵥ z = -(J *ᵥ v)`, with
`J * J = -1`, produce a strict length-two Goldstone/Thouless–Valatin chain for
`M = J * H`. Both vectors lie in `D.Qrad`, and the static source pairing agrees
with the alternating-form pairing. -/
theorem static_solution_to_drazin_chain {n : Type*} [Fintype n] [DecidableEq n]
    (D : SymplecticIndex2Drazin ℝ (n → ℝ))
    (J H : Matrix n n ℝ) (v z : n → ℝ)
    (hv : v ≠ 0)
    (hJ : J * J = -1)
    (hJt : J.transpose = -J)
    (hSv : H *ᵥ v = 0)
    (hSz : H *ᵥ z = -(J *ᵥ v))
    (hM : D.M = Matrix.mulVecLin (J * H))
    (hω : ∀ x y, D.ω x y = dotProduct x (J *ᵥ y)) :
    D.M v = 0 ∧ D.M z = v ∧ D.M z ≠ 0 ∧
      D.Qrad v = v ∧ D.Pcore v = 0 ∧
      D.Qrad z = z ∧ D.Pcore z = 0 ∧ D.Nrad z = v ∧
      responseValue (-(J *ᵥ v)) z = D.ω v z := by
  have hMv : D.M v = 0 := by
    rw [hM, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hSv, Matrix.mulVec_zero]
  have hMz : D.M z = v := by
    rw [hM, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hSz, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, hJ, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  obtain ⟨hQv, hPv, _⟩ := D.kernel_mode_is_radical v hMv
  obtain ⟨hQz, hPz, hNz, _⟩ := D.thoulessValatin_cranking_in_radical v z hMv hMz
  have hMz_ne : D.M z ≠ 0 := by rw [hMz]; exact hv
  have hpair : dotProduct (-(J *ᵥ v)) z = dotProduct v (J *ᵥ z) := by
    calc
      dotProduct (-(J *ᵥ v)) z = -(dotProduct (J *ᵥ v) z) := neg_dotProduct _ _
      _ = -(dotProduct v (J.transpose *ᵥ z)) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = -(dotProduct v ((-J) *ᵥ z)) := by rw [hJt]
      _ = -( -(dotProduct v (J *ᵥ z)) ) := by rw [Matrix.neg_mulVec, dotProduct_neg]
      _ = dotProduct v (J *ᵥ z) := neg_neg _
  exact ⟨hMv, hMz, hMz_ne, hQv, hPv, hQz, hPz, hNz,
    hpair.trans (hω v z).symm⟩

end DrazinCompatibility

end InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode
