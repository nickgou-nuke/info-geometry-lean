/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.QuaternionCondensate
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Clifford.DiracPauliGamma
import InfoGeometry.Clifford.RealSpacetimeQuaternion
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic

noncomputable section

namespace InfoGeometry.Canonical.CartanInvolution

open Complex
open InfoGeometry.Canonical.QuaternionCondensate
open InfoGeometry.Clifford.DiracPauliGamma

/-!
# Quaternion Cartan Decomposition Witness

This file records the finite matrix-side Cartan/involution witness for the
quaternion condensate lane.

The intended reading is not a literal universal embedding theorem.  Instead,
the explicit `4x4` matrices witness the compact / noncompact split induced by
the Cartan involution, and the associated finite projection layer is the
matrix-side shadow of the `OP^3 = OP` decomposition story.

The file proves the quaternion basis relations, the finite matrix
projection witness, the universal real algebra equivalence
`cl02QuaternionEquiv : CliffordAlgebra Q02 ≃ₐ[ℝ] Quaternion ℝ` (`Cl(0,2) ≃ₐ[ℝ] ℍ`),
and the full complexified Dirac matrix equivalence
`cl13CDiracEquiv : CliffordAlgebra Q13C ≃ₐ[ℂ] DiracMatrix` (`Cl(1,3; ℂ) ≃ₐ[ℂ] M₄(ℂ)`),
alongside a bridge into `RealSpacetimeQuaternion.cl13QuaternionEquiv`.
-/

/-- The Dirac Gamma Matrices in 4x4 representation -/
abbrev DiracMatrix := Matrix (Fin 4) (Fin 4) ℂ

/-- Cartan Involution θ(X) on the Clifford Algebra.
    We define the involution via the time-like reflection γ⁰ X γ⁰.
    For spatial bivectors, this acts as the identity, extracting the 
    maximal compact subalgebra 𝔨. -/
def cartan_involution (gamma0 : DiracMatrix) (X : DiracMatrix) : DiracMatrix :=
  gamma0 * X * gamma0

/-- Matrix identity element used as the image of quaternion `1`. -/
abbrev embedOne : DiracMatrix := 1

 /-- Projection onto the compact subalgebra 𝔨. -/
def compact_projection (gamma0 X : DiracMatrix) : DiracMatrix :=
  (2 : ℂ)⁻¹ • (X + cartan_involution gamma0 X)

/-- Image of quaternion `i` as the spatial bivector `gamma1 * gamma2`. -/
def embedI : DiracMatrix := gamma1 * gamma2

/-- Image of quaternion `j` as the spatial bivector `gamma2 * gamma3`. -/
def embedJ : DiracMatrix := gamma2 * gamma3

/-- Image of quaternion `k` as the spatial bivector `gamma3 * gamma1`. -/
def embedK : DiracMatrix := gamma3 * gamma1

/-- Linear component map from the finite `H4` carrier into `4x4` complex matrices. -/
def embedH4 (q : H4) : DiracMatrix :=
  (q.re : ℂ) • embedOne +
    (q.imI : ℂ) • embedI +
      (q.imJ : ℂ) • embedJ +
        (q.imK : ℂ) • embedK

@[simp] theorem cartan_involution_i : cartan_involution gamma0 embedI = embedI := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [cartan_involution, embedI, gamma0, gamma1, gamma2, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem cartan_involution_j : cartan_involution gamma0 embedJ = embedJ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [cartan_involution, embedJ, gamma0, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem cartan_involution_k : cartan_involution gamma0 embedK = embedK := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [cartan_involution, embedK, gamma0, gamma1, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The boost generators (e.g. gamma0 * gamma1) are in the non-compact subspace 𝔭. -/
@[simp] theorem cartan_involution_boost : cartan_involution gamma0 (gamma0 * gamma1) = -(gamma0 * gamma1) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [cartan_involution, gamma0, gamma1, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedI_sq : embedI * embedI = -embedOne := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedI, embedOne, gamma1, gamma2, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedJ_sq : embedJ * embedJ = -embedOne := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedJ, embedOne, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedK_sq : embedK * embedK = -embedOne := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedK, embedOne, gamma1, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedI_mul_embedJ : embedI * embedJ = embedK := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedI, embedJ, embedK, gamma1, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedJ_mul_embedK : embedJ * embedK = embedI := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedI, embedJ, embedK, gamma1, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedK_mul_embedI : embedK * embedI = embedJ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedI, embedJ, embedK, gamma1, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedJ_mul_embedI : embedJ * embedI = -embedK := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedI, embedJ, embedK, gamma1, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedK_mul_embedJ : embedK * embedJ = -embedI := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedI, embedJ, embedK, gamma1, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedI_mul_embedK : embedI * embedK = -embedJ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedI, embedJ, embedK, gamma1, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_succ]

@[simp] theorem embedI_mul_embedJ_mul_embedK :
    (embedI * embedJ) * embedK = -embedOne := by
  rw [embedI_mul_embedJ, embedK_sq]

@[simp] theorem embedH4_one : embedH4 H4.one = embedOne := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedH4, embedOne, H4.one, embedI, embedJ, embedK]

@[simp] theorem embedH4_i : embedH4 H4.i = embedI := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedH4, H4.i, embedI, embedOne, embedJ, embedK]

@[simp] theorem embedH4_j : embedH4 H4.j = embedJ := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedH4, H4.j, embedJ, embedOne, embedI, embedK]

@[simp] theorem embedH4_k : embedH4 H4.k = embedK := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [embedH4, H4.k, embedK, embedOne, embedI, embedJ]

/-! ## Universal Algebra Equivalences: `Cl(0,2) ≃ₐ[ℝ] ℍ` and `Cl(1,3; ℂ) ≃ₐ[ℂ] M₄(ℂ)` -/

section UniversalCliffordEquivalences

/-- Definite-negative 2D real quadratic form defining `Cl(0, 2)`. -/
def Q02 : QuadraticForm ℝ (Fin 2 → ℝ) :=
  -(QuadraticMap.sq.comp (LinearMap.proj 0) + QuadraticMap.sq.comp (LinearMap.proj 1))

@[simp] theorem Q02_apply (v : Fin 2 → ℝ) : Q02 v = -(v 0 * v 0 + v 1 * v 1) := by
  simp [Q02, QuadraticMap.sq_apply]

/-- Embedding `ℝ² → ℍ` sending basis vectors to `i, j`. -/
def vec02ToQuaternion : (Fin 2 → ℝ) →ₗ[ℝ] Quaternion ℝ where
  toFun v := ⟨0, v 0, v 1, 0⟩
  map_add' u v := by ext <;> simp
  map_smul' r v := by ext <;> simp

theorem vec02ToQuaternion_sq (v : Fin 2 → ℝ) :
    vec02ToQuaternion v * vec02ToQuaternion v = algebraMap ℝ (Quaternion ℝ) (Q02 v) := by
  ext <;> simp [vec02ToQuaternion, Q02_apply] <;> ring

/-- Canonical real algebra homomorphism `Cl(0, 2) →ₐ[ℝ] ℍ`. -/
def cl02ToQuaternion : CliffordAlgebra Q02 →ₐ[ℝ] Quaternion ℝ :=
  CliffordAlgebra.lift Q02 ⟨vec02ToQuaternion, vec02ToQuaternion_sq⟩

/-- Basis generators of `Cl(0, 2)`. -/
def cl02E0 : CliffordAlgebra Q02 := CliffordAlgebra.ι Q02 ![1, 0]
def cl02E1 : CliffordAlgebra Q02 := CliffordAlgebra.ι Q02 ![0, 1]

@[simp] theorem cl02E0_sq : cl02E0 * cl02E0 = -1 := by
  dsimp [cl02E0]
  rw [CliffordAlgebra.ι_sq_scalar]
  simp [Q02_apply]

@[simp] theorem cl02E1_sq : cl02E1 * cl02E1 = -1 := by
  dsimp [cl02E1]
  rw [CliffordAlgebra.ι_sq_scalar]
  simp [Q02_apply]

theorem cl02E_anticomm : cl02E0 * cl02E1 + cl02E1 * cl02E0 = 0 := by
  dsimp [cl02E0, cl02E1]
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q02) ![1, 0] ![0, 1]
  have h0 : QuadraticMap.polar Q02 ![1, 0] ![0, 1] = 0 := by
    simp [QuadraticMap.polar, Q02_apply]
  simpa [h0] using h

theorem cl02E1_mul_cl02E0 : cl02E1 * cl02E0 = -(cl02E0 * cl02E1) :=
  eq_neg_of_add_eq_zero_right cl02E_anticomm

/-- Explicit linear map `ℍ → Cl(0, 2)`. -/
def quaternionToCl02Linear : Quaternion ℝ →ₗ[ℝ] CliffordAlgebra Q02 where
  toFun q := q.re • (1 : CliffordAlgebra Q02) + q.imI • cl02E0 + q.imJ • cl02E1 +
      q.imK • (cl02E0 * cl02E1)
  map_add' p q := by
    change (p.re + q.re) • (1 : CliffordAlgebra Q02) + (p.imI + q.imI) • cl02E0 +
        (p.imJ + q.imJ) • cl02E1 + (p.imK + q.imK) • (cl02E0 * cl02E1) =
      (p.re • 1 + p.imI • cl02E0 + p.imJ • cl02E1 + p.imK • (cl02E0 * cl02E1)) +
        (q.re • 1 + q.imI • cl02E0 + q.imJ • cl02E1 + q.imK • (cl02E0 * cl02E1))
    module
  map_smul' r q := by
    change (r * q.re) • (1 : CliffordAlgebra Q02) + (r * q.imI) • cl02E0 +
        (r * q.imJ) • cl02E1 + (r * q.imK) • (cl02E0 * cl02E1) =
      r • (q.re • 1 + q.imI • cl02E0 + q.imJ • cl02E1 + q.imK • (cl02E0 * cl02E1))
    module

/-- Explicit real algebra homomorphism `ℍ →ₐ[ℝ] Cl(0, 2)`. -/
def quaternionToCl02 : Quaternion ℝ →ₐ[ℝ] CliffordAlgebra Q02 :=
  AlgHom.ofLinearMap quaternionToCl02Linear
    (by
      change (1 : ℝ) • (1 : CliffordAlgebra Q02) + (0 : ℝ) • cl02E0 +
        (0 : ℝ) • cl02E1 + (0 : ℝ) • (cl02E0 * cl02E1) = 1
      simp)
    (fun p q => by
      simp only [quaternionToCl02Linear, LinearMap.coe_mk, AddHom.coe_mk,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      have h01_0 : (cl02E0 * cl02E1) * cl02E0 = cl02E1 := by
        calc (cl02E0 * cl02E1) * cl02E0 = cl02E0 * (cl02E1 * cl02E0) := mul_assoc _ _ _
          _ = cl02E0 * (-(cl02E0 * cl02E1)) := by rw [cl02E1_mul_cl02E0]
          _ = -((cl02E0 * cl02E0) * cl02E1) := by noncomm_ring
          _ = -(-1 * cl02E1) := by rw [cl02E0_sq]
          _ = cl02E1 := by noncomm_ring
      have h0_01 : cl02E0 * (cl02E0 * cl02E1) = -cl02E1 := by
        rw [← mul_assoc, cl02E0_sq, neg_one_mul]
      have h01_1 : (cl02E0 * cl02E1) * cl02E1 = -cl02E0 := by
        rw [mul_assoc, cl02E1_sq, mul_neg_one]
      have h1_01 : cl02E1 * (cl02E0 * cl02E1) = cl02E0 := by
        calc cl02E1 * (cl02E0 * cl02E1) = (cl02E1 * cl02E0) * cl02E1 := (mul_assoc _ _ _).symm
          _ = (-(cl02E0 * cl02E1)) * cl02E1 := by rw [cl02E1_mul_cl02E0]
          _ = -(cl02E0 * (cl02E1 * cl02E1)) := by noncomm_ring
          _ = -(cl02E0 * (-1)) := by rw [cl02E1_sq]
          _ = cl02E0 := by noncomm_ring
      have h01_01 : (cl02E0 * cl02E1) * (cl02E0 * cl02E1) = -1 := by
        calc (cl02E0 * cl02E1) * (cl02E0 * cl02E1)
            = ((cl02E0 * cl02E1) * cl02E0) * cl02E1 := (mul_assoc _ _ _).symm
          _ = cl02E1 * cl02E1 := by rw [h01_0]
          _ = -1 := cl02E1_sq
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        mul_one, one_mul, cl02E0_sq, cl02E1_sq, cl02E1_mul_cl02E0, h01_0, h0_01, h01_1, h1_01,
        h01_01]
      module)

theorem cl02ToQuaternion_quaternionToCl02 (q : Quaternion ℝ) :
    cl02ToQuaternion (quaternionToCl02 q) = q := by
  change cl02ToQuaternion (quaternionToCl02Linear q) = q
  simp only [quaternionToCl02Linear, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
    map_one, map_mul, cl02ToQuaternion, cl02E0, cl02E1, CliffordAlgebra.lift_ι_apply]
  ext <;> simp [vec02ToQuaternion]

theorem quaternionToCl02_cl02ToQuaternion (x : CliffordAlgebra Q02) :
    quaternionToCl02 (cl02ToQuaternion x) = x := by
  have hcomp : quaternionToCl02.comp cl02ToQuaternion = AlgHom.id ℝ (CliffordAlgebra Q02) := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    simp only [AlgHom.toLinearMap_apply, LinearMap.coe_comp, Function.comp_apply, AlgHom.coe_comp,
      AlgHom.coe_id, id_eq, cl02ToQuaternion, CliffordAlgebra.lift_ι_apply, quaternionToCl02,
      AlgHom.ofLinearMap_apply, quaternionToCl02Linear, LinearMap.coe_mk, AddHom.coe_mk,
      vec02ToQuaternion]
    conv_rhs => rw [hv, map_add, map_smul, map_smul]
    simp [cl02E0, cl02E1]
  exact AlgHom.congr_fun hcomp x

/-- **Universal Clifford--Quaternion Isomorphism**: `Cl(0, 2) ≃ₐ[ℝ] ℍ`. -/
def cl02QuaternionEquiv : CliffordAlgebra Q02 ≃ₐ[ℝ] Quaternion ℝ :=
  AlgEquiv.ofAlgHom cl02ToQuaternion quaternionToCl02
    (AlgHom.ext cl02ToQuaternion_quaternionToCl02)
    (AlgHom.ext quaternionToCl02_cl02ToQuaternion)

/-- Complex Minkowski quadratic form `t² - x² - y² - z²` defining `Cl(1, 3; ℂ)`. -/
def Q13C : QuadraticForm ℂ (Fin 4 → ℂ) :=
  QuadraticMap.sq.comp (LinearMap.proj 0) -
    (QuadraticMap.sq.comp (LinearMap.proj 1) +
     QuadraticMap.sq.comp (LinearMap.proj 2) +
     QuadraticMap.sq.comp (LinearMap.proj 3))

@[simp] theorem Q13C_apply (v : Fin 4 → ℂ) :
    Q13C v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 := by
  simp [Q13C, QuadraticMap.sq_apply]
  ring

/-- Complexified Dirac representation of `ℂ⁴` into `M₄(ℂ)`. -/
def diracVecMap : (Fin 4 → ℂ) →ₗ[ℂ] DiracMatrix where
  toFun v := v 0 • gamma0 + v 1 • gamma1 + v 2 • gamma2 + v 3 • gamma3
  map_add' u v := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

theorem diracVecMap_sq (v : Fin 4 → ℂ) :
    diracVecMap v * diracVecMap v = algebraMap ℂ DiracMatrix (Q13C v) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [diracVecMap, Q13C_apply, gamma0, gamma1, gamma2, gamma3,
      Matrix.mul_apply, Fin.sum_univ_succ, Algebra.algebraMap_eq_smul_one] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

/-- Canonical `ℂ`-algebra homomorphism `Cl(1, 3; ℂ) →ₐ[ℂ] M₄(ℂ)`. -/
def cl13CToDiracMatrix : CliffordAlgebra Q13C →ₐ[ℂ] DiracMatrix :=
  CliffordAlgebra.lift Q13C ⟨diracVecMap, diracVecMap_sq⟩

@[simp] theorem cl13CToDiracMatrix_iota (v : Fin 4 → ℂ) :
    cl13CToDiracMatrix (CliffordAlgebra.ι Q13C v) = diracVecMap v :=
  CliffordAlgebra.lift_ι_apply _ _ v

/-- Helper elements in `Cl(1, 3; ℂ)` generating every elementary matrix unit `E_{rc}` in `M₄(ℂ)`. -/
private def g0C : CliffordAlgebra Q13C := CliffordAlgebra.ι Q13C ![1, 0, 0, 0]
private def g1C : CliffordAlgebra Q13C := CliffordAlgebra.ι Q13C ![0, 1, 0, 0]
private def g2C : CliffordAlgebra Q13C := CliffordAlgebra.ι Q13C ![0, 0, 1, 0]
private def g3C : CliffordAlgebra Q13C := CliffordAlgebra.ι Q13C ![0, 0, 0, 1]

private theorem map_g0C : cl13CToDiracMatrix g0C = gamma0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [g0C, diracVecMap, gamma0]

private theorem map_g1C : cl13CToDiracMatrix g1C = gamma1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [g1C, diracVecMap, gamma1]

private theorem map_g2C : cl13CToDiracMatrix g2C = gamma2 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [g2C, diracVecMap, gamma2]

private theorem map_g3C : cl13CToDiracMatrix g3C = gamma3 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [g3C, diracVecMap, gamma3]

private def diagUnitCl (i : Fin 4) : CliffordAlgebra Q13C :=
  match i with
  | 0 => ((1 / 4 : ℂ) • (1 + g0C) * (1 + Complex.I • (g1C * g2C)))
  | 1 => ((1 / 4 : ℂ) • (1 + g0C) * (1 - Complex.I • (g1C * g2C)))
  | 2 => ((1 / 4 : ℂ) • (1 - g0C) * (1 + Complex.I • (g1C * g2C)))
  | 3 => ((1 / 4 : ℂ) • (1 - g0C) * (1 - Complex.I • (g1C * g2C)))

private def rowSwapCl : Fin 4 → CliffordAlgebra Q13C
  | 0 => 1
  | 1 => Complex.I • (g2C * g3C)
  | 2 => -g3C
  | 3 => Complex.I • g2C

private def colSwapCl : Fin 4 → CliffordAlgebra Q13C
  | 0 => 1
  | 1 => Complex.I • (g2C * g3C)
  | 2 => g3C
  | 3 => Complex.I • g2C

private def rowSwapMat : Fin 4 → DiracMatrix
  | 0 => 1
  | 1 => Complex.I • (gamma2 * gamma3)
  | 2 => -gamma3
  | 3 => Complex.I • gamma2

private def colSwapMat : Fin 4 → DiracMatrix
  | 0 => 1
  | 1 => Complex.I • (gamma2 * gamma3)
  | 2 => gamma3
  | 3 => Complex.I • gamma2

private theorem map_diagUnitCl_zero :
    cl13CToDiracMatrix (diagUnitCl 0) = Matrix.single 0 0 (1 : ℂ) := by
  dsimp [diagUnitCl]
  simp only [map_mul, map_smul, map_add, map_one, map_g0C, map_g1C, map_g2C]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [gamma0, gamma1, gamma2, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
      Matrix.single]; try norm_num)

private theorem map_rowSwapCl (r : Fin 4) :
    cl13CToDiracMatrix (rowSwapCl r) = rowSwapMat r := by
  fin_cases r <;>
    simp [rowSwapCl, rowSwapMat, map_g2C, map_g3C]

private theorem map_colSwapCl (c : Fin 4) :
    cl13CToDiracMatrix (colSwapCl c) = colSwapMat c := by
  fin_cases c <;>
    simp [colSwapCl, colSwapMat, map_g2C, map_g3C]

private def unitCl (r c : Fin 4) : CliffordAlgebra Q13C :=
  rowSwapCl r * diagUnitCl 0 * colSwapCl c

private theorem rowSwapMat_col0 (r : Fin 4) :
    (rowSwapMat r) * Matrix.single (0 : Fin 4) 0 1 = Matrix.single r 0 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [rowSwapMat, gamma2, gamma3, Matrix.one_apply, Matrix.single]

private theorem single_r0_colSwapMat (r c : Fin 4) :
    Matrix.single r (0 : Fin 4) (1 : ℂ) * colSwapMat c = Matrix.single r c 1 := by
  ext i j
  have hrow : (Matrix.single r (0 : Fin 4) (1 : ℂ) * colSwapMat c) i j =
      if r = i then colSwapMat c 0 j else 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [Matrix.single]
  rw [hrow]
  by_cases hri : r = i
  · subst hri
    fin_cases c <;> fin_cases j <;>
      simp [colSwapMat, gamma2, gamma3, Matrix.one_apply, Matrix.single]
  · simp [Matrix.single, hri]

private theorem cl13CToDiracMatrix_unitCl (r c : Fin 4) :
    cl13CToDiracMatrix (unitCl r c) = Matrix.single r c (1 : ℂ) := by
  rw [unitCl, map_mul, map_mul, map_rowSwapCl, map_diagUnitCl_zero, map_colSwapCl,
    rowSwapMat_col0, single_r0_colSwapMat]

theorem cl13CToDiracMatrix_surjective :
    Function.Surjective cl13CToDiracMatrix := by
  intro M
  refine ⟨∑ r : Fin 4, ∑ c : Fin 4, M r c • unitCl r c, ?_⟩
  simp only [map_sum, map_smul, cl13CToDiracMatrix_unitCl]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sum_apply, Matrix.single, Fin.sum_univ_four]

/-- Monomial basis spanning `Cl(1, 3; ℂ)` (size `2^4 = 16`). -/
private def cl13Monom (b : Fin 2 × Fin 2 × Fin 2 × Fin 2) : CliffordAlgebra Q13C :=
  (if b.1 = 1 then g0C else 1) *
  (if b.2.1 = 1 then g1C else 1) *
  (if b.2.2.1 = 1 then g2C else 1) *
  (if b.2.2.2 = 1 then g3C else 1)

private theorem g_sq_mem_scalar :
    g0C * g0C = 1 ∧ g1C * g1C = -1 ∧ g2C * g2C = -1 ∧ g3C * g3C = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [g0C, g1C, g2C, g3C, CliffordAlgebra.ι_sq_scalar, Q13C_apply]

private theorem g_anticomm :
    g1C * g0C = -(g0C * g1C) ∧
    g2C * g0C = -(g0C * g2C) ∧
    g3C * g0C = -(g0C * g3C) ∧
    g2C * g1C = -(g1C * g2C) ∧
    g3C * g1C = -(g1C * g3C) ∧
    g3C * g2C = -(g2C * g3C) := by
  have hpol : ∀ u v : Fin 4 → ℂ, QuadraticMap.polar Q13C u v = 0 →
      CliffordAlgebra.ι Q13C u * CliffordAlgebra.ι Q13C v +
        CliffordAlgebra.ι Q13C v * CliffordAlgebra.ι Q13C u = 0 := by
    intro u v hp
    have := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q13C) u v
    simpa [hp] using this
  refine ⟨eq_neg_of_add_eq_zero_left ?_, eq_neg_of_add_eq_zero_left ?_,
      eq_neg_of_add_eq_zero_left ?_, eq_neg_of_add_eq_zero_left ?_,
      eq_neg_of_add_eq_zero_left ?_, eq_neg_of_add_eq_zero_left ?_⟩
  · exact hpol ![0, 1, 0, 0] ![1, 0, 0, 0] (by simp [QuadraticMap.polar, Q13C_apply])
  · exact hpol ![0, 0, 1, 0] ![1, 0, 0, 0] (by simp [QuadraticMap.polar, Q13C_apply])
  · exact hpol ![0, 0, 0, 1] ![1, 0, 0, 0] (by simp [QuadraticMap.polar, Q13C_apply])
  · exact hpol ![0, 0, 1, 0] ![0, 1, 0, 0] (by simp [QuadraticMap.polar, Q13C_apply])
  · exact hpol ![0, 0, 0, 1] ![0, 1, 0, 0] (by simp [QuadraticMap.polar, Q13C_apply])
  · exact hpol ![0, 0, 0, 1] ![0, 0, 1, 0] (by simp [QuadraticMap.polar, Q13C_apply])

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private theorem cl13C_eq_span_monom :
    (⊤ : Submodule ℂ (CliffordAlgebra Q13C)) ≤ Submodule.span ℂ (Set.range cl13Monom) := by
  let S := Submodule.span ℂ (Set.range cl13Monom)
  have h1S : (1 : CliffordAlgebra Q13C) ∈ S :=
    Submodule.subset_span ⟨(0, 0, 0, 0), by simp [cl13Monom]⟩
  have hmem_monom_step0 : ∀ b : Fin 2 × Fin 2 × Fin 2 × Fin 2, g0C * cl13Monom b ∈ S := by
    rintro ⟨a0, a1, a2, a3⟩
    rcases fin2_cases a0 with rfl | rfl
    · exact Submodule.subset_span ⟨(1, a1, a2, a3), by simp [cl13Monom, mul_assoc]⟩
    · have heq : g0C * cl13Monom (1, a1, a2, a3) = cl13Monom (0, a1, a2, a3) := by
        simp only [cl13Monom, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, mul_assoc]
        rw [← mul_assoc g0C g0C, g_sq_mem_scalar.1, one_mul]
      rw [heq]
      exact Submodule.subset_span ⟨(0, a1, a2, a3), rfl⟩
  have hmem_monom_step1 : ∀ b : Fin 2 × Fin 2 × Fin 2 × Fin 2, g1C * cl13Monom b ∈ S := by
    rintro ⟨a0, a1, a2, a3⟩
    let tail := (if a2 = 1 then g2C else 1) * (if a3 = 1 then g3C else 1)
    rcases fin2_cases a0 with rfl | rfl <;>
      rcases fin2_cases a1 with rfl | rfl
    · exact Submodule.subset_span ⟨(0, 1, a2, a3), by simp [cl13Monom, mul_assoc]⟩
    · have heq : g1C * cl13Monom (0, 1, a2, a3) = -(cl13Monom (0, 0, a2, a3)) := by
        simp only [cl13Monom, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul, mul_assoc]
        rw [← mul_assoc g1C g1C, g_sq_mem_scalar.2.1, neg_one_mul]
      rw [heq]; exact S.neg_mem (Submodule.subset_span ⟨(0, 0, a2, a3), rfl⟩)
    · have heq : g1C * cl13Monom (1, 0, a2, a3) = -(cl13Monom (1, 1, a2, a3)) := by
        simp only [cl13Monom, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_assoc]
        rw [← mul_assoc g1C g0C, g_anticomm.1]
        noncomm_ring
      rw [heq]; exact S.neg_mem (Submodule.subset_span ⟨(1, 1, a2, a3), rfl⟩)
    · have heq : g1C * cl13Monom (1, 1, a2, a3) = cl13Monom (1, 0, a2, a3) := by
        have hm11 : cl13Monom (1, 1, a2, a3) = g0C * (g1C * tail) := by
          simp only [cl13Monom, tail, Fin.isValue, ↓reduceIte, mul_assoc]
        have hm10 : cl13Monom (1, 0, a2, a3) = g0C * tail := by
          simp only [cl13Monom, tail, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_assoc]
        rw [hm11, hm10]
        calc g1C * (g0C * (g1C * tail))
            = ((g1C * g0C) * g1C) * tail := by noncomm_ring
          _ = ((-(g0C * g1C)) * g1C) * tail := by rw [g_anticomm.1]
          _ = (-(g0C * (g1C * g1C))) * tail := by noncomm_ring
          _ = (-(g0C * (-1))) * tail := by rw [g_sq_mem_scalar.2.1]
          _ = g0C * tail := by noncomm_ring
      rw [heq]; exact Submodule.subset_span ⟨(1, 0, a2, a3), rfl⟩
  have hmem_monom_step2 : ∀ b : Fin 2 × Fin 2 × Fin 2 × Fin 2, g2C * cl13Monom b ∈ S := by
    rintro ⟨a0, a1, a2, a3⟩
    let p01 := (if a0 = 1 then g0C else 1) * (if a1 = 1 then g1C else 1)
    let p3 := if a3 = 1 then g3C else 1
    have hcomm01 : g2C * p01 = ((-1 : ℂ) ^ (a0.val + a1.val)) • (p01 * g2C) := by
      rcases fin2_cases a0 with rfl | rfl <;> rcases fin2_cases a1 with rfl | rfl
      · simp [p01]
      · simp [p01, g_anticomm.2.2.2.1]
      · simp [p01, g_anticomm.2.1]
      · have hexp : ((-1 : ℂ) ^ ((1 : Fin 2).val + (1 : Fin 2).val)) = 1 := by norm_num
        rw [hexp, one_smul]
        dsimp [p01]
        calc g2C * (g0C * g1C)
            = (g2C * g0C) * g1C := (mul_assoc _ _ _).symm
          _ = (-(g0C * g2C)) * g1C := by rw [g_anticomm.2.1]
          _ = -(g0C * (g2C * g1C)) := by noncomm_ring
          _ = -(g0C * (-(g1C * g2C))) := by rw [g_anticomm.2.2.2.1]
          _ = g0C * g1C * g2C := by noncomm_ring
    rcases fin2_cases a2 with rfl | rfl
    · have heq : g2C * cl13Monom (a0, a1, 0, a3) =
          ((-1 : ℂ) ^ (a0.val + a1.val)) • cl13Monom (a0, a1, 1, a3) := by
        change g2C * (p01 * 1 * p3) = ((-1 : ℂ) ^ (a0.val + a1.val)) • (p01 * g2C * p3)
        rw [mul_one, ← mul_assoc, hcomm01, Algebra.smul_mul_assoc]
      rw [heq]; exact S.smul_mem _ (Submodule.subset_span ⟨(a0, a1, 1, a3), rfl⟩)
    · have heq : g2C * cl13Monom (a0, a1, 1, a3) =
          (-((-1 : ℂ) ^ (a0.val + a1.val))) • cl13Monom (a0, a1, 0, a3) := by
        change g2C * (p01 * g2C * p3) = (-((-1 : ℂ) ^ (a0.val + a1.val))) • (p01 * 1 * p3)
        calc g2C * (p01 * g2C * p3)
            = ((g2C * p01) * g2C) * p3 := by noncomm_ring
          _ = ((((-1 : ℂ) ^ (a0.val + a1.val)) • (p01 * g2C)) * g2C) * p3 := by rw [hcomm01]
          _ = ((-1 : ℂ) ^ (a0.val + a1.val)) • (p01 * (g2C * g2C) * p3) := by
                simp only [Algebra.smul_mul_assoc, mul_assoc]
          _ = ((-1 : ℂ) ^ (a0.val + a1.val)) • (p01 * (-1) * p3) := by rw [g_sq_mem_scalar.2.2.1]
          _ = (-((-1 : ℂ) ^ (a0.val + a1.val))) • (p01 * 1 * p3) := by
                simp only [mul_neg_one, neg_mul, mul_one, smul_neg, neg_smul]
      rw [heq]; exact S.smul_mem _ (Submodule.subset_span ⟨(a0, a1, 0, a3), rfl⟩)
  have hmem_monom_step3 : ∀ b : Fin 2 × Fin 2 × Fin 2 × Fin 2, g3C * cl13Monom b ∈ S := by
    rintro ⟨a0, a1, a2, a3⟩
    let p012 := (if a0 = 1 then g0C else 1) * (if a1 = 1 then g1C else 1) *
      (if a2 = 1 then g2C else 1)
    have hcomm012 : g3C * p012 = ((-1 : ℂ) ^ (a0.val + a1.val + a2.val)) • (p012 * g3C) := by
      let p01 := (if a0 = 1 then g0C else 1) * (if a1 = 1 then g1C else 1)
      let p2 := if a2 = 1 then g2C else 1
      have hcomm01_g3 : g3C * p01 = ((-1 : ℂ) ^ (a0.val + a1.val)) • (p01 * g3C) := by
        rcases fin2_cases a0 with rfl | rfl <;> rcases fin2_cases a1 with rfl | rfl
        · simp [p01]
        · simp [p01, g_anticomm.2.2.2.2.1]
        · simp [p01, g_anticomm.2.2.1]
        · have hexp : ((-1 : ℂ) ^ ((1 : Fin 2).val + (1 : Fin 2).val)) = 1 := by norm_num
          rw [hexp, one_smul]
          dsimp [p01]
          calc g3C * (g0C * g1C)
              = (g3C * g0C) * g1C := (mul_assoc _ _ _).symm
            _ = (-(g0C * g3C)) * g1C := by rw [g_anticomm.2.2.1]
            _ = -(g0C * (g3C * g1C)) := by noncomm_ring
            _ = -(g0C * (-(g1C * g3C))) := by rw [g_anticomm.2.2.2.2.1]
            _ = g0C * g1C * g3C := by noncomm_ring
      have hcomm2_g3 : g3C * p2 = ((-1 : ℂ) ^ a2.val) • (p2 * g3C) := by
        rcases fin2_cases a2 with rfl | rfl
        · simp [p2]
        · simp [p2, g_anticomm.2.2.2.2.2]
      calc g3C * p012
          = (g3C * p01) * p2 := by simp only [p012, p01, p2, mul_assoc]
        _ = (((-1 : ℂ) ^ (a0.val + a1.val)) • (p01 * g3C)) * p2 := by rw [hcomm01_g3]
        _ = ((-1 : ℂ) ^ (a0.val + a1.val)) • (p01 * (g3C * p2)) := by
              simp only [Algebra.smul_mul_assoc, mul_assoc]
        _ = ((-1 : ℂ) ^ (a0.val + a1.val)) •
              (p01 * (((-1 : ℂ) ^ a2.val) • (p2 * g3C))) := by rw [hcomm2_g3]
        _ = ((-1 : ℂ) ^ (a0.val + a1.val + a2.val)) • (p012 * g3C) := by
              rw [Algebra.mul_smul_comm, smul_smul, ← pow_add]
              simp only [p012, p01, p2, mul_assoc]
    rcases fin2_cases a3 with rfl | rfl
    · have heq : g3C * cl13Monom (a0, a1, a2, 0) =
          ((-1 : ℂ) ^ (a0.val + a1.val + a2.val)) • cl13Monom (a0, a1, a2, 1) := by
        change g3C * (p012 * 1) = ((-1 : ℂ) ^ (a0.val + a1.val + a2.val)) • (p012 * g3C)
        rw [mul_one, hcomm012]
      rw [heq]; exact S.smul_mem _ (Submodule.subset_span ⟨(a0, a1, a2, 1), rfl⟩)
    · have heq : g3C * cl13Monom (a0, a1, a2, 1) =
          (-((-1 : ℂ) ^ (a0.val + a1.val + a2.val))) • cl13Monom (a0, a1, a2, 0) := by
        change g3C * (p012 * g3C) = (-((-1 : ℂ) ^ (a0.val + a1.val + a2.val))) • (p012 * 1)
        calc g3C * (p012 * g3C)
            = (g3C * p012) * g3C := (mul_assoc _ _ _).symm
          _ = (((-1 : ℂ) ^ (a0.val + a1.val + a2.val)) • (p012 * g3C)) * g3C := by rw [hcomm012]
          _ = ((-1 : ℂ) ^ (a0.val + a1.val + a2.val)) • (p012 * (g3C * g3C)) := by
                simp only [Algebra.smul_mul_assoc, mul_assoc]
          _ = ((-1 : ℂ) ^ (a0.val + a1.val + a2.val)) • (p012 * (-1)) := by rw [g_sq_mem_scalar.2.2.2]
          _ = (-((-1 : ℂ) ^ (a0.val + a1.val + a2.val))) • (p012 * 1) := by
                simp only [mul_neg_one, mul_one, smul_neg, neg_smul]
      rw [heq]; exact S.smul_mem _ (Submodule.subset_span ⟨(a0, a1, a2, 0), rfl⟩)
  have hmul_S : ∀ k : Fin 4, ∀ {y : CliffordAlgebra Q13C}, y ∈ S →
      (match k with | 0 => g0C | 1 => g1C | 2 => g2C | 3 => g3C) * y ∈ S := by
    intro k y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨b, rfl⟩
      fin_cases k
      · exact hmem_monom_step0 b
      · exact hmem_monom_step1 b
      · exact hmem_monom_step2 b
      · exact hmem_monom_step3 b
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact S.add_mem ih1 ih2
    | smul c _ _ ih => rw [Algebra.mul_smul_comm]; exact S.smul_mem c ih
  have hiota_S : ∀ (v : Fin 4 → ℂ) {y : CliffordAlgebra Q13C}, y ∈ S →
      CliffordAlgebra.ι Q13C v * y ∈ S := by
    intro v y hy
    have hv : v = v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] +
        v 2 • ![0, 0, 1, 0] + v 3 • ![0, 0, 0, 1] := by
      ext i; fin_cases i <;> simp
    have hiota_eq : CliffordAlgebra.ι Q13C v =
        v 0 • g0C + v 1 • g1C + v 2 • g2C + v 3 • g3C := by
      conv_lhs => rw [hv]
      simp only [map_add, map_smul, g0C, g1C, g2C, g3C]
    rw [hiota_eq, add_mul, add_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
    exact S.add_mem
      (S.add_mem (S.add_mem (S.smul_mem _ (hmul_S 0 hy)) (S.smul_mem _ (hmul_S 1 hy)))
        (S.smul_mem _ (hmul_S 2 hy)))
      (S.smul_mem _ (hmul_S 3 hy))
  intro x _
  have hall : ∀ x : CliffordAlgebra Q13C, ∀ y ∈ S, x * y ∈ S := by
    intro x
    induction x using CliffordAlgebra.induction with
    | algebraMap c =>
      intro y hy
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact S.smul_mem c hy
    | ι v =>
      intro y hy
      exact hiota_S v hy
    | mul a b ha hb =>
      intro y hy
      rw [mul_assoc]
      exact ha (b * y) (hb y hy)
    | add a b ha hb =>
      intro y hy
      rw [add_mul]
      exact S.add_mem (ha y hy) (hb y hy)
  simpa using hall x 1 h1S

private theorem cl13C_eq_top_span :
    Submodule.span ℂ (Set.range cl13Monom) = ⊤ :=
  eq_top_iff.mpr cl13C_eq_span_monom

theorem cl13CToDiracMatrix_bijective :
    Function.Bijective cl13CToDiracMatrix := by
  have htop_fg : (⊤ : Submodule ℂ (CliffordAlgebra Q13C)).FG := by
    rw [← cl13C_eq_top_span]
    exact ⟨(Set.finite_range cl13Monom).toFinset, by simp⟩
  have hfinite : Module.Finite ℂ (CliffordAlgebra Q13C) := Module.finite_def.mpr htop_fg
  have hle : Module.finrank ℂ (CliffordAlgebra Q13C) ≤ 16 := by
    calc Module.finrank ℂ (CliffordAlgebra Q13C)
        = Module.finrank ℂ (Submodule.span ℂ (Set.range cl13Monom)) := by
          rw [cl13C_eq_top_span, finrank_top]
      _ ≤ Fintype.card (Fin 2 × Fin 2 × Fin 2 × Fin 2) := finrank_range_le_card cl13Monom
      _ = 16 := by decide
  have hdm : Module.finrank ℂ DiracMatrix = 16 := by
    simp [DiracMatrix, Module.finrank_matrix]
  have hrank := LinearMap.finrank_range_add_finrank_ker cl13CToDiracMatrix.toLinearMap
  have hrange : Module.finrank ℂ (LinearMap.range cl13CToDiracMatrix.toLinearMap) = 16 := by
    rw [LinearMap.range_eq_top.mpr cl13CToDiracMatrix_surjective, finrank_top, hdm]
  have hker0 : Module.finrank ℂ (LinearMap.ker cl13CToDiracMatrix.toLinearMap) = 0 := by
    omega
  have hker : LinearMap.ker cl13CToDiracMatrix.toLinearMap = ⊥ :=
    Submodule.finrank_eq_zero.mp hker0
  exact ⟨LinearMap.ker_eq_bot.mp hker, cl13CToDiracMatrix_surjective⟩

/-- **Full Complexified Spacetime Clifford Equivalence**: `Cl(1, 3; ℂ) ≃ₐ[ℂ] M₄(ℂ)`. -/
def cl13CDiracEquiv : CliffordAlgebra Q13C ≃ₐ[ℂ] DiracMatrix :=
  AlgEquiv.ofBijective cl13CToDiracMatrix cl13CToDiracMatrix_bijective

/-- Re-export of the real `Cl(1, 3) ≃ M₂(ℍ)` equivalence owned by
`RealSpacetimeQuaternion`. This declaration does not assert a scalar-extension
comparison with the complex `Cl(1, 3; ℂ) ≃ M₄(ℂ)` equivalence above. -/
def realSpacetimeQuaternionBridge :
    HestenesCl14.Cl14 ≃ₐ[ℝ] InfoGeometry.Clifford.RealSpacetimeQuaternion.QuaternionMatrix :=
  InfoGeometry.Clifford.RealSpacetimeQuaternion.cl13QuaternionEquiv

end UniversalCliffordEquivalences

end InfoGeometry.Canonical.CartanInvolution
