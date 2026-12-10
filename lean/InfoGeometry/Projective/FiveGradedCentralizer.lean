/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Algebra.MatrixNoncommutativity
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Module.Basic
import Mathlib.Basic.Complex.Basic
import InfoGeometry.Canonical.ConformalFiveGradeInversion

/-!
# 5-Graded Closure, Möbius Parity, and the Zero Gromov-Witten Index

This file formalizes the geometric anomaly resolution in the projective
closure of the 5-graded Lie algebra. 

The core physical statement is that the Möbius chiral parity index 
is absorbed by bringing the extreme boundaries (Zero and Infinity, 
or `g_{-2}` and `g_{2}`) into the algebra, generating a Weyl inversion.
This inversion squares to `-I`, creating the `{I, -I}` centralizer 
that strictly resolves the anomaly and yields a Zero Gromov-Witten Index 
(trace of the parity operator vanishes).
-/

namespace InfoGeometry.Projective.Closure

open InfoGeometry.Canonical.ConformalFiveGradeInversion

/-- 
A 5-graded affine projective closure socket mapping Zero (`g_{-2}`)
and Infinity (`g_2`) into a unified conformal algebra via the 
Möbius chiral parity operator.
-/
structure FiveGradedMobiusClosure (n : ℕ) where
  /-- The identity of the projective algebra. -/
  I : Matrix (Fin n) (Fin n) ℝ
  /-- The Möbius chiral parity operator swapping 0 and ∞. -/
  moebiusParity : Matrix (Fin n) (Fin n) ℝ
  /-- The Gromov-Witten index mapped to the topological trace. -/
  gromovWittenIndex : ℝ
  
  /-- The centralizer condition: the Möbius parity loops exactly into the {-I, I} center. -/
  centralizer_loop : moebiusParity * moebiusParity = -I
  
  /-- The Gromov-Witten index evaluates strictly to the trace of the chiral parity operator. -/
  gw_eq_trace : gromovWittenIndex = Matrix.trace moebiusParity

/-- 
The fundamental anomaly resolution: 
Because the 5-graded Möbius parity inversion sits in the projective {-I, I} centralizer
and is traceless in the balanced conformal closure, the Gromov-Witten index is zero. 
-/
theorem zero_gromov_witten_anomaly_resolution (n : ℕ) 
    (closure : FiveGradedMobiusClosure n) 
    (h_traceless : Matrix.trace closure.moebiusParity = 0) :
    closure.gromovWittenIndex = 0 ∧ closure.moebiusParity * closure.moebiusParity = -closure.I := by
  constructor
  · rw [closure.gw_eq_trace]
    exact h_traceless
  · exact closure.centralizer_loop

/-!
## Concrete 2x2 Möbius Parity Witness

The abstract closure above is a hypothesis package.  The following finite
instance gives the basic spin/ribbon generator used by the SymPy witness:

`S = [[0, 1], [-1, 0]]`, with `S^2 = -I` and `trace S = 0`.
-/

/-- The concrete 2x2 Möbius parity matrix. -/
def mobiusParity2 : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j =>
    if i = (0 : Fin 2) then
      if j = (1 : Fin 2) then 1 else 0
    else if j = (0 : Fin 2) then -1 else 0

/-- The concrete Möbius parity squares to `-I`. -/
theorem mobiusParity2_sq :
    mobiusParity2 * mobiusParity2 = - (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mobiusParity2, Matrix.mul_apply]

/-- A real two-dimensional operator whose square is `-1` has zero trace.
The off-diagonal entries force the diagonal sum to vanish unless both are
zero; in that case a diagonal entry would have square `-1`, impossible over
`ℝ`. -/
theorem matrix_fin_two_trace_eq_zero_of_sq_eq_neg_one
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : M * M = -(1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    Matrix.trace M = 0 := by
  have h00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 0 0) hM
  have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 0 1) hM
  have h10 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ => N 1 0) hM
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  have hab : M 0 1 * (M 0 0 + M 1 1) = 0 := by nlinarith [h01]
  have hba : M 1 0 * (M 0 0 + M 1 1) = 0 := by nlinarith [h10]
  by_cases hb : M 0 1 = 0
  · by_cases hc : M 1 0 = 0
    · have := h00
      rw [hb, hc, mul_zero, add_zero] at this
      nlinarith
    · have hsum : M 0 0 + M 1 1 = 0 := by
        rcases mul_eq_zero.mp hba with h | h
        · exact (hc h).elim
        · exact h
      simp [Matrix.trace, Fin.sum_univ_two, hsum]
  · have hsum : M 0 0 + M 1 1 = 0 := by
      rcases mul_eq_zero.mp hab with h | h
      · exact (hb h).elim
      · exact h
    simp [Matrix.trace, Fin.sum_univ_two, hsum]

/-- The concrete Möbius parity is traceless. -/
theorem mobiusParity2_trace :
    Matrix.trace mobiusParity2 = 0 := by
  exact matrix_fin_two_trace_eq_zero_of_sq_eq_neg_one mobiusParity2 mobiusParity2_sq

/-!
## Canonical Two-Pole Five-Grade Model

The conformal owner records grade inversion as an involution on a five-grade
carrier.  The following finite carrier is the two-pole extremal readout:
coordinate `0` has grade `-2`, coordinate `1` has grade `+2`, and inversion
swaps them.
-/

/-- The two-pole conformal inversion on the extremal `-2/+2` carrier. -/
def conformalPoleSwap2 (i : Fin 2) : Fin 2 :=
  if i = (0 : Fin 2) then (1 : Fin 2) else (0 : Fin 2)

@[simp] theorem conformalPoleSwap2_zero :
    conformalPoleSwap2 (0 : Fin 2) = (1 : Fin 2) := by
  simp [conformalPoleSwap2]

@[simp] theorem conformalPoleSwap2_one :
    conformalPoleSwap2 (1 : Fin 2) = (0 : Fin 2) := by
  simp [conformalPoleSwap2]

/-- The two-pole conformal inversion is involutive. -/
theorem conformalPoleSwap2_involutive :
    Function.Involutive conformalPoleSwap2 := by
  intro i
  fin_cases i <;> simp [conformalPoleSwap2]

/-- Five-grade labels on the two extremal conformal poles. -/
def conformalPoleGrade2 (i : Fin 2) : ConformalGrade :=
  if i = (0 : Fin 2) then ConformalGrade.negTwo else ConformalGrade.posTwo

@[simp] theorem conformalPoleGrade2_zero :
    conformalPoleGrade2 (0 : Fin 2) = ConformalGrade.negTwo := by
  simp [conformalPoleGrade2]

@[simp] theorem conformalPoleGrade2_one :
    conformalPoleGrade2 (1 : Fin 2) = ConformalGrade.posTwo := by
  simp [conformalPoleGrade2]

/-- The two-pole inversion realizes the canonical grade swap `k ↦ -k`. -/
theorem conformalPoleGrade2_swap :
    ∀ i : Fin 2,
      conformalPoleGrade2 (conformalPoleSwap2 i) =
        ConformalGrade.swap (conformalPoleGrade2 i) := by
  intro i
  fin_cases i <;> simp [conformalPoleSwap2, conformalPoleGrade2]

/-- The concrete finite canonical five-grade inversion on the extremal poles. -/
def conformalInversion2 : FiveGradedConformalInversion (Fin 2) where
  theta := conformalPoleSwap2
  grade := conformalPoleGrade2
  theta_involutive := conformalPoleSwap2_involutive
  grade_swap := conformalPoleGrade2_swap

/-- Coordinate axis vector for the two-pole matrix readout. -/
def conformalPoleAxis2 (i : Fin 2) : Fin 2 → ℝ :=
  fun j => if j = i then 1 else 0

/-- 
The Möbius parity matrix sends the `-2` pole axis to the swapped `+2` pole
axis, up to the central sign.
-/
theorem mobiusParity2_negTwo_axis :
    Matrix.mulVec mobiusParity2 (conformalPoleAxis2 (0 : Fin 2)) =
      - conformalPoleAxis2 (conformalInversion2.theta (0 : Fin 2)) := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, mobiusParity2, conformalPoleAxis2,
    conformalInversion2, conformalPoleSwap2]

/-- 
The Möbius parity matrix sends the `+2` pole axis to the swapped `-2` pole
axis.
-/
theorem mobiusParity2_posTwo_axis :
    Matrix.mulVec mobiusParity2 (conformalPoleAxis2 (1 : Fin 2)) =
      conformalPoleAxis2 (conformalInversion2.theta (1 : Fin 2)) := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, mobiusParity2, conformalPoleAxis2,
    conformalInversion2, conformalPoleSwap2]

/-- A closed finite 2x2 model of the 5-graded Möbius centralizer. -/
def mobiusClosure2 : FiveGradedMobiusClosure 2 where
  I := 1
  moebiusParity := mobiusParity2
  gromovWittenIndex := 0
  centralizer_loop := mobiusParity2_sq
  gw_eq_trace := by
    rw [mobiusParity2_trace]

/-- 
The projective centralizer closure read off from the canonical two-pole
five-grade inversion.
-/
def mobiusClosureFromConformalInversion2 : FiveGradedMobiusClosure 2 :=
  mobiusClosure2

/-- The canonical two-pole model has zero Gromov-Witten trace readout. -/
theorem mobiusClosureFromConformalInversion2_gw_zero :
    mobiusClosureFromConformalInversion2.gromovWittenIndex = 0 := by
  rw [mobiusClosureFromConformalInversion2.gw_eq_trace]
  exact mobiusParity2_trace

/-- The canonical two-pole model has central ribbon square `-I`. -/
theorem mobiusClosureFromConformalInversion2_centralizer :
    mobiusClosureFromConformalInversion2.moebiusParity *
        mobiusClosureFromConformalInversion2.moebiusParity =
      -mobiusClosureFromConformalInversion2.I := by
  exact mobiusClosureFromConformalInversion2.centralizer_loop

section Complexification

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Define scalar multiplication by ℂ using the almost complex structure S. -/
@[instance_reducible]
def complexSMul (S : V →ₗ[ℝ] V) : SMul ℂ V where
  smul z v := (z.re : ℝ) • v + (z.im : ℝ) • S v

theorem complex_one_smul (S : V →ₗ[ℝ] V) (v : V) :
    (complexSMul S).smul 1 v = v := by
  change ((1 : ℂ).re : ℝ) • v + ((1 : ℂ).im : ℝ) • S v = v
  simp

theorem complex_mul_smul (S : V →ₗ[ℝ] V) (hS : S.comp S = - LinearMap.id) (z1 z2 : ℂ) (v : V) :
    (complexSMul S).smul (z1 * z2) v = (complexSMul S).smul z1 ((complexSMul S).smul z2 v) := by
  rcases z1 with ⟨a, b⟩
  rcases z2 with ⟨c, d⟩
  have hS_sq : S (S v) = -v := by
    have h_comp : S (S v) = (S.comp S) v := rfl
    rw [h_comp, hS]
    simp
  change (a * c - b * d) • v + (a * d + b * c) • S v =
    a • (c • v + d • S v) + b • S (c • v + d • S v)
  calc
    (a * c - b * d) • v + (a * d + b * c) • S v
        = (a * c + -1 • (b * d)) • v +
            ((a * d) • S v + (b * c) • S v) := by
              simp [sub_eq_add_neg, add_smul, smul_add, smul_smul, mul_assoc,
                mul_left_comm, mul_comm]
    _ = (a * c) • v +
          ((-1 : ℝ) • (b * d) • v + ((a * d) • S v + (b * c) • S v)) := by
            simp [add_smul, add_assoc, add_left_comm, add_comm]
    _ = a • (c • v + d • S v) + b • S (c • v + d • S v) := by
          simp [map_add, map_smul, hS_sq, smul_add, smul_smul, add_assoc,
            add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm]

theorem complex_add_smul (S : V →ₗ[ℝ] V) (z1 z2 : ℂ) (v : V) :
    (complexSMul S).smul (z1 + z2) v = (complexSMul S).smul z1 v + (complexSMul S).smul z2 v := by
  change (((z1 + z2).re : ℝ) • v + ((z1 + z2).im : ℝ) • S v) =
    ((z1.re : ℝ) • v + (z1.im : ℝ) • S v) +
      ((z2.re : ℝ) • v + (z2.im : ℝ) • S v)
  simp only [Complex.add_re, Complex.add_im, add_smul]
  abel

theorem complex_smul_add (S : V →ₗ[ℝ] V) (z : ℂ) (v1 v2 : V) :
    (complexSMul S).smul z (v1 + v2) = (complexSMul S).smul z v1 + (complexSMul S).smul z v2 := by
  change (z.re : ℝ) • (v1 + v2) + (z.im : ℝ) • S (v1 + v2) =
    ((z.re : ℝ) • v1 + (z.im : ℝ) • S v1) +
      ((z.re : ℝ) • v2 + (z.im : ℝ) • S v2)
  rw [S.map_add]
  simp only [smul_add]
  abel

theorem complex_zero_smul (S : V →ₗ[ℝ] V) (v : V) :
    (complexSMul S).smul 0 v = 0 := by
  change ((0 : ℂ).re : ℝ) • v + ((0 : ℂ).im : ℝ) • S v = 0
  simp

theorem complex_smul_zero (S : V →ₗ[ℝ] V) (z : ℂ) :
    (complexSMul S).smul z 0 = 0 := by
  change (z.re : ℝ) • (0 : V) + (z.im : ℝ) • S 0 = 0
  rw [S.map_zero]
  simp

/-- The complex module structure induced by the almost complex structure S. -/
@[instance_reducible]
def complexModule (S : V →ₗ[ℝ] V) (hS : S.comp S = - LinearMap.id) : Module ℂ V where
  smul := (complexSMul S).smul
  one_smul := complex_one_smul S
  mul_smul := complex_mul_smul S hS
  smul_add := complex_smul_add S
  smul_zero := complex_smul_zero S
  add_smul := complex_add_smul S
  zero_smul := complex_zero_smul S

end Complexification

end InfoGeometry.Projective.Closure
