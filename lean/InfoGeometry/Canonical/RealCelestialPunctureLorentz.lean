/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.RealPauliPfaffianKernel
set_option autoImplicit false

/-!
# Real celestial coordinates and the three puncture permutations

The coordinate order of the Lorentz carrier is `(t,x,y,z)`.  Its signed
interval is the existing real Pauli/Pfaffian interval.  The affine chart
`celestialLift u v` is a future null vector; `infinityRay` is the omitted
north-pole ray.  Thus the affine values `(0,0)`, `(1,0)`, and infinity give
the three marked directions.

The two real Lorentz matrices below implement `zeta -> 1/zeta` and
`zeta -> 1-zeta` in this chart, with the complex notation only describing
the pair of real coordinates.  Their actual real spinor lifts act by
congruence on the existing Pauli matrices.  The inversion lift is the
already-owned `realSigma1`.

Here a spinor lift means a real matrix acting by this Pauli congruence;
membership in a bundled `Spin(1,3)` group is not constructed.

The finite matrix relations are Coxeter relations for these puncture
automorphisms.  They do not assert loop monodromy, a new bundled group
representation, a sphere quotient, or a wave equation.
-/

noncomputable section

namespace InfoGeometry.Canonical.RealCelestialPunctureLorentz

open scoped Matrix
open InfoGeometry.Canonical.RealPauliPfaffianKernel
open InfoGeometry.Clifford.GullDoranPseudoscalarBridge

/-- A real homogeneous chart of future null rays, with north pole omitted. -/
def celestialLift (u v : ℝ) : Fin 4 → ℝ :=
  ![1 + u ^ 2 + v ^ 2, 2 * u, 2 * v, u ^ 2 + v ^ 2 - 1]

/-- The north-pole null ray omitted by the finite chart. -/
def infinityRay : Fin 4 → ℝ := ![1, 0, 0, 1]

theorem celestialLift_time_pos (u v : ℝ) : 0 < celestialLift u v 0 := by
  change 0 < 1 + u ^ 2 + v ^ 2
  positivity

theorem celestialLift_ne_zero (u v : ℝ) : celestialLift u v ≠ 0 := by
  intro h
  have ht : celestialLift u v 0 = 0 := congrFun h 0
  exact (ne_of_gt (celestialLift_time_pos u v)) ht

theorem celestialLift_intervalSq (u v : ℝ) :
    intervalSq (celestialLift u v 0) (celestialLift u v 1)
      (celestialLift u v 2) (celestialLift u v 3) = 0 := by
  simp [celestialLift, intervalSq]
  ring

theorem infinityRay_intervalSq :
    intervalSq (infinityRay 0) (infinityRay 1)
      (infinityRay 2) (infinityRay 3) = 0 := by
  norm_num [infinityRay, intervalSq]

/-- Nullness is the vanishing of the existing signed real Pfaffian. -/
theorem celestialLift_phasePauli_pfaffian (u v : ℝ) :
    matrixPfaffian4
      (phasePauli (celestialLift u v 0) (celestialLift u v 1)
        (celestialLift u v 2) (celestialLift u v 3)) = 0 := by
  rw [phasePauli_pfaffian, celestialLift_intervalSq]

/-- The real Pauli representative of each chart point is singular. -/
theorem celestialLift_pauli_det (u v : ℝ) :
    (pauli (celestialLift u v 0) (celestialLift u v 1)
      (celestialLift u v 2) (celestialLift u v 3)).det = 0 := by
  exact (pauli_det_eq_zero_iff _ _ _ _).2 (celestialLift_intervalSq u v)

/-- Lorentz lift of inversion of the affine puncture coordinate. -/
def inversionLorentz : Matrix4 :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

/-- Lorentz lift of exchange of the affine punctures zero and one. -/
def exchangeLorentz : Matrix4 :=
  !![3 / 2, -1, 0, -1 / 2;
     1, -1, 0, -1;
     0, 0, -1, 0;
     1 / 2, -1, 0, 1 / 2]

theorem inversionLorentz_mulVec (w : Fin 4 → ℝ) :
    inversionLorentz.mulVec w = ![w 0, w 1, -w 2, -w 3] := by
  funext i
  fin_cases i <;>
    simp [inversionLorentz, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem exchangeLorentz_mulVec (w : Fin 4 → ℝ) :
    exchangeLorentz.mulVec w =
      ![(3 / 2) * w 0 - w 1 - (1 / 2) * w 3,
        w 0 - w 1 - w 3,
        -w 2,
        (1 / 2) * w 0 - w 1 + (1 / 2) * w 3] := by
  funext i
  fin_cases i <;>
    simp [exchangeLorentz, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem inversionLorentz_intervalSq (w : Fin 4 → ℝ) :
    intervalSq (inversionLorentz.mulVec w 0) (inversionLorentz.mulVec w 1)
      (inversionLorentz.mulVec w 2) (inversionLorentz.mulVec w 3) =
        intervalSq (w 0) (w 1) (w 2) (w 3) := by
  rw [inversionLorentz_mulVec]
  simp [intervalSq]

theorem exchangeLorentz_intervalSq (w : Fin 4 → ℝ) :
    intervalSq (exchangeLorentz.mulVec w 0) (exchangeLorentz.mulVec w 1)
      (exchangeLorentz.mulVec w 2) (exchangeLorentz.mulVec w 3) =
        intervalSq (w 0) (w 1) (w 2) (w 3) := by
  rw [exchangeLorentz_mulVec]
  simp [intervalSq]
  ring

theorem inversionLorentz_sq : inversionLorentz * inversionLorentz = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inversionLorentz, Matrix.mul_apply, Fin.sum_univ_four]

theorem exchangeLorentz_sq : exchangeLorentz * exchangeLorentz = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exchangeLorentz, Matrix.mul_apply, Fin.sum_univ_four]

theorem lorentz_cycle_cube : (inversionLorentz * exchangeLorentz) ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inversionLorentz, exchangeLorentz, pow_succ,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- The puncture operators retain noncommutative multiplication. -/
theorem lorentz_generators_noncommute :
    inversionLorentz * exchangeLorentz ≠ exchangeLorentz * inversionLorentz := by
  intro h
  have h03 := congrArg (fun M : Matrix4 => M 0 3) h
  norm_num [inversionLorentz, exchangeLorentz, Matrix.mul_apply,
    Fin.sum_univ_four] at h03

/-- Real spinor lift of affine puncture exchange, in the existing Pauli basis. -/
def exchangeSpinor : Matrix4 :=
  !![-1, 0, 1, 0;
     0, -1, 0, 1;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem exchangeSpinor_sq : exchangeSpinor * exchangeSpinor = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [exchangeSpinor, Matrix.mul_apply, Fin.sum_univ_four]

/-- The central sign of the spinor lift disappears in the Lorentz action. -/
theorem spinor_cycle_cube : (realSigma1 * exchangeSpinor) ^ 3 = -(1 : Matrix4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [realSigma1, exchangeSpinor, pow_succ,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- Inversion acts on the existing real Pauli operator by actual congruence. -/
theorem inversionLorentz_pauli_congruence (w : Fin 4 → ℝ) :
    pauli (inversionLorentz.mulVec w 0) (inversionLorentz.mulVec w 1)
      (inversionLorentz.mulVec w 2) (inversionLorentz.mulVec w 3) =
        realSigma1 * pauli (w 0) (w 1) (w 2) (w 3) * realSigma1.transpose := by
  rw [inversionLorentz_mulVec]
  simp only [pauli_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realSigma1, Matrix.transpose_apply, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

/-- Exchange acts on the existing real Pauli operator by actual congruence. -/
theorem exchangeLorentz_pauli_congruence (w : Fin 4 → ℝ) :
    pauli (exchangeLorentz.mulVec w 0) (exchangeLorentz.mulVec w 1)
      (exchangeLorentz.mulVec w 2) (exchangeLorentz.mulVec w 3) =
        exchangeSpinor * pauli (w 0) (w 1) (w 2) (w 3) * exchangeSpinor.transpose := by
  rw [exchangeLorentz_mulVec]
  simp only [pauli_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exchangeSpinor, Matrix.transpose_apply, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

theorem exchangeLorentz_celestialLift (u v : ℝ) :
    exchangeLorentz.mulVec (celestialLift u v) = celestialLift (1 - u) (-v) := by
  rw [exchangeLorentz_mulVec]
  funext i
  fin_cases i <;> simp [celestialLift] <;> ring

/-- The inversion scale is the positive chart norm on the punctured locus. -/
theorem inversionLorentz_celestialLift (u v : ℝ) (h : u ^ 2 + v ^ 2 ≠ 0) :
    inversionLorentz.mulVec (celestialLift u v) =
      (u ^ 2 + v ^ 2) •
        celestialLift (u / (u ^ 2 + v ^ 2)) (-v / (u ^ 2 + v ^ 2)) := by
  rw [inversionLorentz_mulVec]
  funext i
  fin_cases i <;>
    simp [celestialLift, Pi.smul_apply, smul_eq_mul] <;>
    field_simp [h]
  all_goals ring

theorem inversionLorentz_zero :
    inversionLorentz.mulVec (celestialLift 0 0) = infinityRay := by
  rw [inversionLorentz_mulVec]
  funext i
  fin_cases i <;> norm_num [celestialLift, infinityRay]

theorem inversionLorentz_infinity :
    inversionLorentz.mulVec infinityRay = celestialLift 0 0 := by
  rw [inversionLorentz_mulVec]
  funext i
  fin_cases i <;> norm_num [celestialLift, infinityRay]

theorem inversionLorentz_one :
    inversionLorentz.mulVec (celestialLift 1 0) = celestialLift 1 0 := by
  rw [inversionLorentz_mulVec]
  funext i
  fin_cases i <;> norm_num [celestialLift]

theorem exchangeLorentz_zero :
    exchangeLorentz.mulVec (celestialLift 0 0) = celestialLift 1 0 := by
  simpa using exchangeLorentz_celestialLift (0 : ℝ) 0

theorem exchangeLorentz_one :
    exchangeLorentz.mulVec (celestialLift 1 0) = celestialLift 0 0 := by
  simpa using exchangeLorentz_celestialLift (1 : ℝ) 0

theorem exchangeLorentz_infinity : exchangeLorentz.mulVec infinityRay = infinityRay := by
  rw [exchangeLorentz_mulVec]
  funext i
  fin_cases i <;> norm_num [infinityRay]

end InfoGeometry.Canonical.RealCelestialPunctureLorentz

end
