/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Operator436.Peirce
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# AKNS curvature from actual derivatives

The coefficient J is an internal phase with J² = -1 in a commutative ring.
The formal jet calculation generalizes CubicNLSAKNSLaxPair. The analytic
statements identify its jets with ordinary derivatives at a specified point.
They give a local equivalence of residual equations and no existence claim.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.AKNS

section Algebra
variable {K : Type*} [CommRing K]

abbrev Mat2 := Matrix (Fin 2) (Fin 2) K

def raising : Mat2 (K := K) := !![0, 1; 0, 0]
def lowering : Mat2 (K := K) := !![0, 0; 1, 0]
def grading : Mat2 (K := K) := !![1, 0; 0, -1]

def cutProjector : Mat2 (K := K) := !![1, 0; 0, 0]

theorem cutProjector_idempotent :
    cutProjector (K := K) * cutProjector = cutProjector := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cutProjector]

/-- The two AKNS channels are the off-diagonal corners of the same cut. -/
theorem channels_are_corners :
    raising (K := K) ∈ Peirce.corner cutProjector true false ∧
      lowering (K := K) ∈ Peirce.corner cutProjector false true := by
  constructor
  all_goals
    change _ * _ = _ ∧ _ * _ = _
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Peirce.e, cutProjector, raising, lowering, Matrix.mul_apply, Fin.sum_univ_two]

theorem nilpotent_channels :
    raising (K := K) * raising = 0 ∧ lowering (K := K) * lowering = 0 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [raising, lowering, Matrix.mul_apply, Fin.sum_univ_two]

theorem channel_commutator :
    raising (K := K) * lowering - lowering * raising = grading := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [raising, lowering, grading]

theorem channels_noncommute [Nontrivial K] :
    raising (K := K) * lowering ≠ lowering * raising := by
  intro h
  have he := congrArg (fun A : Mat2 (K := K) => A 0 0) h
  simp [raising, lowering, Matrix.mul_apply, Fin.sum_univ_two] at he

def spatial (J spectral q r : K) : Mat2 (K := K) :=
  !![-J * spectral, q; r, J * spectral]

def temporal (J spectral q r qx rx : K) : Mat2 (K := K) :=
  !![-2 * J * spectral ^ 2 - J * q * r, 2 * spectral * q + J * qx;
    2 * spectral * r - J * rx, 2 * J * spectral ^ 2 + J * q * r]

def timeJet (qt rt : K) : Mat2 (K := K) := !![0, qt; rt, 0]

def spaceJet (J spectral q r qx rx qxx rxx : K) : Mat2 (K := K) :=
  !![-J * (qx * r + q * rx), 2 * spectral * qx + J * qxx;
    2 * spectral * rx - J * rxx, J * (qx * r + q * rx)]

def curvature (J spectral q r qx rx qt rt qxx rxx : K) : Mat2 (K := K) :=
  timeJet qt rt - spaceJet J spectral q r qx rx qxx rxx +
    (spatial J spectral q r * temporal J spectral q r qx rx -
      temporal J spectral q r qx rx * spatial J spectral q r)

def upperResidual (J q r qt qxx : K) : K := J * qt + qxx - 2 * q ^ 2 * r

def lowerResidual (J q r rt rxx : K) : K := -J * rt + rxx - 2 * r ^ 2 * q

theorem phase_cancel (J : K) (hJ : J ^ 2 = -1) (x : K) :
    J * x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    calc
      x = -J * (J * x) := by rw [← mul_assoc, neg_mul, ← pow_two, hJ]; simp
      _ = 0 := by rw [hx, mul_zero]
  · rintro rfl
    exact mul_zero _

/-- All four entries are computed, including the identically vanishing diagonal. -/
theorem curvature_residuals (J : K) (hJ : J ^ 2 = -1)
    (spectral q r qx rx qt rt qxx rxx : K) :
    curvature J spectral q r qx rx qt rt qxx rxx =
      !![0, -J * upperResidual J q r qt qxx;
        J * lowerResidual J q r rt rxx, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [curvature, timeJet, spaceJet, spatial, temporal, upperResidual, lowerResidual] <;> ring_nf
  all_goals rw [hJ]
  all_goals ring

theorem flat_iff_residuals (J : K) (hJ : J ^ 2 = -1)
    (spectral q r qx rx qt rt qxx rxx : K) :
    curvature J spectral q r qx rx qt rt qxx rxx = 0 ↔
      upperResidual J q r qt qxx = 0 ∧ lowerResidual J q r rt rxx = 0 := by
  rw [curvature_residuals J hJ]
  constructor
  · intro h
    have hu := congrArg (fun A : Mat2 (K := K) => A 0 1) h
    have hl := congrArg (fun A : Mat2 (K := K) => A 1 0) h
    constructor
    · exact (phase_cancel J hJ _).mp (by simpa using hu)
    · exact (phase_cancel J hJ _).mp (by simpa using hl)
  · rintro ⟨hu, hl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hu, hl]

/-- Vanishing of the lower channel and its jets leaves a linear upper equation. -/
theorem zero_lower_channel (J : K) (hJ : J ^ 2 = -1)
    (spectral q qx qt qxx : K) :
    curvature J spectral q 0 qx 0 qt 0 qxx 0 = 0 ↔ J * qt + qxx = 0 := by
  rw [flat_iff_residuals J hJ]
  simp [upperResidual, lowerResidual]

end Algebra

section Analysis

variable {K : Type*} [NormedCommRing K] [NormedAlgebra ℝ K]

local instance : NormedAddCommGroup (Mat2 (K := K)) :=
  inferInstanceAs (NormedAddCommGroup (Fin 2 → Fin 2 → K))

local instance : NormedSpace ℝ (Mat2 (K := K)) :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → K))

theorem matrix_derivative {a b c d : ℝ → K} {a' b' c' d' : K} {x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
    HasDerivAt (fun s => (!![a s, b s; c s, d s] : Mat2)) !![a', b'; c', d'] x := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hc
  · simpa using hd

theorem spatial_derivative (J spectral : K) {q r : ℝ → K} {qt rt : K} {t : ℝ}
    (hq : HasDerivAt q qt t) (hr : HasDerivAt r rt t) :
    HasDerivAt (fun s => spatial J spectral (q s) (r s)) (timeJet qt rt) t :=
  matrix_derivative (hasDerivAt_const _ _) hq hr (hasDerivAt_const _ _)

/-- The first-jet curves Q and R are supplied explicitly. Taking them to be
deriv q and deriv r gives the second spatial derivatives. -/
theorem temporal_derivative (J spectral : K) {q r Q R : ℝ → K} {qx rx qxx rxx : K} {x : ℝ}
    (hq : HasDerivAt q qx x) (hr : HasDerivAt r rx x)
    (hQ : HasDerivAt Q qxx x) (hR : HasDerivAt R rxx x) :
    HasDerivAt (fun s => temporal J spectral (q s) (r s) (Q s) (R s))
      (spaceJet J spectral (q x) (r x) qx rx qxx rxx) x := by
  apply matrix_derivative
  · have h := (hasDerivAt_const x (-2 * J * spectral ^ 2)).fun_sub
      ((hq.fun_mul hr).const_mul J)
    convert h using 1
    · funext s
      ring
    · simp
  · exact (hq.const_mul (2 * spectral)).add (hQ.const_mul J)
  · exact (hr.const_mul (2 * spectral)).sub (hR.const_mul J)
  · have h := (hasDerivAt_const x (2 * J * spectral ^ 2)).fun_add
      ((hq.fun_mul hr).const_mul J)
    convert h using 1
    · funext s
      ring
    · simp

/-- Curvature with both derivatives taken by mathlib's ordinary derivative. -/
def fieldCurvature (J spectral : K) (q r : ℝ → ℝ → K) (x t : ℝ) : Mat2 (K := K) :=
  deriv (fun s => spatial J spectral (q x s) (r x s)) t -
    deriv (fun s => temporal J spectral (q s t) (r s t)
      (deriv (fun y => q y t) s) (deriv (fun y => r y t) s)) x +
    (spatial J spectral (q x t) (r x t) *
        temporal J spectral (q x t) (r x t)
          (deriv (fun y => q y t) x) (deriv (fun y => r y t) x) -
      temporal J spectral (q x t) (r x t)
          (deriv (fun y => q y t) x) (deriv (fun y => r y t) x) *
        spatial J spectral (q x t) (r x t))

theorem field_flat_iff (J spectral : K) (hJ : J ^ 2 = -1)
    (q r : ℝ → ℝ → K) (x t : ℝ) (qx rx qt rt qxx rxx : K)
    (hqx : HasDerivAt (fun y => q y t) qx x)
    (hrx : HasDerivAt (fun y => r y t) rx x)
    (hqt : HasDerivAt (fun s => q x s) qt t)
    (hrt : HasDerivAt (fun s => r x s) rt t)
    (hqxx : HasDerivAt (deriv (fun y => q y t)) qxx x)
    (hrxx : HasDerivAt (deriv (fun y => r y t)) rxx x) :
    fieldCurvature J spectral q r x t = 0 ↔
      J * qt + qxx - 2 * q x t ^ 2 * r x t = 0 ∧
      -J * rt + rxx - 2 * r x t ^ 2 * q x t = 0 := by
  have hU : deriv (fun s => spatial J spectral (q x s) (r x s)) t =
      timeJet qt rt := (spatial_derivative J spectral hqt hrt).deriv
  have hV : deriv (fun s => temporal J spectral (q s t) (r s t)
      (deriv (fun y => q y t) s) (deriv (fun y => r y t) s)) x =
      spaceJet J spectral (q x t) (r x t) qx rx qxx rxx :=
    (temporal_derivative J spectral hqx hrx hqxx hrxx).deriv
  unfold fieldCurvature
  rw [hU, hV, hqx.deriv, hrx.deriv]
  exact flat_iff_residuals J hJ spectral (q x t) (r x t) qx rx qt rt qxx rxx

end Analysis

section Quotient

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]

/-- The projective wavefunction coordinate satisfies a local Riccati equation
where its denominator is nonzero. -/
theorem wavefunction_riccati (J spectral q r : K) {ψ₁ ψ₂ : ℝ → K} {x : ℝ}
    (h₁ : HasDerivAt ψ₁ (-J * spectral * ψ₁ x + q * ψ₂ x) x)
    (h₂ : HasDerivAt ψ₂ (r * ψ₁ x + J * spectral * ψ₂ x) x)
    (hu : ψ₁ x ≠ 0) :
    HasDerivAt (fun s => ψ₂ s / ψ₁ s)
      (r + 2 * J * spectral * (ψ₂ x / ψ₁ x) - q * (ψ₂ x / ψ₁ x) ^ 2) x := by
  apply (h₂.fun_div h₁ hu).congr_deriv
  field_simp [hu]
  ring

end Quotient

end InfoGeometry.Arithmetic.AKNS
