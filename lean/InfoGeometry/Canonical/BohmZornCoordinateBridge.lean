/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Physics.MadelungZornFisherReadout
import InfoGeometry.Canonical.DualPotentialCurrentCompatibility

/-!
# Bohm–Zorn Coordinate Bridge, Gauge Obstruction, and Momentum Force Commutator

Connects the split-octonion Madelung package (`MadelungZornFisherReadout.toZornPotential`)
to the ordered `NCZorn` wave calculus (`DualPotentialCurrentCompatibility`), proving:

1. **Explicit coordinate bridge:** maps `toZornPotential S Q A p` to `NCZorn ℝ`
   with `φ_e = S + Q`, `A_e = A - p`, `φ_m = S - Q`, `C = A + p`, preserving the
   split quadratic determinant `S² - Q² - ‖A‖² + ‖p‖²`.
2. **Actual diagonal action of `zornD` on `Z(S, Q, A, p)`:**
   `(zornD D (madelungZornToNC S Q A p)).b = ∂_t(S - Q) + div(A + p)` (not bare `Q`).
3. **Gauge-invariance obstruction for `F_b = Q[ρ]`:**
   under magnetic gauge shifts `(φ_m, C) ↦ (φ_m - ∂_t Λ_m, C + ∇Λ_m)`, `F_b` shifts
   by `-□ Λ_m`, so any density-invariant equality `F_b' = F_b` forces `□ Λ_m = 0`.
4. **Momentum–Bohm commutator `[P_i, M_Q] f = -iℏ (∂_i Q) f`:**
   even in a commutative pointwise function ring where `M_Q` is scalar multiplication,
   the Leibniz rule gives a nonzero force commutator with `P_i = -iℏ ∂_i`, plus a
   closed non-commutativity witness on `Mat2C` for the abstract operator realization.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.BohmZornCoordinateBridge

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Algebra.SplitOctonionZorn
open InfoGeometry.Physics.MadelungZornFisherReadout
open InfoGeometry.Canonical.DualPotentialCurrentCompatibility

/-! ## 1. Pure scalar & `ℝ`-leibniz helpers -/

private lemma scalar_sub_add_cancel_sq (S Q : ℝ) :
    (S + Q) * (S - Q) = S ^ 2 - Q ^ 2 := by
  ring

/-! ## 2. Split-octonion `toZornPotential` to `NCZorn ℝ` coordinate map -/

def vec3ToFin3 (v : Vector3) : Fin 3 → ℝ
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z

/-- Coordinate bridge from `SplitOctonionZorn.SplitOctonion` into `NCZorn ℝ`:
reads `a = φ_e`, `u = C`, `v = A`, `d = φ_m`. -/
def splitOctonionToNCZorn (Z : SplitOctonion) : NCZorn ℝ where
  a := Z.a
  x := vec3ToFin3 Z.u
  y := vec3ToFin3 Z.v
  b := Z.d

/-- Packaging `(S, Q, A, p)` into `NCZorn ℝ` via `toZornPotential` gives
`φ_e = S + Q, C = A + p, A_e = A - p, φ_m = S - Q`. -/
theorem splitOctonionToNCZorn_toZornPotential (S Q : ℝ) (A p : Vector3) :
    let Z := splitOctonionToNCZorn (toZornPotential S Q A p)
    Z.a = S + Q ∧
    Z.b = S - Q ∧
    (∀ i, Z.x i = vec3ToFin3 A i + vec3ToFin3 p i) ∧
    (∀ i, Z.y i = vec3ToFin3 A i - vec3ToFin3 p i) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
    simp [splitOctonionToNCZorn, toZornPotential, vec3ToFin3]

/-- Determinant preservation on `splitOctonionToNCZorn (toZornPotential S Q A p)`. -/
theorem nczorn_det_eq_splitOctonion_det (S Q : ℝ) (A p : Vector3) :
    let Z := splitOctonionToNCZorn (toZornPotential S Q A p)
    Z.a * Z.b - (Z.x 0 * Z.y 0 + Z.x 1 * Z.y 1 + Z.x 2 * Z.y 2) =
      SplitOctonion.zornDet (toZornPotential S Q A p) := by
  cases A with
  | mk ax ay az =>
    cases p with
    | mk px py pz =>
      rw [zornDet_toZornPotential]
      simp [splitOctonionToNCZorn, toZornPotential, vec3ToFin3, Vector3.dot,
        scalar_sub_add_cancel_sq]
      ring

/-- **Actual Diagonal Derivative of `Z(S, Q, A, p)`:**
applying `zornD` yields `(DZ).b = ∂_t (S - Q) + div(A + p)`, distinct from `Q`. -/
theorem zornD_toZornPotential_b_eq
    (D : ZornWaveDerivs ℝ) (S Q : ℝ) (A p : Vector3) :
    (zornD D (splitOctonionToNCZorn (toZornPotential S Q A p))).b =
      D.dt (S - Q) + div D (fun i => vec3ToFin3 A i + vec3ToFin3 p i) := by
  dsimp [zornD, div, splitOctonionToNCZorn, toZornPotential]
  congr 2

/-! ## 3. Gauge-transformation obstruction & Leibniz force commutator -/

/-- **Magnetic Gauge Obstruction for `F_b = Q[ρ]`:**
if shifting `(φ_m, C) ↦ (φ_m - ∂_t Λ_m, C + ∇Λ_m)` produces a shifted field
`F_b' = F_b - □ Λ_m` (from `cabibbo_ferrari_gauge_shift`) while a density-only
Bohm potential `Q[ρ]` stays invariant (`F_b' = F_b`), then `□ Λ_m = 0`. -/
theorem bohm_potential_gauge_invariance_forces_harmonic_gauge
    {R : Type*} [Ring R] (D : ZornWaveDerivs R)
    (φ_e φ_m Λ_e Λ_m Q_rho : R) (C A : Fin 3 → R)
    (hbefore : (zornD D (potentialZorn φ_e C A φ_m)).b = Q_rho)
    (hafter : (zornD D (potentialZorn (φ_e - D.dt Λ_e)
      (fun i => C i + grad D Λ_m i) (fun i => A i + grad D Λ_e i)
      (φ_m - D.dt Λ_m))).b = Q_rho) :
    box D Λ_m = 0 := by
  have hshift := (cabibbo_ferrari_gauge_shift D φ_e φ_m Λ_e Λ_m C A).2.2.2
  rw [hbefore, hafter] at hshift
  have h0 : Q_rho - box D Λ_m = Q_rho := hshift.symm
  have h1 := congrArg (fun z : R => Q_rho - z) h0
  simp only [sub_sub_cancel, sub_self] at h1
  exact h1

/-- **Commutative Function Algebra with Derivation (`[P_i, M_Q] f = -iℏ (∂_i Q) f`):**
centrality of multiplication `M_Q` in the pointwise ring coexists with a nonzero
commutator against momentum `P_i = (-iℏ) • ∂_i`. -/
theorem momentum_multQ_commutator
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (d : A →ₗ[ℂ] A)
    (hleib : ∀ u v : A, d (u * v) = d u * v + u * d v)
    (hbar : ℝ) (Q f : A) :
    let P : A → A := fun g => ((-Complex.I * (hbar : ℂ)) • d g)
    let MQ : A → A := fun g => Q * g
    P (MQ f) - MQ (P f) = ((-Complex.I * (hbar : ℂ)) • (d Q * f)) := by
  intro P MQ
  dsimp [P, MQ]
  rw [hleib Q f, smul_add, Algebra.mul_smul_comm]
  abel

/-- Closed `Mat2C` non-commutativity witness modeling discrete operator position vs shift. -/
theorem mat2C_force_noncomm_witness :
    !![(1 : ℂ), 0; 0, -1] * !![(0 : ℂ), 1; 1, 0] ≠
      !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, -1] := by
  intro hEq
  have h01 := congrArg (fun M : Mat2C => M 0 1) hEq
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end InfoGeometry.Canonical.BohmZornCoordinateBridge
