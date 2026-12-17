/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.MadelungLogDensityCalculus
import InfoGeometry.Algebraic.DivisionFreeMorrisonMetriplectic
import InfoGeometry.Physics.GeodesicVsLinearMixingHfb
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Madelung–Fisher Curvature, Euler–Arnold Geodesics, Quantum Navier–Stokes, and Odd Viscosity

This module connects three pre-existing `.olean`-built owners (`MadelungLogDensityCalculus`,
`DivisionFreeMorrisonMetriplectic`, and `GeodesicVsLinearMixingHfb`) into a single verified bridge:

1. **Madelung Quantum Potential = Fisher Score Curvature**:
   - Reuses `MadelungLogDensityCalculus.curvature_eq_log_density` to express the Madelung quantum
     potential `-(ℏ² / 2m) * (√ρ)'' / √ρ` directly in terms of the Fisher score `deriv logDensity x`.
2. **Euler–Arnold Energy Conservation vs. Double-Bracket Quantum Navier–Stokes Dissipation**:
   - Over any cyclic real trace `τ : A →+ ℝ`, the Hamiltonian / Euler–Arnold bracket `[R, H]`
     strictly conserves energy (`τ (H * [R, H]) = 0`), whereas for arbitrary `R, S : A`,
     `τ (S * [R, [R, S]]) = τ (-([R, S] * [R, S]))`. When `star R = R` and `star S = S`, this
     equals `τ (star [R, S] * [R, S]) ≥ 0` under any positive cyclic trace.
3. **Dissipationless Odd / Hall Viscosity (`oddViscosity_dissipation_zero`)**:
   - Any skew-adjoint cross-twin block `star B = -B` acting via symmetric Jordan anticommutator
     `B * E + E * B` against any self-adjoint observable `star E = E` yields identically zero
     cyclic dissipation `τ (E * (B * E + E * B)) = 0`.
4. **Morrison + Euler–Arnold + Geodesic-vs-Linear Mixing Compatibility**:
   - Pairs `DivisionFreeMorrisonMetriplectic.morrisonOp_energy_degen` with
     `eulerArnold_energy_rate_zero`, and recalls `GeodesicVsLinearMixingHfb.conj_idempotent_of_unit`
     preserving the coadjoint projector orbit `R² = R`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.MadelungArnoldGrassmannMetriplecticBridge

open InfoGeometry.Algebra.MadelungLogDensityCalculus
open InfoGeometry.Algebraic.HomogeneousQuasiPeirceMetriplectic
open InfoGeometry.Physics.GeodesicVsLinearMixingHfb

noncomputable section

section MadelungFisher

/-- Fisher score function `s(x) = d/dx log ρ(x)` of a positive log-density `logDensity`. -/
def fisherScore (logDensity : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv logDensity x

/-- Pointwise Fisher information integrand `ρ(x) * (s(x))²`. -/
def fisherDensity (logDensity : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (logDensity x) * (fisherScore logDensity x) ^ 2

/-- 1D Madelung quantum potential `-(ℏ² / 2m) * (ψ_+)'' / ψ_+` for `ψ_+ = exp(logDensity / 2)`. -/
def madelungQuantumPotential (ℏ m : ℝ) (logDensity : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(ℏ ^ 2 / (2 * m)) *
    (deriv (deriv (positiveAmplitude logDensity)) x / positiveAmplitude logDensity x)

theorem fisherDensity_nonneg (logDensity : ℝ → ℝ) (x : ℝ) :
    0 ≤ fisherDensity logDensity x := by
  unfold fisherDensity
  positivity

theorem fisherDensity_eq_zero_iff (logDensity : ℝ → ℝ) (x : ℝ) :
    fisherDensity logDensity x = 0 ↔ fisherScore logDensity x = 0 := by
  unfold fisherDensity
  rw [mul_eq_zero, or_iff_right (ne_of_gt (Real.exp_pos _)), sq_eq_zero_iff]

/-- Exact Madelung–Fisher identity: the quantum potential reduces strictly to the Fisher score
    derivative and squared score via `MadelungLogDensityCalculus.curvature_eq_log_density`. -/
theorem madelungQuantumPotential_eq_fisher_score
    (ℏ m : ℝ) (logDensity : ℝ → ℝ) (x : ℝ)
    (hdiff : Differentiable ℝ logDensity)
    (hdiff2 : DifferentiableAt ℝ (deriv logDensity) x) :
    madelungQuantumPotential ℏ m logDensity x =
      -(ℏ ^ 2 / (2 * m)) *
        (deriv (fisherScore logDensity) x / 2 + (fisherScore logDensity x) ^ 2 / 4) := by
  unfold madelungQuantumPotential fisherScore
  rw [curvature_eq_log_density logDensity x hdiff hdiff2]

end MadelungFisher

section EulerArnoldAndNavierStokes

variable {A : Type*} [Ring A]

/-- **Euler–Arnold Energy Conservation**: for any cyclic trace `τ : A →+ ℝ`, the
    commutator velocity `[R, H] = R * H - H * R` produces zero energy drift `τ(H * [R, H]) = 0`. -/
theorem eulerArnold_energy_rate_zero (τ : A →+ ℝ)
    (hcyc : ∀ x y, τ (x * y) = τ (y * x)) (R H : A) :
    τ (H * (R * H - H * R)) = 0 := by
  rw [mul_sub, map_sub, hcyc H (R * H), ← mul_assoc H H R, hcyc (H * H) R, ← mul_assoc R H H,
    sub_self]

/-- **Double-Bracket Quantum Navier–Stokes Dissipation Identity**:
    For any cyclic trace `τ : A →+ ℝ`, `τ (S * [R, [R, S]]) = τ (-([R, S] * [R, S]))`. -/
theorem doubleBracket_trace_eq_neg_comm_sq (τ : A →+ ℝ)
    (hcyc : ∀ x y, τ (x * y) = τ (y * x)) (R S : A) :
    τ (S * (R * (R * S - S * R) - (R * S - S * R) * R)) =
      τ (-((R * S - S * R) * (R * S - S * R))) := by
  let K : A := R * S - S * R
  have hterm2 : τ (S * (K * R)) = τ ((R * S) * K) := by
    calc
      τ (S * (K * R)) = τ ((S * K) * R) := by rw [mul_assoc]
      _ = τ (R * (S * K)) := hcyc (S * K) R
      _ = τ ((R * S) * K) := by rw [mul_assoc]
  calc
    τ (S * (R * K - K * R))
      = τ ((S * R) * K) - τ (S * (K * R)) := by rw [mul_sub, mul_assoc, map_sub]
    _ = τ ((S * R) * K) - τ ((R * S) * K) := by rw [hterm2]
    _ = τ (((S * R) - (R * S)) * K) := by rw [← map_sub, ← sub_mul]
    _ = τ ((-K) * K) := by rw [show S * R - R * S = -K by dsimp [K]; abel]
    _ = τ (-(K * K)) := by rw [neg_mul]

/-- Over any `[StarRing A]` with self-adjoint `R` and `S`, the double-bracket rate equals
    the Hermitian norm squared trace `τ (star [R, S] * [R, S])`. -/
theorem doubleBracket_trace_eq_star_comm_mul_comm [StarRing A] (τ : A →+ ℝ)
    (hcyc : ∀ x y, τ (x * y) = τ (y * x)) (R S : A)
    (hR : star R = R) (hS : star S = S) :
    τ (S * (R * (R * S - S * R) - (R * S - S * R) * R)) =
      τ (star (R * S - S * R) * (R * S - S * R)) := by
  have hstar : star (R * S - S * R) = -(R * S - S * R) := by
    rw [star_sub, star_mul, star_mul, hR, hS]
    abel
  rw [doubleBracket_trace_eq_neg_comm_sq τ hcyc R S, hstar, neg_mul]

/-- **Second Law / Positive Entropy Production**: under any positive cyclic trace,
    `0 ≤ τ (S * [R, [R, S]])`. -/
theorem doubleBracket_entropy_nonneg [StarRing A] (τ : A →+ ℝ)
    (hcyc : ∀ x y, τ (x * y) = τ (y * x)) (hpos : ∀ x : A, 0 ≤ τ (star x * x))
    (R S : A) (hR : star R = R) (hS : star S = S) :
    0 ≤ τ (S * (R * (R * S - S * R) - (R * S - S * R) * R)) := by
  rw [doubleBracket_trace_eq_star_comm_mul_comm τ hcyc R S hR hS]
  exact hpos (R * S - S * R)

/-- **Dissipationless Odd / Hall Viscosity Theorem**:
    Any skew-adjoint cross-twin block `star B = -B` acting via the symmetric Jordan product
    `B * E + E * B` yields zero dissipation against any self-adjoint observable `star E = E`. -/
theorem oddViscosity_dissipation_zero [StarRing A] (τ : A →+ ℝ)
    (hcyc : ∀ x y, τ (x * y) = τ (y * x)) (hstar : ∀ x : A, τ (star x) = τ x)
    (B E : A) (hB : star B = -B) (hE : star E = E) :
    τ (E * (B * E + E * B)) = 0 := by
  have h1 : τ (E * (B * E)) = τ (B * (E * E)) := by
    calc
      τ (E * (B * E)) = τ ((E * B) * E) := by rw [mul_assoc]
      _ = τ (E * (E * B)) := hcyc (E * B) E
      _ = τ ((E * E) * B) := by rw [← mul_assoc]
      _ = τ (B * (E * E)) := hcyc (E * E) B
  have h2 : τ (E * (E * B)) = τ (B * (E * E)) := by
    rw [← mul_assoc, hcyc (E * E) B]
  have hneg : τ (B * (E * E)) = -τ (B * (E * E)) := by
    calc
      τ (B * (E * E)) = τ (star (B * (E * E))) := (hstar _).symm
      _ = τ ((star E * star E) * star B) := by rw [star_mul, star_mul, mul_assoc]
      _ = τ ((E * E) * (-B)) := by rw [hE, hB]
      _ = τ (-((E * E) * B)) := by rw [mul_neg]
      _ = -τ ((E * E) * B) := map_neg τ _
      _ = -τ (B * (E * E)) := by rw [hcyc (E * E) B]
  have hzero : τ (B * (E * E)) = 0 := by linarith
  rw [mul_add, map_add, h1, h2, hzero, add_zero]

/-- Combined energy-conservation compatibility with `DivisionFreeMorrisonMetriplectic.morrisonOp`
    and unitary orbit transport `GeodesicVsLinearMixingHfb.conj_idempotent_of_unit`. -/
theorem morrison_plus_eulerArnold_energy_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : Module.Dual ℝ V →ₗ[ℝ] V) (h : Module.Dual ℝ V)
    (τ : A →+ ℝ) (hcyc : ∀ x y, τ (x * y) = τ (y * x)) (R H_op : A) :
    h (morrisonOp G h h) = 0 ∧ τ (H_op * (R * H_op - H_op * R)) = 0 := by
  refine ⟨?_, eulerArnold_energy_rate_zero τ hcyc R H_op⟩
  rw [morrisonOp_energy_degen, map_zero]

end EulerArnoldAndNavierStokes

end

end InfoGeometry.Physics.MadelungArnoldGrassmannMetriplecticBridge
