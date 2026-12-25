/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.MadelungLogDensityCalculus
import InfoGeometry.Algebraic.DivisionFreeMorrisonMetriplectic
import InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge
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

section MerminHoQGTBerryPullback

open InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge

/-- Fubini–Study QGT metric pullback `g_{ij} = ⟨∂_i ψ | (1 - |ψ⟩⟨ψ|) | ∂_j ψ⟩`
of a spin-1/2 Bloch spinor fiber `(θ, φ)` onto spatial directions `(i, j)`. -/
def blochQGTMetric (θ θi φi θj φj : ℝ) : ℝ :=
  (θi * θj + Real.sin θ ^ 2 * φi * φj) / 4

/-- Pulled-back Bloch-sphere QGT Berry curvature 2-form `Ω_{ij} = -(1/2) sin θ (θ_i φ_j - θ_j φ_i)`. -/
def blochBerryCurvature (θ θi φi θj φj : ℝ) : ℝ :=
  -(Real.sin θ * (θi * φj - θj * φi)) / 2

/-- **Bloch Berry Form = -1/2 Skyrmion Topological Density**:
The QGT Berry 2-form of a spinor fiber identically equals `-(1/2)` times the pulled-back
unit-sphere area form `s · (∂_i s × ∂_j s)`. -/
theorem blochBerryCurvature_eq_neg_half_skyrmion (θ φ θi θj φi φj : ℝ) :
    blochBerryCurvature θ θi φi θj φj =
      -(1 / 2 : ℝ) *
        dot3 (unitSpin θ φ) (cross3 (dUnitSpin θ φ θi φi) (dUnitSpin θ φ θj φj)) := by
  rw [unitSpin_areaForm_eq_jacobian θ φ θi θj φi φj]
  unfold blochBerryCurvature
  ring

/-- **Mermin–Ho Vorticity = Pulled-Back QGT Berry Curvature**:
Connects `FMDMadelungHestenesCovariantBridge.mermin_ho_curl_eq_skyrmion_density` directly
to the pulled-back Bloch QGT Berry curvature 2-form. -/
theorem mermin_ho_vorticity_eq_qgt_berry_pullback
    (ℏ m θ φ θi θj φi φj χij φij : ℝ) :
    let dv_ij : ℝ := (ℏ / (2 * m)) * (χij + (-Real.sin θ * θi) * φj + Real.cos θ * φij)
    let dv_ji : ℝ := (ℏ / (2 * m)) * (χij + (-Real.sin θ * θj) * φi + Real.cos θ * φij)
    dv_ij - dv_ji = (ℏ / m) * blochBerryCurvature θ θi φi θj φj := by
  intro dv_ij dv_ji
  have hmh := mermin_ho_curl_eq_skyrmion_density ℏ m θ φ θi θj φi φj χij φij
  have hbc := blochBerryCurvature_eq_neg_half_skyrmion θ φ θi θj φi φj
  have hsky := unitSpin_areaForm_eq_jacobian θ φ θi θj φi φj
  dsimp only at hmh
  rw [hsky] at hmh hbc
  rw [hmh]
  unfold blochBerryCurvature
  ring

/-- **Robertson–Schrödinger / Cauchy–Schwarz Enstrophy Saturation on the Bloch Fiber**:
For any 2-plane tangent pair `(θ_i, φ_i)`, `(θ_j, φ_j)`, the QGT determinant equals
`(1/4) Ω_{ij}²`, saturating `det(g_QGT) ≥ (1/4) Ω_Berry²` identically. -/
theorem mermin_ho_robertson_schrodinger_enstrophy_bound
    (θ θi φi θj φj : ℝ) :
    blochQGTMetric θ θi φi θi φi * blochQGTMetric θ θj φj θj φj -
        (blochQGTMetric θ θi φi θj φj) ^ 2 =
      (1 / 4 : ℝ) * (blochBerryCurvature θ θi φi θj φj) ^ 2 ∧
    (1 / 4 : ℝ) * (blochBerryCurvature θ θi φi θj φj) ^ 2 ≤
      blochQGTMetric θ θi φi θi φi * blochQGTMetric θ θj φj θj φj -
        (blochQGTMetric θ θi φi θj φj) ^ 2 := by
  have hid :
      blochQGTMetric θ θi φi θi φi * blochQGTMetric θ θj φj θj φj -
          (blochQGTMetric θ θi φi θj φj) ^ 2 =
        (1 / 4 : ℝ) * (blochBerryCurvature θ θi φi θj φj) ^ 2 := by
    unfold blochQGTMetric blochBerryCurvature
    ring
  exact ⟨hid, le_of_eq hid.symm⟩

/-- **Grassmannian Fiber Projector Berry Skewness & Scalar Irrotational Limit**:
Over any associative ring `A` and cyclic trace `τ : A →+ ℝ`, the projector Berry form
`τ (P * [dP_i, dP_j])` is skew-symmetric and vanishes in the commuting/scalar Madelung limit. -/
theorem grassmannian_projector_berry_skew {B : Type*} [Ring B]
    (τ : B →+ ℝ) (P dPi dPj : B) :
    τ (P * (dPi * dPj - dPj * dPi)) = -τ (P * (dPj * dPi - dPi * dPj)) ∧
    (dPi * dPj = dPj * dPi → τ (P * (dPi * dPj - dPj * dPi)) = 0) := by
  refine ⟨?_, ?_⟩
  · have hneg : P * (dPi * dPj - dPj * dPi) = -(P * (dPj * dPi - dPi * dPj)) := by noncomm_ring
    rw [hneg, map_neg]
  · intro hcomm
    rw [hcomm, sub_self, mul_zero, map_zero]

/-- **Grassmannian Projector Tangent Curvature Identity:**
for any idempotent projector `P² = P` with tangent variations `dPi = P * dPi + dPi * P`
and `dPj = P * dPj + dPj * P`, diagonal blocks `P * dPi * P` and `P * dPj * P` vanish
and the commutator curvature factors through the off-diagonal `(P, 1 - P)` tangent legs. -/
theorem mermin_ho_grassmannian_projector_tangent_curvature {B : Type*} [Ring B]
    (P dPi dPj : B) (hP : P * P = P)
    (hdPi : dPi = P * dPi + dPi * P)
    (hdPj : dPj = P * dPj + dPj * P) :
    P * dPi * P = 0 ∧
    P * dPj * P = 0 ∧
    P * (dPi * dPj - dPj * dPi) * P =
      (P * dPi * (1 - P)) * ((1 - P) * dPj * P) -
      (P * dPj * (1 - P)) * ((1 - P) * dPi * P) := by
  have hdiag : ∀ X : B, X = P * X + X * P → P * X * P = 0 := by
    intro X hX
    have hdup : P * X * P = P * X * P + P * X * P := by
      calc P * X * P = P * (P * X + X * P) * P := by conv_lhs => rw [hX]
        _ = (P * P) * X * P + P * X * (P * P) := by noncomm_ring
        _ = P * X * P + P * X * P := by rw [hP]
    calc P * X * P = (P * X * P + P * X * P) - P * X * P := by abel
      _ = P * X * P - P * X * P := by conv_lhs => rw [← hdup]
      _ = 0 := sub_self _
  have hi : P * dPi * P = 0 := hdiag dPi hdPi
  have hj : P * dPj * P = 0 := hdiag dPj hdPj
  have hcompl : (1 - P) * (1 - P) = 1 - P := by
    calc (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
      _ = 1 - 2 * P + P := by rw [hP]
      _ = 1 - P := by noncomm_ring
  have hleg : ∀ X Y : B, P * X * P = 0 →
      (P * X * (1 - P)) * ((1 - P) * Y * P) = P * X * Y * P := by
    intro X Y hPX
    calc (P * X * (1 - P)) * ((1 - P) * Y * P)
        = P * X * ((1 - P) * (1 - P)) * Y * P := by noncomm_ring
      _ = P * X * (1 - P) * Y * P := by rw [hcompl]
      _ = P * X * Y * P - (P * X * P) * (Y * P) := by noncomm_ring
      _ = P * X * Y * P - 0 * (Y * P) := by rw [hPX]
      _ = P * X * Y * P := by noncomm_ring
  refine ⟨hi, hj, ?_⟩
  rw [hleg dPi dPj hi, hleg dPj dPi hj]
  noncomm_ring

/-- **Scalar / Collinear Madelung Limit:**
when either the polar or azimuthal gradient vanishes, the pulled-back Berry curvature
and Mermin–Ho vorticity vanish identically (`∇ × v = 0`). -/
theorem mermin_ho_scalar_limit_irrotational (θ θi φi θj φj : ℝ)
    (h : (θi = 0 ∧ θj = 0) ∨ (φi = 0 ∧ φj = 0)) :
    blochBerryCurvature θ θi φi θj φj = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [blochBerryCurvature, h1, h2]
  · simp [blochBerryCurvature, h1, h2]

/-- Diagonal Bloch QGT metric element `g_{ii}` is nonnegative. -/
theorem mermin_ho_qgt_metric_diag_nonneg (θ θi φi : ℝ) :
    0 ≤ blochQGTMetric θ θi φi θi φi := by
  unfold blochQGTMetric
  have hnum : 0 ≤ θi * θi + Real.sin θ ^ 2 * φi * φi := by
    have h1 : 0 ≤ θi * θi := mul_self_nonneg θi
    have h2 : 0 ≤ Real.sin θ ^ 2 * (φi * φi) :=
      mul_nonneg (sq_nonneg _) (mul_self_nonneg φi)
    nlinarith
  linarith

/-- **Mermin–Ho Helicity Density = -(ħ/2m) · (v · Skyrmion Flux):**
identifies fluid helicity `v · (∇ × v)` directly with the inner product of `v` against the
pulled-back spin-skyrmion topological current. -/
theorem mermin_ho_helicity_eq_neg_half_skyrmion_flux
    (ℏ m θ φ vx vy vz θx θy θz φx φy φz : ℝ) :
    (ℏ / m) * (vx * blochBerryCurvature θ θy φy θz φz +
        vy * blochBerryCurvature θ θz φz θx φx +
        vz * blochBerryCurvature θ θx φx θy φy) =
      -(ℏ / (2 * m)) *
        (vx * dot3 (unitSpin θ φ) (cross3 (dUnitSpin θ φ θy φy) (dUnitSpin θ φ θz φz)) +
         vy * dot3 (unitSpin θ φ) (cross3 (dUnitSpin θ φ θz φz) (dUnitSpin θ φ θx φx)) +
         vz * dot3 (unitSpin θ φ) (cross3 (dUnitSpin θ φ θx φx) (dUnitSpin θ φ θy φy))) := by
  have hyz := blochBerryCurvature_eq_neg_half_skyrmion θ φ θy θz φy φz
  have hzx := blochBerryCurvature_eq_neg_half_skyrmion θ φ θz θx φz φx
  have hxy := blochBerryCurvature_eq_neg_half_skyrmion θ φ θx θy φx φy
  rw [hyz, hzx, hxy]
  ring

end MerminHoQGTBerryPullback

end

end InfoGeometry.Physics.MadelungArnoldGrassmannMetriplecticBridge
