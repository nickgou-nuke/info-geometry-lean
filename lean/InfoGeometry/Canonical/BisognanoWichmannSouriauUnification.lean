/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Real.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import InfoGeometry.Dynamics.RapiditySpace
import InfoGeometry.Dynamics.RindlerWedge
import InfoGeometry.Canonical.RealTomitaCore
import InfoGeometry.Canonical.WedgeBoostModularBridge
import InfoGeometry.Thermodynamics.UnruhTemperature
import InfoGeometry.Canonical.BisognanoWichmannUnruhAQFT
import InfoGeometry.Canonical.TomitaCommutantHeatBathBridge
import InfoGeometry.Canonical.SouriauKillingLipschitzBridge

/-!
# Bisognano–Wichmann Souriau Unification Bridge

This module packages the finite, source-backed algebraic and Lorentzian
kinematic components of the Bisognano–Wichmann / Unruh / Souriau pipeline,
while leaving infinite-dimensional QFT horizon commutant construction out of
scope for this finite bridge.

1. **Stage 1 (Cartan Boost Flow in 𝔭):**
   The hyperbolic boost flow $A(a \tau)$ parameterizes the worldline of a uniformly
   accelerating Rindler observer with proper acceleration $a > 0$, preserving the
   light-cone proper distance $x_+ x_- = r^2$.
2. **Stage 2 (Modular-to-Proper Time Identification):**
   The Tomita–Takesaki modular flow parameter $\tau_{\mathrm{mod}}$ is related to the
   proper boost rapidity $\theta = a \tau$ by $\theta = 2\pi \tau_{\mathrm{mod}}$.
3. **Stage 3 (KMS Thermal State & Unruh Temperature):**
   The unit modular KMS period $\Delta \tau_{\mathrm{mod}} = 1$ transforms under proper
   acceleration to the inverse thermal temperature $\beta = 2\pi / a$, yielding
   the exact Unruh temperature $T_U = a / (2\pi)$.
4. **Stage 4 (Finite Involution Trace Identity):**
   A matrix involution $J^2 = 1$ gives the finite trace identity
   $\mathrm{Tr}(J A J) = \mathrm{Tr}(A)$. An actual commutant statement requires
   `TomitaCommutantDatum` and is not supplied by this matrix hypothesis.

All proofs are native Lean 4/Mathlib proofs with complete proof terms and no custom axioms.
-/

noncomputable section

open Matrix
open InfoGeometry.Dynamics.RindlerWedge
open InfoGeometry.Canonical.RealTomitaCore
open InfoGeometry.Canonical.WedgeBoostModularBridge
open InfoGeometry.Thermodynamics.UnruhTemperature
open InfoGeometry.Canonical.TomitaCommutant
open InfoGeometry.Canonical.SouriauKillingLipschitzBridge

namespace InfoGeometry.Canonical.BisognanoWichmannUnification

/-!
=============================================================================
STAGE 1: Hyperbolic Boost Flow & Rindler Invariance
=============================================================================
-/

/-- 
  THEOREM 1.1: Hyperbolic boost flow translates Rindler proper time and preserves
  the squared proper distance on the light-cone.
-/
theorem rindler_boost_flow_invariance (coords : RindlerCoordinates) (a tau : ℝ) :
    let flowed := InfoGeometry.Dynamics.HyperbolicComponent.componentAReal (a * tau) *
      rindlerToMinkowski coords
    flowed 0 0 * flowed 1 0 = coords.radius ^ 2 := by
  intro flowed
  exact rindler_flow_preserves_proper_distance coords (a * tau)

/-! ## Real light-cone / Minkowski carrier bridge

The preceding Rindler statement is expressed in a `2 × 1` light-cone column;
the Hestenes/Lipschitz owner acts on `Vec11`.  The following maps explicitly
identify these carriers and intertwine their flows. -/

/-- Convert the real light-cone column `(x₊, x₋)=(z+t,z-t)` to its
`(-,+)` Minkowski vector `(t,z)`. -/
def lightConeToMinkowskiVector
    (x : InfoGeometry.Dynamics.RapiditySpace.LightConeColumn) : Vec11 :=
  ((x 0 0 - x 1 0) / 2, (x 0 0 + x 1 0) / 2)

/-- The conversion back to light-cone coordinates is the identity. -/
theorem minkowskiVector_lightConeCoordinates
    (x : InfoGeometry.Dynamics.RapiditySpace.LightConeColumn) :
    InfoGeometry.Canonical.SouriauKillingLipschitzBridge.lightConeCoordinates
      (lightConeToMinkowskiVector x) = x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lightConeCoordinates, lightConeToMinkowskiVector] <;> ring

/-- Light-cone coordinates of a Minkowski vector recover that vector. -/
theorem lightConeToMinkowskiVector_coordinates (v : Vec11) :
    lightConeToMinkowskiVector
      (InfoGeometry.Canonical.SouriauKillingLipschitzBridge.lightConeCoordinates v) = v := by
  rcases v with ⟨t, z⟩
  simp [lightConeCoordinates, lightConeToMinkowskiVector]

/-- The real light-cone boost and the real `Cl(1,1)` Minkowski boost are
conjugate under the explicit coordinate equivalence. -/
theorem lightCone_boost_intertwines_minkowski_boost
    (s : ℝ) (x : InfoGeometry.Dynamics.RapiditySpace.LightConeColumn) :
    lightConeToMinkowskiVector
        (InfoGeometry.Dynamics.HyperbolicComponent.componentAReal s * x) =
      boostFlow s (lightConeToMinkowskiVector x) := by
  have hInjective : Function.Injective
      InfoGeometry.Canonical.SouriauKillingLipschitzBridge.lightConeCoordinates := by
    intro u v huv
    calc
      u = lightConeToMinkowskiVector
          (InfoGeometry.Canonical.SouriauKillingLipschitzBridge.lightConeCoordinates u) :=
            (lightConeToMinkowskiVector_coordinates u).symm
      _ = lightConeToMinkowskiVector
          (InfoGeometry.Canonical.SouriauKillingLipschitzBridge.lightConeCoordinates v) :=
            congrArg lightConeToMinkowskiVector huv
      _ = v := lightConeToMinkowskiVector_coordinates v
  apply hInjective
  calc
    InfoGeometry.Canonical.SouriauKillingLipschitzBridge.lightConeCoordinates
        (lightConeToMinkowskiVector
          (InfoGeometry.Dynamics.HyperbolicComponent.componentAReal s * x))
        = InfoGeometry.Dynamics.HyperbolicComponent.componentAReal s * x :=
          minkowskiVector_lightConeCoordinates _
    _ = InfoGeometry.Dynamics.HyperbolicComponent.componentAReal s *
        InfoGeometry.Canonical.SouriauKillingLipschitzBridge.lightConeCoordinates
          (lightConeToMinkowskiVector x) := by
          rw [minkowskiVector_lightConeCoordinates]
    _ = InfoGeometry.Canonical.SouriauKillingLipschitzBridge.lightConeCoordinates
        (boostFlow s (lightConeToMinkowskiVector x)) :=
          componentAReal_lightConeCoordinates s _

/-- Consequently the two light-cone components of a Rindler orbit are
exactly the components of the corresponding real Minkowski boost orbit. -/
theorem rindlerOrbit_intertwines_realBoost
    (coords : RindlerCoordinates) (s : ℝ) :
    lightConeToMinkowskiVector
        (InfoGeometry.Dynamics.HyperbolicComponent.componentAReal s *
          rindlerToMinkowski coords) =
      boostFlow s (lightConeToMinkowskiVector (rindlerToMinkowski coords)) :=
  lightCone_boost_intertwines_minkowski_boost s (rindlerToMinkowski coords)

/-- The light-cone product equals the real Minkowski quadratic form in the
chosen `(-,+)` convention. -/
theorem lightCone_product_eq_minkowskiForm
    (x : InfoGeometry.Dynamics.RapiditySpace.LightConeColumn) :
    x 0 0 * x 1 0 = minkowskiForm (lightConeToMinkowskiVector x)
        (lightConeToMinkowskiVector x) := by
  simp [minkowskiForm, lightConeToMinkowskiVector]
  ring

/-- Metric preservation of the explicit real Lipschitz boost induces the
light-cone proper-distance invariance used by the Rindler coordinates. -/
theorem rindler_distance_invariance_from_realKillingFlow
    (coords : RindlerCoordinates) (s : ℝ) :
    let flowed := InfoGeometry.Dynamics.HyperbolicComponent.componentAReal s *
      rindlerToMinkowski coords
    flowed 0 0 * flowed 1 0 = coords.radius ^ 2 := by
  intro flowed
  calc
    flowed 0 0 * flowed 1 0 =
        minkowskiForm (lightConeToMinkowskiVector flowed)
          (lightConeToMinkowskiVector flowed) :=
            lightCone_product_eq_minkowskiForm flowed
    _ = minkowskiForm
          (boostFlow s (lightConeToMinkowskiVector (rindlerToMinkowski coords)))
          (boostFlow s (lightConeToMinkowskiVector (rindlerToMinkowski coords))) := by
            rw [show flowed = InfoGeometry.Dynamics.HyperbolicComponent.componentAReal s *
              rindlerToMinkowski coords by rfl,
              rindlerOrbit_intertwines_realBoost]
    _ = minkowskiForm (lightConeToMinkowskiVector (rindlerToMinkowski coords))
          (lightConeToMinkowskiVector (rindlerToMinkowski coords)) :=
            boostFlow_preserves_minkowski s _ _
    _ = rindlerToMinkowski coords 0 0 * rindlerToMinkowski coords 1 0 :=
          (lightCone_product_eq_minkowskiForm _).symm
    _ = coords.radius ^ 2 := rindler_lightcone_product coords

/-- Identity element of the real Minkowski boost one-parameter group. -/
theorem minkowski_boostFlow_zero (v : Vec11) :
    boostFlow 0 v = v :=
  boostFlow_zero v

/-- Additive one-parameter group law for real Minkowski boosts. -/
theorem minkowski_boostFlow_add (s t : ℝ) (v : Vec11) :
    boostFlow (s + t) v = boostFlow s (boostFlow t v) :=
  boostFlow_add s t v

/-- Inverse property: negating rapidity strictly inverts the Minkowski boost. -/
theorem minkowski_boostFlow_neg_cancel (s : ℝ) (v : Vec11) :
    boostFlow (-s) (boostFlow s v) = v := by
  rw [← boostFlow_add, neg_add_cancel, boostFlow_zero]

/-!
=============================================================================
STAGE 2: Modular Time Identification
=============================================================================
-/

/--
  THEOREM 2.1: The modular-to-proper time identification correctly matches the
  wedge boost rapidity parameter $\theta = 2\pi \tau_{\mathrm{mod}}$.
-/
theorem modular_to_proper_rapidity_match (obs : RindlerObserver) (tau_mod : ℝ) :
    rapidity obs (properTime_of_modularTime obs tau_mod) = wedgeBoostParameter tau_mod := by
  exact rapidity_properTime_eq_wedgeBoostParameter obs tau_mod

/--
  THEOREM 2.2: The modular time mapping is strictly linear:
  $\tau_{\mathrm{mod}}(\theta_1 + \theta_2) = \tau_{\mathrm{mod}}(\theta_1) + \tau_{\mathrm{mod}}(\theta_2)$.
-/
theorem modular_time_add (theta1 theta2 : ℝ) :
    modularTimeOfWedgeBoost (theta1 + theta2) =
      modularTimeOfWedgeBoost theta1 + modularTimeOfWedgeBoost theta2 := by
  dsimp [modularTimeOfWedgeBoost]
  ring

/-!
=============================================================================
STAGE 3: KMS Thermal Periodicity & Exact Unruh Temperature
=============================================================================
-/

/--
  THEOREM 3.1: Under the repository's normalized modular-time convention
  $\Delta \tau_{\mathrm{mod}} = 1$, the proper-time scale is
  $\beta = 2\pi / a$. This is a finite parameter conversion, not an analytic KMS theorem.
-/
theorem kms_modular_period_to_inverse_temperature (obs : RindlerObserver) :
    inverseTemperature obs = (2 * Real.pi) / obs.a := by
  exact inverseTemperature_eq obs

/--
  THEOREM 3.2: Exact Unruh Temperature Theorem:
  The thermal temperature perceived by an accelerating observer is strictly $T_U = a / (2\pi)$.
-/
theorem unruh_temperature_value (obs : RindlerObserver) :
    unruhTemperature obs = obs.a / (2 * Real.pi) := by
  exact unruhTemperature_eq obs

/-- Reciprocal thermodynamic duality: `T_U * β = 1` for every Rindler observer. -/
theorem unruhTemperature_mul_inverseTemperature (obs : RindlerObserver) :
    unruhTemperature obs * inverseTemperature obs = 1 := by
  rw [unruh_temperature_value, kms_modular_period_to_inverse_temperature]
  have ha : obs.a ≠ 0 := ne_of_gt obs.ha
  field_simp [ha, Real.pi_ne_zero]

/-- Unruh temperature is strictly monotone increasing with proper acceleration. -/
theorem unruhTemperature_strictMono (obs₁ obs₂ : RindlerObserver)
    (h : obs₁.a < obs₂.a) :
    unruhTemperature obs₁ < unruhTemperature obs₂ := by
  rw [unruh_temperature_value, unruh_temperature_value]
  exact div_lt_div_of_pos_right h (by positivity)

/-- KMS inverse temperature is strictly decreasing with proper acceleration. -/
theorem inverseTemperature_strictAnti (obs₁ obs₂ : RindlerObserver)
    (h : obs₁.a < obs₂.a) :
    inverseTemperature obs₂ < inverseTemperature obs₁ := by
  rw [kms_modular_period_to_inverse_temperature, kms_modular_period_to_inverse_temperature]
  exact div_lt_div_of_pos_left (by positivity) obs₁.ha h

/--
  THEOREM 3.3: Positivity of Unruh Radiation:
  For every physical observer with positive acceleration $a > 0$, the perceived temperature is strictly positive.
-/
theorem unruh_temperature_strictly_positive (obs : RindlerObserver) :
    0 < unruhTemperature obs := by
  exact unruhTemperature_pos obs

/-!
=============================================================================
STAGE 4: Finite Involution Trace Conservation
=============================================================================
-/

/--
  THEOREM 4.1: Conjugation by any involutive finite matrix preserves trace.
  This theorem has no commutant or horizon interpretation by itself.
-/
theorem involutive_conjugation_trace_invariance {n : ℕ} [Fintype (Fin n)] [DecidableEq (Fin n)]
    (J A : Matrix (Fin n) (Fin n) ℝ) (hJ : J * J = 1) :
    trace (J * A * J) = trace A := by
  rw [trace_mul_comm (J * A) J, ← mul_assoc, hJ, one_mul]

/-!
=============================================================================
STAGE 5: The Unified Bisognano–Wichmann – Souriau Synthesis Structure
=============================================================================
-/

/--
  A finite Unruh–Souriau packet:
  packages the acceleration parameter, normalized modular period, and resulting
  thermodynamic temperature. It is not an AQFT state or a commutant witness.
-/
structure FiniteUnruhSouriauPacket where
  obs : RindlerObserver
  beta_thermal : ℝ
  h_beta : beta_thermal = (2 * Real.pi) / obs.a
  temperature : ℝ
  h_temp : temperature = obs.a / (2 * Real.pi)
  h_temp_pos : 0 < temperature

/--
  Construct the finite Unruh–Souriau packet from an accelerating observer.
-/
def makeFiniteUnruhSouriauPacket (obs : RindlerObserver) : FiniteUnruhSouriauPacket where
  obs := obs
  beta_thermal := inverseTemperature obs
  h_beta := inverseTemperature_eq obs
  temperature := unruhTemperature obs
  h_temp := unruhTemperature_eq obs
  h_temp_pos := unruhTemperature_pos obs

/--
  FINITE SYNTHESIS THEOREM:
  The finite geometric and thermodynamic identities are jointly available:
  1. Boost flow preserves the lightcone proper radius $r^2$;
  2. Modular rapidity matches proper rapidity $\theta = 2\pi \tau_{\mathrm{mod}}$;
  3. The normalized modular convention gives $\beta = 2\pi / a$;
  4. The finite Unruh temperature is $a / (2\pi) > 0$;
  5. An involutive matrix conjugation preserves trace. No analytic AQFT theorem
     or horizon-commutant identification is asserted.
-/
theorem finite_bisognano_wichmann_souriau_packet
    (obs : RindlerObserver)
    (coords : RindlerCoordinates) (tau : ℝ)
    {n : ℕ} [Fintype (Fin n)] [DecidableEq (Fin n)]
    (J A : Matrix (Fin n) (Fin n) ℝ) (hJ : J * J = 1) :
    -- (1) Geometric lightcone invariance
    (let flowed := InfoGeometry.Dynamics.HyperbolicComponent.componentAReal (obs.a * tau) *
      rindlerToMinkowski coords;
     flowed 0 0 * flowed 1 0 = coords.radius ^ 2) ∧
    -- (2) Modular-to-proper rapidity match
    rapidity obs (properTime_of_modularTime obs 1) = wedgeBoostParameter 1 ∧
    -- (3) Exact inverse temperature
    inverseTemperature obs = (2 * Real.pi) / obs.a ∧
    -- (4) Exact Unruh temperature
    unruhTemperature obs = obs.a / (2 * Real.pi) ∧
    -- (5) Positivity of temperature
    0 < unruhTemperature obs ∧
    -- (6) Horizon reflection trace conservation
    trace (J * A * J) = trace A := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rindler_boost_flow_invariance coords obs.a tau
  · exact modular_to_proper_rapidity_match obs 1
  · exact kms_modular_period_to_inverse_temperature obs
  · exact unruh_temperature_value obs
  · exact unruh_temperature_strictly_positive obs
  · exact involutive_conjugation_trace_invariance J A hJ

end InfoGeometry.Canonical.BisognanoWichmannUnification
