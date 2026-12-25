/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.ChiralRealHyperbolicRotor
import InfoGeometry.Algebraic.PeircePotapovGinzburgCayley
import InfoGeometry.Categorical.ModularDoubledRealHopfFibration
import InfoGeometry.Canonical.CayleyHestenesKreinSplitQuaternionBridge
import InfoGeometry.Canonical.ForwardTubeCoherentPacket
import InfoGeometry.Canonical.HestenesLoxodromicCasimirs
import InfoGeometry.Canonical.HestenesLoxodromicRotor
import InfoGeometry.Canonical.KreinParaKahlerTwinWaveBridge
import InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein
import InfoGeometry.Canonical.SplitOctonionHopfNullCone
import InfoGeometry.Topology.ThermodynamicSL2MobiusFlow

set_option autoImplicit false

/-!
# Hestenes–Krein `sl₂(ℝ)` Orbits, Twisted Split Hopf Fibration, Loxodromic PG Compactification & Real Tube-Domain Cayley Map

This module formalizes the four Hestenes–Krein algebraic/geometric bridges connecting the
existing `sl₂(ℝ)` Möbius flow, modular doubled-real Hopf fibration, loxodromic rotor/Casimir,
Peirce Potapov–Ginzburg compactification, and real forward-tube owners:

1. **`sl₂(ℝ)` Hestenes–Krein triple `{J, G, I = J * G}`:**
   Ring-general identities (`I² = -1`, `I⋆ = -I`, `sl2_lie_brackets`, `nilp_sq_zero`),
   elliptic/hyperbolic/parabolic double-cover orbits (`elliptic_rotor_hopf_orbit`,
   `hyperbolic_boost_orbit`, `parabolic_lightcone_orbit`, `parabolic_orbit_norm_invariant`),
   concrete `M₂(ℝ)` realization with closed non-commutativity witness, and bridges to
   `ChiralRealHyperbolicRotor` and `ThermodynamicSL2MobiusFlow`.
2. **Twisted Split Hopf Fibration `splitHopfProj Z₀ g = g * Z₀ * (Z₀ * star g * Z₀)`:**
   Proves `splitHopfProj_eq_mul_star`, `splitHopfProj_sq_one` (requiring both left and right
   `Z₀`-unitarity `hgL` and `hgR`), **Krein self-adjointness**
   `splitHopfProj_krein_selfAdjoint` (`Z₀ * star (π(g)) * Z₀ = π(g)`), Cartan fiber
   invariance `splitHopfProj_fiber_invariant`, a `2 × 2` hyperbolic boost counterexample
   witnessing `star (π(g)) ≠ π(g)`, and an explicit `ModularDoubledRealHopf` instantiation.
3. **Loxodromic Potapov–Ginzburg Compactification:**
   Proves `loxodromic_pg_compactification` taking `g = R_I(θ) B_G(φ)` to a compact unitary `U`,
   bridged to `PeircePotapovGinzburg.pgTransform`, `pgTransform_isometry_iff`, and
   `HestenesLoxodromicCasimirs`.
4. **Real Hestenes–Krein Tube-Domain Cayley Map (zero scalar `i`):**
   Proves `hestenes_tube_cayley_identity` (requiring left inverse `hL : WpIinv * (W + I) = 1`)
   and `hestenes_tube_imag_part`, bridged to `RealBicomplexTwistedTubeKrein` (`Mat4R`, `omega4`,
   `xReal4`) and `ForwardTubeCoherentPacket` (`tubePlus`, `InFutureLightCone`).
-/

namespace InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube

open Matrix
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Algebraic.PeircePotapovGinzburg
open InfoGeometry.Algebraic.SouriauPeirce
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Categorical.ModularDoubledRealHopfFibration
open InfoGeometry.Canonical.ForwardTubeCoherentPacket
open InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein
open InfoGeometry.Canonical.SplitOctonionHopfNullCone
open InfoGeometry.Canonical.CayleyHestenesKreinSplitQuaternionBridge
open InfoGeometry.Canonical.KreinParaKahlerTwinWaveBridge
open InfoGeometry.Topology.ThermodynamicSL2MobiusFlow

/-! ### 1. Hestenes–Krein `sl₂(ℝ)` Bivector Triple `{J, G, I = J * G}` & Orbits -/

section HestenesKreinSL2Bivectors

/-- Emergent elliptic rotor bivector `I := J * G` for an anticommuting involution pair `(J, G)`. -/
def hestenesI {A : Type*} [Mul A] (J G : A) : A := J * G

/-- Parabolic lightcone nilpotent element `N := J + J * G`. -/
def hestenesNilp {A : Type*} [Add A] [Mul A] (J G : A) : A := J + J * G

section RingIdentities

variable {A : Type*} [Ring A]

lemma G_mul_J_eq_neg_I {J G : A} (h_anti : J * G + G * J = 0) :
    G * J = -(hestenesI J G) := by
  unfold hestenesI
  calc
    G * J = (J * G + G * J) - J * G := by abel
    _ = -(J * G) := by rw [h_anti, zero_sub]

theorem hestenesI_sq {J G : A} (hJ_sq : J * J = 1) (hG_sq : G * G = 1)
    (h_anti : J * G + G * J = 0) :
    hestenesI J G * hestenesI J G = -1 := by
  have hGJ : G * J = -(J * G) := G_mul_J_eq_neg_I h_anti
  unfold hestenesI
  calc
    (J * G) * (J * G) = J * (G * J) * G := by noncomm_ring
    _ = J * (-(J * G)) * G := by rw [hGJ]
    _ = -((J * J) * (G * G)) := by noncomm_ring
    _ = -1 := by rw [hJ_sq, hG_sq]; noncomm_ring

theorem hestenesI_star [StarRing A] {J G : A}
    (hJ_star : star J = J) (hG_star : star G = G) (h_anti : J * G + G * J = 0) :
    star (hestenesI J G) = -(hestenesI J G) := by
  unfold hestenesI
  rw [star_mul, hG_star, hJ_star]
  exact G_mul_J_eq_neg_I h_anti

lemma hestenesI_mul_J {J G : A} (hJ_sq : J * J = 1) (h_anti : J * G + G * J = 0) :
    hestenesI J G * J = -G := by
  have hGJ : G * J = -(J * G) := G_mul_J_eq_neg_I h_anti
  unfold hestenesI
  calc
    (J * G) * J = J * (G * J) := by noncomm_ring
    _ = J * (-(J * G)) := by rw [hGJ]
    _ = -(J * J) * G := by noncomm_ring
    _ = -G := by rw [hJ_sq, neg_one_mul]

lemma J_mul_hestenesI {J G : A} (hJ_sq : J * J = 1) :
    J * hestenesI J G = G := by
  unfold hestenesI
  calc
    J * (J * G) = (J * J) * G := by noncomm_ring
    _ = G := by rw [hJ_sq, one_mul]

lemma G_mul_hestenesI {J G : A} (hG_sq : G * G = 1) (h_anti : J * G + G * J = 0) :
    G * hestenesI J G = -J := by
  have hGJ : G * J = -(J * G) := G_mul_J_eq_neg_I h_anti
  unfold hestenesI
  calc
    G * (J * G) = (G * J) * G := by noncomm_ring
    _ = (-(J * G)) * G := by rw [hGJ]
    _ = -J * (G * G) := by noncomm_ring
    _ = -J := by rw [hG_sq, mul_one]

lemma hestenesI_mul_G {J G : A} (hG_sq : G * G = 1) :
    hestenesI J G * G = J := by
  unfold hestenesI
  calc
    (J * G) * G = J * (G * G) := by noncomm_ring
    _ = J := by rw [hG_sq, mul_one]

/-- Exact `sl₂(ℝ) ≅ so(1, 2)` Lie bracket relations of `{J, G, I = J * G}`. -/
theorem sl2_lie_brackets {J G : A} (hJ_sq : J * J = 1) (hG_sq : G * G = 1)
    (h_anti : J * G + G * J = 0) :
    let I := hestenesI J G
    (J * G - G * J = 2 * I) ∧
    (G * I - I * G = -(2 * J)) ∧
    (I * J - J * I = -(2 * G)) := by
  intro I
  have hGJ : G * J = -I := G_mul_J_eq_neg_I h_anti
  have hGI : G * I = -J := G_mul_hestenesI hG_sq h_anti
  have hIG : I * G = J := hestenesI_mul_G hG_sq
  have hIJ : I * J = -G := hestenesI_mul_J hJ_sq h_anti
  have hJI : J * I = G := J_mul_hestenesI hJ_sq
  refine ⟨?_, ?_, ?_⟩
  · calc
      J * G - G * J = I - (-I) := by rw [hGJ]; rfl
      _ = 2 * I := by noncomm_ring
  · calc
      G * I - I * G = (-J) - J := by rw [hGI, hIG]
      _ = -(2 * J) := by noncomm_ring
  · calc
      I * J - J * I = (-G) - G := by rw [hIJ, hJI]
      _ = -(2 * G) := by noncomm_ring

/-- Parabolic lightcone element `N := J + J * G` is strictly nilpotent (`N² = 0`). -/
theorem nilp_sq_zero {J G : A} (hJ_sq : J * J = 1) (hG_sq : G * G = 1)
    (h_anti : J * G + G * J = 0) :
    hestenesNilp J G * hestenesNilp J G = 0 := by
  have hJI : J * hestenesI J G = G := J_mul_hestenesI hJ_sq
  have hIJ : hestenesI J G * J = -G := hestenesI_mul_J hJ_sq h_anti
  have hIsq : hestenesI J G * hestenesI J G = -1 := hestenesI_sq hJ_sq hG_sq h_anti
  change (J + hestenesI J G) * (J + hestenesI J G) = 0
  calc
    (J + hestenesI J G) * (J + hestenesI J G)
        = J * J + J * hestenesI J G + hestenesI J G * J + hestenesI J G * hestenesI J G := by
          noncomm_ring
    _ = 1 + G + (-G) + (-1) := by rw [hJ_sq, hJI, hIJ, hIsq]
    _ = 0 := by abel

end RingIdentities

section AlgebraOrbits

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- **Spinor Double-Cover Elliptic Hopf Orbit:**
`R_I(θ) J R_I(-θ) = cos(2θ) J - sin(2θ) G`. -/
theorem elliptic_rotor_hopf_orbit {J G : A} (hJ_sq : J * J = 1) (hG_sq : G * G = 1)
    (h_anti : J * G + G * J = 0) (c s : R) :
    let I := hestenesI J G
    let RI := c • (1 : A) + s • I
    let RI' := c • (1 : A) - s • I
    RI * J * RI' = (c * c - s * s) • J - (2 * c * s) • G := by
  intro I RI RI'
  have hIJ : I * J = -G := hestenesI_mul_J hJ_sq h_anti
  have hJI : J * I = G := J_mul_hestenesI hJ_sq
  have hGI : G * I = -J := G_mul_hestenesI hG_sq h_anti
  have hIJI : I * J * I = J := by
    calc
      I * J * I = (-G) * I := by rw [hIJ]
      _ = -(-J) := by rw [neg_mul, hGI]
      _ = J := neg_neg _
  dsimp [RI, RI']
  simp only [add_mul, mul_sub]
  simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hIJI, hIJ, hJI]
  simp only [smul_neg]
  rw [mul_comm s c]
  module

/-- **Hyperbolic Boost Orbit in the `(J, I)` Split Plane:**
`B_G(φ) J B_G(-φ) = cosh(2φ) J - sinh(2φ) I`. -/
theorem hyperbolic_boost_orbit {J G : A} (hG_sq : G * G = 1)
    (h_anti : J * G + G * J = 0) (ch sh : R) :
    let I := hestenesI J G
    let BG := ch • (1 : A) + sh • G
    let BG' := ch • (1 : A) - sh • G
    BG * J * BG' = (ch * ch + sh * sh) • J - (2 * ch * sh) • I := by
  intro I BG BG'
  have hGJ : G * J = -I := G_mul_J_eq_neg_I h_anti
  have hIG : I * G = J := hestenesI_mul_G hG_sq
  have hGJG : G * J * G = -J := by
    calc
      G * J * G = (-I) * G := by rw [hGJ]
      _ = -J := by rw [neg_mul, hIG]
  have hJG : J * G = I := rfl
  dsimp [BG, BG']
  simp only [add_mul, mul_sub]
  simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hGJG, hGJ, hJG]
  simp only [smul_neg]
  rw [mul_comm sh ch]
  module

/-- Direct bridge to `ChiralRealHyperbolicRotor.hyperbolicRotor_conjugate_of_anticommute`:
the real hyperbolic rotor conjugation of `J` along `G` matches `hyperbolic_boost_orbit`. -/
theorem hyperbolicRotor_bridge_boost_orbit {A' : Type*} [Ring A'] [Algebra ℝ A']
    {J G : A'} (hG_sq : G * G = 1) (h_anti : J * G + G * J = 0) (ch sh : ℝ) :
    hyperbolicRotor G ch sh * J * reverseHyperbolicRotor G ch sh =
      (ch * ch + sh * sh) • J - (2 * ch * sh) • hestenesI J G := by
  have h_anti' : G * J + J * G = 0 := by rw [add_comm]; exact h_anti
  rw [hyperbolicRotor_conjugate_of_anticommute G J ch sh hG_sq h_anti']
  rw [G_mul_J_eq_neg_I h_anti, smul_neg, sub_eq_add_neg]

/-- **Exact Quadratic Parabolic Lightcone Orbit:**
`(1 + t N) J (1 - t N) = (1 - 2 t²) J - 2 t G - 2 t² I` (`N = J + I`, `N² = 0`). -/
theorem parabolic_lightcone_orbit {J G : A} (hJ_sq : J * J = 1) (hG_sq : G * G = 1)
    (h_anti : J * G + G * J = 0) (t : R) :
    let I := hestenesI J G
    let N := hestenesNilp J G
    let U := (1 : A) + t • N
    let U' := (1 : A) - t • N
    U * J * U' = (1 - 2 * t * t) • J - (2 * t) • G - (2 * t * t) • I := by
  intro I N U U'
  have hIJ : I * J = -G := hestenesI_mul_J hJ_sq h_anti
  have hJI : J * I = G := J_mul_hestenesI hJ_sq
  have hGJ : G * J = -I := G_mul_J_eq_neg_I h_anti
  have hGI : G * I = -J := G_mul_hestenesI hG_sq h_anti
  have hNJ : N * J = 1 - G := by
    dsimp [N, hestenesNilp]
    change (J + I) * J = 1 - G
    calc
      (J + I) * J = J * J + I * J := by noncomm_ring
      _ = 1 - G := by rw [hJ_sq, hIJ]; abel
  have hJN : J * N = 1 + G := by
    dsimp [N, hestenesNilp]
    change J * (J + I) = 1 + G
    calc
      J * (J + I) = J * J + J * I := by noncomm_ring
      _ = 1 + G := by rw [hJ_sq, hJI]
  have hNJN : N * J * N = 2 • N := by
    dsimp [N, hestenesNilp]
    change (J + I) * J * (J + I) = 2 • (J + I)
    calc
      (J + I) * J * (J + I) = (J * J + I * J) * (J + I) := by noncomm_ring
      _ = (1 - G) * (J + I) := by rw [hJ_sq, hIJ]; noncomm_ring
      _ = J + I - G * J - G * I := by noncomm_ring
      _ = J + I - (-I) - (-J) := by rw [hGJ, hGI]
      _ = 2 • (J + I) := by rw [two_smul]; abel
  dsimp [U, U']
  simp only [add_mul, mul_sub]
  simp only [one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hNJN, hNJ, hJN]
  dsimp [N, hestenesNilp, I, hestenesI]
  simp only [two_smul, smul_add, smul_sub]
  module

theorem parabolic_orbit_norm_invariant (t : R) :
    (1 - 2 * t * t) ^ 2 + (-(2 * t)) ^ 2 - (-(2 * t * t)) ^ 2 = 1 := by
  ring

/-- Quadratic Lorentz norm of an `sl₂(ℝ)` Hestenes–Krein bivector linear combination
`a J + b G + c (J G)` in the split signature `(+1, +1, -1)`. -/
theorem sl2_lorentz_norm_sq {J G : A} (hJ_sq : J * J = 1) (hG_sq : G * G = 1)
    (h_anti : J * G + G * J = 0) (a b c : R) :
    let I := hestenesI J G
    (a • J + b • G + c • I) * (a • J + b • G + c • I) =
      (a * a + b * b - c * c) • (1 : A) := by
  intro I
  have hGJ : G * J = -I := by
    dsimp [I, hestenesI]
    calc G * J = (J * G + G * J) - J * G := by abel
      _ = -(J * G) := by rw [h_anti, zero_sub]
  have hI_sq : I * I = -1 := by
    dsimp [I, hestenesI]
    calc (J * G) * (J * G) = J * (G * J) * G := by noncomm_ring
      _ = J * (-(J * G)) * G := by rw [show G * J = -(J * G) from hGJ]
      _ = -((J * J) * (G * G)) := by noncomm_ring
      _ = -1 := by rw [hJ_sq, hG_sq]; noncomm_ring
  have hIJ : I * J = -G := by
    dsimp [I, hestenesI]
    calc (J * G) * J = J * (G * J) := by noncomm_ring
      _ = J * (-(J * G)) := by rw [show G * J = -(J * G) from hGJ]
      _ = -(J * J) * G := by noncomm_ring
      _ = -G := by rw [hJ_sq]; noncomm_ring
  have hJI : J * I = G := by
    dsimp [I, hestenesI]
    calc J * (J * G) = (J * J) * G := by noncomm_ring
      _ = G := by rw [hJ_sq, one_mul]
  have hGI : G * I = -J := by
    dsimp [I, hestenesI]
    calc G * (J * G) = (G * J) * G := by noncomm_ring
      _ = (-(J * G)) * G := by rw [show G * J = -(J * G) from hGJ]
      _ = -J * (G * G) := by noncomm_ring
      _ = -J := by rw [hG_sq, mul_one]
  have hIG : I * G = J := by
    dsimp [I, hestenesI]
    calc (J * G) * G = J * (G * G) := by noncomm_ring
      _ = J := by rw [hG_sq, mul_one]
  have hJG : J * G = I := rfl
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hJ_sq, hG_sq, hI_sq, hJG, hGJ, hJI, hIJ, hGI, hIG]
  simp only [smul_neg]
  module

end AlgebraOrbits

/-! #### Concrete `M₂(ℝ)` Hestenes–Krein Triple, Closed T16 Witness & Owner Bridges -/

/-- Canonical `2 × 2` real Krein metric involution `J₂ = diag(1, -1)`. -/
def hestenesJ2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Canonical `2 × 2` real hyperbolic boost generator `G₂ = [[0, 1], [1, 0]]`. -/
def hestenesG2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Explicit closed Trap T16 non-commutativity witness in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem hestenes_mat2_noncomm : hestenesJ2 * hestenesG2 ≠ hestenesG2 * hestenesJ2 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [hestenesJ2, hestenesG2, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem hestenesJ2_sq : hestenesJ2 * hestenesJ2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [hestenesJ2, Matrix.mul_apply, Fin.sum_univ_two]

theorem hestenesG2_sq : hestenesG2 * hestenesG2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [hestenesG2, Matrix.mul_apply, Fin.sum_univ_two]

theorem hestenesJ2_star : star hestenesJ2 = hestenesJ2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [hestenesJ2]

theorem hestenesG2_star : star hestenesG2 = hestenesG2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [hestenesG2]

theorem hestenesJ2_G2_anti : hestenesJ2 * hestenesG2 + hestenesG2 * hestenesJ2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [hestenesJ2, hestenesG2, Matrix.mul_apply, Fin.sum_univ_two]

/-- The `2 × 2` real Hestenes–Krein generator `2 • J₂ + G₂` (or general linear combination)
matches the `sl₂` Riccati vector field on `ThermodynamicSL2MobiusFlow`:
at `(translation, dilation, specialConformal) = (1, 1, 1)` the generator matrix is
`J₂ + G₂ = [[1, 1], [1, -1]]`. -/
theorem hestenes_thermodynamicSL2_generator_bridge :
    (thermodynamicSL2Generator 1 1 1).matrix =
      (hestenesJ2 + hestenesG2).map (fun r : ℝ => (r : ℂ)) := by
  rw [thermodynamicSL2Generator_matrix]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hestenesJ2, hestenesG2]

/-- The doubled Cayley–Hestenes–Krein carrier `CayleyDoubledEnd` satisfies the same
`sl₂(ℝ)` Lie bracket laws for `(J, G) = (cayleyKreinEta, H cayleyHestenesKreinDatum)`. -/
theorem cayleyHestenes_sl2_lie_brackets :
    let J : CayleyDoubledEnd := cayleyKreinEta
    let G : CayleyDoubledEnd := HestenesKreinSplitQuaternionBridge.H cayleyHestenesKreinDatum
    let I := hestenesI J G
    (J * G - G * J = 2 * I) ∧
    (G * I - I * G = -(2 * J)) ∧
    (I * J - J * I = -(2 * G)) := by
  have hAnti : cayleyKreinEta * HestenesKreinSplitQuaternionBridge.H cayleyHestenesKreinDatum +
      HestenesKreinSplitQuaternionBridge.H cayleyHestenesKreinDatum * cayleyKreinEta = 0 := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    change (cayleyKreinEta * (cayleyHestenesK * cayleyKreinEta)) (a, b) +
      ((cayleyHestenesK * cayleyKreinEta) * cayleyKreinEta) (a, b) = 0
    ext <;> simp [cayleyKreinEta, cayleyHestenesK,
      CayleyConjugationExteriorDualityBridge.middleSignFlip]
  exact sl2_lie_brackets cayleyKreinEta_sq cayleyHestenesKrein_H_sq hAnti

/-- Pointwise coordinate bridge to `KreinParaKahlerTwinWaveBridge.PairState`:
`hestenesJ2` acts as `-kreinSign`, `hestenesG2` acts as `paraSwap`, and `hestenesI hestenesJ2 hestenesG2`
acts as `-symplecticComplex`. -/
theorem pairState_hestenes_action (u : PairState) :
    let v : Fin 2 → ℝ := ![u.1, u.2]
    let wJ := hestenesJ2.mulVec v
    let wG := hestenesG2.mulVec v
    let wI := (hestenesI hestenesJ2 hestenesG2).mulVec v
    (wJ 0, wJ 1) = -(kreinSign u) ∧
    (wG 0, wG 1) = paraSwap u ∧
    (wI 0, wI 1) = -(symplecticComplex u) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;>
    simp [hestenesJ2, hestenesG2, hestenesI, kreinSign, paraSwap, symplecticComplex,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end HestenesKreinSL2Bivectors

/-! ### 2. Twisted Split Hopf Fibration (`π(g) = g Z₀ (Z₀ g⋆ Z₀) = g g⋆ Z₀`) -/

section TwistedSplitHopfFibration

section RingHopf

variable {A : Type*} [Ring A] [StarRing A]

/-- Twisted Split Hopf projection `π(g) := g Z₀ (Z₀ g⋆ Z₀)` over an indefinite Krein
involution `Z₀` (`Z₀² = 1`, `Z₀⋆ = Z₀`). -/
def splitHopfProj (Z₀ g : A) : A := g * Z₀ * (Z₀ * star g * Z₀)

theorem splitHopfProj_eq_mul_star (Z₀ g : A) (hZ₀ : Z₀ * Z₀ = 1) :
    splitHopfProj Z₀ g = g * star g * Z₀ := by
  unfold splitHopfProj
  calc
    g * Z₀ * (Z₀ * star g * Z₀) = g * (Z₀ * Z₀) * star g * Z₀ := by noncomm_ring
    _ = g * star g * Z₀ := by rw [hZ₀, mul_one]

/-- Involution property `π(g)² = 1` requiring BOTH left (`hgL`) and right (`hgR`)
`Z₀`-unitarity so `Z₀ g⋆ Z₀` is a genuine two-sided inverse of `g`. -/
theorem splitHopfProj_sq_one {Z₀ g : A} (hZ₀ : Z₀ * Z₀ = 1)
    (hgL : star g * Z₀ * g = Z₀) (hgR : g * Z₀ * star g = Z₀) :
    splitHopfProj Z₀ g * splitHopfProj Z₀ g = 1 := by
  have hg_inv_L : (Z₀ * star g * Z₀) * g = 1 := by
    calc
      (Z₀ * star g * Z₀) * g = Z₀ * (star g * Z₀ * g) := by noncomm_ring
      _ = Z₀ * Z₀ := by rw [hgL]
      _ = 1 := hZ₀
  have hg_inv_R : g * (Z₀ * star g * Z₀) = 1 := by
    calc
      g * (Z₀ * star g * Z₀) = (g * Z₀ * star g) * Z₀ := by noncomm_ring
      _ = Z₀ * Z₀ := by rw [hgR]
      _ = 1 := hZ₀
  unfold splitHopfProj
  calc
    (g * Z₀ * (Z₀ * star g * Z₀)) * (g * Z₀ * (Z₀ * star g * Z₀))
        = g * Z₀ * ((Z₀ * star g * Z₀) * g) * Z₀ * (Z₀ * star g * Z₀) := by noncomm_ring
    _ = g * (Z₀ * Z₀) * (Z₀ * star g * Z₀) := by rw [hg_inv_L]; noncomm_ring
    _ = g * (Z₀ * star g * Z₀) := by rw [hZ₀, mul_one]
    _ = 1 := hg_inv_R

/-- Krein self-adjointness of the split Hopf projection: `Z₀ π(g)⋆ Z₀ = π(g)`. -/
theorem splitHopfProj_krein_selfAdjoint {Z₀ g : A}
    (hZ₀ : Z₀ * Z₀ = 1) (hZ₀star : star Z₀ = Z₀) :
    Z₀ * star (splitHopfProj Z₀ g) * Z₀ = splitHopfProj Z₀ g := by
  rw [splitHopfProj_eq_mul_star Z₀ g hZ₀]
  calc
    Z₀ * star (g * star g * Z₀) * Z₀
        = Z₀ * (star Z₀ * star (g * star g)) * Z₀ := by rw [star_mul]
    _ = (Z₀ * Z₀) * (g * star g) * Z₀ := by rw [hZ₀star, star_mul, star_star]; noncomm_ring
    _ = g * star g * Z₀ := by rw [hZ₀, one_mul]

/-- Exact Cartan fiber invariance `π(g u) = π(g)` for `Z₀`-commuting `Z₀`-isometries `u`. -/
theorem splitHopfProj_fiber_invariant {Z₀ g u : A}
    (hZ₀ : Z₀ * Z₀ = 1)
    (hu_comm : u * Z₀ = Z₀ * u)
    (huR : u * Z₀ * star u = Z₀) :
    splitHopfProj Z₀ (g * u) = splitHopfProj Z₀ g := by
  have hu_unit : u * star u = 1 := by
    calc
      u * star u = (Z₀ * Z₀) * u * star u := by rw [hZ₀, one_mul]
      _ = Z₀ * ((Z₀ * u) * star u) := by noncomm_ring
      _ = Z₀ * ((u * Z₀) * star u) := by rw [← hu_comm]
      _ = Z₀ * Z₀ := by rw [huR]
      _ = 1 := hZ₀
  rw [splitHopfProj_eq_mul_star Z₀ (g * u) hZ₀, splitHopfProj_eq_mul_star Z₀ g hZ₀, star_mul]
  calc
    (g * u) * (star u * star g) * Z₀
        = g * (u * star u) * star g * Z₀ := by noncomm_ring
    _ = g * star g * Z₀ := by rw [hu_unit, mul_one]

/-- Principal bundle left-equivariance of the twisted split Hopf projection along `U(Z₀)`:
`h * (Z₀ * star h * Z₀) = 1` and `splitHopfProj Z₀ (h * g) = h * splitHopfProj Z₀ g * (Z₀ * star h * Z₀)`. -/
theorem splitHopfProj_equivariant {Z₀ g h : A} (hZ₀ : Z₀ * Z₀ = 1)
    (hhR : h * Z₀ * star h = Z₀) :
    h * (Z₀ * star h * Z₀) = 1 ∧
    splitHopfProj Z₀ (h * g) = h * splitHopfProj Z₀ g * (Z₀ * star h * Z₀) := by
  constructor
  · calc h * (Z₀ * star h * Z₀) = (h * Z₀ * star h) * Z₀ := by noncomm_ring
      _ = Z₀ * Z₀ := by rw [hhR]
      _ = 1 := hZ₀
  · rw [splitHopfProj_eq_mul_star Z₀ (h * g) hZ₀, splitHopfProj_eq_mul_star Z₀ g hZ₀, star_mul]
    calc (h * g) * (star g * star h) * Z₀
        = h * (g * star g) * (Z₀ * Z₀) * star h * Z₀ := by rw [hZ₀]; noncomm_ring
      _ = h * (g * star g * Z₀) * (Z₀ * star h * Z₀) := by noncomm_ring

/-- Instantiation of `ModularDoubledRealHopf` (from `ModularDoubledRealHopfFibration`)
by the split Hopf projection `splitHopfProj Z₀`, with total modular twist `g ↦ Z₀ * g`
and base Krein twist `b ↦ Z₀ * b * Z₀`. -/
def splitHopfModularFibration (Z₀ : A) (hZ₀ : Z₀ * Z₀ = 1) (hZ₀star : star Z₀ = Z₀) :
    ModularDoubledRealHopf where
  Total := A
  Base := A
  projection := splitHopfProj Z₀
  modularTwist := fun g => Z₀ * g
  baseTwist := fun b => Z₀ * b * Z₀
  modularTwist_involutive := fun g => by
    calc
      Z₀ * (Z₀ * g) = (Z₀ * Z₀) * g := by noncomm_ring
      _ = g := by rw [hZ₀, one_mul]
  baseTwist_involutive := fun b => by
    calc
      Z₀ * (Z₀ * b * Z₀) * Z₀ = (Z₀ * Z₀) * b * (Z₀ * Z₀) := by noncomm_ring
      _ = b := by rw [hZ₀, one_mul, mul_one]
  projection_twist := fun g => by
    rw [splitHopfProj_eq_mul_star Z₀ (Z₀ * g) hZ₀, splitHopfProj_eq_mul_star Z₀ g hZ₀]
    rw [star_mul, hZ₀star]
    noncomm_ring

end RingHopf

/-- **Concrete `2 × 2` Hyperbolic Boost Witness (E11 Guard):**
For `Z₀ = hestenesJ2 = diag(1, -1)` and the hyperbolic boost `g = !![5/4, 3/4; 3/4, 5/4]`
(`g⋆ Z₀ g = Z₀`, `g Z₀ g⋆ = Z₀`), `splitHopfProj Z₀ g` is **Krein self-adjoint**
(`Z₀ * star (π(g)) * Z₀ = π(g)`) and **NOT Hilbert self-adjoint** (`star (π(g)) ≠ π(g)`). -/
theorem splitHopfProj_hyperbolic_not_hilbert_selfAdjoint :
    let g : Matrix (Fin 2) (Fin 2) ℝ := !![(5 / 4 : ℝ), 3 / 4; 3 / 4, 5 / 4]
    star g * hestenesJ2 * g = hestenesJ2 ∧
    g * hestenesJ2 * star g = hestenesJ2 ∧
    splitHopfProj hestenesJ2 g * splitHopfProj hestenesJ2 g = 1 ∧
    hestenesJ2 * star (splitHopfProj hestenesJ2 g) * hestenesJ2 = splitHopfProj hestenesJ2 g ∧
    star (splitHopfProj hestenesJ2 g) ≠ splitHopfProj hestenesJ2 g := by
  intro g
  have hgL : star g * hestenesJ2 * g = hestenesJ2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [g, hestenesJ2, Matrix.mul_apply, Fin.sum_univ_two]
  have hgR : g * hestenesJ2 * star g = hestenesJ2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [g, hestenesJ2, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hgL, hgR,
    splitHopfProj_sq_one hestenesJ2_sq hgL hgR,
    splitHopfProj_krein_selfAdjoint hestenesJ2_sq hestenesJ2_star, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [splitHopfProj, g, hestenesJ2, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] at h01
  norm_num at h01

/-- Bridge to `PeircePotapovGinzburg.boostMatrix`: every `boostMatrix φ` satisfies
`splitHopfProj hestenesJ2 (boostMatrix φ) * splitHopfProj hestenesJ2 (boostMatrix φ) = 1`
and is Krein self-adjoint with respect to `hestenesJ2 = cartanInvolution pgE00`. -/
theorem splitHopfProj_boostMatrix_krein (φ : ℝ) :
    splitHopfProj hestenesJ2 (boostMatrix φ) * splitHopfProj hestenesJ2 (boostMatrix φ) = 1 ∧
    hestenesJ2 * star (splitHopfProj hestenesJ2 (boostMatrix φ)) * hestenesJ2 =
      splitHopfProj hestenesJ2 (boostMatrix φ) := by
  have hZ₀_eq : hestenesJ2 = cartanInvolution pgE00 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [hestenesJ2, cartanInvolution, complementIdempotent, pgE00]
  have hgL : star (boostMatrix φ) * hestenesJ2 * boostMatrix φ = hestenesJ2 := by
    rw [hZ₀_eq]
    exact boost_j_isometry φ
  have hgR : boostMatrix φ * hestenesJ2 * star (boostMatrix φ) = hestenesJ2 := by
    have hstar : star (boostMatrix φ) = boostMatrix φ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [boostMatrix]
    rw [hstar]
    simpa [hstar] using hgL
  exact ⟨splitHopfProj_sq_one hestenesJ2_sq hgL hgR,
    splitHopfProj_krein_selfAdjoint hestenesJ2_sq hestenesJ2_star⟩

/-- Bridge to `SplitOctonionHopfNullCone`: the normalized split-octonion Hopf map
`hopfHermitian` intertwines argument swapping with `exchange` on the determinant null cone,
yielding a `ModularDoubledRealHopf` shadow over `HermitianCoordinates`. -/
def splitOctonionExchangeModularFibration : ModularDoubledRealHopf where
  Total := ZornVectorMatrixExplicit.ZornCoord × ZornVectorMatrixExplicit.ZornCoord
  Base := HermitianCoordinates
  projection := fun v => hopfHermitian v.1 v.2
  modularTwist := fun v => (v.2, v.1)
  baseTwist := exchange
  modularTwist_involutive := fun v => by cases v; rfl
  baseTwist_involutive := exchange_involutive
  projection_twist := fun v => hopfHermitian_swap v.1 v.2

end TwistedSplitHopfFibration

/-! ### 3. Potapov–Ginzburg Compactification of Loxodromic Modes `R_I(θ) B_G(φ)` -/

section LoxodromicPotapovCompactification

variable {R A : Type*} [CommRing R] [StarRing R] [TrivialStar R]
  [Ring A] [StarRing A] [Algebra R A] [StarModule R A]

/-- Exact Potapov–Ginzburg compactification of a noncompact loxodromic operator
`g = R_I(θ) B_G(φ)` (`RI * RI_inv = 1`, `BG = ch • 1 + sh • G` with Peirce-odd `G² = 1`)
into the compact unitary `U = sech • (RI * P + RI_inv * Q) + tanh • (P G Q - Q G P)`. -/
theorem loxodromic_pg_compactification
    {P G RI RI_inv : A} {ch sh sech tanh : R}
    (hP : P * P = P) (hPstar : star P = P)
    (hG_sq : G * G = 1) (hG_star : star G = G)
    (hPGP : P * G * P = 0) (hQGQ : (1 - P) * G * (1 - P) = 0)
    (hRI_star : star RI = RI_inv)
    (hRI_L : RI_inv * RI = 1) (hRI_R : RI * RI_inv = 1)
    (hRI_P : RI * P = P * RI) (hRI_G : RI * G = G * RI)
    (hch_sech : ch * sech = 1) (hsh_sech : sh * sech = tanh)
    (hhyp : ch * ch - sh * sh = 1) :
    let Q := 1 - P
    let g := RI * (ch • (1 : A) + sh • G)
    let pgDen := Q * g + P
    let pgNum := P * g + Q
    let Binv := P - tanh • (Q * G * P) + sech • (RI_inv * Q)
    let U := sech • (RI * P + RI_inv * Q) + tanh • (P * G * Q - Q * G * P)
    pgDen * Binv = 1 ∧ Binv * pgDen = 1 ∧ pgNum * Binv = U ∧
      star U * U = 1 ∧ U * star U = 1 := by
  intro Q g pgDen pgNum Binv U
  have hQ_idem : Q * Q = Q := by
    dsimp [Q]
    calc
      (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; noncomm_ring
  have hPQ : P * Q = 0 := by
    dsimp [Q]; calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQP : Q * P = 0 := by
    dsimp [Q]; calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hQ_star : star Q = Q := by
    dsimp [Q]; rw [star_sub, star_one, hPstar]
  have hG_split : G = P * G * Q + Q * G * P := by
    calc
      G = (P + Q) * G * (P + Q) := by
          have : P + Q = 1 := by dsimp [Q]; abel
          rw [this, one_mul, mul_one]
      _ = P * G * P + P * G * Q + Q * G * P + Q * G * Q := by noncomm_ring
      _ = P * G * Q + Q * G * P := by rw [hPGP, hQGQ]; noncomm_ring
  have hPGQGP : P * G * Q * G * P = P := by
    calc
      P * G * Q * G * P = P * G * (1 - P) * G * P := rfl
      _ = P * (G * G) * P - (P * G * P) * (G * P) := by noncomm_ring
      _ = P * 1 * P - 0 * (G * P) := by rw [hG_sq, hPGP]
      _ = P := by rw [mul_one, zero_mul, sub_zero, hP]
  have hQGPGQ : Q * G * P * G * Q = Q := by
    calc
      Q * G * P * G * Q = Q * G * (1 - Q) * G * Q := by
          have : P = 1 - Q := by dsimp [Q]; abel
          rw [← this]
      _ = Q * (G * G) * Q - (Q * G * Q) * (G * Q) := by noncomm_ring
      _ = Q * 1 * Q - 0 * (G * Q) := by rw [hG_sq, hQGQ]
      _ = Q := by rw [mul_one, zero_mul, sub_zero, hQ_idem]
  have hRI_Q : RI * Q = Q * RI := by
    dsimp [Q]
    calc
      RI * (1 - P) = RI - RI * P := by noncomm_ring
      _ = RI - P * RI := by rw [hRI_P]
      _ = (1 - P) * RI := by noncomm_ring
  have hRIinv_P : RI_inv * P = P * RI_inv := by
    have h := congrArg star hRI_P
    rw [star_mul, star_mul, hRI_star, hPstar] at h
    exact h.symm
  have hRIinv_Q : RI_inv * Q = Q * RI_inv := by
    dsimp [Q]
    calc
      RI_inv * (1 - P) = RI_inv - RI_inv * P := by noncomm_ring
      _ = RI_inv - P * RI_inv := by rw [hRIinv_P]
      _ = (1 - P) * RI_inv := by noncomm_ring
  have hRIinv_G : RI_inv * G = G * RI_inv := by
    have h := congrArg star hRI_G
    rw [star_mul, star_mul, hRI_star, hG_star] at h
    exact h.symm
  have hsech_sub_sh_tanh : ch - sh * tanh = sech := by
    calc
      ch - sh * tanh = ch * (ch * sech) - sh * (sh * sech) := by
          rw [hch_sech, mul_one, hsh_sech]
      _ = (ch * ch - sh * sh) * sech := by ring
      _ = sech := by rw [hhyp, one_mul]
  have hcirc : sech * sech + tanh * tanh = 1 := by
    have hch2 : 1 + sh * sh = ch * ch := by
      calc
        1 + sh * sh = (ch * ch - sh * sh) + sh * sh := by rw [hhyp]
        _ = ch * ch := by ring
    calc
      sech * sech + tanh * tanh
          = sech * sech + (sh * sech) * (sh * sech) := by rw [hsh_sech]
      _ = (1 + sh * sh) * (sech * sech) := by ring
      _ = (ch * ch) * (sech * sech) := by rw [hch2]
      _ = (ch * sech) * (ch * sech) := by ring
      _ = 1 := by rw [hch_sech, mul_one]
  have hch_tanh : ch * tanh = sh := by
    calc
      ch * tanh = ch * (sh * sech) := by rw [hsh_sech]
      _ = (ch * sech) * sh := by ring
      _ = sh := by rw [hch_sech, one_mul]
  have hDen_eq : pgDen = P + ch • (RI * Q) + sh • (RI * (Q * G * P)) := by
    dsimp [pgDen, g]
    have hQG : Q * G = Q * G * P := by
      calc
        Q * G = Q * (P * G * Q + Q * G * P) := by rw [← hG_split]
        _ = (Q * P) * G * Q + (Q * Q) * G * P := by noncomm_ring
        _ = Q * G * P := by rw [hQP, hQ_idem]; noncomm_ring
    have hQRIG : Q * (RI * G) = RI * (Q * G * P) := by
      calc
        Q * (RI * G) = (Q * RI) * G := by noncomm_ring
        _ = (RI * Q) * G := by rw [hRI_Q]
        _ = RI * (Q * G) := by noncomm_ring
        _ = RI * (Q * G * P) := congrArg (RI * ·) hQG
    simp only [mul_add, mul_smul_comm, mul_one]
    rw [← hRI_Q, hQRIG]
    abel
  have hNum_eq : pgNum = ch • (RI * P) + sh • (RI * (P * G * Q)) + Q := by
    dsimp [pgNum, g]
    have hPG : P * G = P * G * Q := by
      calc
        P * G = P * (P * G * Q + Q * G * P) := by rw [← hG_split]
        _ = (P * P) * G * Q + (P * Q) * G * P := by noncomm_ring
        _ = P * G * Q := by rw [hP, hPQ]; noncomm_ring
    have hPRIG : P * (RI * G) = RI * (P * G * Q) := by
      calc
        P * (RI * G) = (P * RI) * G := by noncomm_ring
        _ = (RI * P) * G := by rw [hRI_P]
        _ = RI * (P * G) := by noncomm_ring
        _ = RI * (P * G * Q) := congrArg (RI * ·) hPG
    simp only [mul_add, mul_smul_comm, mul_one]
    rw [← hRI_P, hPRIG]
  have hDenR : pgDen * Binv = 1 := by
    rw [hDen_eq]
    dsimp [Binv]
    simp only [add_mul, mul_add, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have t1 : P * (Q * G * P) = 0 := by
      calc P * (Q * G * P) = (P * Q) * G * P := by noncomm_ring
        _ = 0 := by rw [hPQ, zero_mul, zero_mul]
    have t2 : P * (RI_inv * Q) = 0 := by
      calc P * (RI_inv * Q) = P * (Q * RI_inv) := by rw [hRIinv_Q]
        _ = (P * Q) * RI_inv := by noncomm_ring
        _ = 0 := by rw [hPQ, zero_mul]
    have t3 : (RI * Q) * P = 0 := by
      calc (RI * Q) * P = RI * (Q * P) := by noncomm_ring
        _ = 0 := by rw [hQP, mul_zero]
    have t4 : (RI * Q) * (Q * G * P) = RI * (Q * G * P) := by
      calc (RI * Q) * (Q * G * P) = RI * ((Q * Q) * G * P) := by noncomm_ring
        _ = RI * (Q * G * P) := by rw [hQ_idem]
    have t5 : (RI * Q) * (RI_inv * Q) = Q := by
      calc (RI * Q) * (RI_inv * Q) = RI * (Q * RI_inv) * Q := by noncomm_ring
        _ = RI * (RI_inv * Q) * Q := by rw [← hRIinv_Q]
        _ = (RI * RI_inv) * (Q * Q) := by noncomm_ring
        _ = Q := by rw [hRI_R, hQ_idem, one_mul]
    have t6 : (RI * (Q * G * P)) * P = RI * (Q * G * P) := by
      calc (RI * (Q * G * P)) * P = RI * (Q * G * (P * P)) := by noncomm_ring
        _ = RI * (Q * G * P) := by rw [hP]
    have t7 : (RI * (Q * G * P)) * (Q * G * P) = 0 := by
      calc (RI * (Q * G * P)) * (Q * G * P)
          = RI * (Q * G * (P * Q) * G * P) := by noncomm_ring
        _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul, mul_zero]
    have t8 : (RI * (Q * G * P)) * (RI_inv * Q) = 0 := by
      calc (RI * (Q * G * P)) * (RI_inv * Q)
          = RI * (Q * G * P * (Q * RI_inv)) := by rw [hRIinv_Q]; noncomm_ring
        _ = RI * (Q * G * (P * Q) * RI_inv) := by noncomm_ring
        _ = 0 := by rw [hPQ, mul_zero, zero_mul, mul_zero]
    rw [hP, t1, t2, t3, t4, t5, t6, t7, t8]
    rw [mul_comm tanh ch, mul_comm sech ch, hch_tanh, hch_sech]
    simp only [smul_zero, one_smul]
    dsimp [Q]; abel
  have hDenL : Binv * pgDen = 1 := by
    rw [hDen_eq]
    dsimp [Binv]
    simp only [add_mul, sub_mul, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have s1 : P * (RI * Q) = 0 := by
      calc P * (RI * Q) = P * (Q * RI) := by rw [hRI_Q]
        _ = (P * Q) * RI := by noncomm_ring
        _ = 0 := by rw [hPQ, zero_mul]
    have s2 : P * (RI * (Q * G * P)) = 0 := by
      calc P * (RI * (Q * G * P)) = (P * (RI * Q)) * (G * P) := by noncomm_ring
        _ = 0 := by rw [s1, zero_mul]
    have s3 : (Q * G * P) * P = Q * G * P := by
      calc (Q * G * P) * P = Q * G * (P * P) := by noncomm_ring
        _ = Q * G * P := by rw [hP]
    have s4 : (Q * G * P) * (RI * Q) = 0 := by
      calc (Q * G * P) * (RI * Q) = Q * G * (P * (RI * Q)) := by noncomm_ring
        _ = 0 := by rw [s1, mul_zero]
    have s5 : (Q * G * P) * (RI * (Q * G * P)) = 0 := by
      calc (Q * G * P) * (RI * (Q * G * P))
          = Q * G * (P * (RI * Q)) * (G * P) := by noncomm_ring
        _ = 0 := by rw [s1, mul_zero, zero_mul]
    have s6 : (RI_inv * Q) * P = 0 := by
      calc (RI_inv * Q) * P = RI_inv * (Q * P) := by noncomm_ring
        _ = 0 := by rw [hQP, mul_zero]
    have s7 : (RI_inv * Q) * (RI * Q) = Q := by
      calc (RI_inv * Q) * (RI * Q) = RI_inv * (Q * RI) * Q := by noncomm_ring
        _ = RI_inv * (RI * Q) * Q := by rw [← hRI_Q]
        _ = (RI_inv * RI) * (Q * Q) := by noncomm_ring
        _ = Q := by rw [hRI_L, hQ_idem, one_mul]
    have s8 : (RI_inv * Q) * (RI * (Q * G * P)) = Q * G * P := by
      calc (RI_inv * Q) * (RI * (Q * G * P))
          = ((RI_inv * Q) * (RI * Q)) * (G * P) := by noncomm_ring
        _ = Q * G * P := by rw [s7]; noncomm_ring
    rw [hP, s1, s2, s3, s4, s5, s6, s7, s8, hch_tanh, hch_sech, hsh_sech]
    simp only [smul_zero, one_smul]
    dsimp [Q]; abel
  have hNumU : pgNum * Binv = U := by
    rw [hNum_eq]
    dsimp [Binv, U]
    simp only [add_mul, mul_add, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have u1 : (RI * P) * P = RI * P := by rw [mul_assoc, hP]
    have u2 : (RI * P) * (Q * G * P) = 0 := by
      calc (RI * P) * (Q * G * P) = RI * (P * Q) * G * P := by noncomm_ring
        _ = 0 := by rw [hPQ, mul_zero, zero_mul, zero_mul]
    have u3 : (RI * P) * (RI_inv * Q) = 0 := by
      calc (RI * P) * (RI_inv * Q) = RI * (P * RI_inv) * Q := by noncomm_ring
        _ = RI * (RI_inv * P) * Q := by rw [← hRIinv_P]
        _ = (RI * RI_inv) * (P * Q) := by noncomm_ring
        _ = 0 := by rw [hPQ, mul_zero]
    have u4 : (RI * (P * G * Q)) * P = 0 := by
      calc (RI * (P * G * Q)) * P = RI * P * G * (Q * P) := by noncomm_ring
        _ = 0 := by rw [hQP, mul_zero]
    have u5 : (RI * (P * G * Q)) * (Q * G * P) = RI * P := by
      calc (RI * (P * G * Q)) * (Q * G * P)
          = RI * (P * G * (Q * Q) * G * P) := by noncomm_ring
        _ = RI * P := by rw [hQ_idem, hPGQGP]
    have u6 : (RI * (P * G * Q)) * (RI_inv * Q) = P * G * Q := by
      calc (RI * (P * G * Q)) * (RI_inv * Q)
          = RI * P * G * (Q * RI_inv) * Q := by noncomm_ring
        _ = RI * P * G * (RI_inv * Q) * Q := by rw [← hRIinv_Q]
        _ = RI * P * (G * RI_inv) * (Q * Q) := by noncomm_ring
        _ = RI * (P * RI_inv) * G * Q := by rw [← hRIinv_G, hQ_idem]; noncomm_ring
        _ = (RI * RI_inv) * P * G * Q := by rw [← hRIinv_P]; noncomm_ring
        _ = P * G * Q := by rw [hRI_R, one_mul]
    have u7 : Q * (Q * G * P) = Q * G * P := by
      calc Q * (Q * G * P) = (Q * Q) * G * P := by noncomm_ring
        _ = Q * G * P := by rw [hQ_idem]
    have u8 : Q * (RI_inv * Q) = RI_inv * Q := by
      calc Q * (RI_inv * Q) = (Q * RI_inv) * Q := by noncomm_ring
        _ = (RI_inv * Q) * Q := by rw [← hRIinv_Q]
        _ = RI_inv * (Q * Q) := by noncomm_ring
        _ = RI_inv * Q := by rw [hQ_idem]
    rw [u1, u2, u3, u4, u5, u6, hQP, u7, u8]
    rw [mul_comm sech sh, hsh_sech]
    simp only [smul_zero]
    have hcoeff : ch - tanh * sh = sech := by
      rw [mul_comm tanh sh]
      exact hsech_sub_sh_tanh
    calc
      ch • (RI * P) + 0 + 0 - (0 + (tanh * sh) • (RI * P) + tanh • (Q * G * P)) +
          (0 + tanh • (P * G * Q) + sech • (RI_inv * Q))
          = (ch - tanh * sh) • (RI * P) + sech • (RI_inv * Q) +
            tanh • (P * G * Q - Q * G * P) := by module
      _ = sech • (RI * P + RI_inv * Q) + tanh • (P * G * Q - Q * G * P) := by
          rw [hcoeff, smul_add]
  have hstarU : star U = sech • (RI_inv * P + RI * Q) + tanh • (Q * G * P - P * G * Q) := by
    dsimp [U]
    rw [star_add, star_smul, star_smul, star_add, star_sub, star_mul, star_mul,
        star_mul, star_mul, star_mul, star_mul, hRI_star, hPstar, hQ_star, hG_star]
    have hRIinv_star : star RI_inv = RI := by rw [← hRI_star, star_star]
    rw [hRIinv_star, hRIinv_P, hRI_Q]
    simp only [star_trivial]
    congr 2
    noncomm_ring
  have hU_unitL : star U * U = 1 := by
    rw [hstarU]
    dsimp [U]
    simp only [add_mul, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have a1 : (RI_inv * P + RI * Q) * (RI * P + RI_inv * Q) = P + Q := by
      calc (RI_inv * P + RI * Q) * (RI * P + RI_inv * Q)
          = RI_inv * (P * RI) * P + RI_inv * (P * RI_inv) * Q +
            RI * (Q * RI) * P + RI * (Q * RI_inv) * Q := by noncomm_ring
        _ = (RI_inv * RI) * (P * P) + RI_inv * RI_inv * (P * Q) +
            RI * RI * (Q * P) + (RI * RI_inv) * (Q * Q) := by
            rw [← hRI_P, ← hRIinv_P, ← hRI_Q, ← hRIinv_Q]; noncomm_ring
        _ = P + Q := by rw [hRI_L, hRI_R, hP, hQ_idem, hPQ, hQP]; noncomm_ring
    have a2 : (RI_inv * P + RI * Q) * (P * G * Q - Q * G * P) +
        (Q * G * P - P * G * Q) * (RI * P + RI_inv * Q) = 0 := by
      have t1 : Q * G * P * (RI * P) = Q * G * P * RI := by
        calc Q * G * P * (RI * P) = Q * G * P * (P * RI) := by rw [hRI_P]
          _ = Q * G * (P * P) * RI := by noncomm_ring
          _ = Q * G * P * RI := by rw [hP]
      have t2 : P * G * Q * (RI * P) = 0 := by
        calc P * G * Q * (RI * P) = P * G * Q * (P * RI) := by rw [hRI_P]
          _ = P * G * (Q * P) * RI := by noncomm_ring
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      have t3 : Q * G * P * (RI_inv * Q) = 0 := by
        calc Q * G * P * (RI_inv * Q) = Q * G * P * (Q * RI_inv) := by rw [hRIinv_Q]
          _ = Q * G * (P * Q) * RI_inv := by noncomm_ring
          _ = 0 := by rw [hPQ, mul_zero, zero_mul]
      have t4 : P * G * Q * (RI_inv * Q) = P * G * Q * RI_inv := by
        calc P * G * Q * (RI_inv * Q) = P * G * Q * (Q * RI_inv) := by rw [hRIinv_Q]
          _ = P * G * (Q * Q) * RI_inv := by noncomm_ring
          _ = P * G * Q * RI_inv := by rw [hQ_idem]
      have c1 : RI_inv * P * G * Q = P * G * Q * RI_inv := by
        calc RI_inv * P * G * Q = (P * RI_inv) * G * Q := by rw [hRIinv_P]
          _ = P * (RI_inv * G) * Q := by noncomm_ring
          _ = P * (G * RI_inv) * Q := by rw [hRIinv_G]
          _ = P * G * (RI_inv * Q) := by noncomm_ring
          _ = P * G * (Q * RI_inv) := by rw [hRIinv_Q]
          _ = P * G * Q * RI_inv := by noncomm_ring
      have c2 : RI * Q * G * P = Q * G * P * RI := by
        calc RI * Q * G * P = (Q * RI) * G * P := by rw [hRI_Q]
          _ = Q * (RI * G) * P := by noncomm_ring
          _ = Q * (G * RI) * P := by rw [hRI_G]
          _ = Q * G * (RI * P) := by noncomm_ring
          _ = Q * G * (P * RI) := by rw [hRI_P]
          _ = Q * G * P * RI := by noncomm_ring
      calc (RI_inv * P + RI * Q) * (P * G * Q - Q * G * P) +
           (Q * G * P - P * G * Q) * (RI * P + RI_inv * Q)
          = RI_inv * (P * P) * G * Q - RI_inv * (P * Q) * G * P +
            RI * (Q * P) * G * Q - RI * (Q * Q) * G * P +
            (Q * G * P * (RI * P) - P * G * Q * (RI * P) +
             Q * G * P * (RI_inv * Q) - P * G * Q * (RI_inv * Q)) := by noncomm_ring
        _ = (RI_inv * P * G * Q - P * G * Q * RI_inv) -
            (RI * Q * G * P - Q * G * P * RI) := by
            rw [hP, hPQ, hQP, hQ_idem, t1, t2, t3, t4]; noncomm_ring
        _ = 0 := by rw [c1, c2, sub_self, sub_self, sub_zero]
    have a3 : (Q * G * P - P * G * Q) * (P * G * Q - Q * G * P) = P + Q := by
      calc (Q * G * P - P * G * Q) * (P * G * Q - Q * G * P)
          = Q * G * (P * P) * G * Q - Q * G * (P * Q) * G * P -
            P * G * (Q * P) * G * Q + P * G * (Q * Q) * G * P := by noncomm_ring
        _ = Q * G * P * G * Q + P * G * Q * G * P := by
            rw [hP, hPQ, hQP, hQ_idem]; noncomm_ring
        _ = P + Q := by rw [hQGPGQ, hPGQGP]; abel
    have hcross : (sech * tanh) • ((RI_inv * P + RI * Q) * (P * G * Q - Q * G * P)) +
        (tanh * sech) • ((Q * G * P - P * G * Q) * (RI * P + RI_inv * Q)) = 0 := by
      rw [mul_comm tanh sech, ← smul_add, a2, smul_zero]
    rw [a1, a3]
    calc
      (sech * sech) • (P + Q) +
          (sech * tanh) • ((Q * G * P - P * G * Q) * (RI * P + RI_inv * Q)) +
          ((tanh * sech) • ((RI_inv * P + RI * Q) * (P * G * Q - Q * G * P)) +
            (tanh * tanh) • (P + Q))
          = (sech * sech + tanh * tanh) • (P + Q) +
            ((sech * tanh) • ((RI_inv * P + RI * Q) * (P * G * Q - Q * G * P)) +
              (tanh * sech) • ((Q * G * P - P * G * Q) * (RI * P + RI_inv * Q))) := by
          module
      _ = 1 := by
          rw [hcross, hcirc, one_smul, add_zero]
          dsimp [Q]; abel
  have hU_unitR : U * star U = 1 := by
    rw [hstarU]
    dsimp [U]
    simp only [add_mul, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have b1 : (RI * P + RI_inv * Q) * (RI_inv * P + RI * Q) = P + Q := by
      calc (RI * P + RI_inv * Q) * (RI_inv * P + RI * Q)
          = RI * (P * RI_inv) * P + RI * (P * RI) * Q +
            RI_inv * (Q * RI_inv) * P + RI_inv * (Q * RI) * Q := by noncomm_ring
        _ = (RI * RI_inv) * (P * P) + RI * RI * (P * Q) +
            RI_inv * RI_inv * (Q * P) + (RI_inv * RI) * (Q * Q) := by
            rw [← hRIinv_P, ← hRI_P, ← hRIinv_Q, ← hRI_Q]; noncomm_ring
        _ = P + Q := by rw [hRI_R, hRI_L, hP, hQ_idem, hPQ, hQP]; noncomm_ring
    have b2 : (RI * P + RI_inv * Q) * (Q * G * P - P * G * Q) +
        (P * G * Q - Q * G * P) * (RI_inv * P + RI * Q) = 0 := by
      have t1 : P * G * Q * (RI_inv * P) = 0 := by
        calc P * G * Q * (RI_inv * P) = P * G * Q * (P * RI_inv) := by rw [hRIinv_P]
          _ = P * G * (Q * P) * RI_inv := by noncomm_ring
          _ = 0 := by rw [hQP, mul_zero, zero_mul]
      have t2 : Q * G * P * (RI_inv * P) = Q * G * P * RI_inv := by
        calc Q * G * P * (RI_inv * P) = Q * G * P * (P * RI_inv) := by rw [hRIinv_P]
          _ = Q * G * (P * P) * RI_inv := by noncomm_ring
          _ = Q * G * P * RI_inv := by rw [hP]
      have t3 : P * G * Q * (RI * Q) = P * G * Q * RI := by
        calc P * G * Q * (RI * Q) = P * G * Q * (Q * RI) := by rw [hRI_Q]
          _ = P * G * (Q * Q) * RI := by noncomm_ring
          _ = P * G * Q * RI := by rw [hQ_idem]
      have t4 : Q * G * P * (RI * Q) = 0 := by
        calc Q * G * P * (RI * Q) = Q * G * P * (Q * RI) := by rw [hRI_Q]
          _ = Q * G * (P * Q) * RI := by noncomm_ring
          _ = 0 := by rw [hPQ, mul_zero, zero_mul]
      have c1 : RI * P * G * Q = P * G * Q * RI := by
        calc RI * P * G * Q = (P * RI) * G * Q := by rw [hRI_P]
          _ = P * (RI * G) * Q := by noncomm_ring
          _ = P * (G * RI) * Q := by rw [hRI_G]
          _ = P * G * (RI * Q) := by noncomm_ring
          _ = P * G * (Q * RI) := by rw [hRI_Q]
          _ = P * G * Q * RI := by noncomm_ring
      have c2 : RI_inv * Q * G * P = Q * G * P * RI_inv := by
        calc RI_inv * Q * G * P = (Q * RI_inv) * G * P := by rw [hRIinv_Q]
          _ = Q * (RI_inv * G) * P := by noncomm_ring
          _ = Q * (G * RI_inv) * P := by rw [hRIinv_G]
          _ = Q * G * (RI_inv * P) := by noncomm_ring
          _ = Q * G * (P * RI_inv) := by rw [hRIinv_P]
          _ = Q * G * P * RI_inv := by noncomm_ring
      calc (RI * P + RI_inv * Q) * (Q * G * P - P * G * Q) +
           (P * G * Q - Q * G * P) * (RI_inv * P + RI * Q)
          = RI * (P * Q) * G * P - RI * (P * P) * G * Q +
            RI_inv * (Q * Q) * G * P - RI_inv * (Q * P) * G * Q +
            (P * G * Q * (RI_inv * P) - Q * G * P * (RI_inv * P) +
             P * G * Q * (RI * Q) - Q * G * P * (RI * Q)) := by noncomm_ring
        _ = (P * G * Q * RI - RI * P * G * Q) -
            (Q * G * P * RI_inv - RI_inv * Q * G * P) := by
            rw [hP, hPQ, hQP, hQ_idem, t1, t2, t3, t4]; noncomm_ring
        _ = 0 := by rw [c1, c2, sub_self, sub_self, sub_zero]
    have b3 : (P * G * Q - Q * G * P) * (Q * G * P - P * G * Q) = P + Q := by
      calc (P * G * Q - Q * G * P) * (Q * G * P - P * G * Q)
          = P * G * (Q * Q) * G * P - P * G * (Q * P) * G * Q -
            Q * G * (P * Q) * G * P + Q * G * (P * P) * G * Q := by noncomm_ring
        _ = P * G * Q * G * P + Q * G * P * G * Q := by
            rw [hP, hPQ, hQP, hQ_idem]; noncomm_ring
        _ = P + Q := by rw [hPGQGP, hQGPGQ]
    have hcross : (sech * tanh) • ((RI * P + RI_inv * Q) * (Q * G * P - P * G * Q)) +
        (tanh * sech) • ((P * G * Q - Q * G * P) * (RI_inv * P + RI * Q)) = 0 := by
      rw [mul_comm tanh sech, ← smul_add, b2, smul_zero]
    rw [b1, b3]
    calc
      (sech * sech) • (P + Q) +
          (sech * tanh) • ((P * G * Q - Q * G * P) * (RI_inv * P + RI * Q)) +
          ((tanh * sech) • ((RI * P + RI_inv * Q) * (Q * G * P - P * G * Q)) +
            (tanh * tanh) • (P + Q))
          = (sech * sech + tanh * tanh) • (P + Q) +
            ((sech * tanh) • ((RI * P + RI_inv * Q) * (Q * G * P - P * G * Q)) +
              (tanh * sech) • ((P * G * Q - Q * G * P) * (RI_inv * P + RI * Q))) := by
          module
      _ = 1 := by
          rw [hcross, hcirc, one_smul, add_zero]
          dsimp [Q]; abel
  exact ⟨hDenR, hDenL, hNumU, hU_unitL, hU_unitR⟩

/-- Bridge to `PeircePotapovGinzburg`: `loxodromic_pg_compactification` realizes
`pgTransform P g u = U` and certifies `star g * cartanInvolution P * g = cartanInvolution P`
for `g = RI * hyperbolicRotor G ch sh`. -/
theorem loxodromic_pg_bridge_pgTransform
    {A' : Type*} [Ring A'] [StarRing A'] [Algebra ℝ A'] [StarModule ℝ A']
    {P G RI RI_inv : A'} {ch sh sech tanh : ℝ}
    (hP : IsStarProjection P)
    (hG_sq : G * G = 1) (hG_star : star G = G)
    (hPGP : P * G * P = 0) (hQGQ : (1 - P) * G * (1 - P) = 0)
    (hRI_star : star RI = RI_inv)
    (hRI_L : RI_inv * RI = 1) (hRI_R : RI * RI_inv = 1)
    (hRI_P : RI * P = P * RI) (hRI_G : RI * G = G * RI)
    (hch_sech : ch * sech = 1) (hsh_sech : sh * sech = tanh)
    (hhyp : ch * ch - sh * sh = 1) :
    let Q := 1 - P
    let g := RI * hyperbolicRotor G ch sh
    let Binv := P - tanh • (Q * G * P) + sech • (RI_inv * Q)
    let U := sech • (RI * P + RI_inv * Q) + tanh • (P * G * Q - Q * G * P)
    let hComp := loxodromic_pg_compactification hP.isIdempotentElem.eq hP.isSelfAdjoint.star_eq
      hG_sq hG_star hPGP hQGQ hRI_star hRI_L hRI_R hRI_P hRI_G hch_sech hsh_sech hhyp
    let u : A'ˣ := ⟨Q * g + P, Binv, hComp.1, hComp.2.1⟩
    pgTransform P g u = U ∧
      star g * InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P * g =
        InfoGeometry.Algebraic.SouriauPeirce.cartanInvolution P := by
  intro Q g Binv U hComp u
  have hpg : pgTransform P g u = U := hComp.2.2.1
  have hu : (u : A') =
      InfoGeometry.Core.PeirceDecomposition.complementIdempotent P * g + P := rfl
  have hIsoU : star (pgTransform P g u) * pgTransform P g u = 1 := by
    rw [hpg]
    exact hComp.2.2.2.1
  exact ⟨hpg, (pgTransform_isometry_iff P g hP u hu).mp hIsoU⟩

/-- Bridge to `HestenesLoxodromicCasimirs`: for `ch = cosh φ`, `sh = sinh φ`,
the scalar/pseudoscalar/norm-square Casimir invariants satisfy the Pythagorean relation
along the loxodromic mode `(φ, θ)`. -/
theorem loxodromic_casimir_pg_norm_bridge (φ θ : ℝ) :
    InfoGeometry.Canonical.loxodromicScalarInvariant φ θ ^ 2 +
      InfoGeometry.Canonical.loxodromicPseudoscalarInvariant φ θ ^ 2 =
      InfoGeometry.Canonical.loxodromicNormSquare φ θ ^ 2 ∧
    Real.cosh φ ^ 2 - Real.sinh φ ^ 2 = 1 :=
  ⟨InfoGeometry.Canonical.loxodromic_invariant_pythagorean φ θ, Real.cosh_sq_sub_sinh_sq φ⟩

end LoxodromicPotapovCompactification

/-! ### 4. Hestenes–Krein Real Tube-Domain Cayley Map (Zero Scalar `i`) -/

section HestenesTubeDomainCayley

section RingTube

variable {A : Type*} [Ring A] [StarRing A]

/-- Purely real Hestenes–Krein tube-domain Cayley contraction identity:
for an elliptic bivector `I` (`I² = -1`, `I⋆ = -I`) commuting with `W`,
`(W + I)⋆ (1 - C⋆ C) (W + I) = 2 (-I) (W - W⋆)` where `C = (W - I) WpIinv`
with left inverse `hL : WpIinv * (W + I) = 1`. -/
theorem hestenes_tube_cayley_identity {I W WpIinv : A}
    (hI_sq : I * I = -1) (hI_star : star I = -I)
    (hWI : W * I = I * W)
    (hL : WpIinv * (W + I) = 1) :
    let C := (W - I) * WpIinv
    star (W + I) * (1 - star C * C) * (W + I) = 2 * (-I) * (W - star W) := by
  intro C
  have hWstar_I : star W * I = I * star W := by
    have h := congrArg star hWI
    rw [star_mul, star_mul, hI_star] at h
    calc
      star W * I = -(star W * (-I)) := by noncomm_ring
      _ = -((-I) * star W) := by rw [h]
      _ = I * star W := by noncomm_ring
  have hplus : star (W + I) * (W + I) = star W * W + I * (star W - W) + 1 := by
    rw [star_add, hI_star]
    calc
      (star W + -I) * (W + I) = star W * W + star W * I - I * W - I * I := by noncomm_ring
      _ = star W * W + I * (star W - W) + 1 := by rw [hWstar_I, hI_sq]; noncomm_ring
  have hminus : star (W - I) * (W - I) = star W * W - I * (star W - W) + 1 := by
    rw [star_sub, hI_star]
    calc
      (star W - -I) * (W - I) = star W * W - star W * I + I * W - I * I := by noncomm_ring
      _ = star W * W - I * (star W - W) + 1 := by rw [hWstar_I, hI_sq]; noncomm_ring
  have hCWpI : C * (W + I) = W - I := by
    dsimp [C]
    rw [mul_assoc, hL, mul_one]
  have hstar_CWpI : star (W + I) * star C = star (W - I) := by
    rw [← star_mul, hCWpI]
  calc
    star (W + I) * (1 - star C * C) * (W + I)
        = star (W + I) * (W + I) - (star (W + I) * star C) * (C * (W + I)) := by noncomm_ring
    _ = star (W + I) * (W + I) - star (W - I) * (W - I) := by rw [hstar_CWpI, hCWpI]
    _ = (star W * W + I * (star W - W) + 1) - (star W * W - I * (star W - W) + 1) := by
        rw [hplus, hminus]
    _ = 2 * (-I) * (W - star W) := by noncomm_ring

/-- Imaginary-part extraction in the real tube domain:
for `W = X + I * Y` with `X⋆ = X`, `Y⋆ = Y`, `I Y = Y I`, `2 (-I) (W - W⋆) = 4 Y`. -/
theorem hestenes_tube_imag_part {I X Y : A}
    (hI_sq : I * I = -1) (hI_star : star I = -I)
    (hX_star : star X = X) (hY_star : star Y = Y)
    (hIY : I * Y = Y * I) :
    let W := X + I * Y
    2 * (-I) * (W - star W) = 4 * Y := by
  intro W
  have hWstar : star W = X - I * Y := by
    dsimp [W]
    rw [star_add, star_mul, hX_star, hY_star, hI_star, hIY]
    noncomm_ring
  dsimp [W]
  rw [hWstar]
  calc
    2 * (-I) * (X + I * Y - (X - I * Y)) = -(4 * ((I * I) * Y)) := by noncomm_ring
    _ = -(4 * ((-1) * Y)) := by rw [hI_sq]
    _ = 4 * Y := by noncomm_ring

omit [StarRing A] in
/-- Algebraic Cayley factor identities `1 - C = 2 * I * (W + I)⁻¹` and `1 + C = 2 * W * (W + I)⁻¹`
without requiring `2` to be invertible. -/
theorem hestenes_tube_cayley_one_sub_and_add {I W WpIinv : A}
    (hR : (W + I) * WpIinv = 1) :
    let C := (W - I) * WpIinv
    1 - C = 2 * I * WpIinv ∧ 1 + C = 2 * W * WpIinv := by
  intro C
  have hdiff : 1 - C = ((W + I) - (W - I)) * WpIinv := by
    dsimp [C]
    calc 1 - (W - I) * WpIinv = (W + I) * WpIinv - (W - I) * WpIinv := by rw [hR]
      _ = ((W + I) - (W - I)) * WpIinv := by noncomm_ring
  have hsum : 1 + C = ((W + I) + (W - I)) * WpIinv := by
    dsimp [C]
    calc 1 + (W - I) * WpIinv = (W + I) * WpIinv + (W - I) * WpIinv := by rw [hR]
      _ = ((W + I) + (W - I)) * WpIinv := by noncomm_ring
  constructor
  · rw [hdiff]; noncomm_ring
  · rw [hsum]; noncomm_ring

omit [StarRing A] in
/-- Exact inverse Hestenes tube Cayley map `W = I * (1 + C) * (1 - C)⁻¹` without dividing by `2`. -/
theorem hestenes_tube_cayley_inverse {I W WpIinv oneSubC_inv : A}
    (hWI : W * I = I * W)
    (hR : (W + I) * WpIinv = 1)
    (hC_inv : (1 - (W - I) * WpIinv) * oneSubC_inv = 1) :
    let C := (W - I) * WpIinv
    I * (1 + C) * oneSubC_inv = W := by
  intro C
  obtain ⟨h_sub, h_add⟩ := hestenes_tube_cayley_one_sub_and_add hR
  have h_comm : I * (1 + C) = W * (1 - C) := by
    rw [h_add, h_sub]
    calc I * (2 * W * WpIinv) = 2 * (I * W) * WpIinv := by noncomm_ring
      _ = 2 * (W * I) * WpIinv := by rw [← hWI]
      _ = W * (2 * I * WpIinv) := by noncomm_ring
  calc I * (1 + C) * oneSubC_inv
      = (W * (1 - C)) * oneSubC_inv := by rw [h_comm]
    _ = W * ((1 - C) * oneSubC_inv) := by noncomm_ring
    _ = W * 1 := by rw [hC_inv]
    _ = W := mul_one W

/-- Dual Cayley–Siegel positivity equivalence from the disk side back to the Hestenes tube:
`(1 - C)⋆ (2 (-I) (W - W⋆)) (1 - C) = 4 (1 - C⋆ C)`. -/
theorem hestenes_tube_cayley_dual_positivity {I W WpIinv : A}
    (hI_sq : I * I = -1) (hI_star : star I = -I)
    (hWI : W * I = I * W)
    (hL : WpIinv * (W + I) = 1) (hR : (W + I) * WpIinv = 1) :
    let C := (W - I) * WpIinv
    star (1 - C) * (2 * (-I) * (W - star W)) * (1 - C) = 4 * (1 - star C * C) := by
  intro C
  obtain ⟨h_sub, _⟩ := hestenes_tube_cayley_one_sub_and_add hR
  have hWpIinv_I : I * WpIinv = WpIinv * I := by
    have hWIp : (W + I) * I = I * (W + I) := by
      calc (W + I) * I = W * I + I * I := by noncomm_ring
        _ = I * W + I * I := by rw [hWI]
        _ = I * (W + I) := by noncomm_ring
    calc I * WpIinv = (WpIinv * (W + I)) * (I * WpIinv) := by rw [hL, one_mul]
      _ = WpIinv * ((W + I) * I) * WpIinv := by noncomm_ring
      _ = WpIinv * (I * (W + I)) * WpIinv := by rw [hWIp]
      _ = WpIinv * I * ((W + I) * WpIinv) := by noncomm_ring
      _ = WpIinv * I := by rw [hR, mul_one]
  have hCI : C * I = I * C := by
    dsimp [C]
    calc (W - I) * WpIinv * I = (W - I) * (WpIinv * I) := by noncomm_ring
      _ = (W - I) * (I * WpIinv) := by rw [← hWpIinv_I]
      _ = (W * I - I * I) * WpIinv := by noncomm_ring
      _ = (I * W - I * I) * WpIinv := by rw [hWI]
      _ = I * ((W - I) * WpIinv) := by noncomm_ring
  have hCstar_I : star C * I = I * star C := by
    have h : (-I) * star C = star C * (-I) := by
      calc (-I) * star C = star I * star C := by rw [hI_star]
        _ = star (C * I) := (star_mul C I).symm
        _ = star (I * C) := by rw [hCI]
        _ = star C * star I := star_mul I C
        _ = star C * (-I) := by rw [hI_star]
    calc star C * I = -(star C * (-I)) := by noncomm_ring
      _ = -((-I) * star C) := by rw [← h]
      _ = I * star C := by noncomm_ring
  have h_prod : (W + I) * (1 - C) = 2 * I := by
    rw [h_sub]
    have hWIp : (W + I) * (2 * I) = 2 * I * (W + I) := by
      calc (W + I) * (2 * I) = 2 * (W * I + I * I) := by noncomm_ring
        _ = 2 * (I * W + I * I) := by rw [hWI]
        _ = 2 * I * (W + I) := by noncomm_ring
    calc (W + I) * (2 * I * WpIinv)
        = ((W + I) * (2 * I)) * WpIinv := by noncomm_ring
      _ = (2 * I * (W + I)) * WpIinv := by rw [hWIp]
      _ = 2 * I * ((W + I) * WpIinv) := by noncomm_ring
      _ = 2 * I := by rw [hR, mul_one]
  have h_star_prod : star (1 - C) * star (W + I) = 2 * (-I) := by
    calc star (1 - C) * star (W + I) = star ((W + I) * (1 - C)) := (star_mul _ _).symm
      _ = star (2 * I) := by rw [h_prod]
      _ = star I * star (2 : A) := star_mul _ _
      _ = (-I) * 2 := by rw [hI_star, star_ofNat]
      _ = 2 * (-I) := by noncomm_ring
  rw [← hestenes_tube_cayley_identity hI_sq hI_star hWI hL]
  calc star (1 - C) * (star (W + I) * (1 - star C * C) * (W + I)) * (1 - C)
      = (star (1 - C) * star (W + I)) * (1 - star C * C) * ((W + I) * (1 - C)) := by
          noncomm_ring
    _ = (2 * (-I)) * (1 - star C * C) * (2 * I) := by rw [h_star_prod, h_prod]
    _ = -(4 * (I * (1 - star C * C) * I)) := by noncomm_ring
    _ = -(4 * ((1 - star C * C) * (I * I))) := by
          have hcomm : I * (1 - star C * C) = (1 - star C * C) * I := by
            calc I * (1 - star C * C) = I - (I * star C) * C := by noncomm_ring
              _ = I - (star C * I) * C := by rw [← hCstar_I]
              _ = I - star C * (I * C) := by rw [mul_assoc]
              _ = I - star C * (C * I) := by rw [← hCI]
              _ = (1 - star C * C) * I := by noncomm_ring
          rw [hcomm]; noncomm_ring
    _ = 4 * (1 - star C * C) := by rw [hI_sq]; noncomm_ring

end RingTube

/-- Bridge to `RealBicomplexTwistedTubeKrein`: on the real `4 × 4` spin-tensor carrier `Mat4R`,
the tube element `W = xReal4 x + omega4 * xReal4 y` satisfies `hestenes_tube_cayley_identity`
and `hestenes_tube_imag_part` with `I = omega4` (`omega4² = -1`, `omega4ᵀ = -omega4`),
yielding `(W + omega4)ᵀ (1 - Cᵀ C) (W + omega4) = 4 * xReal4 y`. -/
theorem mat4R_tube_cayley_bridge (x y : Fin 4 → ℝ) (WpIinv : Mat4R)
    (hL : WpIinv * (xReal4 x + omega4 * xReal4 y + omega4) = 1) :
    let W := xReal4 x + omega4 * xReal4 y
    let C := (W - omega4) * WpIinv
    star (W + omega4) * (1 - star C * C) * (W + omega4) = 4 * xReal4 y := by
  intro W C
  have hWI : W * omega4 = omega4 * W := by
    dsimp [W]
    calc
      (xReal4 x + omega4 * xReal4 y) * omega4
          = xReal4 x * omega4 + omega4 * (xReal4 y * omega4) := by noncomm_ring
      _ = omega4 * xReal4 x + omega4 * (omega4 * xReal4 y) := by
          rw [xReal4_comm_omega4 x, xReal4_comm_omega4 y]
      _ = omega4 * (xReal4 x + omega4 * xReal4 y) := by noncomm_ring
  have hId := hestenes_tube_cayley_identity omega4_sq omega4_skew hWI hL
  have hIm := hestenes_tube_imag_part omega4_sq omega4_skew (xReal4_symm x) (xReal4_symm y)
    (xReal4_comm_omega4 y).symm
  exact hId.trans hIm

/-- Bridge to `ForwardTubeCoherentPacket`: on `M2R = Matrix (Fin 2) (Fin 2) RealRotor`,
the forward-tube matrix `tubePlus x y` satisfies the exact `revDag` imaginary-part identity
`2 • (-rotorJ • 1) * (tubePlus x y - revDag (tubePlus x y)) = 4 • pauliRotor4Vec y`,
and `y ∈ V₊` (`InFutureLightCone y`) forces positive trace and positive determinant of `pauliRotor4Vec y`. -/
theorem forwardTube_packet_cayley_bridge (x y : Fin 4 → ℝ) :
    let J2 : M2R := RealRotor.rotorJ • (1 : M2R)
    2 • (-J2) * (tubePlus x y - revDag (tubePlus x y)) = 4 • pauliRotor4Vec y ∧
    (InFutureLightCone y →
      0 < (pauliRotor4Vec y 0 0).re ∧ 0 < (detRotor (pauliRotor4Vec y)).re) := by
  intro J2
  refine ⟨?_, ?_⟩
  · rw [revDag_tubePlus, two_smul,
      show (4 : ℕ) • pauliRotor4Vec y =
        (pauliRotor4Vec y + pauliRotor4Vec y) + (pauliRotor4Vec y + pauliRotor4Vec y) from by
          rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]]
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [J2, tubePlus, tubeMinus, pauliRotor4Vec, RealRotor.rotorJ,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro hy
    have hlc := (inFutureLightCone_iff_lightcone_tube y).mp hy
    refine ⟨?_, ?_⟩
    · simpa [pauliRotor4Vec] using hlc.1
    · rw [detRotor_pauliRotor4Vec]
      exact hy.2

end HestenesTubeDomainCayley

section CollinearLoxodromicRotor

variable {A : Type*} [Ring A] [StarRing A]

/-- Collinear `Cl(1,3)` loxodromic rotor unimodularity:
for commuting unit spatial bivector `B` (`B² = -1`, `star B = -B`) and 4-blade pseudoscalar `I`
(`I² = -1`, `star I = I`), the dual boost bivector `E = I * B` satisfies `E² = 1`, `star E = -E`,
`E * B = B * E`, and the composite loxodromic rotor `R_lox = (u + v * E) * (c + s * B)` is
two-sided unimodular (`R_lox * star R_lox = 1` and `star R_lox * R_lox = 1`). -/
theorem hestenes_collinear_loxodromic_rotor
    (B I c s u v : A)
    (hB_sq : B * B = -1) (hI_sq : I * I = -1) (hBI : B * I = I * B)
    (hB_rev : star B = -B) (hI_rev : star I = I)
    (hc_real : star c = c) (hs_real : star s = s)
    (hu_real : star u = u) (hv_real : star v = v)
    (h_trig : c * c + s * s = 1) (h_hyp : u * u - v * v = 1)
    (h_comm : ∀ x y : A, (x = c ∨ x = s ∨ x = u ∨ x = v) → x * y = y * x) :
    let E := I * B
    let R_rot := c + s * B
    let R_boost := u + v * E
    let R_lox := R_boost * R_rot
    E * E = 1 ∧
    star E = -E ∧
    E * B = B * E ∧
    R_rot * star R_rot = 1 ∧
    R_boost * star R_boost = 1 ∧
    R_lox * star R_lox = 1 ∧
    star R_lox * R_lox = 1 := by
  intro E R_rot R_boost R_lox
  have hE_sq : E * E = 1 := by
    dsimp [E]
    calc (I * B) * (I * B)
        = I * (B * I) * B := by noncomm_ring
      _ = I * (I * B) * B := by rw [hBI]
      _ = (I * I) * (B * B) := by noncomm_ring
      _ = (-1) * (-1) := by rw [hI_sq, hB_sq]
      _ = 1 := by noncomm_ring
  have hE_rev : star E = -E := by
    dsimp [E]
    calc star (I * B) = star B * star I := star_mul I B
      _ = (-B) * I := by rw [hB_rev, hI_rev]
      _ = -(B * I) := by noncomm_ring
      _ = -(I * B) := by rw [hBI]
  have hEB : E * B = B * E := by
    dsimp [E]
    calc (I * B) * B = (B * I) * B := by rw [hBI]
      _ = B * (I * B) := by noncomm_ring
  have h_star_rot : star R_rot = c - s * B := by
    dsimp [R_rot]
    rw [star_add, star_mul, hc_real, hs_real, hB_rev, ← h_comm s (-B) (Or.inr (Or.inl rfl))]
    noncomm_ring
  have h_star_boost : star R_boost = u - v * E := by
    dsimp [R_boost]
    rw [star_add, star_mul, hu_real, hv_real, hE_rev, ← h_comm v (-E) (Or.inr (Or.inr (Or.inr rfl)))]
    noncomm_ring
  have h_rot_r : R_rot * star R_rot = 1 := by
    rw [h_star_rot]
    dsimp [R_rot]
    have hBs := (h_comm s B (Or.inr (Or.inl rfl))).symm
    calc (c + s * B) * (c - s * B)
        = c * c - c * (s * B) + (s * B) * c - (s * B) * (s * B) := by noncomm_ring
      _ = c * c - (c * s) * B + (s * c) * B - (s * s) * (B * B) := by
          have h1 : (s * B) * c = (s * c) * B := by
            calc (s * B) * c = s * (B * c) := by noncomm_ring
              _ = s * (c * B) := by rw [← h_comm c B (Or.inl rfl)]
              _ = (s * c) * B := by noncomm_ring
          have h2 : (s * B) * (s * B) = (s * s) * (B * B) := by
            calc (s * B) * (s * B) = s * (B * s) * B := by noncomm_ring
              _ = s * (s * B) * B := by rw [← hBs]
              _ = (s * s) * (B * B) := by noncomm_ring
          rw [h1, h2]; noncomm_ring
      _ = c * c - (s * c) * B + (s * c) * B - (s * s) * (-1) := by
          rw [← h_comm c s (Or.inl rfl), hB_sq]
      _ = c * c + s * s := by noncomm_ring
      _ = 1 := h_trig
  have h_rot_l : star R_rot * R_rot = 1 := by
    rw [h_star_rot]
    dsimp [R_rot]
    have hBs := (h_comm s B (Or.inr (Or.inl rfl))).symm
    calc (c - s * B) * (c + s * B)
        = c * c + c * (s * B) - (s * B) * c - (s * B) * (s * B) := by noncomm_ring
      _ = c * c + (c * s) * B - (s * c) * B - (s * s) * (B * B) := by
          have h1 : (s * B) * c = (s * c) * B := by
            calc (s * B) * c = s * (B * c) := by noncomm_ring
              _ = s * (c * B) := by rw [← h_comm c B (Or.inl rfl)]
              _ = (s * c) * B := by noncomm_ring
          have h2 : (s * B) * (s * B) = (s * s) * (B * B) := by
            calc (s * B) * (s * B) = s * (B * s) * B := by noncomm_ring
              _ = s * (s * B) * B := by rw [← hBs]
              _ = (s * s) * (B * B) := by noncomm_ring
          rw [h1, h2]; noncomm_ring
      _ = c * c + (s * c) * B - (s * c) * B - (s * s) * (-1) := by
          rw [← h_comm c s (Or.inl rfl), hB_sq]
      _ = c * c + s * s := by noncomm_ring
      _ = 1 := h_trig
  have h_boost_r : R_boost * star R_boost = 1 := by
    rw [h_star_boost]
    dsimp [R_boost]
    have hEs := (h_comm v E (Or.inr (Or.inr (Or.inr rfl)))).symm
    calc (u + v * E) * (u - v * E)
        = u * u - u * (v * E) + (v * E) * u - (v * E) * (v * E) := by noncomm_ring
      _ = u * u - (u * v) * E + (v * u) * E - (v * v) * (E * E) := by
          have h1 : (v * E) * u = (v * u) * E := by
            calc (v * E) * u = v * (E * u) := by noncomm_ring
              _ = v * (u * E) := by rw [← h_comm u E (Or.inr (Or.inr (Or.inl rfl)))]
              _ = (v * u) * E := by noncomm_ring
          have h2 : (v * E) * (v * E) = (v * v) * (E * E) := by
            calc (v * E) * (v * E) = v * (E * v) * E := by noncomm_ring
              _ = v * (v * E) * E := by rw [← hEs]
              _ = (v * v) * (E * E) := by noncomm_ring
          rw [h1, h2]; noncomm_ring
      _ = u * u - (v * u) * E + (v * u) * E - (v * v) * 1 := by
          rw [← h_comm u v (Or.inr (Or.inr (Or.inl rfl))), hE_sq]
      _ = u * u - v * v := by noncomm_ring
      _ = 1 := h_hyp
  have h_boost_l : star R_boost * R_boost = 1 := by
    rw [h_star_boost]
    dsimp [R_boost]
    have hEs := (h_comm v E (Or.inr (Or.inr (Or.inr rfl)))).symm
    calc (u - v * E) * (u + v * E)
        = u * u + u * (v * E) - (v * E) * u - (v * E) * (v * E) := by noncomm_ring
      _ = u * u + (u * v) * E - (v * u) * E - (v * v) * (E * E) := by
          have h1 : (v * E) * u = (v * u) * E := by
            calc (v * E) * u = v * (E * u) := by noncomm_ring
              _ = v * (u * E) := by rw [← h_comm u E (Or.inr (Or.inr (Or.inl rfl)))]
              _ = (v * u) * E := by noncomm_ring
          have h2 : (v * E) * (v * E) = (v * v) * (E * E) := by
            calc (v * E) * (v * E) = v * (E * v) * E := by noncomm_ring
              _ = v * (v * E) * E := by rw [← hEs]
              _ = (v * v) * (E * E) := by noncomm_ring
          rw [h1, h2]; noncomm_ring
      _ = u * u + (v * u) * E - (v * u) * E - (v * v) * 1 := by
          rw [← h_comm u v (Or.inr (Or.inr (Or.inl rfl))), hE_sq]
      _ = u * u - v * v := by noncomm_ring
      _ = 1 := h_hyp
  refine ⟨hE_sq, hE_rev, hEB, h_rot_r, h_boost_r, ?_, ?_⟩
  · dsimp [R_lox]
    rw [star_mul]
    calc (R_boost * R_rot) * (star R_rot * star R_boost)
        = R_boost * (R_rot * star R_rot) * star R_boost := by noncomm_ring
      _ = R_boost * 1 * star R_boost := by rw [h_rot_r]
      _ = R_boost * star R_boost := by noncomm_ring
      _ = 1 := h_boost_r
  · dsimp [R_lox]
    rw [star_mul]
    calc (star R_rot * star R_boost) * (R_boost * R_rot)
        = star R_rot * (star R_boost * R_boost) * R_rot := by noncomm_ring
      _ = star R_rot * 1 * R_rot := by rw [h_boost_l]
      _ = star R_rot * R_rot := by noncomm_ring
      _ = 1 := h_rot_l

end CollinearLoxodromicRotor

end InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube
