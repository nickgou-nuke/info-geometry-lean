/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.BisognanoWichmannSouriauUnification
import InfoGeometry.Thermodynamics.UnruhTemperature
import InfoGeometry.SuperGrassmannian.UnorientedSuperGrassmannianCPT
import InfoGeometry.Topology.KleinBottleKMSKeldyshWalsh
import InfoGeometry.Canonical.LatticeChannel

/-!
# Bisognano–Wichmann β = 2π Unruh Glide, Klein-Bottle CPT Holonomy & Lattice-Channel Cartan Parity

This module connects the finite algebraic and kinematic structures across four repository owners:

1. **Unit-Acceleration Rindler Observer (`unitAccelObserver`)**:
   Specializes `UnruhTemperature.inverseTemperature` and `unruhTemperature` at `a = 1`,
   obtaining `β = 2π` and `T_U = (2π)⁻¹`.
2. **Unruh KMS Glide & Klein-Bottle Group Action (`unruh_kmsGlide_sq`, `unruh_kmsKleinHom_wellDefined`)**:
   Instantiates `KleinBottleKMSKeldyshWalsh.kmsGlide` and `kmsKleinHom` at the observer's
   Unruh inverse temperature `β = 2π / a` (and `2π` at `unitAccelObserver`), showing that
   the squared glide shifts Euclidean thermal time by `2π / a` and is fixed-point-free.
3. **Pure `ℝ`-Linear CPT & Möbius Involution Conjugation (`cpt_conjugation_on_endDoubled`)**:
   Connects `ModularCPT.cpt_vs_moebius_body_soul_holonomy` on `EndDoubled E` with
   `KleinBottleKMSKeldyshWalsh.involution_conjugation_neg_iff_anticomm` for `(moebiusTwist, K_op)`.
   This is a purely `ℝ`-linear involution statement and does not claim Hilbert-space anti-unitarity.
4. **Lattice-Channel Cartan Parity & Golay Decode Invariance**:
   Relates `LatticeChannel.cartanFlipLin c` (`cartanFlipLin_involutive`) to
   `involution_conjugation_neg_iff_anticomm` (`cartanFlipLin_anti_comm_conj_of_anticomm`) and
   proves `golay_cartan_signFlip_preserves_decode`, showing that `cartanSignFlip c` leaves
   `quantizedChannel τ` invariant inside the Euclidean packing ball `τ < 1`.

Does not construct infinite-dimensional local AQFT nets, Hilbert anti-unitarity of `J_W`,
or dynamical quantization of attention context windows onto `Λ₂₄`.
-/

noncomputable section

set_option autoImplicit false

namespace InfoGeometry.Canonical.BisognanoUnruhKleinCPT

open InfoGeometry.Canonical.BisognanoWichmannUnification
open InfoGeometry.Thermodynamics.UnruhTemperature
open InfoGeometry.SuperGrassmannian.ModularCPT
open InfoGeometry.Topology.KleinBottleKMSKeldyshWalsh
open InfoGeometry.Canonical.LatticeChannel
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Algebra.DeWittPeirceSuperalgebra
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA

/-! ## 1. Unit-Acceleration Rindler Observer -/

/-- Physical Rindler observer with unit proper acceleration `a = 1`. -/
def unitAccelObserver : RindlerObserver :=
  ⟨1, one_pos⟩

/-- At unit acceleration `a = 1`, the KMS inverse temperature equals `2π`. -/
theorem unitAccel_inverseTemperature :
    inverseTemperature unitAccelObserver = 2 * Real.pi := by
  rw [kms_modular_period_to_inverse_temperature]
  simp [unitAccelObserver, RindlerObserver.a]

/-- At unit acceleration `a = 1`, the Unruh temperature equals `(2π)⁻¹`. -/
theorem unitAccel_unruhTemperature :
    unruhTemperature unitAccelObserver = (2 * Real.pi)⁻¹ := by
  rw [unruh_temperature_value]
  simp [unitAccelObserver, RindlerObserver.a, div_eq_mul_inv]

/-! ## 2. Unruh KMS Glide & Klein-Bottle Group Representation -/

/-- Two applications of the Unruh KMS glide at `β = inverseTemperature obs`
translate Euclidean imaginary time by the full thermal period `2π / obs.a`. -/
theorem unruh_kmsGlide_sq (obs : RindlerObserver) (p : ℝ × ℝ) :
    kmsGlide (inverseTemperature obs) (kmsGlide (inverseTemperature obs) p) =
      (p.1, p.2 + (2 * Real.pi) / obs.a) := by
  rw [kmsGlide_sq, kms_modular_period_to_inverse_temperature]

/-- Specialization at `unitAccelObserver`: squaring the KMS glide shifts thermal time by `2π`. -/
theorem unitAccel_kmsGlide_sq (p : ℝ × ℝ) :
    kmsGlide (inverseTemperature unitAccelObserver)
        (kmsGlide (inverseTemperature unitAccelObserver) p) =
      (p.1, p.2 + 2 * Real.pi) := by
  rw [unruh_kmsGlide_sq, unitAccelObserver]
  simp [RindlerObserver.a]

/-- For every physical Rindler observer (`a > 0`), the Unruh KMS glide is fixed-point-free. -/
theorem unruh_kmsGlide_fixedPointFree (obs : RindlerObserver) (p : ℝ × ℝ) :
    kmsGlide (inverseTemperature obs) p ≠ p := by
  refine (kmsGlide_fixedPointFree_iff (inverseTemperature obs)).mpr ?_ p
  rw [kms_modular_period_to_inverse_temperature]
  exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (ne_of_gt obs.ha)

/-- Well-definedness of `kmsKleinHom (inverseTemperature obs) Δt`: generator readbacks at
`β = 2π / obs.a` and the defining Klein-bottle relator `a * b * a⁻¹ = b⁻¹`. -/
theorem unruh_kmsKleinHom_wellDefined (obs : RindlerObserver) (Δt : ℝ) :
    kmsKleinHom (inverseTemperature obs) Δt (toKlein genA) =
        kmsGlide ((2 * Real.pi) / obs.a) ∧
    kmsKleinHom (inverseTemperature obs) Δt (toKlein genB) = timeShift Δt ∧
    kmsKleinHom (inverseTemperature obs) Δt (toKlein genA) *
        kmsKleinHom (inverseTemperature obs) Δt (toKlein genB) *
        (kmsKleinHom (inverseTemperature obs) Δt (toKlein genA))⁻¹ =
      (kmsKleinHom (inverseTemperature obs) Δt (toKlein genB))⁻¹ := by
  have h := kmsKleinHom_wellDefined (inverseTemperature obs) Δt
  refine ⟨?_, h.2.1, h.2.2⟩
  rw [h.1, kms_modular_period_to_inverse_temperature]

/-! ## 3. Pure `ℝ`-Linear CPT & Möbius Involution Conjugation on `EndDoubled E` -/

section EndDoubledCPT

local instance {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ChiralPeirceSystem (EndDoubled E) :=
  endDoubledChiralPeirceSystem

/-- Pure `ℝ`-linear involution conjugation on `EndDoubled E`, connecting
`ModularCPT.cpt_vs_moebius_body_soul_holonomy` with
`KleinBottleKMSKeldyshWalsh.involution_conjugation_neg_iff_anticomm` for `(moebiusTwist, K_op)`. -/
theorem cpt_conjugation_on_endDoubled {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : EndDoubled E) :
    (CPT_op : EndDoubled E) * body X * (-CPT_op) = moebiusTwist * body X * moebiusTwist ∧
    (CPT_op : EndDoubled E) * soul X * (-CPT_op) = -(moebiusTwist * soul X * moebiusTwist) ∧
    (moebiusTwist : EndDoubled E) * K_op * moebiusTwist = -K_op := by
  have hHol := cpt_vs_moebius_body_soul_holonomy (E := E) X
  have hPin := cpt_moebius_pin_signatures (E := E)
  have hAnti :
      (moebiusTwist : EndDoubled E) * K_op + K_op * moebiusTwist = 0 := by
    rw [hPin.2.2.2, add_neg_cancel]
  have hMK : (moebiusTwist : EndDoubled E) * K_op * moebiusTwist = -K_op :=
    (involution_conjugation_neg_iff_anticomm (moebiusTwist : EndDoubled E) K_op hPin.2.1).mpr hAnti
  exact ⟨hHol.2.1, hHol.2.2, hMK⟩

end EndDoubledCPT

/-! ## 4. Lattice-Channel Cartan Parity Flip & Golay Decode Invariance -/

/-- Pointwise identification between `cartanSignFlip c` and `cartanFlipLin c`. -/
theorem cartanSignFlip_eq_cartanFlipLin (c : Word24) (y : Latent24) :
    cartanSignFlip c y = cartanFlipLin c y :=
  rfl

/-- Conjugating an endomorphism `F : Module.End ℝ Latent24` by `cartanFlipLin c` negates `F`
if and only if `F` anticommutes with `cartanFlipLin c`. -/
theorem cartanFlipLin_conjugation_neg_iff_anticomm (c : Word24) (F : Module.End ℝ Latent24) :
    cartanFlipLin c * F * cartanFlipLin c = -F ↔
      cartanFlipLin c * F + F * cartanFlipLin c = 0 :=
  involution_conjugation_neg_iff_anticomm (cartanFlipLin c) F (cartanFlipLin_involutive c)

/-- Anticommutation with the Cartan sign-flip involution `cartanFlipLin c` implies
conjugation negation `cartanFlipLin c * F * cartanFlipLin c = -F`. -/
theorem cartanFlipLin_anti_comm_conj_of_anticomm (c : Word24) (F : Module.End ℝ Latent24)
    (h : cartanFlipLin c * F + F * cartanFlipLin c = 0) :
    cartanFlipLin c * F * cartanFlipLin c = -F :=
  (cartanFlipLin_conjugation_neg_iff_anticomm c F).mpr h

/-- Every Peirce-odd operator between the `+1` and `-1` eigenspaces of `cartanFlipLin c`
anticommutes with `cartanFlipLin c` and therefore negates under Cartan-flip conjugation. -/
theorem cartanFlipLin_peirce_odd_conjugates_neg (c : Word24) (A : Module.End ℝ Latent24) :
    let F := cartanProj (cartanFlipLin c) 1 * A * cartanProj (cartanFlipLin c) (-1)
    cartanFlipLin c * F + F * cartanFlipLin c = 0 ∧
      cartanFlipLin c * F * cartanFlipLin c = -F := by
  intro F
  have hLeft : cartanFlipLin c * cartanProj (cartanFlipLin c) 1 =
      cartanProj (cartanFlipLin c) 1 := by
    apply LinearMap.ext
    intro y
    ext i
    by_cases h : c i = 1 <;> simp [cartanProj, cartanFlipLin, cartanSignFlip, h]
  have hRight : cartanProj (cartanFlipLin c) (-1) * cartanFlipLin c =
      -cartanProj (cartanFlipLin c) (-1) := by
    apply LinearMap.ext
    intro y
    ext i
    by_cases h : c i = 1 <;> simp [cartanProj, cartanFlipLin, cartanSignFlip, h]
  have hAnti : cartanFlipLin c * F + F * cartanFlipLin c = 0 := by
    dsimp [F]
    calc
      cartanFlipLin c * (cartanProj (cartanFlipLin c) 1 * A * cartanProj (cartanFlipLin c) (-1)) +
          (cartanProj (cartanFlipLin c) 1 * A * cartanProj (cartanFlipLin c) (-1)) *
            cartanFlipLin c
          = (cartanFlipLin c * cartanProj (cartanFlipLin c) 1) * A *
              cartanProj (cartanFlipLin c) (-1) +
            cartanProj (cartanFlipLin c) 1 * A *
              (cartanProj (cartanFlipLin c) (-1) * cartanFlipLin c) := by
            simp only [mul_assoc]
      _ = cartanProj (cartanFlipLin c) 1 * A * cartanProj (cartanFlipLin c) (-1) +
            cartanProj (cartanFlipLin c) 1 * A * (-cartanProj (cartanFlipLin c) (-1)) := by
            rw [hLeft, hRight]
      _ = 0 := by
            rw [mul_neg, add_neg_cancel]
  exact ⟨hAnti, cartanFlipLin_anti_comm_conj_of_anticomm c F hAnti⟩

/-- The `ℤ₂` Cartan parity flip supported on any Golay codeword `c ∈ codeSubmodule`
preserves `quantizedChannel τ` decoding identically inside `τ < 1`. -/
theorem golay_cartan_signFlip_preserves_decode {τ : ℝ} (hτ : τ < 1)
    {c : Word24} (hc : c ∈ codeSubmodule) (m : Message) (y : Latent24)
    (h_rad : dist y (golayEmbed m) ^ 2 ≤ τ) :
    quantizedChannel τ (cartanSignFlip c y) = quantizedChannel τ y := by
  rw [golay_cartan_signFlip_invariant hτ hc m y h_rad, golay_drift_immunity hτ m y h_rad]

end InfoGeometry.Canonical.BisognanoUnruhKleinCPT
