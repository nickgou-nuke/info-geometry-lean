/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import InfoGeometry.Physics.NuclearRotationalBand
import InfoGeometry.Nuclear.NuclearGammaSpectroscopy
set_option autoImplicit false

/-!
# Nuclear Triaxial Rotor — the three-axis triality tripod

This module bridges the generic rotational energy `rotational_energy` from
`NuclearRotationalBand` with the hydrodynamic moments of inertia from
`NuclearGammaSpectroscopy` to produce a physically complete triaxial γ-rotor.

The three principal moments of inertia form a **tripod**:
- They are permuted cyclically by a `γ → γ + 2π/3` shift (a `Z/3` triality).
- Their sum is fixed: `J₀ + J₁ + J₂ = 6 B β²` (`hydrodynamic_inertia_sum_rule`).
- At maximal triaxiality `γ = π/6` the short and long axes are degenerate (`J₀ = J₂`).

Rotor energies `E_k(I) = ħ² I(I+1)/(2 J_k)` inherit this tripod structure.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearTriaxialRotor

open InfoGeometry.Physics.NuclearRotationalBand
open InfoGeometry.Nuclear.GammaSpectroscopy

/-- Raw triaxial inertia evaluated on `(B, β, γ)`; equals
`momentOfInertia` on the corresponding `HydrodynamicInertia`. -/
def triaxialInertia (B beta gamma : ℝ) (k : Fin 3) : ℝ :=
  4 * B * beta ^ 2 * Real.sin (gamma - 2 * Real.pi * (k.val : ℝ) / 3) ^ 2

theorem momentOfInertia_eq_triaxialInertia (H : HydrodynamicInertia) (k : Fin 3) :
    momentOfInertia H k = triaxialInertia H.B H.beta H.gamma k := rfl

/-- Triality (`Z/3`) rotation of the asymmetry angle by `2π/3`. -/
def gammaTriality (H : HydrodynamicInertia) : HydrodynamicInertia :=
  { H with gamma := H.gamma + 2 * Real.pi / 3 }

/-- **Triality tripod permutation**: rotating `γ` by `2π/3` cyclically permutes
the three principal moments of inertia (`k ↦ k-1 mod 3`). -/
theorem triaxialInertia_cycle (B beta gamma : ℝ) :
    triaxialInertia B beta (gamma + 2 * Real.pi / 3) 1 = triaxialInertia B beta gamma 0 ∧
    triaxialInertia B beta (gamma + 2 * Real.pi / 3) 2 = triaxialInertia B beta gamma 1 ∧
    triaxialInertia B beta (gamma + 2 * Real.pi / 3) 0 = triaxialInertia B beta gamma 2 := by
  unfold triaxialInertia
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_two,
    mul_zero, zero_div, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · have h : gamma + 2 * Real.pi / 3 - 2 * Real.pi * 1 / 3 = gamma := by ring
    rw [h]
  · have h : gamma + 2 * Real.pi / 3 - 2 * Real.pi * 2 / 3 = gamma - 2 * Real.pi * 1 / 3 := by ring
    rw [h]
  · have h : gamma + 2 * Real.pi / 3 = (gamma - 2 * Real.pi * 2 / 3) + 2 * Real.pi := by ring
    rw [h, Real.sin_add_two_pi]

/-- Triality permutation of the principal moments of inertia. -/
theorem momentOfInertia_gammaTriality (H : HydrodynamicInertia) :
    momentOfInertia (gammaTriality H) 1 = momentOfInertia H 0 ∧
    momentOfInertia (gammaTriality H) 2 = momentOfInertia H 1 ∧
    momentOfInertia (gammaTriality H) 0 = momentOfInertia H 2 := by
  have hc := triaxialInertia_cycle H.B H.beta H.gamma
  simp only [momentOfInertia_eq_triaxialInertia, gammaTriality]
  exact hc

/-- Intrinsic quadrupole component along principal axis `k`: `Q₀ cos(γ - 2πk/3)`. -/
def intrinsicQuadrupoleComponent (Q₀ gamma : ℝ) (k : Fin 3) : ℝ :=
  Q₀ * Real.cos (gamma - 2 * Real.pi * (k.val : ℝ) / 3)

/-- Intrinsic quadrupole components follow the same cyclic axis permutation as
the hydrodynamic inertias under `γ ↦ γ + 2π/3`. This concerns intrinsic
deformation components, not electromagnetic transition operators. -/
theorem intrinsicQuadrupoleComponent_gammaTriality
    (H : HydrodynamicInertia) (Q₀ : ℝ) :
    intrinsicQuadrupoleComponent Q₀ (gammaTriality H).gamma 1 =
        intrinsicQuadrupoleComponent Q₀ H.gamma 0 ∧
      intrinsicQuadrupoleComponent Q₀ (gammaTriality H).gamma 2 =
        intrinsicQuadrupoleComponent Q₀ H.gamma 1 ∧
      intrinsicQuadrupoleComponent Q₀ (gammaTriality H).gamma 0 =
        intrinsicQuadrupoleComponent Q₀ H.gamma 2 := by
  dsimp [intrinsicQuadrupoleComponent, gammaTriality]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_two, mul_zero, zero_div, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · congr 2 <;> push_cast <;> ring
  · congr 2 <;> push_cast <;> ring
  · have hangle : H.gamma + 2 * Real.pi / 3 =
        (H.gamma - 2 * Real.pi * 2 / 3) + 2 * Real.pi := by ring
    rw [hangle, Real.cos_add_two_pi]

/-- Intrinsic quadrupole components and inertias are transported by the same
cyclic triality permutation. The scale `Q₀` is independent of rotor parameters. -/
theorem quadrupole_and_inertia_gammaTriality (H : HydrodynamicInertia)
    (Q₀ : ℝ) :
    (intrinsicQuadrupoleComponent Q₀ (gammaTriality H).gamma 1 =
        intrinsicQuadrupoleComponent Q₀ H.gamma 0 ∧
      intrinsicQuadrupoleComponent Q₀ (gammaTriality H).gamma 2 =
        intrinsicQuadrupoleComponent Q₀ H.gamma 1 ∧
      intrinsicQuadrupoleComponent Q₀ (gammaTriality H).gamma 0 =
        intrinsicQuadrupoleComponent Q₀ H.gamma 2) ∧
    (momentOfInertia (gammaTriality H) 1 = momentOfInertia H 0 ∧
      momentOfInertia (gammaTriality H) 2 = momentOfInertia H 1 ∧
      momentOfInertia (gammaTriality H) 0 = momentOfInertia H 2) := by
  exact ⟨intrinsicQuadrupoleComponent_gammaTriality H Q₀,
    momentOfInertia_gammaTriality H⟩

/-- Triaxial rotor energy about principal axis `k`, using the hydrodynamic
moment of inertia `J_k(γ) = 4 B β² sin²(γ - 2πk/3)`. -/
def triaxial_rotor_energy (H : HydrodynamicInertia) (hbar I : ℝ) (k : Fin 3) : ℝ :=
  rotational_energy hbar (momentOfInertia H k) I

/-- Triaxial rotor energies are nonnegative for nonnegative spin. -/
theorem triaxial_rotor_energy_nonneg (H : HydrodynamicInertia) (hbar : ℝ)
    {I : ℝ} (hI : 0 ≤ I) (k : Fin 3) :
    0 ≤ triaxial_rotor_energy H hbar I k := by
  unfold triaxial_rotor_energy rotational_energy
  have hnum : 0 ≤ (hbar * hbar) * I * (I + 1) :=
    mul_nonneg (mul_nonneg (mul_self_nonneg hbar) hI) (by linarith)
  have hden : 0 ≤ 2 * momentOfInertia H k :=
    mul_nonneg (by norm_num) (momentOfInertia_nonneg H k)
  exact div_nonneg hnum hden

/-- **Rotor spacing on the tripod**: the level spacing about axis `k` is the
standard `ħ² (I+1)/J_k`. -/
theorem triaxial_rotor_energy_spacing (H : HydrodynamicInertia) (hbar I : ℝ) (k : Fin 3) :
    triaxial_rotor_energy H hbar (I + 1) k - triaxial_rotor_energy H hbar I k =
      hbar * hbar * (I + 1) / momentOfInertia H k := by
  unfold triaxial_rotor_energy
  exact rotational_energy_spacing hbar (momentOfInertia H k) I

/-- At maximal triaxiality `γ = π/6`, the short and long axes are degenerate, so
the triaxial rotor energies about axes `0` and `2` coincide. -/
theorem triaxial_rotor_energy_triaxial_degeneracy (H : HydrodynamicInertia) (hbar I : ℝ)
    (hγ : H.gamma = Real.pi / 6) :
    triaxial_rotor_energy H hbar I 0 = triaxial_rotor_energy H hbar I 2 := by
  unfold triaxial_rotor_energy rotational_energy
  rw [momentOfInertia_pi_div_six_0 H hγ, momentOfInertia_pi_div_six_2 H hγ]

/-- The triaxial rotor energy is invariant under the triality permutation of the
moment-of-inertia tripod, transported to energies. -/
theorem triaxial_rotor_energy_gammaTriality (H : HydrodynamicInertia) (hbar I : ℝ) :
    triaxial_rotor_energy (gammaTriality H) hbar I 1 = triaxial_rotor_energy H hbar I 0 ∧
    triaxial_rotor_energy (gammaTriality H) hbar I 2 = triaxial_rotor_energy H hbar I 1 ∧
    triaxial_rotor_energy (gammaTriality H) hbar I 0 = triaxial_rotor_energy H hbar I 2 := by
  obtain ⟨h1, h2, h0⟩ := momentOfInertia_gammaTriality H
  unfold triaxial_rotor_energy
  exact ⟨by rw [h1], by rw [h2], by rw [h0]⟩

end InfoGeometry.Physics.NuclearTriaxialRotor
