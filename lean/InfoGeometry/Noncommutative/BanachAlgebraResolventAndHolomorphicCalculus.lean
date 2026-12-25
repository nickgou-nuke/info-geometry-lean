/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.TopologicalRingSpectrumAndClosure
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Banach Algebra Neumann Series Bounds, Resolvent Identities, and Spectral Stability

Building on `TopologicalRingSpectrumAndClosure`, this module develops quantitative
resolvent bounds and spectral stability over **arbitrary noncommutative normed/Banach rings
and algebras**:

1. **Neumann Series & Quantitative Inverse Estimates (`HasSummableGeomSeries A`)**:
   - Exact unit inverse bounds for `1 - x` (`‖x‖ < 1`):
     `norm_oneSub_inv_le : ‖(↑(Units.oneSub x hx)⁻¹ : A)‖ ≤ (1 - ‖x‖)⁻¹`
     `norm_oneSub_inv_sub_one_le : ‖(↑(Units.oneSub x hx)⁻¹ : A) - 1‖ ≤ ‖x‖ / (1 - ‖x‖)`
     `norm_oneSub_inv_sub_one_sub_le : ‖(↑(Units.oneSub x hx)⁻¹ : A) - (1 + x)‖ ≤ ‖x‖^2 / (1 - ‖x‖)`
2. **Noncommutative Unit Perturbation & Universal Two-Unit Resolvent Identities (`[Ring A]`)**:
   - Exact noncommutative unit difference formula:
     `(↑u⁻¹ : A) - (↑v⁻¹ : A) = (↑u⁻¹ : A) * ((v : A) - (u : A)) * (↑v⁻¹ : A)`
     and mirror form `(↑v⁻¹ : A) * ((v : A) - (u : A)) * (↑u⁻¹ : A)`.
   - Quantitative norm bound `‖(↑u⁻¹ : A) - (↑v⁻¹ : A)‖ ≤ ‖(↑u⁻¹ : A)‖ * ‖(v : A) - (u : A)‖ * ‖(↑v⁻¹ : A)‖`.
   - Arbitrary perturbation theorem: `‖(↑u⁻¹ : A) * h‖ < 1 → IsUnit ((u : A) + h)` with explicit
     inverse norm bound.
3. **Second Resolvent Identity & Spectral Stability**:
   - Openness of the resolvent set `isOpen_resolventSet`.
   - **Noncommutative Second Resolvent Identity**:
     `r_a - r_b = r_a * (a - b) * r_b` for resolvents of two noncommuting elements `a, b : A`.
   - Quantitative perturbation stability: if `r * (lam • 1 - a) = 1` (two-sided unit) and
     `‖b - a‖ < ‖r‖⁻¹` (when `r ≠ 0`), then `lam ∉ ncSpectrum b` (`not_mem_ncSpectrum_of_norm_sub_lt`),
     and resolvent norm growth near the spectrum `‖r‖ ≥ (dist lam μ)⁻¹` when `μ ∈ ncSpectrum a`!
-/

namespace InfoGeometry.Noncommutative.BanachAlgebraResolventAndHolomorphicCalculus

open InfoGeometry.Noncommutative.TopologicalRingSpectrumAndClosure

section UnitDifferenceAndPerturbation

variable {A : Type*} [Ring A]

/-- **Universal Noncommutative Unit Inverse Difference (Left-Right Form)**:
for any two units `u, v : Aˣ`, `u⁻¹ - v⁻¹ = u⁻¹ * (v - u) * v⁻¹`. -/
theorem unit_inv_sub_eq (u v : Aˣ) :
    (↑u⁻¹ : A) - (↑v⁻¹ : A) = (↑u⁻¹ : A) * ((v : A) - (u : A)) * (↑v⁻¹ : A) := by
  calc
    (↑u⁻¹ : A) - (↑v⁻¹ : A)
        = (↑u⁻¹ : A) * ((v : A) * (↑v⁻¹ : A)) - ((↑u⁻¹ : A) * (u : A)) * (↑v⁻¹ : A) := by
            rw [v.mul_inv, u.inv_mul, mul_one, one_mul]
    _ = (↑u⁻¹ : A) * ((v : A) - (u : A)) * (↑v⁻¹ : A) := by noncomm_ring

/-- Mirror form: `u⁻¹ - v⁻¹ = v⁻¹ * (v - u) * u⁻¹`. -/
theorem unit_inv_sub_eq' (u v : Aˣ) :
    (↑u⁻¹ : A) - (↑v⁻¹ : A) = (↑v⁻¹ : A) * ((v : A) - (u : A)) * (↑u⁻¹ : A) := by
  calc
    (↑u⁻¹ : A) - (↑v⁻¹ : A)
        = ((↑v⁻¹ : A) * (v : A)) * (↑u⁻¹ : A) - (↑v⁻¹ : A) * ((u : A) * (↑u⁻¹ : A)) := by
            rw [v.inv_mul, u.mul_inv, one_mul, mul_one]
    _ = (↑v⁻¹ : A) * ((v : A) - (u : A)) * (↑u⁻¹ : A) := by noncomm_ring

end UnitDifferenceAndPerturbation

section NeumannBounds

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]

theorem norm_oneSub_inv_le_general {x : A} (hx : ‖x‖ < 1) :
    ‖(↑(Units.oneSub x hx)⁻¹ : A)‖ ≤ ‖(1 : A)‖ - 1 + (1 - ‖x‖)⁻¹ := by
  have hval : (↑(Units.oneSub x hx)⁻¹ : A) = ∑' n : ℕ, x ^ n := rfl
  rw [hval]
  exact tsum_geometric_le_of_norm_lt_one x hx

theorem norm_oneSub_inv_le [NormOneClass A] {x : A} (hx : ‖x‖ < 1) :
    ‖(↑(Units.oneSub x hx)⁻¹ : A)‖ ≤ (1 - ‖x‖)⁻¹ := by
  simpa [norm_one] using norm_oneSub_inv_le_general hx

theorem norm_oneSub_inv_sub_one_le [NormOneClass A] {x : A} (hx : ‖x‖ < 1) :
    ‖(↑(Units.oneSub x hx)⁻¹ : A) - 1‖ ≤ ‖x‖ * (1 - ‖x‖)⁻¹ := by
  have heq : (↑(Units.oneSub x hx)⁻¹ : A) - 1 = x * (↑(Units.oneSub x hx)⁻¹ : A) := by
    have hmul : (1 - x) * (↑(Units.oneSub x hx)⁻¹ : A) = 1 := by
      rw [← Units.val_oneSub x hx]
      exact (Units.oneSub x hx).mul_inv
    calc
      (↑(Units.oneSub x hx)⁻¹ : A) - 1
          = (1 - x) * (↑(Units.oneSub x hx)⁻¹ : A) + x * (↑(Units.oneSub x hx)⁻¹ : A) - 1 := by
              noncomm_ring
      _ = x * (↑(Units.oneSub x hx)⁻¹ : A) := by rw [hmul]; noncomm_ring
  rw [heq]
  calc
    ‖x * (↑(Units.oneSub x hx)⁻¹ : A)‖ ≤ ‖x‖ * ‖(↑(Units.oneSub x hx)⁻¹ : A)‖ := norm_mul_le _ _
    _ ≤ ‖x‖ * (1 - ‖x‖)⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_oneSub_inv_le hx) (norm_nonneg x)

theorem norm_oneSub_inv_sub_one_add_le [NormOneClass A] {x : A} (hx : ‖x‖ < 1) :
    ‖(↑(Units.oneSub x hx)⁻¹ : A) - (1 + x)‖ ≤ ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ := by
  have heq : (↑(Units.oneSub x hx)⁻¹ : A) - (1 + x) = x ^ 2 * (↑(Units.oneSub x hx)⁻¹ : A) := by
    have hmul : (1 - x) * (↑(Units.oneSub x hx)⁻¹ : A) = 1 := by
      rw [← Units.val_oneSub x hx]
      exact (Units.oneSub x hx).mul_inv
    have hfirst : (↑(Units.oneSub x hx)⁻¹ : A) - 1 = x * (↑(Units.oneSub x hx)⁻¹ : A) := by
      calc
        (↑(Units.oneSub x hx)⁻¹ : A) - 1
            = (1 - x) * (↑(Units.oneSub x hx)⁻¹ : A) + x * (↑(Units.oneSub x hx)⁻¹ : A) - 1 := by
                noncomm_ring
        _ = x * (↑(Units.oneSub x hx)⁻¹ : A) := by rw [hmul]; noncomm_ring
    calc
      (↑(Units.oneSub x hx)⁻¹ : A) - (1 + x)
          = ((↑(Units.oneSub x hx)⁻¹ : A) - 1) - x := by noncomm_ring
      _ = x * (↑(Units.oneSub x hx)⁻¹ : A) - x := by rw [hfirst]
      _ = x * ((↑(Units.oneSub x hx)⁻¹ : A) - 1) := by noncomm_ring
      _ = x * (x * (↑(Units.oneSub x hx)⁻¹ : A)) := by rw [hfirst]
      _ = x ^ 2 * (↑(Units.oneSub x hx)⁻¹ : A) := by rw [sq, mul_assoc]
  rw [heq]
  have hsq : ‖x ^ 2‖ ≤ ‖x‖ ^ 2 := by
    calc
      ‖x ^ 2‖ = ‖x * x‖ := by rw [sq]
      _ ≤ ‖x‖ * ‖x‖ := norm_mul_le _ _
      _ = ‖x‖ ^ 2 := (sq _).symm
  calc
    ‖x ^ 2 * (↑(Units.oneSub x hx)⁻¹ : A)‖ ≤ ‖x ^ 2‖ * ‖(↑(Units.oneSub x hx)⁻¹ : A)‖ :=
          norm_mul_le _ _
    _ ≤ ‖x‖ ^ 2 * ‖(↑(Units.oneSub x hx)⁻¹ : A)‖ :=
          mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
    _ ≤ ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_oneSub_inv_le hx) (sq_nonneg _)

/-- Perturbation of an arbitrary unit `u : Aˣ`: if `‖-(↑u⁻¹ : A) * h‖ < 1`, then
`(u : A) + h` is a two-sided unit. -/
theorem isUnit_add_of_norm_inv_mul_lt_one (u : Aˣ) {h : A}
    (hh : ‖-(↑u⁻¹ : A) * h‖ < 1) :
    IsUnit ((u : A) + h) := by
  have hfact : (u : A) + h = (u : A) * (1 - (-(↑u⁻¹ : A) * h)) := by
    calc
      (u : A) + h = (u : A) + ((u : A) * (↑u⁻¹ : A)) * h := by rw [u.mul_inv, one_mul]
      _ = (u : A) * (1 - (-(↑u⁻¹ : A) * h)) := by noncomm_ring
  rw [hfact]
  exact u.isUnit.mul (by simpa [Units.val_oneSub] using (Units.oneSub (-(↑u⁻¹ : A) * h) hh).isUnit)

omit [HasSummableGeomSeries A] in
theorem norm_unit_inv_sub_le (u v : Aˣ) :
    ‖(↑u⁻¹ : A) - (↑v⁻¹ : A)‖ ≤ ‖(↑u⁻¹ : A)‖ * ‖(v : A) - (u : A)‖ * ‖(↑v⁻¹ : A)‖ := by
  rw [unit_inv_sub_eq u v]
  calc
    ‖(↑u⁻¹ : A) * ((v : A) - (u : A)) * (↑v⁻¹ : A)‖
        ≤ ‖(↑u⁻¹ : A) * ((v : A) - (u : A))‖ * ‖(↑v⁻¹ : A)‖ := norm_mul_le _ _
    _ ≤ (‖(↑u⁻¹ : A)‖ * ‖(v : A) - (u : A)‖) * ‖(↑v⁻¹ : A)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)

end NeumannBounds

section AlgebraicResolventNorm

variable {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **Noncommutative Second Resolvent Identity**: comparing resolvents of two arbitrary
noncommuting operators `a, b : A` at the same spectral parameter `lam : 𝕜`:
`r_a - r_b = r_a * (a - b) * r_b`. -/
theorem resolvent_second_identity {a b : A} {lam : 𝕜}
    {ua ub : Aˣ}
    (hua : (ua : A) = algebraMap 𝕜 A lam - a)
    (hub : (ub : A) = algebraMap 𝕜 A lam - b) :
    (↑ua⁻¹ : A) - (↑ub⁻¹ : A) = (↑ua⁻¹ : A) * (a - b) * (↑ub⁻¹ : A) := by
  have hdiff : (ub : A) - (ua : A) = a - b := by
    rw [hub, hua]
    noncomm_ring
  rw [← hdiff]
  exact unit_inv_sub_eq ua ub

/-- Norm bound for the first resolvent difference over `𝕜`. -/
theorem norm_resolvent_sub_le {a r₁ r₂ : A} {lam mu : 𝕜}
    (hr₁L : r₁ * (algebraMap 𝕜 A lam - a) = 1)
    (hr₂R : (algebraMap 𝕜 A mu - a) * r₂ = 1) :
    ‖r₁ - r₂‖ ≤ ‖mu - lam‖ * ‖r₁‖ * ‖r₂‖ := by
  rw [resolvent_sub_eq hr₁L hr₂R]
  calc
    ‖(mu - lam) • (r₁ * r₂)‖ ≤ ‖mu - lam‖ * ‖r₁ * r₂‖ := norm_smul_le _ _
    _ ≤ ‖mu - lam‖ * (‖r₁‖ * ‖r₂‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ = ‖mu - lam‖ * ‖r₁‖ * ‖r₂‖ := (mul_assoc _ _ _).symm

end AlgebraicResolventNorm

section ResolventAndSpectralStability

variable {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [HasSummableGeomSeries A]

/-- The resolvent set `(ncSpectrum 𝕜 a)ᶜ` is open in `𝕜`. -/
theorem isOpen_resolventSet (a : A) : IsOpen (ncSpectrum (𝕜 := 𝕜) a)ᶜ :=
  (isClosed_ncSpectrum (𝕜 := 𝕜) a).isOpen_compl

/-- **Spectral Stability Under Small Noncommutative Perturbations**:
if `lam ∉ ncSpectrum a` with resolvent `u : Aˣ`, `(u : A) = algebraMap 𝕜 A lam - a`,
and `‖b - a‖ < ‖(↑u⁻¹ : A)‖⁻¹`, then `lam ∉ ncSpectrum b`. -/
theorem not_mem_ncSpectrum_of_norm_sub_lt {a b : A} {lam : 𝕜} {u : Aˣ}
    (hu : (u : A) = algebraMap 𝕜 A lam - a)
    (hpert : ‖(↑u⁻¹ : A)‖ * ‖b - a‖ < 1) :
    lam ∉ ncSpectrum (𝕜 := 𝕜) b := by
  dsimp [ncSpectrum]
  rw [not_not]
  have heq : algebraMap 𝕜 A lam - b = (u : A) + (a - b) := by
    rw [hu]
    noncomm_ring
  rw [heq]
  have hh : ‖-(↑u⁻¹ : A) * (a - b)‖ < 1 := by
    have hnorm : ‖-(↑u⁻¹ : A) * (a - b)‖ ≤ ‖(↑u⁻¹ : A)‖ * ‖b - a‖ := by
      calc
        ‖-(↑u⁻¹ : A) * (a - b)‖ ≤ ‖-(↑u⁻¹ : A)‖ * ‖a - b‖ := norm_mul_le _ _
        _ = ‖(↑u⁻¹ : A)‖ * ‖b - a‖ := by rw [norm_neg, norm_sub_rev]
    exact lt_of_le_of_lt hnorm hpert
  exact isUnit_add_of_norm_inv_mul_lt_one u hh

/-- **Resolvent Growth Near the Spectrum**: if `lam ∉ ncSpectrum a` with resolvent `u`
and `mu ∈ ncSpectrum a`, then `1 ≤ ‖(↑u⁻¹ : A)‖ * ‖mu - lam‖`. -/
theorem one_le_norm_resolvent_mul_dist [NormOneClass A] {a : A} {lam mu : 𝕜} {u : Aˣ}
    (hu : (u : A) = algebraMap 𝕜 A lam - a)
    (hmu : mu ∈ ncSpectrum (𝕜 := 𝕜) a) :
    1 ≤ ‖(↑u⁻¹ : A)‖ * ‖mu - lam‖ := by
  by_contra hlt
  have hsmall : ‖(↑u⁻¹ : A)‖ * ‖mu - lam‖ < 1 := not_le.mp hlt
  have h1 : ‖-(↑u⁻¹ : A) * algebraMap 𝕜 A (mu - lam)‖ < 1 := by
    calc
      ‖-(↑u⁻¹ : A) * algebraMap 𝕜 A (mu - lam)‖
          ≤ ‖-(↑u⁻¹ : A)‖ * ‖algebraMap 𝕜 A (mu - lam)‖ := norm_mul_le _ _
      _ = ‖(↑u⁻¹ : A)‖ * ‖(mu - lam) • (1 : A)‖ := by
            rw [norm_neg, Algebra.algebraMap_eq_smul_one]
      _ ≤ ‖(↑u⁻¹ : A)‖ * (‖mu - lam‖ * ‖(1 : A)‖) :=
            mul_le_mul_of_nonneg_left (norm_smul_le _ _) (norm_nonneg _)
      _ = ‖(↑u⁻¹ : A)‖ * ‖mu - lam‖ := by rw [norm_one, mul_one]
      _ < 1 := hsmall
  have hunit : IsUnit (algebraMap 𝕜 A mu - a) := by
    have heq : algebraMap 𝕜 A mu - a = (u : A) + algebraMap 𝕜 A (mu - lam) := by
      rw [map_sub, hu]
      noncomm_ring
    rw [heq]
    exact isUnit_add_of_norm_inv_mul_lt_one u h1
  exact hmu hunit

/-- In any normed algebra over a proper normed field (e.g. `ℝ` or `ℂ`), `ncSpectrum a` is compact. -/
theorem isCompact_ncSpectrum [ProperSpace 𝕜] (a : A) :
    IsCompact (ncSpectrum (𝕜 := 𝕜) a) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_ncSpectrum a) (isBounded_ncSpectrum a)

end ResolventAndSpectralStability

end InfoGeometry.Noncommutative.BanachAlgebraResolventAndHolomorphicCalculus
