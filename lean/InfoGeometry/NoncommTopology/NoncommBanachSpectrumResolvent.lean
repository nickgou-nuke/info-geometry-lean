/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing

/-!
# Noncommutative Banach Algebras: Resolvent Identities, Woodbury, Jacobson, and Spectral Topology

All theorems in this module hold over arbitrary noncommutative rings and complete normed
algebras (`[Ring A]`, `[NormedRing A] [CompleteSpace A]`, `[NormedAlgebra 𝕜 A]`) with zero
commutativity or scalar reductions:

1. **Noncommutative Resolvent & Woodbury Identities (`[Ring A]`, `[Algebra R A]`):**
   * `unit_inv_sub_inv_left` / `unit_inv_sub_inv_right`:
     `u₁⁻¹ - u₂⁻¹ = u₁⁻¹ * (u₂ - u₁) * u₂⁻¹ = u₂⁻¹ * (u₂ - u₁) * u₁⁻¹`.
   * `first_resolvent_identity` and `resolvent_comm` (`R_z R_w = R_w R_z`).
   * `woodbury_resolvent`: noncommutative operator perturbation identity
     `(u - a v b)⁻¹ = u⁻¹ + u⁻¹ a (v⁻¹ - b u⁻¹ a)⁻¹ b u⁻¹`.
2. **Jacobson's Lemma & Spectral Conjugacy Invariance:**
   * `jacobson_unit_inv` and `isUnit_one_sub_mul_iff : IsUnit (1 - a * b) ↔ IsUnit (1 - b * a)`.
   * `mem_spectrum_mul_comm_of_ne_zero` (`z ≠ 0 → (z ∈ σ(a * b) ↔ z ∈ σ(b * a))`) and
     `mem_spectrum_conj_iff` (`σ(u a u⁻¹) = σ(a)`).
3. **Noncommutative Banach-Algebra Topology (`[NormedRing A] [CompleteSpace A]`):**
   * `isUnit_of_norm_sub_lt_inv_norm` (openness of `Aˣ`), `norm_inv_sub_inv_le` (Lipschitz
     continuity of inversion), `norm_one_sub_inv_le` (`‖(1 - t)⁻¹‖ ≤ (1 - ‖t‖)⁻¹`),
     `norm_resolvent_le` (`‖(z • 1 - a)⁻¹‖ ≤ (‖z‖ - ‖a‖)⁻¹`), `isOpen_resolventSet_banach`,
     and `isClosed_spectrum_banach`.
-/

namespace InfoGeometry.NoncommTopology.NoncommBanachSpectrumResolvent

section ResolventAndWoodbury

variable {A : Type*} [Ring A]

/-- Noncommutative second resolvent identity (left form): `u₁⁻¹ - u₂⁻¹ = u₁⁻¹ (u₂ - u₁) u₂⁻¹`. -/
theorem unit_inv_sub_inv_left (u₁ u₂ : Aˣ) :
    ((u₁⁻¹ : Aˣ) : A) - ((u₂⁻¹ : Aˣ) : A) =
      ((u₁⁻¹ : Aˣ) : A) * ((u₂ : A) - (u₁ : A)) * ((u₂⁻¹ : Aˣ) : A) := by
  have h1 : ((u₁⁻¹ : Aˣ) : A) * (u₁ : A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : (u₂ : A) * ((u₂⁻¹ : Aˣ) : A) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc ((u₁⁻¹ : Aˣ) : A) - ((u₂⁻¹ : Aˣ) : A)
      = ((u₁⁻¹ : Aˣ) : A) * ((u₂ : A) * ((u₂⁻¹ : Aˣ) : A)) -
          (((u₁⁻¹ : Aˣ) : A) * (u₁ : A)) * ((u₂⁻¹ : Aˣ) : A) := by
          rw [h1, h2, mul_one, one_mul]
    _ = ((u₁⁻¹ : Aˣ) : A) * ((u₂ : A) - (u₁ : A)) * ((u₂⁻¹ : Aˣ) : A) := by noncomm_ring

/-- Noncommutative second resolvent identity (right form): `u₁⁻¹ - u₂⁻¹ = u₂⁻¹ (u₂ - u₁) u₁⁻¹`. -/
theorem unit_inv_sub_inv_right (u₁ u₂ : Aˣ) :
    ((u₁⁻¹ : Aˣ) : A) - ((u₂⁻¹ : Aˣ) : A) =
      ((u₂⁻¹ : Aˣ) : A) * ((u₂ : A) - (u₁ : A)) * ((u₁⁻¹ : Aˣ) : A) := by
  have h1 : (u₁ : A) * ((u₁⁻¹ : Aˣ) : A) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : ((u₂⁻¹ : Aˣ) : A) * (u₂ : A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc ((u₁⁻¹ : Aˣ) : A) - ((u₂⁻¹ : Aˣ) : A)
      = (((u₂⁻¹ : Aˣ) : A) * (u₂ : A)) * ((u₁⁻¹ : Aˣ) : A) -
          ((u₂⁻¹ : Aˣ) : A) * ((u₁ : A) * ((u₁⁻¹ : Aˣ) : A)) := by
          rw [h1, h2, one_mul, mul_one]
    _ = ((u₂⁻¹ : Aˣ) : A) * ((u₂ : A) - (u₁ : A)) * ((u₁⁻¹ : Aˣ) : A) := by noncomm_ring

/-- **Noncommutative Operator Woodbury Identity:**
`(u - a v b)⁻¹ = u⁻¹ + u⁻¹ a (v⁻¹ - b u⁻¹ a)⁻¹ b u⁻¹` over any noncommutative `[Ring A]`. -/
theorem woodbury_resolvent (u v s : Aˣ) (a b : A)
    (hs : (s : A) = ((v⁻¹ : Aˣ) : A) - b * ((u⁻¹ : Aˣ) : A) * a) :
    ((u : A) - a * (v : A) * b) *
        (((u⁻¹ : Aˣ) : A) + ((u⁻¹ : Aˣ) : A) * a * ((s⁻¹ : Aˣ) : A) * b * ((u⁻¹ : Aˣ) : A)) = 1 ∧
      (((u⁻¹ : Aˣ) : A) + ((u⁻¹ : Aˣ) : A) * a * ((s⁻¹ : Aˣ) : A) * b * ((u⁻¹ : Aˣ) : A)) *
        ((u : A) - a * (v : A) * b) = 1 := by
  have huR : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have huL : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hvR : (v : A) * ((v⁻¹ : Aˣ) : A) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hvL : ((v⁻¹ : Aˣ) : A) * (v : A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hsR : (s : A) * ((s⁻¹ : Aˣ) : A) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hsL : ((s⁻¹ : Aˣ) : A) * (s : A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hS_cancelR :
      (1 - (v : A) * b * ((u⁻¹ : Aˣ) : A) * a) * ((s⁻¹ : Aˣ) : A) = (v : A) := by
    calc (1 - (v : A) * b * ((u⁻¹ : Aˣ) : A) * a) * ((s⁻¹ : Aˣ) : A)
        = (v : A) * (((v⁻¹ : Aˣ) : A) - b * ((u⁻¹ : Aˣ) : A) * a) * ((s⁻¹ : Aˣ) : A) := by
          calc (1 - (v : A) * b * ((u⁻¹ : Aˣ) : A) * a) * ((s⁻¹ : Aˣ) : A)
              = ((v : A) * ((v⁻¹ : Aˣ) : A) - (v : A) * b * ((u⁻¹ : Aˣ) : A) * a) *
                  ((s⁻¹ : Aˣ) : A) := by rw [hvR]
            _ = (v : A) * (((v⁻¹ : Aˣ) : A) - b * ((u⁻¹ : Aˣ) : A) * a) *
                  ((s⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = (v : A) * ((s : A) * ((s⁻¹ : Aˣ) : A)) := by rw [← hs]; noncomm_ring
      _ = (v : A) := by rw [hsR, mul_one]
  have hS_cancelL :
      ((s⁻¹ : Aˣ) : A) * (1 - b * ((u⁻¹ : Aˣ) : A) * a * (v : A)) = (v : A) := by
    calc ((s⁻¹ : Aˣ) : A) * (1 - b * ((u⁻¹ : Aˣ) : A) * a * (v : A))
        = ((s⁻¹ : Aˣ) : A) * ((((v⁻¹ : Aˣ) : A) - b * ((u⁻¹ : Aˣ) : A) * a) * (v : A)) := by
          calc ((s⁻¹ : Aˣ) : A) * (1 - b * ((u⁻¹ : Aˣ) : A) * a * (v : A))
              = ((s⁻¹ : Aˣ) : A) * (((v⁻¹ : Aˣ) : A) * (v : A) -
                  b * ((u⁻¹ : Aˣ) : A) * a * (v : A)) := by rw [hvL]
            _ = ((s⁻¹ : Aˣ) : A) * ((((v⁻¹ : Aˣ) : A) - b * ((u⁻¹ : Aˣ) : A) * a) *
                  (v : A)) := by noncomm_ring
      _ = (((s⁻¹ : Aˣ) : A) * (s : A)) * (v : A) := by rw [← hs]; noncomm_ring
      _ = (v : A) := by rw [hsL, one_mul]
  refine ⟨?_, ?_⟩
  · calc ((u : A) - a * (v : A) * b) *
          (((u⁻¹ : Aˣ) : A) + ((u⁻¹ : Aˣ) : A) * a * ((s⁻¹ : Aˣ) : A) * b * ((u⁻¹ : Aˣ) : A))
        = (u : A) * ((u⁻¹ : Aˣ) : A) +
            ((u : A) * ((u⁻¹ : Aˣ) : A)) * a * ((s⁻¹ : Aˣ) : A) * b * ((u⁻¹ : Aˣ) : A) -
            a * (v : A) * b * ((u⁻¹ : Aˣ) : A) -
            a * (v : A) * b * ((u⁻¹ : Aˣ) : A) * a * ((s⁻¹ : Aˣ) : A) * b * ((u⁻¹ : Aˣ) : A) := by
          noncomm_ring
      _ = 1 + a * ((1 - (v : A) * b * ((u⁻¹ : Aˣ) : A) * a) * ((s⁻¹ : Aˣ) : A)) *
              b * ((u⁻¹ : Aˣ) : A) - a * (v : A) * b * ((u⁻¹ : Aˣ) : A) := by
          rw [huR]; noncomm_ring
      _ = 1 := by rw [hS_cancelR]; noncomm_ring
  · calc (((u⁻¹ : Aˣ) : A) + ((u⁻¹ : Aˣ) : A) * a * ((s⁻¹ : Aˣ) : A) * b * ((u⁻¹ : Aˣ) : A)) *
          ((u : A) - a * (v : A) * b)
        = ((u⁻¹ : Aˣ) : A) * (u : A) +
            ((u⁻¹ : Aˣ) : A) * a * ((s⁻¹ : Aˣ) : A) * b * (((u⁻¹ : Aˣ) : A) * (u : A)) -
            ((u⁻¹ : Aˣ) : A) * a * (v : A) * b -
            ((u⁻¹ : Aˣ) : A) * a * ((s⁻¹ : Aˣ) : A) * b * ((u⁻¹ : Aˣ) : A) * a * (v : A) * b := by
          noncomm_ring
      _ = 1 + ((u⁻¹ : Aˣ) : A) * a *
              (((s⁻¹ : Aˣ) : A) * (1 - b * ((u⁻¹ : Aˣ) : A) * a * (v : A))) * b -
            ((u⁻¹ : Aˣ) : A) * a * (v : A) * b := by
          rw [huL]; noncomm_ring
      _ = 1 := by rw [hS_cancelL]; noncomm_ring

section FirstResolvent

variable {R : Type*} [CommRing R] [Algebra R A]

/-- Noncommutative First Resolvent Identity: `(z·1 - a)⁻¹ - (w·1 - a)⁻¹ = (w - z) • ((z·1 - a)⁻¹ (w·1 - a)⁻¹)`. -/
theorem first_resolvent_identity {a : A} {z w : R} (uz uw : Aˣ)
    (huz : (uz : A) = algebraMap R A z - a) (huw : (uw : A) = algebraMap R A w - a) :
    ((uz⁻¹ : Aˣ) : A) - ((uw⁻¹ : Aˣ) : A) =
      (w - z) • (((uz⁻¹ : Aˣ) : A) * ((uw⁻¹ : Aˣ) : A)) := by
  have h := unit_inv_sub_inv_left uz uw
  have hdiff : (uw : A) - (uz : A) = algebraMap R A (w - z) := by
    rw [huw, huz, map_sub]; noncomm_ring
  rw [h, hdiff, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one,
      Algebra.smul_mul_assoc]

/-- Noncommutative resolvents of the same operator `a` at distinct parameters `z, w` commute. -/
theorem resolvent_comm {a : A} {z w : R} (uz uw : Aˣ)
    (huz : (uz : A) = algebraMap R A z - a) (huw : (uw : A) = algebraMap R A w - a) :
    ((uz⁻¹ : Aˣ) : A) * ((uw⁻¹ : Aˣ) : A) = ((uw⁻¹ : Aˣ) : A) * ((uz⁻¹ : Aˣ) : A) := by
  have hcomm_u : (uz : A) * (uw : A) = (uw : A) * (uz : A) := by
    rw [huz, huw]
    calc (algebraMap R A z - a) * (algebraMap R A w - a)
        = algebraMap R A z * algebraMap R A w - algebraMap R A z * a -
            a * algebraMap R A w + a * a := by noncomm_ring
      _ = algebraMap R A w * algebraMap R A z - a * algebraMap R A z -
            algebraMap R A w * a + a * a := by
          rw [← map_mul, mul_comm z w, map_mul, Algebra.commutes z a, Algebra.commutes w a]
      _ = (algebraMap R A w - a) * (algebraMap R A z - a) := by noncomm_ring
  have h1 : ((uw⁻¹ : Aˣ) : A) * ((uz⁻¹ : Aˣ) : A) * ((uz : A) * (uw : A)) = 1 := by
    calc ((uw⁻¹ : Aˣ) : A) * ((uz⁻¹ : Aˣ) : A) * ((uz : A) * (uw : A))
        = ((uw⁻¹ : Aˣ) : A) * (((uz⁻¹ : Aˣ) : A) * (uz : A)) * (uw : A) := by noncomm_ring
      _ = ((uw⁻¹ : Aˣ) : A) * (uw : A) := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc ((uz⁻¹ : Aˣ) : A) * ((uw⁻¹ : Aˣ) : A)
      = (((uw⁻¹ : Aˣ) : A) * ((uz⁻¹ : Aˣ) : A) * ((uz : A) * (uw : A))) *
          (((uz⁻¹ : Aˣ) : A) * ((uw⁻¹ : Aˣ) : A)) := by rw [h1, one_mul]
    _ = ((uw⁻¹ : Aˣ) : A) * ((uz⁻¹ : Aˣ) : A) * (((uw : A) * (uz : A)) *
          (((uz⁻¹ : Aˣ) : A) * ((uw⁻¹ : Aˣ) : A))) := by
          rw [← hcomm_u]; noncomm_ring
    _ = ((uw⁻¹ : Aˣ) : A) * ((uz⁻¹ : Aˣ) : A) := by
          have h3 : ((uw : A) * (uz : A)) * (((uz⁻¹ : Aˣ) : A) * ((uw⁻¹ : Aˣ) : A)) = 1 := by
            calc ((uw : A) * (uz : A)) * (((uz⁻¹ : Aˣ) : A) * ((uw⁻¹ : Aˣ) : A))
                = (uw : A) * ((uz : A) * ((uz⁻¹ : Aˣ) : A)) * ((uw⁻¹ : Aˣ) : A) := by noncomm_ring
              _ = 1 := by
                  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one,
                      ← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [h3, mul_one]

end FirstResolvent

end ResolventAndWoodbury

section JacobsonAndSpectrum

/-- **Noncommutative Jacobson Identity:**
If `1 - a * b` is a unit `u`, then `1 + b * u⁻¹ * a` is the two-sided inverse of `1 - b * a`. -/
theorem jacobson_unit_inv {A : Type*} [Ring A] (a b : A) (u : Aˣ) (hu : (u : A) = 1 - a * b) :
    (1 - b * a) * (1 + b * ((u⁻¹ : Aˣ) : A) * a) = 1 ∧
      (1 + b * ((u⁻¹ : Aˣ) : A) * a) * (1 - b * a) = 1 := by
  have huR : (1 - a * b) * ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have huL : ((u⁻¹ : Aˣ) : A) * (1 - a * b) = 1 := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨?_, ?_⟩
  · calc (1 - b * a) * (1 + b * ((u⁻¹ : Aˣ) : A) * a)
        = 1 - b * a + b * (((1 - a * b) * ((u⁻¹ : Aˣ) : A)) * a) := by noncomm_ring
      _ = 1 - b * a + b * a := by rw [huR, one_mul]
      _ = 1 := by noncomm_ring
  · calc (1 + b * ((u⁻¹ : Aˣ) : A) * a) * (1 - b * a)
        = 1 - b * a + b * ((((u⁻¹ : Aˣ) : A) * (1 - a * b)) * a) := by noncomm_ring
      _ = 1 - b * a + b * a := by rw [huL, one_mul]
      _ = 1 := by noncomm_ring

/-- **Jacobson's Lemma:** In any noncommutative ring, `1 - a * b` is a unit iff `1 - b * a` is a unit. -/
theorem isUnit_one_sub_mul_iff {A : Type*} [Ring A] (a b : A) :
    IsUnit (1 - a * b) ↔ IsUnit (1 - b * a) := by
  constructor
  · rintro ⟨u, hu⟩
    have h := jacobson_unit_inv a b u hu
    exact ⟨⟨1 - b * a, 1 + b * ((u⁻¹ : Aˣ) : A) * a, h.1, h.2⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have h := jacobson_unit_inv b a u hu
    exact ⟨⟨1 - a * b, 1 + a * ((u⁻¹ : Aˣ) : A) * b, h.1, h.2⟩, rfl⟩

/-- Nonzero spectrum invariance `z ∈ σ(a * b) ↔ z ∈ σ(b * a)` over any field `𝕜`. -/
theorem mem_spectrum_mul_comm_of_ne_zero {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {z : 𝕜} (hz : z ≠ 0) (a b : A) :
    z ∈ spectrum 𝕜 (a * b) ↔ z ∈ spectrum 𝕜 (b * a) := by
  have h := spectrum.nonzero_mul_comm (𝕜 := 𝕜) a b
  have hmem : z ∈ spectrum 𝕜 (a * b) \ {0} ↔ z ∈ spectrum 𝕜 (b * a) \ {0} := by rw [h]
  simpa [hz] using hmem

/-- Conjugation by any unit `u : Aˣ` preserves the full noncommutative spectrum. -/
theorem mem_spectrum_conj_iff {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    (u : Aˣ) (a : A) (z : 𝕜) :
    z ∈ spectrum 𝕜 ((u : A) * a * ((u⁻¹ : Aˣ) : A)) ↔ z ∈ spectrum 𝕜 a := by
  simp only [spectrum.mem_iff]
  have hconj : algebraMap 𝕜 A z - (u : A) * a * ((u⁻¹ : Aˣ) : A) =
      (u : A) * (algebraMap 𝕜 A z - a) * ((u⁻¹ : Aˣ) : A) := by
    calc algebraMap 𝕜 A z - (u : A) * a * ((u⁻¹ : Aˣ) : A)
        = ((u : A) * ((u⁻¹ : Aˣ) : A)) * algebraMap 𝕜 A z -
            (u : A) * a * ((u⁻¹ : Aˣ) : A) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      _ = (u : A) * algebraMap 𝕜 A z * ((u⁻¹ : Aˣ) : A) -
            (u : A) * a * ((u⁻¹ : Aˣ) : A) := by
          rw [mul_assoc (u : A) ((u⁻¹ : Aˣ) : A) (algebraMap 𝕜 A z),
              ← Algebra.commutes z ((u⁻¹ : Aˣ) : A), ← mul_assoc]
      _ = (u : A) * (algebraMap 𝕜 A z - a) * ((u⁻¹ : Aˣ) : A) := by noncomm_ring
  rw [hconj]
  constructor
  · intro h hu
    apply h
    exact (u.isUnit.mul hu).mul u⁻¹.isUnit
  · intro h hu
    apply h
    have heq : ((u⁻¹ : Aˣ) : A) * ((u : A) * (algebraMap 𝕜 A z - a) * ((u⁻¹ : Aˣ) : A)) *
        (u : A) = algebraMap 𝕜 A z - a := by
      calc ((u⁻¹ : Aˣ) : A) * ((u : A) * (algebraMap 𝕜 A z - a) * ((u⁻¹ : Aˣ) : A)) * (u : A)
          = (((u⁻¹ : Aˣ) : A) * (u : A)) * (algebraMap 𝕜 A z - a) *
              (((u⁻¹ : Aˣ) : A) * (u : A)) := by noncomm_ring
        _ = algebraMap 𝕜 A z - a := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one]
    rw [← heq]
    exact (u⁻¹.isUnit.mul hu).mul u.isUnit

end JacobsonAndSpectrum

section BanachAlgebraTopology

/-- Perturbations within `‖u⁻¹‖⁻¹` of a unit remain invertible in any complete normed ring `A`. -/
theorem isUnit_of_norm_sub_lt_inv_norm {A : Type*} [NormedRing A] [CompleteSpace A]
    (u : Aˣ) {x : A} (hx : ‖x - (u : A)‖ < ‖((u⁻¹ : Aˣ) : A)‖⁻¹) : IsUnit x :=
  (Units.ofNearby u x hx).isUnit

/-- Noncommutative Lipschitz continuity of unit inversion. -/
theorem norm_inv_sub_inv_le {A : Type*} [NormedRing A] (u₁ u₂ : Aˣ) :
    ‖((u₁⁻¹ : Aˣ) : A) - ((u₂⁻¹ : Aˣ) : A)‖ ≤
      ‖((u₁⁻¹ : Aˣ) : A)‖ * ‖(u₂ : A) - (u₁ : A)‖ * ‖((u₂⁻¹ : Aˣ) : A)‖ := by
  rw [unit_inv_sub_inv_left u₁ u₂]
  exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- Neumann norm bound `‖(1 - t)⁻¹‖ ≤ (1 - ‖t‖)⁻¹` without requiring commutativity. -/
theorem norm_one_sub_inv_le {A : Type*} [NormedRing A] [NormOneClass A]
    {t : A} (ht : ‖t‖ < 1) (u : Aˣ) (hu : (u : A) = 1 - t) :
    ‖((u⁻¹ : Aˣ) : A)‖ ≤ (1 - ‖t‖)⁻¹ := by
  have h1 : ((u⁻¹ : Aˣ) : A) = 1 + t * ((u⁻¹ : Aˣ) : A) := by
    have hmul : (1 - t) * ((u⁻¹ : Aˣ) : A) = 1 := by
      rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc ((u⁻¹ : Aˣ) : A) = (1 - t) * ((u⁻¹ : Aˣ) : A) + t * ((u⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = 1 + t * ((u⁻¹ : Aˣ) : A) := by rw [hmul]
  have hnorm : ‖((u⁻¹ : Aˣ) : A)‖ ≤ 1 + ‖t‖ * ‖((u⁻¹ : Aˣ) : A)‖ := by
    calc ‖((u⁻¹ : Aˣ) : A)‖ = ‖1 + t * ((u⁻¹ : Aˣ) : A)‖ := congrArg norm h1
      _ ≤ ‖(1 : A)‖ + ‖t * ((u⁻¹ : Aˣ) : A)‖ := norm_add_le _ _
      _ ≤ 1 + ‖t‖ * ‖((u⁻¹ : Aˣ) : A)‖ := by
          rw [norm_one]; exact add_le_add_right (norm_mul_le _ _) 1
  have hpos : 0 < 1 - ‖t‖ := sub_pos.mpr ht
  have hprod : ‖((u⁻¹ : Aˣ) : A)‖ * (1 - ‖t‖) ≤ 1 := by linarith
  exact (le_div_iff₀ hpos).mpr hprod |>.trans_eq (by rw [one_div])

/-- Explicit resolvent norm bound `‖(z•1 - a)⁻¹‖ ≤ (‖z‖ - ‖a‖)⁻¹` for `‖a‖ < ‖z‖`. -/
theorem norm_resolvent_le {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    [NormOneClass A] {a : A} {z : 𝕜} (hlt : ‖a‖ < ‖z‖) (u : Aˣ)
    (hu : (u : A) = algebraMap 𝕜 A z - a) :
    ‖((u⁻¹ : Aˣ) : A)‖ ≤ (‖z‖ - ‖a‖)⁻¹ := by
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg a) hlt
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  let t : A := z⁻¹ • a
  have ht_norm : ‖t‖ = ‖z‖⁻¹ * ‖a‖ := by
    simp [t, norm_smul]
  have ht_lt : ‖t‖ < 1 := by
    rw [ht_norm]
    exact (inv_mul_lt_one₀ hz_pos).mpr hlt
  let v : Aˣ :=
    { val := 1 - t
      inv := z • ((u⁻¹ : Aˣ) : A)
      val_inv := by
        calc (1 - z⁻¹ • a) * (z • ((u⁻¹ : Aˣ) : A))
            = (z • (1 - z⁻¹ • a)) * ((u⁻¹ : Aˣ) : A) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          _ = (algebraMap 𝕜 A z - a) * ((u⁻¹ : Aˣ) : A) := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hz_ne, one_smul,
                  Algebra.algebraMap_eq_smul_one]
          _ = 1 := by rw [← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      inv_val := by
        calc (z • ((u⁻¹ : Aˣ) : A)) * (1 - z⁻¹ • a)
            = ((u⁻¹ : Aˣ) : A) * (z • (1 - z⁻¹ • a)) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
          _ = ((u⁻¹ : Aˣ) : A) * (algebraMap 𝕜 A z - a) := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hz_ne, one_smul,
                  Algebra.algebraMap_eq_smul_one]
          _ = 1 := by rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one] }
  have hv_norm := norm_one_sub_inv_le ht_lt v rfl
  have hv_inv : ((v⁻¹ : Aˣ) : A) = z • ((u⁻¹ : Aˣ) : A) := rfl
  rw [hv_inv, norm_smul, ht_norm] at hv_norm
  have hu_le : ‖((u⁻¹ : Aˣ) : A)‖ ≤ ‖z‖⁻¹ * (1 - ‖z‖⁻¹ * ‖a‖)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hv_norm (inv_nonneg.mpr (le_of_lt hz_pos))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hz_pos), one_mul] at hmul
  have hden : ‖z‖ * (1 - ‖z‖⁻¹ * ‖a‖) = ‖z‖ - ‖a‖ := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hz_pos), one_mul]
  have hinv_eq : ‖z‖⁻¹ * (1 - ‖z‖⁻¹ * ‖a‖)⁻¹ = (‖z‖ - ‖a‖)⁻¹ := by
    rw [← mul_inv, hden]
  exact hinv_eq ▸ hu_le

/-- Openness of the resolvent set in any complete noncommutative normed `𝕜`-algebra. -/
theorem isOpen_resolventSet_banach {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] (a : A) : IsOpen (resolventSet 𝕜 a) :=
  spectrum.isOpen_resolventSet a

/-- Closedness of the spectrum in any complete noncommutative normed `𝕜`-algebra. -/
theorem isClosed_spectrum_banach {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] [CompleteSpace A] (a : A) : IsClosed (spectrum 𝕜 a) :=
  spectrum.isClosed a

end BanachAlgebraTopology

end InfoGeometry.NoncommTopology.NoncommBanachSpectrumResolvent
