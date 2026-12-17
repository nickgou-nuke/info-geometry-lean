/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge
import InfoGeometry.Core.UniversalTwoIdempotentClifford
import InfoGeometry.Algebraic.NoncommBaerRickartRings
import InfoGeometry.NoncommTopology.NoncommBanachSpectrumResolvent
import InfoGeometry.Topology.NoncommBanachExpComponent
import InfoGeometry.Topology.NoncommBanachStarProjectionTopology
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Bounded Modular Hamiltonian & Longo Cutting-Fraction Closure

This module closes the noncommutative bounded-gap bridge between:
1. Two-idempotent spectral-gap invertibility (`‖B‖ < 1`, `‖p - q‖ < 1`) for `1 + B`, `1 - B`,
   `B = overlap p q`, `Δ = modularDelta p q hB = (1 - B) * (1 + B)⁻¹`, and `1 - Δ`, recovering
   Longo's cutting-fraction formula `boundedCut p bInv = p * (1 + Δ) * (1 - Δ)⁻¹` together with
   idempotence and the Dereziński–Gaß mixed chart `p * (bInv * bInv) * q`.
2. The bounded modular Hamiltonian `K = modularHamiltonian B = 2 • artanhSeries B = log (1 + B) - log (1 - B)`,
   its exponential law `exp (-K) = Δ` and `exp K = (1 + B) * (1 - B)⁻¹`, the noncommutative Cayley
   intertwining `B * (1 + Δ) = 1 - Δ`, star self-adjointness, and `-log Δ = K` for `‖B‖ < 1 / 3`.
3. Baer-`*` projection lattice unification characterizing `rightAnn {overlap p q}` and vanishing of
   its Baer projection generator via incompatibility of nonzero subprojections below `(p, 1 - q)` and
   `(1 - p, q)`, together with `ProjLe` compatibility for `boundedCut`.

All Banach-algebra results hold over arbitrary noncommutative complete normed real algebras
`[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]`.
-/

open scoped Topology

noncomputable section

namespace InfoGeometry.Modular.BoundedModularHamiltonianClosure

open InfoGeometry.Core.UniversalTwoIdempotentClifford
open InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge
open InfoGeometry.Algebraic.NoncommBaerRickartRings
open InfoGeometry.NoncommTopology.NoncommBanachSpectrumResolvent
open InfoGeometry.Topology.NoncommBanachExpComponent
open InfoGeometry.Topology.NoncommBanachStarProjection

section SpectralGapInvertibility

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

omit [NormedAlgebra ℝ A] [NormOneClass A] in
/-- Neumann unit `1 + B` via `Units.oneSub (-B)` when `‖B‖ < 1`, with explicit inverse
`∑' n, (-B) ^ n`. -/
def oneAddUnit (B : A) (hB : ‖B‖ < 1) : Aˣ :=
  Units.copy (Units.oneSub (-B) (by simpa [norm_neg] using hB))
    (1 + B) (sub_neg_eq_add 1 B).symm (∑' n : ℕ, (-B) ^ n) rfl

omit [NormedAlgebra ℝ A] [NormOneClass A] in
@[simp]
theorem coe_oneAddUnit (B : A) (hB : ‖B‖ < 1) : (oneAddUnit B hB : A) = 1 + B :=
  rfl

omit [NormedAlgebra ℝ A] [NormOneClass A] in
theorem coe_inv_oneAddUnit (B : A) (hB : ‖B‖ < 1) :
    (((oneAddUnit B hB)⁻¹ : Aˣ) : A) = ∑' n : ℕ, (-B) ^ n :=
  rfl

omit [NormedAlgebra ℝ A] [NormOneClass A] in
theorem one_add_mul_oneAddUnit_inv (B : A) (hB : ‖B‖ < 1) :
    (1 + B) * (((oneAddUnit B hB)⁻¹ : Aˣ) : A) = 1 := by
  change (oneAddUnit B hB : A) * (((oneAddUnit B hB)⁻¹ : Aˣ) : A) = 1
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

omit [NormedAlgebra ℝ A] [NormOneClass A] in
theorem oneAddUnit_inv_mul_one_add (B : A) (hB : ‖B‖ < 1) :
    (((oneAddUnit B hB)⁻¹ : Aˣ) : A) * (1 + B) = 1 := by
  change (((oneAddUnit B hB)⁻¹ : Aˣ) : A) * (oneAddUnit B hB : A) = 1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

omit [NormedAlgebra ℝ A] in
/-- Neumann inverse bound `‖(1 + B)⁻¹‖ ≤ (1 - ‖B‖)⁻¹` for `‖B‖ < 1`. -/
theorem norm_oneAddUnit_inv_le (B : A) (hB : ‖B‖ < 1) :
    ‖(((oneAddUnit B hB)⁻¹ : Aˣ) : A)‖ ≤ (1 - ‖B‖)⁻¹ := by
  have h := norm_one_sub_inv_le (t := -B) (by simpa [norm_neg] using hB)
    (oneAddUnit B hB) (by rw [coe_oneAddUnit, sub_neg_eq_add])
  simpa [norm_neg] using h

omit [NormedAlgebra ℝ A] [NormOneClass A] in
/-- Invertibility of `1 - δ` whenever `‖δ‖ < 1`, via `Units.oneSub`. -/
theorem isUnit_one_sub_of_norm_lt_one {δ : A} (hδ : ‖δ‖ < 1) : IsUnit (1 - δ) :=
  (Units.oneSub δ hδ).isUnit

omit [NormedAlgebra ℝ A] in
/-- Neumann inverse bound `‖(1 - δ)⁻¹‖ ≤ (1 - ‖δ‖)⁻¹` for `‖δ‖ < 1`. -/
theorem norm_oneSub_inv_le {δ : A} (hδ : ‖δ‖ < 1) :
    ‖(((Units.oneSub δ hδ)⁻¹ : Aˣ) : A)‖ ≤ (1 - ‖δ‖)⁻¹ :=
  norm_one_sub_inv_le hδ (Units.oneSub δ hδ) rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A] in
theorem norm_difference_sq_lt_one {p q : A} (hD : ‖difference p q‖ < 1) :
    ‖difference p q ^ 2‖ < 1 := by
  calc
    ‖difference p q ^ 2‖ ≤ ‖difference p q‖ ^ 2 := norm_pow_le' (difference p q) (by norm_num)
    _ = ‖difference p q‖ * ‖difference p q‖ := sq _
    _ ≤ ‖difference p q‖ * 1 := mul_le_mul_of_nonneg_left hD.le (norm_nonneg _)
    _ < 1 := by linarith

omit [NormedAlgebra ℝ A] [NormOneClass A] in
/-- Explicit two-sided unit structure for `B = overlap p q` when `p² = p`, `q² = q`, and
`‖p - q‖ < 1`, using `B² = 1 - D²` and `bInv = B * (1 - D²)⁻¹`. -/
def overlapUnit {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hD : ‖difference p q‖ < 1) : Aˣ :=
  let uSq := Units.oneSub (difference p q ^ 2) (norm_difference_sq_lt_one hD)
  let bInv : A := overlap p q * (((uSq⁻¹ : Aˣ) : A))
  have hSq_val : (uSq : A) = overlap p q * overlap p q := by
    change 1 - difference p q ^ 2 = overlap p q * overlap p q
    rw [← pow_two]
    exact sub_eq_iff_eq_add.mpr (by rw [← square_sum hp hq, add_comm])
  have hcomm_sq : Commute (overlap p q) (uSq : A) := by
    rw [commute_iff_eq, hSq_val, mul_assoc]
  have hcomm_inv : Commute (overlap p q) (((uSq⁻¹ : Aˣ) : A)) :=
    hcomm_sq.units_inv_right
  { val := overlap p q
    inv := bInv
    val_inv := by
      change overlap p q * (overlap p q * (((uSq⁻¹ : Aˣ) : A))) = 1
      rw [← mul_assoc, ← hSq_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    inv_val := by
      change (overlap p q * (((uSq⁻¹ : Aˣ) : A))) * overlap p q = 1
      rw [hcomm_inv.eq, mul_assoc, ← hSq_val, ← Units.val_mul, inv_mul_cancel, Units.val_one] }

omit [NormedAlgebra ℝ A] [NormOneClass A] in
@[simp]
theorem coe_overlapUnit {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hD : ‖difference p q‖ < 1) : (overlapUnit hp hq hD : A) = overlap p q :=
  rfl

omit [NormedAlgebra ℝ A] [NormOneClass A] in
theorem coe_inv_overlapUnit {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hD : ‖difference p q‖ < 1) :
    (((overlapUnit hp hq hD)⁻¹ : Aˣ) : A) =
      overlap p q * (((Units.oneSub (difference p q ^ 2) (norm_difference_sq_lt_one hD))⁻¹ : Aˣ) : A) :=
  rfl

omit [NormedAlgebra ℝ A] [NormOneClass A] in
theorem overlap_mul_overlapUnit_inv {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hD : ‖difference p q‖ < 1) :
    overlap p q * (((overlapUnit hp hq hD)⁻¹ : Aˣ) : A) = 1 := by
  change (overlapUnit hp hq hD : A) * (((overlapUnit hp hq hD)⁻¹ : Aˣ) : A) = 1
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

omit [NormedAlgebra ℝ A] [NormOneClass A] in
theorem overlapUnit_inv_mul_overlap {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hD : ‖difference p q‖ < 1) :
    (((overlapUnit hp hq hD)⁻¹ : Aˣ) : A) * overlap p q = 1 := by
  change (((overlapUnit hp hq hD)⁻¹ : Aˣ) : A) * (overlapUnit hp hq hD : A) = 1
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

omit [NormedAlgebra ℝ A] [NormOneClass A] in
/-- Whenever `p² = p`, `q² = q`, and `‖p - q‖ < 1`, the overlap `B = p + q - 1` is a unit. -/
theorem isUnit_overlap_of_difference_norm_lt_one {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hD : ‖difference p q‖ < 1) : IsUnit (overlap p q) :=
  ⟨overlapUnit hp hq hD, rfl⟩

omit [NormedAlgebra ℝ A] [NormOneClass A] in
/-- Bounded modular operator `Δ = (1 - B) * (1 + B)⁻¹` on the spectral-gap chart `‖B‖ < 1`. -/
def modularDelta (p q : A) (hB : ‖overlap p q‖ < 1) : A :=
  modularRatio p q (((oneAddUnit (overlap p q) hB)⁻¹ : Aˣ) : A)

omit [NormedAlgebra ℝ A] [NormOneClass A] in
theorem modularDelta_eq (p q : A) (hB : ‖overlap p q‖ < 1) :
    modularDelta p q hB = (1 - overlap p q) * (((oneAddUnit (overlap p q) hB)⁻¹ : Aˣ) : A) :=
  rfl

omit [NormedAlgebra ℝ A] [NormOneClass A] in
/-- Noncommutative Cayley identities for any element `B` with `‖B‖ < 1` and
`Δ = (1 - B) * (1 + B)⁻¹`. -/
theorem cayley_of_norm_lt_one (B : A) (hB : ‖B‖ < 1) :
    let Δ : A := (1 - B) * (((oneAddUnit B hB)⁻¹ : Aˣ) : A)
    B * (1 + Δ) = 1 - Δ ∧ (1 + B) * Δ = 1 - B := by
  intro Δ
  let rInv : A := (((oneAddUnit B hB)⁻¹ : Aˣ) : A)
  have h1B : (1 + B) * rInv = 1 := one_add_mul_oneAddUnit_inv B hB
  have hcomm_sub : Commute (1 + B) (1 - B) := by
    rw [commute_iff_eq]
    noncomm_ring
  have hcomm_B_add : Commute B (1 + B) := by
    rw [commute_iff_eq]
    noncomm_ring
  have hcomm_B_inv : Commute B rInv :=
    (show Commute B (oneAddUnit B hB : A) from hcomm_B_add).units_inv_right
  have h_one_add_Δ : 1 + Δ = (2 : A) * rInv := by
    calc
      1 + Δ = (1 + B) * rInv + (1 - B) * rInv := by rw [h1B]
      _ = ((1 + B) + (1 - B)) * rInv := by rw [← add_mul]
      _ = (2 : A) * rInv := by noncomm_ring
  have h_one_sub_Δ : 1 - Δ = (2 : A) * B * rInv := by
    calc
      1 - Δ = (1 + B) * rInv - (1 - B) * rInv := by rw [h1B]
      _ = ((1 + B) - (1 - B)) * rInv := by rw [← sub_mul]
      _ = (2 : A) * B * rInv := by noncomm_ring
  refine ⟨?_, ?_⟩
  · calc
      B * (1 + Δ) = B * ((2 : A) * rInv) := by rw [h_one_add_Δ]
      _ = (2 : A) * (B * rInv) := by noncomm_ring
      _ = (2 : A) * B * rInv := by rw [mul_assoc]
      _ = 1 - Δ := h_one_sub_Δ.symm
  · calc
      (1 + B) * Δ = ((1 + B) * (1 - B)) * rInv := by dsimp [Δ]; rw [← mul_assoc]
      _ = ((1 - B) * (1 + B)) * rInv := by rw [hcomm_sub.eq]
      _ = (1 - B) * ((1 + B) * rInv) := by rw [mul_assoc]
      _ = 1 - B := by rw [h1B, mul_one]

omit [NormedAlgebra ℝ A] [NormOneClass A] in
/-- Noncommutative Cayley identities `B * (1 + Δ) = 1 - Δ` and `(1 + B) * Δ = 1 - B`
for `B = overlap p q` and `Δ = modularDelta p q hB`. -/
theorem overlap_cayley_modularDelta (p q : A) (hB : ‖overlap p q‖ < 1) :
    overlap p q * (1 + modularDelta p q hB) = 1 - modularDelta p q hB ∧
      (1 + overlap p q) * modularDelta p q hB = 1 - overlap p q :=
  cayley_of_norm_lt_one (overlap p q) hB

omit [NormedAlgebra ℝ A] [NormOneClass A] in
theorem one_sub_modularDelta_eq (p q : A) (hB : ‖overlap p q‖ < 1) :
    1 - modularDelta p q hB =
      2 * overlap p q * (((oneAddUnit (overlap p q) hB)⁻¹ : Aˣ) : A) := by
  have h1B : (1 + overlap p q) * (((oneAddUnit (overlap p q) hB)⁻¹ : Aˣ) : A) = 1 :=
    one_add_mul_oneAddUnit_inv (overlap p q) hB
  calc
    1 - modularDelta p q hB
        = (1 + overlap p q) * (((oneAddUnit (overlap p q) hB)⁻¹ : Aˣ) : A) -
            (1 - overlap p q) * (((oneAddUnit (overlap p q) hB)⁻¹ : Aˣ) : A) := by
          rw [h1B, modularDelta_eq]
    _ = ((1 + overlap p q) - (1 - overlap p q)) *
          (((oneAddUnit (overlap p q) hB)⁻¹ : Aˣ) : A) := by rw [← sub_mul]
    _ = 2 * overlap p q * (((oneAddUnit (overlap p q) hB)⁻¹ : Aˣ) : A) := by noncomm_ring

omit [NormOneClass A] in
/-- Invertibility of `1 - Δ` when `‖overlap p q‖ < 1` and `IsUnit (overlap p q)`, using
`1 - Δ = 2 * B * (1 + B)⁻¹`. -/
theorem isUnit_one_sub_modularDelta (p q : A) (hB : ‖overlap p q‖ < 1)
    (hB_unit : IsUnit (overlap p q)) : IsUnit (1 - modularDelta p q hB) := by
  rw [one_sub_modularDelta_eq]
  have h2 : IsUnit (2 : A) := by
    have h2R : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
    rw [← map_ofNat (algebraMap ℝ A) 2]
    exact h2R.map (algebraMap ℝ A)
  exact (h2.mul hB_unit).mul ((oneAddUnit (overlap p q) hB)⁻¹).isUnit

omit [NormOneClass A] in
/-- Invertibility of `1 - Δ` under the two spectral-gap hypotheses `‖overlap p q‖ < 1` and
`‖difference p q‖ < 1`. -/
theorem isUnit_one_sub_modularDelta_of_difference_norm_lt_one {p q : A}
    (hp : p * p = p) (hq : q * q = q) (hB : ‖overlap p q‖ < 1) (hD : ‖difference p q‖ < 1) :
    IsUnit (1 - modularDelta p q hB) :=
  isUnit_one_sub_modularDelta p q hB (isUnit_overlap_of_difference_norm_lt_one hp hq hD)

omit [NormedAlgebra ℝ A] [NormOneClass A] in
/-- Direct invertibility of `1 - Δ` whenever `‖Δ‖ < 1`, via `Units.oneSub`. -/
theorem isUnit_one_sub_modularDelta_of_norm_lt_one (p q : A) (hB : ‖overlap p q‖ < 1)
    (hΔ : ‖modularDelta p q hB‖ < 1) : IsUnit (1 - modularDelta p q hB) :=
  isUnit_one_sub_of_norm_lt_one hΔ

omit [NormOneClass A] in
/-- **Longo cutting-fraction closure**: under `p² = p`, `q² = q`, `‖p - q‖ < 1`, and
`‖p + q - 1‖ < 1`, the oblique cut `boundedCut p bInv` satisfies Longo's modular formula
`p * (1 + Δ) * (1 - Δ)⁻¹`, idempotence, and the Dereziński–Gaß mixed chart
`p * (bInv * bInv) * q`. -/
theorem longoCut_eq_modularDelta_formula {p q : A} (hp : p * p = p) (hq : q * q = q)
    (hD : ‖difference p q‖ < 1) (hB : ‖overlap p q‖ < 1) :
    let bInv : A := (((overlapUnit hp hq hD)⁻¹ : Aˣ) : A)
    let Δ : A := modularDelta p q hB
    let w : Aˣ := (isUnit_one_sub_modularDelta_of_difference_norm_lt_one hp hq hB hD).unit
    boundedCut p bInv = p * (1 + Δ) * (((w⁻¹ : Aˣ) : A)) ∧
      boundedCut p bInv = p * (1 + Δ) * Ring.inverse (1 - Δ) ∧
      boundedCut p bInv * boundedCut p bInv = boundedCut p bInv ∧
      boundedCut p bInv = p * (bInv * bInv) * q := by
  intro bInv Δ w
  have hbL : bInv * overlap p q = 1 := overlapUnit_inv_mul_overlap hp hq hD
  have hbR : overlap p q * bInv = 1 := overlap_mul_overlapUnit_inv hp hq hD
  have hw_val : (w : A) = 1 - Δ := rfl
  have hwR : (1 - Δ) * (((w⁻¹ : Aˣ) : A)) = 1 := by
    rw [← hw_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hcayley : overlap p q * (1 + Δ) = 1 - Δ :=
    (overlap_cayley_modularDelta p q hB).1
  have hbInv_eq : bInv = (1 + Δ) * (((w⁻¹ : Aˣ) : A)) := by
    calc
      bInv = bInv * ((1 - Δ) * (((w⁻¹ : Aˣ) : A))) := by rw [hwR, mul_one]
      _ = bInv * ((overlap p q * (1 + Δ)) * (((w⁻¹ : Aˣ) : A))) := by rw [hcayley]
      _ = ((bInv * overlap p q) * (1 + Δ)) * (((w⁻¹ : Aˣ) : A)) := by simp only [mul_assoc]
      _ = (1 + Δ) * (((w⁻¹ : Aˣ) : A)) := by rw [hbL, one_mul]
  have hcut_w : boundedCut p bInv = p * (1 + Δ) * (((w⁻¹ : Aˣ) : A)) := by
    unfold boundedCut
    rw [hbInv_eq, mul_assoc]
  have hring_inv : Ring.inverse (1 - Δ) = (((w⁻¹ : Aˣ) : A)) := by
    rw [← hw_val, Ring.inverse_unit]
  refine ⟨hcut_w, ?_, cut_idempotent hp hq hbL hbR, cut_eq_mixed hp hq hbL hbR⟩
  rw [hring_inv]
  exact hcut_w

end SpectralGapInvertibility

section BoundedModularHamiltonian

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Odd-power hyperbolic arctangent series `artanh(B) = ∑' n, (1 / (2n + 1)) • B ^ (2n + 1)`. -/
def artanhSeries (B : A) : A :=
  ∑' n : ℕ, (1 / ((2 * n + 1 : ℕ) : ℝ)) • B ^ (2 * n + 1)

/-- Bounded modular Hamiltonian `K = 2 • artanh(B)` on the spectral-gap chart `‖B‖ < 1`. -/
def modularHamiltonian (B : A) : A :=
  (2 : ℝ) • artanhSeries B

omit [CompleteSpace A] in
theorem summable_norm_artanhSeries {B : A} (hB : ‖B‖ < 1) :
    Summable fun n : ℕ => ‖(1 / ((2 * n + 1 : ℕ) : ℝ)) • B ^ (2 * n + 1)‖ := by
  have hgeom : Summable fun n : ℕ => ‖B‖ ^ (2 * n + 1) :=
    (summable_geometric_of_lt_one (norm_nonneg B) hB).comp_injective fun a b h => by omega
  refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hcoeff_pos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hcoeff_le : ‖(1 / ((2 * n + 1 : ℕ) : ℝ))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hcoeff_pos)]
    exact div_le_one_of_le₀ (by norm_cast; omega) hcoeff_pos.le
  calc
    ‖(1 / ((2 * n + 1 : ℕ) : ℝ)) • B ^ (2 * n + 1)‖
        = ‖(1 / ((2 * n + 1 : ℕ) : ℝ))‖ * ‖B ^ (2 * n + 1)‖ := norm_smul _ _
    _ ≤ 1 * ‖B ^ (2 * n + 1)‖ := mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
    _ = ‖B ^ (2 * n + 1)‖ := one_mul _
    _ ≤ ‖B‖ ^ (2 * n + 1) := norm_pow_le' B (Nat.succ_pos _)

theorem summable_artanhSeries {B : A} (hB : ‖B‖ < 1) :
    Summable fun n : ℕ => (1 / ((2 * n + 1 : ℕ) : ℝ)) • B ^ (2 * n + 1) :=
  (summable_norm_artanhSeries hB).of_norm

private lemma summable_logSeries_term {B : A} (hB : ‖B‖ < 1) :
    Summable fun n : ℕ => ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • B ^ n := by
  have hgeom : Summable fun n : ℕ => ‖B‖ ^ n :=
    summable_geometric_of_lt_one (norm_nonneg B) hB
  refine (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_).of_norm
  cases n with
  | zero => simp
  | succ k =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hcoeff_le : ‖(-1 : ℝ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos hk_pos]
      exact div_le_one_of_le₀ (by norm_cast; omega) hk_pos.le
    calc
      ‖((-1 : ℝ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℝ)) • B ^ (k + 1)‖
          = ‖(-1 : ℝ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℝ)‖ * ‖B ^ (k + 1)‖ := norm_smul _ _
      _ ≤ 1 * ‖B ^ (k + 1)‖ := mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      _ = ‖B ^ (k + 1)‖ := one_mul _
      _ ≤ ‖B‖ ^ (k + 1) := norm_pow_le' B (Nat.succ_pos k)

private lemma summable_neg_log_one_sub_term {B : A} (hB : ‖B‖ < 1) :
    Summable fun n : ℕ => (-(1 / (n : ℝ))) • B ^ n := by
  have hgeom : Summable fun n : ℕ => ‖B‖ ^ n :=
    summable_geometric_of_lt_one (norm_nonneg B) hB
  refine (hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_).of_norm
  cases n with
  | zero => simp
  | succ k =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hcoeff_le : ‖-(1 / ((k + 1 : ℕ) : ℝ))‖ ≤ 1 := by
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hk_pos)]
      exact div_le_one_of_le₀ (by norm_cast; omega) hk_pos.le
    calc
      ‖(-(1 / ((k + 1 : ℕ) : ℝ))) • B ^ (k + 1)‖
          = ‖-(1 / ((k + 1 : ℕ) : ℝ))‖ * ‖B ^ (k + 1)‖ := norm_smul _ _
      _ ≤ 1 * ‖B ^ (k + 1)‖ := mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _)
      _ = ‖B ^ (k + 1)‖ := one_mul _
      _ ≤ ‖B‖ ^ (k + 1) := norm_pow_le' B (Nat.succ_pos k)

/-- Splitting the Mercator series `NormedSpace.log (1 + B) - NormedSpace.log (1 - B)` into
even and odd terms yields `modularHamiltonian B = 2 • artanhSeries B` for `‖B‖ < 1`. -/
theorem modularHamiltonian_eq_log_sub_log {B : A} (hB : ‖B‖ < 1) :
    modularHamiltonian B = NormedSpace.log (1 + B) - NormedSpace.log (1 - B) := by
  have hlog_add :
      NormedSpace.log (1 + B) = ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • B ^ n := by
    rw [NormedSpace.log_eq_tsum ℝ]
    refine tsum_congr fun n => ?_
    rw [add_sub_cancel_left]
  have hlog_sub :
      NormedSpace.log (1 - B) = ∑' n : ℕ, (-(1 / (n : ℝ))) • B ^ n := by
    rw [NormedSpace.log_eq_tsum ℝ]
    refine tsum_congr fun n => ?_
    have hsub : (1 - B) - 1 = (-1 : ℝ) • B := by
      rw [sub_sub_cancel_left, neg_one_smul]
    rw [hsub, smul_pow, smul_smul]
    congr 1
    have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
      rw [← pow_add, show (n + 1) + n = 2 * n + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [div_mul_eq_mul_div, hpow, neg_div]
  have hs1 := summable_logSeries_term hB
  have hs2 := summable_neg_log_one_sub_term hB
  rw [hlog_add, hlog_sub, ← hs1.tsum_sub hs2]
  let F : ℕ → A := fun n => (((-1 : ℝ) ^ (n + 1) + 1) / (n : ℝ)) • B ^ n
  have hdiff_eq :
      (fun n : ℕ =>
        ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • B ^ n - (-(1 / (n : ℝ))) • B ^ n) = F := by
    ext n
    dsimp [F]
    rw [neg_smul, sub_neg_eq_add, ← add_smul, add_div]
  rw [hdiff_eq]
  have heven_zero : (fun k : ℕ => F (2 * k)) = fun _ => (0 : A) := by
    ext k
    dsimp [F]
    have hodd : (-1 : ℝ) ^ (2 * k + 1) + 1 = 0 := by
      rw [pow_add, pow_mul]
      norm_num
    simp [hodd]
  have heven_sum : Summable (fun k : ℕ => F (2 * k)) := by
    rw [heven_zero]
    exact summable_zero
  have hodd_eq :
      (fun k : ℕ => F (2 * k + 1)) =
      (fun k : ℕ => (2 : ℝ) • ((1 / ((2 * k + 1 : ℕ) : ℝ)) • B ^ (2 * k + 1))) := by
    ext k
    dsimp [F]
    have hev : (-1 : ℝ) ^ ((2 * k + 1) + 1) + 1 = 2 := by
      rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    rw [hev, smul_smul, mul_one_div]
  have hodd_sum : Summable (fun k : ℕ => F (2 * k + 1)) := by
    rw [hodd_eq]
    exact (summable_artanhSeries hB).const_smul 2
  have hsplit := tsum_even_add_odd heven_sum hodd_sum
  rw [heven_zero, tsum_zero, zero_add, hodd_eq, (summable_artanhSeries hB).tsum_const_smul 2] at hsplit
  exact hsplit

/-- Exponential-Hamiltonian / modular-delta closure:
`exp (-K) = (1 - B) * (1 + B)⁻¹` and `exp K = (1 + B) * (1 - B)⁻¹` for `‖B‖ < 1`. -/
theorem exp_neg_modularHamiltonian_eq_modularDelta {B : A} (hB : ‖B‖ < 1) :
    NormedSpace.exp (-modularHamiltonian B) = (1 - B) * (((oneAddUnit B hB)⁻¹ : Aˣ) : A) ∧
      NormedSpace.exp (modularHamiltonian B) = (1 + B) * (((Units.oneSub B hB)⁻¹ : Aˣ) : A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  let x : A := NormedSpace.log (1 + B)
  let y : A := NormedSpace.log (1 - B)
  have hcomm_1B : Commute (1 + B) (1 - B) := by
    rw [commute_iff_eq]
    noncomm_ring
  have hcomm_xy : Commute x y := hcomm_1B.log
  have hK : modularHamiltonian B = x - y := modularHamiltonian_eq_log_sub_log hB
  have hexp_x : NormedSpace.exp x = 1 + B := exp_log_one_add hB
  have hexp_y : NormedSpace.exp y = 1 - B := by
    have hB' : ‖-B‖ < 1 := by simpa [norm_neg] using hB
    simpa [y, sub_eq_add_neg] using exp_log_one_add hB'
  have hexp_neg_x : NormedSpace.exp (-x) = (((oneAddUnit B hB)⁻¹ : Aˣ) : A) := by
    have hmul : (1 + B) * NormedSpace.exp (-x) = 1 := by
      rw [← hexp_x, ← NormedSpace.exp_add_of_commute (Commute.refl x).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]
    calc
      NormedSpace.exp (-x) = ((((oneAddUnit B hB)⁻¹ : Aˣ) : A) * (1 + B)) * NormedSpace.exp (-x) := by
        rw [oneAddUnit_inv_mul_one_add B hB, one_mul]
      _ = (((oneAddUnit B hB)⁻¹ : Aˣ) : A) * ((1 + B) * NormedSpace.exp (-x)) := mul_assoc _ _ _
      _ = (((oneAddUnit B hB)⁻¹ : Aˣ) : A) := by rw [hmul, mul_one]
  have hexp_neg_y : NormedSpace.exp (-y) = (((Units.oneSub B hB)⁻¹ : Aˣ) : A) := by
    have hmul : (1 - B) * NormedSpace.exp (-y) = 1 := by
      rw [← hexp_y, ← NormedSpace.exp_add_of_commute (Commute.refl y).neg_right,
        add_neg_cancel, NormedSpace.exp_zero]
    have hinvL : (((Units.oneSub B hB)⁻¹ : Aˣ) : A) * (1 - B) = 1 := by
      change (((Units.oneSub B hB)⁻¹ : Aˣ) : A) * (Units.oneSub B hB : A) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc
      NormedSpace.exp (-y) = ((((Units.oneSub B hB)⁻¹ : Aˣ) : A) * (1 - B)) * NormedSpace.exp (-y) := by
        rw [hinvL, one_mul]
      _ = (((Units.oneSub B hB)⁻¹ : Aˣ) : A) * ((1 - B) * NormedSpace.exp (-y)) := mul_assoc _ _ _
      _ = (((Units.oneSub B hB)⁻¹ : Aˣ) : A) := by rw [hmul, mul_one]
  have hcomm_inv_sub : Commute (((oneAddUnit B hB)⁻¹ : Aˣ) : A) (1 - B) :=
    (show Commute (oneAddUnit B hB : A) (1 - B) from hcomm_1B).units_inv_left
  refine ⟨?_, ?_⟩
  · calc
      NormedSpace.exp (-modularHamiltonian B) = NormedSpace.exp (-x + y) := by
        rw [hK, neg_sub, sub_eq_add_neg, add_comm]
      _ = NormedSpace.exp (-x) * NormedSpace.exp y :=
        NormedSpace.exp_add_of_commute hcomm_xy.neg_left
      _ = (((oneAddUnit B hB)⁻¹ : Aˣ) : A) * (1 - B) := by rw [hexp_neg_x, hexp_y]
      _ = (1 - B) * (((oneAddUnit B hB)⁻¹ : Aˣ) : A) := hcomm_inv_sub.eq
  · calc
      NormedSpace.exp (modularHamiltonian B) = NormedSpace.exp (x + (-y)) := by
        rw [hK, sub_eq_add_neg]
      _ = NormedSpace.exp x * NormedSpace.exp (-y) :=
        NormedSpace.exp_add_of_commute hcomm_xy.neg_right
      _ = (1 + B) * (((Units.oneSub B hB)⁻¹ : Aˣ) : A) := by rw [hexp_x, hexp_neg_y]

theorem exp_neg_modularHamiltonian_overlap (p q : A) (hB : ‖overlap p q‖ < 1) :
    NormedSpace.exp (-modularHamiltonian (overlap p q)) = modularDelta p q hB :=
  (exp_neg_modularHamiltonian_eq_modularDelta hB).1

section StarSelfAdjoint

variable [StarRing A] [ContinuousStar A] [StarModule ℝ A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [ContinuousStar A] [StarModule ℝ A] in
theorem star_overlap {p q : A} (hp : IsStarProj p) (hq : IsStarProj q) :
    star (overlap p q) = overlap p q := by
  unfold overlap
  simp [star_sub, star_add, star_one, hp.2, hq.2]

omit [CompleteSpace A] in
theorem star_modularHamiltonian {B : A} (hB_star : star B = B) :
    star (modularHamiltonian B) = modularHamiltonian B := by
  unfold modularHamiltonian artanhSeries
  rw [star_smul, star_trivial, tsum_star]
  congr 1
  refine tsum_congr fun n => ?_
  rw [star_smul, star_trivial, star_pow, hB_star]

theorem star_modularDelta (p q : A) (hp : IsStarProj p) (hq : IsStarProj q)
    (hB : ‖overlap p q‖ < 1) :
    star (modularDelta p q hB) = modularDelta p q hB := by
  rw [← exp_neg_modularHamiltonian_overlap p q hB, NormedSpace.star_exp, star_neg,
    star_modularHamiltonian (star_overlap hp hq)]

/-- Star self-adjointness of `overlap p q`, `modularHamiltonian (overlap p q)`, and
`modularDelta p q hB` for self-adjoint projections `p`, `q`. -/
theorem modularHamiltonian_star_selfAdjoint {p q : A} (hp : IsStarProj p) (hq : IsStarProj q)
    (hB : ‖overlap p q‖ < 1) :
    star (overlap p q) = overlap p q ∧
      star (modularHamiltonian (overlap p q)) = modularHamiltonian (overlap p q) ∧
      star (modularDelta p q hB) = modularDelta p q hB :=
  ⟨star_overlap hp hq, star_modularHamiltonian (star_overlap hp hq), star_modularDelta p q hp hq hB⟩

end StarSelfAdjoint

section NegLogModularDelta

variable [NormOneClass A]

/-- Norm bound `‖Δ - 1‖ < 1` whenever `‖B‖ < 1 / 3`. -/
theorem norm_cayleyDelta_sub_one_lt_one {B : A} (hB : ‖B‖ < 1) (hB3 : ‖B‖ < 1 / 3) :
    ‖(1 - B) * (((oneAddUnit B hB)⁻¹ : Aˣ) : A) - 1‖ < 1 := by
  let rInv : A := (((oneAddUnit B hB)⁻¹ : Aˣ) : A)
  have h1B : (1 + B) * rInv = 1 := one_add_mul_oneAddUnit_inv B hB
  have hdiff : (1 - B) * rInv - 1 = -((2 : ℝ) • (B * rInv)) := by
    calc
      (1 - B) * rInv - 1 = (1 - B) * rInv - (1 + B) * rInv := by rw [h1B]
      _ = ((1 - B) - (1 + B)) * rInv := by rw [← sub_mul]
      _ = -((2 : ℝ) • (B * rInv)) := by
        rw [two_smul]
        noncomm_ring
  have hrInv_le : ‖rInv‖ ≤ (1 - ‖B‖)⁻¹ := norm_oneAddUnit_inv_le B hB
  have hpos : 0 < 1 - ‖B‖ := sub_pos.mpr hB
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    2 * ‖B * rInv‖ ≤ 2 * (‖B‖ * ‖rInv‖) := by gcongr; exact norm_mul_le _ _
    _ ≤ 2 * (‖B‖ * (1 - ‖B‖)⁻¹) := by gcongr
    _ = (2 * ‖B‖) / (1 - ‖B‖) := by rw [div_eq_mul_inv, mul_assoc]
    _ < 1 := by
      rw [div_lt_one hpos]
      linarith [hB3]

theorem norm_modularDelta_sub_one_lt_one {p q : A} (hB : ‖overlap p q‖ < 1)
    (hB3 : ‖overlap p q‖ < 1 / 3) :
    ‖modularDelta p q hB - 1‖ < 1 :=
  norm_cayleyDelta_sub_one_lt_one hB hB3

omit [CompleteSpace A] [NormOneClass A] in
private lemma hasDerivAt_pow_of_commute {g : ℝ → A} {g' : A} {t : ℝ}
    (hg : HasDerivAt g g' t) (hcomm : Commute (g t) g') (k : ℕ) :
    HasDerivAt (fun s => (g s) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) • ((g t) ^ k * g')) t := by
  induction k with
  | zero =>
    simpa using hg
  | succ k ih =>
    have hmul : HasDerivAt (fun s => (g s) ^ (k + 1) * g s)
        ((((k + 1 : ℕ) : ℝ) • ((g t) ^ k * g')) * g t + (g t) ^ (k + 1) * g') t :=
      ih.mul hg
    have hrewrite :
        (((k + 1 : ℕ) : ℝ) • ((g t) ^ k * g')) * g t + (g t) ^ (k + 1) * g' =
          ((k + 2 : ℕ) : ℝ) • ((g t) ^ (k + 1) * g') := by
      rw [Algebra.smul_mul_assoc, mul_assoc ((g t) ^ k) g' (g t), ← hcomm.eq,
        ← mul_assoc ((g t) ^ k) (g t) g', ← pow_succ]
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast, add_smul, one_smul]
    rw [hrewrite] at hmul
    simpa only [pow_succ] using hmul

omit [NormOneClass A] in
private lemma exp_sub_one_eq_tsum (x : A) :
    NormedSpace.exp x - 1 = ∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • x ^ (n + 1) := by
  have hs : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  have hexp : NormedSpace.exp x = 1 + ∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • x ^ (n + 1) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    rw [hs.tsum_eq_zero_add]
    simp
  rw [hexp, add_sub_cancel_left]

omit [NormOneClass A] in
/-- Whenever `‖X‖ ≤ m` and `Real.exp m < 2`, `NormedSpace.log (NormedSpace.exp X) = X`. -/
theorem log_exp_of_norm_exp_bound (X : A) (m : ℝ) (hm : ‖X‖ ≤ m) (hexp_lt : Real.exp m < 2) :
    NormedSpace.log (NormedSpace.exp X) = X := by
  have hm_nonneg : 0 ≤ m := (norm_nonneg X).trans hm
  have hcont : Continuous (fun s : ℝ => Real.exp (s * m)) :=
    Real.continuous_exp.comp (continuous_id.mul continuous_const)
  have hnhds : {s : ℝ | Real.exp (s * m) < 2} ∈ 𝓝 (1 : ℝ) :=
    (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hexp_lt)
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ⟩
  let R : ℝ := 1 + δ / 2
  have h1_lt_R : 1 < R := by dsimp [R]; linarith
  have hR_mem : R ∈ Metric.ball (1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [R]
    rw [add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hexp_R_lt : Real.exp (R * m) < 2 := hδ hR_mem
  let ρ : ℝ := Real.exp (R * m) - 1
  have hRm_nonneg : 0 ≤ R * m := mul_nonneg (by linarith) hm_nonneg
  have hρ_nonneg : 0 ≤ ρ := sub_nonneg.mpr (Real.one_le_exp hRm_nonneg)
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  let C₁ : ℝ := max 1 ‖(1 : A)‖
  have hC₁_ge_one : 1 ≤ C₁ := le_max_left 1 _
  have hC₁_ge_norm : ‖(1 : A)‖ ≤ C₁ := le_max_right 1 _
  let M : ℝ := (‖(1 : A)‖ + 1) * ‖X‖
  have hM_nonneg : 0 ≤ M := by positivity
  let g : ℝ → A := fun t => NormedSpace.exp (t • X) - 1
  let g' : ℝ → A := fun t => NormedSpace.exp (t • X) * X
  have hg_bound : ∀ t ∈ Set.Ioo (-R) R, ‖g t‖ ≤ ρ := by
    intro t ht
    have ht_abs : |t| < R := abs_lt.mpr ht
    have hnorm_tX : ‖t • X‖ ≤ R * m := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht_abs.le hm (norm_nonneg X) (by linarith)
    have hs_norm : Summable fun n : ℕ => ‖(((n + 1).factorial : ℝ)⁻¹) • (t • X) ^ (n + 1)‖ := by
      have hs0 := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (t • X)
      exact hs0.comp_injective Nat.succ_injective
    have hs_Rm : Summable fun n : ℕ => (((n + 1).factorial : ℝ)⁻¹) * (R * m) ^ (n + 1) := by
      have hs0 := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (R * m)
      refine (hs0.comp_injective Nat.succ_injective).of_nonneg_of_le
        (fun _ => by positivity) fun n => ?_
      dsimp only [Function.comp_def]
      rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    have hsum_Rm : (∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) * (R * m) ^ (n + 1)) = ρ := by
      dsimp [ρ]
      rw [Real.exp_eq_exp_ℝ]
      simpa [smul_eq_mul] using (exp_sub_one_eq_tsum (R * m)).symm
    calc
      ‖g t‖ = ‖∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) • (t • X) ^ (n + 1)‖ := by
        dsimp [g]; rw [exp_sub_one_eq_tsum]
      _ ≤ ∑' n : ℕ, ‖(((n + 1).factorial : ℝ)⁻¹) • (t • X) ^ (n + 1)‖ :=
        norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) * (R * m) ^ (n + 1) := by
        refine hs_norm.tsum_le_tsum (fun n => ?_) hs_Rm
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact (norm_pow_le' (t • X) (Nat.succ_pos n)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_tX (n + 1))
      _ = ρ := hsum_Rm
  have hexp_bound : ∀ t ∈ Set.Ioo (-R) R, ‖NormedSpace.exp (t • X)‖ ≤ ‖(1 : A)‖ + 1 := by
    intro t ht
    calc
      ‖NormedSpace.exp (t • X)‖ = ‖1 + g t‖ := by simp [g]
      _ ≤ ‖(1 : A)‖ + ‖g t‖ := norm_add_le _ _
      _ ≤ ‖(1 : A)‖ + ρ := add_le_add_right (hg_bound t ht) _
      _ ≤ ‖(1 : A)‖ + 1 := by linarith [hρ_lt]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => s • X) X t := by
      simpa using (hasDerivAt_id t).smul_const X
    have hcomm : ∀ s : ℝ, Commute (t • X) (s • X) := fun s =>
      ((Commute.refl X).smul_left t).smul_right s
    exact (hasDerivAt_exp_of_commute hlin hcomm).sub_const 1
  have hg_comm : ∀ t : ℝ, Commute (g t) (g' t) := by
    intro t
    have hX_tX : Commute X (t • X) := (Commute.refl X).smul_right t
    have hexp_X : Commute (NormedSpace.exp (t • X)) X := hX_tX.symm.exp_left
    exact ((Commute.refl _).sub_left (Commute.one_left _)).mul_right
      (hexp_X.sub_left (Commute.one_left X))
  let f : ℕ → ℝ → A := fun n s =>
    match n with
    | 0 => 0
    | k + 1 => ((-1 : ℝ) ^ (k + 2) / ((k + 1 : ℕ) : ℝ)) • (g s) ^ (k + 1)
  let f' : ℕ → ℝ → A := fun n s =>
    match n with
    | 0 => 0
    | k + 1 => (-1 : ℝ) ^ k • ((g s) ^ k * g' s)
  let u : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | k + 1 => (C₁ * ρ ^ k) * M
  have hu_summable : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_geometric_of_lt_one hρ_nonneg hρ_lt).mul_left C₁).mul_right M
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, h1_lt_R⟩
  have hf_deriv : ∀ n s, s ∈ Set.Ioo (-R) R → HasDerivAt (f n) (f' n s) s := by
    intro n s _
    cases n with
    | zero => exact hasDerivAt_const s 0
    | succ k =>
      dsimp [f, f']
      have hpow := hasDerivAt_pow_of_commute (hg_deriv s) (hg_comm s) k
      have hscaled := hpow.const_smul ((-1 : ℝ) ^ (k + 2) / ((k + 1 : ℕ) : ℝ))
      convert hscaled using 1
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsign : (-1 : ℝ) ^ (k + 2) = (-1 : ℝ) ^ k := by
        rw [pow_add]; norm_num
      rw [smul_smul, hsign]
      congr 1
      field_simp [hk_ne]
  have hf'_bound : ∀ n s, s ∈ Set.Ioo (-R) R → ‖f' n s‖ ≤ u n := by
    intro n s hs
    cases n with
    | zero => simp [f', u]
    | succ k =>
      dsimp [f', u]
      have h1 : |(-1 : ℝ) ^ k| = 1 := by simp
      have hg'_norm : ‖g' s‖ ≤ M := by
        dsimp [g', M]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hexp_bound s hs) (norm_nonneg X))
      have hgk_norm : ‖(g s) ^ k‖ ≤ C₁ * ρ ^ k := by
        cases k with
        | zero =>
          simpa using hC₁_ge_norm
        | succ m =>
          calc
            ‖(g s) ^ (m + 1)‖ ≤ ‖g s‖ ^ (m + 1) := norm_pow_le' (g s) (Nat.succ_pos m)
            _ ≤ ρ ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) (hg_bound s hs) (m + 1)
            _ = 1 * ρ ^ (m + 1) := (one_mul _).symm
            _ ≤ C₁ * ρ ^ (m + 1) := mul_le_mul_of_nonneg_right hC₁_ge_one (pow_nonneg hρ_nonneg _)
      calc
        ‖(-1 : ℝ) ^ k • ((g s) ^ k * g' s)‖
            = ‖(-1 : ℝ) ^ k‖ * ‖(g s) ^ k * g' s‖ := norm_smul _ _
        _ = ‖(g s) ^ k * g' s‖ := by rw [Real.norm_eq_abs, h1, one_mul]
        _ ≤ ‖(g s) ^ k‖ * ‖g' s‖ := norm_mul_le _ _
        _ ≤ (C₁ * ρ ^ k) * M := mul_le_mul hgk_norm hg'_norm (norm_nonneg _) (by positivity)
  have hf0 : Summable fun n => f n 0 := by
    have hzero : (fun n => f n 0) = 0 := by
      ext n
      cases n with
      | zero => rfl
      | succ k => simp [f, g, NormedSpace.exp_zero, zero_pow (Nat.succ_ne_zero k)]
    rw [hzero]
    exact summable_zero
  have hlog_eq_tsum :
      (fun s => ∑' n, f n s) = fun s => NormedSpace.log (NormedSpace.exp (s • X)) := by
    ext s
    rw [NormedSpace.log_eq_tsum ℝ]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [f]
    | succ k => simp [f, g]
  have hderiv_diff : ∀ t ∈ Set.Ioo (-R) R,
      HasDerivAt (fun s => NormedSpace.log (NormedSpace.exp (s • X)) - s • X) 0 t := by
    intro t ht
    have htsum := hasDerivAt_tsum_of_isPreconnected hu_summable isOpen_Ioo isPreconnected_Ioo
      hf_deriv hf'_bound h0_mem hf0 ht
    rw [hlog_eq_tsum] at htsum
    have hf'_sum : Summable fun n => f' n t :=
      Summable.of_norm_bounded hu_summable fun n => hf'_bound n t ht
    have hs_geom : Summable fun k : ℕ => (-g t) ^ k := by
      refine ((summable_geometric_of_lt_one hρ_nonneg hρ_lt).mul_left C₁).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun k => ?_) |>.of_norm
      cases k with
      | zero =>
        simpa using hC₁_ge_norm
      | succ m =>
        calc
          ‖(-g t) ^ (m + 1)‖ ≤ ‖-g t‖ ^ (m + 1) := norm_pow_le' _ (Nat.succ_pos m)
          _ = ‖g t‖ ^ (m + 1) := by rw [norm_neg]
          _ ≤ ρ ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) (hg_bound t ht) (m + 1)
          _ = 1 * ρ ^ (m + 1) := (one_mul _).symm
          _ ≤ C₁ * ρ ^ (m + 1) := mul_le_mul_of_nonneg_right hC₁_ge_one (pow_nonneg hρ_nonneg _)
    have hf'_eq : (∑' n, f' n t) = X := by
      rw [hf'_sum.tsum_eq_zero_add]
      have hf'0 : f' 0 t = 0 := rfl
      rw [hf'0, zero_add]
      have hterm : (fun k : ℕ => f' (k + 1) t) = fun k : ℕ => (-g t) ^ k * g' t := by
        ext k
        dsimp [f']
        rw [← neg_one_smul ℝ (g t), smul_pow, smul_mul_assoc]
      rw [hterm, hs_geom.tsum_mul_right]
      have hgt_lt : ‖g t‖ < 1 := (hg_bound t ht).trans_lt hρ_lt
      have hneum : (1 + g t) * (∑' k : ℕ, (-g t) ^ k) = 1 := neumann_mul_one_add hgt_lt
      have hcomm_neum : Commute (1 + g t) (∑' k : ℕ, (-g t) ^ k) :=
        Commute.tsum_right (1 + g t) fun k =>
          (((Commute.one_left (g t)).add_left (Commute.refl (g t))).neg_right).pow_right k
      have hneumL : (∑' k : ℕ, (-g t) ^ k) * (1 + g t) = 1 := by
        rw [← hcomm_neum.eq, hneum]
      have hgt_exp : 1 + g t = NormedSpace.exp (t • X) := by simp [g]
      dsimp [g']
      rw [← hgt_exp, ← mul_assoc, hneumL, one_mul]
    rw [hf'_eq] at htsum
    have hlin : HasDerivAt (fun s : ℝ => s • X) X t := by
      simpa using (hasDerivAt_id t).smul_const X
    have hsub : HasDerivAt (fun s : ℝ => NormedSpace.log (NormedSpace.exp (s • X)) - s • X)
        (X - X) t := htsum.sub hlin
    simpa [sub_self] using hsub
  have hconst :
      (NormedSpace.log (NormedSpace.exp ((1 : ℝ) • X)) - (1 : ℝ) • X) =
        (NormedSpace.log (NormedSpace.exp ((0 : ℝ) • X)) - (0 : ℝ) • X) := by
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f := fun s : ℝ => NormedSpace.log (NormedSpace.exp (s • X)) - s • X) ?_ ?_ h1_mem h0_mem
    · exact fun t ht => (hderiv_diff t ht).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hderiv_diff t ht).deriv
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, NormedSpace.log_one, sub_zero] at hconst
  exact sub_eq_zero.mp hconst

omit [NormOneClass A] in
/-- When `‖overlap p q‖ < 1 / 3` (hence `‖Δ - 1‖ < 1`), `-NormedSpace.log (modularDelta p q hB) =
modularHamiltonian (overlap p q)`. -/
theorem neg_log_modularDelta_eq_modularHamiltonian {p q : A} (hB : ‖overlap p q‖ < 1)
    (hB3 : ‖overlap p q‖ < 1 / 3) :
    -NormedSpace.log (modularDelta p q hB) = modularHamiltonian (overlap p q) := by
  let B : A := overlap p q
  let r : ℝ := ‖B‖
  have hr : ‖r‖ < 1 := by simpa [r, Real.norm_of_nonneg (norm_nonneg B)] using hB
  have hr3 : r < 1 / 3 := hB3
  have hK_norm : ‖-modularHamiltonian B‖ ≤ modularHamiltonian r := by
    rw [norm_neg, modularHamiltonian, modularHamiltonian, norm_smul,
      Real.norm_of_nonneg (by positivity), smul_eq_mul]
    have hsum_norm := summable_norm_artanhSeries hB
    have hsum_r : Summable fun n : ℕ => (1 / ((2 * n + 1 : ℕ) : ℝ)) * r ^ (2 * n + 1) := by
      simpa [smul_eq_mul] using summable_artanhSeries (A := ℝ) hr
    have hle : ‖artanhSeries B‖ ≤ artanhSeries r := by
      unfold artanhSeries
      refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
      refine hsum_norm.tsum_le_tsum (fun n => ?_) hsum_r
      have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
      rw [norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hpos).le, smul_eq_mul]
      gcongr
      exact norm_pow_le' B (Nat.succ_pos _)
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hexp_r : Real.exp (modularHamiltonian r) < 2 := by
    rw [Real.exp_eq_exp_ℝ, (exp_neg_modularHamiltonian_eq_modularDelta (A := ℝ) hr).2]
    have hinv : (((Units.oneSub r hr)⁻¹ : ℝˣ) : ℝ) = (1 - r)⁻¹ := by
      have hmul : (1 - r) * (((Units.oneSub r hr)⁻¹ : ℝˣ) : ℝ) = 1 := by
        change (Units.oneSub r hr : ℝ) * (((Units.oneSub r hr)⁻¹ : ℝˣ) : ℝ) = 1
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      exact eq_inv_of_mul_eq_one_right hmul
    rw [hinv, ← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
    linarith
  have hlog_exp := log_exp_of_norm_exp_bound (-modularHamiltonian B) (modularHamiltonian r)
    hK_norm hexp_r
  rw [exp_neg_modularHamiltonian_overlap p q hB] at hlog_exp
  rw [hlog_exp, neg_neg]

end NegLogModularDelta

end BoundedModularHamiltonian

section BaerProjectionLattice

variable {A : Type*} [Ring A] [StarRing A]

omit [StarRing A] in
/-- Right annihilator characterization for the two-idempotent overlap `B = p + q - 1`:
`x ∈ rightAnn {overlap p q} ↔ p * x = (1 - q) * x`. -/
theorem mem_rightAnn_overlap_iff {p q x : A} :
    x ∈ rightAnn ({overlap p q} : Set A) ↔ p * x = (1 - q) * x := by
  rw [mem_rightAnn_iff]
  constructor
  · intro hx
    have h0 : overlap p q * x = 0 := hx (overlap p q) rfl
    unfold overlap at h0
    calc
      p * x = (p + q - 1) * x + (1 - q) * x := by noncomm_ring
      _ = (1 - q) * x := by rw [h0, zero_add]
  · intro hx s hs
    rw [Set.mem_singleton_iff.mp hs]
    unfold overlap
    calc
      (p + q - 1) * x = p * x - (1 - q) * x := by noncomm_ring
      _ = 0 := by rw [hx, sub_self]

omit [StarRing A] in
/-- Every element `x ∈ rightAnn {overlap p q}` splits into `p * x ∈ {y | p * y = y} ∩ rightAnn {q}`
and `q * x ∈ {y | q * y = y} ∩ rightAnn {p}`. -/
theorem mem_rightAnn_overlap_projections {p q x : A} (hp : p * p = p) (hq : q * q = q)
    (hx : x ∈ rightAnn ({overlap p q} : Set A)) :
    (p * x ∈ {y : A | p * y = y} ∩ rightAnn ({q} : Set A)) ∧
      (q * x ∈ {y : A | q * y = y} ∩ rightAnn ({p} : Set A)) := by
  have hpx : p * x = (1 - q) * x := mem_rightAnn_overlap_iff.mp hx
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change p * (p * x) = p * x
    rw [← mul_assoc, hp]
  · intro s hs
    rw [Set.mem_singleton_iff.mp hs, hpx]
    calc
      q * ((1 - q) * x) = (q - q * q) * x := by noncomm_ring
      _ = 0 := by rw [hq, sub_self, zero_mul]
  · change q * (q * x) = q * x
    rw [← mul_assoc, hq]
  · intro s hs
    rw [Set.mem_singleton_iff.mp hs]
    have hqx : q * x = (1 - p) * x := by
      calc
        q * x = x - (1 - q) * x := by noncomm_ring
        _ = x - p * x := by rw [← hpx]
        _ = (1 - p) * x := by noncomm_ring
    rw [hqx]
    calc
      p * ((1 - p) * x) = (p - p * p) * x := by noncomm_ring
      _ = 0 := by rw [hp, sub_self, zero_mul]

/-- Any self-adjoint projection `e` below both `p` and `1 - q` (or below both `1 - p` and `q`)
lies in `rightAnn {overlap p q}`. -/
theorem projLe_inf_complement_mem_rightAnn {p q e : A} (hp : IsStarProj p) (hq : IsStarProj q)
    (he : IsStarProj e) (h : (ProjLe e p ∧ ProjLe e (1 - q)) ∨ (ProjLe e (1 - p) ∧ ProjLe e q)) :
    e ∈ rightAnn ({overlap p q} : Set A) := by
  rw [mem_rightAnn_overlap_iff]
  rcases h with ⟨hep, heq⟩ | ⟨hep, heq⟩
  · have hpe : p * e = e := (projLe_iff_mul_left he hp).mp hep
    have hqe : (1 - q) * e = e := (projLe_iff_mul_left he (isStarProj_one_sub hq)).mp heq
    rw [hpe, hqe]
  · have hpe : (1 - p) * e = e := (projLe_iff_mul_left he (isStarProj_one_sub hp)).mp hep
    have hqe : q * e = e := (projLe_iff_mul_left he hq).mp heq
    have hp0 : p * e = 0 := by
      calc
        p * e = e - (1 - p) * e := by noncomm_ring
        _ = 0 := by rw [hpe, sub_self]
    have hq0 : (1 - q) * e = 0 := by
      calc
        (1 - q) * e = e - q * e := by noncomm_ring
        _ = 0 := by rw [hqe, sub_self]
    rw [hp0, hq0]

/-- In a Baer *-ring, `rightAnn {overlap p q} = {0}` (equivalently, its Baer projection
generator vanishes) iff no nonzero self-adjoint projection lies below both `p` and `1 - q` or both
`1 - p` and `q`. -/
theorem baer_overlap_annihilator_zero_iff (hBaer : IsBaerStarRing A)
    {p q : A} (hp : IsStarProj p) (hq : IsStarProj q) :
    rightAnn ({overlap p q} : Set A) = ({0} : Set A) ↔
      ∀ e : A, IsStarProj e →
        ((ProjLe e p ∧ ProjLe e (1 - q)) ∨ (ProjLe e (1 - p) ∧ ProjLe e q)) → e = 0 := by
  constructor
  · intro hzero e he hle
    have he_mem := projLe_inf_complement_mem_rightAnn hp hq he hle
    rw [hzero, Set.mem_singleton_iff] at he_mem
    exact he_mem
  · intro hno
    rcases hBaer ({overlap p q} : Set A) with ⟨e, he, hR⟩
    have he_mem : e ∈ rightAnn ({overlap p q} : Set A) := by
      rw [hR]
      exact he.1
    have hsplits := mem_rightAnn_overlap_projections hp.1 hq.1 he_mem
    let a : A := p * e
    have hpa : p * a = a := hsplits.1.1
    have hqa : q * a = 0 := hsplits.1.2 q rfl
    rcases hBaer ({star a} : Set A) with ⟨g, hg, hRg⟩
    let f : A := 1 - g
    have hf : IsStarProj f := isStarProj_one_sub hg
    have hg_ann : g ∈ rightAnn ({star a} : Set A) := by
      rw [hRg]
      exact hg.1
    have hga : g * a = 0 := by
      have h1 : star a * g = 0 := hg_ann (star a) rfl
      have h2 := congrArg star h1
      simpa [star_mul, hg.2] using h2
    have hfa : f * a = a := by
      dsimp [f]
      rw [sub_mul, one_mul, hga, sub_zero]
    have h1p_in : 1 - p ∈ rightAnn ({star a} : Set A) := by
      intro s hs
      rw [Set.mem_singleton_iff.mp hs]
      have h1 : (1 - p) * a = 0 := by
        rw [sub_mul, one_mul, hpa, sub_self]
      have h2 := congrArg star h1
      simpa [star_mul, star_sub, star_one, hp.2] using h2
    have hg1p : g * (1 - p) = 1 - p := by
      rw [hRg] at h1p_in
      exact h1p_in
    have hfp : ProjLe f p := by
      have hf1p : f * (1 - p) = 0 := by
        dsimp [f]
        rw [sub_mul, one_mul, hg1p, sub_self]
      calc
        f * p = f - f * (1 - p) := by noncomm_ring
        _ = f := by rw [hf1p, sub_zero]
    have hq_in : q ∈ rightAnn ({star a} : Set A) := by
      intro s hs
      rw [Set.mem_singleton_iff.mp hs]
      have h2 := congrArg star hqa
      simpa [star_mul, hq.2] using h2
    have hgq : g * q = q := by
      rw [hRg] at hq_in
      exact hq_in
    have hfq : ProjLe f (1 - q) := by
      have hfq0 : f * q = 0 := by
        dsimp [f]
        rw [sub_mul, one_mul, hgq, sub_self]
      calc
        f * (1 - q) = f - f * q := by noncomm_ring
        _ = f := by rw [hfq0, sub_zero]
    have hf0 : f = 0 := hno f hf (Or.inl ⟨hfp, hfq⟩)
    have ha0 : a = 0 := by
      rw [← hfa, hf0, zero_mul]
    have hpe0 : p * e = 0 := ha0
    have h1qe0 : (1 - q) * e = 0 := by
      rw [← mem_rightAnn_overlap_iff.mp he_mem, hpe0]
    have hqe : q * e = e := by
      calc
        q * e = e - (1 - q) * e := by noncomm_ring
        _ = e := by rw [h1qe0, sub_zero]
    have h1pe : (1 - p) * e = e := by
      calc
        (1 - p) * e = e - p * e := by noncomm_ring
        _ = e := by rw [hpe0, sub_zero]
    have hep : ProjLe e (1 - p) := (projLe_iff_mul_left he (isStarProj_one_sub hp)).mpr h1pe
    have heq : ProjLe e q := (projLe_iff_mul_left he hq).mpr hqe
    have he0 : e = 0 := hno e he (Or.inr ⟨hep, heq⟩)
    rw [hR, he0]
    ext x
    simp [eq_comm]

/-- Connects a self-adjoint projection generator `e` of `rightAnn {overlap p q}` to
complementarity in an `IsBaerStarRing A`. -/
theorem baer_overlap_generator_eq_zero_iff (hBaer : IsBaerStarRing A)
    {p q e : A} (hp : IsStarProj p) (hq : IsStarProj q)
    (he : IsStarProj e) (hR : rightAnn ({overlap p q} : Set A) = {x : A | e * x = x}) :
    e = 0 ↔
      ∀ f : A, IsStarProj f →
        ((ProjLe f p ∧ ProjLe f (1 - q)) ∨ (ProjLe f (1 - p) ∧ ProjLe f q)) → f = 0 := by
  rw [← baer_overlap_annihilator_zero_iff hBaer hp hq, hR]
  constructor
  · intro he0
    rw [he0]
    ext x
    simp [eq_comm]
  · intro hset
    have he_mem : e ∈ ({x : A | e * x = x} : Set A) := he.1
    rw [hset, Set.mem_singleton_iff] at he_mem
    exact he_mem

omit [StarRing A] in
/-- Compatibility of the oblique cut `boundedCut p bInv` with the projection ordering `ProjLe`. -/
theorem baer_cutting_projLe_compat {p q bInv : A} (hp : p * p = p) (hq : q * q = q)
    (hl : bInv * overlap p q = 1) (hr : overlap p q * bInv = 1) :
    p * boundedCut p bInv = boundedCut p bInv ∧
      boundedCut p bInv * p = p ∧
      boundedCut p bInv * (1 - q) = 0 ∧
      ProjLe (boundedCut p bInv) q ∧
      ProjLe (1 - boundedCut p bInv) (1 - p) := by
  refine ⟨p_mul_cut hp, cut_mul_p hp hq hl hr, cut_kills_complement hp hq hl hr,
    cut_mul_q hp hq hl hr, ?_⟩
  show (1 - boundedCut p bInv) * (1 - p) = 1 - boundedCut p bInv
  calc
    (1 - boundedCut p bInv) * (1 - p)
        = 1 - p - boundedCut p bInv + boundedCut p bInv * p := by noncomm_ring
    _ = 1 - p - boundedCut p bInv + p := by rw [cut_mul_p hp hq hl hr]
    _ = 1 - boundedCut p bInv := by noncomm_ring

/-- For self-adjoint projections `p`, `q`, `e`, `boundedCut p bInv` acts as the identity on
`e ≤ p` and annihilates `e ≤ 1 - q`. -/
theorem baer_cutting_starProjLe_compat {p q bInv : A} (hp : IsStarProj p) (hq : IsStarProj q)
    (hl : bInv * overlap p q = 1) (hr : overlap p q * bInv = 1) :
    (∀ e : A, IsStarProj e → ProjLe e p → boundedCut p bInv * e = e) ∧
      (∀ e : A, IsStarProj e → ProjLe e (1 - q) → boundedCut p bInv * e = 0) := by
  refine ⟨fun e he hep => ?_, fun e he heq => ?_⟩
  · have hpe : p * e = e := (projLe_iff_mul_left he hp).mp hep
    calc
      boundedCut p bInv * e = boundedCut p bInv * (p * e) := by rw [hpe]
      _ = (boundedCut p bInv * p) * e := (mul_assoc _ _ _).symm
      _ = p * e := by rw [cut_mul_p hp.1 hq.1 hl hr]
      _ = e := hpe
  · have hqe : (1 - q) * e = e := (projLe_iff_mul_left he (isStarProj_one_sub hq)).mp heq
    calc
      boundedCut p bInv * e = boundedCut p bInv * ((1 - q) * e) := by rw [hqe]
      _ = (boundedCut p bInv * (1 - q)) * e := (mul_assoc _ _ _).symm
      _ = 0 := by rw [cut_kills_complement hp.1 hq.1 hl hr, zero_mul]

end BaerProjectionLattice

end InfoGeometry.Modular.BoundedModularHamiltonianClosure
