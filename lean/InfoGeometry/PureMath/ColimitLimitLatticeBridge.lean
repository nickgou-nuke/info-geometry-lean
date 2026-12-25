/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge
import InfoGeometry.PureMath.CantorBitwordLattice
import InfoGeometry.PureMath.DyadicColimitProfiniteLimit
import InfoGeometry.PureMath.OzakiColimitLatticeBridge
import InfoGeometry.PureMath.OzakiLimitDuality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Compact

/-!
# Colimit–Limit Lattice Bridge: Finite-Stage Morton Prefixes, Dyadic Intervals, and Odometers

Pure-mathematics formalization connecting finite-stage Morton bitword prefixes, nested
dyadic interval towers, and base-`2` odometer dynamics to the Cantor inverse limit
(`prefixDiagram`), `TwoAdicSequence` (`ℤ₂`), and `ProfiniteIntegers` (`ℤ̂`):

1. **Finite-Stage Morton Prefix Equivalence & Restriction:**
   * `mortonPrefixEquiv d k hd : BitWord (d * k) ≃ (Fin d → BitWord k)` interleaving `d`
     lanes of depth `k`.
   * Restriction compatibility `morton_prefix_restrict` along `k₁ ≤ k₂`, compatibility with
     `cantorDeinterleave` (`morton_prefix_cantor_deinterleave_compat`), and compatibility with
     `prefixLimitDeinterleaveHomeo` (`morton_prefix_limit_proj_compat`).

2. **Nested Dyadic Intervals & Diameter Convergence:**
   * Closed dyadic interval `dyadicInterval t k := Set.Icc (dyadicLower t k) (dyadicUpper t k)`,
     nesting `dyadic_interval_nested_left` for `k₁ ≤ k₂`, exact diameter `(1 / 2 : ℝ) ^ k`,
     limit convergence `dyadic_diameter_tendsto_zero`, singleton intersection
     `dyadic_interval_iinter_singleton`, and canonical real reconstruction
     `real_mem_dyadic_interval_iinter`.

3. **Base-`2` Odometer Compatibility:**
   * `odometerStep`, divisibility compatibility `odometer_step_compat`, lifts
     `odometerStepTwoAdic` and `odometerStepProfinite` with stage-projection compatibility,
     and exact dilated-lane compatibility `odometer_step_dilated_hop_compat`.

Naming mapping to `ORIGINAL_REQUEST.md` (R4):
* `morton_prefix_restrict` ↔ R4 `mortonPrefix_restrict` (`snake_case` theorem convention)
* `dyadic_interval_nested_left` ↔ R4 `dyadicInterval_nested_left` (`snake_case` theorem convention)
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.ColimitLimitLatticeBridge

open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit
open InfoGeometry.PureMath.CantorBitwordLattice
open InfoGeometry.PureMath.DyadicColimitProfiniteLimit
open InfoGeometry.PureMath.OzakiLimitDuality
open InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge

/-! ## 1. Finite-Stage Morton Prefix Equivalence and Restriction -/

section MortonPrefixSection

/-- Finite-stage Morton bit-deinterleaving `BitWord (d * k) ≃ (Fin d → BitWord k)`
for `0 < d`. -/
def mortonPrefixEquiv (d k : ℕ) (hd : 0 < d) : BitWord (d * k) ≃ (Fin d → BitWord k) where
  toFun w r i := w ⟨d * i.val + r.val, by
    have hr : r.val < d := r.isLt
    have hi : i.val < k := i.isLt
    have hmul : d * i.val + d ≤ d * k := by
      calc
        d * i.val + d = d * (i.val + 1) := by ring
        _ ≤ d * k := Nat.mul_le_mul_left d hi
    omega⟩
  invFun f n :=
    f ⟨n.val % d, Nat.mod_lt n.val hd⟩
      ⟨n.val / d, Nat.div_lt_of_lt_mul n.isLt⟩
  left_inv w := by
    ext n
    exact congrArg w (Fin.ext (Nat.div_add_mod n.val d))
  right_inv f := by
    ext r i
    have hmod : (d * i.val + r.val) % d = r.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hdiv : (d * i.val + r.val) / d = i.val := by
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
    simp [hmod, hdiv]

/-- Restriction compatibility of `mortonPrefixEquiv` along `k₁ ≤ k₂`. -/
theorem morton_prefix_restrict (d k₁ k₂ : ℕ) (hd : 0 < d) (h : k₁ ≤ k₂)
    (w : BitWord (d * k₂)) (r : Fin d) (i : Fin k₁) :
    mortonPrefixEquiv d k₁ hd (fun n => w (Fin.castLE (Nat.mul_le_mul_left d h) n)) r i =
      mortonPrefixEquiv d k₂ hd w r (Fin.castLE h i) :=
  rfl

/-- Compatibility of `mortonPrefixEquiv` with `cantorDeinterleave` on `CantorBoundary`. -/
theorem morton_prefix_cantor_deinterleave_compat (d k : ℕ) (hd : 0 < d)
    (b : CantorBoundary) (r : Fin d) :
    boundaryPrefix k (cantorDeinterleave d hd b r) =
      mortonPrefixEquiv d k hd (boundaryPrefix (d * k) b) r :=
  rfl

/-- Compatibility of `mortonPrefixEquiv` with the categorical inverse-limit homeomorphism
`prefixLimitDeinterleaveHomeo d hd` on `limit prefixDiagram`. -/
theorem morton_prefix_limit_proj_compat (d k : ℕ) (hd : 0 < d)
    (x : ↑(limit prefixDiagram)) (r : Fin d) :
    (limit.π prefixDiagram (Opposite.op k)).hom
        (prefixLimitDeinterleaveHomeo d hd x r) =
      mortonPrefixEquiv d k hd
        ((limit.π prefixDiagram (Opposite.op (d * k))).hom x) r := by
  let e := TopCat.homeoOfIso prefixBoundaryLimitIso
  have hlhs : (limit.π prefixDiagram (Opposite.op k)).hom
      (prefixLimitDeinterleaveHomeo d hd x r) =
      boundaryPrefix k (cantorDeinterleave d hd (e.symm x) r) := by
    rw [prefixLimit_projection_eq_boundaryPrefix]
    change boundaryPrefix k (e.symm (e (cantorDeinterleave d hd (e.symm x) r))) = _
    rw [e.symm_apply_apply]
  have hrhs : (limit.π prefixDiagram (Opposite.op (d * k))).hom x =
      boundaryPrefix (d * k) (e.symm x) :=
    prefixLimit_projection_eq_boundaryPrefix (d * k) x
  rw [hlhs, hrhs]
  rfl

end MortonPrefixSection

/-! ## 2. Nested Dyadic Intervals and Diameter Convergence -/

section NestedDyadicIntervalsSection

/-- Stage-`k` closed dyadic interval `[a_k / 2^k, (a_k + 1) / 2^k]` in `ℝ`. -/
def dyadicInterval (t : NestedDyadicTower) (k : ℕ) : Set ℝ :=
  Set.Icc (dyadicLower t k) (dyadicUpper t k)

/-- Left-hand nesting `dyadicInterval t k₂ ⊆ dyadicInterval t k₁` for `k₁ ≤ k₂`. -/
theorem dyadic_interval_nested_left (t : NestedDyadicTower) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    dyadicInterval t k₂ ⊆ dyadicInterval t k₁ :=
  Set.Icc_subset_Icc (dyadic_lower_mono t h) (dyadic_upper_antitone t h)

/-- Exact diameter `(1 / 2) ^ k` of the stage-`k` dyadic interval. -/
theorem dyadic_interval_diameter (t : NestedDyadicTower) (k : ℕ) :
    dyadicUpper t k - dyadicLower t k = (1 / 2 : ℝ) ^ k := by
  unfold dyadicUpper dyadicLower
  rw [one_div, inv_pow]
  ring

/-- Interval diameters converge to `0` as `k → ∞`. -/
theorem dyadic_diameter_tendsto_zero (t : NestedDyadicTower) :
    Filter.Tendsto (fun k => dyadicUpper t k - dyadicLower t k) Filter.atTop (nhds 0) := by
  simp_rw [dyadic_interval_diameter t]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Every nested dyadic tower intersects in a unique singleton `{x} ⊂ ℝ`. -/
theorem dyadic_interval_iinter_singleton (t : NestedDyadicTower) :
    ∃ x : ℝ, (⋂ k : ℕ, dyadicInterval t k) = {x} := by
  rcases nested_dyadic_tower_exists_unique_limit t with ⟨x, hx, huniq⟩
  refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · exact Set.mem_iInter.mpr fun k => hx k
  · intro y hy
    exact huniq y (Set.mem_iInter.mp hy)

/-- The canonical nested dyadic tower of `x : ℝ` intersects at `{x}`. -/
theorem real_mem_dyadic_interval_iinter (x : ℝ) :
    (⋂ k : ℕ, dyadicInterval (realToNestedDyadicTower x) k) = {x} := by
  rcases dyadic_interval_iinter_singleton (realToNestedDyadicTower x) with ⟨y, hy⟩
  have hx_mem : x ∈ ⋂ k : ℕ, dyadicInterval (realToNestedDyadicTower x) k :=
    Set.mem_iInter.mpr fun k => real_to_nested_dyadic_contains x k
  rw [hy, Set.mem_singleton_iff] at hx_mem
  rw [hy, hx_mem]

end NestedDyadicIntervalsSection

/-! ## 3. Base-`2` Odometer Compatibility -/

section OdometerSection

/-- Finite-stage base-`2` odometer step `x ↦ x + 1` on `ZMod (2 ^ b)`. -/
def odometerStep (b : ℕ) (x : ZMod (2 ^ b)) : ZMod (2 ^ b) :=
  x + 1

/-- Restriction compatibility of `odometerStep` along `a ≤ b` (`2 ^ a ∣ 2 ^ b`). -/
theorem odometer_step_compat {a b : ℕ} (hab : a ≤ b) (x : ZMod (2 ^ b)) :
    ZMod.castHom (pow_dvd_pow 2 hab) (ZMod (2 ^ a)) (odometerStep b x) =
      odometerStep a (ZMod.castHom (pow_dvd_pow 2 hab) (ZMod (2 ^ a)) x) :=
  zmod_two_pow_odometer_compat hab x

/-- Base-`2` odometer `z ↦ z + 1` on `TwoAdicSequence` (`ℤ₂`). -/
def odometerStepTwoAdic (z : TwoAdicSequence) : TwoAdicSequence :=
  z + 1

/-- Base-`2` odometer `z ↦ z + 1` on `ProfiniteIntegers` (`ℤ̂`). -/
def odometerStepProfinite (z : ProfiniteIntegers) : ProfiniteIntegers :=
  z + 1

/-- `odometerStepTwoAdic` intertwines stage projections with `odometerStep`. -/
theorem odometer_step_two_adic_proj (b : ℕ) (z : TwoAdicSequence) :
    PrimePowerLimit.proj 2 b (odometerStepTwoAdic z) =
      odometerStep b (PrimePowerLimit.proj 2 b z) := by
  unfold odometerStepTwoAdic odometerStep
  rw [map_add, map_one]

/-- `odometerStepProfinite` intertwines `2 ^ b`-stage projections with `odometerStep`. -/
theorem odometer_step_profinite_proj (b : ℕ) (z : ProfiniteIntegers) :
    profiniteProj ⟨2 ^ b, pow_pos (by decide) b⟩ (odometerStepProfinite z) =
      odometerStep b (profiniteProj ⟨2 ^ b, pow_pos (by decide) b⟩ z) := by
  unfold odometerStepProfinite odometerStep
  rw [map_add, map_one]
  rfl

/-- `profiniteToTwoAdic` intertwines `odometerStepProfinite` and `odometerStepTwoAdic`. -/
theorem odometer_step_two_adic_profinite_compat (z : ProfiniteIntegers) :
    profiniteToTwoAdic (odometerStepProfinite z) =
      odometerStepTwoAdic (profiniteToTwoAdic z) := by
  unfold odometerStepProfinite odometerStepTwoAdic
  rw [map_add, map_one]

/-- Exact compatibility between dilated forward hopping and `odometerStep` on `ZMod (2 ^ b)`. -/
theorem odometer_step_dilated_hop_compat (d b : ℕ) (hd : 1 ≤ d) (x : ℕ) :
    ((dilate d b x + compMask d b + 1) &&& laneMask d b) =
      dilate d b (odometerStep b (x : ZMod (2 ^ b))).val := by
  rw [dilated_hop_forward d hd b x]
  unfold odometerStep
  have hcast : ((x : ZMod (2 ^ b)) + 1) = ((x + 1 : ℕ) : ZMod (2 ^ b)) := by
    push_cast
    rfl
  rw [hcast, ZMod.val_natCast, dilate_mod_two_pow d b (x + 1)]

end OdometerSection

end InfoGeometry.PureMath.ColimitLimitLatticeBridge

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.mortonPrefixEquiv
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.morton_prefix_restrict
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.morton_prefix_cantor_deinterleave_compat
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.morton_prefix_limit_proj_compat
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.dyadic_interval_nested_left
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.dyadic_interval_diameter
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.dyadic_diameter_tendsto_zero
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.dyadic_interval_iinter_singleton
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.real_mem_dyadic_interval_iinter
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.odometer_step_compat
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.odometer_step_two_adic_proj
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.odometer_step_profinite_proj
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.odometer_step_two_adic_profinite_compat
#print axioms InfoGeometry.PureMath.ColimitLimitLatticeBridge.odometer_step_dilated_hop_compat
