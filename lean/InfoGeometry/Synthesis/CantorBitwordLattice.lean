/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic
import Mathlib.Topology.Constructions
import InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge

/-!
# Cantor Bitword Lattice, Topological Interleaving, and 2-Adic Dilated Continuity (Bridge C)

Synthesis owner module for Bridge C (`MathArchetypes.CantorBitwordLattice`):

## Epistemic Boundary (Bucket 1/2 vs. Bucket 3)
* **Bucket 1 (Kernel-Certified Mathematical Theorems):**
  1. Carry 2-cocycle identity (`carryCocycle_two_cocycle`).
  2. Topological homeomorphisms `(ℕ → Bool) ≃ₜ (Fin d → ℕ → Bool)` (`cantorDeinterleaveHomeo`,
     `cantorInterleaveHomeo`), `(ℤ → Bool) ≃ₜ (ℕ → Bool) × (ℕ → Bool)` (`twoWaySplitHomeo`),
     `twoWaySplitDeinterleaveHomeo`, and compatibility with the categorical prefix inverse limit
     `InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.prefixLimitDeinterleaveHomeo`.
  3. Exact multi-lane bit-dilated arithmetic (`hopPlusWord`, `hopMinusWord`, `dilatedAddLaneWord`)
     on packed Morton words `packMortonNat`, with exact `k ≤ b` prefix-truncation compatibility
     (`mod 2 ^ (d * k)`).
  4. Continuous `2`-adic (`PadicInt 2`) lifts (`padicHopPlus`, `padicHopMinus`,
     `padicDilatedAddLane`) and their commuting finite-depth projection to `ZMod (2 ^ b)` via
     `PadicInt.toZModPow b`.
* **Bucket 2 (Finite-Precision / Machine-Word Execution):**
  Fixed-width `UInt64` execution in Julia (`CantorBitwordLattice.jl`), verified under `Pkg.test()`.
* **Bucket 3 (Explicitly Excluded):**
  This module makes no claim of solving 4D LQCD sign problems, fermion doubling, QCD confinement,
  quantum gravity, infinite-dimensional CFT/string dualities, or unmeasured speedups.
-/

set_option autoImplicit false

namespace MathArchetypes.CantorBitwordLattice

open scoped BigOperators

/-- The carry produced when adding natural representatives in base `m`. -/
def carryCocycle (m x y : ℕ) : ℕ := (x + y) / m

/-- Carries satisfy the normalized associativity (2-cocycle) identity.

This is an arithmetic cocycle identity for natural representatives. It does not
by itself prove that the associated extension is non-split in group cohomology. -/
theorem carryCocycle_two_cocycle {m : ℕ} (hm : 0 < m) (x y z : ℕ) :
    carryCocycle m x y + carryCocycle m ((x + y) % m) z =
      carryCocycle m x ((y + z) % m) + carryCocycle m y z := by
  unfold carryCocycle
  have hleft : (x + y + z) / m = ((x + y) % m + z) / m + (x + y) / m := by
    have hdiv := Nat.div_add_mod (x + y) m
    have hsplit : x + y + z = ((x + y) % m + z) + m * ((x + y) / m) := by omega
    rw [hsplit, Nat.add_mul_div_left _ _ hm]
  have hright : (x + y + z) / m = (x + (y + z) % m) / m + (y + z) / m := by
    have hdiv := Nat.div_add_mod (y + z) m
    have hsplit : x + y + z = (x + (y + z) % m) + m * ((y + z) / m) := by omega
    rw [hsplit, Nat.add_mul_div_left _ _ hm]
  omega

section CantorBijections

/-- Bijection between a 1D Cantor bitstream `ℕ → Bool` and a `d`-dimensional
    product of Cantor bitstreams `Fin d → ℕ → Bool` via bit-interleaving
    `n ↦ (n % d, n / d)` and `(r, k) ↦ d * k + r`. -/
def cantorDeinterleave (d : ℕ) (hd : 0 < d) :
    (ℕ → Bool) ≃ (Fin d → ℕ → Bool) where
  toFun b r k := b (d * k + r.val)
  invFun f n := f ⟨n % d, Nat.mod_lt n hd⟩ (n / d)
  left_inv b := by
    funext n
    have h : d * (n / d) + n % d = n := Nat.div_add_mod n d
    simp [h]
  right_inv f := by
    funext r k
    have hmod : (d * k + r.val) % d = r.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hdiv : (d * k + r.val) / d = k := by
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
    simp [hmod, hdiv]

/-- Symmetric split of a two-way Cantor sequence `ℤ → Bool` into two half-lines. -/
def twoWaySplit : (ℤ → Bool) ≃ (ℕ → Bool) × (ℕ → Bool) where
  toFun b := (fun n => b (n : ℤ), fun n => b (-1 - (n : ℤ)))
  invFun p z := if 0 ≤ z then p.1 z.toNat else p.2 (-1 - z).toNat
  left_inv b := by
    funext z
    dsimp
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]; congr 1; omega
    · simp only [hz, ↓reduceIte]; congr 1; omega
  right_inv p := by
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
    · dsimp
    · dsimp
      have hneg : ¬ (0 : ℤ) ≤ -1 - (n : ℤ) := by omega
      simp only [hneg, ↓reduceIte]
      have hsub : -1 - (-1 - (n : ℤ)) = (n : ℤ) := by ring
      rw [hsub, Int.toNat_natCast]

/-- Orientation-reversing involution `z ↦ -1 - z` on `ℤ → Bool` swaps the two halves. -/
theorem twoWaySplit_flip (b : ℤ → Bool) :
    twoWaySplit (fun z => b (-1 - z)) = (twoWaySplit b).swap := by
  refine Prod.ext (funext fun n => rfl) (funext fun n => ?_)
  dsimp [twoWaySplit]
  congr 1; omega

/-- Full `(d, d)` symmetrically split bijection from a single two-way Cantor cylinder. -/
def twoWaySplitDeinterleave (d : ℕ) (hd : 0 < d) :
    (ℤ → Bool) ≃ (Fin d → ℕ → Bool) × (Fin d → ℕ → Bool) :=
  twoWaySplit.trans ((cantorDeinterleave d hd).prodCongr (cantorDeinterleave d hd))

end CantorBijections

section DilatedLatticeHopping

/-- Bit-dilation of the low `b` bits of `x` with stride `d`:
    bit `k` of `x` is placed at bit position `d * k`. -/
def dilate (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, x => (x % 2) + 2 ^ d * dilate d b (x / 2)

/-- Dilated mask for lane 0: 1s at positions `0, d, 2d, ..., (b-1)d`. -/
def laneMask (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => 1 + 2 ^ d * laneMask d b

/-- Complement mask inside `[0, d*b)`: 1s at all non-lane-0 positions. -/
def compMask (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => (2 ^ d - 2) + 2 ^ d * compMask d b

lemma testBit_add_two_pow_mul {d a b k : ℕ} (ha : a < 2 ^ d) :
    (a + 2 ^ d * b).testBit k = if k < d then a.testBit k else b.testBit (k - d) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hk : k < d
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ d = 2 ^ k * (2 * 2 ^ (d - k - 1)) := by
      have hexp : d = k + 1 + (d - k - 1) := by omega
      conv_lhs => rw [hexp, Nat.pow_add, Nat.pow_succ]
      ring
    have hdiv : (a + 2 ^ d * b) / 2 ^ k = a / 2 ^ k + 2 * (2 ^ (d - k - 1) * b) := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]; ring
    rw [hdiv, Nat.and_comm 1 _, Nat.and_comm 1 (a / 2 ^ k), Nat.and_one_is_mod,
        Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ d * 2 ^ (k - d) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + 2 ^ d * b) / 2 ^ k = b / 2 ^ (k - d) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos d),
          Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]

lemma and_add_two_pow_mul {d a u b v : ℕ} (ha : a < 2 ^ d) (hu : u < 2 ^ d) :
    (a + 2 ^ d * b) &&& (u + 2 ^ d * v) = (a &&& u) + 2 ^ d * (b &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hau : a &&& u < 2 ^ d := lt_of_le_of_lt Nat.and_le_left ha
  rw [Nat.testBit_and, testBit_add_two_pow_mul ha, testBit_add_two_pow_mul hu,
      testBit_add_two_pow_mul hau]
  by_cases hk : k < d
  · simp [hk, Nat.testBit_and]
  · simp [hk, Nat.testBit_and]

lemma two_le_two_pow {d : ℕ} (hd : 1 ≤ d) : 2 ≤ 2 ^ d := by
  calc 2 = 2 ^ 1 := by simp
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd

lemma two_pow_sub_two_even {d : ℕ} (hd : 1 ≤ d) : (2 ^ d - 2) % 2 = 0 := by
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [Nat.mul_comm, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  omega

/-- Disjointness / masking recovery: adding `compMask` does not alter the dilated lane. -/
lemma dilate_add_compMask_and_laneMask (d : ℕ) (hd : 1 ≤ d) :
    ∀ b x, (dilate d b x + compMask d b) &&& laneMask d b = dilate d b x
  | 0, _ => by simp [dilate, compMask, laneMask]
  | b + 1, x => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have ha : x % 2 + (2 ^ d - 2) < 2 ^ d := by omega
      have hu : 1 < 2 ^ d := by omega
      have hsum : dilate d (b + 1) x + compMask d (b + 1) =
          (x % 2 + (2 ^ d - 2)) + 2 ^ d * (dilate d b (x / 2) + compMask d b) := by
        dsimp [dilate, compMask]; ring
      rw [hsum, laneMask, and_add_two_pow_mul ha hu,
          dilate_add_compMask_and_laneMask d hd b (x / 2), Nat.and_one_is_mod]
      have hlow : (x % 2 + (2 ^ d - 2)) % 2 = x % 2 := by
        have hev := two_pow_sub_two_even hd
        omega
      rw [hlow]; rfl

/-- Exact dilated-integer forward hopping theorem for arbitrary dimension `d ≥ 1`
    and bit-depth `b`: adding `compMask + 1` and masking by `laneMask` computes
    the exact mod-`2^b` increment `x ↦ x + 1` directly on the bit-interleaved word
    with zero unpacking. -/
theorem dilated_hop_forward (d : ℕ) (hd : 1 ≤ d) :
    ∀ b x, (dilate d b x + compMask d b + 1) &&& laneMask d b = dilate d b (x + 1)
  | 0, _ => by simp [dilate, compMask, laneMask]
  | b + 1, x => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have hu : 1 < 2 ^ d := by omega
      by_cases hx : x % 2 = 0
      · have hsub : (2 ^ d - 2) + 1 = 2 ^ d - 1 := by omega
        have hsum : dilate d (b + 1) x + compMask d (b + 1) + 1 =
            (2 ^ d - 1) + 2 ^ d * (dilate d b (x / 2) + compMask d b) := by
          dsimp [dilate, compMask]; rw [hx, zero_add]; linarith [hsub]
        rw [hsum, laneMask, and_add_two_pow_mul (by omega) hu,
            dilate_add_compMask_and_laneMask d hd b (x / 2), Nat.and_one_is_mod]
        have hodd : (2 ^ d - 1) % 2 = 1 := by
          have hev := two_pow_sub_two_even hd; omega
        have hmod1 : (x + 1) % 2 = 1 := by omega
        have hdiv1 : (x + 1) / 2 = x / 2 := by omega
        rw [hodd, dilate, hmod1, hdiv1]
      · have hx1 : x % 2 = 1 := by omega
        have hsub : 1 + (2 ^ d - 2) + 1 = 2 ^ d := by omega
        have hsum : dilate d (b + 1) x + compMask d (b + 1) + 1 =
            0 + 2 ^ d * (dilate d b (x / 2) + compMask d b + 1) := by
          dsimp [dilate, compMask]; rw [hx1]; linarith [hsub]
        rw [hsum, laneMask, and_add_two_pow_mul (by omega) hu,
            dilated_hop_forward d hd b (x / 2)]
        have hmod0 : (x + 1) % 2 = 0 := by omega
        have hdiv0 : (x + 1) / 2 = x / 2 + 1 := by omega
        simp [dilate, hmod0, hdiv0]

/-- Dilation only depends on the low `b` bits of its input. -/
theorem dilate_mod_two_pow (d : ℕ) : ∀ b x, dilate d b (x % 2 ^ b) = dilate d b x
  | 0, _ => rfl
  | b + 1, x => by
      dsimp [dilate]
      have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have hrem_lt : 2 * ((x / 2) % 2 ^ b) + x % 2 < 2 * 2 ^ b := by
        have h1 : (x / 2) % 2 ^ b < 2 ^ b :=
          Nat.mod_lt _ (Nat.pow_pos (by omega : 0 < 2))
        omega
      have hx_split :
          x = (2 * 2 ^ b) * ((x / 2) / 2 ^ b) +
            (2 * ((x / 2) % 2 ^ b) + x % 2) := by
        have h1 := Nat.div_add_mod x 2
        have h2 := Nat.div_add_mod (x / 2) (2 ^ b)
        linarith
      have hrem : x % 2 ^ (b + 1) = 2 * ((x / 2) % 2 ^ b) + x % 2 := by
        rw [hpow]
        conv_lhs => rw [hx_split]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hmod2 : (x % 2 ^ (b + 1)) % 2 = x % 2 := by
        rw [hrem]
        omega
      have hdiv2 : (x % 2 ^ (b + 1)) / 2 = (x / 2) % 2 ^ b := by
        rw [hrem]
        omega
      rw [hmod2, hdiv2, dilate_mod_two_pow d b (x / 2)]

/-- Exact lane-zero dilated addition with carry-in `c ≤ 1`. This proves the
base-stride arithmetic used by the packed lane operations; translation to an
arbitrary destination lane remains a separate bit-shift compatibility lemma. -/
theorem dilated_add_carry (d : ℕ) (hd : 1 ≤ d) :
    ∀ b x y c, c ≤ 1 →
      (dilate d b x + compMask d b + dilate d b y + c) &&& laneMask d b =
        dilate d b (x + y + c)
  | 0, _, _, _, _ => by simp [dilate, compMask, laneMask]
  | b + 1, x, y, c, hc => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have hu : 1 < 2 ^ d := by omega
      have hev : (2 ^ d - 2) % 2 = 0 := two_pow_sub_two_even hd
      by_cases hs : x % 2 + y % 2 + c < 2
      · have hsum : dilate d (b + 1) x + compMask d (b + 1) + dilate d (b + 1) y + c =
            (x % 2 + y % 2 + c + (2 ^ d - 2)) +
              2 ^ d * (dilate d b (x / 2) + compMask d b + dilate d b (y / 2) + 0) := by
          dsimp [dilate, compMask]
          simp only [Nat.mul_add]
          omega
        rw [hsum, laneMask, and_add_two_pow_mul (by omega) hu,
            dilated_add_carry d hd b (x / 2) (y / 2) 0 (by omega),
            Nat.and_one_is_mod]
        have hmod : (x % 2 + y % 2 + c + (2 ^ d - 2)) % 2 = (x + y + c) % 2 := by omega
        have hdiv : (x + y + c) / 2 = x / 2 + y / 2 + 0 := by omega
        rw [hmod, dilate, hdiv]
      · have hsum : dilate d (b + 1) x + compMask d (b + 1) + dilate d (b + 1) y + c =
            (x % 2 + y % 2 + c - 2) +
              2 ^ d * (dilate d b (x / 2) + compMask d b + dilate d b (y / 2) + 1) := by
          dsimp [dilate, compMask]
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        rw [hsum, laneMask, and_add_two_pow_mul (by omega) hu,
            dilated_add_carry d hd b (x / 2) (y / 2) 1 (by omega),
            Nat.and_one_is_mod]
        have hmod : (x % 2 + y % 2 + c - 2) % 2 = (x + y + c) % 2 := by omega
        have hdiv : (x + y + c) / 2 = x / 2 + y / 2 + 1 := by omega
        rw [hmod, dilate, hdiv]

theorem dilated_add (d : ℕ) (hd : 1 ≤ d) (b x y : ℕ) :
    (dilate d b x + compMask d b + dilate d b y) &&& laneMask d b = dilate d b (x + y) := by
  simpa using dilated_add_carry d hd b x y 0 (by omega)

end DilatedLatticeHopping

section CantorHomeomorphisms

/-- Topological homeomorphism `(ℕ → Bool) ≃ₜ (Fin d → ℕ → Bool)` via bit-interleaving
    (Cantor product-topology equivalence `(2^ℕ) ≅ (2^ℕ)^d`). -/
def cantorDeinterleaveHomeo (d : ℕ) (hd : 0 < d) :
    (ℕ → Bool) ≃ₜ (Fin d → ℕ → Bool) where
  toEquiv := cantorDeinterleave d hd
  continuous_toFun :=
    continuous_pi fun r => continuous_pi fun k => continuous_apply (d * k + r.val)
  continuous_invFun :=
    continuous_pi fun n =>
      (continuous_apply (n / d)).comp
        (continuous_apply (⟨n % d, Nat.mod_lt n hd⟩ : Fin d))

/-- Inverse homeomorphism `(Fin d → ℕ → Bool) ≃ₜ (ℕ → Bool)` (Cantor bit-interleaving). -/
def cantorInterleaveHomeo (d : ℕ) (hd : 0 < d) :
    (Fin d → ℕ → Bool) ≃ₜ (ℕ → Bool) :=
  (cantorDeinterleaveHomeo d hd).symm

/-- Topological homeomorphism splitting `ℤ → Bool` into two one-sided Cantor spaces. -/
def twoWaySplitHomeo : (ℤ → Bool) ≃ₜ (ℕ → Bool) × (ℕ → Bool) where
  toEquiv := twoWaySplit
  continuous_toFun := by
    unfold twoWaySplit
    exact (continuous_pi fun n : ℕ =>
      (continuous_apply (n : ℤ) : Continuous fun b : ℤ → Bool => b (n : ℤ))).prodMk
      (continuous_pi fun n : ℕ =>
        (continuous_apply (-1 - (n : ℤ)) : Continuous fun b : ℤ → Bool => b (-1 - (n : ℤ))))
  continuous_invFun :=
    continuous_pi fun z => by
      by_cases hz : 0 ≤ z
      · simp only [twoWaySplit, hz, ↓reduceIte]
        exact (continuous_apply z.toNat).comp continuous_fst
      · simp only [twoWaySplit, hz, ↓reduceIte]
        exact (continuous_apply (-1 - z).toNat).comp continuous_snd

/-- Full `(d, d)` two-way Cantor bit-interleaving homeomorphism. -/
def twoWaySplitDeinterleaveHomeo (d : ℕ) (hd : 0 < d) :
    (ℤ → Bool) ≃ₜ (Fin d → ℕ → Bool) × (Fin d → ℕ → Bool) :=
  twoWaySplitHomeo.trans ((cantorDeinterleaveHomeo d hd).prodCongr (cantorDeinterleaveHomeo d hd))

/-- Compatibility of `cantorDeinterleaveHomeo` / `cantorInterleaveHomeo` with the categorical
    prefix inverse-limit homeomorphism `prefixLimitDeinterleaveHomeo` in
    `InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge`. -/
theorem prefixLimit_cantorInterleave_compat (d : ℕ) (hd : 0 < d)
    (x : ↑(CategoryTheory.Limits.limit
      InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit.prefixDiagram))
    (r : Fin d) (k : ℕ) :
    let H := TopCat.homeoOfIso
      InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit.prefixBoundaryLimitIso
    cantorDeinterleaveHomeo d hd (H.symm x) r k =
      (CategoryTheory.Limits.limit.π
        InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit.prefixDiagram
        (Opposite.op (k + 1))).hom
        (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.prefixLimitDeinterleaveHomeo d hd x r)
        (Fin.last k) ∧
    cantorInterleaveHomeo d hd
      (fun r' => H.symm
        (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.prefixLimitDeinterleaveHomeo d hd x r')) =
      H.symm x := by
  intro H
  constructor
  · have hproj :=
      InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.prefix_limit_deinterleave_proj
        d hd x r k
    rw [hproj,
      InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit.prefixLimit_projection_eq_boundaryPrefix]
    rfl
  · have hde :
        (fun r' => H.symm
          (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.prefixLimitDeinterleaveHomeo d hd x r')) =
          cantorDeinterleaveHomeo d hd (H.symm x) := by
      funext r' k'
      change H.symm
        (H (InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge.cantorDeinterleaveHomeo d hd
          (H.symm x) r')) k' = (H.symm x) (d * k' + r'.val)
      rw [H.symm_apply_apply]
      rfl
    rw [hde]
    exact (cantorDeinterleaveHomeo d hd).symm_apply_apply (H.symm x)

end CantorHomeomorphisms

section MultiLaneDilatedWordsAndPadicContinuity

/-- Dilated coordinate placed in lane `r` of a stride-`d` word. -/
def dilateLane (d b r x : ℕ) : ℕ := 2 ^ r * dilate d b x

/-- Mask selecting lane `r` in a stride-`d`, depth-`b` bit-interleaved word. -/
def laneMaskAt (d b r : ℕ) : ℕ := 2 ^ r * laneMask d b

/-- Complement mask inside `[0, d*b)` for lane `r`: `((2 ^ (d * b) - 1) - laneMaskAt d b r)`. -/
def compMaskAt (d b r : ℕ) : ℕ := (2 ^ (d * b) - 1) - laneMaskAt d b r

/-- Pack `d` natural coordinates into a single stride-`d`, depth-`b` Morton word. -/
def packMortonNat (d b : ℕ) (x : Fin d → ℕ) : ℕ :=
  ∑ r : Fin d, dilateLane d b r.val (x r)

/-- Multi-lane dilated forward hop `x_r ↦ (x_r + 1) mod 2^b` on a Morton word. -/
def hopPlusWord (d b : ℕ) (r : Fin d) (w : ℕ) : ℕ :=
  (((w ||| compMaskAt d b r.val) + 2 ^ r.val) &&& laneMaskAt d b r.val) |||
    (w &&& compMaskAt d b r.val)

/-- Multi-lane dilated backward hop `x_r ↦ (x_r + 2^b - 1) mod 2^b` on a Morton word. -/
def hopMinusWord (d b : ℕ) (r : Fin d) (w : ℕ) : ℕ :=
  (((w &&& laneMaskAt d b r.val) + 2 ^ (d * b) - 2 ^ r.val) &&& laneMaskAt d b r.val) |||
    (w &&& compMaskAt d b r.val)

/-- Multi-lane dilated add/subtract `x_dst ↦ (x_dst ± x_src) mod 2^b` on a Morton word. -/
def dilatedAddLaneWord (d b : ℕ) (dst src : Fin d) (isAdd : Bool) (w : ℕ) : ℕ :=
  let m_dst := laneMaskAt d b dst.val
  let c_dst := compMaskAt d b dst.val
  let m_src := laneMaskAt d b src.val
  let src_part := w &&& m_src
  let src_aligned :=
    if dst.val ≥ src.val then src_part * 2 ^ (dst.val - src.val)
    else src_part / 2 ^ (src.val - dst.val)
  let updated :=
    if isAdd then
      ((w ||| c_dst) + src_aligned) &&& m_dst
    else
      ((w &&& m_dst) + 2 ^ (d * b) - src_aligned) &&& m_dst
  updated ||| (w &&& c_dst)

private def laneCompMaskAt (d b r : ℕ) : ℕ := (2 ^ r - 1) + 2 ^ r * compMask d b

private lemma dilated_lane_add (d : ℕ) (hd : 1 ≤ d) (b r x y : ℕ) :
    (dilateLane d b r x + laneCompMaskAt d b r + dilateLane d b r y) &&&
        laneMaskAt d b r = dilateLane d b r (x + y) := by
  have hsum : dilateLane d b r x + laneCompMaskAt d b r + dilateLane d b r y =
      (2 ^ r - 1) + 2 ^ r * (dilate d b x + compMask d b + dilate d b y) := by
    dsimp [dilateLane, laneCompMaskAt]
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hlow : 2 ^ r - 1 < 2 ^ r := by
    have hp : 0 < 2 ^ r := Nat.pow_pos (by omega : 0 < 2)
    omega
  have hupper : 0 < 2 ^ r := Nat.pow_pos (by omega : 0 < 2)
  rw [hsum, show laneMaskAt d b r = 0 + 2 ^ r * laneMask d b by simp [laneMaskAt],
    and_add_two_pow_mul hlow hupper]
  simp only [Nat.and_zero, zero_add]
  rw [dilated_add d hd b x y]
  rfl

private lemma comp_mask_add_dilate_all_ones (d : ℕ) (hd : 1 ≤ d) :
    ∀ b, compMask d b + dilate d b (2 ^ b - 1) = 2 ^ (d * b) - 1
  | 0 => by simp [compMask, dilate]
  | b + 1 => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have h2b : 1 ≤ 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
      have h2db : 1 ≤ 2 ^ (d * b) := Nat.pow_pos (by omega : 0 < 2)
      have hpow_b : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmod : (2 ^ (b + 1) - 1) % 2 = 1 := by omega
      have hdiv : (2 ^ (b + 1) - 1) / 2 = 2 ^ b - 1 := by omega
      have hih := comp_mask_add_dilate_all_ones d hd b
      have hmul_pow : 2 ^ (d * (b + 1)) = 2 ^ d * 2 ^ (d * b) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (d * b))]
      dsimp [compMask, dilate]
      rw [hmod, hdiv, hmul_pow]
      have hmul : 2 ^ d * compMask d b + 2 ^ d * dilate d b (2 ^ b - 1) =
          2 ^ d * (2 ^ (d * b) - 1) := by
        rw [← Nat.mul_add, hih]
      have hsub : 2 ^ d * (2 ^ (d * b) - 1) = 2 ^ d * 2 ^ (d * b) - 2 ^ d := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : 2 ^ d ≤ 2 ^ d * 2 ^ (d * b) := Nat.le_mul_of_pos_right _ h2db
      omega

private lemma dilate_le_lane_mask (d : ℕ) : ∀ b x, dilate d b x ≤ laneMask d b
  | 0, _ => le_rfl
  | b + 1, x => by
      dsimp [dilate, laneMask]
      have h1 : x % 2 ≤ 1 := by omega
      have h2 := dilate_le_lane_mask d b (x / 2)
      exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)

private lemma lane_mask_lt_two_pow (d : ℕ) (hd : 1 ≤ d) :
    ∀ b, laneMask d b < 2 ^ (d * b)
  | 0 => by simp [laneMask]
  | b + 1 => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have hih := lane_mask_lt_two_pow d hd b
      have hmul_pow : 2 ^ (d * (b + 1)) = 2 ^ d * 2 ^ (d * b) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (d * b))]
      dsimp [laneMask]
      rw [hmul_pow]
      have hstep : 1 + 2 ^ d * laneMask d b ≤ 1 + 2 ^ d * (2 ^ (d * b) - 1) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1
      have h2db : 1 ≤ 2 ^ (d * b) := Nat.pow_pos (by omega : 0 < 2)
      have hsub : 2 ^ d * (2 ^ (d * b) - 1) = 2 ^ d * 2 ^ (d * b) - 2 ^ d := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : 2 ^ d ≤ 2 ^ d * 2 ^ (d * b) := Nat.le_mul_of_pos_right _ h2db
      omega

private lemma dilated_hop_backward (d : ℕ) (hd : 1 ≤ d) (b x : ℕ) :
    (dilate d b x + (2 ^ (d * b) - 1)) &&& laneMask d b = dilate d b (x + 2 ^ b - 1) := by
  have h2b : 1 ≤ 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
  have hsub_add : x + 2 ^ b - 1 = x + (2 ^ b - 1) := by omega
  rw [← comp_mask_add_dilate_all_ones d hd b, ← add_assoc, hsub_add]
  exact dilated_add d hd b x (2 ^ b - 1)

private lemma add_eq_or_of_and_eq_zero : ∀ a b : ℕ, a &&& b = 0 → a + b = a ||| b
  | 0, b, _ => by simp
  | a + 1, b, hab => by
      have ha_pos : 0 < a + 1 := Nat.succ_pos a
      have ha2 : (a + 1) / 2 < a + 1 := Nat.div_lt_self ha_pos (by omega)
      have hdiv : ((a + 1) / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have hbit := congrArg (fun n => n.testBit (k + 1)) hab
        rw [Nat.testBit_and, Nat.zero_testBit] at hbit ⊢
        rw [show (2 : ℕ) = 2 ^ 1 from rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        exact hbit
      have hmod_and : ((a + 1) % 2) &&& (b % 2) = 0 := by
        have hbit := congrArg (fun n => n.testBit 0) hab
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at hbit
        have ha_mod : (a + 1) % 2 = 0 ∨ (a + 1) % 2 = 1 := by omega
        have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha_mod with h1 | h1 <;> rcases hb_mod with h2 | h2
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2] at hbit
      have hmod_lt : (a + 1) % 2 + b % 2 < 2 := by
        have h1 : (a + 1) % 2 = 0 ∨ (a + 1) % 2 = 1 := by omega
        have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · omega
        · omega
        · omega
        · simp [h1, h2] at hmod_and
      have hih := add_eq_or_of_and_eq_zero ((a + 1) / 2) (b / 2) hdiv
      have hsplit_a : a + 1 = (a + 1) % 2 + 2 * ((a + 1) / 2) := by omega
      have hsplit_b : b = b % 2 + 2 * (b / 2) := by omega
      apply Nat.eq_of_testBit_eq
      intro k
      cases k with
      | zero =>
        simp only [Nat.testBit_zero]
        have hsum_mod : (a + 1 + b) % 2 = (a + 1) % 2 + b % 2 := by omega
        have ha_mod : (a + 1) % 2 = 0 ∨ (a + 1) % 2 = 1 := by omega
        have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha_mod with h1 | h1 <;> rcases hb_mod with h2 | h2
        · simp [hsum_mod, h1, h2]
        · simp [hsum_mod, h1, h2]
        · simp [hsum_mod, h1, h2]
        · simp [h1, h2] at hmod_and
      | succ k =>
        have hsum_div : (a + 1 + b) / 2 = (a + 1) / 2 + b / 2 := by omega
        rw [Nat.testBit_or, ← Nat.testBit_div_two_pow (n := 1),
            ← Nat.testBit_div_two_pow (n := 1), ← Nat.testBit_div_two_pow (n := 1)]
        simp only [Nat.pow_one, hsum_div, hih, Nat.testBit_or]
termination_by a _ _ => a

private lemma and_add_two_pow_mul_left_of_lt {N a k mask : ℕ} (hm : mask < 2 ^ N) :
    (a + 2 ^ N * k) &&& mask = a &&& mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hj : j < N
  · have hmod : (a + 2 ^ N * k).testBit j = a.testBit j := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ N = 2 ^ j * (2 * 2 ^ (N - j - 1)) := by
        have hexp : N = j + 1 + (N - j - 1) := by omega
        conv_lhs => rw [hexp, Nat.pow_add, Nat.pow_succ]
        ring
      have hdiv : (a + 2 ^ N * k) / 2 ^ j = a / 2 ^ j + 2 * (2 ^ (N - j - 1) * k) := by
        rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]; ring
      rw [hdiv, Nat.and_comm 1 _, Nat.and_comm 1 (a / 2 ^ j), Nat.and_one_is_mod,
        Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
    rw [hmod]
  · have hfalse : mask.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hfalse]

private lemma mod_two_pow_eq_and_sub_one (N x : ℕ) :
    x % 2 ^ N = x &&& (2 ^ N - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < N <;> simp [hj]

private lemma two_pow_mul_testBit (r a j : ℕ) :
    (2 ^ r * a).testBit j = if j < r then false else a.testBit (j - r) := by
  have hsh : 2 ^ r * a = a <<< r := by rw [Nat.shiftLeft_eq, mul_comm]
  rw [hsh, Nat.testBit_shiftLeft]
  by_cases hj : j < r
  · have hge : ¬ r ≤ j := by omega
    simp [hj, hge]
  · have hge : r ≤ j := by omega
    simp [hj, hge]

private lemma testBit_dilate {d : ℕ} (hd : 1 ≤ d) :
    ∀ b x j, (dilate d b x).testBit j =
      (decide (j < d * b) && decide (j % d = 0) && x.testBit (j / d))
  | 0, _, j => by simp [dilate]
  | b + 1, x, j => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have ha : x % 2 < 2 ^ d := by omega
      dsimp [dilate]
      rw [testBit_add_two_pow_mul ha]
      by_cases hj : j < d
      · simp only [hj, ↓reduceIte]
        have hjdb : j < d * (b + 1) :=
          calc j < d := hj
            _ = d * 1 := (mul_one d).symm
            _ ≤ d * (b + 1) := Nat.mul_le_mul_left d (Nat.succ_pos b)
        have hjmod : j % d = j := Nat.mod_eq_of_lt hj
        have hjdiv : j / d = 0 := Nat.div_eq_of_lt hj
        rw [hjmod, hjdiv]
        simp only [hjdb, decide_true, Bool.true_and]
        by_cases hj0 : j = 0
        · subst hj0
          simp [Nat.testBit_zero]
        · have hzero : (x % 2).testBit j = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : x % 2 < 2)
              (two_le_two_pow (Nat.pos_of_ne_zero hj0)))
          simp [hj0, hzero]
      · simp only [hj, ↓reduceIte]
        rw [testBit_dilate hd b (x / 2) (j - d)]
        have hlt_iff : j - d < d * b ↔ j < d * (b + 1) := by
          have hle : d ≤ j := Nat.le_of_not_lt hj
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.sub_lt_iff_lt_add hle
        have hmod_eq : (j - d) % d = j % d := by
          have hsub : j = (j - d) + d := by omega
          conv_rhs => rw [hsub]
          rw [Nat.add_mod_right]
        have hdiv_eq : j / d = (j - d) / d + 1 := by
          have hsub : j = (j - d) + d := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_div_right _ hd]
        simp only [hlt_iff, hmod_eq, hdiv_eq]
        rw [← Nat.testBit_div_two_pow (n := 1), Nat.pow_one]

private lemma testBit_dilateLane {d b r x j : ℕ} (hr : r < d) :
    (dilateLane d b r x).testBit j =
      (decide (j < d * b) && decide (j % d = r) && x.testBit (j / d)) := by
  have hd : 1 ≤ d := by omega
  unfold dilateLane
  rw [two_pow_mul_testBit]
  by_cases hj : j < r
  · have hmod : j % d ≠ r := by
      have hlt : j < d := lt_trans hj hr
      rw [Nat.mod_eq_of_lt hlt]
      omega
    simp [hj, hmod]
  · simp only [hj, ↓reduceIte, testBit_dilate hd]
    by_cases hmod : j % d = r
    · have hsub_mod : (j - r) % d = 0 := by
        have hdm : d * (j / d) + j % d = j := Nat.div_add_mod j d
        have hsub : j - r = d * (j / d) := by omega
        rw [hsub, Nat.mul_mod_right]
      have hsub_div : (j - r) / d = j / d := by
        have hdm : d * (j / d) + j % d = j := Nat.div_add_mod j d
        have hsub : j - r = d * (j / d) := by omega
        rw [hsub, Nat.mul_div_right _ hd]
      have hlt_iff : j - r < d * b ↔ j < d * b := by
        have hdm : d * (j / d) + j % d = j := Nat.div_add_mod j d
        rw [← hdm, hmod]
        constructor
        · intro hlt
          have h1 : d * (j / d) < d * b := by omega
          have h2 : j / d < b := Nat.lt_of_mul_lt_mul_left h1
          have h3 : d * (j / d) + d ≤ d * b := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left d h2
          omega
        · intro hlt
          omega
      simp [hmod, hsub_mod, hsub_div, hlt_iff]
    · have hsub_mod : (j - r) % d ≠ 0 := by
        intro h0
        have hdm : d * ((j - r) / d) + (j - r) % d = j - r := Nat.div_add_mod (j - r) d
        rw [h0, add_zero] at hdm
        have hj_eq : j = d * ((j - r) / d) + r := by omega
        apply hmod
        rw [hj_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp [hmod, hsub_mod]

private lemma testBit_laneMask {d : ℕ} (hd : 1 ≤ d) :
    ∀ b j, (laneMask d b).testBit j = (decide (j < d * b) && decide (j % d = 0))
  | 0, j => by simp [laneMask]
  | b + 1, j => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      dsimp [laneMask]
      rw [testBit_add_two_pow_mul (by omega : 1 < 2 ^ d)]
      by_cases hj : j < d
      · simp only [hj, ↓reduceIte]
        have hjdb : j < d * (b + 1) :=
          calc j < d := hj
            _ = d * 1 := (mul_one d).symm
            _ ≤ d * (b + 1) := Nat.mul_le_mul_left d (Nat.succ_pos b)
        have hjmod : j % d = j := Nat.mod_eq_of_lt hj
        by_cases hj0 : j = 0
        · subst hj0; simp [hjdb]
        · have h1 : (1 : ℕ).testBit j = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 1 < 2)
              (two_le_two_pow (Nat.pos_of_ne_zero hj0)))
          simp [hjdb, hjmod, hj0, h1]
      · simp only [hj, ↓reduceIte, testBit_laneMask hd]
        have hlt_iff : j - d < d * b ↔ j < d * (b + 1) := by
          have hle : d ≤ j := Nat.le_of_not_lt hj
          rw [Nat.mul_add, Nat.mul_one]
          exact Nat.sub_lt_iff_lt_add hle
        have hmod_eq : (j - d) % d = j % d := by
          have hsub : j = (j - d) + d := by omega
          conv_rhs => rw [hsub]
          rw [Nat.add_mod_right]
        simp only [hlt_iff, hmod_eq]

private lemma testBit_laneMaskAt {d b r j : ℕ} (hr : r < d) :
    (laneMaskAt d b r).testBit j = (decide (j < d * b) && decide (j % d = r)) := by
  have hd : 1 ≤ d := by omega
  unfold laneMaskAt
  rw [two_pow_mul_testBit]
  by_cases hj : j < r
  · have hmod : j % d ≠ r := by
      have hlt : j < d := lt_trans hj hr
      rw [Nat.mod_eq_of_lt hlt]
      omega
    simp [hj, hmod]
  · simp only [hj, ↓reduceIte, testBit_laneMask hd]
    by_cases hmod : j % d = r
    · have hsub_mod : (j - r) % d = 0 := by
        have hdm : d * (j / d) + j % d = j := Nat.div_add_mod j d
        have hsub : j - r = d * (j / d) := by omega
        rw [hsub, Nat.mul_mod_right]
      have hlt_iff : j - r < d * b ↔ j < d * b := by
        have hdm : d * (j / d) + j % d = j := Nat.div_add_mod j d
        rw [← hdm, hmod]
        constructor
        · intro hlt
          have h1 : d * (j / d) < d * b := by omega
          have h2 : j / d < b := Nat.lt_of_mul_lt_mul_left h1
          have h3 : d * (j / d) + d ≤ d * b := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left d h2
          omega
        · intro hlt; omega
      simp [hmod, hsub_mod, hlt_iff]
    · have hsub_mod : (j - r) % d ≠ 0 := by
        intro h0
        have hdm : d * ((j - r) / d) + (j - r) % d = j - r := Nat.div_add_mod (j - r) d
        rw [h0, add_zero] at hdm
        have hj_eq : j = d * ((j - r) / d) + r := by omega
        apply hmod
        rw [hj_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp [hmod, hsub_mod]

private lemma laneMaskAt_lt_two_pow {d r : ℕ} (hr : r < d) :
    ∀ b, laneMaskAt d b r < 2 ^ (d * b)
  | 0 => by simp [laneMaskAt, laneMask]
  | b + 1 => by
      have hih := laneMaskAt_lt_two_pow hr b
      have h2r : 2 ^ r < 2 ^ d := Nat.pow_lt_pow_right (by omega) hr
      have h2db : 1 ≤ 2 ^ (d * b) := Nat.pow_pos (by omega : 0 < 2)
      have hpow : 2 ^ (d * (b + 1)) = 2 ^ d * 2 ^ (d * b) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (d * b))]
      have hmul : laneMaskAt d (b + 1) r = 2 ^ r + 2 ^ d * laneMaskAt d b r := by
        dsimp [laneMaskAt, laneMask]; ring
      rw [hmul, hpow]
      have hle : 2 ^ d * laneMaskAt d b r ≤ 2 ^ d * (2 ^ (d * b) - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hsub : 2 ^ d * (2 ^ (d * b) - 1) = 2 ^ d * 2 ^ (d * b) - 2 ^ d := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle2 : 2 ^ d ≤ 2 ^ d * 2 ^ (d * b) := Nat.le_mul_of_pos_right _ h2db
      omega

private lemma compMaskAt_lt_two_pow (d b r : ℕ) : compMaskAt d b r < 2 ^ (d * b) := by
  unfold compMaskAt
  have hpos : 1 ≤ 2 ^ (d * b) := Nat.pow_pos (by omega : 0 < 2)
  omega

private lemma compMaskAt_succ {d b r : ℕ} (hr : r < d) :
    compMaskAt d (b + 1) r = (2 ^ d - 1 - 2 ^ r) + 2 ^ d * compMaskAt d b r := by
  unfold compMaskAt
  have hlt := laneMaskAt_lt_two_pow hr b
  have h2r : 2 ^ r < 2 ^ d := Nat.pow_lt_pow_right (by omega) hr
  have h2db : 1 ≤ 2 ^ (d * b) := Nat.pow_pos (by omega : 0 < 2)
  have h2d : 1 ≤ 2 ^ d := Nat.pow_pos (by omega : 0 < 2)
  have hpow : 2 ^ (d * (b + 1)) = 2 ^ d * 2 ^ (d * b) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (d * b))]
  have hlane : laneMaskAt d (b + 1) r = 2 ^ r + 2 ^ d * laneMaskAt d b r := by
    dsimp [laneMaskAt, laneMask]; ring
  rw [hpow, hlane]
  have hmul : 2 ^ d * (2 ^ (d * b) - 1 - laneMaskAt d b r) =
      2 ^ d * (2 ^ (d * b) - 1) - 2 ^ d * laneMaskAt d b r := by
    rw [Nat.mul_sub_left_distrib]
  have hmul2 : 2 ^ d * (2 ^ (d * b) - 1) = 2 ^ d * 2 ^ (d * b) - 2 ^ d := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hle1 : 2 ^ d ≤ 2 ^ d * 2 ^ (d * b) := Nat.le_mul_of_pos_right _ h2db
  have hle2 : 2 ^ d * laneMaskAt d b r ≤ 2 ^ d * 2 ^ (d * b) - 2 ^ d := by
    rw [← hmul2]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

private lemma testBit_compMaskAt {d r : ℕ} (hr : r < d) :
    ∀ b j, (compMaskAt d b r).testBit j = (decide (j < d * b) && decide (j % d ≠ r))
  | 0, j => by simp [compMaskAt]
  | b + 1, j => by
      have hd : 1 ≤ d := by omega
      have h2r : 2 ^ r < 2 ^ d := Nat.pow_lt_pow_right (by omega) hr
      have h2r_pos : 1 ≤ 2 ^ r := Nat.pow_pos (by omega : 0 < 2)
      have ha : 2 ^ d - 1 - 2 ^ r < 2 ^ d := by omega
      rw [compMaskAt_succ hr, testBit_add_two_pow_mul ha]
      by_cases hj : j < d
      · simp only [hj, ↓reduceIte]
        have hjdb : j < d * (b + 1) :=
          calc j < d := hj
            _ = d * 1 := (mul_one d).symm
            _ ≤ d * (b + 1) := Nat.mul_le_mul_left d (Nat.succ_pos b)
        have hjmod : j % d = j := Nat.mod_eq_of_lt hj
        rw [hjmod]
        simp only [hjdb, decide_true, Bool.true_and]
        have hxor_sum : ((2 ^ d - 1) ^^^ 2 ^ r) + 2 ^ r = 2 ^ d - 1 := by
          have hdisj : ((2 ^ d - 1) ^^^ 2 ^ r) &&& 2 ^ r = 0 := by
            apply Nat.eq_of_testBit_eq
            intro k
            rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
                Nat.zero_testBit]
            by_cases hkr : k = r
            · subst hkr; simp [hr]
            · have hrk : r ≠ k := fun h => hkr h.symm
              simp [hrk]
          have hor_eq : ((2 ^ d - 1) ^^^ 2 ^ r) ||| 2 ^ r = 2 ^ d - 1 := by
            apply Nat.eq_of_testBit_eq
            intro k
            rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
            by_cases hk : k < d
            · by_cases hkr : k = r
              · subst hkr; simp [hr]
              · have hrk : r ≠ k := fun h => hkr h.symm
                simp [hk, hrk]
            · have hne : r ≠ k := fun h => hk (h ▸ hr)
              simp [hk, hne]
          rw [add_eq_or_of_and_eq_zero _ _ hdisj, hor_eq]
        have hxor_eq : 2 ^ d - 1 - 2 ^ r = (2 ^ d - 1) ^^^ 2 ^ r := by omega
        rw [hxor_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
        by_cases hjr : j = r
        · subst hjr; simp [hj]
        · have hrj : r ≠ j := fun h => hjr h.symm
          simp [hj, hjr, hrj]
      · simp only [hj, ↓reduceIte, testBit_compMaskAt hr]
        have hlt_iff : j - d < d * b ↔ j < d * (b + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hmod_eq : (j - d) % d = j % d := by
          have hsub : j = (j - d) + d := by omega
          conv_rhs => rw [hsub]
          rw [Nat.add_mod_right]
        simp only [hlt_iff, hmod_eq]

private lemma sum_fin_and_eq_zero_testBit {d : ℕ} (f : Fin d → ℕ)
    (hdisj : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ → f r₁ &&& f r₂ = 0) :
    ∀ (s : Finset (Fin d)) (j : ℕ),
      (∑ r ∈ s, f r).testBit j = decide (∃ r ∈ s, (f r).testBit j = true) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro j
    simp
  | @insert a s ha ih =>
    intro j
    have hdisj_a : f a &&& ∑ r ∈ s, f r = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and, ih k, Nat.zero_testBit]
      by_cases hfa : (f a).testBit k = true
      · have hnone : ¬ ∃ r ∈ s, (f r).testBit k = true := by
          rintro ⟨r, hr, hfr⟩
          have hne : a ≠ r := fun h => ha (h ▸ hr)
          have h0 := congrArg (fun n => n.testBit k) (hdisj a r hne)
          simp [Nat.testBit_and, hfa, hfr] at h0
        simp [hfa, hnone]
      · simp [hfa]
    rw [Finset.sum_insert ha, add_eq_or_of_and_eq_zero _ _ hdisj_a, Nat.testBit_or, ih j]
    by_cases hfa : (f a).testBit j = true
    · simp [hfa]
    · have hfa' : (f a).testBit j = false := Bool.eq_false_iff.mpr hfa
      simp only [hfa', Bool.false_or, decide_eq_decide]
      constructor
      · rintro ⟨r, hr, hfr⟩
        exact ⟨r, Finset.mem_insert_of_mem hr, hfr⟩
      · rintro ⟨r, hr, hfr⟩
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · simp [hfa'] at hfr
        · exact ⟨r, hr', hfr⟩

private lemma testBit_packMortonNat (d b : ℕ) (x : Fin d → ℕ) (j : ℕ) :
    (packMortonNat d b x).testBit j =
      if h : j < d * b then
        (x ⟨j % d, Nat.mod_lt j (by
          by_contra h0
          have hd0 : d = 0 := by omega
          subst hd0
          simp at h)⟩).testBit (j / d)
      else false := by
  have hdisj : ∀ r₁ r₂ : Fin d, r₁ ≠ r₂ →
      dilateLane d b r₁.val (x r₁) &&& dilateLane d b r₂.val (x r₂) = 0 := by
    intro r₁ r₂ hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, testBit_dilateLane r₁.isLt, testBit_dilateLane r₂.isLt, Nat.zero_testBit]
    by_cases hk1 : k % d = r₁.val
    · have hk2 : r₁.val ≠ r₂.val := fun h2 => hne (Fin.ext h2)
      simp [hk1, hk2]
    · simp [hk1]
  unfold packMortonNat
  rw [sum_fin_and_eq_zero_testBit _ hdisj Finset.univ j]
  by_cases hj : j < d * b
  · have hd : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      simp at hj
    simp only [hj, ↓reduceDIte]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨r, _, hr⟩
      rw [testBit_dilateLane r.isLt] at hr
      simp only [hj, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hr
      have hreq : r = ⟨j % d, Nat.mod_lt j hd⟩ := Fin.ext hr.1.symm
      rw [← hreq]
      exact hr.2
    · intro hx
      refine ⟨⟨j % d, Nat.mod_lt j hd⟩, Finset.mem_univ _, ?_⟩
      rw [testBit_dilateLane (Nat.mod_lt j hd)]
      simp [hj, hx]
  · simp only [hj, ↓reduceDIte, decide_eq_false_iff_not]
    rintro ⟨r, _, hr⟩
    rw [testBit_dilateLane r.isLt] at hr
    simp [hj] at hr

private lemma packMortonNat_and_laneMaskAt (d b : ℕ) (r : Fin d) (x : Fin d → ℕ) :
    packMortonNat d b x &&& laneMaskAt d b r.val = dilateLane d b r.val (x r) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_packMortonNat, testBit_laneMaskAt r.isLt, testBit_dilateLane r.isLt]
  · by_cases hj : j < d * b
    · simp only [hj, ↓reduceDIte, decide_true, Bool.true_and]
      by_cases hmod : j % d = r.val
      · simp [hmod]
      · simp [hmod]
    · simp [hj]

private lemma packMortonNat_and_compMaskAt (d b : ℕ) (r : Fin d) (x : Fin d → ℕ) :
    packMortonNat d b x &&& compMaskAt d b r.val =
      packMortonNat d b (Function.update x r 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_packMortonNat, testBit_compMaskAt r.isLt, testBit_packMortonNat]
  by_cases hj : j < d * b
  · simp only [hj, ↓reduceDIte, decide_true, Bool.true_and]
    by_cases hmod : j % d = r.val
    · simp [hmod]
    · have hfin : (⟨j % d, Nat.mod_lt j (by
          by_contra h0
          have hd0 : d = 0 := by omega
          subst hd0
          simp at hj)⟩ : Fin d) ≠ r :=
        fun h => hmod (congrArg Fin.val h)
      simp [hmod, hfin]
  · simp [hj]

private lemma packMortonNat_update_eq_or (d b : ℕ) (r : Fin d) (x : Fin d → ℕ) (v : ℕ) :
    packMortonNat d b (Function.update x r v) =
      dilateLane d b r.val v ||| (packMortonNat d b x &&& compMaskAt d b r.val) := by
  rw [packMortonNat_and_compMaskAt]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_packMortonNat, testBit_dilateLane r.isLt, testBit_packMortonNat]
  by_cases hj : j < d * b
  · simp only [hj, ↓reduceDIte, decide_true, Bool.true_and]
    by_cases hmod : j % d = r.val
    · simp [hmod]
    · have hfin : (⟨j % d, Nat.mod_lt j (by
          by_contra h0
          have hd0 : d = 0 := by omega
          subst hd0
          simp at hj)⟩ : Fin d) ≠ r :=
        fun h => hmod (congrArg Fin.val h)
      simp [hmod, hfin]
  · simp [hj]

private lemma laneCompMaskAt_mod_two_pow {d b r : ℕ} (hr : r < d) :
    laneCompMaskAt d b r % 2 ^ (d * b) = compMaskAt d b r := by
  rw [mod_two_pow_eq_and_sub_one]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, testBit_compMaskAt hr]
  have hd : 1 ≤ d := by omega
  by_cases hj : j < d * b
  · simp only [hj, decide_true, Bool.true_and, Bool.and_true]
    have h2r : 1 ≤ 2 ^ r := Nat.pow_pos (by omega : 0 < 2)
    have hlow : 2 ^ r - 1 < 2 ^ r := by omega
    unfold laneCompMaskAt
    rw [testBit_add_two_pow_mul hlow]
    by_cases hjr : j < r
    · simp only [hjr, ↓reduceIte]
      have hmod : j % d ≠ r := by
        rw [Nat.mod_eq_of_lt (lt_trans hjr hr)]
        omega
      rw [Nat.testBit_two_pow_sub_one]
      simp [hjr, hmod]
    · simp only [hjr, ↓reduceIte]
      -- `compMask d b` bit `j - r`
      have hcomp : ∀ b' k, k < d * b' → (compMask d b').testBit k = decide (k % d ≠ 0) := by
        intro b'
        induction b' with
        | zero => intro k hk; simp at hk
        | succ b' ih =>
          intro k hk
          have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
          dsimp [compMask]
          rw [testBit_add_two_pow_mul (by omega : 2 ^ d - 2 < 2 ^ d)]
          by_cases hkd : k < d
          · simp only [hkd, ↓reduceIte, Nat.mod_eq_of_lt hkd]
            by_cases hk0 : k = 0
            · subst hk0
              have hev : (2 ^ d - 2) % 2 = 0 := two_pow_sub_two_even hd
              simp [Nat.testBit_zero, hev]
            · have h2d_pos : 1 ≤ 2 ^ d := Nat.pow_pos (by omega : 0 < 2)
              have hxor_sum : ((2 ^ d - 1) ^^^ 1) + 1 = 2 ^ d - 1 := by
                have hdisj : ((2 ^ d - 1) ^^^ 1) &&& 1 = 0 := by
                  apply Nat.eq_of_testBit_eq
                  intro t
                  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
                  cases t with
                  | zero =>
                    have h0 : 0 < d := hd
                    simp [h0]
                  | succ t =>
                    have ht : (1 : ℕ).testBit (t + 1) = false :=
                      Nat.testBit_lt_two_pow (two_le_two_pow (Nat.succ_pos t))
                    simp [ht]
                have hor_eq : ((2 ^ d - 1) ^^^ 1) ||| 1 = 2 ^ d - 1 := by
                  apply Nat.eq_of_testBit_eq
                  intro t
                  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
                  cases t with
                  | zero =>
                    have h0 : 0 < d := hd
                    simp [h0]
                  | succ t =>
                    have ht : (1 : ℕ).testBit (t + 1) = false :=
                      Nat.testBit_lt_two_pow (two_le_two_pow (Nat.succ_pos t))
                    simp [ht]
                rw [add_eq_or_of_and_eq_zero _ _ hdisj, hor_eq]
              have hsub_xor : 2 ^ d - 2 = (2 ^ d - 1) ^^^ 1 := by omega
              have hbit_sub : (2 ^ d - 2).testBit k = true := by
                rw [hsub_xor, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
                have hk_ge : 1 ≤ k := Nat.pos_of_ne_zero hk0
                have hk1 : (1 : ℕ).testBit k = false :=
                  Nat.testBit_lt_two_pow (two_le_two_pow hk_ge)
                simp [hkd, hk1]
              simp [hk0, hbit_sub]
          · simp only [hkd, ↓reduceIte]
            have hk_lt : k < d + d * b' := by
              have := hk
              rw [Nat.mul_add, Nat.mul_one] at this
              omega
            have hlt' : k - d < d * b' := by omega
            rw [ih (k - d) hlt']
            have hmod' : (k - d) % d = k % d := by
              have hsub : k = (k - d) + d := by omega
              conv_rhs => rw [hsub]
              rw [Nat.add_mod_right]
            rw [hmod']
      have hlt_sub : j - r < d * b := by omega
      rw [hcomp b (j - r) hlt_sub]
      have hmod_iff : (j - r) % d ≠ 0 ↔ j % d ≠ r := by
        constructor
        · intro hne heq
          apply hne
          have hdm : d * (j / d) + j % d = j := Nat.div_add_mod j d
          have hsub : j - r = d * (j / d) := by omega
          rw [hsub, Nat.mul_mod_right]
        · intro hne h0
          apply hne
          have hdm : d * ((j - r) / d) + (j - r) % d = j - r := Nat.div_add_mod (j - r) d
          rw [h0, add_zero] at hdm
          have hj_eq : j = d * ((j - r) / d) + r := by omega
          rw [hj_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simp [hmod_iff]
  · simp [hj]

private lemma compMaskAt_add_and_laneMaskAt {d b r A : ℕ} (hr : r < d) :
    (A + compMaskAt d b r) &&& laneMaskAt d b r =
      (A + laneCompMaskAt d b r) &&& laneMaskAt d b r := by
  have hlt := laneMaskAt_lt_two_pow hr b
  have hsplit := Nat.div_add_mod (laneCompMaskAt d b r) (2 ^ (d * b))
  rw [laneCompMaskAt_mod_two_pow hr] at hsplit
  have hadd : A + laneCompMaskAt d b r =
      (A + compMaskAt d b r) + 2 ^ (d * b) * (laneCompMaskAt d b r / 2 ^ (d * b)) := by
    omega
  rw [hadd, and_add_two_pow_mul_left_of_lt hlt]

private lemma or_compMaskAt_eq_add {d b : ℕ} (r : Fin d) (x : Fin d → ℕ) :
    packMortonNat d b x ||| compMaskAt d b r.val =
      dilateLane d b r.val (x r) + compMaskAt d b r.val := by
  have hdisj : dilateLane d b r.val (x r) &&& compMaskAt d b r.val = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, testBit_dilateLane r.isLt, testBit_compMaskAt r.isLt, Nat.zero_testBit]
    by_cases hmod : j % d = r.val
    · simp [hmod]
    · simp [hmod]
  have hor_eq : packMortonNat d b x ||| compMaskAt d b r.val =
      dilateLane d b r.val (x r) ||| compMaskAt d b r.val := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, Nat.testBit_or, testBit_packMortonNat, testBit_compMaskAt r.isLt,
        testBit_dilateLane r.isLt]
    by_cases hj : j < d * b
    · simp only [hj, ↓reduceDIte, decide_true, Bool.true_and]
      by_cases hmod : j % d = r.val
      · simp [hmod]
      · simp [hmod]
    · simp [hj]
  rw [hor_eq, ← add_eq_or_of_and_eq_zero _ _ hdisj]

private lemma packMortonNat_or_compMaskAt_add {d b : ℕ} (r : Fin d) (x : Fin d → ℕ) (Y : ℕ) :
    ((packMortonNat d b x ||| compMaskAt d b r.val) + Y) &&& laneMaskAt d b r.val =
      (dilateLane d b r.val (x r) + compMaskAt d b r.val + Y) &&& laneMaskAt d b r.val := by
  rw [or_compMaskAt_eq_add]

private lemma dilate_complement_sum (d : ℕ) (hd : 1 ≤ d) :
    ∀ b y, y < 2 ^ b → dilate d b y + dilate d b (2 ^ b - 1 - y) = dilate d b (2 ^ b - 1)
  | 0, y, hy => by
      have hy0 : y = 0 := by omega
      subst hy0
      simp [dilate]
  | b + 1, y, hy => by
      have h2b : 1 ≤ 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
      have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have hy2 : y / 2 < 2 ^ b := by omega
      have hcomp_div : (2 ^ (b + 1) - 1 - y) / 2 = 2 ^ b - 1 - y / 2 := by omega
      have hcomp_mod : (2 ^ (b + 1) - 1 - y) % 2 = 1 - y % 2 := by omega
      have hfull_div : (2 ^ (b + 1) - 1) / 2 = 2 ^ b - 1 := by omega
      have hfull_mod : (2 ^ (b + 1) - 1) % 2 = 1 := by omega
      dsimp [dilate]
      rw [hcomp_div, hcomp_mod, hfull_div, hfull_mod]
      have hih := dilate_complement_sum d hd b (y / 2) hy2
      have h1 : y % 2 + (1 - y % 2) = 1 := by omega
      calc y % 2 + 2 ^ d * dilate d b (y / 2) +
            (1 - y % 2 + 2 ^ d * dilate d b (2 ^ b - 1 - y / 2))
          = (y % 2 + (1 - y % 2)) +
              2 ^ d * (dilate d b (y / 2) + dilate d b (2 ^ b - 1 - y / 2)) := by ring
        _ = 1 + 2 ^ d * dilate d b (2 ^ b - 1) := by rw [h1, hih]

/-- Exact lane correctness of `hopPlusWord` on a packed Morton word. -/
theorem hopPlusWord_packMorton (d b : ℕ) (r : Fin d) (x : Fin d → ℕ) :
    hopPlusWord d b r (packMortonNat d b x) =
      packMortonNat d b (Function.update x r ((x r + 1) % 2 ^ b)) := by
  have hd : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  cases b with
  | zero =>
    simp [hopPlusWord, packMortonNat, dilateLane, laneMaskAt, compMaskAt, dilate, laneMask]
  | succ b =>
    set B := b + 1
    unfold hopPlusWord
    rw [packMortonNat_or_compMaskAt_add]
    have h1 : (dilateLane d B r.val (x r) + compMaskAt d B r.val + 2 ^ r.val) &&&
        laneMaskAt d B r.val =
        dilateLane d B r.val ((x r + 1) % 2 ^ B) := by
      have hassoc : dilateLane d B r.val (x r) + compMaskAt d B r.val + 2 ^ r.val =
          (dilateLane d B r.val (x r) + 2 ^ r.val) + compMaskAt d B r.val := by omega
      rw [hassoc, compMaskAt_add_and_laneMaskAt r.isLt]
      have hsum : (dilateLane d B r.val (x r) + 2 ^ r.val) + laneCompMaskAt d B r.val =
          (2 ^ r.val - 1) + 2 ^ r.val * (dilate d B (x r) + compMask d B + 1) := by
        dsimp [dilateLane, laneCompMaskAt]
        have h2r : 1 ≤ 2 ^ r.val := Nat.pow_pos (by omega : 0 < 2)
        rw [Nat.mul_add, Nat.mul_add]
        omega
      have h2r_pos : 0 < 2 ^ r.val := Nat.pow_pos (by omega : 0 < 2)
      have hlow : 2 ^ r.val - 1 < 2 ^ r.val := by omega
      rw [hsum, show laneMaskAt d B r.val = 0 + 2 ^ r.val * laneMask d B by simp [laneMaskAt],
        and_add_two_pow_mul hlow h2r_pos, Nat.and_zero, zero_add,
        dilated_hop_forward d hd B (x r), ← dilate_mod_two_pow d B (x r + 1)]
      rfl
    rw [h1, packMortonNat_update_eq_or]

/-- Exact lane correctness of `hopMinusWord` on a packed Morton word. -/
theorem hopMinusWord_packMorton (d b : ℕ) (r : Fin d) (x : Fin d → ℕ) :
    hopMinusWord d b r (packMortonNat d b x) =
      packMortonNat d b (Function.update x r ((x r + 2 ^ b - 1) % 2 ^ b)) := by
  have hd : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  cases b with
  | zero =>
    simp [hopMinusWord, packMortonNat, dilateLane, laneMaskAt, compMaskAt, dilate, laneMask]
  | succ b =>
    set B := b + 1
    unfold hopMinusWord
    rw [packMortonNat_and_laneMaskAt]
    have hrdb : r.val < d * B := by
      have : d ≤ d * B := Nat.le_mul_of_pos_right d (Nat.succ_pos b)
      exact lt_of_lt_of_le r.isLt this
    have h2r_lt : 2 ^ r.val < 2 ^ (d * B) := Nat.pow_lt_pow_right (by omega) hrdb
    have h2r_pos : 1 ≤ 2 ^ r.val := Nat.pow_pos (by omega : 0 < 2)
    have h2db_pos : 1 ≤ 2 ^ (d * B) := Nat.pow_pos (by omega : 0 < 2)
    have hadd_eq : (dilateLane d B r.val (x r) + 2 ^ (d * B) - 2 ^ r.val) +
        2 ^ (d * B) * (2 ^ r.val - 1) =
        2 ^ r.val * (dilate d B (x r) + (2 ^ (d * B) - 1)) := by
      have hsub1 : 2 ^ (d * B) * (2 ^ r.val - 1) = 2 ^ (d * B) * 2 ^ r.val - 2 ^ (d * B) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hsub2 : 2 ^ r.val * (2 ^ (d * B) - 1) = 2 ^ r.val * 2 ^ (d * B) - 2 ^ r.val := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hcomm : 2 ^ (d * B) * 2 ^ r.val = 2 ^ r.val * 2 ^ (d * B) := mul_comm _ _
      have hle1 : 2 ^ (d * B) ≤ 2 ^ r.val * 2 ^ (d * B) := Nat.le_mul_of_pos_left _ h2r_pos
      have hle2 : 2 ^ r.val ≤ 2 ^ r.val * 2 ^ (d * B) := Nat.le_mul_of_pos_right _ h2db_pos
      calc (dilateLane d B r.val (x r) + 2 ^ (d * B) - 2 ^ r.val) + 2 ^ (d * B) * (2 ^ r.val - 1)
          = (2 ^ r.val * dilate d B (x r) + 2 ^ (d * B) - 2 ^ r.val) +
              (2 ^ r.val * 2 ^ (d * B) - 2 ^ (d * B)) := by
            rw [hsub1, hcomm]; rfl
        _ = 2 ^ r.val * dilate d B (x r) + (2 ^ r.val * 2 ^ (d * B) - 2 ^ r.val) := by omega
        _ = 2 ^ r.val * dilate d B (x r) + 2 ^ r.val * (2 ^ (d * B) - 1) := by rw [← hsub2]
        _ = 2 ^ r.val * (dilate d B (x r) + (2 ^ (d * B) - 1)) := by rw [← Nat.mul_add]
    have hmask : ((dilateLane d B r.val (x r) + 2 ^ (d * B) - 2 ^ r.val) &&& laneMaskAt d B r.val) =
        dilateLane d B r.val ((x r + 2 ^ B - 1) % 2 ^ B) := by
      rw [← and_add_two_pow_mul_left_of_lt (laneMaskAt_lt_two_pow r.isLt B), hadd_eq]
      rw [show laneMaskAt d B r.val = 0 + 2 ^ r.val * laneMask d B by simp [laneMaskAt],
          show 2 ^ r.val * (dilate d B (x r) + (2 ^ (d * B) - 1)) =
            0 + 2 ^ r.val * (dilate d B (x r) + (2 ^ (d * B) - 1)) by ring,
          and_add_two_pow_mul h2r_pos h2r_pos, Nat.and_zero, zero_add,
          dilated_hop_backward d hd B (x r), ← dilate_mod_two_pow d B (x r + 2 ^ B - 1)]
      rfl
    rw [hmask, packMortonNat_update_eq_or]

private lemma dilateLane_lt_two_pow {d b r x : ℕ} (hr : r < d) :
    dilateLane d b r x < 2 ^ (d * b) := by
  have hle : dilateLane d b r x ≤ laneMaskAt d b r := by
    unfold dilateLane laneMaskAt
    exact Nat.mul_le_mul_left _ (dilate_le_lane_mask d b x)
  exact lt_of_le_of_lt hle (laneMaskAt_lt_two_pow hr b)

private lemma dilatedAddLaneWord_src_aligned {d b : ℕ} (dst src : Fin d) (x : Fin d → ℕ) :
    (let m_src := laneMaskAt d b src.val
     let src_part := packMortonNat d b x &&& m_src
     if dst.val ≥ src.val then src_part * 2 ^ (dst.val - src.val)
     else src_part / 2 ^ (src.val - dst.val)) =
      dilateLane d b dst.val (x src) := by
  dsimp only
  rw [packMortonNat_and_laneMaskAt]
  by_cases hge : dst.val ≥ src.val
  · simp only [hge, ↓reduceIte]
    unfold dilateLane
    have hpow : 2 ^ src.val * 2 ^ (dst.val - src.val) = 2 ^ dst.val := by
      rw [← Nat.pow_add]; congr 1; omega
    calc 2 ^ src.val * dilate d b (x src) * 2 ^ (dst.val - src.val)
        = (2 ^ src.val * 2 ^ (dst.val - src.val)) * dilate d b (x src) := by ring
      _ = 2 ^ dst.val * dilate d b (x src) := by rw [hpow]
  · simp only [hge, ↓reduceIte]
    unfold dilateLane
    have hpow : 2 ^ src.val = 2 ^ dst.val * 2 ^ (src.val - dst.val) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ (src.val - dst.val) := Nat.two_pow_pos _
    rw [hpow, mul_assoc, Nat.mul_comm (2 ^ (src.val - dst.val)), ← mul_assoc,
      Nat.mul_div_cancel _ hpos]

/-- Exact lane correctness of `dilatedAddLaneWord` on a packed Morton word. -/
theorem dilatedAddLaneWord_packMorton (d b : ℕ) (dst src : Fin d)
    (isAdd : Bool) (x : Fin d → ℕ) :
    dilatedAddLaneWord d b dst src isAdd (packMortonNat d b x) =
      packMortonNat d b (Function.update x dst
        (if isAdd then (x dst + x src) % 2 ^ b
         else (x dst + 2 ^ b - x src % 2 ^ b) % 2 ^ b)) := by
  have hd : 1 ≤ d := Nat.lt_of_le_of_lt (Nat.zero_le dst.val) dst.isLt
  cases b with
  | zero =>
    simp [dilatedAddLaneWord, packMortonNat, dilateLane, laneMaskAt, compMaskAt, dilate, laneMask]
  | succ b =>
    set B := b + 1
    unfold dilatedAddLaneWord
    have hsrc : (if dst.val ≥ src.val then (packMortonNat d B x &&& laneMaskAt d B src.val) * 2 ^ (dst.val - src.val)
        else (packMortonNat d B x &&& laneMaskAt d B src.val) / 2 ^ (src.val - dst.val)) =
        dilateLane d B dst.val (x src) :=
      dilatedAddLaneWord_src_aligned dst src x
    dsimp only at hsrc ⊢
    rw [hsrc]
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [packMortonNat_and_laneMaskAt]
      set y := x src % 2 ^ B
      have hy_lt : y < 2 ^ B := Nat.mod_lt _ (Nat.two_pow_pos B)
      have hy_dil : dilateLane d B dst.val (x src) = dilateLane d B dst.val y := by
        unfold dilateLane
        rw [dilate_mod_two_pow]
      rw [hy_dil]
      have hsub_mask :
          ((dilateLane d B dst.val (x dst) + 2 ^ (d * B) - dilateLane d B dst.val y) &&&
              laneMaskAt d B dst.val) =
            dilateLane d B dst.val ((x dst + 2 ^ B - y) % 2 ^ B) := by
        by_cases hy0 : y = 0
        · have hdil0 : dilateLane d B dst.val y = 0 := by
            rw [hy0]
            have hdil0_n : ∀ n, dilate d n 0 = 0 := fun n => by
              induction n with
              | zero => rfl
              | succ m ihm => simp [dilate, ihm]
            simp [dilateLane, hdil0_n B]
          rw [hdil0, hy0, Nat.sub_zero, Nat.sub_zero]
          have hadd_zero : dilateLane d B dst.val (x dst) + 2 ^ (d * B) =
              dilateLane d B dst.val (x dst) + 2 ^ (d * B) * 1 := by ring
          rw [hadd_zero, and_add_two_pow_mul_left_of_lt (laneMaskAt_lt_two_pow dst.isLt B)]
          have hand_self : dilateLane d B dst.val (x dst) &&& laneMaskAt d B dst.val =
              dilateLane d B dst.val (x dst) := by
            rw [← packMortonNat_and_laneMaskAt, Nat.and_assoc, Nat.and_self,
                packMortonNat_and_laneMaskAt]
          rw [hand_self]
          unfold dilateLane
          rw [← dilate_mod_two_pow d B (x dst), ← Nat.add_mod_right (x dst) (2 ^ B),
              dilate_mod_two_pow]
        · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
          set y' := 2 ^ B - 1 - y
          have hcomp_sum : dilate d B y + dilate d B y' = dilate d B (2 ^ B - 1) :=
            dilate_complement_sum d hd B y hy_lt
          have hcomp_full := comp_mask_add_dilate_all_ones d hd B
          have h2db_eq : dilate d B y + compMask d B + dilate d B y' + 1 = 2 ^ (d * B) := by
            have h1 : 1 ≤ 2 ^ (d * B) := Nat.pow_pos (by omega : 0 < 2)
            have hsum_all : dilate d B y + compMask d B + dilate d B y' = 2 ^ (d * B) - 1 := by
              linarith [hcomp_sum, hcomp_full]
            omega
          have h2dst_pos : 1 ≤ 2 ^ dst.val := Nat.pow_pos (by omega : 0 < 2)
          have hy_lt_2db : dilateLane d B dst.val y < 2 ^ (d * B) :=
            dilateLane_lt_two_pow dst.isLt
          have h2db_pos : 1 ≤ 2 ^ (d * B) := Nat.pow_pos (by omega : 0 < 2)
          have hadd_eq :
              (dilateLane d B dst.val (x dst) + 2 ^ (d * B) - dilateLane d B dst.val y) +
                  2 ^ (d * B) * (2 ^ dst.val - 1) =
                2 ^ dst.val * (dilate d B (x dst) + compMask d B + dilate d B y' + 1) := by
            have hmul_sub : 2 ^ (d * B) * (2 ^ dst.val - 1) =
                2 ^ (d * B) * 2 ^ dst.val - 2 ^ (d * B) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            have hle1 : 2 ^ (d * B) ≤ 2 ^ dst.val * 2 ^ (d * B) :=
              Nat.le_mul_of_pos_left _ h2dst_pos
            have hmul_2db : 2 ^ dst.val * dilate d B y +
                2 ^ dst.val * (compMask d B + dilate d B y' + 1) =
                2 ^ dst.val * 2 ^ (d * B) := by
              rw [← Nat.mul_add]
              congr 1
              linarith [h2db_eq]
            have hcomm : 2 ^ (d * B) * 2 ^ dst.val = 2 ^ dst.val * 2 ^ (d * B) := mul_comm _ _
            have hle_y : 2 ^ dst.val * dilate d B y ≤ 2 ^ dst.val * 2 ^ (d * B) :=
              le_trans (le_of_lt hy_lt_2db) hle1
            calc (dilateLane d B dst.val (x dst) + 2 ^ (d * B) - dilateLane d B dst.val y) +
                    2 ^ (d * B) * (2 ^ dst.val - 1)
                = (2 ^ dst.val * dilate d B (x dst) + 2 ^ (d * B) - 2 ^ dst.val * dilate d B y) +
                    (2 ^ dst.val * 2 ^ (d * B) - 2 ^ (d * B)) := by
                  rw [hmul_sub, hcomm]; rfl
              _ = 2 ^ dst.val * dilate d B (x dst) +
                    (2 ^ dst.val * 2 ^ (d * B) - 2 ^ dst.val * dilate d B y) := by
                  have hy_le' : 2 ^ dst.val * dilate d B y < 2 ^ (d * B) := hy_lt_2db
                  omega
              _ = 2 ^ dst.val * dilate d B (x dst) +
                    2 ^ dst.val * (compMask d B + dilate d B y' + 1) := by
                  congr 1; omega
              _ = 2 ^ dst.val * (dilate d B (x dst) + compMask d B + dilate d B y' + 1) := by
                  rw [← Nat.mul_add]; congr 1; omega
          rw [← and_add_two_pow_mul_left_of_lt (laneMaskAt_lt_two_pow dst.isLt B), hadd_eq]
          rw [show laneMaskAt d B dst.val = 0 + 2 ^ dst.val * laneMask d B by simp [laneMaskAt],
              show 2 ^ dst.val * (dilate d B (x dst) + compMask d B + dilate d B y' + 1) =
                0 + 2 ^ dst.val * (dilate d B (x dst) + compMask d B + dilate d B y' + 1) by ring,
              and_add_two_pow_mul h2dst_pos h2dst_pos, Nat.and_zero, zero_add,
              dilated_add_carry d hd B (x dst) y' 1 (by omega)]
          have harg : x dst + y' + 1 = x dst + 2 ^ B - y := by
            dsimp [y']; omega
          rw [harg]
          unfold dilateLane
          rw [← dilate_mod_two_pow d B (x dst + 2 ^ B - y)]
      rw [hsub_mask, packMortonNat_update_eq_or]
    · simp only [↓reduceIte]
      rw [packMortonNat_or_compMaskAt_add]
      have hassoc : dilateLane d B dst.val (x dst) + compMaskAt d B dst.val +
          dilateLane d B dst.val (x src) =
          (dilateLane d B dst.val (x dst) + dilateLane d B dst.val (x src)) +
            compMaskAt d B dst.val := by omega
      rw [hassoc, compMaskAt_add_and_laneMaskAt dst.isLt]
      have hsum : (dilateLane d B dst.val (x dst) + dilateLane d B dst.val (x src)) +
          laneCompMaskAt d B dst.val =
          dilateLane d B dst.val (x dst) + laneCompMaskAt d B dst.val +
            dilateLane d B dst.val (x src) := by omega
      rw [hsum, dilated_lane_add d hd B dst.val (x dst) (x src)]
      have hmod_dil : dilateLane d B dst.val (x dst + x src) =
          dilateLane d B dst.val ((x dst + x src) % 2 ^ B) := by
        unfold dilateLane
        rw [dilate_mod_two_pow]
      rw [hmod_dil, packMortonNat_update_eq_or]

private lemma laneMask_mod_two_pow {d : ℕ} (hd : 1 ≤ d) :
    ∀ {k b : ℕ}, k ≤ b → laneMask d b % 2 ^ (d * k) = laneMask d k
  | 0, _, _ => by simp [laneMask, Nat.mod_one]
  | k + 1, b + 1, hkb => by
      have hk_le : k ≤ b := Nat.le_of_succ_le_succ hkb
      have hpow : 2 ^ (d * (k + 1)) = 2 ^ d * 2 ^ (d * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (d * k))]
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      dsimp [laneMask]
      rw [hpow, add_comm 1 (2 ^ d * laneMask d b),
          ← Nat.div_add_mod (laneMask d b) (2 ^ (d * k)),
          laneMask_mod_two_pow hd hk_le]
      have hsplit : 2 ^ d * (2 ^ (d * k) * (laneMask d b / 2 ^ (d * k)) + laneMask d k) + 1 =
          (2 ^ d * 2 ^ (d * k)) * (laneMask d b / 2 ^ (d * k)) + (1 + 2 ^ d * laneMask d k) := by
        ring
      have hlt : 1 + 2 ^ d * laneMask d k < 2 ^ d * 2 ^ (d * k) := by
        have hlt0 := lane_mask_lt_two_pow d hd k
        have h2dk : 1 ≤ 2 ^ (d * k) := Nat.pow_pos (by omega : 0 < 2)
        have hle1 : 2 ^ d * laneMask d k ≤ 2 ^ d * (2 ^ (d * k) - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hsub : 2 ^ d * (2 ^ (d * k) - 1) = 2 ^ d * 2 ^ (d * k) - 2 ^ d := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hle2 : 2 ^ d ≤ 2 ^ d * 2 ^ (d * k) := Nat.le_mul_of_pos_right _ h2dk
        omega
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  | k + 1, 0, hkb => by omega

private lemma laneMaskAt_mod_two_pow {d r k b : ℕ} (hr : r < d) (hkb : k ≤ b) :
    laneMaskAt d b r % 2 ^ (d * k) = laneMaskAt d k r := by
  rw [mod_two_pow_eq_and_sub_one]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, testBit_laneMaskAt hr, testBit_laneMaskAt hr]
  by_cases hj : j < d * k
  · have hjb : j < d * b := lt_of_lt_of_le hj (Nat.mul_le_mul_left d hkb)
    simp [hj, hjb]
  · simp [hj]

private lemma compMaskAt_mod_two_pow {d r k b : ℕ} (hr : r < d) (hkb : k ≤ b) :
    compMaskAt d b r % 2 ^ (d * k) = compMaskAt d k r := by
  rw [mod_two_pow_eq_and_sub_one]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, testBit_compMaskAt hr, testBit_compMaskAt hr]
  by_cases hj : j < d * k
  · have hjb : j < d * b := lt_of_lt_of_le hj (Nat.mul_le_mul_left d hkb)
    simp [hj, hjb]
  · simp [hj]

private lemma mod_two_pow_or (N a b : ℕ) :
    (a ||| b) % 2 ^ N = (a % 2 ^ N) ||| (b % 2 ^ N) := by
  rw [mod_two_pow_eq_and_sub_one, mod_two_pow_eq_and_sub_one, mod_two_pow_eq_and_sub_one]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  cases decide (j < N) <;> cases a.testBit j <;> cases b.testBit j <;> rfl

private lemma mod_two_pow_and (N a b : ℕ) :
    (a &&& b) % 2 ^ N = (a % 2 ^ N) &&& (b % 2 ^ N) := by
  rw [mod_two_pow_eq_and_sub_one, mod_two_pow_eq_and_sub_one, mod_two_pow_eq_and_sub_one]
  apply Nat.eq_of_testBit_eq
  intro j
  simp [Nat.testBit_and, Bool.and_left_comm, Bool.and_assoc]

private lemma and_lt_two_pow_mod_cancel {N X mask : ℕ} (hm : mask < 2 ^ N) :
    (X % 2 ^ N) &&& mask = X &&& mask := by
  have hsplit := Nat.div_add_mod X (2 ^ N)
  conv_rhs => rw [← hsplit, add_comm]
  rw [and_add_two_pow_mul_left_of_lt hm]

/-- 2-adic prefix-truncation compatibility of `hopPlusWord` at every bit-depth `k ≤ b`. -/
theorem hopPlusWord_prefix_compat (d b k : ℕ) (hkb : k ≤ b) (r : Fin d) (w : ℕ) :
    (hopPlusWord d b r w) % 2 ^ (d * k) = hopPlusWord d k r (w % 2 ^ (d * k)) := by
  cases k with
  | zero =>
    simp [hopPlusWord, laneMaskAt, compMaskAt, laneMask, Nat.mod_one]
  | succ k =>
    set K := k + 1
    unfold hopPlusWord
    rw [mod_two_pow_or, mod_two_pow_and, mod_two_pow_and,
        laneMaskAt_mod_two_pow r.isLt hkb, compMaskAt_mod_two_pow r.isLt hkb]
    have hfirst :
        (((w ||| compMaskAt d b r.val) + 2 ^ r.val) % 2 ^ (d * K)) &&& laneMaskAt d K r.val =
          (((w % 2 ^ (d * K) ||| compMaskAt d K r.val) + 2 ^ r.val)) &&& laneMaskAt d K r.val := by
      have hmod_add :
          ((w ||| compMaskAt d b r.val) + 2 ^ r.val) % 2 ^ (d * K) =
            ((w % 2 ^ (d * K) ||| compMaskAt d K r.val) + 2 ^ r.val) % 2 ^ (d * K) := by
        rw [Nat.add_mod, mod_two_pow_or, compMaskAt_mod_two_pow r.isLt hkb]
        conv_rhs =>
          rw [Nat.add_mod, mod_two_pow_or, Nat.mod_mod_of_dvd _ (dvd_refl _),
              Nat.mod_eq_of_lt (compMaskAt_lt_two_pow d K r.val)]
      rw [hmod_add, and_lt_two_pow_mod_cancel (laneMaskAt_lt_two_pow r.isLt K)]
    rw [hfirst]

/-- 2-adic prefix-truncation compatibility of `hopMinusWord` at every bit-depth `k ≤ b`. -/
theorem hopMinusWord_prefix_compat (d b k : ℕ) (hkb : k ≤ b) (r : Fin d) (w : ℕ) :
    (hopMinusWord d b r w) % 2 ^ (d * k) = hopMinusWord d k r (w % 2 ^ (d * k)) := by
  cases k with
  | zero =>
    simp [hopMinusWord, laneMaskAt, compMaskAt, laneMask, Nat.mod_one]
  | succ k =>
    set K := k + 1
    unfold hopMinusWord
    rw [mod_two_pow_or, mod_two_pow_and, mod_two_pow_and,
        laneMaskAt_mod_two_pow r.isLt hkb, compMaskAt_mod_two_pow r.isLt hkb]
    have hrdk : r.val < d * K := lt_of_lt_of_le r.isLt (Nat.le_mul_of_pos_right d (Nat.succ_pos k))
    have h2r_le : 2 ^ r.val ≤ 2 ^ (d * K) := Nat.pow_le_pow_right (by omega) hrdk.le
    have hpow_b : 2 ^ (d * b) = 2 ^ (d * K) * 2 ^ (d * (b - K)) := by
      rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hkb]
    have hrem_pos : 1 ≤ 2 ^ (d * (b - K)) := Nat.pow_pos (by omega : 0 < 2)
    set a := w &&& laneMaskAt d b r.val
    have ha_mod : a % 2 ^ (d * K) = (w % 2 ^ (d * K)) &&& laneMaskAt d K r.val := by
      dsimp [a]
      rw [mod_two_pow_and, laneMaskAt_mod_two_pow r.isLt hkb,
          and_lt_two_pow_mod_cancel (laneMaskAt_lt_two_pow r.isLt K)]
    have hsplit_sub : a + 2 ^ (d * b) - 2 ^ r.val =
        ((a % 2 ^ (d * K)) + 2 ^ (d * K) - 2 ^ r.val) +
          2 ^ (d * K) * (a / 2 ^ (d * K) + (2 ^ (d * (b - K)) - 1)) := by
      have ha_split : a = (a % 2 ^ (d * K)) + 2 ^ (d * K) * (a / 2 ^ (d * K)) :=
        (Nat.mod_add_div a (2 ^ (d * K))).symm
      have hmul_sub : 2 ^ (d * K) * (2 ^ (d * (b - K)) - 1) =
          2 ^ (d * b) - 2 ^ (d * K) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow_b]
      have h2dk_le : 2 ^ (d * K) ≤ 2 ^ (d * b) := by
        rw [hpow_b]; exact Nat.le_mul_of_pos_right _ hrem_pos
      calc a + 2 ^ (d * b) - 2 ^ r.val
          = ((a % 2 ^ (d * K)) + 2 ^ (d * K) * (a / 2 ^ (d * K))) + 2 ^ (d * b) - 2 ^ r.val := by
            conv_lhs => rw [ha_split]
        _ = ((a % 2 ^ (d * K)) + 2 ^ (d * K) - 2 ^ r.val) +
              (2 ^ (d * K) * (a / 2 ^ (d * K)) + (2 ^ (d * b) - 2 ^ (d * K))) := by omega
        _ = ((a % 2 ^ (d * K)) + 2 ^ (d * K) - 2 ^ r.val) +
              2 ^ (d * K) * (a / 2 ^ (d * K) + (2 ^ (d * (b - K)) - 1)) := by
            rw [Nat.mul_add (2 ^ (d * K)), hmul_sub]
    have hfirst :
        ((a + 2 ^ (d * b) - 2 ^ r.val) % 2 ^ (d * K)) &&& laneMaskAt d K r.val =
          ((w % 2 ^ (d * K) &&& laneMaskAt d K r.val) + 2 ^ (d * K) - 2 ^ r.val) &&&
            laneMaskAt d K r.val := by
      rw [and_lt_two_pow_mod_cancel (laneMaskAt_lt_two_pow r.isLt K), hsplit_sub,
          and_add_two_pow_mul_left_of_lt (laneMaskAt_lt_two_pow r.isLt K), ha_mod]
    rw [hfirst, and_lt_two_pow_mod_cancel (compMaskAt_lt_two_pow d K r.val)]

private lemma laneMaskAt_div_two_pow {d s k b : ℕ} (hs : s < d) (hkb : k ≤ b) :
    laneMaskAt d b s / 2 ^ (d * k) = laneMaskAt d (b - k) s := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_div_two_pow, testBit_laneMaskAt hs, testBit_laneMaskAt hs]
  have hlt_iff : j + d * k < d * b ↔ j < d * (b - k) := by
    have : d * b = d * (b - k) + d * k := by rw [← Nat.mul_add, Nat.sub_add_cancel hkb]
    omega
  have hmod_eq : (j + d * k) % d = j % d := by
    rw [Nat.add_mul_mod_self_left]
  simp only [hlt_iff, hmod_eq]

private lemma laneMaskAt_split {d s k b : ℕ} (hs : s < d) (hkb : k ≤ b) :
    laneMaskAt d b s = laneMaskAt d k s + 2 ^ (d * k) * laneMaskAt d (b - k) s := by
  have hdiv := Nat.div_add_mod (laneMaskAt d b s) (2 ^ (d * k))
  rw [laneMaskAt_div_two_pow hs hkb, laneMaskAt_mod_two_pow hs hkb] at hdiv
  omega

private lemma and_two_pow_mul_dvd {r X Y : ℕ} : 2 ^ r ∣ (X &&& (2 ^ r * Y)) := by
  have h2r : 0 < 2 ^ r := Nat.two_pow_pos r
  rw [show X &&& (2 ^ r * Y) = (X % 2 ^ r + 2 ^ r * (X / 2 ^ r)) &&& (0 + 2 ^ r * Y) by
    rw [Nat.mod_add_div, zero_add]]
  rw [and_add_two_pow_mul (Nat.mod_lt X h2r) h2r, Nat.and_zero, zero_add]
  exact dvd_mul_right _ _

/-- 2-adic prefix-truncation compatibility of `dilatedAddLaneWord` at every bit-depth `k ≤ b`. -/
theorem dilatedAddLaneWord_prefix_compat (d b k : ℕ) (hkb : k ≤ b)
    (dst src : Fin d) (isAdd : Bool) (w : ℕ) :
    (dilatedAddLaneWord d b dst src isAdd w) % 2 ^ (d * k) =
      dilatedAddLaneWord d k dst src isAdd (w % 2 ^ (d * k)) := by
  cases k with
  | zero =>
    simp [dilatedAddLaneWord, laneMaskAt, compMaskAt, laneMask, Nat.mod_one]
  | succ k =>
    set K := k + 1
    unfold dilatedAddLaneWord
    dsimp only
    set w_lo := w % 2 ^ (d * K)
    set src_b := w &&& laneMaskAt d b src.val
    set src_K := w_lo &&& laneMaskAt d K src.val
    have hsrc_mod : src_b % 2 ^ (d * K) = src_K := by
      dsimp [src_b, src_K, w_lo]
      rw [mod_two_pow_and, laneMaskAt_mod_two_pow src.isLt hkb,
          and_lt_two_pow_mod_cancel (laneMaskAt_lt_two_pow src.isLt K)]
    have haligned_split : ∃ q : ℕ,
        (if dst.val ≥ src.val then src_b * 2 ^ (dst.val - src.val)
         else src_b / 2 ^ (src.val - dst.val)) =
        (if dst.val ≥ src.val then src_K * 2 ^ (dst.val - src.val)
         else src_K / 2 ^ (src.val - dst.val)) + 2 ^ (d * K) * q := by
      by_cases hge : dst.val ≥ src.val
      · simp only [hge, ↓reduceIte]
        refine ⟨(src_b / 2 ^ (d * K)) * 2 ^ (dst.val - src.val), ?_⟩
        have hsp : src_b = src_K + 2 ^ (d * K) * (src_b / 2 ^ (d * K)) := by
          rw [← hsrc_mod]; exact (Nat.mod_add_div src_b (2 ^ (d * K))).symm
        conv_lhs => rw [hsp]
        ring
      · simp only [hge, ↓reduceIte]
        have hdiv_src : src_b / 2 ^ (d * K) = (w / 2 ^ (d * K)) &&& laneMaskAt d (b - K) src.val := by
          dsimp [src_b]
          have hsp : w = w % 2 ^ (d * K) + 2 ^ (d * K) * (w / 2 ^ (d * K)) :=
            (Nat.mod_add_div w (2 ^ (d * K))).symm
          have hmask_sp := laneMaskAt_split src.isLt hkb
          have hlt_w : w % 2 ^ (d * K) < 2 ^ (d * K) := Nat.mod_lt w (Nat.two_pow_pos (d * K))
          have hlt_m : laneMaskAt d K src.val < 2 ^ (d * K) := laneMaskAt_lt_two_pow src.isLt K
          have hand_sp : w &&& laneMaskAt d b src.val =
              (w % 2 ^ (d * K) &&& laneMaskAt d K src.val) +
                2 ^ (d * K) * ((w / 2 ^ (d * K)) &&& laneMaskAt d (b - K) src.val) := by
            conv_lhs => rw [hsp, hmask_sp]
            exact and_add_two_pow_mul hlt_w hlt_m
          rw [hand_sp, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (d * K)),
              Nat.div_eq_of_lt (lt_of_le_of_lt Nat.and_le_right hlt_m), zero_add]
        have hdvd : 2 ^ src.val ∣ (src_b / 2 ^ (d * K)) := by
          rw [hdiv_src]
          exact and_two_pow_mul_dvd
        rcases hdvd with ⟨q0, hq0⟩
        have hsp : src_b = src_K + 2 ^ (d * K) * (2 ^ src.val * q0) := by
          rw [← hsrc_mod, ← hq0]
          exact (Nat.mod_add_div src_b (2 ^ (d * K))).symm
        have hpow_src : 2 ^ src.val = 2 ^ dst.val * 2 ^ (src.val - dst.val) := by
          rw [← Nat.pow_add]; congr 1; omega
        refine ⟨2 ^ dst.val * q0, ?_⟩
        rw [hsp, hpow_src]
        have hre : src_K + 2 ^ (d * K) * (2 ^ dst.val * 2 ^ (src.val - dst.val) * q0) =
            src_K + 2 ^ (src.val - dst.val) * (2 ^ (d * K) * (2 ^ dst.val * q0)) := by ring
        rw [hre, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (src.val - dst.val))]
    rcases haligned_split with ⟨q, hq⟩
    have haligned_K_lt :
        (if dst.val ≥ src.val then src_K * 2 ^ (dst.val - src.val)
         else src_K / 2 ^ (src.val - dst.val)) < 2 ^ (d * K) := by
      have hsrc_K_le : src_K ≤ laneMaskAt d K src.val := Nat.and_le_right
      by_cases hge : dst.val ≥ src.val
      · simp only [hge, ↓reduceIte]
        have hle : src_K * 2 ^ (dst.val - src.val) ≤ laneMaskAt d K dst.val := by
          have hmul : laneMaskAt d K src.val * 2 ^ (dst.val - src.val) = laneMaskAt d K dst.val := by
            unfold laneMaskAt
            have hpow : 2 ^ src.val * 2 ^ (dst.val - src.val) = 2 ^ dst.val := by
              rw [← Nat.pow_add]; congr 1; omega
            calc 2 ^ src.val * laneMask d K * 2 ^ (dst.val - src.val)
                = (2 ^ src.val * 2 ^ (dst.val - src.val)) * laneMask d K := by ring
              _ = 2 ^ dst.val * laneMask d K := by rw [hpow]
          calc src_K * 2 ^ (dst.val - src.val)
              ≤ laneMaskAt d K src.val * 2 ^ (dst.val - src.val) :=
                Nat.mul_le_mul_right _ hsrc_K_le
            _ = laneMaskAt d K dst.val := hmul
        exact lt_of_le_of_lt hle (laneMaskAt_lt_two_pow dst.isLt K)
      · simp only [hge, ↓reduceIte]
        have hlt : src_K < 2 ^ (d * K) :=
          lt_of_le_of_lt hsrc_K_le (laneMaskAt_lt_two_pow src.isLt K)
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    rw [hq, mod_two_pow_or, mod_two_pow_and, compMaskAt_mod_two_pow dst.isLt hkb,
        and_lt_two_pow_mod_cancel (compMaskAt_lt_two_pow d K dst.val)]
    congr 1
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mod_two_pow_and, laneMaskAt_mod_two_pow dst.isLt hkb,
          and_lt_two_pow_mod_cancel (laneMaskAt_lt_two_pow dst.isLt K)]
      set a := w &&& laneMaskAt d b dst.val
      set a_lo := w_lo &&& laneMaskAt d K dst.val
      set s_lo := if dst.val ≥ src.val then src_K * 2 ^ (dst.val - src.val)
                  else src_K / 2 ^ (src.val - dst.val)
      have ha_mod : a % 2 ^ (d * K) = a_lo := by
        dsimp [a, a_lo, w_lo]
        rw [mod_two_pow_and, laneMaskAt_mod_two_pow dst.isLt hkb,
            and_lt_two_pow_mod_cancel (laneMaskAt_lt_two_pow dst.isLt K)]
      have hpow_b : 2 ^ (d * b) = 2 ^ (d * K) * 2 ^ (d * (b - K)) := by
        rw [← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hkb]
      have hrem_pos : 1 ≤ 2 ^ (d * (b - K)) := Nat.pow_pos (by omega : 0 < 2)
      -- Note `q ≤ 2^(d*(b-K)) - 1`
      have haligned_b_lt : s_lo + 2 ^ (d * K) * q < 2 ^ (d * b) := by
        rw [← hq]
        by_cases hge : dst.val ≥ src.val
        · simp only [hge, ↓reduceIte]
          have hle : src_b * 2 ^ (dst.val - src.val) ≤ laneMaskAt d b dst.val := by
            have hmul : laneMaskAt d b src.val * 2 ^ (dst.val - src.val) = laneMaskAt d b dst.val := by
              unfold laneMaskAt
              have hpow : 2 ^ src.val * 2 ^ (dst.val - src.val) = 2 ^ dst.val := by
                rw [← Nat.pow_add]; congr 1; omega
              calc 2 ^ src.val * laneMask d b * 2 ^ (dst.val - src.val)
                  = (2 ^ src.val * 2 ^ (dst.val - src.val)) * laneMask d b := by ring
                _ = 2 ^ dst.val * laneMask d b := by rw [hpow]
            calc src_b * 2 ^ (dst.val - src.val)
                ≤ laneMaskAt d b src.val * 2 ^ (dst.val - src.val) :=
                  Nat.mul_le_mul_right _ Nat.and_le_right
              _ = laneMaskAt d b dst.val := hmul
          exact lt_of_le_of_lt hle (laneMaskAt_lt_two_pow dst.isLt b)
        · simp only [hge, ↓reduceIte]
          have hlt : src_b < 2 ^ (d * b) :=
            lt_of_le_of_lt Nat.and_le_right (laneMaskAt_lt_two_pow src.isLt b)
          exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt
      have hq_le : q ≤ 2 ^ (d * (b - K)) - 1 := by
        have hlt1 : 2 ^ (d * K) * q < 2 ^ (d * K) * 2 ^ (d * (b - K)) := by
          rw [← hpow_b]; omega
        have hlt2 : q < 2 ^ (d * (b - K)) := Nat.lt_of_mul_lt_mul_left hlt1
        omega
      have hsplit_sub : a + 2 ^ (d * b) - (s_lo + 2 ^ (d * K) * q) =
          (a_lo + 2 ^ (d * K) - s_lo) +
            2 ^ (d * K) * (a / 2 ^ (d * K) + (2 ^ (d * (b - K)) - 1 - q)) := by
        have ha_sp : a = a_lo + 2 ^ (d * K) * (a / 2 ^ (d * K)) := by
          rw [← ha_mod]; exact (Nat.mod_add_div a (2 ^ (d * K))).symm
        have hmul_sub : 2 ^ (d * K) * (2 ^ (d * (b - K)) - 1 - q) =
            2 ^ (d * b) - 2 ^ (d * K) - 2 ^ (d * K) * q := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow_b]
        have hle1 : 2 ^ (d * K) + 2 ^ (d * K) * q ≤ 2 ^ (d * b) := by
          have h1 : 1 + q ≤ 2 ^ (d * (b - K)) := by omega
          calc 2 ^ (d * K) + 2 ^ (d * K) * q
              = 2 ^ (d * K) * (1 + q) := by ring
            _ ≤ 2 ^ (d * K) * 2 ^ (d * (b - K)) := Nat.mul_le_mul_left _ h1
            _ = 2 ^ (d * b) := hpow_b.symm
        calc a + 2 ^ (d * b) - (s_lo + 2 ^ (d * K) * q)
            = (a_lo + 2 ^ (d * K) * (a / 2 ^ (d * K))) + 2 ^ (d * b) - (s_lo + 2 ^ (d * K) * q) := by
              conv_lhs => rw [ha_sp]
          _ = (a_lo + 2 ^ (d * K) - s_lo) +
                (2 ^ (d * K) * (a / 2 ^ (d * K)) + (2 ^ (d * b) - 2 ^ (d * K) - 2 ^ (d * K) * q)) := by
              omega
          _ = (a_lo + 2 ^ (d * K) - s_lo) +
                2 ^ (d * K) * (a / 2 ^ (d * K) + (2 ^ (d * (b - K)) - 1 - q)) := by
              rw [Nat.mul_add (2 ^ (d * K)), hmul_sub]
      rw [hsplit_sub, and_add_two_pow_mul_left_of_lt (laneMaskAt_lt_two_pow dst.isLt K)]
    · simp only [↓reduceIte]
      rw [mod_two_pow_and, laneMaskAt_mod_two_pow dst.isLt hkb]
      set s_lo := if dst.val ≥ src.val then src_K * 2 ^ (dst.val - src.val)
                  else src_K / 2 ^ (src.val - dst.val)
      have hmod_add :
          ((w ||| compMaskAt d b dst.val) + (s_lo + 2 ^ (d * K) * q)) % 2 ^ (d * K) =
            ((w_lo ||| compMaskAt d K dst.val) + s_lo) % 2 ^ (d * K) := by
        rw [Nat.add_mod, mod_two_pow_or, compMaskAt_mod_two_pow dst.isLt hkb]
        have hqmod : (s_lo + 2 ^ (d * K) * q) % 2 ^ (d * K) = s_lo % 2 ^ (d * K) := by
          rw [add_comm, Nat.mul_add_mod]
        rw [hqmod]
        conv_rhs =>
          rw [Nat.add_mod, mod_two_pow_or, Nat.mod_mod_of_dvd _ (dvd_refl _),
              Nat.mod_eq_of_lt (compMaskAt_lt_two_pow d K dst.val)]
      rw [hmod_add, and_lt_two_pow_mod_cancel (laneMaskAt_lt_two_pow dst.isLt K)]

/-- Continuous `2`-adic (`PadicInt 2`) forward hop `x_r ↦ x_r + 1`. -/
noncomputable def padicHopPlus (d : ℕ) (r : Fin d) (x : Fin d → PadicInt 2) : Fin d → PadicInt 2 :=
  Function.update x r (x r + 1)

/-- Continuous `2`-adic (`PadicInt 2`) backward hop `x_r ↦ x_r - 1`. -/
noncomputable def padicHopMinus (d : ℕ) (r : Fin d) (x : Fin d → PadicInt 2) : Fin d → PadicInt 2 :=
  Function.update x r (x r - 1)

/-- Continuous `2`-adic (`PadicInt 2`) lane add/subtract `x_dst ↦ x_dst ± x_src`. -/
noncomputable def padicDilatedAddLane (d : ℕ) (dst src : Fin d) (isAdd : Bool)
    (x : Fin d → PadicInt 2) : Fin d → PadicInt 2 :=
  Function.update x dst (if isAdd then x dst + x src else x dst - x src)

theorem padicHopPlus_continuous (d : ℕ) (r : Fin d) : Continuous (padicHopPlus d r) := by
  unfold padicHopPlus
  refine continuous_pi fun i => ?_
  by_cases hi : i = r
  · subst hi
    simp only [Function.update_self]
    exact (continuous_apply i).add continuous_const
  · simp only [Function.update_of_ne hi]
    exact continuous_apply i

theorem padicHopMinus_continuous (d : ℕ) (r : Fin d) : Continuous (padicHopMinus d r) := by
  unfold padicHopMinus
  refine continuous_pi fun i => ?_
  by_cases hi : i = r
  · subst hi
    simp only [Function.update_self]
    exact (continuous_apply i).sub continuous_const
  · simp only [Function.update_of_ne hi]
    exact continuous_apply i

theorem padicDilatedAddLane_continuous (d : ℕ) (dst src : Fin d) (isAdd : Bool) :
    Continuous (padicDilatedAddLane d dst src isAdd) := by
  unfold padicDilatedAddLane
  refine continuous_pi fun i => ?_
  by_cases hi : i = dst
  · subst hi
    simp only [Function.update_self]
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (continuous_apply i).sub (continuous_apply src)
    · simp only [↓reduceIte]
      exact (continuous_apply i).add (continuous_apply src)
  · simp only [Function.update_of_ne hi]
    exact continuous_apply i

/-- Finite-depth `ZMod (2 ^ b)` compatibility between `hopPlusWord` and `padicHopPlus`. -/
theorem hopPlusWord_padic_toZModPow_compat (d b : ℕ) (r : Fin d) (x : Fin d → PadicInt 2) :
    hopPlusWord d b r (packMortonNat d b (fun i => (PadicInt.toZModPow b (x i)).val)) =
      packMortonNat d b (fun i => (PadicInt.toZModPow b (padicHopPlus d r x i)).val) := by
  rw [hopPlusWord_packMorton]
  congr 1
  funext i
  by_cases hi : i = r
  · subst hi
    simp only [Function.update_self, padicHopPlus, map_add, map_one]
    have hcast : PadicInt.toZModPow b (x i) + 1 =
        (((PadicInt.toZModPow b (x i)).val + 1 : ℕ) : ZMod (2 ^ b)) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast]
  · simp [Function.update_of_ne hi, padicHopPlus]

/-- Finite-depth `ZMod (2 ^ b)` compatibility between `hopMinusWord` and `padicHopMinus`. -/
theorem hopMinusWord_padic_toZModPow_compat (d b : ℕ) (r : Fin d) (x : Fin d → PadicInt 2) :
    hopMinusWord d b r (packMortonNat d b (fun i => (PadicInt.toZModPow b (x i)).val)) =
      packMortonNat d b (fun i => (PadicInt.toZModPow b (padicHopMinus d r x i)).val) := by
  rw [hopMinusWord_packMorton]
  congr 1
  funext i
  by_cases hi : i = r
  · subst hi
    simp only [Function.update_self, padicHopMinus, map_sub, map_one]
    have h2b : 1 ≤ 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
    have hcast : PadicInt.toZModPow b (x i) - 1 =
        (((PadicInt.toZModPow b (x i)).val + 2 ^ b - 1 : ℕ) : ZMod (2 ^ b)) := by
      conv_rhs => rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val,
          ZMod.natCast_self, add_zero, Nat.cast_one]
    rw [hcast, ZMod.val_natCast]
  · simp [Function.update_of_ne hi, padicHopMinus]

/-- Finite-depth `ZMod (2 ^ b)` compatibility between `dilatedAddLaneWord` and `padicDilatedAddLane`. -/
theorem dilatedAddLaneWord_padic_toZModPow_compat (d b : ℕ) (dst src : Fin d)
    (isAdd : Bool) (x : Fin d → PadicInt 2) :
    dilatedAddLaneWord d b dst src isAdd
        (packMortonNat d b (fun i => (PadicInt.toZModPow b (x i)).val)) =
      packMortonNat d b
        (fun i => (PadicInt.toZModPow b (padicDilatedAddLane d dst src isAdd x i)).val) := by
  rw [dilatedAddLaneWord_packMorton d b dst src isAdd]
  congr 1
  funext i
  by_cases hi : i = dst
  · subst hi
    simp only [Function.update_self, padicDilatedAddLane]
    cases isAdd
    · simp only [Bool.false_eq_true, ↓reduceIte, map_sub]
      have hlt : (PadicInt.toZModPow b (x src)).val < 2 ^ b := ZMod.val_lt _
      have hmod : (PadicInt.toZModPow b (x src)).val % 2 ^ b =
          (PadicInt.toZModPow b (x src)).val := Nat.mod_eq_of_lt hlt
      rw [hmod]
      have hcast : PadicInt.toZModPow b (x i) - PadicInt.toZModPow b (x src) =
          (((PadicInt.toZModPow b (x i)).val + 2 ^ b -
            (PadicInt.toZModPow b (x src)).val : ℕ) : ZMod (2 ^ b)) := by
        conv_rhs => rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val,
            ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast]
    · simp only [↓reduceIte, map_add]
      have hcast : PadicInt.toZModPow b (x i) + PadicInt.toZModPow b (x src) =
          (((PadicInt.toZModPow b (x i)).val + (PadicInt.toZModPow b (x src)).val : ℕ) :
            ZMod (2 ^ b)) := by
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast]
  · simp [Function.update_of_ne hi, padicDilatedAddLane]

end MultiLaneDilatedWordsAndPadicContinuity

section AxiomAudit

#print axioms carryCocycle_two_cocycle
#print axioms twoWaySplit_flip
#print axioms dilated_hop_forward
#print axioms dilate_mod_two_pow
#print axioms dilated_add_carry
#print axioms dilated_add
#print axioms cantorDeinterleaveHomeo
#print axioms cantorInterleaveHomeo
#print axioms twoWaySplitHomeo
#print axioms twoWaySplitDeinterleaveHomeo
#print axioms prefixLimit_cantorInterleave_compat
#print axioms hopPlusWord_packMorton
#print axioms hopMinusWord_packMorton
#print axioms dilatedAddLaneWord_packMorton
#print axioms hopPlusWord_prefix_compat
#print axioms hopMinusWord_prefix_compat
#print axioms dilatedAddLaneWord_prefix_compat
#print axioms padicHopPlus_continuous
#print axioms padicHopMinus_continuous
#print axioms padicDilatedAddLane_continuous
#print axioms hopPlusWord_padic_toZModPow_compat
#print axioms hopMinusWord_padic_toZModPow_compat
#print axioms dilatedAddLaneWord_padic_toZModPow_compat

end AxiomAudit

end MathArchetypes.CantorBitwordLattice
