/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.EquitablePairingCertificate
import InfoGeometry.Combinatorics.GolayLookup
import Mathlib.Tactic

/-!
# Golay-Protected Arbitrary Hamiltonian Powers and Real-Only Skew Evolution Generator

Combines `EquitablePairingCertificate` and systematic Golay syndrome decoding (`GolayLookup`):

1. `equitable_pow_singleton_entry`: under exact closure `H U = U B` and singleton cell
   `f w = f u → w = u`, `(H ^ k) v u = (B ^ k) (f v) (f u)` for every `k : ℕ`.
2. `readPower` & `recovered_power`: simultaneous radius-3 Golay decoding of corrupted source
   and target addresses `a, b` recovers `(H ^ k) v u` exactly from the reduced operator `B^k`.
3. `blockSkewGenerator`, `blockSkewGenerator_skew`, `blockSkewGenerator_ortho_vel`,
   `blockSkewGenerator_sq`: doubled real-only quantum generator `K = [[0, H], [-H, 0]]`
   is skew-symmetric, norm-preserving (`⟨Ψ, K Ψ⟩ = 0`), and satisfies `K^2 = diag(-H^2, -H^2)`.
-/

noncomputable section

namespace InfoGeometry.Nuclear.AdaptivePairingPower

open scoped BigOperators Matrix
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open InfoGeometry.Combinatorics.GolayLookup
open InfoGeometry.Nuclear.EquitablePairingCertificate

set_option autoImplicit false

section ProtectedPower

/-- Exact operator-power entry reduction from `H * liftMat f = liftMat f * B` when `u`
forms a singleton cell `{u}` of the equitable partition `f`. -/
theorem equitable_pow_singleton_entry {X C : Type*} [Fintype X] [DecidableEq X]
    [Fintype C] [DecidableEq C]
    (f : X → C) (H : Matrix X X ℝ) (B : Matrix C C ℝ)
    (heq : H * liftMat f = liftMat f * B)
    {u : X} (hu : ∀ w : X, f w = f u → w = u) (k : ℕ) (v : X) :
    (H ^ k) v u = (B ^ k) (f v) (f u) := by
  have hpow := equitable_pow f H B heq k
  have hentry := congrFun (congrFun hpow v) (f u)
  have hlhs : ((H ^ k) * liftMat f) v (f u) = (H ^ k) v u := by
    simp only [Matrix.mul_apply, liftMat]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hne
      have hfw : f w ≠ f u := fun h => hne (hu w h)
      simp [hfw]
    · simp
  have hrhs : (liftMat f * B ^ k) v (f u) = (B ^ k) (f v) (f u) := by
    simp only [Matrix.mul_apply, liftMat]
    rw [Finset.sum_eq_single (f v)]
    · simp
    · intro c _ hne
      simp [hne.symm]
    · simp
  rw [hlhs, hrhs] at hentry
  exact hentry

/-- Decode noisy source/target Golay words `(a, b)` and read `(B ^ k) (f v) (f u)` on the
reduced collective quotient. -/
def readPower {C : Type*} [Fintype C] [DecidableEq C] (f : Message → C) (B : Matrix C C ℝ)
    (k : ℕ) (a b : Word24) : Option ℝ :=
  (lookupDecode a).bind fun u => (lookupDecode b).map fun v => (B ^ k) (f v) (f u)

/-- Unified Golay + equitable-quotient recovery of arbitrary Hamiltonian power entries
`(H^k)_{vu}` across independent radius-3 corruptions of both addresses `a` and `b`. -/
theorem recovered_power {C : Type*} [Fintype C] [DecidableEq C]
    (f : Message → C) (H : Matrix Message Message ℝ) (B : Matrix C C ℝ)
    (heq : H * liftMat f = liftMat f * B)
    {u : Message} (hu : ∀ w : Message, f w = f u → w = u) (v : Message) (k : ℕ)
    {a b : Word24}
    (ha : hammingDist a (sysEncode u) ≤ 3) (hb : hammingDist b (sysEncode v) ≤ 3) :
    readPower f B k a b = some ((H ^ k) v u) := by
  have hda : lookupDecode a = some u := (lookupDecode_eq_some_iff a u).mpr ha
  have hdb : lookupDecode b = some v := (lookupDecode_eq_some_iff b v).mpr hb
  unfold readPower
  rw [hda, hdb]
  simp only [Option.bind_some, Option.map_some, Option.some.injEq]
  exact (equitable_pow_singleton_entry f H B heq hu k v).symm

end ProtectedPower

section RealSkewEvolution

/-- Real-only doubled generator `K = [[0, H], [-H, 0]]` preserving squared state norm. -/
def blockSkewGenerator {X : Type*} (H : Matrix X X ℝ) : Matrix (X ⊕ X) (X ⊕ X) ℝ :=
  Matrix.fromBlocks 0 H (-H) 0

theorem blockSkewGenerator_skew {X : Type*} (H : Matrix X X ℝ) (hH : Hᵀ = H) :
    (blockSkewGenerator H)ᵀ = -blockSkewGenerator H := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockSkewGenerator]
  · exact (congrFun (congrFun hH i) j : H j i = H i j)
  · exact (congrFun (congrFun hH i) j : H j i = H i j)

/-- Every real velocity vector `K Ψ` is orthogonal to `Ψ` (`⟨Ψ, K Ψ⟩ = 0`). -/
theorem blockSkewGenerator_ortho_vel {X : Type*} [Fintype X] (H : Matrix X X ℝ)
    (hH : Hᵀ = H) (Ψ : X ⊕ X → ℝ) :
    dotProduct Ψ ((blockSkewGenerator H).mulVec Ψ) = 0 := by
  have hskew := blockSkewGenerator_skew H hH
  have hneg :
      dotProduct Ψ ((blockSkewGenerator H).mulVec Ψ) =
        -dotProduct Ψ ((blockSkewGenerator H).mulVec Ψ) := by
    calc
      dotProduct Ψ ((blockSkewGenerator H).mulVec Ψ)
        = dotProduct ((blockSkewGenerator H)ᵀ.mulVec Ψ) Ψ := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = dotProduct Ψ ((blockSkewGenerator H)ᵀ.mulVec Ψ) := dotProduct_comm _ _
      _ = dotProduct Ψ ((-blockSkewGenerator H).mulVec Ψ) := by rw [hskew]
      _ = -dotProduct Ψ ((blockSkewGenerator H).mulVec Ψ) := by
            rw [Matrix.neg_mulVec, dotProduct_neg]
  linarith

/-- Square identity `K² = diag(-H², -H²)` reflecting real-phase `i² = -1`. -/
theorem blockSkewGenerator_sq {X : Type*} [Fintype X] [DecidableEq X] (H : Matrix X X ℝ) :
    blockSkewGenerator H * blockSkewGenerator H =
      Matrix.fromBlocks (-(H * H)) 0 0 (-(H * H)) := by
  unfold blockSkewGenerator
  rw [Matrix.fromBlocks_multiply]
  simp

end RealSkewEvolution

end InfoGeometry.Nuclear.AdaptivePairingPower
