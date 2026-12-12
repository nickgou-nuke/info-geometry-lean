/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EngramOverlap
import InfoGeometry.LLM.EngramFusion

/-!
# Standard head-sharded exchange and residual fusion

The unit of indexing is one complete head vector. D is the effective
Engram DP size and L the padded token count per replica. The stage is a
mathematical specification of rank-major gathering, with arbitrary payloads.
-/

namespace InfoGeometry.LLM.Engram.V41

/-- One tile width per shard, rounded up. Assume at least one shard. -/
def shardWidth (H T D : ℕ) : ℕ := (H + T * D - 1) / (T * D)

/-- The layout guard demands a nonempty last shard, even after rounding up. -/
def validLayout (H T D W : ℕ) : Prop :=
  (T * D - 1) * W < H ∧ H ≤ T * D * W

/-- The TP owner is in range. The DP owner and in-shard column are remainders. -/
theorem owner_lt {H T D W h : ℕ} (ok : validLayout H T D W)
    (hd : 0 < D) (hw : 0 < W) (hh : h < H) :
    h / W / D < T ∧ h / W % D < D ∧ h % W < W :=
  ⟨(Nat.div_lt_iff_lt_mul hd).mpr ((Nat.div_lt_iff_lt_mul hw).mpr (hh.trans_le ok.2)),
   Nat.mod_lt _ hd, Nat.mod_lt _ hw⟩

theorem split_index (k : ℕ) {n i : ℕ} (hi : i < n) :
    (k * n + i) / n = k ∧ (k * n + i) % n = i := by
  refine ⟨?_, Nat.mul_add_mod_of_lt hi⟩
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hi),
    Nat.div_eq_of_lt hi, Nat.zero_add]

theorem flat_lt {r D i L : ℕ} (hr : r < D) (hi : i < L) : r * L + i < D * L := by
  have h := Nat.add_lt_add_left hi (r * L)
  exact h.trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right L hr)

/-- Address into the DP rank-major buffer on tensor rank h / W / D. -/
def sourceIndex (D L W r i h : ℕ) : ℕ :=
  (h / W % D * (D * L) + (r * L + i)) * W + h % W

theorem sourceIndex_lt {D L W r i : ℕ} (h : ℕ) (hw : 0 < W)
    (hr : r < D) (hi : i < L) : sourceIndex D L W r i h < D * (D * L) * W :=
  flat_lt (flat_lt (Nat.mod_lt _ (Nat.zero_lt_of_lt hr)) (flat_lt hr hi)) (Nat.mod_lt _ hw)

variable {V : Type*}

/-- Global head lookup in the local DP shard. The buffer axes are DP owner,
replica, padded token and local head. None marks a discarded slot. -/
def staged (H D L W : ℕ) (count : ℕ → ℕ) (ids : ℕ → ℕ → ℕ → ℕ)
    (table : ℕ → ℕ → V) (t a : ℕ) : Option V :=
  let d := (a / W) / (D * L)
  let u := (a / W) % (D * L)
  let r := u / L
  let i := u % L
  let h := (t * D + d) * W + a % W
  if i < count r ∧ h < H then some (table h (ids r i h)) else none

/-- DP row selection followed by concatenation on the TP head axis. -/
def select (D L W r i h : ℕ) (buffer : ℕ → ℕ → Option V) : Option V :=
  buffer (h / W / D) (sourceIndex D L W r i h)

/-- The full padded rectangle agrees with direct lookup on live entries
and discards both the ragged token tail and excess head columns. -/
theorem select_staged (H D L W r i h : ℕ) (count : ℕ → ℕ)
    (ids : ℕ → ℕ → ℕ → ℕ) (table : ℕ → ℕ → V)
    (hw : 0 < W) (hr : r < D) (hi : i < L) :
    select D L W r i h (staged H D L W count ids table) =
      if i < count r ∧ h < H then some (table h (ids r i h)) else none := by
  have token := split_index r hi
  have rank := split_index (h / W % D) (flat_lt hr hi)
  have col := split_index (h / W % D * (D * L) + (r * L + i)) (Nat.mod_lt h hw)
  simp only [select, sourceIndex, staged, col.1, col.2, rank.1, rank.2, token.1, token.2,
    Nat.div_add_mod']

/-- In particular, an entire live row is unchanged for any payload type.
This equality can be transported through any deterministic projection. -/
theorem live_row (H D L W r i : ℕ) (count : ℕ → ℕ)
    (ids : ℕ → ℕ → ℕ → ℕ) (table : ℕ → ℕ → V)
    (hw : 0 < W) (hr : r < D) (hi : i < count r) (hl : count r ≤ L) :
    (fun h : Fin H => select D L W r i h (staged H D L W count ids table)) =
      fun h : Fin H => some (table h (ids r i h)) := by
  funext h
  rw [select_staged _ _ _ _ _ _ _ _ _ _ hw hr (hi.trans_le hl), ite_eq_left ⟨hi, h.isLt⟩]

noncomputable section

/-- The active Triton branch assigns zero score the positive square root. -/
def vGate (s : ℝ) : ℝ :=
  let q := Real.sqrt (max |s| (1 / 1000000))
  Real.sigmoid (if s < 0 then -q else q)

theorem vGate_nonzero {s : ℝ} (hs : s ≠ 0) : vGate s = gate s := by
  rcases lt_or_gt_of_ne hs with h | h
  · simp [vGate, gate, h, Real.sign_of_neg h]
  · simp [vGate, gate, h.not_gt, Real.sign_of_pos h]

theorem vGate_zero_gt : gate 0 < vGate 0 := by
  rw [gate_zero, ← Real.sigmoid_zero]
  simp only [vGate, lt_self_iff_false, ↓reduceIte]
  exact Real.sigmoid_lt (Real.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))

/-- Real arithmetic for one stream after key and value projection. -/
def residual {I : Type*} (active : Bool) (s : ℝ) (x v : I → ℝ) : I → ℝ :=
  if active then x + vGate s • v else x

theorem residual_eq_iff {I : Type*} (active : Bool) (s : ℝ) (x v : I → ℝ) :
    residual active s x v = x ↔ active = false ∨ v = 0 := by
  have hg : 0 < vGate s := Real.sigmoid_pos _
  cases active <;> simp [residual, hg.ne']

end
end InfoGeometry.LLM.Engram.V41
