/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayLookup

/-!
# Translated code sectors on real amplitudes

The systematic binary frame embeds a basis of 4096 messages. A shift carries the
whole amplitude vector into one syndrome sector. Restriction to another sector
computes the cross term of the error-correction condition without constructing
a dense array of size 2^24 by 2^24. Phase errors have a different behavior.
-/

noncomputable section
namespace InfoGeometry.Canonical.GolayProtectedWalk

open InfoGeometry.Combinatorics
open ExtendedBinaryGolay GolaySystematic

/-- Extension by zero on all non-codewords. -/
def put (ψ : Message → ℝ) (r : Word24) : ℝ :=
  if syndrome r = 0 then ψ (low r) else 0

/-- Pull back by translation of the address. -/
def shift (e : Word24) (φ : Word24 → ℝ) (r : Word24) : ℝ := φ (r - e)

/-- Read all amplitudes along the code translated by a fixed error. -/
def sample (f : Word24) (φ : Word24 → ℝ) (u : Message) : ℝ := φ (frame u + f)

theorem clean (ψ : Message → ℝ) (u : Message) : put ψ (frame u) = ψ u := by
  have hc : syndrome (frame u) = 0 := (zero_iff _).mpr ⟨coefficients u, rfl⟩
  simp [put, hc, systematic]

theorem retract (ψ : Message → ℝ) : sample 0 (put ψ) = ψ := by
  funext u
  rw [sample, add_zero, clean]

/-- Every branch can be read independently, including on coherent inputs. -/
theorem orthogonal_branches (ψ : Message → ℝ) {e f : Word24}
    (he : hammingWeight e ≤ 3) (hf : hammingWeight f ≤ 3) :
    sample f (shift e (put ψ)) = if f = e then ψ else 0 := by
  by_cases h : f = e
  · subst f
    funext u
    simp [sample, shift, clean]
  have hn : syndrome f ≠ syndrome e := fun heq => h (syndrome_unique hf he heq)
  funext u
  have hs : syndrome (frame u + f - e) ≠ 0 := by
    rw [syndrome_sub, frame, syndrome_noise]
    exact sub_ne_zero.mpr hn
  simp [sample, shift, put, hs, h]

/-- Reading the syndrome selects the appropriate branch without reading the payload. -/
theorem syndrome_branch (u : Message) {e : Word24} (he : hammingWeight e ≤ 3) :
    GolayLookup.leader (syndrome (frame u + e)) = some e := by
  rw [frame, syndrome_noise]
  exact GolayLookup.leader_hit he

/-- A nonzero shift through weight seven has zero one-step compression. -/
theorem no_direct_return (ψ : Message → ℝ) {e : Word24} (hne : e ≠ 0)
    (he : hammingWeight e ≤ 7) : sample 0 (shift e (put ψ)) = 0 := by
  funext u
  have hs : syndrome e ≠ 0 := by
    have hd := detect_seven (coefficients u) hne he
    rwa [syndrome_noise] at hd
  have hc : syndrome (frame u) = 0 := (zero_iff _).mpr ⟨coefficients u, rfl⟩
  simp [sample, shift, put, syndrome_sub, hc, hs]

theorem shift_twice (e : Word24) (φ : Word24 → ℝ) : shift e (shift e φ) = φ := by
  have hh : e + e = 0 := by
    funext i
    exact (by decide : ∀ x : F₂, x + x = 0) (e i)
  funext r
  rw [shift, shift, sub_sub, hh, sub_zero]

/-- Compressing after each step can lose the full two-step return. -/
theorem return_defect (ψ : Message → ℝ) {e : Word24} (hne : e ≠ 0)
    (he : hammingWeight e ≤ 7) :
    sample 0 (shift e (shift e (put ψ))) -
      sample 0 (shift e (put (sample 0 (shift e (put ψ))))) = ψ := by
  rw [shift_twice, retract, no_direct_return ψ hne he, no_direct_return 0 hne he, sub_zero]

/-- The physical phase at site zero. -/
def phase (φ : Word24 → ℝ) (r : Word24) : ℝ := if r 0 = 0 then φ r else -φ r

theorem phase_readout (ψ : Message → ℝ) (u : Message) :
    sample 0 (phase (put ψ)) u = if u 0 = 0 then ψ u else -ψ u := by
  have h : frame u 0 = u 0 := congrFun (systematic u) 0
  simp [sample, phase, clean, h]

/-- Failure of the scalar cross term for the identity and one physical Z. -/
theorem phase_not_correctable :
    ¬ ∃ a : ℝ, ∀ ψ : Message → ℝ, sample 0 (phase (put ψ)) = a • ψ := by
  rintro ⟨a, ha⟩
  have h₀ := congrFun (ha (fun _ => 1)) 0
  have h₁ := congrFun (ha (fun _ => 1)) (basisMessage 0)
  simp [phase_readout, basisMessage] at h₀ h₁
  linarith

/-- Lifting the intended transition law acts through the code sector. -/
def liftOp (A : (Message → ℝ) → Message → ℝ) (φ : Word24 → ℝ) : Word24 → ℝ :=
  put (A (sample 0 φ))

theorem lifted_product (A B : (Message → ℝ) → Message → ℝ) (φ : Word24 → ℝ) :
    liftOp A (liftOp B φ) = liftOp (A ∘ B) φ := by
  unfold liftOp
  rw [retract]
  rfl

end InfoGeometry.Canonical.GolayProtectedWalk
