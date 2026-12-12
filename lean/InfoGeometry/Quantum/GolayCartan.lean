/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.GolayPauli
import InfoGeometry.Cartan.Involution

/-!
# The Cartan projectors of each actual Golay check

The signed operators act on real amplitudes, so division by two is valid.
A binary syndrome selects which projector retains the whole branch.
-/

noncomputable section
namespace InfoGeometry.Quantum.GolayCartan

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Cartan InfoGeometry.Quantum.GolayLogical InfoGeometry.Quantum.GolayPauli

def operator (q : Word23 × Word23) : Module.End ℝ (Word23 → ℝ) where
  toFun := act q
  map_add' f g := by funext w; simp [act, mul_add]
  map_smul' a f := by funext w; simp [act, mul_left_comm]

theorem check_involution (q : Word23 × Word23) (hq : Stabilizer q) :
    IsCartanInvolution (operator q) := by
  have hd : dot q.2 q.1 = 0 := (check_dual _).mpr hq.1.1 _ hq.2
  have he : q + q = 0 := by
    apply Prod.ext <;> funext i <;> simp [CharTwo.add_self_eq_zero]
  apply LinearMap.ext
  intro φ
  funext w
  change act q (act q φ) w = φ w
  rw [act_mul, hd, he]
  simp [phase, act, dot]

/-- The positive and negative channels are the two syndrome outcomes. -/
theorem split_branch (q p : Word23 × Word23) (hq : Stabilizer q) (ψ : F₂ → ℝ) :
    let φ := act p (css ψ)
    (Pplus (operator q) φ, Pminus (operator q) φ) =
      if commutation q p = 0 then (φ, 0) else (0, φ) := by
  let φ := act p (css ψ)
  have he : operator q φ = phase (commutation q p) • φ :=
    funext (error_eigenvalue q p hq ψ)
  change (Pplus (operator q) φ, Pminus (operator q) φ) = _
  rw [Pplus_apply, Pminus_apply, he]
  by_cases h : commutation q p = 0
  · simp [phase, h, ← two_smul ℝ, smul_smul, φ]
  · simp [phase, h, ← two_smul ℝ, smul_smul, φ]

/-- A single differing check is a common involution separating two short errors. -/
theorem separate_branches {p r : Word23 × Word23} (hp : sites p ≤ 3)
    (hr : sites r ≤ 3) (hne : p ≠ r) :
    ∃ q, Stabilizer q ∧ IsCartanInvolution (operator q) ∧
      phase (commutation q p) ≠ phase (commutation q r) := by
  by_contra h
  apply hne
  apply syndrome_injective hp hr
  intro q hq
  apply phase_injective
  by_contra hn
  exact h ⟨q, hq, check_involution q hq, hn⟩

end InfoGeometry.Quantum.GolayCartan
