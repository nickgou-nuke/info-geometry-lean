/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.GolayLogical

/-!
# Real amplitude action of the Golay checks

Use the real representative Z(z) X(x), so the sign reads the output word.
The encoding repeats each amplitude on its parity coset without normalization.
The check eigenvalues of an error branch are independent of the stored pair
of amplitudes. Correction below uses the known branch label.
-/

namespace InfoGeometry.Quantum.GolayPauli

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Quantum.GolayLogical
open scoped Classical

/-- Real character of the additive binary group. -/
noncomputable def phase (b : F₂) : ℝ := if b = 0 then 1 else -1

/-- Binary addition gives multiplication of signs. -/
theorem phase_add (a b : F₂) : phase (a + b) = phase a * phase b := by
  have binary : ∀ t : F₂, t = 0 ∨ t = 1 := by decide
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    simp [phase, show (1 : F₂) + 1 = 0 by decide]

/-- An unnormalized real CSS encoding of two amplitudes. -/
noncomputable def css (ψ : F₂ → ℝ) (w : Word23) : ℝ :=
  if w ∈ punctured then ψ (parityBit w) else 0

/-- Read out either amplitude on its chosen parity representative. -/
theorem css_restrict (ψ : F₂ → ℝ) (b : F₂) : css ψ (b • row) = ψ b := by
  rw [css, ite_eq_left (punctured.smul_mem b row_spec.1), parityBit_smul, row_spec.2.1, smul_eq_mul,
    mul_one]

/-- Real Pauli action. Joint X and Z at one site have a signed square. -/
noncomputable def act (p : Word23 × Word23) (φ : Word23 → ℝ) (w : Word23) : ℝ :=
  phase (dot p.2 w) * φ (w + p.1)

/-- The projective multiplication law keeps track of the order of the factors. -/
theorem act_mul (q p : Word23 × Word23) (φ : Word23 → ℝ) (w : Word23) :
    act q (act p φ) w = phase (dot p.2 q.1) * act (q + p) φ w := by
  have hd : dot p.2 (w + q.1) = dot p.2 w + dot p.2 q.1 := by
    simp [dot, mul_add, Finset.sum_add_distrib]
  simp only [act, Prod.snd_add, Prod.fst_add, dot_add_left, hd, phase_add, add_assoc]
  have reorder (a b c d : ℝ) : a * (b * c * d) = c * (a * b * d) := by ring
  exact reorder _ _ _ _

/-- Interchange of physical operators gives exactly the binary check sign. -/
theorem act_commutation (q p : Word23 × Word23) (φ : Word23 → ℝ) (w : Word23) :
    act q (act p φ) w = phase (commutation q p) * act p (act q φ) w := by
  have hd : dot q.1 p.2 = dot p.2 q.1 := by simp [dot, mul_comm]
  rw [act_mul, act_mul p q, add_comm p q, ← mul_assoc, ← phase_add, commutation, add_assoc,
    CharTwo.add_self_eq_zero, add_zero, hd]

/-- The two weight-seven row operators anticommute on all real amplitudes. -/
theorem row_anticommute (φ : Word23 → ℝ) (w : Word23) :
    act (row, 0) (act (0, row) φ) w = -act (0, row) (act (row, 0) φ) w := by
  have h : commutation (row, 0) (0, row) = 1 := by
    have he := dot_punctured row_spec.1 row_spec.1
    rw [row_spec.2.1, mul_one] at he
    change dot row row + dot (0 : Word23) 0 = 1
    rw [he]
    simp [dot]
  rw [act_commutation, h]
  simp [phase]

/-- Every centralizing physical Pauli acts through its two logical bits. -/
theorem css_intertwine (p : Word23 × Word23)
    (hp : ∀ q, Stabilizer q → commutation q p = 0) (ψ : F₂ → ℝ) :
    act p (css ψ) = css (fun b => phase ((logical p).2 * b) * ψ (b + (logical p).1)) := by
  obtain ⟨hx, hz⟩ := (centralizer p).mp hp
  funext w
  by_cases hw : w ∈ punctured
  · rw [act, css, ite_eq_left (punctured.add_mem hw hx), dot_punctured hz hw, parityBit_add,
      css, ite_eq_left hw]
    rfl
  · have he : w + p.1 ∉ punctured := by
      intro h
      exact hw (by simpa using punctured.sub_mem h hx)
    simp [act, css, he, hw]

/-- The check stabilizes every encoded superposition. -/
theorem act_check (q : Word23 × Word23) (hq : Stabilizer q) (ψ : F₂ → ℝ) :
    act q (css ψ) = css ψ := by
  rw [css_intertwine q ((centralizer q).mpr ⟨hq.1.1, hq.2.1⟩)]
  simp [logical, hq.1.2, hq.2.2, phase]

/-- The raw error branch has a check eigenvalue independent of both amplitudes. -/
theorem error_eigenvalue (q p : Word23 × Word23) (hq : Stabilizer q)
    (ψ : F₂ → ℝ) (w : Word23) :
    act q (act p (css ψ)) w = phase (commutation q p) * act p (css ψ) w := by
  rw [act_commutation, act_check q hq]

/-- Invert the signed permutation at the two representatives after identifying
the branch. The two signs cancel even if bit and phase errors overlap. -/
theorem recover_branch (p : Word23 × Word23) (ψ : F₂ → ℝ) (b : F₂) :
    phase (dot p.2 (b • row - p.1)) * act p (css ψ) (b • row - p.1) = ψ b := by
  rw [act, sub_add_cancel, css_restrict, ← mul_assoc, ← phase_add, CharTwo.add_self_eq_zero]
  simp [phase]

/-- All check signs as binary exponents, with no logical measurements. -/
def record (p : Word23 × Word23) (q : {q // Stabilizer q}) : F₂ := commutation q.val p

/-- A specification for bounded decoding, with an explicit missing branch. -/
noncomputable def locate (s : {q // Stabilizer q} → F₂) : Option (Word23 × Word23) :=
  if h : ∃ p, sites p ≤ 3 ∧ record p = s then some h.choose else none

theorem locate_correct {p : Word23 × Word23} (hp : sites p ≤ 3) :
    locate (record p) = some p := by
  have h : ∃ r, sites r ≤ 3 ∧ record r = record p := ⟨p, hp, rfl⟩
  rw [locate, dite_eq_left h]
  exact congrArg some (syndrome_injective h.choose_spec.1 hp
    (fun q hq => congrFun h.choose_spec.2 ⟨q, hq⟩))

/-- Read the two coefficients after extracting the error from its check signs. -/
noncomputable def recover (s : {q // Stabilizer q} → F₂) (φ : Word23 → ℝ) :
    Option (F₂ → ℝ) :=
  (locate s).map fun p b => phase (dot p.2 (b • row - p.1)) * φ (b • row - p.1)

theorem correct_three (ψ : F₂ → ℝ) {p : Word23 × Word23} (hp : sites p ≤ 3) :
    recover (record p) (act p (css ψ)) = some ψ := by
  rw [recover, locate_correct hp, Option.map_some]
  exact congrArg some (funext (recover_branch p ψ))

/-- Opposite binary syndromes have different real signs. -/
theorem phase_injective : Function.Injective phase := by
  intro a b h
  have binary : ∀ t : F₂, t = 0 ∨ t = 1 := by decide
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;> norm_num [phase] at *

/-- A candidate error of weight at most three can be used for recovery whenever
its predicted signs agree with the check eigenvalues of the received branch.
The actual error is also assumed to affect at most three sites. -/
theorem recover_checked {p r : Word23 × Word23} (hp : sites p ≤ 3) (hr : sites r ≤ 3)
    (ψ : F₂ → ℝ) (hcheck : ∀ q, Stabilizer q → ∀ w,
      act q (act p (css ψ)) w = phase (commutation q r) * act p (css ψ) w) (b : F₂) :
    phase (dot r.2 (b • row - r.1)) * act p (css ψ) (b • row - r.1) = ψ b := by
  by_cases hx : ∀ w, act p (css ψ) w = 0
  · have hb := recover_branch p ψ b
    rw [hx, mul_zero] at hb
    rw [hx, mul_zero, hb]
  · obtain ⟨w, hw⟩ := not_forall.mp hx
    have eq : p = r := by
      apply syndrome_injective hp hr
      intro q hq
      apply phase_injective
      apply mul_right_cancel₀ hw
      exact (error_eigenvalue q p hq ψ w).symm.trans (hcheck q hq w)
    subst r
    exact recover_branch p ψ b


/-- The common +1 eigenspace of the checks consists exactly of encoded pairs.
Translation checks fix amplitudes within a parity coset. Phase checks rule out
support outside the punctured code. -/
theorem fixed_iff_css (φ : Word23 → ℝ) :
    (∀ q, Stabilizer q → act q φ = φ) ↔ ∃! ψ, css ψ = φ := by
  constructor
  · intro h
    let ψ := fun b : F₂ => φ (b • row)
    have h0 : Check 0 := ⟨punctured.zero_mem, by simp [parityBit]⟩
    refine ⟨ψ, ?_, ?_⟩
    · funext w
      by_cases hw : w ∈ punctured
      · let y := parityBit w • row
        have hy : y ∈ punctured := punctured.smul_mem _ row_spec.1
        have hpar : parityBit y = parityBit w := by
          rw [show y = parityBit w • row from rfl, parityBit_smul, row_spec.2.1,
            smul_eq_mul, mul_one]
        have hc : Check (y - w) := by
          refine ⟨punctured.sub_mem hy hw, ?_⟩
          simpa [parityBit, Finset.sum_sub_distrib, sub_eq_zero] using hpar
        have he := congrFun (h (y - w, 0) ⟨hc, h0⟩) w
        rw [css, ite_eq_left hw]
        change φ y = φ w
        have hmove : w + (y - w) = y := by rw [add_comm w, sub_add_cancel]
        simpa [act, dot, phase, hmove] using he
      · rw [css, ite_eq_right hw]
        by_contra hne
        apply hw
        apply (check_dual w).mp
        intro y hy
        have he := congrFun (h (0, y) ⟨h0, hy⟩) w
        apply phase_injective
        apply mul_right_cancel₀ (Ne.symm hne)
        have hz : phase 0 = 1 := by simp [phase]
        rw [hz, one_mul]
        simpa only [act, add_zero] using he
    · intro ψ' he
      funext b
      exact (css_restrict ψ' b).symm.trans (congrFun he (b • row))
  · rintro ⟨ψ, rfl, _⟩ q hq
    exact act_check q hq ψ

end InfoGeometry.Quantum.GolayPauli
