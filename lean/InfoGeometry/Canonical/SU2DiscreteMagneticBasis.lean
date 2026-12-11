/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Discrete SU(2) magnetic basis used by the Julia reference

The Julia `m_values(tj)` routine enumerates the magnetic labels
`tj, tj - 2, ..., -tj`, where `tj = 2j`.  This file formalizes that finite
integer list and its exact range/index correspondence.  It does not yet verify
the floating-point Clebsch–Gordan or Wigner-symbol routines.
-/

namespace InfoGeometry.Canonical.SU2DiscreteMagneticBasis

/-- Magnetic labels in twice-`m` convention, ordered from `+j` to `-j`. -/
def twiceMagneticValues (tj : ℕ) : List ℤ :=
  (List.range (tj + 1)).map (fun r : ℕ => (tj : ℤ) - 2 * (r : ℤ))

/-- Exact specification of membership in the twice-`m` list. -/
theorem mem_twiceMagneticValues_iff (tj : ℕ) (tm : ℤ) :
    tm ∈ twiceMagneticValues tj ↔
      ∃ r : ℕ, r ≤ tj ∧ tm = (tj : ℤ) - 2 * (r : ℤ) := by
  simp only [twiceMagneticValues, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, htm⟩
    exact ⟨r, by omega, htm.symm⟩
  · rintro ⟨r, hr, htm⟩
    exact ⟨r, by omega, htm.symm⟩

/-- Every generated magnetic label lies in the `[-tj, tj]` range and has the
correct parity, matching the runtime `_is_valid_jm` gate. -/
theorem mem_twiceMagneticValues_valid (tj : ℕ) (tm : ℤ)
    (hmem : tm ∈ twiceMagneticValues tj) :
    -(tj : ℤ) ≤ tm ∧ tm ≤ tj ∧ ((tj : ℤ) - tm) % 2 = 0 := by
  obtain ⟨r, hr, htm⟩ := (mem_twiceMagneticValues_iff tj tm).mp hmem
  rw [htm]
  constructor
  · omega
  · constructor <;> omega

/-- Domain check on a twice-spin/twice-magnetic pair, matching Julia's
`_is_valid_jm` (including nonnegativity, range, and parity). -/
def twiceJMValid (tj tm : ℤ) : Prop :=
  0 ≤ tj ∧ -tj ≤ tm ∧ tm ≤ tj ∧ (tj - tm) % 2 = 0

/-- Boolean twice-spin triangle gate matching the integer-domain checks in Julia. -/
def twiceTriangleOk (tj₁ tj₂ tj₃ : ℤ) : Bool :=
  decide (0 ≤ tj₁ ∧ 0 ≤ tj₂ ∧ 0 ≤ tj₃ ∧
    (tj₁ + tj₂ + tj₃) % 2 = 0 ∧
    |tj₁ - tj₂| ≤ tj₃ ∧ tj₃ ≤ tj₁ + tj₂)

/-- The nonzero-selection domain used before evaluating a Clebsch--Gordan
Racah sum. Labels are integers representing twice their physical values. -/
def clebschGordanSelection (tj₁ tm₁ tj₂ tm₂ tJ tM : ℤ) : Prop :=
  twiceJMValid tj₁ tm₁ ∧ twiceJMValid tj₂ tm₂ ∧ twiceJMValid tJ tM ∧
    tm₁ + tm₂ = tM ∧
    twiceTriangleOk tj₁ tj₂ tJ = true

def twiceJMValidOk (tj tm : ℤ) : Bool :=
  decide (0 ≤ tj) && decide (-tj ≤ tm) && decide (tm ≤ tj) &&
    decide ((tj - tm) % 2 = 0)

def clebschGordanSelectionOk (tj₁ tm₁ tj₂ tm₂ tJ tM : ℤ) : Bool :=
  twiceJMValidOk tj₁ tm₁ && twiceJMValidOk tj₂ tm₂ && twiceJMValidOk tJ tM &&
    decide (tm₁ + tm₂ = tM) && twiceTriangleOk tj₁ tj₂ tJ

theorem clebschGordanSelectionOk_spec (tj₁ tm₁ tj₂ tm₂ tJ tM : ℤ) :
    clebschGordanSelectionOk tj₁ tm₁ tj₂ tm₂ tJ tM = true ↔
      clebschGordanSelection tj₁ tm₁ tj₂ tm₂ tJ tM := by
  simp [clebschGordanSelectionOk, twiceJMValidOk, twiceJMValid,
    clebschGordanSelection, twiceTriangleOk, and_assoc]

theorem clebschGordanSelection_spin_half_singlet_gate :
    clebschGordanSelectionOk 1 1 1 (-1) 0 0 = true := by
  decide

theorem clebschGordanSelection_spin_half_triplet_gate :
    clebschGordanSelectionOk 1 1 1 1 2 2 = true := by
  decide

theorem clebschGordanSelection_rejects_magnetic_sum_mismatch :
    clebschGordanSelectionOk 1 1 1 (-1) 2 2 = false := by
  decide

theorem clebschGordanSelection_rejects_invalid_parity :
    clebschGordanSelectionOk 2 1 1 1 1 2 = false := by
  decide

/-- Factorial on an integer argument, with `Int.toNat` matching the Julia
factorial inputs after its admissibility checks. -/
def factorialInt (n : ℤ) : ℝ := (Nat.factorial n.toNat : ℝ)

/-- Integer half used by the twice-spin convention. Admissible CG labels make
all formula arguments even where required. -/
def twiceHalf (n : ℤ) : ℤ := n / 2

def cgA1 (tj₁ tj₂ tJ : ℤ) : ℤ := twiceHalf (tj₁ + tj₂ - tJ)
def cgA2 (tj₁ tm₁ : ℤ) : ℤ := twiceHalf (tj₁ - tm₁)
def cgA3 (tj₂ tm₂ : ℤ) : ℤ := twiceHalf (tj₂ + tm₂)
def cgB1 (tj₂ tm₁ tJ : ℤ) : ℤ := twiceHalf (tJ - tj₂ + tm₁)
def cgB2 (tj₁ tm₂ tJ : ℤ) : ℤ := twiceHalf (tJ - tj₁ - tm₂)

def cgKMin (tj₁ tm₁ tj₂ tm₂ tJ : ℤ) : ℤ :=
  max 0 (max (-cgB1 tj₂ tm₁ tJ) (-cgB2 tj₁ tm₂ tJ))

def cgKMax (tj₁ tm₁ tj₂ tm₂ tJ : ℤ) : ℤ :=
  min (cgA1 tj₁ tj₂ tJ) (min (cgA2 tj₁ tm₁) (cgA3 tj₂ tm₂))

/-- Exact-real Racah prefactor in the factorial convention of Julia's
`clebsch_gordan` implementation. -/
noncomputable def clebschGordanRacahPrefactor
    (tj₁ tm₁ tj₂ tm₂ tJ tM : ℤ) : ℝ :=
  Real.sqrt (
    ((tJ + 1 : ℤ) : ℝ) *
      factorialInt (cgA1 tj₁ tj₂ tJ) *
      factorialInt (twiceHalf (tj₁ - tj₂ + tJ)) *
      factorialInt (twiceHalf (-tj₁ + tj₂ + tJ)) *
      factorialInt (cgA2 tj₁ tm₁) *
      factorialInt (twiceHalf (tj₁ + tm₁)) *
      factorialInt (cgA3 tj₂ tm₂) *
      factorialInt (twiceHalf (tj₂ - tm₂)) *
      factorialInt (twiceHalf (tJ + tM)) *
      factorialInt (twiceHalf (tJ - tM)) /
      factorialInt (twiceHalf (tj₁ + tj₂ + tJ) + 1))

/-- Finite alternating factorial sum in the Racah formula. It is empty when
there is no admissible integer summation index. -/
noncomputable def clebschGordanRacahSum
    (tj₁ tm₁ tj₂ tm₂ tJ : ℤ) : ℝ :=
  let a₁ := cgA1 tj₁ tj₂ tJ
  let a₂ := cgA2 tj₁ tm₁
  let a₃ := cgA3 tj₂ tm₂
  let b₁ := cgB1 tj₂ tm₁ tJ
  let b₂ := cgB2 tj₁ tm₂ tJ
  let kmin := max 0 (max (-b₁) (-b₂))
  let kmax := min a₁ (min a₂ a₃)
  ∑ k ∈ Finset.Icc kmin kmax,
    ((-1 : ℝ) ^ k.toNat) /
      (factorialInt k * factorialInt (a₁ - k) * factorialInt (a₂ - k) *
        factorialInt (a₃ - k) * factorialInt (b₁ + k) * factorialInt (b₂ + k))

/-- Exact real-valued Clebsch--Gordan coefficient in the Julia source's
Condon--Shortley Racah-sum convention. This is a mathematical specification;
it is not a theorem about Float64/BigFloat rounding. -/
noncomputable def clebschGordanRacah
    (tj₁ tm₁ tj₂ tm₂ tJ tM : ℤ) : ℝ :=
  if clebschGordanSelectionOk tj₁ tm₁ tj₂ tm₂ tJ tM then
    clebschGordanRacahPrefactor tj₁ tm₁ tj₂ tm₂ tJ tM *
      clebschGordanRacahSum tj₁ tm₁ tj₂ tm₂ tJ
  else 0

theorem clebschGordanRacah_eq_zero_of_selection_failure
    (tj₁ tm₁ tj₂ tm₂ tJ tM : ℤ)
    (h : clebschGordanSelectionOk tj₁ tm₁ tj₂ tm₂ tJ tM = false) :
    clebschGordanRacah tj₁ tm₁ tj₂ tm₂ tJ tM = 0 := by
  simp [clebschGordanRacah, h]

theorem clebschGordanRacah_spin_half_singlet :
    clebschGordanRacah 1 1 1 (-1) 0 0 = Real.sqrt (1 / 2) := by
  norm_num [clebschGordanRacah, clebschGordanSelectionOk,
    twiceJMValidOk, twiceJMValid, twiceTriangleOk,
    clebschGordanRacahPrefactor, clebschGordanRacahSum,
    cgA1, cgA2, cgA3, cgB1, cgB2, cgKMin, cgKMax, twiceHalf, factorialInt]

theorem clebschGordanRacah_spin_half_highest_triplet :
    clebschGordanRacah 1 1 1 1 2 2 = 1 := by
  norm_num [clebschGordanRacah, clebschGordanSelectionOk,
    twiceJMValidOk, twiceJMValid, twiceTriangleOk,
    clebschGordanRacahPrefactor, clebschGordanRacahSum,
    cgA1, cgA2, cgA3, cgB1, cgB2, cgKMin, cgKMax, twiceHalf, factorialInt]

theorem clebschGordanSelection_respects_projection
    {tj₁ tm₁ tj₂ tm₂ tJ tM : ℤ}
    (h : clebschGordanSelection tj₁ tm₁ tj₂ tm₂ tJ tM) :
    tm₁ + tm₂ = tM ∧ twiceTriangleOk tj₁ tj₂ tJ = true :=
  ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Wigner--3j selection conditions under the repository's twice-`j`
convention, separate from the phase/normalization formula. -/
def wigner3jSelection (tj₁ tm₁ tj₂ tm₂ tj₃ tm₃ : ℤ) : Prop :=
  twiceJMValid tj₃ tm₃ ∧ tm₁ + tm₂ + tm₃ = 0 ∧
    clebschGordanSelection tj₁ tm₁ tj₂ tm₂ tj₃ (-tm₃)

theorem wigner3jSelection_projection
    {tj₁ tm₁ tj₂ tm₂ tj₃ tm₃ : ℤ}
    (h : wigner3jSelection tj₁ tm₁ tj₂ tm₂ tj₃ tm₃) :
    tm₁ + tm₂ + tm₃ = 0 ∧ twiceTriangleOk tj₁ tj₂ tj₃ = true := by
  rcases h with ⟨_, hsum, hcg⟩
  exact ⟨hsum, hcg.2.2.2.2⟩

/-- Concrete `j = 3/2` basis agrees with the descending twice-`m` convention. -/
theorem twiceMagneticValues_three_halves :
    twiceMagneticValues 3 = [3, 1, -1, -3] := by
  decide

/-- The finite magnetic basis has exactly `2j + 1` entries. -/
theorem length_twiceMagneticValues (tj : ℕ) :
    (twiceMagneticValues tj).length = tj + 1 := by
  simp [twiceMagneticValues]

/-- Distinct integer indices in the valid range produce distinct magnetic labels. -/
theorem twiceMagneticValues_index_injective (tj r s : ℕ)
    (hval : (tj : ℤ) - 2 * (r : ℤ) = (tj : ℤ) - 2 * (s : ℤ)) :
    r = s := by
  have heq : (2 : ℤ) * (r : ℤ) = (2 : ℤ) * (s : ℤ) := by linarith [hval]
  exact Int.ofNat.inj (mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) heq)

/-- Consecutive Julia loop iterations lower the twice-`m` label by two. -/
theorem twiceMagneticValues_step (tj r : ℕ) :
    ((tj : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) =
      ((tj : ℤ) - 2 * (r : ℤ)) - 2 := by
  omega

/-- Propositional contract for `twiceTriangleOk`. -/
theorem twiceTriangleOk_spec (tj₁ tj₂ tj₃ : ℤ) :
    twiceTriangleOk tj₁ tj₂ tj₃ = true ↔
      0 ≤ tj₁ ∧ 0 ≤ tj₂ ∧ 0 ≤ tj₃ ∧
        (tj₁ + tj₂ + tj₃) % 2 = 0 ∧
        |tj₁ - tj₂| ≤ tj₃ ∧ tj₃ ≤ tj₁ + tj₂ := by
  simp [twiceTriangleOk]

theorem twiceTriangleOk_spin_half_singlet :
    twiceTriangleOk 1 1 0 = true := by
  decide

theorem twiceTriangleOk_spin_half_triplet :
    twiceTriangleOk 1 1 2 = true := by
  decide

theorem twiceTriangleOk_rejects_negative_spin :
    twiceTriangleOk (-1) 1 1 = false := by
  decide

end InfoGeometry.Canonical.SU2DiscreteMagneticBasis
