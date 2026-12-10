/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic

/-!
# α-Cluster Point-Group Rotational Bands: `𝒟₃ₕ` (¹²C) and `𝒯_d` (¹⁶O)

Source context: R. Bijker, *Geometrical symmetries of nuclear systems: `𝒟₃ₕ` and `𝒯_d`
symmetries in light nuclei*, Phys. Scr. 91 (2016) 073005, arXiv:1606.01306.  In the algebraic
cluster model the `L^P` content of a rotational band built on an intrinsic state transforming as
an irrep `Γ` of the point group `G` is the multiplicity of `Γ` in the restriction of the
`O(3)` representation `(L, P)` to `G`.

This file formalizes the finite character-theoretic part of that statement.

1. **`SO(3)` characters at the needed angles.**  `chiE`, `chiPi`, `chi2Pi3`, `chiPi2`,
   `chiPi3` give `χ_L(θ)` for `θ = 0, π, 2π/3, π/2, π/3`.  Each is proved equal to the
   weight sum `1 + Σ_{m=1}^{L} 2 cos(mθ)` (`weightChar`) for the explicit integer table of
   `2 cos(mθ)` (`twoCos1`, `twoCos2`, `twoCos3`, `twoCos4`, `twoCos6`).
2. **Character tables.**  The `𝒟₃ₕ` (classes `E, 2C₃, 3C₂, σ_h, 2S₃, 3σ_v`) and `𝒯_d`
   (classes `E, 8C₃, 3C₂, 6S₄, 6σ_d`) tables with row orthogonality.
3. **Restricted `O(3)` characters.**  An improper element `g` acts on `(L, P)` by
   `P · χ_L(g · I)`; `σ_h, σ_v, σ_d` give angle `π`, `S₃` gives `π/3`, `S₄` gives `π/2`.
   `numD3h Γ L P` / `numTd Γ L P` are `|G|` times the multiplicity; integrality, periodicity
   (`L ↦ L + 6`, resp. `L ↦ L + 12`, adds `dim Γ`), and dimension completeness are proved for
   all `L`.
4. **Band content.**  `𝒟₃ₕ` `A₁'`: `m(L,+) = ⌊L/6⌋ + [L even]`, `m(L,−) = ⌊L/6⌋ + [L mod 6 ≥ 3]`,
   equal to the count of intrinsic `K`-bands `K = 0` (even `L`, `P = +`) and `K = 3j > 0`
   (`P = (−1)^K`, `L ≥ K`).  `𝒯_d` `A₁`: explicit content `0⁺, 3⁻, 4⁺, 6^±, 7⁻, 8⁺, 9^±, 10^±,
   11⁻, 12⁺ (×2), 12⁻` for `L ≤ 12`.

Scope: the identification `twoCosN m = 2 cos(2π m / N)` and the angle/class assignments are
checked externally by `tools/multisystem/validate_alpha_cluster_point_group_all_cas.py` (exact
group closure from explicit `3 × 3` matrices).  No dynamical ACM Hamiltonian, `U(7)`/`U(10)`
algebra, energies, or transition strengths are formalized here.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.AlphaClusterPointGroupBands

open Finset

/-! ## 1. `SO(3)` characters at `θ = 0, π, 2π/3, π/2, π/3` -/

/-- `χ_L(0) = 2L + 1`. -/
def chiE (L : ℕ) : ℤ := 2 * (L : ℤ) + 1

/-- `χ_L(π) = (−1)^L`. -/
def chiPi (L : ℕ) : ℤ := (-1) ^ L

/-- Residue table for `χ_L(2π/3)`. -/
def res3 : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | _ => -1

/-- `χ_L(2π/3)`. -/
def chi2Pi3 (L : ℕ) : ℤ := res3 (L % 3)

/-- Residue table for `χ_L(π/2)`. -/
def res4 : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | _ => -1

/-- `χ_L(π/2)`. -/
def chiPi2 (L : ℕ) : ℤ := res4 (L % 4)

/-- Residue table for `χ_L(π/3)`. -/
def res6 : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => -1
  | 4 => -2
  | _ => -1

/-- `χ_L(π/3)`. -/
def chiPi3 (L : ℕ) : ℤ := res6 (L % 6)

/-- `2 cos(m · 0) = 2`. -/
def twoCos1 (_m : ℕ) : ℤ := 2

/-- `2 cos(m π)`. -/
def twoCos2 (m : ℕ) : ℤ := if m % 2 = 0 then 2 else -2

/-- `2 cos(2π m / 3)`. -/
def twoCos3 (m : ℕ) : ℤ := if m % 3 = 0 then 2 else -1

/-- `2 cos(π m / 2)`. -/
def twoCos4 (m : ℕ) : ℤ := if m % 4 = 0 then 2 else if m % 4 = 2 then -2 else 0

/-- Residue table for `2 cos(π m / 3)`. -/
def tc6 : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | 2 => -1
  | 3 => -2
  | 4 => -1
  | _ => 1

/-- `2 cos(π m / 3)`. -/
def twoCos6 (m : ℕ) : ℤ := tc6 (m % 6)

/-- Weight-sum character `Σ_{m=-L}^{L} e^{imθ} = 1 + Σ_{m=1}^{L} 2 cos(mθ)` for a table
`tc m = 2 cos(mθ)`. -/
def weightChar (tc : ℕ → ℤ) (L : ℕ) : ℤ := 1 + ∑ m ∈ range L, tc (m + 1)

theorem weightChar_succ (tc : ℕ → ℤ) (L : ℕ) :
    weightChar tc (L + 1) = weightChar tc L + tc (L + 1) := by
  unfold weightChar
  rw [sum_range_succ]
  ring

theorem chiE_eq_weightChar (L : ℕ) : chiE L = weightChar twoCos1 L := by
  induction L with
  | zero => simp [chiE, weightChar]
  | succ L ih =>
    rw [weightChar_succ, ← ih]
    unfold chiE twoCos1
    push_cast
    ring

theorem chiPi_eq_weightChar (L : ℕ) : chiPi L = weightChar twoCos2 L := by
  induction L with
  | zero => simp [chiPi, weightChar]
  | succ L ih =>
    rw [weightChar_succ, ← ih]
    unfold chiPi twoCos2
    rcases Nat.even_or_odd L with h | h
    · have h1 : (L + 1) % 2 = 1 := by rcases h with ⟨k, rfl⟩; omega
      rw [pow_succ, h.neg_one_pow]
      norm_num [h1]
    · have h1 : (L + 1) % 2 = 0 := by rcases h with ⟨k, rfl⟩; omega
      rw [pow_succ, h.neg_one_pow]
      norm_num [h1]

theorem chi2Pi3_eq_weightChar (L : ℕ) : chi2Pi3 L = weightChar twoCos3 L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [weightChar_succ, ← ih]
    unfold chi2Pi3 twoCos3
    have h : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2 := by omega
    rcases h with h | h | h
    · have h1 : (L + 1) % 3 = 1 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 3 = 2 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 3 = 0 := by omega
      rw [h, h1]; decide

theorem chiPi2_eq_weightChar (L : ℕ) : chiPi2 L = weightChar twoCos4 L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [weightChar_succ, ← ih]
    unfold chiPi2 twoCos4
    have h : L % 4 = 0 ∨ L % 4 = 1 ∨ L % 4 = 2 ∨ L % 4 = 3 := by omega
    rcases h with h | h | h | h
    · have h1 : (L + 1) % 4 = 1 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 4 = 2 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 4 = 3 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 4 = 0 := by omega
      rw [h, h1]; decide

theorem chiPi3_eq_weightChar (L : ℕ) : chiPi3 L = weightChar twoCos6 L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [weightChar_succ, ← ih]
    unfold chiPi3 twoCos6
    have h : L % 6 = 0 ∨ L % 6 = 1 ∨ L % 6 = 2 ∨ L % 6 = 3 ∨ L % 6 = 4 ∨ L % 6 = 5 := by
      omega
    rcases h with h | h | h | h | h | h
    · have h1 : (L + 1) % 6 = 1 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 6 = 2 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 6 = 3 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 6 = 4 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 6 = 5 := by omega
      rw [h, h1]; decide
    · have h1 : (L + 1) % 6 = 0 := by omega
      rw [h, h1]; decide

theorem chiE_add (L k : ℕ) : chiE (L + k) = chiE L + 2 * (k : ℤ) := by
  unfold chiE
  push_cast
  ring

theorem chiPi_add_six (L : ℕ) : chiPi (L + 6) = chiPi L := by
  unfold chiPi
  rw [pow_add]
  norm_num

theorem chiPi_add_twelve (L : ℕ) : chiPi (L + 12) = chiPi L := by
  unfold chiPi
  rw [pow_add]
  norm_num

theorem chi2Pi3_add_six (L : ℕ) : chi2Pi3 (L + 6) = chi2Pi3 L := by
  unfold chi2Pi3
  congr 1
  omega

theorem chi2Pi3_add_twelve (L : ℕ) : chi2Pi3 (L + 12) = chi2Pi3 L := by
  unfold chi2Pi3
  congr 1
  omega

theorem chiPi2_add_twelve (L : ℕ) : chiPi2 (L + 12) = chiPi2 L := by
  unfold chiPi2
  congr 1
  omega

theorem chiPi3_add_six (L : ℕ) : chiPi3 (L + 6) = chiPi3 L := by
  unfold chiPi3
  congr 1
  omega

/-! ## 2. Character tables of `𝒟₃ₕ` and `𝒯_d` -/

/-- Class sizes of `𝒟₃ₕ`: `E, 2C₃, 3C₂, σ_h, 2S₃, 3σ_v`. -/
def classSizeD3h : Fin 6 → ℤ := ![1, 2, 3, 1, 2, 3]

/-- Character table of `𝒟₃ₕ`; rows `A₁', A₂', E', A₁'', A₂'', E''`. -/
def charTableD3h : Fin 6 → Fin 6 → ℤ :=
  ![![1, 1, 1, 1, 1, 1],
    ![1, 1, -1, 1, 1, -1],
    ![2, -1, 0, 2, -1, 0],
    ![1, 1, 1, -1, -1, -1],
    ![1, 1, -1, -1, -1, 1],
    ![2, -1, 0, -2, 1, 0]]

/-- Class sizes of `𝒯_d`: `E, 8C₃, 3C₂, 6S₄, 6σ_d`. -/
def classSizeTd : Fin 5 → ℤ := ![1, 8, 3, 6, 6]

/-- Character table of `𝒯_d`; rows `A₁, A₂, E, F₁, F₂`. -/
def charTableTd : Fin 5 → Fin 5 → ℤ :=
  ![![1, 1, 1, 1, 1],
    ![1, 1, 1, -1, -1],
    ![2, -1, 2, 0, 0],
    ![3, 0, -1, 1, -1],
    ![3, 0, -1, -1, 1]]

theorem classSizeD3h_sum : ∑ c : Fin 6, classSizeD3h c = 12 := by decide

theorem classSizeTd_sum : ∑ c : Fin 5, classSizeTd c = 24 := by decide

theorem charTableD3h_row_orthogonal (i j : Fin 6) :
    ∑ c : Fin 6, classSizeD3h c * charTableD3h i c * charTableD3h j c =
      if i = j then 12 else 0 := by
  revert i j
  decide

theorem charTableTd_row_orthogonal (i j : Fin 5) :
    ∑ c : Fin 5, classSizeTd c * charTableTd i c * charTableTd j c =
      if i = j then 24 else 0 := by
  revert i j
  decide

/-! ## 3. Restriction of `O(3)` irreps `(L, P)` to `𝒟₃ₕ` and `𝒯_d` -/

/-- Class values of the `O(3)` character `(L, P)` on `𝒟₃ₕ`.  Improper classes act as
`P · χ_L(g · I)`: `σ_h ↦ π`, `S₃ ↦ π/3`, `σ_v ↦ π`. -/
def rotCharD3h (L : ℕ) (P : ℤ) : Fin 6 → ℤ :=
  ![chiE L, chi2Pi3 L, chiPi L, P * chiPi L, P * chiPi3 L, P * chiPi L]

/-- Class values of the `O(3)` character `(L, P)` on `𝒯_d`: `S₄ ↦ π/2`, `σ_d ↦ π`. -/
def rotCharTd (L : ℕ) (P : ℤ) : Fin 5 → ℤ :=
  ![chiE L, chi2Pi3 L, chiPi L, P * chiPi2 L, P * chiPi L]

/-- `12 ·` multiplicity of `Γ` in `(L, P)|_{𝒟₃ₕ}`. -/
def numD3h (Γ : Fin 6) (L : ℕ) (P : ℤ) : ℤ :=
  ∑ c : Fin 6, classSizeD3h c * charTableD3h Γ c * rotCharD3h L P c

/-- `24 ·` multiplicity of `Γ` in `(L, P)|_{𝒯_d}`. -/
def numTd (Γ : Fin 5) (L : ℕ) (P : ℤ) : ℤ :=
  ∑ c : Fin 5, classSizeTd c * charTableTd Γ c * rotCharTd L P c

/-- Multiplicity of `Γ` in `(L, P)|_{𝒟₃ₕ}`. -/
def multD3h (Γ : Fin 6) (L : ℕ) (P : ℤ) : ℤ := numD3h Γ L P / 12

/-- Multiplicity of `Γ` in `(L, P)|_{𝒯_d}`. -/
def multTd (Γ : Fin 5) (L : ℕ) (P : ℤ) : ℤ := numTd Γ L P / 24

theorem numD3h_add_six (Γ : Fin 6) (L : ℕ) (P : ℤ) :
    numD3h Γ (L + 6) P = numD3h Γ L P + 12 * charTableD3h Γ 0 := by
  have hE : chiE (L + 6) = chiE L + 12 := by rw [chiE_add]; norm_num
  unfold numD3h rotCharD3h
  simp only [Fin.sum_univ_six, hE, chiPi_add_six, chi2Pi3_add_six, chiPi3_add_six]
  simp [classSizeD3h]
  ring

theorem numTd_add_twelve (Γ : Fin 5) (L : ℕ) (P : ℤ) :
    numTd Γ (L + 12) P = numTd Γ L P + 24 * charTableTd Γ 0 := by
  have hE : chiE (L + 12) = chiE L + 24 := by rw [chiE_add]; norm_num
  unfold numTd rotCharTd
  simp only [Fin.sum_univ_five, hE, chiPi_add_twelve, chi2Pi3_add_twelve, chiPi2_add_twelve]
  simp [classSizeTd]
  ring

theorem numD3h_add_six_mul (Γ : Fin 6) (L : ℕ) (P : ℤ) (q : ℕ) :
    numD3h Γ (L + 6 * q) P = numD3h Γ L P + 12 * (q : ℤ) * charTableD3h Γ 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show L + 6 * (q + 1) = (L + 6 * q) + 6 by ring, numD3h_add_six, ih]
    push_cast
    ring

theorem numTd_add_twelve_mul (Γ : Fin 5) (L : ℕ) (P : ℤ) (q : ℕ) :
    numTd Γ (L + 12 * q) P = numTd Γ L P + 24 * (q : ℤ) * charTableTd Γ 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show L + 12 * (q + 1) = (L + 12 * q) + 12 by ring, numTd_add_twelve, ih]
    push_cast
    ring

theorem numD3h_base_dvd :
    ∀ Γ : Fin 6, ∀ r : Fin 6,
      numD3h Γ r 1 % 12 = 0 ∧ numD3h Γ r (-1) % 12 = 0 := by
  decide

theorem numTd_base_dvd :
    ∀ Γ : Fin 5, ∀ r : Fin 12,
      numTd Γ r 1 % 24 = 0 ∧ numTd Γ r (-1) % 24 = 0 := by
  decide

theorem numD3h_eq_mod (Γ : Fin 6) (L : ℕ) (P : ℤ) :
    numD3h Γ L P = numD3h Γ (L % 6) P + 12 * ((L / 6 : ℕ) : ℤ) * charTableD3h Γ 0 := by
  conv_lhs => rw [← Nat.mod_add_div L 6]
  exact numD3h_add_six_mul Γ (L % 6) P (L / 6)

theorem numTd_eq_mod (Γ : Fin 5) (L : ℕ) (P : ℤ) :
    numTd Γ L P = numTd Γ (L % 12) P + 24 * ((L / 12 : ℕ) : ℤ) * charTableTd Γ 0 := by
  conv_lhs => rw [← Nat.mod_add_div L 12]
  exact numTd_add_twelve_mul Γ (L % 12) P (L / 12)

/-- Integrality of the `𝒟₃ₕ` multiplicities for every `L` and parity `P = ±1`. -/
theorem numD3h_dvd (Γ : Fin 6) (L : ℕ) (P : ℤ) (hP : P = 1 ∨ P = -1) :
    (12 : ℤ) ∣ numD3h Γ L P := by
  rw [numD3h_eq_mod]
  have hr := numD3h_base_dvd Γ ⟨L % 6, Nat.mod_lt L (by norm_num)⟩
  have hbase : (12 : ℤ) ∣ numD3h Γ (L % 6) P := by
    rcases hP with rfl | rfl
    · exact Int.dvd_of_emod_eq_zero hr.1
    · exact Int.dvd_of_emod_eq_zero hr.2
  exact dvd_add hbase (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl 12) _) _)

/-- Integrality of the `𝒯_d` multiplicities for every `L` and parity `P = ±1`. -/
theorem numTd_dvd (Γ : Fin 5) (L : ℕ) (P : ℤ) (hP : P = 1 ∨ P = -1) :
    (24 : ℤ) ∣ numTd Γ L P := by
  rw [numTd_eq_mod]
  have hr := numTd_base_dvd Γ ⟨L % 12, Nat.mod_lt L (by norm_num)⟩
  have hbase : (24 : ℤ) ∣ numTd Γ (L % 12) P := by
    rcases hP with rfl | rfl
    · exact Int.dvd_of_emod_eq_zero hr.1
    · exact Int.dvd_of_emod_eq_zero hr.2
  exact dvd_add hbase (Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl 24) _) _)

/-- Periodicity of band content: `m_Γ(L + 6, P) = m_Γ(L, P) + dim Γ` for `𝒟₃ₕ`. -/
theorem multD3h_add_six (Γ : Fin 6) (L : ℕ) (P : ℤ) :
    multD3h Γ (L + 6) P = multD3h Γ L P + charTableD3h Γ 0 := by
  unfold multD3h
  rw [numD3h_add_six]
  omega

/-- Periodicity of band content: `m_Γ(L + 12, P) = m_Γ(L, P) + dim Γ` for `𝒯_d`. -/
theorem multTd_add_twelve (Γ : Fin 5) (L : ℕ) (P : ℤ) :
    multTd Γ (L + 12) P = multTd Γ L P + charTableTd Γ 0 := by
  unfold multTd
  rw [numTd_add_twelve]
  omega

/-- Dimension completeness: `Σ_Γ dim Γ · m_Γ(L, P) · 12 = 12 (2L + 1)` on `𝒟₃ₕ`. -/
theorem numD3h_dim_sum (L : ℕ) (P : ℤ) :
    ∑ Γ : Fin 6, charTableD3h Γ 0 * numD3h Γ L P = 12 * chiE L := by
  simp [numD3h, rotCharD3h, Fin.sum_univ_six, charTableD3h, classSizeD3h]
  ring

/-- Dimension completeness: `Σ_Γ dim Γ · m_Γ(L, P) · 24 = 24 (2L + 1)` on `𝒯_d`. -/
theorem numTd_dim_sum (L : ℕ) (P : ℤ) :
    ∑ Γ : Fin 5, charTableTd Γ 0 * numTd Γ L P = 24 * chiE L := by
  simp [numTd, rotCharTd, Fin.sum_univ_five, charTableTd, classSizeTd]
  ring

/-! ## 4. Ground-band (`A₁'`, `A₁`) content -/

/-- `12 · m_{A₁'}(r, ±)` for `r < 6`. -/
theorem numD3h_A1_base :
    (List.range 6).map (fun r => numD3h 0 r 1) = [12, 0, 12, 0, 12, 0] ∧
      (List.range 6).map (fun r => numD3h 0 r (-1)) = [0, 0, 0, 12, 12, 12] := by
  decide

/-- `𝒟₃ₕ` ground band, positive parity: `m_{A₁'}(L, +) = ⌊L/6⌋ + [L even]`. -/
theorem multD3h_A1_plus (L : ℕ) :
    multD3h 0 L 1 = ((L / 6 : ℕ) : ℤ) + (if L % 2 = 0 then 1 else 0) := by
  have hbase : numD3h 0 (L % 6) 1 = if L % 2 = 0 then 12 else 0 := by
    have h : L % 6 = 0 ∨ L % 6 = 1 ∨ L % 6 = 2 ∨ L % 6 = 3 ∨ L % 6 = 4 ∨ L % 6 = 5 := by
      omega
    rcases h with h | h | h | h | h | h <;>
      · have h2 : L % 2 = (L % 6) % 2 := by omega
        rw [h2, h]; decide
  unfold multD3h
  rw [numD3h_eq_mod, hbase]
  have h0 : charTableD3h 0 0 = 1 := rfl
  rw [h0]
  split_ifs <;> omega

/-- `𝒟₃ₕ` ground band, negative parity: `m_{A₁'}(L, −) = ⌊L/6⌋ + [L mod 6 ≥ 3]`. -/
theorem multD3h_A1_minus (L : ℕ) :
    multD3h 0 L (-1) = ((L / 6 : ℕ) : ℤ) + (if 3 ≤ L % 6 then 1 else 0) := by
  have hbase : numD3h 0 (L % 6) (-1) = if 3 ≤ L % 6 then 12 else 0 := by
    have h : L % 6 = 0 ∨ L % 6 = 1 ∨ L % 6 = 2 ∨ L % 6 = 3 ∨ L % 6 = 4 ∨ L % 6 = 5 := by
      omega
    rcases h with h | h | h | h | h | h <;> (rw [h]; decide)
  unfold multD3h
  rw [numD3h_eq_mod, hbase]
  have h0 : charTableD3h 0 0 = 1 := rfl
  rw [h0]
  split_ifs <;> omega

/-- Number of `𝒟₃ₕ` intrinsic bands `K = 3(k+1)` with `K ≤ L` and even `K`. -/
def evenKBands (L : ℕ) : ℕ := ((range (L / 3)).filter (fun k => (3 * (k + 1)) % 2 = 0)).card

/-- Number of `𝒟₃ₕ` intrinsic bands `K = 3(k+1)` with `K ≤ L` and odd `K`. -/
def oddKBands (L : ℕ) : ℕ := ((range (L / 3)).filter (fun k => (3 * (k + 1)) % 2 = 1)).card

theorem card_filter_even_K (n : ℕ) :
    ((range n).filter (fun k => (3 * (k + 1)) % 2 = 0)).card = n / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert]
    by_cases h : (3 * (n + 1)) % 2 = 0
    · simp only [h, ↓reduceIte]
      rw [card_insert_of_notMem (by simp), ih]
      omega
    · simp only [h, ↓reduceIte]
      rw [ih]
      omega

theorem card_filter_odd_K (n : ℕ) :
    ((range n).filter (fun k => (3 * (k + 1)) % 2 = 1)).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, filter_insert]
    by_cases h : (3 * (n + 1)) % 2 = 1
    · simp only [h, ↓reduceIte]
      rw [card_insert_of_notMem (by simp), ih]
      omega
    · simp only [h, ↓reduceIte]
      rw [ih]
      omega

/-- **`𝒟₃ₕ` `K`-band decomposition of the ground band (positive parity).**
The `A₁'` multiplicity of `L⁺` equals the number of intrinsic bands containing `L⁺`:
`K = 0` (even `L`) plus `K = 3j > 0` with even `K ≤ L`. -/
theorem multD3h_A1_plus_eq_kBands (L : ℕ) :
    multD3h 0 L 1 = ((if L % 2 = 0 then 1 else 0 : ℕ) : ℤ) + (evenKBands L : ℤ) := by
  rw [multD3h_A1_plus, evenKBands, card_filter_even_K]
  have hdiv : L / 3 / 2 = L / 6 := by omega
  rw [hdiv]
  split_ifs <;> push_cast <;> ring

/-- **`𝒟₃ₕ` `K`-band decomposition of the ground band (negative parity).**
The `A₁'` multiplicity of `L⁻` equals the number of intrinsic bands `K = 3j` with odd
`K ≤ L`. -/
theorem multD3h_A1_minus_eq_kBands (L : ℕ) :
    multD3h 0 L (-1) = (oddKBands L : ℤ) := by
  rw [multD3h_A1_minus, oddKBands, card_filter_odd_K]
  split_ifs with h <;> omega

/-- `𝒟₃ₕ` ¹²C ground-band content for `L ≤ 6`:
`0⁺, 2⁺, 3⁻, 4⁺, 4⁻, 5⁻, 6⁺ (×2), 6⁻`, and no `1^±, 2⁻, 3⁺, 5⁺`. -/
theorem multD3h_A1_table :
    (List.range 7).map (fun L => (multD3h 0 L 1, multD3h 0 L (-1))) =
      [(1, 0), (0, 0), (1, 0), (0, 1), (1, 1), (0, 1), (2, 1)] := by
  decide

/-- `𝒯_d` ¹⁶O ground-band content for `L ≤ 12`:
`0⁺, 3⁻, 4⁺, 6⁺, 6⁻, 7⁻, 8⁺, 9⁺, 9⁻, 10⁺, 10⁻, 11⁻, 12⁺ (×2), 12⁻`. -/
theorem multTd_A1_table :
    (List.range 13).map (fun L => (multTd 0 L 1, multTd 0 L (-1))) =
      [(1, 0), (0, 0), (0, 0), (0, 1), (1, 0), (0, 0), (1, 1), (0, 1), (1, 0), (1, 1),
        (1, 1), (0, 1), (2, 1)] := by
  decide

/-- `𝒯_d` ground band has no `1^±, 2^±, 5^±` states for any member of those spins. -/
theorem multTd_A1_absent :
    multTd 0 1 1 = 0 ∧ multTd 0 1 (-1) = 0 ∧ multTd 0 2 1 = 0 ∧ multTd 0 2 (-1) = 0 ∧
      multTd 0 5 1 = 0 ∧ multTd 0 5 (-1) = 0 := by
  decide

end InfoGeometry.Nuclear.AlphaClusterPointGroupBands
