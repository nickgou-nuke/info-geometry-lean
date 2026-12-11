/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

namespace InfoGeometry.Algebra.HusungMesonInterpolator

def priority_weight (eom massive tder bilinear : ℕ) : ℕ :=
  7^5 * eom + 7^4 * massive + 7^3 * tder + 7^2 * bilinear

theorem weight_lex_ordered {e1 m1 t1 b1 e2 m2 t2 b2 : ℕ}
    (h_m : m1 < 7 ∧ m2 < 7)
    (h_t : t1 < 7 ∧ t2 < 7) (h_b : b1 < 7 ∧ b2 < 7) :
    priority_weight e1 m1 t1 b1 < priority_weight e2 m2 t2 b2 ↔
    (e1 < e2 ∨ (e1 = e2 ∧ (m1 < m2 ∨ (m1 = m2 ∧ (t1 < t2 ∨ (t1 = t2 ∧ b1 < b2)))))) := by
  have hm1_le6 : m1 ≤ 6 := Nat.le_of_lt_succ h_m.1
  have hm2_le6 : m2 ≤ 6 := Nat.le_of_lt_succ h_m.2
  have ht1_le6 : t1 ≤ 6 := Nat.le_of_lt_succ h_t.1
  have ht2_le6 : t2 ≤ 6 := Nat.le_of_lt_succ h_t.2
  have hb1_le6 : b1 ≤ 6 := Nat.le_of_lt_succ h_b.1
  have hb2_le6 : b2 ≤ 6 := Nat.le_of_lt_succ h_b.2
  have h_w1 : priority_weight e1 m1 t1 b1 = 7^5 * e1 + 7^4 * m1 + 7^3 * t1 + 7^2 * b1 := by simp [priority_weight]
  have h_w2 : priority_weight e2 m2 t2 b2 = 7^5 * e2 + 7^4 * m2 + 7^3 * t2 + 7^2 * b2 := by simp [priority_weight]
  rw [h_w1, h_w2]
  constructor
  · intro hW
    by_cases he : e1 < e2
    · exact Or.inl he
    · have heeq : e1 = e2 := by
        by_contra hgt
        have h1 : e1 > e2 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt he) (fun h => hgt h.symm)
        have h2 : e2 + 1 ≤ e1 := Nat.succ_le_of_lt h1
        have h3 : 7^5 * (e2 + 1) ≤ 7^5 * e1 := Nat.mul_le_mul_left (k := 7^5) h2
        have h4 : 7^5 * (e2 + 1) = 7^5 * e2 + 7^5 := by ring
        have h5 : 7^5 * e2 + 7^5 ≤ 7^5 * e1 := by linarith
        have h6 : 7^4 * m2 + 7^3 * t2 + 7^2 * b2 < 7^5 := by
          have hm2 : m2 ≤ 6 := hm2_le6
          have ht2 : t2 ≤ 6 := ht2_le6
          have hb2 : b2 ≤ 6 := hb2_le6
          have h1a : 7^4 * m2 + 7^3 * t2 + 7^2 * b2 < 7^5 := by
            norm_num [hm2, ht2, hb2]
            omega
          exact h1a
        have h7 : 7^5 * e2 + 7^4 * m2 + 7^3 * t2 + 7^2 * b2 < 7^5 * e2 + 7^5 := by
          have hm2 : m2 ≤ 6 := hm2_le6
          have ht2 : t2 ≤ 6 := ht2_le6
          have hb2 : b2 ≤ 6 := hb2_le6
          have h1a : 7^4 * m2 + 7^3 * t2 + 7^2 * b2 < 7^5 := by
            norm_num [hm2, ht2, hb2]
            omega
          omega
        omega
      have hW' : 7^4 * m1 + 7^3 * t1 + 7^2 * b1 < 7^4 * m2 + 7^3 * t2 + 7^2 * b2 := by
        have h1 : 7^5 * e1 = 7^5 * e2 := by rw [heeq]
        linarith
      by_cases hm : m1 < m2
      · exact Or.inr ⟨heeq, Or.inl hm⟩
      · have hmeq : m1 = m2 := by
          by_contra hgt
          have h1 : m1 > m2 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hm) (fun h => hgt h.symm)
          have h2 : m2 + 1 ≤ m1 := Nat.succ_le_of_lt h1
          have h3 : 7^4 * (m2 + 1) ≤ 7^4 * m1 := Nat.mul_le_mul_left (k := 7^4) h2
          have h4 : 7^4 * (m2 + 1) = 7^4 * m2 + 7^4 := by ring
          have h5 : 7^4 * m2 + 7^4 ≤ 7^4 * m1 := by linarith
          have h6 : 7^3 * t2 + 7^2 * b2 < 7^4 := by
            have ht2 : t2 ≤ 6 := ht2_le6
            have hb2 : b2 ≤ 6 := hb2_le6
            have h1a : 7^3 * t2 + 7^2 * b2 < 7^4 := by
              norm_num [ht2, hb2]
              omega
            exact h1a
          have h7 : 7^4 * m2 + 7^3 * t2 + 7^2 * b2 < 7^4 * m2 + 7^4 := by
            have ht2 : t2 ≤ 6 := ht2_le6
            have hb2 : b2 ≤ 6 := hb2_le6
            have h1a : 7^3 * t2 + 7^2 * b2 < 7^4 := by
              norm_num [ht2, hb2]
              omega
            omega
          omega
        have hW'' : 7^3 * t1 + 7^2 * b1 < 7^3 * t2 + 7^2 * b2 := by linarith [hW', hmeq]
        by_cases ht : t1 < t2
        · exact Or.inr ⟨heeq, Or.inr ⟨hmeq, Or.inl ht⟩⟩
        · have hteq : t1 = t2 := by
            by_contra hgt
            have h1 : t1 > t2 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt ht) (fun h => hgt h.symm)
            have h2 : t2 + 1 ≤ t1 := Nat.succ_le_of_lt h1
            have h3 : 7^3 * (t2 + 1) ≤ 7^3 * t1 := Nat.mul_le_mul_left (k := 7^3) h2
            have h4 : 7^3 * (t2 + 1) = 7^3 * t2 + 7^3 := by ring
            have h5 : 7^3 * t2 + 7^3 ≤ 7^3 * t1 := by linarith
            have h6 : 7^2 * b2 < 7^3 := by
              have hb2 : b2 ≤ 6 := hb2_le6
              have h1a : 7^2 * b2 < 7^3 := by
                norm_num [hb2]
                omega
              exact h1a
            have h7 : 7^3 * t2 + 7^2 * b2 < 7^3 * t2 + 7^3 := by
              have hb2 : b2 ≤ 6 := hb2_le6
              have h1a : 7^2 * b2 < 7^3 := by
                norm_num [hb2]
                omega
              omega
            omega
          have hW''' : 7^2 * b1 < 7^2 * b2 := by linarith [hW'', hteq]
          have hb : b1 < b2 := by omega
          exact Or.inr ⟨heeq, Or.inr ⟨hmeq, Or.inr ⟨hteq, hb⟩⟩⟩
  · intro h
    have h_main : 7^5 * e1 + 7^4 * m1 + 7^3 * t1 + 7^2 * b1 < 7^5 * e2 + 7^4 * m2 + 7^3 * t2 + 7^2 * b2 := by
      cases h with
      | inl he =>
        have h1 : e1 + 1 ≤ e2 := Nat.succ_le_of_lt he
        have h2 : 7^5 * (e1 + 1) ≤ 7^5 * e2 := Nat.mul_le_mul_left (k := 7^5) h1
        have h3 : 7^5 * (e1 + 1) = 7^5 * e1 + 7^5 := by ring
        have h4 : 7^5 * e1 + 7^5 ≤ 7^5 * e2 := by linarith
        have h5 : 7^4 * m1 + 7^3 * t1 + 7^2 * b1 < 7^5 := by
          have hm1 : m1 ≤ 6 := hm1_le6
          have ht1 : t1 ≤ 6 := ht1_le6
          have hb1 : b1 ≤ 6 := hb1_le6
          have h1a : 7^4 * m1 + 7^3 * t1 + 7^2 * b1 < 7^5 := by
            norm_num [hm1, ht1, hb1]
            omega
          exact h1a
        have h6 : 7^5 * e1 + 7^4 * m1 + 7^3 * t1 + 7^2 * b1 < 7^5 * e1 + 7^5 := by omega
        have h7 : 7^5 * e1 + 7^5 ≤ 7^5 * e2 := by linarith
        have h8 : 7^5 * e2 ≤ 7^5 * e2 + 7^4 * m2 + 7^3 * t2 + 7^2 * b2 := by omega
        omega
      | inr h_eq =>
        have heeq : e1 = e2 := h_eq.1
        have h_or : m1 < m2 ∨ (m1 = m2 ∧ (t1 < t2 ∨ (t1 = t2 ∧ b1 < b2))) := h_eq.2
        cases h_or with
        | inl hm =>
          have h1 : m1 + 1 ≤ m2 := Nat.succ_le_of_lt hm
          have h2 : 7^4 * (m1 + 1) ≤ 7^4 * m2 := Nat.mul_le_mul_left (k := 7^4) h1
          have h3 : 7^4 * (m1 + 1) = 7^4 * m1 + 7^4 := by ring
          have h4 : 7^4 * m1 + 7^4 ≤ 7^4 * m2 := by linarith
          have h5 : 7^3 * t1 + 7^2 * b1 < 7^4 := by
            have ht1 : t1 ≤ 6 := ht1_le6
            have hb1 : b1 ≤ 6 := hb1_le6
            have h1a : 7^3 * t1 + 7^2 * b1 < 7^4 := by
              norm_num [ht1, hb1]
              omega
            exact h1a
          have h6 : 7^4 * m1 + (7^3 * t1 + 7^2 * b1) < 7^4 * m1 + 7^4 := by omega
          have h7 : 7^5 * e1 + 7^4 * m1 + 7^3 * t1 + 7^2 * b1 = 7^5 * e2 + 7^4 * m1 + (7^3 * t1 + 7^2 * b1) := by
            rw [heeq]
            <;> ring
          have h8 : 7^5 * e2 + 7^4 * m1 + (7^3 * t1 + 7^2 * b1) < 7^5 * e2 + 7^4 * m2 := by
            have h9 : 7^4 * m1 + (7^3 * t1 + 7^2 * b1) < 7^4 * m2 := by
              omega
            have h10 : 7^5 * e2 + 7^4 * m1 + (7^3 * t1 + 7^2 * b1) < 7^5 * e2 + 7^4 * m2 := by
              omega
            exact h10
          have h11 : 7^5 * e2 + 7^4 * m2 ≤ 7^5 * e2 + 7^4 * m2 + 7^3 * t2 + 7^2 * b2 := by
            omega
          omega
        | inr h_meq =>
          have hmeq : m1 = m2 := h_meq.1
          have h_or' : t1 < t2 ∨ (t1 = t2 ∧ b1 < b2) := h_meq.2
          cases h_or' with
          | inl ht =>
            have h1 : t1 + 1 ≤ t2 := Nat.succ_le_of_lt ht
            have h2 : 7^3 * (t1 + 1) ≤ 7^3 * t2 := Nat.mul_le_mul_left (k := 7^3) h1
            have h3 : 7^3 * (t1 + 1) = 7^3 * t1 + 7^3 := by ring
            have h4 : 7^3 * t1 + 7^3 ≤ 7^3 * t2 := by linarith
            have h5 : 7^2 * b1 < 7^3 := by
              have hb1 : b1 ≤ 6 := hb1_le6
              have h1a : 7^2 * b1 < 7^3 := by
                norm_num [hb1]
                omega
              exact h1a
            have h6 : 7^3 * t1 + 7^2 * b1 < 7^3 * t1 + 7^3 := by omega
            have h7 : 7^5 * e1 + 7^4 * m1 + 7^3 * t1 + 7^2 * b1 = 7^5 * e2 + 7^4 * m2 + 7^3 * t1 + 7^2 * b1 := by
              rw [heeq, hmeq]
              <;> ring
            have h8 : 7^5 * e2 + 7^4 * m2 + 7^3 * t1 + 7^2 * b1 < 7^5 * e2 + 7^4 * m2 + 7^3 * t2 := by
              have h9 : 7^3 * t1 + 7^2 * b1 < 7^3 * t2 := by omega
              omega
            have h10 : 7^5 * e2 + 7^4 * m2 + 7^3 * t2 ≤ 7^5 * e2 + 7^4 * m2 + 7^3 * t2 + 7^2 * b2 := by
              omega
            omega
          | inr h_teq =>
            have hteq : t1 = t2 := h_teq.1
            have hb : b1 < b2 := h_teq.2
            have h1 : 7^5 * e1 + 7^4 * m1 + 7^3 * t1 + 7^2 * b1 = 7^5 * e2 + 7^4 * m2 + 7^3 * t2 + 7^2 * b1 := by
              rw [heeq, hmeq, hteq]
              <;> ring
            have h2 : 7^5 * e2 + 7^4 * m2 + 7^3 * t2 + 7^2 * b1 < 7^5 * e2 + 7^4 * m2 + 7^3 * t2 + 7^2 * b2 := by
              have h3 : 7^2 * b1 < 7^2 * b2 := Nat.mul_lt_mul_of_pos_left hb (by norm_num : 0 < 7 ^ 2)
              omega
            omega
    exact h_main

end InfoGeometry.Algebra.HusungMesonInterpolator
