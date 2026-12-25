/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Ring.Invertible
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.Drazin

/-!
# Fourth-Root, Five-Potent, and Drazin Periodic-4 Operator Decomposition

Unifies hypercomplex (`K² = +1`), complex (`J² = -1`), tripotent (`T₊³ = +T₊`),
anti-tripotent (`T₋³ = -T₋`), and index-`k` nilpotent Drazin radical (`N^k = 0`)
decompositions over arbitrary rings with `Invertible (2 : R)`:
1. General Drazin inverse uniqueness (`InfoGeometry.Canonical.Drazin.IsDrazinInverse.unique`)
   and periodic-4 core-radical splitting (`T^(k + 4) = T^k`).
2. Fourth root of identity (`T⁴ = 1`) unifying hypercomplex and complex structures
   via orthogonal Peirce idempotents `P± = (1/2) (1 ± T²)`.
3. Five-potent (`T⁵ = T`) and general Drazin periodic-4 (`T^(k + 4) = T^k`)
   three-way Peirce splitting `T = T₊ + T₋ + N` with `T^D = T₊ - T₋ = T^(4k + 3)`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.FourthAndFifthRootDrazin

section Definitions

def IsInvolution {A : Type*} [Monoid A] (S : A) : Prop :=
  S ^ 2 = 1

def IsHypercomplexStructure {A : Type*} [Monoid A] (K : A) : Prop :=
  K ^ 2 = 1

def IsComplexStructure {A : Type*} [Monoid A] [Neg A] (J : A) : Prop :=
  J ^ 2 = -1

def IsFourthRootOfOne {A : Type*} [Monoid A] (T : A) : Prop :=
  T ^ 4 = 1

def IsTripotent {A : Type*} [Monoid A] (T : A) : Prop :=
  T ^ 3 = T

def IsAntiTripotent {A : Type*} [Monoid A] [Neg A] (T : A) : Prop :=
  T ^ 3 = -T

def IsFifthPowerIdempotent {A : Type*} [Monoid A] (T : A) : Prop :=
  T ^ 5 = T

def IsDrazinFourthRoot {A : Type*} [Monoid A] (T : A) (k : ℕ) : Prop :=
  T ^ (k + 4) = T ^ k

abbrev IsDrazinInverse {A : Type*} [Ring A] (T D : A) (k : ℕ) : Prop :=
  InfoGeometry.Canonical.Drazin.IsDrazinInverse T D k

structure PeirceTwo {A : Type*} [Ring A] (Pplus Pminus : A) : Prop where
  idem_plus : IsIdempotentElem Pplus
  idem_minus : IsIdempotentElem Pminus
  ortho_pm : Pplus * Pminus = 0
  ortho_mp : Pminus * Pplus = 0
  sum_eq_one : Pplus + Pminus = 1

structure PeirceThree {A : Type*} [Ring A] (Pplus Pminus Pzero : A) : Prop where
  idem_plus : IsIdempotentElem Pplus
  idem_minus : IsIdempotentElem Pminus
  idem_zero : IsIdempotentElem Pzero
  ortho_pm : Pplus * Pminus = 0
  ortho_mp : Pminus * Pplus = 0
  ortho_pz : Pplus * Pzero = 0
  ortho_zp : Pzero * Pplus = 0
  ortho_mz : Pminus * Pzero = 0
  ortho_zm : Pzero * Pminus = 0
  sum_eq_one : Pplus + Pminus + Pzero = 1

end Definitions

section DrazinTheory

variable {A : Type*} [Ring A]

private theorem commute_pow_self (T : A) (n : ℕ) : Commute T (T ^ n) :=
  Commute.pow_right (Commute.refl T) n

private theorem commute_pow_pow_self (T : A) (m n : ℕ) : Commute (T ^ m) (T ^ n) :=
  Commute.pow_pow (Commute.refl T) m n

private theorem commute_mul_mul_idem {T P : A}
    (hc : Commute T P) (hP : IsIdempotentElem P) :
    (T * P) * (T * P) = T ^ 2 * P := by
  calc (T * P) * (T * P) = T * (P * T) * P := by simp only [mul_assoc]
    _ = T * (T * P) * P := by rw [hc.eq]
    _ = T * T * (P * P) := by simp only [mul_assoc]
    _ = T ^ 2 * P := by rw [← sq, hP.eq]

private theorem idem_one_sub {E : A} (hE : IsIdempotentElem E) :
    IsIdempotentElem (1 - E) := by
  change (1 - E) * (1 - E) = 1 - E
  rw [sub_mul, one_mul, mul_sub, mul_one, hE.eq, sub_self, sub_zero]

private theorem commute_one_sub_right {X E : A} (h : Commute X E) :
    Commute X (1 - E) := by
  change X * (1 - E) = (1 - E) * X
  rw [mul_sub, mul_one, sub_mul, one_mul, h.eq]

theorem drazin_comm_pow {T D : A} {k : ℕ} (h : IsDrazinInverse T D k) (n : ℕ) :
    Commute (T ^ n) D :=
  Commute.pow_left h.1 n

theorem drazin_pow_mul_self_eq {T D : A} {k : ℕ} (h : IsDrazinInverse T D k)
    (m : ℕ) : D ^ (m + 1) * T ^ m = D := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hcomm : Commute T D := h.1
      have hstep : D ^ (m + 2) * T ^ (m + 1) = D ^ (m + 1) * T ^ m := by
        calc D ^ (m + 2) * T ^ (m + 1)
            = (D ^ m * D * D) * (T * T ^ m) := by
                rw [pow_succ D (m + 1), pow_succ D m, pow_succ' T m]
          _ = D ^ m * (D * ((D * T) * T ^ m)) := by simp only [mul_assoc]
          _ = D ^ m * (D * ((T * D) * T ^ m)) := by rw [hcomm.eq]
          _ = D ^ m * ((D * T * D) * T ^ m) := by simp only [mul_assoc]
          _ = D ^ m * (D * T ^ m) := by rw [h.2.1]
          _ = D ^ (m + 1) * T ^ m := by rw [pow_succ D m, mul_assoc]
      exact hstep.trans ih

theorem drazin_fourth_root_pow_add_four_mul {T : A} {k : ℕ} (h : IsDrazinFourthRoot T k)
    {n : ℕ} (hn : k ≤ n) (m : ℕ) : T ^ (n + 4 * m) = T ^ n := by
  induction m with
  | zero => simp
  | succ m ih =>
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_trans hn (Nat.le_add_right n (4 * m)))
      have hstep : T ^ (n + 4 * (m + 1)) = T ^ (n + 4 * m) := by
        calc T ^ (n + 4 * (m + 1))
            = T ^ ((n + 4 * m) + 4) := by ring_nf
          _ = T ^ ((k + r) + 4) := by rw [hr]
          _ = T ^ ((k + 4) + r) := by rw [add_right_comm]
          _ = T ^ (k + 4) * T ^ r := pow_add _ _ _
          _ = T ^ k * T ^ r := by rw [h]
          _ = T ^ (k + r) := (pow_add _ _ _).symm
          _ = T ^ (n + 4 * m) := by rw [← hr]
      exact hstep.trans ih

def drazinCoreProj (T : A) (k : ℕ) : A :=
  T ^ (4 * k)

theorem drazin_core_proj_idem {T : A} {k : ℕ} (h : IsDrazinFourthRoot T k) :
    IsIdempotentElem (drazinCoreProj T k) := by
  change T ^ (4 * k) * T ^ (4 * k) = T ^ (4 * k)
  rw [← pow_add]
  by_cases hk : k = 0
  · subst hk; simp
  · have hle : k ≤ 4 * k := by omega
    simpa [two_mul] using drazin_fourth_root_pow_add_four_mul h hle k

theorem drazin_inverse_of_drazin_fourth_root {T : A} {k : ℕ} (h : IsDrazinFourthRoot T k) :
    IsDrazinInverse T (T ^ (4 * k + 3)) k := by
  refine ⟨?_, ?_, ?_⟩
  · exact (commute_pow_self T (4 * k + 3)).eq
  · have hle : k ≤ 4 * k + 3 := by omega
    calc T ^ (4 * k + 3) * T * T ^ (4 * k + 3)
        = T ^ (4 * k + 3 + 1) * T ^ (4 * k + 3) := by rw [← pow_succ]
      _ = T ^ ((4 * k + 3) + 4 * (k + 1)) := by rw [← pow_add]; ring_nf
      _ = T ^ (4 * k + 3) := drazin_fourth_root_pow_add_four_mul h hle (k + 1)
  · calc T ^ (k + 1) * T ^ (4 * k + 3)
        = T ^ (k + 4 * (k + 1)) := by
            rw [← pow_add]
            ring_nf
      _ = T ^ k := drazin_fourth_root_pow_add_four_mul h le_rfl (k + 1)

theorem drazin_core_proj_eq_mul_drazin {T : A} {k : ℕ} (h : IsDrazinFourthRoot T k) :
    T * T ^ (4 * k + 3) = drazinCoreProj T k := by
  have hle : k ≤ 4 * k := by omega
  calc T * T ^ (4 * k + 3)
      = T ^ (4 * k + 4 * 1) := by rw [← pow_succ' T (4 * k + 3)]
    _ = T ^ (4 * k) := drazin_fourth_root_pow_add_four_mul h hle 1

theorem drazin_core_fifth_power {T : A} {k : ℕ} (h : IsDrazinFourthRoot T k) :
    IsFifthPowerIdempotent (T * drazinCoreProj T k) := by
  change (T * T ^ (4 * k)) ^ 5 = T * T ^ (4 * k)
  have hC : T * T ^ (4 * k) = T ^ (4 * k + 1) := (pow_succ' T (4 * k)).symm
  rw [hC, ← pow_mul]
  have hle : k ≤ 4 * k + 1 := by omega
  calc T ^ ((4 * k + 1) * 5)
      = T ^ ((4 * k + 1) + 4 * (4 * k + 1)) := by ring_nf
    _ = T ^ (4 * k + 1) := drazin_fourth_root_pow_add_four_mul h hle (4 * k + 1)

theorem drazin_radical_nilpotent {T : A} {k : ℕ} (h : IsDrazinFourthRoot T k) (hk : 1 ≤ k) :
    (T * (1 - drazinCoreProj T k)) ^ k = 0 := by
  let E : A := drazinCoreProj T k
  have hE : IsIdempotentElem E := drazin_core_proj_idem h
  have h1E : IsIdempotentElem (1 - E) := idem_one_sub hE
  have hcomm : Commute T (1 - E) := commute_one_sub_right (commute_pow_self T (4 * k))
  have h1E_pow : (1 - E) ^ k = 1 - E := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk_eq, h1E.pow_succ_eq (k - 1)]
  rw [hcomm.mul_pow, h1E_pow, mul_sub, mul_one]
  change T ^ k - T ^ k * T ^ (4 * k) = 0
  rw [← pow_add, drazin_fourth_root_pow_add_four_mul h le_rfl k, sub_self]

theorem drazin_core_radical_ortho {T : A} {k : ℕ} (h : IsDrazinFourthRoot T k) :
    let E := drazinCoreProj T k
    (T * E) * (T * (1 - E)) = 0 ∧ (T * (1 - E)) * (T * E) = 0 := by
  intro E
  have hE : IsIdempotentElem E := drazin_core_proj_idem h
  have hcomm : Commute T E := commute_pow_self T (4 * k)
  have hcomm1 : Commute T (1 - E) := commute_one_sub_right hcomm
  constructor
  · calc (T * E) * (T * (1 - E))
        = T * (E * T) * (1 - E) := by simp only [mul_assoc]
      _ = T * (T * E) * (1 - E) := by rw [hcomm.eq]
      _ = T * T * (E * (1 - E)) := by simp only [mul_assoc]
      _ = T * T * 0 := by rw [mul_sub, mul_one, hE.eq, sub_self]
      _ = 0 := mul_zero _
  · calc (T * (1 - E)) * (T * E)
        = T * ((1 - E) * T) * E := by simp only [mul_assoc]
      _ = T * (T * (1 - E)) * E := by rw [hcomm1.eq]
      _ = T * T * ((1 - E) * E) := by simp only [mul_assoc]
      _ = T * T * 0 := by rw [sub_mul, one_mul, hE.eq, sub_self]
      _ = 0 := mul_zero _

end DrazinTheory

section FourthRootUnification

variable (R : Type*) [CommRing R] [Invertible (2 : R)] {A : Type*} [Ring A] [Algebra R A]

private theorem half_two_smul (x : A) : (⅟(2 : R)) • (x + x) = x := by
  rw [← two_smul R x, smul_smul, invOf_mul_self, one_smul]

private theorem half_mul_half_two_smul (x y z : A) (h : x * y = z + z) :
    ((⅟(2 : R)) • x) * ((⅟(2 : R)) • y) = (⅟(2 : R)) • z := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h, ← two_smul R z,
    smul_smul, smul_smul, mul_assoc, invOf_mul_self, mul_one]

def coreProjPlus (E S : A) : A :=
  (⅟(2 : R)) • (E + S)

def coreProjMinus (E S : A) : A :=
  (⅟(2 : R)) • (E - S)

theorem core_peirce_three {E S : A} (hE : IsIdempotentElem E)
    (hS2 : S * S = E) (hSE : S * E = S) (hES : E * S = S) :
    PeirceThree (coreProjPlus R E S) (coreProjMinus R E S) (1 - E) := by
  have h1 : (E + S) * (E + S) = (E + S) + (E + S) := by
    calc (E + S) * (E + S)
        = E * E + E * S + (S * E + S * S) := by noncomm_ring
      _ = E + S + (S + E) := by rw [hE.eq, hES, hSE, hS2]
      _ = (E + S) + (E + S) := by abel
  have h2 : (E - S) * (E - S) = (E - S) + (E - S) := by
    calc (E - S) * (E - S)
        = E * E - E * S - S * E + S * S := by noncomm_ring
      _ = E - S - S + E := by rw [hE.eq, hES, hSE, hS2]
      _ = (E - S) + (E - S) := by abel
  have hpm : (E + S) * (E - S) = 0 := by
    calc (E + S) * (E - S)
        = E * E - E * S + S * E - S * S := by noncomm_ring
      _ = E - S + S - E := by rw [hE.eq, hES, hSE, hS2]
      _ = 0 := by abel
  have hmp : (E - S) * (E + S) = 0 := by
    calc (E - S) * (E + S)
        = E * E + E * S - S * E - S * S := by noncomm_ring
      _ = E + S - S - E := by rw [hE.eq, hES, hSE, hS2]
      _ = 0 := by abel
  refine
    { idem_plus := half_mul_half_two_smul R (E + S) (E + S) (E + S) h1
      idem_minus := half_mul_half_two_smul R (E - S) (E - S) (E - S) h2
      idem_zero := idem_one_sub hE
      ortho_pm := by
        rw [coreProjPlus, coreProjMinus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hpm,
          smul_zero, smul_zero]
      ortho_mp := by
        rw [coreProjMinus, coreProjPlus, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hmp,
          smul_zero, smul_zero]
      ortho_pz := by
        rw [coreProjPlus, Algebra.smul_mul_assoc, mul_sub, mul_one, add_mul, hE.eq, hSE,
          sub_self, smul_zero]
      ortho_zp := by
        rw [coreProjPlus, Algebra.mul_smul_comm, sub_mul, one_mul, mul_add, hE.eq, hES,
          sub_self, smul_zero]
      ortho_mz := by
        rw [coreProjMinus, Algebra.smul_mul_assoc, mul_sub, mul_one, sub_mul, hE.eq, hSE,
          sub_self, smul_zero]
      ortho_zm := by
        rw [coreProjMinus, Algebra.mul_smul_comm, sub_mul, one_mul, mul_sub, hE.eq, hES,
          sub_self, smul_zero]
      sum_eq_one := by
        have hsum : coreProjPlus R E S + coreProjMinus R E S = E := by
          rw [coreProjPlus, coreProjMinus, ← smul_add]
          have hadd : (E + S) + (E - S) = E + E := by abel
          rw [hadd, half_two_smul]
        rw [hsum, add_sub_cancel] }

def fourthProjPlus (T : A) : A :=
  coreProjPlus R 1 (T ^ 2)

def fourthProjMinus (T : A) : A :=
  coreProjMinus R 1 (T ^ 2)

theorem fourth_root_peirce_two {T : A} (hT : IsFourthRootOfOne T) :
    PeirceTwo (fourthProjPlus R T) (fourthProjMinus R T) := by
  have hS2 : T ^ 2 * T ^ 2 = (1 : A) := by
    calc T ^ 2 * T ^ 2 = T ^ (2 + 2) := (pow_add T 2 2).symm
      _ = T ^ 4 := by norm_num
      _ = 1 := hT
  have h3 := core_peirce_three R (IsIdempotentElem.one : IsIdempotentElem (1 : A))
    hS2 (mul_one _) (one_mul _)
  have hsum : fourthProjPlus R T + fourthProjMinus R T = 1 := by
    have hz : (1 : A) - 1 = 0 := sub_self 1
    simpa [fourthProjPlus, fourthProjMinus, hz, add_zero] using h3.sum_eq_one
  exact ⟨h3.idem_plus, h3.idem_minus, h3.ortho_pm, h3.ortho_mp, hsum⟩

theorem fourth_root_comm_proj {T : A} :
    Commute T (fourthProjPlus R T) ∧ Commute T (fourthProjMinus R T) := by
  have hT2 : Commute T (T ^ 2) := commute_pow_self T 2
  constructor
  · exact ((Commute.one_right T).add_right hT2).smul_right (⅟(2 : R))
  · exact ((Commute.one_right T).sub_right hT2).smul_right (⅟(2 : R))

theorem fourth_root_unifies_hypercomplex_and_complex {T : A} (hT : IsFourthRootOfOne T) :
    let Pplus := fourthProjPlus R T
    let Pminus := fourthProjMinus R T
    let Tplus := T * Pplus
    let Tminus := T * Pminus
    T = Tplus + Tminus ∧
      Tplus * Tminus = 0 ∧ Tminus * Tplus = 0 ∧
      Tplus ^ 2 = Pplus ∧
      Tminus ^ 2 = -Pminus ∧
      T ^ 2 = Pplus - Pminus ∧
      T ^ 3 = Tplus - Tminus := by
  intro Pplus Pminus Tplus Tminus
  have hpeirce := fourth_root_peirce_two R hT
  have hcomm := fourth_root_comm_proj R (T := T)
  have hT_eq : T = Tplus + Tminus := by
    dsimp [Tplus, Tminus]
    rw [← mul_add, hpeirce.sum_eq_one, mul_one]
  have hpm : Tplus * Tminus = 0 := by
    dsimp [Tplus, Tminus]
    calc (T * Pplus) * (T * Pminus)
        = T * (Pplus * T) * Pminus := by simp only [mul_assoc]
      _ = T * (T * Pplus) * Pminus := by rw [hcomm.1.eq]
      _ = T * T * (Pplus * Pminus) := by simp only [mul_assoc]
      _ = 0 := by rw [hpeirce.ortho_pm, mul_zero]
  have hmp : Tminus * Tplus = 0 := by
    dsimp [Tplus, Tminus]
    calc (T * Pminus) * (T * Pplus)
        = T * (Pminus * T) * Pplus := by simp only [mul_assoc]
      _ = T * (T * Pminus) * Pplus := by rw [hcomm.2.eq]
      _ = T * T * (Pminus * Pplus) := by simp only [mul_assoc]
      _ = 0 := by rw [hpeirce.ortho_mp, mul_zero]
  have hT2_pm : T ^ 2 = Pplus - Pminus := by
    dsimp [Pplus, Pminus, fourthProjPlus, fourthProjMinus, coreProjPlus, coreProjMinus]
    rw [← smul_sub]
    have hsub : (1 + T ^ 2) - (1 - T ^ 2) = T ^ 2 + T ^ 2 := by abel
    rw [hsub, half_two_smul]
  have hTplus2 : Tplus ^ 2 = Pplus := by
    dsimp [Tplus]
    rw [sq, commute_mul_mul_idem hcomm.1 hpeirce.idem_plus]
    rw [hT2_pm, sub_mul, hpeirce.idem_plus.eq, hpeirce.ortho_mp, sub_zero]
  have hTminus2 : Tminus ^ 2 = -Pminus := by
    dsimp [Tminus]
    rw [sq, commute_mul_mul_idem hcomm.2 hpeirce.idem_minus]
    rw [hT2_pm, sub_mul, hpeirce.ortho_pm, hpeirce.idem_minus.eq, zero_sub]
  have hT3 : T ^ 3 = Tplus - Tminus := by
    calc T ^ 3 = T * T ^ 2 := by rw [pow_succ']
      _ = T * (Pplus - Pminus) := by rw [hT2_pm]
      _ = T * Pplus - T * Pminus := mul_sub _ _ _
  exact ⟨hT_eq, hpm, hmp, hTplus2, hTminus2, hT2_pm, hT3⟩

include R in
theorem fourth_root_iff_complex_hypercomplex (T : A) :
    IsFourthRootOfOne T ↔
      ∃ Pplus Pminus : A,
        PeirceTwo Pplus Pminus ∧
        Commute T Pplus ∧ Commute T Pminus ∧
        (T * Pplus) ^ 2 = Pplus ∧
        (T * Pminus) ^ 2 = -Pminus := by
  constructor
  · intro hT
    have h := fourth_root_unifies_hypercomplex_and_complex R hT
    exact ⟨fourthProjPlus R T, fourthProjMinus R T,
      fourth_root_peirce_two R hT,
      (fourth_root_comm_proj R).1, (fourth_root_comm_proj R).2,
      h.2.2.2.1, h.2.2.2.2.1⟩
  · rintro ⟨Pplus, Pminus, hpeirce, hc1, hc2, hp, hm⟩
    have hTplus2 : (T * Pplus) ^ 2 = Pplus := hp
    have hTminus2 : (T * Pminus) ^ 2 = -Pminus := hm
    have hpm : (T * Pplus) * (T * Pminus) = 0 := by
      calc (T * Pplus) * (T * Pminus)
          = T * (Pplus * T) * Pminus := by simp only [mul_assoc]
        _ = T * (T * Pplus) * Pminus := by rw [hc1.eq]
        _ = T * T * (Pplus * Pminus) := by simp only [mul_assoc]
        _ = 0 := by rw [hpeirce.ortho_pm, mul_zero]
    have hmp : (T * Pminus) * (T * Pplus) = 0 := by
      calc (T * Pminus) * (T * Pplus)
          = T * (Pminus * T) * Pplus := by simp only [mul_assoc]
        _ = T * (T * Pminus) * Pplus := by rw [hc2.eq]
        _ = T * T * (Pminus * Pplus) := by simp only [mul_assoc]
        _ = 0 := by rw [hpeirce.ortho_mp, mul_zero]
    have hT_eq : T = T * Pplus + T * Pminus := by
      rw [← mul_add, hpeirce.sum_eq_one, mul_one]
    have hT2 : T ^ 2 = Pplus - Pminus := by
      calc T ^ 2 = (T * Pplus + T * Pminus) * (T * Pplus + T * Pminus) := by
            rw [sq]; exact congrArg₂ (· * ·) hT_eq hT_eq
        _ = (T * Pplus) ^ 2 + (T * Pplus) * (T * Pminus) +
              ((T * Pminus) * (T * Pplus) + (T * Pminus) ^ 2) := by
            rw [sq, sq]; noncomm_ring
        _ = Pplus + (-Pminus) := by rw [hTplus2, hTminus2, hpm, hmp, add_zero, zero_add]
        _ = Pplus - Pminus := (sub_eq_add_neg _ _).symm
    calc T ^ 4
        = T ^ 2 * T ^ 2 := by rw [← pow_add]
      _ = (Pplus - Pminus) * (Pplus - Pminus) := by rw [hT2]
      _ = Pplus * Pplus - Pplus * Pminus - Pminus * Pplus + Pminus * Pminus := by noncomm_ring
      _ = Pplus - 0 - 0 + Pminus := by
          rw [hpeirce.idem_plus.eq, hpeirce.ortho_pm, hpeirce.ortho_mp, hpeirce.idem_minus.eq]
      _ = Pplus + Pminus := by abel
      _ = 1 := hpeirce.sum_eq_one

end FourthRootUnification

section FifthPowerAndGeneralDrazinUnification

variable (R : Type*) [CommRing R] [Invertible (2 : R)] {A : Type*} [Ring A] [Algebra R A]

def drazinProjPlus (T : A) (k : ℕ) : A :=
  coreProjPlus R (T ^ (4 * k)) (T ^ (4 * k + 2))

def drazinProjMinus (T : A) (k : ℕ) : A :=
  coreProjMinus R (T ^ (4 * k)) (T ^ (4 * k + 2))

def drazinProjZero (T : A) (k : ℕ) : A :=
  1 - T ^ (4 * k)

theorem drazin_fourth_root_peirce_three {T : A} {k : ℕ} (h : IsDrazinFourthRoot T k) :
    PeirceThree (drazinProjPlus R T k) (drazinProjMinus R T k) (drazinProjZero T k) := by
  have hE : IsIdempotentElem (T ^ (4 * k)) := drazin_core_proj_idem h
  have hle0 : k ≤ 4 * k := by omega
  have hS2 : T ^ (4 * k + 2) * T ^ (4 * k + 2) = T ^ (4 * k) := by
    rw [← pow_add]
    calc T ^ ((4 * k + 2) + (4 * k + 2))
        = T ^ (4 * k + 4 * (k + 1)) := by ring_nf
      _ = T ^ (4 * k) := drazin_fourth_root_pow_add_four_mul h hle0 (k + 1)
  have hle2 : k ≤ 4 * k + 2 := by omega
  have hSE : T ^ (4 * k + 2) * T ^ (4 * k) = T ^ (4 * k + 2) := by
    rw [← pow_add]
    exact drazin_fourth_root_pow_add_four_mul h hle2 k
  have hES : T ^ (4 * k) * T ^ (4 * k + 2) = T ^ (4 * k + 2) := by
    rw [(commute_pow_pow_self T (4 * k) (4 * k + 2)).eq]
    exact hSE
  exact core_peirce_three R hE hS2 hSE hES

theorem drazin_fourth_root_comm_proj (T : A) (k : ℕ) :
    Commute T (drazinProjPlus R T k) ∧
      Commute T (drazinProjMinus R T k) ∧
      Commute T (drazinProjZero T k) := by
  have h1 : Commute T (T ^ (4 * k)) := commute_pow_self T (4 * k)
  have h2 : Commute T (T ^ (4 * k + 2)) := commute_pow_self T (4 * k + 2)
  exact ⟨(h1.add_right h2).smul_right (⅟(2 : R)),
    (h1.sub_right h2).smul_right (⅟(2 : R)),
    commute_one_sub_right h1⟩

theorem drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent
    {T : A} {k : ℕ} (h : IsDrazinFourthRoot T k) (hk : 1 ≤ k) :
    let Pplus := drazinProjPlus R T k
    let Pminus := drazinProjMinus R T k
    let Pzero := drazinProjZero T k
    let Tplus := T * Pplus
    let Tminus := T * Pminus
    let N := T * Pzero
    T = Tplus + Tminus + N ∧
      Tplus * Tminus = 0 ∧ Tminus * Tplus = 0 ∧
      Tplus * N = 0 ∧ N * Tplus = 0 ∧
      Tminus * N = 0 ∧ N * Tminus = 0 ∧
      Tplus ^ 2 = Pplus ∧ IsTripotent Tplus ∧
      Tminus ^ 2 = -Pminus ∧ IsAntiTripotent Tminus ∧
      N ^ k = 0 ∧
      IsDrazinInverse T (Tplus - Tminus) k ∧
      Tplus - Tminus = T ^ (4 * k + 3) := by
  intro Pplus Pminus Pzero Tplus Tminus N
  have hpeirce := drazin_fourth_root_peirce_three R h
  have hcomm := drazin_fourth_root_comm_proj R T k
  have hle0 : k ≤ 4 * k := by omega
  have hT_eq : T = Tplus + Tminus + N := by
    dsimp [Tplus, Tminus, N]
    rw [← mul_add, ← mul_add, hpeirce.sum_eq_one, mul_one]
  have hortho : ∀ {P Q : A}, Commute T P → P * Q = 0 → (T * P) * (T * Q) = 0 := by
    intro P Q hc hPQ
    calc (T * P) * (T * Q)
        = T * (P * T) * Q := by simp only [mul_assoc]
      _ = T * (T * P) * Q := by rw [hc.eq]
      _ = T * T * (P * Q) := by simp only [mul_assoc]
      _ = 0 := by rw [hPQ, mul_zero]
  have hpm : Tplus * Tminus = 0 := hortho hcomm.1 hpeirce.ortho_pm
  have hmp : Tminus * Tplus = 0 := hortho hcomm.2.1 hpeirce.ortho_mp
  have hpz : Tplus * N = 0 := hortho hcomm.1 hpeirce.ortho_pz
  have hzp : N * Tplus = 0 := hortho hcomm.2.2 hpeirce.ortho_zp
  have hmz : Tminus * N = 0 := hortho hcomm.2.1 hpeirce.ortho_mz
  have hzm : N * Tminus = 0 := hortho hcomm.2.2 hpeirce.ortho_zm
  have hS_core : T ^ 2 * T ^ (4 * k) = T ^ (4 * k + 2) := by
    rw [← pow_add, add_comm 2]
  have hE_core : T ^ 2 * T ^ (4 * k + 2) = T ^ (4 * k) := by
    rw [← pow_add]
    calc T ^ (2 + (4 * k + 2))
        = T ^ (4 * k + 4 * 1) := by ring_nf
      _ = T ^ (4 * k) := drazin_fourth_root_pow_add_four_mul h hle0 1
  have hT2_Pplus : T ^ 2 * Pplus = Pplus := by
    dsimp [Pplus, drazinProjPlus, coreProjPlus]
    rw [Algebra.mul_smul_comm, mul_add, hS_core, hE_core, add_comm]
  have hT2_Pminus : T ^ 2 * Pminus = -Pminus := by
    dsimp [Pminus, drazinProjMinus, coreProjMinus]
    rw [Algebra.mul_smul_comm, mul_sub, hS_core, hE_core, ← smul_neg]
    congr 1
    abel
  have hTplus2 : Tplus ^ 2 = Pplus := by
    dsimp [Tplus]
    rw [sq, commute_mul_mul_idem hcomm.1 hpeirce.idem_plus, hT2_Pplus]
  have hTplus3 : IsTripotent Tplus := by
    change Tplus ^ 3 = Tplus
    calc Tplus ^ 3 = Tplus * Tplus ^ 2 := by rw [pow_succ']
      _ = (T * Pplus) * Pplus := by rw [hTplus2]
      _ = T * (Pplus * Pplus) := mul_assoc _ _ _
      _ = Tplus := by rw [hpeirce.idem_plus.eq]
  have hTminus2 : Tminus ^ 2 = -Pminus := by
    dsimp [Tminus]
    rw [sq, commute_mul_mul_idem hcomm.2.1 hpeirce.idem_minus, hT2_Pminus]
  have hTminus3 : IsAntiTripotent Tminus := by
    change Tminus ^ 3 = -Tminus
    calc Tminus ^ 3 = Tminus * Tminus ^ 2 := by rw [pow_succ']
      _ = (T * Pminus) * (-Pminus) := by rw [hTminus2]
      _ = -(T * (Pminus * Pminus)) := by rw [mul_neg, mul_assoc]
      _ = -Tminus := by rw [hpeirce.idem_minus.eq]
  have hN : N ^ k = 0 := drazin_radical_nilpotent h hk
  have hD_eq : Tplus - Tminus = T ^ (4 * k + 3) := by
    have hPdiff : Pplus - Pminus = T ^ (4 * k + 2) := by
      dsimp [Pplus, Pminus, drazinProjPlus, drazinProjMinus, coreProjPlus, coreProjMinus]
      rw [← smul_sub]
      have hsub : (T ^ (4 * k) + T ^ (4 * k + 2)) - (T ^ (4 * k) - T ^ (4 * k + 2)) =
          T ^ (4 * k + 2) + T ^ (4 * k + 2) := by abel
      rw [hsub, half_two_smul]
    calc Tplus - Tminus
        = T * (Pplus - Pminus) := (mul_sub _ _ _).symm
      _ = T * T ^ (4 * k + 2) := by rw [hPdiff]
      _ = T ^ (4 * k + 3) := (pow_succ' T (4 * k + 2)).symm
  have hD : IsDrazinInverse T (Tplus - Tminus) k := by
    rw [hD_eq]
    exact drazin_inverse_of_drazin_fourth_root h
  exact ⟨hT_eq, hpm, hmp, hpz, hzp, hmz, hzm, hTplus2, hTplus3, hTminus2, hTminus3, hN, hD, hD_eq⟩

theorem fifth_power_unifies_tripotent_and_antitripotent {T : A} (hT : IsFifthPowerIdempotent T) :
    let Pplus := drazinProjPlus R T 1
    let Pminus := drazinProjMinus R T 1
    let Pzero := drazinProjZero T 1
    let Tplus := T * Pplus
    let Tminus := T * Pminus
    PeirceThree Pplus Pminus Pzero ∧
      T * Pzero = 0 ∧
      T = Tplus + Tminus ∧
      Tplus * Tminus = 0 ∧ Tminus * Tplus = 0 ∧
      Tplus ^ 2 = Pplus ∧ IsTripotent Tplus ∧
      Tminus ^ 2 = -Pminus ∧ IsAntiTripotent Tminus ∧
      T ^ 2 = Pplus - Pminus ∧
      T ^ 3 = Tplus - Tminus ∧
      IsDrazinInverse T (T ^ 3) 1 := by
  have h1 : IsDrazinFourthRoot T 1 := by
    rw [IsDrazinFourthRoot, show 1 + 4 = 5 by norm_num, pow_one]
    exact hT
  obtain ⟨hsum3, hpm, hmp, _, _, _, _, hTplus2, hTplus3, hTminus2, hTminus3, hN, hD1, hD_eq7⟩ :=
    drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent R h1 le_rfl
  have hpeirce := drazin_fourth_root_peirce_three R h1
  have hzero : T * drazinProjZero T 1 = 0 := by
    simpa [pow_one] using hN
  have hT_eq : T = T * drazinProjPlus R T 1 + T * drazinProjMinus R T 1 := by
    calc T = T * drazinProjPlus R T 1 + T * drazinProjMinus R T 1 + T * drazinProjZero T 1 :=
          hsum3
      _ = T * drazinProjPlus R T 1 + T * drazinProjMinus R T 1 := by rw [hzero, add_zero]
  have hD_eq : T * drazinProjPlus R T 1 - T * drazinProjMinus R T 1 = T ^ 3 := by
    calc T * drazinProjPlus R T 1 - T * drazinProjMinus R T 1
        = T ^ (4 * 1 + 3) := hD_eq7
      _ = T ^ 5 * T ^ 2 := by rw [← pow_add]
      _ = T * T ^ 2 := by rw [hT]
      _ = T ^ 3 := (pow_succ' T 2).symm
  have hT2 : T ^ 2 = drazinProjPlus R T 1 - drazinProjMinus R T 1 := by
    symm
    dsimp [drazinProjPlus, drazinProjMinus, coreProjPlus, coreProjMinus]
    rw [← smul_sub]
    have hsub : (T ^ (4 * 1) + T ^ (4 * 1 + 2)) - (T ^ (4 * 1) - T ^ (4 * 1 + 2)) =
        T ^ (4 * 1 + 2) + T ^ (4 * 1 + 2) := by abel
    rw [hsub, half_two_smul]
    calc T ^ (4 * 1 + 2) = T ^ 5 * T := by rw [← pow_succ]
      _ = T * T := by rw [hT]
      _ = T ^ 2 := (sq T).symm
  have hT3 : T ^ 3 = T * drazinProjPlus R T 1 - T * drazinProjMinus R T 1 :=
    hD_eq.symm
  have hD : IsDrazinInverse T (T ^ 3) 1 := by
    rw [← hD_eq]
    exact hD1
  exact ⟨hpeirce, hzero, hT_eq, hpm, hmp, hTplus2, hTplus3, hTminus2, hTminus3, hT2, hT3, hD⟩

private theorem pow_add_four_of_tripotent {X : A} (hX : IsTripotent X)
    {k : ℕ} (hk : 1 ≤ k) : X ^ (k + 4) = X ^ k := by
  have h5 : X ^ 5 = X := by
    calc X ^ 5 = X ^ 3 * X ^ 2 := by rw [← pow_add]
      _ = X * X ^ 2 := by rw [hX]
      _ = X ^ 3 := (pow_succ' X 2).symm
      _ = X := hX
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr]
  calc X ^ (1 + r + 4)
      = X ^ (5 + r) := by ring_nf
    _ = X ^ 5 * X ^ r := pow_add _ _ _
    _ = X * X ^ r := by rw [h5]
    _ = X ^ (1 + r) := by rw [add_comm 1 r, ← pow_succ']

private theorem pow_add_four_of_antitripotent {Y : A} (hY : IsAntiTripotent Y)
    {k : ℕ} (hk : 1 ≤ k) : Y ^ (k + 4) = Y ^ k := by
  have h5 : Y ^ 5 = Y := by
    calc Y ^ 5 = Y ^ 3 * Y ^ 2 := by rw [← pow_add]
      _ = (-Y) * Y ^ 2 := by rw [hY]
      _ = -(Y * Y ^ 2) := neg_mul _ _
      _ = -(Y ^ 3) := by rw [← pow_succ']
      _ = -(-Y) := by rw [hY]
      _ = Y := neg_neg Y
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr]
  calc Y ^ (1 + r + 4)
      = Y ^ (5 + r) := by ring_nf
    _ = Y ^ 5 * Y ^ r := pow_add _ _ _
    _ = Y * Y ^ r := by rw [h5]
    _ = Y ^ (1 + r) := by rw [add_comm 1 r, ← pow_succ']

private theorem ortho_sum_pow_two {X Y : A} (hXY : X * Y = 0) (hYX : Y * X = 0)
    {m : ℕ} (hm : 1 ≤ m) : (X + Y) ^ m = X ^ m + Y ^ m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction r with
  | zero => simp
  | succ r ih =>
      have hX_mul_Y : X ^ (1 + r) * Y = 0 := by
        have h1r : 1 + r = r + 1 := add_comm 1 r
        rw [h1r, pow_succ, mul_assoc, hXY, mul_zero]
      have hY_mul_X : Y ^ (1 + r) * X = 0 := by
        have h1r : 1 + r = r + 1 := add_comm 1 r
        rw [h1r, pow_succ, mul_assoc, hYX, mul_zero]
      calc (X + Y) ^ (1 + (r + 1))
          = (X + Y) ^ (1 + r) * (X + Y) := by
              rw [show 1 + (r + 1) = (1 + r) + 1 by omega, pow_succ]
        _ = (X ^ (1 + r) + Y ^ (1 + r)) * (X + Y) := by rw [ih]
        _ = X ^ (1 + r) * X + X ^ (1 + r) * Y + Y ^ (1 + r) * X + Y ^ (1 + r) * Y := by
            noncomm_ring
        _ = X ^ (1 + (r + 1)) + Y ^ (1 + (r + 1)) := by
            rw [hX_mul_Y, hY_mul_X, add_zero, add_zero, ← add_assoc, ← pow_succ, ← pow_succ]

private theorem ortho_sum_pow_three {X Y Z : A}
    (hXY : X * Y = 0) (hYX : Y * X = 0)
    (hXZ : X * Z = 0) (hZX : Z * X = 0)
    (hYZ : Y * Z = 0) (hZY : Z * Y = 0)
    {m : ℕ} (hm : 1 ≤ m) : (X + Y + Z) ^ m = X ^ m + Y ^ m + Z ^ m := by
  have h1 : (X + Y) * Z = 0 := by rw [add_mul, hXZ, hYZ, add_zero]
  have h2 : Z * (X + Y) = 0 := by rw [mul_add, hZX, hZY, add_zero]
  rw [ortho_sum_pow_two h1 h2 hm, ortho_sum_pow_two hXY hYX hm]

include R in
theorem fifth_power_iff_tripotent_antitripotent (T : A) :
    IsFifthPowerIdempotent T ↔
      ∃ Tplus Tminus : A,
        T = Tplus + Tminus ∧
        Tplus * Tminus = 0 ∧ Tminus * Tplus = 0 ∧
        IsTripotent Tplus ∧ IsAntiTripotent Tminus := by
  constructor
  · intro hT
    obtain ⟨_, _, hT_eq, hpm, hmp, _, hTplus3, _, hTminus3, _, _, _⟩ :=
      fifth_power_unifies_tripotent_and_antitripotent R hT
    exact ⟨T * drazinProjPlus R T 1, T * drazinProjMinus R T 1,
      hT_eq, hpm, hmp, hTplus3, hTminus3⟩
  · rintro ⟨Tplus, Tminus, rfl, hpm, hmp, hp, hm⟩
    change (Tplus + Tminus) ^ 5 = Tplus + Tminus
    rw [ortho_sum_pow_two hpm hmp (by omega)]
    have h5p : Tplus ^ 5 = Tplus := by
      simpa using pow_add_four_of_tripotent hp (k := 1) le_rfl
    have h5m : Tminus ^ 5 = Tminus := by
      simpa using pow_add_four_of_antitripotent hm (k := 1) le_rfl
    rw [h5p, h5m]

include R in
theorem drazin_fourth_root_iff_tripotent_antitripotent_nilpotent
    (T : A) {k : ℕ} (hk : 1 ≤ k) :
    IsDrazinFourthRoot T k ↔
      ∃ Tplus Tminus N : A,
        T = Tplus + Tminus + N ∧
        Tplus * Tminus = 0 ∧ Tminus * Tplus = 0 ∧
        Tplus * N = 0 ∧ N * Tplus = 0 ∧
        Tminus * N = 0 ∧ N * Tminus = 0 ∧
        IsTripotent Tplus ∧ IsAntiTripotent Tminus ∧ N ^ k = 0 := by
  constructor
  · intro h
    obtain ⟨hT_eq, hpm, hmp, hpz, hzp, hmz, hzm, _, hTplus3, _, hTminus3, hN, _, _⟩ :=
      drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent R h hk
    exact ⟨T * drazinProjPlus R T k, T * drazinProjMinus R T k, T * drazinProjZero T k,
      hT_eq, hpm, hmp, hpz, hzp, hmz, hzm, hTplus3, hTminus3, hN⟩
  · rintro ⟨Tplus, Tminus, N, rfl, hpm, hmp, hpz, hzp, hmz, hzm, hp, hm, hN⟩
    change (Tplus + Tminus + N) ^ (k + 4) = (Tplus + Tminus + N) ^ k
    rw [ortho_sum_pow_three hpm hmp hpz hzp hmz hzm (by omega),
      ortho_sum_pow_three hpm hmp hpz hzp hmz hzm hk]
    have hNk4 : N ^ (k + 4) = 0 := by rw [pow_add, hN, zero_mul]
    rw [hN, hNk4, add_zero, add_zero,
      pow_add_four_of_tripotent hp hk,
      pow_add_four_of_antitripotent hm hk]

end FifthPowerAndGeneralDrazinUnification

section ConcreteWitnesses

/-- Constructive inhabitant of `PeirceTwo` over `ℤ`. -/
theorem peirce_two_unit : PeirceTwo (1 : ℤ) 0 :=
  ⟨IsIdempotentElem.one, show (0 : ℤ) * 0 = 0 by simp, by simp, by simp, by simp⟩

/-- Constructive inhabitant of `PeirceThree` over `ℤ`. -/
theorem peirce_three_unit : PeirceThree (1 : ℤ) 0 0 :=
  ⟨IsIdempotentElem.one, show (0 : ℤ) * 0 = 0 by simp, show (0 : ℤ) * 0 = 0 by simp,
    by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩

end ConcreteWitnesses

end InfoGeometry.PureMath.FourthAndFifthRootDrazin

#print axioms InfoGeometry.PureMath.FourthAndFifthRootDrazin.fourth_root_iff_complex_hypercomplex
#print axioms InfoGeometry.PureMath.FourthAndFifthRootDrazin.fifth_power_iff_tripotent_antitripotent
#print axioms InfoGeometry.PureMath.FourthAndFifthRootDrazin.drazin_fourth_root_iff_tripotent_antitripotent_nilpotent
#print axioms InfoGeometry.PureMath.FourthAndFifthRootDrazin.drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent
