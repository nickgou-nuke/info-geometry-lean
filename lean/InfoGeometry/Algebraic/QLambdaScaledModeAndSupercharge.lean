/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.QCCRCuntzToeplitz
import InfoGeometry.OperatorAlgebra.QCCRCommutatorAnticommutator
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Two-Parameter `(q, λ)` Scaled Mode Projections and Characteristic-Free `sl(1|1)` Hodge-Peirce Supercharges

This module formalizes the `(q, λ)` operator family and characteristic-free `sl(1|1)`
Hodge-Peirce supercharge algebra from `chunk_25`–`chunk_30`:

1. **`QLambdaFamily`**: two-parameter cross-relation `a i * b j - q • (b j * a i) = δ_{ij} λ • 1`
   over `[CommRing R] [Ring A] [Algebra R A]`, separating `b` from `star a` with zero `StarRing`
   assumption.
2. **Mode projection defect & regime split**:
   - `modeProj_sq_defect`: `E_i^2 - λ E_i = q • (b_i^2 a_i^2)`.
   - `q = 0` (scaled Cuntz-Toeplitz): unconditional `E_i^2 = λ E_i` and `E_i E_j = 0` (`i ≠ j`).
   - `q = -1` (scaled CAR): `E_i^2 = λ E_i` under `a_i^2 = b_i^2 = 0`, multi-mode sum defect
     (both general off-diagonal form and symmetric `2 • ∑_{i < j}` form under intra-sector
     anticommutation), and the explicit `ℝ` counterexample showing `a^2 = b^2 = 0` cannot be dropped.
   - Bridges to `QCCROperators` (`lam = 1`, `b i = Q.a i`, `a i = star (Q.a i)`) and
     `QCCRCommutatorAnticommutator`.
3. **Characteristic-free `sl(1|1)` Hodge-Peirce supercharge algebra (`Sl11HodgePeirce`)**:
   - Over any `[Ring A]` (valid in characteristic `2`), nilpotent `a`, `aDag` yield Euler
     operator `E = a * aDag + aDag * a` and orthogonal quasi-idempotents `hodgePlus = a * aDag`,
     `hodgeMinus = aDag * a` satisfying `P_±^2 = E * P_±`, `[E, a] = 0`, `[E, aDag] = 0`.
   - Concrete `Matrix (Fin 2) (Fin 2) ℝ` witness.
   - Multi-mode contracted supercharges `Q_+ = ∑ Z_α a_α`, `Q_- = ∑ W_α aDag_α` with `Q_±^2 = 0`
     requiring both diagonal nilpotence (`a_α^2 = 0`) and off-diagonal anticommutation (verified
     char-2-safe, with an explicit `ZMod 2` countermodel when nilpotence is omitted), plus the
     `WeylCARSuperalgebra` singlet supercommutator identities.
-/

namespace InfoGeometry.Algebraic.QLambdaScaledModeAndSupercharge

open scoped BigOperators

/-! ## 1. Two-Parameter `(q, λ)` Family and Mode Projections -/

/-- A two-parameter `(q, λ)` cross-mode operator family `a_i b_j - q b_j a_i = λ δ_{ij} · 1`
over an associative `R`-algebra `A`, without requiring a star involution on `A`. -/
structure QLambdaFamily (ι R A : Type*) [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A] where
  a : ι → A
  b : ι → A
  q : R
  lam : R
  rel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then lam • (1 : A) else 0

namespace QLambdaFamily

section QLambda

variable {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A]

/-- The mode projection / number-like operator `E_i := b_i * a_i`. -/
def modeProj (F : QLambdaFamily ι R A) (i : ι) : A :=
  F.b i * F.a i

end QLambda

end QLambdaFamily

export QLambdaFamily (modeProj)

section QLambda

variable {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A]

/-- Diagonal cross-exchange rewrite `a_i * b_i = λ • 1 + q • (b_i * a_i)`. -/
theorem a_mul_b_diag (F : QLambdaFamily ι R A) (i : ι) :
    F.a i * F.b i = F.lam • (1 : A) + F.q • F.modeProj i := by
  have h := F.rel i i
  simp only [↓reduceIte] at h
  exact sub_eq_iff_eq_add.mp h

/-- Off-diagonal cross-exchange rewrite `a_i * b_j = q • (b_j * a_i)` for `i ≠ j`. -/
theorem a_mul_b_ne (F : QLambdaFamily ι R A) {i j : ι} (hij : i ≠ j) :
    F.a i * F.b j = F.q • (F.b j * F.a i) := by
  have h := F.rel i j
  simp only [hij, ↓reduceIte] at h
  exact sub_eq_zero.mp h

/-- Universal single-mode squaring defect:
`E_i^2 - λ E_i = q • (b_i^2 * a_i^2)`. -/
theorem modeProj_sq_defect (F : QLambdaFamily ι R A) (i : ι) :
    F.modeProj i * F.modeProj i - F.lam • F.modeProj i =
      F.q • (F.b i * F.b i * (F.a i * F.a i)) := by
  have hdiag : F.a i * F.b i = F.lam • (1 : A) + F.q • (F.b i * F.a i) := a_mul_b_diag F i
  have hcalc : F.modeProj i * F.modeProj i =
      F.lam • F.modeProj i + F.q • (F.b i * F.b i * (F.a i * F.a i)) := by
    calc
      F.modeProj i * F.modeProj i
          = F.b i * (F.a i * F.b i) * F.a i := by
            simp only [modeProj, mul_assoc]
      _ = F.b i * (F.lam • (1 : A) + F.q • (F.b i * F.a i)) * F.a i := by
            rw [hdiag]
      _ = (F.b i * (F.lam • (1 : A)) + F.b i * (F.q • (F.b i * F.a i))) * F.a i := by
            rw [mul_add]
      _ = F.b i * (F.lam • (1 : A)) * F.a i + F.b i * (F.q • (F.b i * F.a i)) * F.a i := by
            rw [add_mul]
      _ = F.lam • (F.b i * F.a i) + F.q • (F.b i * (F.b i * F.a i) * F.a i) := by
            rw [mul_smul_comm, smul_mul_assoc, mul_one, mul_smul_comm, smul_mul_assoc]
      _ = F.lam • F.modeProj i + F.q • (F.b i * F.b i * (F.a i * F.a i)) := by
            simp only [modeProj, mul_assoc]
  rw [hcalc, add_sub_cancel_left]

/-- Universal off-diagonal product:
`E_i * E_j = q • (b_i * b_j * (a_i * a_j))` for `i ≠ j`. -/
theorem modeProj_mul_ne (F : QLambdaFamily ι R A) {i j : ι} (hij : i ≠ j) :
    F.modeProj i * F.modeProj j = F.q • (F.b i * F.b j * (F.a i * F.a j)) := by
  calc
    F.modeProj i * F.modeProj j
        = F.b i * (F.a i * F.b j) * F.a j := by
          simp only [modeProj, mul_assoc]
    _ = F.b i * (F.q • (F.b j * F.a i)) * F.a j := by
          rw [a_mul_b_ne F hij]
    _ = F.q • (F.b i * (F.b j * F.a i) * F.a j) := by
          rw [mul_smul_comm, smul_mul_assoc]
    _ = F.q • (F.b i * F.b j * (F.a i * F.a j)) := by
          simp only [mul_assoc]

/-- Scaled Cuntz-Toeplitz regime (`q = 0`): unconditional homogeneous quasi-idempotence
`E_i^2 = λ E_i` with no intra-sector axioms. -/
theorem cuntz_modeProj_sq (F : QLambdaFamily ι R A) (hq : F.q = 0) (i : ι) :
    F.modeProj i * F.modeProj i = F.lam • F.modeProj i := by
  have h := modeProj_sq_defect F i
  rw [hq, zero_smul] at h
  exact sub_eq_zero.mp h

/-- Scaled Cuntz-Toeplitz regime (`q = 0`): off-diagonal orthogonality `E_i * E_j = 0`. -/
theorem cuntz_modeProj_ortho (F : QLambdaFamily ι R A) (hq : F.q = 0) {i j : ι} (hij : i ≠ j) :
    F.modeProj i * F.modeProj j = 0 := by
  rw [modeProj_mul_ne F hij, hq, zero_smul]

/-- Scaled Cuntz-Toeplitz regime (`q = 0`): any finite sum of mode projections is a
homogeneous quasi-idempotent `(∑ i ∈ s, E_i)^2 = λ • ∑ i ∈ s, E_i`. -/
theorem cuntz_sum_modeProj_sq (F : QLambdaFamily ι R A) (hq : F.q = 0) (s : Finset ι) :
    (∑ i ∈ s, F.modeProj i) ^ 2 = F.lam • (∑ i ∈ s, F.modeProj i) := by
  rw [sq, Finset.sum_mul_sum]
  have hterm : ∀ i ∈ s, ∑ j ∈ s, F.modeProj i * F.modeProj j = F.lam • F.modeProj i := by
    intro i hi
    have hsingle : ∀ j ∈ s, F.modeProj i * F.modeProj j =
        if j = i then F.lam • F.modeProj i else 0 := by
      intro j _
      split_ifs with hji
      · rw [hji]
        exact cuntz_modeProj_sq F hq i
      · exact cuntz_modeProj_ortho F hq (Ne.symm hji)
    rw [Finset.sum_congr rfl hsingle]
    simp [hi]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]

/-- Scaled CAR regime (`q = -1`): single-mode quasi-idempotence requires diagonal nilpotence
`a_i * a_i = 0` and `b_i * b_i = 0`. -/
theorem car_modeProj_sq (F : QLambdaFamily ι R A) (hq : F.q = -1) (i : ι)
    (ha : F.a i * F.a i = 0) (hb : F.b i * F.b i = 0) :
    F.modeProj i * F.modeProj i = F.lam • F.modeProj i := by
  have h := modeProj_sq_defect F i
  rw [hq, ha, hb, mul_zero, smul_zero] at h
  exact sub_eq_zero.mp h

/-- Scaled CAR regime (`q = -1`): with intra-sector pairwise anticommutation, distinct mode
projections commute: `E_i * E_j = E_j * E_i`. -/
theorem car_modeProj_comm (F : QLambdaFamily ι R A) (hq : F.q = -1) {i j : ι} (hij : i ≠ j)
    (ha : F.a i * F.a j + F.a j * F.a i = 0)
    (hb : F.b i * F.b j + F.b j * F.b i = 0) :
    F.modeProj i * F.modeProj j = F.modeProj j * F.modeProj i := by
  have ha' : F.a i * F.a j = -(F.a j * F.a i) := eq_neg_of_add_eq_zero_left ha
  have hb' : F.b i * F.b j = -(F.b j * F.b i) := eq_neg_of_add_eq_zero_left hb
  rw [modeProj_mul_ne F hij, modeProj_mul_ne F hij.symm, hq, neg_one_smul, neg_one_smul]
  rw [hb', ha', neg_mul_neg]

/-- Scaled CAR multi-mode sum defect (general off-diagonal form, without requiring intra-sector
anticommutation): `(∑ i ∈ s, E_i)^2 - λ • ∑ i ∈ s, E_i = ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else E_i E_j`. -/
theorem car_sum_modeProj_sq_defect (F : QLambdaFamily ι R A) (s : Finset ι)
    (hq : F.q = -1) (ha : ∀ i, F.a i * F.a i = 0) (hb : ∀ i, F.b i * F.b i = 0) :
    (∑ i ∈ s, F.modeProj i) ^ 2 - F.lam • (∑ i ∈ s, F.modeProj i) =
      ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else F.modeProj i * F.modeProj j := by
  rw [sq, Finset.sum_mul_sum]
  have hsplit : ∀ i ∈ s, ∑ j ∈ s, F.modeProj i * F.modeProj j =
      F.lam • F.modeProj i + ∑ j ∈ s, if i = j then 0 else F.modeProj i * F.modeProj j := by
    intro i hi
    have hadd : ∀ j ∈ s, F.modeProj i * F.modeProj j =
        (if j = i then F.lam • F.modeProj i else 0) +
          (if i = j then 0 else F.modeProj i * F.modeProj j) := by
      intro j _
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, add_zero]
        exact car_modeProj_sq F hq i (ha i) (hb i)
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib]
    simp [hi]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.smul_sum, add_sub_cancel_left]

/-- Scaled CAR multi-mode sum defect (symmetric ordered form `2 • ∑_{i < j} E_i E_j` under
explicit intra-sector anticommutation). -/
theorem car_sum_modeProj_sq_defect_ordered [LinearOrder ι] (F : QLambdaFamily ι R A)
    (s : Finset ι) (hq : F.q = -1)
    (ha_sq : ∀ i, F.a i * F.a i = 0) (hb_sq : ∀ i, F.b i * F.b i = 0)
    (ha_anti : ∀ i j, i ≠ j → F.a i * F.a j + F.a j * F.a i = 0)
    (hb_anti : ∀ i j, i ≠ j → F.b i * F.b j + F.b j * F.b i = 0) :
    (∑ i ∈ s, F.modeProj i) ^ 2 - F.lam • (∑ i ∈ s, F.modeProj i) =
      (2 : ℕ) • ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), F.modeProj i * F.modeProj j := by
  rw [car_sum_modeProj_sq_defect F s hq ha_sq hb_sq]
  have htrich : ∀ i j : ι,
      (if i = j then (0 : A) else F.modeProj i * F.modeProj j) =
        (if i < j then F.modeProj i * F.modeProj j else 0) +
          (if j < i then F.modeProj i * F.modeProj j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, ne_of_lt hlt, lt_asymm hlt]
    · simp
    · simp [hgt, ne_of_gt hgt, lt_asymm hgt]
  have hsum_split :
      (∑ i ∈ s, ∑ j ∈ s, if i = j then (0 : A) else F.modeProj i * F.modeProj j) =
        (∑ i ∈ s, ∑ j ∈ s, if i < j then F.modeProj i * F.modeProj j else 0) +
          (∑ i ∈ s, ∑ j ∈ s, if j < i then F.modeProj i * F.modeProj j else 0) := by
    simp_rw [htrich, Finset.sum_add_distrib]
  have hswap :
      (∑ i ∈ s, ∑ j ∈ s, if j < i then F.modeProj i * F.modeProj j else 0) =
        ∑ j ∈ s, ∑ i ∈ s, if j < i then F.modeProj j * F.modeProj i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro i _
    split_ifs with hji
    · exact car_modeProj_comm F hq (ne_of_gt hji)
        (ha_anti i j (ne_of_gt hji)) (hb_anti i j (ne_of_gt hji))
    · rfl
  have hfilter :
      (∑ i ∈ s, ∑ j ∈ s, if i < j then F.modeProj i * F.modeProj j else 0) =
        ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), F.modeProj i * F.modeProj j := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_filter]
  rw [hsum_split, hswap, hfilter, ← two_nsmul]

end QLambda

/-- Explicit `ℝ` counterexample at `q = -1`, `λ = 2`, `a = b = 1` proving that
`a * b + b * a = λ` alone does NOT yield `E^2 = λ E` without `a^2 = b^2 = 0`. -/
def countermodelQLambda : QLambdaFamily Unit ℝ ℝ where
  a := fun _ => 1
  b := fun _ => 1
  q := -1
  lam := 2
  rel := fun () () => by norm_num

/-- Countermodel theorem at `q = -1`: `a * b - (-1) • (b * a) = 2`, yet `(b * a)^2 ≠ 2 • (b * a)`. -/
theorem q_neg_one_countermodel :
    ∃ F : QLambdaFamily Unit ℝ ℝ,
      F.q = -1 ∧ F.lam = 2 ∧
        F.a () * F.b () - (-1 : ℝ) • (F.b () * F.a ()) = 2 ∧
        F.modeProj () * F.modeProj () ≠ F.lam • F.modeProj () := by
  refine ⟨countermodelQLambda, rfl, rfl, ?_, ?_⟩
  · dsimp [countermodelQLambda]
    norm_num
  · dsimp [countermodelQLambda, modeProj]
    norm_num

/-! ## 2. Bridges to `QCCROperators` and `QCCRCommutatorAnticommutator` -/

section QCCRBridge

open InfoGeometry.OperatorAlgebra.QCCRCuntzToeplitz
open InfoGeometry.OperatorAlgebra.QCCRCommutatorAnticommutator

variable {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A]

/-- Bridge from `QCCROperators` (where `star (Q.a i)` plays the role of `F.a i`,
`Q.a i` plays the role of `F.b i`, and `λ = 1`) into `QLambdaFamily`. -/
def ofQCCROperators [StarRing A] (Q : QCCROperators ι R A) : QLambdaFamily ι R A where
  a := fun i => star (Q.a i)
  b := Q.a
  q := Q.q
  lam := 1
  rel := fun i j => by
    have h := Q.q_commutation i j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, one_smul] at h ⊢
      exact sub_eq_iff_eq_add.mpr h
    · simp only [hij, ↓reduceIte, zero_add] at h ⊢
      exact sub_eq_zero.mpr h

theorem ofQCCROperators_lam [StarRing A] (Q : QCCROperators ι R A) :
    (ofQCCROperators Q).lam = 1 :=
  rfl

theorem ofQCCROperators_q [StarRing A] (Q : QCCROperators ι R A) :
    (ofQCCROperators Q).q = Q.q :=
  rfl

theorem ofQCCROperators_modeProj [StarRing A] (Q : QCCROperators ι R A) (i : ι) :
    (ofQCCROperators Q).modeProj i = Q.a i * star (Q.a i) :=
  rfl

/-- `QCCRCuntzToeplitz.P_vac` equals `1 - ∑ i, (ofQCCROperators Q).modeProj i`. -/
theorem P_vac_eq_one_sub_sum_modeProj [Fintype ι] [StarRing A] (Q : QCCROperators ι R A) :
    P_vac Q = 1 - ∑ i : ι, (ofQCCROperators Q).modeProj i :=
  rfl

/-- Off-diagonal `(q, λ)` pairs satisfy `QCCRCommutatorAnticommutator.QCommutes`. -/
theorem qlambda_offDiagonal_QCommutes (F : QLambdaFamily ι R A) {i j : ι} (hij : i ≠ j) :
    QCommutes F.q (F.a i) (F.b j) :=
  a_mul_b_ne F hij

/-- Off-diagonal `(q, λ)` pairs satisfy `(1 + q) • [a_i, b_j] = (q - 1) • {a_i, b_j}`. -/
theorem qlambda_offDiagonal_comm_anti_relation (F : QLambdaFamily ι R A)
    {i j : ι} (hij : i ≠ j) :
    (1 + F.q) • comm (F.a i) (F.b j) = (F.q - 1) • anti (F.a i) (F.b j) :=
  comm_anti_relation F.q (F.a i) (F.b j) (qlambda_offDiagonal_QCommutes F hij)

/-- Bridge to `QCCRCommutatorAnticommutator.qccr_offDiagonal_comm_anti_relation` via
`ofQCCROperators`. -/
theorem ofQCCROperators_offDiagonal_comm_anti [StarRing A]
    (Q : QCCROperators ι R A) {i j : ι} (hij : i ≠ j) :
    (1 + Q.q) • comm (star (Q.a i)) (Q.a j) = (Q.q - 1) • anti (star (Q.a i)) (Q.a j) :=
  qlambda_offDiagonal_comm_anti_relation (ofQCCROperators Q) hij

end QCCRBridge

/-! ## 3. Characteristic-Free `sl(1|1)` Hodge-Peirce Supercharge Algebra -/

/-- Characteristic-free `sl(1|1)` Hodge-Peirce data over any associative ring `A`
(valid even in characteristic `2` because `a * a = 0` and `aDag * aDag = 0` are explicit). -/
structure Sl11HodgePeirce (A : Type*) [Ring A] where
  a : A
  aDag : A
  ha : a * a = 0
  haD : aDag * aDag = 0

namespace Sl11HodgePeirce

variable {A : Type*} [Ring A]

/-- The `+` Hodge-Peirce component `P_+ := a * aDag`. -/
def hodgePlus (S : Sl11HodgePeirce A) : A :=
  S.a * S.aDag

/-- The `-` Hodge-Peirce component `P_- := aDag * a`. -/
def hodgeMinus (S : Sl11HodgePeirce A) : A :=
  S.aDag * S.a

/-- The Euler operator `E := a * aDag + aDag * a`. -/
def E (S : Sl11HodgePeirce A) : A :=
  S.a * S.aDag + S.aDag * S.a

theorem hodgePlus_add_hodgeMinus (S : Sl11HodgePeirce A) :
    S.hodgePlus + S.hodgeMinus = S.E :=
  rfl

theorem hodgePlus_mul_hodgeMinus (S : Sl11HodgePeirce A) :
    S.hodgePlus * S.hodgeMinus = 0 := by
  calc
    S.hodgePlus * S.hodgeMinus
        = S.a * (S.aDag * S.aDag) * S.a := by
          simp only [hodgePlus, hodgeMinus, mul_assoc]
    _ = S.a * 0 * S.a := by rw [S.haD]
    _ = 0 := by simp

theorem hodgeMinus_mul_hodgePlus (S : Sl11HodgePeirce A) :
    S.hodgeMinus * S.hodgePlus = 0 := by
  calc
    S.hodgeMinus * S.hodgePlus
        = S.aDag * (S.a * S.a) * S.aDag := by
          simp only [hodgeMinus, hodgePlus, mul_assoc]
    _ = S.aDag * 0 * S.aDag := by rw [S.ha]
    _ = 0 := by simp

theorem hodgePlus_sq (S : Sl11HodgePeirce A) :
    S.hodgePlus * S.hodgePlus = S.E * S.hodgePlus := by
  calc
    S.hodgePlus * S.hodgePlus
        = S.hodgePlus * S.hodgePlus + S.hodgeMinus * S.hodgePlus := by
          rw [S.hodgeMinus_mul_hodgePlus, add_zero]
    _ = S.E * S.hodgePlus := by
          rw [← add_mul, hodgePlus_add_hodgeMinus]

theorem hodgeMinus_sq (S : Sl11HodgePeirce A) :
    S.hodgeMinus * S.hodgeMinus = S.E * S.hodgeMinus := by
  calc
    S.hodgeMinus * S.hodgeMinus
        = S.hodgePlus * S.hodgeMinus + S.hodgeMinus * S.hodgeMinus := by
          rw [S.hodgePlus_mul_hodgeMinus, zero_add]
    _ = S.E * S.hodgeMinus := by
          rw [← add_mul, hodgePlus_add_hodgeMinus]

theorem E_mul_a (S : Sl11HodgePeirce A) :
    S.E * S.a = S.a * S.E := by
  calc
    S.E * S.a
        = S.a * S.aDag * S.a + S.aDag * (S.a * S.a) := by
          simp only [E, add_mul, mul_assoc]
    _ = S.a * S.aDag * S.a := by rw [S.ha, mul_zero, add_zero]
    _ = (S.a * S.a) * S.aDag + S.a * S.aDag * S.a := by rw [S.ha, zero_mul, zero_add]
    _ = S.a * S.E := by simp only [E, mul_add, mul_assoc]

theorem E_mul_aDag (S : Sl11HodgePeirce A) :
    S.E * S.aDag = S.aDag * S.E := by
  calc
    S.E * S.aDag
        = S.a * (S.aDag * S.aDag) + S.aDag * S.a * S.aDag := by
          simp only [E, add_mul, mul_assoc]
    _ = S.aDag * S.a * S.aDag := by rw [S.haD, mul_zero, zero_add]
    _ = S.aDag * S.a * S.aDag + (S.aDag * S.aDag) * S.a := by rw [S.haD, zero_mul, add_zero]
    _ = S.aDag * S.E := by simp only [E, mul_add, mul_assoc]

end Sl11HodgePeirce

/-! ### Concrete `Matrix (Fin 2) (Fin 2) ℝ` Witness -/

/-- Upper-triangular nilpotent witness `a = E_{12}` in `M₂(ℝ)`. -/
def matA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Lower-triangular nilpotent witness `aDag = E_{21}` in `M₂(ℝ)`. -/
def matADag : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem matA_mul_matA : matA * matA = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA, Matrix.mul_apply, Fin.sum_univ_two]

theorem matADag_mul_matADag : matADag * matADag = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matADag, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete `Sl11HodgePeirce` witness in `Matrix (Fin 2) (Fin 2) ℝ`. -/
def matSl11 : Sl11HodgePeirce (Matrix (Fin 2) (Fin 2) ℝ) where
  a := matA
  aDag := matADag
  ha := matA_mul_matA
  haD := matADag_mul_matADag

theorem matSl11_hodgePlus : matSl11.hodgePlus = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sl11HodgePeirce.hodgePlus, matSl11, matA, matADag,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem matSl11_hodgeMinus : matSl11.hodgeMinus = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sl11HodgePeirce.hodgeMinus, matSl11, matA, matADag,
    Matrix.mul_apply, Fin.sum_univ_two]

theorem matSl11_E : matSl11.E = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sl11HodgePeirce.E, matSl11, matA, matADag]

theorem matA_matADag_noncomm : matA * matADag ≠ matADag * matA := by
  intro h
  have h00 : (matA * matADag) 0 0 = (matADag * matA) 0 0 := congr_arg (fun M => M 0 0) h
  simp [matA, matADag, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ### Multi-Mode Contracted Supercharges `Q_+`, `Q_-` (Char-2 Safe) -/

/-- Multi-mode contracted supercharge data over any associative `[Ring A]`:
bosonic `Z_α, W_α` commute within each sector and commute with the fermionic generators
`a_β, aDag_β`, while the fermionic generators satisfy BOTH diagonal nilpotence (`a_α^2 = 0`,
`aDag_α^2 = 0`) and off-diagonal pairwise anticommutation. -/
structure MultiModeSuperchargeSystem (κ A : Type*) [DecidableEq κ] [Ring A] where
  Z : κ → A
  W : κ → A
  a : κ → A
  aDag : κ → A
  a_sq : ∀ α, a α * a α = 0
  aDag_sq : ∀ α, aDag α * aDag α = 0
  a_anti : ∀ α β, α ≠ β → a α * a β + a β * a α = 0
  aDag_anti : ∀ α β, α ≠ β → aDag α * aDag β + aDag β * aDag α = 0
  Z_comm : ∀ α β, Z α * Z β = Z β * Z α
  W_comm : ∀ α β, W α * W β = W β * W α
  Z_a_comm : ∀ α β, Z α * a β = a β * Z α
  W_aDag_comm : ∀ α β, W α * aDag β = aDag β * W α

namespace MultiModeSuperchargeSystem

variable {κ A : Type*} [DecidableEq κ] [Ring A]

/-- Contracted supercharge `Q_+ := ∑ α ∈ s, Z_α * a_α`. -/
def QPlus (M : MultiModeSuperchargeSystem κ A) (s : Finset κ) : A :=
  ∑ α ∈ s, M.Z α * M.a α

/-- Contracted supercharge `Q_- := ∑ α ∈ s, W_α * aDag_α`. -/
def QMinus (M : MultiModeSuperchargeSystem κ A) (s : Finset κ) : A :=
  ∑ α ∈ s, M.W α * M.aDag α

private theorem termPlus_sq_zero (M : MultiModeSuperchargeSystem κ A) (α : κ) :
    (M.Z α * M.a α) * (M.Z α * M.a α) = 0 := by
  calc
    (M.Z α * M.a α) * (M.Z α * M.a α)
        = M.Z α * (M.a α * M.Z α) * M.a α := by simp only [mul_assoc]
    _ = M.Z α * (M.Z α * M.a α) * M.a α := by rw [← M.Z_a_comm α α]
    _ = (M.Z α * M.Z α) * (M.a α * M.a α) := by simp only [mul_assoc]
    _ = 0 := by rw [M.a_sq α, mul_zero]

private theorem termPlus_anticomm (M : MultiModeSuperchargeSystem κ A) {α β : κ} (h : α ≠ β) :
    (M.Z α * M.a α) * (M.Z β * M.a β) + (M.Z β * M.a β) * (M.Z α * M.a α) = 0 := by
  have h1 : (M.Z α * M.a α) * (M.Z β * M.a β) = (M.Z α * M.Z β) * (M.a α * M.a β) := by
    calc
      (M.Z α * M.a α) * (M.Z β * M.a β)
          = M.Z α * (M.a α * M.Z β) * M.a β := by simp only [mul_assoc]
      _ = M.Z α * (M.Z β * M.a α) * M.a β := by rw [← M.Z_a_comm β α]
      _ = (M.Z α * M.Z β) * (M.a α * M.a β) := by simp only [mul_assoc]
  have h2 : (M.Z β * M.a β) * (M.Z α * M.a α) = (M.Z α * M.Z β) * (M.a β * M.a α) := by
    calc
      (M.Z β * M.a β) * (M.Z α * M.a α)
          = M.Z β * (M.a β * M.Z α) * M.a α := by simp only [mul_assoc]
      _ = M.Z β * (M.Z α * M.a β) * M.a α := by rw [← M.Z_a_comm α β]
      _ = (M.Z β * M.Z α) * (M.a β * M.a α) := by simp only [mul_assoc]
      _ = (M.Z α * M.Z β) * (M.a β * M.a α) := by rw [M.Z_comm β α]
  rw [h1, h2, ← mul_add, M.a_anti α β h, mul_zero]

private theorem termMinus_sq_zero (M : MultiModeSuperchargeSystem κ A) (α : κ) :
    (M.W α * M.aDag α) * (M.W α * M.aDag α) = 0 := by
  calc
    (M.W α * M.aDag α) * (M.W α * M.aDag α)
        = M.W α * (M.aDag α * M.W α) * M.aDag α := by simp only [mul_assoc]
    _ = M.W α * (M.W α * M.aDag α) * M.aDag α := by rw [← M.W_aDag_comm α α]
    _ = (M.W α * M.W α) * (M.aDag α * M.aDag α) := by simp only [mul_assoc]
    _ = 0 := by rw [M.aDag_sq α, mul_zero]

private theorem termMinus_anticomm (M : MultiModeSuperchargeSystem κ A) {α β : κ} (h : α ≠ β) :
    (M.W α * M.aDag α) * (M.W β * M.aDag β) + (M.W β * M.aDag β) * (M.W α * M.aDag α) = 0 := by
  have h1 : (M.W α * M.aDag α) * (M.W β * M.aDag β) =
      (M.W α * M.W β) * (M.aDag α * M.aDag β) := by
    calc
      (M.W α * M.aDag α) * (M.W β * M.aDag β)
          = M.W α * (M.aDag α * M.W β) * M.aDag β := by simp only [mul_assoc]
      _ = M.W α * (M.W β * M.aDag α) * M.aDag β := by rw [← M.W_aDag_comm β α]
      _ = (M.W α * M.W β) * (M.aDag α * M.aDag β) := by simp only [mul_assoc]
  have h2 : (M.W β * M.aDag β) * (M.W α * M.aDag α) =
      (M.W α * M.W β) * (M.aDag β * M.aDag α) := by
    calc
      (M.W β * M.aDag β) * (M.W α * M.aDag α)
          = M.W β * (M.aDag β * M.W α) * M.aDag α := by simp only [mul_assoc]
      _ = M.W β * (M.W α * M.aDag β) * M.aDag α := by rw [← M.W_aDag_comm α β]
      _ = (M.W β * M.W α) * (M.aDag β * M.aDag α) := by simp only [mul_assoc]
      _ = (M.W α * M.W β) * (M.aDag β * M.aDag α) := by rw [M.W_comm β α]
  rw [h1, h2, ← mul_add, M.aDag_anti α β h, mul_zero]

/-- Characteristic-free supercharge nilpotency `Q_+^2 = 0` (holds even in characteristic `2`
by `Finset.induction`, without dividing by `2`). -/
theorem QPlus_sq_zero (M : MultiModeSuperchargeSystem κ A) (s : Finset κ) :
    M.QPlus s * M.QPlus s = 0 := by
  induction s using Finset.induction with
  | empty => simp [QPlus]
  | @insert x s hx ih =>
    have hins : M.QPlus (insert x s) = M.Z x * M.a x + M.QPlus s := by
      simp [QPlus, Finset.sum_insert hx]
    rw [hins, mul_add, add_mul, add_mul, M.termPlus_sq_zero x, ih, zero_add, add_zero, add_comm]
    have hcross : (M.Z x * M.a x) * M.QPlus s + M.QPlus s * (M.Z x * M.a x) = 0 := by
      dsimp [QPlus]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero ?_
      intro α hα
      have hne : x ≠ α := fun heq => hx (heq ▸ hα)
      exact M.termPlus_anticomm hne
    exact hcross

/-- Characteristic-free supercharge nilpotency `Q_-^2 = 0` (holds even in characteristic `2`). -/
theorem QMinus_sq_zero (M : MultiModeSuperchargeSystem κ A) (s : Finset κ) :
    M.QMinus s * M.QMinus s = 0 := by
  induction s using Finset.induction with
  | empty => simp [QMinus]
  | @insert x s hx ih =>
    have hins : M.QMinus (insert x s) = M.W x * M.aDag x + M.QMinus s := by
      simp [QMinus, Finset.sum_insert hx]
    rw [hins, mul_add, add_mul, add_mul, M.termMinus_sq_zero x, ih, zero_add, add_zero, add_comm]
    have hcross : (M.W x * M.aDag x) * M.QMinus s + M.QMinus s * (M.W x * M.aDag x) = 0 := by
      dsimp [QMinus]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero ?_
      intro α hα
      have hne : x ≠ α := fun heq => hx (heq ▸ hα)
      exact M.termMinus_anticomm hne
    exact hcross

/-- Every multi-mode contracted supercharge system induces a characteristic-free
`Sl11HodgePeirce` package `(Q_+, Q_-)` with `P_+ = Q_+ Q_-`, `P_- = Q_- Q_+`, and
`E = {Q_+, Q_-}`. -/
def toSl11HodgePeirce (M : MultiModeSuperchargeSystem κ A) (s : Finset κ) :
    Sl11HodgePeirce A where
  a := M.QPlus s
  aDag := M.QMinus s
  ha := M.QPlus_sq_zero s
  haD := M.QMinus_sq_zero s

instance : Inhabited (MultiModeSuperchargeSystem PEmpty A) :=
  ⟨⟨PEmpty.elim, PEmpty.elim, PEmpty.elim, PEmpty.elim,
    fun α => PEmpty.elim α, fun α => PEmpty.elim α,
    fun α _ _ => PEmpty.elim α, fun α _ _ => PEmpty.elim α,
    fun α _ => PEmpty.elim α, fun α _ => PEmpty.elim α,
    fun α _ => PEmpty.elim α, fun α _ => PEmpty.elim α⟩⟩

end MultiModeSuperchargeSystem

/-- Concrete `1`-mode witness of `MultiModeSuperchargeSystem` in `M₂(ℝ)` with
`a = matA`, `aDag = matADag`, `Z = W = 1`. -/
def matMultiModeSupercharge : MultiModeSuperchargeSystem Unit (Matrix (Fin 2) (Fin 2) ℝ) where
  Z := fun _ => 1
  W := fun _ => 1
  a := fun _ => matA
  aDag := fun _ => matADag
  a_sq := fun _ => matA_mul_matA
  aDag_sq := fun _ => matADag_mul_matADag
  a_anti := fun () () h => False.elim (h rfl)
  aDag_anti := fun () () h => False.elim (h rfl)
  Z_comm := fun _ _ => rfl
  W_comm := fun _ _ => rfl
  Z_a_comm := fun _ _ => by simp
  W_aDag_comm := fun _ _ => by simp

/-- Characteristic-2 countermodel (`chunk_30`): in `ZMod 2`, `{a, a} = a * a + a * a = 0`
holds while `a * a = 1 ≠ 0`, proving diagonal nilpotence `a_α * a_α = 0` cannot be omitted
from `MultiModeSuperchargeSystem` or `Sl11HodgePeirce`. -/
theorem char2_anticomm_without_nilpotence_countermodel :
    (1 : ZMod 2) * 1 + 1 * 1 = 0 ∧ (1 : ZMod 2) * 1 ≠ 0 := by
  decide

/-! ### Singlet `sl(1|1)` Weyl-CAR Superalgebra Bridge (`chunk_29`–`chunk_30`) -/

/-- Full Weyl-CAR superalgebra data extending `MultiModeSuperchargeSystem` with the
deformation scale `λ ∈ R`, bosonic Weyl bracket `[W_β, Z_α] = λ δ_{αβ} · 1`,
fermionic CAR anticommutator `{a_α, aDag_β} = λ δ_{αβ} · 1`, and cross-sector commutation. -/
structure WeylCARSuperalgebra (κ R A : Type*) [DecidableEq κ] [CommRing R] [Ring A] [Algebra R A]
    extends MultiModeSuperchargeSystem κ A where
  lam : R
  WZ_comm : ∀ α β, W β * Z α - Z α * W β = if α = β then lam • (1 : A) else 0
  aaDag_anticomm : ∀ α β, a α * aDag β + aDag β * a α = if α = β then lam • (1 : A) else 0
  Z_aDag_comm : ∀ α β, Z α * aDag β = aDag β * Z α
  W_a_comm : ∀ α β, W α * a β = a β * W α

namespace WeylCARSuperalgebra

variable {κ R A : Type*} [DecidableEq κ] [CommRing R] [Ring A] [Algebra R A]

/-- Euler radial pairing `∑ α ∈ s, (Z_α W_α + aDag_α a_α)`. -/
def eulerRadial (S : WeylCARSuperalgebra κ R A) (s : Finset κ) : A :=
  ∑ α ∈ s, (S.Z α * S.W α + S.aDag α * S.a α)

/-- `{Q_+, aDag_γ} = λ • Z_γ` when `γ ∈ s`. -/
theorem anticomm_QPlus_aDag (S : WeylCARSuperalgebra κ R A) {s : Finset κ} {γ : κ} (hγ : γ ∈ s) :
    S.QPlus s * S.aDag γ + S.aDag γ * S.QPlus s = S.lam • S.Z γ := by
  dsimp [MultiModeSuperchargeSystem.QPlus]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ α ∈ s,
      (S.Z α * S.a α) * S.aDag γ + S.aDag γ * (S.Z α * S.a α) =
        if α = γ then S.lam • S.Z γ else 0 := by
    intro α _
    have hcomm : S.aDag γ * S.Z α = S.Z α * S.aDag γ := (S.Z_aDag_comm α γ).symm
    calc
      (S.Z α * S.a α) * S.aDag γ + S.aDag γ * (S.Z α * S.a α)
          = S.Z α * (S.a α * S.aDag γ) + (S.aDag γ * S.Z α) * S.a α := by
            simp only [mul_assoc]
      _ = S.Z α * (S.a α * S.aDag γ + S.aDag γ * S.a α) := by
            rw [hcomm, mul_assoc, ← mul_add]
      _ = S.Z α * (if α = γ then S.lam • (1 : A) else 0) := by
            rw [S.aaDag_anticomm α γ]
      _ = if α = γ then S.lam • S.Z γ else 0 := by
            split_ifs with hαγ
            · subst hαγ
              rw [mul_smul_comm, mul_one]
            · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm]
  simp [hγ]

/-- `{Q_-, a_γ} = λ • W_γ` when `γ ∈ s`. -/
theorem anticomm_QMinus_a (S : WeylCARSuperalgebra κ R A) {s : Finset κ} {γ : κ} (hγ : γ ∈ s) :
    S.QMinus s * S.a γ + S.a γ * S.QMinus s = S.lam • S.W γ := by
  dsimp [MultiModeSuperchargeSystem.QMinus]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ α ∈ s,
      (S.W α * S.aDag α) * S.a γ + S.a γ * (S.W α * S.aDag α) =
        if α = γ then S.lam • S.W γ else 0 := by
    intro α _
    have hcomm : S.a γ * S.W α = S.W α * S.a γ := (S.W_a_comm α γ).symm
    calc
      (S.W α * S.aDag α) * S.a γ + S.a γ * (S.W α * S.aDag α)
          = S.W α * (S.aDag α * S.a γ) + (S.a γ * S.W α) * S.aDag α := by
            simp only [mul_assoc]
      _ = S.W α * (S.a γ * S.aDag α + S.aDag α * S.a γ) := by
            rw [hcomm, mul_assoc, ← mul_add, add_comm (S.aDag α * S.a γ)]
      _ = S.W α * (if γ = α then S.lam • (1 : A) else 0) := by
            rw [S.aaDag_anticomm γ α]
      _ = if α = γ then S.lam • S.W γ else 0 := by
            by_cases hαγ : α = γ
            · subst hαγ
              simp only [↓reduceIte, mul_smul_comm, mul_one]
            · simp only [hαγ, Ne.symm hαγ, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  simp [hγ]

/-- `[Q_-, Z_γ] = λ • aDag_γ` when `γ ∈ s`. -/
theorem comm_QMinus_Z (S : WeylCARSuperalgebra κ R A) {s : Finset κ} {γ : κ} (hγ : γ ∈ s) :
    S.QMinus s * S.Z γ - S.Z γ * S.QMinus s = S.lam • S.aDag γ := by
  dsimp [MultiModeSuperchargeSystem.QMinus]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ α ∈ s,
      (S.W α * S.aDag α) * S.Z γ - S.Z γ * (S.W α * S.aDag α) =
        if α = γ then S.lam • S.aDag γ else 0 := by
    intro α _
    have hcomm : S.aDag α * S.Z γ = S.Z γ * S.aDag α := (S.Z_aDag_comm γ α).symm
    calc
      (S.W α * S.aDag α) * S.Z γ - S.Z γ * (S.W α * S.aDag α)
          = S.W α * (S.aDag α * S.Z γ) - S.Z γ * S.W α * S.aDag α := by
            simp only [mul_assoc]
      _ = (S.W α * S.Z γ - S.Z γ * S.W α) * S.aDag α := by
            rw [hcomm, ← mul_assoc, sub_mul]
      _ = (if γ = α then S.lam • (1 : A) else 0) * S.aDag α := by
            rw [S.WZ_comm γ α]
      _ = if α = γ then S.lam • S.aDag γ else 0 := by
            by_cases hαγ : α = γ
            · subst hαγ
              simp only [↓reduceIte, smul_mul_assoc, one_mul]
            · simp only [hαγ, Ne.symm hαγ, ↓reduceIte, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  simp [hγ]

/-- `[Q_+, W_γ] = -(λ • a_γ)` when `γ ∈ s`. -/
theorem comm_QPlus_W (S : WeylCARSuperalgebra κ R A) {s : Finset κ} {γ : κ} (hγ : γ ∈ s) :
    S.QPlus s * S.W γ - S.W γ * S.QPlus s = -(S.lam • S.a γ) := by
  dsimp [MultiModeSuperchargeSystem.QPlus]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ α ∈ s,
      (S.Z α * S.a α) * S.W γ - S.W γ * (S.Z α * S.a α) =
        if α = γ then -(S.lam • S.a γ) else 0 := by
    intro α _
    have hcomm : S.a α * S.W γ = S.W γ * S.a α := (S.W_a_comm γ α).symm
    have hWZ : S.Z α * S.W γ - S.W γ * S.Z α =
        -(if α = γ then S.lam • (1 : A) else 0) := by
      rw [← S.WZ_comm α γ]
      abel
    calc
      (S.Z α * S.a α) * S.W γ - S.W γ * (S.Z α * S.a α)
          = S.Z α * (S.a α * S.W γ) - S.W γ * S.Z α * S.a α := by
            simp only [mul_assoc]
      _ = (S.Z α * S.W γ - S.W γ * S.Z α) * S.a α := by
            rw [hcomm, ← mul_assoc, sub_mul]
      _ = (-(if α = γ then S.lam • (1 : A) else 0)) * S.a α := by
            rw [hWZ]
      _ = if α = γ then -(S.lam • S.a γ) else 0 := by
            split_ifs with hαγ
            · subst hαγ
              rw [neg_mul, smul_mul_assoc, one_mul]
            · rw [neg_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm]
  simp [hγ]

/-- Cartan-Euler pairing identity:
`(M.toSl11HodgePeirce s).E = {Q_+, Q_-} = λ • ∑ α ∈ s, (Z_α W_α + aDag_α a_α)`. -/
theorem euler_eq_lam_smul_eulerRadial (S : WeylCARSuperalgebra κ R A) (s : Finset κ) :
    (S.toMultiModeSuperchargeSystem.toSl11HodgePeirce s).E = S.lam • S.eulerRadial s := by
  dsimp [Sl11HodgePeirce.E, MultiModeSuperchargeSystem.toSl11HodgePeirce,
    MultiModeSuperchargeSystem.QPlus, MultiModeSuperchargeSystem.QMinus, eulerRadial]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := s) (t := s) (f := fun β α => (S.W β * S.aDag β) * (S.Z α * S.a α))]
  rw [← Finset.sum_add_distrib]
  have hinner : ∀ α ∈ s,
      (∑ β ∈ s, (S.Z α * S.a α) * (S.W β * S.aDag β)) +
        (∑ β ∈ s, (S.W β * S.aDag β) * (S.Z α * S.a α)) =
          S.lam • (S.Z α * S.W α + S.aDag α * S.a α) := by
    intro α hα
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ β ∈ s,
        (S.Z α * S.a α) * (S.W β * S.aDag β) + (S.W β * S.aDag β) * (S.Z α * S.a α) =
          if β = α then S.lam • (S.Z α * S.W α + S.aDag α * S.a α) else 0 := by
      intro β _
      have h1 : (S.Z α * S.a α) * (S.W β * S.aDag β) =
          (S.Z α * S.W β) * (S.a α * S.aDag β) := by
        calc
          (S.Z α * S.a α) * (S.W β * S.aDag β)
              = S.Z α * (S.a α * S.W β) * S.aDag β := by simp only [mul_assoc]
          _ = S.Z α * (S.W β * S.a α) * S.aDag β := by rw [← S.W_a_comm β α]
          _ = (S.Z α * S.W β) * (S.a α * S.aDag β) := by simp only [mul_assoc]
      have h2 : (S.W β * S.aDag β) * (S.Z α * S.a α) =
          (S.W β * S.Z α) * (S.aDag β * S.a α) := by
        calc
          (S.W β * S.aDag β) * (S.Z α * S.a α)
              = S.W β * (S.aDag β * S.Z α) * S.a α := by simp only [mul_assoc]
          _ = S.W β * (S.Z α * S.aDag β) * S.a α := by rw [← S.Z_aDag_comm α β]
          _ = (S.W β * S.Z α) * (S.aDag β * S.a α) := by simp only [mul_assoc]
      have hWZ : S.W β * S.Z α =
          S.Z α * S.W β + (if α = β then S.lam • (1 : A) else 0) := by
        rw [add_comm]
        exact eq_add_of_sub_eq (S.WZ_comm α β)
      have haaD : S.a α * S.aDag β =
          (if α = β then S.lam • (1 : A) else 0) - S.aDag β * S.a α :=
        eq_sub_of_add_eq (S.aaDag_anticomm α β)
      rw [h1, h2, hWZ, haaD]
      by_cases hβα : β = α
      · subst hβα
        simp only [↓reduceIte, mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
          smul_add]
        abel
      · have hαβ : α ≠ β := Ne.symm hβα
        simp only [hβα, hαβ, ↓reduceIte, zero_sub, add_zero, mul_neg]
        exact neg_add_cancel _
    rw [Finset.sum_congr rfl hterm]
    simp [hα]
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]

instance : Inhabited (WeylCARSuperalgebra PEmpty R A) :=
  ⟨⟨default, 0, fun α _ => PEmpty.elim α, fun α _ => PEmpty.elim α,
    fun α _ => PEmpty.elim α, fun α _ => PEmpty.elim α⟩⟩

end WeylCARSuperalgebra

/-- Concrete `λ = 0` classical-limit witness of `WeylCARSuperalgebra` in `M₂(ℝ)`. -/
def matWeylCARZero : WeylCARSuperalgebra Unit ℝ (Matrix (Fin 2) (Fin 2) ℝ) where
  toMultiModeSuperchargeSystem :=
    { Z := fun _ => 1
      W := fun _ => 1
      a := fun _ => matA
      aDag := fun _ => 0
      a_sq := fun _ => matA_mul_matA
      aDag_sq := fun _ => by simp
      a_anti := fun () () h => False.elim (h rfl)
      aDag_anti := fun () () h => False.elim (h rfl)
      Z_comm := fun _ _ => rfl
      W_comm := fun _ _ => rfl
      Z_a_comm := fun _ _ => by simp
      W_aDag_comm := fun _ _ => by simp }
  lam := 0
  WZ_comm := fun () () => by simp
  aaDag_anticomm := fun () () => by simp
  Z_aDag_comm := fun _ _ => by simp
  W_a_comm := fun _ _ => by simp

end InfoGeometry.Algebraic.QLambdaScaledModeAndSupercharge
