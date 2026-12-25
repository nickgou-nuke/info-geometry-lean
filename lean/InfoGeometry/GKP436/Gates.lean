/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Integral modular gates on finite symplectic labels

The label module is `Fin 2 → ZMod d`, with column-vector convention. Its alternating
form is `x₀ y₁ - x₁ y₀`; thus its displayed matrix is `!![0, 1; -1, 0]`. This is the
sign convention used for the symplectic pairing in the GKP lattice construction.

`logicalAction` is the composite of mathlib's coefficient-reduction homomorphism
`SpecialLinearGroup.map` and its native column action `SpecialLinearGroup.toLin'`.
Its kernel is exactly the existing principal congruence subgroup `Gamma d`.
These algebraic results do not require `d` to be prime. Statements about a finite
label module use positive modulus; the kernel identity itself also holds at `d = 0`.

This module describes the symplectic action on labels. It does not construct a
phase-sensitive unitary Clifford group, a splitting of its extension, or a
`CliffordAlgebra` representation.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped MatrixGroups

namespace InfoGeometry.Arithmetic.GKPGates

section AlternatingForm

variable (R : Type*) [CommRing R]

/-- The native bilinear form with the paper's `x₀ y₁ - x₁ y₀` sign convention. -/
def symplecticForm : LinearMap.BilinForm R (Fin 2 → R) :=
  Matrix.toBilin' !![0, 1; -1, 0]

@[simp]
theorem symplecticForm_apply (v w : Fin 2 → R) :
    symplecticForm R v w = v 0 * w 1 - v 1 * w 0 := by
  simp [symplecticForm, Matrix.toBilin'_apply, Fin.sum_univ_two, sub_eq_add_neg]

theorem symplecticForm_isAlt : (symplecticForm R).IsAlt := by
  intro v
  rw [symplecticForm_apply]
  exact sub_eq_zero.mpr (mul_comm (v 0) (v 1))

theorem symplecticForm_swap (v w : Fin 2 → R) :
    symplecticForm R v w = -symplecticForm R w v := by
  simp only [symplecticForm_apply]
  rw [neg_sub, mul_comm (w 1) (v 0), mul_comm (w 0) (v 1)]

/-- The left radical is zero, including over rings of composite characteristic. -/
theorem symplecticForm_left_radical (v : Fin 2 → R) :
    (∀ w, symplecticForm R v w = 0) ↔ v = 0 := by
  constructor
  · intro h
    have h₀ := h ![0, 1]
    have h₁ := h ![1, 0]
    ext i
    fin_cases i
    · simpa using h₀
    · simpa using h₁
  · rintro rfl
    intro w
    simp

theorem symplecticForm_right_radical (v : Fin 2 → R) :
    (∀ w, symplecticForm R w v = 0) ↔ v = 0 := by
  constructor
  · intro h
    apply (symplecticForm_left_radical R v).mp
    intro w
    rw [symplecticForm_swap, h w, neg_zero]
  · rintro rfl
    intro w
    simp

/-- Nondegeneracy is stated with mathlib's native two-sided predicate. -/
theorem symplecticForm_nondegenerate : (symplecticForm R).Nondegenerate := by
  constructor
  · intro v h
    exact (symplecticForm_left_radical R v).mp h
  · intro v h
    exact (symplecticForm_right_radical R v).mp h

/-- In dimension two the alternating pairing scales by the determinant. -/
theorem symplecticForm_mulVec (M : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
    symplecticForm R (M *ᵥ v) (M *ᵥ w) = M.det * symplecticForm R v w := by
  simp only [symplecticForm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.det_fin_two]
  ring

theorem symplecticForm_smul (g : SL(2, R)) (v w : Fin 2 → R) :
    symplecticForm R (g • v) (g • w) = symplecticForm R v w := by
  simp only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
    symplecticForm_mulVec, Matrix.SpecialLinearGroup.det_coe, one_mul]

end AlternatingForm

section MatrixWitness

variable {R : Type*} [CommRing R]

/-- The native modular rotation after coefficient change to `R`. -/
def reducedS : Matrix (Fin 2) (Fin 2) R :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom R) ModularGroup.S

/-- The native modular upper shear after coefficient change to `R`. -/
def reducedT : Matrix (Fin 2) (Fin 2) R :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom R) ModularGroup.T

/-- The actual matrix products already differ in their `(0,0)` coefficient. -/
theorem reduction_S_T_noncommute [Nontrivial R] :
    reducedS (R := R) * reducedT ≠ reducedT * reducedS := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
  simp [reducedS, reducedT, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.map, ModularGroup.S, ModularGroup.T] at he

end MatrixWitness

/-- The logical labels form a module over `ZMod d`, with no primality assumption. -/
abbrev Label (d : ℕ) := Fin 2 → ZMod d

/-- Mathlib's native reduction homomorphism on determinant-one matrices. -/
abbrev reduction (d : ℕ) : SL(2, ℤ) →* SL(2, ZMod d) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod d))

/-- Reduction modulo `d`, followed by the native action on column vectors. -/
def logicalAction (d : ℕ) : SL(2, ℤ) →* (Label d ≃ₗ[ZMod d] Label d) :=
  (Matrix.SpecialLinearGroup.toLin' (n := Fin 2) (R := ZMod d)).comp (reduction d)

theorem logicalAction_apply (d : ℕ) (g : SL(2, ℤ)) (v : Label d) :
    logicalAction d g v = reduction d g • v := rfl

theorem logicalAction_apply_zero (d : ℕ) (g : SL(2, ℤ)) (v : Label d) :
    logicalAction d g v 0 = (g 0 0 : ZMod d) * v 0 + (g 0 1 : ZMod d) * v 1 := by
  change (∑ j : Fin 2, (g 0 j : ZMod d) * v j) = _
  rw [Fin.sum_univ_two]

theorem logicalAction_apply_one (d : ℕ) (g : SL(2, ℤ)) (v : Label d) :
    logicalAction d g v 1 = (g 1 0 : ZMod d) * v 0 + (g 1 1 : ZMod d) * v 1 := by
  change (∑ j : Fin 2, (g 1 j : ZMod d) * v j) = _
  rw [Fin.sum_univ_two]

theorem logicalAction_preserves (d : ℕ) (g : SL(2, ℤ)) (v w : Label d) :
    symplecticForm (ZMod d) (logicalAction d g v) (logicalAction d g w) =
      symplecticForm (ZMod d) v w := by
  rw [logicalAction_apply, logicalAction_apply]
  exact symplecticForm_smul (ZMod d) (reduction d g) v w

/-- Faithfulness of the native matrix action identifies its exact kernel. -/
theorem logicalAction_ker (d : ℕ) :
    (logicalAction d).ker = CongruenceSubgroup.Gamma d := by
  ext g
  change Matrix.SpecialLinearGroup.toLin' (reduction d g) = 1 ↔ reduction d g = 1
  constructor
  · intro h
    apply Matrix.SpecialLinearGroup.toLin'_injective
    simpa only [map_one] using h
  · intro h
    rw [h, map_one]

theorem logicalAction_trivial_iff (d : ℕ) (g : SL(2, ℤ)) :
    (∀ v : Label d, logicalAction d g v = v) ↔ g ∈ CongruenceSubgroup.Gamma d := by
  rw [← logicalAction_ker d]
  change (∀ v : Label d, logicalAction d g v = v) ↔ logicalAction d g = 1
  constructor
  · intro h
    exact LinearEquiv.ext h
  · intro h v
    rw [h]
    rfl

/-- Two integral gates have the same label action exactly on one congruence coset. -/
theorem logicalAction_eq_iff (d : ℕ) (g h : SL(2, ℤ)) :
    logicalAction d g = logicalAction d h ↔ g⁻¹ * h ∈ CongruenceSubgroup.Gamma d := by
  rw [← logicalAction_ker d]
  change logicalAction d g = logicalAction d h ↔ logicalAction d (g⁻¹ * h) = 1
  rw [map_mul, map_inv, inv_mul_eq_one]

/-- The exact kernel criterion in integer divisibility form. -/
theorem logicalAction_trivial_iff_dvd (d : ℕ) (g : SL(2, ℤ)) :
    (∀ v : Label d, logicalAction d g v = v) ↔
      (d : ℤ) ∣ g 0 0 - 1 ∧ (d : ℤ) ∣ g 0 1 ∧
      (d : ℤ) ∣ g 1 0 ∧ (d : ℤ) ∣ g 1 1 - 1 := by
  have sub_iff (a : ℤ) : (a : ZMod d) = 1 ↔ (d : ℤ) ∣ a - 1 := by
    simpa only [Int.cast_sub, Int.cast_one, sub_eq_zero] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) d)
  rw [logicalAction_trivial_iff, CongruenceSubgroup.Gamma_mem]
  simp only [sub_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The paper's `S = [[0,-1],[1,0]]` acts on a column by `(x,z) ↦ (-z,x)`. -/
theorem logicalAction_S (d : ℕ) (v : Label d) :
    logicalAction d ModularGroup.S v = ![-v 1, v 0] := by
  ext i
  fin_cases i
  · simpa [ModularGroup.S] using logicalAction_apply_zero d ModularGroup.S v
  · simpa [ModularGroup.S] using logicalAction_apply_one d ModularGroup.S v

/-- The upper shear acts on a column by `(x,z) ↦ (x+z,z)`. -/
theorem logicalAction_T (d : ℕ) (v : Label d) :
    logicalAction d ModularGroup.T v = ![v 0 + v 1, v 1] := by
  ext i
  fin_cases i
  · simpa [ModularGroup.T] using logicalAction_apply_zero d ModularGroup.T v
  · simpa [ModularGroup.T] using logicalAction_apply_one d ModularGroup.T v

theorem logicalAction_T_zpow (d : ℕ) (k : ℤ) (v : Label d) :
    logicalAction d (ModularGroup.T ^ k) v = ![v 0 + (k : ZMod d) * v 1, v 1] := by
  have hentry (i j : Fin 2) : (ModularGroup.T ^ k : SL(2, ℤ)) i j =
      (!![1, k; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j :=
    congrFun (congrFun (ModularGroup.coe_T_zpow k) i) j
  ext i
  fin_cases i
  · simpa [hentry] using logicalAction_apply_zero d (ModularGroup.T ^ k) v
  · simpa [hentry] using logicalAction_apply_one d (ModularGroup.T ^ k) v

/-- Order matters already on one qutrit's symplectic labels. -/
theorem logicalAction_S_T_noncommute :
    logicalAction 3 ModularGroup.S * logicalAction 3 ModularGroup.T ≠
      logicalAction 3 ModularGroup.T * logicalAction 3 ModularGroup.S := by
  intro h
  have he := congrArg (fun e : Label 3 ≃ₗ[ZMod 3] Label 3 => e ![1, 0] 0) h
  change logicalAction 3 ModularGroup.S (logicalAction 3 ModularGroup.T ![1, 0]) 0 =
    logicalAction 3 ModularGroup.T (logicalAction 3 ModularGroup.S ![1, 0]) 0 at he
  simp [logicalAction_S, logicalAction_T] at he

/-- The `d`th upper shear lies in the existing principal congruence subgroup. -/
theorem T_modulus_mem_Gamma (d : ℕ) :
    ModularGroup.T ^ (d : ℤ) ∈ CongruenceSubgroup.Gamma d := by
  simpa using
    (CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (d : ℤ) (d : ℤ) dvd_rfl)

theorem T_modulus_action_trivial (d : ℕ) (v : Label d) :
    logicalAction d (ModularGroup.T ^ (d : ℤ)) v = v :=
  (logicalAction_trivial_iff d (ModularGroup.T ^ (d : ℤ))).mpr
    (T_modulus_mem_Gamma d) v

/-- The same integral shear is nonidentity whenever the modulus is positive. -/
theorem T_modulus_ne_one {d : ℕ} (hd : 0 < d) :
    (ModularGroup.T ^ (d : ℤ) : SL(2, ℤ)) ≠ 1 := by
  intro h
  have hm := congrArg (fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ)) h
  rw [ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_one] at hm
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hm
  have hd0 : (d : ℤ) = 0 := by simpa using he
  exact (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hd)) hd0

/-- A positive modulus necessarily forgets some nonidentity integral gates. -/
theorem exists_nonidentity_trivial_action {d : ℕ} (hd : 0 < d) :
    ∃ g : SL(2, ℤ), g ≠ 1 ∧ ∀ v : Label d, logicalAction d g v = v := by
  exact ⟨ModularGroup.T ^ (d : ℤ), T_modulus_ne_one hd, T_modulus_action_trivial d⟩

end InfoGeometry.Arithmetic.GKPGates
