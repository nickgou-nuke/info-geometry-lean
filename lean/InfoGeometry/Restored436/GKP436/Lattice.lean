/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A rectangular GKP lattice and its actual symplectic-dual quotient

For a positive integer `d`, the stabilizer subgroup of the real plane is
`d ℤ × ℤ`. Its dual for `x₀ y₁ - x₁ y₀` is `ℤ × d⁻¹ ℤ`.
The quotient of the dual by the stabilizer is constructed using native
`AddSubgroup`, `QuotientAddGroup`, and `ZMod`. Its cardinality is `d²`.

This is the single-mode rectangular realization of the finite-label part of
arXiv:2407.03270, §II. No Hilbert-space representation or topology is assumed.
The quotient construction follows the existing `Digit436.LatticeIndex` owner.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.GKPLattice

abbrev Plane := Fin 2 → ℝ
abbrev IntegerPlane := Fin 2 → ℤ
abbrev Labels (d : ℕ) := Fin 2 → ZMod d

/-- The sign convention of the paper, evaluated on real column vectors. -/
def pairing (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

def stabilizerMap (d : ℕ) : IntegerPlane →+ Plane where
  toFun z := ![(d : ℝ) * z 0, z 1]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]

def dualMap (d : ℕ) : IntegerPlane →+ Plane where
  toFun z := ![z 0, (z 1 : ℝ) / d]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_div]

def stabilizer (d : ℕ) : AddSubgroup Plane := (stabilizerMap d).range

def dual (d : ℕ) : AddSubgroup Plane := (dualMap d).range

theorem dualMap_injective (d : ℕ) [NeZero d] : Function.Injective (dualMap d) := by
  intro x y h
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [dualMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have h1' : (x 1 : ℝ) = y 1 := (div_left_inj₀ hd).mp h1
  funext i
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1'

theorem pairing_dual_stabilizer (d : ℕ) [NeZero d] (x y : IntegerPlane) :
    pairing (dualMap d x) (stabilizerMap d y) =
      ((x 0 * y 1 - x 1 * y 0 : ℤ) : ℝ) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  simp only [pairing, dualMap, stabilizerMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub, Int.cast_mul]
  field_simp

/-- The range description is exactly the integer-valued symplectic dual. -/
theorem mem_dual_iff (d : ℕ) [NeZero d] (x : Plane) :
    x ∈ dual d ↔ ∀ y ∈ stabilizer d, ∃ k : ℤ, pairing x y = k := by
  constructor
  · rintro ⟨z, rfl⟩ y ⟨w, rfl⟩
    exact ⟨z 0 * w 1 - z 1 * w 0, pairing_dual_stabilizer d z w⟩
  · intro h
    obtain ⟨a, ha⟩ := h (stabilizerMap d ![0, 1]) ⟨![0, 1], rfl⟩
    obtain ⟨b, hb⟩ := h (stabilizerMap d ![1, 0]) ⟨![1, 0], rfl⟩
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    simp [pairing, stabilizerMap] at ha hb
    refine ⟨![a, -b], ?_⟩
    funext i
    fin_cases i
    · simpa [dualMap] using ha.symm
    · simp [dualMap]
      apply (div_eq_iff hd).2
      linarith

theorem stabilizer_le_dual (d : ℕ) [NeZero d] : stabilizer d ≤ dual d := by
  rintro x ⟨z, rfl⟩
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  refine ⟨fun i => (d : ℤ) * z i, ?_⟩
  ext i
  fin_cases i <;> simp [dualMap, stabilizerMap, hd]

/-- Integer coordinates on the real symplectic dual. -/
def coordinates (d : ℕ) [NeZero d] : dual d ≃+ IntegerPlane :=
  (AddMonoidHom.ofInjective (dualMap_injective d)).symm

@[simp] theorem dualMap_coordinates (d : ℕ) [NeZero d] (x : dual d) :
    dualMap d (coordinates d x) = x :=
  AddMonoidHom.apply_ofInjective_symm (dualMap_injective d) x

@[simp] theorem coordinates_dualMap (d : ℕ) [NeZero d] (z : IntegerPlane) :
    coordinates d ⟨dualMap d z, ⟨z, rfl⟩⟩ = z :=
  (AddMonoidHom.ofInjective (dualMap_injective d)).symm_apply_apply z

def reduce (d : ℕ) : IntegerPlane →+ Labels d where
  toFun z i := z i
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem reduce_surjective (d : ℕ) : Function.Surjective (reduce d) := by
  intro v
  choose z hz using fun i => ZMod.intCast_surjective (v i)
  exact ⟨z, funext hz⟩

/-- Logical labels of an actual dual-lattice point. -/
def label (d : ℕ) [NeZero d] : dual d →+ Labels d :=
  (reduce d).comp (coordinates d).toAddMonoidHom

@[simp] theorem label_dualMap (d : ℕ) [NeZero d] (z : IntegerPlane) :
    label d ⟨dualMap d z, ⟨z, rfl⟩⟩ = reduce d z := by
  simp [label]

theorem label_surjective (d : ℕ) [NeZero d] : Function.Surjective (label d) :=
  (reduce_surjective d).comp (coordinates d).surjective

/-- The stabilizer as a subgroup of the dual, not of a surrogate carrier. -/
def stabilizerInDual (d : ℕ) : AddSubgroup (dual d) :=
  (stabilizer d).comap (dual d).subtype

theorem dualMap_mem_stabilizer_iff (d : ℕ) [NeZero d] (z : IntegerPlane) :
    dualMap d z ∈ stabilizer d ↔ (d : ℤ) ∣ z 0 ∧ (d : ℤ) ∣ z 1 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  constructor
  · rintro ⟨w, hw⟩
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    simp [dualMap, stabilizerMap] at h0 h1
    constructor
    · refine ⟨w 0, ?_⟩
      exact_mod_cast h0.symm
    · refine ⟨w 1, ?_⟩
      have h : (z 1 : ℝ) = (d : ℝ) * w 1 := by
        rw [eq_div_iff hd] at h1
        linarith
      exact_mod_cast h
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![a, b], ?_⟩
    ext i
    fin_cases i <;> simp [dualMap, stabilizerMap, ha, hb, hd]

theorem label_eq_zero_iff (d : ℕ) [NeZero d] (x : dual d) :
    label d x = 0 ↔ (x : Plane) ∈ stabilizer d := by
  have hx : x = ⟨dualMap d (coordinates d x), ⟨coordinates d x, rfl⟩⟩ := by
    apply Subtype.ext
    exact (dualMap_coordinates d x).symm
  rw [hx, label_dualMap, dualMap_mem_stabilizer_iff]
  change (fun i => ((coordinates d x i : ℤ) : ZMod d)) = 0 ↔ _
  constructor
  · intro h
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h 0),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h 1)⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h0
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1

theorem stabilizerInDual_eq_ker (d : ℕ) [NeZero d] :
    stabilizerInDual d = (label d).ker := by
  ext x
  exact (label_eq_zero_iff d x).symm

/-- The actual symplectic-dual quotient, with its additive structure. -/
def quotientEquiv (d : ℕ) [NeZero d] :
    (dual d ⧸ stabilizerInDual d) ≃+ Labels d :=
  (QuotientAddGroup.quotientAddEquivOfEq (stabilizerInDual_eq_ker d)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (label d) (label_surjective d))

@[simp] theorem quotientEquiv_mk (d : ℕ) [NeZero d] (x : dual d) :
    quotientEquiv d (QuotientAddGroup.mk x) = label d x := rfl

theorem quotient_card (d : ℕ) [NeZero d] :
    Nat.card (dual d ⧸ stabilizerInDual d) = d ^ 2 := by
  rw [Nat.card_congr (quotientEquiv d).toEquiv, Nat.card_eq_fintype_card]
  simp [Labels, ZMod.card]

/-- The finite alternating pairing of logical labels. -/
def labelPairing {d : ℕ} (x y : Labels d) : ZMod d := x 0 * y 1 - x 1 * y 0

theorem labelPairing_reduce (d : ℕ) (x y : IntegerPlane) :
    labelPairing (reduce d x) (reduce d y) =
      ((x 0 * y 1 - x 1 * y 0 : ℤ) : ZMod d) := by
  simp [labelPairing, reduce]

/-- Nondegeneracy holds over every modulus, including composite moduli. -/
theorem labelPairing_nondegenerate (d : ℕ) (x : Labels d) :
    (∀ y, labelPairing x y = 0) ↔ x = 0 := by
  constructor
  · intro h
    have h0 := h ![0, 1]
    have h1 := h ![1, 0]
    simp [labelPairing] at h0 h1
    ext i
    fin_cases i <;> assumption
  · rintro rfl y
    simp [labelPairing]

/-- The real pairing of dual vectors has the expected denominator. -/
theorem pairing_dual_dual (d : ℕ) (x y : IntegerPlane) :
    pairing (dualMap d x) (dualMap d y) =
      ((x 0 * y 1 - x 1 * y 0 : ℤ) : ℝ) / d := by
  simp [pairing, dualMap]
  ring

/-- Vanishing of the finite pairing detects integrality of the real pairing. -/
theorem labelPairing_zero_iff_pairing_integral (d : ℕ) [NeZero d] (x y : dual d) :
    labelPairing (label d x) (label d y) = 0 ↔
      ∃ k : ℤ, pairing x y = k := by
  rcases x with ⟨x, ⟨u, rfl⟩⟩
  rcases y with ⟨y, ⟨v, rfl⟩⟩
  rw [label_dualMap, label_dualMap, labelPairing_reduce,
    ZMod.intCast_zmod_eq_zero_iff_dvd, pairing_dual_dual]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    field_simp
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h := (div_eq_iff hd).mp hk
    have h' : ((u 0 * v 1 - u 1 * v 0 : ℤ) : ℝ) = (d : ℝ) * k := by
      simpa only [mul_comm] using h
    exact_mod_cast h'

/-- Pairing with every dual vector is integral exactly for stabilizer points. -/
theorem pairing_integral_iff_stabilizer (d : ℕ) [NeZero d] (x : dual d) :
    (∀ y : dual d, ∃ k : ℤ, pairing x y = k) ↔ (x : Plane) ∈ stabilizer d := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h ⟨dualMap d ![0, 1], ⟨![0, 1], rfl⟩⟩
    obtain ⟨b, hb⟩ := h ⟨dualMap d ![1, 0], ⟨![1, 0], rfl⟩⟩
    simp [pairing, dualMap] at ha hb
    refine ⟨![a, -b], ?_⟩
    ext i
    fin_cases i
    · simp [stabilizerMap]
      field_simp at ha
      linarith
    · simpa [stabilizerMap] using (neg_eq_iff_eq_neg.mp hb).symm
  · rintro ⟨z, hz⟩ y
    obtain ⟨w, hw⟩ := y.property
    refine ⟨z 0 * w 1 - z 1 * w 0, ?_⟩
    rw [← hz, ← hw]
    have h := pairing_dual_stabilizer d w z
    simp only [pairing, Int.cast_sub, Int.cast_mul] at h ⊢
    nlinarith

end InfoGeometry.Arithmetic.GKPLattice
