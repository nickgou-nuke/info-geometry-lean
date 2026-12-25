/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.MajoranaGaudinArnoldBridge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete `sl₂(ℂ)⊗³` Infinitesimal Braid Realization and Confluent Logarithmic Master Potential

This module delivers the pure-mathematics realization of:

1. **Concrete `sl₂(ℂ)⊗³` Infinitesimal Braid Residues on `Matrix (Fin 8) (Fin 8) ℂ`**:
   - Explicit `2 × 2` Chevalley basis `(sl2H, sl2E, sl2F)` of `sl₂(ℂ)` and three-factor tensor
     embedding `siteOp : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 8) (Fin 8) ℂ`.
   - Split Casimir pair operators `sl2CasimirPair a b` instantiating
     `InfinitesimalBraidResidues 3 (Matrix (Fin 8) (Fin 8) ℂ)` (`symmetric`, `disjoint_commute`,
     `shared_commute`), together with pairwise commuting `8 × 8` rational Gaudin matrices
     `gaudinOperatorFamily z a` and explicit non-commutativity witnesses for both
     `Matrix (Fin 2) (Fin 2) ℂ` and `Matrix (Fin 8) (Fin 8) ℂ`.

2. **Multi-Variable Logarithmic Master Potential `masterPotential`**:
   - Real-analytic logarithmic master function `W(G, ε, Ω, t)` with integer multiplicities
     `Ω : Fin r → ℕ` on collision-free configurations.
   - `HasDerivAt` critical-locus characterization `∂_{t_i} W = 0` equivalent to vanishing of
     `masterPotentialResidual` (bridged directly to the complex confluent rational residual).
   - `HasDerivAt` Legendre-dual eigenvalue theorem `E_a = ∂_{ε_a} W` and exact critical-locus
     sum rules `∑ a, E_a = 2 * m / G` and `∑ a, ε a * E_a = (2 / G) * ∑ i, t i - m * ∑ a, Ω a + m * (m - 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.ConfluentKZGaudinPotential

open scoped BigOperators Matrix
open InfoGeometry.Canonical.KZLogarithmicConnection
open InfoGeometry.Canonical.ArnoldKZFlatnessBridge
open InfoGeometry.Canonical.MajoranaGaudinArnoldBridge

section Sl2TensorBraidRealization

/-- Standard Cartan element of `sl₂(ℂ)` in the defining `2 × 2` representation. -/
def sl2H : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, -(1 / 2 : ℂ)]

/-- Standard nilpositive root vector of `sl₂(ℂ)` in the defining `2 × 2` representation. -/
def sl2E : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Standard nilnegative root vector of `sl₂(ℂ)` in the defining `2 × 2` representation. -/
def sl2F : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem sl2_comm_h_e : bracket sl2H sl2E = sl2E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bracket, sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2_comm_h_f : bracket sl2H sl2F = -sl2F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bracket, sl2H, sl2F, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2_comm_e_f : bracket sl2E sl2F = (2 : ℂ) • sl2H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bracket, sl2E, sl2F, sl2H, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem sl2_mat2_noncomm : sl2E * sl2F ≠ sl2F * sl2E := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp only [sl2E, sl2F, Matrix.mul_apply, Fin.sum_univ_two] at h00
  norm_num at h00

/-- Canonical equivalence `(Fin 2 × Fin 2 × Fin 2) ≃ Fin 8`. -/
def fin8EquivFin2Cube : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
  (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2)).symm.trans
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv)

/-- Kronecker triple product `A ⊗ B ⊗ C` in `Matrix (Fin 8) (Fin 8) ℂ`. -/
def tensor3 (A B C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.reindex fin8EquivFin2Cube fin8EquivFin2Cube
    (Matrix.of fun i j => A i.1 j.1 * B i.2.1 j.2.1 * C i.2.2 j.2.2)

theorem tensor3_one : tensor3 1 1 1 = 1 := by
  unfold tensor3
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : fin8EquivFin2Cube.symm i ≠ fin8EquivFin2Cube.symm j :=
      fun h => hij (fin8EquivFin2Cube.symm.injective h)
    rcases hp : fin8EquivFin2Cube.symm i with ⟨i0, i1, i2⟩
    rcases hq : fin8EquivFin2Cube.symm j with ⟨j0, j1, j2⟩
    rw [hp, hq] at hne
    simp only [ne_eq, Prod.mk.injEq, not_and] at hne
    by_cases h0 : i0 = j0 <;> by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2
    · exact absurd h2 (hne h0 h1)
    · simp [hij, h0, h1, h2]
    · simp [hij, h0, h1]
    · simp [hij, h0, h1]
    · simp [hij, h0]
    · simp [hij, h0]
    · simp [hij, h0]
    · simp [hij, h0]

theorem tensor3_apply (A B C : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2 × Fin 2 × Fin 2) :
    tensor3 A B C (fin8EquivFin2Cube p) (fin8EquivFin2Cube q) =
      A p.1 q.1 * B p.2.1 q.2.1 * C p.2.2 q.2.2 := by
  simp [tensor3]

theorem tensor3_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    tensor3 A₁ B₁ C₁ * tensor3 A₂ B₂ C₂ =
      tensor3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  unfold tensor3
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ _ fin8EquivFin2Cube.symm]
  congr 1
  ext i j
  rcases i with ⟨i0, i1, i2⟩
  rcases j with ⟨j0, j1, j2⟩
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  symm
  calc
    (∑ k0 : Fin 2, A₁ i0 k0 * A₂ k0 j0) *
        (∑ k1 : Fin 2, B₁ i1 k1 * B₂ k1 j1) *
        (∑ k2 : Fin 2, C₁ i2 k2 * C₂ k2 j2)
      = (∑ k0 : Fin 2, ∑ k1 : Fin 2, (A₁ i0 k0 * A₂ k0 j0) * (B₁ i1 k1 * B₂ k1 j1)) *
          (∑ k2 : Fin 2, C₁ i2 k2 * C₂ k2 j2) := by
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
    _ = ∑ k0 : Fin 2, ∑ k1 : Fin 2, ∑ k2 : Fin 2,
          (A₁ i0 k0 * A₂ k0 j0) * (B₁ i1 k1 * B₂ k1 j1) * (C₁ i2 k2 * C₂ k2 j2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k0 _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k1 _ => ?_
            rw [Finset.mul_sum]
    _ = ∑ k0 : Fin 2, ∑ k1 : Fin 2, ∑ k2 : Fin 2,
          A₁ i0 k0 * B₁ i1 k1 * C₁ i2 k2 * (A₂ k0 j0 * B₂ k1 j1 * C₂ k2 j2) := by
            refine Finset.sum_congr rfl fun k0 _ => Finset.sum_congr rfl fun k1 _ =>
              Finset.sum_congr rfl fun k2 _ => ?_
            ring

theorem tensor3_add_left (A₁ A₂ B C : Matrix (Fin 2) (Fin 2) ℂ) :
    tensor3 (A₁ + A₂) B C = tensor3 A₁ B C + tensor3 A₂ B C := by
  ext i j
  simp only [tensor3, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.add_apply]
  ring

theorem tensor3_add_mid (A B₁ B₂ C : Matrix (Fin 2) (Fin 2) ℂ) :
    tensor3 A (B₁ + B₂) C = tensor3 A B₁ C + tensor3 A B₂ C := by
  ext i j
  simp only [tensor3, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.add_apply]
  ring

theorem tensor3_add_right (A B C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    tensor3 A B (C₁ + C₂) = tensor3 A B C₁ + tensor3 A B C₂ := by
  ext i j
  simp only [tensor3, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.add_apply]
  ring

theorem tensor3_smul_left (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    tensor3 (c • A) B C = c • tensor3 A B C := by
  ext i j
  simp only [tensor3, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem tensor3_smul_mid (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    tensor3 A (c • B) C = c • tensor3 A B C := by
  ext i j
  simp only [tensor3, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem tensor3_smul_right (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    tensor3 A B (c • C) = c • tensor3 A B C := by
  ext i j
  simp only [tensor3, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

theorem tensor3_zero_left (B C : Matrix (Fin 2) (Fin 2) ℂ) : tensor3 0 B C = 0 := by
  simpa using tensor3_smul_left 0 0 B C

theorem tensor3_zero_mid (A C : Matrix (Fin 2) (Fin 2) ℂ) : tensor3 A 0 C = 0 := by
  simpa using tensor3_smul_mid 0 A 0 C

theorem tensor3_zero_right (A B : Matrix (Fin 2) (Fin 2) ℂ) : tensor3 A B 0 = 0 := by
  simpa using tensor3_smul_right 0 A B 0

/-- Embedding of a `2 × 2` matrix into the `a`-th factor of `Matrix (Fin 8) (Fin 8) ℂ`. -/
def siteOp (a : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  match a with
  | ⟨0, _⟩ => tensor3 A 1 1
  | ⟨1, _⟩ => tensor3 1 A 1
  | ⟨2, _⟩ => tensor3 1 1 A

theorem site_op_one (a : Fin 3) : siteOp a 1 = 1 := by
  fin_cases a <;> simp [siteOp, tensor3_one]

theorem site_op_mul (a : Fin 3) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp a (A * B) = siteOp a A * siteOp a B := by
  fin_cases a <;> simp [siteOp, tensor3_mul]

theorem site_op_add (a : Fin 3) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp a (A + B) = siteOp a A + siteOp a B := by
  fin_cases a <;> simp [siteOp, tensor3_add_left, tensor3_add_mid, tensor3_add_right]

theorem site_op_smul (a : Fin 3) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp a (c • A) = c • siteOp a A := by
  fin_cases a <;> simp [siteOp, tensor3_smul_left, tensor3_smul_mid, tensor3_smul_right]

theorem site_op_zero (a : Fin 3) : siteOp a 0 = 0 := by
  fin_cases a <;> simp [siteOp, tensor3_zero_left, tensor3_zero_mid, tensor3_zero_right]

theorem site_op_neg (a : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp a (-A) = -siteOp a A := by
  simpa using site_op_smul a (-1) A

theorem site_op_sub (a : Fin 3) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp a (A - B) = siteOp a A - siteOp a B := by
  rw [sub_eq_add_neg, site_op_add, site_op_neg, ← sub_eq_add_neg]

theorem site_op_bracket (a : Fin 3) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    bracket (siteOp a A) (siteOp a B) = siteOp a (bracket A B) := by
  unfold bracket
  rw [← site_op_mul, ← site_op_mul, site_op_sub]

/-- Distinct tensor factors commute identically in `Matrix (Fin 8) (Fin 8) ℂ`. -/
theorem site_op_commute_distinct {a b : Fin 3} (hab : a ≠ b)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp a A * siteOp b B = siteOp b B * siteOp a A := by
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · simp [siteOp, tensor3_mul]
  · simp [siteOp, tensor3_mul]
  · simp [siteOp, tensor3_mul]
  · exact (hab rfl).elim
  · simp [siteOp, tensor3_mul]
  · simp [siteOp, tensor3_mul]
  · simp [siteOp, tensor3_mul]
  · exact (hab rfl).elim

theorem site_op_bracket_distinct {a b : Fin 3} (hab : a ≠ b)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    bracket (siteOp a A) (siteOp b B) = 0 := by
  unfold bracket
  rw [site_op_commute_distinct hab, sub_self]

/-- Explicit non-commutativity witness for `Matrix (Fin 8) (Fin 8) ℂ` on a single tensor site. -/
theorem sl2_mat8_noncomm :
    siteOp 0 sl2E * siteOp 0 sl2F ≠ siteOp 0 sl2F * siteOp 0 sl2E := by
  intro h
  have hbr : bracket (siteOp 0 sl2E) (siteOp 0 sl2F) = 0 := sub_eq_zero.mpr h
  rw [site_op_bracket, sl2_comm_e_f, site_op_smul] at hbr
  have h00 := congr_fun (congr_fun hbr 0) 0
  have he : fin8EquivFin2Cube (0, 0, 0) = 0 := by decide
  simp only [siteOp, tensor3, Matrix.smul_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply, smul_eq_mul] at h00
  have h00' : (2 : ℂ) * (sl2H (fin8EquivFin2Cube.symm 0).1 (fin8EquivFin2Cube.symm 0).1 *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (fin8EquivFin2Cube.symm 0).2.1
        (fin8EquivFin2Cube.symm 0).2.1 *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (fin8EquivFin2Cube.symm 0).2.2
        (fin8EquivFin2Cube.symm 0).2.2) = 0 := h00
  have hsymm : fin8EquivFin2Cube.symm 0 = (0, 0, 0) := by
    rw [← he, Equiv.symm_apply_apply]
  rw [hsymm] at h00'
  norm_num [sl2H] at h00'

/-- Split `sl₂(ℂ)` Casimir pair operator acting on tensor factors `a` and `b` in `Mat₈(ℂ)`. -/
def sl2CasimirPair (a b : Fin 3) : Matrix (Fin 8) (Fin 8) ℂ :=
  if a = b then 0
  else
    siteOp a sl2H * siteOp b sl2H +
      (1 / 2 : ℂ) • (siteOp a sl2E * siteOp b sl2F + siteOp a sl2F * siteOp b sl2E)

theorem sl2_casimir_pair_symm (a b : Fin 3) :
    sl2CasimirPair a b = sl2CasimirPair b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    simp only [sl2CasimirPair, hab, hba, ↓reduceIte]
    rw [site_op_commute_distinct hab sl2H sl2H,
      site_op_commute_distinct hab sl2E sl2F,
      site_op_commute_distinct hab sl2F sl2E,
      add_comm (siteOp b sl2F * siteOp a sl2E)]

private lemma mat_bracket_add_left {A : Type*} [Ring A] (x y z : A) :
    bracket (x + y) z = bracket x z + bracket y z := by
  unfold bracket; noncomm_ring

private lemma mat_bracket_add_right {A : Type*} [Ring A] (x y z : A) :
    bracket x (y + z) = bracket x y + bracket x z := by
  unfold bracket; noncomm_ring

private lemma mat_bracket_smul_left {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (x y : A) :
    bracket (c • x) y = c • bracket x y := by
  unfold bracket
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

private lemma mat_bracket_smul_right {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (x y : A) :
    bracket x (c • y) = c • bracket x y := by
  unfold bracket
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

private lemma mat_bracket_mul_left {A : Type*} [Ring A] (x y z : A) :
    bracket (x * y) z = x * bracket y z + bracket x z * y := by
  unfold bracket; noncomm_ring

private lemma mat_bracket_mul_right {A : Type*} [Ring A] (x y z : A) :
    bracket x (y * z) = bracket x y * z + y * bracket x z := by
  unfold bracket; noncomm_ring

private lemma mat_bracket_antisymm {A : Type*} [Ring A] (x y : A) :
    bracket x y = -bracket y x := by
  unfold bracket; noncomm_ring

private lemma sl2_casimir_pair_diag_inv_h {a b : Fin 3} (hab : a ≠ b) :
    bracket (siteOp a sl2H + siteOp b sl2H) (sl2CasimirPair a b) = 0 := by
  simp only [sl2CasimirPair, hab, ↓reduceIte]
  rw [mat_bracket_add_right, mat_bracket_smul_right, mat_bracket_add_right]
  have h1 : bracket (siteOp a sl2H + siteOp b sl2H) (siteOp a sl2H * siteOp b sl2H) = 0 := by
    rw [mat_bracket_mul_right, mat_bracket_add_left, mat_bracket_add_left,
      site_op_bracket, site_op_bracket_distinct hab.symm,
      site_op_bracket_distinct hab, site_op_bracket]
    simp [bracket, site_op_zero]
  have h2 : bracket (siteOp a sl2H + siteOp b sl2H) (siteOp a sl2E * siteOp b sl2F) = 0 := by
    rw [mat_bracket_mul_right, mat_bracket_add_left, mat_bracket_add_left,
      site_op_bracket, sl2_comm_h_e, site_op_bracket_distinct hab.symm,
      site_op_bracket_distinct hab, site_op_bracket, sl2_comm_h_f, site_op_neg]
    noncomm_ring
  have h3 : bracket (siteOp a sl2H + siteOp b sl2H) (siteOp a sl2F * siteOp b sl2E) = 0 := by
    rw [mat_bracket_mul_right, mat_bracket_add_left, mat_bracket_add_left,
      site_op_bracket, sl2_comm_h_f, site_op_neg, site_op_bracket_distinct hab.symm,
      site_op_bracket_distinct hab, site_op_bracket, sl2_comm_h_e]
    noncomm_ring
  rw [h1, h2, h3, add_zero, smul_zero, add_zero]

private lemma sl2_casimir_pair_diag_inv_e {a b : Fin 3} (hab : a ≠ b) :
    bracket (siteOp a sl2E + siteOp b sl2E) (sl2CasimirPair a b) = 0 := by
  simp only [sl2CasimirPair, hab, ↓reduceIte]
  rw [mat_bracket_add_right, mat_bracket_smul_right, mat_bracket_add_right]
  have heh : bracket sl2E sl2H = -sl2E := by
    rw [mat_bracket_antisymm, sl2_comm_h_e]
  have h1 : bracket (siteOp a sl2E + siteOp b sl2E) (siteOp a sl2H * siteOp b sl2H) =
      -(siteOp a sl2E * siteOp b sl2H + siteOp a sl2H * siteOp b sl2E) := by
    rw [mat_bracket_mul_right, mat_bracket_add_left, mat_bracket_add_left,
      site_op_bracket, heh, site_op_neg, site_op_bracket_distinct hab.symm,
      site_op_bracket_distinct hab, site_op_bracket, heh, site_op_neg]
    noncomm_ring
  have h2 : bracket (siteOp a sl2E + siteOp b sl2E) (siteOp a sl2E * siteOp b sl2F) =
      (2 : ℂ) • (siteOp a sl2E * siteOp b sl2H) := by
    rw [mat_bracket_mul_right, mat_bracket_add_left, mat_bracket_add_left,
      site_op_bracket, show bracket sl2E sl2E = 0 from by unfold bracket; exact sub_self _,
      site_op_bracket_distinct hab.symm, site_op_bracket_distinct hab, site_op_bracket,
      sl2_comm_e_f, site_op_smul, site_op_zero]
    simp [Algebra.mul_smul_comm]
  have h3 : bracket (siteOp a sl2E + siteOp b sl2E) (siteOp a sl2F * siteOp b sl2E) =
      (2 : ℂ) • (siteOp a sl2H * siteOp b sl2E) := by
    rw [mat_bracket_mul_right, mat_bracket_add_left, mat_bracket_add_left,
      site_op_bracket, sl2_comm_e_f, site_op_smul, site_op_bracket_distinct hab.symm,
      site_op_bracket_distinct hab, site_op_bracket,
      show bracket sl2E sl2E = 0 from by unfold bracket; exact sub_self _,
      site_op_zero]
    simp [Algebra.smul_mul_assoc]
  rw [h1, h2, h3, ← smul_add, smul_smul]
  norm_num

private lemma sl2_casimir_pair_diag_inv_f {a b : Fin 3} (hab : a ≠ b) :
    bracket (siteOp a sl2F + siteOp b sl2F) (sl2CasimirPair a b) = 0 := by
  simp only [sl2CasimirPair, hab, ↓reduceIte]
  rw [mat_bracket_add_right, mat_bracket_smul_right, mat_bracket_add_right]
  have hfh : bracket sl2F sl2H = sl2F := by
    rw [mat_bracket_antisymm, sl2_comm_h_f, neg_neg]
  have hfe : bracket sl2F sl2E = -((2 : ℂ) • sl2H) := by
    rw [mat_bracket_antisymm, sl2_comm_e_f]
  have h1 : bracket (siteOp a sl2F + siteOp b sl2F) (siteOp a sl2H * siteOp b sl2H) =
      siteOp a sl2F * siteOp b sl2H + siteOp a sl2H * siteOp b sl2F := by
    rw [mat_bracket_mul_right, mat_bracket_add_left, mat_bracket_add_left,
      site_op_bracket, hfh, site_op_bracket_distinct hab.symm,
      site_op_bracket_distinct hab, site_op_bracket, hfh]
    noncomm_ring
  have h2 : bracket (siteOp a sl2F + siteOp b sl2F) (siteOp a sl2E * siteOp b sl2F) =
      -((2 : ℂ) • (siteOp a sl2H * siteOp b sl2F)) := by
    rw [mat_bracket_mul_right, mat_bracket_add_left, mat_bracket_add_left,
      site_op_bracket, hfe, site_op_neg, site_op_smul, site_op_bracket_distinct hab.symm,
      site_op_bracket_distinct hab, site_op_bracket,
      show bracket sl2F sl2F = 0 from by unfold bracket; exact sub_self _,
      site_op_zero]
    simp [Algebra.smul_mul_assoc]
  have h3 : bracket (siteOp a sl2F + siteOp b sl2F) (siteOp a sl2F * siteOp b sl2E) =
      -((2 : ℂ) • (siteOp a sl2F * siteOp b sl2H)) := by
    rw [mat_bracket_mul_right, mat_bracket_add_left, mat_bracket_add_left,
      site_op_bracket,
      show bracket sl2F sl2F = 0 from by unfold bracket; exact sub_self _,
      site_op_zero, site_op_bracket_distinct hab.symm,
      site_op_bracket_distinct hab, site_op_bracket, hfe, site_op_neg, site_op_smul]
    simp [Algebra.mul_smul_comm]
  rw [h1, h2, h3, smul_add, smul_neg, smul_neg, smul_smul, smul_smul]
  norm_num

private lemma sl2_casimir_pair_commutes_third {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    bracket (sl2CasimirPair a b) (siteOp c X) = 0 := by
  simp only [sl2CasimirPair, hab, ↓reduceIte]
  rw [mat_bracket_add_left, mat_bracket_smul_left, mat_bracket_add_left,
    mat_bracket_mul_left, mat_bracket_mul_left, mat_bracket_mul_left,
    site_op_bracket_distinct hac, site_op_bracket_distinct hbc,
    site_op_bracket_distinct hac, site_op_bracket_distinct hbc,
    site_op_bracket_distinct hac, site_op_bracket_distinct hbc]
  simp

/-- Shared-index infinitesimal braid relation for `sl2CasimirPair`. -/
theorem sl2_casimir_pair_shared_comm (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bracket (sl2CasimirPair i j) (sl2CasimirPair i k + sl2CasimirPair j k) = 0 := by
  have hsum : sl2CasimirPair i k + sl2CasimirPair j k =
      (siteOp i sl2H + siteOp j sl2H) * siteOp k sl2H +
        (1 / 2 : ℂ) • ((siteOp i sl2E + siteOp j sl2E) * siteOp k sl2F +
          (siteOp i sl2F + siteOp j sl2F) * siteOp k sl2E) := by
    simp only [sl2CasimirPair, hik, hjk, ↓reduceIte, add_mul, smul_add]
    abel
  rw [hsum, mat_bracket_add_right, mat_bracket_smul_right, mat_bracket_add_right,
    mat_bracket_mul_right, mat_bracket_mul_right, mat_bracket_mul_right]
  have hH_diag : bracket (sl2CasimirPair i j) (siteOp i sl2H + siteOp j sl2H) = 0 := by
    rw [mat_bracket_antisymm, sl2_casimir_pair_diag_inv_h hij, neg_zero]
  have hE_diag : bracket (sl2CasimirPair i j) (siteOp i sl2E + siteOp j sl2E) = 0 := by
    rw [mat_bracket_antisymm, sl2_casimir_pair_diag_inv_e hij, neg_zero]
  have hF_diag : bracket (sl2CasimirPair i j) (siteOp i sl2F + siteOp j sl2F) = 0 := by
    rw [mat_bracket_antisymm, sl2_casimir_pair_diag_inv_f hij, neg_zero]
  rw [hH_diag, hE_diag, hF_diag,
    sl2_casimir_pair_commutes_third hij hik hjk sl2H,
    sl2_casimir_pair_commutes_third hij hik hjk sl2F,
    sl2_casimir_pair_commutes_third hij hik hjk sl2E]
  simp

/-- Concrete `8 × 8` `sl₂(ℂ)⊗³` realization of `InfinitesimalBraidResidues 3 (Matrix (Fin 8) (Fin 8) ℂ)`. -/
def sl2BraidResidues : InfinitesimalBraidResidues 3 (Matrix (Fin 8) (Fin 8) ℂ) where
  residue := sl2CasimirPair
  symmetric := sl2_casimir_pair_symm
  disjoint_commute := by
    intro i j k l hij hkl hik hil hjk hjl
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp at hij hkl hik hil hjk hjl ⊢
  shared_commute := sl2_casimir_pair_shared_comm

/-- Concrete `(0, 1)` Casimir pair matrix in `Matrix (Fin 8) (Fin 8) ℂ`. -/
def sl2Casimir01 : Matrix (Fin 8) (Fin 8) ℂ := sl2CasimirPair 0 1

/-- Concrete `(1, 2)` Casimir pair matrix in `Matrix (Fin 8) (Fin 8) ℂ`. -/
def sl2Casimir12 : Matrix (Fin 8) (Fin 8) ℂ := sl2CasimirPair 1 2

/-- Non-commutativity of the constituent `8 × 8` Casimir pair operators themselves. -/
theorem sl2_mat8_casimir_noncomm :
    sl2Casimir01 * sl2Casimir12 ≠ sl2Casimir12 * sl2Casimir01 := by
  intro h
  have hbr : bracket (sl2CasimirPair 0 1) (sl2CasimirPair 1 2) = 0 := sub_eq_zero.mpr h
  have hrow := congr_fun (congr_fun hbr (fin8EquivFin2Cube (0, 0, 1)))
    (fin8EquivFin2Cube (1, 0, 0))
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [bracket, sl2CasimirPair, h01, h12, ↓reduceIte, siteOp, Matrix.sub_apply,
    Matrix.zero_apply] at hrow
  simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_add, smul_smul, tensor3_mul, mul_one, one_mul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tensor3_apply] at hrow
  norm_num [sl2H, sl2E, sl2F] at hrow

/-- The `8 × 8` rational Gaudin operator family constructed from `sl2BraidResidues`. -/
def gaudinOperatorFamily (z : Fin 3 → ℂ) (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℂ :=
  gaudinHamiltonian z sl2BraidResidues a

/-- Pairwise commutativity of the concrete `8 × 8` Gaudin operators for distinct punctures. -/
theorem gaudin_operator_family_commute (z : Fin 3 → ℂ) (hz : Function.Injective z)
    (a b : Fin 3) :
    gaudinOperatorFamily z a * gaudinOperatorFamily z b =
      gaudinOperatorFamily z b * gaudinOperatorFamily z a := by
  have hbr := gaudinHamiltonian_commute z hz sl2BraidResidues a b
  exact sub_eq_zero.mp hbr

/-- Non-triviality witness: at distinct punctures `z k = k`, `gaudinOperatorFamily z 0` is nonzero. -/
theorem gaudin_operator_family_nontrivial :
    gaudinOperatorFamily (fun k : Fin 3 => (k : ℂ)) 0 ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h (fin8EquivFin2Cube (0, 0, 0)))
    (fin8EquivFin2Cube (0, 0, 0))
  have hsum : (∑ b ∈ Finset.univ.filter (fun b : Fin 3 => b ≠ 0),
      (((0 : Fin 3) : ℂ) - (b : ℂ))⁻¹ • sl2CasimirPair 0 b) =
      (-1 : ℂ) • sl2CasimirPair 0 1 + (-(1 / 2 : ℂ)) • sl2CasimirPair 0 2 := by
    have hfilt : Finset.univ.filter (fun b : Fin 3 => b ≠ 0) = {1, 2} := by decide
    rw [hfilt, Finset.sum_pair (by decide)]
    norm_num
  have hval : gaudinOperatorFamily (fun k : Fin 3 => (k : ℂ)) 0 =
      (-1 : ℂ) • sl2CasimirPair 0 1 + (-(1 / 2 : ℂ)) • sl2CasimirPair 0 2 := by
    simpa [gaudinOperatorFamily, gaudinHamiltonian, sl2BraidResidues] using hsum
  rw [hval] at h00
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  simp only [sl2CasimirPair, h01, h02, ↓reduceIte, siteOp, tensor3_mul, mul_one, one_mul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, tensor3_apply] at h00
  norm_num [sl2H, sl2E, sl2F] at h00

end Sl2TensorBraidRealization

section MasterPotentialAndCriticalLocus

/-- Multi-variable logarithmic master potential
`W(G, ε, Ω, t) = (2/G) ∑_i t_i - ∑_i ∑_a Ω_a ln|t_i - ε_a| + ∑_{i<j} 2 ln|t_i - t_j|`. -/
def masterPotential {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ) (Ω : Fin r → ℕ)
    (t : Fin m → ℝ) : ℝ :=
  (2 / G) * (∑ i : Fin m, t i) -
    (∑ i : Fin m, ∑ a : Fin r, (Ω a : ℝ) * Real.log |t i - ε a|) +
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
      2 * Real.log |t i - t j|

/-- Real rational critical-locus residual at root `i`:
`1/G - ∑_a (Ω_a / 2) / (t_i - ε_a) + ∑_{j ≠ i} 1 / (t_i - t_j)`. -/
def masterPotentialResidual {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ) (Ω : Fin r → ℕ)
    (t : Fin m → ℝ) (i : Fin m) : ℝ :=
  1 / G -
    ∑ a : Fin r, (((Ω a : ℝ) / 2) / (t i - ε a)) +
    ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t i - t j)

/-- Exact bridge between `masterPotentialResidual` and the imported complex confluent
rational residual. -/
theorem master_potential_residual_coe_eq {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ)
    (Ω : Fin r → ℕ) (t : Fin m → ℝ) (i : Fin m) :
    (masterPotentialResidual G ε Ω t i : ℂ) =
      richardsonBetheResidual (G : ℂ) (fun a => (ε a : ℂ)) Ω
        (fun j => (t j : ℂ)) i (t i) := by
  unfold masterPotentialResidual richardsonBetheResidual
  push_cast
  rfl

/-- Legendre-dual eigenvalue `E_a = ∑_i Ω_a / (t_i - ε_a)` associated with pole `ε_a`. -/
def legendreDualEigenvalue {m r : ℕ} (t : Fin m → ℝ) (ε : Fin r → ℝ)
    (Ω : Fin r → ℕ) (a : Fin r) : ℝ :=
  ∑ i : Fin m, (Ω a : ℝ) / (t i - ε a)

private lemma has_deriv_at_log_abs_sub (c : ℝ) {x : ℝ} (hx : x ≠ c) :
    HasDerivAt (fun u : ℝ => Real.log |u - c|) ((x - c)⁻¹) x := by
  have hlin : HasDerivAt (fun u : ℝ => u - c) 1 x := by
    simpa using (hasDerivAt_id x).sub_const c
  have hlog : HasDerivAt (fun u : ℝ => Real.log (u - c)) (1 / (x - c)) x :=
    (hlin.log (sub_ne_zero.mpr hx))
  have heq : (fun u : ℝ => Real.log |u - c|) =ᶠ[nhds x]
      (fun u : ℝ => Real.log (u - c)) := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hnhds : ∀ᶠ u in nhds x, u - c < 0 :=
        (continuousAt_id.sub continuousAt_const).eventually_lt continuousAt_const
          (sub_neg.mpr hlt)
      filter_upwards [hnhds] with u hu
      rw [abs_of_neg hu, Real.log_neg_eq_log]
    · have hnhds : ∀ᶠ u in nhds x, 0 < u - c :=
        continuousAt_const.eventually_lt (continuousAt_id.sub continuousAt_const)
          (sub_pos.mpr hgt)
      filter_upwards [hnhds] with u hu
      rw [abs_of_pos hu]
  rw [one_div] at hlog
  exact hlog.congr_of_eventuallyEq heq

private lemma has_deriv_at_log_abs_const_sub (c : ℝ) {x : ℝ} (hx : x ≠ c) :
    HasDerivAt (fun u : ℝ => Real.log |c - u|) ((x - c)⁻¹) x := by
  have h := has_deriv_at_log_abs_sub c hx
  have heq : (fun u : ℝ => Real.log |c - u|) = (fun u : ℝ => Real.log |u - c|) := by
    funext u
    rw [abs_sub_comm]
  rw [heq]
  exact h

private lemma has_deriv_at_log_abs_sub_rev (c : ℝ) {x : ℝ} (hx : c ≠ x) :
    HasDerivAt (fun u : ℝ => Real.log |c - u|) (-(c - x)⁻¹) x := by
  have h := has_deriv_at_log_abs_const_sub c hx.symm
  convert h using 1
  rw [← inv_neg, neg_sub]

private lemma sum_update_has_deriv_at {m : ℕ} (t : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun τ : ℝ => ∑ k : Fin m, Function.update t i τ k) 1 (t i) := by
  have hsplit : (fun τ : ℝ => ∑ k : Fin m, Function.update t i τ k) =
      fun τ : ℝ => τ + ∑ k ∈ Finset.univ.erase i, t k := by
    funext τ
    rw [← Finset.add_sum_erase Finset.univ (fun k => Function.update t i τ k) (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsplit]
  simpa using (hasDerivAt_id (t i)).add_const (∑ k ∈ Finset.univ.erase i, t k)

private lemma has_deriv_at_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ k ∈ s, HasDerivAt (f k) (f' k) x) :
    HasDerivAt (fun u : ℝ => ∑ k ∈ s, f k u) (∑ k ∈ s, f' k) x := by
  classical
  induction s using Finset.induction with
  | empty => simp [hasDerivAt_const]
  | @insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Partial derivative of `masterPotential` with respect to root `t_i`. -/
theorem master_potential_has_deriv_at_root {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ)
    (Ω : Fin r → ℕ) (t : Fin m → ℝ) (i : Fin m)
    (hRootPole : ∀ a, t i ≠ ε a)
    (hRootDistinct : ∀ j, j ≠ i → t i ≠ t j) :
    HasDerivAt (fun τ : ℝ => masterPotential G ε Ω (Function.update t i τ))
      (2 * masterPotentialResidual G ε Ω t i) (t i) := by
  have hterm1 : HasDerivAt (fun τ : ℝ => (2 / G) * ∑ k : Fin m, Function.update t i τ k)
      (2 / G) (t i) := by
    simpa using (sum_update_has_deriv_at t i).const_mul (2 / G)
  have hterm2_fn :
      (fun τ : ℝ => ∑ k : Fin m, ∑ a : Fin r,
        (Ω a : ℝ) * Real.log |Function.update t i τ k - ε a|) =
      fun τ : ℝ =>
        (∑ a : Fin r, (Ω a : ℝ) * Real.log |τ - ε a|) +
          ∑ k ∈ Finset.univ.erase i, ∑ a : Fin r, (Ω a : ℝ) * Real.log |t k - ε a| := by
    funext τ
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hterm2 :
      HasDerivAt
        (fun τ : ℝ => ∑ k : Fin m, ∑ a : Fin r,
          (Ω a : ℝ) * Real.log |Function.update t i τ k - ε a|)
        (∑ a : Fin r, (Ω a : ℝ) / (t i - ε a)) (t i) := by
    rw [hterm2_fn]
    have hsum := has_deriv_at_sum_finset Finset.univ
      (fun a τ => (Ω a : ℝ) * Real.log |τ - ε a|)
      (fun a => (Ω a : ℝ) / (t i - ε a)) (t i) (fun a _ => by
        simpa [div_eq_mul_inv] using
          (has_deriv_at_log_abs_sub (ε a) (hRootPole a)).const_mul (Ω a : ℝ))
    exact hsum.add_const _
  -- Decompose the pair sum into `j = i` (`i < k`), `k = i` (`j < i`), and constant terms.
  let Slt := Finset.univ.filter (fun j : Fin m => j < i)
  let Sgt := Finset.univ.filter (fun k : Fin m => i < k)
  let pairFn : (Fin m → ℝ) → ℝ := fun u =>
    ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k),
      2 * Real.log |u j - u k|
  have hpair_split (τ : ℝ) :
      pairFn (Function.update t i τ) =
        (∑ k ∈ Sgt, 2 * Real.log |τ - t k|) +
          (∑ j ∈ Slt, 2 * Real.log |t j - τ|) +
          ∑ j ∈ Finset.univ.erase i,
            ∑ k ∈ (Finset.univ.filter (fun k : Fin m => j < k)).erase i,
              2 * Real.log |t j - t k| := by
    dsimp only [pairFn]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_term :
        (∑ k ∈ Finset.univ.filter (fun k : Fin m => i < k),
          2 * Real.log |Function.update t i τ i - Function.update t i τ k|) =
          ∑ k ∈ Sgt, 2 * Real.log |τ - t k| := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hik : k ≠ i := ne_of_gt (Finset.mem_filter.mp hk).2
      rw [Function.update_self, Function.update_of_ne hik]
    have hrest_term :
        (∑ j ∈ Finset.univ.erase i,
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k),
            2 * Real.log |Function.update t i τ j - Function.update t i τ k|) =
          (∑ j ∈ Slt, 2 * Real.log |t j - τ|) +
            ∑ j ∈ Finset.univ.erase i,
              ∑ k ∈ (Finset.univ.filter (fun k : Fin m => j < k)).erase i,
                2 * Real.log |t j - t k| := by
      have hsplit_j : ∀ j ∈ Finset.univ.erase i,
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k),
            2 * Real.log |Function.update t i τ j - Function.update t i τ k|) =
            (if j < i then 2 * Real.log |t j - τ| else 0) +
              ∑ k ∈ (Finset.univ.filter (fun k : Fin m => j < k)).erase i,
                2 * Real.log |t j - t k| := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [Function.update_of_ne hji]
        by_cases hlt : j < i
        · have hi_mem : i ∈ Finset.univ.filter (fun k : Fin m => j < k) := by
            simp [hlt]
          simp only [hlt, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ hi_mem, Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        · have hi_not : i ∉ Finset.univ.filter (fun k : Fin m => j < k) := by
            simp [hlt]
          simp only [hlt, ↓reduceIte, zero_add]
          rw [Finset.erase_eq_of_notMem hi_not]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := fun h => hi_not (h ▸ hk)
          rw [Function.update_of_ne hki]
      rw [Finset.sum_congr rfl hsplit_j, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.erase i).filter (fun j : Fin m => j < i) = Slt := by
        ext j
        simp only [Slt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          true_and, and_true]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
      rw [hfilt]
    rw [hi_term, hrest_term]
    ring
  have hSgt_deriv :
      HasDerivAt (fun τ : ℝ => ∑ k ∈ Sgt, 2 * Real.log |τ - t k|)
        (∑ k ∈ Sgt, 2 / (t i - t k)) (t i) := by
    refine has_deriv_at_sum_finset Sgt _ _ (t i) fun k hk => ?_
    have hki : k ≠ i := ne_of_gt (Finset.mem_filter.mp hk).2
    simpa [div_eq_mul_inv] using
      (has_deriv_at_log_abs_sub (t k) (hRootDistinct k hki)).const_mul 2
  have hSlt_deriv :
      HasDerivAt (fun τ : ℝ => ∑ j ∈ Slt, 2 * Real.log |t j - τ|)
        (∑ j ∈ Slt, 2 / (t i - t j)) (t i) := by
    refine has_deriv_at_sum_finset Slt _ _ (t i) fun j hj => ?_
    have hji : j ≠ i := ne_of_lt (Finset.mem_filter.mp hj).2
    simpa [div_eq_mul_inv] using
      (has_deriv_at_log_abs_const_sub (t j) (hRootDistinct j hji)).const_mul 2
  have hSlt_Sgt_disj : Disjoint Sgt Slt := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 : i < k := (Finset.mem_filter.mp hk1).2
    have h2 : k < i := (Finset.mem_filter.mp hk2).2
    exact lt_asymm h1 h2
  have hSlt_Sgt_union : Sgt ∪ Slt = Finset.univ.filter (fun j : Fin m => j ≠ i) := by
    ext j
    simp only [Sgt, Slt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
  have hpair_deriv :
      HasDerivAt (fun τ : ℝ => pairFn (Function.update t i τ))
        (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 2 / (t i - t j)) (t i) := by
    have hfn : (fun τ : ℝ => pairFn (Function.update t i τ)) =
        fun τ : ℝ =>
          (∑ k ∈ Sgt, 2 * Real.log |τ - t k|) +
            (∑ j ∈ Slt, 2 * Real.log |t j - τ|) +
            ∑ j ∈ Finset.univ.erase i,
              ∑ k ∈ (Finset.univ.filter (fun k : Fin m => j < k)).erase i,
                2 * Real.log |t j - t k| := by
      funext τ; exact hpair_split τ
    rw [hfn, ← hSlt_Sgt_union, Finset.sum_union hSlt_Sgt_disj]
    exact (hSgt_deriv.add hSlt_deriv).add_const _
  have htotal := (hterm1.sub hterm2).add hpair_deriv
  have hmfn : (fun τ : ℝ => masterPotential G ε Ω (Function.update t i τ)) =
      fun τ : ℝ =>
        (2 / G * ∑ k : Fin m, Function.update t i τ k -
          ∑ k : Fin m, ∑ a : Fin r, (Ω a : ℝ) * Real.log |Function.update t i τ k - ε a|) +
          pairFn (Function.update t i τ) := rfl
  rw [hmfn]
  convert htotal using 1
  unfold masterPotentialResidual
  rw [mul_add, mul_sub]
  congr 1
  · congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- Critical-locus equivalence: `∂_{t_i} W = 0` iff `masterPotentialResidual` vanishes at `i`. -/
theorem master_potential_critical_iff_residual {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ)
    (Ω : Fin r → ℕ) (t : Fin m → ℝ) (i : Fin m)
    (hRootPole : ∀ a, t i ≠ ε a)
    (hRootDistinct : ∀ j, j ≠ i → t i ≠ t j) :
    HasDerivAt (fun τ : ℝ => masterPotential G ε Ω (Function.update t i τ)) 0 (t i) ↔
      masterPotentialResidual G ε Ω t i = 0 := by
  have hd := master_potential_has_deriv_at_root G ε Ω t i hRootPole hRootDistinct
  constructor
  · intro h0
    have heq := h0.unique hd
    linarith
  · intro hres
    rw [hres, mul_zero] at hd
    exact hd

/-- Complex-cast critical-locus equivalence bridging directly to the imported complex
confluent rational residual. -/
theorem master_potential_critical_iff_complex_residual {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ)
    (Ω : Fin r → ℕ) (t : Fin m → ℝ)
    (hAvoid : ∀ i a, t i ≠ ε a)
    (hDistinct : Function.Injective t) :
    (∀ i : Fin m,
      HasDerivAt (fun τ : ℝ => masterPotential G ε Ω (Function.update t i τ)) 0 (t i)) ↔
      (∀ i : Fin m,
        richardsonBetheResidual (G : ℂ) (fun a => (ε a : ℂ)) Ω
          (fun j => (t j : ℂ)) i (t i) = 0) := by
  constructor
  · intro h i
    have hres := (master_potential_critical_iff_residual G ε Ω t i (hAvoid i)
      (fun j hji => fun heq => hji (hDistinct heq.symm))).mp (h i)
    rw [← master_potential_residual_coe_eq, hres, Complex.ofReal_zero]
  · intro h i
    have hres : masterPotentialResidual G ε Ω t i = 0 := by
      apply Complex.ofReal_injective
      rw [master_potential_residual_coe_eq, Complex.ofReal_zero]
      exact h i
    exact (master_potential_critical_iff_residual G ε Ω t i (hAvoid i)
      (fun j hji => fun heq => hji (hDistinct heq.symm))).mpr hres

/-- Legendre-dual eigenvalue derivative theorem: `∂_{ε_a} W = E_a`. -/
theorem master_potential_has_deriv_at_pole {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ)
    (Ω : Fin r → ℕ) (t : Fin m → ℝ) (a : Fin r)
    (hPoleRoot : ∀ i, t i ≠ ε a) :
    HasDerivAt (fun η : ℝ => masterPotential G (Function.update ε a η) Ω t)
      (legendreDualEigenvalue t ε Ω a) (ε a) := by
  have hfn :
      (fun η : ℝ => masterPotential G (Function.update ε a η) Ω t) =
      fun η : ℝ =>
        (2 / G) * (∑ i : Fin m, t i) -
          ((∑ i : Fin m, (Ω a : ℝ) * Real.log |t i - η|) +
            ∑ i : Fin m, ∑ b ∈ Finset.univ.erase a, (Ω b : ℝ) * Real.log |t i - ε b|) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            2 * Real.log |t i - t j| := by
    funext η
    unfold masterPotential
    congr 2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
  rw [hfn]
  have hsum :
      HasDerivAt (fun η : ℝ => ∑ i : Fin m, (Ω a : ℝ) * Real.log |t i - η|)
        (-legendreDualEigenvalue t ε Ω a) (ε a) := by
    unfold legendreDualEigenvalue
    rw [← Finset.sum_neg_distrib]
    refine has_deriv_at_sum_finset Finset.univ _ _ (ε a) fun i _ => ?_
    have hlog := (has_deriv_at_log_abs_sub_rev (t i) (hPoleRoot i)).const_mul (Ω a : ℝ)
    convert hlog using 1
    ring
  have hneg :=
    ((hasDerivAt_const (ε a) ((2 / G) * ∑ i : Fin m, t i)).sub
      (hsum.add_const
        (∑ i : Fin m, ∑ b ∈ Finset.univ.erase a, (Ω b : ℝ) * Real.log |t i - ε b|))).add_const
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
        2 * Real.log |t i - t j|)
  convert hneg using 1
  ring

private lemma antisymmetric_offdiag_sum_zero {m : ℕ} (t : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t i - t j)) = 0 := by
  have hswap :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t i - t j)) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t j - t i) := by
    have hfull : ∀ (f : Fin m → Fin m → ℝ),
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), f i j) =
          ∑ i : Fin m, ∑ j : Fin m, if j ≠ i then f i j else 0 := by
      intro f
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    rw [hfull, hfull, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp [ne_comm]
  have hsum_zero :
      2 * (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t i - t j)) = 0 := by
    calc
      2 * (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t i - t j))
        = (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t i - t j)) +
            (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t j - t i)) := by
              rw [← hswap, two_mul]
      _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
            (1 / (t i - t j) + 1 / (t j - t i)) := by
              simp_rw [← Finset.sum_add_distrib]
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
            rw [show t j - t i = -(t i - t j) by ring, div_neg, add_neg_cancel]
  linarith

private lemma weighted_offdiag_sum_eq {m : ℕ} (t : Fin m → ℝ)
    (ht : Function.Injective t) :
    (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), t i / (t i - t j)) =
      (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have hswap :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), t i / (t i - t j)) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), t j / (t j - t i) := by
    have hfull : ∀ (f : Fin m → Fin m → ℝ),
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), f i j) =
          ∑ i : Fin m, ∑ j : Fin m, if j ≠ i then f i j else 0 := by
      intro f
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    rw [hfull, hfull, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp [ne_comm]
  have hcard :
      (∑ i : Fin m, ∑ _j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), (1 : ℝ)) =
        (m : ℝ) * ((m : ℝ) - 1) := by
    have heach : ∀ i : Fin m,
        (Finset.univ.filter (fun j : Fin m => j ≠ i)).card = m - 1 := by
      intro i
      rw [show Finset.univ.filter (fun j : Fin m => j ≠ i) = Finset.univ.erase i by
        ext j; simp]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    simp_rw [Finset.sum_const, nsmul_eq_mul, mul_one, heach, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    cases m with
    | zero => simp
    | succ k =>
        push_cast
        ring
  have hdouble :
      2 * (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), t i / (t i - t j)) =
        (m : ℝ) * ((m : ℝ) - 1) := by
    calc
      2 * (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), t i / (t i - t j))
        = (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), t i / (t i - t j)) +
            (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), t j / (t j - t i)) := by
              rw [← hswap, two_mul]
      _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i),
            (t i / (t i - t j) + t j / (t j - t i)) := by
              simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_filter.mp hj).2
            have hne : t i - t j ≠ 0 := sub_ne_zero.mpr (fun h => hji (ht h).symm)
            rw [show t j - t i = -(t i - t j) by ring, div_neg, ← sub_eq_add_neg,
              ← sub_div, div_self hne]
      _ = (m : ℝ) * ((m : ℝ) - 1) := hcard
  linarith

/-- First Legendre-dual eigenvalue sum rule at any critical point:
`∑ a, E_a = 2 * m / G`. -/
theorem legendre_dual_sum_of_residual {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ)
    (Ω : Fin r → ℕ) (t : Fin m → ℝ)
    (hRes : ∀ i : Fin m, masterPotentialResidual G ε Ω t i = 0) :
    (∑ a : Fin r, legendreDualEigenvalue t ε Ω a) = 2 * (m : ℝ) / G := by
  have hrow : ∀ i : Fin m,
      (∑ a : Fin r, (Ω a : ℝ) / (t i - ε a)) =
        2 / G + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 2 / (t i - t j) := by
    intro i
    have hi := congrArg (fun x : ℝ => 2 * x) (hRes i)
    unfold masterPotentialResidual at hi
    rw [mul_zero, mul_add, mul_sub] at hi
    have h1 : 2 * (1 / G) = 2 / G := by ring
    have h2 : 2 * (∑ a : Fin r, ((Ω a : ℝ) / 2) / (t i - ε a)) =
        ∑ a : Fin r, (Ω a : ℝ) / (t i - ε a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have h3 : 2 * (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t i - t j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 2 / (t i - t j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, h2, h3] at hi
    linarith
  calc
    (∑ a : Fin r, legendreDualEigenvalue t ε Ω a)
      = ∑ i : Fin m, ∑ a : Fin r, (Ω a : ℝ) / (t i - ε a) := by
          unfold legendreDualEigenvalue
          exact Finset.sum_comm
    _ = ∑ i : Fin m, (2 / G + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 2 / (t i - t j)) :=
          Finset.sum_congr rfl fun i _ => hrow i
    _ = (∑ _i : Fin m, 2 / G) +
          2 * (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t i - t j)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = 2 * (m : ℝ) / G := by
          rw [antisymmetric_offdiag_sum_zero, mul_zero, add_zero, Finset.sum_const,
            Finset.card_fin, nsmul_eq_mul]
          ring

/-- Second Legendre-dual eigenvalue sum rule at any critical point:
`∑ a, ε_a * E_a = (2/G) ∑ i, t_i - m ∑ a, Ω_a + m * (m - 1)`. -/
theorem legendre_dual_weighted_sum_of_residual {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ)
    (Ω : Fin r → ℕ) (t : Fin m → ℝ)
    (hAvoid : ∀ i a, t i ≠ ε a)
    (hDistinct : Function.Injective t)
    (hRes : ∀ i : Fin m, masterPotentialResidual G ε Ω t i = 0) :
    (∑ a : Fin r, ε a * legendreDualEigenvalue t ε Ω a) =
      (2 / G) * (∑ i : Fin m, t i) - (m : ℝ) * (∑ a : Fin r, (Ω a : ℝ)) +
        (m : ℝ) * ((m : ℝ) - 1) := by
  have hrow : ∀ i : Fin m,
      (∑ a : Fin r, (Ω a : ℝ) / (t i - ε a)) =
        2 / G + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 2 / (t i - t j) := by
    intro i
    have hi := congrArg (fun x : ℝ => 2 * x) (hRes i)
    unfold masterPotentialResidual at hi
    rw [mul_zero, mul_add, mul_sub] at hi
    have h1 : 2 * (1 / G) = 2 / G := by ring
    have h2 : 2 * (∑ a : Fin r, ((Ω a : ℝ) / 2) / (t i - ε a)) =
        ∑ a : Fin r, (Ω a : ℝ) / (t i - ε a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    have h3 : 2 * (∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 1 / (t i - t j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 2 / (t i - t j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, h2, h3] at hi
    linarith
  have hterm : ∀ i : Fin m, ∀ a : Fin r,
      ε a * ((Ω a : ℝ) / (t i - ε a)) =
        t i * ((Ω a : ℝ) / (t i - ε a)) - (Ω a : ℝ) := by
    intro i a
    have hne : t i - ε a ≠ 0 := sub_ne_zero.mpr (hAvoid i a)
    field_simp [hne]
    ring
  calc
    (∑ a : Fin r, ε a * legendreDualEigenvalue t ε Ω a)
      = ∑ a : Fin r, ∑ i : Fin m, ε a * ((Ω a : ℝ) / (t i - ε a)) := by
          unfold legendreDualEigenvalue
          refine Finset.sum_congr rfl fun a _ => Finset.mul_sum ..
    _ = ∑ i : Fin m, ∑ a : Fin r, (t i * ((Ω a : ℝ) / (t i - ε a)) - (Ω a : ℝ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => hterm i a
    _ = (∑ i : Fin m, t i * (∑ a : Fin r, (Ω a : ℝ) / (t i - ε a))) -
          (m : ℝ) * (∑ a : Fin r, (Ω a : ℝ)) := by
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ = (∑ i : Fin m, t i * (2 / G +
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), 2 / (t i - t j))) -
          (m : ℝ) * (∑ a : Fin r, (Ω a : ℝ)) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => by rw [hrow i]
    _ = (2 / G) * (∑ i : Fin m, t i) +
          2 * (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i), t i / (t i - t j)) -
          (m : ℝ) * (∑ a : Fin r, (Ω a : ℝ)) := by
          congr 1
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_mul, mul_comm]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    _ = (2 / G) * (∑ i : Fin m, t i) - (m : ℝ) * (∑ a : Fin r, (Ω a : ℝ)) +
          (m : ℝ) * ((m : ℝ) - 1) := by
          rw [weighted_offdiag_sum_eq t hDistinct]
          ring

/-- Combined analytic Legendre-dual eigenvalue sum rules at any `HasDerivAt` critical point
of `masterPotential`. -/
theorem legendre_dual_sum_rules_of_critical {m r : ℕ} (G : ℝ) (ε : Fin r → ℝ)
    (Ω : Fin r → ℕ) (t : Fin m → ℝ)
    (hAvoid : ∀ i a, t i ≠ ε a)
    (hDistinct : Function.Injective t)
    (hCrit : ∀ i : Fin m,
      HasDerivAt (fun τ : ℝ => masterPotential G ε Ω (Function.update t i τ)) 0 (t i)) :
    (∑ a : Fin r, legendreDualEigenvalue t ε Ω a) = 2 * (m : ℝ) / G ∧
      (∑ a : Fin r, ε a * legendreDualEigenvalue t ε Ω a) =
        (2 / G) * (∑ i : Fin m, t i) - (m : ℝ) * (∑ a : Fin r, (Ω a : ℝ)) +
          (m : ℝ) * ((m : ℝ) - 1) := by
  have hRes : ∀ i : Fin m, masterPotentialResidual G ε Ω t i = 0 := fun i =>
    (master_potential_critical_iff_residual G ε Ω t i (hAvoid i)
      (fun j hji => fun heq => hji (hDistinct heq.symm))).mp (hCrit i)
  exact ⟨legendre_dual_sum_of_residual G ε Ω t hRes,
    legendre_dual_weighted_sum_of_residual G ε Ω t hAvoid hDistinct hRes⟩

end MasterPotentialAndCriticalLocus

#print axioms sl2_mat2_noncomm
#print axioms sl2_mat8_noncomm
#print axioms sl2_mat8_casimir_noncomm
#print axioms gaudin_operator_family_commute
#print axioms gaudin_operator_family_nontrivial
#print axioms master_potential_has_deriv_at_root
#print axioms master_potential_critical_iff_residual
#print axioms master_potential_critical_iff_complex_residual
#print axioms master_potential_has_deriv_at_pole
#print axioms legendre_dual_sum_of_residual
#print axioms legendre_dual_weighted_sum_of_residual
#print axioms legendre_dual_sum_rules_of_critical

end InfoGeometry.PureMath.ConfluentKZGaudinPotential

end noncomputable section
