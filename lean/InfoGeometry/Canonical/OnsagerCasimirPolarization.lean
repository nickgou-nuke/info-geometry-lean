/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.OnsagerCasimirPolarization

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Symmetric (dissipative) part of an Onsager kinetic operator. -/
def onsagerSym (L : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (L + Lᵀ)

/-- Antisymmetric (reversible) part of an Onsager kinetic operator. -/
def onsagerSkew (L : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (L - Lᵀ)

/-- Quadratic entropy production `Fᵀ L F`. -/
def entropyProd (L : Matrix n n ℝ) (F : n → ℝ) : ℝ :=
  dotProduct F (L.mulVec F)

theorem onsager_decomp (L : Matrix n n ℝ) :
    onsagerSym L + onsagerSkew L = L := by
  ext i j
  simp only [onsagerSym, onsagerSkew, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

theorem onsagerSym_transpose (L : Matrix n n ℝ) : (onsagerSym L)ᵀ = onsagerSym L := by
  ext i j
  simp only [onsagerSym, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  ring

theorem onsagerSkew_transpose (L : Matrix n n ℝ) : (onsagerSkew L)ᵀ = -onsagerSkew L := by
  ext i j
  simp only [onsagerSkew, Matrix.transpose_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- The antisymmetric sector produces identically zero quadratic entropy production. -/
theorem entropyProd_skew_zero (L : Matrix n n ℝ) (F : n → ℝ) :
    entropyProd (onsagerSkew L) F = 0 := by
  have hflip : dotProduct F ((onsagerSkew L).mulVec F) =
      dotProduct ((onsagerSkew L)ᵀ.mulVec F) F := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hneg : entropyProd (onsagerSkew L) F = -entropyProd (onsagerSkew L) F := by
    unfold entropyProd
    calc
      dotProduct F ((onsagerSkew L).mulVec F)
        = dotProduct ((onsagerSkew L)ᵀ.mulVec F) F := hflip
      _ = dotProduct ((-onsagerSkew L).mulVec F) F := by rw [onsagerSkew_transpose]
      _ = -dotProduct F ((onsagerSkew L).mulVec F) := by
          rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  set q : ℝ := entropyProd (onsagerSkew L) F
  have hq : q = -q := by simpa [q] using hneg
  dsimp [q]
  have hsum : q + q = 0 := eq_neg_iff_add_eq_zero.mp hq
  have htwo : (2 : ℝ) * q = 0 := by simpa [two_mul] using hsum
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

/-- Only the symmetric sector contributes to quadratic entropy production. -/
theorem entropyProd_eq_sym (L : Matrix n n ℝ) (F : n → ℝ) :
    entropyProd L F = entropyProd (onsagerSym L) F := by
  have h : entropyProd (onsagerSym L + onsagerSkew L) F =
      entropyProd (onsagerSym L) F + entropyProd (onsagerSkew L) F := by
    simp only [entropyProd, Matrix.add_mulVec, dotProduct_add]
  rw [onsager_decomp] at h
  rw [h, entropyProd_skew_zero, add_zero]

/-- Polarization recovers the symmetric Onsager coupling `Fᵀ L_s G` from
the quadratic entropy production. -/
theorem onsagerSym_polarization (L : Matrix n n ℝ) (F G : n → ℝ) :
    dotProduct F ((onsagerSym L).mulVec G) =
      (1 / 4 : ℝ) * (entropyProd L (F + G) - entropyProd L (F - G)) := by
  rw [entropyProd_eq_sym L (F + G), entropyProd_eq_sym L (F - G)]
  have hsym : dotProduct G ((onsagerSym L).mulVec F) =
      dotProduct F ((onsagerSym L).mulVec G) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, onsagerSym_transpose,
      dotProduct_comm]
  simp only [entropyProd, Matrix.mulVec_add, Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  linarith

/-- Diagonal time-reversal parity matrix `diag(ε)` with `ε_i² = 1`. -/
def parityMat (ε : n → ℝ) : Matrix n n ℝ := Matrix.diagonal ε

theorem parityMat_sq (ε : n → ℝ) (hε : ∀ i, ε i ^ 2 = 1) :
    parityMat ε * parityMat ε = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [parityMat, Matrix.diagonal_mul_diagonal, ← sq, hε]
  · simp [parityMat, Matrix.diagonal_mul_diagonal, h]

theorem parityMat_transpose (ε : n → ℝ) : (parityMat ε)ᵀ = parityMat ε := by
  simp [parityMat]

/-- Onsager–Casimir reciprocity under time-reversal parities `ε`. -/
def OnsagerCasimir (L : Matrix n n ℝ) (ε : n → ℝ) : Prop :=
  Lᵀ = parityMat ε * L * parityMat ε

theorem onsagerCasimir_entry_iff (L : Matrix n n ℝ) (ε : n → ℝ) :
    OnsagerCasimir L ε ↔ ∀ i j, L j i = ε i * ε j * L i j := by
  constructor
  · intro h i j
    have hij := congrArg (fun M : Matrix n n ℝ => M i j) h
    simp only [Matrix.transpose_apply, parityMat, Matrix.diagonal_mul,
      Matrix.mul_diagonal] at hij
    linarith
  · intro h
    ext i j
    simp only [Matrix.transpose_apply, parityMat, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
    linarith [h i j]

theorem onsagerCasimir_same_parity {L : Matrix n n ℝ} {ε : n → ℝ}
    (hL : OnsagerCasimir L ε) (hε : ∀ i, ε i ^ 2 = 1) {i j : n}
    (hij : ε i = ε j) : L j i = L i j := by
  have he := (onsagerCasimir_entry_iff L ε).mp hL i j
  rw [he, ← hij, ← sq, hε i, one_mul]

theorem onsagerCasimir_opp_parity {L : Matrix n n ℝ} {ε : n → ℝ}
    (hL : OnsagerCasimir L ε) (hε : ∀ i, ε i ^ 2 = 1) {i j : n}
    (hij : ε i = -ε j) : L j i = -L i j := by
  have he := (onsagerCasimir_entry_iff L ε).mp hL i j
  rw [he, hij]
  have hsq : (-ε j) * ε j = -(ε j ^ 2) := by ring
  rw [hsq, hε j]
  ring

theorem onsagerCasimir_sym_commutes {L : Matrix n n ℝ} {ε : n → ℝ}
    (hL : OnsagerCasimir L ε) (hε : ∀ i, ε i ^ 2 = 1) :
    parityMat ε * onsagerSym L = onsagerSym L * parityMat ε := by
  ext i j
  have he1 := (onsagerCasimir_entry_iff L ε).mp hL i j
  simp only [parityMat, onsagerSym, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  rw [he1]
  have hsqi := hε i
  have hsqj := hε j
  calc
    ε i * (1 / 2 * (L i j + ε i * ε j * L i j))
      = 1 / 2 * (ε i * L i j + ε i ^ 2 * ε j * L i j) := by ring
    _ = 1 / 2 * (ε i * L i j + ε j * L i j) := by rw [hsqi]; ring
    _ = 1 / 2 * (ε j * L i j + ε i * ε j ^ 2 * L i j) := by rw [hsqj]; ring
    _ = 1 / 2 * (L i j + ε i * ε j * L i j) * ε j := by ring

theorem onsagerCasimir_skew_anticommutes {L : Matrix n n ℝ} {ε : n → ℝ}
    (hL : OnsagerCasimir L ε) (hε : ∀ i, ε i ^ 2 = 1) :
    parityMat ε * onsagerSkew L = -(onsagerSkew L * parityMat ε) := by
  ext i j
  have he1 := (onsagerCasimir_entry_iff L ε).mp hL i j
  simp only [parityMat, onsagerSkew, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.transpose_apply, smul_eq_mul]
  rw [he1]
  have hsqi := hε i
  have hsqj := hε j
  calc
    ε i * (1 / 2 * (L i j - ε i * ε j * L i j))
      = 1 / 2 * (ε i * L i j - ε i ^ 2 * ε j * L i j) := by ring
    _ = 1 / 2 * (ε i * L i j - ε j * L i j) := by rw [hsqi]; ring
    _ = -(1 / 2 * (ε j * L i j - ε i * ε j ^ 2 * L i j)) := by rw [hsqj]; ring
    _ = -(1 / 2 * (L i j - ε i * ε j * L i j) * ε j) := by ring

/-- Quadratic entropy production is invariant under time reversal when
Onsager–Casimir reciprocity holds. -/
theorem entropyProd_timeReversal_invariant {L : Matrix n n ℝ} {ε : n → ℝ}
    (hL : OnsagerCasimir L ε) (F : n → ℝ) :
    entropyProd L ((parityMat ε).mulVec F) = entropyProd L F := by
  unfold entropyProd
  calc
    dotProduct ((parityMat ε).mulVec F) (L.mulVec ((parityMat ε).mulVec F))
      = dotProduct (L.mulVec ((parityMat ε).mulVec F)) ((parityMat ε).mulVec F) :=
          dotProduct_comm _ _
    _ = dotProduct ((parityMat ε)ᵀ.mulVec (L.mulVec ((parityMat ε).mulVec F))) F := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = dotProduct (((parityMat ε)ᵀ * L * parityMat ε).mulVec F) F := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct (Lᵀ.mulVec F) F := by
          rw [parityMat_transpose, ← hL]
    _ = dotProduct F (L.mulVec F) := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

end InfoGeometry.Canonical.OnsagerCasimirPolarization
