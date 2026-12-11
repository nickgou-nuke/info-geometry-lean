/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import InfoGeometry.Canonical.GLSupermatrixCore
import InfoGeometry.NCG.BlockSupermatrixGradedTrace

set_option autoImplicit false

/-!
# Finite boson–fermion matrix superalgebra

This owner formalizes the block-matrix carrier underlying `gl(m|n)`.  It
distinguishes the even diagonal blocks from the odd off-diagonal blocks and
proves their product-parity table.  In particular, the dimensions of the
even and odd parts of `gl(5|5)` are each 50.  These are matrix-superalgebra
facts; this file does not identify that algebra with a nuclear dynamical
supersymmetry representation or with a super-Poincaré algebra.
-/

namespace InfoGeometry.Physics.NuclearBosonFermionSupermatrix

open Matrix

open InfoGeometry.NCG.BlockSupermatrixGradedTrace

variable {K : Type*} [Field K]

/-- Even block-diagonal endomorphisms of a super vector space `K^m | K^n`. -/
def evenBlock {m n : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (D : Matrix (Fin n) (Fin n) K) :
    SuperMatrix (m := Fin m) (n := Fin n) (R := K) :=
  ⟨A, 0, 0, D⟩

/-- Odd block-off-diagonal endomorphisms of `K^m | K^n`. -/
def oddBlock {m n : ℕ} (B : Matrix (Fin m) (Fin n) K)
    (C : Matrix (Fin n) (Fin m) K) :
    SuperMatrix (m := Fin m) (n := Fin n) (R := K) :=
  ⟨0, B, C, 0⟩

/-- The native block superbracket preserves the sum of homogeneous parities. -/
theorem superbracket_homogeneous {m n : ℕ}
    (p q : Parity)
    (X Y : SuperMatrix (m := Fin m) (n := Fin n) (R := K))
    (hX : SuperMatrix.IsHomogeneous p X)
    (hY : SuperMatrix.IsHomogeneous q Y) :
    SuperMatrix.IsHomogeneous (p + q) (SuperMatrix.superbracket p q X Y) := by
  cases p <;> cases q
  · rcases hX with ⟨hXB, hXC⟩
    rcases hY with ⟨hYB, hYC⟩
    constructor
    · change (X.A * Y.B + X.B * Y.D) -
        (Y.A * X.B + Y.B * X.D) = 0
      simp [hXB, hYB]
    · change (X.C * Y.A + X.D * Y.C) -
        (Y.C * X.A + Y.D * X.C) = 0
      simp [hXC, hYC]
  · rcases hX with ⟨hXB, hXC⟩
    rcases hY with ⟨hYA, hYD⟩
    constructor
    · change (X.A * Y.A + X.B * Y.C) -
        (Y.A * X.A + Y.B * X.C) = 0
      simp [hXB, hXC, hYA]
    · change (X.C * Y.B + X.D * Y.D) -
        (Y.C * X.B + Y.D * X.D) = 0
      simp [hXB, hXC, hYD]
  · rcases hX with ⟨hXA, hXD⟩
    rcases hY with ⟨hYB, hYC⟩
    constructor
    · change (X.A * Y.A + X.B * Y.C) -
        (Y.A * X.A + Y.B * X.C) = 0
      simp [hXA, hYB, hYC]
    · change (X.C * Y.B + X.D * Y.D) -
        (Y.C * X.B + Y.D * X.D) = 0
      simp [hXD, hYB, hYC]
  · rcases hX with ⟨hXA, hXD⟩
    rcases hY with ⟨hYA, hYD⟩
    constructor
    · change (X.A * Y.B + X.B * Y.D) +
        (Y.A * X.B + Y.B * X.D) = 0
      simp [hXA, hXD, hYA, hYD]
    · change (X.C * Y.A + X.D * Y.C) +
        (Y.C * X.A + Y.D * X.C) = 0
      simp [hXA, hXD, hYA, hYD]

/-- Even followed by even remains even, with the two diagonal products. -/
theorem evenBlock_mul_evenBlock {m n : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) K)
    (D₁ D₂ : Matrix (Fin n) (Fin n) K) :
    evenBlock (A₁ * A₂) (D₁ * D₂) =
      evenBlock A₁ D₁ * evenBlock A₂ D₂ := by
  apply SuperMatrix.ext <;> simp [evenBlock, SuperMatrix.mul_A,
    SuperMatrix.mul_B, SuperMatrix.mul_C, SuperMatrix.mul_D]

/-- Even followed by odd remains odd. -/
theorem evenBlock_mul_oddBlock {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (D : Matrix (Fin n) (Fin n) K)
    (B : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin n) (Fin m) K) :
    oddBlock (A * B) (D * C) = evenBlock A D * oddBlock B C := by
  apply SuperMatrix.ext <;> simp [evenBlock, oddBlock, SuperMatrix.mul_A,
    SuperMatrix.mul_B, SuperMatrix.mul_C, SuperMatrix.mul_D]

/-- Odd followed by even remains odd. -/
theorem oddBlock_mul_evenBlock {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) K) (C : Matrix (Fin n) (Fin m) K)
    (A : Matrix (Fin m) (Fin m) K) (D : Matrix (Fin n) (Fin n) K) :
    oddBlock (B * D) (C * A) = oddBlock B C * evenBlock A D := by
  apply SuperMatrix.ext <;> simp [evenBlock, oddBlock, SuperMatrix.mul_A,
    SuperMatrix.mul_B, SuperMatrix.mul_C, SuperMatrix.mul_D]

/-- Odd followed by odd is even, with the two cross-block products. -/
theorem oddBlock_mul_oddBlock {m n : ℕ}
    (B₁ B₂ : Matrix (Fin m) (Fin n) K)
    (C₁ C₂ : Matrix (Fin n) (Fin m) K) :
    evenBlock (B₁ * C₂) (C₁ * B₂) = oddBlock B₁ C₁ * oddBlock B₂ C₂ := by
  apply SuperMatrix.ext <;> simp [evenBlock, oddBlock, SuperMatrix.mul_A,
    SuperMatrix.mul_B, SuperMatrix.mul_C, SuperMatrix.mul_D]

/-- Distinct even block parameters give distinct full endomorphism matrices. -/
theorem evenBlock_injective {m n : ℕ} :
    Function.Injective (fun x : Matrix (Fin m) (Fin m) K × Matrix (Fin n) (Fin n) K =>
      evenBlock x.1 x.2) := by
  intro x y h
  rcases x with ⟨A, D⟩
  rcases y with ⟨A', D'⟩
  have hA : A = A' := by
    have hh := congrArg (fun X => X.A) h
    simpa [evenBlock] using hh
  have hD : D = D' := by
    have hh := congrArg (fun X => X.D) h
    simpa [evenBlock] using hh
  simp [hA, hD]

/-- Distinct odd block parameters give distinct full endomorphism matrices. -/
theorem oddBlock_injective {m n : ℕ} :
    Function.Injective (fun x : Matrix (Fin m) (Fin n) K × Matrix (Fin n) (Fin m) K =>
      oddBlock x.1 x.2) := by
  intro x y h
  rcases x with ⟨B, C⟩
  rcases y with ⟨B', C'⟩
  have hB : B = B' := by
    have hh := congrArg (fun X => X.B) h
    simpa [oddBlock] using hh
  have hC : C = C' := by
    have hh := congrArg (fun X => X.C) h
    simpa [oddBlock] using hh
  simp [hB, hC]

/-- The even subspace has dimension `m² + n²`. -/
theorem evenCarrier_finrank (m n : ℕ) :
    Module.finrank K (Matrix (Fin m) (Fin m) K × Matrix (Fin n) (Fin n) K) = m * m + n * n := by
  simp [Module.finrank_prod, Module.finrank_matrix]

/-- The odd subspace has dimension `2mn`. -/
theorem oddCarrier_finrank (m n : ℕ) :
    Module.finrank K (Matrix (Fin m) (Fin n) K × Matrix (Fin n) (Fin m) K) = 2 * (m * n) := by
  simp only [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one]
  rw [Nat.mul_comm n m, ← two_mul]

/-- The record-block supertrace agrees with the canonical native matrix
supertrace after transport along the block-to-matrix construction `Matrix.fromBlocks`. -/
theorem nativeMatrixEquiv_preserves_supertrace {m n : ℕ}
    (X : SuperMatrix (m := Fin m) (n := Fin n) (R := K)) :
    SuperMatrix.supertrace X =
      InfoGeometry.Canonical.GLSupermatrixCore.supertrace
        (Matrix.fromBlocks X.A X.B X.C X.D) := by
  cases X with
  | mk A B C D =>
      change Matrix.trace A - Matrix.trace D =
        Matrix.trace (fun i j => Matrix.fromBlocks A B C D (Sum.inl i) (Sum.inl j)) -
          Matrix.trace (fun i j => Matrix.fromBlocks A B C D (Sum.inr i) (Sum.inr j))
      simp [Matrix.fromBlocks]

/-- The even and odd blocks account for all endomorphism directions of the
underlying `(m+n)`-dimensional vector space. -/
theorem superdimension_decomposition (m n : ℕ) :
    Module.finrank K (Matrix (Fin m) (Fin m) K × Matrix (Fin n) (Fin n) K) +
        Module.finrank K (Matrix (Fin m) (Fin n) K × Matrix (Fin n) (Fin m) K) =
          (m + n) * (m + n) := by
  rw [evenCarrier_finrank, oddCarrier_finrank, Nat.add_mul, Nat.mul_add, Nat.mul_add,
    Nat.mul_comm n m, two_mul]
  omega

/-- `gl(5|5)` has 50 even and 50 odd matrix directions. -/
theorem gl_five_five_dimensions :
    Module.finrank K (Matrix (Fin 5) (Fin 5) K × Matrix (Fin 5) (Fin 5) K) = 50 ∧
      Module.finrank K (Matrix (Fin 5) (Fin 5) K × Matrix (Fin 5) (Fin 5) K) = 50 ∧
      Module.finrank K (Matrix (Fin 5) (Fin 5) K × Matrix (Fin 5) (Fin 5) K) +
        Module.finrank K (Matrix (Fin 5) (Fin 5) K × Matrix (Fin 5) (Fin 5) K) = 100 := by
  constructor
  · rw [evenCarrier_finrank]
  constructor
  · rw [oddCarrier_finrank]
  · rw [superdimension_decomposition]

/-- In the IBM boson sector the one-body algebra `gl(6)` has 36 directions;
the five quadrupole `d` modes form a subspace, not the full six-mode space. -/
theorem gl_six_even_dimension :
    Module.finrank K (Matrix (Fin 6) (Fin 6) K) = 36 := by
  simp [Module.finrank_matrix]

/-- The matrix dimensions of the boson–fermion carrier used for the standard
nuclear `gl(6|Ω)` dynamical superalgebra: 36 + Ω² even directions and 12Ω
odd directions. This is a carrier dimension statement, not an assertion that
a chosen nuclear Hamiltonian has this dynamical symmetry. -/
theorem gl_six_omega_dimensions (Ω : ℕ) :
    Module.finrank K (Matrix (Fin 6) (Fin 6) K × Matrix (Fin Ω) (Fin Ω) K) = 36 + Ω * Ω ∧
      Module.finrank K (Matrix (Fin 6) (Fin Ω) K × Matrix (Fin Ω) (Fin 6) K) = 12 * Ω := by
  rw [evenCarrier_finrank, oddCarrier_finrank]
  constructor <;> omega

/-- The common `gl(6|4)` and `gl(6|20)` carrier counts used in nuclear
supersymmetry discussions. -/
theorem gl_six_standard_fermion_cases :
    Module.finrank K (Matrix (Fin 6) (Fin 6) K × Matrix (Fin 4) (Fin 4) K) = 52 ∧
      Module.finrank K (Matrix (Fin 6) (Fin 4) K × Matrix (Fin 4) (Fin 6) K) = 48 ∧
      Module.finrank K (Matrix (Fin 6) (Fin 6) K × Matrix (Fin 20) (Fin 20) K) = 436 ∧
      Module.finrank K (Matrix (Fin 6) (Fin 20) K × Matrix (Fin 20) (Fin 6) K) = 240 := by
  rw [evenCarrier_finrank, oddCarrier_finrank,
    evenCarrier_finrank, oddCarrier_finrank]
  norm_num

end InfoGeometry.Physics.NuclearBosonFermionSupermatrix
