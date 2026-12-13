/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Lie.Pin55NondegenerateKreinBridge
import InfoGeometry.Lie.SO55GlobalConformalPrecursors
import InfoGeometry.Lie.SO55MatrixLieSubalgebra
import InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge
import InfoGeometry.Lie.G2SO44SO55LieInclusionBridge
import InfoGeometry.Canonical.Witt44IntoWitt55Bridge
import InfoGeometry.Clifford.O55SymmetricBlockGrading
import InfoGeometry.Clifford.PolarizedMinkowski55

/-!
# Relativistic and Parabolic Subalgebras of $\mathfrak{so}(5,5)$

This module formalizes the three relativistic and parabolic Lie subalgebra pillars inside
$\mathfrak{so}(5,5)$ and bridges them across all repository $(5,5)$ matrix realizations:

1. **Carrier Unification & Bridges:**
   Rational, $\sqrt{2}$-free Lie algebra isomorphisms (`≃ₗ⁅ℝ⁆`) connecting
   `Pin55NondegenerateKreinBridge.so55KreinLieSubalgebra` ($J_{5,5}$),
   `so55SplitLie` on `O55SymmetricBlockGrading.Mat55` (`splitMetric`),
   `SO55MatrixSubalgebra.so55LieSubalgebra` ($\eta_{5,5}$),
   and `Witt44IntoWitt55Bridge.extWittBlock` ($\eta_{W,5}$), together with the exact
   orthogonal decomposition of `PolarizedMinkowski55.Boundary55` into a $(2,4)$ conformal
   sector and a $(3,1)$ internal Lorentz sector.
2. **Pillar 1 — Commuting Relativistic Product $\mathfrak{so}(2,4) \oplus \mathfrak{so}(1,3)' \subset \mathfrak{so}(5,5)$:**
   Subalgebras of dimensions $15$ and $6$ with vanishing product and bracket, trivial
   intersection, $21$-dimensional direct sum, and explicit isomorphism
   $\mathfrak{so}(1,3) \simeq_{\mathrm{Lie}} \mathfrak{so}(1,3)'$.
3. **Pillar 2 — Poincaré Subalgebra $\mathfrak{iso}(1,3) \subset \mathfrak{so}(2,4)$:**
   Explicit conformal generators $M_{\rho\sigma}, P_\mu, D, K_\mu$ in $\mathfrak{so}(2,4)$,
   complete conformal Lie-bracket table, span closure of $\mathfrak{so}(2,4)$ ($15 = 6 + 4 + 1 + 4$),
   and the $10$-dimensional semidirect subalgebra $\mathfrak{iso}(1,3) = \mathfrak{so}(1,3) \ltimes \mathbb{R}^{1,3}$.
4. **Pillar 3 — Maximal Parabolic $\mathfrak{iso}(4,4) \subset \mathfrak{p}_1 \subset \mathfrak{so}(5,5)$:**
   Full $8$-dimensional abelian grade-$+1$ nilradical $\mathbb{R}^{4,4}$ extending
   `SO55GlobalConformalPrecursors.genP`, $28$-dimensional Levi $\mathfrak{so}(4,4)$ bridged to
   `Witt44IntoWitt55Bridge` and `G2SO44SO55LieInclusionBridge.so44ToSO55`,
   $36$-dimensional $\mathfrak{iso}(4,4)$, and $37$-dimensional maximal parabolic $\mathfrak{p}_1$.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Orthogonal.O55RelativisticSubalgebras

open Matrix
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Lie.SO55GlobalConformalPrecursors
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Clifford.PolarizedMinkowski55
open InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## Section 1: Matrix Units, Block Subalgebras, and Semidirect Infrastructure -/

/-- Standard matrix unit $E_{r,c}$ on `Fin 10`. -/
def matUnit (r c : Fin 10) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.single r c (1 : ℝ)

@[simp]
theorem matUnit_apply (r c i j : Fin 10) :
    matUnit r c i j = if r = i ∧ c = j then 1 else 0 := by
  simp [matUnit, Matrix.single]

@[simp]
theorem matUnit_transpose (r c : Fin 10) :
    (matUnit r c)ᵀ = matUnit c r := by
  ext i j
  simp [matUnit_apply, and_comm]

theorem matUnit_mul (r c k l : Fin 10) :
    matUnit r c * matUnit k l = if c = k then matUnit r l else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hck : c = k
  · subst hck
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single c]
    · by_cases hri : r = i <;> by_cases hlj : l = j <;> simp [matUnit_apply, hri, hlj]
    · intro x _ hxc
      simp [matUnit_apply, Ne.symm hxc]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ c))
  · simp only [hck, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hcx : c = x
    · subst hcx
      simp [matUnit_apply, Ne.symm hck]
    · simp [matUnit_apply, hcx]

theorem matUnit_mul_left_apply (r c : Fin 10) (Y : Matrix (Fin 10) (Fin 10) ℝ) (i j : Fin 10) :
    (matUnit r c * Y) i j = if i = r then Y c j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single c]
    · simp [matUnit_apply]
    · intro k _ hkc
      simp [matUnit_apply, Ne.symm hkc]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ c))
  · simp only [hir, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [matUnit_apply, Ne.symm hir]

theorem mul_matUnit_right_apply (Y : Matrix (Fin 10) (Fin 10) ℝ) (r c i j : Fin 10) :
    (Y * matUnit r c) i j = if j = c then Y i r else 0 := by
  rw [Matrix.mul_apply]
  by_cases hjc : j = c
  · subst hjc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp [matUnit_apply]
    · intro k _ hkr
      simp [matUnit_apply, Ne.symm hkr]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ r))
  · simp only [hjc, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [matUnit_apply, Ne.symm hjc]

/-- Diagonal sign vector for the Krein metric $J_{5,5}$. -/
def sign55 (i : Fin 10) : ℝ :=
  if i.val < 5 then 1 else -1

@[simp]
theorem sign55_sq (i : Fin 10) : sign55 i ^ 2 = 1 := by
  dsimp [sign55]
  split_ifs <;> norm_num

@[simp]
theorem sign55_mul_self (i : Fin 10) : sign55 i * sign55 i = 1 := by
  simpa [sq] using sign55_sq i

theorem J55_eq_diagonal_sign55 : J55 = Matrix.diagonal sign55 := rfl

theorem isSO55KreinMatrix_iff_entry (A : Matrix (Fin 10) (Fin 10) ℝ) :
    IsSO55KreinMatrix A ↔ ∀ i j : Fin 10, A j i * sign55 j + sign55 i * A i j = 0 := by
  dsimp [IsSO55KreinMatrix, J55_eq_diagonal_sign55]
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply,
    Matrix.transpose_apply, Matrix.zero_apply]

theorem isSO55KreinMatrix_entry_swap {A : Matrix (Fin 10) (Fin 10) ℝ}
    (hA : IsSO55KreinMatrix A) (i j : Fin 10) :
    A j i = -(sign55 i * sign55 j) * A i j := by
  have h := (isSO55KreinMatrix_iff_entry A).mp hA i j
  have hsq := sign55_mul_self j
  have hmul : (A j i * sign55 j + sign55 i * A i j) * sign55 j = 0 := by
    rw [h, zero_mul]
  calc
    A j i = A j i * (sign55 j * sign55 j) := by rw [hsq, mul_one]
    _ = (A j i * sign55 j + sign55 i * A i j) * sign55 j - (sign55 i * sign55 j) * A i j := by
      ring
    _ = -(sign55 i * sign55 j) * A i j := by rw [hmul, zero_sub, ← neg_mul]

theorem isSO55KreinMatrix_diag_zero {A : Matrix (Fin 10) (Fin 10) ℝ}
    (hA : IsSO55KreinMatrix A) (i : Fin 10) : A i i = 0 := by
  have h := (isSO55KreinMatrix_iff_entry A).mp hA i i
  have h2 : (2 : ℝ) * sign55 i * A i i = 0 := by
    linear_combination h
  have hsnz : sign55 i ≠ 0 := by
    dsimp [sign55]
    split_ifs <;> norm_num
  have hcoeff : (2 : ℝ) * sign55 i ≠ 0 := mul_ne_zero (by norm_num) hsnz
  exact (mul_eq_zero.mp h2).resolve_left hcoeff

/-- `IsSO55KreinMatrix` membership for a matrix unit pair `sign55 c • E_{r,c} - sign55 r • E_{c,r}`. -/
def j55Unit (r c : Fin 10) : Matrix (Fin 10) (Fin 10) ℝ :=
  sign55 c • matUnit r c - sign55 r • matUnit c r

theorem j55Unit_isSO55 (r c : Fin 10) : IsSO55KreinMatrix (j55Unit r c) := by
  dsimp [IsSO55KreinMatrix, J55_eq_diagonal_sign55]
  ext i j
  rw [Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply,
    Matrix.transpose_apply, Matrix.zero_apply]
  dsimp [j55Unit]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply]
  by_cases hri : r = i <;> by_cases hcj : c = j <;>
    by_cases hci : c = i <;> by_cases hrj : r = j <;>
    by_cases hij : i = j <;>
    simp [hri, hcj, hci, hrj, hij] <;> ring

/-- Coordinate-block subalgebra of `so55KreinLieSubalgebra` supported on `S × S`. -/
def soBlockSubalgebra (S : Finset (Fin 10)) :
    LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) where
  carrier := { A : Matrix (Fin 10) (Fin 10) ℝ |
    IsSO55KreinMatrix A ∧ ∀ i j : Fin 10, i ∉ S ∨ j ∉ S → A i j = 0 }
  zero_mem' := ⟨isSO55_zero, fun _ _ _ => rfl⟩
  add_mem' {_A _B} hA hB :=
    ⟨isSO55_add hA.1 hB.1, fun i j hij => by
      simp [hA.2 i j hij, hB.2 i j hij]⟩
  smul_mem' c {_A} hA :=
    ⟨isSO55_smul c hA.1, fun i j hij => by
      simp [hA.2 i j hij]⟩
  lie_mem' {_A _B} hA hB := by
    refine ⟨isSO55_bracket hA.1 hB.1, fun i j hij => ?_⟩
    change (_A * _B - _B * _A) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rcases hij with hi | hj
    · have h1 : ∀ k : Fin 10, _A i k = 0 := fun k => hA.2 i k (Or.inl hi)
      have h2 : ∀ k : Fin 10, _B i k = 0 := fun k => hB.2 i k (Or.inl hi)
      simp [h1, h2]
    · have h1 : ∀ k : Fin 10, _B k j = 0 := fun k => hB.2 k j (Or.inr hj)
      have h2 : ∀ k : Fin 10, _A k j = 0 := fun k => hA.2 k j (Or.inr hj)
      simp [h1, h2]

theorem soBlockSubalgebra_le_so55 (S : Finset (Fin 10)) :
    soBlockSubalgebra S ≤ so55KreinLieSubalgebra :=
  fun _ hA => hA.1

theorem soBlockSubalgebra_mono {S₁ S₂ : Finset (Fin 10)} (hS : S₁ ⊆ S₂) :
    soBlockSubalgebra S₁ ≤ soBlockSubalgebra S₂ := by
  intro A hA
  refine ⟨hA.1, fun i j hij => hA.2 i j ?_⟩
  rcases hij with hi | hj
  · exact Or.inl fun hi1 => hi (hS hi1)
  · exact Or.inr fun hj1 => hj (hS hj1)

theorem soBlockSubalgebra_mul_zero_of_disjoint {S₁ S₂ : Finset (Fin 10)}
    (hDisj : Disjoint S₁ S₂) {X Y : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ soBlockSubalgebra S₁) (hY : Y ∈ soBlockSubalgebra S₂) :
    X * Y = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk1 : k ∈ S₁
  · have hk2 : k ∉ S₂ := Finset.disjoint_left.mp hDisj hk1
    rw [hY.2 k j (Or.inl hk2), mul_zero]
  · rw [hX.2 i k (Or.inr hk1), zero_mul]

theorem soBlockSubalgebra_comm_of_disjoint {S₁ S₂ : Finset (Fin 10)}
    (hDisj : Disjoint S₁ S₂) {X Y : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ soBlockSubalgebra S₁) (hY : Y ∈ soBlockSubalgebra S₂) :
    ⁅X, Y⁆ = 0 := by
  change X * Y - Y * X = 0
  rw [soBlockSubalgebra_mul_zero_of_disjoint hDisj hX hY,
    soBlockSubalgebra_mul_zero_of_disjoint hDisj.symm hY hX, sub_zero]

theorem soBlockSubalgebra_disjoint_of_disjoint {S₁ S₂ : Finset (Fin 10)}
    (hDisj : Disjoint S₁ S₂) :
    Disjoint (soBlockSubalgebra S₁ : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ))
      (soBlockSubalgebra S₂ : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) := by
  rw [Submodule.disjoint_def]
  intro X hX hY
  ext i j
  by_cases hi1 : i ∈ S₁
  · exact hY.2 i j (Or.inl (Finset.disjoint_left.mp hDisj hi1))
  · exact hX.2 i j (Or.inl hi1)

/-- Strictly upper-triangular index pairs inside `S × S`. -/
def blockUpperPair (S : Finset (Fin 10)) : Type :=
  { p : Fin 10 × Fin 10 // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2 }

noncomputable instance (S : Finset (Fin 10)) : Fintype (blockUpperPair S) :=
  Subtype.fintype (fun p : Fin 10 × Fin 10 => p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 < p.2)

/-- Reconstruct a matrix in `soBlockSubalgebra S` from its upper-triangular coordinates. -/
def blockEncodeMatrix (S : Finset (Fin 10)) (c : blockUpperPair S → ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  fun i j =>
    if hi : i ∈ S then
      if hj : j ∈ S then
        if hij : i < j then c ⟨(i, j), hi, hj, hij⟩
        else if hji : j < i then -(sign55 i * sign55 j) * c ⟨(j, i), hj, hi, hji⟩
        else 0
      else 0
    else 0

theorem blockEncodeMatrix_mem (S : Finset (Fin 10)) (c : blockUpperPair S → ℝ) :
    blockEncodeMatrix S c ∈ soBlockSubalgebra S := by
  refine ⟨?_, ?_⟩
  · rw [isSO55KreinMatrix_iff_entry]
    intro i j
    dsimp [blockEncodeMatrix]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceDIte]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hnot : ¬ j < i := not_lt_of_gt hij
        simp only [hij, ↓reduceDIte, hnot]
        have hsq := sign55_mul_self i
        calc
          (-(sign55 j * sign55 i) * c ⟨(i, j), hi, hj, hij⟩) * sign55 j +
              sign55 i * c ⟨(i, j), hi, hj, hij⟩
              = (-(sign55 j * sign55 j) * sign55 i + sign55 i) *
                  c ⟨(i, j), hi, hj, hij⟩ := by ring
          _ = 0 := by rw [sign55_mul_self j]; ring
      · simp
      · have hnot : ¬ i < j := not_lt_of_gt hji
        simp only [hji, ↓reduceDIte, hnot]
        calc
          c ⟨(j, i), hj, hi, hji⟩ * sign55 j +
              sign55 i * (-(sign55 i * sign55 j) * c ⟨(j, i), hj, hi, hji⟩)
              = (sign55 j - (sign55 i * sign55 i) * sign55 j) *
                  c ⟨(j, i), hj, hi, hji⟩ := by ring
          _ = 0 := by rw [sign55_mul_self i]; ring
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  · intro i j hij
    dsimp [blockEncodeMatrix]
    rcases hij with hi | hj
    · simp [hi]
    · by_cases hi : i ∈ S <;> simp [hi, hj]

/-- Linear coordinate equivalence `(blockUpperPair S → ℝ) ≃ₗ[ℝ] soBlockSubalgebra S`. -/
def blockCoordEquiv (S : Finset (Fin 10)) :
    (blockUpperPair S → ℝ) ≃ₗ[ℝ] soBlockSubalgebra S where
  toFun c := ⟨blockEncodeMatrix S c, blockEncodeMatrix_mem S c⟩
  invFun X p := (X : Matrix (Fin 10) (Fin 10) ℝ) p.1.1 p.1.2
  left_inv c := by
    ext p
    rcases p with ⟨⟨i, j⟩, hi, hj, hij⟩
    change blockEncodeMatrix S c i j = c ⟨(i, j), hi, hj, hij⟩
    simp [blockEncodeMatrix, hi, hj, hij]
  right_inv X := by
    apply Subtype.ext
    ext i j
    dsimp [blockEncodeMatrix]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp only [hi, hj]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij]
        · simp [isSO55KreinMatrix_diag_zero X.2.1 i]
        · have hnot : ¬ i < j := not_lt_of_gt hji
          simp only [hji, hnot]
          have hswap := (isSO55KreinMatrix_entry_swap X.2.1 j i).symm
          simpa [mul_comm (sign55 i) (sign55 j)] using hswap
      · simp only [hi, hj]
        exact (X.2.2 i j (Or.inr hj)).symm
    · simp only [hi]
      exact (X.2.2 i j (Or.inl hi)).symm
  map_add' c₁ c₂ := by
    apply Subtype.ext
    ext i j
    dsimp [blockEncodeMatrix]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceDIte]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij]; rfl
      · simp
      · have hnot : ¬ i < j := not_lt_of_gt hji
        simp [hji, hnot]
        change -(sign55 i * sign55 j * (c₁ ⟨(j, i), _⟩ + c₂ ⟨(j, i), _⟩)) = _
        ring
    · simp [hi, hj]
    · simp [hi]
    · simp [hi]
  map_smul' r c := by
    apply Subtype.ext
    ext i j
    dsimp [blockEncodeMatrix]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [hi, hj, ↓reduceDIte]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij]; rfl
      · simp
      · have hnot : ¬ i < j := not_lt_of_gt hji
        simp [hji, hnot]
        change sign55 i * sign55 j * (r * c ⟨(j, i), _⟩) = _
        ring
    · simp [hi, hj]
    · simp [hi]
    · simp [hi]

theorem soBlockSubalgebra_finrank (S : Finset (Fin 10)) :
    Module.finrank ℝ ↥(soBlockSubalgebra S) = Fintype.card (blockUpperPair S) := by
  rw [← (blockCoordEquiv S).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- Semidirect Lie subalgebra on `A ⊔ B` when `[A, B] ≤ B`. -/
def semidirectLieSubalgebra {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A B : LieSubalgebra ℝ L) (hIdeal : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ B) :
    LieSubalgebra ℝ L :=
  { (A : Submodule ℝ L) ⊔ (B : Submodule ℝ L) with
    lie_mem' := by
      intro x y hx hy
      change x ∈ (A : Submodule ℝ L) ⊔ (B : Submodule ℝ L) at hx
      change y ∈ (A : Submodule ℝ L) ⊔ (B : Submodule ℝ L) at hy
      rw [Submodule.mem_sup] at hx hy
      rcases hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
      have h1 : ⁅a₁, a₂⁆ ∈ A := A.lie_mem ha₁ ha₂
      have h2 : ⁅a₁, b₂⁆ ∈ B := hIdeal a₁ ha₁ b₂ hb₂
      have h3 : ⁅b₁, a₂⁆ ∈ B := by
        rw [← lie_skew]
        exact B.neg_mem (hIdeal a₂ ha₂ b₁ hb₁)
      have h4 : ⁅b₁, b₂⁆ ∈ B := B.lie_mem hb₁ hb₂
      have hsum : ⁅a₁ + b₁, a₂ + b₂⁆ = ⁅a₁, a₂⁆ + (⁅a₁, b₂⁆ + ⁅b₁, a₂⁆ + ⁅b₁, b₂⁆) := by
        simp only [lie_add, add_lie]
        abel
      rw [hsum]
      exact Submodule.add_mem_sup h1 (B.add_mem (B.add_mem h2 h3) h4) }

theorem semidirectLieSubalgebra_toSubmodule {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A B : LieSubalgebra ℝ L) (hIdeal : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ B) :
    (semidirectLieSubalgebra A B hIdeal : Submodule ℝ L) =
      (A : Submodule ℝ L) ⊔ (B : Submodule ℝ L) := rfl

theorem left_le_semidirect {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A B : LieSubalgebra ℝ L) (hIdeal : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ B) :
    A ≤ semidirectLieSubalgebra A B hIdeal :=
  fun _ ha => Submodule.mem_sup_left ha

theorem right_le_semidirect {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A B : LieSubalgebra ℝ L) (hIdeal : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ B) :
    B ≤ semidirectLieSubalgebra A B hIdeal :=
  fun _ hb => Submodule.mem_sup_right hb

theorem semidirect_le {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {A B C : LieSubalgebra ℝ L} (hIdeal : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ B)
    (hA : A ≤ C) (hB : B ≤ C) :
    semidirectLieSubalgebra A B hIdeal ≤ C := by
  intro x hx
  change x ∈ (A : Submodule ℝ L) ⊔ (B : Submodule ℝ L) at hx
  rw [Submodule.mem_sup] at hx
  rcases hx with ⟨a, ha, b, hb, rfl⟩
  exact C.add_mem (hA ha) (hB hb)

theorem semidirectLieSubalgebra_finrank {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (A B : LieSubalgebra ℝ L) (hIdeal : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ B)
    (hDisj : Disjoint (A : Submodule ℝ L) (B : Submodule ℝ L))
    [FiniteDimensional ℝ L] :
    Module.finrank ℝ ↥(semidirectLieSubalgebra A B hIdeal) =
      Module.finrank ℝ ↥A + Module.finrank ℝ ↥B := by
  change Module.finrank ℝ ↥((A : Submodule ℝ L) ⊔ (B : Submodule ℝ L)) = _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (A : Submodule ℝ L) (B : Submodule ℝ L)
  rw [hDisj.eq_bot, finrank_bot, add_zero] at h
  exact h

/-- `so55KreinLieSubalgebra` equals `soBlockSubalgebra Finset.univ` and has dimension `45`. -/
theorem so55KreinLieSubalgebra_eq_univ :
    so55KreinLieSubalgebra = soBlockSubalgebra Finset.univ := by
  ext A
  simp [so55KreinLieSubalgebra, soBlockSubalgebra]

theorem so55KreinLieSubalgebra_finrank :
    Module.finrank ℝ ↥so55KreinLieSubalgebra = 45 := by
  rw [so55KreinLieSubalgebra_eq_univ, soBlockSubalgebra_finrank]
  decide

/-! ## Section 2: Carrier Unification & Bridges (`Mat55`, `eta55`, `etaW5`, `Boundary55`) -/

/-- `LieSubalgebra` wrapping `O55SymmetricBlockGrading.IsO55Lie` on `Mat55`. -/
def so55SplitLie : LieSubalgebra ℝ Mat55 where
  carrier := { X : Mat55 | IsO55Lie X }
  zero_mem' := by simp [IsO55Lie]
  add_mem' {_X _Y} hX hY := by
    dsimp [IsO55Lie] at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc
      (_Xᵀ * splitMetric + _Yᵀ * splitMetric) + (splitMetric * _X + splitMetric * _Y)
          = (_Xᵀ * splitMetric + splitMetric * _X) + (_Yᵀ * splitMetric + splitMetric * _Y) := by
        abel
      _ = 0 := by rw [hX, hY, add_zero]
  smul_mem' c {_X} hX := by
    dsimp [IsO55Lie] at *
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hX, smul_zero]
  lie_mem' {_X _Y} hX hY := commutator_mem_o55 hX hY

theorem trace_eq_zero_of_mem_so55SplitLie (X : Mat55) (hX : X ∈ so55SplitLie) :
    Matrix.trace X = 0 := by
  change IsO55Lie X at hX
  unfold IsO55Lie at hX
  have hmul : splitMetric * (Xᵀ * splitMetric + splitMetric * X) = 0 := by
    simpa using congrArg (fun A : Mat55 => splitMetric * A) hX
  have htraceRelation : splitMetric * Xᵀ * splitMetric + X = 0 := by
    calc
      splitMetric * Xᵀ * splitMetric + X =
          splitMetric * (Xᵀ * splitMetric + splitMetric * X) := by
            simp [Matrix.mul_add, mul_assoc, splitMetric_sq]
            rw [← mul_assoc, splitMetric_sq, one_mul]
      _ = 0 := hmul
  have hcycle : Matrix.trace (splitMetric * Xᵀ * splitMetric) = Matrix.trace X := by
    calc
      Matrix.trace (splitMetric * Xᵀ * splitMetric) =
          Matrix.trace (splitMetric * (Xᵀ * splitMetric)) := by rw [mul_assoc]
      _ = Matrix.trace ((Xᵀ * splitMetric) * splitMetric) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (Xᵀ * (splitMetric * splitMetric)) := by rw [mul_assoc]
      _ = Matrix.trace X := by rw [splitMetric_sq, mul_one, Matrix.trace_transpose]
  have htr := congrArg Matrix.trace htraceRelation
  rw [Matrix.trace_add, Matrix.trace_zero] at htr
  rw [hcycle] at htr
  linarith

theorem mem_skewAdjoint_iff_add_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (J A : Matrix n n ℝ) :
    A ∈ skewAdjointMatricesLieSubalgebra J ↔ Aᵀ * J + J * A = 0 := by
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_neg]
  constructor
  · intro h
    rw [h, neg_add_cancel]
  · intro h
    exact eq_neg_of_add_eq_zero_left h

/-- `LieSubalgebra` wrapping `Witt44IntoWitt55Bridge.etaW5`-skew matrices on `Fin 5 ⊕ Fin 5`. -/
def so55Witt55Lie : LieSubalgebra ℝ InfoGeometry.Canonical.Witt44IntoWitt55Bridge.Mat10 :=
  skewAdjointMatricesLieSubalgebra InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5

theorem reindex_fin10Equiv_splitMetric :
    Matrix.reindex fin10Equiv fin10Equiv splitMetric = J55 := by
  ext i j
  dsimp [Matrix.reindex, splitMetric, J55, Matrix.diagonal]
  rcases h_i : fin10Equiv.symm i with a | a <;> rcases h_j : fin10Equiv.symm j with b | b
  · have hi : i = fin10Equiv (Sum.inl a) := (Equiv.symm_apply_eq _).mp h_i
    have hj : j = fin10Equiv (Sum.inl b) := (Equiv.symm_apply_eq _).mp h_j
    subst hi hj
    simp [Matrix.fromBlocks, Matrix.one_apply, fin10Equiv_inl_lt]
  · have hi : i = fin10Equiv (Sum.inl a) := (Equiv.symm_apply_eq _).mp h_i
    have hj : j = fin10Equiv (Sum.inr b) := (Equiv.symm_apply_eq _).mp h_j
    subst hi hj
    have hne : fin10Equiv (Sum.inl a) ≠ fin10Equiv (Sum.inr b) :=
      fin10Equiv.injective.ne (by simp)
    simp [Matrix.fromBlocks, hne]
  · have hi : i = fin10Equiv (Sum.inr a) := (Equiv.symm_apply_eq _).mp h_i
    have hj : j = fin10Equiv (Sum.inl b) := (Equiv.symm_apply_eq _).mp h_j
    subst hi hj
    have hne : fin10Equiv (Sum.inr a) ≠ fin10Equiv (Sum.inl b) :=
      fin10Equiv.injective.ne (by simp)
    simp [Matrix.fromBlocks, hne]
  · have hi : i = fin10Equiv (Sum.inr a) := (Equiv.symm_apply_eq _).mp h_i
    have hj : j = fin10Equiv (Sum.inr b) := (Equiv.symm_apply_eq _).mp h_j
    subst hi hj
    by_cases hab : a = b <;> simp [Matrix.fromBlocks, Matrix.one_apply, fin10Equiv_inr_not_lt, hab]

/-- Ambient Lie algebra isomorphism `Matrix (Fin 10) (Fin 10) ℝ ≃ₗ⁅ℝ⁆ Mat55` via `fin10Equiv`. -/
def mat10ToMat55LieEquiv : Matrix (Fin 10) (Fin 10) ℝ ≃ₗ⁅ℝ⁆ Mat55 :=
  (Matrix.reindexAlgEquiv ℝ ℝ fin10Equiv.symm).toLieEquiv

theorem mat10ToMat55LieEquiv_apply (A : Matrix (Fin 10) (Fin 10) ℝ) :
    mat10ToMat55LieEquiv A = Matrix.reindex fin10Equiv.symm fin10Equiv.symm A := rfl

theorem mem_so55SplitLie_of_mem_krein {A : Matrix (Fin 10) (Fin 10) ℝ}
    (hA : A ∈ so55KreinLieSubalgebra) :
    mat10ToMat55LieEquiv A ∈ so55SplitLie := by
  change IsO55Lie (mat10ToMat55LieEquiv A)
  unfold IsO55Lie
  dsimp [so55KreinLieSubalgebra, IsSO55KreinMatrix] at hA
  have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ fin10Equiv.symm) hA
  simp only [map_add, map_mul, map_zero] at he
  have hT : Matrix.reindexAlgEquiv ℝ ℝ fin10Equiv.symm Aᵀ =
      (Matrix.reindex fin10Equiv.symm fin10Equiv.symm A)ᵀ := by
    ext p q
    simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
  have hM : Matrix.reindexAlgEquiv ℝ ℝ fin10Equiv.symm J55 = splitMetric := by
    rw [← reindex_fin10Equiv_splitMetric]
    ext p q
    simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
  rw [hT, hM] at he
  exact he

/-- Explicit Lie algebra isomorphism `so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ so55SplitLie`. -/
def kreinToSplitLieEquiv : so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ so55SplitLie where
  toFun A := ⟨mat10ToMat55LieEquiv (A : Matrix (Fin 10) (Fin 10) ℝ),
    mem_so55SplitLie_of_mem_krein A.2⟩
  invFun X := ⟨Matrix.reindex fin10Equiv fin10Equiv (X : Mat55), by
    have hX : IsO55Lie (X : Mat55) := X.2
    dsimp [IsO55Lie] at hX
    dsimp [so55KreinLieSubalgebra, IsSO55KreinMatrix]
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ fin10Equiv) hX
    simp only [map_add, map_mul, map_zero] at he
    have hT : Matrix.reindexAlgEquiv ℝ ℝ fin10Equiv (X : Mat55)ᵀ =
        (Matrix.reindex fin10Equiv fin10Equiv (X : Mat55))ᵀ := by
      ext i j
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    have hM : Matrix.reindexAlgEquiv ℝ ℝ fin10Equiv splitMetric = J55 :=
      reindex_fin10Equiv_splitMetric
    rw [hT, hM] at he
    exact he⟩
  left_inv A := by
    apply Subtype.ext
    ext i j
    simp [mat10ToMat55LieEquiv_apply, Matrix.reindex_apply]
  right_inv X := by
    apply Subtype.ext
    ext p q
    simp [mat10ToMat55LieEquiv_apply, Matrix.reindex_apply]
  map_add' A B := by
    apply Subtype.ext
    ext p q
    simp [mat10ToMat55LieEquiv_apply, Matrix.reindex_apply]
  map_smul' r A := by
    apply Subtype.ext
    ext p q
    simp [mat10ToMat55LieEquiv_apply, Matrix.reindex_apply]
  map_lie' {A B} := by
    apply Subtype.ext
    exact LieEquiv.map_lie mat10ToMat55LieEquiv (A : Matrix (Fin 10) (Fin 10) ℝ) B

theorem so55SplitLie_finrank : Module.finrank ℝ ↥so55SplitLie = 45 := by
  rw [← kreinToSplitLieEquiv.toLinearEquiv.finrank_eq, so55KreinLieSubalgebra_finrank]

/-- Integer Witt change-of-basis matrix for kernel-checked `decide` verification. -/
def P_wittZ : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 8, 0 => 1 | 9, 0 => 1
    | 8, 5 => 1 | 9, 5 => -1
    | 0, 1 => 1 | 4, 1 => 1 | 0, 6 => 1 | 4, 6 => -1
    | 1, 2 => 1 | 5, 2 => 1 | 1, 7 => 1 | 5, 7 => -1
    | 2, 3 => 1 | 6, 3 => 1 | 2, 8 => 1 | 6, 8 => -1
    | 3, 4 => 1 | 7, 4 => 1 | 3, 9 => 1 | 7, 9 => -1
    | _, _ => 0

def J55Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.diagonal fun i => if i.val < 5 then 1 else -1

def eta55Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if (i.val + 4 = j.val ∧ i.val < 4) ∨ (j.val + 4 = i.val ∧ j.val < 4) ∨
        (i.val = 8 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 8) then 1 else 0

theorem P_wittZ_mul_J55Z_ne : P_wittZ * J55Z ≠ J55Z * P_wittZ := by
  intro h
  have h06 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => M 0 6) h
  revert h06
  decide

/-- Rational change-of-basis matrix $P_{\mathrm{witt}}$ mapping the $J_{5,5}$ basis to
the `SO55MatrixSubalgebra.eta55` Witt basis (`P_wittᵀ * eta55 * P_witt = 2 • J55`). -/
def P_witt : Matrix (Fin 10) (Fin 10) ℝ :=
  P_wittZ.map (Int.castRingHom ℝ)

/-- Inverse matrix $Q_{\mathrm{witt}} = \frac{1}{2} P_{\mathrm{witt}}^T$. -/
def Q_witt : Matrix (Fin 10) (Fin 10) ℝ := (1 / 2 : ℝ) • P_wittᵀ

theorem eta55_apply_eq (i j : Fin 10) :
    InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 i j =
      if (i.val + 4 = j.val ∧ i.val < 4) ∨ (j.val + 4 = i.val ∧ j.val < 4) ∨
          (i.val = 8 ∧ j.val = 9) ∨ (i.val = 9 ∧ j.val = 8) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Lie.SO55MatrixSubalgebra.eta55,
      InfoGeometry.Lie.SO55MatrixSubalgebra.eta55LeviMat10,
      InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.eta55Levi,
      InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.eta44,
      InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.eta2,
      InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.etaW,
      InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.fin10Equiv,
      InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv,
      Matrix.fromBlocks, Matrix.one_apply] <;> decide

theorem J55_eq_map_J55Z : J55 = J55Z.map (Int.castRingHom ℝ) := by
  ext i j
  dsimp [J55, J55Z, Matrix.diagonal]
  split_ifs <;> simp

theorem eta55_eq_map_eta55Z :
    InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 = eta55Z.map (Int.castRingHom ℝ) := by
  ext i j
  rw [eta55_apply_eq]
  dsimp [eta55Z]
  split_ifs <;> simp

theorem P_wittZ_transpose_mul_P_wittZ : P_wittZᵀ * P_wittZ = (2 : ℤ) • 1 := by
  decide

theorem P_wittZ_mul_P_wittZ_transpose : P_wittZ * P_wittZᵀ = (2 : ℤ) • 1 := by
  decide

theorem P_wittZ_transpose_mul_eta55Z_mul_P_wittZ :
    P_wittZᵀ * eta55Z * P_wittZ = (2 : ℤ) • J55Z := by
  decide

theorem P_witt_transpose_mul_P_witt : P_wittᵀ * P_witt = (2 : ℝ) • 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
    P_wittZ_transpose_mul_P_wittZ
  dsimp [P_witt]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h ⊢
  refine h.trans ?_
  split_ifs <;> norm_num

theorem P_witt_mul_P_witt_transpose : P_witt * P_wittᵀ = (2 : ℝ) • 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
    P_wittZ_mul_P_wittZ_transpose
  dsimp [P_witt]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h ⊢
  refine h.trans ?_
  split_ifs <;> norm_num

theorem Q_witt_mul_P_witt : Q_witt * P_witt = 1 := by
  rw [Q_witt, smul_mul_assoc, P_witt_transpose_mul_P_witt, smul_smul]
  norm_num

theorem P_witt_mul_Q_witt : P_witt * Q_witt = 1 := by
  rw [Q_witt, mul_smul_comm, P_witt_mul_P_witt_transpose, smul_smul]
  norm_num

theorem P_witt_transpose_mul_eta55_mul_P_witt :
    P_wittᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * P_witt = (2 : ℝ) • J55 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
    P_wittZ_transpose_mul_eta55Z_mul_P_wittZ
  dsimp [P_witt]
  rw [eta55_eq_map_eta55Z, J55_eq_map_J55Z]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h ⊢
  simpa using h

theorem Q_witt_transpose_mul_J55_mul_Q_witt :
    Q_wittᵀ * J55 * Q_witt = (1 / 2 : ℝ) • InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 := by
  have h := congrArg (fun M => Q_wittᵀ * M * Q_witt) P_witt_transpose_mul_eta55_mul_P_witt
  have hL : Q_wittᵀ * (P_wittᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * P_witt) * Q_witt =
      InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 := by
    have hQP : P_witt * Q_witt = 1 := P_witt_mul_Q_witt
    have hQP_T : Q_wittᵀ * P_wittᵀ = 1 := by
      rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
    calc
      Q_wittᵀ * (P_wittᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * P_witt) * Q_witt
          = (Q_wittᵀ * P_wittᵀ) * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * (P_witt * Q_witt) := by
        noncomm_ring
      _ = InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 := by
        rw [hQP_T, hQP, Matrix.one_mul, Matrix.mul_one]
  rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h
  have hhalf := congrArg (fun M => (1 / 2 : ℝ) • M) h
  simpa [smul_smul] using hhalf.symm

/-- Ambient Lie algebra isomorphism `Matrix (Fin 10) (Fin 10) ℝ ≃ₗ⁅ℝ⁆ SO55MatrixSubalgebra.Mat10`
via rational Witt conjugation `X ↦ P_witt * X * Q_witt`. -/
def mat10KreinToWittLieEquiv :
    Matrix (Fin 10) (Fin 10) ℝ ≃ₗ⁅ℝ⁆ InfoGeometry.Lie.SO55MatrixSubalgebra.Mat10 where
  toFun A := P_witt * A * Q_witt
  invFun B := Q_witt * B * P_witt
  left_inv A := by
    calc
      Q_witt * (P_witt * A * Q_witt) * P_witt
          = (Q_witt * P_witt) * A * (Q_witt * P_witt) := by noncomm_ring
      _ = A := by rw [Q_witt_mul_P_witt, Matrix.one_mul, Matrix.mul_one]
  right_inv B := by
    calc
      P_witt * (Q_witt * B * P_witt) * Q_witt
          = (P_witt * Q_witt) * B * (P_witt * Q_witt) := by noncomm_ring
      _ = B := by rw [P_witt_mul_Q_witt, Matrix.one_mul, Matrix.mul_one]
  map_add' A₁ A₂ := by noncomm_ring
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {A₁ A₂} := by
    change P_witt * (A₁ * A₂ - A₂ * A₁) * Q_witt =
      (P_witt * A₁ * Q_witt) * (P_witt * A₂ * Q_witt) -
        (P_witt * A₂ * Q_witt) * (P_witt * A₁ * Q_witt)
    symm
    calc
      (P_witt * A₁ * Q_witt) * (P_witt * A₂ * Q_witt) -
          (P_witt * A₂ * Q_witt) * (P_witt * A₁ * Q_witt)
          = P_witt * A₁ * (Q_witt * P_witt) * A₂ * Q_witt -
              P_witt * A₂ * (Q_witt * P_witt) * A₁ * Q_witt := by noncomm_ring
      _ = P_witt * (A₁ * A₂ - A₂ * A₁) * Q_witt := by
        rw [Q_witt_mul_P_witt]
        noncomm_ring

theorem mem_so55Witt_of_mem_krein {A : Matrix (Fin 10) (Fin 10) ℝ}
    (hA : A ∈ so55KreinLieSubalgebra) :
    mat10KreinToWittLieEquiv A ∈ InfoGeometry.Lie.SO55MatrixSubalgebra.so55LieSubalgebra := by
  rw [InfoGeometry.Lie.SO55MatrixSubalgebra.mem_so55LieSubalgebra,
    InfoGeometry.Lie.SO55MatrixSubalgebra.IsSO55Matrix]
  change (P_witt * A * Q_witt)ᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 +
      InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * (P_witt * A * Q_witt) = 0
  have hA' : Aᵀ * J55 + J55 * A = 0 := hA
  have heta : (2 : ℝ) • (Q_wittᵀ * J55 * Q_witt) =
      InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 := by
    rw [Q_witt_transpose_mul_J55_mul_Q_witt, smul_smul]
    norm_num
  have hPQ : Q_witt * P_witt = 1 := Q_witt_mul_P_witt
  have hPQ_T : P_wittᵀ * Q_wittᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  calc
    (P_witt * A * Q_witt)ᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 +
        InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * (P_witt * A * Q_witt)
        = (P_witt * A * Q_witt)ᵀ * ((2 : ℝ) • (Q_wittᵀ * J55 * Q_witt)) +
            ((2 : ℝ) • (Q_wittᵀ * J55 * Q_witt)) * (P_witt * A * Q_witt) := by
          rw [← heta]
    _ = (2 : ℝ) • (Q_wittᵀ * Aᵀ * (P_wittᵀ * Q_wittᵀ) * J55 * Q_witt +
          Q_wittᵀ * J55 * (Q_witt * P_witt) * A * Q_witt) := by
        simp only [Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
        apply congrArg ((2 : ℝ) • ·)
        noncomm_ring
    _ = (2 : ℝ) • (Q_wittᵀ * (Aᵀ * J55 + J55 * A) * Q_witt) := by
        rw [hPQ_T, hPQ]
        apply congrArg ((2 : ℝ) • ·)
        noncomm_ring
    _ = 0 := by rw [hA']; simp

/-- Explicit $\sqrt{2}$-free Lie algebra isomorphism
`so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ SO55MatrixSubalgebra.so55LieSubalgebra`. -/
def kreinToWittLieEquiv :
    so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ InfoGeometry.Lie.SO55MatrixSubalgebra.so55LieSubalgebra where
  toFun A := ⟨mat10KreinToWittLieEquiv (A : Matrix (Fin 10) (Fin 10) ℝ),
    mem_so55Witt_of_mem_krein A.2⟩
  invFun B := ⟨mat10KreinToWittLieEquiv.symm (B : Matrix (Fin 10) (Fin 10) ℝ), by
    change IsSO55KreinMatrix (Q_witt * (B : Matrix (Fin 10) (Fin 10) ℝ) * P_witt)
    dsimp [IsSO55KreinMatrix]
    let B' : Matrix (Fin 10) (Fin 10) ℝ := B
    have hB : B'ᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 +
        InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * B' = 0 := B.2
    have hJ : (1 / 2 : ℝ) • (P_wittᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * P_witt) =
        J55 := by
      rw [P_witt_transpose_mul_eta55_mul_P_witt, smul_smul]
      norm_num
    have hQP : P_witt * Q_witt = 1 := P_witt_mul_Q_witt
    have hQP_T : Q_wittᵀ * P_wittᵀ = 1 := by
      rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
    calc
      (Q_witt * B' * P_witt)ᵀ * J55 + J55 * (Q_witt * B' * P_witt)
          = (Q_witt * B' * P_witt)ᵀ * ((1 / 2 : ℝ) •
              (P_wittᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * P_witt)) +
            ((1 / 2 : ℝ) • (P_wittᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * P_witt)) *
              (Q_witt * B' * P_witt) := by
            rw [← hJ]
      _ = (1 / 2 : ℝ) • (P_wittᵀ * B'ᵀ * (Q_wittᵀ * P_wittᵀ) *
              InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * P_witt +
            P_wittᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * (P_witt * Q_witt) *
              B' * P_witt) := by
          simp only [Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
          apply congrArg ((1 / 2 : ℝ) • ·)
          noncomm_ring
      _ = (1 / 2 : ℝ) • (P_wittᵀ * (B'ᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 +
            InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * B') * P_witt) := by
          rw [hQP_T, hQP]
          apply congrArg ((1 / 2 : ℝ) • ·)
          noncomm_ring
      _ = 0 := by rw [hB]; simp⟩
  left_inv A := by
    apply Subtype.ext
    exact mat10KreinToWittLieEquiv.left_inv (A : Matrix (Fin 10) (Fin 10) ℝ)
  right_inv B := by
    apply Subtype.ext
    exact mat10KreinToWittLieEquiv.right_inv (B : Matrix (Fin 10) (Fin 10) ℝ)
  map_add' A₁ A₂ := by
    apply Subtype.ext
    exact mat10KreinToWittLieEquiv.map_add (A₁ : Matrix (Fin 10) (Fin 10) ℝ) A₂
  map_smul' c A := by
    apply Subtype.ext
    exact mat10KreinToWittLieEquiv.map_smul c (A : Matrix (Fin 10) (Fin 10) ℝ)
  map_lie' {A₁ A₂} := by
    apply Subtype.ext
    exact LieEquiv.map_lie mat10KreinToWittLieEquiv (A₁ : Matrix (Fin 10) (Fin 10) ℝ) A₂

/-- Explicit Lie algebra isomorphism `so55SplitLie ≃ₗ⁅ℝ⁆ SO55MatrixSubalgebra.so55LieSubalgebra`. -/
def splitToWittLieEquiv :
    so55SplitLie ≃ₗ⁅ℝ⁆ InfoGeometry.Lie.SO55MatrixSubalgebra.so55LieSubalgebra :=
  kreinToSplitLieEquiv.symm.trans kreinToWittLieEquiv

/-- Index equivalence aligning `Witt44IntoWitt55Bridge.Mat10` (`Fin 5 ⊕ Fin 5`)
with `SO55MatrixSubalgebra.Mat10` (`Fin 10`, where indices `0..3, 4..7` carry `W_{4,4}` and `8,9` carry `H`). -/
def witt55ToFin10 : Fin 5 ⊕ Fin 5 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl i => if h : i.val < 4 then ⟨i.val, by omega⟩ else ⟨8, by decide⟩
    | Sum.inr i => if h : i.val < 4 then ⟨i.val + 4, by omega⟩ else ⟨9, by decide⟩
  invFun k :=
    if h4 : k.val < 4 then Sum.inl ⟨k.val, by omega⟩
    else if h8 : k.val < 8 then Sum.inr ⟨k.val - 4, by omega⟩
    else if k.val = 8 then Sum.inl ⟨4, by decide⟩
    else Sum.inr ⟨4, by decide⟩
  left_inv s := by
    rcases s with i | i <;> fin_cases i <;> decide
  right_inv k := by
    fin_cases k <;> decide

theorem reindex_witt55ToFin10_etaW5 :
    Matrix.reindex witt55ToFin10 witt55ToFin10
        InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 =
      InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5,
      eta55_apply_eq, witt55ToFin10, Matrix.fromBlocks, Matrix.one_apply] <;> decide

/-- Explicit Lie algebra isomorphism between `Witt44IntoWitt55Bridge`'s `so55Witt55Lie`
and `SO55MatrixSubalgebra.so55LieSubalgebra`. -/
def witt55ToSO55Mat10LieEquiv :
    so55Witt55Lie ≃ₗ⁅ℝ⁆ InfoGeometry.Lie.SO55MatrixSubalgebra.so55LieSubalgebra where
  toFun M := ⟨Matrix.reindex witt55ToFin10 witt55ToFin10
      (M : InfoGeometry.Canonical.Witt44IntoWitt55Bridge.Mat10), by
    rw [InfoGeometry.Lie.SO55MatrixSubalgebra.mem_so55LieSubalgebra,
      InfoGeometry.Lie.SO55MatrixSubalgebra.IsSO55Matrix, ← reindex_witt55ToFin10_etaW5]
    have hM : (M : InfoGeometry.Canonical.Witt44IntoWitt55Bridge.Mat10)ᵀ *
          InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 +
        InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 *
          (M : InfoGeometry.Canonical.Witt44IntoWitt55Bridge.Mat10) = 0 :=
      (mem_skewAdjoint_iff_add_eq_zero _ _).mp M.2
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10) hM
    simp only [map_add, map_mul, map_zero] at he
    have hT : Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10
          (M : InfoGeometry.Canonical.Witt44IntoWitt55Bridge.Mat10)ᵀ =
        (Matrix.reindex witt55ToFin10 witt55ToFin10
          (M : InfoGeometry.Canonical.Witt44IntoWitt55Bridge.Mat10))ᵀ := by
      ext i j
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    simpa [Matrix.reindexAlgEquiv, hT] using he⟩
  invFun N := ⟨Matrix.reindex witt55ToFin10.symm witt55ToFin10.symm (N : Matrix (Fin 10) (Fin 10) ℝ), by
    change Matrix.reindex witt55ToFin10.symm witt55ToFin10.symm (N : Matrix (Fin 10) (Fin 10) ℝ) ∈
      skewAdjointMatricesLieSubalgebra InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5
    rw [mem_skewAdjoint_iff_add_eq_zero]
    have hN : (N : Matrix (Fin 10) (Fin 10) ℝ)ᵀ * InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 +
        InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 * N = 0 := N.2
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10.symm) hN
    simp only [map_add, map_mul, map_zero] at he
    have hT : Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10.symm
          (N : Matrix (Fin 10) (Fin 10) ℝ)ᵀ =
        (Matrix.reindex witt55ToFin10.symm witt55ToFin10.symm
          (N : Matrix (Fin 10) (Fin 10) ℝ))ᵀ := by
      ext p q
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    have hE : Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10.symm
          InfoGeometry.Lie.SO55MatrixSubalgebra.eta55 =
        InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 := by
      rw [← reindex_witt55ToFin10_etaW5]
      ext p q
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    rw [hT, hE] at he
    exact he⟩
  left_inv M := by
    apply Subtype.ext
    ext p q
    simp [Matrix.reindex_apply]
  right_inv N := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply]
  map_add' M₁ M₂ := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply]
  map_smul' c M := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply]
  map_lie' {M₁ M₂} := by
    apply Subtype.ext
    change Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10
        ((M₁ : InfoGeometry.Canonical.Witt44IntoWitt55Bridge.Mat10) * M₂ - M₂ * M₁) =
      Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10 M₁ *
          Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10 M₂ -
        Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10 M₂ *
          Matrix.reindexAlgEquiv ℝ ℝ witt55ToFin10 M₁
    simp only [map_sub, map_mul]

/-- Explicit Lie algebra isomorphism `so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ so55Witt55Lie`. -/
def kreinToWitt55LieEquiv : so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ so55Witt55Lie :=
  kreinToWittLieEquiv.trans witt55ToSO55Mat10LieEquiv.symm

/-- Explicit Lie algebra isomorphism `so55SplitLie ≃ₗ⁅ℝ⁆ so55Witt55Lie`. -/
def splitToWitt55LieEquiv : so55SplitLie ≃ₗ⁅ℝ⁆ so55Witt55Lie :=
  splitToWittLieEquiv.trans witt55ToSO55Mat10LieEquiv.symm

/-- Exact alignment between `Witt44IntoWitt55Bridge.extWittBlock` and
`G2SO44SO55LieInclusionBridge.so44ToSO55` under `witt55ToFin10`. -/
theorem reindex_witt55ToFin10_extWittBlock
    (M : InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.WittBlockMatrix) :
    Matrix.reindex witt55ToFin10 witt55ToFin10
        (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.toMat10
          (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.extWittBlock M)) =
      InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55
        (Matrix.reindex
          InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv.symm
          InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv.symm
          (InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.toMat8 M)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, witt55ToFin10,
      InfoGeometry.Canonical.Witt44IntoWitt55Bridge.toMat10,
      InfoGeometry.Canonical.Witt44IntoWitt55Bridge.extWittBlock,
      InfoGeometry.Canonical.Witt44IntoWitt55Bridge.ext4to5,
      InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55,
      InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.fin10Equiv,
      InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv,
      InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.toMat8,
      Matrix.fromBlocks]

/-- Coordinate support of the $(2,4)$ conformal sector in `Fin 10`. -/
def S24 : Finset (Fin 10) := {0, 1, 5, 7, 8, 9}

/-- Coordinate support of the $(3,1)$ internal Lorentz sector in `Fin 10`. -/
def S31 : Finset (Fin 10) := {2, 3, 4, 6}

theorem S24_disjoint_S31 : Disjoint S24 S31 := by
  decide

theorem S24_union_S31 : S24 ∪ S31 = Finset.univ := by
  decide

/-- Bridge to `PolarizedMinkowski55`: $6$-dimensional $(2,4)$ conformal slice
`((α, U), (β, -U))` inside `Boundary55`. -/
def conformalBoundarySlice :
    (ℝ × ℝ × Minkowski13) →ₗ[ℝ] Boundary55 where
  toFun x := ((x.1, x.2.2), (x.2.1, -x.2.2))
  map_add' x y := by
    rcases x with ⟨a₁, b₁, t₁, u₁⟩
    rcases y with ⟨a₂, b₂, t₂, u₂⟩
    simp [neg_add, add_comm]
  map_smul' c x := by
    rcases x with ⟨a, b, t, u⟩
    simp [smul_neg]

/-- Bridge to `PolarizedMinkowski55`: $4$-dimensional $(3,1)$ internal Lorentz slice
`((0, W), (0, W))` inside `Boundary55`. -/
def internalLorentzSlice : Minkowski13 →ₗ[ℝ] Boundary55 where
  toFun w := ((0, w), (0, w))
  map_add' w₁ w₂ := by
    rcases w₁ with ⟨t₁, x₁⟩
    rcases w₂ with ⟨t₂, x₂⟩
    simp
  map_smul' c w := by
    rcases w with ⟨t, x⟩
    simp

theorem boundaryQuadratic_conformalSlice (α β : ℝ) (u : Minkowski13) :
    boundaryQuadratic (conformalBoundarySlice (α, β, u)) =
      α * β + u.1 ^ 2 - ∑ i : Fin 3, u.2 i ^ 2 := by
  rcases u with ⟨t, x⟩
  simp [conformalBoundarySlice, boundaryQuadratic_apply, Fin.sum_univ_three, sq]
  ring

theorem boundaryQuadratic_internalLorentz (w : Minkowski13) :
    boundaryQuadratic (internalLorentzSlice w) =
      -(w.1 ^ 2 - ∑ i : Fin 3, w.2 i ^ 2) := by
  rcases w with ⟨t, x⟩
  simp [internalLorentzSlice, boundaryQuadratic_apply, Fin.sum_univ_three, sq]
  ring

theorem boundary_conformal_internal_orthogonal (x : ℝ × ℝ × Minkowski13) (w : Minkowski13) :
    QuadraticMap.polar boundaryQuadratic (conformalBoundarySlice x) (internalLorentzSlice w) = 0 := by
  rcases x with ⟨α, β, t, u⟩
  rcases w with ⟨s, v⟩
  rw [boundary_polar]
  dsimp [conformalBoundarySlice, internalLorentzSlice, mixedPairing]
  simp only [LinearMap.mk₂_apply, Fin.sum_univ_three, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
    zero_mul, mul_zero, sub_zero, zero_sub]
  ring

theorem boundary_conformal_internal_isCompl :
    IsCompl (LinearMap.range conformalBoundarySlice) (LinearMap.range internalLorentzSlice) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro z ⟨⟨x, hx⟩, ⟨w, hw⟩⟩
    rw [← hx] at hw
    rcases x with ⟨α, β, t, u⟩
    rcases w with ⟨s, v⟩
    have h1 := congrArg (fun q : Boundary55 => q.1.1) hw
    have h2 := congrArg (fun q : Boundary55 => q.2.1) hw
    have h3t := congrArg (fun q : Boundary55 => q.1.2.1) hw
    have h4t := congrArg (fun q : Boundary55 => q.2.2.1) hw
    have h3u := congrArg (fun q : Boundary55 => q.1.2.2) hw
    have h4u := congrArg (fun q : Boundary55 => q.2.2.2) hw
    simp only [internalLorentzSlice, conformalBoundarySlice, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk.injEq, Prod.fst_neg, Prod.snd_neg] at h1 h2 h3t h4t h3u h4u
    have hs : s = 0 := by linarith
    have ht : t = 0 := by linarith
    have hv : v = 0 := by
      funext i
      have hi1 : v i = u i := congrFun h3u i
      have hi2 : v i = -u i := congrFun h4u i
      change v i = 0
      linarith
    have hα : α = 0 := h1.symm
    have hβ : β = 0 := h2.symm
    rw [← hx, hα, hβ, ht]
    have hu : u = 0 := by
      funext i
      have hi1 : v i = u i := congrFun h3u i
      have hi2 : v i = -u i := congrFun h4u i
      change u i = 0
      linarith
    rw [hu]
    simp [conformalBoundarySlice]
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    rcases z with ⟨⟨α, u⟩, ⟨β, v⟩⟩
    rw [Submodule.mem_sup]
    refine ⟨conformalBoundarySlice (α, β, (1 / 2 : ℝ) • (u - v)), ⟨_, rfl⟩,
      internalLorentzSlice ((1 / 2 : ℝ) • (u + v)), ⟨_, rfl⟩, ?_⟩
    simp only [conformalBoundarySlice, internalLorentzSlice, LinearMap.coe_mk, AddHom.coe_mk]
    rcases u with ⟨t₁, x₁⟩
    rcases v with ⟨t₂, x₂⟩
    apply Prod.ext <;> apply Prod.ext
    · simp
    · apply Prod.ext <;> simp <;> try (funext i; simp; ring)
      ring
    · simp
    · apply Prod.ext <;> simp <;> try (funext i; simp; ring)
      ring

/-- Convert `Clifford55.V55` vectors to `Fin 10 → ℝ` via `fin10Equiv`. -/
def v55ToFin10 (v : InfoGeometry.Clifford.Clifford55.V55) (i : Fin 10) : ℝ :=
  match fin10Equiv.symm i with
  | Sum.inl k => v.1 k
  | Sum.inr k => v.2 k

theorem fin10Equiv_symm_vals :
    fin10Equiv.symm 0 = Sum.inl 0 ∧ fin10Equiv.symm 1 = Sum.inl 1 ∧
    fin10Equiv.symm 2 = Sum.inl 2 ∧ fin10Equiv.symm 3 = Sum.inl 3 ∧
    fin10Equiv.symm 4 = Sum.inl 4 ∧ fin10Equiv.symm 5 = Sum.inr 0 ∧
    fin10Equiv.symm 6 = Sum.inr 1 ∧ fin10Equiv.symm 7 = Sum.inr 2 ∧
    fin10Equiv.symm 8 = Sum.inr 3 ∧ fin10Equiv.symm 9 = Sum.inr 4 := by
  decide

theorem diagonalEquiv_conformalSlice_support (α β : ℝ) (u : Minkowski13)
    {i : Fin 10} (hi : i ∉ S24) :
    v55ToFin10 (diagonalEquiv (conformalBoundarySlice (α, β, u))) i = 0 := by
  rcases u with ⟨t, x⟩
  fin_cases i
  all_goals
    try (exfalso; exact hi (by decide))
  all_goals
    simp [v55ToFin10, diagonalEquiv, conformalBoundarySlice, fin10Equiv_symm_vals]

theorem diagonalEquiv_internalLorentz_support (w : Minkowski13)
    {i : Fin 10} (hi : i ∉ S31) :
    v55ToFin10 (diagonalEquiv (internalLorentzSlice w)) i = 0 := by
  rcases w with ⟨t, x⟩
  fin_cases i
  all_goals
    try (exfalso; exact hi (by decide))
  all_goals
    simp [v55ToFin10, diagonalEquiv, internalLorentzSlice, fin10Equiv_symm_vals]

/-! ## Section 3: Pillar 1 — $\mathfrak{so}(2,4) \oplus \mathfrak{so}(1,3)' \subset \mathfrak{so}(5,5)$ -/

/-- $\mathfrak{so}(2,4) \le \mathfrak{so}(5,5)$ supported on `S24 = {0, 1, 5, 7, 8, 9}`. -/
def so24Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S24

/-- $\mathfrak{so}(1,3)' \le \mathfrak{so}(5,5)$ supported on `S31 = {2, 3, 4, 6}`. -/
def so13PrimeSubalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S31

theorem so24Subalgebra_le_so55 : so24Subalgebra ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S24

theorem so13PrimeSubalgebra_le_so55 : so13PrimeSubalgebra ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S31

theorem so24_finrank : Module.finrank ℝ ↥so24Subalgebra = 15 := by
  rw [so24Subalgebra, soBlockSubalgebra_finrank]
  decide

theorem so13Prime_finrank : Module.finrank ℝ ↥so13PrimeSubalgebra = 6 := by
  rw [so13PrimeSubalgebra, soBlockSubalgebra_finrank]
  decide

theorem so24_mul_so13Prime {X Y : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so24Subalgebra) (hY : Y ∈ so13PrimeSubalgebra) : X * Y = 0 :=
  soBlockSubalgebra_mul_zero_of_disjoint S24_disjoint_S31 hX hY

theorem so24_comm_so13Prime :
    ∀ X ∈ so24Subalgebra, ∀ Y ∈ so13PrimeSubalgebra, ⁅X, Y⁆ = 0 :=
  fun _ hX _ hY => soBlockSubalgebra_comm_of_disjoint S24_disjoint_S31 hX hY

theorem so24_inf_so13Prime : so24Subalgebra ⊓ so13PrimeSubalgebra = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  have hDisj := soBlockSubalgebra_disjoint_of_disjoint S24_disjoint_S31
  have hmem : X ∈ (⊥ : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) := by
    rw [← hDisj.eq_bot]
    exact ⟨hX.1, hX.2⟩
  exact hmem

/-- Commuting $21$-dimensional direct-sum Lie subalgebra
$\mathfrak{so}(2,4) \oplus \mathfrak{so}(1,3)' \le \mathfrak{so}(5,5)$. -/
def so24PlusSo13Prime : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  semidirectLieSubalgebra so24Subalgebra so13PrimeSubalgebra fun _ hX _ hY => by
    rw [so24_comm_so13Prime _ hX _ hY]
    exact so13PrimeSubalgebra.zero_mem

theorem so24PlusSo13Prime_le_so55 : so24PlusSo13Prime ≤ so55KreinLieSubalgebra :=
  semidirect_le _ so24Subalgebra_le_so55 so13PrimeSubalgebra_le_so55

theorem so24PlusSo13Prime_finrank : Module.finrank ℝ ↥so24PlusSo13Prime = 21 := by
  refine (semidirectLieSubalgebra_finrank _ _ _
    (soBlockSubalgebra_disjoint_of_disjoint S24_disjoint_S31)).trans ?_
  change Module.finrank ℝ ↥so24Subalgebra + Module.finrank ℝ ↥so13PrimeSubalgebra = 21
  rw [so24_finrank, so13Prime_finrank]

/-- Abstract $(1,3)$ Lorentz metric on `Fin 1 ⊕ Fin 3`. -/
def eta13Mat : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Abstract Lie algebra $\mathfrak{so}(1,3)$ on `Fin 1 ⊕ Fin 3`. -/
def so13AbstractLie : LieSubalgebra ℝ (Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :=
  skewAdjointMatricesLieSubalgebra eta13Mat

/-- Equivalence `(Fin 1 ⊕ Fin 3) ⊕ Fin 6 ≃ Fin 10` placing `Fin 1 ⊕ Fin 3` on `S31` and `Fin 6` on `S24`. -/
def lorPrimeSplit : (Fin 1 ⊕ Fin 3) ⊕ Fin 6 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl (Sum.inl _) => 6
    | Sum.inl (Sum.inr 0) => 2
    | Sum.inl (Sum.inr 1) => 3
    | Sum.inl (Sum.inr 2) => 4
    | Sum.inr 0 => 0
    | Sum.inr 1 => 1
    | Sum.inr 2 => 5
    | Sum.inr 3 => 7
    | Sum.inr 4 => 8
    | Sum.inr 5 => 9
  invFun k := match k with
    | 0 => Sum.inr 0
    | 1 => Sum.inr 1
    | 2 => Sum.inl (Sum.inr 0)
    | 3 => Sum.inl (Sum.inr 1)
    | 4 => Sum.inl (Sum.inr 2)
    | 5 => Sum.inr 2
    | 6 => Sum.inl (Sum.inl 0)
    | 7 => Sum.inr 3
    | 8 => Sum.inr 4
    | 9 => Sum.inr 5
  left_inv s := by
    rcases s with (a | a) | b
    · fin_cases a
      rfl
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Helper embedding `Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ → Matrix (Fin 10) (Fin 10) ℝ` onto `S31`. -/
def embed13PrimeMat (A : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.reindex lorPrimeSplit lorPrimeSplit (Matrix.fromBlocks A 0 0 0)

theorem embed13PrimeMat_mul (A B : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :
    embed13PrimeMat (A * B) = embed13PrimeMat A * embed13PrimeMat B := by
  dsimp [embed13PrimeMat]
  change Matrix.reindexAlgEquiv ℝ ℝ lorPrimeSplit (Matrix.fromBlocks (A * B) 0 0 0) =
    Matrix.reindexAlgEquiv ℝ ℝ lorPrimeSplit (Matrix.fromBlocks A 0 0 0) *
      Matrix.reindexAlgEquiv ℝ ℝ lorPrimeSplit (Matrix.fromBlocks B 0 0 0)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp

theorem embed13PrimeMat_mem_so13Prime {A : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ}
    (hA : A ∈ so13AbstractLie) : embed13PrimeMat A ∈ so13PrimeSubalgebra := by
  have hSkew : Aᵀ * eta13Mat + eta13Mat * A = 0 :=
    (mem_skewAdjoint_iff_add_eq_zero _ _).mp hA
  refine ⟨?_, ?_⟩
  · dsimp [IsSO55KreinMatrix, J55_eq_diagonal_sign55]
    ext i j
    rw [Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply,
      Matrix.transpose_apply, Matrix.zero_apply]
    rcases hi : lorPrimeSplit.symm i with a | a <;> rcases hj : lorPrimeSplit.symm j with b | b
    · have hi' : i = lorPrimeSplit (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = lorPrimeSplit (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      have hEntry := congrFun (congrFun hSkew a) b
      dsimp [embed13PrimeMat, Matrix.reindex_apply, Matrix.fromBlocks]
      simp only [Equiv.symm_apply_apply]
      rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, eta13Mat, Matrix.fromBlocks, Matrix.one_apply,
          Fin.sum_univ_three, sign55, lorPrimeSplit] at hEntry ⊢ <;>
        linarith
    · have hi' : i = lorPrimeSplit (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = lorPrimeSplit (Sum.inr b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp [embed13PrimeMat, Matrix.reindex_apply, Matrix.fromBlocks]
    · have hi' : i = lorPrimeSplit (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = lorPrimeSplit (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp [embed13PrimeMat, Matrix.reindex_apply, Matrix.fromBlocks]
    · have hi' : i = lorPrimeSplit (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = lorPrimeSplit (Sum.inr b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp [embed13PrimeMat, Matrix.reindex_apply, Matrix.fromBlocks]
  · intro i j hij
    dsimp [embed13PrimeMat, Matrix.reindex_apply]
    rcases hi : lorPrimeSplit.symm i with a | a <;> rcases hj : lorPrimeSplit.symm j with b | b
    · have hi' : i = lorPrimeSplit (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = lorPrimeSplit (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      exfalso
      rcases hij with h1 | h2
      · rcases a with a | a <;> fin_cases a <;> exact h1 (by decide)
      · rcases b with b | b <;> fin_cases b <;> exact h2 (by decide)
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks]

/-- Explicit Lie algebra isomorphism $\mathfrak{so}(1,3) \simeq_{\mathrm{Lie}} \mathfrak{so}(1,3)'$. -/
def so13EquivSo13Prime : so13AbstractLie ≃ₗ⁅ℝ⁆ so13PrimeSubalgebra where
  toFun A := ⟨embed13PrimeMat (A : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ),
    embed13PrimeMat_mem_so13Prime A.2⟩
  invFun B := ⟨Matrix.of (fun a b =>
      (B : Matrix (Fin 10) (Fin 10) ℝ) (lorPrimeSplit (Sum.inl a)) (lorPrimeSplit (Sum.inl b))), by
    change Matrix.of (fun a b =>
      (B : Matrix (Fin 10) (Fin 10) ℝ) (lorPrimeSplit (Sum.inl a)) (lorPrimeSplit (Sum.inl b))) ∈
      skewAdjointMatricesLieSubalgebra eta13Mat
    rw [mem_skewAdjoint_iff_add_eq_zero]
    have hB := (isSO55KreinMatrix_iff_entry _).mp B.2.1
    ext a b
    have hEntry := hB (lorPrimeSplit (Sum.inl a)) (lorPrimeSplit (Sum.inl b))
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, eta13Mat, Matrix.fromBlocks, Matrix.one_apply,
        Fin.sum_univ_three, sign55, lorPrimeSplit] at hEntry ⊢ <;>
      linarith⟩
  left_inv A := by
    apply Subtype.ext
    ext a b
    simp [embed13PrimeMat, Matrix.reindex_apply, Matrix.fromBlocks]
  right_inv B := by
    apply Subtype.ext
    ext i j
    dsimp [embed13PrimeMat, Matrix.reindex_apply]
    rcases hi : lorPrimeSplit.symm i with a | a <;> rcases hj : lorPrimeSplit.symm j with b | b
    · have hi' : i = lorPrimeSplit (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = lorPrimeSplit (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp [Matrix.fromBlocks]
    · have hj' : j = lorPrimeSplit (Sum.inr b) := (Equiv.symm_apply_eq _).mp hj
      subst hj'
      have hnot : lorPrimeSplit (Sum.inr b) ∉ S31 := by fin_cases b <;> simp [lorPrimeSplit, S31]
      exact (B.2.2 i _ (Or.inr hnot)).symm
    · have hi' : i = lorPrimeSplit (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      have hnot : lorPrimeSplit (Sum.inr a) ∉ S31 := by fin_cases a <;> simp [lorPrimeSplit, S31]
      exact (B.2.2 _ j (Or.inl hnot)).symm
    · have hi' : i = lorPrimeSplit (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      have hnot : lorPrimeSplit (Sum.inr a) ∉ S31 := by fin_cases a <;> simp [lorPrimeSplit, S31]
      exact (B.2.2 _ j (Or.inl hnot)).symm
  map_add' A₁ A₂ := by
    apply Subtype.ext
    ext i j
    dsimp [embed13PrimeMat, Matrix.reindex_apply]
    rcases lorPrimeSplit.symm i with a | a <;> rcases lorPrimeSplit.symm j with b | b <;>
      simp [Matrix.fromBlocks]
  map_smul' c A := by
    apply Subtype.ext
    ext i j
    dsimp [embed13PrimeMat, Matrix.reindex_apply]
    rcases lorPrimeSplit.symm i with a | a <;> rcases lorPrimeSplit.symm j with b | b <;>
      simp [Matrix.fromBlocks]
  map_lie' {A₁ A₂} := by
    apply Subtype.ext
    change embed13PrimeMat ((A₁ : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) * A₂ - A₂ * A₁) =
      embed13PrimeMat A₁ * embed13PrimeMat A₂ - embed13PrimeMat A₂ * embed13PrimeMat A₁
    have hsub : ∀ X Y : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ,
        embed13PrimeMat (X - Y) = embed13PrimeMat X - embed13PrimeMat Y := by
      intro X Y
      ext i j
      dsimp [embed13PrimeMat, Matrix.reindex_apply]
      rcases lorPrimeSplit.symm i with a | a <;> rcases lorPrimeSplit.symm j with b | b <;>
        simp [Matrix.fromBlocks]
    rw [hsub, embed13PrimeMat_mul, embed13PrimeMat_mul]

/-- Linear equivalence between a Lie subalgebra and its image under an ambient `LieEquiv`. -/
def lieSubalgebraMapLinearEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (K : LieSubalgebra ℝ L₁) :
    K ≃ₗ[ℝ] ↥(K.map e.toLieHom) where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    change e.symm y.1 ∈ K
    rw [← hxy]
    change e.symm (e x) ∈ K
    rw [e.symm_apply_apply]
    exact hx⟩
  left_inv x := by
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  right_inv y := by
    apply Subtype.ext
    exact e.apply_symm_apply y.1
  map_add' x₁ x₂ := by
    apply Subtype.ext
    exact e.map_add x₁.1 x₂.1
  map_smul' c x := by
    apply Subtype.ext
    exact e.map_smul c x.1

theorem map_finrank_eq {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (K : LieSubalgebra ℝ L₁) :
    Module.finrank ℝ ↥(K.map e.toLieHom) = Module.finrank ℝ ↥K :=
  (lieSubalgebraMapLinearEquiv e K).finrank_eq.symm

theorem lieSubalgebra_map_mono {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (f : L₁ →ₗ⁅ℝ⁆ L₂) {K₁ K₂ : LieSubalgebra ℝ L₁}
    (h : K₁ ≤ K₂) : K₁.map f ≤ K₂.map f := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

/-- Pillar 1 subalgebras transported to `so55SplitLie` (`Mat55`, `splitMetric`) and
`SO55MatrixSubalgebra.so55LieSubalgebra` (`eta55`). -/
def so24SubalgebraSplit : LieSubalgebra ℝ Mat55 :=
  so24Subalgebra.map mat10ToMat55LieEquiv.toLieHom

def so13PrimeSubalgebraSplit : LieSubalgebra ℝ Mat55 :=
  so13PrimeSubalgebra.map mat10ToMat55LieEquiv.toLieHom

def so24PlusSo13PrimeSplit : LieSubalgebra ℝ Mat55 :=
  so24PlusSo13Prime.map mat10ToMat55LieEquiv.toLieHom

def so24SubalgebraWitt : LieSubalgebra ℝ InfoGeometry.Lie.SO55MatrixSubalgebra.Mat10 :=
  so24Subalgebra.map mat10KreinToWittLieEquiv.toLieHom

def so13PrimeSubalgebraWitt : LieSubalgebra ℝ InfoGeometry.Lie.SO55MatrixSubalgebra.Mat10 :=
  so13PrimeSubalgebra.map mat10KreinToWittLieEquiv.toLieHom

def so24PlusSo13PrimeWitt : LieSubalgebra ℝ InfoGeometry.Lie.SO55MatrixSubalgebra.Mat10 :=
  so24PlusSo13Prime.map mat10KreinToWittLieEquiv.toLieHom

theorem so24SubalgebraSplit_le_so55 : so24SubalgebraSplit ≤ so55SplitLie := by
  rintro _ ⟨X, hX, rfl⟩
  exact mem_so55SplitLie_of_mem_krein (so24Subalgebra_le_so55 hX)

theorem so13PrimeSubalgebraSplit_le_so55 : so13PrimeSubalgebraSplit ≤ so55SplitLie := by
  rintro _ ⟨X, hX, rfl⟩
  exact mem_so55SplitLie_of_mem_krein (so13PrimeSubalgebra_le_so55 hX)

theorem so24PlusSo13PrimeSplit_le_so55 : so24PlusSo13PrimeSplit ≤ so55SplitLie := by
  rintro _ ⟨X, hX, rfl⟩
  exact mem_so55SplitLie_of_mem_krein (so24PlusSo13Prime_le_so55 hX)

theorem so24SubalgebraWitt_le_so55 :
    so24SubalgebraWitt ≤ InfoGeometry.Lie.SO55MatrixSubalgebra.so55LieSubalgebra := by
  rintro _ ⟨X, hX, rfl⟩
  exact mem_so55Witt_of_mem_krein (so24Subalgebra_le_so55 hX)

theorem so13PrimeSubalgebraWitt_le_so55 :
    so13PrimeSubalgebraWitt ≤ InfoGeometry.Lie.SO55MatrixSubalgebra.so55LieSubalgebra := by
  rintro _ ⟨X, hX, rfl⟩
  exact mem_so55Witt_of_mem_krein (so13PrimeSubalgebra_le_so55 hX)

theorem so24PlusSo13PrimeWitt_le_so55 :
    so24PlusSo13PrimeWitt ≤ InfoGeometry.Lie.SO55MatrixSubalgebra.so55LieSubalgebra := by
  rintro _ ⟨X, hX, rfl⟩
  exact mem_so55Witt_of_mem_krein (so24PlusSo13Prime_le_so55 hX)

theorem so24SubalgebraSplit_finrank : Module.finrank ℝ ↥so24SubalgebraSplit = 15 := by
  rw [so24SubalgebraSplit, map_finrank_eq, so24_finrank]

theorem so13PrimeSubalgebraSplit_finrank : Module.finrank ℝ ↥so13PrimeSubalgebraSplit = 6 := by
  rw [so13PrimeSubalgebraSplit, map_finrank_eq, so13Prime_finrank]

theorem so24PlusSo13PrimeSplit_finrank : Module.finrank ℝ ↥so24PlusSo13PrimeSplit = 21 := by
  rw [so24PlusSo13PrimeSplit, map_finrank_eq, so24PlusSo13Prime_finrank]

theorem so24SubalgebraWitt_finrank : Module.finrank ℝ ↥so24SubalgebraWitt = 15 := by
  rw [so24SubalgebraWitt, map_finrank_eq, so24_finrank]

theorem so13PrimeSubalgebraWitt_finrank : Module.finrank ℝ ↥so13PrimeSubalgebraWitt = 6 := by
  rw [so13PrimeSubalgebraWitt, map_finrank_eq, so13Prime_finrank]

theorem so24PlusSo13PrimeWitt_finrank : Module.finrank ℝ ↥so24PlusSo13PrimeWitt = 21 := by
  rw [so24PlusSo13PrimeWitt, map_finrank_eq, so24PlusSo13Prime_finrank]

theorem so24Split_comm_so13PrimeSplit :
    ∀ X ∈ so24SubalgebraSplit, ∀ Y ∈ so13PrimeSubalgebraSplit, ⁅X, Y⁆ = 0 := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  change ⁅mat10ToMat55LieEquiv X, mat10ToMat55LieEquiv Y⁆ = 0
  rw [← LieEquiv.map_lie]
  have hXY : ⁅X, Y⁆ = 0 := so24_comm_so13Prime X hX Y hY
  rw [hXY, map_zero]

theorem so24Witt_comm_so13PrimeWitt :
    ∀ X ∈ so24SubalgebraWitt, ∀ Y ∈ so13PrimeSubalgebraWitt, ⁅X, Y⁆ = 0 := by
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  change ⁅mat10KreinToWittLieEquiv X, mat10KreinToWittLieEquiv Y⁆ = 0
  rw [← LieEquiv.map_lie]
  have hXY : ⁅X, Y⁆ = 0 := so24_comm_so13Prime X hX Y hY
  rw [hXY, map_zero]

/-! ## Section 4: Pillar 2 — Conformal Basis and Poincaré $\mathfrak{iso}(1,3) \subset \mathfrak{so}(2,4)$ -/

/-- Minkowski $(1,3)$ coordinate indices inside `S24`: `0 ↦ 1`, `1 ↦ 7`, `2 ↦ 8`, `3 ↦ 9`. -/
def iota13 (μ : Fin 4) : Fin 10 :=
  match μ with
  | 0 => 1
  | 1 => 7
  | 2 => 8
  | 3 => 9

/-- Minkowski metric diagonal signs `η = (+1, -1, -1, -1)`. -/
def etaMink (μ : Fin 4) : ℝ :=
  if μ = 0 then 1 else -1

theorem iota13_injective : Function.Injective iota13 := by
  intro μ ν h
  fin_cases μ <;> fin_cases ν <;> simp_all [iota13]

theorem iota13_ne_zero (μ : Fin 4) : iota13 μ ≠ 0 := by
  fin_cases μ <;> decide

theorem iota13_ne_five (μ : Fin 4) : iota13 μ ≠ 5 := by
  fin_cases μ <;> decide

theorem iota13_mem_S24 (μ : Fin 4) : iota13 μ ∈ S24 := by
  fin_cases μ <;> decide

@[simp]
theorem sign55_iota13 (μ : Fin 4) : sign55 (iota13 μ) = etaMink μ := by
  fin_cases μ <;> simp [iota13, etaMink, sign55]

@[simp]
theorem etaMink_sq (μ : Fin 4) : etaMink μ ^ 2 = 1 := by
  fin_cases μ <;> simp [etaMink]

@[simp]
theorem etaMink_mul_self (μ : Fin 4) : etaMink μ * etaMink μ = 1 := by
  simpa [sq] using etaMink_sq μ

/-- Support `S13 = {1, 7, 8, 9} ⊆ S24` of the Lorentz subalgebra $\mathfrak{so}(1,3) \le \mathfrak{so}(2,4)$. -/
def S13 : Finset (Fin 10) := {1, 7, 8, 9}

theorem S13_subset_S24 : S13 ⊆ S24 := by
  decide

/-- Lorentz subalgebra $\mathfrak{so}(1,3) \le \mathfrak{so}(2,4)$. -/
def so13LorentzSubalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S13

theorem so13LorentzSubalgebra_le_so24 : so13LorentzSubalgebra ≤ so24Subalgebra :=
  soBlockSubalgebra_mono S13_subset_S24

theorem so13LorentzSubalgebra_finrank : Module.finrank ℝ ↥so13LorentzSubalgebra = 6 := by
  rw [so13LorentzSubalgebra, soBlockSubalgebra_finrank]
  decide

/-- Lorentz generator $M_{\rho\sigma} = \eta_\sigma E_{\iota(\rho),\iota(\sigma)} - \eta_\rho E_{\iota(\sigma),\iota(\rho)}$. -/
def M_lorentz (ρ σ : Fin 4) : Matrix (Fin 10) (Fin 10) ℝ :=
  etaMink σ • matUnit (iota13 ρ) (iota13 σ) - etaMink ρ • matUnit (iota13 σ) (iota13 ρ)

/-- Conformal translation generator $P_\mu \in \mathfrak{so}(2,4)$. -/
def P_mink (μ : Fin 4) : Matrix (Fin 10) (Fin 10) ℝ :=
  etaMink μ • (matUnit 0 (iota13 μ) + matUnit 5 (iota13 μ)) +
    (-matUnit (iota13 μ) 0 + matUnit (iota13 μ) 5)

/-- Conformal dilatation generator $D_{24} = E_{0,5} + E_{5,0} = \mathrm{genD}$. -/
def D_24 : Matrix (Fin 10) (Fin 10) ℝ :=
  matUnit 0 5 + matUnit 5 0

/-- Special conformal generator $K_\mu \in \mathfrak{so}(2,4)$. -/
def K_mink (μ : Fin 4) : Matrix (Fin 10) (Fin 10) ℝ :=
  etaMink μ • (-matUnit 0 (iota13 μ) + matUnit 5 (iota13 μ)) +
    (matUnit (iota13 μ) 0 + matUnit (iota13 μ) 5)

theorem D_24_eq_genD : D_24 = genD := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D_24, genD, matUnit_apply]

theorem P_mink_zero_eq_genP_one : P_mink 0 = genP ⟨1, by decide⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P_mink, genP, iota13, etaMink, matUnit_apply]

theorem K_mink_zero_eq_genK_one : K_mink 0 = genK ⟨1, by decide⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K_mink, genK, iota13, etaMink, matUnit_apply]

theorem M_lorentz_eq_j55Unit (ρ σ : Fin 4) :
    M_lorentz ρ σ = j55Unit (iota13 ρ) (iota13 σ) := by
  simp [M_lorentz, j55Unit]

theorem M_lorentz_mem_lorentz (ρ σ : Fin 4) : M_lorentz ρ σ ∈ so13LorentzSubalgebra := by
  refine ⟨?_, ?_⟩
  · rw [M_lorentz_eq_j55Unit]
    exact j55Unit_isSO55 (iota13 ρ) (iota13 σ)
  · intro i j hij
    dsimp [M_lorentz]
    have hi_mem : iota13 ρ ∈ S13 := by fin_cases ρ <;> decide
    have hj_mem : iota13 σ ∈ S13 := by fin_cases σ <;> decide
    rcases hij with hi | hj
    · have h1 : iota13 ρ ≠ i := fun h => hi (h ▸ hi_mem)
      have h2 : iota13 σ ≠ i := fun h => hi (h ▸ hj_mem)
      simp [matUnit_apply, h1, h2]
    · have h1 : iota13 σ ≠ j := fun h => hj (h ▸ hj_mem)
      have h2 : iota13 ρ ≠ j := fun h => hj (h ▸ hi_mem)
      simp [matUnit_apply, h1, h2]

theorem M_lorentz_mem_so24 (ρ σ : Fin 4) : M_lorentz ρ σ ∈ so24Subalgebra :=
  so13LorentzSubalgebra_le_so24 (M_lorentz_mem_lorentz ρ σ)

theorem D_24_mem_so24 : D_24 ∈ so24Subalgebra := by
  refine ⟨?_, ?_⟩
  · rw [D_24_eq_genD]
    exact genD_isSO55
  · intro i j hij
    dsimp [D_24]
    rcases hij with hi | hj
    · have h0 : (0 : Fin 10) ≠ i := fun h => hi (h ▸ (by decide : (0 : Fin 10) ∈ S24))
      have h5 : (5 : Fin 10) ≠ i := fun h => hi (h ▸ (by decide : (5 : Fin 10) ∈ S24))
      simp [matUnit_apply, h0, h5]
    · have h0 : (0 : Fin 10) ≠ j := fun h => hj (h ▸ (by decide : (0 : Fin 10) ∈ S24))
      have h5 : (5 : Fin 10) ≠ j := fun h => hj (h ▸ (by decide : (5 : Fin 10) ∈ S24))
      simp [matUnit_apply, h0, h5]

theorem P_mink_mem_so24 (μ : Fin 4) : P_mink μ ∈ so24Subalgebra := by
  refine ⟨?_, ?_⟩
  · rw [isSO55KreinMatrix_iff_entry]
    intro i j
    dsimp [P_mink]
    fin_cases μ <;>
      (simp only [matUnit_apply, etaMink, iota13, sign55]
       fin_cases i <;> fin_cases j <;> norm_num)
  · intro i j hij
    dsimp [P_mink]
    have h0 : (0 : Fin 10) ∈ S24 := by decide
    have h5 : (5 : Fin 10) ∈ S24 := by decide
    have hm : iota13 μ ∈ S24 := iota13_mem_S24 μ
    rcases hij with hi | hj
    · have hi0 : (0 : Fin 10) ≠ i := fun h => hi (h ▸ h0)
      have hi5 : (5 : Fin 10) ≠ i := fun h => hi (h ▸ h5)
      have him : iota13 μ ≠ i := fun h => hi (h ▸ hm)
      simp [matUnit_apply, hi0, hi5, him]
    · have hj0 : (0 : Fin 10) ≠ j := fun h => hj (h ▸ h0)
      have hj5 : (5 : Fin 10) ≠ j := fun h => hj (h ▸ h5)
      have hjm : iota13 μ ≠ j := fun h => hj (h ▸ hm)
      simp [matUnit_apply, hj0, hj5, hjm]

theorem K_mink_mem_so24 (μ : Fin 4) : K_mink μ ∈ so24Subalgebra := by
  refine ⟨?_, ?_⟩
  · rw [isSO55KreinMatrix_iff_entry]
    intro i j
    dsimp [K_mink]
    fin_cases μ <;>
      (simp only [matUnit_apply, etaMink, iota13, sign55]
       fin_cases i <;> fin_cases j <;> norm_num)
  · intro i j hij
    dsimp [K_mink]
    have h0 : (0 : Fin 10) ∈ S24 := by decide
    have h5 : (5 : Fin 10) ∈ S24 := by decide
    have hm : iota13 μ ∈ S24 := iota13_mem_S24 μ
    rcases hij with hi | hj
    · have hi0 : (0 : Fin 10) ≠ i := fun h => hi (h ▸ h0)
      have hi5 : (5 : Fin 10) ≠ i := fun h => hi (h ▸ h5)
      have him : iota13 μ ≠ i := fun h => hi (h ▸ hm)
      simp [matUnit_apply, hi0, hi5, him]
    · have hj0 : (0 : Fin 10) ≠ j := fun h => hj (h ▸ h0)
      have hj5 : (5 : Fin 10) ≠ j := fun h => hj (h ▸ h5)
      have hjm : iota13 μ ≠ j := fun h => hj (h ▸ hm)
      simp [matUnit_apply, hj0, hj5, hjm]

theorem M_lorentz_self (ρ : Fin 4) : M_lorentz ρ ρ = 0 := by
  simp [M_lorentz]

theorem M_lorentz_swap (ρ σ : Fin 4) : M_lorentz σ ρ = -M_lorentz ρ σ := by
  dsimp [M_lorentz]
  abel

/-- Symbolic master bracket for `j55Unit`: `[j55Unit a b, j55Unit c d]`. -/
theorem j55Unit_bracket (a b c d : Fin 10) :
    ⁅j55Unit a b, j55Unit c d⁆ =
      (if b = c then sign55 b • j55Unit a d else 0) -
      (if b = d then sign55 b • j55Unit a c else 0) -
      (if a = c then sign55 a • j55Unit b d else 0) +
      (if a = d then sign55 a • j55Unit b c else 0) := by
  change j55Unit a b * j55Unit c d - j55Unit c d * j55Unit a b = _
  dsimp [j55Unit]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, matUnit_mul,
    show (c = b) ↔ (b = c) from eq_comm, show (d = b) ↔ (b = d) from eq_comm,
    show (c = a) ↔ (a = c) from eq_comm, show (d = a) ↔ (a = d) from eq_comm]
  by_cases hbc : b = c <;>
    by_cases hbd : b = d <;>
    by_cases hac : a = c <;>
    by_cases had : a = d
  all_goals
    first
    | (exfalso; simp_all; done)
    | (subst_vars; simp_all only [ite_true, ite_false, smul_sub, smul_smul, sign55_mul_self,
        smul_zero, sub_zero, zero_sub, add_zero, zero_add, one_smul]; try module)

theorem M_lorentz_bracket (ρ σ μ ν : Fin 4) :
    ⁅M_lorentz ρ σ, M_lorentz μ ν⁆ =
      (if σ = μ then etaMink σ • M_lorentz ρ ν else 0) -
      (if σ = ν then etaMink σ • M_lorentz ρ μ else 0) -
      (if ρ = μ then etaMink ρ • M_lorentz σ ν else 0) +
      (if ρ = ν then etaMink ρ • M_lorentz σ μ else 0) := by
  rw [M_lorentz_eq_j55Unit, M_lorentz_eq_j55Unit, j55Unit_bracket]
  simp only [iota13_injective.eq_iff, sign55_iota13, M_lorentz_eq_j55Unit]

theorem P_mink_mul_P_mink (μ ν : Fin 4) :
    P_mink μ * P_mink ν =
      if μ = ν then etaMink μ • (-matUnit 0 0 + matUnit 0 5 - matUnit 5 0 + matUnit 5 5) else 0 := by
  dsimp [P_mink]
  have h05 : (0 : Fin 10) ≠ 5 := by decide
  have h50 : (5 : Fin 10) ≠ 0 := by decide
  have hm0 := iota13_ne_zero μ
  have hm5 := iota13_ne_five μ
  have hn0 := iota13_ne_zero ν
  have hn5 := iota13_ne_five ν
  by_cases hμν : μ = ν
  · subst hμν
    simp only [if_true, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, hm0, hm5, hm0.symm, hm5.symm, h05, h50, if_false, if_true,
      smul_zero, add_zero, zero_add, sub_zero, zero_sub]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, etaMink_mul_self]
    module
  · have him : iota13 μ ≠ iota13 ν := iota13_injective.ne hμν
    simp only [hμν, if_false, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, hm0, hm5, hn0, hn5, hm0.symm, hm5.symm, hn0.symm, hn5.symm,
      h05, h50, him, if_false, if_true, smul_zero, add_zero, zero_add]
    module

theorem P_mink_bracket (μ ν : Fin 4) : ⁅P_mink μ, P_mink ν⁆ = 0 := by
  change P_mink μ * P_mink ν - P_mink ν * P_mink μ = 0
  rw [P_mink_mul_P_mink μ ν, P_mink_mul_P_mink ν μ]
  by_cases h : μ = ν
  · subst h; simp
  · have h' : ν ≠ μ := Ne.symm h
    simp [h, h']

theorem P_mink_mul_three (μ ν ρ : Fin 4) :
    P_mink μ * P_mink ν * P_mink ρ = 0 := by
  rw [P_mink_mul_P_mink μ ν]
  split_ifs with h
  · subst h
    dsimp [P_mink]
    have h05 : (0 : Fin 10) ≠ 5 := by decide
    have h50 : (5 : Fin 10) ≠ 0 := by decide
    have hr0 := iota13_ne_zero ρ
    have hr5 := iota13_ne_five ρ
    simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, h05, h50, hr0, hr5, hr0.symm, hr5.symm, ite_false, ite_true,
      smul_zero, add_zero, zero_add, sub_zero, zero_sub]
    module
  · simp

theorem K_mink_mul_K_mink (μ ν : Fin 4) :
    K_mink μ * K_mink ν =
      if μ = ν then etaMink μ • (-matUnit 0 0 - matUnit 0 5 + matUnit 5 0 + matUnit 5 5) else 0 := by
  dsimp [K_mink]
  have h05 : (0 : Fin 10) ≠ 5 := by decide
  have h50 : (5 : Fin 10) ≠ 0 := by decide
  have hm0 := iota13_ne_zero μ
  have hm5 := iota13_ne_five μ
  have hn0 := iota13_ne_zero ν
  have hn5 := iota13_ne_five ν
  by_cases hμν : μ = ν
  · subst hμν
    simp only [if_true, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, hm0, hm5, hm0.symm, hm5.symm, h05, h50, if_false, if_true,
      smul_zero, add_zero, zero_add, sub_zero, zero_sub]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, etaMink_mul_self]
    module
  · have him : iota13 μ ≠ iota13 ν := iota13_injective.ne hμν
    simp only [hμν, if_false, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, hm0, hm5, hn0, hn5, hm0.symm, hm5.symm, hn0.symm, hn5.symm,
      h05, h50, him, if_false, if_true, smul_zero, add_zero, zero_add]
    module

theorem K_mink_bracket (μ ν : Fin 4) : ⁅K_mink μ, K_mink ν⁆ = 0 := by
  change K_mink μ * K_mink ν - K_mink ν * K_mink μ = 0
  rw [K_mink_mul_K_mink μ ν, K_mink_mul_K_mink ν μ]
  by_cases h : μ = ν
  · subst h; simp
  · have h' : ν ≠ μ := Ne.symm h
    simp [h, h']

theorem D_24_bracket_P_mink (μ : Fin 4) : ⁅D_24, P_mink μ⁆ = P_mink μ := by
  change D_24 * P_mink μ - P_mink μ * D_24 = P_mink μ
  dsimp [D_24, P_mink]
  have h05 : (0 : Fin 10) ≠ 5 := by decide
  have h50 : (5 : Fin 10) ≠ 0 := by decide
  have hm0 := iota13_ne_zero μ
  have hm5 := iota13_ne_five μ
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    matUnit_mul, h05, h50, hm0, hm5, hm0.symm, hm5.symm, if_false, if_true,
    smul_zero, add_zero, zero_add]
  module

theorem D_24_bracket_K_mink (μ : Fin 4) : ⁅D_24, K_mink μ⁆ = -K_mink μ := by
  change D_24 * K_mink μ - K_mink μ * D_24 = -K_mink μ
  dsimp [D_24, K_mink]
  have h05 : (0 : Fin 10) ≠ 5 := by decide
  have h50 : (5 : Fin 10) ≠ 0 := by decide
  have hm0 := iota13_ne_zero μ
  have hm5 := iota13_ne_five μ
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    matUnit_mul, h05, h50, hm0, hm5, hm0.symm, hm5.symm, if_false, if_true,
    smul_zero, add_zero, zero_add]
  module

theorem M_lorentz_bracket_D_24 (ρ σ : Fin 4) : ⁅M_lorentz ρ σ, D_24⁆ = 0 := by
  change M_lorentz ρ σ * D_24 - D_24 * M_lorentz ρ σ = 0
  dsimp [M_lorentz, D_24]
  have hr0 := iota13_ne_zero ρ
  have hr5 := iota13_ne_five ρ
  have hs0 := iota13_ne_zero σ
  have hs5 := iota13_ne_five σ
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    matUnit_mul, hr0, hr5, hs0, hs5, hr0.symm, hr5.symm, hs0.symm, hs5.symm, if_false,
    smul_zero, add_zero, sub_self]

theorem M_lorentz_bracket_P_mink (ρ σ μ : Fin 4) :
    ⁅M_lorentz ρ σ, P_mink μ⁆ =
      (if σ = μ then etaMink σ • P_mink ρ else 0) -
      (if ρ = μ then etaMink ρ • P_mink σ else 0) := by
  change M_lorentz ρ σ * P_mink μ - P_mink μ * M_lorentz ρ σ = _
  dsimp [M_lorentz, P_mink]
  have hr0 := iota13_ne_zero ρ
  have hr5 := iota13_ne_five ρ
  have hs0 := iota13_ne_zero σ
  have hs5 := iota13_ne_five σ
  have hm0 := iota13_ne_zero μ
  have hm5 := iota13_ne_five μ
  by_cases hsm : σ = μ <;> by_cases hrm : ρ = μ
  · subst hsm hrm
    simp only [if_true, sub_self, zero_mul, mul_zero]
  · subst hsm
    have hrs : iota13 ρ ≠ iota13 σ := iota13_injective.ne hrm
    simp only [if_true, hrm, if_false, sub_zero, add_mul, mul_add, sub_mul, mul_sub,
      neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, matUnit_mul,
      hr0, hr5, hs0, hs5, hr0.symm, hr5.symm, hs0.symm, hs5.symm, hrs, hrs.symm,
      if_false, if_true, smul_zero, add_zero, zero_add]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, etaMink_mul_self]
    module
  · subst hrm
    have hrs : iota13 σ ≠ iota13 ρ := iota13_injective.ne hsm
    simp only [hsm, if_true, if_false, zero_sub, add_mul, mul_add, sub_mul, mul_sub,
      neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, matUnit_mul,
      hr0, hr5, hs0, hs5, hr0.symm, hr5.symm, hs0.symm, hs5.symm, hrs, hrs.symm,
      if_false, if_true, smul_zero, add_zero, zero_add]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, etaMink_mul_self]
    module
  · have h1 : iota13 σ ≠ iota13 μ := iota13_injective.ne hsm
    have h2 : iota13 ρ ≠ iota13 μ := iota13_injective.ne hrm
    simp only [hsm, hrm, ite_false, sub_zero, add_mul, mul_add, sub_mul, mul_sub,
      neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, matUnit_mul,
      hr0, hr5, hs0, hs5, hm0, hm5, hr0.symm, hr5.symm, hs0.symm, hs5.symm,
      hm0.symm, hm5.symm, h1, h2, h1.symm, h2.symm, smul_zero, add_zero, sub_self]
    module

theorem M_lorentz_bracket_K_mink (ρ σ μ : Fin 4) :
    ⁅M_lorentz ρ σ, K_mink μ⁆ =
      (if σ = μ then etaMink σ • K_mink ρ else 0) -
      (if ρ = μ then etaMink ρ • K_mink σ else 0) := by
  change M_lorentz ρ σ * K_mink μ - K_mink μ * M_lorentz ρ σ = _
  dsimp [M_lorentz, K_mink]
  have hr0 := iota13_ne_zero ρ
  have hr5 := iota13_ne_five ρ
  have hs0 := iota13_ne_zero σ
  have hs5 := iota13_ne_five σ
  have hm0 := iota13_ne_zero μ
  have hm5 := iota13_ne_five μ
  by_cases hsm : σ = μ <;> by_cases hrm : ρ = μ
  · subst hsm hrm
    simp only [ite_true, sub_self, zero_mul, mul_zero]
  · subst hsm
    have hrs : iota13 ρ ≠ iota13 σ := iota13_injective.ne hrm
    simp only [ite_true, hrm, ite_false, sub_zero, add_mul, mul_add, sub_mul, mul_sub,
      neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, matUnit_mul,
      hr0, hr5, hs0, hs5, hr0.symm, hr5.symm, hs0.symm, hs5.symm, hrs, hrs.symm,
      smul_zero, add_zero, zero_add]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, etaMink_mul_self]
    module
  · subst hrm
    have hrs : iota13 σ ≠ iota13 ρ := iota13_injective.ne hsm
    simp only [hsm, ite_true, ite_false, zero_sub, add_mul, mul_add, sub_mul, mul_sub,
      neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, matUnit_mul,
      hr0, hr5, hs0, hs5, hr0.symm, hr5.symm, hs0.symm, hs5.symm, hrs, hrs.symm,
      smul_zero, add_zero, zero_add]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, etaMink_mul_self]
    module
  · have h1 : iota13 σ ≠ iota13 μ := iota13_injective.ne hsm
    have h2 : iota13 ρ ≠ iota13 μ := iota13_injective.ne hrm
    simp only [hsm, hrm, ite_false, sub_zero, add_mul, mul_add, sub_mul, mul_sub,
      neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, matUnit_mul,
      hr0, hr5, hs0, hs5, hm0, hm5, hr0.symm, hr5.symm, hs0.symm, hs5.symm,
      hm0.symm, hm5.symm, h1, h2, h1.symm, h2.symm, smul_zero, add_zero, sub_self]
    module

theorem P_mink_bracket_K_mink (μ ν : Fin 4) :
    ⁅P_mink μ, K_mink ν⁆ =
      (2 : ℝ) • ((if μ = ν then etaMink μ • D_24 else 0) + M_lorentz μ ν) := by
  change P_mink μ * K_mink ν - K_mink ν * P_mink μ = _
  dsimp [P_mink, K_mink, D_24, M_lorentz]
  have h05 : (0 : Fin 10) ≠ 5 := by decide
  have h50 : (5 : Fin 10) ≠ 0 := by decide
  have hm0 := iota13_ne_zero μ
  have hm5 := iota13_ne_five μ
  have hn0 := iota13_ne_zero ν
  have hn5 := iota13_ne_five ν
  by_cases hμν : μ = ν
  · subst hμν
    simp only [if_true, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, h05, h50, hm0, hm5, hm0.symm, hm5.symm, if_false, if_true,
      smul_zero, add_zero, zero_add]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, etaMink_mul_self, two_smul]
    module
  · have him : iota13 μ ≠ iota13 ν := iota13_injective.ne hμν
    simp only [hμν, if_false, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, h05, h50, hm0, hm5, hn0, hn5, hm0.symm, hm5.symm, hn0.symm, hn5.symm,
      him, him.symm, if_false, if_true, smul_zero, add_zero, zero_add]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, two_smul]
    module

theorem K_mink_bracket_P_mink (μ ν : Fin 4) :
    ⁅K_mink μ, P_mink ν⁆ =
      (2 : ℝ) • ((if μ = ν then -etaMink μ • D_24 else 0) + M_lorentz μ ν) := by
  rw [← lie_skew, P_mink_bracket_K_mink ν μ, M_lorentz_swap μ ν]
  by_cases h : μ = ν
  · subst h
    simp only [ite_true, M_lorentz_self, neg_zero, add_zero, smul_neg, neg_smul]
  · have h' : ν ≠ μ := Ne.symm h
    simp only [h, h', ite_false, zero_add]
    module

/-- Abelian $4$-dimensional Minkowski translation subalgebra $\mathbb{R}^{1,3} \le \mathfrak{so}(2,4)$. -/
def minkowskiTransSubalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  { Submodule.span ℝ (Set.range P_mink) with
    lie_mem' := by
      intro X Y hX hY
      have hComm : ⁅X, Y⁆ = 0 := by
        refine Submodule.span_induction (p := fun X _ => ⁅X, Y⁆ = 0) ?_ ?_ ?_ ?_ hX
        · rintro _ ⟨μ, rfl⟩
          refine Submodule.span_induction (p := fun Y _ => ⁅P_mink μ, Y⁆ = 0) ?_ ?_ ?_ ?_ hY
          · rintro _ ⟨ν, rfl⟩
            exact P_mink_bracket μ ν
          · simp
          · intro Y₁ Y₂ _ _ h1 h2
            rw [lie_add, h1, h2, add_zero]
          · intro c Y₁ _ h1
            rw [lie_smul, h1, smul_zero]
        · simp
        · intro X₁ X₂ _ _ h1 h2
          rw [add_lie, h1, h2, add_zero]
        · intro c X₁ _ h1
          rw [smul_lie, h1, smul_zero]
      rw [hComm]
      exact Submodule.zero_mem _ }

theorem minkowskiTransSubalgebra_le_so24 : minkowskiTransSubalgebra ≤ so24Subalgebra := by
  intro X hX
  change X ∈ Submodule.span ℝ (Set.range P_mink) at hX
  refine Submodule.span_induction (p := fun X _ => X ∈ so24Subalgebra) ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨μ, rfl⟩
    exact P_mink_mem_so24 μ
  · exact so24Subalgebra.zero_mem
  · intro X₁ X₂ _ _ h1 h2
    exact so24Subalgebra.add_mem h1 h2
  · intro c X₁ _ h1
    exact so24Subalgebra.smul_mem c h1

theorem P_mink_linearIndependent : LinearIndependent ℝ P_mink := by
  rw [Fintype.linearIndependent_iff]
  intro g hg μ
  have hEntry := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M (iota13 μ) 5) hg
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hEntry
  rw [Finset.sum_eq_single μ] at hEntry
  · have h1 : P_mink μ (iota13 μ) 5 = 1 := by
      dsimp [P_mink]
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply,
        iota13_ne_zero μ, iota13_ne_five μ]
    rw [h1, mul_one] at hEntry
    exact hEntry
  · intro ν _ hνμ
    have h0 : P_mink ν (iota13 μ) 5 = 0 := by
      dsimp [P_mink]
      have hne : iota13 ν ≠ iota13 μ := iota13_injective.ne hνμ
      have h05 : (0 : Fin 10) ≠ 5 := by decide
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        matUnit_apply, (iota13_ne_zero μ).symm, (iota13_ne_five μ).symm, h05, hne,
        and_false, false_and, ↓reduceIte, mul_zero, neg_zero, add_zero]
    rw [h0, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ μ))

theorem minkowskiTransSubalgebra_finrank : Module.finrank ℝ ↥minkowskiTransSubalgebra = 4 := by
  change Module.finrank ℝ ↥(Submodule.span ℝ (Set.range P_mink)) = 4
  rw [finrank_span_eq_card P_mink_linearIndependent]
  decide

theorem lorentz_disjoint_trans :
    Disjoint (so13LorentzSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ))
      (minkowskiTransSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) := by
  rw [Submodule.disjoint_def]
  intro X hL hT
  change X ∈ Submodule.span ℝ (Set.range P_mink) at hT
  rw [Submodule.mem_span_range_iff_exists_fun] at hT
  rcases hT with ⟨g, rfl⟩
  have hcoeff : ∀ μ : Fin 4, g μ = 0 := by
    intro μ
    have hzero : (∑ ν : Fin 4, g ν • P_mink ν) (iota13 μ) 5 = 0 :=
      hL.2 (iota13 μ) 5 (Or.inr (by decide))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hzero
    rw [Finset.sum_eq_single μ] at hzero
    · have h1 : P_mink μ (iota13 μ) 5 = 1 := by
        dsimp [P_mink]
        simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply,
          iota13_ne_zero μ, iota13_ne_five μ]
      rwa [h1, mul_one] at hzero
    · intro ν _ hνμ
      have h0 : P_mink ν (iota13 μ) 5 = 0 := by
        dsimp [P_mink]
        have hne : iota13 ν ≠ iota13 μ := iota13_injective.ne hνμ
        have h05 : (0 : Fin 10) ≠ 5 := by decide
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
          matUnit_apply, (iota13_ne_zero μ).symm, (iota13_ne_five μ).symm, h05, hne,
          and_false, false_and, ↓reduceIte, mul_zero, neg_zero, add_zero]
      rw [h0, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ μ))
  simp [hcoeff]

/-- Intrinsic `+1`-eigenspace lemma inside `so24Subalgebra` for `ad(D_24)`:
any `Y ∈ so24Subalgebra` with `[D_24, Y] = Y` is a linear combination of `P_mink μ`. -/
theorem eq_sum_P_mink_of_bracket_D24 {Y : Matrix (Fin 10) (Fin 10) ℝ}
    (hY : Y ∈ so24Subalgebra) (hEig : ⁅D_24, Y⁆ = Y) :
    Y = ∑ μ : Fin 4, Y (iota13 μ) 5 • P_mink μ := by
  have hBr : D_24 * Y - Y * D_24 = Y := hEig
  have hEntry : ∀ i j, (D_24 * Y - Y * D_24) i j = Y i j := fun i j =>
    congrFun (congrFun hBr i) j
  have hD24_entry (i j : Fin 10) :
      (D_24 * Y - Y * D_24) i j =
        (if i = 0 then Y 5 j else 0) + (if i = 5 then Y 0 j else 0) -
        ((if j = 5 then Y i 0 else 0) + (if j = 0 then Y i 5 else 0)) := by
    dsimp [D_24]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
      matUnit_mul_left_apply, matUnit_mul_left_apply,
      mul_matUnit_right_apply, mul_matUnit_right_apply]
  have hY00 : Y 0 0 = 0 := isSO55KreinMatrix_diag_zero hY.1 0
  have hY55 : Y 5 5 = 0 := isSO55KreinMatrix_diag_zero hY.1 5
  have hY05 : Y 0 5 = 0 := by
    have h05 := hEntry 0 5
    rw [hD24_entry 0 5] at h05
    simp only [ite_true, ite_false, show (0 : Fin 10) ≠ 5 by decide,
      show (5 : Fin 10) ≠ 0 by decide] at h05
    linarith
  have hY50 : Y 5 0 = 0 := by
    have hs := isSO55KreinMatrix_entry_swap hY.1 0 5
    rw [hY05] at hs
    simpa [sign55] using hs
  have hY5m : ∀ μ : Fin 4, Y 5 (iota13 μ) = etaMink μ * Y (iota13 μ) 5 := by
    intro μ
    have hs := isSO55KreinMatrix_entry_swap hY.1 (iota13 μ) 5
    have h5s : sign55 5 = -1 := by norm_num [sign55]
    rw [sign55_iota13, h5s] at hs
    linarith
  have hYm0 : ∀ μ : Fin 4, Y (iota13 μ) 0 = -Y (iota13 μ) 5 := by
    intro μ
    have hm5 := hEntry (iota13 μ) 5
    rw [hD24_entry (iota13 μ) 5] at hm5
    simp only [iota13_ne_zero μ, iota13_ne_five μ, ite_false, ite_true,
      show (5 : Fin 10) ≠ 0 by decide, add_zero, zero_add] at hm5
    linarith
  have hY0m : ∀ μ : Fin 4, Y 0 (iota13 μ) = etaMink μ * Y (iota13 μ) 5 := by
    intro μ
    have hs := isSO55KreinMatrix_entry_swap hY.1 (iota13 μ) 0
    have h0s : sign55 0 = 1 := by norm_num [sign55]
    rw [sign55_iota13, h0s, hYm0] at hs
    linarith
  have hYmn : ∀ μ ν : Fin 4, Y (iota13 μ) (iota13 ν) = 0 := by
    intro μ ν
    have hmn := hEntry (iota13 μ) (iota13 ν)
    rw [hD24_entry (iota13 μ) (iota13 ν)] at hmn
    simp only [iota13_ne_zero μ, iota13_ne_five μ, iota13_ne_zero ν, iota13_ne_five ν,
      ite_false, add_zero, sub_self] at hmn
    exact hmn.symm
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum_zero (r c : Fin 10) (hr : ∀ μ, P_mink μ r c = 0) :
      (∑ μ : Fin 4, Y (iota13 μ) 5 * P_mink μ r c) = 0 :=
    Finset.sum_eq_zero fun μ _ => by rw [hr μ, mul_zero]
  have hsum_pick (μ : Fin 4) (r c : Fin 10)
      (hv : ∀ ν : Fin 4, P_mink ν r c = if ν = μ then P_mink μ r c else 0) :
      (∑ ν : Fin 4, Y (iota13 ν) 5 * P_mink ν r c) = Y (iota13 μ) 5 * P_mink μ r c := by
    rw [Finset.sum_eq_single μ]
    · intro ν _ hνμ
      rw [hv ν, if_neg hνμ, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ μ))
  have hCover : ∀ k : Fin 10, k ∈ S24 → k = 0 ∨ k = 5 ∨ ∃ μ : Fin 4, iota13 μ = k := by
    intro k hk
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
    · exfalso; revert hk; decide
    · exfalso; revert hk; decide
    · exfalso; revert hk; decide
    · exact Or.inr (Or.inl rfl)
    · exfalso; revert hk; decide
    · exact Or.inr (Or.inr ⟨1, rfl⟩)
    · exact Or.inr (Or.inr ⟨2, rfl⟩)
    · exact Or.inr (Or.inr ⟨3, rfl⟩)
  by_cases hi : i ∈ S24
  · by_cases hj : j ∈ S24
    · rcases hCover i hi with rfl | rfl | ⟨μ, rfl⟩ <;> rcases hCover j hj with rfl | rfl | ⟨ν, rfl⟩
      · rw [hY00, hsum_zero 0 0 (fun ρ => by
          fin_cases ρ <;> simp [P_mink, iota13, matUnit_apply])]
      · rw [hY05, hsum_zero 0 5 (fun ρ => by
          fin_cases ρ <;> simp [P_mink, iota13, matUnit_apply])]
      · rw [hY0m ν, hsum_pick ν 0 (iota13 ν) (fun ρ => by
          fin_cases ρ <;> fin_cases ν <;> simp [P_mink, iota13, etaMink, matUnit_apply])]
        have h1 : P_mink ν 0 (iota13 ν) = etaMink ν := by
          fin_cases ν <;> simp [P_mink, iota13, etaMink, matUnit_apply]
        rw [h1, mul_comm]
      · rw [hY50, hsum_zero 5 0 (fun ρ => by
          fin_cases ρ <;> simp [P_mink, iota13, matUnit_apply])]
      · rw [hY55, hsum_zero 5 5 (fun ρ => by
          fin_cases ρ <;> simp [P_mink, iota13, matUnit_apply])]
      · rw [hY5m ν, hsum_pick ν 5 (iota13 ν) (fun ρ => by
          fin_cases ρ <;> fin_cases ν <;> simp [P_mink, iota13, etaMink, matUnit_apply])]
        have h1 : P_mink ν 5 (iota13 ν) = etaMink ν := by
          fin_cases ν <;> simp [P_mink, iota13, etaMink, matUnit_apply]
        rw [h1, mul_comm]
      · rw [hYm0 μ, hsum_pick μ (iota13 μ) 0 (fun ρ => by
          fin_cases ρ <;> fin_cases μ <;> simp [P_mink, iota13, matUnit_apply])]
        have h1 : P_mink μ (iota13 μ) 0 = -1 := by
          fin_cases μ <;> simp [P_mink, iota13, matUnit_apply]
        rw [h1, mul_neg_one]
      · rw [hsum_pick μ (iota13 μ) 5 (fun ρ => by
          fin_cases ρ <;> fin_cases μ <;> simp [P_mink, iota13, matUnit_apply])]
        have h1 : P_mink μ (iota13 μ) 5 = 1 := by
          fin_cases μ <;> simp [P_mink, iota13, matUnit_apply]
        rw [h1, mul_one]
      · rw [hYmn μ ν, hsum_zero (iota13 μ) (iota13 ν) (fun ρ => by
          fin_cases ρ <;> fin_cases μ <;> fin_cases ν <;> simp [P_mink, iota13, matUnit_apply])]
    · rw [hY.2 i j (Or.inr hj)]
      symm
      refine Finset.sum_eq_zero fun μ _ => ?_
      have h0 := (P_mink_mem_so24 μ).2 i j (Or.inr hj)
      rw [h0, mul_zero]
  · rw [hY.2 i j (Or.inl hi)]
    symm
    refine Finset.sum_eq_zero fun μ _ => ?_
    have h0 := (P_mink_mem_so24 μ).2 i j (Or.inl hi)
    rw [h0, mul_zero]

theorem lorentz_bracket_trans_mem :
    ∀ X ∈ so13LorentzSubalgebra, ∀ P ∈ minkowskiTransSubalgebra,
      ⁅X, P⁆ ∈ minkowskiTransSubalgebra := by
  intro X hX P hP
  have hDX : ⁅D_24, X⁆ = 0 := by
    change D_24 * X - X * D_24 = 0
    have h0 : D_24 * X = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ S13
      · have hD0 : D_24 i k = 0 := by
          dsimp [D_24]
          have hk0 : (0 : Fin 10) ≠ k := fun h => by rw [← h] at hk; exact absurd hk (by decide)
          have hk5 : (5 : Fin 10) ≠ k := fun h => by rw [← h] at hk; exact absurd hk (by decide)
          simp [matUnit_apply, hk0, hk5]
        rw [hD0, zero_mul]
      · rw [hX.2 k j (Or.inl hk), mul_zero]
    have h1 : X * D_24 = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ S13
      · have hD0 : D_24 k j = 0 := by
          dsimp [D_24]
          have hk0 : (0 : Fin 10) ≠ k := fun h => by rw [← h] at hk; exact absurd hk (by decide)
          have hk5 : (5 : Fin 10) ≠ k := fun h => by rw [← h] at hk; exact absurd hk (by decide)
          simp [matUnit_apply, hk0, hk5]
        rw [hD0, mul_zero]
      · rw [hX.2 i k (Or.inr hk), zero_mul]
    rw [h0, h1, sub_zero]
  have hDP : ⁅D_24, P⁆ = P := by
    change P ∈ Submodule.span ℝ (Set.range P_mink) at hP
    refine Submodule.span_induction (p := fun P _ => ⁅D_24, P⁆ = P) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨μ, rfl⟩
      exact D_24_bracket_P_mink μ
    · simp
    · intro P₁ P₂ _ _ h1 h2
      rw [lie_add, h1, h2]
    · intro c P₁ _ h1
      rw [lie_smul, h1]
  have hEig : ⁅D_24, ⁅X, P⁆⁆ = ⁅X, P⁆ := by
    rw [leibniz_lie, hDX, zero_lie, zero_add, hDP]
  have hMem24 : ⁅X, P⁆ ∈ so24Subalgebra :=
    so24Subalgebra.lie_mem (so13LorentzSubalgebra_le_so24 hX) (minkowskiTransSubalgebra_le_so24 hP)
  rw [eq_sum_P_mink_of_bracket_D24 hMem24 hEig]
  change (∑ μ : Fin 4, ⁅X, P⁆ (iota13 μ) 5 • P_mink μ) ∈ Submodule.span ℝ (Set.range P_mink)
  exact Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self μ))

/-- The $10$-dimensional Poincaré Lie subalgebra $\mathfrak{iso}(1,3) = \mathfrak{so}(1,3) \ltimes \mathbb{R}^{1,3} \le \mathfrak{so}(2,4)$. -/
def iso13Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  semidirectLieSubalgebra so13LorentzSubalgebra minkowskiTransSubalgebra lorentz_bracket_trans_mem

theorem iso13Subalgebra_le_so24 : iso13Subalgebra ≤ so24Subalgebra :=
  semidirect_le _ so13LorentzSubalgebra_le_so24 minkowskiTransSubalgebra_le_so24

theorem iso13Subalgebra_finrank : Module.finrank ℝ ↥iso13Subalgebra = 10 := by
  exact (semidirectLieSubalgebra_finrank _ _ _ lorentz_disjoint_trans).trans (by
    rw [so13LorentzSubalgebra_finrank, minkowskiTransSubalgebra_finrank])

/-- Conformal $15$-element generator family `M_lorentz (6) ⊕ P_mink (4) ⊕ D_24 (1) ⊕ K_mink (4)` spanning `so24Subalgebra`. -/
def conf24Index : Type :=
  ({p : Fin 4 × Fin 4 // p.1 < p.2} ⊕ Fin 4) ⊕ (Unit ⊕ Fin 4)

noncomputable instance : Fintype conf24Index :=
  instFintypeSum ({p : Fin 4 × Fin 4 // p.1 < p.2} ⊕ Fin 4) (Unit ⊕ Fin 4)

instance : DecidableEq conf24Index :=
  inferInstanceAs (DecidableEq (({p : Fin 4 × Fin 4 // p.1 < p.2} ⊕ Fin 4) ⊕ (Unit ⊕ Fin 4)))

def conf24Gen : conf24Index → Matrix (Fin 10) (Fin 10) ℝ
  | Sum.inl (Sum.inl p) => M_lorentz p.1.1 p.1.2
  | Sum.inl (Sum.inr μ) => P_mink μ
  | Sum.inr (Sum.inl ()) => D_24
  | Sum.inr (Sum.inr μ) => K_mink μ

theorem conf24Gen_mem_so24 (i : conf24Index) : conf24Gen i ∈ so24Subalgebra := by
  rcases i with (p | μ) | (_ | μ)
  · exact M_lorentz_mem_so24 p.1.1 p.1.2
  · exact P_mink_mem_so24 μ
  · exact D_24_mem_so24
  · exact K_mink_mem_so24 μ

theorem conf24Gen_linearIndependent : LinearIndependent ℝ conf24Gen := by
  rw [Fintype.linearIndependent_iff]
  intro g hg idx
  have eval05 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M 0 5) hg
  have evalP (μ : Fin 4) := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M (iota13 μ) 5) hg
  have evalK (μ : Fin 4) := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M (iota13 μ) 0) hg
  have evalM (p : {p : Fin 4 × Fin 4 // p.1 < p.2}) :=
    congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M (iota13 p.1.1) (iota13 p.1.2)) hg
  have h05_ne : (0 : Fin 10) ≠ 5 := by decide
  have h50_ne : (5 : Fin 10) ≠ 0 := by decide
  have hD : g (Sum.inr (Sum.inl ())) = 0 := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at eval05
    have hsum : (∑ b : conf24Index, g b * conf24Gen b 0 5) =
        g (Sum.inr (Sum.inl ())) * conf24Gen (Sum.inr (Sum.inl ())) 0 5 := by
      refine Finset.sum_eq_single (Sum.inr (Sum.inl ()) : conf24Index) ?_ ?_
      · intro b _ hb
        rcases b with (p | μ) | (u | μ)
        · have h0 : M_lorentz p.1.1 p.1.2 0 5 = 0 :=
            (M_lorentz_mem_lorentz p.1.1 p.1.2).2 0 5 (Or.inl (by decide))
          simp only [conf24Gen, h0, mul_zero]
        · have h0 : P_mink μ 0 5 = 0 := by
            dsimp [P_mink]
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul, matUnit_apply, (iota13_ne_zero μ).symm, (iota13_ne_five μ).symm,
              iota13_ne_zero μ, iota13_ne_five μ, h05_ne, h50_ne, and_false, false_and,
              ↓reduceIte, mul_zero, neg_zero, add_zero]
          simp only [conf24Gen, h0, mul_zero]
        · exact False.elim (hb (by cases u; rfl))
        · have h0 : K_mink μ 0 5 = 0 := by
            dsimp [K_mink]
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul, matUnit_apply, (iota13_ne_zero μ).symm, (iota13_ne_five μ).symm,
              iota13_ne_zero μ, iota13_ne_five μ, h05_ne, h50_ne, and_false, false_and,
              ↓reduceIte, mul_zero, neg_zero, add_zero]
          simp only [conf24Gen, h0, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum] at eval05
    have h1 : conf24Gen (Sum.inr (Sum.inl ())) 0 5 = 1 := by
      dsimp [conf24Gen, D_24]
      simp only [Matrix.add_apply, matUnit_apply, h05_ne, h50_ne, and_self, and_false,
        false_and, ↓reduceIte, add_zero]
    rwa [h1, mul_one] at eval05
  have hPK (μ : Fin 4) :
      g (Sum.inl (Sum.inr μ)) + g (Sum.inr (Sum.inr μ)) = 0 ∧
      -g (Sum.inl (Sum.inr μ)) + g (Sum.inr (Sum.inr μ)) = 0 := by
    have eP := evalP μ
    have eK := evalK μ
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at eP eK
    let a : conf24Index := Sum.inl (Sum.inr μ)
    let b : conf24Index := Sum.inr (Sum.inr μ)
    have hne_ab : a ≠ b := by
      dsimp [a, b]
      intro h
      cases h
    have hsumP :
        (∑ x : conf24Index, g x * conf24Gen x (iota13 μ) 5) = g a + g b := by
      have hsub : ∀ x : conf24Index,
          x ≠ a → x ≠ b → g x * conf24Gen x (iota13 μ) 5 = 0 := by
        intro x hx1 hx2
        rcases x with (p | ν) | (_ | ν)
        · have h0 : M_lorentz p.1.1 p.1.2 (iota13 μ) 5 = 0 :=
            (M_lorentz_mem_lorentz p.1.1 p.1.2).2 (iota13 μ) 5 (Or.inr (by decide))
          simp only [conf24Gen, h0, mul_zero]
        · have hne : ν ≠ μ := fun h => hx1 (congrArg (fun z => (Sum.inl (Sum.inr z) : conf24Index)) h)
          have hinj := iota13_injective.ne hne
          have h0 : P_mink ν (iota13 μ) 5 = 0 := by
            dsimp [P_mink]
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul, matUnit_apply, (iota13_ne_zero μ).symm, (iota13_ne_five μ).symm,
              hinj, h05_ne, and_false, false_and, ↓reduceIte, mul_zero, neg_zero, add_zero]
          simp only [conf24Gen, h0, mul_zero]
        · have h0 : D_24 (iota13 μ) 5 = 0 := by
            dsimp [D_24]
            simp only [Matrix.add_apply, matUnit_apply, (iota13_ne_zero μ).symm,
              (iota13_ne_five μ).symm, and_false, false_and, ↓reduceIte, add_zero]
          simp only [conf24Gen, h0, mul_zero]
        · have hne : ν ≠ μ := fun h => hx2 (congrArg (fun z => (Sum.inr (Sum.inr z) : conf24Index)) h)
          have hinj := iota13_injective.ne hne
          have h0 : K_mink ν (iota13 μ) 5 = 0 := by
            dsimp [K_mink]
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul, matUnit_apply, (iota13_ne_zero μ).symm, (iota13_ne_five μ).symm,
              hinj, h05_ne, and_false, false_and, ↓reduceIte, mul_zero, neg_zero, add_zero]
          simp only [conf24Gen, h0, mul_zero]
      have hpair : ∑ x ∈ ({a, b} : Finset conf24Index),
          g x * conf24Gen x (iota13 μ) 5 = g a + g b := by
        rw [Finset.sum_pair hne_ab]
        have hP1 : P_mink μ (iota13 μ) 5 = 1 := by
          fin_cases μ <;> simp [P_mink, iota13, matUnit_apply]
        have hK1 : K_mink μ (iota13 μ) 5 = 1 := by
          fin_cases μ <;> simp [K_mink, iota13, matUnit_apply]
        dsimp [a, b, conf24Gen]
        rw [hP1, hK1, mul_one, mul_one]
      rw [← hpair]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hsub x hx.1 hx.2
    have hsumK :
        (∑ x : conf24Index, g x * conf24Gen x (iota13 μ) 0) = -g a + g b := by
      have hsub : ∀ x : conf24Index,
          x ≠ a → x ≠ b → g x * conf24Gen x (iota13 μ) 0 = 0 := by
        intro x hx1 hx2
        rcases x with (p | ν) | (_ | ν)
        · have h0 : M_lorentz p.1.1 p.1.2 (iota13 μ) 0 = 0 :=
            (M_lorentz_mem_lorentz p.1.1 p.1.2).2 (iota13 μ) 0 (Or.inr (by decide))
          simp only [conf24Gen, h0, mul_zero]
        · have hne : ν ≠ μ := fun h => hx1 (congrArg (fun z => (Sum.inl (Sum.inr z) : conf24Index)) h)
          have hinj := iota13_injective.ne hne
          have h0 : P_mink ν (iota13 μ) 0 = 0 := by
            dsimp [P_mink]
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul, matUnit_apply, (iota13_ne_zero μ).symm, (iota13_ne_five μ).symm,
              hinj, h50_ne, and_false, false_and, ↓reduceIte, mul_zero, neg_zero, add_zero]
          simp only [conf24Gen, h0, mul_zero]
        · have h0 : D_24 (iota13 μ) 0 = 0 := by
            dsimp [D_24]
            simp only [Matrix.add_apply, matUnit_apply, (iota13_ne_zero μ).symm,
              (iota13_ne_five μ).symm, and_false, false_and, ↓reduceIte, add_zero]
          simp only [conf24Gen, h0, mul_zero]
        · have hne : ν ≠ μ := fun h => hx2 (congrArg (fun z => (Sum.inr (Sum.inr z) : conf24Index)) h)
          have hinj := iota13_injective.ne hne
          have h0 : K_mink ν (iota13 μ) 0 = 0 := by
            dsimp [K_mink]
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul, matUnit_apply, (iota13_ne_zero μ).symm, (iota13_ne_five μ).symm,
              hinj, h50_ne, and_false, false_and, ↓reduceIte, mul_zero, neg_zero, add_zero]
          simp only [conf24Gen, h0, mul_zero]
      have hpair : ∑ x ∈ ({a, b} : Finset conf24Index),
          g x * conf24Gen x (iota13 μ) 0 = -g a + g b := by
        rw [Finset.sum_pair hne_ab]
        have hP1 : P_mink μ (iota13 μ) 0 = -1 := by
          fin_cases μ <;> simp [P_mink, iota13, matUnit_apply]
        have hK1 : K_mink μ (iota13 μ) 0 = 1 := by
          fin_cases μ <;> simp [K_mink, iota13, matUnit_apply]
        dsimp [a, b, conf24Gen]
        rw [hP1, hK1, mul_neg_one, mul_one]
      rw [← hpair]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hsub x hx.1 hx.2
    rw [hsumP] at eP
    rw [hsumK] at eK
    exact ⟨eP, eK⟩
  rcases idx with (p | μ) | (u | μ)
  · have eM := evalM p
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at eM
    have hsum : (∑ x : conf24Index, g x * conf24Gen x (iota13 p.1.1) (iota13 p.1.2)) =
        g (Sum.inl (Sum.inl p)) * conf24Gen (Sum.inl (Sum.inl p)) (iota13 p.1.1) (iota13 p.1.2) := by
      refine Finset.sum_eq_single (Sum.inl (Sum.inl p) : conf24Index) ?_ ?_
      · intro x _ hx
        rcases x with (q | ν) | (_ | ν)
        · have hq : q ≠ p := fun h => hx (congrArg (fun z => (Sum.inl (Sum.inl z) : conf24Index)) h)
          have h0 : M_lorentz q.1.1 q.1.2 (iota13 p.1.1) (iota13 p.1.2) = 0 := by
            dsimp [M_lorentz]
            have hne1 : ¬(q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := by
              intro ⟨h1, h2⟩
              apply hq
              exact Subtype.ext (Prod.ext h1 h2)
            have hne2 : ¬(q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := by
              intro ⟨h1, h2⟩
              have hlt1 : p.1.1 < p.1.2 := p.2
              have hlt2 : q.1.1 < q.1.2 := q.2
              omega
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply,
              iota13_injective.eq_iff, hne1, hne2, ↓reduceIte, mul_zero, sub_zero]
          simp only [conf24Gen, h0, mul_zero]
        · have h0 : P_mink ν (iota13 p.1.1) (iota13 p.1.2) = 0 := by
            dsimp [P_mink]
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul, matUnit_apply, iota13_ne_zero p.1.1, iota13_ne_zero p.1.2,
              (iota13_ne_zero p.1.1).symm, (iota13_ne_zero p.1.2).symm,
              iota13_ne_five p.1.1, iota13_ne_five p.1.2,
              (iota13_ne_five p.1.1).symm, (iota13_ne_five p.1.2).symm,
              and_false, false_and, ↓reduceIte, mul_zero, neg_zero, add_zero]
          simp only [conf24Gen, h0, mul_zero]
        · have h0 : D_24 (iota13 p.1.1) (iota13 p.1.2) = 0 := by
            dsimp [D_24]
            simp only [Matrix.add_apply, matUnit_apply,
              (iota13_ne_zero p.1.1).symm, (iota13_ne_five p.1.1).symm,
              iota13_ne_zero p.1.2, iota13_ne_five p.1.2,
              and_false, false_and, ↓reduceIte, add_zero]
          simp only [conf24Gen, h0, mul_zero]
        · have h0 : K_mink ν (iota13 p.1.1) (iota13 p.1.2) = 0 := by
            dsimp [K_mink]
            simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul, matUnit_apply, iota13_ne_zero p.1.1, iota13_ne_zero p.1.2,
              (iota13_ne_zero p.1.1).symm, (iota13_ne_zero p.1.2).symm,
              iota13_ne_five p.1.1, iota13_ne_five p.1.2,
              (iota13_ne_five p.1.1).symm, (iota13_ne_five p.1.2).symm,
              and_false, false_and, ↓reduceIte, mul_zero, neg_zero, add_zero]
          simp only [conf24Gen, h0, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum] at eM
    have h1 : M_lorentz p.1.1 p.1.2 (iota13 p.1.1) (iota13 p.1.2) = etaMink p.1.2 := by
      dsimp [M_lorentz]
      have hne : iota13 p.1.2 ≠ iota13 p.1.1 := iota13_injective.ne (ne_of_gt p.2)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply,
        iota13_injective.eq_iff, hne, ne_of_gt p.2, and_self, and_false, false_and,
        ↓reduceIte, mul_one, mul_zero, sub_zero]
    change g (Sum.inl (Sum.inl p)) * conf24Gen (Sum.inl (Sum.inl p)) (iota13 p.1.1) (iota13 p.1.2) = 0 at eM
    dsimp [conf24Gen] at eM
    rw [h1] at eM
    have hnz : etaMink p.1.2 ≠ 0 := by
      generalize p.1.2 = k
      fin_cases k <;> simp [etaMink]
    exact (mul_eq_zero.mp eM).resolve_right hnz
  · have h2P : (2 : ℝ) * g (Sum.inl (Sum.inr μ)) = 0 := by
      calc (2 : ℝ) * g (Sum.inl (Sum.inr μ))
          = (g (Sum.inl (Sum.inr μ)) + g (Sum.inr (Sum.inr μ))) -
              (-g (Sum.inl (Sum.inr μ)) + g (Sum.inr (Sum.inr μ))) := by
            rw [two_mul]; abel
        _ = 0 - 0 := by rw [(hPK μ).1, (hPK μ).2]
        _ = 0 := sub_zero 0
    exact (mul_eq_zero.mp h2P).resolve_left two_ne_zero
  · cases u
    exact hD
  · have h2K : (2 : ℝ) * g (Sum.inr (Sum.inr μ)) = 0 := by
      calc (2 : ℝ) * g (Sum.inr (Sum.inr μ))
          = (g (Sum.inl (Sum.inr μ)) + g (Sum.inr (Sum.inr μ))) +
              (-g (Sum.inl (Sum.inr μ)) + g (Sum.inr (Sum.inr μ))) := by
            rw [two_mul]; abel
        _ = 0 + 0 := by rw [(hPK μ).1, (hPK μ).2]
        _ = 0 := add_zero 0
    exact (mul_eq_zero.mp h2K).resolve_left two_ne_zero

theorem so24Subalgebra_eq_span_conf24Gen :
    (so24Subalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) =
      Submodule.span ℝ (Set.range conf24Gen) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact conf24Gen_mem_so24 i
  · rw [finrank_span_eq_card conf24Gen_linearIndependent]
    change Fintype.card conf24Index = Module.finrank ℝ ↥so24Subalgebra
    rw [so24_finrank]
    decide

def iso13SubalgebraSplit : LieSubalgebra ℝ Mat55 :=
  iso13Subalgebra.map mat10ToMat55LieEquiv.toLieHom

def iso13SubalgebraWitt : LieSubalgebra ℝ InfoGeometry.Lie.SO55MatrixSubalgebra.Mat10 :=
  iso13Subalgebra.map mat10KreinToWittLieEquiv.toLieHom

theorem iso13SubalgebraSplit_le_so24Split : iso13SubalgebraSplit ≤ so24SubalgebraSplit :=
  lieSubalgebra_map_mono _ iso13Subalgebra_le_so24

theorem iso13SubalgebraWitt_le_so24Witt : iso13SubalgebraWitt ≤ so24SubalgebraWitt :=
  lieSubalgebra_map_mono _ iso13Subalgebra_le_so24

theorem iso13SubalgebraSplit_finrank : Module.finrank ℝ ↥iso13SubalgebraSplit = 10 := by
  rw [iso13SubalgebraSplit, map_finrank_eq, iso13Subalgebra_finrank]

theorem iso13SubalgebraWitt_finrank : Module.finrank ℝ ↥iso13SubalgebraWitt = 10 := by
  rw [iso13SubalgebraWitt, map_finrank_eq, iso13Subalgebra_finrank]

/-! ## Section 5: Pillar 3 — Maximal Parabolic $\mathfrak{iso}(4,4) \subset \mathfrak{p}_1 \subset \mathfrak{so}(5,5)$ -/

/-- Transverse $(4,4)$ indices `{1,2,3,4} ⊕ {6,7,8,9}` complementing the conformal plane `{0,5}`. -/
def idx44 : Fin 4 ⊕ Fin 4 → Fin 10
  | Sum.inl a => ⟨a.1 + 1, by omega⟩
  | Sum.inr a => ⟨a.1 + 6, by omega⟩

/-- Metric signs on `idx44`: `+1` on `Sum.inl` (`{1,2,3,4}`), `-1` on `Sum.inr` (`{6,7,8,9}`). -/
def sig44 : Fin 4 ⊕ Fin 4 → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

theorem idx44_injective : Function.Injective idx44 := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;>
    fin_cases a <;> fin_cases b <;> simp_all [idx44]

theorem idx44_ne_zero (a : Fin 4 ⊕ Fin 4) : idx44 a ≠ 0 := by
  rcases a with a | a <;> fin_cases a <;> decide

theorem idx44_ne_five (a : Fin 4 ⊕ Fin 4) : idx44 a ≠ 5 := by
  rcases a with a | a <;> fin_cases a <;> decide

@[simp]
theorem sign55_idx44 (a : Fin 4 ⊕ Fin 4) : sign55 (idx44 a) = sig44 a := by
  rcases a with a | a <;> fin_cases a <;> simp [idx44, sig44, sign55]

@[simp]
theorem sig44_mul_self (a : Fin 4 ⊕ Fin 4) : sig44 a * sig44 a = 1 := by
  rcases a with a | a <;> simp [sig44]

/-- Negative-sector grade-$+1$ translation generator for `5 < m < 10`. -/
def genP_neg (m : Fin 10) : Matrix (Fin 10) (Fin 10) ℝ :=
  matUnit 0 m + matUnit m 0 + matUnit 5 m - matUnit m 5

/-- Negative-sector grade-$-1$ special conformal generator for `5 < m < 10`. -/
def genK_neg (m : Fin 10) : Matrix (Fin 10) (Fin 10) ℝ :=
  -matUnit 0 m - matUnit m 0 + matUnit 5 m - matUnit m 5

/-- Unified $8$-element grade-$+1$ nilradical basis of $\mathbb{R}^{4,4}$ inside $\mathfrak{so}(5,5)$. -/
def nilradGen (a : Fin 4 ⊕ Fin 4) : Matrix (Fin 10) (Fin 10) ℝ :=
  matUnit 0 (idx44 a) - sig44 a • matUnit (idx44 a) 0 +
    matUnit 5 (idx44 a) + sig44 a • matUnit (idx44 a) 5

/-- Unified $8$-element grade-$-1$ opposite nilradical basis of $\mathbb{R}^{4,4}$ inside $\mathfrak{so}(5,5)$. -/
def oppNilradGen (a : Fin 4 ⊕ Fin 4) : Matrix (Fin 10) (Fin 10) ℝ :=
  -matUnit 0 (idx44 a) + sig44 a • matUnit (idx44 a) 0 +
    matUnit 5 (idx44 a) + sig44 a • matUnit (idx44 a) 5

theorem nilradGen_inl_eq_genP (a : Fin 4) :
    nilradGen (Sum.inl a) = genP ⟨a.1 + 1, by omega⟩ := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [nilradGen, genP, idx44, sig44, matUnit_apply]

theorem nilradGen_inr_eq_genP_neg (a : Fin 4) :
    nilradGen (Sum.inr a) = genP_neg ⟨a.1 + 6, by omega⟩ := by
  ext i j
  dsimp [nilradGen, genP_neg, idx44, sig44]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply]
  ring

theorem oppNilradGen_inl_eq_genK (a : Fin 4) :
    oppNilradGen (Sum.inl a) = genK ⟨a.1 + 1, by omega⟩ := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [oppNilradGen, genK, idx44, sig44, matUnit_apply]

theorem oppNilradGen_inr_eq_genK_neg (a : Fin 4) :
    oppNilradGen (Sum.inr a) = genK_neg ⟨a.1 + 6, by omega⟩ := by
  ext i j
  dsimp [oppNilradGen, genK_neg, idx44, sig44]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    matUnit_apply]
  ring

theorem nilradGen_isSO55 (a : Fin 4 ⊕ Fin 4) : IsSO55KreinMatrix (nilradGen a) := by
  have heq : nilradGen a = -sig44 a • j55Unit (idx44 a) 0 - sig44 a • j55Unit (idx44 a) 5 := by
    ext i j
    dsimp [nilradGen, j55Unit]
    have h0s : sign55 0 = 1 := by norm_num [sign55]
    have h5s : sign55 5 = -1 := by norm_num [sign55]
    rw [h0s, h5s, sign55_idx44]
    rcases a with a | a <;>
      simp only [sig44, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, one_mul, neg_one_mul] <;>
      ring
  change nilradGen a ∈ so55KreinLieSubalgebra
  rw [heq]
  exact so55KreinLieSubalgebra.sub_mem
    (so55KreinLieSubalgebra.smul_mem (-sig44 a) (j55Unit_isSO55 (idx44 a) 0))
    (so55KreinLieSubalgebra.smul_mem (sig44 a) (j55Unit_isSO55 (idx44 a) 5))

theorem oppNilradGen_isSO55 (a : Fin 4 ⊕ Fin 4) : IsSO55KreinMatrix (oppNilradGen a) := by
  have heq : oppNilradGen a = sig44 a • j55Unit (idx44 a) 0 - sig44 a • j55Unit (idx44 a) 5 := by
    ext i j
    dsimp [oppNilradGen, j55Unit]
    have h0s : sign55 0 = 1 := by norm_num [sign55]
    have h5s : sign55 5 = -1 := by norm_num [sign55]
    rw [h0s, h5s, sign55_idx44]
    rcases a with a | a <;>
      simp only [sig44, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, one_mul, neg_one_mul] <;>
      ring
  change oppNilradGen a ∈ so55KreinLieSubalgebra
  rw [heq]
  exact so55KreinLieSubalgebra.sub_mem
    (so55KreinLieSubalgebra.smul_mem (sig44 a) (j55Unit_isSO55 (idx44 a) 0))
    (so55KreinLieSubalgebra.smul_mem (sig44 a) (j55Unit_isSO55 (idx44 a) 5))

theorem bracket_genD_nilradGen (a : Fin 4 ⊕ Fin 4) :
    ⁅genD, nilradGen a⁆ = nilradGen a := by
  rw [← D_24_eq_genD]
  change D_24 * nilradGen a - nilradGen a * D_24 = nilradGen a
  dsimp [D_24, nilradGen]
  have h05 : (0 : Fin 10) ≠ 5 := by decide
  have h50 : (5 : Fin 10) ≠ 0 := by decide
  have ha0 := idx44_ne_zero a
  have ha5 := idx44_ne_five a
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    matUnit_mul, h05, h50, ha0, ha5, ha0.symm, ha5.symm, if_false, if_true,
    smul_zero, add_zero, zero_add]
  module

theorem bracket_genD_oppNilradGen (a : Fin 4 ⊕ Fin 4) :
    ⁅genD, oppNilradGen a⁆ = -oppNilradGen a := by
  rw [← D_24_eq_genD]
  change D_24 * oppNilradGen a - oppNilradGen a * D_24 = -oppNilradGen a
  dsimp [D_24, oppNilradGen]
  have h05 : (0 : Fin 10) ≠ 5 := by decide
  have h50 : (5 : Fin 10) ≠ 0 := by decide
  have ha0 := idx44_ne_zero a
  have ha5 := idx44_ne_five a
  simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    matUnit_mul, h05, h50, ha0, ha5, ha0.symm, ha5.symm, if_false, if_true,
    smul_zero, add_zero, zero_add]
  module

theorem nilradGen_mul_nilradGen (a b : Fin 4 ⊕ Fin 4) :
    nilradGen a * nilradGen b =
      if a = b then sig44 a • (-matUnit 0 0 + matUnit 0 5 - matUnit 5 0 + matUnit 5 5) else 0 := by
  dsimp [nilradGen]
  have h05 : (0 : Fin 10) ≠ 5 := by decide
  have h50 : (5 : Fin 10) ≠ 0 := by decide
  have ha0 := idx44_ne_zero a
  have ha5 := idx44_ne_five a
  have hb0 := idx44_ne_zero b
  have hb5 := idx44_ne_five b
  by_cases hab : a = b
  · subst hab
    simp only [if_true, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, h05, h50, ha0, ha5, ha0.symm, ha5.symm, if_false, if_true,
      smul_zero, add_zero, zero_add]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, sig44_mul_self]
    module
  · have hinj : idx44 a ≠ idx44 b := idx44_injective.ne hab
    simp only [hab, if_false, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, h05, h50, ha0, ha5, hb0, hb5, ha0.symm, ha5.symm, hb0.symm, hb5.symm,
      hinj, if_false, if_true, smul_zero, add_zero, zero_add]
    module

theorem nilradGen_bracket (a b : Fin 4 ⊕ Fin 4) : ⁅nilradGen a, nilradGen b⁆ = 0 := by
  change nilradGen a * nilradGen b - nilradGen b * nilradGen a = 0
  rw [nilradGen_mul_nilradGen a b, nilradGen_mul_nilradGen b a]
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

theorem nilradGen_mul_three (a b c : Fin 4 ⊕ Fin 4) :
    nilradGen a * nilradGen b * nilradGen c = 0 := by
  rw [nilradGen_mul_nilradGen a b]
  split_ifs with hab
  · subst hab
    dsimp [nilradGen]
    have h05 : (0 : Fin 10) ≠ 5 := by decide
    have h50 : (5 : Fin 10) ≠ 0 := by decide
    have hc0 := idx44_ne_zero c
    have hc5 := idx44_ne_five c
    simp only [add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
      matUnit_mul, h05, h50, hc0, hc5, hc0.symm, hc5.symm, if_false, if_true,
      smul_zero, add_zero, zero_add]
    module
  · simp

theorem oppNilradGen_mul_oppNilradGen (a b : Fin 4 ⊕ Fin 4) :
    oppNilradGen a * oppNilradGen b =
      if a = b then sig44 a • (-matUnit 0 0 - matUnit 0 5 + matUnit 5 0 + matUnit 5 5) else 0 := by
  dsimp [oppNilradGen]
  have h05 : (0 : Fin 10) ≠ 5 := by decide
  have h50 : (5 : Fin 10) ≠ 0 := by decide
  have ha0 := idx44_ne_zero a
  have ha5 := idx44_ne_five a
  have hb0 := idx44_ne_zero b
  have hb5 := idx44_ne_five b
  by_cases hab : a = b
  · subst hab
    simp only [if_true, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, matUnit_mul, h05, h50, ha0, ha5, ha0.symm, ha5.symm,
      if_false, if_true, smul_zero, add_zero, zero_add]
    simp only [smul_add, smul_sub, smul_neg, smul_smul, sig44_mul_self]
    module
  · have hinj : idx44 a ≠ idx44 b := idx44_injective.ne hab
    simp only [hab, if_false, add_mul, mul_add, sub_mul, mul_sub, neg_mul, mul_neg,
      smul_mul_assoc, mul_smul_comm, matUnit_mul, h05, h50, ha0, ha5, hb0, hb5,
      ha0.symm, ha5.symm, hb0.symm, hb5.symm, hinj, if_false, if_true,
      smul_zero, add_zero, zero_add]
    module

theorem oppNilradGen_bracket (a b : Fin 4 ⊕ Fin 4) : ⁅oppNilradGen a, oppNilradGen b⁆ = 0 := by
  change oppNilradGen a * oppNilradGen b - oppNilradGen b * oppNilradGen a = 0
  rw [oppNilradGen_mul_oppNilradGen a b, oppNilradGen_mul_oppNilradGen b a]
  by_cases hab : a = b
  · subst hab; simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba]

/-- Support `S44 = {1, 2, 3, 4, 6, 7, 8, 9}` of the Levi factor $\mathfrak{so}(4,4) \le \mathfrak{so}(5,5)$. -/
def S44 : Finset (Fin 10) := {1, 2, 3, 4, 6, 7, 8, 9}

/-- $28$-dimensional Levi factor $\mathfrak{so}(4,4) \le \mathfrak{so}(5,5)$. -/
def so44LeviSubalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S44

theorem so44LeviSubalgebra_le_so55 : so44LeviSubalgebra ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S44

theorem so44LeviSubalgebra_finrank : Module.finrank ℝ ↥so44LeviSubalgebra = 28 := by
  rw [so44LeviSubalgebra, soBlockSubalgebra_finrank]
  decide

/-- $8$-dimensional abelian grade-$+1$ nilradical $\mathbb{R}^{4,4} \le \mathfrak{so}(5,5)$. -/
def nilradical44Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  { Submodule.span ℝ (Set.range nilradGen) with
    lie_mem' := by
      intro X Y hX hY
      have hComm : ⁅X, Y⁆ = 0 := by
        refine Submodule.span_induction (p := fun X _ => ⁅X, Y⁆ = 0) ?_ ?_ ?_ ?_ hX
        · rintro _ ⟨a, rfl⟩
          refine Submodule.span_induction (p := fun Y _ => ⁅nilradGen a, Y⁆ = 0) ?_ ?_ ?_ ?_ hY
          · rintro _ ⟨b, rfl⟩
            exact nilradGen_bracket a b
          · simp
          · intro Y₁ Y₂ _ _ h1 h2
            rw [lie_add, h1, h2, add_zero]
          · intro c Y₁ _ h1
            rw [lie_smul, h1, smul_zero]
        · simp
        · intro X₁ X₂ _ _ h1 h2
          rw [add_lie, h1, h2, add_zero]
        · intro c X₁ _ h1
          rw [smul_lie, h1, smul_zero]
      rw [hComm]
      exact Submodule.zero_mem _ }

/-- $8$-dimensional abelian grade-$-1$ opposite nilradical $\mathbb{R}^{4,4}_- \le \mathfrak{so}(5,5)$. -/
def oppNilradical44Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  { Submodule.span ℝ (Set.range oppNilradGen) with
    lie_mem' := by
      intro X Y hX hY
      have hComm : ⁅X, Y⁆ = 0 := by
        refine Submodule.span_induction (p := fun X _ => ⁅X, Y⁆ = 0) ?_ ?_ ?_ ?_ hX
        · rintro _ ⟨a, rfl⟩
          refine Submodule.span_induction (p := fun Y _ => ⁅oppNilradGen a, Y⁆ = 0) ?_ ?_ ?_ ?_ hY
          · rintro _ ⟨b, rfl⟩
            exact oppNilradGen_bracket a b
          · simp
          · intro Y₁ Y₂ _ _ h1 h2
            rw [lie_add, h1, h2, add_zero]
          · intro c Y₁ _ h1
            rw [lie_smul, h1, smul_zero]
        · simp
        · intro X₁ X₂ _ _ h1 h2
          rw [add_lie, h1, h2, add_zero]
        · intro c X₁ _ h1
          rw [smul_lie, h1, smul_zero]
      rw [hComm]
      exact Submodule.zero_mem _ }

theorem nilradical44Subalgebra_le_so55 : nilradical44Subalgebra ≤ so55KreinLieSubalgebra := by
  intro X hX
  change X ∈ Submodule.span ℝ (Set.range nilradGen) at hX
  refine Submodule.span_induction (p := fun X _ => X ∈ so55KreinLieSubalgebra) ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨a, rfl⟩
    exact nilradGen_isSO55 a
  · exact so55KreinLieSubalgebra.zero_mem
  · intro X₁ X₂ _ _ h1 h2
    exact so55KreinLieSubalgebra.add_mem h1 h2
  · intro c X₁ _ h1
    exact so55KreinLieSubalgebra.smul_mem c h1

theorem oppNilradical44Subalgebra_le_so55 : oppNilradical44Subalgebra ≤ so55KreinLieSubalgebra := by
  intro X hX
  change X ∈ Submodule.span ℝ (Set.range oppNilradGen) at hX
  refine Submodule.span_induction (p := fun X _ => X ∈ so55KreinLieSubalgebra) ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨a, rfl⟩
    exact oppNilradGen_isSO55 a
  · exact so55KreinLieSubalgebra.zero_mem
  · intro X₁ X₂ _ _ h1 h2
    exact so55KreinLieSubalgebra.add_mem h1 h2
  · intro c X₁ _ h1
    exact so55KreinLieSubalgebra.smul_mem c h1

theorem nilradGen_linearIndependent : LinearIndependent ℝ nilradGen := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hEntry := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M 0 (idx44 a)) hg
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hEntry
  rw [Finset.sum_eq_single a] at hEntry
  · have h1 : nilradGen a 0 (idx44 a) = 1 := by
      dsimp [nilradGen]
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        matUnit_apply, (idx44_ne_zero a).symm, (idx44_ne_five a).symm]
    rw [h1, mul_one] at hEntry
    exact hEntry
  · intro b _ hba
    have h0 : nilradGen b 0 (idx44 a) = 0 := by
      dsimp [nilradGen]
      have hne : idx44 b ≠ idx44 a := idx44_injective.ne hba
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        matUnit_apply, (idx44_ne_zero a).symm, (idx44_ne_five a).symm, hne]
    rw [h0, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ a))

theorem oppNilradGen_linearIndependent : LinearIndependent ℝ oppNilradGen := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hEntry := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M 5 (idx44 a)) hg
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hEntry
  rw [Finset.sum_eq_single a] at hEntry
  · have h1 : oppNilradGen a 5 (idx44 a) = 1 := by
      dsimp [oppNilradGen]
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, matUnit_apply, (idx44_ne_zero a).symm, (idx44_ne_five a).symm]
    rw [h1, mul_one] at hEntry
    exact hEntry
  · intro b _ hba
    have h0 : oppNilradGen b 5 (idx44 a) = 0 := by
      dsimp [oppNilradGen]
      have hne : idx44 b ≠ idx44 a := idx44_injective.ne hba
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, matUnit_apply, (idx44_ne_zero a).symm, (idx44_ne_five a).symm, hne]
    rw [h0, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ a))

theorem nilradical44Subalgebra_finrank : Module.finrank ℝ ↥nilradical44Subalgebra = 8 := by
  change Module.finrank ℝ ↥(Submodule.span ℝ (Set.range nilradGen)) = 8
  rw [finrank_span_eq_card nilradGen_linearIndependent]
  decide

theorem oppNilradical44Subalgebra_finrank : Module.finrank ℝ ↥oppNilradical44Subalgebra = 8 := by
  change Module.finrank ℝ ↥(Submodule.span ℝ (Set.range oppNilradGen)) = 8
  rw [finrank_span_eq_card oppNilradGen_linearIndependent]
  decide

/-- $1$-dimensional dilatation line `ℝ • genD`. -/
def dilatationSubalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  { Submodule.span ℝ ({genD} : Set (Matrix (Fin 10) (Fin 10) ℝ)) with
    lie_mem' := by
      intro X Y hX hY
      change X ∈ Submodule.span ℝ ({genD} : Set (Matrix (Fin 10) (Fin 10) ℝ)) at hX
      change Y ∈ Submodule.span ℝ ({genD} : Set (Matrix (Fin 10) (Fin 10) ℝ)) at hY
      rw [Submodule.mem_span_singleton] at hX hY
      rcases hX with ⟨a, rfl⟩
      rcases hY with ⟨b, rfl⟩
      rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      exact Submodule.zero_mem _ }

theorem dilatationSubalgebra_le_so55 : dilatationSubalgebra ≤ so55KreinLieSubalgebra := by
  intro X hX
  change X ∈ Submodule.span ℝ ({genD} : Set (Matrix (Fin 10) (Fin 10) ℝ)) at hX
  rw [Submodule.mem_span_singleton] at hX
  rcases hX with ⟨c, rfl⟩
  exact so55KreinLieSubalgebra.smul_mem c genD_isSO55

theorem dilatationSubalgebra_finrank : Module.finrank ℝ ↥dilatationSubalgebra = 1 := by
  change Module.finrank ℝ ↥(Submodule.span ℝ ({genD} : Set (Matrix (Fin 10) (Fin 10) ℝ))) = 1
  rw [finrank_span_singleton]
  intro h
  have h05 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M 0 5) h
  simp [genD] at h05

theorem so44Levi_comm_dilatation :
    ∀ X ∈ so44LeviSubalgebra, ∀ D ∈ dilatationSubalgebra, ⁅X, D⁆ = 0 := by
  intro X hX D hD
  change D ∈ Submodule.span ℝ ({genD} : Set (Matrix (Fin 10) (Fin 10) ℝ)) at hD
  rw [Submodule.mem_span_singleton] at hD
  rcases hD with ⟨c, rfl⟩
  rw [lie_smul]
  suffices h0 : ⁅X, genD⁆ = 0 by rw [h0, smul_zero]
  change X * genD - genD * X = 0
  have hXD : X * genD = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ S44
    · have hk0 : (0 : Fin 10) ≠ k := fun h => by rw [← h] at hk; exact absurd hk (by decide)
      have hk5 : (5 : Fin 10) ≠ k := fun h => by rw [← h] at hk; exact absurd hk (by decide)
      have hD0 : genD k j = 0 := by dsimp [genD]; simp [hk0.symm, hk5.symm]
      rw [hD0, mul_zero]
    · rw [hX.2 i k (Or.inr hk), zero_mul]
  have hDX : genD * X = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ S44
    · have hk0 : (0 : Fin 10) ≠ k := fun h => by rw [← h] at hk; exact absurd hk (by decide)
      have hk5 : (5 : Fin 10) ≠ k := fun h => by rw [← h] at hk; exact absurd hk (by decide)
      have hD0 : genD i k = 0 := by dsimp [genD]; simp [hk0.symm, hk5.symm]
      rw [hD0, zero_mul]
    · rw [hX.2 k j (Or.inl hk), mul_zero]
  rw [hXD, hDX, sub_zero]

theorem so44Levi_disjoint_dilatation :
    Disjoint (so44LeviSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ))
      (dilatationSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) := by
  rw [Submodule.disjoint_def]
  intro X hL hD
  change X ∈ Submodule.span ℝ ({genD} : Set (Matrix (Fin 10) (Fin 10) ℝ)) at hD
  rw [Submodule.mem_span_singleton] at hD
  rcases hD with ⟨c, rfl⟩
  have h05 : (c • genD) 0 5 = 0 := hL.2 0 5 (Or.inl (by decide))
  have hc : c = 0 := by
    simp [genD] at h05
    exact h05
  simp [hc]

/-- $29$-dimensional Levi factor `so(4,4) ⊕ ℝ H_1` of the maximal parabolic `p_1`. -/
def leviP1Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  semidirectLieSubalgebra so44LeviSubalgebra dilatationSubalgebra fun _ hX _ hD => by
    rw [so44Levi_comm_dilatation _ hX _ hD]
    exact dilatationSubalgebra.zero_mem

theorem leviP1Subalgebra_le_so55 : leviP1Subalgebra ≤ so55KreinLieSubalgebra :=
  semidirect_le _ so44LeviSubalgebra_le_so55 dilatationSubalgebra_le_so55

theorem leviP1Subalgebra_finrank : Module.finrank ℝ ↥leviP1Subalgebra = 29 := by
  exact (semidirectLieSubalgebra_finrank _ _ _ so44Levi_disjoint_dilatation).trans
    (by rw [so44LeviSubalgebra_finrank, dilatationSubalgebra_finrank])

/-- Intrinsic $+1$-eigenspace characterization inside `so55KreinLieSubalgebra` for `ad(genD)`. -/
theorem eq_sum_nilradGen_of_bracket_genD {Y : Matrix (Fin 10) (Fin 10) ℝ}
    (hY : IsSO55KreinMatrix Y) (hEig : ⁅genD, Y⁆ = Y) :
    Y = ∑ a : Fin 4 ⊕ Fin 4, Y 0 (idx44 a) • nilradGen a := by
  have hBr : D_24 * Y - Y * D_24 = Y := by
    rw [D_24_eq_genD]
    exact hEig
  have hEntry : ∀ i j, (D_24 * Y - Y * D_24) i j = Y i j := fun i j =>
    congrFun (congrFun hBr i) j
  have hD_entry (i j : Fin 10) :
      (D_24 * Y - Y * D_24) i j =
        (if i = 0 then Y 5 j else 0) + (if i = 5 then Y 0 j else 0) -
        ((if j = 5 then Y i 0 else 0) + (if j = 0 then Y i 5 else 0)) := by
    dsimp [D_24]
    simp only [Matrix.sub_apply, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply,
      matUnit_mul_left_apply, mul_matUnit_right_apply]
  have hY00 : Y 0 0 = 0 := isSO55KreinMatrix_diag_zero hY 0
  have hY55 : Y 5 5 = 0 := isSO55KreinMatrix_diag_zero hY 5
  have hY05 : Y 0 5 = 0 := by
    have h05 := hEntry 0 5
    rw [hD_entry 0 5] at h05
    simp only [ite_true, ite_false, show (0 : Fin 10) ≠ 5 by decide,
      show (5 : Fin 10) ≠ 0 by decide] at h05
    linarith
  have hY50 : Y 5 0 = 0 := by
    have hs := isSO55KreinMatrix_entry_swap hY 0 5
    rw [hY05] at hs
    simpa [sign55] using hs
  have hY5a : ∀ a : Fin 4 ⊕ Fin 4, Y 5 (idx44 a) = Y 0 (idx44 a) := by
    intro a
    have h0a := hEntry 0 (idx44 a)
    rw [hD_entry 0 (idx44 a)] at h0a
    simp only [ite_true, ite_false, show (0 : Fin 10) ≠ 5 by decide,
      idx44_ne_zero a, idx44_ne_five a, add_zero, sub_zero] at h0a
    exact h0a
  have hYa0 : ∀ a : Fin 4 ⊕ Fin 4, Y (idx44 a) 0 = -sig44 a * Y 0 (idx44 a) := by
    intro a
    have hs := isSO55KreinMatrix_entry_swap hY 0 (idx44 a)
    have h0s : sign55 0 = 1 := by norm_num [sign55]
    rw [h0s, sign55_idx44] at hs
    linarith
  have hYa5 : ∀ a : Fin 4 ⊕ Fin 4, Y (idx44 a) 5 = sig44 a * Y 0 (idx44 a) := by
    intro a
    have hs := isSO55KreinMatrix_entry_swap hY 5 (idx44 a)
    have h5s : sign55 5 = -1 := by norm_num [sign55]
    rw [h5s, sign55_idx44, hY5a] at hs
    linarith
  have hYab : ∀ a b : Fin 4 ⊕ Fin 4, Y (idx44 a) (idx44 b) = 0 := by
    intro a b
    have hab := hEntry (idx44 a) (idx44 b)
    rw [hD_entry (idx44 a) (idx44 b)] at hab
    simp only [idx44_ne_zero a, idx44_ne_five a, idx44_ne_zero b, idx44_ne_five b,
      ite_false, add_zero, sub_self] at hab
    exact hab.symm
  have hCover : ∀ i : Fin 10, i = 0 ∨ i = 5 ∨ ∃ a : Fin 4 ⊕ Fin 4, idx44 a = i := by
    intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨Sum.inl 0, rfl⟩)
    · exact Or.inr (Or.inr ⟨Sum.inl 1, rfl⟩)
    · exact Or.inr (Or.inr ⟨Sum.inl 2, rfl⟩)
    · exact Or.inr (Or.inr ⟨Sum.inl 3, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨Sum.inr 0, rfl⟩)
    · exact Or.inr (Or.inr ⟨Sum.inr 1, rfl⟩)
    · exact Or.inr (Or.inr ⟨Sum.inr 2, rfl⟩)
    · exact Or.inr (Or.inr ⟨Sum.inr 3, rfl⟩)
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hsum_zero (r c : Fin 10) (hr : ∀ a, nilradGen a r c = 0) :
      (∑ a : Fin 4 ⊕ Fin 4, Y 0 (idx44 a) * nilradGen a r c) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hr a, mul_zero]
  have hsum_pick (a : Fin 4 ⊕ Fin 4) (r c : Fin 10)
      (hv : ∀ b : Fin 4 ⊕ Fin 4, nilradGen b r c = if b = a then nilradGen a r c else 0) :
      (∑ b : Fin 4 ⊕ Fin 4, Y 0 (idx44 b) * nilradGen b r c) =
        Y 0 (idx44 a) * nilradGen a r c := by
    rw [Finset.sum_eq_single a]
    · intro b _ hba
      rw [hv b, if_neg hba, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ a))
  rcases hCover i with rfl | rfl | ⟨a, rfl⟩ <;> rcases hCover j with rfl | rfl | ⟨b, rfl⟩
  · rw [hY00, hsum_zero 0 0 (fun c => by
      rcases c with c | c <;> fin_cases c <;> simp [nilradGen, idx44, sig44, matUnit_apply])]
  · rw [hY05, hsum_zero 0 5 (fun c => by
      rcases c with c | c <;> fin_cases c <;> simp [nilradGen, idx44, sig44, matUnit_apply])]
  · rw [hsum_pick b 0 (idx44 b) (fun c => by
      rcases c with c | c <;> rcases b with b | b <;> fin_cases c <;> fin_cases b <;>
        simp [nilradGen, idx44, sig44, matUnit_apply])]
    have h1 : nilradGen b 0 (idx44 b) = 1 := by
      rcases b with b | b <;> fin_cases b <;> simp [nilradGen, idx44, sig44, matUnit_apply]
    rw [h1, mul_one]
  · rw [hY50, hsum_zero 5 0 (fun c => by
      rcases c with c | c <;> fin_cases c <;> simp [nilradGen, idx44, sig44, matUnit_apply])]
  · rw [hY55, hsum_zero 5 5 (fun c => by
      rcases c with c | c <;> fin_cases c <;> simp [nilradGen, idx44, sig44, matUnit_apply])]
  · rw [hY5a b, hsum_pick b 5 (idx44 b) (fun c => by
      rcases c with c | c <;> rcases b with b | b <;> fin_cases c <;> fin_cases b <;>
        simp [nilradGen, idx44, sig44, matUnit_apply])]
    have h1 : nilradGen b 5 (idx44 b) = 1 := by
      rcases b with b | b <;> fin_cases b <;> simp [nilradGen, idx44, sig44, matUnit_apply]
    rw [h1, mul_one]
  · rw [hYa0 a, hsum_pick a (idx44 a) 0 (fun c => by
      rcases c with c | c <;> rcases a with a | a <;> fin_cases c <;> fin_cases a <;>
        simp [nilradGen, idx44, sig44, matUnit_apply])]
    have h1 : nilradGen a (idx44 a) 0 = -sig44 a := by
      rcases a with a | a <;> fin_cases a <;> simp [nilradGen, idx44, sig44, matUnit_apply]
    rw [h1]
    ring
  · rw [hYa5 a, hsum_pick a (idx44 a) 5 (fun c => by
      rcases c with c | c <;> rcases a with a | a <;> fin_cases c <;> fin_cases a <;>
        simp [nilradGen, idx44, sig44, matUnit_apply])]
    have h1 : nilradGen a (idx44 a) 5 = sig44 a := by
      rcases a with a | a <;> fin_cases a <;> simp [nilradGen, idx44, sig44, matUnit_apply]
    rw [h1]
    ring
  · rw [hYab a b, hsum_zero (idx44 a) (idx44 b) (fun c => by
      dsimp [nilradGen]
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        matUnit_apply, (idx44_ne_zero a).symm, (idx44_ne_five a).symm,
        (idx44_ne_zero b).symm, (idx44_ne_five b).symm,
        and_false, false_and, ↓reduceIte, mul_zero, neg_zero, add_zero, sub_zero])]

theorem leviP1_bracket_nilradical44_mem :
    ∀ X ∈ leviP1Subalgebra, ∀ P ∈ nilradical44Subalgebra,
      ⁅X, P⁆ ∈ nilradical44Subalgebra := by
  intro X hX P hP
  have hDX : ⁅genD, X⁆ = 0 := by
    change X ∈ (so44LeviSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) ⊔
      (dilatationSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) at hX
    rw [Submodule.mem_sup] at hX
    rcases hX with ⟨L, hL, D, hD, rfl⟩
    rw [lie_add]
    have h1 : ⁅genD, L⁆ = 0 := by
      rw [← lie_skew, so44Levi_comm_dilatation L hL genD
        (Submodule.subset_span (Set.mem_singleton genD)), neg_zero]
    have h2 : ⁅genD, D⁆ = 0 := by
      change D ∈ Submodule.span ℝ ({genD} : Set (Matrix (Fin 10) (Fin 10) ℝ)) at hD
      rw [Submodule.mem_span_singleton] at hD
      rcases hD with ⟨c, rfl⟩
      simp [lie_smul]
    rw [h1, h2, add_zero]
  have hDP : ⁅genD, P⁆ = P := by
    change P ∈ Submodule.span ℝ (Set.range nilradGen) at hP
    refine Submodule.span_induction (p := fun P _ => ⁅genD, P⁆ = P) ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨a, rfl⟩
      exact bracket_genD_nilradGen a
    · simp
    · intro P₁ P₂ _ _ h1 h2
      rw [lie_add, h1, h2]
    · intro c P₁ _ h1
      rw [lie_smul, h1]
  have hEig : ⁅genD, ⁅X, P⁆⁆ = ⁅X, P⁆ := by
    rw [leibniz_lie, hDX, zero_lie, zero_add, hDP]
  have hMem55 : ⁅X, P⁆ ∈ so55KreinLieSubalgebra :=
    so55KreinLieSubalgebra.lie_mem (leviP1Subalgebra_le_so55 hX) (nilradical44Subalgebra_le_so55 hP)
  rw [eq_sum_nilradGen_of_bracket_genD hMem55 hEig]
  change (∑ a : Fin 4 ⊕ Fin 4, ⁅X, P⁆ 0 (idx44 a) • nilradGen a) ∈
    Submodule.span ℝ (Set.range nilradGen)
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))

theorem so44Levi_bracket_nilradical44_mem :
    ∀ X ∈ so44LeviSubalgebra, ∀ P ∈ nilradical44Subalgebra,
      ⁅X, P⁆ ∈ nilradical44Subalgebra :=
  fun X hX P hP => leviP1_bracket_nilradical44_mem X (left_le_semidirect _ _ _ hX) P hP

theorem so44Levi_disjoint_nilradical44 :
    Disjoint (so44LeviSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ))
      (nilradical44Subalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) := by
  rw [Submodule.disjoint_def]
  intro X hL hN
  change X ∈ Submodule.span ℝ (Set.range nilradGen) at hN
  rw [Submodule.mem_span_range_iff_exists_fun] at hN
  rcases hN with ⟨g, rfl⟩
  have hcoeff : ∀ a : Fin 4 ⊕ Fin 4, g a = 0 := by
    intro a
    have hzero : (∑ b : Fin 4 ⊕ Fin 4, g b • nilradGen b) 0 (idx44 a) = 0 :=
      hL.2 0 (idx44 a) (Or.inl (by decide))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hzero
    rw [Finset.sum_eq_single a] at hzero
    · have h1 : nilradGen a 0 (idx44 a) = 1 := by
        dsimp [nilradGen]
        simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          matUnit_apply, (idx44_ne_zero a).symm, (idx44_ne_five a).symm]
      rwa [h1, mul_one] at hzero
    · intro b _ hba
      have h0 : nilradGen b 0 (idx44 a) = 0 := by
        dsimp [nilradGen]
        have hne : idx44 b ≠ idx44 a := idx44_injective.ne hba
        simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          matUnit_apply, (idx44_ne_zero a).symm, (idx44_ne_five a).symm, hne]
      rw [h0, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ a))
  simp [hcoeff]

theorem leviP1_disjoint_nilradical44 :
    Disjoint (leviP1Subalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ))
      (nilradical44Subalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) := by
  rw [Submodule.disjoint_def]
  intro X hL hN
  change X ∈ (so44LeviSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) ⊔
    (dilatationSubalgebra : Submodule ℝ (Matrix (Fin 10) (Fin 10) ℝ)) at hL
  rw [Submodule.mem_sup] at hL
  rcases hL with ⟨L, hL, D, hD, rfl⟩
  change D ∈ Submodule.span ℝ ({genD} : Set (Matrix (Fin 10) (Fin 10) ℝ)) at hD
  rw [Submodule.mem_span_singleton] at hD
  rcases hD with ⟨c, rfl⟩
  have h50 : (L + c • genD) 0 5 = c := by
    have hL0 : L 0 5 = 0 := hL.2 0 5 (Or.inl (by decide))
    simp [hL0, genD]
  have hN05 : (L + c • genD) 0 5 = 0 := by
    change L + c • genD ∈ Submodule.span ℝ (Set.range nilradGen) at hN
    refine Submodule.span_induction (p := fun Y _ => Y 0 5 = 0) ?_ ?_ ?_ ?_ hN
    · rintro _ ⟨a, rfl⟩
      dsimp [nilradGen]
      simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        matUnit_apply, idx44_ne_zero a, idx44_ne_five a]
    · rfl
    · intro Y₁ Y₂ _ _ h1 h2
      simp [h1, h2]
    · intro r Y₁ _ h1
      simp [h1]
  have hc : c = 0 := h50.symm.trans hN05
  rw [hc, zero_smul, add_zero] at hN ⊢
  exact (Submodule.disjoint_def.mp so44Levi_disjoint_nilradical44) L hL hN

/-- $36$-dimensional Lie subalgebra $\mathfrak{iso}(4,4) = \mathfrak{so}(4,4) \ltimes \mathbb{R}^{4,4} \le \mathfrak{so}(5,5)$. -/
def iso44Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  semidirectLieSubalgebra so44LeviSubalgebra nilradical44Subalgebra so44Levi_bracket_nilradical44_mem

/-- $37$-dimensional maximal orthogonal parabolic subalgebra
$\mathfrak{p}_1 = (\mathfrak{so}(4,4) \oplus \mathbb{R} H_1) \ltimes \mathbb{R}^{4,4} \le \mathfrak{so}(5,5)$. -/
def parabolicP1Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  semidirectLieSubalgebra leviP1Subalgebra nilradical44Subalgebra leviP1_bracket_nilradical44_mem

/-- Alias `parabolic37Subalgebra` for `parabolicP1Subalgebra`. -/
def parabolic37Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  parabolicP1Subalgebra

theorem iso44Subalgebra_le_parabolicP1 : iso44Subalgebra ≤ parabolicP1Subalgebra :=
  semidirect_le _
    (fun _ hL => left_le_semidirect _ _ _ (left_le_semidirect _ _ _ hL))
    (right_le_semidirect _ _ _)

theorem parabolicP1Subalgebra_le_so55 : parabolicP1Subalgebra ≤ so55KreinLieSubalgebra :=
  semidirect_le _ leviP1Subalgebra_le_so55 nilradical44Subalgebra_le_so55

theorem iso44Subalgebra_finrank : Module.finrank ℝ ↥iso44Subalgebra = 36 := by
  exact (semidirectLieSubalgebra_finrank _ _ _ so44Levi_disjoint_nilradical44).trans
    (by rw [so44LeviSubalgebra_finrank, nilradical44Subalgebra_finrank])

theorem parabolicP1Subalgebra_finrank : Module.finrank ℝ ↥parabolicP1Subalgebra = 37 := by
  exact (semidirectLieSubalgebra_finrank _ _ _ leviP1_disjoint_nilradical44).trans
    (by rw [leviP1Subalgebra_finrank, nilradical44Subalgebra_finrank])

/-- Transported Pillar 3 subalgebras on `Mat55` (`so55SplitLie`) and `eta55` (`SO55MatrixSubalgebra`). -/
def iso44SubalgebraSplit : LieSubalgebra ℝ Mat55 :=
  iso44Subalgebra.map mat10ToMat55LieEquiv.toLieHom

def parabolicP1SubalgebraSplit : LieSubalgebra ℝ Mat55 :=
  parabolicP1Subalgebra.map mat10ToMat55LieEquiv.toLieHom

def iso44SubalgebraWitt : LieSubalgebra ℝ InfoGeometry.Lie.SO55MatrixSubalgebra.Mat10 :=
  iso44Subalgebra.map mat10KreinToWittLieEquiv.toLieHom

def parabolicP1SubalgebraWitt : LieSubalgebra ℝ InfoGeometry.Lie.SO55MatrixSubalgebra.Mat10 :=
  parabolicP1Subalgebra.map mat10KreinToWittLieEquiv.toLieHom

theorem iso44SubalgebraSplit_le_parabolicP1Split :
    iso44SubalgebraSplit ≤ parabolicP1SubalgebraSplit :=
  lieSubalgebra_map_mono _ iso44Subalgebra_le_parabolicP1

theorem iso44SubalgebraWitt_le_parabolicP1Witt :
    iso44SubalgebraWitt ≤ parabolicP1SubalgebraWitt :=
  lieSubalgebra_map_mono _ iso44Subalgebra_le_parabolicP1

theorem parabolicP1SubalgebraSplit_le_so55 : parabolicP1SubalgebraSplit ≤ so55SplitLie := by
  rintro _ ⟨X, hX, rfl⟩
  exact mem_so55SplitLie_of_mem_krein (parabolicP1Subalgebra_le_so55 hX)

theorem parabolicP1SubalgebraWitt_le_so55 :
    parabolicP1SubalgebraWitt ≤ InfoGeometry.Lie.SO55MatrixSubalgebra.so55LieSubalgebra := by
  rintro _ ⟨X, hX, rfl⟩
  exact mem_so55Witt_of_mem_krein (parabolicP1Subalgebra_le_so55 hX)

theorem iso44SubalgebraSplit_finrank : Module.finrank ℝ ↥iso44SubalgebraSplit = 36 := by
  rw [iso44SubalgebraSplit, map_finrank_eq, iso44Subalgebra_finrank]

theorem parabolicP1SubalgebraSplit_finrank : Module.finrank ℝ ↥parabolicP1SubalgebraSplit = 37 := by
  rw [parabolicP1SubalgebraSplit, map_finrank_eq, parabolicP1Subalgebra_finrank]

theorem iso44SubalgebraWitt_finrank : Module.finrank ℝ ↥iso44SubalgebraWitt = 36 := by
  rw [iso44SubalgebraWitt, map_finrank_eq, iso44Subalgebra_finrank]

theorem parabolicP1SubalgebraWitt_finrank : Module.finrank ℝ ↥parabolicP1SubalgebraWitt = 37 := by
  rw [parabolicP1SubalgebraWitt, map_finrank_eq, parabolicP1Subalgebra_finrank]

def genDZ : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if (i.val = 0 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 0) then 1 else 0

def wittDZ : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if i.val = 8 ∧ j.val = 8 then 1 else if i.val = 9 ∧ j.val = 9 then -1 else 0

theorem genD_eq_map_genDZ : genD = genDZ.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [genD, genDZ]

theorem P_wittZ_mul_genDZ_mul_P_wittZ_transpose :
    P_wittZ * genDZ * P_wittZᵀ = (2 : ℤ) • wittDZ := by
  decide

/-- Exact alignment of `genD` with the Witt Cartan generator `E_{8,8} - E_{9,9}` under `kreinToWittLieEquiv`. -/
theorem kreinToWitt_genD :
    (kreinToWittLieEquiv ⟨genD, genD_isSO55⟩ : InfoGeometry.Lie.SO55MatrixSubalgebra.Mat10) =
      matUnit 8 8 - matUnit 9 9 := by
  change P_witt * genD * Q_witt = matUnit 8 8 - matUnit 9 9
  have h1 : P_witt * genD * P_wittᵀ = (2 : ℝ) • (wittDZ.map (Int.castRingHom ℝ)) := by
    ext i j
    have hz := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
      P_wittZ_mul_genDZ_mul_P_wittZ_transpose
    dsimp [P_witt]
    rw [genD_eq_map_genDZ]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at hz ⊢
    simpa using hz
  have h2 : wittDZ.map (Int.castRingHom ℝ) = matUnit 8 8 - matUnit 9 9 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [wittDZ, matUnit_apply] <;> norm_num
  rw [Q_witt, mul_smul_comm, h1, h2, smul_smul]
  norm_num

theorem Q_witt_row05_lt8 (k a : Fin 10) (hk : k = 0 ∨ k = 5) (ha : a.val < 8) :
    Q_witt k a = 0 := by
  rcases hk with rfl | rfl <;> fin_cases a <;>
    first
    | (exfalso; dsimp at ha; omega)
    | (dsimp [Q_witt, P_witt, P_wittZ]; norm_num)

theorem P_witt_col05_lt8 (b j : Fin 10) (hj : j = 0 ∨ j = 5) (hb : b.val < 8) :
    P_witt b j = 0 := by
  rcases hj with rfl | rfl <;> fin_cases b <;>
    first
    | (exfalso; dsimp at hb; omega)
    | (dsimp [P_witt, P_wittZ]; norm_num)

/-- Exact alignment between `so44LeviSubalgebra` (in `J55`) and `G2SO44SO55LieInclusionBridge.so44ToSO55`
(on `eta55` / `Witt44IntoWitt55Bridge`): every `so44ToSO55 M` with `IsEtaSkew eta44 M` lies in the
`mat10KreinToWittLieEquiv` image of `so44LeviSubalgebra`. -/
theorem so44ToSO55_mem_kreinToWitt_so44Levi
    (M : InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.Mat8)
    (hM : InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.IsEtaSkew
      InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.eta44 M) :
    InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55 M ∈
      so44LeviSubalgebra.map mat10KreinToWittLieEquiv.toLieHom := by
  have hSO55 : InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55 M ∈
      InfoGeometry.Lie.SO55MatrixSubalgebra.so55LieSubalgebra := by
    rw [InfoGeometry.Lie.SO55MatrixSubalgebra.mem_so55LieSubalgebra,
      InfoGeometry.Lie.SO55MatrixSubalgebra.IsSO55Matrix]
    exact InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.so44ToSO55_preserves_etaSkew M hM
  let Y := (kreinToWittLieEquiv.symm
    ⟨InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55 M, hSO55⟩ :
    Matrix (Fin 10) (Fin 10) ℝ)
  have hYmem : Y ∈ so44LeviSubalgebra := by
    refine ⟨(kreinToWittLieEquiv.symm
      ⟨InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55 M, hSO55⟩).2, ?_⟩
    intro i j hij
    have hYval : Y i j = (Q_witt * InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55 M * P_witt) i j := rfl
    rw [hYval]
    have hsupp : ∀ r c : Fin 10, (8 ≤ r.val ∨ 8 ≤ c.val) →
        InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55 M r c = 0 := by
      intro r c hrc
      dsimp [InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55,
        InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.fin10Equiv]
      rcases hrc with hr | hc
      · have : ¬ r.val < 8 := by omega
        simp [this]
      · have : ¬ c.val < 8 := by omega
        by_cases hr : r.val < 8 <;> simp [hr, this]
    rcases hij with hi | hj
    · have hi05 : i = 0 ∨ i = 5 := by fin_cases i <;> simp_all [S44]
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Matrix.mul_apply]
      have hQb : (∑ a : Fin 10, Q_witt i a *
          InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55 M a b) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : a.val < 8
        · rw [Q_witt_row05_lt8 i a hi05 ha, zero_mul]
        · rw [hsupp a b (Or.inl (by omega)), mul_zero]
      rw [hQb, zero_mul]
    · have hj05 : j = 0 ∨ j = 5 := by fin_cases j <;> simp_all [S44]
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hPb : (InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55 M * P_witt) a j = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : b.val < 8
        · rw [P_witt_col05_lt8 b j hj05 hb, mul_zero]
        · rw [hsupp a b (Or.inr (by omega)), zero_mul]
      rw [hPb, mul_zero]
  refine ⟨Y, hYmem, ?_⟩
  have hApply := kreinToWittLieEquiv.apply_symm_apply
    ⟨InfoGeometry.Lie.G2SO44SO55LieInclusionBridge.so44ToSO55 M, hSO55⟩
  exact congrArg Subtype.val hApply

/-- Direct bridge from `Witt44IntoWitt55Bridge.extWittBlock` into `so44LeviSubalgebra.map`
(inside `SO55MatrixSubalgebra.so55LieSubalgebra` via `witt55ToFin10`). -/
theorem extWittBlock_mem_kreinToWitt_so44Levi
    (M : InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.WittBlockMatrix)
    (hM : InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.IsWittSkew M) :
    Matrix.reindex witt55ToFin10 witt55ToFin10
        (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.toMat10
          (InfoGeometry.Canonical.Witt44IntoWitt55Bridge.extWittBlock M)) ∈
      so44LeviSubalgebra.map mat10KreinToWittLieEquiv.toLieHom := by
  rw [reindex_witt55ToFin10_extWittBlock]
  have hEta : InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.IsEtaSkew
      InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.eta44
      (Matrix.reindex
        InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv.symm
        InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv.symm
        (InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.toMat8 M)) := by
    have hM' : (InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.toMat8 M)ᵀ *
        InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.etaW +
        InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.etaW *
        InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.toMat8 M = 0 := hM
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ
      InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv.symm) hM'
    simp only [map_add, map_mul, map_zero] at he
    have hT : Matrix.reindexAlgEquiv ℝ ℝ
          InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv.symm
          (InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.toMat8 M)ᵀ =
        (Matrix.reindex
          InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv.symm
          InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.fin8Equiv.symm
          (InfoGeometry.Lie.SplitOctonionWittEndomorphismBlockBridge.toMat8 M))ᵀ := by
      ext i j
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    simpa [InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.IsEtaSkew,
      InfoGeometry.Lie.SplitOctonionSO44SO55OrthogonalBridge.eta44,
      Matrix.reindexAlgEquiv, hT] using he
  exact so44ToSO55_mem_kreinToWitt_so44Levi _ hEta

/-! ## Section 6: Noncommutativity Witnesses (OpenGauss Trap T16) -/

theorem so13Lorentz_noncomm_witness :
    M_lorentz 0 1 * M_lorentz 1 2 ≠ M_lorentz 1 2 * M_lorentz 0 1 ∧
      ⁅M_lorentz 0 1, M_lorentz 1 2⁆ ≠ 0 := by
  have hbr : ⁅M_lorentz 0 1, M_lorentz 1 2⁆ = etaMink 1 • M_lorentz 0 2 := by
    rw [M_lorentz_bracket]
    simp
  have hne : ⁅M_lorentz 0 1, M_lorentz 1 2⁆ ≠ 0 := by
    intro h
    rw [hbr] at h
    have h02 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M (iota13 0) (iota13 2)) h
    dsimp [M_lorentz, etaMink, iota13] at h02
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply] at h02
  refine ⟨fun hmul => hne (sub_eq_zero.mpr hmul), hne⟩

theorem so24_noncomm_witness :
    M_lorentz 0 1 * P_mink 1 ≠ P_mink 1 * M_lorentz 0 1 ∧
      ⁅M_lorentz 0 1, P_mink 1⁆ ≠ 0 ∧
      M_lorentz 0 1 ∈ so24Subalgebra ∧ P_mink 1 ∈ so24Subalgebra := by
  have hbr : ⁅M_lorentz 0 1, P_mink 1⁆ = etaMink 1 • P_mink 0 := by
    rw [M_lorentz_bracket_P_mink]
    simp
  have hne : ⁅M_lorentz 0 1, P_mink 1⁆ ≠ 0 := by
    intro h
    rw [hbr] at h
    have h05 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M (iota13 0) 5) h
    dsimp [P_mink, etaMink, iota13] at h05
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply] at h05
  exact ⟨fun hmul => hne (sub_eq_zero.mpr hmul), hne, M_lorentz_mem_so24 0 1, P_mink_mem_so24 1⟩

theorem iso13_noncomm_witness :
    M_lorentz 0 1 * P_mink 1 ≠ P_mink 1 * M_lorentz 0 1 ∧
      ⁅M_lorentz 0 1, P_mink 1⁆ ≠ 0 :=
  ⟨so24_noncomm_witness.1, so24_noncomm_witness.2.1⟩

theorem so13Prime_noncomm_witness :
    j55Unit 2 3 * j55Unit 3 4 ≠ j55Unit 3 4 * j55Unit 2 3 ∧
      ⁅j55Unit 2 3, j55Unit 3 4⁆ ≠ 0 ∧
      j55Unit 2 3 ∈ so13PrimeSubalgebra ∧ j55Unit 3 4 ∈ so13PrimeSubalgebra := by
  have hbr : ⁅j55Unit 2 3, j55Unit 3 4⁆ = j55Unit 2 4 := by
    rw [j55Unit_bracket]
    simp [sign55]
  have hne : ⁅j55Unit 2 3, j55Unit 3 4⁆ ≠ 0 := by
    intro h
    rw [hbr] at h
    have h24 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M 2 4) h
    dsimp [j55Unit, sign55] at h24
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply] at h24
  have hmem (r c : Fin 10) (hr : r ∈ S31) (hc : c ∈ S31) : j55Unit r c ∈ so13PrimeSubalgebra := by
    refine ⟨j55Unit_isSO55 r c, fun i j hij => ?_⟩
    dsimp [j55Unit]
    rcases hij with hi | hj
    · have hri : r ≠ i := fun h => hi (h ▸ hr)
      have hci : c ≠ i := fun h => hi (h ▸ hc)
      simp [Matrix.sub_apply, Matrix.smul_apply, matUnit_apply, hri, hci]
    · have hcj : c ≠ j := fun h => hj (h ▸ hc)
      have hrj : r ≠ j := fun h => hj (h ▸ hr)
      simp [Matrix.sub_apply, Matrix.smul_apply, matUnit_apply, hcj, hrj]
  refine ⟨fun hmul => hne (sub_eq_zero.mpr hmul), hne,
    hmem 2 3 (by decide) (by decide), hmem 3 4 (by decide) (by decide)⟩

theorem parabolicP1_noncomm_witness :
    genD * nilradGen (Sum.inl 0) ≠ nilradGen (Sum.inl 0) * genD ∧
      ⁅genD, nilradGen (Sum.inl 0)⁆ ≠ 0 ∧
      genD ∈ parabolicP1Subalgebra ∧ nilradGen (Sum.inl 0) ∈ parabolicP1Subalgebra := by
  have hbr := bracket_genD_nilradGen (Sum.inl 0)
  have hne : ⁅genD, nilradGen (Sum.inl 0)⁆ ≠ 0 := by
    intro h
    rw [hbr] at h
    have h01 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M 0 1) h
    dsimp [nilradGen, idx44, sig44] at h01
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply] at h01
  refine ⟨fun hmul => hne (sub_eq_zero.mpr hmul), hne,
    left_le_semidirect _ _ _ (right_le_semidirect _ _ _
      (Submodule.subset_span (Set.mem_singleton genD))),
    right_le_semidirect _ _ _ (Submodule.subset_span (Set.mem_range_self (Sum.inl 0)))⟩

theorem so44Levi_noncomm_witness :
    j55Unit 1 2 * j55Unit 2 3 ≠ j55Unit 2 3 * j55Unit 1 2 ∧
      ⁅j55Unit 1 2, j55Unit 2 3⁆ ≠ 0 ∧
      j55Unit 1 2 ∈ so44LeviSubalgebra ∧ j55Unit 2 3 ∈ so44LeviSubalgebra := by
  have hbr : ⁅j55Unit 1 2, j55Unit 2 3⁆ = j55Unit 1 3 := by
    rw [j55Unit_bracket]
    simp [sign55]
  have hne : ⁅j55Unit 1 2, j55Unit 2 3⁆ ≠ 0 := by
    intro h
    rw [hbr] at h
    have h13 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℝ => M 1 3) h
    dsimp [j55Unit, sign55] at h13
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply] at h13
  have hmem (r c : Fin 10) (hr : r ∈ S44) (hc : c ∈ S44) : j55Unit r c ∈ so44LeviSubalgebra := by
    refine ⟨j55Unit_isSO55 r c, fun i j hij => ?_⟩
    dsimp [j55Unit]
    rcases hij with hi | hj
    · have hri : r ≠ i := fun h => hi (h ▸ hr)
      have hci : c ≠ i := fun h => hi (h ▸ hc)
      simp [Matrix.sub_apply, Matrix.smul_apply, matUnit_apply, hri, hci]
    · have hcj : c ≠ j := fun h => hj (h ▸ hc)
      have hrj : r ≠ j := fun h => hj (h ▸ hr)
      simp [Matrix.sub_apply, Matrix.smul_apply, matUnit_apply, hcj, hrj]
  refine ⟨fun hmul => hne (sub_eq_zero.mpr hmul), hne,
    hmem 1 2 (by decide) (by decide), hmem 2 3 (by decide) (by decide)⟩

theorem iso44_noncomm_witness :
    j55Unit 1 2 * j55Unit 2 3 ≠ j55Unit 2 3 * j55Unit 1 2 ∧
      ⁅j55Unit 1 2, j55Unit 2 3⁆ ≠ 0 ∧
      j55Unit 1 2 ∈ iso44Subalgebra ∧ j55Unit 2 3 ∈ iso44Subalgebra :=
  ⟨so44Levi_noncomm_witness.1, so44Levi_noncomm_witness.2.1,
    left_le_semidirect _ _ _ so44Levi_noncomm_witness.2.2.1,
    left_le_semidirect _ _ _ so44Levi_noncomm_witness.2.2.2⟩

end InfoGeometry.Orthogonal.O55RelativisticSubalgebras
