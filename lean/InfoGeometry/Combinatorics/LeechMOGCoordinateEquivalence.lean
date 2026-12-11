/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechConstructionBIdentification

set_option autoImplicit false

/-!
# Finite MOG-to-cyclic Golay coordinate equivalence

This module compares the repository's cyclic encoder in
`ExtendedBinaryGolay.lean` with the independent 24-coordinate MOG `Bmask`
presentation used by CFSG. The copied finite data are from CFSG commit
`69cb972f587a3ecc035e092253167ff2e303c962`, files
`CFSG/Open/MonsterDefs.lean`, `CFSG/Monster/Code/Basis.lean`, and
`CFSG/Monster/Existence/Compat/GolayMap.lean`.

The theorem proved here is only a linear equivalence of the two binary
submodules, via the stated coordinate permutation. The local MOG carrier is
defined as the span of the twelve copied `Bmask` vectors. This module does not
port CFSG's hexacode definition or prove a map of Construction-B integer
carriers or scaled lattices.
-/
namespace InfoGeometry.Combinatorics.LeechLattice.MOG

open InfoGeometry.Combinatorics.ExtendedBinaryGolay

abbrev F₂ := ZMod 2
local notation "Word24" => Fin 24 → F₂

/-- Polynomial-generator presentation copied from CFSG's monster code. -/
def monsterGolayGen (k : Fin 12) (i : Fin 24) : F₂ :=
  if (i : ℕ) = 23 then 1
  else if (k : ℕ) ≤ i ∧ (i : ℕ) - k ∈ ({0, 2, 4, 5, 6, 10, 11} : Finset ℕ) then 1 else 0

def monsterGolayCode : Submodule F₂ Word24 :=
  Submodule.span F₂ (Set.range monsterGolayGen)

def sigmaFun : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 7, 12, 10, 5, 23, 17, 14, 8, 15, 16, 19, 11, 6, 9, 22, 13, 18, 20, 21]

def sigmaInvFun : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 8, 17, 5, 12, 18, 7, 16, 6, 20, 11, 13, 14, 10, 21, 15, 22, 23, 19, 9]

def sigma : Equiv.Perm (Fin 24) where
  toFun := sigmaFun
  invFun := sigmaInvFun
  left_inv := by decide
  right_inv := by decide

def permLin : Word24 ≃ₗ[F₂] Word24 :=
  LinearEquiv.funCongrLeft F₂ F₂ sigma.symm

/-- The MOG `Bmask` basis copied from `CFSG.Monster.Code.Basis`. -/
def mogBmask (i : Fin 12) : ℕ :=
  [0x11111e, 0x1111e1, 0x111e11, 0x11e111, 0x1e1111, 0xe11111,
    0xa6c00c, 0x6ca00a, 0x6ac0c0, 0xc6a0a0, 0xcccc00, 0xaaaa00].getD i 0

def mogB (i : Fin 12) : Word24 :=
  fun j => if (mogBmask i).testBit j then 1 else 0

def mogGolayCode : Submodule F₂ Word24 :=
  Submodule.span F₂ (Set.range mogB)

def coefB (i k : Fin 12) : F₂ :=
  if (k : ℕ) ∈ ([[1, 2], [0, 2], [0, 2, 4, 5, 6], [0, 2, 4, 6, 7, 8],
    [0, 2, 4, 7, 8, 9, 10, 11], [0, 2, 4, 6, 7, 10],
    [2, 3, 4, 5, 6, 7, 9, 10], [1, 5, 6, 8, 10, 11], [6, 8, 10, 11],
    [6, 7, 8, 10], [9, 11], [6, 8, 11]] : List (List ℕ)).getD i [] then 1 else 0

private theorem rootBasis_eq_monsterGen : ∀ i : Fin 12,
    basisWord i = monsterGolayGen i := by
  decide +kernel

theorem rootCode_eq_monsterGolayCode : codeSubmodule = monsterGolayCode := by
  rw [codeSubmodule]
  -- The encoder's image is the span of its twelve message-basis images.
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨m, rfl⟩
    change encode m ∈ monsterGolayCode
    have hb (i : Fin 12) : basisWord i ∈ monsterGolayCode := by
      rw [rootBasis_eq_monsterGen i]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hdecomp : encode m = ∑ i, m i • basisWord i := by
      rw [message_decomp m]
      change encodeLinear (∑ i, m i • basisMessage i) = _
      simp only [map_sum, map_smul]
      simp [basisWord, basisMessage, encodeLinear]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hb i)
  · apply Submodule.span_le.2
    rintro x ⟨i, rfl⟩
    rw [← rootBasis_eq_monsterGen i]
    exact ⟨basisMessage i, rfl⟩

theorem permLin_mogB_formula : ∀ i : Fin 12,
    permLin (mogB i) = ∑ k, coefB i k • monsterGolayGen k := by
  decide +kernel

/-- Inverse images of every polynomial generator have explicit coordinates in
the independent MOG Bmask basis. -/
def coefInv (k i : Fin 12) : F₂ :=
  if (i : ℕ) ∈ ([[0, 1, 2, 4, 7, 8, 9, 10], [2, 4, 7, 8, 9, 10],
    [0, 2, 4, 7, 8, 9, 10], [0, 1, 4, 6, 7, 8, 11], [1, 3, 8, 9, 11],
    [2, 4, 9, 10], [3, 4, 8, 10, 11], [4, 5, 8, 9, 10, 11],
    [3, 5, 8, 11], [4, 5, 11], [8, 11], [4, 5, 10, 11]] : List (List ℕ)).getD k [] then 1 else 0

theorem permLin_symm_monsterGen_formula : ∀ k : Fin 12,
    permLin.symm (monsterGolayGen k) = ∑ i, coefInv k i • mogB i := by
  decide +kernel

/-- The coordinate permutation sends the independently specified MOG span
onto the polynomial-generator span.  This is a span-level statement, not just
the two basis-coordinate calculations above. -/
theorem permLin_map_mogGolayCode :
    mogGolayCode.map permLin.toLinearMap = monsterGolayCode := by
  apply le_antisymm
  · rw [mogGolayCode, Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro x ⟨y, hy, rfl⟩
    rcases hy with ⟨i, rfl⟩
    change permLin (mogB i) ∈ monsterGolayCode
    rw [permLin_mogB_formula i]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [monsterGolayCode]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨permLin.symm (monsterGolayGen k), ?_, by simp⟩
    rw [permLin_symm_monsterGen_formula k]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Explicit linear equivalence from the independent MOG Bmask code to the
root cyclic code.  The permutation direction is the CFSG MOG-to-polynomial
map; the equality `rootCode_eq_monsterGolayCode` identifies the target with
the existing root carrier. -/
noncomputable def mogCodeEquivRootCode :
    mogGolayCode ≃ₗ[F₂] codeSubmodule := by
  have hi : Function.Injective permLin.toLinearMap := permLin.injective
  let e := Submodule.equivMapOfInjective permLin.toLinearMap hi mogGolayCode
  rw [permLin_map_mogGolayCode, ← rootCode_eq_monsterGolayCode] at e
  exact e

end InfoGeometry.Combinatorics.LeechLattice.MOG
