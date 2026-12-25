/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
import InfoGeometry.Lie.Pin55NondegenerateKreinBridge
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Relativistic and Conformal Lie Algebra Isomorphisms in $\mathfrak{so}(5,5)$ and $\mathfrak{spin}(5,5)$

This module constructs explicit Lie algebra isomorphisms (`≃ₗ⁅ℝ⁆`) and embeddings (`→ₗ⁅ℝ⁆`)
inside `so55KreinLieSubalgebra` and `BivectorLie Q55` (bridged to `O55RelativisticSubalgebras`
and `FiveGradedSuperalgebraFamilies`):

1. **Conformal–Poincaré–Lorentz Chain**:
   - `su22EquivSo24 : su22Lie ≃ₗ⁅ℝ⁆ so24Subalgebra` (`finrank = 15`),
   - `iso13InSpinLie ≤ so24InSpinLie ≤ BivectorLie Q55` (`finrank = 10 = 6 + 4`),
   - `sl2cEquivSo13Lorentz : sl2CLie ≃ₗ⁅ℝ⁆ so13LorentzSubalgebra` (`finrank = 6`).
2. **AdS₄ / Siegel Symplectic & Super-Poincaré Sector**:
   - `sp4EquivSo32 : LieAlgebra.Symplectic.sp (Fin 2) ℝ ≃ₗ⁅ℝ⁆ so32Subalgebra` (`finrank = 10`),
   - Explicit embedding of `sp(4,ℝ)` into `FiveGradedSuperalgebraFamilies.osp14Submodule`
     and bridge to the `{0, +1, +2}` super-Poincaré sector.
3. **Split `(3,3)` vs de Sitter `(4,1)` Distinction**:
   - `sl4EquivSo33 : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ ≃ₗ⁅ℝ⁆ so33Subalgebra` (`finrank = 15`)
     via the exterior Plücker wedge representation on `Λ² ℝ⁴`,
   - `so41Subalgebra ≤ so55KreinLieSubalgebra` (`finrank = 10`),
   - Non-isomorphism `IsEmpty (so33Subalgebra ≃ₗ⁅ℝ⁆ so41Subalgebra)` (dimension `15 ≠ 10`) and
     `IsEmpty (so32Subalgebra ≃ₗ⁅ℝ⁆ so41Subalgebra)` (Killing form negative-definite signature
     `4` vs `6` via `LieAlgebra.killingForm ℝ`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Orthogonal.O55RelativisticSpinCliffordBridge

open scoped BigOperators Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
open InfoGeometry.Canonical.SouriauLipschitzKosmannBKM
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ## Section 1: Relativistic Chain inside `BivectorLie Q55` -/

/-- `so(2,4) ⊂ BivectorLie Q55` (`finrank = 15`). -/
def so24InSpinLie : LieSubalgebra ℝ (BivectorLie Q55) :=
  (so24Subalgebra.comap so55KreinLieSubalgebra.incl).map spinLieEquivKrein.symm.toLieHom

/-- `iso(1,3) ⊂ BivectorLie Q55` (`finrank = 10`). -/
def iso13InSpinLie : LieSubalgebra ℝ (BivectorLie Q55) :=
  (iso13Subalgebra.comap so55KreinLieSubalgebra.incl).map spinLieEquivKrein.symm.toLieHom

/-- `so(1,3) ⊂ BivectorLie Q55` (`finrank = 6`). -/
def so13InSpinLie : LieSubalgebra ℝ (BivectorLie Q55) :=
  (so13LorentzSubalgebra.comap so55KreinLieSubalgebra.incl).map spinLieEquivKrein.symm.toLieHom

theorem so13InSpinLie_le_iso13InSpinLie : so13InSpinLie ≤ iso13InSpinLie := by
  rintro B ⟨X, hX, rfl⟩
  exact ⟨X, left_le_semidirect _ _ lorentz_bracket_trans_mem hX, rfl⟩

theorem iso13InSpinLie_le_so24InSpinLie : iso13InSpinLie ≤ so24InSpinLie := by
  rintro B ⟨X, hX, rfl⟩
  exact ⟨X, iso13Subalgebra_le_so24 hX, rfl⟩

private lemma finrank_comap_incl {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {K₁ K₂ : LieSubalgebra ℝ L} (h : K₁ ≤ K₂) :
    Module.finrank ℝ ↥(K₁.comap K₂.incl) = Module.finrank ℝ ↥K₁ := by
  have e : K₁ ≃ₗ[ℝ] ↥(K₁.comap K₂.incl) :=
    { toFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.symm

theorem finrank_so24InSpinLie : Module.finrank ℝ so24InSpinLie = 15 := by
  rw [so24InSpinLie, map_finrank_eq, finrank_comap_incl so24Subalgebra_le_so55, so24_finrank]

theorem finrank_iso13InSpinLie : Module.finrank ℝ iso13InSpinLie = 10 := by
  rw [iso13InSpinLie, map_finrank_eq,
    finrank_comap_incl (iso13Subalgebra_le_so24.trans so24Subalgebra_le_so55),
    iso13Subalgebra_finrank]

theorem finrank_so13InSpinLie : Module.finrank ℝ so13InSpinLie = 6 := by
  rw [so13InSpinLie, map_finrank_eq,
    finrank_comap_incl (so13LorentzSubalgebra_le_so24.trans so24Subalgebra_le_so55),
    so13LorentzSubalgebra_finrank]

/-! ## Section 2: `sl(2,ℂ) ≃ₗ⁅ℝ⁆ so(1,3)` (`finrank = 6`) -/

/-- `sl(2,ℂ)` viewed as a real Lie subalgebra of `Matrix (Fin 2) (Fin 2) ℂ`. -/
def sl2CLie : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := { A | Matrix.trace A = 0 }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change Matrix.trace (A + B) = 0
    rw [Matrix.trace_add, hA, hB, add_zero]
  smul_mem' r {A} hA := by
    change Matrix.trace (r • A) = 0
    have htr : Matrix.trace (r • A) = (r : ℂ) * Matrix.trace A := by
      simp [Matrix.trace, Complex.real_smul, ← Finset.mul_sum]
    have hA' : Matrix.trace A = 0 := hA
    rw [htr, hA', mul_zero]
  lie_mem' {A B} _ _ := by
    change Matrix.trace (A * B - B * A) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

/-- Coordinate basis of `sl(2,ℂ)` over `ℝ` (`finrank = 6`). -/
def sl2CBasis : Fin 6 → sl2CLie
  | 0 => ⟨!![1, 0; 0, -1], by change Matrix.trace _ = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  | 1 => ⟨!![Complex.I, 0; 0, -Complex.I], by change Matrix.trace _ = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  | 2 => ⟨!![0, 1; 0, 0], by change Matrix.trace _ = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  | 3 => ⟨!![0, Complex.I; 0, 0], by change Matrix.trace _ = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  | 4 => ⟨!![0, 0; 1, 0], by change Matrix.trace _ = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩
  | 5 => ⟨!![0, 0; Complex.I, 0], by change Matrix.trace _ = 0; simp [Matrix.trace, Fin.sum_univ_two]⟩

def sl2CCoordEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] sl2CLie where
  toFun c := ∑ i : Fin 6, c i • sl2CBasis i
  invFun A := ![ (A.1 0 0).re, (A.1 0 0).im,
                 (A.1 0 1).re, (A.1 0 1).im,
                 (A.1 1 0).re, (A.1 1 0).im ]
  left_inv c := by
    ext k
    fin_cases k <;>
      simp [sl2CBasis, Fin.sum_univ_six, Complex.real_smul]
  right_inv A := by
    apply Subtype.ext
    have htr0 : Matrix.trace A.1 = 0 := A.2
    have htr : A.1 0 0 + A.1 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using htr0
    have h11 : A.1 1 1 = -A.1 0 0 := eq_neg_of_add_eq_zero_right htr
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [sl2CBasis, Fin.sum_univ_six, Complex.real_smul, h11]
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]; rfl

theorem finrank_sl2CLie : Module.finrank ℝ sl2CLie = 6 := by
  rw [← sl2CCoordEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Pauli map from Minkowski vectors `(Fin 1 ⊕ Fin 3) → ℝ` to `2 × 2` Hermitian matrices. -/
def hermitianPauli (v : Fin 1 ⊕ Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ ((v (Sum.inl 0) + v (Sum.inr 2) : ℝ) : ℂ),
      ((v (Sum.inr 0) : ℝ) : ℂ) - Complex.I * ((v (Sum.inr 1) : ℝ) : ℂ);
      ((v (Sum.inr 0) : ℝ) : ℂ) + Complex.I * ((v (Sum.inr 1) : ℝ) : ℂ),
      ((v (Sum.inl 0) - v (Sum.inr 2) : ℝ) : ℂ) ]

/-- Inverse extraction of Minkowski coordinates from a `2 × 2` complex matrix. -/
def extractMinkowski (H : Matrix (Fin 2) (Fin 2) ℂ) : Fin 1 ⊕ Fin 3 → ℝ
  | Sum.inl _ => (1 / 2 : ℝ) * (H 0 0 + H 1 1).re
  | Sum.inr 0 => (1 / 2 : ℝ) * (H 0 1 + H 1 0).re
  | Sum.inr 1 => (1 / 2 : ℝ) * (H 1 0 - H 0 1).im
  | Sum.inr 2 => (1 / 2 : ℝ) * (H 0 0 - H 1 1).re

lemma extractMinkowski_hermitianPauli (v : Fin 1 ⊕ Fin 3 → ℝ) :
    extractMinkowski (hermitianPauli v) = v := by
  ext i
  rcases i with i | i <;> fin_cases i <;>
    simp [extractMinkowski, hermitianPauli] <;> ring

lemma hermitianPauli_extractMinkowski_of_hermitian {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : Hᴴ = H) : hermitianPauli (extractMinkowski H) = H := by
  have h00 : (H 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h11 : (H 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp [Matrix.conjTranspose_apply] at this; linarith
  have h01 : H 0 1 = starRingEnd ℂ (H 1 0) := by
    have h10 := congrArg (starRingEnd ℂ) (congrFun (congrFun hH 1) 0)
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h10
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hermitianPauli, extractMinkowski, h00, h11, h01] <;> ring

lemma hermitianPauli_hermitian (v : Fin 1 ⊕ Fin 3 → ℝ) :
    (hermitianPauli v)ᴴ = hermitianPauli v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hermitianPauli, Matrix.conjTranspose_apply, sub_eq_add_neg]

/-- Infinitesimal `sl(2,ℂ)` action on Minkowski vectors `v ↦ extractMinkowski (A H + H Aᴴ)`. -/
def sl2cVecAction (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 1 ⊕ Fin 3 → ℝ) :
    Fin 1 ⊕ Fin 3 → ℝ :=
  extractMinkowski (A * hermitianPauli v + hermitianPauli v * Aᴴ)

lemma sl2cAction_hermitian (A : Matrix (Fin 2) (Fin 2) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : Hᴴ = H) : (A * H + H * Aᴴ)ᴴ = A * H + H * Aᴴ := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hH, Matrix.conjTranspose_conjTranspose, add_comm]

lemma hermitianPauli_sl2cVecAction (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 1 ⊕ Fin 3 → ℝ) :
    hermitianPauli (sl2cVecAction A v) = A * hermitianPauli v + hermitianPauli v * Aᴴ :=
  hermitianPauli_extractMinkowski_of_hermitian
    (sl2cAction_hermitian A (hermitianPauli v) (hermitianPauli_hermitian v))

/-- Matrix of `sl2cVecAction A` in the standard basis of `Fin 1 ⊕ Fin 3 → ℝ`. -/
def sl2cMat (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
  fun i j => sl2cVecAction A (Pi.single j 1) i

lemma sl2cMat_mulVec (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 1 ⊕ Fin 3 → ℝ) :
    sl2cMat A *ᵥ v = sl2cVecAction A v := by
  ext i
  have hv : v = ∑ j : Fin 1 ⊕ Fin 3, v j • (Pi.single j (1 : ℝ)) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ u w, sl2cVecAction A (u + w) = sl2cVecAction A u + sl2cVecAction A w := fun u w => by
    ext k
    have hp : hermitianPauli (u + w) = hermitianPauli u + hermitianPauli w := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [hermitianPauli] <;> ring
    rcases k with k | k <;> fin_cases k <;>
      simp [sl2cVecAction, extractMinkowski, hp, mul_add, add_mul] <;> ring
  have hsm : ∀ r : ℝ, ∀ u, sl2cVecAction A (r • u) = r • sl2cVecAction A u := fun r u => by
    ext k
    have hp : hermitianPauli (r • u) = (r : ℂ) • hermitianPauli u := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [hermitianPauli] <;> ring
    rcases k with k | k <;> fin_cases k <;>
      simp [sl2cVecAction, extractMinkowski, hp] <;> ring
  conv_rhs => rw [hv]
  have hsum : ∀ s : Finset (Fin 1 ⊕ Fin 3), ∀ f : Fin 1 ⊕ Fin 3 → (Fin 1 ⊕ Fin 3 → ℝ),
      sl2cVecAction A (∑ j ∈ s, f j) = ∑ j ∈ s, sl2cVecAction A (f j) := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty =>
      have hp0 : hermitianPauli (0 : Fin 1 ⊕ Fin 3 → ℝ) = 0 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [hermitianPauli]
      ext k
      rw [Finset.sum_empty, sl2cVecAction, hp0, mul_zero, zero_mul, add_zero]
      rcases k with k | k <;> fin_cases k <;> simp [extractMinkowski]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, hlin, ih]
  rw [hsum]
  simp only [Finset.sum_apply, hsm, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sl2cMat, mul_comm]

lemma sl2cMat_mem_so13 {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ sl2CLie) :
    sl2cMat A ∈ so13AbstractLie := by
  rw [so13AbstractLie, mem_skewAdjoint_iff_add_eq_zero]
  have htr0 : Matrix.trace A = 0 := hA
  have htr : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right
    (by simpa [Matrix.trace, Fin.sum_univ_two] using htr0)
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      eta13Mat, Matrix.fromBlocks, sl2cMat, sl2cVecAction, extractMinkowski, hermitianPauli,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_three,
      Fin.sum_univ_two, htr, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, Complex.star_def] <;>
    simp <;> ring

/-- Explicit Lie algebra isomorphism `sl(2,ℂ) ≃ₗ⁅ℝ⁆ so(1,3)` (`so13AbstractLie`). -/
def sl2cToSo13 : sl2CLie →ₗ⁅ℝ⁆ so13AbstractLie where
  toFun A := ⟨sl2cMat A.1, sl2cMat_mem_so13 A.2⟩
  map_add' A B := by
    apply Subtype.ext; ext i j
    have hadd : ∀ H₁ H₂, extractMinkowski (H₁ + H₂) = extractMinkowski H₁ + extractMinkowski H₂ := by
      intro H₁ H₂; ext k; rcases k with k | k <;> fin_cases k <;> simp [extractMinkowski] <;> ring
    have h : (A.1 + B.1) * hermitianPauli (Pi.single j 1) +
        hermitianPauli (Pi.single j 1) * (A.1 + B.1)ᴴ =
        (A.1 * hermitianPauli (Pi.single j 1) + hermitianPauli (Pi.single j 1) * A.1ᴴ) +
        (B.1 * hermitianPauli (Pi.single j 1) + hermitianPauli (Pi.single j 1) * B.1ᴴ) := by
      rw [Matrix.conjTranspose_add, add_mul, mul_add]; abel
    have hcoe : (A + B).1 = A.1 + B.1 := rfl
    dsimp only [sl2cMat, sl2cVecAction]
    rw [hcoe]
    change extractMinkowski _ i = extractMinkowski _ i + extractMinkowski _ i
    rw [h, hadd]; rfl
  map_smul' r A := by
    apply Subtype.ext; ext i j
    have hr : (r • A.1) = (r : ℂ) • A.1 := by
      ext a b; simp [Matrix.smul_apply, Complex.real_smul]
    have hsm : ∀ (c : ℝ) H, extractMinkowski ((c : ℂ) • H) = c • extractMinkowski H := by
      intro c H; ext k; rcases k with k | k <;> fin_cases k <;>
        simp [extractMinkowski, Matrix.smul_apply] <;> ring
    have h : (r • A.1) * hermitianPauli (Pi.single j 1) +
        hermitianPauli (Pi.single j 1) * (r • A.1)ᴴ =
        (r : ℂ) • (A.1 * hermitianPauli (Pi.single j 1) + hermitianPauli (Pi.single j 1) * A.1ᴴ) := by
      rw [hr, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, sl2cMat]
    change extractMinkowski _ i = r • extractMinkowski _ i
    rw [h, hsm]; rfl
  map_lie' {A B} := by
    apply Subtype.ext
    ext i j
    have hvec : sl2cVecAction (A.1 * B.1 - B.1 * A.1) (Pi.single j 1) =
        sl2cVecAction A.1 (sl2cVecAction B.1 (Pi.single j 1)) -
        sl2cVecAction B.1 (sl2cVecAction A.1 (Pi.single j 1)) := by
      have hsub : ∀ H₁ H₂, extractMinkowski (H₁ - H₂) = extractMinkowski H₁ - extractMinkowski H₂ := by
        intro H₁ H₂; ext k; rcases k with k | k <;> fin_cases k <;> simp [extractMinkowski] <;> ring
      change extractMinkowski ((A.1 * B.1 - B.1 * A.1) * hermitianPauli (Pi.single j 1) +
          hermitianPauli (Pi.single j 1) * (A.1 * B.1 - B.1 * A.1)ᴴ) =
        extractMinkowski (A.1 * hermitianPauli (sl2cVecAction B.1 (Pi.single j 1)) +
          hermitianPauli (sl2cVecAction B.1 (Pi.single j 1)) * A.1ᴴ) -
        extractMinkowski (B.1 * hermitianPauli (sl2cVecAction A.1 (Pi.single j 1)) +
          hermitianPauli (sl2cVecAction A.1 (Pi.single j 1)) * B.1ᴴ)
      rw [← hsub]
      congr 1
      rw [hermitianPauli_sl2cVecAction, hermitianPauli_sl2cVecAction,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      noncomm_ring
    have hpt := congrFun hvec i
    change sl2cMat (A.1 * B.1 - B.1 * A.1) i j =
      (sl2cMat A.1 * sl2cMat B.1 - sl2cMat B.1 * sl2cMat A.1) i j
    rw [sl2cMat, hpt, Pi.sub_apply]
    simp_rw [← sl2cMat_mulVec]
    rw [Matrix.mulVec_single, Matrix.mulVec_single, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, MulOpposite.op_one, one_smul, Matrix.mulVec, dotProduct,
      Matrix.col_apply, Matrix.sub_apply, Matrix.mul_apply, sl2cMat]

theorem sl2cToSo13_injective : Function.Injective sl2cToSo13 := by
  intro A B h
  rw [← sub_eq_zero, ← map_sub] at h
  set D := A - B
  have htr0 : Matrix.trace D.1 = 0 := D.2
  have htr : D.1 1 1 = -D.1 0 0 := eq_neg_of_add_eq_zero_right
    (by simpa [Matrix.trace, Fin.sum_univ_two] using htr0)
  have hmat : sl2cMat D.1 = 0 := congrArg Subtype.val h
  have h01 := congrFun (congrFun hmat (Sum.inl 0)) (Sum.inr 0)
  have h02 := congrFun (congrFun hmat (Sum.inl 0)) (Sum.inr 1)
  have h03 := congrFun (congrFun hmat (Sum.inl 0)) (Sum.inr 2)
  have h10 := congrFun (congrFun hmat (Sum.inr 0)) (Sum.inl 0)
  have h12 := congrFun (congrFun hmat (Sum.inr 0)) (Sum.inr 1)
  have h13 := congrFun (congrFun hmat (Sum.inr 0)) (Sum.inr 2)
  have h20 := congrFun (congrFun hmat (Sum.inr 1)) (Sum.inl 0)
  have h23 := congrFun (congrFun hmat (Sum.inr 1)) (Sum.inr 2)
  simp [sl2cMat, sl2cVecAction, extractMinkowski, hermitianPauli, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Complex.mul_re,
    Complex.I_re, Complex.I_im, Fin.sum_univ_two, htr] at h01 h02 h03 h10 h12 h13 h20 h23
  have hD00 : D.1 0 0 = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
  have hD01 : D.1 0 1 = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
  have hD10 : D.1 1 0 = 0 := Complex.ext (by simp; linarith) (by simp; linarith)
  have hD0 : D = 0 := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [hD00, hD01, hD10, htr]
  exact sub_eq_zero.mp hD0

/-- Lie algebra isomorphism `sl2CLie ≃ₗ⁅ℝ⁆ so13AbstractLie`. -/
def sl2cEquivSo13 : sl2CLie ≃ₗ⁅ℝ⁆ so13AbstractLie :=
  have hfin : Module.finrank ℝ sl2CLie = Module.finrank ℝ so13AbstractLie := by
    rw [finrank_sl2CLie, so13EquivSo13Prime.toLinearEquiv.finrank_eq, so13Prime_finrank]
  LieEquiv.ofBijective sl2cToSo13
    ⟨sl2cToSo13_injective,
     (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
       (f := sl2cToSo13.toLinearMap) hfin).mp sl2cToSo13_injective⟩

/-- Equivalence aligning `S13 = {1, 7, 8, 9}` with `Fin 1 ⊕ Fin 3` for `so13LorentzSubalgebra`. -/
private def lorS13Split : (Fin 1 ⊕ Fin 3) ⊕ Fin 6 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr 0) => 7
    | Sum.inl (Sum.inr 1) => 8
    | Sum.inl (Sum.inr 2) => 9
    | Sum.inr 0 => 0
    | Sum.inr 1 => 2
    | Sum.inr 2 => 3
    | Sum.inr 3 => 4
    | Sum.inr 4 => 5
    | Sum.inr 5 => 6
  invFun k := match k with
    | 0 => Sum.inr 0
    | 1 => Sum.inl (Sum.inl 0)
    | 2 => Sum.inr 1
    | 3 => Sum.inr 2
    | 4 => Sum.inr 3
    | 5 => Sum.inr 4
    | 6 => Sum.inr 5
    | 7 => Sum.inl (Sum.inr 0)
    | 8 => Sum.inl (Sum.inr 1)
    | 9 => Sum.inl (Sum.inr 2)
  left_inv s := by
    rcases s with (a | a) | b
    · fin_cases a; rfl
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma sign55_lorS13 (a : Fin 1 ⊕ Fin 3) :
    sign55 (lorS13Split (Sum.inl a)) = match a with | Sum.inl _ => 1 | Sum.inr _ => -1 := by
  rcases a with a | a <;> fin_cases a <;> simp [sign55, lorS13Split]

private lemma reindex_fromBlocks_add {α β γ : Type*} (e : α ⊕ β ≃ γ) (X Y : Matrix α α ℝ) :
    Matrix.reindex e e (Matrix.fromBlocks (X + Y) 0 0 0) =
      Matrix.reindex e e (Matrix.fromBlocks X 0 0 0) +
      Matrix.reindex e e (Matrix.fromBlocks Y 0 0 0) := by
  ext i j
  rcases hi : e.symm i with a | a <;> rcases hj : e.symm j with b | b <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private lemma reindex_fromBlocks_smul {α β γ : Type*} (e : α ⊕ β ≃ γ) (r : ℝ) (X : Matrix α α ℝ) :
    Matrix.reindex e e (Matrix.fromBlocks (r • X) 0 0 0) =
      r • Matrix.reindex e e (Matrix.fromBlocks X 0 0 0) := by
  ext i j
  rcases hi : e.symm i with a | a <;> rcases hj : e.symm j with b | b <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private lemma reindex_fromBlocks_sub {α β γ : Type*} (e : α ⊕ β ≃ γ) (X Y : Matrix α α ℝ) :
    Matrix.reindex e e (Matrix.fromBlocks (X - Y) 0 0 0) =
      Matrix.reindex e e (Matrix.fromBlocks X 0 0 0) -
      Matrix.reindex e e (Matrix.fromBlocks Y 0 0 0) := by
  ext i j
  rcases hi : e.symm i with a | a <;> rcases hj : e.symm j with b | b <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

private lemma reindex_fromBlocks_mul {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (e : α ⊕ β ≃ γ) (X Y : Matrix α α ℝ) :
    Matrix.reindex e e (Matrix.fromBlocks (X * Y) 0 0 0) =
      Matrix.reindex e e (Matrix.fromBlocks X 0 0 0) *
      Matrix.reindex e e (Matrix.fromBlocks Y 0 0 0) := by
  change Matrix.reindexAlgEquiv ℝ ℝ e (Matrix.fromBlocks (X * Y) 0 0 0) =
    Matrix.reindexAlgEquiv ℝ ℝ e (Matrix.fromBlocks X 0 0 0) *
    Matrix.reindexAlgEquiv ℝ ℝ e (Matrix.fromBlocks Y 0 0 0)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]

private lemma eta13Mat_entry (a b : Fin 1 ⊕ Fin 3) :
    eta13Mat a b = if a = b then (match a with | Sum.inl _ => 1 | Sum.inr _ => -1) else 0 := by
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [eta13Mat, Matrix.fromBlocks]

private lemma eta13Mat_skew_iff (M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :
    Mᵀ * eta13Mat + eta13Mat * M = 0 ↔
      ∀ a b : Fin 1 ⊕ Fin 3,
        M b a * sign55 (lorS13Split (Sum.inl b)) +
          sign55 (lorS13Split (Sum.inl a)) * M a b = 0 := by
  have hsum : ∀ a b : Fin 1 ⊕ Fin 3,
      (Mᵀ * eta13Mat + eta13Mat * M) a b =
        M b a * sign55 (lorS13Split (Sum.inl b)) +
          sign55 (lorS13Split (Sum.inl a)) * M a b := by
    intro a b
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    have s1 : (∑ k, Mᵀ a k * eta13Mat k b) = M b a * sign55 (lorS13Split (Sum.inl b)) := by
      rw [Finset.sum_eq_single b]
      · simp [eta13Mat_entry, sign55_lorS13, Matrix.transpose_apply]
      · intro k _ hkb; simp [eta13Mat_entry, hkb]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    have s2 : (∑ k, eta13Mat a k * M k b) = sign55 (lorS13Split (Sum.inl a)) * M a b := by
      rw [Finset.sum_eq_single a]
      · simp [eta13Mat_entry, sign55_lorS13]
      · intro k _ hka; simp [eta13Mat_entry, hka.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    rw [s1, s2]
  constructor
  · intro h a b; rw [← hsum a b, h]; rfl
  · intro h; ext a b; rw [hsum a b, h a b]; rfl

/-- Lie algebra isomorphism `so13AbstractLie ≃ₗ⁅ℝ⁆ so13LorentzSubalgebra`. -/
def so13EquivSo13Lorentz : so13AbstractLie ≃ₗ⁅ℝ⁆ so13LorentzSubalgebra where
  toFun A := ⟨Matrix.reindex lorS13Split lorS13Split (Matrix.fromBlocks A.1 0 0 0), by
    have hSkew := (eta13Mat_skew_iff A.1).mp ((mem_skewAdjoint_iff_add_eq_zero _ _).mp A.2)
    refine ⟨(isSO55KreinMatrix_iff_entry _).mpr fun i j => ?_, ?_⟩
    · rcases hi : lorS13Split.symm i with a | a <;> rcases hj : lorS13Split.symm j with b | b
      · have hi' : i = lorS13Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
        have hj' : j = lorS13Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
        subst hi' hj'
        simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁] using
          hSkew a b
      · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
          (Equiv.symm_apply_eq _).mp hj]
      · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
          (Equiv.symm_apply_eq _).mp hj]
      · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
          (Equiv.symm_apply_eq _).mp hj]
    · intro i j hij
      rcases hi : lorS13Split.symm i with a | a <;> rcases hj : lorS13Split.symm j with b | b
      · have hi' : i = lorS13Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
        have hj' : j = lorS13Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
        subst hi' hj'
        exfalso
        rcases hij with h1 | h2
        · rcases a with a | a <;> fin_cases a <;> exact h1 (by simp [lorS13Split, S13])
        · rcases b with b | b <;> fin_cases b <;> exact h2 (by simp [lorS13Split, S13])
      · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
          (Equiv.symm_apply_eq _).mp hj]
      · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
          (Equiv.symm_apply_eq _).mp hj]
      · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
          (Equiv.symm_apply_eq _).mp hj]⟩
  invFun B := ⟨Matrix.of (fun a b => B.1 (lorS13Split (Sum.inl a)) (lorS13Split (Sum.inl b))), by
    rw [so13AbstractLie, mem_skewAdjoint_iff_add_eq_zero, eta13Mat_skew_iff]
    have hB := (isSO55KreinMatrix_iff_entry _).mp B.2.1
    intro a b
    simpa [Matrix.of_apply] using hB (lorS13Split (Sum.inl a)) (lorS13Split (Sum.inl b))⟩
  left_inv A := by
    apply Subtype.ext; ext a b
    simp [Matrix.reindex_apply, Matrix.fromBlocks]
  right_inv B := by
    apply Subtype.ext; ext i j
    rcases hi : lorS13Split.symm i with a | a <;> rcases hj : lorS13Split.symm j with b | b
    · have hi' : i = lorS13Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = lorS13Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp [Matrix.reindex_apply, Matrix.fromBlocks]
    · have hj' : j = lorS13Split (Sum.inr b) := (Equiv.symm_apply_eq _).mp hj
      subst hj'
      have hnot : lorS13Split (Sum.inr b) ∉ S13 := by fin_cases b <;> simp [lorS13Split, S13]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₁₂]
      exact (B.2.2 i _ (Or.inr hnot)).symm
    · have hi' : i = lorS13Split (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      have hnot : lorS13Split (Sum.inr a) ∉ S13 := by fin_cases a <;> simp [lorS13Split, S13]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₂₁]
      exact (B.2.2 _ j (Or.inl hnot)).symm
    · have hi' : i = lorS13Split (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      have hnot : lorS13Split (Sum.inr a) ∉ S13 := by fin_cases a <;> simp [lorS13Split, S13]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hi, hj, Matrix.fromBlocks_apply₂₂]
      exact (B.2.2 _ j (Or.inl hnot)).symm
  map_add' A₁ A₂ := Subtype.ext (reindex_fromBlocks_add lorS13Split A₁.1 A₂.1)
  map_smul' c A := Subtype.ext (reindex_fromBlocks_smul lorS13Split c A.1)
  map_lie' {A₁ A₂} := by
    apply Subtype.ext
    change Matrix.reindex lorS13Split lorS13Split (Matrix.fromBlocks (A₁.1 * A₂.1 - A₂.1 * A₁.1) 0 0 0) = _
    rw [reindex_fromBlocks_sub, reindex_fromBlocks_mul, reindex_fromBlocks_mul]
    rfl

/-- Explicit Lie algebra isomorphism `sl(2,ℂ) ≃ₗ⁅ℝ⁆ so(1,3)` inside `so24Subalgebra ⊂ so(5,5)`. -/
def sl2cEquivSo13Lorentz : sl2CLie ≃ₗ⁅ℝ⁆ so13LorentzSubalgebra :=
  sl2cEquivSo13.trans so13EquivSo13Lorentz

/-! ## Section 3: `su(2,2) ≃ₗ⁅ℝ⁆ so(4,2)` (`finrank = 15`) -/

/-- Indefinite Hermitian metric `diag(1, 1, -1, -1)` on `ℂ² ⊕ ℂ²`. -/
def H22 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- The real Lie algebra `su(2,2)` (`finrank = 15`). -/
def su22Lie : LieSubalgebra ℝ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) where
  carrier := { A | Aᴴ * H22 + H22 * A = 0 ∧ Matrix.trace A = 0 }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {A B} hA hB := ⟨by
    rw [Matrix.conjTranspose_add, add_mul, mul_add]
    calc (Aᴴ * H22 + Bᴴ * H22) + (H22 * A + H22 * B)
        = (Aᴴ * H22 + H22 * A) + (Bᴴ * H22 + H22 * B) := by abel
      _ = 0 := by rw [hA.1, hB.1, add_zero],
    by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' r {A} hA := ⟨by
    change (r • A)ᴴ * H22 + H22 * (r • A) = 0
    have hr : (r • A) = (r : ℂ) • A := by
      ext a b; simp [Matrix.smul_apply, Complex.real_smul]
    rw [hr, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA.1, smul_zero],
    by
    change Matrix.trace (r • A) = 0
    have htr : Matrix.trace (r • A) = (r : ℂ) * Matrix.trace A := by
      simp [Matrix.trace, Complex.real_smul, ← Finset.mul_sum]
    have hA2 : Matrix.trace A = 0 := hA.2
    rw [htr, hA2, mul_zero]⟩
  lie_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · change (A * B - B * A)ᴴ * H22 + H22 * (A * B - B * A) = 0
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        sub_mul, mul_sub]
      have hA' : Aᴴ * H22 = -(H22 * A) := eq_neg_of_add_eq_zero_left hA.1
      have hB' : Bᴴ * H22 = -(H22 * B) := eq_neg_of_add_eq_zero_left hB.1
      calc
        Bᴴ * Aᴴ * H22 - Aᴴ * Bᴴ * H22 + (H22 * (A * B) - H22 * (B * A))
            = Bᴴ * (Aᴴ * H22) - Aᴴ * (Bᴴ * H22) + H22 * A * B - H22 * B * A := by noncomm_ring
        _ = Bᴴ * (-(H22 * A)) - Aᴴ * (-(H22 * B)) + H22 * A * B - H22 * B * A := by rw [hA', hB']
        _ = -(Bᴴ * H22) * A + (Aᴴ * H22) * B + H22 * A * B - H22 * B * A := by noncomm_ring
        _ = 0 := by rw [hA', hB']; noncomm_ring
    · change Matrix.trace (A * B - B * A) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self]

private def h22Sign : Fin 2 ⊕ Fin 2 → ℂ
  | Sum.inl _ => 1
  | Sum.inr _ => -1

private lemma h22_entry_eq (H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (hH : Hᴴ * H22 + H22 * H = 0) (a b : Fin 2 ⊕ Fin 2) :
    starRingEnd ℂ (H b a) * h22Sign b + h22Sign a * H a b = 0 := by
  have h := congrFun (congrFun hH a) b
  have hH22 : ∀ x y : Fin 2 ⊕ Fin 2, H22 x y = if x = y then h22Sign x else 0 := by
    intro x y; rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
      simp [H22, Matrix.fromBlocks, h22Sign]
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at h
  have s1 : (∑ k, Hᴴ a k * H22 k b) = starRingEnd ℂ (H b a) * h22Sign b := by
    rw [Finset.sum_eq_single b]
    · simp [hH22, Matrix.conjTranspose_apply]
    · intro k _ hkb; simp [hH22, hkb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  have s2 : (∑ k, H22 a k * H k b) = h22Sign a * H a b := by
    rw [Finset.sum_eq_single a]
    · simp [hH22]
    · intro k _ hka; simp [hH22, hka.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  rw [s1, s2] at h
  exact h

private def su22CoordInv (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : Fin 15 → ℝ
  | 0 => (A (Sum.inl 0) (Sum.inl 0)).im
  | 1 => (A (Sum.inl 0) (Sum.inl 1)).re
  | 2 => (A (Sum.inl 0) (Sum.inl 1)).im
  | 3 => (A (Sum.inl 1) (Sum.inl 1)).im
  | 4 => (A (Sum.inr 0) (Sum.inr 0)).im
  | 5 => (A (Sum.inr 0) (Sum.inr 1)).re
  | 6 => (A (Sum.inr 0) (Sum.inr 1)).im
  | 7 => (A (Sum.inl 0) (Sum.inr 0)).re
  | 8 => (A (Sum.inl 0) (Sum.inr 0)).im
  | 9 => (A (Sum.inl 0) (Sum.inr 1)).re
  | 10 => (A (Sum.inl 0) (Sum.inr 1)).im
  | 11 => (A (Sum.inl 1) (Sum.inr 0)).re
  | 12 => (A (Sum.inl 1) (Sum.inr 0)).im
  | 13 => (A (Sum.inl 1) (Sum.inr 1)).re
  | 14 => (A (Sum.inl 1) (Sum.inr 1)).im

private def su22CoordMat (c : Fin 15 → ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  let A₁₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![ Complex.I * (c 0 : ℂ), (c 1 : ℂ) + Complex.I * (c 2 : ℂ);
        -(c 1 : ℂ) + Complex.I * (c 2 : ℂ), Complex.I * (c 3 : ℂ) ]
  let A₂₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![ Complex.I * (c 4 : ℂ), (c 5 : ℂ) + Complex.I * (c 6 : ℂ);
        -(c 5 : ℂ) + Complex.I * (c 6 : ℂ), -Complex.I * ((c 0 : ℂ) + (c 3 : ℂ) + (c 4 : ℂ)) ]
  let A₁₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![ (c 7 : ℂ) + Complex.I * (c 8 : ℂ), (c 9 : ℂ) + Complex.I * (c 10 : ℂ);
        (c 11 : ℂ) + Complex.I * (c 12 : ℂ), (c 13 : ℂ) + Complex.I * (c 14 : ℂ) ]
  Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂

private lemma su22CoordMat_mem (c : Fin 15 → ℝ) : su22CoordMat c ∈ su22Lie := by
  dsimp [su22CoordMat]
  refine ⟨?_, ?_⟩
  · rw [H22, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    have h1 : (!![ Complex.I * (c 0 : ℂ), (c 1 : ℂ) + Complex.I * (c 2 : ℂ);
        -(c 1 : ℂ) + Complex.I * (c 2 : ℂ), Complex.I * (c 3 : ℂ) ] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        -!![ Complex.I * (c 0 : ℂ), (c 1 : ℂ) + Complex.I * (c 2 : ℂ);
          -(c 1 : ℂ) + Complex.I * (c 2 : ℂ), Complex.I * (c 3 : ℂ) ] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring
    have h2 : (!![ Complex.I * (c 4 : ℂ), (c 5 : ℂ) + Complex.I * (c 6 : ℂ);
        -(c 5 : ℂ) + Complex.I * (c 6 : ℂ), -Complex.I * ((c 0 : ℂ) + (c 3 : ℂ) + (c 4 : ℂ)) ] :
        Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        -!![ Complex.I * (c 4 : ℂ), (c 5 : ℂ) + Complex.I * (c 6 : ℂ);
          -(c 5 : ℂ) + Complex.I * (c 6 : ℂ), -Complex.I * ((c 0 : ℂ) + (c 3 : ℂ) + (c 4 : ℂ)) ] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring
    rw [h1, h2]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks]
  · simp [Matrix.trace, Matrix.fromBlocks, Fintype.sum_sum_type, Fin.sum_univ_two]
    ring

/-- Coordinate equivalence `(Fin 15 → ℝ) ≃ₗ[ℝ] su22Lie` proving `finrank = 15`. -/
def su22CoordEquiv : (Fin 15 → ℝ) ≃ₗ[ℝ] su22Lie where
  toFun c := ⟨su22CoordMat c, su22CoordMat_mem c⟩
  invFun A := su22CoordInv A.1
  left_inv c := by
    ext k
    rcases k with ⟨k, hk⟩
    interval_cases k <;>
      simp [su22CoordInv, su22CoordMat, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
  right_inv A := by
    have hH := A.2.1
    have htr := A.2.2
    have hdiag_re : ∀ p : Fin 2 ⊕ Fin 2, (A.1 p p).re = 0 := by
      intro p
      have hp := congrArg Complex.re (h22_entry_eq A.1 hH p p)
      rcases p with i | i
      · simp [h22Sign] at hp; linarith
      · simp [h22Sign] at hp; linarith
    have h00re := hdiag_re (Sum.inl 0)
    have h11re := hdiag_re (Sum.inl 1)
    have h22re := hdiag_re (Sum.inr 0)
    have h33re := hdiag_re (Sum.inr 1)
    have h01 : A.1 (Sum.inl 1) (Sum.inl 0) = -starRingEnd ℂ (A.1 (Sum.inl 0) (Sum.inl 1)) := by
      have h := congrArg (starRingEnd ℂ) (h22_entry_eq A.1 hH (Sum.inl 0) (Sum.inl 1))
      simp [h22Sign] at h
      exact eq_neg_of_add_eq_zero_left h
    have h23 : A.1 (Sum.inr 1) (Sum.inr 0) = -starRingEnd ℂ (A.1 (Sum.inr 0) (Sum.inr 1)) := by
      have h := congrArg (starRingEnd ℂ) (h22_entry_eq A.1 hH (Sum.inr 0) (Sum.inr 1))
      simp [h22Sign] at h
      exact eq_neg_of_add_eq_zero_left (by linear_combination -h)
    have h21 : ∀ i j : Fin 2, A.1 (Sum.inr i) (Sum.inl j) =
        starRingEnd ℂ (A.1 (Sum.inl j) (Sum.inr i)) := by
      intro i j
      have h := congrArg (starRingEnd ℂ) (h22_entry_eq A.1 hH (Sum.inl j) (Sum.inr i))
      simp [h22Sign] at h
      exact sub_eq_zero.mp (by linear_combination -h)
    have htr_im : (A.1 (Sum.inr 1) (Sum.inr 1)).im =
        -((A.1 (Sum.inl 0) (Sum.inl 0)).im + (A.1 (Sum.inl 1) (Sum.inl 1)).im +
          (A.1 (Sum.inr 0) (Sum.inr 0)).im) := by
      have h := congrArg Complex.im htr
      simp [Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two] at h
      linarith
    apply Subtype.ext
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [su22CoordInv, su22CoordMat, Matrix.fromBlocks_apply₁₁, h00re, h11re, h01]
    · fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [su22CoordInv, su22CoordMat, Matrix.fromBlocks_apply₁₂]
    · fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [su22CoordInv, su22CoordMat, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply, h21]
    · fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [su22CoordInv, su22CoordMat, Matrix.fromBlocks_apply₂₂, h22re, h33re, h23, htr_im]
  map_add' x y := by
    apply Subtype.ext; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [su22CoordMat, Matrix.fromBlocks, Matrix.conjTranspose_apply] <;> ring
  map_smul' r x := by
    apply Subtype.ext; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [su22CoordMat, Matrix.fromBlocks, Complex.real_smul, Matrix.conjTranspose_apply] <;> ring

theorem finrank_su22Lie : Module.finrank ℝ su22Lie = 15 := by
  rw [← su22CoordEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Real `6`-dimensional twistor bivector space `Λ²_ℝ ℂ⁴` inside `4 × 4` skew-symmetric complex matrices. -/
def twistorZ (x : Fin 6 → ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  let J₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  let a : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
  let d : ℂ := (x 0 : ℂ) - Complex.I * (x 1 : ℂ)
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![ (x 2 : ℂ) + Complex.I * (x 3 : ℂ), (x 4 : ℂ) + Complex.I * (x 5 : ℂ);
        -(x 4 : ℂ) + Complex.I * (x 5 : ℂ), (x 2 : ℂ) - Complex.I * (x 3 : ℂ) ]
  Matrix.fromBlocks (a • J₂) B (-Bᵀ) (d • J₂)

def extractTwistor (Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : Fin 6 → ℝ
  | 0 => (Z (Sum.inl 0) (Sum.inl 1)).re
  | 1 => (Z (Sum.inl 0) (Sum.inl 1)).im
  | 2 => (Z (Sum.inl 0) (Sum.inr 0)).re
  | 3 => (Z (Sum.inl 0) (Sum.inr 0)).im
  | 4 => (Z (Sum.inl 0) (Sum.inr 1)).re
  | 5 => (Z (Sum.inl 0) (Sum.inr 1)).im

lemma extractTwistor_twistorZ (x : Fin 6 → ℝ) : extractTwistor (twistorZ x) = x := by
  ext k
  fin_cases k <;> simp [extractTwistor, twistorZ, Matrix.fromBlocks]

/-- Index map embedding `Fin 6` onto `S24 = {0, 1, 5, 7, 8, 9}`. -/
private def s24Split : Fin 6 ⊕ Fin 4 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inl 2 => 5
    | Sum.inl 3 => 7
    | Sum.inl 4 => 8
    | Sum.inl 5 => 9
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
    | Sum.inr 2 => 4
    | Sum.inr 3 => 6
  invFun k := match k with
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
    | 4 => Sum.inr 2
    | 5 => Sum.inl 2
    | 6 => Sum.inr 3
    | 7 => Sum.inl 3
    | 8 => Sum.inl 4
    | 9 => Sum.inl 5
  left_inv s := by rcases s with a | a <;> fin_cases a <;> rfl
  right_inv k := by fin_cases k <;> rfl

lemma su22_preserves_twistorZ {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hA : A ∈ su22Lie) (x : Fin 6 → ℝ) :
    twistorZ (extractTwistor (A * twistorZ x + twistorZ x * Aᵀ)) =
      A * twistorZ x + twistorZ x * Aᵀ := by
  obtain ⟨c, hc⟩ := su22CoordEquiv.surjective ⟨A, hA⟩
  have hAc : A = su22CoordMat c := congrArg Subtype.val hc.symm
  subst hAc
  set Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    su22CoordMat c * twistorZ x + twistorZ x * (su22CoordMat c)ᵀ
  have hskew_tw : (twistorZ x)ᵀ = -twistorZ x := by
    ext p q; rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;>
      simp [twistorZ, Matrix.fromBlocks]
  have hskew_Z : Zᵀ = -Z := by
    dsimp [Z]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hskew_tw]
    noncomm_ring
  have hdiag : ∀ p : Fin 2 ⊕ Fin 2, Z p p = 0 := fun p => by
    have hp := congrFun (congrFun hskew_Z p) p
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hp
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp hp)
  have hswap : ∀ p q : Fin 2 ⊕ Fin 2, Z q p = -Z p q := fun p q =>
    congrFun (congrFun hskew_Z p) q
  have hre_im : ∀ z : ℂ, (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := fun z =>
    by rw [mul_comm, Complex.re_add_im]
  have h_23 : Z (Sum.inr 0) (Sum.inr 1) = starRingEnd ℂ (Z (Sum.inl 0) (Sum.inl 1)) := by
    dsimp [Z]
    apply Complex.ext <;>
      (simp only [twistorZ, su22CoordMat, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fintype.sum_sum_type, Fin.sum_univ_two, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def];
       ring)
  have h_10 : Z (Sum.inl 1) (Sum.inr 0) = -(Z (Sum.inl 0) (Sum.inr 1)).re +
      Complex.I * (Z (Sum.inl 0) (Sum.inr 1)).im := by
    dsimp [Z]
    apply Complex.ext <;>
      (simp only [twistorZ, su22CoordMat, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fintype.sum_sum_type, Fin.sum_univ_two, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def];
       ring)
  have h_11 : Z (Sum.inl 1) (Sum.inr 1) = starRingEnd ℂ (Z (Sum.inl 0) (Sum.inr 0)) := by
    dsimp [Z]
    apply Complex.ext <;>
      (simp only [twistorZ, su22CoordMat, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fintype.sum_sum_type, Fin.sum_univ_two, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def];
       ring)
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> dsimp
  · simp [twistorZ, hdiag]
  · simp [twistorZ, extractTwistor, hre_im]
  · rw [hswap (Sum.inl 0) (Sum.inl 1)]; simp [twistorZ, extractTwistor, hre_im]
  · simp [twistorZ, hdiag]
  · simp [twistorZ, extractTwistor, hre_im]
  · simp [twistorZ, extractTwistor, hre_im]
  · rw [h_10]; simp [twistorZ, extractTwistor]
  · rw [h_11]; apply Complex.ext <;> simp [twistorZ, extractTwistor]
  · rw [hswap (Sum.inl 0) (Sum.inr 0)]; simp [twistorZ, extractTwistor, hre_im]
  · rw [hswap (Sum.inl 1) (Sum.inr 0), h_10]; simp [twistorZ, extractTwistor]
  · rw [hswap (Sum.inl 0) (Sum.inr 1)]; simp [twistorZ, extractTwistor, hre_im]
  · rw [hswap (Sum.inl 1) (Sum.inr 1), h_11]; apply Complex.ext <;> simp [twistorZ, extractTwistor]
  · simp [twistorZ, hdiag]
  · rw [h_23]; apply Complex.ext <;> simp [twistorZ, extractTwistor]
  · rw [hswap (Sum.inr 0) (Sum.inr 1), h_23]
    apply Complex.ext <;> simp [twistorZ, extractTwistor]
  · simp [twistorZ, hdiag]

def su22VecAction (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  extractTwistor (A * twistorZ x + twistorZ x * Aᵀ)

def su22Mat6 (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => su22VecAction A (Pi.single j 1) i

lemma su22Mat6_mulVec (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (x : Fin 6 → ℝ) :
    su22Mat6 A *ᵥ x = su22VecAction A x := by
  ext i
  have hx : x = ∑ j : Fin 6, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ u w, su22VecAction A (u + w) = su22VecAction A u + su22VecAction A w := fun u w => by
    have hz : twistorZ (u + w) = twistorZ u + twistorZ w := by
      ext a b; rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;> simp [twistorZ, Matrix.fromBlocks] <;> ring
    ext k; fin_cases k <;>
      simp [su22VecAction, extractTwistor, hz, mul_add, add_mul] <;> ring
  have hsm : ∀ r : ℝ, ∀ u, su22VecAction A (r • u) = r • su22VecAction A u := fun r u => by
    have hz : twistorZ (r • u) = (r : ℂ) • twistorZ u := by
      ext a b; rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;> simp [twistorZ, Matrix.fromBlocks] <;> ring
    ext k; fin_cases k <;>
      simp [su22VecAction, extractTwistor, hz] <;> ring
  have hsum : ∀ s : Finset (Fin 6), ∀ f : Fin 6 → (Fin 6 → ℝ),
      su22VecAction A (∑ j ∈ s, f j) = ∑ j ∈ s, su22VecAction A (f j) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty =>
      have hp0 : twistorZ (0 : Fin 6 → ℝ) = 0 := by
        ext a b; rcases a with a | a <;> rcases b with b | b <;>
          fin_cases a <;> fin_cases b <;> simp [twistorZ, Matrix.fromBlocks]
      ext k
      rw [Finset.sum_empty, su22VecAction, hp0, mul_zero, zero_mul, add_zero]
      fin_cases k <;> simp [extractTwistor]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, hlin, ih]
  conv_rhs => rw [hx, hsum]
  simp only [Finset.sum_apply, hsm, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [su22Mat6, mul_comm]

private lemma su22Mat6_coord_diag (c : Fin 15 → ℝ) (a : Fin 6) :
    su22Mat6 (su22CoordMat c) a a = 0 := by
  fin_cases a <;>
    (simp only [su22Mat6, su22VecAction, extractTwistor, twistorZ, su22CoordMat,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
      Fin.sum_univ_two, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im];
     simp)

private lemma su22Mat6_coord_skew_lt (c : Fin 15 → ℝ) {a b : Fin 6} (hab : a < b) :
    su22Mat6 (su22CoordMat c) a b * (![1, 1, -1, -1, -1, -1] b) +
      (![1, 1, -1, -1, -1, -1] a) * su22Mat6 (su22CoordMat c) b a = 0 := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd hab (by omega)
    | (simp only [su22Mat6, su22VecAction, extractTwistor, twistorZ, su22CoordMat,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
        Fin.sum_univ_two, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im];
       simp;
       first | done | ring)

private lemma su22Mat6_coord_skew (c : Fin 15 → ℝ) (a b : Fin 6) :
    su22Mat6 (su22CoordMat c) a b * (![1, 1, -1, -1, -1, -1] b) +
      (![1, 1, -1, -1, -1, -1] a) * su22Mat6 (su22CoordMat c) b a = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact su22Mat6_coord_skew_lt c hab
  · simp [su22Mat6_coord_diag c a]
  · rw [add_comm]
    linarith [su22Mat6_coord_skew_lt c hba]

private lemma submatrix_fromBlocks_zero_offdiag {α β γ : Type*} (e : α ⊕ β ≃ γ)
    (X : Matrix α α ℝ) (i j : γ)
    (h : (∃ a, e.symm i = Sum.inr a) ∨ (∃ b, e.symm j = Sum.inr b)) :
    (Matrix.fromBlocks X 0 0 0).submatrix e.symm e.symm i j = 0 := by
  rw [Matrix.submatrix_apply]
  rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
  · rw [ha]; rcases e.symm j with b | b <;> rfl
  · rw [hb]; rcases e.symm i with a | a <;> rfl

private lemma reindex_s24_mem_so24 (X : Matrix (Fin 6) (Fin 6) ℝ)
    (hX : ∀ a b : Fin 6, X a b * (![1, 1, -1, -1, -1, -1] b) +
      (![1, 1, -1, -1, -1, -1] a) * X b a = 0) :
    Matrix.reindex s24Split s24Split (Matrix.fromBlocks X 0 0 0) ∈ so24Subalgebra := by
  have hsign24 : ∀ x : Fin 6, sign55 (s24Split (Sum.inl x)) = ![1, 1, -1, -1, -1, -1] x := fun x => by
    fin_cases x <;> simp [sign55, s24Split]
  refine ⟨?_, ?_⟩
  · dsimp [IsSO55KreinMatrix, J55_eq_diagonal_sign55]
    ext i j
    rw [Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply,
      Matrix.transpose_apply, Matrix.zero_apply]
    rcases hi : s24Split.symm i with a | a <;> rcases hj : s24Split.symm j with b | b
    · have hi' : i = s24Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = s24Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, hsign24]
      have ha : (![(1 : ℝ), 1, -1, -1, -1, -1] a) ^ 2 = 1 := by fin_cases a <;> norm_num
      have hb : (![(1 : ℝ), 1, -1, -1, -1, -1] b) ^ 2 = 1 := by fin_cases b <;> norm_num
      linear_combination (![(1 : ℝ), 1, -1, -1, -1, -1] a * ![(1 : ℝ), 1, -1, -1, -1, -1] b) *
          (hX a b) -
        (X b a * ![(1 : ℝ), 1, -1, -1, -1, -1] b) * ha -
        (X a b * ![(1 : ℝ), 1, -1, -1, -1, -1] a) * hb
    · rw [submatrix_fromBlocks_zero_offdiag s24Split _ i j (Or.inr ⟨b, hj⟩),
        submatrix_fromBlocks_zero_offdiag s24Split _ j i (Or.inl ⟨b, hj⟩),
        zero_mul, mul_zero, add_zero]
    · rw [submatrix_fromBlocks_zero_offdiag s24Split _ i j (Or.inl ⟨a, hi⟩),
        submatrix_fromBlocks_zero_offdiag s24Split _ j i (Or.inr ⟨a, hi⟩),
        zero_mul, mul_zero, add_zero]
    · rw [submatrix_fromBlocks_zero_offdiag s24Split _ i j (Or.inl ⟨a, hi⟩),
        submatrix_fromBlocks_zero_offdiag s24Split _ j i (Or.inl ⟨b, hj⟩),
        zero_mul, mul_zero, add_zero]
  · intro i j hij
    rcases hi : s24Split.symm i with a | a <;> rcases hj : s24Split.symm j with b | b
    · exfalso
      have hi' : i = s24Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = s24Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      rcases hij with h1 | h2
      · fin_cases a <;> exact h1 (by simp [s24Split, S24])
      · fin_cases b <;> exact h2 (by simp [s24Split, S24])
    · exact submatrix_fromBlocks_zero_offdiag s24Split _ i j (Or.inr ⟨b, hj⟩)
    · exact submatrix_fromBlocks_zero_offdiag s24Split _ i j (Or.inl ⟨a, hi⟩)
    · exact submatrix_fromBlocks_zero_offdiag s24Split _ i j (Or.inl ⟨a, hi⟩)

lemma su22Mat6_mem_so24 {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hA : A ∈ su22Lie) :
    Matrix.reindex s24Split s24Split (Matrix.fromBlocks (su22Mat6 A) 0 0 0) ∈ so24Subalgebra := by
  obtain ⟨c, hc⟩ := su22CoordEquiv.surjective ⟨A, hA⟩
  have hAc : A = su22CoordMat c := congrArg Subtype.val hc.symm
  subst hAc
  exact reindex_s24_mem_so24 (su22Mat6 (su22CoordMat c)) (su22Mat6_coord_skew c)

/-- Lie algebra homomorphism `su(2,2) →ₗ⁅ℝ⁆ so(2,4)` (`so24Subalgebra`). -/
def su22ToSo24 : su22Lie →ₗ⁅ℝ⁆ so24Subalgebra where
  toFun A := ⟨Matrix.reindex s24Split s24Split (Matrix.fromBlocks (su22Mat6 A.1) 0 0 0),
    su22Mat6_mem_so24 A.2⟩
  map_add' A B := by
    apply Subtype.ext
    have h6 : su22Mat6 (A + B).1 = su22Mat6 A.1 + su22Mat6 B.1 := by
      ext a b
      have hadd : ∀ Z₁ Z₂, extractTwistor (Z₁ + Z₂) = extractTwistor Z₁ + extractTwistor Z₂ := by
        intro Z₁ Z₂; ext k; fin_cases k <;> simp [extractTwistor]
      have h : (A.1 + B.1) * twistorZ (Pi.single b 1) + twistorZ (Pi.single b 1) * (A.1 + B.1)ᵀ =
          (A.1 * twistorZ (Pi.single b 1) + twistorZ (Pi.single b 1) * A.1ᵀ) +
          (B.1 * twistorZ (Pi.single b 1) + twistorZ (Pi.single b 1) * B.1ᵀ) := by
        rw [Matrix.transpose_add, add_mul, mul_add]; abel
      have hcoe : (A + B).1 = A.1 + B.1 := rfl
      rw [hcoe]
      change extractTwistor _ a = extractTwistor _ a + extractTwistor _ a
      rw [h, hadd]; rfl
    change Matrix.reindex s24Split s24Split (Matrix.fromBlocks (su22Mat6 (A + B).1) 0 0 0) = _
    rw [h6, reindex_fromBlocks_add]
    rfl
  map_smul' r A := by
    apply Subtype.ext
    have h6 : su22Mat6 (r • A).1 = r • su22Mat6 A.1 := by
      ext a b
      have hr : (r • A.1) = (r : ℂ) • A.1 := by
        ext p q; simp [Matrix.smul_apply, Complex.real_smul]
      have hsm : ∀ (c : ℝ) Z, extractTwistor ((c : ℂ) • Z) = c • extractTwistor Z := by
        intro c Z; ext k; fin_cases k <;> simp [extractTwistor, Matrix.smul_apply]
      have h : (r • A.1) * twistorZ (Pi.single b 1) +
          twistorZ (Pi.single b 1) * (r • A.1)ᵀ =
          (r : ℂ) • (A.1 * twistorZ (Pi.single b 1) + twistorZ (Pi.single b 1) * A.1ᵀ) := by
        rw [hr, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      rw [SetLike.val_smul]
      change extractTwistor _ a = r • extractTwistor _ a
      rw [h, hsm]; rfl
    change Matrix.reindex s24Split s24Split (Matrix.fromBlocks (su22Mat6 (r • A).1) 0 0 0) = _
    rw [h6, reindex_fromBlocks_smul]
    rfl
  map_lie' {A B} := by
    apply Subtype.ext
    have h6 : su22Mat6 (A.1 * B.1 - B.1 * A.1) = su22Mat6 A.1 * su22Mat6 B.1 - su22Mat6 B.1 * su22Mat6 A.1 := by
      ext a b
      have hvec : su22VecAction (A.1 * B.1 - B.1 * A.1) (Pi.single b 1) =
          su22VecAction A.1 (su22VecAction B.1 (Pi.single b 1)) -
          su22VecAction B.1 (su22VecAction A.1 (Pi.single b 1)) := by
        have hsub : ∀ Z₁ Z₂, extractTwistor (Z₁ - Z₂) = extractTwistor Z₁ - extractTwistor Z₂ := by
          intro Z₁ Z₂; ext k; fin_cases k <;> simp [extractTwistor]
        have htz : ∀ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (hM : M ∈ su22Lie) v,
            twistorZ (su22VecAction M v) = M * twistorZ v + twistorZ v * Mᵀ := fun M hM v =>
          su22_preserves_twistorZ hM v
        change extractTwistor ((A.1 * B.1 - B.1 * A.1) * twistorZ (Pi.single b 1) +
            twistorZ (Pi.single b 1) * (A.1 * B.1 - B.1 * A.1)ᵀ) =
          extractTwistor (A.1 * twistorZ (su22VecAction B.1 (Pi.single b 1)) +
            twistorZ (su22VecAction B.1 (Pi.single b 1)) * A.1ᵀ) -
          extractTwistor (B.1 * twistorZ (su22VecAction A.1 (Pi.single b 1)) +
            twistorZ (su22VecAction A.1 (Pi.single b 1)) * B.1ᵀ)
        rw [← hsub]
        congr 1
        rw [htz _ B.2, htz _ A.2, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
        noncomm_ring
      have hpt := congrFun hvec a
      rw [su22Mat6, hpt, Pi.sub_apply]
      simp_rw [← su22Mat6_mulVec]
      rw [Matrix.mulVec_single, Matrix.mulVec_single, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, MulOpposite.op_one, one_smul, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Matrix.sub_apply, Matrix.mul_apply, su22Mat6]
    change Matrix.reindex s24Split s24Split (Matrix.fromBlocks (su22Mat6 (A.1 * B.1 - B.1 * A.1)) 0 0 0) = _
    rw [h6, reindex_fromBlocks_sub, reindex_fromBlocks_mul, reindex_fromBlocks_mul]
    rfl

theorem su22ToSo24_injective : Function.Injective su22ToSo24 := by
  intro A B h
  rw [← sub_eq_zero, ← map_sub] at h
  set D := A - B
  obtain ⟨c, hc⟩ := su22CoordEquiv.surjective D
  have hDc : D = su22CoordEquiv c := hc.symm
  have hmat : ∀ a b : Fin 6, su22Mat6 D.1 a b = 0 := fun a b => by
    have hm := congrFun (congrFun (congrArg Subtype.val h) (s24Split (Sum.inl a)))
      (s24Split (Sum.inl b))
    simpa [su22ToSo24, Matrix.reindex_apply, Matrix.fromBlocks] using hm
  rw [hDc] at hmat
  have h10 := hmat 1 0
  have h20 := hmat 2 0
  have h30 := hmat 3 0
  have h40 := hmat 4 0
  have h50 := hmat 5 0
  have h21 := hmat 2 1
  have h31 := hmat 3 1
  have h41 := hmat 4 1
  have h51 := hmat 5 1
  have h32 := hmat 3 2
  have h42 := hmat 4 2
  have h52 := hmat 5 2
  have h43 := hmat 4 3
  have h53 := hmat 5 3
  have h54 := hmat 5 4
  simp only [su22Mat6, su22VecAction, extractTwistor, twistorZ, su22CoordEquiv,
    LinearEquiv.coe_mk, su22CoordMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fintype.sum_sum_type, Fin.sum_univ_two, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    Complex.ofReal_re, Complex.ofReal_im] at h10 h20 h30 h40 h50 h21 h31 h41 h51 h32 h42 h52 h43 h53 h54
  simp at h10 h20 h30 h40 h50 h21 h31 h41 h51 h32 h42 h52 h43 h53 h54
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc6 : c 6 = 0 := by linarith
  have hc7 : c 7 = 0 := by linarith
  have hc8 : c 8 = 0 := by linarith
  have hc9 : c 9 = 0 := by linarith
  have hc10 : c 10 = 0 := by linarith
  have hc11 : c 11 = 0 := by linarith
  have hc12 : c 12 = 0 := by linarith
  have hc13 : c 13 = 0 := by linarith
  have hc14 : c 14 = 0 := by linarith
  have hc0_all : c = 0 := by
    ext k
    fin_cases k <;> simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14]
  have hD0 : D = 0 := by rw [hDc, hc0_all, map_zero]
  exact sub_eq_zero.mp hD0

/-- Explicit Lie algebra isomorphism `su(2,2) ≃ₗ⁅ℝ⁆ so(2,4)` (`so24Subalgebra`, `finrank = 15`). -/
def su22EquivSo24 : su22Lie ≃ₗ⁅ℝ⁆ so24Subalgebra :=
  have hfin : Module.finrank ℝ su22Lie = Module.finrank ℝ ↥so24Subalgebra := by
    rw [finrank_su22Lie, so24_finrank]
  LieEquiv.ofBijective su22ToSo24
    ⟨su22ToSo24_injective,
     (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
       (f := su22ToSo24.toLinearMap) hfin).mp su22ToSo24_injective⟩

/-! ## Section 4: `sp(4,ℝ) ≃ₗ⁅ℝ⁆ so(3,2)` (`finrank = 10`) and `osp(1|4)` / Super-Poincaré Bridge -/

/-- Support `S23 = {0, 1, 5, 7, 8} ⊆ S24` carrying signature `(2,3)` inside `so(2,4) ⊂ so(5,5)`. -/
def S23 : Finset (Fin 10) := {0, 1, 5, 7, 8}

theorem S23_subset_S24 : S23 ⊆ S24 := by decide

/-- `so(3,2) ≃ so(2,3)` Lie subalgebra of `so(5,5)` (`finrank = 10`). -/
def so32Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S23

theorem so32Subalgebra_le_so24 : so32Subalgebra ≤ so24Subalgebra :=
  soBlockSubalgebra_mono S23_subset_S24

theorem so32Subalgebra_le_so55 : so32Subalgebra ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S23

theorem so32_finrank : Module.finrank ℝ ↥so32Subalgebra = 10 := by
  rw [so32Subalgebra, soBlockSubalgebra_finrank]
  decide

/-- Coordinate equivalence `(Fin 10 → ℝ) ≃ₗ[ℝ] LieAlgebra.Symplectic.sp (Fin 2) ℝ`. -/
def sp4CoordEquiv : (Fin 10 → ℝ) ≃ₗ[ℝ] LieAlgebra.Symplectic.sp (Fin 2) ℝ where
  toFun c :=
    let A₁₁ : Matrix (Fin 2) (Fin 2) ℝ := !![c 0, c 1; c 2, c 3]
    let A₁₂ : Matrix (Fin 2) (Fin 2) ℝ := !![c 4, c 5; c 5, c 6]
    let A₂₁ : Matrix (Fin 2) (Fin 2) ℝ := !![c 7, c 8; c 8, c 9]
    ⟨Matrix.fromBlocks A₁₁ A₁₂ A₂₁ (-A₁₁ᵀ), by
      rw [LieAlgebra.Symplectic.sp, mem_skewAdjoint_iff_add_eq_zero, Matrix.J,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_add]
      have h12 : A₁₂ᵀ = A₁₂ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      have h21 : A₂₁ᵀ = A₂₁ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      simp [h12, h21, Matrix.transpose_neg, Matrix.transpose_transpose]⟩
  invFun A :=
    ![ A.1 (Sum.inl 0) (Sum.inl 0), A.1 (Sum.inl 0) (Sum.inl 1),
       A.1 (Sum.inl 1) (Sum.inl 0), A.1 (Sum.inl 1) (Sum.inl 1),
       A.1 (Sum.inl 0) (Sum.inr 0), A.1 (Sum.inl 0) (Sum.inr 1), A.1 (Sum.inl 1) (Sum.inr 1),
       A.1 (Sum.inr 0) (Sum.inl 0), A.1 (Sum.inr 0) (Sum.inl 1), A.1 (Sum.inr 1) (Sum.inl 1) ]
  left_inv c := by
    ext k; fin_cases k <;> simp [Matrix.fromBlocks]
  right_inv A := by
    have hSkew : A.1ᵀ * Matrix.J (Fin 2) ℝ + Matrix.J (Fin 2) ℝ * A.1 = 0 :=
      (mem_skewAdjoint_iff_add_eq_zero _ _).mp A.2
    have h12 : A.1 (Sum.inl 1) (Sum.inr 0) = A.1 (Sum.inl 0) (Sum.inr 1) := by
      have h := congrFun (congrFun hSkew (Sum.inr 0)) (Sum.inr 1)
      simp only [Matrix.J, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromBlocks, Matrix.zero_apply,
        Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h
      simp at h
      linarith
    have h21 : A.1 (Sum.inr 1) (Sum.inl 0) = A.1 (Sum.inr 0) (Sum.inl 1) := by
      have h := congrFun (congrFun hSkew (Sum.inl 0)) (Sum.inl 1)
      simp only [Matrix.J, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromBlocks, Matrix.zero_apply,
        Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h
      simp at h
      linarith
    have h22 : ∀ i j : Fin 2, A.1 (Sum.inr i) (Sum.inr j) = -A.1 (Sum.inl j) (Sum.inl i) := by
      intro i j
      have h := congrFun (congrFun hSkew (Sum.inl i)) (Sum.inr j)
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.J, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.fromBlocks, Matrix.zero_apply,
          Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h ⊢ <;>
        simp at h ⊢ <;> linarith
    apply Subtype.ext; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks, h12, h21, h22]
  map_add' x y := by
    apply Subtype.ext; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks] <;> ring
  map_smul' r x := by
    apply Subtype.ext; ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.fromBlocks]

theorem finrank_sp4 : Module.finrank ℝ ↥(LieAlgebra.Symplectic.sp (Fin 2) ℝ) = 10 := by
  rw [← sp4CoordEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Real `5`-dimensional symplectic-traceless bivector space `Λ²_0 ℝ⁴` for `sp(4,ℝ) ≃ so(3,2)`. -/
def sympZ (x : Fin 5 → ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let a : ℝ := x 0 + x 1
  let d : ℝ := x 0 - x 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![x 2, x 3 + x 4; x 3 - x 4, -x 2]
  Matrix.fromBlocks (a • J₂) B (-Bᵀ) (d • J₂)

def extractSympZ (Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Fin 5 → ℝ
  | 0 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inl 1) + Z (Sum.inr 0) (Sum.inr 1))
  | 1 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inl 1) - Z (Sum.inr 0) (Sum.inr 1))
  | 2 => Z (Sum.inl 0) (Sum.inr 0)
  | 3 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inr 1) + Z (Sum.inl 1) (Sum.inr 0))
  | 4 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inr 1) - Z (Sum.inl 1) (Sum.inr 0))

lemma sp4_preserves_sympZ {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ}
    (hA : A ∈ LieAlgebra.Symplectic.sp (Fin 2) ℝ) (x : Fin 5 → ℝ) :
    sympZ (extractSympZ (A * sympZ x + sympZ x * Aᵀ)) = A * sympZ x + sympZ x * Aᵀ := by
  obtain ⟨c, hc⟩ := sp4CoordEquiv.surjective ⟨A, hA⟩
  have hAc : A = (sp4CoordEquiv c).1 := congrArg Subtype.val hc.symm
  subst hAc
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    (simp only [sympZ, extractSympZ, sp4CoordEquiv, LinearEquiv.coe_mk,
      Matrix.fromBlocks, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Fin.sum_univ_two];
     simp;
     first | done | ring)

def sp4VecAction (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  extractSympZ (A * sympZ x + sympZ x * Aᵀ)

def sp4Mat5 (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => sp4VecAction A (Pi.single j 1) i

private lemma sp4Mat5_apply (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (i j : Fin 5) :
    sp4Mat5 A i j = extractSympZ (A * sympZ (Pi.single j 1) + sympZ (Pi.single j 1) * Aᵀ) i := rfl

lemma sp4Mat5_mulVec (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (x : Fin 5 → ℝ) :
    sp4Mat5 A *ᵥ x = sp4VecAction A x := by
  ext i
  have hx : x = ∑ j : Fin 5, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ u w, sp4VecAction A (u + w) = sp4VecAction A u + sp4VecAction A w := fun u w => by
    have hz : sympZ (u + w) = sympZ u + sympZ w := by
      ext a b; rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;> simp [sympZ, Matrix.fromBlocks] <;> ring
    ext k; fin_cases k <;>
      simp [sp4VecAction, extractSympZ, hz, mul_add, add_mul] <;> ring
  have hsm : ∀ r : ℝ, ∀ u, sp4VecAction A (r • u) = r • sp4VecAction A u := fun r u => by
    have hz : sympZ (r • u) = r • sympZ u := by
      ext a b; rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;> simp [sympZ, Matrix.fromBlocks] <;> ring
    ext k; fin_cases k <;>
      simp [sp4VecAction, extractSympZ, hz] <;> ring
  have hsum : ∀ s : Finset (Fin 5), ∀ f : Fin 5 → (Fin 5 → ℝ),
      sp4VecAction A (∑ j ∈ s, f j) = ∑ j ∈ s, sp4VecAction A (f j) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty =>
      have hp0 : sympZ (0 : Fin 5 → ℝ) = 0 := by
        ext a b; rcases a with a | a <;> rcases b with b | b <;>
          fin_cases a <;> fin_cases b <;> simp [sympZ, Matrix.fromBlocks]
      ext k
      rw [Finset.sum_empty, sp4VecAction, hp0, mul_zero, zero_mul, add_zero]
      fin_cases k <;> simp [extractSympZ]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, hlin, ih]
  conv_rhs => rw [hx, hsum]
  simp only [Finset.sum_apply, hsm, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sp4Mat5, mul_comm]

private def s23Split : Fin 5 ⊕ Fin 5 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl 0 => 5
    | Sum.inl 1 => 0
    | Sum.inl 2 => 7
    | Sum.inl 3 => 8
    | Sum.inl 4 => 1
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
    | Sum.inr 2 => 4
    | Sum.inr 3 => 6
    | Sum.inr 4 => 9
  invFun k := match k with
    | 0 => Sum.inl 1
    | 1 => Sum.inl 4
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
    | 4 => Sum.inr 2
    | 5 => Sum.inl 0
    | 6 => Sum.inr 3
    | 7 => Sum.inl 2
    | 8 => Sum.inl 3
    | 9 => Sum.inr 4
  left_inv s := by rcases s with a | a <;> fin_cases a <;> rfl
  right_inv k := by fin_cases k <;> rfl

lemma sp4Mat5_mem_so32 {A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ}
    (hA : A ∈ LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    Matrix.reindex s23Split s23Split (Matrix.fromBlocks (sp4Mat5 A) 0 0 0) ∈ so32Subalgebra := by
  obtain ⟨c, hc⟩ := sp4CoordEquiv.surjective ⟨A, hA⟩
  have hAc : A = (sp4CoordEquiv c).1 := congrArg Subtype.val hc.symm
  subst hAc
  have hsign23 : ∀ x : Fin 5, sign55 (s23Split (Sum.inl x)) = ![-1, 1, -1, -1, 1] x := fun x => by
    fin_cases x <;> simp [sign55, s23Split]
  refine ⟨?_, ?_⟩
  · dsimp [IsSO55KreinMatrix, J55_eq_diagonal_sign55]
    ext i j
    rw [Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply,
      Matrix.transpose_apply, Matrix.zero_apply]
    rcases hi : s23Split.symm i with a | a <;> rcases hj : s23Split.symm j with b | b
    · have hi' : i = s23Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = s23Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      fin_cases a <;> fin_cases b <;>
        (simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, sp4Mat5_apply, extractSympZ, sympZ, sp4CoordEquiv,
          LinearEquiv.coe_mk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
          Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
          Fin.sum_univ_two, hsign23];
         simp;
         first | done | ring)
    · simp [Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
    · simp [Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
    · simp [Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
  · intro i j hij
    rcases hi : s23Split.symm i with a | a <;> rcases hj : s23Split.symm j with b | b
    · exfalso
      have hi' : i = s23Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = s23Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      rcases hij with h1 | h2
      · fin_cases a <;> exact h1 (by simp [s23Split, S23])
      · fin_cases b <;> exact h2 (by simp [s23Split, S23])
    · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
    · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
    · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]

/-- Lie algebra homomorphism `sp(4,ℝ) →ₗ⁅ℝ⁆ so(3,2)` (`so32Subalgebra`). -/
def sp4ToSo32 : LieAlgebra.Symplectic.sp (Fin 2) ℝ →ₗ⁅ℝ⁆ so32Subalgebra where
  toFun A := ⟨Matrix.reindex s23Split s23Split (Matrix.fromBlocks (sp4Mat5 A.1) 0 0 0),
    sp4Mat5_mem_so32 A.2⟩
  map_add' A B := by
    apply Subtype.ext
    have h5 : sp4Mat5 (A + B).1 = sp4Mat5 A.1 + sp4Mat5 B.1 := by
      ext a b
      have hadd : ∀ Z₁ Z₂, extractSympZ (Z₁ + Z₂) = extractSympZ Z₁ + extractSympZ Z₂ := by
        intro Z₁ Z₂; ext k; fin_cases k <;> simp [extractSympZ] <;> ring
      have h : (A.1 + B.1) * sympZ (Pi.single b 1) + sympZ (Pi.single b 1) * (A.1 + B.1)ᵀ =
          (A.1 * sympZ (Pi.single b 1) + sympZ (Pi.single b 1) * A.1ᵀ) +
          (B.1 * sympZ (Pi.single b 1) + sympZ (Pi.single b 1) * B.1ᵀ) := by
        rw [Matrix.transpose_add, add_mul, mul_add]; abel
      have hcoe : (A + B).1 = A.1 + B.1 := rfl
      rw [hcoe]
      change extractSympZ _ a = extractSympZ _ a + extractSympZ _ a
      rw [h, hadd]; rfl
    change Matrix.reindex s23Split s23Split (Matrix.fromBlocks (sp4Mat5 (A + B).1) 0 0 0) = _
    rw [h5, reindex_fromBlocks_add]
    rfl
  map_smul' r A := by
    apply Subtype.ext
    have h5 : sp4Mat5 (r • A).1 = r • sp4Mat5 A.1 := by
      ext a b
      have hsm : ∀ (c : ℝ) Z, extractSympZ (c • Z) = c • extractSympZ Z := by
        intro c Z; ext k; fin_cases k <;> simp [extractSympZ, Matrix.smul_apply] <;> ring
      have h : (r • A.1) * sympZ (Pi.single b 1) + sympZ (Pi.single b 1) * (r • A.1)ᵀ =
          r • (A.1 * sympZ (Pi.single b 1) + sympZ (Pi.single b 1) * A.1ᵀ) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      rw [SetLike.val_smul]
      change extractSympZ _ a = r • extractSympZ _ a
      rw [h, hsm]; rfl
    change Matrix.reindex s23Split s23Split (Matrix.fromBlocks (sp4Mat5 (r • A).1) 0 0 0) = _
    rw [h5, reindex_fromBlocks_smul]
    rfl
  map_lie' {A B} := by
    apply Subtype.ext
    have h5 : sp4Mat5 (A.1 * B.1 - B.1 * A.1) = sp4Mat5 A.1 * sp4Mat5 B.1 - sp4Mat5 B.1 * sp4Mat5 A.1 := by
      ext a b
      have hvec : sp4VecAction (A.1 * B.1 - B.1 * A.1) (Pi.single b 1) =
          sp4VecAction A.1 (sp4VecAction B.1 (Pi.single b 1)) -
          sp4VecAction B.1 (sp4VecAction A.1 (Pi.single b 1)) := by
        have hsub : ∀ Z₁ Z₂, extractSympZ (Z₁ - Z₂) = extractSympZ Z₁ - extractSympZ Z₂ := by
          intro Z₁ Z₂; ext k; fin_cases k <;> simp [extractSympZ] <;> ring
        have hsz : ∀ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
            (hM : M ∈ LieAlgebra.Symplectic.sp (Fin 2) ℝ) v,
            sympZ (sp4VecAction M v) = M * sympZ v + sympZ v * Mᵀ := fun M hM v =>
          sp4_preserves_sympZ hM v
        change extractSympZ ((A.1 * B.1 - B.1 * A.1) * sympZ (Pi.single b 1) +
            sympZ (Pi.single b 1) * (A.1 * B.1 - B.1 * A.1)ᵀ) =
          extractSympZ (A.1 * sympZ (sp4VecAction B.1 (Pi.single b 1)) +
            sympZ (sp4VecAction B.1 (Pi.single b 1)) * A.1ᵀ) -
          extractSympZ (B.1 * sympZ (sp4VecAction A.1 (Pi.single b 1)) +
            sympZ (sp4VecAction A.1 (Pi.single b 1)) * B.1ᵀ)
        rw [← hsub]
        congr 1
        rw [hsz _ B.2, hsz _ A.2, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
        noncomm_ring
      have hpt := congrFun hvec a
      rw [sp4Mat5, hpt, Pi.sub_apply]
      simp_rw [← sp4Mat5_mulVec]
      rw [Matrix.mulVec_single, Matrix.mulVec_single, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, MulOpposite.op_one, one_smul, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Matrix.sub_apply, Matrix.mul_apply, sp4Mat5]
    change Matrix.reindex s23Split s23Split (Matrix.fromBlocks (sp4Mat5 (A.1 * B.1 - B.1 * A.1)) 0 0 0) = _
    rw [h5, reindex_fromBlocks_sub, reindex_fromBlocks_mul, reindex_fromBlocks_mul]
    rfl

theorem sp4ToSo32_injective : Function.Injective sp4ToSo32 := by
  intro A B h
  rw [← sub_eq_zero, ← map_sub] at h
  set D := A - B
  obtain ⟨c, hc⟩ := sp4CoordEquiv.surjective D
  have hDc : D = sp4CoordEquiv c := hc.symm
  have hmat : ∀ a b : Fin 5, sp4Mat5 D.1 a b = 0 := fun a b => by
    have hm := congrFun (congrFun (congrArg Subtype.val h) (s23Split (Sum.inl a)))
      (s23Split (Sum.inl b))
    simpa [sp4ToSo32, Matrix.reindex_apply, Matrix.fromBlocks] using hm
  rw [hDc] at hmat
  have h10 := hmat 1 0
  have h01 := hmat 0 1
  have h20 := hmat 2 0
  have h30 := hmat 3 0
  have h40 := hmat 4 0
  have h21 := hmat 2 1
  have h31 := hmat 3 1
  have h41 := hmat 4 1
  have h32 := hmat 3 2
  have h42 := hmat 4 2
  have h43 := hmat 4 3
  simp only [sp4Mat5_apply, extractSympZ, sympZ, sp4CoordEquiv, LinearEquiv.coe_mk,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
    Fin.sum_univ_two] at h10 h01 h20 h30 h40 h21 h31 h41 h32 h42 h43
  simp at h10 h01 h20 h30 h40 h21 h31 h41 h32 h42 h43
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc6 : c 6 = 0 := by linarith
  have hc7 : c 7 = 0 := by linarith
  have hc8 : c 8 = 0 := by linarith
  have hc9 : c 9 = 0 := by linarith
  have hc0_all : c = 0 := by
    ext k; fin_cases k <;> simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
  have hD0 : D = 0 := by rw [hDc, hc0_all, map_zero]
  exact sub_eq_zero.mp hD0

/-- Explicit Lie algebra isomorphism `sp(4,ℝ) ≃ₗ⁅ℝ⁆ so(3,2)` inside `so24Subalgebra ⊂ so(5,5)`. -/
def sp4EquivSo32 : LieAlgebra.Symplectic.sp (Fin 2) ℝ ≃ₗ⁅ℝ⁆ so32Subalgebra :=
  have hfin : Module.finrank ℝ ↥(LieAlgebra.Symplectic.sp (Fin 2) ℝ) =
      Module.finrank ℝ ↥so32Subalgebra := by
    rw [finrank_sp4, so32_finrank]
  LieEquiv.ofBijective sp4ToSo32
    ⟨sp4ToSo32_injective,
     (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
       (f := sp4ToSo32.toLinearMap) hfin).mp sp4ToSo32_injective⟩

/-- Bridge to `FiveGradedSuperalgebraFamilies`: embed `sp(4,ℝ)` injectively as the even
bosonic Lie subalgebra inside `osp14Submodule` (`gl(2|1|2)`), whose `{0, +1, +2}` parabolic
sector carries the 5-graded super-Poincaré algebra (`superPoincareSubmodule`). -/
def sp4ToOsp14Complex :
    LieAlgebra.Symplectic.sp (Fin 2) ℝ →ₗ⁅ℝ⁆ GLThreeSector 2 1 2 ℂ where
  toFun A :=
    let A₁₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      (fun i j => (A.1 (Sum.inl i) (Sum.inl j) : ℂ))
    let A₁₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      (fun i j => (A.1 (Sum.inl i) (Sum.inr j) : ℂ))
    let A₂₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      (fun i j => (A.1 (Sum.inr i) (Sum.inl j) : ℂ))
    let A₂₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      (fun i j => (A.1 (Sum.inr i) (Sum.inr j) : ℂ))
    block3 A₁₁ 0 A₁₂ 0 0 0 A₂₁ 0 A₂₂
  map_add' A B := by
    dsimp only
    have hcoe : (A + B).1 = A.1 + B.1 := rfl
    rw [hcoe]
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> simp [block3]
  map_smul' r A := by
    dsimp only
    rw [SetLike.val_smul]
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [block3, Matrix.smul_apply, Complex.real_smul]
  map_lie' {A B} := by
    change block3 (fun i j => ((A.1 * B.1 - B.1 * A.1) (Sum.inl i) (Sum.inl j) : ℂ)) 0
        (fun i j => ((A.1 * B.1 - B.1 * A.1) (Sum.inl i) (Sum.inr j) : ℂ)) 0 0 0
        (fun i j => ((A.1 * B.1 - B.1 * A.1) (Sum.inr i) (Sum.inl j) : ℂ)) 0
        (fun i j => ((A.1 * B.1 - B.1 * A.1) (Sum.inr i) (Sum.inr j) : ℂ)) =
      block3 (fun i j => (A.1 (Sum.inl i) (Sum.inl j) : ℂ)) 0
          (fun i j => (A.1 (Sum.inl i) (Sum.inr j) : ℂ)) 0 0 0
          (fun i j => (A.1 (Sum.inr i) (Sum.inl j) : ℂ)) 0
          (fun i j => (A.1 (Sum.inr i) (Sum.inr j) : ℂ)) *
        block3 (fun i j => (B.1 (Sum.inl i) (Sum.inl j) : ℂ)) 0
          (fun i j => (B.1 (Sum.inl i) (Sum.inr j) : ℂ)) 0 0 0
          (fun i j => (B.1 (Sum.inr i) (Sum.inl j) : ℂ)) 0
          (fun i j => (B.1 (Sum.inr i) (Sum.inr j) : ℂ)) -
      block3 (fun i j => (B.1 (Sum.inl i) (Sum.inl j) : ℂ)) 0
          (fun i j => (B.1 (Sum.inl i) (Sum.inr j) : ℂ)) 0 0 0
          (fun i j => (B.1 (Sum.inr i) (Sum.inl j) : ℂ)) 0
          (fun i j => (B.1 (Sum.inr i) (Sum.inr j) : ℂ)) *
        block3 (fun i j => (A.1 (Sum.inl i) (Sum.inl j) : ℂ)) 0
          (fun i j => (A.1 (Sum.inl i) (Sum.inr j) : ℂ)) 0 0 0
          (fun i j => (A.1 (Sum.inr i) (Sum.inl j) : ℂ)) 0
          (fun i j => (A.1 (Sum.inr i) (Sum.inr j) : ℂ))
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [block3, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem sp4ToOsp14Complex_mem_osp14 (A : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    sp4ToOsp14Complex A ∈ osp14Submodule := by
  obtain ⟨c, hc⟩ := sp4CoordEquiv.surjective A
  have hAc : A = sp4CoordEquiv c := hc.symm
  subst hAc
  rw [mem_osp14Submodule_iff]
  dsimp [sp4ToOsp14Complex]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sp4CoordEquiv, blkmm, blkpp, block3, Matrix.fromBlocks]
  · ext i j; simp [blk00, block3]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sp4CoordEquiv, blkpm, block3, Matrix.fromBlocks]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [sp4CoordEquiv, blkmp, block3, Matrix.fromBlocks]
  · ext i j; simp [blkp0, blk0m, block3]
  · ext i j; simp [blkm0, blk0p, block3]

theorem sp4ToOsp14Complex_injective : Function.Injective sp4ToOsp14Complex := by
  intro A B h
  apply Subtype.ext; ext i j
  have hij := congrFun (congrFun h
    (match i with | Sum.inl p => Sum.inl p | Sum.inr p => Sum.inr (Sum.inr p)))
    (match j with | Sum.inl q => Sum.inl q | Sum.inr q => Sum.inr (Sum.inr q))
  rcases i with i | i <;> rcases j with j | j <;>
    simpa [sp4ToOsp14Complex, block3] using Complex.ofReal_inj.mp hij

/-- `osp(1|4)` `{+1, +1} ⊆ {+2}` super-Poincaré anticommutator closure from
`FiveGradedSuperalgebraFamilies`, paired with the real `sp(4,ℝ) ≃ so(3,2)` embedding. -/
theorem osp14_superPoincare_parabolic_bridge {M N : GLThreeSector 2 1 2 ℂ}
    (hM : M ∈ osp14Submodule) (hMg : M ∈ gradeP1Submodule 2 1 2 ℂ)
    (hN : N ∈ osp14Submodule) (hNg : N ∈ gradeP1Submodule 2 1 2 ℂ) :
    InfoGeometry.Algebra.SupergradedBracket.anticommutator M N ∈
      osp14Submodule ⊓ gradeP2Submodule 2 1 2 ℂ :=
  (osp14_gradeP1_anticomm_mem_gradeP2 hM hMg hN hNg).1

/-! ## Section 5: `sl(4,ℝ) ≃ₗ⁅ℝ⁆ so(3,3)` (`finrank = 15`) vs de Sitter `so(4,1)` (`finrank = 10`) -/

/-- Support `S33 = {0, 1, 2, 5, 6, 7}` carrying signature `(3,3)` inside `so(5,5)`. -/
def S33 : Finset (Fin 10) := {0, 1, 2, 5, 6, 7}

/-- `so(3,3) ≤ so(5,5)` (`finrank = 15`). -/
def so33Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S33

theorem so33Subalgebra_le_so55 : so33Subalgebra ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S33

theorem so33_finrank : Module.finrank ℝ ↥so33Subalgebra = 15 := by
  rw [so33Subalgebra, soBlockSubalgebra_finrank]
  decide

/-- Coordinate equivalence `(Fin 15 → ℝ) ≃ₗ[ℝ] LieAlgebra.SpecialLinear.sl (Fin 4) ℝ`. -/
def sl4CoordEquiv : (Fin 15 → ℝ) ≃ₗ[ℝ] LieAlgebra.SpecialLinear.sl (Fin 4) ℝ where
  toFun c :=
    ⟨!![ c 0,  c 1,  c 2,  c 3;
         c 4,  c 5,  c 6,  c 7;
         c 8,  c 9,  c 10, c 11;
         c 12, c 13, c 14, -(c 0 + c 5 + c 10) ], by
      have htr : Matrix.trace (!![ c 0,  c 1,  c 2,  c 3;
           c 4,  c 5,  c 6,  c 7;
           c 8,  c 9,  c 10, c 11;
           c 12, c 13, c 14, -(c 0 + c 5 + c 10) ] : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
        simp [Matrix.trace, Fin.sum_univ_four]
      exact htr⟩
  invFun A :=
    ![ A.1 0 0, A.1 0 1, A.1 0 2, A.1 0 3,
       A.1 1 0, A.1 1 1, A.1 1 2, A.1 1 3,
       A.1 2 0, A.1 2 1, A.1 2 2, A.1 2 3,
       A.1 3 0, A.1 3 1, A.1 3 2 ]
  left_inv c := by ext k; fin_cases k <;> rfl
  right_inv A := by
    have htr0 : Matrix.trace A.1 = 0 := A.2
    have htr : A.1 0 0 + A.1 1 1 + A.1 2 2 + A.1 3 3 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_four, add_assoc] using htr0
    have h33 : A.1 3 3 = -(A.1 0 0 + A.1 1 1 + A.1 2 2) := by linarith
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [h33]
  map_add' x y := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> (simp; first | done | ring)
  map_smul' r x := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> (simp; first | done | ring)

theorem finrank_sl4 : Module.finrank ℝ ↥(LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) = 15 := by
  rw [← sl4CoordEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Exterior Plücker wedge space `Λ² ℝ⁴` realized as `4 × 4` real skew-symmetric matrices. -/
def pluckerZ (x : Fin 6 → ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let a : ℝ := x 0 + x 3
  let d : ℝ := x 0 - x 3
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![x 1 + x 2, x 4 + x 5; x 4 - x 5, x 1 - x 2]
  Matrix.fromBlocks (a • J₂) B (-Bᵀ) (d • J₂)

def extractPluckerZ (Z : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Fin 6 → ℝ
  | 0 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inl 1) + Z (Sum.inr 0) (Sum.inr 1))
  | 1 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inr 0) + Z (Sum.inl 1) (Sum.inr 1))
  | 2 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inr 0) - Z (Sum.inl 1) (Sum.inr 1))
  | 3 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inl 1) - Z (Sum.inr 0) (Sum.inr 1))
  | 4 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inr 1) + Z (Sum.inl 1) (Sum.inr 0))
  | 5 => (1 / 2 : ℝ) * (Z (Sum.inl 0) (Sum.inr 1) - Z (Sum.inl 1) (Sum.inr 0))

private def fin2Sum2EquivFin4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  finSumFinEquiv.trans (finCongr (by norm_num : 2 + 2 = 4))

private def s33Split : Fin 6 ⊕ Fin 4 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl 0 => 0
    | Sum.inl 1 => 5
    | Sum.inl 2 => 1
    | Sum.inl 3 => 6
    | Sum.inl 4 => 2
    | Sum.inl 5 => 7
    | Sum.inr 0 => 3
    | Sum.inr 1 => 4
    | Sum.inr 2 => 8
    | Sum.inr 3 => 9
  invFun k := match k with
    | 0 => Sum.inl 0
    | 1 => Sum.inl 2
    | 2 => Sum.inl 4
    | 3 => Sum.inr 0
    | 4 => Sum.inr 1
    | 5 => Sum.inl 1
    | 6 => Sum.inl 3
    | 7 => Sum.inl 5
    | 8 => Sum.inr 2
    | 9 => Sum.inr 3
  left_inv s := by rcases s with a | a <;> fin_cases a <;> rfl
  right_inv k := by fin_cases k <;> rfl

lemma sl4_preserves_pluckerZ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (x : Fin 6 → ℝ) :
    pluckerZ (extractPluckerZ (A * pluckerZ x + pluckerZ x * Aᵀ)) =
      A * pluckerZ x + pluckerZ x * Aᵀ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [pluckerZ, extractPluckerZ, Matrix.fromBlocks, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

def sl4VecAction (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  extractPluckerZ (A * pluckerZ x + pluckerZ x * Aᵀ)

def sl4Mat6 (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => sl4VecAction A (Pi.single j 1) i

private lemma sl4Mat6_apply (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (i j : Fin 6) :
    sl4Mat6 A i j = extractPluckerZ (A * pluckerZ (Pi.single j 1) + pluckerZ (Pi.single j 1) * Aᵀ) i := rfl

private lemma reindex_fin2Sum2_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 2 ⊕ Fin 2) :
    Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm M x y =
      M (fin2Sum2EquivFin4 x) (fin2Sum2EquivFin4 y) := rfl

lemma sl4Mat6_mulVec (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (x : Fin 6 → ℝ) :
    sl4Mat6 A *ᵥ x = sl4VecAction A x := by
  ext i
  have hx : x = ∑ j : Fin 6, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ u w, sl4VecAction A (u + w) = sl4VecAction A u + sl4VecAction A w := fun u w => by
    have hz : pluckerZ (u + w) = pluckerZ u + pluckerZ w := by
      ext a b; rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;> simp [pluckerZ, Matrix.fromBlocks] <;> ring
    ext k; fin_cases k <;>
      simp [sl4VecAction, extractPluckerZ, hz, mul_add, add_mul] <;> ring
  have hsm : ∀ r : ℝ, ∀ u, sl4VecAction A (r • u) = r • sl4VecAction A u := fun r u => by
    have hz : pluckerZ (r • u) = r • pluckerZ u := by
      ext a b; rcases a with a | a <;> rcases b with b | b <;>
        fin_cases a <;> fin_cases b <;> simp [pluckerZ, Matrix.fromBlocks] <;> ring
    ext k; fin_cases k <;>
      simp [sl4VecAction, extractPluckerZ, hz] <;> ring
  have hsum : ∀ s : Finset (Fin 6), ∀ f : Fin 6 → (Fin 6 → ℝ),
      sl4VecAction A (∑ j ∈ s, f j) = ∑ j ∈ s, sl4VecAction A (f j) := by
    intro s f; classical
    induction s using Finset.induction with
    | empty =>
      have hp0 : pluckerZ (0 : Fin 6 → ℝ) = 0 := by
        ext a b; rcases a with a | a <;> rcases b with b | b <;>
          fin_cases a <;> fin_cases b <;> simp [pluckerZ, Matrix.fromBlocks]
      ext k
      rw [Finset.sum_empty, sl4VecAction, hp0, mul_zero, zero_mul, add_zero]
      fin_cases k <;> simp [extractPluckerZ]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, hlin, ih]
  conv_rhs => rw [hx, hsum]
  simp only [Finset.sum_apply, hsm, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sl4Mat6, mul_comm]

lemma sl4Mat6_mem_so33 {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) :
    let A' := Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A
    Matrix.reindex s33Split s33Split (Matrix.fromBlocks (sl4Mat6 A') 0 0 0) ∈ so33Subalgebra := by
  intro A'
  have htr : A' (Sum.inr 1) (Sum.inr 1) =
      -(A' (Sum.inl 0) (Sum.inl 0) + A' (Sum.inl 1) (Sum.inl 1) +
        A' (Sum.inr 0) (Sum.inr 0)) := by
    have h0 : Matrix.trace A = 0 := hA
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_four] at h0
    have ha0 : A' (Sum.inl 0) (Sum.inl 0) = A 0 0 := rfl
    have ha1 : A' (Sum.inl 1) (Sum.inl 1) = A 1 1 := rfl
    have ha2 : A' (Sum.inr 0) (Sum.inr 0) = A 2 2 := rfl
    have ha3 : A' (Sum.inr 1) (Sum.inr 1) = A 3 3 := rfl
    linarith
  have hsign33 : ∀ x : Fin 6, sign55 (s33Split (Sum.inl x)) = ![1, -1, 1, -1, 1, -1] x := fun x => by
    fin_cases x <;> simp [sign55, s33Split]
  refine ⟨?_, ?_⟩
  · dsimp [IsSO55KreinMatrix, J55_eq_diagonal_sign55]
    ext i j
    rw [Matrix.add_apply, mul_diagonal_apply, diagonal_mul_apply,
      Matrix.transpose_apply, Matrix.zero_apply]
    rcases hi : s33Split.symm i with a | a <;> rcases hj : s33Split.symm j with b | b
    · have hi' : i = s33Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = s33Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      fin_cases a <;> fin_cases b <;>
        (simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, sl4Mat6_apply, extractPluckerZ, pluckerZ,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fintype.sum_sum_type, Fin.sum_univ_two, hsign33, htr];
         simp;
         first | done | ring)
    · simp [Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
    · simp [Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
    · simp [Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
  · intro i j hij
    rcases hi : s33Split.symm i with a | a <;> rcases hj : s33Split.symm j with b | b
    · exfalso
      have hi' : i = s33Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = s33Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      rcases hij with h1 | h2
      · fin_cases a <;> exact h1 (by simp [s33Split, S33])
      · fin_cases b <;> exact h2 (by simp [s33Split, S33])
    · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
    · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]
    · simp [Matrix.reindex_apply, Matrix.fromBlocks, (Equiv.symm_apply_eq _).mp hi,
        (Equiv.symm_apply_eq _).mp hj]

/-- Lie algebra homomorphism `sl(4,ℝ) →ₗ⁅ℝ⁆ so(3,3)` (`so33Subalgebra`). -/
def sl4ToSo33 : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ →ₗ⁅ℝ⁆ so33Subalgebra where
  toFun A :=
    let A' := Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1
    ⟨Matrix.reindex s33Split s33Split (Matrix.fromBlocks (sl4Mat6 A') 0 0 0),
      sl4Mat6_mem_so33 A.2⟩
  map_add' A B := by
    apply Subtype.ext
    have h6 : sl4Mat6 (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm (A + B).1) =
        sl4Mat6 (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1) +
        sl4Mat6 (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm B.1) := by
      ext a b
      have hre : Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm (A.1 + B.1) =
          Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1 +
          Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm B.1 := by
        ext p q; rfl
      have hadd : ∀ Z₁ Z₂, extractPluckerZ (Z₁ + Z₂) = extractPluckerZ Z₁ + extractPluckerZ Z₂ := by
        intro Z₁ Z₂; ext k; fin_cases k <;> simp [extractPluckerZ] <;> ring
      have h : (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1 +
            Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm B.1) *
              pluckerZ (Pi.single b 1) +
            pluckerZ (Pi.single b 1) *
              (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1 +
                Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm B.1)ᵀ =
          (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1 * pluckerZ (Pi.single b 1) +
            pluckerZ (Pi.single b 1) *
              (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1)ᵀ) +
          (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm B.1 * pluckerZ (Pi.single b 1) +
            pluckerZ (Pi.single b 1) *
              (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm B.1)ᵀ) := by
        rw [Matrix.transpose_add, add_mul, mul_add]; abel
      have hcoe : (A + B).1 = A.1 + B.1 := rfl
      rw [hcoe, hre]
      change extractPluckerZ _ a = extractPluckerZ _ a + extractPluckerZ _ a
      rw [h, hadd]; rfl
    change Matrix.reindex s33Split s33Split
        (Matrix.fromBlocks (sl4Mat6 (Matrix.reindex fin2Sum2EquivFin4.symm
          fin2Sum2EquivFin4.symm (A + B).1)) 0 0 0) = _
    rw [h6, reindex_fromBlocks_add]
    rfl
  map_smul' r A := by
    apply Subtype.ext
    have h6 : sl4Mat6 (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm (r • A).1) =
        r • sl4Mat6 (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1) := by
      ext a b
      have hre : Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm (r • A.1) =
          r • Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1 := by
        ext p q; rfl
      have hsm : ∀ (c : ℝ) Z, extractPluckerZ (c • Z) = c • extractPluckerZ Z := by
        intro c Z; ext k; fin_cases k <;> simp [extractPluckerZ, Matrix.smul_apply] <;> ring
      have h : (r • Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1) *
              pluckerZ (Pi.single b 1) +
            pluckerZ (Pi.single b 1) *
              (r • Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1)ᵀ =
          r • (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1 *
                pluckerZ (Pi.single b 1) +
              pluckerZ (Pi.single b 1) *
                (Matrix.reindex fin2Sum2EquivFin4.symm fin2Sum2EquivFin4.symm A.1)ᵀ) := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      rw [SetLike.val_smul, hre]
      change extractPluckerZ _ a = r • extractPluckerZ _ a
      rw [h, hsm]; rfl
    change Matrix.reindex s33Split s33Split
        (Matrix.fromBlocks (sl4Mat6 (Matrix.reindex fin2Sum2EquivFin4.symm
          fin2Sum2EquivFin4.symm (r • A).1)) 0 0 0) = _
    rw [h6, reindex_fromBlocks_smul]
    rfl
  map_lie' {A B} := by
    apply Subtype.ext
    let R := Matrix.reindexAlgEquiv ℝ ℝ fin2Sum2EquivFin4.symm
    have hR : R (A.1 * B.1 - B.1 * A.1) = R A.1 * R B.1 - R B.1 * R A.1 := by
      simp [map_sub, map_mul]
    have h6 : sl4Mat6 (R (A.1 * B.1 - B.1 * A.1)) =
        sl4Mat6 (R A.1) * sl4Mat6 (R B.1) - sl4Mat6 (R B.1) * sl4Mat6 (R A.1) := by
      rw [hR]
      ext a b
      have hvec : sl4VecAction (R A.1 * R B.1 - R B.1 * R A.1) (Pi.single b 1) =
          sl4VecAction (R A.1) (sl4VecAction (R B.1) (Pi.single b 1)) -
          sl4VecAction (R B.1) (sl4VecAction (R A.1) (Pi.single b 1)) := by
        have hsub : ∀ Z₁ Z₂, extractPluckerZ (Z₁ - Z₂) = extractPluckerZ Z₁ - extractPluckerZ Z₂ := by
          intro Z₁ Z₂; ext k; fin_cases k <;> simp [extractPluckerZ] <;> ring
        have hpz : ∀ (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) v,
            pluckerZ (sl4VecAction M v) = M * pluckerZ v + pluckerZ v * Mᵀ := fun M v =>
          sl4_preserves_pluckerZ M v
        change extractPluckerZ ((R A.1 * R B.1 - R B.1 * R A.1) * pluckerZ (Pi.single b 1) +
            pluckerZ (Pi.single b 1) * (R A.1 * R B.1 - R B.1 * R A.1)ᵀ) =
          extractPluckerZ (R A.1 * pluckerZ (sl4VecAction (R B.1) (Pi.single b 1)) +
            pluckerZ (sl4VecAction (R B.1) (Pi.single b 1)) * (R A.1)ᵀ) -
          extractPluckerZ (R B.1 * pluckerZ (sl4VecAction (R A.1) (Pi.single b 1)) +
            pluckerZ (sl4VecAction (R A.1) (Pi.single b 1)) * (R B.1)ᵀ)
        rw [← hsub]
        congr 1
        rw [hpz (R B.1), hpz (R A.1), Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
        noncomm_ring
      have hpt := congrFun hvec a
      rw [sl4Mat6, hpt, Pi.sub_apply]
      simp_rw [← sl4Mat6_mulVec]
      rw [Matrix.mulVec_single, Matrix.mulVec_single, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, MulOpposite.op_one, one_smul, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Matrix.sub_apply, Matrix.mul_apply, sl4Mat6]
    change Matrix.reindex s33Split s33Split
        (Matrix.fromBlocks (sl4Mat6 (R (A.1 * B.1 - B.1 * A.1))) 0 0 0) = _
    rw [h6, reindex_fromBlocks_sub, reindex_fromBlocks_mul, reindex_fromBlocks_mul]
    rfl

theorem sl4ToSo33_injective : Function.Injective sl4ToSo33 := by
  intro A B h
  rw [← sub_eq_zero, ← map_sub] at h
  set D := A - B
  obtain ⟨c, hc⟩ := sl4CoordEquiv.surjective D
  have hDc : D = sl4CoordEquiv c := hc.symm
  have hmat : ∀ a b : Fin 6, sl4Mat6 (Matrix.reindex fin2Sum2EquivFin4.symm
      fin2Sum2EquivFin4.symm D.1) a b = 0 := fun a b => by
    have hm := congrFun (congrFun (congrArg Subtype.val h) (s33Split (Sum.inl a)))
      (s33Split (Sum.inl b))
    simpa [sl4ToSo33, Matrix.reindex_apply, Matrix.fromBlocks] using hm
  rw [hDc] at hmat
  have h30 := hmat 3 0
  have h21 := hmat 2 1
  have h10 := hmat 1 0
  have h20 := hmat 2 0
  have h40 := hmat 4 0
  have h50 := hmat 5 0
  have h31 := hmat 3 1
  have h41 := hmat 4 1
  have h51 := hmat 5 1
  have h32 := hmat 3 2
  have h42 := hmat 4 2
  have h52 := hmat 5 2
  have h43 := hmat 4 3
  have h53 := hmat 5 3
  have h34 := hmat 3 4
  have h54 := hmat 5 4
  have h35 := hmat 3 5
  have hfe0 : fin2Sum2EquivFin4 (Sum.inl 0) = (0 : Fin 4) := rfl
  have hfe1 : fin2Sum2EquivFin4 (Sum.inl 1) = (1 : Fin 4) := rfl
  have hfe2 : fin2Sum2EquivFin4 (Sum.inr 0) = (2 : Fin 4) := rfl
  have hfe3 : fin2Sum2EquivFin4 (Sum.inr 1) = (3 : Fin 4) := rfl
  simp only [sl4Mat6_apply, extractPluckerZ, pluckerZ, sl4CoordEquiv, LinearEquiv.coe_mk,
    reindex_fin2Sum2_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_sum_type,
    Fin.sum_univ_two, hfe0, hfe1, hfe2, hfe3] at h30 h21 h10 h20 h40 h50 h31 h41 h51 h32 h42 h52 h43 h53 h34 h54 h35
  simp at h30 h21 h10 h20 h40 h50 h31 h41 h51 h32 h42 h52 h43 h53 h34 h54 h35
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc6 : c 6 = 0 := by linarith
  have hc7 : c 7 = 0 := by linarith
  have hc8 : c 8 = 0 := by linarith
  have hc9 : c 9 = 0 := by linarith
  have hc10 : c 10 = 0 := by linarith
  have hc11 : c 11 = 0 := by linarith
  have hc12 : c 12 = 0 := by linarith
  have hc13 : c 13 = 0 := by linarith
  have hc14 : c 14 = 0 := by linarith
  have hc0_all : c = 0 := by
    ext k; fin_cases k <;>
      simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14]
  have hD0 : D = 0 := by rw [hDc, hc0_all, map_zero]
  exact sub_eq_zero.mp hD0

/-- Explicit Lie algebra isomorphism `sl(4,ℝ) ≃ₗ⁅ℝ⁆ so(3,3)` (`so33Subalgebra`, `finrank = 15`). -/
def sl4EquivSo33 : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ ≃ₗ⁅ℝ⁆ so33Subalgebra :=
  have hfin : Module.finrank ℝ ↥(LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) =
      Module.finrank ℝ ↥so33Subalgebra := by
    rw [finrank_sl4, so33_finrank]
  LieEquiv.ofBijective sl4ToSo33
    ⟨sl4ToSo33_injective,
     (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
       (f := sl4ToSo33.toLinearMap) hfin).mp sl4ToSo33_injective⟩

/-- Support `S41 = {0, 1, 2, 3, 5}` carrying de Sitter signature `(4,1)` inside `so(5,5)`. -/
def S41 : Finset (Fin 10) := {0, 1, 2, 3, 5}

/-- De Sitter Lie subalgebra `so(4,1) ≤ so(5,5)` (`finrank = 10`). -/
def so41Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S41

theorem so41Subalgebra_le_so55 : so41Subalgebra ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S41

theorem so41_finrank : Module.finrank ℝ ↥so41Subalgebra = 10 := by
  rw [so41Subalgebra, soBlockSubalgebra_finrank]
  decide

/-- `so(3,3)` and `so(4,1)` are not isomorphic as real Lie algebras (`dim 15 ≠ 10`). -/
theorem so33_not_lieEquiv_so41 : IsEmpty (↥so33Subalgebra ≃ₗ⁅ℝ⁆ ↥so41Subalgebra) := by
  refine ⟨fun e => ?_⟩
  have h := e.toLinearEquiv.finrank_eq
  rw [so33_finrank, so41_finrank] at h
  omega

/-- Killing form formula `killingForm ℝ (soBlockSubalgebra S) X X = 3 * Matrix.trace (X.1 * X.1)`
for any 5-element support `S : Finset (Fin 10)`. -/
private theorem killingForm_soBlock5_eq {S : Finset (Fin 10)} (hcard : S.card = 5)
    (X : ↥(soBlockSubalgebra S)) :
    killingForm ℝ ↥(soBlockSubalgebra S) X X =
      (3 : ℝ) * Matrix.trace (X.1 * X.1) := by
  classical
  let b : Module.Basis (blockUpperPair S) ℝ ↥(soBlockSubalgebra S) :=
    (Pi.basisFun ℝ (blockUpperPair S)).map (blockCoordEquiv S)
  rw [killingForm_apply_apply]
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  rw [Matrix.trace]
  have hrepr : ∀ p : blockUpperPair S,
      b.repr (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X
        (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X (b p))) p =
      (X.1 * X.1) p.1.1 p.1.1 + (X.1 * X.1) p.1.2 p.1.2 -
        2 * (X.1 p.1.1 p.1.2 * X.1 p.1.2 p.1.1) := by
    intro p
    have hbp : (b p).1 = blockEncodeMatrix S (Pi.single p (1 : ℝ)) := rfl
    have hcoord : ∀ Y : ↥(soBlockSubalgebra S), b.repr Y p = Y.1 p.1.1 p.1.2 := fun Y => by
      change ((blockCoordEquiv S).symm Y) p = _
      rfl
    rw [hcoord]
    have hlie : (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X
        (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X (b p))).1 =
        X.1 * (X.1 * (b p).1 - (b p).1 * X.1) - (X.1 * (b p).1 - (b p).1 * X.1) * X.1 := rfl
    rw [hlie]
    set a := p.1.1
    set c := p.1.2
    have haS : a ∈ S := p.2.1
    have hcS : c ∈ S := p.2.2.1
    have hac : a < c := p.2.2.2
    have hne : a ≠ c := ne_of_lt hac
    have hb_entry : ∀ r s : Fin 10,
        (b p).1 r s = if r = a ∧ s = c then 1
          else if r = c ∧ s = a then -(sign55 a * sign55 c) else 0 := by
      intro r s
      rw [hbp, blockEncodeMatrix]
      by_cases hr : r ∈ S <;> by_cases hs : s ∈ S
      · simp only [hr, hs, ↓reduceDIte]
        rcases lt_trichotomy r s with hrs | rfl | hsr
        · simp only [hrs, ↓reduceDIte]
          by_cases hrac : r = a ∧ s = c
          · rcases hrac with ⟨rfl, rfl⟩
            have hpeq : (⟨(a, c), hr, hs, hrs⟩ : blockUpperPair S) = p := Subtype.ext rfl
            rw [hpeq, Pi.single_eq_same]
            simp
          · have hrca : ¬ (r = c ∧ s = a) := fun ⟨h1, h2⟩ => by omega
            have hpne : (⟨(r, s), hr, hs, hrs⟩ : blockUpperPair S) ≠ p := fun h =>
              hrac ⟨congrArg (fun q => q.1.1) h, congrArg (fun q => q.1.2) h⟩
            simp only [Pi.single, Function.update, hrac, hrca, ↓reduceIte]
            exact dite_eq_right (fun h => hpne (Subtype.ext (congrArg Subtype.val h)))
        · have h1 : ¬ (r = a ∧ r = c) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
          have h2 : ¬ (r = c ∧ r = a) := fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)
          simp [h1, h2]
        · have hnot : ¬ r < s := not_lt_of_gt hsr
          simp only [hsr, ↓reduceDIte, hnot]
          by_cases hrca : r = c ∧ s = a
          · rcases hrca with ⟨rfl, rfl⟩
            have hpeq : (⟨(a, c), hs, hr, hsr⟩ : blockUpperPair S) = p := Subtype.ext rfl
            have h1 : ¬ (c = a ∧ a = c) := fun ⟨h1, _⟩ => hne h1.symm
            rw [hpeq, Pi.single_eq_same]
            simp [h1]; ring
          · have hrac : ¬ (r = a ∧ s = c) := fun ⟨h1, h2⟩ => by omega
            have hpne : (⟨(s, r), hs, hr, hsr⟩ : blockUpperPair S) ≠ p := fun h =>
              hrca ⟨congrArg (fun q => q.1.2) h, congrArg (fun q => q.1.1) h⟩
            simp only [Pi.single, Function.update, hrac, hrca, ↓reduceIte]
            exact mul_eq_zero_of_right _
              (dite_eq_right (fun h => hpne (Subtype.ext (congrArg Subtype.val h))))
      · have h1 : ¬ (r = a ∧ s = c) := fun ⟨h1, h2⟩ => hs (h2 ▸ hcS)
        have h2 : ¬ (r = c ∧ s = a) := fun ⟨h1, h2⟩ => hs (h2 ▸ haS)
        simp [hs, h1, h2]
      · have h1 : ¬ (r = a ∧ s = c) := fun ⟨h1, h2⟩ => hr (h1 ▸ haS)
        have h2 : ¬ (r = c ∧ s = a) := fun ⟨h1, h2⟩ => hr (h1 ▸ hcS)
        simp [hr, h1, h2]
      · have h1 : ¬ (r = a ∧ s = c) := fun ⟨h1, h2⟩ => hr (h1 ▸ haS)
        have h2 : ¬ (r = c ∧ s = a) := fun ⟨h1, h2⟩ => hr (h1 ▸ hcS)
        simp [hr, h1, h2]
    have hXaa : X.1 a a = 0 := isSO55KreinMatrix_diag_zero X.2.1 a
    have hXcc : X.1 c c = 0 := isSO55KreinMatrix_diag_zero X.2.1 c
    have hXca : X.1 c a = -(sign55 a * sign55 c) * X.1 a c :=
      isSO55KreinMatrix_entry_swap X.2.1 a c
    have h1 : (X.1 * (X.1 * (b p).1)) a c = (X.1 * X.1) a a := by
      rw [← mul_assoc, Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [hb_entry]; simp
      · intro k _ hka
        rw [hb_entry]
        split_ifs with h1 h2
        · exact absurd h1.1 hka
        · exact absurd h2.2 hne.symm
        · simp
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    have h2 : ((b p).1 * (X.1 * X.1)) a c = (X.1 * X.1) c c := by
      rw [Matrix.mul_apply, Finset.sum_eq_single c]
      · rw [hb_entry]
        split_ifs with h1 h2
        · simp
        · exact absurd h2.1 hne
        · exact absurd ⟨rfl, rfl⟩ h1
      · intro k _ hkc
        rw [hb_entry]
        split_ifs with h1 h2
        · exact absurd h1.2 hkc
        · exact absurd h2.1 hne
        · simp
      · intro hc; exact False.elim (hc (Finset.mem_univ c))
    have h3 : (X.1 * (b p).1 * X.1) a c = -(sign55 a * sign55 c) * (X.1 a c * X.1 a c) := by
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin 10, (X.1 * (b p).1) a k * X.1 k c =
          if k = c then X.1 a a * X.1 c c
          else if k = a then (X.1 a c * (-(sign55 a * sign55 c))) * X.1 a c else 0 := by
        intro k
        rw [Matrix.mul_apply]
        by_cases hkc : k = c
        · subst hkc
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single a]
          · rw [hb_entry]; simp
          · intro l _ hla
            rw [hb_entry]
            split_ifs with h1 h2
            · exact absurd h1.1 hla
            · exact absurd h2.2 hne.symm
            · simp
          · intro ha; exact False.elim (ha (Finset.mem_univ a))
        · by_cases hka : k = a
          · subst hka
            simp only [hne, ↓reduceIte]
            rw [Finset.sum_eq_single c]
            · rw [hb_entry]
              split_ifs with h1 h2
              · exact absurd h1.1 hne.symm
              · simp
              · exact absurd ⟨rfl, rfl⟩ h2
            · intro l _ hlc
              rw [hb_entry]
              split_ifs with h1 h2
              · exact absurd h1.2 hne
              · exact absurd h2.1 hlc
              · simp
            · intro hc; exact False.elim (hc (Finset.mem_univ c))
          · rw [Finset.sum_eq_zero]
            · simp [hkc, hka]
            · intro l _
              rw [hb_entry l k]
              have ha1 : ¬ (l = a ∧ k = c) := fun ⟨_, h⟩ => hkc h
              have hc2 : ¬ (l = c ∧ k = a) := fun ⟨_, h⟩ => hka h
              simp [ha1, hc2]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a]
      · simp [hne]; ring
      · intro k _ hka
        by_cases hkc : k = c
        · subst hkc; simp [hXaa, hXcc]
        · simp [hkc, hka]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    have hmat_eq : (X.1 * (X.1 * (b p).1 - (b p).1 * X.1) -
        (X.1 * (b p).1 - (b p).1 * X.1) * X.1) a c =
        (X.1 * (X.1 * (b p).1)) a c - 2 * (X.1 * (b p).1 * X.1) a c +
          ((b p).1 * (X.1 * X.1)) a c := by
      simp only [mul_sub, sub_mul, Matrix.sub_apply, Matrix.mul_assoc]
      ring
    rw [hmat_eq, h1, h2, h3, hXca]
    ring
  have hsum_repr : (∑ p : blockUpperPair S,
      b.repr (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X
        (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X (b p))) p) =
      (∑ p : blockUpperPair S, ((X.1 * X.1) p.1.1 p.1.1 + (X.1 * X.1) p.1.2 p.1.2)) -
        ∑ p : blockUpperPair S, 2 * (X.1 p.1.1 p.1.2 * X.1 p.1.2 p.1.1) := by
    simp_rw [hrepr, Finset.sum_sub_distrib]
  have hpair_sum : ∀ g : Fin 10 → Fin 10 → ℝ, (∀ i j, g i j = g j i) → (∀ i, g i i = 0) →
      (∑ p : blockUpperPair S, g p.1.1 p.1.2) =
        (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, g i j := by
    intro g hsymm hzero
    let pairs := (S ×ˢ S).filter (fun q : Fin 10 × Fin 10 => q.1 < q.2)
    have hbij : (∑ p : blockUpperPair S, g p.1.1 p.1.2) = ∑ q ∈ pairs, g q.1 q.2 := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.2.1, p.2.2.1⟩, p.2.2.2⟩
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨⟨q, hq.1.1, hq.1.2, hq.2⟩, Finset.mem_univ _, rfl⟩
      · intro p _; rfl
    rw [hbij]
    let pairsRev := (S ×ˢ S).filter (fun q : Fin 10 × Fin 10 => q.2 < q.1)
    have hrev : (∑ q ∈ pairs, g q.1 q.2) = ∑ q ∈ pairsRev, g q.1 q.2 := by
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
      · intro q₁ _ q₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩
      · intro q _; exact hsymm q.1 q.2
    have hpart : (∑ q ∈ S ×ˢ S, g q.1 q.2) =
        (∑ q ∈ pairs, g q.1 q.2) + (∑ q ∈ pairsRev, g q.1 q.2) := by
      have hdisj : Disjoint pairs pairsRev := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rw [Finset.mem_filter] at hq1 hq2
        exact lt_asymm hq1.2 hq2.2
      have hsub : pairs ∪ pairsRev ⊆ S ×ˢ S := by
        intro q hq
        rcases Finset.mem_union.mp hq with hq | hq <;> exact (Finset.mem_filter.mp hq).1
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset hsub ?_
      intro q hq hnot
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, not_or] at hnot
      have hlt1 : ¬ q.1 < q.2 := fun h => hnot.1 ⟨hq, h⟩
      have hlt2 : ¬ q.2 < q.1 := fun h => hnot.2 ⟨hq, h⟩
      have heq : q.1 = q.2 := le_antisymm (not_lt.mp hlt2) (not_lt.mp hlt1)
      rw [heq, hzero]
    rw [← hrev] at hpart
    rw [Finset.sum_product'] at hpart
    linarith
  have h1_sum : (∑ p : blockUpperPair S, ((X.1 * X.1) p.1.1 p.1.1 + (X.1 * X.1) p.1.2 p.1.2)) =
      4 * Matrix.trace (X.1 * X.1) := by
    let g : Fin 10 → Fin 10 → ℝ := fun i j =>
      if i = j then 0 else (X.1 * X.1) i i + (X.1 * X.1) j j
    have hg_eq : ∀ p : blockUpperPair S,
        (X.1 * X.1) p.1.1 p.1.1 + (X.1 * X.1) p.1.2 p.1.2 = g p.1.1 p.1.2 := fun p => by
      simp [g, ne_of_lt p.2.2.2]
    simp_rw [hg_eq]
    rw [hpair_sum g (fun i j => by by_cases hij : i = j <;> simp [g, hij, eq_comm, add_comm])
      (fun i => by simp [g])]
    have hsumS : (∑ i ∈ S, ∑ j ∈ S, g i j) = 2 * (4 * ∑ i ∈ S, (X.1 * X.1) i i) := by
      have hinner : ∀ i ∈ S, (∑ j ∈ S, g i j) =
          (4 : ℝ) * (X.1 * X.1) i i + (∑ j ∈ S, (X.1 * X.1) j j) - (X.1 * X.1) i i := by
        intro i hi
        have hgi : ∀ j ∈ S, g i j = ((X.1 * X.1) i i + (X.1 * X.1) j j) -
            (if j = i then (X.1 * X.1) i i + (X.1 * X.1) i i else 0) := by
          intro j _
          by_cases hji : j = i
          · subst hji; simp [g]
          · simp [g, Ne.symm hji, hji]
        rw [Finset.sum_congr rfl hgi, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, hcard,
          Finset.sum_ite_eq' S i (fun _ => (X.1 * X.1) i i + (X.1 * X.1) i i),
          ite_eq_left_iff.mpr (fun h => absurd hi h)]
        ring
      rw [Finset.sum_congr rfl hinner]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
        ← Finset.mul_sum]
      ring
    have htr : Matrix.trace (X.1 * X.1) = ∑ i ∈ S, (X.1 * X.1) i i := by
      rw [Matrix.trace]
      simp_rw [Matrix.diag_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro i _ hi
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [X.2.2 i k (Or.inl hi), zero_mul]
    rw [hsumS, ← htr]
    ring
  have h2_sum : (∑ p : blockUpperPair S, 2 * (X.1 p.1.1 p.1.2 * X.1 p.1.2 p.1.1)) =
      Matrix.trace (X.1 * X.1) := by
    let g : Fin 10 → Fin 10 → ℝ := fun i j => 2 * (X.1 i j * X.1 j i)
    change (∑ p : blockUpperPair S, g p.1.1 p.1.2) = _
    rw [hpair_sum g (fun i j => by dsimp [g]; ring)
      (fun i => by dsimp [g]; rw [isSO55KreinMatrix_diag_zero X.2.1 i]; ring)]
    have htr : Matrix.trace (X.1 * X.1) = ∑ i ∈ S, ∑ j ∈ S, X.1 i j * X.1 j i := by
      rw [Matrix.trace]
      simp_rw [Matrix.diag_apply]
      have hz_i : ∀ i ∉ S, (X.1 * X.1) i i = 0 := fun i hi => by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by rw [X.2.2 i k (Or.inl hi), zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => hz_i i hi)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro j _ hj
      rw [X.2.2 i j (Or.inr hj), zero_mul]
    rw [htr]
    simp_rw [g, ← Finset.mul_sum]
    ring
  have hcomp : ∀ p : blockUpperPair S,
      (Matrix.of (fun j i => b.repr (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X
        (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X (b i))) j)) p p =
      b.repr (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X
        (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X (b p))) p := fun p => rfl
  change (∑ p : blockUpperPair S,
      (LinearMap.toMatrix b b (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X ∘ₗ
        LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X)) p p) = _
  have hmat_diag : ∀ p : blockUpperPair S,
      (LinearMap.toMatrix b b (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X ∘ₗ
        LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X)) p p =
      b.repr (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X
        (LieAlgebra.ad ℝ ↥(soBlockSubalgebra S) X (b p))) p := fun p => by
    simp [LinearMap.toMatrix_apply]
  simp_rw [hmat_diag]
  rw [hsum_repr, h1_sum, h2_sum]
  ring

private lemma killingForm_map_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [Module.Finite ℝ L₁] [Module.Free ℝ L₁]
    [Module.Finite ℝ L₂] [Module.Free ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (x : L₁) :
    killingForm ℝ L₂ (e x) (e x) = killingForm ℝ L₁ x x := by
  rw [killingForm_apply_apply, killingForm_apply_apply]
  have hconj : LieAlgebra.ad ℝ L₂ (e x) ∘ₗ LieAlgebra.ad ℝ L₂ (e x) =
      e.toLinearEquiv.toLinearMap ∘ₗ
        (LieAlgebra.ad ℝ L₁ x ∘ₗ LieAlgebra.ad ℝ L₁ x) ∘ₗ
        e.toLinearEquiv.symm.toLinearMap := by
    ext y
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply]
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    rw [← LieEquiv.map_lie, ← LieEquiv.map_lie]
    rfl
  rw [hconj]
  exact LinearMap.trace_conj' (LieAlgebra.ad ℝ L₁ x ∘ₗ LieAlgebra.ad ℝ L₁ x) e.toLinearEquiv

private def S40 : Finset (Fin 10) := {0, 1, 2, 3}

private lemma isSO55_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin 10) (Fin 10) ℝ)
    (hf : ∀ i ∈ s, IsSO55KreinMatrix (f i)) : IsSO55KreinMatrix (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSO55_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSO55_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def so4In41Submodule : Submodule ℝ ↥so41Subalgebra where
  carrier := { X | X.1 ∈ soBlockSubalgebra S40 }
  zero_mem' := (soBlockSubalgebra S40).zero_mem
  add_mem' {_ _} hX hY := (soBlockSubalgebra S40).add_mem hX hY
  smul_mem' r {_} hX := (soBlockSubalgebra S40).smul_mem r hX

private def p32In32Submodule : Submodule ℝ ↥so32Subalgebra where
  carrier := { Y | ∀ i j : Fin 10, (i.val < 5 ↔ j.val < 5) → Y.1 i j = 0 }
  zero_mem' _ _ _ := rfl
  add_mem' {_ _} hX hY i j hij := by simp [hX i j hij, hY i j hij]
  smul_mem' r {_} hX i j hij := by simp [hX i j hij]

private def s23PosIdx : Fin 2 → Fin 10 := ![0, 1]
private def s23NegIdx : Fin 3 → Fin 10 := ![5, 7, 8]

private lemma s23PosIdx_mem (a : Fin 2) : s23PosIdx a ∈ S23 := by
  fin_cases a <;> simp [s23PosIdx, S23]

private lemma s23NegIdx_mem (b : Fin 3) : s23NegIdx b ∈ S23 := by
  fin_cases b <;> simp [s23NegIdx, S23]

private lemma s23PosIdx_lt5 (a : Fin 2) : (s23PosIdx a).val < 5 := by
  fin_cases a <;> simp [s23PosIdx]

private lemma s23NegIdx_ge5 (b : Fin 3) : ¬ (s23NegIdx b).val < 5 := by
  fin_cases b <;> simp [s23NegIdx]

private lemma s23NegIdx_ne_posIdx (a : Fin 2) (b : Fin 3) : s23NegIdx b ≠ s23PosIdx a := by
  fin_cases a <;> fin_cases b <;> simp [s23PosIdx, s23NegIdx]

private lemma s23PosIdx_inj {a₁ a₂ : Fin 2} (h : s23PosIdx a₁ = s23PosIdx a₂) : a₁ = a₂ := by
  fin_cases a₁ <;> fin_cases a₂ <;> simp [s23PosIdx] at h <;> rfl

private lemma s23NegIdx_inj {b₁ b₂ : Fin 3} (h : s23NegIdx b₁ = s23NegIdx b₂) : b₁ = b₂ := by
  fin_cases b₁ <;> fin_cases b₂ <;> simp [s23NegIdx] at h <;> rfl

private lemma s23PosIdx_sign (a : Fin 2) : sign55 (s23PosIdx a) = 1 := by
  fin_cases a <;> simp [s23PosIdx, sign55]

private lemma s23NegIdx_sign (b : Fin 3) : sign55 (s23NegIdx b) = -1 := by
  fin_cases b <;> simp [s23NegIdx, sign55]

private lemma s23_mem_pos {i : Fin 10} (hiS : i ∈ S23) (hlt : i.val < 5) :
    ∃ a : Fin 2, s23PosIdx a = i := by
  simp only [S23, Finset.mem_insert, Finset.mem_singleton] at hiS
  rcases hiS with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)

private lemma s23_mem_neg {i : Fin 10} (hiS : i ∈ S23) (hge : ¬ i.val < 5) :
    ∃ b : Fin 3, s23NegIdx b = i := by
  simp only [S23, Finset.mem_insert, Finset.mem_singleton] at hiS
  rcases hiS with rfl | rfl | rfl | rfl | rfl
  · exact absurd (by decide) hge
  · exact absurd (by decide) hge
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private lemma s23_cross_cases {i j : Fin 10} (hiS : i ∈ S23) (hjS : j ∈ S23)
    (hij : ¬ (i.val < 5 ↔ j.val < 5)) :
    (∃ a : Fin 2, ∃ b : Fin 3, s23PosIdx a = i ∧ s23NegIdx b = j) ∨
      (∃ a : Fin 2, ∃ b : Fin 3, s23NegIdx b = i ∧ s23PosIdx a = j) := by
  by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
  · exact absurd ⟨fun _ => hj, fun _ => hi⟩ hij
  · obtain ⟨a, ha⟩ := s23_mem_pos hiS hi
    obtain ⟨b, hb⟩ := s23_mem_neg hjS hj
    exact Or.inl ⟨a, b, ha, hb⟩
  · obtain ⟨b, hb⟩ := s23_mem_neg hiS hi
    obtain ⟨a, ha⟩ := s23_mem_pos hjS hj
    exact Or.inr ⟨a, b, hb, ha⟩
  · exact absurd ⟨fun h => absurd h hi, fun h => absurd h hj⟩ hij

private def p32CoordEquiv : (Fin 2 × Fin 3 → ℝ) ≃ₗ[ℝ] p32In32Submodule where
  toFun c :=
    let M : Matrix (Fin 10) (Fin 10) ℝ :=
      ∑ a : Fin 2, ∑ b : Fin 3, c (a, b) • j55Unit (s23PosIdx a) (s23NegIdx b)
    ⟨⟨M, ⟨isSO55_sum Finset.univ (fun a => ∑ b : Fin 3, c (a, b) • j55Unit (s23PosIdx a) (s23NegIdx b))
        fun a _ => isSO55_sum Finset.univ (fun b => c (a, b) • j55Unit (s23PosIdx a) (s23NegIdx b))
          fun b _ => isSO55_smul _ (j55Unit_isSO55 _ _),
      fun i j hij => by
        simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hpa : s23PosIdx a ∈ S23 := s23PosIdx_mem a
        have hnb : s23NegIdx b ∈ S23 := s23NegIdx_mem b
        dsimp [j55Unit]
        simp only [matUnit_apply]
        rcases hij with hi | hj
        · have h1 : s23PosIdx a ≠ i := fun h => hi (h ▸ hpa)
          have h2 : s23NegIdx b ≠ i := fun h => hi (h ▸ hnb)
          simp [h1, h2]
        · have h1 : s23NegIdx b ≠ j := fun h => hj (h ▸ hnb)
          have h2 : s23PosIdx a ≠ j := fun h => hj (h ▸ hpa)
          simp [h1, h2]⟩⟩,
      by
        intro i j hij
        simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hlt : (s23PosIdx a).val < 5 := s23PosIdx_lt5 a
        have hge : ¬ (s23NegIdx b).val < 5 := s23NegIdx_ge5 b
        dsimp [j55Unit]
        simp only [matUnit_apply]
        by_cases h1 : s23PosIdx a = i ∧ s23NegIdx b = j
        · exfalso; rcases h1 with ⟨rfl, rfl⟩; exact absurd (hij.mp hlt) hge
        · by_cases h2 : s23NegIdx b = i ∧ s23PosIdx a = j
          · exfalso; rcases h2 with ⟨rfl, rfl⟩; exact absurd (hij.mpr hlt) hge
          · simp [h1, h2]⟩
  invFun Y p := (-(Y.1.1 (s23PosIdx p.1) (s23NegIdx p.2)))
  left_inv c := by
    ext ⟨a, b⟩
    change -(∑ a' : Fin 2, ∑ b' : Fin 3, c (a', b') *
        (sign55 (s23NegIdx b') * (if s23PosIdx a' = s23PosIdx a ∧ s23NegIdx b' = s23NegIdx b then 1 else 0) -
         sign55 (s23PosIdx a') * (if s23NegIdx b' = s23PosIdx a ∧ s23PosIdx a' = s23NegIdx b then 1 else 0))) =
      c (a, b)
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [s23NegIdx_ne_posIdx a b, s23NegIdx_sign b]
      · intro b' _ hb'
        have h1 : s23NegIdx b' ≠ s23NegIdx b := fun h => hb' (s23NegIdx_inj h)
        have h2 : s23NegIdx b' ≠ s23PosIdx a := s23NegIdx_ne_posIdx a b'
        simp [h1, h2]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun b' _ => ?_
      have h1 : s23PosIdx a' ≠ s23PosIdx a := fun h => ha' (s23PosIdx_inj h)
      have h2 : s23NegIdx b' ≠ s23PosIdx a := s23NegIdx_ne_posIdx a b'
      simp [h1, h2]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  right_inv Y := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    have hY := Y.1.2.2
    have hp := Y.2
    have hskew := isSO55KreinMatrix_entry_swap Y.1.2.1
    change (∑ a : Fin 2, ∑ b : Fin 3, (-(Y.1.1 (s23PosIdx a) (s23NegIdx b))) *
        (sign55 (s23NegIdx b) * (if s23PosIdx a = i ∧ s23NegIdx b = j then 1 else 0) -
         sign55 (s23PosIdx a) * (if s23NegIdx b = i ∧ s23PosIdx a = j then 1 else 0))) = Y.1.1 i j
    by_cases hiS : i ∈ S23
    · by_cases hjS : j ∈ S23
      · by_cases hij : i.val < 5 ↔ j.val < 5
        · rw [hp i j hij]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          have hpa : (s23PosIdx a).val < 5 := s23PosIdx_lt5 a
          have hnb : ¬ (s23NegIdx b).val < 5 := s23NegIdx_ge5 b
          by_cases h1 : s23PosIdx a = i ∧ s23NegIdx b = j
          · exfalso; rcases h1 with ⟨rfl, rfl⟩; exact absurd (hij.mp hpa) hnb
          · by_cases h2 : s23NegIdx b = i ∧ s23PosIdx a = j
            · exfalso; rcases h2 with ⟨rfl, rfl⟩; exact absurd (hij.mpr hpa) hnb
            · simp [h1, h2]
        · rcases s23_cross_cases hiS hjS hij with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
          · rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp [s23NegIdx_ne_posIdx a b, s23NegIdx_sign b]
              · intro b' _ hb'
                have h1 : s23NegIdx b' ≠ s23NegIdx b := fun h => hb' (s23NegIdx_inj h)
                have h2 : s23NegIdx b' ≠ s23PosIdx a := s23NegIdx_ne_posIdx a b'
                simp [h1, h2]
              · intro hb; exact False.elim (hb (Finset.mem_univ b))
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun b' _ => ?_
              have h1 : s23PosIdx a' ≠ s23PosIdx a := fun h => ha' (s23PosIdx_inj h)
              have h2 : s23NegIdx b' ≠ s23PosIdx a := s23NegIdx_ne_posIdx a b'
              simp [h1, h2]
            · intro ha; exact False.elim (ha (Finset.mem_univ a))
          · rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · have hne : s23PosIdx a ≠ s23NegIdx b := (s23NegIdx_ne_posIdx a b).symm
                have hs1 : sign55 (s23PosIdx a) = 1 := s23PosIdx_sign a
                have hs2 : sign55 (s23NegIdx b) = -1 := s23NegIdx_sign b
                have hsw := hskew (s23PosIdx a) (s23NegIdx b)
                simp [hs1, hs2] at hsw
                simp [hne, hs1, hsw]
              · intro b' _ hb'
                have h1 : s23NegIdx b' ≠ s23NegIdx b := fun h => hb' (s23NegIdx_inj h)
                have h2 : s23PosIdx a ≠ s23NegIdx b := (s23NegIdx_ne_posIdx a b).symm
                simp [h1, h2]
              · intro hb; exact False.elim (hb (Finset.mem_univ b))
            · intro a' _ ha'
              refine Finset.sum_eq_zero fun b' _ => ?_
              have h1 : s23PosIdx a' ≠ s23PosIdx a := fun h => ha' (s23PosIdx_inj h)
              have h2 : s23PosIdx a' ≠ s23NegIdx b := (s23NegIdx_ne_posIdx a' b).symm
              simp [h1, h2]
            · intro ha; exact False.elim (ha (Finset.mem_univ a))
      · rw [hY i j (Or.inr hjS)]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have hpa : s23PosIdx a ∈ S23 := s23PosIdx_mem a
        have hnb : s23NegIdx b ∈ S23 := s23NegIdx_mem b
        have h1 : s23NegIdx b ≠ j := fun h => hjS (h ▸ hnb)
        have h2 : s23PosIdx a ≠ j := fun h => hjS (h ▸ hpa)
        simp [h1, h2]
    · rw [hY i j (Or.inl hiS)]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have hpa : s23PosIdx a ∈ S23 := s23PosIdx_mem a
      have hnb : s23NegIdx b ∈ S23 := s23NegIdx_mem b
      have h1 : s23PosIdx a ≠ i := fun h => hiS (h ▸ hpa)
      have h2 : s23NegIdx b ≠ i := fun h => hiS (h ▸ hnb)
      simp [h1, h2]
  map_add' c₁ c₂ := by
    apply Subtype.ext; apply Subtype.ext
    dsimp only
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rfl
  map_smul' r c := by
    apply Subtype.ext; apply Subtype.ext
    dsimp only
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
    rfl

/-- `so(3,2)` and `so(4,1)` are non-isomorphic as real Lie algebras (`finrank = 10` for both,
separated by the Killing form negative-definite signature `4` vs `6`). -/
theorem so32_not_lieEquiv_so41 : IsEmpty (↥so32Subalgebra ≃ₗ⁅ℝ⁆ ↥so41Subalgebra) := by
  refine ⟨fun e => ?_⟩
  have hS40 : S40 ⊆ S41 := by decide
  have e40 : ↥(soBlockSubalgebra S40) ≃ₗ[ℝ] so4In41Submodule :=
    { toFun := fun X =>
        ⟨⟨X.1, soBlockSubalgebra_mono hS40 X.2⟩,
          show (⟨X.1, soBlockSubalgebra_mono hS40 X.2⟩ : ↥so41Subalgebra).1 ∈
            soBlockSubalgebra S40 from X.2⟩
      invFun := fun X => ⟨X.1.1, X.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin40 : Module.finrank ℝ so4In41Submodule = 6 := by
    rw [← e40.finrank_eq, soBlockSubalgebra_finrank]
    decide
  have hfin_p32 : Module.finrank ℝ p32In32Submodule = 6 := by
    rw [← p32CoordEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  let W : Submodule ℝ ↥so32Subalgebra :=
    so4In41Submodule.map e.symm.toLinearEquiv.toLinearMap
  have hfinW : Module.finrank ℝ W = 6 := by
    dsimp only [W]
    rw [LinearEquiv.finrank_map_eq, hfin40]
  have hsum_fin := Submodule.finrank_sup_add_finrank_inf_eq W p32In32Submodule
  have hle : Module.finrank ℝ ↥(W ⊔ p32In32Submodule) ≤ 10 := by
    calc Module.finrank ℝ ↥(W ⊔ p32In32Submodule)
        ≤ Module.finrank ℝ ↥so32Subalgebra := Submodule.finrank_le _
      _ = 10 := so32_finrank
  have hinf_pos : 0 < Module.finrank ℝ ↥(W ⊓ p32In32Submodule) := by
    rw [hfinW, hfin_p32] at hsum_fin
    omega
  have hnt : Nontrivial ↥(W ⊓ p32In32Submodule) :=
    Module.nontrivial_of_finrank_pos hinf_pos
  obtain ⟨⟨x, hxW, hxp⟩, hxne⟩ := exists_ne (0 : ↥(W ⊓ p32In32Submodule))
  have hx0 : x ≠ 0 := fun h => hxne (Subtype.ext h)
  have hex_mem : e x ∈ so4In41Submodule := by
    rcases hxW with ⟨y, hy, hyx⟩
    have hy' : e x = y := by
      have := congrArg e hyx
      simpa using this.symm
    rwa [hy']
  have hex0 : e x ≠ 0 := fun h => hx0 (e.injective (by simpa using h))
  have hneg : killingForm ℝ ↥so41Subalgebra (e x) (e x) < 0 := by
    have h41c : S41.card = 5 := by decide
    erw [killingForm_soBlock5_eq h41c (e x)]
    have htr : Matrix.trace ((e x).1 * (e x).1) =
        - ∑ i : Fin 10, ∑ j : Fin 10, ((e x).1 i j) ^ 2 := by
      rw [Matrix.trace, ← Finset.sum_neg_distrib]
      simp_rw [Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hswap : (e x).1 j i = -(e x).1 i j := by
        have hs := isSO55KreinMatrix_entry_swap (e x).2.1 i j
        by_cases hi : i ∈ S40 <;> by_cases hj : j ∈ S40
        · have hsi : sign55 i = 1 := by fin_cases i <;> simp [S40, sign55] at hi ⊢
          have hsj : sign55 j = 1 := by fin_cases j <;> simp [S40, sign55] at hj ⊢
          rw [hsi, hsj] at hs; linarith
        · have h0 := hex_mem.2 i j (Or.inr hj)
          have h0' := hex_mem.2 j i (Or.inl hj)
          rw [h0, h0', neg_zero]
        · have h0 := hex_mem.2 i j (Or.inl hi)
          have h0' := hex_mem.2 j i (Or.inr hi)
          rw [h0, h0', neg_zero]
        · have h0 := hex_mem.2 i j (Or.inl hi)
          have h0' := hex_mem.2 j i (Or.inr hi)
          rw [h0, h0', neg_zero]
      rw [hswap]; ring
    rw [htr]
    have hex_nz : ∃ i j : Fin 10, (e x).1 i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hex0 (Subtype.ext (Matrix.ext h))
    rcases hex_nz with ⟨i₀, j₀, hij₀⟩
    have hpos : 0 < ∑ i : Fin 10, ∑ j : Fin 10, ((e x).1 i j) ^ 2 :=
      Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀,
          Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij₀⟩⟩
    linarith
  have hpos : 0 < killingForm ℝ ↥so32Subalgebra x x := by
    have h32c : S23.card = 5 := by decide
    erw [killingForm_soBlock5_eq h32c x]
    have htr : Matrix.trace (x.1 * x.1) =
        ∑ i : Fin 10, ∑ j : Fin 10, (x.1 i j) ^ 2 := by
      rw [Matrix.trace]
      simp_rw [Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hswap : x.1 j i = x.1 i j := by
        by_cases hij : i.val < 5 ↔ j.val < 5
        · have h0 := hxp i j hij
          have h0' := hxp j i hij.symm
          rw [h0, h0']
        · have hs := isSO55KreinMatrix_entry_swap x.2.1 i j
          have hmul : sign55 i * sign55 j = -1 := by
            by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
            · exfalso; exact hij (iff_of_true hi hj)
            · simp [sign55, hi, hj]
            · simp [sign55, hi, hj]
            · exfalso; exact hij (iff_of_false hi hj)
          rw [hmul] at hs
          linarith
      rw [hswap]; ring
    rw [htr]
    have hx_nz : ∃ i j : Fin 10, x.1 i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (Subtype.ext (Matrix.ext h))
    rcases hx_nz with ⟨i₀, j₀, hij₀⟩
    have hsum_pos : 0 < ∑ i : Fin 10, ∑ j : Fin 10, (x.1 i j) ^ 2 :=
      Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀,
          Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij₀⟩⟩
    linarith
  rw [← killingForm_map_lieEquiv e x] at hpos
  linarith

/-! ## Section 6: T16 Non-Commutativity Witnesses -/

theorem su22Lie_noncomm_witness :
    ∃ A B : su22Lie, ⁅A, B⁆ ≠ 0 := by
  refine ⟨su22CoordEquiv (Pi.single 0 1), su22CoordEquiv (Pi.single 1 1), ?_⟩
  intro h
  have h01 := congrArg (fun X : su22Lie => X.1 (Sum.inl 0) (Sum.inl 1)) h
  change ((su22CoordEquiv (Pi.single 0 1)).1 * (su22CoordEquiv (Pi.single 1 1)).1 -
      (su22CoordEquiv (Pi.single 1 1)).1 * (su22CoordEquiv (Pi.single 0 1)).1)
    (Sum.inl 0) (Sum.inl 1) = 0 at h01
  simp [su22CoordEquiv, su22CoordMat, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] at h01

theorem sl4_noncomm_witness :
    ∃ A B : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ, ⁅A, B⁆ ≠ 0 := by
  refine ⟨sl4CoordEquiv (Pi.single 1 1), sl4CoordEquiv (Pi.single 4 1), ?_⟩
  intro h
  have h00 := congrArg (fun X : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ => X.1 0 0) h
  change ((sl4CoordEquiv (Pi.single 1 1)).1 * (sl4CoordEquiv (Pi.single 4 1)).1 -
      (sl4CoordEquiv (Pi.single 4 1)).1 * (sl4CoordEquiv (Pi.single 1 1)).1) 0 0 = 0 at h00
  simp [sl4CoordEquiv] at h00

theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

theorem mat2R_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

theorem mat4R_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

theorem mat5R_noncomm_witness :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

theorem mat6R_noncomm_witness :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

theorem mat10R_noncomm_witness :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

end InfoGeometry.Orthogonal.O55RelativisticSpinCliffordBridge

end noncomputable section
