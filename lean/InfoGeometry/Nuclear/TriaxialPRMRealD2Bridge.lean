/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# Triaxial Bohr–Mottelson PRM Real-Representation, `D₂` Symmetries, Axis Ordering & Hodge Duality

This module formalizes the exact 100% real-symmetric Bohr–Mottelson Particle-Rotor Model (PRM)
bridge aligned with the `⁶⁴Ge → ⁶⁸Se` 3×3 patch conventions (`prm_3x3_patch_ge64_gb10.jl` and
`five_graded_bohr_mottelson_simulator.jl`):

1. **Real Body-Frame Angular-Momentum Isomorphism**:
   Concrete `(2s + 1) × (2s + 1)` real spin matrices `realSpinX`, `realSpinYIm` (skew-symmetric),
   `realSpinZ` (diagonal), and flip permutation `realSpinFlip` (`Pflip² = 1`) for arbitrary
   integer or half-integer spin `s = twoS / 2`, together with the opposite-sign complex lift
   `I_y = -i I_{y,im}` (anomalous body-fixed rotor) and `J_y = +i J_{y,im}` (particle spin),
   proving `I_2 ⊗ J_2 = +I_{y,im} ⊗ J_{y,im}` and real symmetry of `H_PRM_real` for both
   `k = 1` (1 valence particle) and `k = 2` (2 valence particles with `T = 0` `j₁ · j₂`).

2. **`D₂` Rotor Symmetries `R₃(π)` and `R₁(π)`**:
   Explicit `prmR3Pi` (`(-1)^(K - Ω)`) and `prmR1Pi` (`(-1)^(I - j)` for `k = 1`;
   `(-1)^(I - j₁ - j₂)` for `k = 2`) operators and the `D₂` invariant subspace projector
   `prmD2Projector = (1/4)(1 + R₃(π))(1 + R₁(π))`, proving commutation with `H_PRM_real`.

3. **Axis Ordering & Hodge `-1 ↔ +1` (`+κ ↔ -κ`, `γ ↔ π/3 - γ`) Particle-Hole Duality**:
   Axis 1 (`k = 1`, `sin²(γ - 2π/3)`) = Intermediate axis, Axis 2 (`k = 2`, `sin²(γ - 4π/3)`) =
   Short axis, Axis 3 (`k = 3`, `sin² γ`) = Long axis on `γ ∈ (0, π/3)`, and unitary `2 ↔ 3`
   axis-swap isospectrality between `H_PRM(π/3 - γ, -κ)` and `H_PRM(γ, +κ)`.
-/

noncomputable section

namespace InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge

open Matrix
open scoped Kronecker

private lemma neg_kronecker {l m n p α : Type*} [Ring α] (A : Matrix l m α) (B : Matrix n p α) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

private lemma kronecker_neg {l m n p α : Type*} [Ring α] (A : Matrix l m α) (B : Matrix n p α) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

private lemma kronecker_transpose {l m n p α : Type*} [CommRing α]
    (A : Matrix l m α) (B : Matrix n p α) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ :=
  (kroneckerMap_transpose (· * ·) A B).symm

private lemma kron_sub_left {l m n p α : Type*} [Ring α]
    (A1 A2 : Matrix l m α) (B : Matrix n p α) :
    (A1 - A2) ⊗ₖ B = A1 ⊗ₖ B - A2 ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [sub_mul]

private lemma kron_sub_right {l m n p α : Type*} [Ring α]
    (A : Matrix l m α) (B1 B2 : Matrix n p α) :
    A ⊗ₖ (B1 - B2) = A ⊗ₖ B1 - A ⊗ₖ B2 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [mul_sub]

private lemma conj_sq_of_sq_one {n : Type*} [Fintype n] [DecidableEq n]
    (Q A B : Matrix n n ℝ) (hQ : Q * Q = 1) (hAB : Q * A * Q = B) :
    Q * (A * A) * Q = B * B := by
  calc
    Q * (A * A) * Q = Q * A * (Q * Q) * A * Q := by rw [hQ]; noncomm_ring
    _ = (Q * A * Q) * (Q * A * Q) := by noncomm_ring
    _ = B * B := by rw [hAB]

/-! ### 1. Real Spin Matrices, Flip Conjugation & `so(3)` / Casimir Algebra -/

/-- `(2s + 1) × (2s + 1)` real matrix algebra for spin `s = twoS / 2`. -/
abbrev SpinMatR (twoS : ℕ) := Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℝ

/-- `(2s + 1) × (2s + 1)` complex matrix algebra for spin `s = twoS / 2`. -/
abbrev SpinMatC (twoS : ℕ) := Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ

/-- Index reflection `k ↦ twoS - k` corresponding to `m ↦ -m`. -/
def flipIdx (twoS : ℕ) (i : Fin (twoS + 1)) : Fin (twoS + 1) :=
  ⟨twoS - i.val, by omega⟩

@[simp] theorem flipIdx_val (twoS : ℕ) (i : Fin (twoS + 1)) :
    (flipIdx twoS i).val = twoS - i.val := rfl

@[simp] theorem flipIdx_involutive (twoS : ℕ) (i : Fin (twoS + 1)) :
    flipIdx twoS (flipIdx twoS i) = i := by
  ext
  simp [flipIdx]
  omega

theorem flipIdx_inj (twoS : ℕ) : Function.Injective (flipIdx twoS) := by
  intro i j h
  have := congrArg (flipIdx twoS) h
  simpa using this

/-- Axial magnetic projection `m = k - twoS / 2 ∈ {-s, ..., +s}`. -/
def spinM (twoS : ℕ) (k : Fin (twoS + 1)) : ℝ :=
  (k.val : ℝ) - (twoS : ℝ) / 2

theorem spinM_flipIdx (twoS : ℕ) (k : Fin (twoS + 1)) :
    spinM twoS (flipIdx twoS k) = -spinM twoS k := by
  unfold spinM flipIdx
  have hk : k.val ≤ twoS := by omega
  rw [Nat.cast_sub hk]
  ring

/-- Raising matrix element `√(s(s+1) - m(m+1)) = √((twoS - k)(k + 1))`. -/
def spinPlusCoeff (twoS k : ℕ) : ℝ :=
  Real.sqrt (((twoS - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))

theorem spinPlusCoeff_symm (twoS k : ℕ) (hk : k < twoS) :
    spinPlusCoeff twoS (twoS - 1 - k) = spinPlusCoeff twoS k := by
  unfold spinPlusCoeff
  have hk_le : k + 1 ≤ twoS := hk
  have h1 : twoS - (twoS - 1 - k) = k + 1 := by omega
  have h2 : twoS - 1 - k + 1 = twoS - k := by omega
  rw [h1, h2, mul_comm]

theorem spinPlusCoeff_sq (twoS k : ℕ) :
    spinPlusCoeff twoS k ^ 2 = ((twoS - k : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
  unfold spinPlusCoeff
  exact Real.sq_sqrt (by positivity)

/-- Real spin raising matrix `J₊` in the ascending `m = -s, ..., +s` basis. -/
def realSpinPlus (twoS : ℕ) : SpinMatR twoS :=
  Matrix.of fun i j => if i.val = j.val + 1 then spinPlusCoeff twoS j.val else 0

/-- Real spin lowering matrix `J₋ = J₊ᵀ`. -/
def realSpinMinus (twoS : ℕ) : SpinMatR twoS :=
  (realSpinPlus twoS)ᵀ

/-- Real symmetric `x`-axis spin generator `J₁ = (1/2)(J₊ + J₋)`. -/
def realSpinX (twoS : ℕ) : SpinMatR twoS :=
  (1 / 2 : ℝ) • (realSpinPlus twoS + realSpinMinus twoS)

/-- Real skew-symmetric imaginary part `J_{y,im} = -(1/2)(J₊ - J₋)` (`J_y = +i J_{y,im}`). -/
def realSpinYIm (twoS : ℕ) : SpinMatR twoS :=
  (-(1 / 2 : ℝ)) • (realSpinPlus twoS - realSpinMinus twoS)

/-- Real diagonal `z`-axis spin generator `J₃ = diag(-s, ..., +s)`. -/
def realSpinZ (twoS : ℕ) : SpinMatR twoS :=
  Matrix.diagonal (spinM twoS)

/-- Symmetric flip permutation `Pflip` reversing `m ↦ -m`. -/
def realSpinFlip (twoS : ℕ) : SpinMatR twoS :=
  Matrix.of fun i j => if i = flipIdx twoS j then 1 else 0

theorem realSpinPlus_apply (twoS : ℕ) (i j : Fin (twoS + 1)) :
    realSpinPlus twoS i j = if i.val = j.val + 1 then spinPlusCoeff twoS j.val else 0 := rfl

theorem realSpinMinus_apply (twoS : ℕ) (i j : Fin (twoS + 1)) :
    realSpinMinus twoS i j = if j.val = i.val + 1 then spinPlusCoeff twoS i.val else 0 := rfl

theorem realSpinX_transpose (twoS : ℕ) : (realSpinX twoS)ᵀ = realSpinX twoS := by
  ext i j
  simp only [realSpinX, realSpinMinus, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  ring

theorem realSpinYIm_transpose (twoS : ℕ) : (realSpinYIm twoS)ᵀ = -realSpinYIm twoS := by
  ext i j
  simp only [realSpinYIm, realSpinMinus, Matrix.transpose_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem realSpinZ_transpose (twoS : ℕ) : (realSpinZ twoS)ᵀ = realSpinZ twoS := by
  unfold realSpinZ
  exact Matrix.diagonal_transpose (spinM twoS)

theorem realSpinFlip_transpose (twoS : ℕ) : (realSpinFlip twoS)ᵀ = realSpinFlip twoS := by
  ext i j
  simp only [Matrix.transpose_apply, realSpinFlip, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 (by rw [h1, flipIdx_involutive])
  · exfalso; exact h1 (by rw [h3, flipIdx_involutive])
  · rfl

theorem realSpinFlip_sq (twoS : ℕ) : realSpinFlip twoS * realSpinFlip twoS = 1 := by
  ext i j
  simp only [Matrix.mul_apply, realSpinFlip, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (flipIdx twoS i)]
  · have h1 : i = flipIdx twoS (flipIdx twoS i) := (flipIdx_involutive twoS i).symm
    have h2 : (flipIdx twoS i = flipIdx twoS j) ↔ (i = j) := (flipIdx_inj twoS).eq_iff
    simp only [← h1, ↓reduceIte, h2, one_mul]
  · intro b _ hb
    have hne : i ≠ flipIdx twoS b := by
      intro heq
      apply hb
      calc
        b = flipIdx twoS (flipIdx twoS b) := (flipIdx_involutive twoS b).symm
        _ = flipIdx twoS i := by rw [← heq]
    simp only [hne, ↓reduceIte, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ _) hi

theorem realSpinFlip_conj_apply (twoS : ℕ) (M : SpinMatR twoS) (i j : Fin (twoS + 1)) :
    (realSpinFlip twoS * M * realSpinFlip twoS) i j = M (flipIdx twoS i) (flipIdx twoS j) := by
  simp only [Matrix.mul_apply, realSpinFlip, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipIdx twoS j)]
  · rw [Finset.sum_eq_single (flipIdx twoS i)]
    · simp only [flipIdx_involutive, ↓reduceIte, one_mul, mul_one]
    · intro b _ hb
      have hne : i ≠ flipIdx twoS b := by
        intro heq
        apply hb
        rw [heq, flipIdx_involutive]
      simp only [hne, ↓reduceIte, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  · intro b _ hb
    simp only [hb, ↓reduceIte, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ _) hj

theorem realSpinFlip_conj_plus (twoS : ℕ) :
    realSpinFlip twoS * realSpinPlus twoS * realSpinFlip twoS = realSpinMinus twoS := by
  ext i j
  rw [realSpinFlip_conj_apply, realSpinPlus_apply, realSpinMinus_apply]
  split_ifs with h1 h2 h2
  · have hi : i.val < twoS := by omega
    have hidx : (flipIdx twoS j).val = twoS - 1 - i.val := by
      simp only [flipIdx_val]; omega
    rw [hidx, spinPlusCoeff_symm twoS i.val hi]
  · exfalso; simp only [flipIdx_val] at h1; omega
  · exfalso; simp only [flipIdx_val] at h1; omega
  · rfl

theorem realSpinFlip_conj_minus (twoS : ℕ) :
    realSpinFlip twoS * realSpinMinus twoS * realSpinFlip twoS = realSpinPlus twoS := by
  have hsq := realSpinFlip_sq twoS
  calc
    realSpinFlip twoS * realSpinMinus twoS * realSpinFlip twoS
        = realSpinFlip twoS * (realSpinFlip twoS * realSpinPlus twoS * realSpinFlip twoS) *
            realSpinFlip twoS := by rw [← realSpinFlip_conj_plus]
    _ = (realSpinFlip twoS * realSpinFlip twoS) * realSpinPlus twoS *
          (realSpinFlip twoS * realSpinFlip twoS) := by noncomm_ring
    _ = realSpinPlus twoS := by rw [hsq]; noncomm_ring

theorem realSpinFlip_conj_x (twoS : ℕ) :
    realSpinFlip twoS * realSpinX twoS * realSpinFlip twoS = realSpinX twoS := by
  calc
    realSpinFlip twoS * realSpinX twoS * realSpinFlip twoS
        = (1 / 2 : ℝ) • ((realSpinFlip twoS * realSpinPlus twoS * realSpinFlip twoS) +
            (realSpinFlip twoS * realSpinMinus twoS * realSpinFlip twoS)) := by
          unfold realSpinX
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    _ = (1 / 2 : ℝ) • (realSpinMinus twoS + realSpinPlus twoS) := by
          rw [realSpinFlip_conj_plus, realSpinFlip_conj_minus]
    _ = realSpinX twoS := by
          unfold realSpinX
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          ring

theorem realSpinFlip_conj_yIm (twoS : ℕ) :
    realSpinFlip twoS * realSpinYIm twoS * realSpinFlip twoS = -realSpinYIm twoS := by
  calc
    realSpinFlip twoS * realSpinYIm twoS * realSpinFlip twoS
        = (-(1 / 2 : ℝ)) • ((realSpinFlip twoS * realSpinPlus twoS * realSpinFlip twoS) -
            (realSpinFlip twoS * realSpinMinus twoS * realSpinFlip twoS)) := by
          unfold realSpinYIm
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
    _ = (-(1 / 2 : ℝ)) • (realSpinMinus twoS - realSpinPlus twoS) := by
          rw [realSpinFlip_conj_plus, realSpinFlip_conj_minus]
    _ = -realSpinYIm twoS := by
          unfold realSpinYIm
          ext i j
          simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
          ring

theorem realSpinFlip_conj_z (twoS : ℕ) :
    realSpinFlip twoS * realSpinZ twoS * realSpinFlip twoS = -realSpinZ twoS := by
  ext i j
  rw [realSpinFlip_conj_apply]
  unfold realSpinZ
  simp only [Matrix.neg_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp [spinM_flipIdx]
  · have hne : flipIdx twoS i ≠ flipIdx twoS j := fun h => hij (flipIdx_inj twoS h)
    simp [hij, hne]

/-- `realSpinFlip` commutes with `realSpinX`: `Pflip * J₁ = J₁ * Pflip`. -/
theorem realSpinFlip_mul_x (twoS : ℕ) :
    realSpinFlip twoS * realSpinX twoS = realSpinX twoS * realSpinFlip twoS := by
  have h := congrArg (fun M => M * realSpinFlip twoS) (realSpinFlip_conj_x twoS)
  simpa [Matrix.mul_assoc, realSpinFlip_sq] using h

/-- `realSpinFlip` anticommutes with `realSpinYIm`: `Pflip * J_{y,im} = -J_{y,im} * Pflip`. -/
theorem realSpinFlip_mul_yIm (twoS : ℕ) :
    realSpinFlip twoS * realSpinYIm twoS = -(realSpinYIm twoS * realSpinFlip twoS) := by
  have h := congrArg (fun M => M * realSpinFlip twoS) (realSpinFlip_conj_yIm twoS)
  simpa [Matrix.mul_assoc, realSpinFlip_sq, Matrix.neg_mul] using h

/-- `realSpinFlip` anticommutes with `realSpinZ`: `Pflip * J₃ = -J₃ * Pflip`. -/
theorem realSpinFlip_mul_z (twoS : ℕ) :
    realSpinFlip twoS * realSpinZ twoS = -(realSpinZ twoS * realSpinFlip twoS) := by
  have h := congrArg (fun M => M * realSpinFlip twoS) (realSpinFlip_conj_z twoS)
  simpa [Matrix.mul_assoc, realSpinFlip_sq, Matrix.neg_mul] using h

private theorem realSpinPlus_mul_minus_apply (twoS : ℕ) (i j : Fin (twoS + 1)) :
    (realSpinPlus twoS * realSpinMinus twoS) i j =
      if i = j then
        if 0 < i.val then ((twoS - (i.val - 1) : ℕ) : ℝ) * ((i.val : ℕ) : ℝ) else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : 0 < i.val
  · let p : Fin (twoS + 1) := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single p]
    · have hip : i.val = p.val + 1 := by simp [p]; omega
      by_cases hij : i = j
      · subst hij
        have hsq := spinPlusCoeff_sq twoS p.val
        simp only [realSpinPlus_apply, realSpinMinus_apply, hip, ↓reduceIte]
        rw [← sq, hsq]
        have hpv : p.val = i.val - 1 := rfl
        have hiv : p.val + 1 = i.val := hip.symm
        rw [hpv, hiv]
        simp only [hi, ↓reduceIte]
      · have hjp : ¬ (j.val = p.val + 1) := by
          intro h; apply hij; ext; omega
        simp only [realSpinPlus_apply, realSpinMinus_apply, hip, hjp, ↓reduceIte, mul_zero, hij]
    · intro b _ hb
      have hne : i.val ≠ b.val + 1 := by
        intro heq; apply hb; ext; simp [p]; omega
      simp only [realSpinPlus_apply, hne, ↓reduceIte, zero_mul]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · have hsum : ∀ b ∈ (Finset.univ : Finset (Fin (twoS + 1))),
        realSpinPlus twoS i b * realSpinMinus twoS b j = 0 := by
      intro b _
      have hne : i.val ≠ b.val + 1 := by omega
      simp only [realSpinPlus_apply, hne, ↓reduceIte, zero_mul]
    rw [Finset.sum_eq_zero hsum]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hi]
    · simp only [hij, ↓reduceIte]

private theorem realSpinMinus_mul_plus_apply (twoS : ℕ) (i j : Fin (twoS + 1)) :
    (realSpinMinus twoS * realSpinPlus twoS) i j =
      if i = j then
        if i.val < twoS then ((twoS - i.val : ℕ) : ℝ) * ((i.val + 1 : ℕ) : ℝ) else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val < twoS
  · let q : Fin (twoS + 1) := ⟨i.val + 1, by omega⟩
    rw [Finset.sum_eq_single q]
    · have hqi : q.val = i.val + 1 := rfl
      by_cases hij : i = j
      · subst hij
        have hsq := spinPlusCoeff_sq twoS i.val
        simp only [realSpinMinus_apply, realSpinPlus_apply, hqi, ↓reduceIte, hi]
        rw [← sq, hsq]
      · have hqj : ¬ (i.val + 1 = j.val + 1) := by
          intro h; apply hij; ext; omega
        simp only [realSpinMinus_apply, realSpinPlus_apply, hqi, hqj, ↓reduceIte, mul_zero, hij]
    · intro b _ hb
      have hne : b.val ≠ i.val + 1 := by
        intro heq; apply hb; ext; simp [q]; omega
      simp only [realSpinMinus_apply, hne, ↓reduceIte, zero_mul]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  · have hsum : ∀ b ∈ (Finset.univ : Finset (Fin (twoS + 1))),
        realSpinMinus twoS i b * realSpinPlus twoS b j = 0 := by
      intro b _
      have hne : b.val ≠ i.val + 1 := by omega
      simp only [realSpinMinus_apply, hne, ↓reduceIte, zero_mul]
    rw [Finset.sum_eq_zero hsum]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hi]
    · simp only [hij, ↓reduceIte]

private lemma realSpinX_sq_sub_yIm_sq (twoS : ℕ) :
    realSpinX twoS * realSpinX twoS - realSpinYIm twoS * realSpinYIm twoS =
      (1 / 2 : ℝ) • (realSpinPlus twoS * realSpinMinus twoS +
        realSpinMinus twoS * realSpinPlus twoS) := by
  let Jp := realSpinPlus twoS
  let Jm := realSpinMinus twoS
  change (1 / 2 : ℝ) • (Jp + Jm) * ((1 / 2 : ℝ) • (Jp + Jm)) -
      (-(1 / 2 : ℝ)) • (Jp - Jm) * ((-(1 / 2 : ℝ)) • (Jp - Jm)) =
    (1 / 2 : ℝ) • (Jp * Jm + Jm * Jp)
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact Casimir identity `J₁² - J_{y,im}² + J₃² = s(s+1) I` for all `twoS : ℕ`. -/
theorem realSpinCasimir_eq (twoS : ℕ) :
    realSpinX twoS * realSpinX twoS - realSpinYIm twoS * realSpinYIm twoS +
        realSpinZ twoS * realSpinZ twoS =
      (((twoS : ℝ) * ((twoS : ℝ) + 2)) / 4) • (1 : SpinMatR twoS) := by
  rw [realSpinX_sq_sub_yIm_sq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [realSpinPlus_mul_minus_apply, realSpinMinus_mul_plus_apply]
  have hz : (realSpinZ twoS * realSpinZ twoS) i j =
      if i = j then spinM twoS i * spinM twoS i else 0 := by
    unfold realSpinZ
    rw [Matrix.diagonal_mul_diagonal]
    simp [Matrix.diagonal_apply]
  rw [hz]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, spinM]
    by_cases h0 : 0 < i.val <;> by_cases ht : i.val < twoS
    · have hi1 : i.val - 1 ≤ twoS := by omega
      simp only [h0, ht, ↓reduceIte, Nat.cast_sub hi1, Nat.cast_sub h0,
        Nat.cast_sub (by omega : i.val ≤ twoS)]
      push_cast; ring
    · have hit : i.val = twoS := by omega
      have h0t : 0 < twoS := by omega
      have hntt : ¬ twoS < twoS := by omega
      simp only [hit, h0t, hntt, ↓reduceIte,
        Nat.cast_sub (by omega : twoS - 1 ≤ twoS), Nat.cast_sub (by omega : 1 ≤ twoS)]
      push_cast; ring
    · have hi0 : i.val = 0 := by omega
      have hn0 : ¬ (0 < 0) := by omega
      have h0t : 0 < twoS := by omega
      simp only [hi0, hn0, h0t, ↓reduceIte, Nat.cast_sub (Nat.zero_le twoS)]
      push_cast; ring
    · have hi0 : i.val = 0 := by omega
      have hts : twoS = 0 := by omega
      have hn0 : ¬ (0 < 0) := by omega
      simp only [hi0, hts, hn0, ↓reduceIte]
      norm_num
  · simp [hij]

/-- Exact real Lie bracket `[J₁, J_{y,im}] = J₃` for all `twoS : ℕ`. -/
theorem realSpinX_comm_yIm (twoS : ℕ) :
    realSpinX twoS * realSpinYIm twoS - realSpinYIm twoS * realSpinX twoS = realSpinZ twoS := by
  have hcomm : realSpinX twoS * realSpinYIm twoS - realSpinYIm twoS * realSpinX twoS =
      (1 / 2 : ℝ) • (realSpinPlus twoS * realSpinMinus twoS -
        realSpinMinus twoS * realSpinPlus twoS) := by
    let Jp := realSpinPlus twoS
    let Jm := realSpinMinus twoS
    change (1 / 2 : ℝ) • (Jp + Jm) * ((-(1 / 2 : ℝ)) • (Jp - Jm)) -
        (-(1 / 2 : ℝ)) • (Jp - Jm) * ((1 / 2 : ℝ) • (Jp + Jm)) =
      (1 / 2 : ℝ) • (Jp * Jm - Jm * Jp)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hcomm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, realSpinZ, Matrix.diagonal_apply]
  rw [realSpinPlus_mul_minus_apply, realSpinMinus_mul_plus_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, spinM]
    by_cases h0 : 0 < i.val <;> by_cases ht : i.val < twoS
    · have hi1 : i.val - 1 ≤ twoS := by omega
      simp only [h0, ht, ↓reduceIte, Nat.cast_sub hi1, Nat.cast_sub h0,
        Nat.cast_sub (by omega : i.val ≤ twoS)]
      push_cast; ring
    · have hit : i.val = twoS := by omega
      have h0t : 0 < twoS := by omega
      have hntt : ¬ twoS < twoS := by omega
      simp only [hit, h0t, hntt, ↓reduceIte,
        Nat.cast_sub (by omega : twoS - 1 ≤ twoS), Nat.cast_sub (by omega : 1 ≤ twoS)]
      push_cast; ring
    · have hi0 : i.val = 0 := by omega
      have hn0 : ¬ (0 < 0) := by omega
      have h0t : 0 < twoS := by omega
      simp only [hi0, hn0, h0t, ↓reduceIte, Nat.cast_sub (Nat.zero_le twoS)]
      push_cast; ring
    · have hi0 : i.val = 0 := by omega
      have hts : twoS = 0 := by omega
      have hn0 : ¬ (0 < 0) := by omega
      simp only [hi0, hts, hn0, ↓reduceIte]
      norm_num
  · simp [hij]

private theorem realSpinZ_mul_plus_sub_plus_mul_Z (twoS : ℕ) :
    realSpinZ twoS * realSpinPlus twoS - realSpinPlus twoS * realSpinZ twoS =
      realSpinPlus twoS := by
  ext i j
  simp only [Matrix.sub_apply, realSpinZ, Matrix.diagonal_mul, Matrix.mul_diagonal,
    realSpinPlus_apply]
  by_cases hij : i.val = j.val + 1
  · simp only [hij, ↓reduceIte, spinM, Nat.cast_add, Nat.cast_one]
    ring
  · simp [hij]

private theorem realSpinZ_mul_minus_sub_minus_mul_Z (twoS : ℕ) :
    realSpinZ twoS * realSpinMinus twoS - realSpinMinus twoS * realSpinZ twoS =
      -realSpinMinus twoS := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, realSpinZ, Matrix.diagonal_mul,
    Matrix.mul_diagonal, realSpinMinus_apply]
  by_cases hij : j.val = i.val + 1
  · simp only [hij, ↓reduceIte, spinM, Nat.cast_add, Nat.cast_one]
    ring
  · simp [hij]

/-- Exact real Lie bracket `[J_{y,im}, J₃] = J₁`. -/
theorem realSpinYIm_comm_z (twoS : ℕ) :
    realSpinYIm twoS * realSpinZ twoS - realSpinZ twoS * realSpinYIm twoS = realSpinX twoS := by
  let Jp := realSpinPlus twoS
  let Jm := realSpinMinus twoS
  let Jz := realSpinZ twoS
  have hp := realSpinZ_mul_plus_sub_plus_mul_Z twoS
  have hm := realSpinZ_mul_minus_sub_minus_mul_Z twoS
  change (-(1 / 2 : ℝ)) • (Jp - Jm) * Jz - Jz * ((-(1 / 2 : ℝ)) • (Jp - Jm)) =
    (1 / 2 : ℝ) • (Jp + Jm)
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub]
  have h1 : (-(1 / 2 : ℝ)) • (Jp * Jz - Jm * Jz) - (-(1 / 2 : ℝ)) • (Jz * Jp - Jz * Jm) =
      (1 / 2 : ℝ) • ((Jz * Jp - Jp * Jz) - (Jz * Jm - Jm * Jz)) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1]
  change (1 / 2 : ℝ) • ((realSpinZ twoS * realSpinPlus twoS - realSpinPlus twoS * realSpinZ twoS) -
      (realSpinZ twoS * realSpinMinus twoS - realSpinMinus twoS * realSpinZ twoS)) =
    (1 / 2 : ℝ) • (Jp + Jm)
  rw [hp, hm, sub_neg_eq_add]

/-- Exact real Lie bracket `[J₃, J₁] = -J_{y,im}`. -/
theorem realSpinZ_comm_x (twoS : ℕ) :
    realSpinZ twoS * realSpinX twoS - realSpinX twoS * realSpinZ twoS = -realSpinYIm twoS := by
  let Jp := realSpinPlus twoS
  let Jm := realSpinMinus twoS
  let Jz := realSpinZ twoS
  have hp := realSpinZ_mul_plus_sub_plus_mul_Z twoS
  have hm := realSpinZ_mul_minus_sub_minus_mul_Z twoS
  change Jz * ((1 / 2 : ℝ) • (Jp + Jm)) - ((1 / 2 : ℝ) • (Jp + Jm)) * Jz =
    -((-(1 / 2 : ℝ)) • (Jp - Jm))
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  have h1 : (1 / 2 : ℝ) • (Jz * Jp + Jz * Jm) - (1 / 2 : ℝ) • (Jp * Jz + Jm * Jz) =
      (1 / 2 : ℝ) • ((Jz * Jp - Jp * Jz) + (Jz * Jm - Jm * Jz)) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1]
  change (1 / 2 : ℝ) • ((realSpinZ twoS * realSpinPlus twoS - realSpinPlus twoS * realSpinZ twoS) +
      (realSpinZ twoS * realSpinMinus twoS - realSpinMinus twoS * realSpinZ twoS)) =
    -((-(1 / 2 : ℝ)) • (Jp - Jm))
  rw [hp, hm]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### 2. Complex Lift `complexOfReal` & Opposite-Sign `I_y = -i I_{y,im}`, `J_y = +i J_{y,im}` -/

/-- Canonical embedding of real matrices into complex matrices. -/
def complexOfReal {α β : Type*} (M : Matrix α β ℝ) : Matrix α β ℂ :=
  M.map Complex.ofReal

@[simp] theorem complexOfReal_apply {α β : Type*} (M : Matrix α β ℝ) (i : α) (j : β) :
    complexOfReal M i j = (M i j : ℂ) := rfl

theorem complexOfReal_inj {α β : Type*} {A B : Matrix α β ℝ}
    (h : complexOfReal A = complexOfReal B) : A = B := by
  ext i j
  have hij := congrArg (fun M : Matrix α β ℂ => M i j) h
  exact Complex.ofReal_inj.mp hij

@[simp] theorem complexOfReal_zero {α β : Type*} :
    complexOfReal (0 : Matrix α β ℝ) = 0 := by
  ext i j; simp

@[simp] theorem complexOfReal_one {α : Type*} [DecidableEq α] :
    complexOfReal (1 : Matrix α α ℝ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

@[simp] theorem complexOfReal_add {α β : Type*} (A B : Matrix α β ℝ) :
    complexOfReal (A + B) = complexOfReal A + complexOfReal B := by
  ext i j; simp

@[simp] theorem complexOfReal_sub {α β : Type*} (A B : Matrix α β ℝ) :
    complexOfReal (A - B) = complexOfReal A - complexOfReal B := by
  ext i j; simp

@[simp] theorem complexOfReal_neg {α β : Type*} (A : Matrix α β ℝ) :
    complexOfReal (-A) = -complexOfReal A := by
  ext i j; simp

@[simp] theorem complexOfReal_smul {α β : Type*} (r : ℝ) (A : Matrix α β ℝ) :
    complexOfReal (r • A) = (r : ℂ) • complexOfReal A := by
  ext i j; simp

theorem complexOfReal_mul {α β γ : Type*} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    complexOfReal (A * B) = complexOfReal A * complexOfReal B := by
  ext i j
  simp [Matrix.mul_apply]

theorem complexOfReal_conjTranspose {α β : Type*} (A : Matrix α β ℝ) :
    (complexOfReal A)ᴴ = complexOfReal (Aᵀ) := by
  ext i j
  simp [Matrix.conjTranspose_apply]

theorem complexOfReal_kronecker {l m n p : Type*} (A : Matrix l m ℝ) (B : Matrix n p ℝ) :
    complexOfReal (A ⊗ₖ B) = complexOfReal A ⊗ₖ complexOfReal B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp

/-- Anomalous body-fixed rotor generator `I_y = -i I_{y,im}` (matching `prm_3x3_patch_ge64_gb10.jl`). -/
def rotorIy {α : Type*} (IyIm : Matrix α α ℝ) : Matrix α α ℂ :=
  (-Complex.I) • complexOfReal IyIm

/-- Particle spin generator `J_y = +i J_{y,im}` (opposite sign from `I_y`). -/
def particleJy {α : Type*} (JyIm : Matrix α α ℝ) : Matrix α α ℂ :=
  Complex.I • complexOfReal JyIm

theorem rotorIy_hermitian {α : Type*} (IyIm : Matrix α α ℝ) (hskew : IyImᵀ = -IyIm) :
    (rotorIy IyIm)ᴴ = rotorIy IyIm := by
  unfold rotorIy
  rw [Matrix.conjTranspose_smul, complexOfReal_conjTranspose, hskew, complexOfReal_neg]
  ext i j
  simp [smul_eq_mul]

theorem particleJy_hermitian {α : Type*} (JyIm : Matrix α α ℝ) (hskew : JyImᵀ = -JyIm) :
    (particleJy JyIm)ᴴ = particleJy JyIm := by
  unfold particleJy
  rw [Matrix.conjTranspose_smul, complexOfReal_conjTranspose, hskew, complexOfReal_neg]
  ext i j
  simp [smul_eq_mul]

theorem rotorIy_sq_real {α : Type*} [Fintype α] (IyIm : Matrix α α ℝ) (hskew : IyImᵀ = -IyIm) :
    rotorIy IyIm * rotorIy IyIm = complexOfReal (-(IyIm * IyIm)) ∧
      (-(IyIm * IyIm))ᵀ = -(IyIm * IyIm) := by
  refine ⟨?_, ?_⟩
  · unfold rotorIy
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← complexOfReal_mul]
    have hi : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
      calc
        (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    rw [hi, neg_one_smul, complexOfReal_neg]
  · rw [Matrix.transpose_neg, Matrix.transpose_mul, hskew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem particleJy_sq_real {α : Type*} [Fintype α] (JyIm : Matrix α α ℝ) (hskew : JyImᵀ = -JyIm) :
    particleJy JyIm * particleJy JyIm = complexOfReal (-(JyIm * JyIm)) ∧
      (-(JyIm * JyIm))ᵀ = -(JyIm * JyIm) := by
  refine ⟨?_, ?_⟩
  · unfold particleJy
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← complexOfReal_mul,
      Complex.I_mul_I, neg_one_smul, complexOfReal_neg]
  · rw [Matrix.transpose_neg, Matrix.transpose_mul, hskew, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- **Coriolis Positive Cross-Term Theorem (`I_y = -i I_{y,im}`, `J_y = +i J_{y,im}`)**:
`I_y ⊗ₖ J_y = + (I_{y,im} ⊗ₖ J_{y,im})`, so `-2 (I_y ⊗ₖ J_y) = -2 (I_{y,im} ⊗ₖ J_{y,im})`
is 100% real-symmetric. -/
theorem rotorIy_kronecker_particleJy {α β : Type*}
    (IyIm : Matrix α α ℝ) (JyIm : Matrix β β ℝ)
    (hIskew : IyImᵀ = -IyIm) (hJskew : JyImᵀ = -JyIm) :
    rotorIy IyIm ⊗ₖ particleJy JyIm = complexOfReal (IyIm ⊗ₖ JyIm) ∧
      (IyIm ⊗ₖ JyIm)ᵀ = IyIm ⊗ₖ JyIm := by
  refine ⟨?_, ?_⟩
  · unfold rotorIy particleJy
    rw [smul_kronecker, kronecker_smul, smul_smul, ← complexOfReal_kronecker]
    have hi : (-Complex.I) * Complex.I = (1 : ℂ) := by
      calc
        (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
        _ = -(-1) := by rw [Complex.I_mul_I]
        _ = 1 := by ring
    rw [hi, one_smul]
  · rw [kronecker_transpose, hIskew, hJskew, neg_kronecker, kronecker_neg, neg_neg]

/-- Two-particle `y`-coupling (`J_{1y} = +i J_{1y,im}`, `J_{2y} = +i J_{2y,im}`) gives
`J_{1y} ⊗ₖ J_{2y} = -(J_{1y,im} ⊗ₖ J_{2y,im})`, explaining the `-` sign in `j₁ · j₂`. -/
theorem particleJy_kronecker_particleJy {α β : Type*}
    (J1yIm : Matrix α α ℝ) (J2yIm : Matrix β β ℝ)
    (h1skew : J1yImᵀ = -J1yIm) (h2skew : J2yImᵀ = -J2yIm) :
    particleJy J1yIm ⊗ₖ particleJy J2yIm = complexOfReal (-(J1yIm ⊗ₖ J2yIm)) ∧
      (-(J1yIm ⊗ₖ J2yIm))ᵀ = -(J1yIm ⊗ₖ J2yIm) := by
  refine ⟨?_, ?_⟩
  · unfold particleJy
    rw [smul_kronecker, kronecker_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
      ← complexOfReal_kronecker, complexOfReal_neg]
  · rw [Matrix.transpose_neg, kronecker_transpose, h1skew, h2skew,
      neg_kronecker, kronecker_neg, neg_neg]

/-- Anomalous body-fixed rotor commutation `[I₁, I₂] = -i I₃` under `I_y = -i I_{y,im}`. -/
theorem rotor_anomalous_commutator_12 (twoI : ℕ) :
    complexOfReal (realSpinX twoI) * rotorIy (realSpinYIm twoI) -
        rotorIy (realSpinYIm twoI) * complexOfReal (realSpinX twoI) =
      (-Complex.I) • complexOfReal (realSpinZ twoI) := by
  unfold rotorIy
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← complexOfReal_mul, ← complexOfReal_mul,
    ← complexOfReal_sub, realSpinX_comm_yIm]

/-- Standard particle spin commutation `[J₁, J₂] = +i J₃` under `J_y = +i J_{y,im}`. -/
theorem particle_standard_commutator_12 (twoJ : ℕ) :
    complexOfReal (realSpinX twoJ) * particleJy (realSpinYIm twoJ) -
        particleJy (realSpinYIm twoJ) * complexOfReal (realSpinX twoJ) =
      Complex.I • complexOfReal (realSpinZ twoJ) := by
  unfold particleJy
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← complexOfReal_mul, ← complexOfReal_mul,
    ← complexOfReal_sub, realSpinX_comm_yIm]

/-! ### 3. Real-Symmetric PRM Hamiltonians (`k = 1` and `k = 2`) & Complex Equivalence -/

/-- Deformed single-`j` Nilsson quadrupole potential `h_def(γ, κ)` in real arithmetic:
`κ (cos γ (3 J₃² - j(j+1) I) + (√3/2 sin γ)(J₊² + J₋²))`. -/
def nilssonPotentialReal (twoJ : ℕ) (gamma kappa : ℝ) : SpinMatR twoJ :=
  kappa • (Real.cos gamma • ((3 : ℝ) • (realSpinZ twoJ * realSpinZ twoJ) -
      (((twoJ : ℝ) * ((twoJ : ℝ) + 2)) / 4) • (1 : SpinMatR twoJ)) +
    ((Real.sqrt 3 / 2) * Real.sin gamma) •
      (realSpinPlus twoJ * realSpinPlus twoJ + realSpinMinus twoJ * realSpinMinus twoJ))

theorem nilssonPotentialReal_transpose (twoJ : ℕ) (gamma kappa : ℝ) :
    (nilssonPotentialReal twoJ gamma kappa)ᵀ = nilssonPotentialReal twoJ gamma kappa := by
  unfold nilssonPotentialReal
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_mul, realSpinZ_transpose, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul]
  have hp : (realSpinPlus twoJ)ᵀ = realSpinMinus twoJ := rfl
  have hm : (realSpinMinus twoJ)ᵀ = realSpinPlus twoJ := by
    unfold realSpinMinus; exact Matrix.transpose_transpose _
  rw [hp, hm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem realSpinFlip_conj_nilssonPotentialReal (twoJ : ℕ) (gamma kappa : ℝ) :
    realSpinFlip twoJ * nilssonPotentialReal twoJ gamma kappa * realSpinFlip twoJ =
      nilssonPotentialReal twoJ gamma kappa := by
  have hsq := realSpinFlip_sq twoJ
  have hz2 : realSpinFlip twoJ * (realSpinZ twoJ * realSpinZ twoJ) * realSpinFlip twoJ =
      realSpinZ twoJ * realSpinZ twoJ := by
    simpa [Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
      conj_sq_of_sq_one (realSpinFlip twoJ) (realSpinZ twoJ) (-realSpinZ twoJ) hsq
        (realSpinFlip_conj_z twoJ)
  have hp2 : realSpinFlip twoJ * (realSpinPlus twoJ * realSpinPlus twoJ) * realSpinFlip twoJ =
      realSpinMinus twoJ * realSpinMinus twoJ :=
    conj_sq_of_sq_one (realSpinFlip twoJ) (realSpinPlus twoJ) (realSpinMinus twoJ) hsq
      (realSpinFlip_conj_plus twoJ)
  have hm2 : realSpinFlip twoJ * (realSpinMinus twoJ * realSpinMinus twoJ) * realSpinFlip twoJ =
      realSpinPlus twoJ * realSpinPlus twoJ :=
    conj_sq_of_sq_one (realSpinFlip twoJ) (realSpinMinus twoJ) (realSpinPlus twoJ) hsq
      (realSpinFlip_conj_minus twoJ)
  have h1 : realSpinFlip twoJ * (1 : SpinMatR twoJ) * realSpinFlip twoJ = 1 := by
    rw [Matrix.mul_one, hsq]
  unfold nilssonPotentialReal
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, hz2, hp2, hm2, h1]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Axis-quadratic form of `nilssonPotentialReal`:
`h_def(γ, κ) = κ ((√3 sin γ - cos γ) J₁² + (-cos γ - √3 sin γ) (-J_{y,im}²) + 2 cos γ J₃²)`. -/
theorem nilssonPotentialReal_axis_form (twoJ : ℕ) (gamma kappa : ℝ) :
    nilssonPotentialReal twoJ gamma kappa =
      kappa • ((Real.sqrt 3 * Real.sin gamma - Real.cos gamma) •
          (realSpinX twoJ * realSpinX twoJ) +
        (-Real.cos gamma - Real.sqrt 3 * Real.sin gamma) •
          (-(realSpinYIm twoJ * realSpinYIm twoJ)) +
        (2 * Real.cos gamma) • (realSpinZ twoJ * realSpinZ twoJ)) := by
  have hpm_xy : realSpinPlus twoJ * realSpinPlus twoJ + realSpinMinus twoJ * realSpinMinus twoJ =
      (2 : ℝ) • (realSpinX twoJ * realSpinX twoJ - (-(realSpinYIm twoJ * realSpinYIm twoJ))) := by
    let Jp := realSpinPlus twoJ
    let Jm := realSpinMinus twoJ
    change Jp * Jp + Jm * Jm =
      (2 : ℝ) • ((1 / 2 : ℝ) • (Jp + Jm) * ((1 / 2 : ℝ) • (Jp + Jm)) -
        (-((-(1 / 2 : ℝ)) • (Jp - Jm) * ((-(1 / 2 : ℝ)) • (Jp - Jm)))))
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcas := (realSpinCasimir_eq twoJ).symm
  unfold nilssonPotentialReal
  rw [hpm_xy, hcas]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- `k = 1` real-symmetric Triaxial PRM Hamiltonian on `Fin (twoI + 1) × Fin (twoJ + 1)`:
`H_PRM = A₁ R₁² + A₂ R₂² + A₃ R₃² + 1 ⊗ h_def`, using `I₂ ⊗ J₂ = +I_{y,im} ⊗ J_{y,im}`. -/
def prmHamiltonian1pReal (twoI twoJ : ℕ) (A1 A2 A3 gamma kappa : ℝ) :
    Matrix (Fin (twoI + 1) × Fin (twoJ + 1)) (Fin (twoI + 1) × Fin (twoJ + 1)) ℝ :=
  let II : SpinMatR twoI := 1
  let IJ : SpinMatR twoJ := 1
  let R1sq := (realSpinX twoI * realSpinX twoI) ⊗ₖ IJ + II ⊗ₖ (realSpinX twoJ * realSpinX twoJ) -
    (2 : ℝ) • (realSpinX twoI ⊗ₖ realSpinX twoJ)
  let R2sq := (-(realSpinYIm twoI * realSpinYIm twoI)) ⊗ₖ IJ +
    II ⊗ₖ (-(realSpinYIm twoJ * realSpinYIm twoJ)) -
    (2 : ℝ) • (realSpinYIm twoI ⊗ₖ realSpinYIm twoJ)
  let R3sq := (realSpinZ twoI * realSpinZ twoI) ⊗ₖ IJ + II ⊗ₖ (realSpinZ twoJ * realSpinZ twoJ) -
    (2 : ℝ) • (realSpinZ twoI ⊗ₖ realSpinZ twoJ)
  A1 • R1sq + A2 • R2sq + A3 • R3sq + II ⊗ₖ nilssonPotentialReal twoJ gamma kappa

/-- Complex `k = 1` Triaxial PRM Hamiltonian with `I_y = -i I_{y,im}` and `J_y = +i J_{y,im}`. -/
def prmHamiltonian1pComplex (twoI twoJ : ℕ) (A1 A2 A3 gamma kappa : ℝ) :
    Matrix (Fin (twoI + 1) × Fin (twoJ + 1)) (Fin (twoI + 1) × Fin (twoJ + 1)) ℂ :=
  let II : SpinMatC twoI := 1
  let IJ : SpinMatC twoJ := 1
  let I1 := complexOfReal (realSpinX twoI)
  let I2 := rotorIy (realSpinYIm twoI)
  let I3 := complexOfReal (realSpinZ twoI)
  let J1 := complexOfReal (realSpinX twoJ)
  let J2 := particleJy (realSpinYIm twoJ)
  let J3 := complexOfReal (realSpinZ twoJ)
  let R1 := I1 ⊗ₖ IJ - II ⊗ₖ J1
  let R2 := I2 ⊗ₖ IJ - II ⊗ₖ J2
  let R3 := I3 ⊗ₖ IJ - II ⊗ₖ J3
  (A1 : ℂ) • (R1 * R1) + (A2 : ℂ) • (R2 * R2) + (A3 : ℂ) • (R3 * R3) +
    II ⊗ₖ complexOfReal (nilssonPotentialReal twoJ gamma kappa)

theorem prmHamiltonian1pReal_transpose (twoI twoJ : ℕ) (A1 A2 A3 gamma kappa : ℝ) :
    (prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa)ᵀ =
      prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa := by
  unfold prmHamiltonian1pReal
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    kronecker_transpose, Matrix.transpose_one, Matrix.transpose_mul,
    realSpinX_transpose, realSpinZ_transpose, nilssonPotentialReal_transpose,
    Matrix.transpose_neg, realSpinYIm_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    neg_kronecker, kronecker_neg]

private lemma complexOfReal_kron_diff_sq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    (complexOfReal A ⊗ₖ (1 : Matrix m m ℂ) - (1 : Matrix n n ℂ) ⊗ₖ complexOfReal B) *
      (complexOfReal A ⊗ₖ (1 : Matrix m m ℂ) - (1 : Matrix n n ℂ) ⊗ₖ complexOfReal B) =
      complexOfReal ((A * A) ⊗ₖ (1 : Matrix m m ℝ) + (1 : Matrix n n ℝ) ⊗ₖ (B * B) -
        (2 : ℝ) • (A ⊗ₖ B)) := by
  rw [sub_mul, mul_sub, mul_sub]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, ← complexOfReal_mul,
    complexOfReal_sub, complexOfReal_add, complexOfReal_smul, complexOfReal_kronecker,
    complexOfReal_one, Complex.ofReal_ofNat]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma complexOfReal_kron_rotor_particle_diff_sq {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) :
    (rotorIy A ⊗ₖ (1 : Matrix m m ℂ) - (1 : Matrix n n ℂ) ⊗ₖ particleJy B) *
      (rotorIy A ⊗ₖ (1 : Matrix m m ℂ) - (1 : Matrix n n ℂ) ⊗ₖ particleJy B) =
      complexOfReal ((-(A * A)) ⊗ₖ (1 : Matrix m m ℝ) + (1 : Matrix n n ℝ) ⊗ₖ (-(B * B)) -
        (2 : ℝ) • (A ⊗ₖ B)) := by
  have hA2 := (rotorIy_sq_real A hA).1
  have hB2 := (particleJy_sq_real B hB).1
  have hAB := (rotorIy_kronecker_particleJy A B hA hB).1
  rw [sub_mul, mul_sub, mul_sub]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hA2, hB2, hAB,
    complexOfReal_sub, complexOfReal_add, complexOfReal_smul, complexOfReal_kronecker,
    complexOfReal_one, Complex.ofReal_ofNat]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Exact Complex-to-Real PRM Equivalence (`k = 1`)**:
`complexOfReal (prmHamiltonian1pReal ...) = prmHamiltonian1pComplex ...`. -/
theorem complexOfReal_prmHamiltonian1pReal (twoI twoJ : ℕ) (A1 A2 A3 gamma kappa : ℝ) :
    complexOfReal (prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa) =
      prmHamiltonian1pComplex twoI twoJ A1 A2 A3 gamma kappa := by
  have hR1 := (complexOfReal_kron_diff_sq (realSpinX twoI) (realSpinX twoJ)).symm
  have hR2 := (complexOfReal_kron_rotor_particle_diff_sq (realSpinYIm twoI) (realSpinYIm twoJ)
    (realSpinYIm_transpose twoI) (realSpinYIm_transpose twoJ)).symm
  have hR3 := (complexOfReal_kron_diff_sq (realSpinZ twoI) (realSpinZ twoJ)).symm
  unfold prmHamiltonian1pReal prmHamiltonian1pComplex
  simp only [complexOfReal_add, complexOfReal_smul, complexOfReal_kronecker, complexOfReal_one]
  rw [hR1, hR2, hR3]

/-- Combined 2-particle `x` spin `J₁ₓ ⊗ 1 + 1 ⊗ J₂ₓ`. -/
def twoParticleJx (twoJ1 twoJ2 : ℕ) :
    Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ :=
  realSpinX twoJ1 ⊗ₖ (1 : SpinMatR twoJ2) + (1 : SpinMatR twoJ1) ⊗ₖ realSpinX twoJ2

/-- Combined 2-particle imaginary `y` spin `J_{1y,im} ⊗ 1 + 1 ⊗ J_{2y,im}`. -/
def twoParticleJyIm (twoJ1 twoJ2 : ℕ) :
    Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ :=
  realSpinYIm twoJ1 ⊗ₖ (1 : SpinMatR twoJ2) + (1 : SpinMatR twoJ1) ⊗ₖ realSpinYIm twoJ2

/-- Combined 2-particle `z` spin `J₁_z ⊗ 1 + 1 ⊗ J₂_z`. -/
def twoParticleJz (twoJ1 twoJ2 : ℕ) :
    Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ :=
  realSpinZ twoJ1 ⊗ₖ (1 : SpinMatR twoJ2) + (1 : SpinMatR twoJ1) ⊗ₖ realSpinZ twoJ2

/-- Real `T = 0` proton-neutron dot interaction `j₁ · j₂ = J₁ₓ⊗J₂ₓ - J₁_{y,im}⊗J₂_{y,im} + J₁_z⊗J₂_z`. -/
def j1DotJ2Real (twoJ1 twoJ2 : ℕ) :
    Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ :=
  realSpinX twoJ1 ⊗ₖ realSpinX twoJ2 - realSpinYIm twoJ1 ⊗ₖ realSpinYIm twoJ2 +
    realSpinZ twoJ1 ⊗ₖ realSpinZ twoJ2

/-- Combined 2-particle deformed + `T = 0` pn Hamiltonian. -/
def valence2pReal (twoJ1 twoJ2 : ℕ) (gamma kappa1 kappa2 v_pn : ℝ) :
    Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ :=
  nilssonPotentialReal twoJ1 gamma kappa1 ⊗ₖ (1 : SpinMatR twoJ2) +
    (1 : SpinMatR twoJ1) ⊗ₖ nilssonPotentialReal twoJ2 gamma kappa2 +
    v_pn • j1DotJ2Real twoJ1 twoJ2

/-- `k = 2` real-symmetric Triaxial PRM Hamiltonian (`⁶⁶As`: `πg_{9/2} ⊗ νg_{9/2}`). -/
def prmHamiltonian2pReal (twoI twoJ1 twoJ2 : ℕ) (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ) :
    Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
      (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ :=
  let II : SpinMatR twoI := 1
  let IJ : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ := 1
  let Jx := twoParticleJx twoJ1 twoJ2
  let JyIm := twoParticleJyIm twoJ1 twoJ2
  let Jz := twoParticleJz twoJ1 twoJ2
  let R1sq := (realSpinX twoI * realSpinX twoI) ⊗ₖ IJ + II ⊗ₖ (Jx * Jx) -
    (2 : ℝ) • (realSpinX twoI ⊗ₖ Jx)
  let R2sq := (-(realSpinYIm twoI * realSpinYIm twoI)) ⊗ₖ IJ + II ⊗ₖ (-(JyIm * JyIm)) -
    (2 : ℝ) • (realSpinYIm twoI ⊗ₖ JyIm)
  let R3sq := (realSpinZ twoI * realSpinZ twoI) ⊗ₖ IJ + II ⊗ₖ (Jz * Jz) -
    (2 : ℝ) • (realSpinZ twoI ⊗ₖ Jz)
  A1 • R1sq + A2 • R2sq + A3 • R3sq + II ⊗ₖ valence2pReal twoJ1 twoJ2 gamma kappa1 kappa2 v_pn

/-- Complex `k = 2` Triaxial PRM Hamiltonian with `I_y = -i I_{y,im}` and `J_{a,y} = +i J_{a,y,im}`. -/
def prmHamiltonian2pComplex (twoI twoJ1 twoJ2 : ℕ) (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ) :
    Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
      (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℂ :=
  let II : SpinMatC twoI := 1
  let IJ : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℂ := 1
  let I1 := complexOfReal (realSpinX twoI)
  let I2 := rotorIy (realSpinYIm twoI)
  let I3 := complexOfReal (realSpinZ twoI)
  let Jx := complexOfReal (twoParticleJx twoJ1 twoJ2)
  let Jy := particleJy (twoParticleJyIm twoJ1 twoJ2)
  let Jz := complexOfReal (twoParticleJz twoJ1 twoJ2)
  let R1 := I1 ⊗ₖ IJ - II ⊗ₖ Jx
  let R2 := I2 ⊗ₖ IJ - II ⊗ₖ Jy
  let R3 := I3 ⊗ₖ IJ - II ⊗ₖ Jz
  let JdotJC : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℂ :=
    complexOfReal (realSpinX twoJ1) ⊗ₖ complexOfReal (realSpinX twoJ2) +
    particleJy (realSpinYIm twoJ1) ⊗ₖ particleJy (realSpinYIm twoJ2) +
    complexOfReal (realSpinZ twoJ1) ⊗ₖ complexOfReal (realSpinZ twoJ2)
  let hValC := complexOfReal (nilssonPotentialReal twoJ1 gamma kappa1) ⊗ₖ (1 : SpinMatC twoJ2) +
    (1 : SpinMatC twoJ1) ⊗ₖ complexOfReal (nilssonPotentialReal twoJ2 gamma kappa2) +
    (v_pn : ℂ) • JdotJC
  (A1 : ℂ) • (R1 * R1) + (A2 : ℂ) • (R2 * R2) + (A3 : ℂ) • (R3 * R3) + II ⊗ₖ hValC

theorem twoParticleJx_transpose (twoJ1 twoJ2 : ℕ) :
    (twoParticleJx twoJ1 twoJ2)ᵀ = twoParticleJx twoJ1 twoJ2 := by
  unfold twoParticleJx
  simp only [Matrix.transpose_add, kronecker_transpose, Matrix.transpose_one,
    realSpinX_transpose]

theorem twoParticleJyIm_transpose (twoJ1 twoJ2 : ℕ) :
    (twoParticleJyIm twoJ1 twoJ2)ᵀ = -twoParticleJyIm twoJ1 twoJ2 := by
  unfold twoParticleJyIm
  rw [Matrix.transpose_add, kronecker_transpose, kronecker_transpose,
    Matrix.transpose_one, Matrix.transpose_one, realSpinYIm_transpose, realSpinYIm_transpose,
    neg_kronecker, kronecker_neg, neg_add]

theorem twoParticleJz_transpose (twoJ1 twoJ2 : ℕ) :
    (twoParticleJz twoJ1 twoJ2)ᵀ = twoParticleJz twoJ1 twoJ2 := by
  unfold twoParticleJz
  simp only [Matrix.transpose_add, kronecker_transpose, Matrix.transpose_one,
    realSpinZ_transpose]

theorem j1DotJ2Real_transpose (twoJ1 twoJ2 : ℕ) :
    (j1DotJ2Real twoJ1 twoJ2)ᵀ = j1DotJ2Real twoJ1 twoJ2 := by
  unfold j1DotJ2Real
  simp only [Matrix.transpose_add, Matrix.transpose_sub, kronecker_transpose,
    realSpinX_transpose, realSpinYIm_transpose, realSpinZ_transpose,
    neg_kronecker, kronecker_neg, neg_neg]

theorem valence2pReal_transpose (twoJ1 twoJ2 : ℕ) (gamma kappa1 kappa2 v_pn : ℝ) :
    (valence2pReal twoJ1 twoJ2 gamma kappa1 kappa2 v_pn)ᵀ =
      valence2pReal twoJ1 twoJ2 gamma kappa1 kappa2 v_pn := by
  unfold valence2pReal
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
    kronecker_transpose, kronecker_transpose, Matrix.transpose_one, Matrix.transpose_one,
    nilssonPotentialReal_transpose, nilssonPotentialReal_transpose, j1DotJ2Real_transpose]

theorem prmHamiltonian2pReal_transpose
    (twoI twoJ1 twoJ2 : ℕ) (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ) :
    (prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn)ᵀ =
      prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn := by
  unfold prmHamiltonian2pReal
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    kronecker_transpose, Matrix.transpose_one, Matrix.transpose_mul,
    realSpinX_transpose, realSpinZ_transpose, twoParticleJx_transpose, twoParticleJz_transpose,
    valence2pReal_transpose, Matrix.transpose_neg, realSpinYIm_transpose,
    twoParticleJyIm_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    neg_kronecker, kronecker_neg]

/-- **Exact Complex-to-Real PRM Equivalence (`k = 2`)**:
`complexOfReal (prmHamiltonian2pReal ...) = prmHamiltonian2pComplex ...`. -/
theorem complexOfReal_prmHamiltonian2pReal
    (twoI twoJ1 twoJ2 : ℕ) (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ) :
    complexOfReal (prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn) =
      prmHamiltonian2pComplex twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn := by
  have hR1 := (complexOfReal_kron_diff_sq (realSpinX twoI) (twoParticleJx twoJ1 twoJ2)).symm
  have hR2 := (complexOfReal_kron_rotor_particle_diff_sq (realSpinYIm twoI)
    (twoParticleJyIm twoJ1 twoJ2) (realSpinYIm_transpose twoI)
    (twoParticleJyIm_transpose twoJ1 twoJ2)).symm
  have hR3 := (complexOfReal_kron_diff_sq (realSpinZ twoI) (twoParticleJz twoJ1 twoJ2)).symm
  have hjdot : complexOfReal (j1DotJ2Real twoJ1 twoJ2) =
      complexOfReal (realSpinX twoJ1) ⊗ₖ complexOfReal (realSpinX twoJ2) +
        particleJy (realSpinYIm twoJ1) ⊗ₖ particleJy (realSpinYIm twoJ2) +
        complexOfReal (realSpinZ twoJ1) ⊗ₖ complexOfReal (realSpinZ twoJ2) := by
    have hjj := (particleJy_kronecker_particleJy (realSpinYIm twoJ1) (realSpinYIm twoJ2)
      (realSpinYIm_transpose twoJ1) (realSpinYIm_transpose twoJ2)).1
    unfold j1DotJ2Real
    simp only [complexOfReal_add, complexOfReal_sub, complexOfReal_neg,
      complexOfReal_kronecker, hjj]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring
  unfold prmHamiltonian2pReal prmHamiltonian2pComplex valence2pReal
  simp only [complexOfReal_add, complexOfReal_smul, complexOfReal_kronecker, complexOfReal_one]
  rw [hR1, hR2, hR3, hjdot]

/-! ### 4. `D₂` Rotor Symmetries `R₃(π)`, `R₁(π)` & Subspace Projectors (`k = 1, 2`) -/

private lemma diag_mul_anticomm_of_odd {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → ℝ) (M : Matrix α α ℝ) (h : ∀ i j, M i j ≠ 0 → s i = -s j) :
    Matrix.diagonal s * M = -(M * Matrix.diagonal s) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
  by_cases hM : M i j = 0
  · simp [hM]
  · rw [h i j hM]; ring

private lemma comm_of_anticomm_pair {α : Type*} [Fintype α] [DecidableEq α]
    (D A B : Matrix α α ℝ) (hA : D * A = -(A * D)) (hB : D * B = -(B * D)) :
    D * (A * B) = (A * B) * D := by
  calc
    D * (A * B) = (D * A) * B := by rw [Matrix.mul_assoc]
    _ = -(A * D) * B := by rw [hA]
    _ = -(A * (D * B)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(A * (-(B * D))) := by rw [hB]
    _ = (A * B) * D := by rw [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

private lemma comm_add {α : Type*} [Fintype α] [DecidableEq α]
    (D A B : Matrix α α ℝ) (hA : D * A = A * D) (hB : D * B = B * D) :
    D * (A + B) = (A + B) * D := by
  rw [Matrix.mul_add, Matrix.add_mul, hA, hB]

private lemma comm_sub {α : Type*} [Fintype α] [DecidableEq α]
    (D A B : Matrix α α ℝ) (hA : D * A = A * D) (hB : D * B = B * D) :
    D * (A - B) = (A - B) * D := by
  rw [Matrix.mul_sub, Matrix.sub_mul, hA, hB]

private lemma comm_smul {α : Type*} [Fintype α] [DecidableEq α]
    (D A : Matrix α α ℝ) (c : ℝ) (hA : D * A = A * D) :
    D * (c • A) = (c • A) * D := by
  rw [Matrix.mul_smul, Matrix.smul_mul, hA]

private lemma anticomm_add {α : Type*} [Fintype α] [DecidableEq α]
    (D A B : Matrix α α ℝ) (hA : D * A = -(A * D)) (hB : D * B = -(B * D)) :
    D * (A + B) = -((A + B) * D) := by
  rw [Matrix.mul_add, Matrix.add_mul, hA, hB, neg_add]

private lemma anticomm_sub {α : Type*} [Fintype α] [DecidableEq α]
    (D A B : Matrix α α ℝ) (hA : D * A = -(A * D)) (hB : D * B = -(B * D)) :
    D * (A - B) = -((A - B) * D) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, hA, hB]
  abel

private lemma anticomm_smul {α : Type*} [Fintype α] [DecidableEq α]
    (D A : Matrix α α ℝ) (c : ℝ) (hA : D * A = -(A * D)) :
    D * (c • A) = -((c • A) * D) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, hA, smul_neg]

private lemma sign_neg_eq_iff (n : ℤ) : ((-n) % 2 = 0) ↔ (n % 2 = 0) := by
  omega

private lemma sign_shift_one {n m : ℤ} (h : n - m = 1 ∨ m - n = 1) :
    (if n % 2 = 0 then (1 : ℝ) else -1) = -(if m % 2 = 0 then (1 : ℝ) else -1) := by
  rcases h with h1 | h1
  · have hn : n = m + 1 := by omega
    rw [hn]
    rcases Int.emod_two_eq_zero_or_one m with hm | hm <;> simp [Int.add_emod, hm]
  · have hm : m = n + 1 := by omega
    rw [hm]
    rcases Int.emod_two_eq_zero_or_one n with hn | hn <;> simp [Int.add_emod, hn]

/-- `K - Ω` integer index on the `k = 1` coupled space `Fin (twoI + 1) × Fin (twoJ + 1)`. -/
def kMinusOmega1p (twoI twoJ : ℕ) (p : Fin (twoI + 1) × Fin (twoJ + 1)) : ℤ :=
  (p.1.val : ℤ) - (p.2.val : ℤ) - ((twoI : ℤ) - (twoJ : ℤ)) / 2

/-- Diagonal `R₃(π)` phase `(-1)^(K - Ω)` on the `k = 1` coupled space. -/
def r3Sign1p (twoI twoJ : ℕ) (p : Fin (twoI + 1) × Fin (twoJ + 1)) : ℝ :=
  if kMinusOmega1p twoI twoJ p % 2 = 0 then 1 else -1

/-- `R₃(π)` symmetry operator on `k = 1` PRM space. -/
def prmR3Pi1p (twoI twoJ : ℕ) :
    Matrix (Fin (twoI + 1) × Fin (twoJ + 1)) (Fin (twoI + 1) × Fin (twoJ + 1)) ℝ :=
  Matrix.diagonal (r3Sign1p twoI twoJ)

/-- `R₁(π) = (-1)^(I - j) (Pflip_I ⊗ Pflip_j)` on `k = 1` PRM space. -/
def prmR1Pi1p (twoI twoJ : ℕ) :
    Matrix (Fin (twoI + 1) × Fin (twoJ + 1)) (Fin (twoI + 1) × Fin (twoJ + 1)) ℝ :=
  ((-1 : ℝ) ^ (((twoI : ℤ) - (twoJ : ℤ)) / 2)) • (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ)

/-- `D₂` invariant subspace projector `(1/4)(1 + R₃(π))(1 + R₁(π))` for `k = 1`. -/
def prmD2Projector1p (twoI twoJ : ℕ) :
    Matrix (Fin (twoI + 1) × Fin (twoJ + 1)) (Fin (twoI + 1) × Fin (twoJ + 1)) ℝ :=
  (1 / 4 : ℝ) • ((1 + prmR3Pi1p twoI twoJ) * (1 + prmR1Pi1p twoI twoJ))

theorem prmR3Pi1p_transpose (twoI twoJ : ℕ) :
    (prmR3Pi1p twoI twoJ)ᵀ = prmR3Pi1p twoI twoJ :=
  Matrix.diagonal_transpose _

theorem prmR1Pi1p_transpose (twoI twoJ : ℕ) :
    (prmR1Pi1p twoI twoJ)ᵀ = prmR1Pi1p twoI twoJ := by
  unfold prmR1Pi1p
  rw [Matrix.transpose_smul, kronecker_transpose, realSpinFlip_transpose,
    realSpinFlip_transpose]

theorem prmR3Pi1p_sq (twoI twoJ : ℕ) :
    prmR3Pi1p twoI twoJ * prmR3Pi1p twoI twoJ = 1 := by
  unfold prmR3Pi1p
  rw [Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp [r3Sign1p]; split_ifs <;> norm_num
  · simp [hpq]

theorem prmR1Pi1p_sq (twoI twoJ : ℕ) :
    prmR1Pi1p twoI twoJ * prmR1Pi1p twoI twoJ = 1 := by
  unfold prmR1Pi1p
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_kronecker_mul,
    realSpinFlip_sq, realSpinFlip_sq, one_kronecker_one]
  have hpow : ((-1 : ℝ) ^ (((twoI : ℤ) - (twoJ : ℤ)) / 2)) *
      ((-1 : ℝ) ^ (((twoI : ℤ) - (twoJ : ℤ)) / 2)) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  rw [hpow, one_smul]

theorem prmR1Pi1p_comm_prmR3Pi1p (twoI twoJ : ℕ) (hpar : twoI % 2 = twoJ % 2) :
    prmR1Pi1p twoI twoJ * prmR3Pi1p twoI twoJ = prmR3Pi1p twoI twoJ * prmR1Pi1p twoI twoJ := by
  have hparZ : (twoI : ℤ) % 2 = (twoJ : ℤ) % 2 := by exact_mod_cast hpar
  have hflip : ∀ p : Fin (twoI + 1) × Fin (twoJ + 1),
      r3Sign1p twoI twoJ (flipIdx twoI p.1, flipIdx twoJ p.2) = r3Sign1p twoI twoJ p := by
    intro p
    have hdiv : ((twoI : ℤ) - (twoJ : ℤ)) = 2 * (((twoI : ℤ) - (twoJ : ℤ)) / 2) := by omega
    have hkm : kMinusOmega1p twoI twoJ (flipIdx twoI p.1, flipIdx twoJ p.2) =
        -kMinusOmega1p twoI twoJ p := by
      unfold kMinusOmega1p flipIdx
      have h1 : p.1.val ≤ twoI := by omega
      have h2 : p.2.val ≤ twoJ := by omega
      rw [Nat.cast_sub h1, Nat.cast_sub h2]
      linarith
    simp only [r3Sign1p, hkm, sign_neg_eq_iff]
  unfold prmR1Pi1p prmR3Pi1p
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  ext p q
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, kronecker_apply, realSpinFlip,
    Matrix.of_apply]
  by_cases h1 : p.1 = flipIdx twoI q.1 <;> by_cases h2 : p.2 = flipIdx twoJ q.2
  · have hp : p = (flipIdx twoI q.1, flipIdx twoJ q.2) := Prod.ext h1 h2
    simp [h1, h2, hp, hflip q]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

theorem prmD2Projector1p_transpose (twoI twoJ : ℕ) (hpar : twoI % 2 = twoJ % 2) :
    (prmD2Projector1p twoI twoJ)ᵀ = prmD2Projector1p twoI twoJ := by
  unfold prmD2Projector1p
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_one, prmR1Pi1p_transpose, prmR3Pi1p_transpose]
  congr 1
  calc
    (1 + prmR1Pi1p twoI twoJ) * (1 + prmR3Pi1p twoI twoJ)
        = 1 + prmR3Pi1p twoI twoJ + prmR1Pi1p twoI twoJ +
            prmR1Pi1p twoI twoJ * prmR3Pi1p twoI twoJ := by noncomm_ring
    _ = 1 + prmR3Pi1p twoI twoJ + prmR1Pi1p twoI twoJ +
          prmR3Pi1p twoI twoJ * prmR1Pi1p twoI twoJ := by
        rw [prmR1Pi1p_comm_prmR3Pi1p twoI twoJ hpar]
    _ = (1 + prmR3Pi1p twoI twoJ) * (1 + prmR1Pi1p twoI twoJ) := by noncomm_ring

theorem prmD2Projector1p_idempotent (twoI twoJ : ℕ) (hpar : twoI % 2 = twoJ % 2) :
    prmD2Projector1p twoI twoJ * prmD2Projector1p twoI twoJ = prmD2Projector1p twoI twoJ := by
  have hcomm := prmR1Pi1p_comm_prmR3Pi1p twoI twoJ hpar
  have hr3 : prmR3Pi1p twoI twoJ * prmR3Pi1p twoI twoJ = 1 := prmR3Pi1p_sq twoI twoJ
  have hr1 : prmR1Pi1p twoI twoJ * prmR1Pi1p twoI twoJ = 1 := prmR1Pi1p_sq twoI twoJ
  let R3 := prmR3Pi1p twoI twoJ
  let R1 := prmR1Pi1p twoI twoJ
  have h3sq : (1 + R3) * (1 + R3) = (2 : ℝ) • (1 + R3) := by
    calc
      (1 + R3) * (1 + R3) = 1 + R3 + R3 + R3 * R3 := by noncomm_ring
      _ = 1 + R3 + R3 + 1 := by rw [hr3]
      _ = (2 : ℝ) • (1 + R3) := by ext p q; simp [two_smul]; ring
  have h1sq : (1 + R1) * (1 + R1) = (2 : ℝ) • (1 + R1) := by
    calc
      (1 + R1) * (1 + R1) = 1 + R1 + R1 + R1 * R1 := by noncomm_ring
      _ = 1 + R1 + R1 + 1 := by rw [hr1]
      _ = (2 : ℝ) • (1 + R1) := by ext p q; simp [two_smul]; ring
  have h13 : (1 + R1) * (1 + R3) = (1 + R3) * (1 + R1) := by
    calc
      (1 + R1) * (1 + R3) = 1 + R3 + R1 + R1 * R3 := by noncomm_ring
      _ = 1 + R3 + R1 + R3 * R1 := by rw [hcomm]
      _ = (1 + R3) * (1 + R1) := by noncomm_ring
  unfold prmD2Projector1p
  change (1 / 4 : ℝ) • ((1 + R3) * (1 + R1)) * ((1 / 4 : ℝ) • ((1 + R3) * (1 + R1))) =
    (1 / 4 : ℝ) • ((1 + R3) * (1 + R1))
  calc
    (1 / 4 : ℝ) • ((1 + R3) * (1 + R1)) * ((1 / 4 : ℝ) • ((1 + R3) * (1 + R1)))
        = (1 / 16 : ℝ) • ((1 + R3) * ((1 + R1) * (1 + R3)) * (1 + R1)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.mul_assoc]
          norm_num
    _ = (1 / 16 : ℝ) • (((1 + R3) * (1 + R3)) * ((1 + R1) * (1 + R1))) := by
          rw [h13]; noncomm_ring
    _ = (1 / 16 : ℝ) • ((2 : ℝ) • (1 + R3) * ((2 : ℝ) • (1 + R1))) := by
          rw [h3sq, h1sq]
    _ = (1 / 4 : ℝ) • ((1 + R3) * (1 + R1)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
          norm_num

private lemma prmR3Pi1p_anticomm_plus_left (twoI twoJ : ℕ) :
    prmR3Pi1p twoI twoJ * (realSpinPlus twoI ⊗ₖ (1 : SpinMatR twoJ)) =
      -((realSpinPlus twoI ⊗ₖ (1 : SpinMatR twoJ)) * prmR3Pi1p twoI twoJ) := by
  refine diag_mul_anticomm_of_odd (r3Sign1p twoI twoJ) _ ?_
  intro p q hpq
  by_cases h1 : p.1.val = q.1.val + 1
  · by_cases h2 : p.2 = q.2
    · have h1z : (p.1.val : ℤ) = (q.1.val : ℤ) + 1 := by exact_mod_cast h1
      have hkm : kMinusOmega1p twoI twoJ p - kMinusOmega1p twoI twoJ q = 1 := by
        unfold kMinusOmega1p; rw [h1z, h2]; omega
      exact sign_shift_one (Or.inl hkm)
    · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h2]
  · exfalso; apply hpq; simp [kronecker_apply, realSpinPlus_apply, h1]

private lemma prmR3Pi1p_anticomm_minus_left (twoI twoJ : ℕ) :
    prmR3Pi1p twoI twoJ * (realSpinMinus twoI ⊗ₖ (1 : SpinMatR twoJ)) =
      -((realSpinMinus twoI ⊗ₖ (1 : SpinMatR twoJ)) * prmR3Pi1p twoI twoJ) := by
  refine diag_mul_anticomm_of_odd (r3Sign1p twoI twoJ) _ ?_
  intro p q hpq
  by_cases h1 : q.1.val = p.1.val + 1
  · by_cases h2 : p.2 = q.2
    · have h1z : (q.1.val : ℤ) = (p.1.val : ℤ) + 1 := by exact_mod_cast h1
      have hkm : kMinusOmega1p twoI twoJ q - kMinusOmega1p twoI twoJ p = 1 := by
        unfold kMinusOmega1p; rw [h1z, h2]; omega
      exact sign_shift_one (Or.inr hkm)
    · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h2]
  · exfalso; apply hpq; simp [kronecker_apply, realSpinMinus_apply, h1]

private lemma prmR3Pi1p_anticomm_plus_right (twoI twoJ : ℕ) :
    prmR3Pi1p twoI twoJ * ((1 : SpinMatR twoI) ⊗ₖ realSpinPlus twoJ) =
      -(((1 : SpinMatR twoI) ⊗ₖ realSpinPlus twoJ) * prmR3Pi1p twoI twoJ) := by
  refine diag_mul_anticomm_of_odd (r3Sign1p twoI twoJ) _ ?_
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2.val = q.2.val + 1
    · have h2z : (p.2.val : ℤ) = (q.2.val : ℤ) + 1 := by exact_mod_cast h2
      have hkm : kMinusOmega1p twoI twoJ q - kMinusOmega1p twoI twoJ p = 1 := by
        unfold kMinusOmega1p; rw [h1, h2z]; omega
      exact sign_shift_one (Or.inr hkm)
    · exfalso; apply hpq; simp [kronecker_apply, realSpinPlus_apply, h2]
  · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h1]

private lemma prmR3Pi1p_anticomm_minus_right (twoI twoJ : ℕ) :
    prmR3Pi1p twoI twoJ * ((1 : SpinMatR twoI) ⊗ₖ realSpinMinus twoJ) =
      -(((1 : SpinMatR twoI) ⊗ₖ realSpinMinus twoJ) * prmR3Pi1p twoI twoJ) := by
  refine diag_mul_anticomm_of_odd (r3Sign1p twoI twoJ) _ ?_
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · by_cases h2 : q.2.val = p.2.val + 1
    · have h2z : (q.2.val : ℤ) = (p.2.val : ℤ) + 1 := by exact_mod_cast h2
      have hkm : kMinusOmega1p twoI twoJ p - kMinusOmega1p twoI twoJ q = 1 := by
        unfold kMinusOmega1p; rw [h1, h2z]; omega
      exact sign_shift_one (Or.inl hkm)
    · exfalso; apply hpq; simp [kronecker_apply, realSpinMinus_apply, h2]
  · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h1]

private lemma kron_conj_sum_sq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (PI : Matrix n n ℝ) (PJ : Matrix m m ℝ)
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (s : ℝ)
    (hPI : PI * PI = 1) (hPJ : PJ * PJ = 1)
    (hA : PI * A * PI = s • A) (hB : PJ * B * PJ = s • B) (hs : s * s = 1) :
    (PI ⊗ₖ PJ) * ((A * A) ⊗ₖ (1 : Matrix m m ℝ) + (1 : Matrix n n ℝ) ⊗ₖ (B * B) -
        (2 : ℝ) • (A ⊗ₖ B)) * (PI ⊗ₖ PJ) =
      (A * A) ⊗ₖ (1 : Matrix m m ℝ) + (1 : Matrix n n ℝ) ⊗ₖ (B * B) - (2 : ℝ) • (A ⊗ₖ B) := by
  have hAA : PI * (A * A) * PI = A * A := by
    calc
      PI * (A * A) * PI = PI * A * (PI * PI) * A * PI := by rw [hPI]; noncomm_ring
      _ = (PI * A * PI) * (PI * A * PI) := by noncomm_ring
      _ = (s • A) * (s • A) := by rw [hA]
      _ = (s * s) • (A * A) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = A * A := by rw [hs, one_smul]
  have hBB : PJ * (B * B) * PJ = B * B := by
    calc
      PJ * (B * B) * PJ = PJ * B * (PJ * PJ) * B * PJ := by rw [hPJ]; noncomm_ring
      _ = (PJ * B * PJ) * (PJ * B * PJ) := by noncomm_ring
      _ = (s • B) * (s • B) := by rw [hB]
      _ = (s * s) • (B * B) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = B * B := by rw [hs, one_smul]
  have hI1 : PI * (1 : Matrix n n ℝ) * PI = 1 := by rw [Matrix.mul_one, hPI]
  have hJ1 : PJ * (1 : Matrix m m ℝ) * PJ = 1 := by rw [Matrix.mul_one, hPJ]
  have hAB : (PI ⊗ₖ PJ) * (A ⊗ₖ B) * (PI ⊗ₖ PJ) = A ⊗ₖ B := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hA, hB, smul_kronecker, kronecker_smul,
      smul_smul, hs, one_smul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hAB]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAA, hJ1,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hI1, hBB]

private lemma kron_conj_neg_sum_sq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (PI : Matrix n n ℝ) (PJ : Matrix m m ℝ)
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (s : ℝ)
    (hPI : PI * PI = 1) (hPJ : PJ * PJ = 1)
    (hA : PI * A * PI = s • A) (hB : PJ * B * PJ = s • B) (hs : s * s = 1) :
    (PI ⊗ₖ PJ) * ((-(A * A)) ⊗ₖ (1 : Matrix m m ℝ) + (1 : Matrix n n ℝ) ⊗ₖ (-(B * B)) -
        (2 : ℝ) • (A ⊗ₖ B)) * (PI ⊗ₖ PJ) =
      (-(A * A)) ⊗ₖ (1 : Matrix m m ℝ) + (1 : Matrix n n ℝ) ⊗ₖ (-(B * B)) - (2 : ℝ) • (A ⊗ₖ B) := by
  have hAA : PI * (-(A * A)) * PI = -(A * A) := by
    rw [Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    calc
      PI * (A * A) * PI = PI * A * (PI * PI) * A * PI := by rw [hPI]; noncomm_ring
      _ = (PI * A * PI) * (PI * A * PI) := by noncomm_ring
      _ = (s • A) * (s • A) := by rw [hA]
      _ = (s * s) • (A * A) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = A * A := by rw [hs, one_smul]
  have hBB : PJ * (-(B * B)) * PJ = -(B * B) := by
    rw [Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    calc
      PJ * (B * B) * PJ = PJ * B * (PJ * PJ) * B * PJ := by rw [hPJ]; noncomm_ring
      _ = (PJ * B * PJ) * (PJ * B * PJ) := by noncomm_ring
      _ = (s • B) * (s • B) := by rw [hB]
      _ = (s * s) • (B * B) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = B * B := by rw [hs, one_smul]
  have hI1 : PI * (1 : Matrix n n ℝ) * PI = 1 := by rw [Matrix.mul_one, hPI]
  have hJ1 : PJ * (1 : Matrix m m ℝ) * PJ = 1 := by rw [Matrix.mul_one, hPJ]
  have hAB : (PI ⊗ₖ PJ) * (A ⊗ₖ B) * (PI ⊗ₖ PJ) = A ⊗ₖ B := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hA, hB, smul_kronecker, kronecker_smul,
      smul_smul, hs, one_smul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, hAB]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAA, hJ1,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hI1, hBB]

private lemma comm_kron_kinetic {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (D : Matrix (n × m) (n × m) ℝ)
    (Ax Ay Az : Matrix n n ℝ) (Bx By Bz : Matrix m m ℝ)
    (hAx : D * (Ax ⊗ₖ (1 : Matrix m m ℝ)) = -((Ax ⊗ₖ (1 : Matrix m m ℝ)) * D))
    (hBx : D * ((1 : Matrix n n ℝ) ⊗ₖ Bx) = -(((1 : Matrix n n ℝ) ⊗ₖ Bx) * D))
    (hAy : D * (Ay ⊗ₖ (1 : Matrix m m ℝ)) = -((Ay ⊗ₖ (1 : Matrix m m ℝ)) * D))
    (hBy : D * ((1 : Matrix n n ℝ) ⊗ₖ By) = -(((1 : Matrix n n ℝ) ⊗ₖ By) * D))
    (hAz : D * (Az ⊗ₖ (1 : Matrix m m ℝ)) = (Az ⊗ₖ (1 : Matrix m m ℝ)) * D)
    (hBz : D * ((1 : Matrix n n ℝ) ⊗ₖ Bz) = ((1 : Matrix n n ℝ) ⊗ₖ Bz) * D)
    (A1 A2 A3 : ℝ) :
    let II : Matrix n n ℝ := 1
    let IJ : Matrix m m ℝ := 1
    let R1sq := (Ax * Ax) ⊗ₖ IJ + II ⊗ₖ (Bx * Bx) - (2 : ℝ) • (Ax ⊗ₖ Bx)
    let R2sq := (-(Ay * Ay)) ⊗ₖ IJ + II ⊗ₖ (-(By * By)) - (2 : ℝ) • (Ay ⊗ₖ By)
    let R3sq := (Az * Az) ⊗ₖ IJ + II ⊗ₖ (Bz * Bz) - (2 : ℝ) • (Az ⊗ₖ Bz)
    D * (A1 • R1sq + A2 • R2sq + A3 • R3sq) = (A1 • R1sq + A2 • R2sq + A3 • R3sq) * D := by
  intro II IJ R1sq R2sq R3sq
  dsimp only [II, IJ, R1sq, R2sq, R3sq]
  have h11 : D * ((Ax * Ax) ⊗ₖ (1 : Matrix m m ℝ)) = ((Ax * Ax) ⊗ₖ (1 : Matrix m m ℝ)) * D := by
    have hmul : (Ax ⊗ₖ (1 : Matrix m m ℝ)) * (Ax ⊗ₖ (1 : Matrix m m ℝ)) =
        (Ax * Ax) ⊗ₖ (1 : Matrix m m ℝ) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]; exact comm_of_anticomm_pair D _ _ hAx hAx
  have h12 : D * ((1 : Matrix n n ℝ) ⊗ₖ (Bx * Bx)) = ((1 : Matrix n n ℝ) ⊗ₖ (Bx * Bx)) * D := by
    have hmul : ((1 : Matrix n n ℝ) ⊗ₖ Bx) * ((1 : Matrix n n ℝ) ⊗ₖ Bx) =
        (1 : Matrix n n ℝ) ⊗ₖ (Bx * Bx) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]; exact comm_of_anticomm_pair D _ _ hBx hBx
  have h13 : D * (Ax ⊗ₖ Bx) = (Ax ⊗ₖ Bx) * D := by
    have hmul : (Ax ⊗ₖ (1 : Matrix m m ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ Bx) = Ax ⊗ₖ Bx := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]; exact comm_of_anticomm_pair D _ _ hAx hBx
  have h21 : D * ((-(Ay * Ay)) ⊗ₖ (1 : Matrix m m ℝ)) =
      ((-(Ay * Ay)) ⊗ₖ (1 : Matrix m m ℝ)) * D := by
    rw [neg_kronecker, Matrix.mul_neg, Matrix.neg_mul]; congr 1
    have hmul : (Ay ⊗ₖ (1 : Matrix m m ℝ)) * (Ay ⊗ₖ (1 : Matrix m m ℝ)) =
        (Ay * Ay) ⊗ₖ (1 : Matrix m m ℝ) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]; exact comm_of_anticomm_pair D _ _ hAy hAy
  have h22 : D * ((1 : Matrix n n ℝ) ⊗ₖ (-(By * By))) =
      ((1 : Matrix n n ℝ) ⊗ₖ (-(By * By))) * D := by
    rw [kronecker_neg, Matrix.mul_neg, Matrix.neg_mul]; congr 1
    have hmul : ((1 : Matrix n n ℝ) ⊗ₖ By) * ((1 : Matrix n n ℝ) ⊗ₖ By) =
        (1 : Matrix n n ℝ) ⊗ₖ (By * By) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]; exact comm_of_anticomm_pair D _ _ hBy hBy
  have h23 : D * (Ay ⊗ₖ By) = (Ay ⊗ₖ By) * D := by
    have hmul : (Ay ⊗ₖ (1 : Matrix m m ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ By) = Ay ⊗ₖ By := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]; exact comm_of_anticomm_pair D _ _ hAy hBy
  have h31 : D * ((Az * Az) ⊗ₖ (1 : Matrix m m ℝ)) = ((Az * Az) ⊗ₖ (1 : Matrix m m ℝ)) * D := by
    have hmul : (Az ⊗ₖ (1 : Matrix m m ℝ)) * (Az ⊗ₖ (1 : Matrix m m ℝ)) =
        (Az * Az) ⊗ₖ (1 : Matrix m m ℝ) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul, ← Matrix.mul_assoc, hAz, Matrix.mul_assoc, hAz, ← Matrix.mul_assoc]
  have h32 : D * ((1 : Matrix n n ℝ) ⊗ₖ (Bz * Bz)) = ((1 : Matrix n n ℝ) ⊗ₖ (Bz * Bz)) * D := by
    have hmul : ((1 : Matrix n n ℝ) ⊗ₖ Bz) * ((1 : Matrix n n ℝ) ⊗ₖ Bz) =
        (1 : Matrix n n ℝ) ⊗ₖ (Bz * Bz) := by
      rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul, ← Matrix.mul_assoc, hBz, Matrix.mul_assoc, hBz, ← Matrix.mul_assoc]
  have h33 : D * (Az ⊗ₖ Bz) = (Az ⊗ₖ Bz) * D := by
    have hmul : (Az ⊗ₖ (1 : Matrix m m ℝ)) * ((1 : Matrix n n ℝ) ⊗ₖ Bz) = Az ⊗ₖ Bz := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul, ← Matrix.mul_assoc, hAz, Matrix.mul_assoc, hBz, ← Matrix.mul_assoc]
  exact comm_add _ _ _ (comm_add _ _ _
    (comm_smul _ _ _ (comm_sub _ _ _ (comm_add _ _ _ h11 h12) (comm_smul _ _ _ h13)))
    (comm_smul _ _ _ (comm_sub _ _ _ (comm_add _ _ _ h21 h22) (comm_smul _ _ _ h23))))
    (comm_smul _ _ _ (comm_sub _ _ _ (comm_add _ _ _ h31 h32) (comm_smul _ _ _ h33)))

private lemma prmR3Pi1p_anticomm_x_left (twoI twoJ : ℕ) :
    prmR3Pi1p twoI twoJ * (realSpinX twoI ⊗ₖ (1 : SpinMatR twoJ)) =
      -((realSpinX twoI ⊗ₖ (1 : SpinMatR twoJ)) * prmR3Pi1p twoI twoJ) := by
  unfold realSpinX
  rw [smul_kronecker, add_kronecker]
  exact anticomm_smul _ _ (1 / 2 : ℝ) (anticomm_add _ _ _
    (prmR3Pi1p_anticomm_plus_left twoI twoJ) (prmR3Pi1p_anticomm_minus_left twoI twoJ))

private lemma prmR3Pi1p_anticomm_yIm_left (twoI twoJ : ℕ) :
    prmR3Pi1p twoI twoJ * (realSpinYIm twoI ⊗ₖ (1 : SpinMatR twoJ)) =
      -((realSpinYIm twoI ⊗ₖ (1 : SpinMatR twoJ)) * prmR3Pi1p twoI twoJ) := by
  unfold realSpinYIm
  rw [smul_kronecker, kron_sub_left]
  exact anticomm_smul _ _ (-(1 / 2 : ℝ)) (anticomm_sub _ _ _
    (prmR3Pi1p_anticomm_plus_left twoI twoJ) (prmR3Pi1p_anticomm_minus_left twoI twoJ))

private lemma prmR3Pi1p_anticomm_x_right (twoI twoJ : ℕ) :
    prmR3Pi1p twoI twoJ * ((1 : SpinMatR twoI) ⊗ₖ realSpinX twoJ) =
      -(((1 : SpinMatR twoI) ⊗ₖ realSpinX twoJ) * prmR3Pi1p twoI twoJ) := by
  unfold realSpinX
  rw [kronecker_smul, kronecker_add]
  exact anticomm_smul _ _ (1 / 2 : ℝ) (anticomm_add _ _ _
    (prmR3Pi1p_anticomm_plus_right twoI twoJ) (prmR3Pi1p_anticomm_minus_right twoI twoJ))

private lemma prmR3Pi1p_anticomm_yIm_right (twoI twoJ : ℕ) :
    prmR3Pi1p twoI twoJ * ((1 : SpinMatR twoI) ⊗ₖ realSpinYIm twoJ) =
      -(((1 : SpinMatR twoI) ⊗ₖ realSpinYIm twoJ) * prmR3Pi1p twoI twoJ) := by
  unfold realSpinYIm
  rw [kronecker_smul, kron_sub_right]
  exact anticomm_smul _ _ (-(1 / 2 : ℝ)) (anticomm_sub _ _ _
    (prmR3Pi1p_anticomm_plus_right twoI twoJ) (prmR3Pi1p_anticomm_minus_right twoI twoJ))

/-- **`R₃(π)` Symmetry Commutation (`k = 1`)**: `[R₃(π), H_PRM_real] = 0`. -/
theorem prmR3Pi1p_comm_prmHamiltonian1pReal
    (twoI twoJ : ℕ) (A1 A2 A3 gamma kappa : ℝ) :
    prmR3Pi1p twoI twoJ * prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa =
      prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa * prmR3Pi1p twoI twoJ := by
  let D := prmR3Pi1p twoI twoJ
  let IxL := realSpinX twoI ⊗ₖ (1 : SpinMatR twoJ)
  let JxR := (1 : SpinMatR twoI) ⊗ₖ realSpinX twoJ
  let IyL := realSpinYIm twoI ⊗ₖ (1 : SpinMatR twoJ)
  let JyR := (1 : SpinMatR twoI) ⊗ₖ realSpinYIm twoJ
  let JpR := (1 : SpinMatR twoI) ⊗ₖ realSpinPlus twoJ
  let JmR := (1 : SpinMatR twoI) ⊗ₖ realSpinMinus twoJ
  have hIxL := prmR3Pi1p_anticomm_x_left twoI twoJ
  have hJxR := prmR3Pi1p_anticomm_x_right twoI twoJ
  have hIyL := prmR3Pi1p_anticomm_yIm_left twoI twoJ
  have hJyR := prmR3Pi1p_anticomm_yIm_right twoI twoJ
  have hJpR := prmR3Pi1p_anticomm_plus_right twoI twoJ
  have hJmR := prmR3Pi1p_anticomm_minus_right twoI twoJ
  have h11 : D * ((realSpinX twoI * realSpinX twoI) ⊗ₖ (1 : SpinMatR twoJ)) =
      ((realSpinX twoI * realSpinX twoI) ⊗ₖ (1 : SpinMatR twoJ)) * D := by
    have hmul : IxL * IxL = (realSpinX twoI * realSpinX twoI) ⊗ₖ (1 : SpinMatR twoJ) := by
      dsimp [IxL]; rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]; exact comm_of_anticomm_pair D IxL IxL hIxL hIxL
  have h12 : D * ((1 : SpinMatR twoI) ⊗ₖ (realSpinX twoJ * realSpinX twoJ)) =
      ((1 : SpinMatR twoI) ⊗ₖ (realSpinX twoJ * realSpinX twoJ)) * D := by
    have hmul : JxR * JxR = (1 : SpinMatR twoI) ⊗ₖ (realSpinX twoJ * realSpinX twoJ) := by
      dsimp [JxR]; rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]; exact comm_of_anticomm_pair D JxR JxR hJxR hJxR
  have h13 : D * (realSpinX twoI ⊗ₖ realSpinX twoJ) = (realSpinX twoI ⊗ₖ realSpinX twoJ) * D := by
    have hmul : IxL * JxR = realSpinX twoI ⊗ₖ realSpinX twoJ := by
      dsimp [IxL, JxR]; rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]; exact comm_of_anticomm_pair D IxL JxR hIxL hJxR
  have h21 : D * ((-(realSpinYIm twoI * realSpinYIm twoI)) ⊗ₖ (1 : SpinMatR twoJ)) =
      ((-(realSpinYIm twoI * realSpinYIm twoI)) ⊗ₖ (1 : SpinMatR twoJ)) * D := by
    rw [neg_kronecker, Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    have hmul : IyL * IyL = (realSpinYIm twoI * realSpinYIm twoI) ⊗ₖ (1 : SpinMatR twoJ) := by
      dsimp [IyL]; rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]; exact comm_of_anticomm_pair D IyL IyL hIyL hIyL
  have h22 : D * ((1 : SpinMatR twoI) ⊗ₖ (-(realSpinYIm twoJ * realSpinYIm twoJ))) =
      ((1 : SpinMatR twoI) ⊗ₖ (-(realSpinYIm twoJ * realSpinYIm twoJ))) * D := by
    rw [kronecker_neg, Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    have hmul : JyR * JyR = (1 : SpinMatR twoI) ⊗ₖ (realSpinYIm twoJ * realSpinYIm twoJ) := by
      dsimp [JyR]; rw [← mul_kronecker_mul, Matrix.mul_one]
    rw [← hmul]; exact comm_of_anticomm_pair D JyR JyR hJyR hJyR
  have h23 : D * (realSpinYIm twoI ⊗ₖ realSpinYIm twoJ) =
      (realSpinYIm twoI ⊗ₖ realSpinYIm twoJ) * D := by
    have hmul : IyL * JyR = realSpinYIm twoI ⊗ₖ realSpinYIm twoJ := by
      dsimp [IyL, JyR]; rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]; exact comm_of_anticomm_pair D IyL JyR hIyL hJyR
  have hdiag : ∀ f : Fin (twoI + 1) × Fin (twoJ + 1) → ℝ,
      D * Matrix.diagonal f = Matrix.diagonal f * D := by
    intro f
    dsimp [D, prmR3Pi1p]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; ring
  have h31 : D * ((realSpinZ twoI * realSpinZ twoI) ⊗ₖ (1 : SpinMatR twoJ)) =
      ((realSpinZ twoI * realSpinZ twoI) ⊗ₖ (1 : SpinMatR twoJ)) * D := by
    unfold realSpinZ
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, diagonal_kronecker_diagonal]
    exact hdiag _
  have h32 : D * ((1 : SpinMatR twoI) ⊗ₖ (realSpinZ twoJ * realSpinZ twoJ)) =
      ((1 : SpinMatR twoI) ⊗ₖ (realSpinZ twoJ * realSpinZ twoJ)) * D := by
    unfold realSpinZ
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one, diagonal_kronecker_diagonal]
    exact hdiag _
  have h33 : D * (realSpinZ twoI ⊗ₖ realSpinZ twoJ) = (realSpinZ twoI ⊗ₖ realSpinZ twoJ) * D := by
    unfold realSpinZ
    rw [diagonal_kronecker_diagonal]
    exact hdiag _
  have hdef : D * ((1 : SpinMatR twoI) ⊗ₖ nilssonPotentialReal twoJ gamma kappa) =
      ((1 : SpinMatR twoI) ⊗ₖ nilssonPotentialReal twoJ gamma kappa) * D := by
    have hsub : (1 : SpinMatR twoI) ⊗ₖ nilssonPotentialReal twoJ gamma kappa =
        kappa • (Real.cos gamma • ((3 : ℝ) • ((1 : SpinMatR twoI) ⊗ₖ (realSpinZ twoJ * realSpinZ twoJ)) -
            (((twoJ : ℝ) * ((twoJ : ℝ) + 2)) / 4) • (1 : Matrix (Fin (twoI + 1) × Fin (twoJ + 1))
              (Fin (twoI + 1) × Fin (twoJ + 1)) ℝ)) +
          ((Real.sqrt 3 / 2) * Real.sin gamma) •
            ((1 : SpinMatR twoI) ⊗ₖ (realSpinPlus twoJ * realSpinPlus twoJ) +
              (1 : SpinMatR twoI) ⊗ₖ (realSpinMinus twoJ * realSpinMinus twoJ))) := by
      unfold nilssonPotentialReal
      simp only [kronecker_smul, kronecker_add, kron_sub_right, one_kronecker_one]
    rw [hsub]
    have hJp2 : D * ((1 : SpinMatR twoI) ⊗ₖ (realSpinPlus twoJ * realSpinPlus twoJ)) =
        ((1 : SpinMatR twoI) ⊗ₖ (realSpinPlus twoJ * realSpinPlus twoJ)) * D := by
      have hmul : JpR * JpR = (1 : SpinMatR twoI) ⊗ₖ (realSpinPlus twoJ * realSpinPlus twoJ) := by
        dsimp [JpR]; rw [← mul_kronecker_mul, Matrix.mul_one]
      rw [← hmul]; exact comm_of_anticomm_pair D JpR JpR hJpR hJpR
    have hJm2 : D * ((1 : SpinMatR twoI) ⊗ₖ (realSpinMinus twoJ * realSpinMinus twoJ)) =
        ((1 : SpinMatR twoI) ⊗ₖ (realSpinMinus twoJ * realSpinMinus twoJ)) * D := by
      have hmul : JmR * JmR = (1 : SpinMatR twoI) ⊗ₖ (realSpinMinus twoJ * realSpinMinus twoJ) := by
        dsimp [JmR]; rw [← mul_kronecker_mul, Matrix.mul_one]
      rw [← hmul]; exact comm_of_anticomm_pair D JmR JmR hJmR hJmR
    have h1comm : D * (1 : Matrix (Fin (twoI + 1) × Fin (twoJ + 1))
        (Fin (twoI + 1) × Fin (twoJ + 1)) ℝ) = 1 * D := by
      rw [Matrix.mul_one, Matrix.one_mul]
    exact comm_smul _ _ _ (comm_add _ _ _
      (comm_smul _ _ _ (comm_sub _ _ _ (comm_smul _ _ _ h32) (comm_smul _ _ _ h1comm)))
      (comm_smul _ _ _ (comm_add _ _ _ hJp2 hJm2)))
  unfold prmHamiltonian1pReal
  exact comm_add _ _ _ (comm_add _ _ _ (comm_add _ _ _
    (comm_smul _ _ _ (comm_sub _ _ _ (comm_add _ _ _ h11 h12) (comm_smul _ _ _ h13)))
    (comm_smul _ _ _ (comm_sub _ _ _ (comm_add _ _ _ h21 h22) (comm_smul _ _ _ h23))))
    (comm_smul _ _ _ (comm_sub _ _ _ (comm_add _ _ _ h31 h32) (comm_smul _ _ _ h33)))) hdef

/-- **`R₁(π)` Symmetry Commutation (`k = 1`)**: `[R₁(π), H_PRM_real] = 0`. -/
theorem prmR1Pi1p_comm_prmHamiltonian1pReal
    (twoI twoJ : ℕ) (A1 A2 A3 gamma kappa : ℝ) :
    prmR1Pi1p twoI twoJ * prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa =
      prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa * prmR1Pi1p twoI twoJ := by
  have hPIsq : realSpinFlip twoI * realSpinFlip twoI = 1 := realSpinFlip_sq twoI
  have hPJsq : realSpinFlip twoJ * realSpinFlip twoJ = 1 := realSpinFlip_sq twoJ
  have hPsq : (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ) *
      (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ) = 1 := by
    rw [← mul_kronecker_mul, hPIsq, hPJsq, one_kronecker_one]
  have hR1 := kron_conj_sum_sq (realSpinFlip twoI) (realSpinFlip twoJ)
    (realSpinX twoI) (realSpinX twoJ) 1 hPIsq hPJsq
    (by simpa [one_smul] using realSpinFlip_conj_x twoI)
    (by simpa [one_smul] using realSpinFlip_conj_x twoJ)
    (by norm_num)
  have hR2 := kron_conj_neg_sum_sq (realSpinFlip twoI) (realSpinFlip twoJ)
    (realSpinYIm twoI) (realSpinYIm twoJ) (-1) hPIsq hPJsq
    (by simpa [neg_one_smul] using realSpinFlip_conj_yIm twoI)
    (by simpa [neg_one_smul] using realSpinFlip_conj_yIm twoJ)
    (by norm_num)
  have hR3 := kron_conj_sum_sq (realSpinFlip twoI) (realSpinFlip twoJ)
    (realSpinZ twoI) (realSpinZ twoJ) (-1) hPIsq hPJsq
    (by simpa [neg_one_smul] using realSpinFlip_conj_z twoI)
    (by simpa [neg_one_smul] using realSpinFlip_conj_z twoJ)
    (by norm_num)
  have hI1 : realSpinFlip twoI * (1 : SpinMatR twoI) * realSpinFlip twoI = 1 := by
    rw [Matrix.mul_one]; exact hPIsq
  have hdef : (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ) *
      ((1 : SpinMatR twoI) ⊗ₖ nilssonPotentialReal twoJ gamma kappa) *
      (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ) =
      (1 : SpinMatR twoI) ⊗ₖ nilssonPotentialReal twoJ gamma kappa := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hI1, realSpinFlip_conj_nilssonPotentialReal]
  have hconj : (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ) *
      prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa *
      (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ) =
      prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa := by
    unfold prmHamiltonian1pReal
    dsimp only
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hR1, hR2, hR3, hdef]
  have hPcomm : (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ) *
      prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa =
      prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa *
      (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ) := by
    have h := congrArg (fun M => M * (realSpinFlip twoI ⊗ₖ realSpinFlip twoJ)) hconj
    simpa [Matrix.mul_assoc, hPsq] using h
  unfold prmR1Pi1p
  rw [Matrix.smul_mul, Matrix.mul_smul, hPcomm]

/-- **`D₂` Projector Commutation (`k = 1`)**: `[P_{D₂}, H_PRM_real] = 0`. -/
theorem prmD2Projector1p_comm_prmHamiltonian1pReal
    (twoI twoJ : ℕ) (A1 A2 A3 gamma kappa : ℝ) :
    prmD2Projector1p twoI twoJ * prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa =
      prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa * prmD2Projector1p twoI twoJ := by
  let H := prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa
  have h3 := prmR3Pi1p_comm_prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa
  have h1 := prmR1Pi1p_comm_prmHamiltonian1pReal twoI twoJ A1 A2 A3 gamma kappa
  have h13 : (1 + prmR3Pi1p twoI twoJ) * H = H * (1 + prmR3Pi1p twoI twoJ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h3]
  have h11 : (1 + prmR1Pi1p twoI twoJ) * H = H * (1 + prmR1Pi1p twoI twoJ) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h1]
  unfold prmD2Projector1p
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc
    (1 + prmR3Pi1p twoI twoJ) * (1 + prmR1Pi1p twoI twoJ) * H
        = (1 + prmR3Pi1p twoI twoJ) * ((1 + prmR1Pi1p twoI twoJ) * H) := by rw [Matrix.mul_assoc]
    _ = (1 + prmR3Pi1p twoI twoJ) * (H * (1 + prmR1Pi1p twoI twoJ)) := by rw [h11]
    _ = ((1 + prmR3Pi1p twoI twoJ) * H) * (1 + prmR1Pi1p twoI twoJ) := by rw [Matrix.mul_assoc]
    _ = (H * (1 + prmR3Pi1p twoI twoJ)) * (1 + prmR1Pi1p twoI twoJ) := by rw [h13]
    _ = H * ((1 + prmR3Pi1p twoI twoJ) * (1 + prmR1Pi1p twoI twoJ)) := by rw [Matrix.mul_assoc]

/-! #### `k = 2` (2-particle `D₂` operators: `⁶⁶As`, `j₁ = j₂ = 9/2`, `j₁ + j₂ = 9` odd) -/

/-- `K - Ω₁ - Ω₂` integer index on the `k = 2` space `I × (J₁ × J₂)`. -/
def kMinusOmega2p (twoI twoJ1 twoJ2 : ℕ)
    (p : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) : ℤ :=
  (p.1.val : ℤ) - ((p.2.1.val : ℤ) + (p.2.2.val : ℤ)) -
    ((twoI : ℤ) - (twoJ1 : ℤ) - (twoJ2 : ℤ)) / 2

/-- Diagonal `R₃(π)` phase `(-1)^(K - Ω₁ - Ω₂)` on the `k = 2` space. -/
def r3Sign2p (twoI twoJ1 twoJ2 : ℕ)
    (p : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) : ℝ :=
  if kMinusOmega2p twoI twoJ1 twoJ2 p % 2 = 0 then 1 else -1

/-- `R₃(π)` symmetry operator on `k = 2` PRM space. -/
def prmR3Pi2p (twoI twoJ1 twoJ2 : ℕ) :
    Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
      (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ :=
  Matrix.diagonal (r3Sign2p twoI twoJ1 twoJ2)

/-- `R₁(π) = (-1)^(I - j₁ - j₂) (Pflip_I ⊗ Pflip_{j₁} ⊗ Pflip_{j₂})` on `k = 2` PRM space. -/
def prmR1Pi2p (twoI twoJ1 twoJ2 : ℕ) :
    Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
      (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ :=
  ((-1 : ℝ) ^ (((twoI : ℤ) - (twoJ1 : ℤ) - (twoJ2 : ℤ)) / 2)) •
    (realSpinFlip twoI ⊗ₖ (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2))

/-- `D₂` invariant subspace projector `(1/4)(1 + R₃(π))(1 + R₁(π))` for `k = 2`. -/
def prmD2Projector2p (twoI twoJ1 twoJ2 : ℕ) :
    Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
      (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ :=
  (1 / 4 : ℝ) • ((1 + prmR3Pi2p twoI twoJ1 twoJ2) * (1 + prmR1Pi2p twoI twoJ1 twoJ2))

/-- For `⁶⁶As` (`j₁ = j₂ = 9/2`, `j₁ + j₂ = 9` odd), `sgn_R1(I) = (-1)^(I - 9)`:
`+1` for odd `I` (`1⁺, 3⁺, ..., 13⁺`) and `-1` for even `I` (`2⁺, 4⁺, ...`). -/
theorem as66_r1_phase (I : ℕ) :
    ((-1 : ℝ) ^ (((2 * I : ℤ) - 9 - 9) / 2)) = (-1 : ℝ) ^ ((I : ℤ) - 9) := by
  have h : ((2 * I : ℤ) - 9 - 9) / 2 = (I : ℤ) - 9 := by omega
  rw [h]

theorem prmR3Pi2p_transpose (twoI twoJ1 twoJ2 : ℕ) :
    (prmR3Pi2p twoI twoJ1 twoJ2)ᵀ = prmR3Pi2p twoI twoJ1 twoJ2 :=
  Matrix.diagonal_transpose _

theorem prmR1Pi2p_transpose (twoI twoJ1 twoJ2 : ℕ) :
    (prmR1Pi2p twoI twoJ1 twoJ2)ᵀ = prmR1Pi2p twoI twoJ1 twoJ2 := by
  unfold prmR1Pi2p
  rw [Matrix.transpose_smul, kronecker_transpose, kronecker_transpose,
    realSpinFlip_transpose, realSpinFlip_transpose, realSpinFlip_transpose]

theorem prmR3Pi2p_sq (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 * prmR3Pi2p twoI twoJ1 twoJ2 = 1 := by
  unfold prmR3Pi2p
  rw [Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp [r3Sign2p]; split_ifs <;> norm_num
  · simp [hpq]

theorem prmR1Pi2p_sq (twoI twoJ1 twoJ2 : ℕ) :
    prmR1Pi2p twoI twoJ1 twoJ2 * prmR1Pi2p twoI twoJ1 twoJ2 = 1 := by
  unfold prmR1Pi2p
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    realSpinFlip_sq, realSpinFlip_sq, realSpinFlip_sq, one_kronecker_one, one_kronecker_one]
  have hpow : ((-1 : ℝ) ^ (((twoI : ℤ) - (twoJ1 : ℤ) - (twoJ2 : ℤ)) / 2)) *
      ((-1 : ℝ) ^ (((twoI : ℤ) - (twoJ1 : ℤ) - (twoJ2 : ℤ)) / 2)) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  rw [hpow, one_smul]

theorem prmR1Pi2p_comm_prmR3Pi2p (twoI twoJ1 twoJ2 : ℕ)
    (hpar : twoI % 2 = (twoJ1 + twoJ2) % 2) :
    prmR1Pi2p twoI twoJ1 twoJ2 * prmR3Pi2p twoI twoJ1 twoJ2 =
      prmR3Pi2p twoI twoJ1 twoJ2 * prmR1Pi2p twoI twoJ1 twoJ2 := by
  have hparZ : (twoI : ℤ) % 2 = ((twoJ1 : ℤ) + (twoJ2 : ℤ)) % 2 := by exact_mod_cast hpar
  have hflip : ∀ p : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)),
      r3Sign2p twoI twoJ1 twoJ2 (flipIdx twoI p.1, (flipIdx twoJ1 p.2.1, flipIdx twoJ2 p.2.2)) =
        r3Sign2p twoI twoJ1 twoJ2 p := by
    intro p
    have hdiv : ((twoI : ℤ) - (twoJ1 : ℤ) - (twoJ2 : ℤ)) =
        2 * (((twoI : ℤ) - (twoJ1 : ℤ) - (twoJ2 : ℤ)) / 2) := by omega
    have hkm : kMinusOmega2p twoI twoJ1 twoJ2
        (flipIdx twoI p.1, (flipIdx twoJ1 p.2.1, flipIdx twoJ2 p.2.2)) =
        -kMinusOmega2p twoI twoJ1 twoJ2 p := by
      unfold kMinusOmega2p flipIdx
      have h1 : p.1.val ≤ twoI := by omega
      have h2 : p.2.1.val ≤ twoJ1 := by omega
      have h3 : p.2.2.val ≤ twoJ2 := by omega
      rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]
      linarith
    simp only [r3Sign2p, hkm, sign_neg_eq_iff]
  unfold prmR1Pi2p prmR3Pi2p
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  ext p q
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, kronecker_apply, realSpinFlip,
    Matrix.of_apply]
  by_cases h1 : p.1 = flipIdx twoI q.1 <;>
    by_cases h2 : p.2.1 = flipIdx twoJ1 q.2.1 <;>
    by_cases h3 : p.2.2 = flipIdx twoJ2 q.2.2
  · have hp : p = (flipIdx twoI q.1, (flipIdx twoJ1 q.2.1, flipIdx twoJ2 q.2.2)) :=
      Prod.ext h1 (Prod.ext h2 h3)
    simp [h1, h2, h3, hp, hflip q]
  all_goals simp [h1, h2, h3]

theorem prmD2Projector2p_transpose (twoI twoJ1 twoJ2 : ℕ)
    (hpar : twoI % 2 = (twoJ1 + twoJ2) % 2) :
    (prmD2Projector2p twoI twoJ1 twoJ2)ᵀ = prmD2Projector2p twoI twoJ1 twoJ2 := by
  unfold prmD2Projector2p
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_one, prmR1Pi2p_transpose, prmR3Pi2p_transpose]
  congr 1
  calc
    (1 + prmR1Pi2p twoI twoJ1 twoJ2) * (1 + prmR3Pi2p twoI twoJ1 twoJ2)
        = 1 + prmR3Pi2p twoI twoJ1 twoJ2 + prmR1Pi2p twoI twoJ1 twoJ2 +
            prmR1Pi2p twoI twoJ1 twoJ2 * prmR3Pi2p twoI twoJ1 twoJ2 := by noncomm_ring
    _ = 1 + prmR3Pi2p twoI twoJ1 twoJ2 + prmR1Pi2p twoI twoJ1 twoJ2 +
          prmR3Pi2p twoI twoJ1 twoJ2 * prmR1Pi2p twoI twoJ1 twoJ2 := by
        rw [prmR1Pi2p_comm_prmR3Pi2p twoI twoJ1 twoJ2 hpar]
    _ = (1 + prmR3Pi2p twoI twoJ1 twoJ2) * (1 + prmR1Pi2p twoI twoJ1 twoJ2) := by noncomm_ring

theorem prmD2Projector2p_idempotent (twoI twoJ1 twoJ2 : ℕ)
    (hpar : twoI % 2 = (twoJ1 + twoJ2) % 2) :
    prmD2Projector2p twoI twoJ1 twoJ2 * prmD2Projector2p twoI twoJ1 twoJ2 =
      prmD2Projector2p twoI twoJ1 twoJ2 := by
  have hcomm := prmR1Pi2p_comm_prmR3Pi2p twoI twoJ1 twoJ2 hpar
  have hr3 := prmR3Pi2p_sq twoI twoJ1 twoJ2
  have hr1 := prmR1Pi2p_sq twoI twoJ1 twoJ2
  let R3 := prmR3Pi2p twoI twoJ1 twoJ2
  let R1 := prmR1Pi2p twoI twoJ1 twoJ2
  have h3sq : (1 + R3) * (1 + R3) = (2 : ℝ) • (1 + R3) := by
    calc
      (1 + R3) * (1 + R3) = 1 + R3 + R3 + R3 * R3 := by noncomm_ring
      _ = 1 + R3 + R3 + 1 := by rw [hr3]
      _ = (2 : ℝ) • (1 + R3) := by ext p q; simp [two_smul]; ring
  have h1sq : (1 + R1) * (1 + R1) = (2 : ℝ) • (1 + R1) := by
    calc
      (1 + R1) * (1 + R1) = 1 + R1 + R1 + R1 * R1 := by noncomm_ring
      _ = 1 + R1 + R1 + 1 := by rw [hr1]
      _ = (2 : ℝ) • (1 + R1) := by ext p q; simp [two_smul]; ring
  have h13 : (1 + R1) * (1 + R3) = (1 + R3) * (1 + R1) := by
    calc
      (1 + R1) * (1 + R3) = 1 + R3 + R1 + R1 * R3 := by noncomm_ring
      _ = 1 + R3 + R1 + R3 * R1 := by rw [hcomm]
      _ = (1 + R3) * (1 + R1) := by noncomm_ring
  unfold prmD2Projector2p
  change (1 / 4 : ℝ) • ((1 + R3) * (1 + R1)) * ((1 / 4 : ℝ) • ((1 + R3) * (1 + R1))) =
    (1 / 4 : ℝ) • ((1 + R3) * (1 + R1))
  calc
    (1 / 4 : ℝ) • ((1 + R3) * (1 + R1)) * ((1 / 4 : ℝ) • ((1 + R3) * (1 + R1)))
        = (1 / 16 : ℝ) • ((1 + R3) * ((1 + R1) * (1 + R3)) * (1 + R1)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.mul_assoc]
          norm_num
    _ = (1 / 16 : ℝ) • (((1 + R3) * (1 + R3)) * ((1 + R1) * (1 + R1))) := by
          rw [h13]; noncomm_ring
    _ = (1 / 16 : ℝ) • ((2 : ℝ) • (1 + R3) * ((2 : ℝ) • (1 + R1))) := by
          rw [h3sq, h1sq]
    _ = (1 / 4 : ℝ) • ((1 + R3) * (1 + R1)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
          norm_num

private lemma prmR3Pi2p_anticomm_plus_I (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 *
        (realSpinPlus twoI ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ (1 : SpinMatR twoJ2))) =
      -((realSpinPlus twoI ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ (1 : SpinMatR twoJ2))) *
        prmR3Pi2p twoI twoJ1 twoJ2) := by
  refine diag_mul_anticomm_of_odd (r3Sign2p twoI twoJ1 twoJ2) _ ?_
  intro p q hpq
  by_cases h1 : p.1.val = q.1.val + 1
  · by_cases h2 : p.2.1 = q.2.1
    · by_cases h3 : p.2.2 = q.2.2
      · have h1z : (p.1.val : ℤ) = (q.1.val : ℤ) + 1 := by exact_mod_cast h1
        have hkm : kMinusOmega2p twoI twoJ1 twoJ2 p - kMinusOmega2p twoI twoJ1 twoJ2 q = 1 := by
          unfold kMinusOmega2p; rw [h1z, h2, h3]; omega
        exact sign_shift_one (Or.inl hkm)
      · exfalso; apply hpq
        have h23 : p.2 ≠ q.2 := fun h => h3 (congrArg Prod.snd h)
        simp [kronecker_apply, Matrix.one_apply, h23]
    · exfalso; apply hpq
      have h23 : p.2 ≠ q.2 := fun h => h2 (congrArg Prod.fst h)
      simp [kronecker_apply, Matrix.one_apply, h23]
  · exfalso; apply hpq; simp [kronecker_apply, realSpinPlus_apply, h1]

private lemma prmR3Pi2p_anticomm_minus_I (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 *
        (realSpinMinus twoI ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ (1 : SpinMatR twoJ2))) =
      -((realSpinMinus twoI ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ (1 : SpinMatR twoJ2))) *
        prmR3Pi2p twoI twoJ1 twoJ2) := by
  refine diag_mul_anticomm_of_odd (r3Sign2p twoI twoJ1 twoJ2) _ ?_
  intro p q hpq
  by_cases h1 : q.1.val = p.1.val + 1
  · by_cases h2 : p.2.1 = q.2.1
    · by_cases h3 : p.2.2 = q.2.2
      · have h1z : (q.1.val : ℤ) = (p.1.val : ℤ) + 1 := by exact_mod_cast h1
        have hkm : kMinusOmega2p twoI twoJ1 twoJ2 q - kMinusOmega2p twoI twoJ1 twoJ2 p = 1 := by
          unfold kMinusOmega2p; rw [h1z, h2, h3]; omega
        exact sign_shift_one (Or.inr hkm)
      · exfalso; apply hpq
        have h23 : p.2 ≠ q.2 := fun h => h3 (congrArg Prod.snd h)
        simp [kronecker_apply, Matrix.one_apply, h23]
    · exfalso; apply hpq
      have h23 : p.2 ≠ q.2 := fun h => h2 (congrArg Prod.fst h)
      simp [kronecker_apply, Matrix.one_apply, h23]
  · exfalso; apply hpq; simp [kronecker_apply, realSpinMinus_apply, h1]

private lemma prmR3Pi2p_anticomm_plus_J1 (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 *
        ((1 : SpinMatR twoI) ⊗ₖ (realSpinPlus twoJ1 ⊗ₖ (1 : SpinMatR twoJ2))) =
      -(((1 : SpinMatR twoI) ⊗ₖ (realSpinPlus twoJ1 ⊗ₖ (1 : SpinMatR twoJ2))) *
        prmR3Pi2p twoI twoJ1 twoJ2) := by
  refine diag_mul_anticomm_of_odd (r3Sign2p twoI twoJ1 twoJ2) _ ?_
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2.1.val = q.2.1.val + 1
    · by_cases h3 : p.2.2 = q.2.2
      · have h2z : (p.2.1.val : ℤ) = (q.2.1.val : ℤ) + 1 := by exact_mod_cast h2
        have hkm : kMinusOmega2p twoI twoJ1 twoJ2 q - kMinusOmega2p twoI twoJ1 twoJ2 p = 1 := by
          unfold kMinusOmega2p; rw [h1, h2z, h3]; omega
        exact sign_shift_one (Or.inr hkm)
      · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h3]
    · exfalso; apply hpq; simp [kronecker_apply, realSpinPlus_apply, h2]
  · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h1]

private lemma prmR3Pi2p_anticomm_minus_J1 (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 *
        ((1 : SpinMatR twoI) ⊗ₖ (realSpinMinus twoJ1 ⊗ₖ (1 : SpinMatR twoJ2))) =
      -(((1 : SpinMatR twoI) ⊗ₖ (realSpinMinus twoJ1 ⊗ₖ (1 : SpinMatR twoJ2))) *
        prmR3Pi2p twoI twoJ1 twoJ2) := by
  refine diag_mul_anticomm_of_odd (r3Sign2p twoI twoJ1 twoJ2) _ ?_
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · by_cases h2 : q.2.1.val = p.2.1.val + 1
    · by_cases h3 : p.2.2 = q.2.2
      · have h2z : (q.2.1.val : ℤ) = (p.2.1.val : ℤ) + 1 := by exact_mod_cast h2
        have hkm : kMinusOmega2p twoI twoJ1 twoJ2 p - kMinusOmega2p twoI twoJ1 twoJ2 q = 1 := by
          unfold kMinusOmega2p; rw [h1, h2z, h3]; omega
        exact sign_shift_one (Or.inl hkm)
      · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h3]
    · exfalso; apply hpq; simp [kronecker_apply, realSpinMinus_apply, h2]
  · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h1]

private lemma prmR3Pi2p_anticomm_plus_J2 (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 *
        ((1 : SpinMatR twoI) ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ realSpinPlus twoJ2)) =
      -(((1 : SpinMatR twoI) ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ realSpinPlus twoJ2)) *
        prmR3Pi2p twoI twoJ1 twoJ2) := by
  refine diag_mul_anticomm_of_odd (r3Sign2p twoI twoJ1 twoJ2) _ ?_
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2.1 = q.2.1
    · by_cases h3 : p.2.2.val = q.2.2.val + 1
      · have h3z : (p.2.2.val : ℤ) = (q.2.2.val : ℤ) + 1 := by exact_mod_cast h3
        have hkm : kMinusOmega2p twoI twoJ1 twoJ2 q - kMinusOmega2p twoI twoJ1 twoJ2 p = 1 := by
          unfold kMinusOmega2p; rw [h1, h2, h3z]; omega
        exact sign_shift_one (Or.inr hkm)
      · exfalso; apply hpq; simp [kronecker_apply, realSpinPlus_apply, h3]
    · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h2]
  · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h1]

private lemma prmR3Pi2p_anticomm_minus_J2 (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 *
        ((1 : SpinMatR twoI) ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ realSpinMinus twoJ2)) =
      -(((1 : SpinMatR twoI) ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ realSpinMinus twoJ2)) *
        prmR3Pi2p twoI twoJ1 twoJ2) := by
  refine diag_mul_anticomm_of_odd (r3Sign2p twoI twoJ1 twoJ2) _ ?_
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · by_cases h2 : p.2.1 = q.2.1
    · by_cases h3 : q.2.2.val = p.2.2.val + 1
      · have h3z : (q.2.2.val : ℤ) = (p.2.2.val : ℤ) + 1 := by exact_mod_cast h3
        have hkm : kMinusOmega2p twoI twoJ1 twoJ2 p - kMinusOmega2p twoI twoJ1 twoJ2 q = 1 := by
          unfold kMinusOmega2p; rw [h1, h2, h3z]; omega
        exact sign_shift_one (Or.inl hkm)
      · exfalso; apply hpq; simp [kronecker_apply, realSpinMinus_apply, h3]
    · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h2]
  · exfalso; apply hpq; simp [kronecker_apply, Matrix.one_apply, h1]

private lemma prmR3Pi2p_anticomm_x_I (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 * (realSpinX twoI ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ (1 : SpinMatR twoJ2))) =
      -((realSpinX twoI ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ (1 : SpinMatR twoJ2))) * prmR3Pi2p twoI twoJ1 twoJ2) := by
  unfold realSpinX
  rw [smul_kronecker, add_kronecker]
  exact anticomm_smul _ _ (1 / 2 : ℝ) (anticomm_add _ _ _
    (prmR3Pi2p_anticomm_plus_I twoI twoJ1 twoJ2) (prmR3Pi2p_anticomm_minus_I twoI twoJ1 twoJ2))

private lemma prmR3Pi2p_anticomm_y_I (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 * (realSpinYIm twoI ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ (1 : SpinMatR twoJ2))) =
      -((realSpinYIm twoI ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ (1 : SpinMatR twoJ2))) * prmR3Pi2p twoI twoJ1 twoJ2) := by
  unfold realSpinYIm
  rw [smul_kronecker, kron_sub_left]
  exact anticomm_smul _ _ (-(1 / 2 : ℝ)) (anticomm_sub _ _ _
    (prmR3Pi2p_anticomm_plus_I twoI twoJ1 twoJ2) (prmR3Pi2p_anticomm_minus_I twoI twoJ1 twoJ2))

private lemma prmR3Pi2p_anticomm_x_J1 (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 * ((1 : SpinMatR twoI) ⊗ₖ (realSpinX twoJ1 ⊗ₖ (1 : SpinMatR twoJ2))) =
      -(((1 : SpinMatR twoI) ⊗ₖ (realSpinX twoJ1 ⊗ₖ (1 : SpinMatR twoJ2))) * prmR3Pi2p twoI twoJ1 twoJ2) := by
  unfold realSpinX
  rw [smul_kronecker, add_kronecker, kronecker_smul, kronecker_add]
  exact anticomm_smul _ _ (1 / 2 : ℝ) (anticomm_add _ _ _
    (prmR3Pi2p_anticomm_plus_J1 twoI twoJ1 twoJ2) (prmR3Pi2p_anticomm_minus_J1 twoI twoJ1 twoJ2))

private lemma prmR3Pi2p_anticomm_x_J2 (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 * ((1 : SpinMatR twoI) ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ realSpinX twoJ2)) =
      -(((1 : SpinMatR twoI) ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ realSpinX twoJ2)) * prmR3Pi2p twoI twoJ1 twoJ2) := by
  unfold realSpinX
  rw [kronecker_smul, kronecker_add, kronecker_smul, kronecker_add]
  exact anticomm_smul _ _ (1 / 2 : ℝ) (anticomm_add _ _ _
    (prmR3Pi2p_anticomm_plus_J2 twoI twoJ1 twoJ2) (prmR3Pi2p_anticomm_minus_J2 twoI twoJ1 twoJ2))

private lemma prmR3Pi2p_anticomm_y_J1 (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 * ((1 : SpinMatR twoI) ⊗ₖ (realSpinYIm twoJ1 ⊗ₖ (1 : SpinMatR twoJ2))) =
      -(((1 : SpinMatR twoI) ⊗ₖ (realSpinYIm twoJ1 ⊗ₖ (1 : SpinMatR twoJ2))) * prmR3Pi2p twoI twoJ1 twoJ2) := by
  unfold realSpinYIm
  rw [smul_kronecker, kron_sub_left, kronecker_smul, kron_sub_right]
  exact anticomm_smul _ _ (-(1 / 2 : ℝ)) (anticomm_sub _ _ _
    (prmR3Pi2p_anticomm_plus_J1 twoI twoJ1 twoJ2) (prmR3Pi2p_anticomm_minus_J1 twoI twoJ1 twoJ2))

private lemma prmR3Pi2p_anticomm_y_J2 (twoI twoJ1 twoJ2 : ℕ) :
    prmR3Pi2p twoI twoJ1 twoJ2 * ((1 : SpinMatR twoI) ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ realSpinYIm twoJ2)) =
      -(((1 : SpinMatR twoI) ⊗ₖ ((1 : SpinMatR twoJ1) ⊗ₖ realSpinYIm twoJ2)) * prmR3Pi2p twoI twoJ1 twoJ2) := by
  unfold realSpinYIm
  rw [kronecker_smul, kron_sub_right, kronecker_smul, kron_sub_right]
  exact anticomm_smul _ _ (-(1 / 2 : ℝ)) (anticomm_sub _ _ _
    (prmR3Pi2p_anticomm_plus_J2 twoI twoJ1 twoJ2) (prmR3Pi2p_anticomm_minus_J2 twoI twoJ1 twoJ2))

private lemma prmR3Pi2p_comm_diag {twoI twoJ1 twoJ2 : ℕ}
    (f : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) → ℝ) :
    prmR3Pi2p twoI twoJ1 twoJ2 * Matrix.diagonal f =
      Matrix.diagonal f * prmR3Pi2p twoI twoJ1 twoJ2 := by
  unfold prmR3Pi2p
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

private lemma prmR3Pi2p_comm_diagonal_of_eq {twoI twoJ1 twoJ2 : ℕ}
    (M : Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
      (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ)
    (h : ∀ p q, p ≠ q → M p q = 0) :
    prmR3Pi2p twoI twoJ1 twoJ2 * M = M * prmR3Pi2p twoI twoJ1 twoJ2 := by
  have hdiag : M = Matrix.diagonal (fun p => M p p) := by
    ext p q
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, h p q hpq]
  rw [hdiag]
  exact prmR3Pi2p_comm_diag _

private lemma prmR3Pi2p_comm_valence2p (twoI twoJ1 twoJ2 : ℕ) (gamma kappa1 kappa2 v_pn : ℝ) :
    prmR3Pi2p twoI twoJ1 twoJ2 *
        ((1 : SpinMatR twoI) ⊗ₖ valence2pReal twoJ1 twoJ2 gamma kappa1 kappa2 v_pn) =
      ((1 : SpinMatR twoI) ⊗ₖ valence2pReal twoJ1 twoJ2 gamma kappa1 kappa2 v_pn) *
        prmR3Pi2p twoI twoJ1 twoJ2 := by
  let D := prmR3Pi2p twoI twoJ1 twoJ2
  let II : SpinMatR twoI := 1
  let I1 : SpinMatR twoJ1 := 1
  let I2 : SpinMatR twoJ2 := 1
  have h1comm : D * (1 : Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
      (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ) = 1 * D := by
    rw [Matrix.mul_one, Matrix.one_mul]
  have hJ1z2 : D * (II ⊗ₖ ((realSpinZ twoJ1 * realSpinZ twoJ1) ⊗ₖ I2)) =
      (II ⊗ₖ ((realSpinZ twoJ1 * realSpinZ twoJ1) ⊗ₖ I2)) * D := by
    refine prmR3Pi2p_comm_diagonal_of_eq _ ?_
    intro p q hpq
    simp only [II, I2, realSpinZ, kronecker_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2.1 = q.2.1
      · have h3 : p.2.2 ≠ q.2.2 := fun h => hpq (Prod.ext h1 (Prod.ext h2 h))
        simp [h3]
      · simp [h2]
    · simp [h1]
  have hJ2z2 : D * (II ⊗ₖ (I1 ⊗ₖ (realSpinZ twoJ2 * realSpinZ twoJ2))) =
      (II ⊗ₖ (I1 ⊗ₖ (realSpinZ twoJ2 * realSpinZ twoJ2))) * D := by
    refine prmR3Pi2p_comm_diagonal_of_eq _ ?_
    intro p q hpq
    simp only [II, I1, realSpinZ, kronecker_apply, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2.1 = q.2.1
      · have h3 : p.2.2 ≠ q.2.2 := fun h => hpq (Prod.ext h1 (Prod.ext h2 h))
        simp [h3]
      · simp [h2]
    · simp [h1]
  have hJ1p2 : D * (II ⊗ₖ ((realSpinPlus twoJ1 * realSpinPlus twoJ1) ⊗ₖ I2)) =
      (II ⊗ₖ ((realSpinPlus twoJ1 * realSpinPlus twoJ1) ⊗ₖ I2)) * D := by
    have hmul : (II ⊗ₖ (realSpinPlus twoJ1 ⊗ₖ I2)) * (II ⊗ₖ (realSpinPlus twoJ1 ⊗ₖ I2)) =
        II ⊗ₖ ((realSpinPlus twoJ1 * realSpinPlus twoJ1) ⊗ₖ I2) := by
      dsimp [II, I2]; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    rw [← hmul]
    exact comm_of_anticomm_pair D _ _ (prmR3Pi2p_anticomm_plus_J1 twoI twoJ1 twoJ2)
      (prmR3Pi2p_anticomm_plus_J1 twoI twoJ1 twoJ2)
  have hJ1m2 : D * (II ⊗ₖ ((realSpinMinus twoJ1 * realSpinMinus twoJ1) ⊗ₖ I2)) =
      (II ⊗ₖ ((realSpinMinus twoJ1 * realSpinMinus twoJ1) ⊗ₖ I2)) * D := by
    have hmul : (II ⊗ₖ (realSpinMinus twoJ1 ⊗ₖ I2)) * (II ⊗ₖ (realSpinMinus twoJ1 ⊗ₖ I2)) =
        II ⊗ₖ ((realSpinMinus twoJ1 * realSpinMinus twoJ1) ⊗ₖ I2) := by
      dsimp [II, I2]; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    rw [← hmul]
    exact comm_of_anticomm_pair D _ _ (prmR3Pi2p_anticomm_minus_J1 twoI twoJ1 twoJ2)
      (prmR3Pi2p_anticomm_minus_J1 twoI twoJ1 twoJ2)
  have hJ2p2 : D * (II ⊗ₖ (I1 ⊗ₖ (realSpinPlus twoJ2 * realSpinPlus twoJ2))) =
      (II ⊗ₖ (I1 ⊗ₖ (realSpinPlus twoJ2 * realSpinPlus twoJ2))) * D := by
    have hmul : (II ⊗ₖ (I1 ⊗ₖ realSpinPlus twoJ2)) * (II ⊗ₖ (I1 ⊗ₖ realSpinPlus twoJ2)) =
        II ⊗ₖ (I1 ⊗ₖ (realSpinPlus twoJ2 * realSpinPlus twoJ2)) := by
      dsimp [II, I1]; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    rw [← hmul]
    exact comm_of_anticomm_pair D _ _ (prmR3Pi2p_anticomm_plus_J2 twoI twoJ1 twoJ2)
      (prmR3Pi2p_anticomm_plus_J2 twoI twoJ1 twoJ2)
  have hJ2m2 : D * (II ⊗ₖ (I1 ⊗ₖ (realSpinMinus twoJ2 * realSpinMinus twoJ2))) =
      (II ⊗ₖ (I1 ⊗ₖ (realSpinMinus twoJ2 * realSpinMinus twoJ2))) * D := by
    have hmul : (II ⊗ₖ (I1 ⊗ₖ realSpinMinus twoJ2)) * (II ⊗ₖ (I1 ⊗ₖ realSpinMinus twoJ2)) =
        II ⊗ₖ (I1 ⊗ₖ (realSpinMinus twoJ2 * realSpinMinus twoJ2)) := by
      dsimp [II, I1]; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    rw [← hmul]
    exact comm_of_anticomm_pair D _ _ (prmR3Pi2p_anticomm_minus_J2 twoI twoJ1 twoJ2)
      (prmR3Pi2p_anticomm_minus_J2 twoI twoJ1 twoJ2)
  have hn1 : D * (II ⊗ₖ (nilssonPotentialReal twoJ1 gamma kappa1 ⊗ₖ I2)) =
      (II ⊗ₖ (nilssonPotentialReal twoJ1 gamma kappa1 ⊗ₖ I2)) * D := by
    have hsub : II ⊗ₖ (nilssonPotentialReal twoJ1 gamma kappa1 ⊗ₖ I2) =
        kappa1 • (Real.cos gamma • ((3 : ℝ) • (II ⊗ₖ ((realSpinZ twoJ1 * realSpinZ twoJ1) ⊗ₖ I2)) -
            (((twoJ1 : ℝ) * ((twoJ1 : ℝ) + 2)) / 4) •
              (1 : Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
                (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ)) +
          ((Real.sqrt 3 / 2) * Real.sin gamma) •
            (II ⊗ₖ ((realSpinPlus twoJ1 * realSpinPlus twoJ1) ⊗ₖ I2) +
              II ⊗ₖ ((realSpinMinus twoJ1 * realSpinMinus twoJ1) ⊗ₖ I2))) := by
      unfold nilssonPotentialReal
      dsimp only [II, I2]
      simp only [kronecker_smul, smul_kronecker, kronecker_add, add_kronecker,
        kron_sub_right, kron_sub_left, one_kronecker_one]
    rw [hsub]
    exact comm_smul _ _ _ (comm_add _ _ _
      (comm_smul _ _ _ (comm_sub _ _ _ (comm_smul _ _ _ hJ1z2) (comm_smul _ _ _ h1comm)))
      (comm_smul _ _ _ (comm_add _ _ _ hJ1p2 hJ1m2)))
  have hn2 : D * (II ⊗ₖ (I1 ⊗ₖ nilssonPotentialReal twoJ2 gamma kappa2)) =
      (II ⊗ₖ (I1 ⊗ₖ nilssonPotentialReal twoJ2 gamma kappa2)) * D := by
    have hsub : II ⊗ₖ (I1 ⊗ₖ nilssonPotentialReal twoJ2 gamma kappa2) =
        kappa2 • (Real.cos gamma • ((3 : ℝ) • (II ⊗ₖ (I1 ⊗ₖ (realSpinZ twoJ2 * realSpinZ twoJ2))) -
            (((twoJ2 : ℝ) * ((twoJ2 : ℝ) + 2)) / 4) •
              (1 : Matrix (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))
                (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) ℝ)) +
          ((Real.sqrt 3 / 2) * Real.sin gamma) •
            (II ⊗ₖ (I1 ⊗ₖ (realSpinPlus twoJ2 * realSpinPlus twoJ2)) +
              II ⊗ₖ (I1 ⊗ₖ (realSpinMinus twoJ2 * realSpinMinus twoJ2)))) := by
      unfold nilssonPotentialReal
      dsimp only [II, I1]
      simp only [kronecker_smul, smul_kronecker, kronecker_add, add_kronecker,
        kron_sub_right, kron_sub_left, one_kronecker_one]
    rw [hsub]
    exact comm_smul _ _ _ (comm_add _ _ _
      (comm_smul _ _ _ (comm_sub _ _ _ (comm_smul _ _ _ hJ2z2) (comm_smul _ _ _ h1comm)))
      (comm_smul _ _ _ (comm_add _ _ _ hJ2p2 hJ2m2)))
  have hjx : D * (II ⊗ₖ (realSpinX twoJ1 ⊗ₖ realSpinX twoJ2)) =
      (II ⊗ₖ (realSpinX twoJ1 ⊗ₖ realSpinX twoJ2)) * D := by
    have hmul : (II ⊗ₖ (realSpinX twoJ1 ⊗ₖ I2)) * (II ⊗ₖ (I1 ⊗ₖ realSpinX twoJ2)) =
        II ⊗ₖ (realSpinX twoJ1 ⊗ₖ realSpinX twoJ2) := by
      dsimp [II, I1, I2]; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]
    exact comm_of_anticomm_pair D _ _ (prmR3Pi2p_anticomm_x_J1 twoI twoJ1 twoJ2)
      (prmR3Pi2p_anticomm_x_J2 twoI twoJ1 twoJ2)
  have hjy : D * (II ⊗ₖ (realSpinYIm twoJ1 ⊗ₖ realSpinYIm twoJ2)) =
      (II ⊗ₖ (realSpinYIm twoJ1 ⊗ₖ realSpinYIm twoJ2)) * D := by
    have hmul : (II ⊗ₖ (realSpinYIm twoJ1 ⊗ₖ I2)) * (II ⊗ₖ (I1 ⊗ₖ realSpinYIm twoJ2)) =
        II ⊗ₖ (realSpinYIm twoJ1 ⊗ₖ realSpinYIm twoJ2) := by
      dsimp [II, I1, I2]; rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul]
    rw [← hmul]
    exact comm_of_anticomm_pair D _ _ (prmR3Pi2p_anticomm_y_J1 twoI twoJ1 twoJ2)
      (prmR3Pi2p_anticomm_y_J2 twoI twoJ1 twoJ2)
  have hjz : D * (II ⊗ₖ (realSpinZ twoJ1 ⊗ₖ realSpinZ twoJ2)) =
      (II ⊗ₖ (realSpinZ twoJ1 ⊗ₖ realSpinZ twoJ2)) * D := by
    refine prmR3Pi2p_comm_diagonal_of_eq _ ?_
    intro p q hpq
    simp only [II, realSpinZ, kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2.1 = q.2.1
      · have h3 : p.2.2 ≠ q.2.2 := fun h => hpq (Prod.ext h1 (Prod.ext h2 h))
        simp [h3]
      · simp [h2]
    · simp [h1]
  have hjd : D * (II ⊗ₖ j1DotJ2Real twoJ1 twoJ2) = (II ⊗ₖ j1DotJ2Real twoJ1 twoJ2) * D := by
    unfold j1DotJ2Real
    rw [kronecker_add, kron_sub_right]
    exact comm_add _ _ _ (comm_sub _ _ _ hjx hjy) hjz
  unfold valence2pReal
  rw [kronecker_add, kronecker_add, kronecker_smul]
  exact comm_add _ _ _ (comm_add _ _ _ hn1 hn2) (comm_smul _ _ _ hjd)

/-- **`R₃(π)` Symmetry Commutation (`k = 2`)**: `[R₃(π), H_PRM_2p_real] = 0`. -/
theorem prmR3Pi2p_comm_prmHamiltonian2pReal
    (twoI twoJ1 twoJ2 : ℕ) (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ) :
    prmR3Pi2p twoI twoJ1 twoJ2 *
        prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn =
      prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn *
        prmR3Pi2p twoI twoJ1 twoJ2 := by
  have hIx : prmR3Pi2p twoI twoJ1 twoJ2 *
        (realSpinX twoI ⊗ₖ (1 : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))
          (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ)) =
      -((realSpinX twoI ⊗ₖ (1 : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))
          (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ)) * prmR3Pi2p twoI twoJ1 twoJ2) := by
    rw [← one_kronecker_one]; exact prmR3Pi2p_anticomm_x_I twoI twoJ1 twoJ2
  have hIy : prmR3Pi2p twoI twoJ1 twoJ2 *
        (realSpinYIm twoI ⊗ₖ (1 : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))
          (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ)) =
      -((realSpinYIm twoI ⊗ₖ (1 : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))
          (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ)) * prmR3Pi2p twoI twoJ1 twoJ2) := by
    rw [← one_kronecker_one]; exact prmR3Pi2p_anticomm_y_I twoI twoJ1 twoJ2
  have hJx : prmR3Pi2p twoI twoJ1 twoJ2 * ((1 : SpinMatR twoI) ⊗ₖ twoParticleJx twoJ1 twoJ2) =
      -(((1 : SpinMatR twoI) ⊗ₖ twoParticleJx twoJ1 twoJ2) * prmR3Pi2p twoI twoJ1 twoJ2) := by
    unfold twoParticleJx; rw [kronecker_add]
    exact anticomm_add _ _ _ (prmR3Pi2p_anticomm_x_J1 twoI twoJ1 twoJ2)
      (prmR3Pi2p_anticomm_x_J2 twoI twoJ1 twoJ2)
  have hJy : prmR3Pi2p twoI twoJ1 twoJ2 * ((1 : SpinMatR twoI) ⊗ₖ twoParticleJyIm twoJ1 twoJ2) =
      -(((1 : SpinMatR twoI) ⊗ₖ twoParticleJyIm twoJ1 twoJ2) * prmR3Pi2p twoI twoJ1 twoJ2) := by
    unfold twoParticleJyIm; rw [kronecker_add]
    exact anticomm_add _ _ _ (prmR3Pi2p_anticomm_y_J1 twoI twoJ1 twoJ2)
      (prmR3Pi2p_anticomm_y_J2 twoI twoJ1 twoJ2)
  have hIz : prmR3Pi2p twoI twoJ1 twoJ2 *
        (realSpinZ twoI ⊗ₖ (1 : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))
          (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ)) =
      (realSpinZ twoI ⊗ₖ (1 : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))
          (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ)) * prmR3Pi2p twoI twoJ1 twoJ2 := by
    refine prmR3Pi2p_comm_diagonal_of_eq _ ?_
    intro p q hpq
    simp only [realSpinZ, kronecker_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
      simp [h2]
    · simp [h1]
  have hJz : prmR3Pi2p twoI twoJ1 twoJ2 * ((1 : SpinMatR twoI) ⊗ₖ twoParticleJz twoJ1 twoJ2) =
      ((1 : SpinMatR twoI) ⊗ₖ twoParticleJz twoJ1 twoJ2) * prmR3Pi2p twoI twoJ1 twoJ2 := by
    refine prmR3Pi2p_comm_diagonal_of_eq _ ?_
    intro p q hpq
    simp only [twoParticleJz, realSpinZ, kronecker_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2.1 = q.2.1
      · have h3 : p.2.2 ≠ q.2.2 := fun h => hpq (Prod.ext h1 (Prod.ext h2 h))
        simp [h3]
      · simp [h2]
    · simp [h1]
  have hkin := comm_kron_kinetic (prmR3Pi2p twoI twoJ1 twoJ2)
    (realSpinX twoI) (realSpinYIm twoI) (realSpinZ twoI)
    (twoParticleJx twoJ1 twoJ2) (twoParticleJyIm twoJ1 twoJ2) (twoParticleJz twoJ1 twoJ2)
    hIx hJx hIy hJy hIz hJz A1 A2 A3
  have hval := prmR3Pi2p_comm_valence2p twoI twoJ1 twoJ2 gamma kappa1 kappa2 v_pn
  unfold prmHamiltonian2pReal
  exact comm_add _ _ _ hkin hval

private lemma flip2p_conj_x (twoJ1 twoJ2 : ℕ) :
    (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) * twoParticleJx twoJ1 twoJ2 *
        (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) =
      twoParticleJx twoJ1 twoJ2 := by
  unfold twoParticleJx
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, realSpinFlip_conj_x, realSpinFlip_sq,
    realSpinFlip_sq, realSpinFlip_conj_x]

private lemma flip2p_conj_yIm (twoJ1 twoJ2 : ℕ) :
    (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) * twoParticleJyIm twoJ1 twoJ2 *
        (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) =
      -twoParticleJyIm twoJ1 twoJ2 := by
  unfold twoParticleJyIm
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, realSpinFlip_conj_yIm, realSpinFlip_sq,
    realSpinFlip_sq, realSpinFlip_conj_yIm, neg_kronecker, kronecker_neg, neg_add]

private lemma flip2p_conj_z (twoJ1 twoJ2 : ℕ) :
    (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) * twoParticleJz twoJ1 twoJ2 *
        (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) =
      -twoParticleJz twoJ1 twoJ2 := by
  unfold twoParticleJz
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, realSpinFlip_conj_z, realSpinFlip_sq,
    realSpinFlip_sq, realSpinFlip_conj_z, neg_kronecker, kronecker_neg, neg_add]

private lemma flip2p_conj_val (twoJ1 twoJ2 : ℕ) (gamma kappa1 kappa2 v_pn : ℝ) :
    (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) *
        valence2pReal twoJ1 twoJ2 gamma kappa1 kappa2 v_pn *
        (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) =
      valence2pReal twoJ1 twoJ2 gamma kappa1 kappa2 v_pn := by
  unfold valence2pReal j1DotJ2Real
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one,
    realSpinFlip_conj_nilssonPotentialReal, realSpinFlip_sq, realSpinFlip_sq,
    realSpinFlip_conj_nilssonPotentialReal,
    realSpinFlip_conj_x, realSpinFlip_conj_x,
    realSpinFlip_conj_yIm, realSpinFlip_conj_yIm,
    realSpinFlip_conj_z, realSpinFlip_conj_z,
    neg_kronecker, kronecker_neg, neg_neg,
    neg_kronecker, kronecker_neg, neg_neg]

private lemma flip2p_conj_R1 (twoI twoJ1 twoJ2 : ℕ) :
    let P := realSpinFlip twoI ⊗ₖ (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2)
    let IJ : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ := 1
    P * ((realSpinX twoI * realSpinX twoI) ⊗ₖ IJ +
      (1 : SpinMatR twoI) ⊗ₖ (twoParticleJx twoJ1 twoJ2 * twoParticleJx twoJ1 twoJ2) -
      (2 : ℝ) • (realSpinX twoI ⊗ₖ twoParticleJx twoJ1 twoJ2)) * P =
      (realSpinX twoI * realSpinX twoI) ⊗ₖ IJ +
      (1 : SpinMatR twoI) ⊗ₖ (twoParticleJx twoJ1 twoJ2 * twoParticleJx twoJ1 twoJ2) -
      (2 : ℝ) • (realSpinX twoI ⊗ₖ twoParticleJx twoJ1 twoJ2) := by
  intro P IJ
  have hPJsq : (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) *
      (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) = 1 := by
    rw [← mul_kronecker_mul, realSpinFlip_sq, realSpinFlip_sq, one_kronecker_one]
  exact kron_conj_sum_sq (realSpinFlip twoI) (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2)
    (realSpinX twoI) (twoParticleJx twoJ1 twoJ2) 1 (realSpinFlip_sq twoI) hPJsq
    (by simpa [one_smul] using realSpinFlip_conj_x twoI)
    (by simpa [one_smul] using flip2p_conj_x twoJ1 twoJ2)
    (by norm_num)

private lemma flip2p_conj_R2 (twoI twoJ1 twoJ2 : ℕ) :
    let P := realSpinFlip twoI ⊗ₖ (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2)
    let IJ : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ := 1
    P * ((-(realSpinYIm twoI * realSpinYIm twoI)) ⊗ₖ IJ +
      (1 : SpinMatR twoI) ⊗ₖ (-(twoParticleJyIm twoJ1 twoJ2 * twoParticleJyIm twoJ1 twoJ2)) -
      (2 : ℝ) • (realSpinYIm twoI ⊗ₖ twoParticleJyIm twoJ1 twoJ2)) * P =
      (-(realSpinYIm twoI * realSpinYIm twoI)) ⊗ₖ IJ +
      (1 : SpinMatR twoI) ⊗ₖ (-(twoParticleJyIm twoJ1 twoJ2 * twoParticleJyIm twoJ1 twoJ2)) -
      (2 : ℝ) • (realSpinYIm twoI ⊗ₖ twoParticleJyIm twoJ1 twoJ2) := by
  intro P IJ
  have hPJsq : (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) *
      (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) = 1 := by
    rw [← mul_kronecker_mul, realSpinFlip_sq, realSpinFlip_sq, one_kronecker_one]
  exact kron_conj_neg_sum_sq (realSpinFlip twoI) (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2)
    (realSpinYIm twoI) (twoParticleJyIm twoJ1 twoJ2) (-1) (realSpinFlip_sq twoI) hPJsq
    (by simpa [neg_one_smul] using realSpinFlip_conj_yIm twoI)
    (by simpa [neg_one_smul] using flip2p_conj_yIm twoJ1 twoJ2)
    (by norm_num)

private lemma flip2p_conj_R3 (twoI twoJ1 twoJ2 : ℕ) :
    let P := realSpinFlip twoI ⊗ₖ (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2)
    let IJ : Matrix (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)) ℝ := 1
    P * ((realSpinZ twoI * realSpinZ twoI) ⊗ₖ IJ +
      (1 : SpinMatR twoI) ⊗ₖ (twoParticleJz twoJ1 twoJ2 * twoParticleJz twoJ1 twoJ2) -
      (2 : ℝ) • (realSpinZ twoI ⊗ₖ twoParticleJz twoJ1 twoJ2)) * P =
      (realSpinZ twoI * realSpinZ twoI) ⊗ₖ IJ +
      (1 : SpinMatR twoI) ⊗ₖ (twoParticleJz twoJ1 twoJ2 * twoParticleJz twoJ1 twoJ2) -
      (2 : ℝ) • (realSpinZ twoI ⊗ₖ twoParticleJz twoJ1 twoJ2) := by
  intro P IJ
  have hPJsq : (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) *
      (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2) = 1 := by
    rw [← mul_kronecker_mul, realSpinFlip_sq, realSpinFlip_sq, one_kronecker_one]
  exact kron_conj_sum_sq (realSpinFlip twoI) (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2)
    (realSpinZ twoI) (twoParticleJz twoJ1 twoJ2) (-1) (realSpinFlip_sq twoI) hPJsq
    (by simpa [neg_one_smul] using realSpinFlip_conj_z twoI)
    (by simpa [neg_one_smul] using flip2p_conj_z twoJ1 twoJ2)
    (by norm_num)

/-- **`R₁(π)` Symmetry Commutation (`k = 2`)**: `[R₁(π), H_PRM_2p_real] = 0`. -/
theorem prmR1Pi2p_comm_prmHamiltonian2pReal
    (twoI twoJ1 twoJ2 : ℕ) (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ) :
    prmR1Pi2p twoI twoJ1 twoJ2 *
        prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn =
      prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn *
        prmR1Pi2p twoI twoJ1 twoJ2 := by
  let P := realSpinFlip twoI ⊗ₖ (realSpinFlip twoJ1 ⊗ₖ realSpinFlip twoJ2)
  have hPsq : P * P = 1 := by
    dsimp [P]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, realSpinFlip_sq, realSpinFlip_sq,
      realSpinFlip_sq, one_kronecker_one, one_kronecker_one]
  have hI1 : realSpinFlip twoI * (1 : SpinMatR twoI) * realSpinFlip twoI = 1 := by
    rw [Matrix.mul_one]; exact realSpinFlip_sq twoI
  have hval : P * ((1 : SpinMatR twoI) ⊗ₖ valence2pReal twoJ1 twoJ2 gamma kappa1 kappa2 v_pn) * P =
      (1 : SpinMatR twoI) ⊗ₖ valence2pReal twoJ1 twoJ2 gamma kappa1 kappa2 v_pn := by
    dsimp [P]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hI1, flip2p_conj_val]
  have hconj : P * prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn * P =
      prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn := by
    unfold prmHamiltonian2pReal
    dsimp only
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [flip2p_conj_R1 twoI twoJ1 twoJ2, flip2p_conj_R2 twoI twoJ1 twoJ2,
      flip2p_conj_R3 twoI twoJ1 twoJ2, hval]
  have hPcomm : P * prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn =
      prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn * P := by
    have h := congrArg (fun M => M * P) hconj
    simpa [Matrix.mul_assoc, hPsq] using h
  unfold prmR1Pi2p
  change _ • P * _ = _ * (_ • P)
  rw [Matrix.smul_mul, Matrix.mul_smul, hPcomm]

/-- **`D₂` Projector Commutation (`k = 2`)**: `[P_{D₂}, H_PRM_2p_real] = 0`. -/
theorem prmD2Projector2p_comm_prmHamiltonian2pReal
    (twoI twoJ1 twoJ2 : ℕ) (A1 A2 A3 gamma kappa1 kappa2 v_pn : ℝ) :
    prmD2Projector2p twoI twoJ1 twoJ2 *
        prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn =
      prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn *
        prmD2Projector2p twoI twoJ1 twoJ2 := by
  let H := prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn
  have h3 := prmR3Pi2p_comm_prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn
  have h1 := prmR1Pi2p_comm_prmHamiltonian2pReal twoI twoJ1 twoJ2 A1 A2 A3 gamma kappa1 kappa2 v_pn
  have h13 : (1 + prmR3Pi2p twoI twoJ1 twoJ2) * H = H * (1 + prmR3Pi2p twoI twoJ1 twoJ2) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h3]
  have h11 : (1 + prmR1Pi2p twoI twoJ1 twoJ2) * H = H * (1 + prmR1Pi2p twoI twoJ1 twoJ2) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h1]
  unfold prmD2Projector2p
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  calc
    (1 + prmR3Pi2p twoI twoJ1 twoJ2) * (1 + prmR1Pi2p twoI twoJ1 twoJ2) * H
        = (1 + prmR3Pi2p twoI twoJ1 twoJ2) * ((1 + prmR1Pi2p twoI twoJ1 twoJ2) * H) := by
          rw [Matrix.mul_assoc]
    _ = (1 + prmR3Pi2p twoI twoJ1 twoJ2) * (H * (1 + prmR1Pi2p twoI twoJ1 twoJ2)) := by rw [h11]
    _ = ((1 + prmR3Pi2p twoI twoJ1 twoJ2) * H) * (1 + prmR1Pi2p twoI twoJ1 twoJ2) := by
          rw [Matrix.mul_assoc]
    _ = (H * (1 + prmR3Pi2p twoI twoJ1 twoJ2)) * (1 + prmR1Pi2p twoI twoJ1 twoJ2) := by rw [h13]
    _ = H * ((1 + prmR3Pi2p twoI twoJ1 twoJ2) * (1 + prmR1Pi2p twoI twoJ1 twoJ2)) := by
          rw [Matrix.mul_assoc]

/-! ### 5. Axis Ordering on `γ ∈ (0, π/3)` & Hodge `-1 ↔ +1` (`+κ ↔ -κ`) Duality -/

/-- Hydrodynamic sine-squared factor `sin²(γ - 2π k / 3)` (`k = 1`: Intermediate,
`k = 2`: Short, `k = 3`: Long). -/
def axisSineSq (gamma : ℝ) (k : ℕ) : ℝ :=
  Real.sin (gamma - 2 * Real.pi * (k : ℝ) / 3) ^ 2

/-- Self-contained triaxial hydrodynamic inertia `J_k(B, β, γ)` (`k = 0,1,2` ↔ axes `1,2,3`). -/
def triaxialInertia (B beta gamma : ℝ) (k : Fin 3) : ℝ :=
  4 * B * beta ^ 2 * axisSineSq gamma (k.val + 1)

/-- Rotational inertia parameter `A_k = J₀⁻¹ / sin²(γ - 2π k / 3)` (`k = 1, 2, 3`). -/
def hydroRotParam (J0_inv gamma : ℝ) (k : ℕ) : ℝ :=
  J0_inv / axisSineSq gamma k

private lemma sin_sub_two_pi_div_three (gamma : ℝ) :
    Real.sin (gamma - 2 * Real.pi * (1 : ℝ) / 3) =
      -(1 / 2 : ℝ) * Real.sin gamma - (Real.sqrt 3 / 2) * Real.cos gamma := by
  have h1 : gamma - 2 * Real.pi * (1 : ℝ) / 3 = (gamma + Real.pi / 3) - Real.pi := by ring
  rw [h1, Real.sin_sub_pi, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

private lemma sin_sub_four_pi_div_three (gamma : ℝ) :
    Real.sin (gamma - 2 * Real.pi * (2 : ℝ) / 3) =
      -(1 / 2 : ℝ) * Real.sin gamma + (Real.sqrt 3 / 2) * Real.cos gamma := by
  have h1 : gamma - 2 * Real.pi * (2 : ℝ) / 3 = (gamma - Real.pi / 3) - Real.pi := by ring
  rw [h1, Real.sin_sub_pi, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

private lemma sin_sub_two_pi (gamma : ℝ) :
    Real.sin (gamma - 2 * Real.pi * (3 : ℝ) / 3) = Real.sin gamma := by
  have h1 : gamma - 2 * Real.pi * (3 : ℝ) / 3 = gamma - 2 * Real.pi := by ring
  rw [h1, Real.sin_sub_two_pi]

theorem axisSineSq_one_sub_two (gamma : ℝ) :
    axisSineSq gamma 1 - axisSineSq gamma 2 = (Real.sqrt 3 / 2) * Real.sin (2 * gamma) := by
  unfold axisSineSq
  push_cast
  rw [sin_sub_two_pi_div_three, sin_sub_four_pi_div_three, Real.sin_two_mul]
  ring

theorem axisSineSq_one_sub_three (gamma : ℝ) :
    axisSineSq gamma 1 - axisSineSq gamma 3 =
      (Real.sqrt 3 / 2) * Real.sin (2 * Real.pi / 3 - 2 * gamma) := by
  unfold axisSineSq
  push_cast
  rw [sin_sub_two_pi_div_three, sin_sub_two_pi]
  have h2pi3 : 2 * Real.pi / 3 - 2 * gamma = Real.pi - (2 * gamma + Real.pi / 3) := by ring
  rw [h2pi3, Real.sin_pi_sub, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htrig := Real.sin_sq_add_cos_sq gamma
  nlinarith

theorem axisSineSq_two_sub_three (gamma : ℝ) :
    axisSineSq gamma 2 - axisSineSq gamma 3 =
      (Real.sqrt 3 / 2) * Real.sin (Real.pi / 3 - 2 * gamma) := by
  unfold axisSineSq
  push_cast
  rw [sin_sub_four_pi_div_three, sin_sub_two_pi]
  rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htrig := Real.sin_sq_add_cos_sq gamma
  nlinarith

theorem axisSineSq_pos_on_sextant {gamma : ℝ} (h0 : 0 < gamma) (h60 : gamma < Real.pi / 3) :
    0 < axisSineSq gamma 1 ∧ 0 < axisSineSq gamma 2 ∧ 0 < axisSineSq gamma 3 := by
  have h3 : 0 < axisSineSq gamma 3 := by
    unfold axisSineSq
    push_cast
    rw [sin_sub_two_pi]
    have hs : 0 < Real.sin gamma :=
      Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [h60, Real.pi_pos])
    exact sq_pos_of_pos hs
  have h13 : 0 < axisSineSq gamma 1 - axisSineSq gamma 3 := by
    rw [axisSineSq_one_sub_three]
    have hs : 0 < Real.sin (2 * Real.pi / 3 - 2 * gamma) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [h60]) (by linarith [h0, Real.pi_pos])
    positivity
  have h2 : 0 < axisSineSq gamma 2 := by
    unfold axisSineSq
    push_cast
    have hs : Real.sin (gamma - 2 * Real.pi * (2 : ℝ) / 3) ≠ 0 := by
      have hpos : 0 < Real.sin (gamma - Real.pi / 3 + Real.pi) := by
        have h1 : gamma - Real.pi / 3 + Real.pi = Real.pi - (Real.pi / 3 - gamma) := by ring
        rw [h1]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [h60]) (by linarith [h0, Real.pi_pos])
      have hneg : Real.sin (gamma - 2 * Real.pi * (2 : ℝ) / 3) =
          Real.sin (gamma - Real.pi / 3 - Real.pi) := by congr 1; ring
      rw [hneg, Real.sin_sub_pi]
      have heq : Real.sin (gamma - Real.pi / 3 + Real.pi) = -Real.sin (gamma - Real.pi / 3) :=
        Real.sin_add_pi _
      linarith
    exact sq_pos_of_ne_zero hs
  exact ⟨by linarith, h2, h3⟩

/-- **Axis-Ordering Theorem on `γ ∈ (0, π/3)`**:
Axis 1 (Intermediate, `k = 1`) has strictly larger inertia than both Axis 2 (Short, `k = 2`)
and Axis 3 (Long, `k = 3`) across the entire sextant `(0, π/3)`, while Axis 2 vs Axis 3 crosses
at maximal triaxiality `γ = π/6` (`30°`). -/
theorem axis_ordering_on_sextant {gamma : ℝ} (h0 : 0 < gamma) (h60 : gamma < Real.pi / 3) :
    axisSineSq gamma 2 < axisSineSq gamma 1 ∧
      axisSineSq gamma 3 < axisSineSq gamma 1 := by
  have h12 : 0 < axisSineSq gamma 1 - axisSineSq gamma 2 := by
    rw [axisSineSq_one_sub_two]
    have hs : 0 < Real.sin (2 * gamma) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [h0]) (by linarith [h60, Real.pi_pos])
    positivity
  have h13 : 0 < axisSineSq gamma 1 - axisSineSq gamma 3 := by
    rw [axisSineSq_one_sub_three]
    have hs : 0 < Real.sin (2 * Real.pi / 3 - 2 * gamma) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [h60]) (by linarith [h0, Real.pi_pos])
    positivity
  exact ⟨by linarith, by linarith⟩

theorem axis2_vs_axis3_on_sextant :
    (∀ gamma, 0 < gamma → gamma < Real.pi / 6 → axisSineSq gamma 3 < axisSineSq gamma 2) ∧
    (axisSineSq (Real.pi / 6) 2 = axisSineSq (Real.pi / 6) 3) ∧
    (∀ gamma, Real.pi / 6 < gamma → gamma < Real.pi / 3 → axisSineSq gamma 2 < axisSineSq gamma 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro gamma h0 h30
    have h23 : 0 < axisSineSq gamma 2 - axisSineSq gamma 3 := by
      rw [axisSineSq_two_sub_three]
      have hs : 0 < Real.sin (Real.pi / 3 - 2 * gamma) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [h30]) (by linarith [h0, Real.pi_pos])
      positivity
    linarith
  · have h23 : axisSineSq (Real.pi / 6) 2 - axisSineSq (Real.pi / 6) 3 = 0 := by
      rw [axisSineSq_two_sub_three]
      have harg : Real.pi / 3 - 2 * (Real.pi / 6) = 0 := by ring
      rw [harg, Real.sin_zero, mul_zero]
    linarith
  · intro gamma h30 h60
    have h32 : 0 < axisSineSq gamma 3 - axisSineSq gamma 2 := by
      have h := axisSineSq_two_sub_three gamma
      have hsin : Real.sin (Real.pi / 3 - 2 * gamma) = -Real.sin (2 * gamma - Real.pi / 3) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [hsin] at h
      have hsub : axisSineSq gamma 3 - axisSineSq gamma 2 =
          (Real.sqrt 3 / 2) * Real.sin (2 * gamma - Real.pi / 3) := by linarith
      rw [hsub]
      have hs : 0 < Real.sin (2 * gamma - Real.pi / 3) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [h30]) (by linarith [h60, Real.pi_pos])
      positivity
    linarith

/-- Bare rotor favors Axis 1 (Intermediate): `A₁ < A₂` and `A₁ < A₃` on `(0, π/3)`. -/
theorem hydroRotParam_axis1_minimal {J0_inv gamma : ℝ}
    (hJ : 0 < J0_inv) (h0 : 0 < gamma) (h60 : gamma < Real.pi / 3) :
    hydroRotParam J0_inv gamma 1 < hydroRotParam J0_inv gamma 2 ∧
      hydroRotParam J0_inv gamma 1 < hydroRotParam J0_inv gamma 3 := by
  have ⟨hs1, hs2, hs3⟩ := axisSineSq_pos_on_sextant h0 h60
  have ⟨h21, h31⟩ := axis_ordering_on_sextant h0 h60
  unfold hydroRotParam
  exact ⟨div_lt_div_of_pos_left hJ hs2 h21, div_lt_div_of_pos_left hJ hs3 h31⟩

/-- **Hodge `-1 ↔ +1` Inertia Swap (`γ ↦ π/3 - γ`)**:
Axis 1 (`k = 1`, Intermediate) is invariant, while Axis 2 (`k = 2`, Short) and
Axis 3 (`k = 3`, Long) exchange identically. -/
theorem axisSineSq_hodge_swap (gamma : ℝ) :
    axisSineSq (Real.pi / 3 - gamma) 1 = axisSineSq gamma 1 ∧
      axisSineSq (Real.pi / 3 - gamma) 2 = axisSineSq gamma 3 ∧
      axisSineSq (Real.pi / 3 - gamma) 3 = axisSineSq gamma 2 := by
  unfold axisSineSq
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Real.pi / 3 - gamma - 2 * Real.pi * (1 : ℝ) / 3 =
        -(gamma - 2 * Real.pi * (1 : ℝ) / 3) - Real.pi := by ring
    rw [h1, Real.sin_sub_pi, Real.sin_neg]
    ring
  · have h2 : Real.pi / 3 - gamma - 2 * Real.pi * (2 : ℝ) / 3 = -gamma - Real.pi := by ring
    have h3 : gamma - 2 * Real.pi * (3 : ℝ) / 3 = gamma - 2 * Real.pi := by ring
    rw [h2, h3, Real.sin_sub_pi, Real.sin_neg, Real.sin_sub_two_pi]
    ring
  · have h3 : Real.pi / 3 - gamma - 2 * Real.pi * (3 : ℝ) / 3 = Real.pi / 3 - gamma - 2 * Real.pi := by
      ring
    have h2 : gamma - 2 * Real.pi * (2 : ℝ) / 3 = -(Real.pi / 3 - gamma) - Real.pi := by ring
    rw [h3, h2, Real.sin_sub_two_pi, Real.sin_sub_pi, Real.sin_neg]
    ring

theorem hydroRotParam_hodge_swap (J0_inv gamma : ℝ) :
    hydroRotParam J0_inv (Real.pi / 3 - gamma) 1 = hydroRotParam J0_inv gamma 1 ∧
      hydroRotParam J0_inv (Real.pi / 3 - gamma) 2 = hydroRotParam J0_inv gamma 3 ∧
      hydroRotParam J0_inv (Real.pi / 3 - gamma) 3 = hydroRotParam J0_inv gamma 2 := by
  have ⟨h1, h2, h3⟩ := axisSineSq_hodge_swap gamma
  unfold hydroRotParam
  exact ⟨by rw [h1], by rw [h2], by rw [h3]⟩

/-- Proper `SO(3)` rotation matrix implementing the body `2 ↔ 3` axis swap
`(v₁, v₂, v₃) ↦ (v₁, v₃, -v₂)`. -/
def axis23Swap3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, 0, 1;
     0, -1, 0]

/-- Canonical non-degenerate `3 × 3` diagonal inertia test matrix. -/
def diag123 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 2, 3]

theorem axis23Swap3_orthogonal :
    axis23Swap3 * axis23Swap3ᵀ = 1 ∧ axis23Swap3ᵀ * axis23Swap3 = 1 := by
  refine ⟨?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axis23Swap3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem axis23Swap3_conj_diag (A1 A2 A3 : ℝ) :
    axis23Swap3 * Matrix.diagonal ![A1, A3, A2] * axis23Swap3ᵀ = Matrix.diagonal ![A1, A2, A3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axis23Swap3, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three]

/-- **Deformed Single-`j` Potential Hodge Coefficient Swap (`γ ↦ π/3 - γ`, `κ ↦ -κ`)**:
Under `(γ, κ) ↦ (π/3 - γ, -κ)`, the `(J₁², -J_{y,im}², J₃²)` coefficients of `h_def`
keep the `J₁²` coefficient fixed and swap the `J₂²` and `J₃²` coefficients! -/
theorem nilssonPotentialReal_hodge_coeffs (gamma kappa : ℝ) :
    (-kappa) * (Real.sqrt 3 * Real.sin (Real.pi / 3 - gamma) - Real.cos (Real.pi / 3 - gamma)) =
      kappa * (Real.sqrt 3 * Real.sin gamma - Real.cos gamma) ∧
    (-kappa) * (-Real.cos (Real.pi / 3 - gamma) - Real.sqrt 3 * Real.sin (Real.pi / 3 - gamma)) =
      kappa * (2 * Real.cos gamma) ∧
    (-kappa) * (2 * Real.cos (Real.pi / 3 - gamma)) =
      kappa * (-Real.cos gamma - Real.sqrt 3 * Real.sin gamma) := by
  rw [Real.sin_sub, Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
  refine ⟨?_, ?_, ?_⟩
  · ring_nf; rw [show Real.sqrt 3 ^ 2 = 3 from Real.sq_sqrt (by norm_num)]; ring
  · ring_nf; rw [show Real.sqrt 3 ^ 2 = 3 from Real.sq_sqrt (by norm_num)]; ring
  · ring

/-- **Nilsson Potential Axis `2 ↔ 3` Swap Theorem**:
If a unitary `U : SpinMatC twoJ` conjugates `(J₁, J₂, J₃) ↦ (J₁, J₃, -J₂)`, then
`U * complexOfReal (nilssonPotentialReal twoJ (π/3 - γ) (-κ)) * Uᴴ = complexOfReal (nilssonPotentialReal twoJ γ κ)`. -/
theorem unitary_swap_nilssonPotential
    (twoJ : ℕ) (U : SpinMatC twoJ) (hU2 : Uᴴ * U = 1)
    (hJ1 : U * complexOfReal (realSpinX twoJ) * Uᴴ = complexOfReal (realSpinX twoJ))
    (hJ2 : U * particleJy (realSpinYIm twoJ) * Uᴴ = complexOfReal (realSpinZ twoJ))
    (hJ3 : U * complexOfReal (realSpinZ twoJ) * Uᴴ = -particleJy (realSpinYIm twoJ))
    (gamma kappa : ℝ) :
    U * complexOfReal (nilssonPotentialReal twoJ (Real.pi / 3 - gamma) (-kappa)) * Uᴴ =
      complexOfReal (nilssonPotentialReal twoJ gamma kappa) := by
  have hsq : ∀ A B : SpinMatC twoJ, U * A * Uᴴ = B → U * (A * A) * Uᴴ = B * B := by
    intro A B hAB
    calc
      U * (A * A) * Uᴴ = U * A * (Uᴴ * U) * A * Uᴴ := by rw [hU2]; noncomm_ring
      _ = (U * A * Uᴴ) * (U * A * Uᴴ) := by noncomm_ring
      _ = B * B := by rw [hAB]
  have hJ1sq := hsq _ _ hJ1
  have hJ2sq := hsq _ _ hJ2
  have hJ3sq := hsq _ _ hJ3
  have hJ2_real := (particleJy_sq_real (realSpinYIm twoJ) (realSpinYIm_transpose twoJ)).1
  rw [hJ2_real, ← complexOfReal_mul] at hJ2sq
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, hJ2_real] at hJ3sq
  rw [← complexOfReal_mul] at hJ1sq hJ3sq
  have ⟨hc1, hc2, hc3⟩ := nilssonPotentialReal_hodge_coeffs gamma kappa
  rw [nilssonPotentialReal_axis_form twoJ (Real.pi / 3 - gamma) (-kappa),
    nilssonPotentialReal_axis_form twoJ gamma kappa]
  simp only [complexOfReal_smul, complexOfReal_add, smul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul, smul_smul]
  rw [hJ1sq, hJ2sq, hJ3sq, hc1, hc2, hc3]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Hodge `-1 ↔ +1` (`+κ ↔ -κ`, `γ ↔ π/3 - γ`) Unitary Equivalence & Axis `2 ↔ 3` Swap**:
Under unitary axis-`2 ↔ 3` swap `U = U_I ⊗ₖ U_J`, the complex PRM Hamiltonian at
`(π/3 - γ, -κ)` is unitarily equivalent to `(γ, +κ)` AND swaps `I₂² ↔ I₃²`. -/
theorem hodge_duality_unitary_prm1p
    (twoI twoJ : ℕ) (UI : SpinMatC twoI) (UJ : SpinMatC twoJ)
    (hUI1 : UI * UIᴴ = 1) (hUI2 : UIᴴ * UI = 1)
    (hUJ1 : UJ * UJᴴ = 1) (hUJ2 : UJᴴ * UJ = 1)
    (hI1 : UI * complexOfReal (realSpinX twoI) * UIᴴ = complexOfReal (realSpinX twoI))
    (hI2 : UI * rotorIy (realSpinYIm twoI) * UIᴴ = complexOfReal (realSpinZ twoI))
    (hI3 : UI * complexOfReal (realSpinZ twoI) * UIᴴ = -rotorIy (realSpinYIm twoI))
    (hJ1 : UJ * complexOfReal (realSpinX twoJ) * UJᴴ = complexOfReal (realSpinX twoJ))
    (hJ2 : UJ * particleJy (realSpinYIm twoJ) * UJᴴ = complexOfReal (realSpinZ twoJ))
    (hJ3 : UJ * complexOfReal (realSpinZ twoJ) * UJᴴ = -particleJy (realSpinYIm twoJ))
    (J0_inv gamma kappa : ℝ) :
    let U := UI ⊗ₖ UJ
    (U * Uᴴ = 1 ∧ Uᴴ * U = 1) ∧
    U * prmHamiltonian1pComplex twoI twoJ
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 1)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 2)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 3)
        (Real.pi / 3 - gamma) (-kappa) * Uᴴ =
      prmHamiltonian1pComplex twoI twoJ
        (hydroRotParam J0_inv gamma 1)
        (hydroRotParam J0_inv gamma 2)
        (hydroRotParam J0_inv gamma 3)
        gamma kappa ∧
    U * ((rotorIy (realSpinYIm twoI) * rotorIy (realSpinYIm twoI)) ⊗ₖ (1 : SpinMatC twoJ)) * Uᴴ =
      ((complexOfReal (realSpinZ twoI) * complexOfReal (realSpinZ twoI)) ⊗ₖ (1 : SpinMatC twoJ)) ∧
    U * ((complexOfReal (realSpinZ twoI) * complexOfReal (realSpinZ twoI)) ⊗ₖ
        (1 : SpinMatC twoJ)) * Uᴴ =
      ((rotorIy (realSpinYIm twoI) * rotorIy (realSpinYIm twoI)) ⊗ₖ (1 : SpinMatC twoJ)) := by
  intro U
  have hU1 : U * Uᴴ = 1 := by
    dsimp [U]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUI1, hUJ1, one_kronecker_one]
  have hU2 : Uᴴ * U = 1 := by
    dsimp [U]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUI2, hUJ2, one_kronecker_one]
  have hUconj_mul : ∀ A B, U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := by
    intro A B
    calc
      U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by rw [hU2]; noncomm_ring
      _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by noncomm_ring
  have hUI1_id : UI * (1 : SpinMatC twoI) * UIᴴ = 1 := by rw [Matrix.mul_one]; exact hUI1
  have hUJ1_id : UJ * (1 : SpinMatC twoJ) * UJᴴ = 1 := by rw [Matrix.mul_one]; exact hUJ1
  have hkron : ∀ A1 A2 B1 B2,
      UI * A1 * UIᴴ = A2 → UJ * B1 * UJᴴ = B2 → U * (A1 ⊗ₖ B1) * Uᴴ = A2 ⊗ₖ B2 := by
    intro A1 A2 B1 B2 hA hB
    dsimp [U]
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hA, hB]
  let I1 := complexOfReal (realSpinX twoI)
  let I2 := rotorIy (realSpinYIm twoI)
  let I3 := complexOfReal (realSpinZ twoI)
  let J1 := complexOfReal (realSpinX twoJ)
  let J2 := particleJy (realSpinYIm twoJ)
  let J3 := complexOfReal (realSpinZ twoJ)
  let II : SpinMatC twoI := 1
  let IJ : SpinMatC twoJ := 1
  let R1 := I1 ⊗ₖ IJ - II ⊗ₖ J1
  let R2 := I2 ⊗ₖ IJ - II ⊗ₖ J2
  let R3 := I3 ⊗ₖ IJ - II ⊗ₖ J3
  have hR1 : U * R1 * Uᴴ = R1 := by
    dsimp [R1]
    rw [Matrix.mul_sub, Matrix.sub_mul, hkron _ _ _ _ hI1 hUJ1_id, hkron _ _ _ _ hUI1_id hJ1]
  have hR2 : U * R2 * Uᴴ = R3 := by
    dsimp [R2, R3]
    rw [Matrix.mul_sub, Matrix.sub_mul, hkron _ _ _ _ hI2 hUJ1_id, hkron _ _ _ _ hUI1_id hJ2]
  have hR3 : U * R3 * Uᴴ = -R2 := by
    dsimp [R2, R3]
    rw [Matrix.mul_sub, Matrix.sub_mul, hkron _ _ _ _ hI3 hUJ1_id, hkron _ _ _ _ hUI1_id hJ3,
      neg_kronecker, kronecker_neg]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    ring
  have hR1sq : U * (R1 * R1) * Uᴴ = R1 * R1 := by rw [hUconj_mul, hR1]
  have hR2sq : U * (R2 * R2) * Uᴴ = R3 * R3 := by rw [hUconj_mul, hR2]
  have hR3sq : U * (R3 * R3) * Uᴴ = R2 * R2 := by
    rw [hUconj_mul, hR3, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hdef := unitary_swap_nilssonPotential twoJ UJ hUJ2 hJ1 hJ2 hJ3 gamma kappa
  have hhdef : U * (II ⊗ₖ complexOfReal (nilssonPotentialReal twoJ (Real.pi / 3 - gamma) (-kappa))) *
      Uᴴ = II ⊗ₖ complexOfReal (nilssonPotentialReal twoJ gamma kappa) :=
    hkron _ _ _ _ hUI1_id hdef
  have ⟨ha1, ha2, ha3⟩ := hydroRotParam_hodge_swap J0_inv gamma
  have hI2sq : UI * (I2 * I2) * UIᴴ = I3 * I3 := by
    calc
      UI * (I2 * I2) * UIᴴ = (UI * I2 * UIᴴ) * (UI * I2 * UIᴴ) := by
        calc
          UI * (I2 * I2) * UIᴴ = UI * I2 * (UIᴴ * UI) * I2 * UIᴴ := by rw [hUI2]; noncomm_ring
          _ = _ := by noncomm_ring
      _ = I3 * I3 := by rw [hI2]
  have hI3sq : UI * (I3 * I3) * UIᴴ = I2 * I2 := by
    calc
      UI * (I3 * I3) * UIᴴ = (UI * I3 * UIᴴ) * (UI * I3 * UIᴴ) := by
        calc
          UI * (I3 * I3) * UIᴴ = UI * I3 * (UIᴴ * UI) * I3 * UIᴴ := by rw [hUI2]; noncomm_ring
          _ = _ := by noncomm_ring
      _ = (-I2) * (-I2) := by rw [hI3]
      _ = I2 * I2 := by noncomm_ring
  refine ⟨⟨hU1, hU2⟩, ?_, hkron _ _ _ _ hI2sq hUJ1_id, hkron _ _ _ _ hI3sq hUJ1_id⟩
  unfold prmHamiltonian1pComplex
  dsimp only
  rw [ha1, ha2, ha3]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  change (hydroRotParam J0_inv gamma 1 : ℂ) • (U * (R1 * R1) * Uᴴ) +
      (hydroRotParam J0_inv gamma 3 : ℂ) • (U * (R2 * R2) * Uᴴ) +
      (hydroRotParam J0_inv gamma 2 : ℂ) • (U * (R3 * R3) * Uᴴ) +
      U * (II ⊗ₖ complexOfReal (nilssonPotentialReal twoJ (Real.pi / 3 - gamma) (-kappa))) * Uᴴ =
    (hydroRotParam J0_inv gamma 1 : ℂ) • (R1 * R1) +
      (hydroRotParam J0_inv gamma 2 : ℂ) • (R2 * R2) +
      (hydroRotParam J0_inv gamma 3 : ℂ) • (R3 * R3) +
      II ⊗ₖ complexOfReal (nilssonPotentialReal twoJ gamma kappa)
  rw [hR1sq, hR2sq, hR3sq, hhdef]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Real Characteristic-Polynomial Isospectrality under Hodge `-1 ↔ +1` Duality**:
Because `H_PRM_real` lifts identically to `H_PRM_complex` and `U = U_I ⊗ₖ U_J` is unitary,
`det(λ I - H_PRM_real(π/3 - γ, -κ)) = det(λ I - H_PRM_real(γ, +κ))` for all `λ : ℝ`! -/
theorem hodge_duality_real_isospectral
    (twoI twoJ : ℕ) (UI : SpinMatC twoI) (UJ : SpinMatC twoJ)
    (hUI1 : UI * UIᴴ = 1) (hUI2 : UIᴴ * UI = 1)
    (hUJ1 : UJ * UJᴴ = 1) (hUJ2 : UJᴴ * UJ = 1)
    (hI1 : UI * complexOfReal (realSpinX twoI) * UIᴴ = complexOfReal (realSpinX twoI))
    (hI2 : UI * rotorIy (realSpinYIm twoI) * UIᴴ = complexOfReal (realSpinZ twoI))
    (hI3 : UI * complexOfReal (realSpinZ twoI) * UIᴴ = -rotorIy (realSpinYIm twoI))
    (hJ1 : UJ * complexOfReal (realSpinX twoJ) * UJᴴ = complexOfReal (realSpinX twoJ))
    (hJ2 : UJ * particleJy (realSpinYIm twoJ) * UJᴴ = complexOfReal (realSpinZ twoJ))
    (hJ3 : UJ * complexOfReal (realSpinZ twoJ) * UJᴴ = -particleJy (realSpinYIm twoJ))
    (J0_inv gamma kappa lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin (twoI + 1) × Fin (twoJ + 1))
        (Fin (twoI + 1) × Fin (twoJ + 1)) ℝ) -
      prmHamiltonian1pReal twoI twoJ
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 1)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 2)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 3)
        (Real.pi / 3 - gamma) (-kappa)) =
    Matrix.det (lam • (1 : Matrix (Fin (twoI + 1) × Fin (twoJ + 1))
        (Fin (twoI + 1) × Fin (twoJ + 1)) ℝ) -
      prmHamiltonian1pReal twoI twoJ
        (hydroRotParam J0_inv gamma 1)
        (hydroRotParam J0_inv gamma 2)
        (hydroRotParam J0_inv gamma 3)
        gamma kappa) := by
  let H1R := prmHamiltonian1pReal twoI twoJ
    (hydroRotParam J0_inv (Real.pi / 3 - gamma) 1)
    (hydroRotParam J0_inv (Real.pi / 3 - gamma) 2)
    (hydroRotParam J0_inv (Real.pi / 3 - gamma) 3)
    (Real.pi / 3 - gamma) (-kappa)
  let H2R := prmHamiltonian1pReal twoI twoJ
    (hydroRotParam J0_inv gamma 1)
    (hydroRotParam J0_inv gamma 2)
    (hydroRotParam J0_inv gamma 3)
    gamma kappa
  have hU := hodge_duality_unitary_prm1p twoI twoJ UI UJ hUI1 hUI2 hUJ1 hUJ2
    hI1 hI2 hI3 hJ1 hJ2 hJ3 J0_inv gamma kappa
  let U := UI ⊗ₖ UJ
  have hU1 : U * Uᴴ = 1 := hU.1.1
  have hconjC : U * complexOfReal (lam • 1 - H1R) * Uᴴ = complexOfReal (lam • 1 - H2R) := by
    rw [complexOfReal_sub, complexOfReal_smul, complexOfReal_one,
      complexOfReal_prmHamiltonian1pReal, complexOfReal_sub, complexOfReal_smul,
      complexOfReal_one, complexOfReal_prmHamiltonian1pReal, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1, hU.2.1]
  have hdetC : Matrix.det (complexOfReal (lam • 1 - H1R)) =
      Matrix.det (complexOfReal (lam • 1 - H2R)) := by
    calc
      Matrix.det (complexOfReal (lam • 1 - H1R))
          = (Matrix.det U * Matrix.det (complexOfReal (lam • 1 - H1R))) * Matrix.det (Uᴴ) := by
            have hdetU : Matrix.det U * Matrix.det (Uᴴ) = 1 := by
              rw [← Matrix.det_mul, hU1, Matrix.det_one]
            calc
              Matrix.det (complexOfReal (lam • 1 - H1R))
                  = 1 * Matrix.det (complexOfReal (lam • 1 - H1R)) := by ring
              _ = (Matrix.det U * Matrix.det (Uᴴ)) *
                    Matrix.det (complexOfReal (lam • 1 - H1R)) := by rw [hdetU]
              _ = (Matrix.det U * Matrix.det (complexOfReal (lam • 1 - H1R))) *
                    Matrix.det (Uᴴ) := by ring
      _ = Matrix.det (U * complexOfReal (lam • 1 - H1R) * Uᴴ) := by
            rw [← Matrix.det_mul, ← Matrix.det_mul]
      _ = Matrix.det (complexOfReal (lam • 1 - H2R)) := by rw [hconjC]
  have hmap : ∀ M : Matrix (Fin (twoI + 1) × Fin (twoJ + 1))
      (Fin (twoI + 1) × Fin (twoJ + 1)) ℝ,
      Matrix.det (complexOfReal M) = Complex.ofReal (Matrix.det M) := fun M =>
    (Complex.ofRealHom.map_det M).symm
  rw [hmap, hmap] at hdetC
  exact Complex.ofReal_inj.mp hdetC

/-! #### Concrete Unitary Axis `2 ↔ 3` Swap Realizations (`s = 0, 1/2, 1`) -/

/-- Concrete unitary `2 ↔ 3` rotor swap for `I = 1/2` (`twoI = 1`): `U = (1/√2) !![1, i; i, 1]`. -/
def rotorSwapHalf : SpinMatC 1 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), Complex.I; Complex.I, (1 : ℂ)]

/-- Concrete unitary `2 ↔ 3` particle swap for `j = 1/2` (`twoJ = 1`): `U = (1/√2) !![1, -i; -i, 1]`. -/
def particleSwapHalf : SpinMatC 1 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), -Complex.I; -Complex.I, (1 : ℂ)]

/-- Concrete unitary `2 ↔ 3` rotor swap for `I = 1` (`twoI = 2`). -/
def rotorSwapOne : SpinMatC 2 :=
  !![((1 / 2 : ℝ) : ℂ), Complex.I / (Real.sqrt 2 : ℂ), -((1 / 2 : ℝ) : ℂ);
     Complex.I / (Real.sqrt 2 : ℂ), 0, Complex.I / (Real.sqrt 2 : ℂ);
     -((1 / 2 : ℝ) : ℂ), Complex.I / (Real.sqrt 2 : ℂ), ((1 / 2 : ℝ) : ℂ)]

/-- Concrete unitary `2 ↔ 3` particle swap for `j = 1` (`twoJ = 2`). -/
def particleSwapOne : SpinMatC 2 :=
  !![((1 / 2 : ℝ) : ℂ), -Complex.I / (Real.sqrt 2 : ℂ), -((1 / 2 : ℝ) : ℂ);
     -Complex.I / (Real.sqrt 2 : ℂ), 0, -Complex.I / (Real.sqrt 2 : ℂ);
     -((1 / 2 : ℝ) : ℂ), -Complex.I / (Real.sqrt 2 : ℂ), ((1 / 2 : ℝ) : ℂ)]

theorem rotorSwapHalf_unitary_and_swap :
    (rotorSwapHalf * rotorSwapHalfᴴ = 1 ∧ rotorSwapHalfᴴ * rotorSwapHalf = 1) ∧
    rotorSwapHalf * complexOfReal (realSpinX 1) * rotorSwapHalfᴴ = complexOfReal (realSpinX 1) ∧
    rotorSwapHalf * rotorIy (realSpinYIm 1) * rotorSwapHalfᴴ = complexOfReal (realSpinZ 1) ∧
    rotorSwapHalf * complexOfReal (realSpinZ 1) * rotorSwapHalfᴴ = -rotorIy (realSpinYIm 1) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotorSwapHalf, rotorIy, realSpinX, realSpinYIm, realSpinZ, realSpinPlus,
        realSpinMinus, spinPlusCoeff, spinM, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.conjTranspose_apply, Function.swap, Matrix.vecMul, dotProduct] <;>
      field_simp [hs0] <;>
      ring_nf <;>
      norm_num [Complex.I_sq, hsq]

theorem particleSwapHalf_unitary_and_swap :
    (particleSwapHalf * particleSwapHalfᴴ = 1 ∧ particleSwapHalfᴴ * particleSwapHalf = 1) ∧
    particleSwapHalf * complexOfReal (realSpinX 1) * particleSwapHalfᴴ =
      complexOfReal (realSpinX 1) ∧
    particleSwapHalf * particleJy (realSpinYIm 1) * particleSwapHalfᴴ =
      complexOfReal (realSpinZ 1) ∧
    particleSwapHalf * complexOfReal (realSpinZ 1) * particleSwapHalfᴴ =
      -particleJy (realSpinYIm 1) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [particleSwapHalf, particleJy, realSpinX, realSpinYIm, realSpinZ, realSpinPlus,
        realSpinMinus, spinPlusCoeff, spinM, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.conjTranspose_apply, Function.swap, Matrix.vecMul, dotProduct] <;>
      field_simp [hs0] <;>
      ring_nf <;>
      norm_num [Complex.I_sq, hsq]

private lemma rotorSwapOne_conjTranspose :
    rotorSwapOneᴴ =
      !![((1 / 2 : ℝ) : ℂ), -Complex.I / (Real.sqrt 2 : ℂ), -((1 / 2 : ℝ) : ℂ);
         -Complex.I / (Real.sqrt 2 : ℂ), 0, -Complex.I / (Real.sqrt 2 : ℂ);
         -((1 / 2 : ℝ) : ℂ), -Complex.I / (Real.sqrt 2 : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotorSwapOne, Matrix.conjTranspose_apply]

private lemma particleSwapOne_conjTranspose :
    particleSwapOneᴴ =
      !![((1 / 2 : ℝ) : ℂ), Complex.I / (Real.sqrt 2 : ℂ), -((1 / 2 : ℝ) : ℂ);
         Complex.I / (Real.sqrt 2 : ℂ), 0, Complex.I / (Real.sqrt 2 : ℂ);
         -((1 / 2 : ℝ) : ℂ), Complex.I / (Real.sqrt 2 : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [particleSwapOne, Matrix.conjTranspose_apply]

theorem rotorSwapOne_unitary_and_swap :
    (rotorSwapOne * rotorSwapOneᴴ = 1 ∧ rotorSwapOneᴴ * rotorSwapOne = 1) ∧
    rotorSwapOne * complexOfReal (realSpinX 2) * rotorSwapOneᴴ = complexOfReal (realSpinX 2) ∧
    rotorSwapOne * rotorIy (realSpinYIm 2) * rotorSwapOneᴴ = complexOfReal (realSpinZ 2) ∧
    rotorSwapOne * complexOfReal (realSpinZ 2) * rotorSwapOneᴴ = -rotorIy (realSpinYIm 2) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, hsq]
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    rw [rotorSwapOne_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotorSwapOne, rotorIy, realSpinX, realSpinYIm, realSpinZ, realSpinPlus,
        realSpinMinus, spinPlusCoeff, spinM, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
        complexOfReal_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
      push_cast <;>
      try norm_num <;>
      try field_simp [hs0] <;>
      try ring_nf <;>
      try norm_num [Complex.I_sq, hsq, hsq3]

theorem particleSwapOne_unitary_and_swap :
    (particleSwapOne * particleSwapOneᴴ = 1 ∧ particleSwapOneᴴ * particleSwapOne = 1) ∧
    particleSwapOne * complexOfReal (realSpinX 2) * particleSwapOneᴴ =
      complexOfReal (realSpinX 2) ∧
    particleSwapOne * particleJy (realSpinYIm 2) * particleSwapOneᴴ =
      complexOfReal (realSpinZ 2) ∧
    particleSwapOne * complexOfReal (realSpinZ 2) * particleSwapOneᴴ =
      -particleJy (realSpinYIm 2) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, hsq]
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals
    rw [particleSwapOne_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [particleSwapOne, particleJy, realSpinX, realSpinYIm, realSpinZ, realSpinPlus,
        realSpinMinus, spinPlusCoeff, spinM, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply,
        complexOfReal_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;>
      push_cast <;>
      try norm_num <;>
      try field_simp [hs0] <;>
      try ring_nf <;>
      try norm_num [Complex.I_sq, hsq, hsq3]

/-- Concrete Hodge `-1 ↔ +1` real isospectrality witness for `(I = 1, j = 1/2)`. -/
theorem hodge_duality_real_isospectral_I1_jHalf (J0_inv gamma kappa lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) -
      prmHamiltonian1pReal 2 1
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 1)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 2)
        (hydroRotParam J0_inv (Real.pi / 3 - gamma) 3)
        (Real.pi / 3 - gamma) (-kappa)) =
    Matrix.det (lam • (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) -
      prmHamiltonian1pReal 2 1
        (hydroRotParam J0_inv gamma 1)
        (hydroRotParam J0_inv gamma 2)
        (hydroRotParam J0_inv gamma 3)
        gamma kappa) :=
  hodge_duality_real_isospectral 2 1 rotorSwapOne particleSwapHalf
    rotorSwapOne_unitary_and_swap.1.1 rotorSwapOne_unitary_and_swap.1.2
    particleSwapHalf_unitary_and_swap.1.1 particleSwapHalf_unitary_and_swap.1.2
    rotorSwapOne_unitary_and_swap.2.1 rotorSwapOne_unitary_and_swap.2.2.1
    rotorSwapOne_unitary_and_swap.2.2.2
    particleSwapHalf_unitary_and_swap.2.1 particleSwapHalf_unitary_and_swap.2.2.1
    particleSwapHalf_unitary_and_swap.2.2.2 J0_inv gamma kappa lam

/-! ### 6. Trap T16 Explicit Non-Commutativity Witnesses (Real & Complex Carriers) -/

/-- Trap T16 witness on `Matrix (Fin 3) (Fin 3) ℝ` (`axis23Swap3` non-commutativity). -/
theorem axis23Swap3_diagonal_noncomm :
    axis23Swap3 * diag123 ≠ diag123 * axis23Swap3 := by
  intro h
  have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) h
  simp [axis23Swap3, diag123, Matrix.mul_apply, Matrix.diagonal_apply] at h12

/-- Trap T16 witness on `SpinMatR 1 = Matrix (Fin 2) (Fin 2) ℝ`: `[J₁, J₃] ≠ 0`. -/
theorem realSpinX_realSpinZ_noncomm_twoS1 :
    realSpinX 1 * realSpinZ 1 - realSpinZ 1 * realSpinX 1 ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : SpinMatR 1 => M 0 1) h
  simp [realSpinX, realSpinZ, realSpinPlus, realSpinMinus, spinPlusCoeff, spinM,
    Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Trap T16 witness on `SpinMatC 1 = Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem complexSpinX_complexSpinZ_noncomm_twoS1 :
    complexOfReal (realSpinX 1) * complexOfReal (realSpinZ 1) -
      complexOfReal (realSpinZ 1) * complexOfReal (realSpinX 1) ≠ 0 := by
  intro h
  apply realSpinX_realSpinZ_noncomm_twoS1
  apply complexOfReal_inj
  simpa [complexOfReal_mul, complexOfReal_sub] using h

/-- Trap T16 witness on `SpinMatR 2 = Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem realSpinX_realSpinZ_noncomm_twoS2 :
    realSpinX 2 * realSpinZ 2 - realSpinZ 2 * realSpinX 2 ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : SpinMatR 2 => M 0 1) h
  simp [realSpinX, realSpinZ, realSpinPlus, realSpinMinus, spinPlusCoeff, spinM,
    Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Trap T16 witness on `SpinMatC 2 = Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem complexSpinX_complexSpinZ_noncomm_twoS2 :
    complexOfReal (realSpinX 2) * complexOfReal (realSpinZ 2) -
      complexOfReal (realSpinZ 2) * complexOfReal (realSpinX 2) ≠ 0 := by
  intro h
  apply realSpinX_realSpinZ_noncomm_twoS2
  apply complexOfReal_inj
  simpa [complexOfReal_mul, complexOfReal_sub] using h

/-- Trap T16 witness on coupled `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ`. -/
theorem coupled1p_real_noncomm :
    (realSpinX 1 ⊗ₖ (1 : SpinMatR 1)) * (realSpinZ 1 ⊗ₖ (1 : SpinMatR 1)) -
      (realSpinZ 1 ⊗ₖ (1 : SpinMatR 1)) * (realSpinX 1 ⊗ₖ (1 : SpinMatR 1)) ≠ 0 := by
  intro h
  apply realSpinX_realSpinZ_noncomm_twoS1
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ => M (i, 0) (j, 0)) h
  simpa [← mul_kronecker_mul, Matrix.mul_one, kronecker_apply] using hij

/-- Trap T16 witness on coupled `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ`. -/
theorem coupled1p_complex_noncomm :
    complexOfReal (realSpinX 1 ⊗ₖ (1 : SpinMatR 1)) *
        complexOfReal (realSpinZ 1 ⊗ₖ (1 : SpinMatR 1)) -
      complexOfReal (realSpinZ 1 ⊗ₖ (1 : SpinMatR 1)) *
        complexOfReal (realSpinX 1 ⊗ₖ (1 : SpinMatR 1)) ≠ 0 := by
  intro h
  apply coupled1p_real_noncomm
  apply complexOfReal_inj
  simpa [complexOfReal_mul, complexOfReal_sub] using h

/-- Trap T16 witness on `Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℝ`. -/
theorem coupled2p_real_noncomm :
    (realSpinX 1 ⊗ₖ ((1 : SpinMatR 1) ⊗ₖ (1 : SpinMatR 1))) *
        (realSpinZ 1 ⊗ₖ ((1 : SpinMatR 1) ⊗ₖ (1 : SpinMatR 1))) -
      (realSpinZ 1 ⊗ₖ ((1 : SpinMatR 1) ⊗ₖ (1 : SpinMatR 1))) *
        (realSpinX 1 ⊗ₖ ((1 : SpinMatR 1) ⊗ₖ (1 : SpinMatR 1))) ≠ 0 := by
  intro h
  apply realSpinX_realSpinZ_noncomm_twoS1
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2 × (Fin 2 × Fin 2))
      (Fin 2 × (Fin 2 × Fin 2)) ℝ => M (i, (0, 0)) (j, (0, 0))) h
  simpa [← mul_kronecker_mul, Matrix.mul_one, kronecker_apply] using hij

/-! ### 7. ¹³⁴Pr (`πh₁₁/₂ ⊗ νh₁₁/₂⁻¹`, `N_v = 144`) Specialization & Exact `D₂` Dimension Reduction -/

/-- Negating the Nilsson coupling `κ ↦ -κ` (particle vs. hole) negates `nilssonPotentialReal`. -/
theorem nilssonPotentialReal_neg_kappa (twoJ : ℕ) (gamma kappa : ℝ) :
    nilssonPotentialReal twoJ gamma (-kappa) = -nilssonPotentialReal twoJ gamma kappa := by
  unfold nilssonPotentialReal
  rw [neg_smul]

/-- Exact ¹³⁴Pr valence space dimension `N_v = (2 j_p + 1)(2 j_n + 1) = 12 × 12 = 144`. -/
theorem pr134_valence_dim : Fintype.card (Fin (11 + 1) × Fin (11 + 1)) = 144 := by
  simp [Fintype.card_prod]

/-- Exact ¹³⁴Pr total coupled basis dimension `(2I + 1) × 144` at integer spin `I`. -/
theorem pr134_total_dim (I : ℕ) :
    Fintype.card (Fin (2 * I + 1) × (Fin (11 + 1) × Fin (11 + 1))) = (2 * I + 1) * 144 := by
  simp [Fintype.card_prod]

/-- ¹³⁴Pr (`πh₁₁/₂ ⊗ νh₁₁/₂⁻¹`) valence Hamiltonian with opposite-sign particle–hole Nilsson `±κ`. -/
def pr134Valence2pReal (gamma kappa v_pn : ℝ) :
    Matrix (Fin (11 + 1) × Fin (11 + 1)) (Fin (11 + 1) × Fin (11 + 1)) ℝ :=
  valence2pReal 11 11 gamma kappa (-kappa) v_pn

theorem pr134_valence_particle_hole_form (gamma kappa v_pn : ℝ) :
    pr134Valence2pReal gamma kappa v_pn =
      nilssonPotentialReal 11 gamma kappa ⊗ₖ (1 : SpinMatR 11) -
        (1 : SpinMatR 11) ⊗ₖ nilssonPotentialReal 11 gamma kappa +
        v_pn • j1DotJ2Real 11 11 := by
  unfold pr134Valence2pReal valence2pReal
  rw [nilssonPotentialReal_neg_kappa, kronecker_neg, ← sub_eq_add_neg]

theorem pr134Valence2pReal_transpose (gamma kappa v_pn : ℝ) :
    (pr134Valence2pReal gamma kappa v_pn)ᵀ = pr134Valence2pReal gamma kappa v_pn :=
  valence2pReal_transpose 11 11 gamma kappa (-kappa) v_pn

/-- ¹³⁴Pr (`πh₁₁/₂ ⊗ νh₁₁/₂⁻¹`) real-symmetric triaxial PRM Hamiltonian at integer spin `I`. -/
def pr134Hamiltonian2pReal (I : ℕ) (A1 A2 A3 gamma kappa v_pn : ℝ) :
    Matrix (Fin (2 * I + 1) × (Fin (11 + 1) × Fin (11 + 1)))
      (Fin (2 * I + 1) × (Fin (11 + 1) × Fin (11 + 1))) ℝ :=
  prmHamiltonian2pReal (2 * I) 11 11 A1 A2 A3 gamma kappa (-kappa) v_pn

theorem pr134Hamiltonian2pReal_transpose (I : ℕ) (A1 A2 A3 gamma kappa v_pn : ℝ) :
    (pr134Hamiltonian2pReal I A1 A2 A3 gamma kappa v_pn)ᵀ =
      pr134Hamiltonian2pReal I A1 A2 A3 gamma kappa v_pn :=
  prmHamiltonian2pReal_transpose (2 * I) 11 11 A1 A2 A3 gamma kappa (-kappa) v_pn

/-- For ¹³⁴Pr (`j_p = j_n = 11/2`, `j_p + j_n = 11` odd), the `R₁(π)` sign factor is
`(-1)^(I - 11) = -(-1)^I` for every integer spin `I : ℕ`. -/
theorem pr134_r1_phase (I : ℕ) :
    ((-1 : ℝ) ^ (((2 * I : ℤ) - 11 - 11) / 2)) = -((-1 : ℝ) ^ I) := by
  have hexp : ((2 * I : ℤ) - 11 - 11) / 2 = (I : ℤ) - 11 := by omega
  rw [hexp, zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
  have h11 : (-1 : ℝ) ^ (11 : ℤ) = -1 := by norm_num
  rw [h11]
  ring

/-- Exact ¹³⁴Pr `R₁(π) = -(-1)^I P_flip` operator identity at integer spin `I`. -/
theorem pr134_prmR1Pi2p_eq (I : ℕ) :
    prmR1Pi2p (2 * I) 11 11 =
      (-((-1 : ℝ) ^ I)) • (realSpinFlip (2 * I) ⊗ₖ (realSpinFlip 11 ⊗ₖ realSpinFlip 11)) := by
  unfold prmR1Pi2p
  congr 1
  simpa using pr134_r1_phase I

theorem pr134_prmR1Pi2p_comm_prmR3Pi2p (I : ℕ) :
    prmR1Pi2p (2 * I) 11 11 * prmR3Pi2p (2 * I) 11 11 =
      prmR3Pi2p (2 * I) 11 11 * prmR1Pi2p (2 * I) 11 11 :=
  prmR1Pi2p_comm_prmR3Pi2p (2 * I) 11 11 (by omega)

theorem pr134_prmD2Projector2p_transpose (I : ℕ) :
    (prmD2Projector2p (2 * I) 11 11)ᵀ = prmD2Projector2p (2 * I) 11 11 :=
  prmD2Projector2p_transpose (2 * I) 11 11 (by omega)

theorem pr134_prmD2Projector2p_idempotent (I : ℕ) :
    prmD2Projector2p (2 * I) 11 11 * prmD2Projector2p (2 * I) 11 11 =
      prmD2Projector2p (2 * I) 11 11 :=
  prmD2Projector2p_idempotent (2 * I) 11 11 (by omega)

theorem pr134_prmD2Projector2p_comm (I : ℕ) (A1 A2 A3 gamma kappa v_pn : ℝ) :
    prmD2Projector2p (2 * I) 11 11 * pr134Hamiltonian2pReal I A1 A2 A3 gamma kappa v_pn =
      pr134Hamiltonian2pReal I A1 A2 A3 gamma kappa v_pn * prmD2Projector2p (2 * I) 11 11 :=
  prmD2Projector2p_comm_prmHamiltonian2pReal (2 * I) 11 11 A1 A2 A3 gamma kappa (-kappa) v_pn

/-- For any half-integer spin (`twoS % 2 = 1`), `flipIdx` has no fixed points. -/
theorem flipIdx_ne_self_of_odd {twoS : ℕ} (hodd : twoS % 2 = 1) (i : Fin (twoS + 1)) :
    flipIdx twoS i ≠ i := by
  intro h
  have hv : twoS - i.val = i.val := by
    have hval := congrArg Fin.val h
    simpa [flipIdx_val] using hval
  have heven : twoS % 2 = 0 := by
    have h2 : twoS = 2 * i.val := by omega
    rw [h2, Nat.mul_mod_right]
  rw [hodd] at heven
  exact one_ne_zero heven

/-- For any half-integer spin (`twoS % 2 = 1`), `realSpinFlip twoS` is trace-free. -/
theorem realSpinFlip_trace_of_odd {twoS : ℕ} (hodd : twoS % 2 = 1) :
    Matrix.trace (realSpinFlip twoS) = 0 := by
  unfold Matrix.trace Matrix.diag realSpinFlip
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.of_apply]
  split_ifs with h
  · exact absurd h (flipIdx_ne_self_of_odd hodd i).symm
  · rfl

private def adjSwap (twoS : ℕ) (hodd : twoS % 2 = 1) (i : Fin (twoS + 1)) : Fin (twoS + 1) :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

private lemma adjSwap_involutive (twoS : ℕ) (hodd : twoS % 2 = 1) (i : Fin (twoS + 1)) :
    adjSwap twoS hodd (adjSwap twoS hodd i) = i := by
  unfold adjSwap
  by_cases h : i.val % 2 = 0
  · have h1 : ¬ ((i.val + 1) % 2 = 0) := by omega
    simp only [h, ↓reduceDIte, h1]
    ext; simp
  · have h1 : (i.val - 1) % 2 = 0 := by omega
    simp only [h, ↓reduceDIte, h1]
    ext; simp; omega

private lemma r3Sign2p_adjSwap_last (twoI twoJ1 twoJ2 : ℕ) (hodd : twoJ2 % 2 = 1)
    (p : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) :
    r3Sign2p twoI twoJ1 twoJ2 (p.1, (p.2.1, adjSwap twoJ2 hodd p.2.2)) =
      -r3Sign2p twoI twoJ1 twoJ2 p := by
  unfold r3Sign2p
  refine sign_shift_one ?_
  unfold kMinusOmega2p adjSwap
  by_cases h : p.2.2.val % 2 = 0
  · simp only [h, ↓reduceDIte]
    right
    push_cast
    omega
  · simp only [h, ↓reduceDIte]
    left
    have hpos : 1 ≤ p.2.2.val := by omega
    rw [Nat.cast_sub hpos]
    push_cast
    omega

private lemma r3Sign2p_sum_zero (twoI twoJ1 twoJ2 : ℕ) (hodd : twoJ2 % 2 = 1) :
    ∑ p : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)),
      r3Sign2p twoI twoJ1 twoJ2 p = 0 := by
  let e : Equiv.Perm (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) :=
    { toFun := fun p => (p.1, (p.2.1, adjSwap twoJ2 hodd p.2.2))
      invFun := fun p => (p.1, (p.2.1, adjSwap twoJ2 hodd p.2.2))
      left_inv := fun p => Prod.ext rfl (Prod.ext rfl (adjSwap_involutive twoJ2 hodd p.2.2))
      right_inv := fun p => Prod.ext rfl (Prod.ext rfl (adjSwap_involutive twoJ2 hodd p.2.2)) }
  have h1 : (∑ p, r3Sign2p twoI twoJ1 twoJ2 (e p)) = ∑ p, r3Sign2p twoI twoJ1 twoJ2 p :=
    Equiv.sum_comp e (r3Sign2p twoI twoJ1 twoJ2)
  have h2 : (∑ p, r3Sign2p twoI twoJ1 twoJ2 (e p)) =
      -(∑ p, r3Sign2p twoI twoJ1 twoJ2 p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => r3Sign2p_adjSwap_last twoI twoJ1 twoJ2 hodd p
  have hneg : (∑ p, r3Sign2p twoI twoJ1 twoJ2 p) = -(∑ p, r3Sign2p twoI twoJ1 twoJ2 p) :=
    h1.symm.trans h2
  exact eq_zero_of_neg_eq hneg.symm

/-- Exact `R₃(π) = +1` basis count when `twoJ2` is odd: half of all `(2I+1)(2j₁+1)(2j₂+1)` states. -/
theorem prmR3Pi2p_plus_card_of_odd (twoI twoJ1 twoJ2 : ℕ) (hodd : twoJ2 % 2 = 1) :
    2 * ((Finset.univ : Finset (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1)))).filter
      (fun p => r3Sign2p twoI twoJ1 twoJ2 p = 1)).card =
      (twoI + 1) * ((twoJ1 + 1) * (twoJ2 + 1)) := by
  let S := (Finset.univ : Finset (Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))))
  let Sp := S.filter (fun p => r3Sign2p twoI twoJ1 twoJ2 p = 1)
  let Sm := S.filter (fun p => r3Sign2p twoI twoJ1 twoJ2 p = -1)
  have hsum : (Sp.card : ℝ) - (Sm.card : ℝ) = 0 := by
    have hz := r3Sign2p_sum_zero twoI twoJ1 twoJ2 hodd
    have hpart : ∀ p, r3Sign2p twoI twoJ1 twoJ2 p = 1 ∨ r3Sign2p twoI twoJ1 twoJ2 p = -1 := by
      intro p
      unfold r3Sign2p
      split_ifs <;> simp
    have hsplit : (∑ p ∈ S, r3Sign2p twoI twoJ1 twoJ2 p) =
        ∑ p ∈ S, ((if r3Sign2p twoI twoJ1 twoJ2 p = 1 then (1 : ℝ) else 0) -
          (if r3Sign2p twoI twoJ1 twoJ2 p = -1 then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases hpart p with hp | hm
      · rw [hp]; norm_num
      · rw [hm]; norm_num
    rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at hz
    simpa [Sp, Sm, Finset.sum_const, nsmul_eq_mul] using hz
  have hcard_eq : Sp.card = Sm.card := by
    have hsub : (Sp.card : ℝ) = (Sm.card : ℝ) := sub_eq_zero.mp hsum
    exact_mod_cast hsub
  have hdisj : Disjoint Sp Sm := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    linarith
  have hunion : Sp ∪ Sm = S := by
    ext p
    simp only [Sp, Sm, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      unfold r3Sign2p
      split_ifs <;> simp
  have htot : Sp.card + Sm.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hScard : S.card = (twoI + 1) * ((twoJ1 + 1) * (twoJ2 + 1)) := by
    simp [S, Fintype.card_prod]
  change 2 * Sp.card = (twoI + 1) * ((twoJ1 + 1) * (twoJ2 + 1))
  omega

/-- For ¹³⁴Pr, `R₃(π) = +1` keeps exactly `(2I + 1) * 72` states (exact half of `(2I + 1) * 144`). -/
theorem pr134_r3_plus_card (I : ℕ) :
    ((Finset.univ : Finset (Fin (2 * I + 1) × (Fin (11 + 1) × Fin (11 + 1)))).filter
      (fun p => r3Sign2p (2 * I) 11 11 p = 1)).card = (2 * I + 1) * 72 := by
  have h := prmR3Pi2p_plus_card_of_odd (2 * I) 11 11 (by norm_num)
  omega

/-- No basis state in `Fin (2I + 1) × (Fin 12 × Fin 12)` is fixed by the full `P_flip` involution,
so `R₁(π)` pairs every `R₃(π) = +1` state into a distinct doublet (`72 → 36` per `K`). -/
theorem pr134_r1_no_fixed_points (I : ℕ)
    (p : Fin (2 * I + 1) × (Fin (11 + 1) × Fin (11 + 1))) :
    (flipIdx (2 * I) p.1, (flipIdx 11 p.2.1, flipIdx 11 p.2.2)) ≠ p := by
  intro h
  have h1 := congrArg (fun q => q.2.1) h
  exact flipIdx_ne_self_of_odd (by norm_num : 11 % 2 = 1) p.2.1 h1

/-- Exact trace of `prmR3Pi2p` vanishes when `twoJ2` is odd. -/
theorem prmR3Pi2p_trace_of_odd (twoI twoJ1 twoJ2 : ℕ) (hodd : twoJ2 % 2 = 1) :
    Matrix.trace (prmR3Pi2p twoI twoJ1 twoJ2) = 0 := by
  unfold Matrix.trace Matrix.diag prmR3Pi2p
  simpa using r3Sign2p_sum_zero twoI twoJ1 twoJ2 hodd

/-- Exact traces of `prmR1Pi2p` and `prmR3Pi2p * prmR1Pi2p` vanish whenever `twoJ1` is odd. -/
theorem prmR1Pi2p_diag_zero_of_odd (twoI twoJ1 twoJ2 : ℕ) (hodd : twoJ1 % 2 = 1)
    (p : Fin (twoI + 1) × (Fin (twoJ1 + 1) × Fin (twoJ2 + 1))) :
    prmR1Pi2p twoI twoJ1 twoJ2 p p = 0 := by
  rcases p with ⟨p1, p21, p22⟩
  unfold prmR1Pi2p realSpinFlip
  simp only [Matrix.smul_apply, smul_eq_mul, kronecker_apply, Matrix.of_apply,
    (flipIdx_ne_self_of_odd hodd p21).symm, ↓reduceIte, mul_zero, zero_mul]

theorem prmR1Pi2p_trace_of_odd (twoI twoJ1 twoJ2 : ℕ) (hodd : twoJ1 % 2 = 1) :
    Matrix.trace (prmR1Pi2p twoI twoJ1 twoJ2) = 0 := by
  unfold Matrix.trace Matrix.diag
  exact Finset.sum_eq_zero fun p _ => prmR1Pi2p_diag_zero_of_odd twoI twoJ1 twoJ2 hodd p

theorem prmR3Pi2p_mul_prmR1Pi2p_trace_of_odd (twoI twoJ1 twoJ2 : ℕ) (hodd : twoJ1 % 2 = 1) :
    Matrix.trace (prmR3Pi2p twoI twoJ1 twoJ2 * prmR1Pi2p twoI twoJ1 twoJ2) = 0 := by
  unfold Matrix.trace Matrix.diag prmR3Pi2p
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.diagonal_mul, prmR1Pi2p_diag_zero_of_odd twoI twoJ1 twoJ2 hodd p, mul_zero]

/-- Exact `D₂` subspace dimension (`trace P_{D₂}`) for any `k = 2` PRM with `twoJ1, twoJ2` odd. -/
theorem prmD2Projector2p_trace_of_odd (twoI twoJ1 twoJ2 : ℕ)
    (hodd1 : twoJ1 % 2 = 1) (hodd2 : twoJ2 % 2 = 1) :
    Matrix.trace (prmD2Projector2p twoI twoJ1 twoJ2) =
      (((twoI + 1) * ((twoJ1 + 1) * (twoJ2 + 1)) : ℕ) : ℝ) / 4 := by
  unfold prmD2Projector2p
  have hexp : (1 + prmR3Pi2p twoI twoJ1 twoJ2) * (1 + prmR1Pi2p twoI twoJ1 twoJ2) =
      1 + prmR3Pi2p twoI twoJ1 twoJ2 + prmR1Pi2p twoI twoJ1 twoJ2 +
        prmR3Pi2p twoI twoJ1 twoJ2 * prmR1Pi2p twoI twoJ1 twoJ2 := by
    noncomm_ring
  rw [hexp, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_one, prmR3Pi2p_trace_of_odd twoI twoJ1 twoJ2 hodd2,
    prmR1Pi2p_trace_of_odd twoI twoJ1 twoJ2 hodd1,
    prmR3Pi2p_mul_prmR1Pi2p_trace_of_odd twoI twoJ1 twoJ2 hodd1]
  simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul, add_zero]
  ring

/-- **¹³⁴Pr Exact `D₂` Signature-Projected Dimension Theorem**:
Full dimension `(2I + 1) × 144` splits under `R₃(π)` into `(2I + 1) × 72` and under `R₁(π)`
into exact `D₂` physical dimension `(2I + 1) × 36` (e.g., `2736 → 1368 → 684` at `I = 9`). -/
theorem pr134_d2_dimension_reduction (I : ℕ) :
    Matrix.trace ((1 / 2 : ℝ) • (1 + prmR3Pi2p (2 * I) 11 11)) = ((2 * I + 1 : ℕ) : ℝ) * 72 ∧
    Matrix.trace (prmD2Projector2p (2 * I) 11 11) = ((2 * I + 1 : ℕ) : ℝ) * 36 ∧
    (2 * I + 1) * 144 = 2 * ((2 * I + 1) * 72) ∧
    (2 * I + 1) * 72 = 2 * ((2 * I + 1) * 36) := by
  refine ⟨?_, ?_, by ring, by ring⟩
  · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      prmR3Pi2p_trace_of_odd (2 * I) 11 11 (by norm_num)]
    simp only [Fintype.card_prod, Fintype.card_fin, smul_eq_mul, add_zero]
    push_cast
    ring
  · rw [prmD2Projector2p_trace_of_odd (2 * I) 11 11 (by norm_num) (by norm_num)]
    push_cast
    ring

end InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge

end noncomputable section
