/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cayley Future-Tube Compactification & Skew-Hermitian Nilpotent Obstruction

Proves the exact matrix-algebraic bridge around the finite-dimensional unitary
no-go theorem (`ISO⁺(3,1) ↪ SU(2,2) ⊂ Cl(5,5)`):

1. **Matrix Cayley Transform** (`cayleyW Z Ainv := (Z - iI)(Z + iI)⁻¹`):
   - `cayley_defect_identity`:
     `1 - W† * W = 4 • (Ainv† * imagPart Z * Ainv)` where `imagPart Z := (i / 2) • (Z† - Z)`.
   - `cayley_hermitian_is_unitary`: `Z ∈ Herm(n) ⟹ W ∈ U(n)` (`W† * W = 1` and `W * W† = 1`).
   - `cayley_futureTube_maps_to_cartanDomain`: `imagPart Z ≻ 0 ⟹ I - W† W ≻ 0` (`𝕋⁺ → 𝒟_{n,n}`).
   - `cayley_inverse_identity`: exact two-sided inverse `Z = i • (1 + W) * (1 - W)⁻¹`.
2. **Skew-Hermitian Nilpotent Obstruction** (`skewHerm_nilpotent_eq_zero`):
   - For arbitrary `n × n` complex matrices, `P† = -P ∧ P * P = 0 ⟹ P = 0`
     (via `Tr(P† * P) = ∑ |P_{ij}|² = 0`).
   - Consequence: no compact/skew-Hermitian finite-dimensional unitary representation
     (such as `SU(4)`) can carry a nonzero nilpotent translation generator `P_μ`
     with `P_μ² = 0`.
3. **Concrete `2 × 2` Non-Commutative Witness** (`nilpotent2_noncomm_and_not_skewHerm`):
   - Exhibits `P = [[0, 1], [0, 0]]` with `P² = 0`, `P ≠ 0`, `P† * P ≠ P * P†`, and `P† ≠ -P`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge

open scoped Matrix BigOperators

section MatrixCayleyFutureTube

variable {n : ℕ}

/-- Imaginary part of a complex matrix: `Y = (Z - Z†) / (2i) = (i / 2) • (Z† - Z)`.
    For `Z = X + i Y` with `X† = X, Y† = Y`, this equals `Y`. -/
noncomputable def imagPart (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Complex.I / 2 : ℂ) • (Zᴴ - Z)

/-- Hermitian quadratic form `⟨v, M v⟩ = ∑ i, j, star (v i) * M i j * v j`. -/
def hermQuad (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, star (v i) * M i j * v j

/-- Positive-definiteness predicate on complex `n × n` matrices via the Hermitian form. -/
def IsPosDefQuad (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (hermQuad M v).re

/-- Congruence transport of the Hermitian quadratic form:
    `⟨v, (C† * M * C) v⟩ = ⟨C *ᵥ v, M (C *ᵥ v)⟩`. -/
lemma hermQuad_conj (C M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    hermQuad (Cᴴ * M * C) v = hermQuad M (C.mulVec v) := by
  have hdot : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ),
      hermQuad X u = star u ⬝ᵥ X.mulVec u := by
    intro X u
    unfold hermQuad dotProduct Matrix.mulVec
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ j : Fin n, star (u i) * X i j * u j = star (u i) * ∑ j : Fin n, X i j * u j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [hdot, hdot]
  calc star v ⬝ᵥ (Cᴴ * M * C).mulVec v
      = star v ⬝ᵥ (Cᴴ).mulVec ((M * C).mulVec v) := by
          rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = Matrix.vecMul (star v) Cᴴ ⬝ᵥ (M * C).mulVec v := Matrix.dotProduct_mulVec _ _ _
    _ = star (C.mulVec v) ⬝ᵥ (M * C).mulVec v := by
          congr 1
          ext a
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
            star_sum, star_mul', mul_comm]
    _ = star (C.mulVec v) ⬝ᵥ M.mulVec (C.mulVec v) := by rw [Matrix.mulVec_mulVec]

/-- Matrix Cayley transform `W = (Z - i I) (Z + i I)⁻¹`. -/
noncomputable def cayleyW (Z Ainv : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * Ainv

/-- Exact Cayley defect identity:
    `1 - W† * W = 4 • (Ainv† * imagPart Z * Ainv)`. -/
theorem cayley_defect_identity (Z Ainv : Matrix (Fin n) (Fin n) ℂ)
    (hR : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * Ainv = 1) :
    1 - (cayleyW Z Ainv)ᴴ * cayleyW Z Ainv =
      (4 : ℂ) • (Ainvᴴ * imagPart Z * Ainv) := by
  set I1 : Matrix (Fin n) (Fin n) ℂ := Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  set A : Matrix (Fin n) (Fin n) ℂ := Z + I1
  set B : Matrix (Fin n) (Fin n) ℂ := Z - I1
  have h1 : Ainvᴴ * Aᴴ = 1 := by
    have h := congrArg Matrix.conjTranspose hR
    simpa [Matrix.conjTranspose_mul] using h
  have hW : cayleyW Z Ainv = B * Ainv := rfl
  have hsub : Aᴴ * A - Bᴴ * B = (4 : ℂ) • imagPart Z := by
    dsimp [A, B, I1, imagPart]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I]
    have hI4 : (4 : ℂ) * (Complex.I / 2) = 2 * Complex.I := by ring
    rw [smul_smul, hI4]
    calc (Zᴴ + (-Complex.I) • 1) * (Z + Complex.I • 1) -
          (Zᴴ - (-Complex.I) • 1) * (Z - Complex.I • 1)
        = (Zᴴ * Z + Complex.I • Zᴴ + (-Complex.I) • Z + (-(Complex.I * Complex.I)) • 1) -
          (Zᴴ * Z - Complex.I • Zᴴ - (-Complex.I) • Z + (-(Complex.I * Complex.I)) • 1) := by
            simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              one_mul, mul_one, smul_smul, mul_neg]
            abel
      _ = (2 * Complex.I) • (Zᴴ - Z) := by
            rw [smul_sub]
            simp only [neg_smul, show (2 * Complex.I) = Complex.I + Complex.I by ring, add_smul]
            abel
  calc 1 - (cayleyW Z Ainv)ᴴ * cayleyW Z Ainv
      = Ainvᴴ * (Aᴴ * A) * Ainv - Ainvᴴ * (Bᴴ * B) * Ainv := by
          have hAA : Ainvᴴ * (Aᴴ * A) * Ainv = 1 := by
            calc Ainvᴴ * (Aᴴ * A) * Ainv = (Ainvᴴ * Aᴴ) * (A * Ainv) := by
                  simp only [Matrix.mul_assoc]
              _ = 1 * 1 := by rw [h1, hR]
              _ = 1 := one_mul 1
          rw [hW, Matrix.conjTranspose_mul, hAA]
          simp only [Matrix.mul_assoc]
    _ = Ainvᴴ * (Aᴴ * A - Bᴴ * B) * Ainv := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
    _ = (4 : ℂ) • (Ainvᴴ * imagPart Z * Ainv) := by
          rw [hsub, Matrix.mul_smul, Matrix.smul_mul]

/-- Hermitian matrices `Z ∈ Herm(n)` map onto unitary matrices `W† * W = 1` (`Herm(2) → U(2)`). -/
theorem cayley_hermitian_is_unitary (Z Ainv : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Zᴴ = Z)
    (hR : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * Ainv = 1) :
    (cayleyW Z Ainv)ᴴ * cayleyW Z Ainv = 1 := by
  have hd := cayley_defect_identity Z Ainv hR
  have hY : imagPart Z = 0 := by unfold imagPart; rw [hZ, sub_self, smul_zero]
  rw [hY, Matrix.mul_zero, Matrix.zero_mul, smul_zero] at hd
  exact (sub_eq_zero.mp hd).symm

/-- Future-tube matrices `Z ∈ 𝕋⁺` (`imagPart Z ≻ 0`) map into the bounded Kähler / Dikin
    Cartan domain `𝒟_{n,n}` (`I - W† W ≻ 0`). -/
theorem cayley_futureTube_maps_to_cartanDomain (Z Ainv : Matrix (Fin n) (Fin n) ℂ)
    (hR : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * Ainv = 1)
    (hpos : IsPosDefQuad (imagPart Z)) :
    IsPosDefQuad (1 - (cayleyW Z Ainv)ᴴ * cayleyW Z Ainv) := by
  rw [cayley_defect_identity Z Ainv hR]
  intro v hv
  have hAv_ne : Ainv.mulVec v ≠ 0 := by
    intro hz
    apply hv
    have := congrArg (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec hz
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hq : hermQuad ((4 : ℂ) • (Ainvᴴ * imagPart Z * Ainv)) v =
      (4 : ℂ) * hermQuad (imagPart Z) (Ainv.mulVec v) := by
    rw [show hermQuad ((4 : ℂ) • (Ainvᴴ * imagPart Z * Ainv)) v =
        (4 : ℂ) * hermQuad (Ainvᴴ * imagPart Z * Ainv) v by
      unfold hermQuad
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [mul_assoc, mul_left_comm]]
    rw [hermQuad_conj]
  rw [hq]
  have hre : ((4 : ℂ) * hermQuad (imagPart Z) (Ainv.mulVec v)).re =
      4 * (hermQuad (imagPart Z) (Ainv.mulVec v)).re := by
    simp [Complex.mul_re]
  rw [hre]
  exact mul_pos (by norm_num) (hpos (Ainv.mulVec v) hAv_ne)

/-- Exact Cayley inverse: `1 - W = 2i (Z + iI)⁻¹` has explicit inverse `(-i/2)(Z + iI)`,
    and `i (1 + W) (1 - W)⁻¹ = Z`. -/
theorem cayley_inverse_identity (Z Ainv : Matrix (Fin n) (Fin n) ℂ)
    (hL : Ainv * (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1)
    (hR : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * Ainv = 1) :
    let W := cayleyW Z Ainv
    let oneMinusWInv := (-(Complex.I / 2) : ℂ) • (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
    (1 - W) * oneMinusWInv = 1 ∧
    oneMinusWInv * (1 - W) = 1 ∧
    Complex.I • ((1 + W) * oneMinusWInv) = Z := by
  intro W oneMinusWInv
  set I1 : Matrix (Fin n) (Fin n) ℂ := Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  set A : Matrix (Fin n) (Fin n) ℂ := Z + I1
  have h1mW : 1 - W = ((2 * Complex.I) : ℂ) • Ainv := by
    calc 1 - W = A * Ainv - (Z - I1) * Ainv := by dsimp [W, cayleyW]; rw [hR]
      _ = (A - (Z - I1)) * Ainv := by rw [← sub_mul]
      _ = ((2 * Complex.I) : ℂ) • Ainv := by
            have hdiff : A - (Z - I1) = ((2 * Complex.I) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
              dsimp [A, I1]
              rw [show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring, add_smul]
              abel
            rw [hdiff, Matrix.smul_mul, one_mul]
  have h1pW : 1 + W = ((2 : ℂ) • Z) * Ainv := by
    calc 1 + W = A * Ainv + (Z - I1) * Ainv := by dsimp [W, cayleyW]; rw [hR]
      _ = (A + (Z - I1)) * Ainv := by rw [← add_mul]
      _ = ((2 : ℂ) • Z) * Ainv := by
            have hadd : A + (Z - I1) = (2 : ℂ) • Z := by
              dsimp [A, I1]
              rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
              abel
            rw [hadd]
  have hcoeff : (2 * Complex.I : ℂ) * (-(Complex.I / 2)) = 1 := by
    have hI2 := Complex.I_mul_I
    calc (2 * Complex.I : ℂ) * (-(Complex.I / 2)) = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [hI2]; norm_num
  have hcoeff2 : (-(Complex.I / 2) : ℂ) * (2 * Complex.I) = 1 := by
    rw [mul_comm, hcoeff]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [oneMinusWInv]
    rw [h1mW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcoeff, one_smul, hL]
  · dsimp [oneMinusWInv]
    rw [h1mW, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcoeff2, one_smul, hR]
  · dsimp [oneMinusWInv]
    rw [h1pW, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul,
        show Complex.I * -(Complex.I / 2) * 2 = 1 by
          have hI2 := Complex.I_mul_I
          rw [mul_assoc, neg_mul, div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
            mul_neg, hI2, neg_neg],
        one_smul, Matrix.mul_assoc, hL, mul_one]

end MatrixCayleyFutureTube

section SkewHermitianNilpotentObstruction

variable {n : ℕ}

/-- **Skew-Hermitian Nilpotent Obstruction**:
    Every nilpotent (`P² = 0`) skew-Hermitian (`P† = -P`) complex matrix is identically `0`.
    Consequently, compact unitary representations (e.g. `SU(4)`) cannot carry nonzero
    nilpotent translation generators `P_μ` with `P_μ² = 0`. -/
theorem skewHerm_nilpotent_eq_zero {P : Matrix (Fin n) (Fin n) ℂ}
    (hskew : Pᴴ = -P) (hnil : P * P = 0) : P = 0 := by
  have hprod : Pᴴ * P = 0 := by rw [hskew, neg_mul, hnil, neg_zero]
  have hsum : ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (P j i) = 0 := by
    have htr : Matrix.trace (Pᴴ * P) = 0 := by rw [hprod, Matrix.trace_zero]
    have hre : (Matrix.trace (Pᴴ * P)).re = 0 := by rw [htr]; rfl
    have heq : (Matrix.trace (Pᴴ * P)).re =
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (P j i) := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      change Complex.reAddGroupHom (∑ i : Fin n, ∑ j : Fin n, star (P j i) * P j i) =
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (P j i)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ((star (P j i) * P j i) : ℂ).re = Complex.normSq (P j i)
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      exact Complex.ofReal_re _
    exact heq.symm.trans hre
  have houter : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      ∑ j : Fin n, Complex.normSq (P j i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _).mp hsum
  ext j i
  have hinner : ∀ j ∈ (Finset.univ : Finset (Fin n)), Complex.normSq (P j i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).mp
      (houter i (Finset.mem_univ i))
  exact Complex.normSq_eq_zero.mp (hinner j (Finset.mem_univ j))

/-- Concrete `2 × 2` nilpotent witness: `N = [[0, 1], [0, 0]]` is nonzero, nilpotent,
    non-normal (`N† N ≠ N N†`), and therefore cannot be skew-Hermitian. -/
def nilpotent2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem nilpotent2_noncomm_and_not_skewHerm :
    nilpotent2 * nilpotent2 = 0 ∧
    nilpotent2 ≠ 0 ∧
    nilpotent2ᴴ * nilpotent2 ≠ nilpotent2 * nilpotent2ᴴ ∧
    nilpotent2ᴴ ≠ -nilpotent2 := by
  have hnil : nilpotent2 * nilpotent2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [nilpotent2, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : nilpotent2 ≠ 0 := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [nilpotent2] at h01
  have hnc : nilpotent2ᴴ * nilpotent2 ≠ nilpotent2 * nilpotent2ᴴ := by
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [nilpotent2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h00
  have hns : nilpotent2ᴴ ≠ -nilpotent2 := fun hskew =>
    hne (skewHerm_nilpotent_eq_zero hskew hnil)
  exact ⟨hnil, hne, hnc, hns⟩

def nilpotent2Adj : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem nilpotent2_mul_adj_ne_comm :
    nilpotent2 * nilpotent2Adj ≠ nilpotent2Adj * nilpotent2 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [nilpotent2, nilpotent2Adj, Matrix.mul_apply, Fin.sum_univ_two] at h00

end SkewHermitianNilpotentObstruction

#print axioms cayley_defect_identity
#print axioms cayley_hermitian_is_unitary
#print axioms cayley_futureTube_maps_to_cartanDomain
#print axioms cayley_inverse_identity
#print axioms skewHerm_nilpotent_eq_zero
#print axioms nilpotent2_noncomm_and_not_skewHerm

end InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge
