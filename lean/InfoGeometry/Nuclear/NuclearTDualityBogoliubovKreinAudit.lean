/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.HfbOrthogonalGrassmannian
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Nuclear T-Duality Audit: Bogoliubov Transformations, HFB Grassmannian `SO(2N)/U(N)` & Krein `Z_P`

Critical mathematical audit and exact formalization of Manifestation 1 (Audit Items 3 and 4):
1. **Narain Hyperbolic Metric `η_Narain` vs. Krein Form `Z_P`**:
   - Reuses `InfoGeometry.Physics.HfbOrthogonalGrassmannian.sigmaX` for `η_Narain = [[0, I], [I, 0]]`.
   - Formalizes the orthogonal Hadamard change of basis `H * Z_P * Hᵀ = η_Narain`.
2. **Fermionic & Bosonic Bogoliubov Transformations**:
   - Proves fermionic Bogoliubov matrices `W = [[U, V*], [V, U*]]` are unitary (`Wᴴ * W = 1`,
     `W * Wᴴ = 1`) and preserve `η_Narain` under **bilinear transpose** (`Wᵀ * η_Narain * W = η_Narain`).
   - Exhibits an explicit `n = 2` complex-phase counterexample showing `Wᴴ * η_Narain * W ≠ η_Narain`.
   - Proves `Wᴴ * Z_P * W = Z_P ↔ V = 0` for fermionic Bogoliubov matrices (plus an explicit `n = 1`
     counterexample), contrasting with bosonic Bogoliubov matrices which preserve `Z_P`.
3. **`SO(2N)/U(N)` vs. `O(N, N)` Obstructions**:
   - Proves every HFB generalized density projector `R` (`IsHfbProjector`) is non-invertible for `n ≥ 1`
     (`¬ IsUnit R`, `det R = 0`), while its shifted involution `S_R = 2 R - 1` reverses `η_Narain`
     (`S_Rᵀ * η_Narain * S_R = -η_Narain`).
   - Proves `O(2n) ∩ O(n, n)` equals orthogonal matrices commuting with `η_Narain`, and gives an
     explicit `SO(2)` witness `J₂ ∉ O(1, 1)`.
-/

namespace InfoGeometry.Nuclear.NuclearTDualityBogoliubovKreinAudit

open Matrix
open InfoGeometry.Physics.HfbOrthogonalGrassmannian

section MetricsAndHadamard

/-- Real Narain hyperbolic metric `η_Narain = [[0, Iₙ], [Iₙ, 0]]` reusing `sigmaX`. -/
def nambuEtaR (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := sigmaX n

/-- Complex Narain hyperbolic metric `η_Narain = [[0, Iₙ], [Iₙ, 0]]` reusing `sigmaX`. -/
def nambuEtaC (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := sigmaX n

@[simp]
theorem nambuEtaR_sq (n : ℕ) : nambuEtaR n * nambuEtaR n = 1 :=
  sigmaX_sq n

@[simp]
theorem nambuEtaC_sq (n : ℕ) : nambuEtaC n * nambuEtaC n = 1 :=
  sigmaX_sq n

@[simp]
theorem nambuEtaR_transpose (n : ℕ) : (nambuEtaR n)ᵀ = nambuEtaR n :=
  sigmaX_transpose n

@[simp]
theorem nambuEtaC_transpose (n : ℕ) : (nambuEtaC n)ᵀ = nambuEtaC n :=
  sigmaX_transpose n

@[simp]
theorem nambuEtaC_conjTranspose (n : ℕ) : (nambuEtaC n)ᴴ = nambuEtaC n := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [nambuEtaC, sigmaX, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- Real Krein split-signature metric `Z_P = [[Iₙ, 0], [0, -Iₙ]]`. -/
def kreinZPR (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromBlocks 1 0 0 (-1)

/-- Complex Krein split-signature metric `Z_P = [[Iₙ, 0], [0, -Iₙ]]`. -/
def kreinZPC (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks 1 0 0 (-1)

@[simp]
theorem kreinZPR_sq (n : ℕ) : kreinZPR n * kreinZPR n = 1 := by
  simp [kreinZPR, fromBlocks_multiply, fromBlocks_one]

@[simp]
theorem kreinZPC_sq (n : ℕ) : kreinZPC n * kreinZPC n = 1 := by
  simp [kreinZPC, fromBlocks_multiply, fromBlocks_one]

@[simp]
theorem kreinZPR_transpose (n : ℕ) : (kreinZPR n)ᵀ = kreinZPR n := by
  simp [kreinZPR, fromBlocks_transpose]

@[simp]
theorem kreinZPC_conjTranspose (n : ℕ) : (kreinZPC n)ᴴ = kreinZPC n := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [kreinZPC, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- Orthogonal Hadamard Nambu rotation `H = (1 / √2) [[Iₙ, Iₙ], [Iₙ, -Iₙ]]`. -/
noncomputable def hadamardNambuR (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (1 / Real.sqrt 2) • fromBlocks 1 1 1 (-1)

theorem hadamardNambuR_symm (n : ℕ) : (hadamardNambuR n)ᵀ = hadamardNambuR n := by
  simp [hadamardNambuR, fromBlocks_transpose]

theorem hadamardNambuR_orth (n : ℕ) :
    hadamardNambuR n * (hadamardNambuR n)ᵀ = 1 ∧
      (hadamardNambuR n)ᵀ * hadamardNambuR n = 1 := by
  have hsq : (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 1 1 (-1)) * fromBlocks 1 1 1 (-1) =
      (2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    rw [fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  have hcoeff : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * 2 = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hpos]
    linarith [h2]
  have hmul : hadamardNambuR n * hadamardNambuR n = 1 := by
    unfold hadamardNambuR
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul, smul_smul, hcoeff, one_smul]
  rw [hadamardNambuR_symm]
  exact ⟨hmul, hmul⟩

/-- Hadamard similarity conjugates `Z_P` to `η_Narain`: `H * Z_P * Hᵀ = η_Narain`. -/
theorem hadamardNambuR_conj_kreinZP (n : ℕ) :
    hadamardNambuR n * kreinZPR n * (hadamardNambuR n)ᵀ = nambuEtaR n := by
  have hblock :
      (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 1 1 (-1)) * kreinZPR n * fromBlocks 1 1 1 (-1) =
        (2 : ℝ) • nambuEtaR n := by
    simp only [kreinZPR, nambuEtaR, sigmaX, fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply] <;> split_ifs <;> norm_num
  have hcoeff : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) * 2 = 1 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hpos]
    linarith [h2]
  rw [hadamardNambuR_symm]
  unfold hadamardNambuR
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hblock, smul_smul, smul_smul,
    hcoeff, one_smul]

end MetricsAndHadamard

section BogoliubovMatrices

/-- Nambu Bogoliubov block matrix `W = [[U, V*], [V, U*]]`. -/
def bogoliubovMatrix {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks U (V.map star) V (U.map star)

/-- Fermionic CAR Bogoliubov conditions: `Uᴴ U + Vᴴ V = 1` and `Uᵀ V + Vᵀ U = 0`. -/
structure IsFermionicBogoliubov {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) : Prop where
  norm_eq : Uᴴ * U + Vᴴ * V = 1
  pair_skew : Uᵀ * V + Vᵀ * U = 0

/-- Bosonic CCR Bogoliubov conditions: `Uᴴ U - Vᴴ V = 1` and `Uᵀ V - Vᵀ U = 0`. -/
structure IsBosonicBogoliubov {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) : Prop where
  norm_eq : Uᴴ * U - Vᴴ * V = 1
  pair_symm : Uᵀ * V - Vᵀ * U = 0

/-- Constructive identity witness inhabiting `IsFermionicBogoliubov`. -/
theorem isFermionicBogoliubov_id (n : ℕ) :
    IsFermionicBogoliubov (1 : Matrix (Fin n) (Fin n) ℂ) 0 := by
  constructor <;> simp

/-- Constructive non-trivial (`V ≠ 0`) two-mode boost witness inhabiting `IsBosonicBogoliubov`. -/
theorem isBosonicBogoliubov_boost (n : ℕ) :
    IsBosonicBogoliubov ((⟨5 / 4, 0⟩ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))
      ((⟨3 / 4, 0⟩ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hc : (star (⟨5 / 4, 0⟩ : ℂ) * ⟨5 / 4, 0⟩ - star (⟨3 / 4, 0⟩ : ℂ) * ⟨3 / 4, 0⟩) = 1 := by
    apply Complex.ext
    · simp; norm_num
    · simp
  constructor
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, smul_smul, ← sub_smul, hc, one_smul]
  · rw [Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, smul_smul, mul_comm, sub_self]

private lemma map_star_conjTranspose {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (X.map star)ᴴ = Xᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma map_star_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (X * Y).map star = X.map star * Y.map star := by
  ext i j
  simp [Matrix.mul_apply, map_sum]

private lemma map_star_add {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (X + Y).map star = X.map star + Y.map star := by
  ext i j
  simp

private lemma map_star_sub {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (X - Y).map star = X.map star - Y.map star := by
  ext i j
  simp

private lemma map_star_one {n : ℕ} :
    ((1 : Matrix (Fin n) (Fin n) ℂ)).map star = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma map_star_zero {n : ℕ} :
    ((0 : Matrix (Fin n) (Fin n) ℂ)).map star = 0 := by
  ext i j
  simp

private lemma conjTranspose_map_star {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (Xᴴ).map star = Xᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma transpose_map_star {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (Xᵀ).map star = Xᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

private lemma bogoliubovMatrix_conjTranspose {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    (bogoliubovMatrix U V)ᴴ = fromBlocks Uᴴ Vᴴ Vᵀ Uᵀ := by
  unfold bogoliubovMatrix
  rw [fromBlocks_conjTranspose, map_star_conjTranspose, map_star_conjTranspose]

/-- Every fermionic Bogoliubov matrix is unitary: `Wᴴ * W = 1` and `W * Wᴴ = 1`. -/
theorem fermionicBogoliubov_unitary {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hUV : IsFermionicBogoliubov U V) :
    (bogoliubovMatrix U V)ᴴ * bogoliubovMatrix U V = 1 ∧
      bogoliubovMatrix U V * (bogoliubovMatrix U V)ᴴ = 1 := by
  have h12 : Uᴴ * V.map star + Vᴴ * U.map star = 0 := by
    have h := congrArg (Matrix.map · star) hUV.pair_skew
    rw [map_star_add, map_star_mul, map_star_mul, transpose_map_star, transpose_map_star,
      map_star_zero] at h
    exact h
  have h21 : Vᵀ * U + Uᵀ * V = 0 := by
    rw [add_comm]
    exact hUV.pair_skew
  have h22 : Vᵀ * V.map star + Uᵀ * U.map star = 1 := by
    have h := congrArg (Matrix.map · star) hUV.norm_eq
    rw [map_star_add, map_star_mul, map_star_mul, conjTranspose_map_star, conjTranspose_map_star,
      map_star_one] at h
    rw [add_comm]
    exact h
  have hleft : (bogoliubovMatrix U V)ᴴ * bogoliubovMatrix U V = 1 := by
    rw [bogoliubovMatrix_conjTranspose, bogoliubovMatrix, fromBlocks_multiply,
      hUV.norm_eq, h12, h21, h22, fromBlocks_one]
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

/-- Intertwining identity `η_Narain * W * η_Narain = W*` for any Bogoliubov matrix. -/
theorem bogoliubovMatrix_eta_conj {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    nambuEtaC n * bogoliubovMatrix U V * nambuEtaC n = (bogoliubovMatrix U V).map star := by
  have hL : nambuEtaC n * bogoliubovMatrix U V * nambuEtaC n =
      fromBlocks (U.map star) V (V.map star) U := by
    simp [nambuEtaC, sigmaX, bogoliubovMatrix, fromBlocks_multiply]
  rw [hL]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [bogoliubovMatrix]

/-- Fermionic Bogoliubov matrices preserve `η_Narain` under **bilinear transpose**
(`Wᵀ * η_Narain * W = η_Narain`), NOT Hermitian conjugation. -/
theorem fermionicBogoliubov_preserves_eta_transpose {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hUV : IsFermionicBogoliubov U V) :
    (bogoliubovMatrix U V)ᵀ * nambuEtaC n * bogoliubovMatrix U V = nambuEtaC n := by
  have hW_trans : (bogoliubovMatrix U V)ᵀ =
      nambuEtaC n * (bogoliubovMatrix U V)ᴴ * nambuEtaC n := by
    have hconj := congrArg Matrix.conjTranspose (bogoliubovMatrix_eta_conj U V)
    have hrhs : ((bogoliubovMatrix U V).map star)ᴴ = (bogoliubovMatrix U V)ᵀ := by
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [hrhs] at hconj
    simpa [Matrix.conjTranspose_mul, nambuEtaC_conjTranspose, Matrix.mul_assoc] using hconj.symm
  have hunit := (fermionicBogoliubov_unitary hUV).1
  calc
    (bogoliubovMatrix U V)ᵀ * nambuEtaC n * bogoliubovMatrix U V
        = (nambuEtaC n * (bogoliubovMatrix U V)ᴴ * nambuEtaC n) *
            nambuEtaC n * bogoliubovMatrix U V := by rw [hW_trans]
    _ = nambuEtaC n * (bogoliubovMatrix U V)ᴴ * (nambuEtaC n * nambuEtaC n) *
            bogoliubovMatrix U V := by simp only [Matrix.mul_assoc]
    _ = nambuEtaC n * ((bogoliubovMatrix U V)ᴴ * bogoliubovMatrix U V) := by
          rw [nambuEtaC_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = nambuEtaC n := by rw [hunit, Matrix.mul_one]

/-- Explicit `n = 2` complex-phase fermionic Bogoliubov counterexample demonstrating that
`Wᴴ * η_Narain * W ≠ η_Narain` (only bilinear `Wᵀ * η_Narain * W = η_Narain` holds). -/
theorem fermionicBogoliubov_not_hermitian_eta_counterexample :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℂ,
      IsFermionicBogoliubov U V ∧
        (bogoliubovMatrix U V)ᴴ * nambuEtaC 2 * bogoliubovMatrix U V ≠ nambuEtaC 2 := by
  let J2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
  let U : Matrix (Fin 2) (Fin 2) ℂ := (⟨3 / 5, 0⟩ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let V : Matrix (Fin 2) (Fin 2) ℂ := (⟨0, 4 / 5⟩ : ℂ) • J2
  have hUV : IsFermionicBogoliubov U V := by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j
      · apply Complex.ext
        · simp [U, V, J2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
        · simp [U, V, J2, Matrix.mul_apply, Fin.sum_univ_two]
      · apply Complex.ext <;> simp [U, V, J2, Matrix.mul_apply, Fin.sum_univ_two]
      · apply Complex.ext <;> simp [U, V, J2, Matrix.mul_apply, Fin.sum_univ_two]
      · apply Complex.ext
        · simp [U, V, J2, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
        · simp [U, V, J2, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, V, J2]
  refine ⟨U, V, hUV, ?_⟩
  intro hEq
  have h01 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ =>
    M (Sum.inl 0) (Sum.inl 1)) hEq
  have hblock :
      ((bogoliubovMatrix U V)ᴴ * nambuEtaC 2 * bogoliubovMatrix U V) (Sum.inl 0) (Sum.inl 1) =
        (Uᴴ * V + Vᴴ * U) 0 1 := by
    rw [bogoliubovMatrix_conjTranspose, nambuEtaC, sigmaX, bogoliubovMatrix,
      fromBlocks_multiply, fromBlocks_multiply]
    simp [add_comm]
  rw [hblock] at h01
  have hval : (Uᴴ * V + Vᴴ * U) 0 1 = -⟨0, 24 / 25⟩ := by
    apply Complex.ext
    · simp [U, V, J2]
    · simp [U, V, J2]; norm_num
  have hrhs : nambuEtaC 2 (Sum.inl 0) (Sum.inl 1) = 0 := by
    simp [nambuEtaC, sigmaX]
  rw [hval, hrhs] at h01
  have him := congrArg Complex.im h01
  norm_num at him

/-- Fermionic Bogoliubov matrices preserve the Krein form `Z_P` if and only if `V = 0`
(zero anomalous pairing). -/
theorem fermionicBogoliubov_kreinZP_iff_V_zero {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hUV : IsFermionicBogoliubov U V) :
    (bogoliubovMatrix U V)ᴴ * kreinZPC n * bogoliubovMatrix U V = kreinZPC n ↔ V = 0 := by
  constructor
  · intro hpres
    have h11 : Uᴴ * U - Vᴴ * V = 1 := by
      have hblock :
          ((bogoliubovMatrix U V)ᴴ * kreinZPC n * bogoliubovMatrix U V).toBlocks₁₁ =
            Uᴴ * U - Vᴴ * V := by
        rw [bogoliubovMatrix_conjTranspose, kreinZPC, bogoliubovMatrix,
          fromBlocks_multiply, fromBlocks_multiply]
        simp [sub_eq_add_neg]
      have hrhs : (kreinZPC n).toBlocks₁₁ = 1 := by
        simp [kreinZPC]
      rw [← hblock, hpres, hrhs]
    have h2VV : (2 : ℂ) • (Vᴴ * V) = 0 := by
      have hsub := congrArg₂ (· - ·) hUV.norm_eq h11
      simpa [two_smul] using hsub
    have hVV : Vᴴ * V = 0 := by
      have hscaled := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => ((1 / 2 : ℝ) : ℂ) • M) h2VV
      simpa [smul_smul] using hscaled
    ext k i
    have hdiag : (Vᴴ * V) i i = 0 := by rw [hVV]; rfl
    have hsum : ∑ m : Fin n, ((‖V m i‖ ^ 2 : ℝ) : ℂ) = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_mul'] using hdiag
    have hre : ∑ m : Fin n, ‖V m i‖ ^ 2 = 0 := by
      have h := congrArg Complex.re hsum
      simpa [← Complex.ofReal_pow] using h
    have hterm : ‖V k i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun m _ => sq_nonneg _) |>.mp hre
        k (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  · intro hV
    subst hV
    have hUU : Uᴴ * U = 1 := by simpa using hUV.norm_eq
    have hUU_conj : Uᵀ * U.map star = 1 := by
      have h := congrArg (Matrix.map · star) hUU
      rwa [map_star_mul, conjTranspose_map_star, map_star_one] at h
    rw [bogoliubovMatrix_conjTranspose, kreinZPC, bogoliubovMatrix, fromBlocks_multiply,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
      conjTranspose_zero, transpose_zero, Matrix.zero_mul, neg_zero, map_star_zero, hUU]
    rw [Matrix.neg_mul, hUU_conj]

/-- Explicit `n = 1` fermionic Bogoliubov counterexample (`U = 0, V = 1`) flipping `Z_P ↦ -Z_P`. -/
theorem fermionicBogoliubov_kreinZP_counterexample :
    IsFermionicBogoliubov (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 ∧
      (bogoliubovMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ) 1)ᴴ * kreinZPC 1 *
        bogoliubovMatrix (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 ≠ kreinZPC 1 := by
  have hUV : IsFermionicBogoliubov (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 := by
    constructor <;> simp
  refine ⟨hUV, ?_⟩
  intro hEq
  have hV := (fermionicBogoliubov_kreinZP_iff_V_zero hUV).mp hEq
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hV
  norm_num at h00

/-- Bosonic CCR Bogoliubov transformations DO preserve the Krein form `Z_P`: `W_Bᴴ * Z_P * W_B = Z_P`. -/
theorem bosonicBogoliubov_preserves_kreinZP {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hUV : IsBosonicBogoliubov U V) :
    (bogoliubovMatrix U V)ᴴ * kreinZPC n * bogoliubovMatrix U V = kreinZPC n := by
  have h12 : Uᴴ * V.map star - Vᴴ * U.map star = 0 := by
    have h := congrArg (Matrix.map · star) hUV.pair_symm
    rw [map_star_sub, map_star_mul, map_star_mul, transpose_map_star, transpose_map_star,
      map_star_zero] at h
    exact h
  have h21 : Vᵀ * U - Uᵀ * V = 0 := by
    have h := congrArg Neg.neg hUV.pair_symm
    simpa [sub_eq_add_neg, add_comm] using h
  have h22 : Vᵀ * V.map star - Uᵀ * U.map star = -1 := by
    have h := congrArg (Matrix.map · star) hUV.norm_eq
    rw [map_star_sub, map_star_mul, map_star_mul, conjTranspose_map_star, conjTranspose_map_star,
      map_star_one] at h
    have hneg := congrArg Neg.neg h
    simpa [sub_eq_add_neg, add_comm] using hneg
  rw [bogoliubovMatrix_conjTranspose, kreinZPC, bogoliubovMatrix, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, mul_neg_one, zero_add, Matrix.neg_mul]
  rw [← sub_eq_add_neg (Uᴴ * U), hUV.norm_eq,
    ← sub_eq_add_neg (Uᴴ * V.map star), h12,
    ← sub_eq_add_neg (Vᵀ * U), h21,
    ← sub_eq_add_neg (Vᵀ * V.map star), h22]

end BogoliubovMatrices

section HfbGrassmannianVsONNAudit

/-- Every HFB projector `R` on `n ≥ 1` modes is non-invertible (`¬ IsUnit R`), so `R ∉ O(n, n)`. -/
theorem hfbProjector_not_isUnit {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 0 < n) (R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (hR : IsHfbProjector R_mat) :
    ¬ IsUnit R_mat := by
  intro ⟨u, hu⟩
  have hzero : R_mat * (1 - R_mat) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hR.idem, sub_self]
  have h1mR : 1 - R_mat = 0 := by
    calc
      1 - R_mat = (↑u⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * (R_mat * (1 - R_mat)) := by
        rw [← Matrix.mul_assoc, ← hu, u.inv_mul, Matrix.one_mul]
      _ = 0 := by rw [hzero, Matrix.mul_zero]
  have hR_one : R_mat = 1 := (sub_eq_zero.mp h1mR).symm
  have hph := hR.ph_compl
  rw [hR_one, Matrix.mul_one, sigmaX_sq, sub_self] at hph
  have h00 := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R =>
    M (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩)) hph
  simp at h00

/-- Every real HFB projector has zero determinant (`det R = 0`) for `n ≥ 1`. -/
theorem hfbProjector_not_invertible {n : ℕ} (hn : 0 < n)
    (R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hR : IsHfbProjector R_mat) :
    R_mat.det = 0 := by
  by_contra hne
  have hunit_det : IsUnit R_mat.det := Ne.isUnit hne
  have hinv_R : R_mat * R_mat⁻¹ = 1 := Matrix.mul_nonsing_inv R_mat hunit_det
  have hinv_L : R_mat⁻¹ * R_mat = 1 := Matrix.nonsing_inv_mul R_mat hunit_det
  exact hfbProjector_not_isUnit hn R_mat hR ⟨⟨R_mat, R_mat⁻¹, hinv_R, hinv_L⟩, rfl⟩

/-- Shifted HFB involution `S_R = 2 • R - 1` associated with an HFB projector `R`. -/
def hfbProjectorReflection {R : Type*} [CommRing R] {n : ℕ}
    (R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  (2 : R) • R_mat - 1

/-- The shifted HFB reflection `S_R = 2 R - 1` is a symmetric involution that **reverses**
the Narain metric: `S_Rᵀ * η_Narain * S_R = -η_Narain`. -/
theorem hfbProjector_reflection_reverses_eta {n : ℕ} (hn : 0 < n)
    (R_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hR : IsHfbProjector R_mat) :
    let S := hfbProjectorReflection R_mat
    S * S = 1 ∧ Sᵀ = S ∧ Sᵀ * nambuEtaR n * S = -nambuEtaR n ∧
      Sᵀ * nambuEtaR n * S ≠ nambuEtaR n := by
  intro S
  have hS_sq : S * S = 1 := by
    dsimp [S, hfbProjectorReflection]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hR.idem, smul_smul]
    ext i j
    simp [Matrix.one_apply]
    ring
  have hS_symm : Sᵀ = S := by
    dsimp [S, hfbProjectorReflection]
    simp [hR.symm]
  have hconj : nambuEtaR n * S * nambuEtaR n = -S := by
    dsimp [S, hfbProjectorReflection, nambuEtaR]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, sigmaX_sq, hR.ph_compl]
    ext i j
    simp [Matrix.one_apply]
    ring
  have hanti : nambuEtaR n * S = -S * nambuEtaR n := by
    calc
      nambuEtaR n * S = (nambuEtaR n * S * nambuEtaR n) * nambuEtaR n := by
        simp only [Matrix.mul_assoc, nambuEtaR_sq, Matrix.mul_one]
      _ = -S * nambuEtaR n := by rw [hconj]
  have hrev : Sᵀ * nambuEtaR n * S = -nambuEtaR n := by
    rw [hS_symm]
    calc
      S * nambuEtaR n * S = S * (nambuEtaR n * S) := by simp only [Matrix.mul_assoc]
      _ = S * (-S * nambuEtaR n) := by rw [hanti]
      _ = -(S * S) * nambuEtaR n := by simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -nambuEtaR n := by rw [hS_sq]; simp only [Matrix.neg_mul, Matrix.one_mul]
  refine ⟨hS_sq, hS_symm, hrev, ?_⟩
  rw [hrev]
  intro hEq
  have h01 := congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ =>
    M (Sum.inl ⟨0, hn⟩) (Sum.inr ⟨0, hn⟩)) hEq
  simp [nambuEtaR, sigmaX] at h01
  norm_num at h01

/-- **Corrected Intersection Theorem**: an orthogonal matrix `M ∈ O(2n; ℝ)` lies in `O(n, n; ℝ)`
if and only if `M` commutes with `η_Narain`. -/
theorem orthogonal_inter_ONN_iff_comm_eta {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hM : Mᵀ * M = 1) :
    Mᵀ * nambuEtaR n * M = nambuEtaR n ↔ M * nambuEtaR n = nambuEtaR n * M := by
  have hM_right : M * Mᵀ = 1 := mul_eq_one_comm.mp hM
  constructor
  · intro hpres
    calc
      M * nambuEtaR n = M * (Mᵀ * nambuEtaR n * M) := by rw [hpres]
      _ = (M * Mᵀ) * (nambuEtaR n * M) := by simp only [Matrix.mul_assoc]
      _ = nambuEtaR n * M := by rw [hM_right, Matrix.one_mul]
  · intro hcomm
    calc
      Mᵀ * nambuEtaR n * M = Mᵀ * (M * nambuEtaR n) := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = (Mᵀ * M) * nambuEtaR n := by simp only [Matrix.mul_assoc]
      _ = nambuEtaR n := by rw [hM, Matrix.one_mul]

private def fin2SumEquiv : Fin 2 ≃ Fin 1 ⊕ Fin 1 where
  toFun := fun i => if i = 0 then Sum.inl 0 else Sum.inr 0
  invFun := Sum.elim (fun _ => 0) (fun _ => 1)
  left_inv := fun i => by fin_cases i <;> rfl
  right_inv := fun x => by rcases x with x | x <;> fin_cases x <;> rfl

/-- Explicit `SO(2)` witness `J₂ = [[0, -1], [1, 0]]` proving `SO(2n) ⊄ O(n, n; ℝ)`. -/
theorem so2n_not_subset_ONN_witness :
    let J2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 0 (-1) 1 0
    J2ᵀ * J2 = 1 ∧ J2.det = 1 ∧
      J2ᵀ * nambuEtaR 1 * J2 = -nambuEtaR 1 ∧
      J2ᵀ * nambuEtaR 1 * J2 ≠ nambuEtaR 1 := by
  intro J2
  have horth : J2ᵀ * J2 = 1 := by
    simp [J2, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_one]
  have hdet : J2.det = 1 := by
    have hre : Matrix.reindex fin2SumEquiv fin2SumEquiv (!![(0 : ℝ), -1; 1, 0]) = J2 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;>
        simp [J2, fin2SumEquiv]
    rw [← hre, Matrix.det_reindex_self]
    norm_num [Matrix.det_fin_two]
  have hrev : J2ᵀ * nambuEtaR 1 * J2 = -nambuEtaR 1 := by
    simp [J2, nambuEtaR, sigmaX, fromBlocks_transpose, fromBlocks_multiply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  refine ⟨horth, hdet, hrev, ?_⟩
  rw [hrev]
  intro hEq
  have h01 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ =>
    M (Sum.inl 0) (Sum.inr 0)) hEq
  simp [nambuEtaR, sigmaX] at h01
  norm_num at h01

end HfbGrassmannianVsONNAudit

section NonCommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ`. -/
theorem block2R_noncomm_witness :
    ∃ A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ, A * B ≠ B * A := by
  refine ⟨fromBlocks 0 (-1) 1 0, nambuEtaR 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ =>
    M (Sum.inl 0) (Sum.inl 0)) h
  simp [nambuEtaR, sigmaX, fromBlocks_multiply] at h00
  norm_num at h00

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ`. -/
theorem block2C_noncomm_witness :
    ∃ A B : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ, A * B ≠ B * A := by
  refine ⟨fromBlocks 0 (-1) 1 0, nambuEtaC 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ =>
    M (Sum.inl 0) (Sum.inl 0)) h
  simp [nambuEtaC, sigmaX, fromBlocks_multiply] at h00
  norm_num at h00

end NonCommutativityWitnesses

end InfoGeometry.Nuclear.NuclearTDualityBogoliubovKreinAudit
