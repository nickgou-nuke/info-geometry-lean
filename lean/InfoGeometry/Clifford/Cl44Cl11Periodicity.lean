/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.BottPeriodicity
import InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv

/-!
# Graded `Cl(4,4) ᵍ⊗ Cl(n,n)` Periodicity, `Cl(13,13)` Matrix Realization, and Chirality Projectors

Extends `InfoGeometry.Clifford.BottPeriodicity` and `InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv`:

1. `cl44TensorEquiv n`: explicit graded real algebra isomorphism
   `Cl(4,4) ᵍ⊗[ℝ] Cl(n,n) ≃ₐ[ℝ] Cl(n+4, n+4)` for every `n : ℕ`, specializing at `n = 1` to
   `cl44TensorCl11EquivCl55 : Cl(4,4) ᵍ⊗[ℝ] Cl(1,1) ≃ₐ[ℝ] Cl(5,5)` and iterating three times
   over `Cl(1,1)` to `cl1313TowerIso` (`Cl(13,13)`).
2. `cl44MatrixEquiv`, `cl55MatrixEquiv`, `cl1313MatrixEquiv`: explicit matrix classifications
   `Cl(4,4) ≃ₐ[ℝ] Mat(16, ℝ)`, `Cl(5,5) ≃ₐ[ℝ] Mat(32, ℝ)`, and
   `Cl(13,13) ≃ₐ[ℝ] Mat(8192, ℝ)`.
3. `splitChiralityMat`, `majoranaProj`: parity involution `Γ² = 1` and commuting Majorana–Weyl
   Peirce projectors `P_+ + P_- = 1`, `P_+ P_- = 0`, `P_±² = P_±` on `Mat(2^n, ℝ)`.
-/

noncomputable section

namespace InfoGeometry.Clifford.Cl44Cl11Periodicity

open scoped TensorProduct Matrix
open Matrix
open InfoGeometry.CliffordTower
open InfoGeometry.Clifford.BottPeriodicity
open InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv

section GradedBottBlock

/-- Linear equivalence prepending four `(1,1)` split pairs (`SplitSpace 4`) onto `SplitSpace n`,
identifying `SplitSpace 4 × SplitSpace n` with `SplitSpace (n + 4)` cleanly by definitional
association of `n + 4`. -/
def prependFourLinearEquiv (n : ℕ) : (SplitSpace 4 × SplitSpace n) ≃ₗ[ℝ] SplitSpace (n + 4) where
  toFun p := (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.2)
  invFun q := ((q.1, q.2.1, q.2.2.1, q.2.2.2.1, 0), q.2.2.2.2)
  left_inv p := by
    rcases p with ⟨⟨a, b, c, d, z⟩, xs⟩
    have hz : z = 0 := Subsingleton.elim z 0
    subst hz
    rfl
  right_inv q := rfl
  map_add' p₁ p₂ := by rfl
  map_smul' r p := by rfl

/-- The linear equivalence `prependFourLinearEquiv n` is an exact quadratic isometry from
`(Qsplit 4).prod (Qsplit n)` to `Qsplit (n + 4)`. -/
def prependFourIsometry (n : ℕ) :
    ((Qsplit 4).prod (Qsplit n)).IsometryEquiv (Qsplit (n + 4)) where
  toLinearEquiv := prependFourLinearEquiv n
  map_app' p := by
    rcases p with ⟨⟨a, b, c, d, z⟩, xs⟩
    change Qsplit (n + 4) (a, b, c, d, xs) = Qsplit 4 (a, b, c, d, z) + Qsplit n xs
    rw [Qsplit_succ_apply (n + 3) a (b, c, d, xs),
      Qsplit_succ_apply (n + 2) b (c, d, xs),
      Qsplit_succ_apply (n + 1) c (d, xs),
      Qsplit_succ_apply n d xs,
      Qsplit_succ_apply 3 a (b, c, d, z),
      Qsplit_succ_apply 2 b (c, d, z),
      Qsplit_succ_apply 1 c (d, z),
      Qsplit_succ_apply 0 d z,
      Qsplit_zero_apply z]
    ring

/-- General graded tensor block equivalence: adjoining `Cl(4,4)` shifts the split tower
stage from `n` to `n + 4`. -/
def cl44TensorEquiv (n : ℕ) :
    (CliffordAlgebra.evenOdd (Qsplit 4) ᵍ⊗[ℝ] CliffordAlgebra.evenOdd (Qsplit n)) ≃ₐ[ℝ]
      Clsplit (n + 4) :=
  (CliffordAlgebra.prodEquiv (Q₁ := Qsplit 4) (Q₂ := Qsplit n)).symm.trans
    (CliffordAlgebra.equivOfIsometry (prependFourIsometry n))

/-- Graded Bott factorization `Cl(4,4) ᵍ⊗[ℝ] Cl(1,1) ≃ₐ[ℝ] Cl(5,5)` (`SplitBottClifford 5`). -/
def cl44TensorCl11EquivCl55 :
    (CliffordAlgebra.evenOdd (Qsplit 4) ᵍ⊗[ℝ] CliffordAlgebra.evenOdd (Qsplit 1)) ≃ₐ[ℝ]
      Clsplit 5 :=
  cl44TensorEquiv 1

/-- Real matrix classification `Cl(4,4) ≃ₐ[ℝ] Mat(16, ℝ)`. -/
def cl44MatrixEquiv : Clsplit 4 ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) ℝ :=
  splitTowerEquivMatrix 4

/-- Real matrix classification `Cl(5,5) ≃ₐ[ℝ] Mat(32, ℝ)`. -/
def cl55MatrixEquiv : Clsplit 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  splitTowerEquivMatrix 5

/-- Threefold `Cl(4,4)` plus `Cl(1,1)` Bott tower real matrix classification:
`Cl(13,13) ≃ₐ[ℝ] Mat(2^13, ℝ)` (`8192 × 8192` real Majorana–Weyl matrices). -/
def cl1313MatrixEquiv : Clsplit 13 ≃ₐ[ℝ] Matrix (Fin 8192) (Fin 8192) ℝ :=
  splitTowerEquivMatrix 13

/-- Composition step reaching `Cl(9,9)` from `Cl(4,4) ᵍ⊗ Cl(5,5)`. -/
def cl44TensorCl55EquivCl99 :
    (CliffordAlgebra.evenOdd (Qsplit 4) ᵍ⊗[ℝ] CliffordAlgebra.evenOdd (Qsplit 5)) ≃ₐ[ℝ]
      Clsplit 9 :=
  cl44TensorEquiv 5

/-- Composition step reaching `Cl(13,13)` from `Cl(4,4) ᵍ⊗ Cl(9,9)`. -/
def cl44TensorCl99EquivCl1313 :
    (CliffordAlgebra.evenOdd (Qsplit 4) ᵍ⊗[ℝ] CliffordAlgebra.evenOdd (Qsplit 9)) ≃ₐ[ℝ]
      Clsplit 13 :=
  cl44TensorEquiv 9

end GradedBottBlock

section ChiralityAndPeirceProjectors

/-- Real diagonal chirality involution matrix on `Mat(2^n, ℝ)`. -/
def splitChiralityMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.diagonal fun i => if i.val % 2 = 0 then (1 : ℝ) else -1

/-- Majorana–Weyl Peirce projector `(1 + σ • Γ_n) / 2` for `σ ∈ {1, -1}`. -/
def majoranaProj (n : ℕ) (σ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  (1 / 2 : ℝ) • (1 + σ • splitChiralityMat n)

theorem splitChiralityMat_sq (n : ℕ) :
    splitChiralityMat n * splitChiralityMat n = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hp : i.val % 2 = 0 <;> simp [splitChiralityMat, hp]
  · simp [splitChiralityMat, hij]

theorem splitChiralityMat_transpose (n : ℕ) :
    (splitChiralityMat n)ᵀ = splitChiralityMat n := by
  simp [splitChiralityMat]

private theorem majoranaProj_mul (n : ℕ) (σ₁ σ₂ : ℝ) :
    majoranaProj n σ₁ * majoranaProj n σ₂ =
      (1 / 4 : ℝ) • ((1 + σ₁ * σ₂ : ℝ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) +
        (σ₁ + σ₂) • splitChiralityMat n) := by
  dsimp [majoranaProj]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, splitChiralityMat_sq]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> ring

theorem majoranaProj_laws (n : ℕ) :
    majoranaProj n 1 * majoranaProj n 1 = majoranaProj n 1 ∧
      majoranaProj n (-1) * majoranaProj n (-1) = majoranaProj n (-1) ∧
      majoranaProj n 1 * majoranaProj n (-1) = 0 ∧
      majoranaProj n 1 + majoranaProj n (-1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [majoranaProj_mul]
    ext i j
    simp [majoranaProj]
    ring
  · rw [majoranaProj_mul]
    ext i j
    simp [majoranaProj]
    ring
  · rw [majoranaProj_mul]
    norm_num
  · dsimp [majoranaProj]
    ext i j
    simp
    ring

end ChiralityAndPeirceProjectors

end InfoGeometry.Clifford.Cl44Cl11Periodicity
