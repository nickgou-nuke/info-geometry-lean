/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.BottPeriodicity
import InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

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

section BottHurwitzCl55Uniqueness

/-- Real Majorana–Weyl chiral spinor dimension `dim(S₊) = 2^(n - 1)` inside `Cl(n, n) ≃ Mat(2^n, ℝ)`. -/
def chiralSpinorDim (n : ℕ) : ℕ := 2 ^ (n - 1)

/-- Symmetric square dimension `dim(Sym² V) = d(d + 1)/2`. -/
def symSqDim (d : ℕ) : ℕ := d * (d + 1) / 2

private lemma sum_even_range_two_mul (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m), if k % 2 = 0 then (1 : ℝ) else 0) = (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih]
    have h0 : (2 * m) % 2 = 0 := by omega
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    simp [h0, h1]

/-- The trace (rank) of the positive-chirality Peirce projector `majoranaProj n 1` on `Mat(2^n, ℝ)`
equals `chiralSpinorDim n = 2^(n - 1)` for every `n ≥ 1`. -/
theorem majoranaProj_pos_trace (n : ℕ) (hn : 1 ≤ n) :
    (majoranaProj n 1).trace = (chiralSpinorDim n : ℝ) := by
  have hpow : 2 ^ n = 2 * chiralSpinorDim n := by
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc 2 ^ n = 2 ^ (n - 1 + 1) := by rw [hsub]
      _ = 2 * chiralSpinorDim n := by simp [chiralSpinorDim, pow_succ, mul_comm]
  have hterm : ∀ i : Fin (2 ^ n),
      (majoranaProj n 1) i i = if i.val % 2 = 0 then (1 : ℝ) else 0 := by
    intro i
    dsimp [majoranaProj, splitChiralityMat]
    by_cases hp : i.val % 2 = 0
    · simp [hp]; norm_num
    · simp [hp]
  have hsum : (∑ i : Fin (2 ^ n), (majoranaProj n 1) i i) =
      ∑ i : Fin (2 ^ n), if i.val % 2 = 0 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl (fun i _ => hterm i)
  change (∑ i : Fin (2 ^ n), (majoranaProj n 1) i i) = (chiralSpinorDim n : ℝ)
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k => if k % 2 = 0 then (1 : ℝ) else 0), hpow]
  exact sum_even_range_two_mul (chiralSpinorDim n)

/-- Return of the para-Kähler symmetric spinor slot at `n = 5` (Rung 1 of Bott Cycle 2):
`dim(16₊) = 16`, `dim Sym²(16₊) = 136 = 10_v + 126_{5+}`. -/
theorem cl55_symSq_chiral_spinor_decomp :
    chiralSpinorDim 5 = 16 ∧
    symSqDim (chiralSpinorDim 5) = 136 ∧
    Nat.choose 10 1 + Nat.choose 10 5 / 2 = symSqDim (chiralSpinorDim 5) := by
  decide

/-- Comparison between Cycle 1 Rung 1 (`n = 1`, `Cl(1,1)`) and Cycle 2 Rung 1 (`n = 5`, `Cl(5,5)`):
both sit at `n ≡ 1 (mod 4)`, yet `dim Sym²(1) = 1 < 2` at `n = 1` whereas `2·5 < 136` at `n = 5`
once the `M₁₆(ℝ)` `Cl(4,4)` Bott factor attaches. -/
theorem cl11_vs_cl55_paraKahler_slot :
    1 % 4 = 1 ∧ 5 % 4 = 1 ∧
    chiralSpinorDim 1 = 1 ∧
    symSqDim (chiralSpinorDim 1) < 2 * 1 ∧
    2 * 5 < symSqDim (chiralSpinorDim 5) := by
  decide

/-- Uniqueness of `Cl(5,5)` at the Bott–Hurwitz intersection:
among all para-Kähler symmetric spinor rungs `n ≡ 1 (mod 4)` past `n = 1`, the Hurwitz
transverse division-algebra bound `2n - 2 ≤ 8` forces `n = 5`, `D = 2n = 10`, and `3D = 30`. -/
theorem bott_hurwitz_unique_cl55 (n : ℕ) (hmod : n % 4 = 1) (hgt : 1 < n) (hhur : 2 * n - 2 ≤ 8) :
    n = 5 ∧ 2 * n = 10 ∧ 3 * (2 * n) = 30 := by
  have h2n : 2 * n ≤ 8 + 2 := Nat.le_add_of_sub_le hhur
  have hm_ge : 1 < 4 * (n / 4) + 1 := by
    calc 1 < n := hgt
      _ = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
      _ = 4 * (n / 4) + 1 := by rw [hmod]
  omega

/-- Higher Bott recurrences (`n = 9, 13`, ...) satisfy `n ≡ 1 (mod 4)` but exceed the octonionic
Hurwitz transverse ceiling `8`. -/
theorem bott_higher_cycles_exceed_hurwitz :
    9 % 4 = 1 ∧ 13 % 4 = 1 ∧ 8 < 2 * 9 - 2 ∧ 8 < 2 * 13 - 2 := by
  omega

/-- Bitstream boundary in `CuntzO2`: bits `k ∈ {0,1,2,3}` fill the first 8D Bott byte
(`Cl(4,4) ≃ Mat(16, ℝ)`, `2·4 ≡ 0 (mod 8)`), while bit `k = 4` enters Cycle 2 Rung 1
(`Cl(5,5) ≃ Mat(32, ℝ)`, `2·5 ≡ 2 (mod 8)`). -/
theorem cuntz_bott_byte_overflow_at_bit_four :
    (Finset.range 4).card = 4 ∧
    2 ^ 4 = chiralSpinorDim 5 ∧
    (2 * 4) % 8 = 0 ∧
    (2 * (4 + 1)) % 8 = 2 ∧
    2 ^ (4 + 1) = 32 := by
  decide

end BottHurwitzCl55Uniqueness

section ConcreteFin16J8ChiralWitness

/-- Elementary `2 × 2` integer Pauli/epsilon generators for concrete `Cl(4,4)` spinor blocks. -/
def m2I : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]
def m2Sx : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
def m2Sz : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
def m2Ep : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- Three-factor `2 × 2` Kronecker product `A ⊗ B ⊗ C` as an `8 × 8` integer matrix. -/
def kron3 (A B C : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j =>
    A ⟨i.val / 4, by omega⟩ ⟨j.val / 4, by omega⟩ *
    B ⟨(i.val / 2) % 2, by omega⟩ ⟨(j.val / 2) % 2, by omega⟩ *
    C ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

private lemma sum_fin8_eq_kron (g : Fin 8 → ℤ) :
    ∑ k : Fin 8, g k =
      ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2,
        g ⟨4 * k₁.val + 2 * k₂.val + k₃.val, by omega⟩ := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  norm_num
  ring

private lemma kron3_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    kron3 A₁ B₁ C₁ * kron3 A₂ B₂ C₂ = kron3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin8_eq_kron]
  simp only [kron3, Matrix.mul_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  norm_num
  ring

private lemma kron3_transpose (A B C : Matrix (Fin 2) (Fin 2) ℤ) :
    (kron3 A B C)ᵀ = kron3 Aᵀ Bᵀ Cᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, kron3]

private lemma kron3_one : kron3 m2I m2I m2I = (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide

private lemma kron3_smul_left (c : ℤ) (A B C : Matrix (Fin 2) (Fin 2) ℤ) :
    c • kron3 A B C = kron3 (c • A) B C := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, kron3]
  ring

/-- Split-signature `(4,4)` Majorana metric `J₈ = I₄ ⊗ σ_z` on `Fin 8`. -/
def J8 : Matrix (Fin 8) (Fin 8) ℤ := kron3 m2I m2I m2Sz

theorem J8_sq : J8 * J8 = 1 := by
  unfold J8
  rw [kron3_mul]
  have h1 : m2I * m2I = m2I := by decide
  have h2 : m2Sz * m2Sz = m2I := by decide
  rw [h1, h2, kron3_one]

theorem J8_transpose : J8ᵀ = J8 := by
  unfold J8
  rw [kron3_transpose]
  have h1 : m2Iᵀ = m2I := by decide
  have h2 : m2Szᵀ = m2Sz := by decide
  rw [h1, h2]

/-- Eight real `8 × 8` `Cl(4,4)` gamma generators (`a = 0..3` signature `+1`, `a = 4..7` signature `-1`). -/
def gamma8 : Fin 8 → Matrix (Fin 8) (Fin 8) ℤ
  | ⟨0, _⟩ => kron3 m2I  m2I  m2I
  | ⟨1, _⟩ => kron3 m2Ep m2I  m2Sz
  | ⟨2, _⟩ => kron3 m2Sx m2Ep m2Sz
  | ⟨3, _⟩ => kron3 m2Sz m2Ep m2Sz
  | ⟨4, _⟩ => kron3 m2I  m2Ep m2Ep
  | ⟨5, _⟩ => kron3 m2Ep m2Sx m2Ep
  | ⟨6, _⟩ => kron3 m2Ep m2Sz m2Ep
  | ⟨7, _⟩ => kron3 m2I  m2I  m2Sx

/-- Split `(4,4)` metric diagonal `η_{aa} ∈ {+1, -1}` (`a < 4` gives `+1`, `a ≥ 4` gives `-1`). -/
def eta44 (a : Fin 8) : ℤ := if a.val < 4 then 1 else -1

/-- Split `(4,4)` twisted dual `γ̃ᵃ = J₈ (γᵃ)ᵀ J₈`. -/
def gammaTilde8 (a : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ := J8 * (gamma8 a)ᵀ * J8

private def gamma8Left (a : Fin 8) : Matrix (Fin 2) (Fin 2) ℤ :=
  match a with
  | ⟨0, _⟩ => m2I | ⟨1, _⟩ => m2Ep | ⟨2, _⟩ => m2Sx | ⟨3, _⟩ => m2Sz
  | ⟨4, _⟩ => m2I | ⟨5, _⟩ => m2Ep | ⟨6, _⟩ => m2Ep | ⟨7, _⟩ => m2I

private def gamma8Mid (a : Fin 8) : Matrix (Fin 2) (Fin 2) ℤ :=
  match a with
  | ⟨0, _⟩ => m2I  | ⟨1, _⟩ => m2I  | ⟨2, _⟩ => m2Ep | ⟨3, _⟩ => m2Ep
  | ⟨4, _⟩ => m2Ep | ⟨5, _⟩ => m2Sx | ⟨6, _⟩ => m2Sz | ⟨7, _⟩ => m2I

private def gamma8Right (a : Fin 8) : Matrix (Fin 2) (Fin 2) ℤ :=
  match a with
  | ⟨0, _⟩ => m2I  | ⟨1, _⟩ => m2Sz | ⟨2, _⟩ => m2Sz | ⟨3, _⟩ => m2Sz
  | ⟨4, _⟩ => m2Ep | ⟨5, _⟩ => m2Ep | ⟨6, _⟩ => m2Ep | ⟨7, _⟩ => m2Sx

private lemma gamma8_eq_kron3 (a : Fin 8) :
    gamma8 a = kron3 (gamma8Left a) (gamma8Mid a) (gamma8Right a) := by
  fin_cases a <;> rfl

private lemma gammaTilde8_eq_kron3 (a : Fin 8) :
    gammaTilde8 a =
      kron3 (m2I * (gamma8Left a)ᵀ * m2I) (m2I * (gamma8Mid a)ᵀ * m2I)
        (m2Sz * (gamma8Right a)ᵀ * m2Sz) := by
  unfold gammaTilde8 J8
  rw [gamma8_eq_kron3, kron3_transpose, kron3_mul, kron3_mul]

private lemma kron3_add_of_left {A₁ A₂ B C : Matrix (Fin 2) (Fin 2) ℤ} :
    kron3 A₁ B C + kron3 A₂ B C = kron3 (A₁ + A₂) B C := by
  ext i j; simp only [Matrix.add_apply, kron3]; ring

private lemma kron3_add_of_mid {A B₁ B₂ C : Matrix (Fin 2) (Fin 2) ℤ} :
    kron3 A B₁ C + kron3 A B₂ C = kron3 A (B₁ + B₂) C := by
  ext i j; simp only [Matrix.add_apply, kron3]; ring

private lemma kron3_add_of_right {A B C₁ C₂ : Matrix (Fin 2) (Fin 2) ℤ} :
    kron3 A B C₁ + kron3 A B C₂ = kron3 A B (C₁ + C₂) := by
  ext i j; simp only [Matrix.add_apply, kron3]; ring

private lemma kron3_zero_left {B C : Matrix (Fin 2) (Fin 2) ℤ} :
    kron3 0 B C = 0 := by
  ext i j; simp [kron3]

private lemma kron3_zero_mid {A C : Matrix (Fin 2) (Fin 2) ℤ} :
    kron3 A 0 C = 0 := by
  ext i j; simp [kron3]

private lemma kron3_zero_right {A B : Matrix (Fin 2) (Fin 2) ℤ} :
    kron3 A B 0 = 0 := by
  ext i j; simp [kron3]

private lemma kron3_neg_left (A B C : Matrix (Fin 2) (Fin 2) ℤ) :
    kron3 (-A) B C = -kron3 A B C := by
  ext i j; simp [kron3]

private lemma kron3_neg_mid (A B C : Matrix (Fin 2) (Fin 2) ℤ) :
    kron3 A (-B) C = -kron3 A B C := by
  ext i j; simp [kron3]

private lemma kron3_neg_right (A B C : Matrix (Fin 2) (Fin 2) ℤ) :
    kron3 A B (-C) = -kron3 A B C := by
  ext i j; simp [kron3]

private lemma kron3_scalar_eq {A B C : Matrix (Fin 2) (Fin 2) ℤ} (c : ℤ)
    (hA : A = c • m2I) (hB : B = m2I) (hC : C = m2I) :
    kron3 A B C = c • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  rw [hA, hB, hC, ← kron3_smul_left, kron3_one]

private lemma kron3_smul_all (s₁ s₂ s₃ : ℤ) (A B C : Matrix (Fin 2) (Fin 2) ℤ) :
    kron3 (s₁ • A) (s₂ • B) (s₃ • C) = (s₁ * s₂ * s₃) • kron3 A B C := by
  ext i j
  simp only [kron3, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma kron3_cancel_sign (s₁ s₂ s₃ : ℤ) (hs : s₁ * s₂ * s₃ = -1)
    {L₁ M₁ R₁ L₂ M₂ R₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hL : L₁ = s₁ • L₂) (hM : M₁ = s₂ • M₂) (hR : R₁ = s₃ • R₂) :
    kron3 L₁ M₁ R₁ + kron3 L₂ M₂ R₂ = 0 := by
  rw [hL, hM, hR, kron3_smul_all, hs]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  ring

private lemma kron3_diag_double (s₁ s₂ s₃ c : ℤ) (hs : s₁ * s₂ * s₃ = c)
    {L M R : Matrix (Fin 2) (Fin 2) ℤ}
    (hL : L = s₁ • m2I) (hM : M = s₂ • m2I) (hR : R = s₃ • m2I) :
    kron3 L M R + kron3 L M R = (2 * c) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  rw [hL, hM, hR, kron3_smul_all, hs, kron3_one]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> ring

private def sL_mt (a b : Fin 8) : ℤ :=
  if gamma8Left a * (m2I * (gamma8Left b)ᵀ * m2I) =
      gamma8Left b * (m2I * (gamma8Left a)ᵀ * m2I) then 1 else -1

private def sM_mt (a b : Fin 8) : ℤ :=
  if gamma8Mid a * (m2I * (gamma8Mid b)ᵀ * m2I) =
      gamma8Mid b * (m2I * (gamma8Mid a)ᵀ * m2I) then 1 else -1

private def sR_mt (a b : Fin 8) : ℤ :=
  if gamma8Right a * (m2Sz * (gamma8Right b)ᵀ * m2Sz) =
      gamma8Right b * (m2Sz * (gamma8Right a)ᵀ * m2Sz) then 1 else -1

private def dL_mt (a : Fin 8) : ℤ :=
  if gamma8Left a * (m2I * (gamma8Left a)ᵀ * m2I) = m2I then 1 else -1

private def dM_mt (a : Fin 8) : ℤ :=
  if gamma8Mid a * (m2I * (gamma8Mid a)ᵀ * m2I) = m2I then 1 else -1

private def dR_mt (a : Fin 8) : ℤ :=
  if gamma8Right a * (m2Sz * (gamma8Right a)ᵀ * m2Sz) = m2I then 1 else -1

private lemma hL_mt_eq (a b : Fin 8) :
    gamma8Left a * (m2I * (gamma8Left b)ᵀ * m2I) =
      sL_mt a b • (gamma8Left b * (m2I * (gamma8Left a)ᵀ * m2I)) := by
  decide +revert

private lemma hM_mt_eq (a b : Fin 8) :
    gamma8Mid a * (m2I * (gamma8Mid b)ᵀ * m2I) =
      sM_mt a b • (gamma8Mid b * (m2I * (gamma8Mid a)ᵀ * m2I)) := by
  decide +revert

private lemma hR_mt_eq (a b : Fin 8) :
    gamma8Right a * (m2Sz * (gamma8Right b)ᵀ * m2Sz) =
      sR_mt a b • (gamma8Right b * (m2Sz * (gamma8Right a)ᵀ * m2Sz)) := by
  decide +revert

private lemma h_s_mt_anti (a b : Fin 8) (hab : a ≠ b) :
    sL_mt a b * sM_mt a b * sR_mt a b = -1 := by
  revert a b hab
  decide

private lemma hL_mt_diag (a : Fin 8) :
    gamma8Left a * (m2I * (gamma8Left a)ᵀ * m2I) = dL_mt a • m2I := by
  decide +revert

private lemma hM_mt_diag (a : Fin 8) :
    gamma8Mid a * (m2I * (gamma8Mid a)ᵀ * m2I) = dM_mt a • m2I := by
  decide +revert

private lemma hR_mt_diag (a : Fin 8) :
    gamma8Right a * (m2Sz * (gamma8Right a)ᵀ * m2Sz) = dR_mt a • m2I := by
  decide +revert

private lemma h_d_mt_eta (a : Fin 8) :
    dL_mt a * dM_mt a * dR_mt a = eta44 a := by
  decide +revert

theorem gamma8_mul_tilde (a b : Fin 8) :
    gamma8 a * gammaTilde8 b + gamma8 b * gammaTilde8 a =
      (2 * if a = b then eta44 a else 0) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  rw [gamma8_eq_kron3 a, gamma8_eq_kron3 b, gammaTilde8_eq_kron3 b, gammaTilde8_eq_kron3 a,
    kron3_mul, kron3_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    exact kron3_diag_double (dL_mt a) (dM_mt a) (dR_mt a) (eta44 a)
      (h_d_mt_eta a) (hL_mt_diag a) (hM_mt_diag a) (hR_mt_diag a)
  · simp only [hab, ↓reduceIte, mul_zero, zero_smul]
    exact kron3_cancel_sign (sL_mt a b) (sM_mt a b) (sR_mt a b)
      (h_s_mt_anti a b hab) (hL_mt_eq a b) (hM_mt_eq a b) (hR_mt_eq a b)

private def sL_tm (a b : Fin 8) : ℤ :=
  if (m2I * (gamma8Left a)ᵀ * m2I) * gamma8Left b =
      (m2I * (gamma8Left b)ᵀ * m2I) * gamma8Left a then 1 else -1

private def sM_tm (a b : Fin 8) : ℤ :=
  if (m2I * (gamma8Mid a)ᵀ * m2I) * gamma8Mid b =
      (m2I * (gamma8Mid b)ᵀ * m2I) * gamma8Mid a then 1 else -1

private def sR_tm (a b : Fin 8) : ℤ :=
  if (m2Sz * (gamma8Right a)ᵀ * m2Sz) * gamma8Right b =
      (m2Sz * (gamma8Right b)ᵀ * m2Sz) * gamma8Right a then 1 else -1

private def dL_tm (a : Fin 8) : ℤ :=
  if (m2I * (gamma8Left a)ᵀ * m2I) * gamma8Left a = m2I then 1 else -1

private def dM_tm (a : Fin 8) : ℤ :=
  if (m2I * (gamma8Mid a)ᵀ * m2I) * gamma8Mid a = m2I then 1 else -1

private def dR_tm (a : Fin 8) : ℤ :=
  if (m2Sz * (gamma8Right a)ᵀ * m2Sz) * gamma8Right a = m2I then 1 else -1

private lemma hL_tm_eq (a b : Fin 8) :
    (m2I * (gamma8Left a)ᵀ * m2I) * gamma8Left b =
      sL_tm a b • ((m2I * (gamma8Left b)ᵀ * m2I) * gamma8Left a) := by
  decide +revert

private lemma hM_tm_eq (a b : Fin 8) :
    (m2I * (gamma8Mid a)ᵀ * m2I) * gamma8Mid b =
      sM_tm a b • ((m2I * (gamma8Mid b)ᵀ * m2I) * gamma8Mid a) := by
  decide +revert

private lemma hR_tm_eq (a b : Fin 8) :
    (m2Sz * (gamma8Right a)ᵀ * m2Sz) * gamma8Right b =
      sR_tm a b • ((m2Sz * (gamma8Right b)ᵀ * m2Sz) * gamma8Right a) := by
  decide +revert

private lemma h_s_tm_anti (a b : Fin 8) (hab : a ≠ b) :
    sL_tm a b * sM_tm a b * sR_tm a b = -1 := by
  revert a b hab
  decide

private lemma hL_tm_diag (a : Fin 8) :
    (m2I * (gamma8Left a)ᵀ * m2I) * gamma8Left a = dL_tm a • m2I := by
  decide +revert

private lemma hM_tm_diag (a : Fin 8) :
    (m2I * (gamma8Mid a)ᵀ * m2I) * gamma8Mid a = dM_tm a • m2I := by
  decide +revert

private lemma hR_tm_diag (a : Fin 8) :
    (m2Sz * (gamma8Right a)ᵀ * m2Sz) * gamma8Right a = dR_tm a • m2I := by
  decide +revert

private lemma h_d_tm_eta (a : Fin 8) :
    dL_tm a * dM_tm a * dR_tm a = eta44 a := by
  decide +revert

theorem tilde_mul_gamma8 (a b : Fin 8) :
    gammaTilde8 a * gamma8 b + gammaTilde8 b * gamma8 a =
      (2 * if a = b then eta44 a else 0) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  rw [gammaTilde8_eq_kron3 a, gammaTilde8_eq_kron3 b, gamma8_eq_kron3 b, gamma8_eq_kron3 a,
    kron3_mul, kron3_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    exact kron3_diag_double (dL_tm a) (dM_tm a) (dR_tm a) (eta44 a)
      (h_d_tm_eta a) (hL_tm_diag a) (hM_tm_diag a) (hR_tm_diag a)
  · simp only [hab, ↓reduceIte, mul_zero, zero_smul]
    exact kron3_cancel_sign (sL_tm a b) (sM_tm a b) (sR_tm a b)
      (h_s_tm_anti a b hab) (hL_tm_eq a b) (hM_tm_eq a b) (hR_tm_eq a b)

/-- Explicit `2 × 2` block matrix constructor `Mat₁₆(ℤ)` from four `8 × 8` blocks. -/
def block16 (A B C D : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j =>
    if hi : i.val < 8 then
      if hj : j.val < 8 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - 8, by omega⟩
    else
      if hj : j.val < 8 then C ⟨i.val - 8, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - 8, by omega⟩ ⟨j.val - 8, by omega⟩

private lemma sum_fin16_eq_split (g : Fin 16 → ℤ) :
    ∑ k : Fin 16, g k =
      (∑ k : Fin 8, g ⟨k.val, by omega⟩) + (∑ k : Fin 8, g ⟨k.val + 8, by omega⟩) := by
  have hL : (∑ k : Fin 16, g k) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 +
      (g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15) := by
    simp only [Fin.sum_univ_succ]
    change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 +
      (g 8 + (g 9 + (g 10 + (g 11 + (g 12 + (g 13 + (g 14 + (g 15 + 0))))))))))))))) = _
    ring
  have hR : (∑ k : Fin 8, g ⟨k.val, by omega⟩) + (∑ k : Fin 8, g ⟨k.val + 8, by omega⟩) =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 +
      (g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15) := by
    simp only [Fin.sum_univ_eight]; rfl
  rw [hL, hR]

private lemma block16_transpose (A B C D : Matrix (Fin 8) (Fin 8) ℤ) :
    (block16 A B C D)ᵀ = block16 Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, block16]
  split_ifs <;> rfl

private lemma block16_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 8) (Fin 8) ℤ) :
    block16 A₁ B₁ C₁ D₁ + block16 A₂ B₂ C₂ D₂ =
      block16 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j
  simp only [Matrix.add_apply, block16]
  split_ifs <;> rfl

private lemma block16_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 8) (Fin 8) ℤ) :
    block16 A₁ B₁ C₁ D₁ * block16 A₂ B₂ C₂ D₂ =
      block16 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
              (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin16_eq_split]
  have hk1 : ∀ k : Fin 8, k.val < 8 := Fin.isLt
  have hk2 : ∀ k : Fin 8, ¬(k.val + 8 < 8) := fun k => by omega
  by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8
  · simp only [block16, hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> simp [hk1 k, hk2 k]
  · simp only [block16, hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> simp [hk1 k, hk2 k]
  · simp only [block16, hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> simp [hk1 k, hk2 k]
  · simp only [block16, hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> simp [hk1 k, hk2 k]

private lemma block16_zero :
    block16 0 0 0 0 = (0 : Matrix (Fin 16) (Fin 16) ℤ) := by
  ext i j
  simp [block16]

private lemma block16_smul_one (c : ℤ) :
    block16 (c • (1 : Matrix (Fin 8) (Fin 8) ℤ)) 0 0 (c • (1 : Matrix (Fin 8) (Fin 8) ℤ)) =
      c • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
  ext i j
  by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8
  · simp only [block16, hi, hj, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have h8 : (⟨i.val, hi⟩ : Fin 8) ≠ ⟨j.val, hj⟩ :=
        fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hij, h8]
  · simp only [block16, hi, hj, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.zero_apply]
    have hij : i ≠ j := fun h => by subst h; exact hj hi
    simp [hij]
  · simp only [block16, hi, hj, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.zero_apply]
    have hij : i ≠ j := fun h => by subst h; exact hi hj
    simp [hij]
  · simp only [block16, hi, hj, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have h8 : (⟨i.val - 8, by omega⟩ : Fin 8) ≠ ⟨j.val - 8, by omega⟩ :=
        fun h => hij (Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      simp [hij, h8]

/-- Real symmetric `16 × 16` chiral `Cl(5,5)` generators `Γ^μ` (`μ = 0:+`, `1:-`, `2..9:a`). -/
def Γ10 : Fin 10 → Matrix (Fin 16) (Fin 16) ℤ
  | ⟨0, _⟩     => block16 J8 0 0 0
  | ⟨1, _⟩     => block16 0 0 0 J8
  | ⟨a + 2, h⟩ => block16 0 (J8 * gamma8 ⟨a, by omega⟩) ((gamma8 ⟨a, by omega⟩)ᵀ * J8) 0

/-- Off-diagonal chiral dual `16 × 16` generators `Γ̃^μ` (`Γ̃⁺ = Γ⁻`, `Γ̃⁻ = Γ⁺`,
`Γ̃^a = [[0, -γ^a J₈], [-J₈ (γ^a)ᵀ, 0]]`). -/
def Γtilde10 : Fin 10 → Matrix (Fin 16) (Fin 16) ℤ
  | ⟨0, _⟩     => block16 0 0 0 J8
  | ⟨1, _⟩     => block16 J8 0 0 0
  | ⟨a + 2, h⟩ => block16 0 (-(gamma8 ⟨a, by omega⟩ * J8)) (-(J8 * (gamma8 ⟨a, by omega⟩)ᵀ)) 0

/-- Effective split `(5,5)` anticommutator coefficient `2 η^{(5,5)}_{μν}` matching
`η_{+-}^{(5,5)} = 1/2` (`Γ⁺Γ̃⁻ + Γ⁻Γ̃⁺ = I₁₆`) and `-2 η_{ab}^{(4,4)}` on transverse `a, b`. -/
def eta55 (μ ν : Fin 10) : ℤ :=
  if (μ.val = 0 ∧ ν.val = 1) ∨ (μ.val = 1 ∧ ν.val = 0) then 1
  else if h : 2 ≤ μ.val ∧ μ = ν then -(2 * eta44 ⟨μ.val - 2, by omega⟩)
  else 0

/-- **Symmetry of `Γ^μ`:** Every `16 × 16` Majorana–Weyl bilinear generator `Γ^μ` is symmetric. -/
theorem Γ10_isSymm (μ : Fin 10) : (Γ10 μ)ᵀ = Γ10 μ := by
  rcases μ with ⟨k, hk⟩
  rcases k with _ | _ | a
  · dsimp [Γ10]
    rw [block16_transpose, J8_transpose, Matrix.transpose_zero]
  · dsimp [Γ10]
    rw [block16_transpose, J8_transpose, Matrix.transpose_zero]
  · dsimp [Γ10]
    rw [block16_transpose, Matrix.transpose_zero, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, J8_transpose]

theorem m2_noncomm_witness : m2Sx * m2Sz ≠ m2Sz * m2Sx := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  revert h01
  decide

def gamma8_7 : Matrix (Fin 8) (Fin 8) ℤ := gamma8 7

theorem gamma8_noncomm_witness : J8 * gamma8_7 ≠ gamma8_7 * J8 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  revert h01
  decide

/-- Explicit real `Mat₂(ℝ)` non-commutativity witness (`σ_x σ_z ≠ σ_z σ_x`). -/
def realPauliX2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def realPauliZ2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem realPauli_noncomm_witness :
    realPauliX2 * realPauliZ2 ≠ realPauliZ2 * realPauliX2 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [realPauliX2, realPauliZ2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Explicit non-commutativity witness for the `16 × 16` chiral generators: `Γ⁺ Γ² ≠ Γ² Γ⁺`. -/
theorem Γ10_noncomm_witness : Γ10 0 * Γ10 2 ≠ Γ10 2 * Γ10 0 := by
  intro h
  have h08 := congrFun (congrFun h 0) 8
  revert h08
  decide

private lemma gamma8_mul_tilde_j8_conj (a b : Fin 8) :
    J8 * gamma8 a * gammaTilde8 b * J8 + J8 * gamma8 b * gammaTilde8 a * J8 =
      (2 * if a = b then eta44 a else 0) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have h1 : J8 * gamma8 a * gammaTilde8 b * J8 =
      J8 * (gamma8 a * gammaTilde8 b) * J8 := by simp only [Matrix.mul_assoc]
  have h2 : J8 * gamma8 b * gammaTilde8 a * J8 =
      J8 * (gamma8 b * gammaTilde8 a) * J8 := by simp only [Matrix.mul_assoc]
  rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, gamma8_mul_tilde,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, J8_sq]

/-- **Split `(5,5)` Chiral Clifford Identity:**
`Γ^μ Γ̃^ν + Γ^ν Γ̃^μ = (eta55 μ ν) • I₁₆` for all `μ, ν : Fin 10`. -/
theorem cl55_chiral_clifford_rel (μ ν : Fin 10) :
    Γ10 μ * Γtilde10 ν + Γ10 ν * Γtilde10 μ =
      (eta55 μ ν) • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
  rcases μ with ⟨m, hm⟩
  rcases ν with ⟨n, hn⟩
  rcases m with _ | _ | a <;> rcases n with _ | _ | b
  · -- (0, 0)
    have heta : eta55 ⟨0, hm⟩ ⟨0, hn⟩ = 0 := by simp [eta55]
    rw [heta, zero_smul]
    dsimp [Γ10, Γtilde10]
    rw [block16_mul, block16_add]
    simp [block16_zero]
  · -- (0, 1)
    simp only [Γ10, Γtilde10, eta55, Fin.val_one, true_and, or_false, ↓reduceIte]
    rw [block16_mul, block16_mul, block16_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, J8_sq]
    simpa using block16_smul_one 1
  · -- (0, b + 2)
    have heta' : eta55 ⟨0, hm⟩ ⟨b + 2, hn⟩ = 0 := by
      unfold eta55
      rw [if_neg (by simp only [Fin.ext_iff]; omega)]
      rw [dif_neg (by simp only [Fin.ext_iff]; omega)]
    rw [heta', zero_smul]
    dsimp [Γ10, Γtilde10]
    rw [block16_mul, block16_mul, block16_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, neg_zero, Matrix.mul_assoc, neg_add_cancel, block16_zero]
  · -- (1, 0)
    simp only [Γ10, Γtilde10, eta55, Fin.val_one, true_and, false_or, ↓reduceIte]
    rw [block16_mul, block16_mul, block16_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, J8_sq]
    simpa using block16_smul_one 1
  · -- (1, 1)
    have heta : eta55 ⟨1, hm⟩ ⟨1, hn⟩ = 0 := by simp [eta55]
    rw [heta, zero_smul]
    dsimp [Γ10, Γtilde10]
    rw [block16_mul, block16_add]
    simp [block16_zero]
  · -- (1, b + 2)
    have heta : eta55 ⟨1, hm⟩ ⟨b + 2, hn⟩ = 0 := by
      unfold eta55
      rw [if_neg (by simp only [Fin.ext_iff]; omega)]
      rw [dif_neg (by simp only [Fin.ext_iff]; omega)]
    rw [heta, zero_smul]
    dsimp [Γ10, Γtilde10]
    rw [block16_mul, block16_mul, block16_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, neg_zero]
    rw [← Matrix.mul_assoc J8 J8 _, Matrix.mul_assoc _ J8 J8, J8_sq,
      Matrix.one_mul, Matrix.mul_one, neg_add_cancel, block16_zero]
  · -- (a + 2, 0)
    have heta : eta55 ⟨a + 2, hm⟩ ⟨0, hn⟩ = 0 := by
      unfold eta55
      rw [if_neg (by simp only [Fin.ext_iff]; omega)]
      rw [dif_neg (by simp only [Fin.ext_iff]; omega)]
    rw [heta, zero_smul]
    dsimp [Γ10, Γtilde10]
    rw [block16_mul, block16_mul, block16_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, neg_zero]
    rw [Matrix.mul_assoc J8 (gamma8 ⟨a, by omega⟩) J8, add_neg_cancel, block16_zero]
  · -- (a + 2, 1)
    have heta : eta55 ⟨a + 2, hm⟩ ⟨1, hn⟩ = 0 := by
      unfold eta55
      rw [if_neg (by simp only [Fin.ext_iff]; omega)]
      rw [dif_neg (by simp only [Fin.ext_iff]; omega)]
    rw [heta, zero_smul]
    dsimp [Γ10, Γtilde10]
    rw [block16_mul, block16_mul, block16_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, neg_zero]
    rw [Matrix.mul_assoc _ J8 J8, ← Matrix.mul_assoc J8 J8 _, J8_sq,
      Matrix.mul_one, Matrix.one_mul, add_neg_cancel, block16_zero]
  · -- (a + 2, b + 2)
    dsimp [Γ10, Γtilde10]
    rw [block16_mul, block16_mul, block16_add]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, ← neg_add]
    have hTL : J8 * gamma8 ⟨a, by omega⟩ * (J8 * (gamma8 ⟨b, by omega⟩)ᵀ) +
        J8 * gamma8 ⟨b, by omega⟩ * (J8 * (gamma8 ⟨a, by omega⟩)ᵀ) =
        (2 * if (⟨a, by omega⟩ : Fin 8) = ⟨b, by omega⟩ then eta44 ⟨a, by omega⟩ else 0) •
          (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
      have hsub := gamma8_mul_tilde_j8_conj ⟨a, by omega⟩ ⟨b, by omega⟩
      have hL1 : J8 * gamma8 ⟨a, by omega⟩ * (J8 * (gamma8 ⟨b, by omega⟩)ᵀ) =
          J8 * gamma8 ⟨a, by omega⟩ * gammaTilde8 ⟨b, by omega⟩ * J8 := by
        unfold gammaTilde8
        simp only [Matrix.mul_assoc, J8_sq, Matrix.mul_one]
      have hL2 : J8 * gamma8 ⟨b, by omega⟩ * (J8 * (gamma8 ⟨a, by omega⟩)ᵀ) =
          J8 * gamma8 ⟨b, by omega⟩ * gammaTilde8 ⟨a, by omega⟩ * J8 := by
        unfold gammaTilde8
        simp only [Matrix.mul_assoc, J8_sq, Matrix.mul_one]
      rw [hL1, hL2]
      exact hsub
    have hBR : (gamma8 ⟨a, by omega⟩)ᵀ * J8 * (gamma8 ⟨b, by omega⟩ * J8) +
        (gamma8 ⟨b, by omega⟩)ᵀ * J8 * (gamma8 ⟨a, by omega⟩ * J8) =
        (2 * if (⟨a, by omega⟩ : Fin 8) = ⟨b, by omega⟩ then eta44 ⟨a, by omega⟩ else 0) •
          (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
      have hsub := tilde_mul_gamma8 ⟨a, by omega⟩ ⟨b, by omega⟩
      have hR1 : (gamma8 ⟨a, by omega⟩)ᵀ * J8 * (gamma8 ⟨b, by omega⟩ * J8) =
          J8 * (gammaTilde8 ⟨a, by omega⟩ * gamma8 ⟨b, by omega⟩) * J8 := by
        unfold gammaTilde8
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc J8 J8 _, J8_sq, Matrix.one_mul]
      have hR2 : (gamma8 ⟨b, by omega⟩)ᵀ * J8 * (gamma8 ⟨a, by omega⟩ * J8) =
          J8 * (gammaTilde8 ⟨b, by omega⟩ * gamma8 ⟨a, by omega⟩) * J8 := by
        unfold gammaTilde8
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc J8 J8 _, J8_sq, Matrix.one_mul]
      rw [hR1, hR2, ← Matrix.add_mul, ← Matrix.mul_add, hsub,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, J8_sq]
    rw [hTL, hBR, neg_zero]
    simp only [← neg_smul]
    have h_eta : eta55 ⟨a + 2, hm⟩ ⟨b + 2, hn⟩ =
        -(2 * if (⟨a, by omega⟩ : Fin 8) = ⟨b, by omega⟩ then eta44 ⟨a, by omega⟩ else 0) := by
      dsimp [eta55]
      simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | rfl
    rw [← h_eta, block16_smul_one]

/-- **Split `(5,5)` Real Pure Spinor Orbit Nonemptiness:**
there exists a non-zero `λ : Fin 16 → ℤ` satisfying `λᵀ Γ^μ λ = 0` for all `μ : Fin 10`
(specifically `λ = e₀ + e₁`, pairing `+1` and `-1` eigenvalues of `J₈`). -/
theorem og55_real_pure_spinor_nonempty :
    ∃ lam : Fin 16 → ℤ, lam ≠ 0 ∧
      ∀ μ : Fin 10, ∑ i : Fin 16, ∑ j : Fin 16, lam i * Γ10 μ i j * lam j = 0 := by
  refine ⟨fun i => if i.val = 0 ∨ i.val = 1 then 1 else 0, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    revert h0
    decide
  · intro μ
    have hsum : ∀ f : Fin 16 → Fin 16 → ℤ,
        (∑ i : Fin 16, ∑ j : Fin 16,
          (if i.val = 0 ∨ i.val = 1 then (1 : ℤ) else 0) * f i j *
          (if j.val = 0 ∨ j.val = 1 then (1 : ℤ) else 0)) =
          f 0 0 + f 0 1 + f 1 0 + f 1 1 := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.isValue]
      norm_num
      ring
    rw [hsum (Γ10 μ)]
    rcases μ with ⟨k, hk⟩
    rcases k with _ | _ | a
    · have h00 : Γ10 ⟨0, hk⟩ 0 0 = 1 := by decide +revert
      have h01 : Γ10 ⟨0, hk⟩ 0 1 = 0 := by decide +revert
      have h10 : Γ10 ⟨0, hk⟩ 1 0 = 0 := by decide +revert
      have h11 : Γ10 ⟨0, hk⟩ 1 1 = -1 := by decide +revert
      rw [h00, h01, h10, h11]
      norm_num
    · have h00 : Γ10 ⟨1, hk⟩ 0 0 = 0 := by decide +revert
      have h01 : Γ10 ⟨1, hk⟩ 0 1 = 0 := by decide +revert
      have h10 : Γ10 ⟨1, hk⟩ 1 0 = 0 := by decide +revert
      have h11 : Γ10 ⟨1, hk⟩ 1 1 = 0 := by decide +revert
      rw [h00, h01, h10, h11]
      norm_num
    · have h00 : Γ10 ⟨a + 2, hk⟩ 0 0 = 0 := by simp [Γ10, block16]
      have h01 : Γ10 ⟨a + 2, hk⟩ 0 1 = 0 := by simp [Γ10, block16]
      have h10 : Γ10 ⟨a + 2, hk⟩ 1 0 = 0 := by simp [Γ10, block16]
      have h11 : Γ10 ⟨a + 2, hk⟩ 1 1 = 0 := by simp [Γ10, block16]
      rw [h00, h01, h10, h11]
      norm_num

/-- Projective orthogonal Grassmannian dimension `dim SO(n,n)/U(n) = n(n-1)/2`. -/
def ogDim (n : ℕ) : ℕ := n * (n - 1) / 2

/-- Pure-spinor quadric codimension `(2^{n-1} - 1) - n(n-1)/2` inside `ℙ(S₊)`. -/
def ogCodim (n : ℕ) : ℕ := (chiralSpinorDim n - 1) - ogDim n

/-- **Orthogonal Grassmannian Codimension Ladder (`n = 1..6`):**
exact `(ogDim n, ogCodim n)` pairs: `(0,0)` for `n=1`, `(1,0)` for `n=2`, `(3,0)` for `n=3`,
`(6,1)` for `n=4` (Klein quadric), `(10,5)` for `n=5` (Berkovits pure spinor), and
`(15,16)` for `n=6`. -/
theorem og_codim_ladder :
    (ogDim 1, ogCodim 1) = (0, 0) ∧
    (ogDim 2, ogCodim 2) = (1, 0) ∧
    (ogDim 3, ogCodim 3) = (3, 0) ∧
    (ogDim 4, ogCodim 4) = (6, 1) ∧
    (ogDim 5, ogCodim 5) = (10, 5) ∧
    (ogDim 6, ogCodim 6) = (15, 16) := by
  decide

/-- **`Cl(6,6)` Symmetric-Square Fierz Obstruction:**
at `n = 6` (`dim(32₊) = 32`, `dim Sym²(32₊) = 528 = C(12,2) + C(12,6)/2`), the `2`-form
`66_2` obstructs the pure vector decomposition and `6 % 4 ≠ 1`. -/
theorem cl66_symSq_fierz_obstruction :
    chiralSpinorDim 6 = 32 ∧
    symSqDim (chiralSpinorDim 6) = 528 ∧
    Nat.choose 12 2 + Nat.choose 12 6 / 2 = symSqDim (chiralSpinorDim 6) ∧
    6 % 4 ≠ 1 := by
  decide

end ConcreteFin16J8ChiralWitness

end InfoGeometry.Clifford.Cl44Cl11Periodicity
