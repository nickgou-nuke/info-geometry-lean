/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Berggren Complex-Momentum Basis & Indefinite Krein Completeness

Formalizes finite-dimensional Berggren (Gamow) complex-momentum basis structures over `ℂ`:

1. **Non-Conjugated Transpose c-Product `cInner`**:
   - Bilinear symmetric form `cInner u v = ∑ i, u i * v i` (no complex conjugation), admitting
     nontrivial isotropic vectors (`cInner ![1, I] ![1, I] = 0`).
   - Complex-symmetric Hamiltonians (`Hᵀ = H`) are symmetric with respect to `cInner`, yielding
     exact biorthogonality `cInner u v = 0` for distinct complex eigenvalues `E₁ ≠ E₂`.
2. **Three-Sector `(B, R, C)` Resolution of Identity**:
   - `BerggrenThreeSectorResolution n` packages bound (`P_B`), Gamow resonance (`P_R`), and
     complex continuum (`P_C`) mutually orthogonal idempotents summing to `1`, with constructive
     3-sector inhabitant `defaultBerggrenResolution`.
   - Proves vector and `cInner` completeness decompositions across `(B, R, C)` and biorthogonal
     modal resolution `R * Lᵀ = 1`.
3. **Non-Hermitian Krein `J`-Self-Adjointness**:
   - Indefinite sesquilinear Krein pairing `kreinInner J u v = star u ⬝ᵥ (J *ᵥ v)` with
     Hermitian involution `Jᴴ = J`, `J * J = 1` (distinguished from any Hilbert majorant).
   - `krein_zero_norm_of_nonreal_eigenvalue`: any eigenvector of a `J`-self-adjoint operator
     (`J * H = Hᴴ * J`) with non-real eigenvalue (`E.im ≠ 0`) has zero Krein norm
     `kreinInner J u u = 0`.
4. **Concrete `2 × 2` Gamow / Anti-Gamow Pole Witness & T16 Non-Commutativity Witnesses**:
   - `H_gamow = !![1, I; I, 1]` with `J = !![1, 0; 0, -1]` satisfies `Hᵀ = H`, `J * H = Hᴴ * J`,
     possesses conjugate Gamow/anti-Gamow poles `1 - I` and `1 + I`, satisfies `cInner`
     biorthogonality, and has `kreinInner J u_- u_- = 0`.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.BerggrenKreinCompleteness

open Matrix

section ComplexSymmetricCProduct

/-- Non-conjugated Berggren c-product `⟨u | v⟩_c = ∑ i, u i * v i` (bilinear, transpose-based). -/
def cInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  u ⬝ᵥ v

theorem cInner_symm {n : ℕ} (u v : Fin n → ℂ) :
    cInner u v = cInner v u :=
  dotProduct_comm u v

theorem cInner_add_left {n : ℕ} (u v w : Fin n → ℂ) :
    cInner (u + v) w = cInner u w + cInner v w :=
  add_dotProduct u v w

theorem cInner_smul_left {n : ℕ} (a : ℂ) (u v : Fin n → ℂ) :
    cInner (a • u) v = a * cInner u v :=
  smul_dotProduct a u v

theorem cInner_smul_right {n : ℕ} (a : ℂ) (u v : Fin n → ℂ) :
    cInner u (a • v) = a * cInner u v :=
  dotProduct_smul a u v

/-- Explicit nontrivial isotropic vector under `cInner`: `u = (1, i) ≠ 0` yet `cInner u u = 0`,
demonstrating that `cInner` is an indefinite symmetric bilinear form rather than a Hilbert
inner product. -/
theorem cInner_isotropic_witness :
    ∃ u : Fin 2 → ℂ, u ≠ 0 ∧ cInner u u = 0 := by
  refine ⟨![1, Complex.I], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · simp [cInner, dotProduct, Fin.sum_univ_two, Complex.I_mul_I]

theorem cInner_mulVec_transpose {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    cInner (Hᵀ *ᵥ u) v = cInner u (H *ᵥ v) := by
  unfold cInner
  rw [mulVec_transpose, dotProduct_mulVec]

/-- Complex-symmetric operators (`Hᵀ = H`) are symmetric with respect to `cInner`. -/
theorem cInner_mulVec_symm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : Hᵀ = H) (u v : Fin n → ℂ) :
    cInner (H *ᵥ u) v = cInner u (H *ᵥ v) := by
  calc
    cInner (H *ᵥ u) v = cInner (Hᵀ *ᵥ u) v := by rw [hH]
    _ = cInner u (H *ᵥ v) := cInner_mulVec_transpose H u v

/-- **Berggren Biorthogonality Theorem**: eigenvectors of a complex-symmetric Hamiltonian
`Hᵀ = H` corresponding to distinct complex eigenvalues `E₁ ≠ E₂` are `cInner`-orthogonal. -/
theorem berggren_biorthogonal_of_distinct_eigenvalues {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : Hᵀ = H) {u v : Fin n → ℂ} {E₁ E₂ : ℂ}
    (hu : H *ᵥ u = E₁ • u) (hv : H *ᵥ v = E₂ • v) (hE : E₁ ≠ E₂) :
    cInner u v = 0 := by
  have h1 : E₁ * cInner u v = E₂ * cInner u v := by
    calc
      E₁ * cInner u v = cInner (E₁ • u) v := (cInner_smul_left E₁ u v).symm
      _ = cInner (H *ᵥ u) v := by rw [hu]
      _ = cInner u (H *ᵥ v) := cInner_mulVec_symm hH u v
      _ = cInner u (E₂ • v) := by rw [hv]
      _ = E₂ * cInner u v := cInner_smul_right E₂ u v
  have hdiff : (E₁ - E₂) * cInner u v = 0 := by
    calc
      (E₁ - E₂) * cInner u v = E₁ * cInner u v - E₂ * cInner u v := by ring
      _ = 0 := sub_eq_zero.mpr h1
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hE)

end ComplexSymmetricCProduct

section ThreeSectorResolution

/-- Three-sector `(B, R, C)` idempotent resolution of the identity on a finite-dimensional
Berggren space `Fin n → ℂ` (bound states `P_B`, Gamow resonances `P_R`, continuum `P_C`). -/
structure BerggrenThreeSectorResolution (n : ℕ) where
  P_B : Matrix (Fin n) (Fin n) ℂ
  P_R : Matrix (Fin n) (Fin n) ℂ
  P_C : Matrix (Fin n) (Fin n) ℂ
  idem_B : P_B * P_B = P_B
  idem_R : P_R * P_R = P_R
  idem_C : P_C * P_C = P_C
  ortho_BR : P_B * P_R = 0
  ortho_BC : P_B * P_C = 0
  ortho_RC : P_R * P_C = 0
  ortho_RB : P_R * P_B = 0
  ortho_CB : P_C * P_B = 0
  ortho_CR : P_C * P_R = 0
  complete : P_B + P_R + P_C = 1

/-- Constructive 3-sector inhabitant (`n = 3`: 1 bound + 1 Gamow resonance + 1 continuum mode). -/
def defaultBerggrenResolution : BerggrenThreeSectorResolution 3 where
  P_B := Matrix.diagonal ![1, 0, 0]
  P_R := Matrix.diagonal ![0, 1, 0]
  P_C := Matrix.diagonal ![0, 0, 1]
  idem_B := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  idem_R := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  idem_C := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp
  ortho_BR := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; fin_cases i <;> simp
  ortho_BC := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; fin_cases i <;> simp
  ortho_RC := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; fin_cases i <;> simp
  ortho_RB := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; fin_cases i <;> simp
  ortho_CB := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; fin_cases i <;> simp
  ortho_CR := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; fin_cases i <;> simp
  complete := by
    rw [Matrix.diagonal_add, Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp

/-- **Berggren Vector Completeness**: every vector `ψ` decomposes uniquely into `(B, R, C)`
sector components summing to `ψ`. -/
theorem resolution_mulVec_complete {n : ℕ} (res : BerggrenThreeSectorResolution n)
    (ψ : Fin n → ℂ) :
    res.P_B *ᵥ ψ + res.P_R *ᵥ ψ + res.P_C *ᵥ ψ = ψ := by
  calc
    res.P_B *ᵥ ψ + res.P_R *ᵥ ψ + res.P_C *ᵥ ψ
        = (res.P_B + res.P_R + res.P_C) *ᵥ ψ := by
            simp only [add_mulVec]
    _ = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ ψ := by rw [res.complete]
    _ = ψ := one_mulVec ψ

/-- **Berggren `cInner` Completeness**: matrix elements of `cInner φ ψ` partition cleanly across
the `(B, R, C)` sectors. -/
theorem completeness_cInner_decompose {n : ℕ} (res : BerggrenThreeSectorResolution n)
    (φ ψ : Fin n → ℂ) :
    cInner φ ψ =
      cInner φ (res.P_B *ᵥ ψ) + cInner φ (res.P_R *ᵥ ψ) + cInner φ (res.P_C *ᵥ ψ) := by
  unfold cInner
  rw [← dotProduct_add, ← dotProduct_add]
  congr 1
  exact (resolution_mulVec_complete res ψ).symm

/-- When a Hamiltonian `H` commutes with the three sector projectors, it splits orthogonally into
`P_B H P_B + P_R H P_R + P_C H P_C` with zero cross-sector coupling. -/
theorem hamiltonian_sector_split {n : ℕ} (res : BerggrenThreeSectorResolution n)
    (H : Matrix (Fin n) (Fin n) ℂ)
    (hB : H * res.P_B = res.P_B * H)
    (hR : H * res.P_R = res.P_R * H)
    (hC : H * res.P_C = res.P_C * H) :
    H = res.P_B * H * res.P_B + res.P_R * H * res.P_R + res.P_C * H * res.P_C := by
  calc
    H = (res.P_B + res.P_R + res.P_C) * H := by rw [res.complete, one_mul]
    _ = res.P_B * H + res.P_R * H + res.P_C * H := by
        simp only [add_mul]
    _ = res.P_B * (res.P_B * H) + res.P_R * (res.P_R * H) + res.P_C * (res.P_C * H) := by
        rw [← mul_assoc res.P_B, res.idem_B, ← mul_assoc res.P_R, res.idem_R,
          ← mul_assoc res.P_C, res.idem_C]
    _ = res.P_B * (H * res.P_B) + res.P_R * (H * res.P_R) + res.P_C * (H * res.P_C) := by
        rw [hB, hR, hC]
    _ = res.P_B * H * res.P_B + res.P_R * H * res.P_R + res.P_C * H * res.P_C := by
        simp only [mul_assoc]

/-- Biorthogonal modal eigen-decomposition: if `Lᵀ * R = 1`, then `H = R * D * Lᵀ` satisfies
`H * R = R * D` and `Lᵀ * H = D * Lᵀ`. -/
theorem modal_biorthogonal_spectral_eq {n : ℕ}
    (R L D : Matrix (Fin n) (Fin n) ℂ)
    (hLR : Lᵀ * R = 1) :
    let H := R * D * Lᵀ
    H * R = R * D ∧ Lᵀ * H = D * Lᵀ := by
  intro H
  refine ⟨?_, ?_⟩
  · dsimp [H]
    calc (R * D * Lᵀ) * R = R * D * (Lᵀ * R) := by simp only [mul_assoc]
      _ = R * D := by rw [hLR, mul_one]
  · dsimp [H]
    calc Lᵀ * (R * D * Lᵀ) = (Lᵀ * R) * D * Lᵀ := by simp only [mul_assoc]
      _ = D * Lᵀ := by rw [hLR, one_mul]

/-- Biorthogonal modal identity resolution: if `R * Lᵀ = 1`, then `(R * Lᵀ) *ᵥ ψ = ψ`. -/
theorem modal_biorthogonal_identity_resolution {n : ℕ}
    (R L : Matrix (Fin n) (Fin n) ℂ) (hRL : R * Lᵀ = 1) (ψ : Fin n → ℂ) :
    (R * Lᵀ) *ᵥ ψ = ψ := by
  rw [hRL, one_mulVec]

end ThreeSectorResolution

section KreinSelfAdjointness

/-- Indefinite Krein inner product `[u, v]_J = ⟨u | J v⟩ = u* ⬝ᵥ (J *ᵥ v)` with fundamental
symmetry `J` (`Jᴴ = J`, `J² = 1`). This form is indefinite and never positive-definite on
nontrivial indefinite sectors. -/
def kreinInner {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) : ℂ :=
  star u ⬝ᵥ (J *ᵥ v)

theorem kreinInner_smul_right {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (a : ℂ) (u v : Fin n → ℂ) :
    kreinInner J u (a • v) = a * kreinInner J u v := by
  unfold kreinInner
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem kreinInner_smul_left {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ)
    (a : ℂ) (u v : Fin n → ℂ) :
    kreinInner J (a • u) v = star a * kreinInner J u v := by
  unfold kreinInner
  rw [star_smul, smul_dotProduct, smul_eq_mul]

/-- Krein `J`-self-adjointness `J * H = Hᴴ * J`. -/
def IsKreinSelfAdjoint {n : ℕ} (J H : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  J * H = Hᴴ * J

/-- A `J`-self-adjoint operator `H` is symmetric with respect to `kreinInner J`. -/
theorem kreinInner_selfAdjoint_eq {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℂ}
    (hJH : IsKreinSelfAdjoint J H) (u v : Fin n → ℂ) :
    kreinInner J (H *ᵥ u) v = kreinInner J u (H *ᵥ v) := by
  unfold kreinInner
  have h1 : star (H *ᵥ u) = star u ᵥ* Hᴴ := by
    ext i
    simp [vecMul, mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, mul_comm]
  rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← hJH, ← Matrix.mulVec_mulVec]

/-- **Zero Krein Norm of Non-Real Gamow Poles (`krein_zero_norm_of_nonreal_eigenvalue`)**:
any eigenstate `H *ᵥ u = E • u` of a `J`-self-adjoint operator with non-real eigenvalue
`E.im ≠ 0` is strictly Krein-isotropic (`kreinInner J u u = 0`). -/
theorem krein_zero_norm_of_nonreal_eigenvalue {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℂ}
    (hJH : IsKreinSelfAdjoint J H)
    {u : Fin n → ℂ} {E : ℂ} (hu : H *ᵥ u = E • u) (h_nonreal : E.im ≠ 0) :
    kreinInner J u u = 0 := by
  have hsym := kreinInner_selfAdjoint_eq hJH u u
  rw [hu, kreinInner_smul_left, kreinInner_smul_right] at hsym
  have hdiff : (E - star E) * kreinInner J u u = 0 := by
    calc
      (E - star E) * kreinInner J u u = E * kreinInner J u u - star E * kreinInner J u u := by
        ring
      _ = 0 := sub_eq_zero.mpr hsym.symm
  have hEne : E - star E ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, sub_neg_eq_add,
      Complex.zero_im] at him
    apply h_nonreal
    linarith
  exact (mul_eq_zero.mp hdiff).resolve_left hEne

/-- **Krein Biorthogonality of Non-Conjugate Poles**: if `H *ᵥ u = E₁ • u` and `H *ᵥ v = E₂ • v`
for a `J`-self-adjoint operator with `star E₁ ≠ E₂`, then `kreinInner J u v = 0`. -/
theorem krein_biorthogonal_of_nonconjugate_eigenvalues {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℂ}
    (hJH : IsKreinSelfAdjoint J H)
    {u v : Fin n → ℂ} {E₁ E₂ : ℂ}
    (hu : H *ᵥ u = E₁ • u) (hv : H *ᵥ v = E₂ • v) (hE : star E₁ ≠ E₂) :
    kreinInner J u v = 0 := by
  have hsym := kreinInner_selfAdjoint_eq hJH u v
  rw [hu, hv, kreinInner_smul_left, kreinInner_smul_right] at hsym
  have hdiff : (star E₁ - E₂) * kreinInner J u v = 0 := by
    calc
      (star E₁ - E₂) * kreinInner J u v = star E₁ * kreinInner J u v - E₂ * kreinInner J u v := by
        ring
      _ = 0 := sub_eq_zero.mpr hsym
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hE)

end KreinSelfAdjointness

section ConcreteGamowWitness

/-- Concrete `2 × 2` complex-symmetric and `J`-self-adjoint Gamow / anti-Gamow Hamiltonian
`H_gamow = [[1, i], [i, 1]]`. -/
def concreteGamowH : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, Complex.I; Complex.I, 1]

/-- Concrete Krein fundamental symmetry `J = diag(1, -1)`. -/
def concreteKreinJ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Gamow resonance eigenvector `u_- = (1, -1)` with eigenvalue `1 - i`. -/
def gamowPoleVec : Fin 2 → ℂ := ![1, -1]

/-- Anti-Gamow conjugate eigenvector `u_+ = (1, 1)` with eigenvalue `1 + i`. -/
def antiGamowPoleVec : Fin 2 → ℂ := ![1, 1]

theorem concreteGamowH_witness :
    concreteGamowHᵀ = concreteGamowH ∧
    concreteKreinJᴴ = concreteKreinJ ∧
    concreteKreinJ * concreteKreinJ = 1 ∧
    IsKreinSelfAdjoint concreteKreinJ concreteGamowH ∧
    concreteGamowH *ᵥ gamowPoleVec = (1 - Complex.I) • gamowPoleVec ∧
    concreteGamowH *ᵥ antiGamowPoleVec = (1 + Complex.I) • antiGamowPoleVec ∧
    cInner gamowPoleVec antiGamowPoleVec = 0 ∧
    kreinInner concreteKreinJ gamowPoleVec gamowPoleVec = 0 ∧
    kreinInner concreteKreinJ antiGamowPoleVec gamowPoleVec = 2 := by
  have hT : concreteGamowHᵀ = concreteGamowH := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [concreteGamowH, Matrix.transpose_apply]
  have hJh : concreteKreinJᴴ = concreteKreinJ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [concreteKreinJ, Matrix.conjTranspose_apply]
  have hJsq : concreteKreinJ * concreteKreinJ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [concreteKreinJ, Matrix.mul_apply, Fin.sum_univ_two]
  have hJsa : IsKreinSelfAdjoint concreteKreinJ concreteGamowH := by
    unfold IsKreinSelfAdjoint
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [concreteKreinJ, concreteGamowH, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
  have hGm : concreteGamowH *ᵥ gamowPoleVec = (1 - Complex.I) • gamowPoleVec := by
    ext i; fin_cases i <;>
      simp [concreteGamowH, gamowPoleVec, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hGp : concreteGamowH *ᵥ antiGamowPoleVec = (1 + Complex.I) • antiGamowPoleVec := by
    ext i; fin_cases i <;>
      simp [concreteGamowH, antiGamowPoleVec, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hc0 : cInner gamowPoleVec antiGamowPoleVec = 0 := by
    simp [cInner, dotProduct, gamowPoleVec, antiGamowPoleVec, Fin.sum_univ_two]
  have hk0 : kreinInner concreteKreinJ gamowPoleVec gamowPoleVec = 0 := by
    refine krein_zero_norm_of_nonreal_eigenvalue hJsa hGm ?_
    simp
  have hk2 : kreinInner concreteKreinJ antiGamowPoleVec gamowPoleVec = 2 := by
    simp [kreinInner, concreteKreinJ, antiGamowPoleVec, gamowPoleVec, mulVec, dotProduct,
      Fin.sum_univ_two]
    ring
  exact ⟨hT, hJh, hJsq, hJsa, hGm, hGp, hc0, hk0, hk2⟩

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_berggren_noncomm_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem mat3C_berggren_noncomm_witness :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℂ, X * Y ≠ Y * X := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![1, 0, 0; 0, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h01

end ConcreteGamowWitness

end InfoGeometry.Nuclear.BerggrenKreinCompleteness
