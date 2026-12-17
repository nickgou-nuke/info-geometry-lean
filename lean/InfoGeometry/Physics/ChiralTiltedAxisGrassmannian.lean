/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Complex 3D Tilted-Axis Cranking Grassmannian, Chiral Oddness & Hellmann–Feynman Stationarity

This module formalizes the complex Hartree–Fock–Bogoliubov (HFB) Grassmannian geometry and
chiral tilted-axis cranking (3D-TAC) identities over `ℂ` and arbitrary commutative rings:

1. **Complex Bogoliubov Particle–Hole Symmetry (`SigmaX`, `IsComplexHfbProjector`)**:
   - `SigmaX n = fromBlocks 0 1 1 0` on `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ` satisfies
     `SigmaX_sq`, `SigmaX_herm`, and `SigmaX_mul_conj_SigmaX`.
   - `IsComplexHfbProjector` (`R * R = R`, `Rᴴ = R`, `SigmaX n * R.map star * SigmaX n = 1 - R`)
     is inhabited by the vacuum projector and preserved under unitary particle–hole conjugation
     (`isComplexHfbProjector_conj_unitary`).

2. **Real-Carrier `J_y` Obstruction (`trace_purelyImaginary_hermitian_mul_real_symm_eq_zero`)**:
   - Any purely imaginary Hermitian operator `J_y` (`J_yᴴ = J_y`, `J_y.map star = -J_y`) has
     vanishing expectation value `Matrix.trace (J_y * ρ) = 0` against every real symmetric density
     matrix `ρ` (`ρ.map star = ρ`, `ρᵀ = ρ`), proving why genuine 3D-TAC (`⟨J_y⟩ ≠ 0`) requires
     escaping the real orthogonal Grassmannian `SO(2N)/U(N)` to complex `SO(2N, ℂ) ∩ U(2N) / U(N)`.

3. **Chiral Triple-Product Oddness (`chiralTripleProduct`)**:
   - Over any `[CommRing R]`, `chiralTripleProduct v₁ v₂ v₃ = Matrix.det ![v₁, v₂, v₃]` vanishes
     on coincidences and linear combinations (planar configurations) and flips sign under any
     improper transformation `O.det = -1` (`chiralTripleProduct_map_reflection`).

4. **3D-TAC Routhian Directional Hellmann–Feynman Derivative**:
   - For `routhian3D H₀ J_dir ω = H₀ - ω • J_dir` and `complexHfbGradient H R = H * R - R * H`,
     `hasDerivAt_complex_routhian_fixed_state` and `hasDerivAt_complex_routhian_stationary_curve`
     establish `d/dω Tr(H^ω R(ω)) = -Tr(J_dir * R(ω))` (and its real part) at any stationary point
     `[H^ω, R(ω)] = 0` along a Grassmannian tangent curve.
-/

namespace InfoGeometry.Physics.ChiralTiltedAxisGrassmannian

open Matrix
open scoped BigOperators

section ComplexBogoliubov

/-- Complex particle–hole swap matrix `Σₓ = [[0, 1], [1, 0]]` on Nambu space `Fin n ⊕ Fin n`. -/
def SigmaX (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks 0 1 1 0

@[simp]
theorem SigmaX_sq (n : ℕ) : SigmaX n * SigmaX n = 1 := by
  simp [SigmaX, fromBlocks_multiply, fromBlocks_one]

@[simp]
theorem SigmaX_herm (n : ℕ) : (SigmaX n)ᴴ = SigmaX n := by
  simp [SigmaX, fromBlocks_conjTranspose]

@[simp]
theorem SigmaX_conj (n : ℕ) : (SigmaX n).map star = SigmaX n := by
  simp [SigmaX, fromBlocks_map]

@[simp]
theorem SigmaX_mul_conj_SigmaX (n : ℕ) : SigmaX n * (SigmaX n).map star = 1 := by
  rw [SigmaX_conj, SigmaX_sq]

/-- Predicate for a complex HFB generalized density projector `R` on Nambu space `Fin n ⊕ Fin n`:
Hermitian idempotent satisfying particle–hole complementarity `Σₓ R̄ Σₓ = 1 - R`. -/
structure IsComplexHfbProjector {n : ℕ} (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop where
  idem : R * R = R
  herm : Rᴴ = R
  ph_compl : SigmaX n * R.map star * SigmaX n = 1 - R

/-- Constructive vacuum HFB projector `[[0, 0], [0, 1]]` inhabiting `IsComplexHfbProjector`. -/
theorem isComplexHfbProjector_vacuum (n : ℕ) :
    IsComplexHfbProjector (fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 0 0 1) where
  idem := by
    simp [fromBlocks_multiply]
  herm := by
    simp [fromBlocks_conjTranspose]
  ph_compl := by
    simp only [SigmaX, fromBlocks_map, Matrix.map_zero, Matrix.map_one, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- Predicate for a complex HFB generalized Hamiltonian `H` on Nambu space `Fin n ⊕ Fin n`:
Hermitian and odd under particle–hole conjugation `Σₓ H̄ Σₓ = -H`. -/
structure IsComplexHfbHamiltonian {n : ℕ} (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop where
  herm : Hᴴ = H
  ph_odd : SigmaX n * H.map star * SigmaX n = -H

/-- Constructive particle–hole dipole Hamiltonian `[[1, 0], [0, -1]]` inhabiting
`IsComplexHfbHamiltonian`. -/
theorem isComplexHfbHamiltonian_diag (n : ℕ) :
    IsComplexHfbHamiltonian (fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 (-1)) where
  herm := by
    simp [fromBlocks_conjTranspose]
  ph_odd := by
    simp only [SigmaX, fromBlocks_map, fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, zero_add, add_zero]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

private lemma map_star_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_star_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℂ) :
    (Aᴴ).map star = (A.map star)ᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

/-- Conjugation by a complex Bogoliubov unitary matrix `U` satisfying `Σₓ Ū Σₓ = U` preserves
`IsComplexHfbProjector`. -/
theorem isComplexHfbProjector_conj_unitary {n : ℕ}
    {U R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hUσ : SigmaX n * U.map star * SigmaX n = U)
    (hR : IsComplexHfbProjector R) :
    IsComplexHfbProjector (U * R * Uᴴ) where
  idem := by
    calc
      (U * R * Uᴴ) * (U * R * Uᴴ)
          = U * R * (Uᴴ * U) * R * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (R * R) * Uᴴ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * R * Uᴴ := by rw [hR.idem]
  herm := by
    simp [Matrix.conjTranspose_mul, hR.herm, Matrix.mul_assoc]
  ph_compl := by
    have hσU_left : SigmaX n * U.map star = U * SigmaX n := by
      calc
        SigmaX n * U.map star = (SigmaX n * U.map star) * (SigmaX n * SigmaX n) := by
          rw [SigmaX_sq, Matrix.mul_one]
        _ = (SigmaX n * U.map star * SigmaX n) * SigmaX n := by
          simp only [Matrix.mul_assoc]
        _ = U * SigmaX n := by rw [hUσ]
    have hσUh_right : (Uᴴ).map star * SigmaX n = SigmaX n * Uᴴ := by
      have ht := congr_arg Matrix.conjTranspose hσU_left
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, SigmaX_herm,
        ← map_star_conjTranspose] at ht
      exact ht
    calc
      SigmaX n * (U * R * Uᴴ).map star * SigmaX n
          = (SigmaX n * U.map star) * R.map star * ((Uᴴ).map star * SigmaX n) := by
            simp only [map_star_mul, Matrix.mul_assoc]
      _ = U * (SigmaX n * R.map star * SigmaX n) * Uᴴ := by
            rw [hσU_left, hσUh_right]
            simp only [Matrix.mul_assoc]
      _ = U * (1 - R) * Uᴴ := by rw [hR.ph_compl]
      _ = U * Uᴴ - U * R * Uᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = 1 - U * R * Uᴴ := by rw [hU1]

/-- Particle–hole dual `1 - R` of any complex HFB projector is also a complex HFB projector. -/
theorem isComplexHfbProjector_compl {n : ℕ}
    {R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hR : IsComplexHfbProjector R) :
    IsComplexHfbProjector (1 - R) where
  idem := by
    calc
      (1 - R) * (1 - R) = 1 - R - R + R * R := by noncomm_ring
      _ = 1 - R := by rw [hR.idem]; abel
  herm := by
    simp [hR.herm]
  ph_compl := by
    have hmap : (1 - R).map star = 1 - R.map star := by
      ext i j
      by_cases h : i = j <;> simp [h]
    calc
      SigmaX n * (1 - R).map star * SigmaX n
          = SigmaX n * (1 - R.map star) * SigmaX n := by rw [hmap]
      _ = SigmaX n * SigmaX n - SigmaX n * R.map star * SigmaX n := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = 1 - (1 - R) := by rw [SigmaX_sq, hR.ph_compl]

/-- Explicit non-commutativity witness on `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ` for `n ≥ 1`. -/
theorem SigmaX_mul_diag_ne {n : ℕ} (hn : 0 < n) :
    SigmaX n * fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 0 ≠
      fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 0 * SigmaX n := by
  intro heq
  have h := congr_fun (congr_fun heq (Sum.inr ⟨0, hn⟩)) (Sum.inl ⟨0, hn⟩)
  simp [SigmaX, fromBlocks_multiply] at h

end ComplexBogoliubov

section RealCarrierObstruction

/-- **Real-Carrier `J_y` Obstruction Theorem**:
Every purely imaginary Hermitian operator `J_y` (`J_yᴴ = J_y`, `J_y.map star = -J_y`) has
identically zero expectation value `Tr(J_y * ρ) = 0` on any real symmetric density matrix `ρ`
(`ρ.map star = ρ`, `ρᵀ = ρ`). Consequently, non-planar 3D tilted-axis cranking with `⟨J_y⟩ ≠ 0`
cannot occur inside the real orthogonal Grassmannian `SO(2N)/U(N)` and requires genuine complex
HFB densities (`Im(ρ) ≠ 0`). -/
theorem trace_purelyImaginary_hermitian_mul_real_symm_eq_zero {n : ℕ}
    {J_y ρ : Matrix (Fin n) (Fin n) ℂ}
    (hJy_herm : J_yᴴ = J_y) (hJy_imag : J_y.map star = -J_y)
    (hρ_real : ρ.map star = ρ) (hρ_symm : ρᵀ = ρ) :
    Matrix.trace (J_y * ρ) = 0 := by
  have hρ_herm : ρᴴ = ρ := by
    ext i j
    have hs : star (ρ j i) = ρ j i := by
      simpa using congr_fun (congr_fun hρ_real j) i
    have ht : ρ j i = ρ i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hρ_symm i) j
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at *
    rw [← ht]
    exact hs
  have h_star_real : star (Matrix.trace (J_y * ρ)) = Matrix.trace (J_y * ρ) := by
    calc
      star (Matrix.trace (J_y * ρ)) = Matrix.trace ((J_y * ρ)ᴴ) :=
        (Matrix.trace_conjTranspose (J_y * ρ)).symm
      _ = Matrix.trace (ρᴴ * J_yᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = Matrix.trace (ρ * J_y) := by rw [hρ_herm, hJy_herm]
      _ = Matrix.trace (J_y * ρ) := Matrix.trace_mul_comm ρ J_y
  have h_star_imag : star (Matrix.trace (J_y * ρ)) = -Matrix.trace (J_y * ρ) := by
    have hmap : (J_y * ρ).map star = -(J_y * ρ) := by
      calc
        (J_y * ρ).map star = J_y.map star * ρ.map star := by
          ext i j
          simp [Matrix.mul_apply]
        _ = (-J_y) * ρ := by rw [hJy_imag, hρ_real]
        _ = -(J_y * ρ) := Matrix.neg_mul J_y ρ
    calc
      star (Matrix.trace (J_y * ρ)) = Matrix.trace ((J_y * ρ).map star) := by
        simp [Matrix.trace, Matrix.diag]
      _ = Matrix.trace (-(J_y * ρ)) := by rw [hmap]
      _ = -Matrix.trace (J_y * ρ) := Matrix.trace_neg _
  have hneg : Matrix.trace (J_y * ρ) = -Matrix.trace (J_y * ρ) :=
    h_star_real.symm.trans h_star_imag
  have h2 : (2 : ℂ) * Matrix.trace (J_y * ρ) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Real Hermitian corollary: if `J_y` is purely imaginary Hermitian and `ρ` is real Hermitian
(`ρᴴ = ρ`, `ρ.map star = ρ`), then `Matrix.trace (J_y * ρ) = 0`. -/
theorem trace_purelyImaginary_hermitian_mul_real_herm_eq_zero {n : ℕ}
    {J_y ρ : Matrix (Fin n) (Fin n) ℂ}
    (hJy_herm : J_yᴴ = J_y) (hJy_imag : J_y.map star = -J_y)
    (hρ_herm : ρᴴ = ρ) (hρ_real : ρ.map star = ρ) :
    Matrix.trace (J_y * ρ) = 0 := by
  have hρ_symm : ρᵀ = ρ := by
    ext i j
    have hh : star (ρ i j) = ρ j i := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hρ_herm j) i
    have hr : star (ρ i j) = ρ i j := by
      simpa using congr_fun (congr_fun hρ_real i) j
    simpa [Matrix.transpose_apply, hr] using hh.symm
  exact trace_purelyImaginary_hermitian_mul_real_symm_eq_zero hJy_herm hJy_imag hρ_real hρ_symm

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ` via Pauli `σ_x` and `σ_z`. -/
theorem pauliX_mul_pauliZ_ne :
    (!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1] ≠
      !![1, 0; 0, -1] * !![0, 1; 1, 0] := by
  intro heq
  have h := congr_fun (congr_fun heq 0) 1
  simp at h
  norm_num at h

end RealCarrierObstruction

section ChiralTripleProduct

variable {R : Type*} [CommRing R]

/-- Determinant-based chiral triple product `v₁ · (v₂ × v₃) = det ![v₁, v₂, v₃]` on `Fin 3 → R`. -/
def chiralTripleProduct (v₁ v₂ v₃ : Fin 3 → R) : R :=
  Matrix.det (Matrix.of ![v₁, v₂, v₃])

theorem chiralTripleProduct_self_left (v₁ v₂ : Fin 3 → R) :
    chiralTripleProduct v₁ v₁ v₂ = 0 :=
  Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 1) (by ext j; simp)

theorem chiralTripleProduct_self_right (v₁ v₂ : Fin 3 → R) :
    chiralTripleProduct v₁ v₂ v₂ = 0 :=
  Matrix.det_zero_of_row_eq (by decide : (1 : Fin 3) ≠ 2) (by ext j; simp)

theorem chiralTripleProduct_self_outer (v₁ v₂ : Fin 3 → R) :
    chiralTripleProduct v₁ v₂ v₁ = 0 :=
  Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 2) (by ext j; simp)

theorem chiralTripleProduct_swap_12 (v₁ v₂ v₃ : Fin 3 → R) :
    chiralTripleProduct v₂ v₁ v₃ = -chiralTripleProduct v₁ v₂ v₃ := by
  have h : chiralTripleProduct v₂ v₁ v₃ = -chiralTripleProduct v₁ v₂ v₃ := by
    unfold chiralTripleProduct
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact h

theorem chiralTripleProduct_swap_23 (v₁ v₂ v₃ : Fin 3 → R) :
    chiralTripleProduct v₁ v₃ v₂ = -chiralTripleProduct v₁ v₂ v₃ := by
  have h : chiralTripleProduct v₁ v₃ v₂ = -chiralTripleProduct v₁ v₂ v₃ := by
    unfold chiralTripleProduct
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact h

theorem chiralTripleProduct_cyclic (v₁ v₂ v₃ : Fin 3 → R) :
    chiralTripleProduct v₂ v₃ v₁ = chiralTripleProduct v₁ v₂ v₃ := by
  have h : chiralTripleProduct v₂ v₃ v₁ = chiralTripleProduct v₁ v₂ v₃ := by
    unfold chiralTripleProduct
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact h

/-- Planar / linear-dependence vanishing: whenever `v₃` lies in the span of `v₁, v₂`,
the chiral triple product vanishes identically. -/
theorem chiralTripleProduct_linear_comb_eq_zero (a b : R) (v₁ v₂ : Fin 3 → R) :
    chiralTripleProduct v₁ v₂ (a • v₁ + b • v₂) = 0 := by
  have h : chiralTripleProduct v₁ v₂ (a • v₁ + b • v₂) = 0 := by
    unfold chiralTripleProduct
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact h

/-- Coordinate-plane vanishing: if all three angular-momentum vectors have vanishing `k`-component,
their chiral triple product vanishes. -/
theorem chiralTripleProduct_planar_coord_eq_zero (k : Fin 3) (v₁ v₂ v₃ : Fin 3 → R)
    (h₁ : v₁ k = 0) (h₂ : v₂ k = 0) (h₃ : v₃ k = 0) :
    chiralTripleProduct v₁ v₂ v₃ = 0 := by
  unfold chiralTripleProduct
  rw [Matrix.det_fin_three]
  by_cases hk0 : k = 0
  · subst hk0
    simp [Matrix.of_apply, h₁, h₂, h₃]
  · by_cases hk1 : k = 1
    · subst hk1
      simp [Matrix.of_apply, h₁, h₂, h₃]
    · have hk0' : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have hk1' : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
      have hk2 : k = 2 := Fin.ext (by omega)
      subst hk2
      simp [Matrix.of_apply, h₁, h₂, h₃]

private lemma vec_matrix_mul_transpose (O : Matrix (Fin 3) (Fin 3) R) (v₁ v₂ v₃ : Fin 3 → R) :
    Matrix.of ![O *ᵥ v₁, O *ᵥ v₂, O *ᵥ v₃] =
      Matrix.of ![v₁, v₂, v₃] * Oᵀ := by
  ext i j
  fin_cases i <;>
    simp [Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- General linear covariance of the chiral triple product:
`chiralTripleProduct (O *ᵥ v₁) (O *ᵥ v₂) (O *ᵥ v₃) = O.det * chiralTripleProduct v₁ v₂ v₃`. -/
theorem chiralTripleProduct_map_matrix (O : Matrix (Fin 3) (Fin 3) R) (v₁ v₂ v₃ : Fin 3 → R) :
    chiralTripleProduct (O *ᵥ v₁) (O *ᵥ v₂) (O *ᵥ v₃) =
      O.det * chiralTripleProduct v₁ v₂ v₃ := by
  unfold chiralTripleProduct
  rw [vec_matrix_mul_transpose, Matrix.det_mul, Matrix.det_transpose, mul_comm]

/-- **Improper Orthogonal / Mirror Reflection Oddness**:
Under any reflection/improper orthogonal map with `O.det = -1` (e.g. `(ϑ, +φ) ↔ (ϑ, -φ)`),
the chiral triple product reverses sign:
`chiralTripleProduct (O *ᵥ v₁) (O *ᵥ v₂) (O *ᵥ v₃) = -chiralTripleProduct v₁ v₂ v₃`. -/
theorem chiralTripleProduct_map_reflection {O : Matrix (Fin 3) (Fin 3) R}
    (hO : O.det = -1) (v₁ v₂ v₃ : Fin 3 → R) :
    chiralTripleProduct (O *ᵥ v₁) (O *ᵥ v₂) (O *ᵥ v₃) =
      -chiralTripleProduct v₁ v₂ v₃ := by
  rw [chiralTripleProduct_map_matrix, hO, neg_one_mul]

/-- Non-commutativity witness on `Matrix (Fin 3) (Fin 3) R` for any `[Nontrivial R]`. -/
theorem matrix3_noncomm [Nontrivial R] :
    ∃ A B : Matrix (Fin 3) (Fin 3) R, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 1, 0; 0, 0, 0], ?_⟩
  intro heq
  have h := congr_fun (congr_fun heq 0) 1
  simp at h

end ChiralTripleProduct

section RouthianHellmannFeynman

/-- Directional 3D-TAC Routhian `H^ω := H₀ - ω • J_dir` for cranking frequency `ω : ℝ` along a
unit or fixed tilt direction `J_dir = n̂ · J`. -/
noncomputable def routhian3D {m : ℕ} (H₀ J_dir : Matrix (Fin m) (Fin m) ℂ) (ω : ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  H₀ - ω • J_dir

/-- Complex HFB Grassmannian gradient `[H, R] = H * R - R * H`. -/
def complexHfbGradient {m : ℕ} (H R : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  H * R - R * H

/-- Trace pairing identity between `H` and a Grassmannian tangent vector `X * R - R * X`. -/
theorem trace_complex_mul_commutator {m : ℕ}
    (H R X : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.trace (H * (X * R - R * X)) =
      Matrix.trace (-(complexHfbGradient H R) * X) := by
  have h1 : Matrix.trace (H * (X * R)) = Matrix.trace ((R * H) * X) := by
    calc
      Matrix.trace (H * (X * R)) = Matrix.trace ((H * X) * R) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (R * (H * X)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((R * H) * X) := by simp only [Matrix.mul_assoc]
  calc
    Matrix.trace (H * (X * R - R * X))
        = Matrix.trace (H * (X * R) - (H * R) * X) := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = Matrix.trace (H * (X * R)) - Matrix.trace ((H * R) * X) := by
          rw [Matrix.trace_sub]
    _ = Matrix.trace ((R * H) * X) - Matrix.trace ((H * R) * X) := by
          rw [h1]
    _ = Matrix.trace ((R * H) * X - (H * R) * X) := by
          rw [← Matrix.trace_sub]
    _ = Matrix.trace (-(complexHfbGradient H R) * X) := by
          congr 1
          simp only [complexHfbGradient, Matrix.neg_mul, Matrix.sub_mul]
          abel

/-- At any stationary point `[H, R] = 0`, the first variation `Tr(H * [X, R])` vanishes along
every tangent direction `X`. -/
theorem trace_complex_mul_commutator_eq_zero_of_comm {m : ℕ}
    {H R : Matrix (Fin m) (Fin m) ℂ}
    (hstat : complexHfbGradient H R = 0)
    (X : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.trace (H * (X * R - R * X)) = 0 := by
  rw [trace_complex_mul_commutator, hstat, neg_zero, Matrix.zero_mul, Matrix.trace_zero]

private lemma hasDerivAt_ofReal_id (ω : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)) 1 ω := by
  simpa using! (hasDerivAt_id ω).ofReal_comp

/-- Fixed-state 3D-TAC Routhian directional derivative:
`d/dω Tr((H₀ - ω • J_dir) * R) = -Tr(J_dir * R)`. -/
theorem hasDerivAt_complex_routhian_fixed_state {m : ℕ}
    (H₀ J_dir R : Matrix (Fin m) (Fin m) ℂ) (ω : ℝ) :
    HasDerivAt (fun t : ℝ => Matrix.trace (routhian3D H₀ J_dir t * R))
      (-Matrix.trace (J_dir * R)) ω := by
  have hfun : (fun t : ℝ => Matrix.trace (routhian3D H₀ J_dir t * R)) =
      (fun t : ℝ => Matrix.trace (H₀ * R) - (t : ℂ) * Matrix.trace (J_dir * R)) := by
    ext t
    simp only [routhian3D, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
      Complex.real_smul]
  rw [hfun]
  have hd : HasDerivAt
      (fun t : ℝ => Matrix.trace (H₀ * R) - (t : ℂ) * Matrix.trace (J_dir * R))
      (0 - 1 * Matrix.trace (J_dir * R)) ω :=
    (hasDerivAt_const ω _).sub ((hasDerivAt_ofReal_id ω).mul_const _)
  simpa using hd

/-- **3D-TAC Routhian Directional Hellmann–Feynman Theorem**:
Along any entrywise `ℝ`-differentiable curve `R_curve : ℝ → Matrix (Fin m) (Fin m) ℂ` whose
derivative at `ω` is a tangent commutator `[X, R_curve ω]` at a self-consistent stationary point
`complexHfbGradient (routhian3D H₀ J_dir ω) (R_curve ω) = 0`, the directional cranking derivative
satisfies `d/dω Tr(routhian3D H₀ J_dir ω * R_curve ω) = -Tr(J_dir * R_curve ω)`. -/
theorem hasDerivAt_complex_routhian_stationary_curve {m : ℕ}
    (H₀ J_dir : Matrix (Fin m) (Fin m) ℂ)
    (R_curve : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) (ω : ℝ)
    (hR' : ∀ i j, HasDerivAt (fun t => R_curve t i j) ((X * R_curve ω - R_curve ω * X) i j) ω)
    (hstat : complexHfbGradient (routhian3D H₀ J_dir ω) (R_curve ω) = 0) :
    HasDerivAt (fun t : ℝ => Matrix.trace (routhian3D H₀ J_dir t * R_curve t))
      (-Matrix.trace (J_dir * R_curve ω)) ω := by
  have htrace_eq (t : ℝ) :
      Matrix.trace (routhian3D H₀ J_dir t * R_curve t) =
        ∑ i : Fin m, ∑ j : Fin m, routhian3D H₀ J_dir t i j * R_curve t j i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hterm (i j : Fin m) :
      HasDerivAt (fun t : ℝ => routhian3D H₀ J_dir t i j * R_curve t j i)
        ((-J_dir i j) * R_curve ω j i +
          routhian3D H₀ J_dir ω i j * (X * R_curve ω - R_curve ω * X) j i) ω := by
    have hH : HasDerivAt (fun t : ℝ => routhian3D H₀ J_dir t i j) (-J_dir i j) ω := by
      have h0 : (fun t : ℝ => routhian3D H₀ J_dir t i j) =
          (fun t : ℝ => H₀ i j - (t : ℂ) * J_dir i j) := by
        ext t
        simp [routhian3D, Complex.real_smul]
      rw [h0]
      simpa using (hasDerivAt_const ω (H₀ i j)).fun_sub
        ((hasDerivAt_ofReal_id ω).mul_const (J_dir i j))
    exact hH.mul (hR' j i)
  have hsum :
      HasDerivAt
        (fun t : ℝ => ∑ i : Fin m, ∑ j : Fin m,
          routhian3D H₀ J_dir t i j * R_curve t j i)
        (∑ i : Fin m, ∑ j : Fin m,
          ((-J_dir i j) * R_curve ω j i +
            routhian3D H₀ J_dir ω i j * (X * R_curve ω - R_curve ω * X) j i)) ω :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  have hfun_eq :
      (fun t : ℝ => Matrix.trace (routhian3D H₀ J_dir t * R_curve t)) =
        (fun t : ℝ => ∑ i : Fin m, ∑ j : Fin m,
          routhian3D H₀ J_dir t i j * R_curve t j i) :=
    funext htrace_eq
  rw [hfun_eq]
  have hzero :
      (∑ i : Fin m, ∑ j : Fin m,
        routhian3D H₀ J_dir ω i j * (X * R_curve ω - R_curve ω * X) j i) = 0 := by
    have htr :
        (∑ i : Fin m, ∑ j : Fin m,
          routhian3D H₀ J_dir ω i j * (X * R_curve ω - R_curve ω * X) j i) =
          Matrix.trace (routhian3D H₀ J_dir ω * (X * R_curve ω - R_curve ω * X)) := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr, trace_complex_mul_commutator_eq_zero_of_comm hstat X]
  have hderiv_val :
      (∑ i : Fin m, ∑ j : Fin m,
        ((-J_dir i j) * R_curve ω j i +
          routhian3D H₀ J_dir ω i j * (X * R_curve ω - R_curve ω * X) j i)) =
        -Matrix.trace (J_dir * R_curve ω) := by
    simp only [Finset.sum_add_distrib, hzero, add_zero, neg_mul, Finset.sum_neg_distrib]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hderiv_val] at hsum
  exact hsum

/-- Real-part 3D-TAC Routhian directional Hellmann–Feynman derivative:
`d/dω Re Tr(routhian3D H₀ J_dir ω * R_curve ω) = -Re Tr(J_dir * R_curve ω)`. -/
theorem hasDerivAt_complex_routhian_stationary_curve_re {m : ℕ}
    (H₀ J_dir : Matrix (Fin m) (Fin m) ℂ)
    (R_curve : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) (ω : ℝ)
    (hR' : ∀ i j, HasDerivAt (fun t => R_curve t i j) ((X * R_curve ω - R_curve ω * X) i j) ω)
    (hstat : complexHfbGradient (routhian3D H₀ J_dir ω) (R_curve ω) = 0) :
    HasDerivAt (fun t : ℝ => (Matrix.trace (routhian3D H₀ J_dir t * R_curve t)).re)
      (-(Matrix.trace (J_dir * R_curve ω)).re) ω := by
  have hd := hasDerivAt_complex_routhian_stationary_curve H₀ J_dir R_curve X ω hR' hstat
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ω hd
  simpa [Complex.reCLM_apply] using! hre

end RouthianHellmannFeynman

end InfoGeometry.Physics.ChiralTiltedAxisGrassmannian

end
