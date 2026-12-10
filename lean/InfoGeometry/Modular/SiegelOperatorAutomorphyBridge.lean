/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import InfoGeometry.GrandUnification.SiegelModuliSpace
import InfoGeometry.Geometry.RealSiegelSpace
import InfoGeometry.Geometry.ParabolicChiralMoebiusFlow
import InfoGeometry.Algebraic.MatrixAutomorphyFactor
import InfoGeometry.Algebraic.CartanCocycle
import InfoGeometry.Algebraic.RealModularReadout
import InfoGeometry.Thermodynamics.SouriauModularS
import InfoGeometry.Compatibility.MathlibModularShadow
import InfoGeometry.Modular.PSL2Z

set_option autoImplicit false

/-!
# Finite-Dimensional Siegel Operator Automorphy Bridge

This module bridges the repository's existing finite-dimensional Siegel and modular owners
(`SiegelModuliSpace`, `RealSiegelSpace`, `MatrixAutomorphyFactor`, `CartanCocycle`,
`RealModularReadout`, `SouriauModularS`, `MathlibModularShadow`, `PSL2Z`) with Mathlib's
symplectic group `Matrix.symplecticGroup (Fin g) ℝ` and complex matrix positivity API.

## Carriers, Dimensions, and Hypotheses
* `SiegelUpperHalfSpace g` (`g : ℕ`): symmetric matrices `τ : Matrix (Fin g) (Fin g) ℂ`
  with `(τ.map Complex.im).PosDef`.
* `RealSiegelSpace n` (`n : ℕ`): real symmetric pairs `(X, Y)` in `Matrix (Fin n) (Fin n) ℝ`
  with `Y.PosDef`.
* `Sp2nR g := Matrix.symplecticGroup (Fin g) ℝ`: real `2g × 2g` block symplectic group
  `Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ`.
* Noncommutative operator fidelity is preserved without scalar/diagonal surrogates:
  - Holomorphic Siegel differentials use transpose `ᵀ` (`(C * Z + D)ᵀ * (A - Z' * C) = 1`).
  - Sesquilinear imaginary-part congruence uses conjugate transpose `ᴴ`
    (`opIm (γ • Z) = (C * Z + D)⁻ᴴ * opIm Z * (C * Z + D)⁻¹`).
  - Left vs. right matrix quotients `(A * Z + B) * (C * Z + D)⁻¹` and
    `(C * Z + D)⁻¹ * (A * Z + B)` are separated by explicit `2 × 2` witnesses.

## Proved Scope vs. Separated Infinite-Dimensional Closure Debt
* **Proved (finite-dimensional `Matrix (Fin g) (Fin g) ℂ/ℝ`, foundational axioms only)**:
  `opIm` Hermitian/PosDef equivalence with `SiegelUpperHalfSpace g` and `RealSiegelSpace g`;
  `IsJUnitaryBlock`, `IsDualJUnitaryBlock`, `IsRealSymplecticBlock`, and complex separation
  witness; unconditional invertibility `IsUnit (C * τ.val + D)` for `γ : Sp2nR g` on
  `τ : SiegelUpperHalfSpace g`; closure and `MulAction (Sp2nR g) (SiegelUpperHalfSpace g)`;
  genuine `MatrixAutomorphyFactor` (`J(γ, τ) := C * τ + D`), `MulActionCocycle`, and scalar
  `CartanRotorCocycle` (`det (C * τ + D)`); holomorphic `ᵀ` differential identity and
  `1 × 1` / `2 × 2` separation witnesses; `g = 1` specialization to `SouriauModularS.modularS`,
  `RealModularReadout.matrixT` / `sl2zToSL2R`, `MathlibModularShadow.SL2Z`, and `PSL2Z`;
  and `opCayley` disk-positivity congruence + `S`-inversion sign flip.
* **Open Closure Debt (outside finite-dimensional matrix scope; not claimed here)**:
  Infinite-dimensional restricted symplectic group `Sp_res(H)` (where `J`-unitarity does not
  automatically imply dual `J`-unitarity), Fredholm determinants `det(I + T)` on `I + L¹(H)`,
  Type-III Tomita–Takesaki modular extensions, and analytic Siegel modular series / thin-group
  Fourier–Jacobi expansions.
-/

noncomputable section

namespace InfoGeometry.Modular.SiegelOperatorAutomorphyBridge

open Matrix
open scoped ComplexOrder MatrixGroups

open InfoGeometry.GrandUnification
open InfoGeometry.Geometry.Cartan
open InfoGeometry.Algebraic.Cartan
open InfoGeometry.Algebraic
open InfoGeometry.Thermodynamics

/-! ## 1. Operator Imaginary Part, `SiegelUpperHalfSpace`, and `RealSiegelSpace` -/

/-- Hermitian imaginary part of a square complex matrix:
`opIm Z = (2 * I)⁻¹ • (Z - Zᴴ)`. -/
def opIm {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 * Complex.I)⁻¹ • (Z - Zᴴ)

def siegelMatA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def siegelMatB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2_noncomm_witness : siegelMatA * siegelMatB ≠ siegelMatB * siegelMatA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [siegelMatA, siegelMatB, Matrix.mul_apply, Fin.sum_univ_two] at h00

def siegelMatRA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def siegelMatRB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2R_noncomm_witness : siegelMatRA * siegelMatRB ≠ siegelMatRB * siegelMatRA := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [siegelMatRA, siegelMatRB, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- `opIm Z` is always Hermitian, even when `Z` is not transpose-symmetric. -/
theorem opIm_isHermitian {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    (opIm Z).IsHermitian := by
  ext i j
  change star (((2 * Complex.I)⁻¹ • (Z - Zᴴ)) j i) = ((2 * Complex.I)⁻¹ • (Z - Zᴴ)) i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul, star_mul',
    star_sub, star_star]
  have hstar : star (2 * Complex.I)⁻¹ = -(2 * Complex.I)⁻¹ := by
    simp [Complex.conj_I]
  rw [hstar]
  ring

/-- When `Z` is symmetric (`Zᵀ = Z`), `opIm Z` equals the complexified entrywise imaginary part
`(Z.map Complex.im).map Complex.ofReal`. -/
theorem siegelIm_eq_hermitianPart {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ} (hSymm : Z.IsSymm) :
    opIm Z = (Z.map Complex.im).map Complex.ofReal := by
  ext i j
  have hij : Z j i = Z i j := hSymm.apply i j
  change ((2 * Complex.I)⁻¹ • (Z - Zᴴ)) i j = ((Z i j).im : ℂ)
  simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul]
  rw [hij, Complex.star_def]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.inv_re, Complex.inv_im]
    ring
  · simp [Complex.mul_im, Complex.inv_re, Complex.inv_im]

/-- Entrywise conjugation of a real matrix preserves and reflects `PosDef` into `ℂ`. -/
theorem posDef_map_ofReal_iff {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    (Y.map Complex.ofReal).PosDef ↔ Y.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨hHerm, hPos⟩
    refine ⟨?_, fun v hv => ?_⟩
    · ext i j
      have h := congrArg Complex.re (hHerm.apply i j)
      simpa [conjTranspose_apply, Complex.star_def] using h
    · let vc : Fin n → ℂ := fun i => (v i : ℂ)
      have hvc : vc ≠ 0 := by
        intro h
        apply hv
        ext i
        exact congrArg (fun f : Fin n → ℂ => (f i).re) h
      have hpos := hPos hvc
      have heq : star vc ⬝ᵥ (Y.map Complex.ofReal) *ᵥ vc = ((star v ⬝ᵥ Y *ᵥ v : ℝ) : ℂ) := by
        simp [dotProduct, Matrix.mulVec, vc, Complex.ofReal_sum]
      rw [heq] at hpos
      exact (RCLike.ofReal_pos (K := ℂ)).mp hpos
  · intro ⟨hHerm, hPos⟩
    have hHermC : (Y.map Complex.ofReal).IsHermitian := by
      ext i j
      have h := hHerm.apply i j
      simp only [conjTranspose_apply, map_apply, Complex.star_def, star_trivial] at h ⊢
      rw [Complex.conj_ofReal, h]
    refine ⟨hHermC, fun z hz => ?_⟩
    let u : Fin n → ℝ := fun i => (z i).re
    let v : Fin n → ℝ := fun i => (z i).im
    have hz_split : z = fun i => (u i : ℂ) + Complex.I * (v i : ℂ) := by
      ext i
      exact (Complex.re_add_im (z i)).symm.trans (by ring)
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      rw [hz_split]
      ext i
      simp [u, v, h.1, h.2]
    have hY_symm : ∀ i j, Y i j = Y j i := fun i j => by
      have h := hHerm.apply j i
      simp only [star_trivial] at h
      exact h
    have hcross : ∑ i : Fin n, ∑ j : Fin n, (u i * Y i j * v j - v i * Y i j * u j) = 0 := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, (u i * Y i j * v j - v i * Y i j * u j)
            = (∑ i, ∑ j, u i * Y i j * v j) - (∑ i, ∑ j, v i * Y i j * u j) := by
              simp only [Finset.sum_sub_distrib]
        _ = (∑ i, ∑ j, u i * Y i j * v j) - (∑ j, ∑ i, v i * Y i j * u j) := by
              congr 1
              exact Finset.sum_comm
        _ = (∑ i, ∑ j, u i * Y i j * v j) - (∑ j, ∑ i, u j * Y j i * v i) := by
              congr 1
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              rw [hY_symm i j]
              ring
        _ = 0 := sub_self _
    have hquad :
        star z ⬝ᵥ (Y.map Complex.ofReal) *ᵥ z =
          ((star u ⬝ᵥ Y *ᵥ u + star v ⬝ᵥ Y *ᵥ v : ℝ) : ℂ) := by
      have him : (star z ⬝ᵥ (Y.map Complex.ofReal) *ᵥ z).im = 0 := by
        simp only [dotProduct, Matrix.mulVec, map_apply, Pi.star_apply, Complex.star_def,
          Complex.im_sum, Finset.mul_sum, Complex.mul_im, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
        convert hcross using 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp [u, v]
        ring
      have hre : (star z ⬝ᵥ (Y.map Complex.ofReal) *ᵥ z).re =
          star u ⬝ᵥ Y *ᵥ u + star v ⬝ᵥ Y *ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, map_apply, Pi.star_apply, Complex.star_def,
          Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
          star_trivial]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [u, v]
        ring
      exact Complex.ext (by simpa using hre) (by simpa using him)
    rw [hquad]
    apply (RCLike.ofReal_pos (K := ℂ)).mpr
    have hSemidef : Y.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w => by
      by_cases hw : w = 0
      · simp [hw]
      · exact (hPos hw).le
    rcases huv with hu | hv
    · exact add_pos_of_pos_of_nonneg (hPos hu) (hSemidef.dotProduct_mulVec_nonneg v)
    · exact add_pos_of_nonneg_of_pos (hSemidef.dotProduct_mulVec_nonneg u) (hPos hv)

/-- Every `τ : SiegelUpperHalfSpace g` has positive-definite complex `opIm τ.val`. -/
theorem siegelUpperHalfSpace_opIm_posDef {g : ℕ} (τ : SiegelUpperHalfSpace g) :
    (opIm τ.val).PosDef := by
  rw [siegelIm_eq_hermitianPart τ.isSymm, posDef_map_ofReal_iff]
  exact τ.imPosDef

/-- Conversely, any symmetric complex matrix `Z` with `(opIm Z).PosDef` belongs to
`SiegelUpperHalfSpace g`. -/
def siegelUpperHalfSpaceOfOpIm {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ)
    (hSymm : Z.IsSymm) (hPos : (opIm Z).PosDef) : SiegelUpperHalfSpace g :=
  ⟨Z, hSymm, by
    rw [siegelIm_eq_hermitianPart hSymm, posDef_map_ofReal_iff] at hPos
    exact hPos⟩

@[simp]
theorem siegelUpperHalfSpaceOfOpIm_val {g : ℕ} (Z : Matrix (Fin g) (Fin g) ℂ)
    (hSymm : Z.IsSymm) (hPos : (opIm Z).PosDef) :
    (siegelUpperHalfSpaceOfOpIm Z hSymm hPos).val = Z :=
  rfl

/-- Embed a `RealSiegelSpace n` point `(X, Y)` as `X + iY` in `SiegelUpperHalfSpace n`. -/
def realSiegelToUpperHalfSpace {n : ℕ} (P : RealSiegelSpace n) : SiegelUpperHalfSpace n :=
  ⟨P.X.map Complex.ofReal + Complex.I • P.Y.map Complex.ofReal,
    by
      ext i j
      have hx : P.X j i = P.X i j := P.X_symm.apply i j
      have hy : P.Y j i = P.Y i j := P.Y_symm.apply i j
      simp [hx, hy],
    by
      have him : (P.X.map Complex.ofReal + Complex.I • P.Y.map Complex.ofReal).map Complex.im = P.Y := by
        ext i j
        simp
      rw [him]
      exact P.Y_posDef⟩

/-- Project a `SiegelUpperHalfSpace n` matrix `τ` back to `RealSiegelSpace n`. -/
def upperHalfSpaceToRealSiegel {n : ℕ} (τ : SiegelUpperHalfSpace n) : RealSiegelSpace n where
  X := τ.val.map Complex.re
  Y := τ.val.map Complex.im
  X_symm := by
    ext i j
    exact congrArg Complex.re (τ.isSymm.apply i j)
  Y_symm := by
    ext i j
    exact congrArg Complex.im (τ.isSymm.apply i j)
  Y_posDef := τ.imPosDef

@[simp]
theorem realSiegel_roundtrip_uhp {n : ℕ} (τ : SiegelUpperHalfSpace n) :
    realSiegelToUpperHalfSpace (upperHalfSpaceToRealSiegel τ) = τ := by
  ext i j
  change ((τ.val i j).re : ℂ) + Complex.I * ((τ.val i j).im : ℂ) = τ.val i j
  calc
    ((τ.val i j).re : ℂ) + Complex.I * ((τ.val i j).im : ℂ)
        = ((τ.val i j).re : ℂ) + ((τ.val i j).im : ℂ) * Complex.I := by ring
    _ = τ.val i j := Complex.re_add_im (τ.val i j)

@[simp]
theorem uhp_roundtrip_realSiegel {n : ℕ} (P : RealSiegelSpace n) :
    upperHalfSpaceToRealSiegel (realSiegelToUpperHalfSpace P) = P := by
  cases P
  simp only [upperHalfSpaceToRealSiegel, realSiegelToUpperHalfSpace, RealSiegelSpace.mk.injEq]
  constructor <;> ext i j <;> simp [SiegelUpperHalfSpace.val]

/-! ## 2. Real Symplectic (`Sp2nR`) vs. Complex `J`-Unitary Block Conditions -/

/-- Complex `J`-unitary block equations (`Gᴴ J G = J`):
`Aᴴ C = Cᴴ A`, `Bᴴ D = Dᴴ B`, and `Aᴴ D - Cᴴ B = 1`. -/
def IsJUnitaryBlock {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Aᴴ * C = Cᴴ * A ∧ Bᴴ * D = Dᴴ * B ∧ Aᴴ * D - Cᴴ * B = 1

/-- Dual complex `J`-unitary block equations (`G J Gᴴ = J`):
`A Bᴴ = B Aᴴ`, `C Dᴴ = D Cᴴ`, and `A Dᴴ - B Cᴴ = 1`. -/
def IsDualJUnitaryBlock {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A * Bᴴ = B * Aᴴ ∧ C * Dᴴ = D * Cᴴ ∧ A * Dᴴ - B * Cᴴ = 1

/-- Holomorphic symplectic transpose block equations (`Gᵀ J G = J`):
`Aᵀ C = Cᵀ A`, `Bᵀ D = Dᵀ B`, and `Aᵀ D - Cᵀ B = 1`. -/
def IsRealSymplecticBlock {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1

/-- Dual holomorphic symplectic transpose block equations (`G J Gᵀ = J`):
`A Bᵀ = B Aᵀ`, `C Dᵀ = D Cᵀ`, and `A Dᵀ - B Cᵀ = 1`. -/
def IsDualRealSymplecticBlock {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A * Bᵀ = B * Aᵀ ∧ C * Dᵀ = D * Cᵀ ∧ A * Dᵀ - B * Cᵀ = 1

/-- Upper-left complexified block of `γ : Sp2nR g`. -/
def blockA {g : ℕ} (γ : Sp2nR g) : Matrix (Fin g) (Fin g) ℂ :=
  γ.1.toBlocks₁₁.map Complex.ofReal

/-- Upper-right complexified block of `γ : Sp2nR g`. -/
def blockB {g : ℕ} (γ : Sp2nR g) : Matrix (Fin g) (Fin g) ℂ :=
  γ.1.toBlocks₁₂.map Complex.ofReal

/-- Lower-left complexified block of `γ : Sp2nR g`. -/
def blockC {g : ℕ} (γ : Sp2nR g) : Matrix (Fin g) (Fin g) ℂ :=
  γ.1.toBlocks₂₁.map Complex.ofReal

/-- Lower-right complexified block of `γ : Sp2nR g`. -/
def blockD {g : ℕ} (γ : Sp2nR g) : Matrix (Fin g) (Fin g) ℂ :=
  γ.1.toBlocks₂₂.map Complex.ofReal

private theorem map_ofReal_transpose {m n : Type*} (M : Matrix m n ℝ) :
    (M.map Complex.ofReal)ᵀ = Mᵀ.map Complex.ofReal := by
  ext i j; rfl

private theorem map_ofReal_conjTranspose {m n : Type*} (M : Matrix m n ℝ) :
    (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
  ext i j
  simp [conjTranspose_apply]

private theorem map_ofReal_mul {m k n : Type*} [Fintype k]
    (M : Matrix m k ℝ) (N : Matrix k n ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum]

private theorem map_ofReal_one {n : Type*} [DecidableEq n] :
    ((1 : Matrix n n ℝ).map Complex.ofReal) = (1 : Matrix n n ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Every element `γ : Sp2nR g` embeds into complex blocks satisfying both
`IsRealSymplecticBlock` (`ᵀ`) and `IsJUnitaryBlock` (`ᴴ`). -/
theorem realSymplectic_fromBlocks_isJUnitary {g : ℕ} (γ : Sp2nR g) :
    IsRealSymplecticBlock (blockA γ) (blockB γ) (blockC γ) (blockD γ) ∧
      IsJUnitaryBlock (blockA γ) (blockB γ) (blockC γ) (blockD γ) := by
  have hmem : fromBlocks γ.1.toBlocks₁₁ γ.1.toBlocks₁₂ γ.1.toBlocks₂₁ γ.1.toBlocks₂₂ ∈
      Matrix.symplecticGroup (Fin g) ℝ := by
    rw [fromBlocks_toBlocks]
    exact γ.2
  obtain ⟨hAC, hBD, hAD⟩ := (_root_.SymplecticGroup.fromBlocks_mem_iff).1 hmem
  have hACc : (blockA γ)ᵀ * blockC γ = (blockC γ)ᵀ * blockA γ := by
    simp only [blockA, blockC, map_ofReal_transpose, ← map_ofReal_mul, hAC]
  have hBDc : (blockB γ)ᵀ * blockD γ = (blockD γ)ᵀ * blockB γ := by
    simp only [blockB, blockD, map_ofReal_transpose, ← map_ofReal_mul, hBD]
  have hADc : (blockA γ)ᵀ * blockD γ - (blockC γ)ᵀ * blockB γ = 1 := by
    have hsub : ((γ.1.toBlocks₁₁ᵀ * γ.1.toBlocks₂₂ - γ.1.toBlocks₂₁ᵀ * γ.1.toBlocks₁₂).map
        Complex.ofReal) = 1 := by
      rw [hAD, map_ofReal_one]
    simpa [blockA, blockB, blockC, blockD, map_ofReal_transpose, ← map_ofReal_mul,
      Matrix.map_sub] using hsub
  have hconj : ∀ (M : Matrix (Fin g) (Fin g) ℝ), (M.map Complex.ofReal)ᴴ = (M.map Complex.ofReal)ᵀ :=
    fun M => by rw [map_ofReal_conjTranspose, map_ofReal_transpose]
  refine ⟨⟨hACc, hBDc, hADc⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show (blockA γ)ᴴ = (blockA γ)ᵀ from hconj _, show (blockC γ)ᴴ = (blockC γ)ᵀ from hconj _]
    exact hACc
  · rw [show (blockB γ)ᴴ = (blockB γ)ᵀ from hconj _, show (blockD γ)ᴴ = (blockD γ)ᵀ from hconj _]
    exact hBDc
  · rw [show (blockA γ)ᴴ = (blockA γ)ᵀ from hconj _, show (blockC γ)ᴴ = (blockC γ)ᵀ from hconj _]
    exact hADc

/-- Every element `γ : Sp2nR g` also satisfies both dual block laws (`IsDualRealSymplecticBlock`
and `IsDualJUnitaryBlock`) via `SymplecticGroup.transpose_mem`. -/
theorem realSymplectic_fromBlocks_isDualJUnitary {g : ℕ} (γ : Sp2nR g) :
    IsDualRealSymplecticBlock (blockA γ) (blockB γ) (blockC γ) (blockD γ) ∧
      IsDualJUnitaryBlock (blockA γ) (blockB γ) (blockC γ) (blockD γ) := by
  have ht : γ.1ᵀ ∈ Matrix.symplecticGroup (Fin g) ℝ :=
    _root_.SymplecticGroup.transpose_mem γ.2
  have hmem : fromBlocks γ.1.toBlocks₁₁ᵀ γ.1.toBlocks₂₁ᵀ γ.1.toBlocks₁₂ᵀ γ.1.toBlocks₂₂ᵀ ∈
      Matrix.symplecticGroup (Fin g) ℝ := by
    have heq : γ.1ᵀ = fromBlocks γ.1.toBlocks₁₁ᵀ γ.1.toBlocks₂₁ᵀ γ.1.toBlocks₁₂ᵀ γ.1.toBlocks₂₂ᵀ := by
      calc
        γ.1ᵀ = (fromBlocks γ.1.toBlocks₁₁ γ.1.toBlocks₁₂ γ.1.toBlocks₂₁ γ.1.toBlocks₂₂)ᵀ := by
              rw [fromBlocks_toBlocks]
        _ = _ := fromBlocks_transpose _ _ _ _
    rwa [← heq]
  obtain ⟨hAB, hCD, hAD⟩ := (_root_.SymplecticGroup.fromBlocks_mem_iff).1 hmem
  have hABc : blockA γ * (blockB γ)ᵀ = blockB γ * (blockA γ)ᵀ := by
    have h1 := congrArg (Matrix.map · Complex.ofReal) hAB
    simpa [blockA, blockB, map_ofReal_transpose, map_ofReal_mul] using h1
  have hCDc : blockC γ * (blockD γ)ᵀ = blockD γ * (blockC γ)ᵀ := by
    have h1 := congrArg (Matrix.map · Complex.ofReal) hCD
    simpa [blockC, blockD, map_ofReal_transpose, map_ofReal_mul] using h1
  have hADc : blockA γ * (blockD γ)ᵀ - blockB γ * (blockC γ)ᵀ = 1 := by
    have h1 := congrArg (Matrix.map · Complex.ofReal) hAD
    rw [map_ofReal_one] at h1
    simpa [blockA, blockB, blockC, blockD, map_ofReal_transpose, map_ofReal_mul,
      Matrix.map_sub] using h1
  have hconj : ∀ (M : Matrix (Fin g) (Fin g) ℝ), (M.map Complex.ofReal)ᴴ = (M.map Complex.ofReal)ᵀ :=
    fun M => by rw [map_ofReal_conjTranspose, map_ofReal_transpose]
  refine ⟨⟨hABc, hCDc, hADc⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [show (blockB γ)ᴴ = (blockB γ)ᵀ from hconj _, show (blockA γ)ᴴ = (blockA γ)ᵀ from hconj _]
    exact hABc
  · rw [show (blockD γ)ᴴ = (blockD γ)ᵀ from hconj _, show (blockC γ)ᴴ = (blockC γ)ᵀ from hconj _]
    exact hCDc
  · rw [show (blockD γ)ᴴ = (blockD γ)ᵀ from hconj _, show (blockC γ)ᴴ = (blockC γ)ᵀ from hconj _]
    exact hADc

/-- Concrete `1 × 1` complex `J`-unitary block matrix `(i·I, 0; 0, i·I)` that satisfies
`IsJUnitaryBlock` and `IsDualJUnitaryBlock` but fails `IsRealSymplecticBlock`. -/
theorem complex_jUnitary_not_realSymplectic_witness :
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I]
    let B : Matrix (Fin 1) (Fin 1) ℂ := 0
    let C : Matrix (Fin 1) (Fin 1) ℂ := 0
    let D : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I]
    IsJUnitaryBlock A B C D ∧ IsDualJUnitaryBlock A B C D ∧ ¬ IsRealSymplecticBlock A B C D := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext i j; simp
  · ext i j; simp
  · ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Complex.I_mul_I]
  · ext i j; simp
  · ext i j; simp
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.zero_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    simp [Complex.conj_I]
  · intro ⟨_, _, hAD⟩
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hAD
    simp [Matrix.mul_apply, Complex.I_mul_I] at h00
    norm_num at h00

/-! ## 3. Sesquilinear Congruence, Holomorphic Transpose Differential, and Unconditional Action -/

/-- Fundamental sesquilinear `J`-unitary matrix identity:
`(C Z + D)ᴴ (A Z + B) - (A Z + B)ᴴ (C Z + D) = Z - Zᴴ`. -/
theorem jUnitary_sesquilinear_commutator {n : ℕ}
    {A B C D Z : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsJUnitaryBlock A B C D) :
    (C * Z + D)ᴴ * (A * Z + B) - (A * Z + B)ᴴ * (C * Z + D) = Z - Zᴴ := by
  rcases hJ with ⟨hAC, hBD, hAD⟩
  have hDA : Dᴴ * A - Bᴴ * C = 1 := by
    have h := congrArg conjTranspose hAD
    simpa [conjTranspose_sub, conjTranspose_mul, conjTranspose_one] using h
  have hCA : Cᴴ * A = Aᴴ * C := hAC.symm
  have hDB : Dᴴ * B = Bᴴ * D := hBD.symm
  calc
    (C * Z + D)ᴴ * (A * Z + B) - (A * Z + B)ᴴ * (C * Z + D)
        = (Zᴴ * (Cᴴ * A) * Z + Zᴴ * (Cᴴ * B) + (Dᴴ * A) * Z + Dᴴ * B) -
          (Zᴴ * (Aᴴ * C) * Z + Zᴴ * (Aᴴ * D) + (Bᴴ * C) * Z + Bᴴ * D) := by
            simp only [conjTranspose_add, conjTranspose_mul, add_mul, mul_add, mul_assoc]
            abel
    _ = Zᴴ * (Cᴴ * A - Aᴴ * C) * Z + Zᴴ * (Cᴴ * B - Aᴴ * D) +
          (Dᴴ * A - Bᴴ * C) * Z + (Dᴴ * B - Bᴴ * D) := by
            simp only [mul_sub, sub_mul]
            abel
    _ = Zᴴ * 0 * Z + Zᴴ * (-1) + 1 * Z + 0 := by
            rw [hCA, sub_self, hDB, sub_self, hDA]
            have hCB : Cᴴ * B - Aᴴ * D = -1 := by
              rw [← neg_sub (Aᴴ * D) (Cᴴ * B), hAD]
            rw [hCB]
    _ = Z - Zᴴ := by
            simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_neg, Matrix.mul_one,
              Matrix.one_mul, zero_add, add_zero]
            abel

/-- Holomorphic Siegel transpose identity on symmetric matrices (`Zᵀ = Z`):
`(C Z + D)ᵀ * (A Z + B) = (A Z + B)ᵀ * (C Z + D)`. -/
theorem realSymplectic_transpose_symmetry_eq {n : ℕ}
    {A B C D Z : Matrix (Fin n) (Fin n) ℂ}
    (hSp : IsRealSymplecticBlock A B C D) (hSymm : Z.IsSymm) :
    (C * Z + D)ᵀ * (A * Z + B) = (A * Z + B)ᵀ * (C * Z + D) := by
  rcases hSp with ⟨hAC, hBD, hAD⟩
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    have h := congrArg transpose hAD
    simpa [transpose_sub, transpose_mul, transpose_one] using h
  have hZt : Zᵀ = Z := hSymm
  have hdiff : (C * Z + D)ᵀ * (A * Z + B) - (A * Z + B)ᵀ * (C * Z + D) = 0 := by
    calc
      (C * Z + D)ᵀ * (A * Z + B) - (A * Z + B)ᵀ * (C * Z + D)
          = (Zᵀ * (Cᵀ * A - Aᵀ * C) * Z + Zᵀ * (Cᵀ * B - Aᵀ * D) +
              (Dᵀ * A - Bᵀ * C) * Z + (Dᵀ * B - Bᵀ * D)) := by
              simp only [transpose_add, transpose_mul, add_mul, mul_add, mul_sub, sub_mul, mul_assoc]
              abel
      _ = Z * 0 * Z + Z * (-1) + 1 * Z + 0 := by
              rw [hZt, ← hAC, sub_self, ← hBD, sub_self, hDA]
              have hCB : Cᵀ * B - Aᵀ * D = -1 := by
                rw [← neg_sub (Aᵀ * D) (Cᵀ * B), hAD]
              rw [hCB]
      _ = 0 := by
              simp
  exact sub_eq_zero.mp hdiff

/-- Unconditional invertibility of `C * Z + D` whenever `(A, B, C, D)` is `J`-unitary
and `(opIm Z).PosDef`. -/
theorem jUnitary_denom_isUnit {n : ℕ}
    {A B C D Z : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsJUnitaryBlock A B C D) (hPos : (opIm Z).PosDef) :
    IsUnit (C * Z + D) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  set v := v₁ - v₂
  have hv0 : (C * Z + D) *ᵥ v = 0 := by
    simp [v, mulVec_sub, hv]
  have hquad1 : star v ⬝ᵥ ((C * Z + D)ᴴ * (A * Z + B)) *ᵥ v = 0 := by
    calc
      star v ⬝ᵥ ((C * Z + D)ᴴ * (A * Z + B)) *ᵥ v
          = (star v ᵥ* (C * Z + D)ᴴ) ⬝ᵥ ((A * Z + B) *ᵥ v) := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      _ = star ((C * Z + D) *ᵥ v) ⬝ᵥ ((A * Z + B) *ᵥ v) := by
              rw [Matrix.vecMul_conjTranspose, star_star]
      _ = 0 := by rw [hv0]; simp
  have hquad2 : star v ⬝ᵥ ((A * Z + B)ᴴ * (C * Z + D)) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv0]
    simp
  have him0 : star v ⬝ᵥ (opIm Z) *ᵥ v = 0 := by
    have hsub : star v ⬝ᵥ ((2 * Complex.I) • opIm Z) *ᵥ v = 0 := by
      have hcomm : (2 * Complex.I) • opIm Z =
          (C * Z + D)ᴴ * (A * Z + B) - (A * Z + B)ᴴ * (C * Z + D) := by
        rw [jUnitary_sesquilinear_commutator hJ, opIm, smul_smul]
        have h2i : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
        rw [mul_inv_cancel₀ h2i, one_smul]
      rw [hcomm, Matrix.sub_mulVec, dotProduct_sub, hquad1, hquad2, sub_self]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hsub
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    exact (mul_eq_zero.mp hsub).resolve_left h2i
  have hv_zero : v = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPos).2 hne
    rw [him0] at hpos
    exact lt_irrefl (0 : ℂ) hpos
  exact sub_eq_zero.mp hv_zero

/-- Unconditional invertibility of `Z` itself whenever `(opIm Z).PosDef` (taking `S`-inversion blocks). -/
theorem opIm_posDef_isUnit {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hPos : (opIm Z).PosDef) : IsUnit Z := by
  have hJ : IsJUnitaryBlock (0 : Matrix (Fin n) (Fin n) ℂ) (-1) 1 0 := by
    refine ⟨by simp, by simp, by simp⟩
  simpa using jUnitary_denom_isUnit hJ hPos

/-- Sesquilinear congruence of `opIm`:
`opIm ((A Z + B)(C Z + D)⁻¹) = (C Z + D)⁻ᴴ * opIm Z * (C Z + D)⁻¹`. -/
theorem opIm_fractionalLinear_congruence {n : ℕ}
    {A B C D Z : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsJUnitaryBlock A B C D) (hU : IsUnit (C * Z + D)) :
    opIm ((A * Z + B) * (C * Z + D)⁻¹) =
      (C * Z + D)⁻¹ᴴ * opIm Z * (C * Z + D)⁻¹ := by
  set W := C * Z + D
  set N := A * Z + B
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hU
  have hWinvH : W⁻¹ᴴ * Wᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv W hWdet, Matrix.conjTranspose_one]
  have hdiff :
      N * W⁻¹ - (N * W⁻¹)ᴴ = W⁻¹ᴴ * (Z - Zᴴ) * W⁻¹ := by
    calc
      N * W⁻¹ - (N * W⁻¹)ᴴ
          = W⁻¹ᴴ * Wᴴ * (N * W⁻¹) - (W⁻¹ᴴ * Nᴴ) * (W * W⁻¹) := by
              rw [hWinvH, Matrix.one_mul, Matrix.mul_nonsing_inv W hWdet, Matrix.mul_one,
                Matrix.conjTranspose_mul]
      _ = W⁻¹ᴴ * (Wᴴ * N - Nᴴ * W) * W⁻¹ := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = W⁻¹ᴴ * (Z - Zᴴ) * W⁻¹ := by
              rw [jUnitary_sesquilinear_commutator hJ]
  simp only [opIm, hdiff, Matrix.smul_mul, Matrix.mul_smul]

/-- Preservation of `opIm` positive definiteness under `J`-unitary fractional-linear maps. -/
theorem opIm_fractionalLinear_posDef {n : ℕ}
    {A B C D Z : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsJUnitaryBlock A B C D) (hPos : (opIm Z).PosDef) :
    (opIm ((A * Z + B) * (C * Z + D)⁻¹)).PosDef := by
  have hU : IsUnit (C * Z + D) := jUnitary_denom_isUnit hJ hPos
  rw [opIm_fractionalLinear_congruence hJ hU]
  have hUinv : IsUnit (C * Z + D)⁻¹ := by
    have hdet : IsUnit (C * Z + D).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
    exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_nonsing_inv_det _ hdet)
  exact (hUinv.posDef_star_left_conjugate_iff).2 hPos

/-- Preservation of complex symmetry `Zᵀ = Z` under holomorphic symplectic fractional-linear maps. -/
theorem fractionalLinear_isSymm {n : ℕ}
    {A B C D Z : Matrix (Fin n) (Fin n) ℂ}
    (hSp : IsRealSymplecticBlock A B C D) (hSymm : Z.IsSymm)
    (hU : IsUnit (C * Z + D)) :
    ((A * Z + B) * (C * Z + D)⁻¹).IsSymm := by
  set W := C * Z + D
  set N := A * Z + B
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hU
  have hWt : IsUnit Wᵀ.det := Matrix.isUnit_det_transpose W hWdet
  have hsym := realSymplectic_transpose_symmetry_eq hSp hSymm
  calc
    ((N * W⁻¹)ᵀ) = W⁻¹ᵀ * Nᵀ := Matrix.transpose_mul N W⁻¹
    _ = Wᵀ⁻¹ * Nᵀ := by rw [Matrix.transpose_nonsing_inv]
    _ = Wᵀ⁻¹ * (Nᵀ * (W * W⁻¹)) := by rw [Matrix.mul_nonsing_inv W hWdet, Matrix.mul_one]
    _ = Wᵀ⁻¹ * ((Nᵀ * W) * W⁻¹) := by rw [Matrix.mul_assoc]
    _ = Wᵀ⁻¹ * ((Wᵀ * N) * W⁻¹) := by rw [← hsym]
    _ = (Wᵀ⁻¹ * Wᵀ) * (N * W⁻¹) := by simp only [Matrix.mul_assoc]
    _ = N * W⁻¹ := by rw [Matrix.nonsing_inv_mul Wᵀ hWt, Matrix.one_mul]

/-- Holomorphic Siegel transpose differential identity:
for `IsRealSymplecticBlock A B C D` and `Z.IsSymm` with `IsUnit (C Z + D)`,
`(C Z + D)ᵀ * (A - ((A Z + B)(C Z + D)⁻¹) * C) = 1`.
This directly contrasts with the sesquilinear `ᴴ` congruence in `opIm_fractionalLinear_congruence`. -/
theorem siegel_transpose_differential_identity {n : ℕ}
    {A B C D Z : Matrix (Fin n) (Fin n) ℂ}
    (hSp : IsRealSymplecticBlock A B C D) (hSymm : Z.IsSymm)
    (hU : IsUnit (C * Z + D)) :
    (C * Z + D)ᵀ * (A - ((A * Z + B) * (C * Z + D)⁻¹) * C) = 1 := by
  set W := C * Z + D
  set N := A * Z + B
  have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hU
  have hSymm' : (N * W⁻¹).IsSymm := fractionalLinear_isSymm hSp hSymm hU
  have hWN : Wᵀ * (N * W⁻¹) = Nᵀ := by
    calc
      Wᵀ * (N * W⁻¹) = Wᵀ * (N * W⁻¹)ᵀ := by rw [hSymm']
      _ = (N * W⁻¹ * W)ᵀ := (Matrix.transpose_mul (N * W⁻¹) W).symm
      _ = Nᵀ := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul W hWdet, Matrix.mul_one]
  rcases hSp with ⟨hAC, _, hAD⟩
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    have h := congrArg transpose hAD
    simpa [transpose_sub, transpose_mul, transpose_one] using h
  calc
    Wᵀ * (A - (N * W⁻¹) * C) = Wᵀ * A - (Wᵀ * (N * W⁻¹)) * C := by
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = Wᵀ * A - Nᵀ * C := by rw [hWN]
    _ = (Zᵀ * Cᵀ + Dᵀ) * A - (Zᵀ * Aᵀ + Bᵀ) * C := by
      simp only [W, N, Matrix.transpose_add, Matrix.transpose_mul]
    _ = Zᵀ * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by
      simp only [add_mul, mul_sub, Matrix.mul_assoc]
      abel
    _ = Zᵀ * 0 + 1 := by
      rw [← hAC, sub_self, hDA]
    _ = 1 := by simp

/-! ## 4. Noncommutative Fidelity Separation Witnesses (`ᵀ` vs. `ᴴ`, Left vs. Right Quotients) -/

/-- Concrete `1 × 1` witness separating holomorphic transpose `ᵀ` from conjugate transpose `ᴴ`. -/
theorem transpose_vs_conjTranspose_witness :
    let W : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I]
    Wᵀ ≠ Wᴴ ∧ Wᵀ * W ≠ Wᴴ * W := by
  dsimp only
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
    simp [Complex.conj_I] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
    simp [Matrix.mul_apply, Complex.I_mul_I] at h00
    norm_num at h00

/-- Concrete `2 × 2` symplectic witness in `Sp(4, ℝ)` acting on `SiegelUpperHalfSpace 2`
showing strict left vs. right quotient noncommutativity. -/
def noncommutingSp4Witness : Sp2nR 2 :=
  ⟨fromBlocks 1 0 !![1, 0; 0, 0] 1, by
    rw [_root_.SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · ext i j; simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Concrete `2 × 2` symmetric Siegel upper-half-space point `[[i, i], [i, 2i]]`. -/
def noncommutingSiegel2Point : SiegelUpperHalfSpace 2 :=
  ⟨!![Complex.I, Complex.I; Complex.I, 2 * Complex.I],
    by
      ext i j
      fin_cases i <;> fin_cases j <;> simp,
    by
      have him : (!![Complex.I, Complex.I; Complex.I, 2 * Complex.I] : Matrix (Fin 2) (Fin 2) ℂ).map
          Complex.im = !![1, 1; 1, 2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [him, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v hv => ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      · have hquad : star v ⬝ᵥ !![(1 : ℝ), 1; 1, 2] *ᵥ v =
            (v 0 + v 1) ^ 2 + (v 1) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
          ring
        rw [hquad]
        by_contra hle
        push Not at hle
        have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 + v 1)]
        have hv01 : v 0 + v 1 = 0 := by nlinarith [sq_nonneg (v 1)]
        have hv0 : v 0 = 0 := by linarith
        apply hv
        ext i; fin_cases i <;> simp [hv0, hv1]⟩

/-- The right quotient `(A Z + B)(C Z + D)⁻¹` strictly differs from the left quotient
`(C Z + D)⁻¹(A Z + B)` for `noncommutingSp4Witness` at `noncommutingSiegel2Point`. -/
theorem left_vs_right_siegel_quotient_ne_witness :
    let γ := noncommutingSp4Witness
    let Z := noncommutingSiegel2Point.val
    let A := blockA γ
    let B := blockB γ
    let C := blockC γ
    let D := blockD γ
    (A * Z + B) * (C * Z + D)⁻¹ ≠ (C * Z + D)⁻¹ * (A * Z + B) := by
  dsimp only
  set γ := noncommutingSp4Witness
  set Z := noncommutingSiegel2Point.val
  set A := blockA γ
  set B := blockB γ
  set C := blockC γ
  set D := blockD γ
  have hJ : IsJUnitaryBlock A B C D := (realSymplectic_fromBlocks_isJUnitary γ).2
  have hU : IsUnit (C * Z + D) :=
    jUnitary_denom_isUnit hJ (siegelUpperHalfSpace_opIm_posDef noncommutingSiegel2Point)
  have hWdet : IsUnit (C * Z + D).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  intro h
  have hcomm : (C * Z + D) * (A * Z + B) = (A * Z + B) * (C * Z + D) := by
    calc
      (C * Z + D) * (A * Z + B)
          = (C * Z + D) * ((A * Z + B) * ((C * Z + D)⁻¹ * (C * Z + D))) := by
              rw [Matrix.nonsing_inv_mul _ hWdet, Matrix.mul_one]
      _ = (C * Z + D) * ((A * Z + B) * (C * Z + D)⁻¹) * (C * Z + D) := by
              simp only [Matrix.mul_assoc]
      _ = (C * Z + D) * ((C * Z + D)⁻¹ * (A * Z + B)) * (C * Z + D) := by rw [h]
      _ = ((C * Z + D) * (C * Z + D)⁻¹) * (A * Z + B) * (C * Z + D) := by
              simp only [Matrix.mul_assoc]
      _ = (A * Z + B) * (C * Z + D) := by
              rw [Matrix.mul_nonsing_inv _ hWdet, Matrix.one_mul]
  have hW_eq : C * Z + D = !![1 + Complex.I, Complex.I; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, C, D, Z, blockC, blockD, γ,
          noncommutingSp4Witness, noncommutingSiegel2Point, SiegelUpperHalfSpace.val, map_apply,
          toBlocks₂₁, toBlocks₂₂, fromBlocks, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; norm_num; try ring)
  have hN_eq : A * Z + B = !![Complex.I, Complex.I; Complex.I, 2 * Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, A, B, Z, blockA, blockB, γ,
          noncommutingSp4Witness, noncommutingSiegel2Point, SiegelUpperHalfSpace.val, map_apply,
          toBlocks₁₁, toBlocks₁₂, fromBlocks, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]; norm_num; try ring)
  rw [hW_eq, hN_eq] at hcomm
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hcomm
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h10
  have hre := congrArg Complex.re h10
  simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat] at hre
  norm_num at hre

/-! ## 5. `Sp(2g, ℝ)` Action on `SiegelUpperHalfSpace g` & `MatrixAutomorphyFactor` Cocycle -/

/-- Fractional-linear action of `Sp2nR g` on `SiegelUpperHalfSpace g`. -/
def siegelSmul {g : ℕ} (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g) : SiegelUpperHalfSpace g :=
  siegelUpperHalfSpaceOfOpIm
    ((blockA γ * τ.val + blockB γ) * (blockC γ * τ.val + blockD γ)⁻¹)
    (fractionalLinear_isSymm (realSymplectic_fromBlocks_isJUnitary γ).1 τ.isSymm
      (jUnitary_denom_isUnit (realSymplectic_fromBlocks_isJUnitary γ).2
        (siegelUpperHalfSpace_opIm_posDef τ)))
    (opIm_fractionalLinear_posDef (realSymplectic_fromBlocks_isJUnitary γ).2
      (siegelUpperHalfSpace_opIm_posDef τ))

@[simp]
theorem siegelSmul_val {g : ℕ} (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g) :
    (siegelSmul γ τ).val =
      (blockA γ * τ.val + blockB γ) * (blockC γ * τ.val + blockD γ)⁻¹ :=
  rfl

private theorem block_one_eq {g : ℕ} :
    blockA (1 : Sp2nR g) = 1 ∧ blockB (1 : Sp2nR g) = 0 ∧
      blockC (1 : Sp2nR g) = 0 ∧ blockD (1 : Sp2nR g) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    by_cases h : i = j <;> simp [blockA, toBlocks₁₁, Matrix.one_apply, h]
  · ext i j
    simp [blockB, toBlocks₁₂]
  · ext i j
    simp [blockC, toBlocks₂₁]
  · ext i j
    by_cases h : i = j <;> simp [blockD, toBlocks₂₂, Matrix.one_apply, h]

private theorem block_mul_eq {g : ℕ} (γ₁ γ₂ : Sp2nR g) :
    blockA (γ₁ * γ₂) = blockA γ₁ * blockA γ₂ + blockB γ₁ * blockC γ₂ ∧
      blockB (γ₁ * γ₂) = blockA γ₁ * blockB γ₂ + blockB γ₁ * blockD γ₂ ∧
      blockC (γ₁ * γ₂) = blockC γ₁ * blockA γ₂ + blockD γ₁ * blockC γ₂ ∧
      blockD (γ₁ * γ₂) = blockC γ₁ * blockB γ₂ + blockD γ₁ * blockD γ₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simp [blockA, blockB, blockC, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, Matrix.mul_apply,
      Fintype.sum_sum_type, Complex.ofReal_sum]
  · ext i j
    simp [blockA, blockB, blockD, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Complex.ofReal_sum]
  · ext i j
    simp [blockC, blockA, blockD, toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Complex.ofReal_sum]
  · ext i j
    simp [blockC, blockB, blockD, toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply,
      Fintype.sum_sum_type, Complex.ofReal_sum]

/-- The matrix automorphy factor `J(γ, τ) = C * τ + D` on `SiegelUpperHalfSpace g`. -/
def siegelJ {g : ℕ} (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g) : Matrix (Fin g) (Fin g) ℂ :=
  blockC γ * τ.val + blockD γ

theorem siegelJ_isUnit {g : ℕ} (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g) :
    IsUnit (siegelJ γ τ) :=
  jUnitary_denom_isUnit (realSymplectic_fromBlocks_isJUnitary γ).2
    (siegelUpperHalfSpace_opIm_posDef τ)

theorem siegelJ_one {g : ℕ} (τ : SiegelUpperHalfSpace g) :
    siegelJ (1 : Sp2nR g) τ = 1 := by
  obtain ⟨_, _, hC, hD⟩ := block_one_eq (g := g)
  simp [siegelJ, hC, hD]

theorem siegelJ_mul {g : ℕ} (γ₁ γ₂ : Sp2nR g) (τ : SiegelUpperHalfSpace g) :
    siegelJ (γ₁ * γ₂) τ = siegelJ γ₁ (siegelSmul γ₂ τ) * siegelJ γ₂ τ := by
  obtain ⟨_, _, hC, hD⟩ := block_mul_eq γ₁ γ₂
  have hU₂ : IsUnit (siegelJ γ₂ τ) := siegelJ_isUnit γ₂ τ
  have hdet₂ : IsUnit (siegelJ γ₂ τ).det := (Matrix.isUnit_iff_isUnit_det _).1 hU₂
  have hinv_mul : (blockC γ₂ * τ.val + blockD γ₂)⁻¹ * (blockC γ₂ * τ.val + blockD γ₂) = 1 :=
    Matrix.nonsing_inv_mul _ hdet₂
  simp only [siegelJ, hC, hD, siegelSmul_val]
  calc
    (blockC γ₁ * blockA γ₂ + blockD γ₁ * blockC γ₂) * τ.val +
        (blockC γ₁ * blockB γ₂ + blockD γ₁ * blockD γ₂)
        = blockC γ₁ * ((blockA γ₂ * τ.val + blockB γ₂) * 1) +
            blockD γ₁ * (blockC γ₂ * τ.val + blockD γ₂) := by
              rw [Matrix.mul_one]
              simp only [add_mul, mul_add, Matrix.mul_assoc]
              abel
    _ = blockC γ₁ * ((blockA γ₂ * τ.val + blockB γ₂) *
            ((blockC γ₂ * τ.val + blockD γ₂)⁻¹ * (blockC γ₂ * τ.val + blockD γ₂))) +
            blockD γ₁ * (blockC γ₂ * τ.val + blockD γ₂) := by
              rw [hinv_mul]
    _ = (blockC γ₁ * ((blockA γ₂ * τ.val + blockB γ₂) * (blockC γ₂ * τ.val + blockD γ₂)⁻¹) +
            blockD γ₁) * (blockC γ₂ * τ.val + blockD γ₂) := by
              simp only [add_mul, Matrix.mul_assoc]

theorem siegelSmul_one {g : ℕ} (τ : SiegelUpperHalfSpace g) :
    siegelSmul (1 : Sp2nR g) τ = τ := by
  apply SiegelUpperHalfSpace.ext
  obtain ⟨hA, hB, hC, hD⟩ := block_one_eq (g := g)
  simp [siegelSmul_val, hA, hB, hC, hD]

theorem siegelSmul_mul {g : ℕ} (γ₁ γ₂ : Sp2nR g) (τ : SiegelUpperHalfSpace g) :
    siegelSmul (γ₁ * γ₂) τ = siegelSmul γ₁ (siegelSmul γ₂ τ) := by
  apply SiegelUpperHalfSpace.ext
  obtain ⟨hA, hB, _, _⟩ := block_mul_eq γ₁ γ₂
  have hU₂ : IsUnit (siegelJ γ₂ τ) := siegelJ_isUnit γ₂ τ
  have hdet₂ : IsUnit (siegelJ γ₂ τ).det := (Matrix.isUnit_iff_isUnit_det _).1 hU₂
  have hinv_mul : (blockC γ₂ * τ.val + blockD γ₂)⁻¹ * (blockC γ₂ * τ.val + blockD γ₂) = 1 :=
    Matrix.nonsing_inv_mul _ hdet₂
  have hnum :
      blockA (γ₁ * γ₂) * τ.val + blockB (γ₁ * γ₂) =
        (blockA γ₁ * (siegelSmul γ₂ τ).val + blockB γ₁) * siegelJ γ₂ τ := by
    simp only [hA, hB, siegelSmul_val, siegelJ]
    calc
      (blockA γ₁ * blockA γ₂ + blockB γ₁ * blockC γ₂) * τ.val +
          (blockA γ₁ * blockB γ₂ + blockB γ₁ * blockD γ₂)
          = blockA γ₁ * ((blockA γ₂ * τ.val + blockB γ₂) * 1) +
              blockB γ₁ * (blockC γ₂ * τ.val + blockD γ₂) := by
                rw [Matrix.mul_one]
                simp only [add_mul, mul_add, Matrix.mul_assoc]
                abel
      _ = blockA γ₁ * ((blockA γ₂ * τ.val + blockB γ₂) *
              ((blockC γ₂ * τ.val + blockD γ₂)⁻¹ * (blockC γ₂ * τ.val + blockD γ₂))) +
              blockB γ₁ * (blockC γ₂ * τ.val + blockD γ₂) := by
                rw [hinv_mul]
      _ = (blockA γ₁ * ((blockA γ₂ * τ.val + blockB γ₂) * (blockC γ₂ * τ.val + blockD γ₂)⁻¹) +
              blockB γ₁) * (blockC γ₂ * τ.val + blockD γ₂) := by
                simp only [add_mul, Matrix.mul_assoc]
  have hden_inv :
      (siegelJ (γ₁ * γ₂) τ)⁻¹ =
        (siegelJ γ₂ τ)⁻¹ * (siegelJ γ₁ (siegelSmul γ₂ τ))⁻¹ := by
    rw [siegelJ_mul]
    exact Matrix.mul_inv_rev (siegelJ γ₁ (siegelSmul γ₂ τ)) (siegelJ γ₂ τ)
  change (blockA (γ₁ * γ₂) * τ.val + blockB (γ₁ * γ₂)) * (siegelJ (γ₁ * γ₂) τ)⁻¹ =
      (blockA γ₁ * (siegelSmul γ₂ τ).val + blockB γ₁) * (siegelJ γ₁ (siegelSmul γ₂ τ))⁻¹
  rw [hnum, hden_inv]
  calc
    (blockA γ₁ * (siegelSmul γ₂ τ).val + blockB γ₁) * siegelJ γ₂ τ *
        ((siegelJ γ₂ τ)⁻¹ * (siegelJ γ₁ (siegelSmul γ₂ τ))⁻¹)
        = (blockA γ₁ * (siegelSmul γ₂ τ).val + blockB γ₁) *
            (siegelJ γ₂ τ * (siegelJ γ₂ τ)⁻¹) * (siegelJ γ₁ (siegelSmul γ₂ τ))⁻¹ := by
              simp only [Matrix.mul_assoc]
    _ = (blockA γ₁ * (siegelSmul γ₂ τ).val + blockB γ₁) * (siegelJ γ₁ (siegelSmul γ₂ τ))⁻¹ := by
              rw [Matrix.mul_nonsing_inv _ hdet₂, Matrix.mul_one]

/-- Genuine `MulAction (Sp2nR g) (SiegelUpperHalfSpace g)`. -/
instance instMulActionSp2nRSiegel (g : ℕ) : MulAction (Sp2nR g) (SiegelUpperHalfSpace g) where
  smul := siegelSmul
  one_smul := siegelSmul_one
  mul_smul := siegelSmul_mul

/-- Genuine matrix-valued automorphy factor `J(γ, τ) = C * τ + D` in `Matrix (Fin g) (Fin g) ℂ`
instantiating `InfoGeometry.Algebraic.Cartan.MatrixAutomorphyFactor`. -/
def siegelMatrixAutomorphyFactor (g : ℕ) :
    MatrixAutomorphyFactor (Sp2nR g) (SiegelUpperHalfSpace g) (Matrix (Fin g) (Fin g) ℂ) where
  toFun := siegelJ
  map_one := siegelJ_one
  map_mul := siegelJ_mul

/-- Scalar determinant rotor cocycle `det (C * τ + D)` via `MatrixAutomorphyFactor.toRotorCocycle`. -/
def siegelDetRotorCocycle (g : ℕ) :
    CartanRotorCocycle (Sp2nR g) (SiegelUpperHalfSpace g) ℂ :=
  (siegelMatrixAutomorphyFactor g).toRotorCocycle Matrix.detMonoidHom

/-- The scalar determinant cocycle is nonvanishing on every `(γ, τ)` pair. -/
theorem siegelDetRotorCocycle_ne_zero {g : ℕ} (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g) :
    siegelDetRotorCocycle g γ τ ≠ 0 := by
  change (siegelJ γ τ).det ≠ 0
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (siegelJ_isUnit γ τ)).ne_zero

/-- Integer-weight scalar determinant cocycle `det (C * τ + D)^k` in `MulActionCocycle`. -/
def siegelWeightDetCocycle (g : ℕ) (k : ℤ) :
    MulActionCocycle (Sp2nR g) (SiegelUpperHalfSpace g) ℂ where
  toFun γ τ := (siegelDetRotorCocycle g γ τ) ^ k
  map_one τ := by
    have h1 : siegelDetRotorCocycle g 1 τ = 1 := (siegelDetRotorCocycle g).map_one τ
    rw [h1, _root_.one_zpow]
  map_mul γ₁ γ₂ τ := by
    have hm : siegelDetRotorCocycle g (γ₁ * γ₂) τ =
        siegelDetRotorCocycle g γ₁ (γ₂ • τ) * siegelDetRotorCocycle g γ₂ τ :=
      (siegelDetRotorCocycle g).map_mul γ₁ γ₂ τ
    rw [hm, mul_zpow]

/-! ## 6. Rank-1 Specialization (`g = 1`) to `SL(2, ℝ)`, `SL(2, ℤ)`, `SouriauModularS`, and `PSL2Z` -/

/-- Canonical group homomorphism `SL(2, ℝ) →* Sp(2, ℝ)` embedding `2 × 2` matrices into
`1 × 1`-block symplectic matrices. -/
def sl2RToSp2R : SL2R →* Sp2nR 1 where
  toFun g :=
    ⟨fromBlocks !![g.1 0 0] !![g.1 0 1] !![g.1 1 0] !![g.1 1 1], by
      rw [_root_.SymplecticGroup.fromBlocks_mem_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
      · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
      · ext i j; fin_cases i; fin_cases j
        have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
          have hg := g.2
          rw [Matrix.det_fin_two] at hg
          exact hg
        simpa [Matrix.mul_apply, mul_comm] using hdet⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      · fin_cases i; fin_cases j; simp [fromBlocks]
  map_mul' g h := by
    apply Subtype.ext
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      · fin_cases i; fin_cases j
        simp [fromBlocks, Matrix.mul_apply, Fin.sum_univ_two]

/-- Embed Mathlib's complex `UpperHalfPlane` into `SiegelUpperHalfSpace 1`. -/
def uhpToSiegelOne (τ : UpperHalfPlane) : SiegelUpperHalfSpace 1 :=
  ⟨!![(τ : ℂ)],
    by ext i j; fin_cases i; fin_cases j; rfl,
    by
      have him : (!![(τ : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ).map Complex.im = !![τ.im] := by
        ext i j; fin_cases i; fin_cases j; rfl
      rw [him, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv => ?_⟩
      have hv0 : v 0 ≠ 0 := by
        intro h
        apply hv
        ext i; fin_cases i; exact h
      have hquad : star v ⬝ᵥ !![τ.im] *ᵥ v = τ.im * (v 0) ^ 2 := by
        simp [dotProduct, Matrix.mulVec]
        ring
      rw [hquad]
      exact mul_pos τ.im_pos (sq_pos_of_ne_zero hv0)⟩

/-- Embed `RealUpperHalfPlane` into `SiegelUpperHalfSpace 1`. -/
def realUHPToSiegelOne (τ : InfoGeometry.Geometry.RealUpperHalfPlane) : SiegelUpperHalfSpace 1 :=
  uhpToSiegelOne (InfoGeometry.Compatibility.realToMathlibUHP τ)

/-- Embed `PositiveSouriauTemperature` into `SiegelUpperHalfSpace 1`. -/
def souriauTempToSiegelOne (θ : PositiveSouriauTemperature) : SiegelUpperHalfSpace 1 :=
  realUHPToSiegelOne (PositiveSouriauTemperature.toRealUpperHalfPlane θ)

private theorem block_sl2RToSp2R (g : SL2R) :
    blockA (sl2RToSp2R g) = !![(g.1 0 0 : ℂ)] ∧
      blockB (sl2RToSp2R g) = !![(g.1 0 1 : ℂ)] ∧
      blockC (sl2RToSp2R g) = !![(g.1 1 0 : ℂ)] ∧
      blockD (sl2RToSp2R g) = !![(g.1 1 1 : ℂ)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext i j; fin_cases i; fin_cases j
      simp [blockA, blockB, blockC, blockD, sl2RToSp2R, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

/-- Equivariance of `sl2RToSp2R` with Mathlib's `SL(2, ℝ)` Möbius action on `UpperHalfPlane`. -/
theorem sl2RToSp2R_smul_uhpToSiegelOne (g : SL2R) (τ : UpperHalfPlane) :
    sl2RToSp2R g • uhpToSiegelOne τ = uhpToSiegelOne (g • τ) := by
  apply SiegelUpperHalfSpace.ext
  ext i j
  fin_cases i; fin_cases j
  obtain ⟨hA, hB, hC, hD⟩ := block_sl2RToSp2R g
  change ((blockA (sl2RToSp2R g) * (uhpToSiegelOne τ).val + blockB (sl2RToSp2R g)) *
      (blockC (sl2RToSp2R g) * (uhpToSiegelOne τ).val + blockD (sl2RToSp2R g))⁻¹) 0 0 =
    ((g • τ : UpperHalfPlane) : ℂ)
  rw [hA, hB, hC, hD]
  have hsmul : ((g • τ : UpperHalfPlane) : ℂ) =
      ((g.1 0 0 : ℂ) * (τ : ℂ) + (g.1 0 1 : ℂ)) /
        ((g.1 1 0 : ℂ) * (τ : ℂ) + (g.1 1 1 : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  rw [hsmul]
  have hnum : (!![(g.1 0 0 : ℂ)] * (uhpToSiegelOne τ).val + !![(g.1 0 1 : ℂ)]) =
      !![(g.1 0 0 : ℂ) * (τ : ℂ) + (g.1 0 1 : ℂ)] := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, uhpToSiegelOne, SiegelUpperHalfSpace.val, Matrix.of_apply,
      Matrix.cons_val_fin_one]
  have hden : (!![(g.1 1 0 : ℂ)] * (uhpToSiegelOne τ).val + !![(g.1 1 1 : ℂ)]) =
      !![(g.1 1 0 : ℂ) * (τ : ℂ) + (g.1 1 1 : ℂ)] := by
    ext a b; fin_cases a; fin_cases b
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, uhpToSiegelOne, SiegelUpperHalfSpace.val, Matrix.of_apply,
      Matrix.cons_val_fin_one]
  rw [hnum, hden]
  have hinv : (!![(g.1 1 0 : ℂ) * (τ : ℂ) + (g.1 1 1 : ℂ)])⁻¹ 0 0 =
      ((g.1 1 0 : ℂ) * (τ : ℂ) + (g.1 1 1 : ℂ))⁻¹ := by
    rw [Matrix.inv_def, Matrix.det_fin_one]
    simp [Matrix.adjugate_fin_one]
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.of_apply, Matrix.cons_val_fin_one]
  rw [hinv, div_eq_mul_inv]

/-- `SouriauModularS.modularS` fixes `unitImaginary` inside `SiegelUpperHalfSpace 1`. -/
theorem sl2RToSp2R_modularS_smul_unitImaginary :
    sl2RToSp2R PositiveSouriauTemperature.modularS •
        souriauTempToSiegelOne PositiveSouriauTemperature.unitImaginary =
      souriauTempToSiegelOne PositiveSouriauTemperature.unitImaginary := by
  have hS := PositiveSouriauTemperature.modularS_smul_unitImaginary
  have hreal :
      PositiveSouriauTemperature.modularS •
          PositiveSouriauTemperature.toRealUpperHalfPlane
            PositiveSouriauTemperature.unitImaginary =
        PositiveSouriauTemperature.toRealUpperHalfPlane
          PositiveSouriauTemperature.unitImaginary := by
    rw [← PositiveSouriauTemperature.toRealUpperHalfPlane_smul, hS]
  have hshadow :
      InfoGeometry.Compatibility.realToMathlibUHP
          (PositiveSouriauTemperature.modularS •
            PositiveSouriauTemperature.toRealUpperHalfPlane
              PositiveSouriauTemperature.unitImaginary) =
        PositiveSouriauTemperature.modularS •
          InfoGeometry.Compatibility.realToMathlibUHP
            (PositiveSouriauTemperature.toRealUpperHalfPlane
              PositiveSouriauTemperature.unitImaginary) :=
    InfoGeometry.Compatibility.smul_shadow_SL2R_proof PositiveSouriauTemperature.modularS
      (PositiveSouriauTemperature.toRealUpperHalfPlane PositiveSouriauTemperature.unitImaginary)
  unfold souriauTempToSiegelOne realUHPToSiegelOne
  rw [sl2RToSp2R_smul_uhpToSiegelOne, ← hshadow, hreal]

/-- Automorphy cocycle readout on `SouriauModularS.modularS`: `J(S, τ) = !![τ]`. -/
theorem siegelAutomorphy_modularS (τ : UpperHalfPlane) :
    siegelMatrixAutomorphyFactor 1
      (sl2RToSp2R PositiveSouriauTemperature.modularS) (uhpToSiegelOne τ) = !![(τ : ℂ)] := by
  obtain ⟨_, _, hC, hD⟩ := block_sl2RToSp2R PositiveSouriauTemperature.modularS
  change blockC (sl2RToSp2R PositiveSouriauTemperature.modularS) * (uhpToSiegelOne τ).val +
      blockD (sl2RToSp2R PositiveSouriauTemperature.modularS) = !![(τ : ℂ)]
  rw [hC, hD]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, PositiveSouriauTemperature.modularS, uhpToSiegelOne,
    SiegelUpperHalfSpace.val, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  norm_num

/-- Automorphy cocycle readout on `RealModularReadout.matrixT`: `J(T, τ) = 1`. -/
theorem siegelAutomorphy_matrixT (τ : UpperHalfPlane) :
    siegelMatrixAutomorphyFactor 1
      (sl2RToSp2R (sl2zToSL2R matrixT)) (uhpToSiegelOne τ) = 1 := by
  obtain ⟨_, _, hC, hD⟩ := block_sl2RToSp2R (sl2zToSL2R matrixT)
  change blockC (sl2RToSp2R (sl2zToSL2R matrixT)) * (uhpToSiegelOne τ).val +
      blockD (sl2RToSp2R (sl2zToSL2R matrixT)) = 1
  rw [hC, hD]
  have h10 : ((sl2zToSL2R matrixT : Matrix (Fin 2) (Fin 2) ℝ) 1 0) = 0 := by
    change ((matrixT.1 1 0 : ℤ) : ℝ) = 0
    norm_num [matrixT]
  have h11 : ((sl2zToSL2R matrixT : Matrix (Fin 2) (Fin 2) ℝ) 1 1) = 1 := by
    change ((matrixT.1 1 1 : ℤ) : ℝ) = 1
    norm_num [matrixT]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, h10, h11, uhpToSiegelOne, SiegelUpperHalfSpace.val, Matrix.of_apply,
    Matrix.cons_val_fin_one, Matrix.one_apply_eq]
  norm_num

/-- The actual rank-one Siegel factor `C τ + D` is identically one on the
upper unipotent subgroup `[[1,T],[0,1]]`.  This is the parabolic factor
calculation; it is not a nontrivial unitary Connes cocycle. -/
theorem siegelAutomorphy_upperParabolic (T : ℝ) (τ : UpperHalfPlane) :
    siegelMatrixAutomorphyFactor 1
      (sl2RToSp2R (InfoGeometry.Geometry.ParabolicChiralMoebiusFlow.upperParabolic T))
      (uhpToSiegelOne τ) = 1 := by
  let n : SL2R := InfoGeometry.Geometry.ParabolicChiralMoebiusFlow.upperParabolic T
  obtain ⟨_, _, hC, hD⟩ := block_sl2RToSp2R n
  change blockC (sl2RToSp2R n) * (uhpToSiegelOne τ).val +
      blockD (sl2RToSp2R n) = 1
  rw [hC, hD]
  have h10 : ((n.1 1 0 : ℝ) : ℂ) = 0 := by
    simp [n, InfoGeometry.Geometry.ParabolicChiralMoebiusFlow.upperParabolic]
  have h11 : ((n.1 1 1 : ℝ) : ℂ) = 1 := by
    simp [n, InfoGeometry.Geometry.ParabolicChiralMoebiusFlow.upperParabolic]
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, h10, h11, uhpToSiegelOne, SiegelUpperHalfSpace.val,
    Matrix.of_apply, Matrix.cons_val_fin_one, Matrix.one_apply_eq]
  norm_num

/-- On the positive diagonal Cartan element `diag(a,a⁻¹)`, the rank-one
Siegel factor is the scalar `a⁻¹`; it differs from one whenever `a ≠ 1`.
This calculation keeps the hyperbolic Cartan factor distinct from the
unipotent parabolic factor above. -/
theorem siegelAutomorphy_cartanFactor (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1)
    (τ : UpperHalfPlane) :
    siegelMatrixAutomorphyFactor 1
      (sl2RToSp2R
        (⟨!![a, 0; 0, a⁻¹], by
          have ha0 : a ≠ 0 := ne_of_gt ha
          simp [Matrix.det_fin_two, ha0]⟩ : SL2R))
      (uhpToSiegelOne τ) = !![((a⁻¹ : ℝ) : ℂ)] ∧ a⁻¹ ≠ 1 := by
  let g : SL2R := ⟨!![a, 0; 0, a⁻¹], by
    have ha0 : a ≠ 0 := ne_of_gt ha
    simp [Matrix.det_fin_two, ha0]⟩
  have hfactor : siegelMatrixAutomorphyFactor 1 (sl2RToSp2R g) (uhpToSiegelOne τ) =
      !![((a⁻¹ : ℝ) : ℂ)] := by
    obtain ⟨_, _, hC, hD⟩ := block_sl2RToSp2R g
    change blockC (sl2RToSp2R g) * (uhpToSiegelOne τ).val +
        blockD (sl2RToSp2R g) = !![((a⁻¹ : ℝ) : ℂ)]
    rw [hC, hD]
    have h10 : ((g.1 1 0 : ℝ) : ℂ) = 0 := by simp [g]
    have h11 : ((g.1 1 1 : ℝ) : ℂ) = (a⁻¹ : ℝ) := by simp [g]
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, h10, h11,
      uhpToSiegelOne, SiegelUpperHalfSpace.val, Matrix.of_apply,
      Matrix.cons_val_fin_one]
    ring
  refine ⟨?_, ?_⟩
  · simpa [g] using hfactor
  · intro h
    apply ha1
    have hmul : a * a⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt ha)
    rw [h] at hmul
    simpa using hmul

/-- The Cartan automorphy factor above is not unitary for positive `a ≠ 1`:
its scalar modulus squared cannot equal one. -/
theorem siegelAutomorphy_cartan_not_unitary (a : ℝ) (ha : 0 < a) (ha1 : a ≠ 1)
    (τ : UpperHalfPlane) :
    star (siegelMatrixAutomorphyFactor 1
      (sl2RToSp2R
        (⟨!![a, 0; 0, a⁻¹], by
          have ha0 : a ≠ 0 := ne_of_gt ha
          simp [Matrix.det_fin_two, ha0]⟩ : SL2R))
      (uhpToSiegelOne τ)) *
    siegelMatrixAutomorphyFactor 1
      (sl2RToSp2R
        (⟨!![a, 0; 0, a⁻¹], by
          have ha0 : a ≠ 0 := ne_of_gt ha
          simp [Matrix.det_fin_two, ha0]⟩ : SL2R))
      (uhpToSiegelOne τ) ≠ 1 := by
  rw [(siegelAutomorphy_cartanFactor a ha ha1 τ).1]
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
  have hcomplex : ((a⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply] using h00
  have hreal : a⁻¹ * a⁻¹ = 1 := by exact_mod_cast hcomplex
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hsq : 1 = a * a := by
    have hmul := congrArg (fun x => a * x * a) hreal
    simpa [mul_assoc, ha0] using hmul
  have : a = 1 := (mul_self_eq_one_iff.mp hsq.symm).resolve_right
    (ne_of_gt (lt_trans (by norm_num : (-1 : ℝ) < 0) ha))
  exact ha1 this

/-- Compatibility with `MathlibModularShadow.SL2Z` (`smul_shadow_SL2Z`) and `PSL2Z.SL2Z`. -/
theorem sl2z_shadow_siegelOne (g : InfoGeometry.Compatibility.SL2Z)
    (τ : InfoGeometry.Geometry.RealUpperHalfPlane) :
    sl2RToSp2R (sl2zToSL2R g) • realUHPToSiegelOne τ =
      realUHPToSiegelOne (g • τ) := by
  unfold realUHPToSiegelOne
  rw [sl2RToSp2R_smul_uhpToSiegelOne, InfoGeometry.Compatibility.smul_shadow_SL2Z]
  have h1 := InfoGeometry.Compatibility.smul_shadow_SL2R_proof (sl2zToSL2R g) τ
  have h2 : InfoGeometry.Compatibility.realToMathlibUHP (sl2zToSL2R g • τ) =
      sl2zToSL2R g • InfoGeometry.Compatibility.realToMathlibUHP τ := by
    simpa [InfoGeometry.Compatibility.realToComplexEquiv] using h1
  rw [h2]

theorem psl2z_S_T_siegelOne (τ : UpperHalfPlane) :
    (sl2RToSp2R (sl2zToSL2R (PSL2Z.SL2Z.toMathlib PSL2Z.SL2Z.S)) • uhpToSiegelOne τ =
        uhpToSiegelOne (PSL2Z.mk PSL2Z.SL2Z.S • τ)) ∧
      (sl2RToSp2R (sl2zToSL2R (PSL2Z.SL2Z.toMathlib PSL2Z.SL2Z.T)) • uhpToSiegelOne τ =
        uhpToSiegelOne (PSL2Z.mk PSL2Z.SL2Z.T • τ)) := by
  constructor <;> · rw [sl2RToSp2R_smul_uhpToSiegelOne]; rfl

/-! ## 7. Operator Cayley Transform `opCayley`, Disk Congruence, and `S`-Inversion Flip -/

/-- Operator Cayley transform `opCayley Z = (Z - i I) * (Z + i I)⁻¹` on `Matrix (Fin n) (Fin n) ℂ`. -/
def opCayley {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Z - Complex.I • 1) * (Z + Complex.I • 1)⁻¹

/-- Whenever `(opIm Z).PosDef`, `Z + i I` is unconditionally invertible. -/
theorem opIm_posDef_add_I_isUnit {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hPos : (opIm Z).PosDef) : IsUnit (Z + Complex.I • 1) := by
  have hIm1 : opIm (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = opIm Z + 1 := by
    have hdiff : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) -
        (Z + Complex.I • 1)ᴴ = (Z - Zᴴ) + (2 * Complex.I) • 1 := by
      have hH : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ =
          Zᴴ - Complex.I • 1 := by
        simp [conjTranspose_add, conjTranspose_smul, Complex.conj_I, sub_eq_add_neg]
      rw [hH]
      module
    rw [opIm, hdiff, smul_add, smul_smul]
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    rw [inv_mul_cancel₀ h2i, one_smul]
    rfl
  have hPos' : (opIm (Z + Complex.I • 1)).PosDef := by
    rw [hIm1]
    exact hPos.add_posSemidef Matrix.PosSemidef.one
  exact opIm_posDef_isUnit hPos'

/-- Commutativity of `(Z - i I)` with `(Z + i I)⁻¹` when `IsUnit (Z + i I)`. -/
theorem opCayley_eq_left_inv_mul {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit (Z + Complex.I • 1)) :
    opCayley Z = (Z + Complex.I • 1)⁻¹ * (Z - Complex.I • 1) := by
  set M := Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hU
  have hsub : Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) = M - (2 * Complex.I) • 1 := by
    dsimp [M]
    module
  rw [opCayley, hsub]
  calc
    (M - (2 * Complex.I) • 1) * M⁻¹
        = M * M⁻¹ - (2 * Complex.I) • (1 * M⁻¹) := by
            simp only [sub_mul, Matrix.smul_mul]
    _ = M⁻¹ * M - (2 * Complex.I) • (M⁻¹ * 1) := by
            rw [Matrix.mul_nonsing_inv M hdet, Matrix.nonsing_inv_mul M hdet, one_mul, mul_one]
    _ = M⁻¹ * (M - (2 * Complex.I) • 1) := by
            simp only [mul_sub, Matrix.mul_smul]

/-- Operator Cayley congruence positivity:
`1 - (opCayley Z)ᴴ * opCayley Z = (4 : ℂ) • (Z + i I)⁻ᴴ * opIm Z * (Z + i I)⁻¹`. -/
theorem opCayley_congruence_positivity {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnit (Z + Complex.I • 1)) :
    1 - (opCayley Z)ᴴ * opCayley Z =
      (4 : ℂ) • (Z + Complex.I • 1)⁻¹ᴴ * opIm Z * (Z + Complex.I • 1)⁻¹ := by
  set M := Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  set N := Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hU
  have hMinvH : M⁻¹ᴴ * Mᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv M hdet, Matrix.conjTranspose_one]
  have hdiff : Mᴴ * M - Nᴴ * N = (4 : ℂ) • opIm Z := by
    have hM : Mᴴ = Zᴴ - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      simp [M, conjTranspose_add, conjTranspose_smul, Complex.conj_I, sub_eq_add_neg]
    have hN : Nᴴ = Zᴴ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      simp [N, conjTranspose_smul, Complex.conj_I, sub_eq_add_neg]
    rw [hM, hN]
    have hexp :
        (Zᴴ - Complex.I • 1) * (Z + Complex.I • 1) -
          (Zᴴ + Complex.I • 1) * (Z - Complex.I • 1) =
          (-2 * Complex.I) • (Z - Zᴴ) := by
      simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one]
      module
    rw [hexp, opIm, smul_smul]
    congr 1
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    field_simp [h2i]
    rw [Complex.I_sq]
    norm_num
  calc
    1 - (opCayley Z)ᴴ * opCayley Z
        = M⁻¹ᴴ * Mᴴ * (M * M⁻¹) - (M⁻¹ᴴ * Nᴴ) * (N * M⁻¹) := by
            rw [opCayley, Matrix.conjTranspose_mul, hMinvH, Matrix.one_mul,
              Matrix.mul_nonsing_inv M hdet]
    _ = M⁻¹ᴴ * (Mᴴ * M - Nᴴ * N) * M⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = M⁻¹ᴴ * ((4 : ℂ) • opIm Z) * M⁻¹ := by rw [hdiff]
    _ = (4 : ℂ) • M⁻¹ᴴ * opIm Z * M⁻¹ := by
            simp only [Matrix.smul_mul, Matrix.mul_smul]

/-- Operator Siegel disk positivity: if `(opIm Z).PosDef`, then both `1 - Wᴴ * W` and
`1 - W * Wᴴ` are `PosDef` for `W = opCayley Z`. -/
theorem opCayley_disk_posDef {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hPos : (opIm Z).PosDef) :
    (1 - (opCayley Z)ᴴ * opCayley Z).PosDef ∧
      (1 - opCayley Z * (opCayley Z)ᴴ).PosDef := by
  have hU := opIm_posDef_add_I_isUnit hPos
  have hdet : IsUnit (Z + Complex.I • 1).det := (Matrix.isUnit_iff_isUnit_det _).1 hU
  have hUinv : IsUnit (Z + Complex.I • 1)⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_nonsing_inv_det _ hdet)
  have hPos4 : ((4 : ℂ) • opIm Z).PosDef := hPos.smul (by norm_num : (0 : ℂ) < 4)
  have hleft : (1 - (opCayley Z)ᴴ * opCayley Z).PosDef := by
    rw [opCayley_congruence_positivity hU]
    have hcong := (hUinv.posDef_star_left_conjugate_iff).2 hPos4
    rw [Matrix.star_eq_conjTranspose] at hcong
    simpa only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] using hcong
  have hcomm_conj :
      1 - opCayley Z * (opCayley Z)ᴴ =
        (Z + Complex.I • 1)⁻¹ * ((4 : ℂ) • opIm Z) * (Z + Complex.I • 1)⁻¹ᴴ := by
    rw [opCayley_eq_left_inv_mul hU, Matrix.conjTranspose_mul]
    have hdiff :
        (Z + Complex.I • 1) * (Z + Complex.I • 1)ᴴ -
          (Z - Complex.I • 1) * (Z - Complex.I • 1)ᴴ = (4 : ℂ) • opIm Z := by
      have hM : (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ =
          Zᴴ - Complex.I • 1 := by
        simp [conjTranspose_add, conjTranspose_smul, Complex.conj_I, sub_eq_add_neg]
      have hN : (Z - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ =
          Zᴴ + Complex.I • 1 := by
        simp [conjTranspose_smul, Complex.conj_I, sub_eq_add_neg]
      rw [hM, hN]
      have hexp :
          (Z + Complex.I • 1) * (Zᴴ - Complex.I • 1) -
            (Z - Complex.I • 1) * (Zᴴ + Complex.I • 1) =
            (-2 * Complex.I) • (Z - Zᴴ) := by
        simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          one_mul, mul_one]
        module
      rw [hexp, opIm, smul_smul]
      congr 1
      have h2i : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
      field_simp [h2i]
      rw [Complex.I_sq]
      norm_num
    have hMinvH : (Z + Complex.I • 1)ᴴ * (Z + Complex.I • 1)⁻¹ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.conjTranspose_one]
    calc
      1 - ((Z + Complex.I • 1)⁻¹ * (Z - Complex.I • 1)) *
            ((Z - Complex.I • 1)ᴴ * (Z + Complex.I • 1)⁻¹ᴴ)
          = (Z + Complex.I • 1)⁻¹ * (Z + Complex.I • 1) *
              ((Z + Complex.I • 1)ᴴ * (Z + Complex.I • 1)⁻¹ᴴ) -
              ((Z + Complex.I • 1)⁻¹ * (Z - Complex.I • 1)) *
                ((Z - Complex.I • 1)ᴴ * (Z + Complex.I • 1)⁻¹ᴴ) := by
            rw [Matrix.nonsing_inv_mul _ hdet, hMinvH, Matrix.mul_one]
      _ = (Z + Complex.I • 1)⁻¹ *
            ((Z + Complex.I • 1) * (Z + Complex.I • 1)ᴴ -
              (Z - Complex.I • 1) * (Z - Complex.I • 1)ᴴ) * (Z + Complex.I • 1)⁻¹ᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Z + Complex.I • 1)⁻¹ * ((4 : ℂ) • opIm Z) * (Z + Complex.I • 1)⁻¹ᴴ := by
            rw [hdiff]
  have hright : (1 - opCayley Z * (opCayley Z)ᴴ).PosDef := by
    rw [hcomm_conj]
    have hcong := (hUinv.posDef_star_right_conjugate_iff).2 hPos4
    rwa [Matrix.star_eq_conjTranspose] at hcong
  exact ⟨hleft, hright⟩

/-- Modular `S`-inversion flips the sign of `opCayley`:
`opCayley (-Z⁻¹) = - opCayley Z`. -/
theorem opCayley_S_inversion_flip {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : IsUnit Z) (hZp : IsUnit (Z + Complex.I • 1))
    (hZm : IsUnit (-Z⁻¹ + Complex.I • 1)) :
    opCayley (-Z⁻¹) = - opCayley Z := by
  have hZdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).1 hZ
  have hZpdet : IsUnit (Z + Complex.I • 1).det := (Matrix.isUnit_iff_isUnit_det _).1 hZp
  have hZmdet : IsUnit (-Z⁻¹ + Complex.I • 1).det := (Matrix.isUnit_iff_isUnit_det _).1 hZm
  have hnum : -Z⁻¹ - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) =
      -(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (Z - Complex.I • 1) * Z⁻¹ := by
    simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_sub, Matrix.sub_mul]
    rw [Matrix.mul_nonsing_inv Z hZdet]
    simp only [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  have hden : -Z⁻¹ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) =
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (Z + Complex.I • 1) * Z⁻¹ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
      Matrix.add_mul]
    rw [Matrix.mul_nonsing_inv Z hZdet]
    simp only [smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  have hmul :
      opCayley (-Z⁻¹) * (-Z⁻¹ + Complex.I • 1) = (- opCayley Z) * (-Z⁻¹ + Complex.I • 1) := by
    calc
      opCayley (-Z⁻¹) * (-Z⁻¹ + Complex.I • 1)
          = (-Z⁻¹ - Complex.I • 1) * ((-Z⁻¹ + Complex.I • 1)⁻¹ * (-Z⁻¹ + Complex.I • 1)) := by
              rw [opCayley, Matrix.mul_assoc]
      _ = -Z⁻¹ - Complex.I • 1 := by
              rw [Matrix.nonsing_inv_mul _ hZmdet, Matrix.mul_one]
      _ = -(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (Z - Complex.I • 1) * Z⁻¹ := hnum
      _ = -((Z - Complex.I • 1) * ((Z + Complex.I • 1)⁻¹ * (Z + Complex.I • 1)) *
            (Complex.I • 1) * Z⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hZpdet, Matrix.mul_one]
              simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.one_mul, Matrix.mul_one]
      _ = (- opCayley Z) * ((Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (Z + Complex.I • 1) * Z⁻¹) := by
              simp only [opCayley, Matrix.neg_mul, Matrix.mul_assoc, Matrix.smul_mul,
                Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
              rw [smul_neg]
      _ = (- opCayley Z) * (-Z⁻¹ + Complex.I • 1) := by rw [← hden]
  exact hZm.mul_right_cancel hmul

/-- Higher-genus Siegel `S` involution `S_g = [[0, -I], [I, 0]]` in `Sp2nR g`. -/
def siegelS (g : ℕ) : Sp2nR g :=
  ⟨Matrix.J (Fin g) ℝ, _root_.SymplecticGroup.J_mem (Fin g) ℝ⟩

/-- At `g = 1`, `siegelS 1` coincides with `sl2RToSp2R SouriauModularS.modularS`. -/
theorem siegelS_one_eq :
    siegelS 1 = sl2RToSp2R PositiveSouriauTemperature.modularS := by
  apply Subtype.ext
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    · fin_cases i; fin_cases j
      simp [siegelS, Matrix.J, sl2RToSp2R, PositiveSouriauTemperature.modularS, fromBlocks]

/-- Action of `siegelS g` on `SiegelUpperHalfSpace g` is `-τ⁻¹`. -/
theorem siegelS_smul_val {g : ℕ} (τ : SiegelUpperHalfSpace g) :
    (siegelS g • τ).val = -(τ.val)⁻¹ := by
  change (blockA (siegelS g) * τ.val + blockB (siegelS g)) *
      (blockC (siegelS g) * τ.val + blockD (siegelS g))⁻¹ = -(τ.val)⁻¹
  have hA : blockA (siegelS g) = 0 := by
    ext i j; simp [blockA, siegelS, Matrix.J, toBlocks₁₁]
  have hB : blockB (siegelS g) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [blockB, siegelS, Matrix.J, toBlocks₁₂, Matrix.one_apply, h]
  have hC : blockC (siegelS g) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [blockC, siegelS, Matrix.J, toBlocks₂₁, Matrix.one_apply, h]
  have hD : blockD (siegelS g) = 0 := by
    ext i j; simp [blockD, siegelS, Matrix.J, toBlocks₂₂]
  rw [hA, hB, hC, hD]
  simp

/-- `siegelS g` flips the sign of `opCayley` on every `τ : SiegelUpperHalfSpace g`. -/
theorem opCayley_siegelS_flip {g : ℕ} (τ : SiegelUpperHalfSpace g) :
    opCayley ((siegelS g • τ).val) = - opCayley τ.val := by
  rw [siegelS_smul_val]
  have hZ : IsUnit τ.val := opIm_posDef_isUnit (siegelUpperHalfSpace_opIm_posDef τ)
  have hZp : IsUnit (τ.val + Complex.I • 1) :=
    opIm_posDef_add_I_isUnit (siegelUpperHalfSpace_opIm_posDef τ)
  have hZm : IsUnit (-(τ.val)⁻¹ + Complex.I • 1) := by
    rw [← siegelS_smul_val τ]
    exact opIm_posDef_add_I_isUnit (siegelUpperHalfSpace_opIm_posDef (siegelS g • τ))
  exact opCayley_S_inversion_flip hZ hZp hZm

/-- Concrete non-commutativity witness for finite complex matrices (`g = 2`). -/
theorem matrix2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end InfoGeometry.Modular.SiegelOperatorAutomorphyBridge
