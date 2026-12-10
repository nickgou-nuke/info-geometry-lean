/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.MatrixStageLorentzKANSoldering

/-!
# KAN wallpaper finite matrix and `SL(2, ℂ)` Iwasawa decomposition bridge

This module proves:

#### BUCKET 1: CLOSED FINITE & IWASAWA KAN THEOREMS

* `glide_squared_is_translation` and `translation_is_nilpotent_horizon` in the
  `3 × 3` projective matrix representation (`G^2 = T_x`, `(T_x - I)^2 = 0`);
* `K_glide_orthogonal`, `N_glide_unipotent`, `glide_kan_factorization`, and
  `translation_kan_factorization`: explicit `K * A * N` decompositions of `G` and `T_x`;
* `sl2c_full_kan_decomposition`: the full Iwasawa `SL(2, ℂ) = SU(2) · A · N`
  equivalence imported from `MatrixStageLorentzKANSoldering.isSL2C_iff_nonempty_kanData`.

#### BUCKET 2: CONDITIONAL THEOREMS FROM EXPLICIT WITNESSES

None.

#### BUCKET 3: OPEN INTERPRETIVE SCOPE

Crystallographic wallpaper-group classification and physical gravitational/horizon
interpretations lie outside this module's mathematical claim.
-/

noncomputable section
namespace InfoGeometry.Topology.KANWallpaper

open Matrix

/-- The 3x3 projective matrix representation over the reals. -/
abbrev ProjMatrix := Matrix (Fin 3) (Fin 3) ℝ

/--
The glide reflection operator `G` as a 3x3 projective matrix.

It combines the parity flip `y ↦ -y` with a half-translation `x ↦ x + 1/2`.
-/
def G : ProjMatrix :=
  !![1,  0, 1/2;
     0, -1,  0;
     0,  0,  1]

/-- The unit translation operator `T_x`, sending `x ↦ x + 1`. -/
def T_x : ProjMatrix :=
  !![1, 0, 1;
     0, 1, 0;
     0, 0, 1]

/--
The square of the glide reflection is the unit `x` translation.

This is a finite projective-matrix identity.
-/
theorem glide_squared_is_translation : G * G = T_x := by
  ext i j
  fin_cases i <;> fin_cases j <;> {
    simp [Matrix.mul_apply, Fin.sum_univ_three, G, T_x]
    try norm_num
  }

/-- The nilpotent generator of the translation in this finite model, `n = T_x - I`. -/
def n : ProjMatrix := T_x - 1

/--
The translation generator is strictly square-zero.

This is the finite nilpotent `N`-factor shadow used by downstream bridges.
-/
theorem translation_is_nilpotent_horizon : n * n = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, n, T_x, Matrix.one_apply, Matrix.sub_apply]

/-- Orthogonal reflection factor `K_glide ∈ O(3)` for the `3 × 3` glide reflection. -/
def K_glide : ProjMatrix :=
  !![1,  0, 0;
     0, -1, 0;
     0,  0, 1]

/-- Diagonal Cartan factor `A_glide = I` for the unipotent glide translation. -/
def A_glide : ProjMatrix := 1

/-- Unipotent shear factor `N_glide = I + (1/2) n` for the `3 × 3` glide reflection. -/
def N_glide : ProjMatrix := 1 + (1 / 2 : ℝ) • n

/-- `K_glide` is orthogonal (`K^T K = I`). -/
theorem K_glide_orthogonal : K_glide.transpose * K_glide = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, K_glide]

/-- `N_glide` is unipotent: `(N_glide - I)² = 0`. -/
theorem N_glide_unipotent : (N_glide - 1) * (N_glide - 1) = 0 := by
  have hsub : N_glide - 1 = (1 / 2 : ℝ) • n := by
    simp [N_glide]
  rw [hsub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, translation_is_nilpotent_horizon,
    smul_zero, smul_zero]

/-- Explicit `K * A * N` factorization of the `3 × 3` glide matrix `G`. -/
theorem glide_kan_factorization : G = K_glide * A_glide * N_glide := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, G, K_glide, A_glide, N_glide, n, T_x,
      Matrix.one_apply]

/-- Explicit `K * A * N` factorization of the unit translation `T_x = I * I * (I + n)`. -/
theorem translation_kan_factorization : T_x = (1 : ProjMatrix) * 1 * (1 + n) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [n, T_x]

/-- **Full `SL(2, ℂ)` Iwasawa KAN Decomposition Theorem**:
a complex `2 × 2` matrix has unit determinant iff it admits a constructive
`K * A * N` decomposition with `K ∈ SU(2)`, `A = boostA t`, and `N = unipotentN z`. -/
theorem sl2c_full_kan_decomposition (g : Matrix (Fin 2) (Fin 2) ℂ) :
    InfoGeometry.Canonical.MatrixStageLorentzKANSoldering.isSL2C g ↔
      Nonempty (InfoGeometry.Canonical.MatrixStageLorentzKANSoldering.KANData g) :=
  InfoGeometry.Canonical.MatrixStageLorentzKANSoldering.isSL2C_iff_nonempty_kanData g

/-- Explicit non-commutativity witness in `M₃(ℝ)` (`E₀₁` vs `E₀₀`). -/
theorem projMatrix_noncommute :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨!![(1 : ℝ), 0, 0; 0, 0, 0; 0, 0, 0], !![(0 : ℝ), 1, 0; 0, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h01

end InfoGeometry.Topology.KANWallpaper

end noncomputable section
