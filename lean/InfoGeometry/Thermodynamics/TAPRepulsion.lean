/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Formalization Team
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import InfoGeometry.Algebra.FiniteSpinAlgebra

namespace InfoGeometry.Thermodynamics

/-!
# TAP finite algebra and `2 × 2` GOE/GUE level-repulsion geometry

This module establishes:

* finite Hopfield/entropy-production identities (symmetric couplings yield zero
  antisymmetric entropy production, TAP cavity mean);
* `2 × 2` real-symmetric (`GOE`) and complex-Hermitian (`GUE`) eigenvalue and
  discriminant level-repulsion theorems: real eigenvalues `λ₊, λ₋`, characteristic-root
  annihilation, `(λ₊ - λ₋)² = (a - c)² + 4(b² + d²)`, codimension-2 real crossing,
  and codimension-3 complex-Hermitian crossing.
-/

variable {n : Type*} [Fintype n] [DecidableEq n]

/--
The coupling matrix has a finite uniform entry bound.

Since `n` is finite this is the proof-facing condition needed by later
thermodynamic estimates, and it replaces the former vacuous `True` predicate.
-/
def couplingMatrixSet : Set (n → n → ℝ) :=
  {J : n → n → ℝ | ∃ C : ℝ, ∀ i j : n, |J i j| ≤ C}

notation "CouplingMatrix" => fun J => J ∈ couplingMatrixSet

/-- A Hopfield-style finite network is represented here by symmetric weights. -/
class HopfieldNetwork (J : n → n → ℝ) where
  is_symmetric : ∀ i j, J i j = J j i
  equilibrium :
    ∀ i j, J i j - J j i = 0

/-- A finite asymmetric-weight packet.  This is only an algebraic asymmetry
condition, not a theorem about transformers or time. -/
class TransformerNetwork (J : n → n → ℝ) where
  is_asymmetric : ∃ i j, J i j ≠ J j i
  non_equilibrium :
    ∃ i j, J i j - J j i ≠ 0

/-- The Entropy Production rate σ_t in a Non-Equilibrium Spin System.
    σ_t = Σ (J_ij - J_ji) D_ij.
    For symmetric matrices, this is identically zero. -/
noncomputable def EntropyProduction (J : n → n → ℝ) (D : n → n → ℝ) : ℝ :=
  ∑ i, ∑ j, (J i j - J j i) * D i j

omit [DecidableEq n] in
/-- Symmetric weights give zero antisymmetric entropy-production readout. -/
theorem hopfield_zero_entropy (J : n → n → ℝ) [h : HopfieldNetwork J] (D : n → n → ℝ) :
  EntropyProduction J D = 0 := by
  unfold EntropyProduction
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have h_symm := h.is_symmetric i j
  rw [h_symm]
  ring

/-- 
The Thouless-Anderson-Palmer (TAP) Equation for the effective mean field `a_i`.
Includes the Onsager Correction `- V_i * m_i` to prevent a spin from interacting
with its own echo.
-/
noncomputable def TAPCavityMean (J : n → n → ℝ) (m : n → ℝ) (V : n → ℝ) (i : n) : ℝ :=
  (∑ j, J i j * m j) - V i * m i

/-- 
A 2x2 real symmetric matrix representing the local coupling or energy.
-/
def Symmetric2x2 (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![a, b],
    ![b, c]]

/-- 
The discriminant of the characteristic polynomial of a 2x2 symmetric matrix.
Δ = (tr M)² - 4 * det M
-/
def Discriminant (a b c : ℝ) : ℝ :=
  (a + c)^2 - 4 * (a * c - b^2)

/-- 
Lemma: the discriminant simplifies to a sum of squares.
Δ = (a - c)² + 4b²
-/
lemma discriminant_is_sum_of_squares (a b c : ℝ) :
  Discriminant a b c = (a - c)^2 + 4 * b^2 := by
  unfold Discriminant
  ring

/-- 
Degeneracy criterion for the displayed real symmetric `2 × 2` matrix.
Its discriminant vanishes exactly when the diagonal entries agree and the
off-diagonal entry is zero.  This is a finite linear-algebra statement, not a
random-matrix universality theorem.
-/
theorem symmetric2x2_discriminant_zero_iff (a b c : ℝ) :
  Discriminant a b c = 0 ↔ a = c ∧ b = 0 := by
  rw [discriminant_is_sum_of_squares]
  constructor
  · intro h
    -- Sum of two non-negative squares is zero iff both are zero.
    have h1 : 0 ≤ (a - c)^2 := sq_nonneg (a - c)
    have h2 : 0 ≤ 4 * b^2 := by positivity
    have h3 : (a - c)^2 = 0 := by linarith
    have h4 : 4 * b^2 = 0 := by linarith
    constructor
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h3)
    · exact sq_eq_zero_iff.mp (by linarith)
  · intro h
    rcases h with ⟨h_ac, h_b⟩
    rw [h_ac, h_b]
    ring

/-! ## `2 × 2` complex Hermitian (GUE) eigenvalue gap and codimension-3 level repulsion -/

/-- General `2 × 2` complex Hermitian matrix parameterized by `(a, b + i d, c) ∈ ℝ⁴`. -/
def Hermitian2x2 (a b d c : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(a : ℂ), (b : ℂ) + (d : ℂ) * Complex.I],
              ![(b : ℂ) - (d : ℂ) * Complex.I, (c : ℂ)]]

/-- Every `Hermitian2x2 a b d c` is Hermitian (`Mᴴ = M`). -/
theorem hermitian2x2_isHermitian (a b d c : ℝ) :
    Matrix.IsHermitian (Hermitian2x2 a b d c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hermitian2x2, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.conj_ofReal, Complex.conj_I]
  all_goals ring

/-- Squared eigenvalue gap `(λ₊ - λ₋)² = (a - c)² + 4(b² + d²)` for `Hermitian2x2 a b d c`. -/
def gueGapSq (a b d c : ℝ) : ℝ :=
  (a - c) ^ 2 + 4 * (b ^ 2 + d ^ 2)

theorem gueGapSq_nonneg (a b d c : ℝ) : 0 ≤ gueGapSq a b d c := by
  unfold gueGapSq
  positivity

/-- Larger real eigenvalue `λ₊` of `Hermitian2x2 a b d c`. -/
noncomputable def gueEigPlus (a b d c : ℝ) : ℝ :=
  ((a + c) + Real.sqrt (gueGapSq a b d c)) / 2

/-- Smaller real eigenvalue `λ₋` of `Hermitian2x2 a b d c`. -/
noncomputable def gueEigMinus (a b d c : ℝ) : ℝ :=
  ((a + c) - Real.sqrt (gueGapSq a b d c)) / 2

/-- Trace, determinant, and squared gap identities for `(gueEigPlus, gueEigMinus)`. -/
theorem hermitian2x2_charpoly_roots (a b d c : ℝ) :
    gueEigPlus a b d c + gueEigMinus a b d c = a + c ∧
    gueEigPlus a b d c * gueEigMinus a b d c = a * c - (b ^ 2 + d ^ 2) ∧
    (gueEigPlus a b d c - gueEigMinus a b d c) ^ 2 = gueGapSq a b d c := by
  have hsq : Real.sqrt (gueGapSq a b d c) ^ 2 = gueGapSq a b d c :=
    Real.sq_sqrt (gueGapSq_nonneg a b d c)
  refine ⟨?_, ?_, ?_⟩
  · unfold gueEigPlus gueEigMinus; ring
  · unfold gueEigPlus gueEigMinus
    calc (((a + c) + Real.sqrt (gueGapSq a b d c)) / 2) *
          (((a + c) - Real.sqrt (gueGapSq a b d c)) / 2)
        = ((a + c) ^ 2 - Real.sqrt (gueGapSq a b d c) ^ 2) / 4 := by ring
      _ = ((a + c) ^ 2 - gueGapSq a b d c) / 4 := by rw [hsq]
      _ = a * c - (b ^ 2 + d ^ 2) := by simp [gueGapSq]; ring
  · unfold gueEigPlus gueEigMinus
    calc ((((a + c) + Real.sqrt (gueGapSq a b d c)) / 2) -
            (((a + c) - Real.sqrt (gueGapSq a b d c)) / 2)) ^ 2
        = Real.sqrt (gueGapSq a b d c) ^ 2 := by ring
      _ = gueGapSq a b d c := hsq

/-- Characteristic polynomial annihilation: `det (Hermitian2x2 a b d c - λ • 1) = 0` at `λ₊` and `λ₋`. -/
theorem hermitian2x2_eigenvalue_det_zero (a b d c : ℝ) :
    Matrix.det (Hermitian2x2 a b d c - (gueEigPlus a b d c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ∧
    Matrix.det (Hermitian2x2 a b d c - (gueEigMinus a b d c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  obtain ⟨htr, hdet, _⟩ := hermitian2x2_charpoly_roots a b d c
  have hchar : ∀ lam : ℝ,
      Matrix.det (Hermitian2x2 a b d c - (lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((lam ^ 2 - (a + c) * lam + (a * c - (b ^ 2 + d ^ 2)) : ℝ) : ℂ) := by
    intro lam
    simp [Hermitian2x2, Matrix.det_fin_two]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hchar (gueEigPlus a b d c), hchar (gueEigMinus a b d c)]
  have h1 : gueEigPlus a b d c ^ 2 - (a + c) * gueEigPlus a b d c + (a * c - (b ^ 2 + d ^ 2)) = 0 := by
    linear_combination gueEigPlus a b d c * htr - hdet
  have h2 : gueEigMinus a b d c ^ 2 - (a + c) * gueEigMinus a b d c + (a * c - (b ^ 2 + d ^ 2)) = 0 := by
    linear_combination gueEigMinus a b d c * htr - hdet
  exact ⟨by simp [h1], by simp [h2]⟩

/-- **GUE Codimension-3 Level-Crossing Criterion**: complex Hermitian `2 × 2` eigenvalues coalesce
iff three independent real constraints vanish simultaneously (`a = c`, `b = 0`, `d = 0`). -/
theorem gue_level_crossing_codim3 (a b d c : ℝ) :
    gueGapSq a b d c = 0 ↔ a = c ∧ b = 0 ∧ d = 0 := by
  unfold gueGapSq
  constructor
  · intro h
    have h1 : 0 ≤ (a - c) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * b ^ 2 := by positivity
    have h3 : 0 ≤ 4 * d ^ 2 := by positivity
    have ha : (a - c) ^ 2 = 0 := by linarith
    have hb : b ^ 2 = 0 := by linarith
    have hd : d ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ha), sq_eq_zero_iff.mp hb, sq_eq_zero_iff.mp hd⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ring

/-- **GOE Codimension-2 Level-Crossing Criterion** (`d = 0`). -/
theorem goe_level_crossing_codim2 (a b c : ℝ) :
    gueGapSq a b 0 c = 0 ↔ a = c ∧ b = 0 := by
  rw [gue_level_crossing_codim3]
  simp

/-- **Vandermonde Level-Repulsion Identity**: `(λ₊ - λ₋)² = (a - c)² + 4(b² + d²)`. -/
theorem gue_vandermonde_repulsion (a b d c : ℝ) :
    (gueEigPlus a b d c - gueEigMinus a b d c) ^ 2 = (a - c) ^ 2 + 4 * (b ^ 2 + d ^ 2) :=
  (hermitian2x2_charpoly_roots a b d c).2.2

end InfoGeometry.Thermodynamics
