/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.Algebraic.FiniteWeilRepresentation
import InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operator Modular Forms × Mixed-Hessian Para-Kähler × Finite Weil Bridge

Constructively unifies three verified modules with zero duplication:
- `InfoGeometry.Algebraic.OperatorModularForms` (`Sp2`, `mobius`, `souriau_momentum_modular_law`)
- `InfoGeometry.Synthesis.MixedHessianParaKahlerBridge` (`mixedHessianParaKahlerTriple`,
  `mixedG`, `mixedΩ`, `flatLegendreParaKahlerTriple`)
- `InfoGeometry.Algebraic.FiniteWeilRepresentation` (`pauli1QuadraticModule`,
  `weilS_sq_eq_weilC`, `pauli1_weil_ST_cube_strict`)

Main theorems:
1. **`sp2_preserves_flatLegendre_symplectic_left` / `_right`**:
   Every `g : Sp2 (Matrix (Fin n) (Fin n) ℝ)` embedded as a `2n × 2n` block matrix
   strictly preserves `(flatLegendreParaKahlerTriple n).Ω` on both sides:
   `g_mat * Ω * g_matᵀ = Ω` and `g_matᵀ * Ω * g_mat = Ω`.
2. **`souriau_momentum_paraKahler_triple`**:
   Under any Möbius transformation `W = g • Z` with invertible `j(g, Z) = u` and
   Souriau Legendre dual `Q = (Z - Zᵀ)⁻¹`, the transformed pair `(W - Wᵀ, j Q jᵀ)`
   constructs a genuine `ParaKahlerTriple (2 * n)` directly via `souriau_momentum_modular_law`.
3. **`sp2_S_T_relations` & `sp2_pauli1_weil_correspondence`**:
   Explicit `S = [[0, -1], [1, 0]]` and `T = [[1, 1], [0, 1]]` in `Sp2 (M₁(ℝ))` satisfy
   `S² = -1`, `S⁴ = 1`, `(S T)³ = -1`, and `S T ≠ T S`, matching the strict unitary
   1-qubit Pauli Weil representation (`S² = 1`, `S⁴ = 1`, `(S T)³ = 1`, `S T ≠ T S`).
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.OperatorModularParaKahlerBridge

open scoped Matrix
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Algebraic.FiniteWeilRepresentation
open InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling

-- ============================================================================
-- Section 1: Embedding `Sp2 (M_n(ℝ))` into `M_{2n}(ℝ)` & Preserving `Ω`
-- ============================================================================

section Sp2MatrixEmbedding

/-- Block-matrix embedding `Sp2 (Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ`
    using the exact same `sumFinEquivTwoMul n` reindexing as `MixedHessianParaKahlerBridge`. -/
def sp2ToMatrix {n : ℕ} (g : Sp2 (Matrix (Fin n) (Fin n) ℝ)) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex (sumFinEquivTwoMul n) (sumFinEquivTwoMul n)
    (Matrix.fromBlocks g.a g.b g.c g.d)

/-- Right preservation: every `g ∈ Sp2 (M_n(ℝ))` preserves `(flatLegendreParaKahlerTriple n).Ω`
    via `g_mat * Ω * g_matᵀ = Ω`. -/
theorem sp2_preserves_flatLegendre_symplectic_right {n : ℕ}
    (g : Sp2 (Matrix (Fin n) (Fin n) ℝ)) :
    let P := flatLegendreParaKahlerTriple n
    sp2ToMatrix g * P.Ω * (sp2ToMatrix g).transpose = P.Ω := by
  intro P
  have hPΩ : P.Ω = Matrix.reindex (sumFinEquivTwoMul n) (sumFinEquivTwoMul n)
      (Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0) := by
    simp [P, flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple, mixedΩ]
  rw [hPΩ]
  unfold sp2ToMatrix
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  congr 1
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hab : g.a * g.b.transpose - g.b * g.a.transpose = 0 := sub_eq_zero.mpr g.h_ab
  have hcd : g.c * g.d.transpose - g.d * g.c.transpose = 0 := sub_eq_zero.mpr g.h_cd
  have had_bc : g.a * g.d.transpose - g.b * g.c.transpose = 1 := g.h_ad_bc
  have hda_cb : g.d * g.a.transpose - g.c * g.b.transpose = 1 := g.h_da_cb
  congr 1
  · calc (g.a * 0 + g.b * (-1)) * g.a.transpose + (g.a * 1 + g.b * 0) * g.b.transpose
        = g.a * g.b.transpose - g.b * g.a.transpose := by noncomm_ring
      _ = 0 := hab
  · calc (g.a * 0 + g.b * (-1)) * g.c.transpose + (g.a * 1 + g.b * 0) * g.d.transpose
        = g.a * g.d.transpose - g.b * g.c.transpose := by noncomm_ring
      _ = 1 := had_bc
  · calc (g.c * 0 + g.d * (-1)) * g.a.transpose + (g.c * 1 + g.d * 0) * g.b.transpose
        = -(g.d * g.a.transpose - g.c * g.b.transpose) := by noncomm_ring
      _ = -1 := by rw [hda_cb]
  · calc (g.c * 0 + g.d * (-1)) * g.c.transpose + (g.c * 1 + g.d * 0) * g.d.transpose
        = g.c * g.d.transpose - g.d * g.c.transpose := by noncomm_ring
      _ = 0 := hcd

/-- Left preservation: every `g ∈ Sp2 (M_n(ℝ))` preserves `(flatLegendreParaKahlerTriple n).Ω`
    via `g_matᵀ * Ω * g_mat = Ω`. -/
theorem sp2_preserves_flatLegendre_symplectic_left {n : ℕ}
    (g : Sp2 (Matrix (Fin n) (Fin n) ℝ)) :
    let P := flatLegendreParaKahlerTriple n
    (sp2ToMatrix g).transpose * P.Ω * sp2ToMatrix g = P.Ω := by
  intro P
  have hPΩ : P.Ω = Matrix.reindex (sumFinEquivTwoMul n) (sumFinEquivTwoMul n)
      (Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0) := by
    simp [P, flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple, mixedΩ]
  rw [hPΩ]
  unfold sp2ToMatrix
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  congr 1
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hac : g.a.transpose * g.c - g.c.transpose * g.a = 0 := sub_eq_zero.mpr g.h_ac
  have hbd : g.b.transpose * g.d - g.d.transpose * g.b = 0 := sub_eq_zero.mpr g.h_bd
  have had_cb : g.a.transpose * g.d - g.c.transpose * g.b = 1 := g.h_ad_cb
  have hda_bc : g.d.transpose * g.a - g.b.transpose * g.c = 1 := g.h_da_bc
  congr 1
  · calc (g.a.transpose * 0 + g.c.transpose * (-1)) * g.a + (g.a.transpose * 1 + g.c.transpose * 0) * g.c
        = g.a.transpose * g.c - g.c.transpose * g.a := by noncomm_ring
      _ = 0 := hac
  · calc (g.a.transpose * 0 + g.c.transpose * (-1)) * g.b + (g.a.transpose * 1 + g.c.transpose * 0) * g.d
        = g.a.transpose * g.d - g.c.transpose * g.b := by noncomm_ring
      _ = 1 := had_cb
  · calc (g.b.transpose * 0 + g.d.transpose * (-1)) * g.a + (g.b.transpose * 1 + g.d.transpose * 0) * g.c
        = -(g.d.transpose * g.a - g.b.transpose * g.c) := by noncomm_ring
      _ = -1 := by rw [hda_bc]
  · calc (g.b.transpose * 0 + g.d.transpose * (-1)) * g.b + (g.b.transpose * 1 + g.d.transpose * 0) * g.d
        = g.b.transpose * g.d - g.d.transpose * g.b := by noncomm_ring
      _ = 0 := hbd

end Sp2MatrixEmbedding

-- ============================================================================
-- Section 2: Souriau Momentum Modular Law → `ParaKahlerTriple (2 * n)`
-- ============================================================================

section SouriauParaKahler

/-- Under any Möbius transformation `W = g • Z` with invertible `j(g, Z) = u` and
    Souriau Legendre dual `Q = (Z - Zᵀ)⁻¹`, the pair `(W - Wᵀ, j Q jᵀ)` defines a
    genuine `ParaKahlerTriple (2 * n)` via `Sp2.souriau_momentum_modular_law`. -/
def souriau_momentum_paraKahler_triple {n : ℕ}
    (g : Sp2 (Matrix (Fin n) (Fin n) ℝ))
    (Z Q : Matrix (Fin n) (Fin n) ℝ)
    (u : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hu : Sp2.j g Z = u)
    (hQL : Q * (Z - star Z) = 1) (hQR : (Z - star Z) * Q = 1) :
    ParaKahlerTriple (2 * n) :=
  let W := Sp2.mobius g Z u
  let jZ := Sp2.j g Z
  let h := Sp2.souriau_momentum_modular_law g Z Q u hu hQL hQR
  mixedHessianParaKahlerTriple (W - star W) (jZ * Q * star jZ) h.1 h.2

/-- Exact algebraic compatibility between the Möbius-transformed `ParaKahlerTriple`
    metric `G` and the polarized operator difference from `OperatorModularForms`. -/
theorem souriau_momentum_paraKahler_geometry {n : ℕ}
    (g : Sp2 (Matrix (Fin n) (Fin n) ℝ))
    (Z Q : Matrix (Fin n) (Fin n) ℝ)
    (u : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hu : Sp2.j g Z = u)
    (hQL : Q * (Z - star Z) = 1) (hQR : (Z - star Z) * Q = 1) :
    let P := souriau_momentum_paraKahler_triple g Z Q u hu hQL hQR
    P.K * P.G * P.K.transpose = -P.G ∧
    P.K * P.Ω * P.K.transpose = -P.Ω ∧
    (P.projPlus * P.Ω * P.projPlus.transpose = 0 ∧
      P.projPlus * P.G * P.projPlus.transpose = 0) := by
  intro P
  have hs := mixedHessian_geometry_summary
    (Sp2.mobius g Z u - star (Sp2.mobius g Z u))
    (Sp2.j g Z * Q * star (Sp2.j g Z))
    (Sp2.souriau_momentum_modular_law g Z Q u hu hQL hQR).1
    (Sp2.souriau_momentum_modular_law g Z Q u hu hQL hQR).2
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

end SouriauParaKahler

-- ============================================================================
-- Section 3: Explicit `SL(2, ℤ)` Generators `S, T` ↔ 1-Qubit Pauli Weil Rep
-- ============================================================================

section SL2WeilCorrespondence

/-- Standard modular `S = [[0, -1], [1, 0]]` in `Sp2 (Matrix (Fin 1) (Fin 1) ℝ)`. -/
def sp2S : Sp2 (Matrix (Fin 1) (Fin 1) ℝ) where
  a := 0; b := -1; c := 1; d := 0
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by simp
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by simp

/-- Standard modular `T = [[1, 1], [0, 1]]` in `Sp2 (Matrix (Fin 1) (Fin 1) ℝ)`. -/
def sp2T : Sp2 (Matrix (Fin 1) (Fin 1) ℝ) where
  a := 1; b := 1; c := 0; d := 1
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by simp
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by simp

/-- Central `-I` in `Sp2 (Matrix (Fin 1) (Fin 1) ℝ)`. -/
def sp2NegOne : Sp2 (Matrix (Fin 1) (Fin 1) ℝ) where
  a := -1; b := 0; c := 0; d := -1
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by simp
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by simp

/-- `S² = -I`, `S⁴ = I`, `(S T)³ = -I`, and `S T ≠ T S` in `Sp2 (M₁(ℝ))`. -/
theorem sp2_S_T_relations :
    sp2S * sp2S = sp2NegOne ∧
    (sp2S * sp2S) * (sp2S * sp2S) = (1 : Sp2 (Matrix (Fin 1) (Fin 1) ℝ)) ∧
    (sp2S * sp2T) * (sp2S * sp2T) * (sp2S * sp2T) = sp2NegOne ∧
    sp2S * sp2T ≠ sp2T * sp2S := by
  have hS2 : sp2S * sp2S = sp2NegOne := by
    change Sp2.mul sp2S sp2S = sp2NegOne
    ext i j <;> simp [Sp2.mul, sp2S, sp2NegOne]
  have hS4 : (sp2S * sp2S) * (sp2S * sp2S) = (1 : Sp2 (Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [hS2]
    change Sp2.mul sp2NegOne sp2NegOne = Sp2.one
    ext i j <;> simp [Sp2.mul, sp2NegOne, Sp2.one]
  have hST : sp2S * sp2T =
      { a := 0, b := -1, c := 1, d := 1,
        h_ac := by simp, h_bd := by simp, h_ad_cb := by simp,
        h_ab := by simp, h_cd := by simp, h_ad_bc := by simp } := by
    change Sp2.mul sp2S sp2T = _
    ext i j <;> simp [Sp2.mul, sp2S, sp2T]
  have hST2 : (sp2S * sp2T) * (sp2S * sp2T) =
      { a := -1, b := -1, c := 1, d := 0,
        h_ac := by simp, h_bd := by simp, h_ad_cb := by simp,
        h_ab := by simp, h_cd := by simp, h_ad_bc := by simp } := by
    rw [hST]
    change Sp2.mul _ _ = _
    ext i j <;> simp [Sp2.mul]
  have hST3 : (sp2S * sp2T) * (sp2S * sp2T) * (sp2S * sp2T) = sp2NegOne := by
    rw [hST2, hST]
    change Sp2.mul _ _ = sp2NegOne
    ext i j <;> simp [Sp2.mul, sp2NegOne]
  have hne : sp2S * sp2T ≠ sp2T * sp2S := by
    intro h
    have ha := congrArg (fun g => g.a) h
    rw [hST] at ha
    change (0 : Matrix (Fin 1) (Fin 1) ℝ) = (Sp2.mul sp2T sp2S).a at ha
    simp [Sp2.mul, sp2S, sp2T] at ha
  exact ⟨hS2, hS4, hST3, hne⟩

/-- Unified `SL(2, ℤ)` relation correspondence between `Sp2 (M₁(ℝ))` and the
    strict unitary 1-qubit Pauli Weil representation on `ZMod 2 × ZMod 2`. -/
theorem sp2_pauli1_weil_correspondence (f : ZMod 2 × ZMod 2 → ℂ) :
    let M := pauli1QuadraticModule
    (sp2S * sp2S = sp2NegOne ∧
      (sp2S * sp2T) * (sp2S * sp2T) * (sp2S * sp2T) = sp2NegOne ∧
      sp2S * sp2T ≠ sp2T * sp2S) ∧
    (M.weilS (1 / 2) (M.weilS (1 / 2) f) = QuadraticModule.weilC f ∧
      M.weilS (1 / 2) (M.weilT (M.weilS (1 / 2) (M.weilT (M.weilS (1 / 2) (M.weilT f))))) = f) := by
  intro M
  have hr := sp2_S_T_relations
  have hc : (1 / 2 : ℂ) ^ 2 * (Fintype.card (ZMod 2 × ZMod 2) : ℂ) = 1 := by
    norm_num [Fintype.card_prod]
  exact ⟨⟨hr.1, hr.2.2.1, hr.2.2.2⟩,
    ⟨M.weilS_sq_eq_weilC (1 / 2) hc f, pauli1_weil_ST_cube_strict f⟩⟩

end SL2WeilCorrespondence

-- ============================================================================
-- Section 4: Axiom Footprint Verification
-- ============================================================================

#print axioms sp2_preserves_flatLegendre_symplectic_right
#print axioms sp2_preserves_flatLegendre_symplectic_left
#print axioms souriau_momentum_paraKahler_triple
#print axioms souriau_momentum_paraKahler_geometry
#print axioms sp2_S_T_relations
#print axioms sp2_pauli1_weil_correspondence

end InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
