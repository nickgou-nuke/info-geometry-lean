/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.HypercomplexKreinAndSMHypercharge
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# `Cl(5,5)` Witt `W = W_c ⊕ W_w` Pure-Spinor Color–Weak Branching

Formalizes the exact bridge between the 16D pure-spinor coordinate space
`Λ^{even}(W_c ⊕ W_w)` (`s₀, b_{ij}, v_k`) and the Standard Model multiplets:
1. **6-Multiplet Partition (`1 + 3 + 6 + 1 + 2 + 3 = 16`)**:
   - `s₀`: `(n_c=0, n_w=0)`, dim `1`, `6Y = 0`, `3 C₂ = 0` (`ν_R^c`)
   - `b_{ab}`: `(n_c=2, n_w=0)`, dim `3`, `6Y = -4`, `3 C₂ = 4` (`u_R^c`)
   - `b_{aα}`: `(n_c=1, n_w=1)`, dim `6`, `6Y = 1`, `3 C₂ = 4` (`Q_L`)
   - `b_{45}`: `(n_c=0, n_w=2)`, dim `1`, `6Y = 6`, `3 C₂ = 0` (`e_R^c`)
   - `v_α`: `(n_c=3, n_w=1)`, dim `2`, `6Y = -3`, `3 C₂ = 0` (`L_L`)
   - `v_a`: `(n_c=2, n_w=2)`, dim `3`, `6Y = 2`, `3 C₂ = 4` (`d_R^c`)
2. **Cartan Pure-Spinor Exponential (`SO(5,5)/P₅ ⊂ ℙ¹⁵`)**:
   For any `5 × 5` skew-symmetric matrix `B` over any `[CommRing R]`,
   the 4×4 Pfaffian vector `pf4Vec B` satisfies `∑ k, B p k * pf4Vec B k = 0`
   for all `p : Fin 5` (`cartan_pure_spinor_contraction`).
3. **`gl(5) = gl(3) ⊕ gl(2) ⊕ (3,2) ⊕ (3̄,2)` Block Partition (`9 + 4 + 6 + 6 = 25`)**:
   Verified on `Fin 5 × Fin 5` index pairs with explicit `M5Z` non-commutativity witness.
-/

set_option autoImplicit false

namespace InfoGeometry.Superalgebra.Cl55PureSpinorColorWeakBranching

open scoped BigOperators
open InfoGeometry.Synthesis.HypercomplexKreinAndSMHypercharge

/-- Color quadratic Casimir `3 * C₂(su(3))` on `evenWords`: `0` on singlets (`n_c ∈ {0,3}`),
    `4` on triplets/antitriplets (`n_c ∈ {1,2}`). -/
def colorCasimir3 (s : Fin 32) : ℕ :=
  if colorCount s = 1 ∨ colorCount s = 2 then 4 else 0

/-- Exact 6-multiplet partition `(1 + 3 + 6 + 1 + 2 + 3 = 16)` and hypercharge / Casimir table
    of `Λ^{even}(W_c ⊕ W_w)` inside `16_+`. -/
theorem evenWords_six_multiplet_partition :
    (evenWords.filter (fun s => colorCount s = 0 ∧ weakCount s = 0)).card = 1 ∧
    (evenWords.filter (fun s => colorCount s = 2 ∧ weakCount s = 0)).card = 3 ∧
    (evenWords.filter (fun s => colorCount s = 1 ∧ weakCount s = 1)).card = 6 ∧
    (evenWords.filter (fun s => colorCount s = 0 ∧ weakCount s = 2)).card = 1 ∧
    (evenWords.filter (fun s => colorCount s = 3 ∧ weakCount s = 1)).card = 2 ∧
    (evenWords.filter (fun s => colorCount s = 2 ∧ weakCount s = 2)).card = 3 ∧
    (evenWords.filter (fun s => colorCasimir3 s = 0)).card = 4 ∧
    (evenWords.filter (fun s => colorCasimir3 s = 4)).card = 12 ∧
    (∑ s ∈ evenWords, colorCasimir3 s) = 48 := by
  decide

/-- Hypercharge `6Y` is constant on each of the 6 pure-spinor multiplets. -/
theorem evenWords_multiplet_hypercharges :
    (∀ s ∈ evenWords, colorCount s = 0 ∧ weakCount s = 0 → smHypercharge6 s = 0) ∧
    (∀ s ∈ evenWords, colorCount s = 2 ∧ weakCount s = 0 → smHypercharge6 s = -4) ∧
    (∀ s ∈ evenWords, colorCount s = 1 ∧ weakCount s = 1 → smHypercharge6 s = 1) ∧
    (∀ s ∈ evenWords, colorCount s = 0 ∧ weakCount s = 2 → smHypercharge6 s = 6) ∧
    (∀ s ∈ evenWords, colorCount s = 3 ∧ weakCount s = 1 → smHypercharge6 s = -3) ∧
    (∀ s ∈ evenWords, colorCount s = 2 ∧ weakCount s = 2 → smHypercharge6 s = 2) := by
  decide

/-- `gl(5) = (W_c ⊗ W_c*) ⊕ (W_w ⊗ W_w*) ⊕ (W_c ⊗ W_w*) ⊕ (W_w ⊗ W_c*)`
    exact `9 + 4 + 6 + 6 = 25` block-index partition on `Fin 5 × Fin 5`. -/
def gl5Pairs : Finset (Fin 5 × Fin 5) := Finset.univ

theorem gl5_color_weak_block_partition :
    (gl5Pairs.filter (fun p => p.1.1 < 3 ∧ p.2.1 < 3)).card = 9 ∧
    (gl5Pairs.filter (fun p => 3 ≤ p.1.1 ∧ 3 ≤ p.2.1)).card = 4 ∧
    (gl5Pairs.filter (fun p => p.1.1 < 3 ∧ 3 ≤ p.2.1)).card = 6 ∧
    (gl5Pairs.filter (fun p => 3 ≤ p.1.1 ∧ p.2.1 < 3)).card = 6 := by
  decide

def gl5_e01 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
def gl5_e10 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem gl5_noncomm_witness : gl5_e01 * gl5_e10 ≠ gl5_e10 * gl5_e01 := by decide

section CartanPureSpinorPfaffian

variable {R : Type*} [CommRing R]

/-- `4 × 4` Pfaffian vector `v_k = (-1)^k Pf(B_{\hat k})` for a `5 × 5` skew-symmetric
    matrix `B` with upper-triangular entries `(b₀₁, b₀₂, b₀₃, b₀₄, b₁₂, b₁₃, b₁₄, b₂₃, b₂₄, b₃₄)`. -/
def skew5 (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : R) : Fin 5 → Fin 5 → R
  | 0, 1 => b01  | 1, 0 => -b01
  | 0, 2 => b02  | 2, 0 => -b02
  | 0, 3 => b03  | 3, 0 => -b03
  | 0, 4 => b04  | 4, 0 => -b04
  | 1, 2 => b12  | 2, 1 => -b12
  | 1, 3 => b13  | 3, 1 => -b13
  | 1, 4 => b14  | 4, 1 => -b14
  | 2, 3 => b23  | 3, 2 => -b23
  | 2, 4 => b24  | 4, 2 => -b24
  | 3, 4 => b34  | 4, 3 => -b34
  | _, _ => 0

def pf4Vec (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : R) : Fin 5 → R
  | 0 =>  (b12 * b34 - b13 * b24 + b14 * b23)
  | 1 => -(b02 * b34 - b03 * b24 + b04 * b23)
  | 2 =>  (b01 * b34 - b03 * b14 + b04 * b13)
  | 3 => -(b01 * b24 - b02 * b14 + b04 * b12)
  | 4 =>  (b01 * b23 - b02 * b13 + b03 * b12)

/-- **Cartan Pure-Spinor Contraction Identity (`SO(5,5)/P₅ ⊂ ℙ¹⁵`)**:
    For all `p : Fin 5` and any `10` coordinates `b_ij : R`,
    `∑ k : Fin 5, skew5 ... p k * pf4Vec ... k = 0`. -/
theorem cartan_pure_spinor_contraction
    (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : R) (p : Fin 5) :
    ∑ k : Fin 5,
      skew5 b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 p k *
      pf4Vec b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 k = 0 := by
  fin_cases p <;>
    simp [Fin.sum_univ_five, skew5, pf4Vec] <;>
    ring

end CartanPureSpinorPfaffian

#print axioms evenWords_six_multiplet_partition
#print axioms evenWords_multiplet_hypercharges
#print axioms gl5_color_weak_block_partition
#print axioms gl5_noncomm_witness
#print axioms cartan_pure_spinor_contraction

end InfoGeometry.Superalgebra.Cl55PureSpinorColorWeakBranching
