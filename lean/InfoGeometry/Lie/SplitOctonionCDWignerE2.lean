/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.MoorePenroseDrazin
import InfoGeometry.Canonical.MoorePenroseDrazinObstruction
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Tactic

/-!
# Wigner `e(2)`, Nilradical `n₅`, `T^D = 0`, and Heisenberg `heis₃` in `Der(𝕆')`

Formalizes the exact coordinate-free Wigner little-group subalgebra `e(2) ⊂ p₁` inside
the maximal parabolic `p₁ = stabLine_null` of `DerO' = Der(𝕆')`, together with the
3-step nilradical `n₅`, its 2D center `Z(n₅)`, the Drazin-zero / square-zero / rank-2
theory of `Z(n₅)` acting on `Im(𝕆')`, and the 3D Heisenberg contrast `heis₃`.

Distinction between the two maximal parabolics of `𝔤₂₍₂₎` (Bourbaki root conventions):
- **Short-root (`α₁`) 7-graded parabolic `p₁ = stabLine_null`**: induced by `H₇ ∈ DerO'`,
  giving `DerO' = ⨁_{k=-3}^3 grade7 k` with grade dimensions `(2, 1, 2, 4, 2, 1, 2)`,
  stabilizing the 1D projective null line `[e₁ + e₄] ∈ ℙ(Im 𝕆')`, with 5D 3-step
  nilradical `n₅ = g₊₁ ⊕ g₊₂ ⊕ g₊₃` (`Z(n₅) = g₊₃`), compact `J ∈ so(2) ⊂ g₀`
  acting on `n₅` with characteristic polynomial `x(x² + 1)²`, and Wigner little group
  `e(2) = so(2) ⋉ Z(n₅)` (`K = diag(-2, 0, 0)`).
- **Long-root (`α₂`) contact 5-graded parabolic**: graded `1 + 4 + 4 + 4 + 1` with
  5D Heisenberg nilradical `heis₅`, stabilizing an isotropic 2-plane in `Im(𝕆')`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Lie.SplitOctonionCDWignerE2

open InfoGeometry.Canonical.KleinianWittBornNullIncidence hiding OctS
open InfoGeometry.Lie.SplitOctonionCDDerivations
open InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.MoorePenroseDrazin
open InfoGeometry.Canonical.MoorePenroseDrazinObstruction

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### Part 1: Integer Endomorphism & Leibniz Infrastructure -/

private def basisProdIdx7 (i j : Fin 8) : Fin 8 :=
  ⟨(i.val ^^^ j.val) % 8, Nat.mod_lt _ (by decide)⟩

private def basisProdSign7 (i j : Fin 8) : ℤ :=
  match i.val with
  | 0 => 1
  | 1 => match j.val with | 1 => -1 | 3 => -1 | 5 => -1 | 6 => -1 | _ => 1
  | 2 => match j.val with | 1 => -1 | 2 => -1 | 6 => -1 | 7 => -1 | _ => 1
  | 3 => match j.val with | 2 => -1 | 3 => -1 | 5 => -1 | 7 => -1 | _ => 1
  | 4 => match j.val with | 1 => -1 | 2 => -1 | 3 => -1 | 5 => -1 | 6 => -1 | 7 => -1 | _ => 1
  | 5 => match j.val with | 2 => -1 | 7 => -1 | _ => 1
  | 6 => match j.val with | 3 => -1 | 5 => -1 | _ => 1
  | _ => match j.val with | 1 => -1 | 6 => -1 | _ => 1

private def leibnizFast7 (M : Fin 8 → Fin 8 → ℤ) (i j k : Fin 8) : ℤ :=
  basisProdSign7 i j * M k (basisProdIdx7 i j) -
    basisProdSign7 (basisProdIdx7 k j) j * M (basisProdIdx7 k j) i -
    basisProdSign7 i (basisProdIdx7 i k) * M (basisProdIdx7 i k) j

private lemma octMul_single_single7 (i j : Fin 8) :
    octMul (octBasis i) (octBasis j) =
      ((basisProdSign7 i j : ℤ) : ℝ) • octBasis (basisProdIdx7 i j) := by
  have hInt : ∀ a b c : Fin 8,
      octMul (Pi.single a (1 : ℤ)) (Pi.single b (1 : ℤ)) c =
        if c = basisProdIdx7 a b then basisProdSign7 a b else 0 := by
    decide
  ext k
  have hk := congrArg (Int.cast (R := ℝ)) (hInt i j k)
  have hCast :
      octMul (octBasis i) (octBasis j) k =
        ((octMul (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ)) k : ℤ) : ℝ) := by
    fin_cases k <;> simp [octMul, octBasis, Pi.single_apply]
  rw [hCast, hk]
  simp [octBasis, Pi.single_apply]

private lemma octS_sum_basis (v : OctS) : v = ∑ r : Fin 8, v r • octBasis r := by
  ext c
  simp [octBasis, Finset.sum_apply, Pi.single_apply]

private lemma octMul_vec_single7 (v : OctS) (j k : Fin 8) :
    octMul v (octBasis j) k =
      ((basisProdSign7 (basisProdIdx7 k j) j : ℤ) : ℝ) * v (basisProdIdx7 k j) := by
  have hv : v = ∑ r : Fin 8, v r • octBasis r := octS_sum_basis v
  conv_lhs => rw [hv, octMul_sum_left]
  simp_rw [smul_octMul, octMul_single_single7, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    octBasis, Pi.single_apply]
  have hUnique : ∀ a b c : Fin 8, basisProdIdx7 a b = c ↔ a = basisProdIdx7 c b := by
    decide
  rw [Finset.sum_eq_single (basisProdIdx7 k j)]
  · have hSelf := (hUnique (basisProdIdx7 k j) j k).mpr rfl
    simp [hSelf, mul_comm]
  · intro r _ hr
    have hne : k ≠ basisProdIdx7 r j := fun h => hr ((hUnique r j k).mp h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma octMul_single_vec7 (i : Fin 8) (v : OctS) (k : Fin 8) :
    octMul (octBasis i) v k =
      ((basisProdSign7 i (basisProdIdx7 i k) : ℤ) : ℝ) * v (basisProdIdx7 i k) := by
  have hv : v = ∑ r : Fin 8, v r • octBasis r := octS_sum_basis v
  conv_lhs => rw [hv, octMul_sum_right]
  simp_rw [octMul_smul, octMul_single_single7, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    octBasis, Pi.single_apply]
  have hUnique : ∀ a b c : Fin 8, basisProdIdx7 a b = c ↔ b = basisProdIdx7 a c := by
    decide
  rw [Finset.sum_eq_single (basisProdIdx7 i k)]
  · have hSelf := (hUnique i (basisProdIdx7 i k) k).mpr rfl
    simp [hSelf, mul_comm]
  · intro r _ hr
    have hne : k ≠ basisProdIdx7 i r := fun h => hr ((hUnique i r k).mp h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private def toEndInt (M : Fin 8 → Fin 8 → ℤ) : Module.End ℝ OctS :=
  Matrix.toLin' (Matrix.of (fun r c => (M r c : ℝ)))

private lemma toEndInt_apply_basis (M : Fin 8 → Fin 8 → ℤ) (c r : Fin 8) :
    toEndInt M (octBasis c) r = (M r c : ℝ) := by
  change (Matrix.of (fun a b => (M a b : ℝ))).mulVec (Pi.single c 1) r = (M r c : ℝ)
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma toEndInt_apply_basis_vec (M : Fin 8 → Fin 8 → ℤ) (c : Fin 8) :
    toEndInt M (octBasis c) = ∑ r : Fin 8, (M r c : ℝ) • octBasis r := by
  ext r
  rw [toEndInt_apply_basis, Finset.sum_apply]
  simp [octBasis, Pi.single_apply, eq_comm]

private lemma leibnizOp_toEndInt (M : Fin 8 → Fin 8 → ℤ) (i j k : Fin 8) :
    leibnizOp (toEndInt M) (i, j) k = ((leibnizFast7 M i j k : ℤ) : ℝ) := by
  change toEndInt M (octMul (octBasis i) (octBasis j)) k -
      (octMul (toEndInt M (octBasis i)) (octBasis j) k +
       octMul (octBasis i) (toEndInt M (octBasis j)) k) =
    ((leibnizFast7 M i j k : ℤ) : ℝ)
  rw [octMul_single_single7, map_smul, Pi.smul_apply, smul_eq_mul, toEndInt_apply_basis,
    octMul_vec_single7, octMul_single_vec7, toEndInt_apply_basis, toEndInt_apply_basis]
  simp only [leibnizFast7, Int.cast_sub, Int.cast_mul]
  ring

private lemma toEndInt_mem_derO' (M : Fin 8 → Fin 8 → ℤ)
    (h : ∀ i j k : Fin 8, leibnizFast7 M i j k = 0) :
    IsSplitOctDerivation (toEndInt M) := by
  rw [← mem_ker_leibnizOp_iff, LinearMap.mem_ker]
  ext p k
  rw [leibnizOp_toEndInt, h p.1 p.2 k, Int.cast_zero]
  rfl

private def matMulInt (A B : Fin 8 → Fin 8 → ℤ) (r c : Fin 8) : ℤ :=
  ∑ k : Fin 8, A r k * B k c

private def matCommInt (A B : Fin 8 → Fin 8 → ℤ) (r c : Fin 8) : ℤ :=
  matMulInt A B r c - matMulInt B A r c

private lemma toEndInt_comp (A B : Fin 8 → Fin 8 → ℤ) :
    (toEndInt A).comp (toEndInt B) = toEndInt (matMulInt A B) := by
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.comp_apply, toEndInt_apply_basis_vec B c,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toEndInt_apply_basis,
    matMulInt, Int.cast_sum, Int.cast_mul, mul_comm]

private lemma toEndInt_bracket (A B : Fin 8 → Fin 8 → ℤ) :
    ⁅toEndInt A, toEndInt B⁆ = toEndInt (matCommInt A B) := by
  rw [LieRing.of_associative_ring_bracket]
  apply octBasis_basis.ext
  intro c
  rw [octBasis_basis_apply]
  ext r
  have h1 := congrArg (fun f : Module.End ℝ OctS => f (octBasis c) r) (toEndInt_comp A B)
  have h2 := congrArg (fun f : Module.End ℝ OctS => f (octBasis c) r) (toEndInt_comp B A)
  simp only [LinearMap.comp_apply] at h1 h2
  simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, Pi.sub_apply]
  rw [h1, h2, toEndInt_apply_basis, toEndInt_apply_basis, toEndInt_apply_basis]
  simp [matCommInt]

/-! ### Part 2: Bourbaki `α₁` 7-Grading on `DerO'` -/

private def h7MatInt (r c : Fin 8) : ℤ :=
  match r.val, c.val with
  | 1, 4 => 2
  | 4, 1 => 2
  | 2, 7 => 1
  | 7, 2 => 1
  | 3, 6 => -1
  | 6, 3 => -1
  | _, _ => 0

private lemma h7MatInt_ker : ∀ i j k : Fin 8, leibnizFast7 h7MatInt i j k = 0 := by decide

/-- The Bourbaki short-root (`α₁`) 7-grading Cartan element `H₇ ∈ DerO'`,
satisfying `H₇(e₁ + e₄) = 2(e₁ + e₄)` and `H₇(e₁ - e₄) = -2(e₁ - e₄)`. -/
def H7 : DerO' :=
  ⟨toEndInt h7MatInt, toEndInt_mem_derO' h7MatInt h7MatInt_ker⟩

theorem H7_apply_null_pos :
    H7.1 (octBasis 1 + octBasis 4) = (2 : ℝ) • (octBasis 1 + octBasis 4) := by
  ext i
  rw [map_add, H7]
  change toEndInt h7MatInt (octBasis 1) i + toEndInt h7MatInt (octBasis 4) i =
    (2 : ℝ) * (octBasis 1 i + octBasis 4 i)
  rw [toEndInt_apply_basis, toEndInt_apply_basis]
  fin_cases i <;> simp [h7MatInt, octBasis]

theorem H7_apply_null_neg :
    H7.1 (octBasis 1 - octBasis 4) = (-2 : ℝ) • (octBasis 1 - octBasis 4) := by
  ext i
  rw [map_sub, H7]
  change toEndInt h7MatInt (octBasis 1) i - toEndInt h7MatInt (octBasis 4) i =
    (-2 : ℝ) * (octBasis 1 i - octBasis 4 i)
  rw [toEndInt_apply_basis, toEndInt_apply_basis]
  fin_cases i <;> simp [h7MatInt, octBasis] <;> try ring

/-- The `k`-th eigenspace `grade7 k := {D ∈ DerO' | ⁅H₇, D⁆ = k • D}` of the Bourbaki `α₁`
7-grading on `Der(𝕆')`. -/
def grade7 (k : ℤ) : Submodule ℝ DerO' where
  carrier := {D | ⁅H7, D⁆ = (k : ℝ) • D}
  zero_mem' := by simp
  add_mem' := fun {D E} hD hE => by
    simp only [Set.mem_ofPred_eq] at hD hE ⊢
    rw [lie_add, hD, hE, smul_add]
  smul_mem' := fun r {D} hD => by
    simp only [Set.mem_ofPred_eq] at hD ⊢
    rw [lie_smul, hD, smul_comm]

@[simp]
theorem mem_grade7_iff (k : ℤ) (D : DerO') :
    D ∈ grade7 k ↔ ⁅H7, D⁆ = (k : ℝ) • D := Iff.rfl

/-- Bracket compatibility for the `α₁` 7-grading: `[grade7 i, grade7 j] ≤ grade7 (i + j)`. -/
theorem grade7_bracket_le (i j : ℤ) {D E : DerO'}
    (hD : D ∈ grade7 i) (hE : E ∈ grade7 j) :
    ⁅D, E⁆ ∈ grade7 (i + j) := by
  rw [mem_grade7_iff] at hD hE ⊢
  rw [leibniz_lie, hD, hE, smul_lie, lie_smul, ← add_smul]
  push_cast
  rfl

private def g7Weight (d : Fin 14) : ℤ :=
  match d.val with
  | 0 => -3
  | 1 => -3
  | 2 => -2
  | 3 => -1
  | 4 => -1
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 1
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | _ => 3

private def g7MatInt (d : Fin 14) (r c : Fin 8) : ℤ :=
  match d.val with
  | 0 => match r.val, c.val with
    | 1, 3 => 1 | 1, 6 => -1 | 3, 1 => -1 | 3, 4 => -1
    | 4, 3 => -1 | 4, 6 => 1 | 6, 1 => -1 | 6, 4 => -1 | _, _ => 0
  | 1 => match r.val, c.val with
    | 1, 2 => -1 | 1, 7 => -1 | 2, 1 => 1 | 2, 4 => 1
    | 4, 2 => 1 | 4, 7 => 1 | 7, 1 => -1 | 7, 4 => -1 | _, _ => 0
  | 2 => match r.val, c.val with
    | 1, 5 => -2 | 2, 3 => -1 | 2, 6 => 1 | 3, 2 => 1 | 3, 7 => 1
    | 4, 5 => 2 | 5, 1 => -2 | 5, 4 => -2 | 6, 2 => 1 | 6, 7 => 1
    | 7, 3 => 1 | 7, 6 => -1 | _, _ => 0
  | 3 => match r.val, c.val with
    | 1, 2 => 1 | 1, 7 => -1 | 2, 1 => -1 | 2, 4 => -1
    | 3, 5 => -2 | 4, 2 => -1 | 4, 7 => 1 | 5, 3 => -2 | 5, 6 => 2
    | 6, 5 => -2 | 7, 1 => -1 | 7, 4 => -1 | _, _ => 0
  | 4 => match r.val, c.val with
    | 1, 3 => 1 | 1, 6 => 1 | 2, 5 => 2 | 3, 1 => -1 | 3, 4 => -1
    | 4, 3 => -1 | 4, 6 => -1 | 5, 2 => 2 | 5, 7 => 2
    | 6, 1 => 1 | 6, 4 => 1 | 7, 5 => -2 | _, _ => 0
  | 5 => match r.val, c.val with
    | 1, 4 => -1 | 3, 6 => 1 | 4, 1 => -1 | 6, 3 => 1 | _, _ => 0
  | 6 => match r.val, c.val with
    | 1, 4 => 1 | 2, 7 => 1 | 4, 1 => 1 | 7, 2 => 1 | _, _ => 0
  | 7 => match r.val, c.val with
    | 2, 6 => -1 | 3, 7 => 1 | 6, 2 => -1 | 7, 3 => 1 | _, _ => 0
  | 8 => match r.val, c.val with
    | 2, 3 => 1 | 3, 2 => -1 | 6, 7 => 1 | 7, 6 => -1 | _, _ => 0
  | 9 => match r.val, c.val with
    | 1, 2 => 1 | 1, 7 => 1 | 2, 1 => -1 | 2, 4 => 1
    | 3, 5 => 2 | 4, 2 => 1 | 4, 7 => 1 | 5, 3 => 2 | 5, 6 => 2
    | 6, 5 => -2 | 7, 1 => 1 | 7, 4 => -1 | _, _ => 0
  | 10 => match r.val, c.val with
    | 1, 3 => -1 | 1, 6 => 1 | 2, 5 => 2 | 3, 1 => 1 | 3, 4 => -1
    | 4, 3 => -1 | 4, 6 => 1 | 5, 2 => 2 | 5, 7 => -2
    | 6, 1 => 1 | 6, 4 => -1 | 7, 5 => 2 | _, _ => 0
  | 11 => match r.val, c.val with
    | 1, 5 => 2 | 2, 3 => -1 | 2, 6 => -1 | 3, 2 => 1 | 3, 7 => -1
    | 4, 5 => 2 | 5, 1 => 2 | 5, 4 => -2 | 6, 2 => -1 | 6, 7 => 1
    | 7, 3 => -1 | 7, 6 => -1 | _, _ => 0
  | 12 => match r.val, c.val with
    | 1, 3 => 1 | 1, 6 => 1 | 3, 1 => -1 | 3, 4 => 1
    | 4, 3 => 1 | 4, 6 => 1 | 6, 1 => 1 | 6, 4 => -1 | _, _ => 0
  | _ => match r.val, c.val with
    | 1, 2 => 1 | 1, 7 => -1 | 2, 1 => -1 | 2, 4 => 1
    | 4, 2 => 1 | 4, 7 => -1 | 7, 1 => -1 | 7, 4 => 1 | _, _ => 0

private lemma g7MatInt_ker_0 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 0) i j k = 0 := by decide
private lemma g7MatInt_ker_1 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 1) i j k = 0 := by decide
private lemma g7MatInt_ker_2 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 2) i j k = 0 := by decide
private lemma g7MatInt_ker_3 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 3) i j k = 0 := by decide
private lemma g7MatInt_ker_4 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 4) i j k = 0 := by decide
private lemma g7MatInt_ker_5 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 5) i j k = 0 := by decide
private lemma g7MatInt_ker_6 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 6) i j k = 0 := by decide
private lemma g7MatInt_ker_7 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 7) i j k = 0 := by decide
private lemma g7MatInt_ker_8 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 8) i j k = 0 := by decide
private lemma g7MatInt_ker_9 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 9) i j k = 0 := by decide
private lemma g7MatInt_ker_10 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 10) i j k = 0 := by decide
private lemma g7MatInt_ker_11 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 11) i j k = 0 := by decide
private lemma g7MatInt_ker_12 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 12) i j k = 0 := by decide
private lemma g7MatInt_ker_13 : ∀ i j k : Fin 8, leibnizFast7 (g7MatInt 13) i j k = 0 := by decide

private lemma g7MatInt_ker (d : Fin 14) :
    ∀ i j k : Fin 8, leibnizFast7 (g7MatInt d) i j k = 0 := by
  fin_cases d
  · exact g7MatInt_ker_0
  · exact g7MatInt_ker_1
  · exact g7MatInt_ker_2
  · exact g7MatInt_ker_3
  · exact g7MatInt_ker_4
  · exact g7MatInt_ker_5
  · exact g7MatInt_ker_6
  · exact g7MatInt_ker_7
  · exact g7MatInt_ker_8
  · exact g7MatInt_ker_9
  · exact g7MatInt_ker_10
  · exact g7MatInt_ker_11
  · exact g7MatInt_ker_12
  · exact g7MatInt_ker_13

private def g7El (d : Fin 14) : DerO' :=
  ⟨toEndInt (g7MatInt d), toEndInt_mem_derO' (g7MatInt d) (g7MatInt_ker d)⟩

private lemma g7MatInt_eig_0 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 0) r c = g7Weight 0 * g7MatInt 0 r c := by decide
private lemma g7MatInt_eig_1 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 1) r c = g7Weight 1 * g7MatInt 1 r c := by decide
private lemma g7MatInt_eig_2 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 2) r c = g7Weight 2 * g7MatInt 2 r c := by decide
private lemma g7MatInt_eig_3 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 3) r c = g7Weight 3 * g7MatInt 3 r c := by decide
private lemma g7MatInt_eig_4 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 4) r c = g7Weight 4 * g7MatInt 4 r c := by decide
private lemma g7MatInt_eig_5 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 5) r c = g7Weight 5 * g7MatInt 5 r c := by decide
private lemma g7MatInt_eig_6 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 6) r c = g7Weight 6 * g7MatInt 6 r c := by decide
private lemma g7MatInt_eig_7 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 7) r c = g7Weight 7 * g7MatInt 7 r c := by decide
private lemma g7MatInt_eig_8 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 8) r c = g7Weight 8 * g7MatInt 8 r c := by decide
private lemma g7MatInt_eig_9 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 9) r c = g7Weight 9 * g7MatInt 9 r c := by decide
private lemma g7MatInt_eig_10 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 10) r c = g7Weight 10 * g7MatInt 10 r c := by decide
private lemma g7MatInt_eig_11 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 11) r c = g7Weight 11 * g7MatInt 11 r c := by decide
private lemma g7MatInt_eig_12 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 12) r c = g7Weight 12 * g7MatInt 12 r c := by decide
private lemma g7MatInt_eig_13 : ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt 13) r c = g7Weight 13 * g7MatInt 13 r c := by decide

private lemma g7MatInt_eig (d : Fin 14) :
    ∀ r c : Fin 8, matCommInt h7MatInt (g7MatInt d) r c = g7Weight d * g7MatInt d r c := by
  fin_cases d
  · exact g7MatInt_eig_0
  · exact g7MatInt_eig_1
  · exact g7MatInt_eig_2
  · exact g7MatInt_eig_3
  · exact g7MatInt_eig_4
  · exact g7MatInt_eig_5
  · exact g7MatInt_eig_6
  · exact g7MatInt_eig_7
  · exact g7MatInt_eig_8
  · exact g7MatInt_eig_9
  · exact g7MatInt_eig_10
  · exact g7MatInt_eig_11
  · exact g7MatInt_eig_12
  · exact g7MatInt_eig_13

private lemma g7El_mem_grade7 (d : Fin 14) : g7El d ∈ grade7 (g7Weight d) := by
  rw [mem_grade7_iff]
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndInt h7MatInt, toEndInt (g7MatInt d)⁆ = (g7Weight d : ℝ) • toEndInt (g7MatInt d)
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    toEndInt_apply_basis, g7MatInt_eig d r c, Int.cast_mul]

private def g7PivotRC (m : Fin 14) : Fin 8 × Fin 8 :=
  match m.val with
  | 0 => (2, 1)
  | 1 => (3, 1)
  | 2 => (4, 1)
  | 3 => (5, 1)
  | 4 => (6, 1)
  | 5 => (7, 1)
  | 6 => (3, 2)
  | 7 => (4, 2)
  | 8 => (5, 2)
  | 9 => (6, 2)
  | 10 => (7, 2)
  | 11 => (5, 4)
  | 12 => (6, 4)
  | _ => (7, 4)

private def g7InvCoeff (d m : Fin 14) : ℤ :=
  match d.val, m.val with
  | 0, 1 => -1 | 0, 4 => -2 | 0, 8 => 1 | 0, 12 => -1
  | 1, 0 => 1 | 1, 5 => -1 | 1, 7 => 1 | 1, 13 => -1
  | 2, 3 => -1 | 2, 11 => -1
  | 3, 0 => -1 | 3, 5 => -1 | 3, 7 => -1 | 3, 13 => -1
  | 4, 1 => -1 | 4, 8 => 1 | 4, 12 => 1
  | 5, 2 => -4 | 5, 10 => 4
  | 6, 10 => 4
  | 7, 3 => -2 | 7, 9 => -4
  | 8, 6 => -4 | 8, 11 => -2
  | 9, 0 => -1 | 9, 5 => 1 | 9, 7 => 1 | 9, 13 => -1
  | 10, 1 => 1 | 10, 8 => 1 | 10, 12 => -1
  | 11, 3 => 1 | 11, 11 => -1
  | 12, 1 => -1 | 12, 4 => 2 | 12, 8 => -1 | 12, 12 => -1
  | 13, 0 => -1 | 13, 5 => -1 | 13, 7 => 1 | 13, 13 => 1
  | _, _ => 0

private def g7Coord (d : Fin 14) : DerO' →ₗ[ℝ] ℝ where
  toFun D := ∑ m : Fin 14, (g7InvCoeff d m : ℝ) * D.1 (octBasis (g7PivotRC m).2) (g7PivotRC m).1
  map_add' D E := by
    change ∑ m : Fin 14, (g7InvCoeff d m : ℝ) * (D.1 + E.1) (octBasis (g7PivotRC m).2) (g7PivotRC m).1 = _
    simp only [LinearMap.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r D := by
    change ∑ m : Fin 14, (g7InvCoeff d m : ℝ) * (r • D.1) (octBasis (g7PivotRC m).2) (g7PivotRC m).1 = _
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

private lemma g7Coord_diag (d d' : Fin 14) :
    g7Coord d (g7El d') = if d = d' then (4 : ℝ) else 0 := by
  have hInt : ∀ a b : Fin 14,
      (∑ m : Fin 14, g7InvCoeff a m * g7MatInt b (g7PivotRC m).1 (g7PivotRC m).2) =
        if a = b then 4 else 0 := by
    decide
  have hCast :
      ((∑ m : Fin 14, g7InvCoeff d m * g7MatInt d' (g7PivotRC m).1 (g7PivotRC m).2 : ℤ) : ℝ) =
        ((if d = d' then (4 : ℤ) else 0 : ℤ) : ℝ) :=
    congrArg (Int.cast (R := ℝ)) (hInt d d')
  rw [Int.cast_sum (R := ℝ)] at hCast
  simp only [Int.cast_mul] at hCast
  have hLHS : g7Coord d (g7El d') =
      ∑ m : Fin 14, ((g7InvCoeff d m : ℤ) : ℝ) * ((g7MatInt d' (g7PivotRC m).1 (g7PivotRC m).2 : ℤ) : ℝ) := by
    dsimp only [g7Coord, LinearMap.coe_mk, AddHom.coe_mk]
    apply Finset.sum_congr rfl
    intro m _
    rw [g7El, toEndInt_apply_basis]
  rw [hLHS, hCast]
  split_ifs <;> norm_num

private lemma g7El_linearIndependent : LinearIndependent ℝ g7El := by
  rw [Fintype.linearIndependent_iff]
  intro c hc d0
  have hEv := congrArg (g7Coord d0) hc
  simp only [map_sum, map_smul, smul_eq_mul, map_zero, g7Coord_diag] at hEv
  have hMul : c d0 * 4 = 0 := by simpa using hEv
  exact (mul_eq_zero.mp hMul).resolve_right (by norm_num)

private lemma g7El_span_eq_top : Submodule.span ℝ (Set.range g7El) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card g7El_linearIndependent, Fintype.card_fin, finrank_derO']

/-- Graded 14-element basis `g7Basis` of `DerO'` adapted to the Bourbaki `α₁` 7-grading. -/
def g7Basis : Module.Basis (Fin 14) ℝ DerO' :=
  Module.Basis.mk g7El_linearIndependent (le_of_eq g7El_span_eq_top.symm)

@[simp]
theorem g7Basis_apply (d : Fin 14) : g7Basis d = g7El d := by
  dsimp [g7Basis]
  exact Module.Basis.mk_apply _ _ d

private lemma g7Basis_repr_eq_zero_of_weight_ne {k : ℤ} {D : DerO'} (hD : D ∈ grade7 k)
    {d : Fin 14} (hw : g7Weight d ≠ k) :
    g7Basis.repr D d = 0 := by
  have hDecomp : D = ∑ j : Fin 14, g7Basis.repr D j • g7El j := by
    simpa [g7Basis_apply] using (g7Basis.sum_repr D).symm
  have hBracket : ⁅H7, D⁆ = ∑ j : Fin 14, (g7Basis.repr D j * (g7Weight j : ℝ)) • g7El j := by
    conv_lhs => rw [hDecomp]
    simp only [lie_sum, lie_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(mem_grade7_iff _ _).mp (g7El_mem_grade7 j), smul_smul]
  have hScalar : (k : ℝ) • D = ∑ j : Fin 14, (g7Basis.repr D j * (k : ℝ)) • g7El j := by
    conv_lhs => rw [hDecomp]
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring_nf
  have hEq : ⁅H7, D⁆ = (k : ℝ) • D := (mem_grade7_iff k D).mp hD
  rw [hBracket, hScalar] at hEq
  have hDiff : ∑ j : Fin 14,
      (g7Basis.repr D j * ((g7Weight j : ℝ) - (k : ℝ))) • g7El j = 0 := by
    rw [← sub_eq_zero] at hEq
    simp_rw [← Finset.sum_sub_distrib, ← sub_smul, ← mul_sub] at hEq
    exact hEq
  have hCoeff := (Fintype.linearIndependent_iff.mp g7El_linearIndependent) _ hDiff d
  have hNe : ((g7Weight d : ℝ) - (k : ℝ)) ≠ 0 := by
    intro h0
    apply hw
    exact_mod_cast sub_eq_zero.mp h0
  exact (mul_eq_zero.mp hCoeff).resolve_right hNe

private lemma grade7_eq_span_filter (k : ℤ) :
    grade7 k = Submodule.span ℝ (Set.image g7El {d : Fin 14 | g7Weight d = k}) := by
  apply le_antisymm
  · intro D hD
    have hDecomp : D = ∑ d ∈ Finset.univ.filter (fun d : Fin 14 => g7Weight d = k),
        g7Basis.repr D d • g7El d := by
      conv_lhs => rw [← g7Basis.sum_repr D]
      simp only [g7Basis_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : Fin 14 => g7Weight d = k)]
      have hZero : ∑ d ∈ Finset.univ.filter (fun d : Fin 14 => ¬g7Weight d = k),
          g7Basis.repr D d • g7El d = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        rw [Finset.mem_filter] at hd
        rw [g7Basis_repr_eq_zero_of_weight_ne hD hd.2, zero_smul]
      rw [hZero, add_zero]
    rw [hDecomp]
    refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_filter] at hd
    exact ⟨d, hd.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨d, rfl, rfl⟩
    exact g7El_mem_grade7 d

private lemma finrank_grade7_of_eq (k : ℤ) (n : ℕ)
    (hcard : (Finset.univ.filter (fun d : Fin 14 => g7Weight d = k)).card = n) :
    Module.finrank ℝ (grade7 k) = n := by
  rw [grade7_eq_span_filter k]
  let s : Finset (Fin 14) := Finset.univ.filter (fun d : Fin 14 => g7Weight d = k)
  have hImg : Set.image g7El {d : Fin 14 | g7Weight d = k} = Set.range (fun d : s => g7El d.1) := by
    ext x
    simp [s]
  rw [hImg]
  have hLI : LinearIndependent ℝ (fun d : s => g7El d.1) :=
    g7El_linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hLI, Fintype.card_coe]
  exact hcard

/-- Exact `α₁` 7-grading dimensions `(2, 1, 2, 4, 2, 1, 2)` and vanishing outside `[-3, 3]`. -/
theorem finrank_grade7_neg3 : Module.finrank ℝ (grade7 (-3)) = 2 :=
  finrank_grade7_of_eq (-3) 2 (by decide)

theorem finrank_grade7_neg2 : Module.finrank ℝ (grade7 (-2)) = 1 :=
  finrank_grade7_of_eq (-2) 1 (by decide)

theorem finrank_grade7_neg1 : Module.finrank ℝ (grade7 (-1)) = 2 :=
  finrank_grade7_of_eq (-1) 2 (by decide)

theorem finrank_grade7_zero : Module.finrank ℝ (grade7 0) = 4 :=
  finrank_grade7_of_eq 0 4 (by decide)

theorem finrank_grade7_one : Module.finrank ℝ (grade7 1) = 2 :=
  finrank_grade7_of_eq 1 2 (by decide)

theorem finrank_grade7_two : Module.finrank ℝ (grade7 2) = 1 :=
  finrank_grade7_of_eq 2 1 (by decide)

theorem finrank_grade7_three : Module.finrank ℝ (grade7 3) = 2 :=
  finrank_grade7_of_eq 3 2 (by decide)

theorem grade7_eq_bot_of_three_lt {k : ℤ} (hk : 3 < k) : grade7 k = ⊥ := by
  rw [grade7_eq_span_filter k]
  have hEmpty : {d : Fin 14 | g7Weight d = k} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hLe : g7Weight d ≤ 3 := by
      fin_cases d <;> simp [g7Weight]
    exact ne_of_lt (lt_of_le_of_lt hLe hk)
  rw [hEmpty, Set.image_empty, Submodule.span_empty]

theorem grade7_eq_bot_of_lt_neg_three {k : ℤ} (hk : k < -3) : grade7 k = ⊥ := by
  rw [grade7_eq_span_filter k]
  have hEmpty : {d : Fin 14 | g7Weight d = k} = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have hGe : -3 ≤ g7Weight d := by
      fin_cases d <;> simp [g7Weight]
    exact ne_of_gt (lt_of_lt_of_le hk hGe)
  rw [hEmpty, Set.image_empty, Submodule.span_empty]

private lemma g7El_ge5_mem_stabLine_null (m : Fin 9) :
    g7El ⟨m.val + 5, by omega⟩ ∈ stabLine_null := by
  rw [stabLine_null, mem_stabLine_iff, Submodule.mem_span_singleton]
  have hIm : ∀ a : Fin 9, ∃ lam : ℤ, ∀ r : Fin 8,
      g7MatInt ⟨a.val + 5, by omega⟩ r 1 + g7MatInt ⟨a.val + 5, by omega⟩ r 4 =
        lam * (if r = 1 ∨ r = 4 then 1 else 0) := by
    intro a
    fin_cases a
    · exact ⟨-1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨lam, hlam⟩ := hIm m
  refine ⟨(lam : ℝ), ?_⟩
  ext r
  rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, map_add, Pi.add_apply]
  symm
  change toEndInt (g7MatInt ⟨m.val + 5, by omega⟩) (octBasis 1) r +
      toEndInt (g7MatInt ⟨m.val + 5, by omega⟩) (octBasis 4) r =
    (lam : ℝ) * (octBasis 1 r + octBasis 4 r)
  rw [toEndInt_apply_basis, toEndInt_apply_basis]
  have hr := congrArg (Int.cast (R := ℝ)) (hlam r)
  simp only [Int.cast_add, Int.cast_mul] at hr
  rw [hr]
  fin_cases r <;> simp [octBasis]

private lemma g7Weight_nonneg_idx :
    ∀ d : Fin 14, g7Weight d ∈ ({0, 1, 2, 3} : Finset ℤ) → 5 ≤ d.val := by
  decide

private lemma g7Weight_eq1 : ∀ d : Fin 14, g7Weight d = 1 → d.val = 9 ∨ d.val = 10 := by
  decide

private lemma g7Weight_eq2 : ∀ d : Fin 14, g7Weight d = 2 → d.val = 11 := by
  decide

private lemma g7Weight_eq3 : ∀ d : Fin 14, g7Weight d = 3 → d.val = 12 ∨ d.val = 13 := by
  decide

private lemma nonneg_grade7_eq_span :
    (⨆ k ∈ ({0, 1, 2, 3} : Finset ℤ), grade7 k) =
      Submodule.span ℝ (Set.range (fun m : Fin 9 => g7El ⟨m.val + 5, by omega⟩)) := by
  apply le_antisymm
  · rw [iSup₂_le_iff]
    intro k hk
    rw [grade7_eq_span_filter k, Submodule.span_le]
    rintro _ ⟨d, hd, rfl⟩
    have hwd : g7Weight d ∈ ({0, 1, 2, 3} : Finset ℤ) := by
      rw [show g7Weight d = k from hd]
      exact hk
    have hd5 : 5 ≤ d.val := g7Weight_nonneg_idx d hwd
    have hEq : (⟨(⟨d.val - 5, by omega⟩ : Fin 9).val + 5, by omega⟩ : Fin 14) = d :=
      Fin.ext (by dsimp; omega)
    exact Submodule.subset_span ⟨⟨d.val - 5, by omega⟩, congrArg g7El hEq⟩
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hw : g7Weight ⟨m.val + 5, by omega⟩ ∈ ({0, 1, 2, 3} : Finset ℤ) := by
      fin_cases m <;> simp [g7Weight]
    exact le_iSup₂ (f := fun k (_ : k ∈ ({0, 1, 2, 3} : Finset ℤ)) => grade7 k)
      (g7Weight ⟨m.val + 5, by omega⟩) hw (g7El_mem_grade7 _)

/-- The maximal Bourbaki short-root (`α₁`) parabolic `p₁ = stabLine_null` equals the
nonnegative part `grade7 0 ⊔ grade7 1 ⊔ grade7 2 ⊔ grade7 3` of the 7-grading. -/
theorem p1_eq_nonneg_grade7 :
    (stabLine_null : Submodule ℝ DerO') =
      ⨆ k ∈ ({0, 1, 2, 3} : Finset ℤ), grade7 k := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [nonneg_grade7_eq_span, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact g7El_ge5_mem_stabLine_null m
  · rw [nonneg_grade7_eq_span]
    have hLI : LinearIndependent ℝ (fun m : Fin 9 => g7El ⟨m.val + 5, by omega⟩) :=
      g7El_linearIndependent.comp (fun m : Fin 9 => ⟨m.val + 5, by omega⟩)
        (fun a b h => Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega))
    rw [finrank_span_eq_card hLI, Fintype.card_fin]
    exact finrank_stabLine_null.symm

/-! ### Part 3: 5D 3-Step Nilradical `n₅` and Center `Z(n₅)` -/

/-- The 5D nilradical submodule `n₅ = grade7 1 ⊔ grade7 2 ⊔ grade7 3`. -/
def n5Submodule : Submodule ℝ DerO' :=
  grade7 1 ⊔ grade7 2 ⊔ grade7 3

private lemma n5Submodule_eq_span :
    n5Submodule = Submodule.span ℝ (Set.range (fun m : Fin 5 => g7El ⟨m.val + 9, by omega⟩)) := by
  apply le_antisymm
  · rw [n5Submodule, sup_le_iff, sup_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [grade7_eq_span_filter 1, Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      rcases g7Weight_eq1 d hd with h9 | h10
      · exact Submodule.subset_span ⟨⟨0, by omega⟩, congrArg g7El (Fin.ext (by dsimp; omega))⟩
      · exact Submodule.subset_span ⟨⟨1, by omega⟩, congrArg g7El (Fin.ext (by dsimp; omega))⟩
    · rw [grade7_eq_span_filter 2, Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      have h11 := g7Weight_eq2 d hd
      exact Submodule.subset_span ⟨⟨2, by omega⟩, congrArg g7El (Fin.ext (by dsimp; omega))⟩
    · rw [grade7_eq_span_filter 3, Submodule.span_le]
      rintro _ ⟨d, hd, rfl⟩
      rcases g7Weight_eq3 d hd with h12 | h13
      · exact Submodule.subset_span ⟨⟨3, by omega⟩, congrArg g7El (Fin.ext (by dsimp; omega))⟩
      · exact Submodule.subset_span ⟨⟨4, by omega⟩, congrArg g7El (Fin.ext (by dsimp; omega))⟩
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    fin_cases m
    · exact le_sup_left (a := grade7 1 ⊔ grade7 2) (b := grade7 3)
        (le_sup_left (a := grade7 1) (b := grade7 2) (g7El_mem_grade7 9))
    · exact le_sup_left (a := grade7 1 ⊔ grade7 2) (b := grade7 3)
        (le_sup_left (a := grade7 1) (b := grade7 2) (g7El_mem_grade7 10))
    · exact le_sup_left (a := grade7 1 ⊔ grade7 2) (b := grade7 3)
        (le_sup_right (a := grade7 1) (b := grade7 2) (g7El_mem_grade7 11))
    · exact le_sup_right (a := grade7 1 ⊔ grade7 2) (b := grade7 3) (g7El_mem_grade7 12)
    · exact le_sup_right (a := grade7 1 ⊔ grade7 2) (b := grade7 3) (g7El_mem_grade7 13)

private lemma grade7_pos_bracket_n5 {k : ℤ} (hk : k ∈ ({0, 1, 2, 3} : Finset ℤ))
    {P X : DerO'} (hP : P ∈ grade7 k) (hX : X ∈ n5Submodule) :
    ⁅P, X⁆ ∈ n5Submodule := by
  have hAtom : ∀ {j : ℤ}, j ∈ ({1, 2, 3} : Finset ℤ) → ∀ {Y : DerO'}, Y ∈ grade7 j →
      ⁅P, Y⁆ ∈ n5Submodule := by
    intro j hj Y hY
    have hSum := grade7_bracket_le k j hP hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hj
    rcases hk with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact le_sup_left (a := grade7 1 ⊔ grade7 2) (le_sup_left (a := grade7 1) hSum)
    · exact le_sup_left (a := grade7 1 ⊔ grade7 2) (le_sup_right (b := grade7 2) hSum)
    · exact le_sup_right (a := grade7 1 ⊔ grade7 2) hSum
    · exact le_sup_left (a := grade7 1 ⊔ grade7 2) (le_sup_right (b := grade7 2) hSum)
    · exact le_sup_right (a := grade7 1 ⊔ grade7 2) hSum
    · rw [grade7_eq_bot_of_three_lt (by norm_num)] at hSum
      simp only [Submodule.mem_bot] at hSum
      rw [hSum]
      exact Submodule.zero_mem _
    · exact le_sup_right (a := grade7 1 ⊔ grade7 2) hSum
    · rw [grade7_eq_bot_of_three_lt (by norm_num)] at hSum
      simp only [Submodule.mem_bot] at hSum
      rw [hSum]
      exact Submodule.zero_mem _
    · rw [grade7_eq_bot_of_three_lt (by norm_num)] at hSum
      simp only [Submodule.mem_bot] at hSum
      rw [hSum]
      exact Submodule.zero_mem _
    · rw [grade7_eq_bot_of_three_lt (by norm_num)] at hSum
      simp only [Submodule.mem_bot] at hSum
      rw [hSum]
      exact Submodule.zero_mem _
    · rw [grade7_eq_bot_of_three_lt (by norm_num)] at hSum
      simp only [Submodule.mem_bot] at hSum
      rw [hSum]
      exact Submodule.zero_mem _
    · rw [grade7_eq_bot_of_three_lt (by norm_num)] at hSum
      simp only [Submodule.mem_bot] at hSum
      rw [hSum]
      exact Submodule.zero_mem _
  rcases Submodule.mem_sup.mp hX with ⟨x12, hx12, x3, hx3, rfl⟩
  rcases Submodule.mem_sup.mp hx12 with ⟨x1, hx1, x2, hx2, rfl⟩
  simp only [lie_add]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (hAtom (by simp) hx1) (hAtom (by simp) hx2)) (hAtom (by simp) hx3)

private lemma n5_bracket_closed {X Y : DerO'} (hX : X ∈ n5Submodule) (hY : Y ∈ n5Submodule) :
    ⁅X, Y⁆ ∈ n5Submodule := by
  rcases Submodule.mem_sup.mp hX with ⟨x12, hx12, x3, hx3, rfl⟩
  rcases Submodule.mem_sup.mp hx12 with ⟨x1, hx1, x2, hx2, rfl⟩
  simp only [add_lie]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (grade7_pos_bracket_n5 (by simp) hx1 hY)
    (grade7_pos_bracket_n5 (by simp) hx2 hY))
    (grade7_pos_bracket_n5 (by simp) hx3 hY)

/-- The 5D 3-step nilradical `n₅` of `p₁ = stabLine_null` as a Lie subalgebra of `DerO'`. -/
def n5Lie : LieSubalgebra ℝ DerO' :=
  { n5Submodule with
    lie_mem' := fun hX hY => n5_bracket_closed hX hY }

@[simp]
theorem mem_n5Lie_iff (X : DerO') : X ∈ n5Lie ↔ X ∈ n5Submodule := Iff.rfl

theorem finrank_n5Lie : Module.finrank ℝ n5Lie = 5 := by
  change Module.finrank ℝ n5Submodule = 5
  rw [n5Submodule_eq_span]
  have hLI : LinearIndependent ℝ (fun m : Fin 5 => g7El ⟨m.val + 9, by omega⟩) :=
    g7El_linearIndependent.comp (fun m : Fin 5 => ⟨m.val + 9, by omega⟩)
      (fun a b h => Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega))
  rw [finrank_span_eq_card hLI, Fintype.card_fin]

theorem n5Lie_le_stabLine_null : n5Lie ≤ stabLine_null := by
  intro X hX
  change X ∈ stabLine_null.toSubmodule
  rw [p1_eq_nonneg_grade7]
  change X ∈ n5Submodule at hX
  have h1 : grade7 1 ≤ ⨆ k ∈ ({0, 1, 2, 3} : Finset ℤ), grade7 k :=
    le_iSup₂ (f := fun k (_ : k ∈ ({0, 1, 2, 3} : Finset ℤ)) => grade7 k) 1 (by simp)
  have h2 : grade7 2 ≤ ⨆ k ∈ ({0, 1, 2, 3} : Finset ℤ), grade7 k :=
    le_iSup₂ (f := fun k (_ : k ∈ ({0, 1, 2, 3} : Finset ℤ)) => grade7 k) 2 (by simp)
  have h3 : grade7 3 ≤ ⨆ k ∈ ({0, 1, 2, 3} : Finset ℤ), grade7 k :=
    le_iSup₂ (f := fun k (_ : k ∈ ({0, 1, 2, 3} : Finset ℤ)) => grade7 k) 3 (by simp)
  exact (sup_le (sup_le h1 h2) h3) hX

private lemma stabLine_null_bracket_n5_mem {P X : DerO'}
    (hP : P ∈ stabLine_null) (hX : X ∈ n5Lie) : ⁅P, X⁆ ∈ n5Lie := by
  have hP' : P ∈ ⨆ k ∈ ({0, 1, 2, 3} : Finset ℤ), grade7 k := by
    rw [← p1_eq_nonneg_grade7]
    exact hP
  have hP0123 : P ∈ grade7 0 ⊔ n5Submodule := by
    have hSpan : (⨆ k ∈ ({0, 1, 2, 3} : Finset ℤ), grade7 k) ≤ grade7 0 ⊔ n5Submodule := by
      rw [iSup₂_le_iff]
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact le_sup_left
      · exact le_trans (le_sup_left (a := grade7 1) (b := grade7 2))
          (le_trans (le_sup_left (a := grade7 1 ⊔ grade7 2) (b := grade7 3))
            (le_sup_right (a := grade7 0) (b := n5Submodule)))
      · exact le_trans (le_sup_right (a := grade7 1) (b := grade7 2))
          (le_trans (le_sup_left (a := grade7 1 ⊔ grade7 2) (b := grade7 3))
            (le_sup_right (a := grade7 0) (b := n5Submodule)))
      · exact le_trans (le_sup_right (a := grade7 1 ⊔ grade7 2) (b := grade7 3))
          (le_sup_right (a := grade7 0) (b := n5Submodule))
    exact hSpan hP'
  rcases Submodule.mem_sup.mp hP0123 with ⟨p0, hp0, pn, hpn, rfl⟩
  rw [add_lie]
  exact n5Lie.add_mem (grade7_pos_bracket_n5 (by simp) hp0 hX) (n5_bracket_closed hpn hX)

/-- `n₅` as a `LieIdeal ℝ stabLine_null`. -/
def n5Ideal : LieIdeal ℝ stabLine_null where
  carrier := {X | X.1 ∈ n5Lie}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero]
    exact n5Lie.zero_mem
  add_mem' := fun {X Y} hX hY => by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    exact n5Lie.add_mem hX hY
  smul_mem' := fun r {X} hX => by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    exact n5Lie.smul_mem r hX
  lie_mem := fun {P X} hX => by
    simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [LieSubalgebra.coe_bracket]
    exact stabLine_null_bracket_n5_mem P.2 hX

@[simp]
theorem mem_n5Ideal_iff (X : stabLine_null) : X ∈ n5Ideal ↔ X.1 ∈ n5Lie := Iff.rfl

private def p1El (m : Fin 9) : stabLine_null :=
  ⟨g7El ⟨m.val + 5, by omega⟩, g7El_ge5_mem_stabLine_null m⟩

private def p1Basis : Module.Basis (Fin 9) ℝ stabLine_null :=
  let v : Fin 9 → stabLine_null := p1El
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i0
    let F : stabLine_null →ₗ[ℝ] ℝ :=
      (g7Coord ⟨i0.val + 5, by omega⟩).comp stabLine_null.incl.toLinearMap
    have hEv := congrArg F hc
    simp only [F, LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, map_zero,
      LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, v, p1El] at hEv
    have hEntry : ∀ m : Fin 9,
        g7Coord ⟨i0.val + 5, by omega⟩ (g7El ⟨m.val + 5, by omega⟩) =
          if m = i0 then (4 : ℝ) else 0 := fun m => by
      rw [g7Coord_diag]
      by_cases hm : m = i0
      · subst hm; simp
      · have hne : (⟨i0.val + 5, by omega⟩ : Fin 14) ≠ ⟨m.val + 5, by omega⟩ := fun h =>
          hm (Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega))
        simp [hm, hne]
    simp_rw [hEntry] at hEv
    rw [Finset.sum_eq_single i0 (fun m _ hm => by simp [hm])
      (fun h => absurd (Finset.mem_univ _) h)] at hEv
    simp only [↓reduceIte] at hEv
    exact (mul_eq_zero.mp hEv).resolve_right (by norm_num)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro P _
    have hP : P.1 ∈ Submodule.span ℝ (Set.range (fun m : Fin 9 => g7El ⟨m.val + 5, by omega⟩)) := by
      rw [← nonneg_grade7_eq_span, ← p1_eq_nonneg_grade7]
      exact P.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP ⊢
    rcases hP with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    have hcSum : (∑ i : Fin 9, c i • g7El ⟨i.val + 5, by omega⟩) = P.1 := by
      rw [← hc]
      exact (Finsupp.sum_fintype c (fun i a => a • g7El ⟨i.val + 5, by omega⟩)
        (fun _ => zero_smul ℝ _)).symm
    change stabLine_null.incl.toLinearMap (c.sum (fun i a => a • v i)) = P.1
    rw [Finsupp.sum_fintype (g := fun i a => a • v i)
      (h := fun _ => zero_smul ℝ _), map_sum]
    have hvVal : ∀ i : Fin 9,
        stabLine_null.incl.toLinearMap (c i • v i) = c i • g7El ⟨i.val + 5, by omega⟩ :=
      fun _ => rfl
    simp_rw [hvVal]
    exact hcSum
  Module.Basis.mk hv hsp

@[simp]
private lemma p1Basis_apply (m : Fin 9) : p1Basis m = p1El m := by
  dsimp [p1Basis]
  exact Module.Basis.mk_apply _ _ m

private lemma p1Basis_repr_eq_zero_of_mem_grade7 {m : ℤ} {Q : stabLine_null}
    (hQ : Q.1 ∈ grade7 m) {i : Fin 9} (hw : g7Weight ⟨i.val + 5, by omega⟩ ≠ m) :
    p1Basis.repr Q i = 0 := by
  have hDecomp : Q.1 = ∑ j : Fin 9, p1Basis.repr Q j • g7El ⟨j.val + 5, by omega⟩ := by
    have h1 := congrArg stabLine_null.incl.toLinearMap (p1Basis.sum_repr Q).symm
    simp only [map_sum, map_smul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
      p1Basis_apply, p1El] at h1
    exact h1
  have hEq : g7Basis.repr Q.1 ⟨i.val + 5, by omega⟩ = p1Basis.repr Q i := by
    rw [← Finsupp.lapply_apply (R := ℝ) ⟨i.val + 5, by omega⟩ (g7Basis.repr Q.1)]
    conv_lhs => rw [hDecomp]
    simp only [map_sum, map_smul, ← g7Basis_apply, Module.Basis.repr_self]
    simp only [Finsupp.lapply_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hne : (⟨j.val + 5, by omega⟩ : Fin 14) ≠ ⟨i.val + 5, by omega⟩ := fun h =>
        hj (Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega))
      simp [hne]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  rw [← hEq]
  exact g7Basis_repr_eq_zero_of_weight_ne hQ hw

private lemma killingForm_p1_grade7 {m n : ℤ} (hm : 0 ≤ m) (hn : 1 ≤ n)
    (P' X' : stabLine_null) (hP' : P'.1 ∈ grade7 m) (hX' : X'.1 ∈ grade7 n) :
    killingForm ℝ stabLine_null P' X' = 0 := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ p1Basis]
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply]
  have hPi : (p1Basis i).1 ∈ grade7 (g7Weight ⟨i.val + 5, by omega⟩) := by
    rw [p1Basis_apply, p1El]
    exact g7El_mem_grade7 _
  have hGr : ⁅P', ⁅X', p1Basis i⁆⁆.1 ∈ grade7 (m + (n + g7Weight ⟨i.val + 5, by omega⟩)) := by
    rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket]
    exact grade7_bracket_le m (n + g7Weight ⟨i.val + 5, by omega⟩) hP'
      (grade7_bracket_le n _ hX' hPi)
  have hNe : g7Weight ⟨i.val + 5, by omega⟩ ≠ m + (n + g7Weight ⟨i.val + 5, by omega⟩) := by
    linarith [hm, hn]
  exact p1Basis_repr_eq_zero_of_mem_grade7 hGr hNe

private lemma g7Weight_ge5_nonneg : ∀ a : Fin 9, 0 ≤ g7Weight ⟨a.val + 5, by omega⟩ := by
  decide

private lemma killingForm_p1_all_grade7 {n : ℤ} (hn : 1 ≤ n)
    (P X' : stabLine_null) (hX' : X'.1 ∈ grade7 n) :
    killingForm ℝ stabLine_null P X' = 0 := by
  conv_lhs => rw [← p1Basis.sum_repr P]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  have hw0 : 0 ≤ g7Weight ⟨i.val + 5, by omega⟩ := g7Weight_ge5_nonneg i
  have hiMem : (p1Basis i).1 ∈ grade7 (g7Weight ⟨i.val + 5, by omega⟩) := by
    rw [p1Basis_apply, p1El]
    exact g7El_mem_grade7 _
  rw [killingForm_p1_grade7 hw0 hn (p1Basis i) X' hiMem hX', mul_zero]

/-- `n₅` is Killing-orthogonal to all of `p₁ = stabLine_null`. -/
theorem n5Lie_killing_orthogonal (P X : stabLine_null) (hX : X.1 ∈ n5Lie) :
    killingForm ℝ stabLine_null P X = 0 := by
  rcases Submodule.mem_sup.mp hX with ⟨x12, hx12, x3, hx3, hXeq⟩
  rcases Submodule.mem_sup.mp hx12 with ⟨x1, hx1, x2, hx2, rfl⟩
  have hMem : ∀ {Z : DerO'}, (Z ∈ grade7 1 ∨ Z ∈ grade7 2 ∨ Z ∈ grade7 3) →
      Z ∈ stabLine_null := by
    intro Z hZ
    change Z ∈ stabLine_null.toSubmodule
    rw [p1_eq_nonneg_grade7]
    rcases hZ with h | h | h
    · exact le_iSup₂ (f := fun k (_ : k ∈ ({0, 1, 2, 3} : Finset ℤ)) => grade7 k) 1 (by simp) h
    · exact le_iSup₂ (f := fun k (_ : k ∈ ({0, 1, 2, 3} : Finset ℤ)) => grade7 k) 2 (by simp) h
    · exact le_iSup₂ (f := fun k (_ : k ∈ ({0, 1, 2, 3} : Finset ℤ)) => grade7 k) 3 (by simp) h
  let X1 : stabLine_null := ⟨x1, hMem (Or.inl hx1)⟩
  let X2 : stabLine_null := ⟨x2, hMem (Or.inr (Or.inl hx2))⟩
  let X3 : stabLine_null := ⟨x3, hMem (Or.inr (Or.inr hx3))⟩
  have hXEqSub : X = X1 + X2 + X3 := Subtype.ext hXeq.symm
  rw [hXEqSub, map_add, map_add]
  rw [killingForm_p1_all_grade7 (by norm_num) P X1 hx1,
    killingForm_p1_all_grade7 (by norm_num) P X2 hx2,
    killingForm_p1_all_grade7 (by norm_num) P X3 hx3]
  norm_num

private lemma g7El_bracket_9_10 :
    ⁅g7El 9, g7El 10⁆ = (4 : ℝ) • g7El 11 := by
  have hInt : ∀ r c : Fin 8, matCommInt (g7MatInt 9) (g7MatInt 10) r c = 4 * g7MatInt 11 r c := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndInt (g7MatInt 9), toEndInt (g7MatInt 10)⁆ = (4 : ℝ) • toEndInt (g7MatInt 11)
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    toEndInt_apply_basis, hInt r c, Int.cast_mul]
  norm_num

private lemma g7El_bracket_9_11 :
    ⁅g7El 9, g7El 11⁆ = (-6 : ℝ) • g7El 12 := by
  have hInt : ∀ r c : Fin 8, matCommInt (g7MatInt 9) (g7MatInt 11) r c = -6 * g7MatInt 12 r c := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndInt (g7MatInt 9), toEndInt (g7MatInt 11)⁆ = (-6 : ℝ) • toEndInt (g7MatInt 12)
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    toEndInt_apply_basis, hInt r c, Int.cast_mul]
  norm_num

private lemma g7El_bracket_10_11 :
    ⁅g7El 10, g7El 11⁆ = (-6 : ℝ) • g7El 13 := by
  have hInt : ∀ r c : Fin 8, matCommInt (g7MatInt 10) (g7MatInt 11) r c = -6 * g7MatInt 13 r c := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndInt (g7MatInt 10), toEndInt (g7MatInt 11)⁆ = (-6 : ℝ) • toEndInt (g7MatInt 13)
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    toEndInt_apply_basis, hInt r c, Int.cast_mul]
  norm_num

private lemma n5_elem_decomp (A : n5Lie) :
    ∃ a1 a2 b c1 c2 : ℝ,
      A.1 = a1 • g7El 9 + a2 • g7El 10 + b • g7El 11 + c1 • g7El 12 + c2 • g7El 13 := by
  have hMem : A.1 ∈ Submodule.span ℝ (Set.range (fun m : Fin 5 => g7El ⟨m.val + 9, by omega⟩)) := by
    rw [← n5Submodule_eq_span]
    exact A.2
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hMem
  rcases hMem with ⟨f, hf⟩
  simp only [Finsupp.sum_fintype, zero_smul, implies_true] at hf
  refine ⟨f 0, f 1, f 2, f 3, f 4, ?_⟩
  rw [← hf, Fin.sum_univ_five]
  rfl

/-- `n₅` is 3-step nilpotent: there exist nonzero triple brackets `[n₅, [n₅, n₅]] ≠ ⊥`,
while all 4-fold brackets vanish. -/
theorem n5Lie_three_step_witness :
    ∃ A B C : n5Lie, ⁅A, ⁅B, C⁆⁆ ≠ 0 := by
  let g9 : n5Lie := ⟨g7El 9, Submodule.mem_sup_left (Submodule.mem_sup_left (g7El_mem_grade7 9))⟩
  let g10 : n5Lie := ⟨g7El 10, Submodule.mem_sup_left (Submodule.mem_sup_left (g7El_mem_grade7 10))⟩
  refine ⟨g9, g9, g10, ?_⟩
  intro hZero
  have hVal := congrArg Subtype.val hZero
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket] at hVal
  change ⁅g7El 9, ⁅g7El 9, g7El 10⁆⁆ = 0 at hVal
  rw [g7El_bracket_9_10, lie_smul, g7El_bracket_9_11, smul_smul] at hVal
  have hNe : g7El 12 ≠ 0 := by
    intro h0
    have hc := congrArg (g7Coord 12) h0
    simp only [g7Coord_diag, ↓reduceIte, map_zero] at hc
    norm_num at hc
  have h24 : (4 : ℝ) * (-6 : ℝ) = -24 := by norm_num
  rw [h24] at hVal
  exact hNe ((smul_eq_zero.mp hVal).resolve_left (by norm_num))

private lemma n5_bracket_mem_grade23 {X Y : DerO'} (hX : X ∈ n5Lie) (hY : Y ∈ n5Lie) :
    ⁅X, Y⁆ ∈ grade7 2 ⊔ grade7 3 := by
  have h1 : ∀ {A B : DerO'}, (A ∈ grade7 1 ∨ A ∈ grade7 2 ∨ A ∈ grade7 3) →
      (B ∈ grade7 1 ∨ B ∈ grade7 2 ∨ B ∈ grade7 3) → ⁅A, B⁆ ∈ grade7 2 ⊔ grade7 3 := by
    intro A B hA hB
    rcases hA with hA1 | hA2 | hA3 <;> rcases hB with hB1 | hB2 | hB3
    · exact Submodule.mem_sup_left (grade7_bracket_le 1 1 hA1 hB1)
    · exact Submodule.mem_sup_right (grade7_bracket_le 1 2 hA1 hB2)
    · have h4 := grade7_bracket_le 1 3 hA1 hB3
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h4
      rw [h4]
      exact Submodule.zero_mem _
    · exact Submodule.mem_sup_right (grade7_bracket_le 2 1 hA2 hB1)
    · have h4 := grade7_bracket_le 2 2 hA2 hB2
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h4
      rw [h4]
      exact Submodule.zero_mem _
    · have h5 := grade7_bracket_le 2 3 hA2 hB3
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h5
      rw [h5]
      exact Submodule.zero_mem _
    · have h4 := grade7_bracket_le 3 1 hA3 hB1
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h4
      rw [h4]
      exact Submodule.zero_mem _
    · have h5 := grade7_bracket_le 3 2 hA3 hB2
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h5
      rw [h5]
      exact Submodule.zero_mem _
    · have h6 := grade7_bracket_le 3 3 hA3 hB3
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h6
      rw [h6]
      exact Submodule.zero_mem _
  rcases Submodule.mem_sup.mp hX with ⟨x12, hx12, x3, hx3, rfl⟩
  rcases Submodule.mem_sup.mp hx12 with ⟨x1, hx1, x2, hx2, rfl⟩
  rcases Submodule.mem_sup.mp hY with ⟨y12, hy12, y3, hy3, rfl⟩
  rcases Submodule.mem_sup.mp hy12 with ⟨y1, hy1, y2, hy2, rfl⟩
  rw [add_lie, add_lie, lie_add, lie_add, lie_add, lie_add, lie_add, lie_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact h1 (Or.inl hx1) (Or.inl hy1)
    · exact h1 (Or.inl hx1) (Or.inr (Or.inl hy2))
    · exact h1 (Or.inl hx1) (Or.inr (Or.inr hy3))
  · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact h1 (Or.inr (Or.inl hx2)) (Or.inl hy1)
    · exact h1 (Or.inr (Or.inl hx2)) (Or.inr (Or.inl hy2))
    · exact h1 (Or.inr (Or.inl hx2)) (Or.inr (Or.inr hy3))
  · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact h1 (Or.inr (Or.inr hx3)) (Or.inl hy1)
    · exact h1 (Or.inr (Or.inr hx3)) (Or.inr (Or.inl hy2))
    · exact h1 (Or.inr (Or.inr hx3)) (Or.inr (Or.inr hy3))

private lemma n5_bracket_grade23_mem_grade3 {X Z : DerO'}
    (hX : X ∈ n5Lie) (hZ : Z ∈ grade7 2 ⊔ grade7 3) :
    ⁅X, Z⁆ ∈ grade7 3 := by
  have h1 : ∀ {A B : DerO'}, (A ∈ grade7 1 ∨ A ∈ grade7 2 ∨ A ∈ grade7 3) →
      (B ∈ grade7 2 ∨ B ∈ grade7 3) → ⁅A, B⁆ ∈ grade7 3 := by
    intro A B hA hB
    rcases hA with hA1 | hA2 | hA3 <;> rcases hB with hB2 | hB3
    · exact grade7_bracket_le 1 2 hA1 hB2
    · have h4 := grade7_bracket_le 1 3 hA1 hB3
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h4
      rw [h4]
      exact Submodule.zero_mem _
    · have h4 := grade7_bracket_le 2 2 hA2 hB2
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h4
      rw [h4]
      exact Submodule.zero_mem _
    · have h5 := grade7_bracket_le 2 3 hA2 hB3
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h5
      rw [h5]
      exact Submodule.zero_mem _
    · have h5 := grade7_bracket_le 3 2 hA3 hB2
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h5
      rw [h5]
      exact Submodule.zero_mem _
    · have h6 := grade7_bracket_le 3 3 hA3 hB3
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h6
      rw [h6]
      exact Submodule.zero_mem _
  rcases Submodule.mem_sup.mp hX with ⟨x12, hx12, x3, hx3, rfl⟩
  rcases Submodule.mem_sup.mp hx12 with ⟨x1, hx1, x2, hx2, rfl⟩
  rcases Submodule.mem_sup.mp hZ with ⟨z2, hz2, z3, hz3, rfl⟩
  rw [add_lie, add_lie, lie_add, lie_add, lie_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.add_mem _ (h1 (Or.inl hx1) (Or.inl hz2)) (h1 (Or.inl hx1) (Or.inr hz3))
  · exact Submodule.add_mem _ (h1 (Or.inr (Or.inl hx2)) (Or.inl hz2))
      (h1 (Or.inr (Or.inl hx2)) (Or.inr hz3))
  · exact Submodule.add_mem _ (h1 (Or.inr (Or.inr hx3)) (Or.inl hz2))
      (h1 (Or.inr (Or.inr hx3)) (Or.inr hz3))

private lemma n5_bracket_grade3_eq_zero {X Z : DerO'} (hX : X ∈ n5Lie) (hZ : Z ∈ grade7 3) :
    ⁅X, Z⁆ = 0 := by
  have h1 : ∀ {A : DerO'}, (A ∈ grade7 1 ∨ A ∈ grade7 2 ∨ A ∈ grade7 3) → ⁅A, Z⁆ = 0 := by
    intro A hA
    rcases hA with hA1 | hA2 | hA3
    · have h4 := grade7_bracket_le 1 3 hA1 hZ
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h4
      exact h4
    · have h5 := grade7_bracket_le 2 3 hA2 hZ
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h5
      exact h5
    · have h6 := grade7_bracket_le 3 3 hA3 hZ
      rw [grade7_eq_bot_of_three_lt (by norm_num), Submodule.mem_bot] at h6
      exact h6
  rcases Submodule.mem_sup.mp hX with ⟨x12, hx12, x3, hx3, rfl⟩
  rcases Submodule.mem_sup.mp hx12 with ⟨x1, hx1, x2, hx2, rfl⟩
  simp only [add_lie]
  rw [h1 (Or.inl hx1), h1 (Or.inr (Or.inl hx2)), h1 (Or.inr (Or.inr hx3)), add_zero, add_zero]

/-- All 4-fold brackets in `n₅` vanish identically (completing 3-step nilpotency). -/
theorem n5Lie_four_fold_bracket_eq_zero (A B C D : n5Lie) :
    ⁅A, ⁅B, ⁅C, D⁆⁆⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket]
  have hCD : ⁅C.1, D.1⁆ ∈ grade7 2 ⊔ grade7 3 := n5_bracket_mem_grade23 C.2 D.2
  have hBCD : ⁅B.1, ⁅C.1, D.1⁆⁆ ∈ grade7 3 := n5_bracket_grade23_mem_grade3 B.2 hCD
  exact n5_bracket_grade3_eq_zero A.2 hBCD

/-- The 2D center `Z(n₅) := grade7 3` inside `DerO'`. -/
def centerN5 : Submodule ℝ DerO' :=
  grade7 3

theorem finrank_centerN5 : Module.finrank ℝ centerN5 = 2 :=
  finrank_grade7_three

theorem centerN5_commutes_n5 {T : DerO'} (hT : T ∈ centerN5) {X : DerO'} (hX : X ∈ n5Lie) :
    ⁅T, X⁆ = 0 := by
  rw [← lie_skew, neg_eq_zero]
  exact n5_bracket_grade3_eq_zero hX hT

/-- Exact identification of `centerN5 = grade7 3` with the Lie center `LieAlgebra.center ℝ n5Lie`. -/
theorem centerN5_eq_center :
    centerN5.comap n5Lie.incl.toLinearMap = (LieAlgebra.center ℝ n5Lie : Submodule ℝ n5Lie) := by
  ext X
  simp only [Submodule.mem_comap, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
    LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hX Y
    apply Subtype.ext
    rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
    exact n5_bracket_grade3_eq_zero Y.2 hX
  · intro hCenter
    obtain ⟨a1, a2, b, c1, c2, hDecomp⟩ := n5_elem_decomp X
    let g9 : n5Lie := ⟨g7El 9, Submodule.mem_sup_left (Submodule.mem_sup_left (g7El_mem_grade7 9))⟩
    let g10 : n5Lie := ⟨g7El 10, Submodule.mem_sup_left (Submodule.mem_sup_left (g7El_mem_grade7 10))⟩
    have h9 : ⁅g7El 9, X.1⁆ = 0 := by
      have h0 := congrArg Subtype.val (hCenter g9)
      simpa [LieSubalgebra.coe_bracket, g9] using h0
    have h10 : ⁅g7El 10, X.1⁆ = 0 := by
      have h0 := congrArg Subtype.val (hCenter g10)
      simpa [LieSubalgebra.coe_bracket, g10] using h0
    have hSelf9 : ⁅g7El 9, g7El 9⁆ = 0 := lie_self _
    have hSelf10 : ⁅g7El 10, g7El 10⁆ = 0 := lie_self _
    have h9_12 : ⁅g7El 9, g7El 12⁆ = 0 :=
      n5_bracket_grade3_eq_zero g9.2 (g7El_mem_grade7 12)
    have h9_13 : ⁅g7El 9, g7El 13⁆ = 0 :=
      n5_bracket_grade3_eq_zero g9.2 (g7El_mem_grade7 13)
    have h10_12 : ⁅g7El 10, g7El 12⁆ = 0 :=
      n5_bracket_grade3_eq_zero g10.2 (g7El_mem_grade7 12)
    have h10_13 : ⁅g7El 10, g7El 13⁆ = 0 :=
      n5_bracket_grade3_eq_zero g10.2 (g7El_mem_grade7 13)
    rw [hDecomp] at h9 h10
    simp only [lie_add, lie_smul, hSelf9, hSelf10, g7El_bracket_9_10, g7El_bracket_9_11,
      g7El_bracket_10_11, h9_12, h9_13, h10_12, h10_13, smul_zero, add_zero, zero_add] at h9 h10
    have h10_9 : ⁅g7El 10, g7El 9⁆ = (-4 : ℝ) • g7El 11 := by
      rw [← lie_skew, g7El_bracket_9_10, ← neg_smul]
    rw [h10_9] at h10
    have h11_zero : (a2 * 4 : ℝ) • g7El 11 + (b * (-6)) • g7El 12 = 0 := by
      simpa [smul_smul] using h9
    have ha2 : a2 = 0 := by
      have hc := congrArg (g7Coord 11) h11_zero
      simp only [map_add, map_smul, g7Coord_diag, smul_eq_mul, map_zero] at hc
      norm_num at hc
      linarith
    have hb : b = 0 := by
      have hc := congrArg (g7Coord 12) h11_zero
      simp only [map_add, map_smul, g7Coord_diag, smul_eq_mul, map_zero] at hc
      norm_num at hc
      linarith
    have ha1 : a1 = 0 := by
      have h10' : (a1 * (-4) : ℝ) • g7El 11 + (b * (-6)) • g7El 13 = 0 := by
        simpa [smul_smul] using h10
      have hc := congrArg (g7Coord 11) h10'
      simp only [map_add, map_smul, g7Coord_diag, smul_eq_mul, map_zero] at hc
      norm_num at hc
      linarith
    rw [hDecomp, ha1, ha2, hb, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c1 (g7El_mem_grade7 12))
      (Submodule.smul_mem _ c2 (g7El_mem_grade7 13))

/-! ### Part 4: Compact `J ∈ so(2) ⊂ grade7 0 ⊂ p₁` and Characteristic Polynomial `x(x²+1)²` -/

/-- The compact generator `J ∈ so(2) ⊂ grade7 0 ⊂ p₁` acting on `(e₂, e₃)` and `(e₆, e₇)`. -/
def compactJ : DerO' :=
  g7El 8

theorem compactJ_mem_grade7_zero : compactJ ∈ grade7 0 :=
  g7El_mem_grade7 8

theorem compactJ_mem_stab_e1_e4 : compactJ ∈ stab_e1_e4 := by
  refine ⟨?_, ?_⟩
  · change compactJ ∈ stabVec (octBasis 1)
    rw [mem_stabVec_iff]
    ext r
    change toEndInt (g7MatInt 8) (octBasis 1) r = 0
    rw [toEndInt_apply_basis]
    have h0 : ∀ i : Fin 8, g7MatInt 8 i 1 = 0 := by decide
    simp [h0 r]
  · change compactJ ∈ stabVec (octBasis 4)
    rw [mem_stabVec_iff]
    ext r
    change toEndInt (g7MatInt 8) (octBasis 4) r = 0
    rw [toEndInt_apply_basis]
    have h0 : ∀ i : Fin 8, g7MatInt 8 i 4 = 0 := by decide
    simp [h0 r]

theorem compactJ_mem_stabLine_null : compactJ ∈ stabLine_null :=
  g7El_ge5_mem_stabLine_null ⟨3, by omega⟩

private lemma compactJ_bracket_9 : ⁅compactJ, g7El 9⁆ = g7El 10 := by
  have hInt : ∀ r c : Fin 8, matCommInt (g7MatInt 8) (g7MatInt 9) r c = g7MatInt 10 r c := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndInt (g7MatInt 8), toEndInt (g7MatInt 9)⁆ = toEndInt (g7MatInt 10)
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, toEndInt_apply_basis, hInt r c]

private lemma compactJ_bracket_10 : ⁅compactJ, g7El 10⁆ = -g7El 9 := by
  have hInt : ∀ r c : Fin 8, matCommInt (g7MatInt 8) (g7MatInt 10) r c = -g7MatInt 9 r c := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndInt (g7MatInt 8), toEndInt (g7MatInt 10)⁆ = -toEndInt (g7MatInt 9)
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.neg_apply, Pi.neg_apply, toEndInt_apply_basis,
    hInt r c, Int.cast_neg]

private lemma compactJ_bracket_11 : ⁅compactJ, g7El 11⁆ = 0 := by
  have hInt : ∀ r c : Fin 8, matCommInt (g7MatInt 8) (g7MatInt 11) r c = 0 := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndInt (g7MatInt 8), toEndInt (g7MatInt 11)⁆ = 0
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.zero_apply, Pi.zero_apply, toEndInt_apply_basis,
    hInt r c, Int.cast_zero]

private lemma compactJ_bracket_12 : ⁅compactJ, g7El 12⁆ = g7El 13 := by
  have hInt : ∀ r c : Fin 8, matCommInt (g7MatInt 8) (g7MatInt 12) r c = g7MatInt 13 r c := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndInt (g7MatInt 8), toEndInt (g7MatInt 12)⁆ = toEndInt (g7MatInt 13)
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, toEndInt_apply_basis, hInt r c]

private lemma compactJ_bracket_13 : ⁅compactJ, g7El 13⁆ = -g7El 12 := by
  have hInt : ∀ r c : Fin 8, matCommInt (g7MatInt 8) (g7MatInt 13) r c = -g7MatInt 12 r c := by
    decide
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket]
  change ⁅toEndInt (g7MatInt 8), toEndInt (g7MatInt 13)⁆ = -toEndInt (g7MatInt 12)
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.neg_apply, Pi.neg_apply, toEndInt_apply_basis,
    hInt r c, Int.cast_neg]

/-- Adjoint action `ad(compactJ)` restricted to the 5D nilradical `n₅`. -/
def adJ_on_n5 : Module.End ℝ n5Lie where
  toFun X := ⟨⁅compactJ, X.1⁆,
    stabLine_null_bracket_n5_mem compactJ_mem_stabLine_null X.2⟩
  map_add' X Y := by
    apply Subtype.ext
    simp [lie_add]
  map_smul' r X := by
    apply Subtype.ext
    simp [lie_smul]

private def n5IdxToFin5 : Fin 2 ⊕ (Fin 1 ⊕ Fin 2) → Fin 5
  | Sum.inl i => ⟨i.val, by omega⟩
  | Sum.inr (Sum.inl _) => ⟨2, by omega⟩
  | Sum.inr (Sum.inr j) => ⟨j.val + 3, by omega⟩

private lemma n5IdxToFin5_injective : Function.Injective n5IdxToFin5 := by
  intro a b h
  rcases a with a | (a | a) <;> rcases b with b | (b | b) <;>
    (try fin_cases a) <;> (try fin_cases b) <;> simp [n5IdxToFin5] at h ⊢

private lemma g7El_add9_mem_n5Lie (m : Fin 5) :
    g7El ⟨m.val + 9, by omega⟩ ∈ n5Lie := by
  rw [mem_n5Lie_iff, n5Submodule_eq_span]
  exact Submodule.subset_span ⟨m, rfl⟩

private def n5BlockEl (idx : Fin 2 ⊕ (Fin 1 ⊕ Fin 2)) : n5Lie :=
  ⟨g7El ⟨(n5IdxToFin5 idx).val + 9, by omega⟩, g7El_add9_mem_n5Lie (n5IdxToFin5 idx)⟩

private def n5BlockBasis : Module.Basis (Fin 2 ⊕ (Fin 1 ⊕ Fin 2)) ℝ n5Lie :=
  let v : Fin 2 ⊕ (Fin 1 ⊕ Fin 2) → n5Lie := n5BlockEl
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx0
    let F : n5Lie →ₗ[ℝ] ℝ :=
      (g7Coord ⟨(n5IdxToFin5 idx0).val + 9, by omega⟩).comp n5Lie.incl.toLinearMap
    have hEv := congrArg F hc
    simp only [F, LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, map_zero,
      LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, v, n5BlockEl] at hEv
    have hEntry : ∀ idx : Fin 2 ⊕ (Fin 1 ⊕ Fin 2),
        g7Coord ⟨(n5IdxToFin5 idx0).val + 9, by omega⟩ (g7El ⟨(n5IdxToFin5 idx).val + 9, by omega⟩) =
          if idx = idx0 then (4 : ℝ) else 0 := fun idx => by
      rw [g7Coord_diag]
      by_cases hidx : idx = idx0
      · subst hidx; simp
      · have hne : (⟨(n5IdxToFin5 idx0).val + 9, by omega⟩ : Fin 14) ≠
            ⟨(n5IdxToFin5 idx).val + 9, by omega⟩ := fun h =>
          hidx (n5IdxToFin5_injective (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)))).symm
        simp [hidx, hne]
    simp_rw [hEntry] at hEv
    rw [Finset.sum_eq_single idx0 (fun idx _ hidx => by simp [hidx])
      (fun h => absurd (Finset.mem_univ _) h)] at hEv
    simp only [↓reduceIte] at hEv
    exact (mul_eq_zero.mp hEv).resolve_right (by norm_num)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro X _
    have hMem : X.1 ∈ Submodule.span ℝ
        (Set.range (fun idx : Fin 2 ⊕ (Fin 1 ⊕ Fin 2) =>
          g7El ⟨(n5IdxToFin5 idx).val + 9, by omega⟩)) := by
      have hEqRange :
          Set.range (fun idx : Fin 2 ⊕ (Fin 1 ⊕ Fin 2) =>
            g7El ⟨(n5IdxToFin5 idx).val + 9, by omega⟩) =
          Set.range (fun m : Fin 5 => g7El ⟨m.val + 9, by omega⟩) := by
        ext y
        constructor
        · rintro ⟨idx, rfl⟩
          exact ⟨n5IdxToFin5 idx, rfl⟩
        · rintro ⟨m, rfl⟩
          fin_cases m
          · exact ⟨Sum.inl 0, rfl⟩
          · exact ⟨Sum.inl 1, rfl⟩
          · exact ⟨Sum.inr (Sum.inl 0), rfl⟩
          · exact ⟨Sum.inr (Sum.inr 0), rfl⟩
          · exact ⟨Sum.inr (Sum.inr 1), rfl⟩
      rw [hEqRange, ← n5Submodule_eq_span]
      exact X.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hMem ⊢
    rcases hMem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    rw [Finsupp.sum_fintype (g := fun idx a => a • g7El ⟨(n5IdxToFin5 idx).val + 9, by omega⟩)
      (h := fun _ => zero_smul ℝ _)] at hc
    change n5Lie.incl.toLinearMap (c.sum (fun idx a => a • v idx)) = X.1
    rw [Finsupp.sum_fintype (g := fun idx a => a • v idx)
      (h := fun _ => zero_smul ℝ _), map_sum]
    have hvVal : ∀ idx : Fin 2 ⊕ (Fin 1 ⊕ Fin 2),
        n5Lie.incl.toLinearMap (c idx • v idx) =
          c idx • g7El ⟨(n5IdxToFin5 idx).val + 9, by omega⟩ :=
      fun _ => rfl
    simp_rw [hvVal]
    exact hc
  Module.Basis.mk hv hsp

private lemma n5BlockBasis_apply (idx : Fin 2 ⊕ (Fin 1 ⊕ Fin 2)) :
    (n5BlockBasis idx).1 = g7El ⟨(n5IdxToFin5 idx).val + 9, by omega⟩ := by
  dsimp [n5BlockBasis]
  rw [Module.Basis.mk_apply]
  rfl

/-- Characteristic polynomial of `ad(compactJ)` on the 5D nilradical `n₅`:
`charpoly (adJ_on_n5) = X * (X^2 + 1)^2`. -/
theorem charpoly_adJ_on_n5 :
    LinearMap.charpoly adJ_on_n5 = Polynomial.X * (Polynomial.X ^ 2 + 1) ^ 2 := by
  let J2 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
  let Z1 : Matrix (Fin 1) (Fin 1) ℝ := 0
  let Bmat := Matrix.fromBlocks J2 0 0 (Matrix.fromBlocks Z1 0 0 J2)
  have hToMat : LinearMap.toMatrix n5BlockBasis n5BlockBasis adJ_on_n5 = Bmat := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    have hImage : ∀ a : Fin 2 ⊕ (Fin 1 ⊕ Fin 2),
        adJ_on_n5 (n5BlockBasis a) =
          match a with
          | Sum.inl 0 => n5BlockBasis (Sum.inl 1)
          | Sum.inl 1 => -n5BlockBasis (Sum.inl 0)
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr 0) => n5BlockBasis (Sum.inr (Sum.inr 1))
          | Sum.inr (Sum.inr 1) => -n5BlockBasis (Sum.inr (Sum.inr 0)) := by
      intro a
      apply Subtype.ext
      change ⁅compactJ, (n5BlockBasis a).1⁆ = _
      rcases a with a2 | (a1 | a2)
      · fin_cases a2
        · simpa [n5BlockBasis_apply, n5IdxToFin5] using compactJ_bracket_9
        · simpa [n5BlockBasis_apply, n5IdxToFin5] using compactJ_bracket_10
      · fin_cases a1
        simpa [n5BlockBasis_apply, n5IdxToFin5] using compactJ_bracket_11
      · fin_cases a2
        · simpa [n5BlockBasis_apply, n5IdxToFin5] using compactJ_bracket_12
        · simpa [n5BlockBasis_apply, n5IdxToFin5] using compactJ_bracket_13
    rw [hImage j]
    rcases j with j2 | (j1 | j2)
    · fin_cases j2
      · rcases i with i2 | (i1 | i2)
        · fin_cases i2 <;> simp [Bmat, J2, Matrix.fromBlocks]
        · fin_cases i1; simp [Bmat, Matrix.fromBlocks]
        · fin_cases i2 <;> simp [Bmat, Matrix.fromBlocks]
      · rcases i with i2 | (i1 | i2)
        · fin_cases i2 <;> simp [Bmat, J2, Matrix.fromBlocks]
        · fin_cases i1; simp [Bmat, Matrix.fromBlocks]
        · fin_cases i2 <;> simp [Bmat, Matrix.fromBlocks]
    · fin_cases j1
      rcases i with i2 | (i1 | i2)
      · fin_cases i2 <;> simp [Bmat, Matrix.fromBlocks]
      · fin_cases i1; simp [Bmat, Z1, Matrix.fromBlocks]
      · fin_cases i2 <;> simp [Bmat, Matrix.fromBlocks]
    · fin_cases j2
      · rcases i with i2 | (i1 | i2)
        · fin_cases i2 <;> simp [Bmat, Matrix.fromBlocks]
        · fin_cases i1; simp [Bmat, Matrix.fromBlocks]
        · fin_cases i2 <;> simp [Bmat, J2, Matrix.fromBlocks]
      · rcases i with i2 | (i1 | i2)
        · fin_cases i2 <;> simp [Bmat, Matrix.fromBlocks]
        · fin_cases i1; simp [Bmat, Matrix.fromBlocks]
        · fin_cases i2 <;> simp [Bmat, J2, Matrix.fromBlocks]
  rw [← LinearMap.charpoly_toMatrix adJ_on_n5 n5BlockBasis, hToMat]
  dsimp [Bmat]
  rw [Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂]
  have hZ1 : Z1.charpoly = Polynomial.X := by
    simp [Z1]
  have hJ2 : J2.charpoly = Polynomial.X ^ 2 + 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq]
    have h01 : J2.charmatrix 0 1 = -Polynomial.C (J2 0 1) :=
      Matrix.charmatrix_apply_ne J2 0 1 (by decide)
    have h10 : J2.charmatrix 1 0 = -Polynomial.C (J2 1 0) :=
      Matrix.charmatrix_apply_ne J2 1 0 (by decide)
    rw [h01, h10]
    simp [J2]
    ring
  rw [hZ1, hJ2]
  ring

/-! ### Part 5: Exact Wigner `e(2) = so(2) ⋉ Z(n₅)` and Killing Form `diag(-2, 0, 0)` -/

private def wignerE2Gen (i : Fin 3) : DerO' :=
  match i.val with
  | 0 => compactJ
  | 1 => g7El 12
  | _ => g7El 13

/-- The 3D Wigner little-group subalgebra `e(2) = so(2) ⋉ Z(n₅)` inside `p₁ = stabLine_null`. -/
def wignerE2 : LieSubalgebra ℝ DerO' where
  toSubmodule := Submodule.span ℝ (Set.range wignerE2Gen)
  lie_mem' := by
    intro A B hA hB
    change A ∈ Submodule.span ℝ (Set.range wignerE2Gen) at hA
    change B ∈ Submodule.span ℝ (Set.range wignerE2Gen) at hB
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hA hB
    rcases hA with ⟨a, rfl⟩
    rcases hB with ⟨b, rfl⟩
    rw [Finsupp.sum_fintype (f := a) (g := fun i r => r • wignerE2Gen i)
        (h := fun _ => zero_smul ℝ _),
      Finsupp.sum_fintype (f := b) (g := fun i r => r • wignerE2Gen i)
        (h := fun _ => zero_smul ℝ _)]
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, wignerE2Gen,
      add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      compactJ_bracket_12, compactJ_bracket_13]
    have h12_13 : ⁅g7El 12, g7El 13⁆ = 0 :=
      n5_bracket_grade3_eq_zero (le_sup_right (a := grade7 1 ⊔ grade7 2) (g7El_mem_grade7 12))
        (g7El_mem_grade7 13)
    have h13_12 : ⁅g7El 13, g7El 12⁆ = 0 := by
      rw [← lie_skew, h12_13, neg_zero]
    have h12_J : ⁅g7El 12, compactJ⁆ = -g7El 13 := by
      rw [← lie_skew, compactJ_bracket_12]
    have h13_J : ⁅g7El 13, compactJ⁆ = g7El 12 := by
      rw [← lie_skew, compactJ_bracket_13, neg_neg]
    rw [h12_13, h13_12, h12_J, h13_J]
    simp only [smul_zero, add_zero, zero_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ ?_)) (Submodule.smul_mem _ _ ?_)
    · refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
      · exact Submodule.neg_mem _ (Submodule.subset_span ⟨2, rfl⟩)
      · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩))

theorem wignerE2_le_stabLine_null : wignerE2 ≤ stabLine_null := by
  intro X hX
  change X ∈ Submodule.span ℝ (Set.range wignerE2Gen) at hX
  rw [← LieSubalgebra.mem_toSubmodule]
  refine Submodule.span_le.mpr ?_ hX
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact compactJ_mem_stabLine_null
  · exact g7El_ge5_mem_stabLine_null ⟨7, by omega⟩
  · exact g7El_ge5_mem_stabLine_null ⟨8, by omega⟩

private def wignerIdxToFin14 : Fin 3 → Fin 14
  | 0 => 8
  | 1 => 12
  | 2 => 13

/-- Basis `(J, T₁, T₂)` of the 3D Wigner little group `e(2)`. -/
def wignerE2Basis : Module.Basis (Fin 3) ℝ wignerE2 :=
  let v : Fin 3 → wignerE2 := fun i => ⟨wignerE2Gen i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i0
    let F : wignerE2 →ₗ[ℝ] ℝ :=
      (g7Coord (wignerIdxToFin14 i0)).comp wignerE2.incl.toLinearMap
    have hEv := congrArg F hc
    simp only [F, LinearMap.comp_apply, map_sum, map_smul, smul_eq_mul, map_zero,
      LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, v] at hEv
    have hEntry : ∀ i : Fin 3,
        g7Coord (wignerIdxToFin14 i0) (wignerE2Gen i) =
          if i = i0 then (4 : ℝ) else 0 := fun i => by
      have hGen : wignerE2Gen i = g7El (wignerIdxToFin14 i) := by
        fin_cases i <;> rfl
      rw [hGen, g7Coord_diag]
      fin_cases i <;> fin_cases i0 <;> simp [wignerIdxToFin14]
    simp_rw [hEntry] at hEv
    rw [Finset.sum_eq_single i0 (fun i _ hi => by simp [hi])
      (fun h => absurd (Finset.mem_univ _) h)] at hEv
    simp only [↓reduceIte] at hEv
    exact (mul_eq_zero.mp hEv).resolve_right (by norm_num)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro X _
    have hX : X.1 ∈ Submodule.span ℝ (Set.range wignerE2Gen) := X.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hX ⊢
    rcases hX with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    rw [Finsupp.sum_fintype (g := fun i a => a • wignerE2Gen i)
      (h := fun _ => zero_smul ℝ _)] at hc
    change wignerE2.incl.toLinearMap (c.sum (fun i a => a • v i)) = X.1
    rw [Finsupp.sum_fintype (g := fun i a => a • v i)
      (h := fun _ => zero_smul ℝ _), map_sum]
    simpa [v] using hc
  Module.Basis.mk hv hsp

@[simp]
theorem wignerE2Basis_coe (i : Fin 3) : (wignerE2Basis i).1 = wignerE2Gen i := by
  dsimp [wignerE2Basis]
  rw [Module.Basis.mk_apply]

theorem finrank_wignerE2 : Module.finrank ℝ wignerE2 = 3 := by
  rw [Module.finrank_eq_card_basis wignerE2Basis, Fintype.card_fin]

theorem wignerE2_bracket_J_T1 :
    ⁅wignerE2Basis 0, wignerE2Basis 1⁆ = wignerE2Basis 2 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, wignerE2Basis_coe, wignerE2Basis_coe, wignerE2Basis_coe]
  exact compactJ_bracket_12

theorem wignerE2_bracket_J_T2 :
    ⁅wignerE2Basis 0, wignerE2Basis 2⁆ = -wignerE2Basis 1 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, NegMemClass.coe_neg, wignerE2Basis_coe, wignerE2Basis_coe,
    wignerE2Basis_coe]
  exact compactJ_bracket_13

theorem wignerE2_bracket_T1_T2 :
    ⁅wignerE2Basis 1, wignerE2Basis 2⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, wignerE2Basis_coe, wignerE2Basis_coe]
  exact n5_bracket_grade3_eq_zero
    (le_sup_right (a := grade7 1 ⊔ grade7 2) (g7El_mem_grade7 12))
    (g7El_mem_grade7 13)

/-- Compact rotation subalgebra `so(2) = span(J) ≤ wignerE2`. -/
def so2Subalgebra : LieSubalgebra ℝ wignerE2 where
  toSubmodule := ℝ ∙ wignerE2Basis 0
  lie_mem' := by
    intro A B hA hB
    change A ∈ (ℝ ∙ wignerE2Basis 0) at hA
    change B ∈ (ℝ ∙ wignerE2Basis 0) at hB
    rw [Submodule.mem_span_singleton] at hA hB
    rcases hA with ⟨a, rfl⟩
    rcases hB with ⟨b, rfl⟩
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    exact Submodule.zero_mem _

/-- Translation ideal `Z(n₅) = span(T₁, T₂) ◁ wignerE2`. -/
def zN5Ideal : LieIdeal ℝ wignerE2 where
  toSubmodule := Submodule.span ℝ ({wignerE2Basis 1, wignerE2Basis 2} : Set wignerE2)
  lie_mem := by
    intro X Y hY
    have hX : X = wignerE2Basis.repr X 0 • wignerE2Basis 0 +
        wignerE2Basis.repr X 1 • wignerE2Basis 1 +
        wignerE2Basis.repr X 2 • wignerE2Basis 2 := by
      conv_lhs => rw [← wignerE2Basis.sum_repr X, Fin.sum_univ_three]
    change Y ∈ Submodule.span ℝ ({wignerE2Basis 1, wignerE2Basis 2} : Set wignerE2) at hY
    rw [Submodule.mem_span_pair] at hY
    rcases hY with ⟨a, b, rfl⟩
    rw [hX]
    simp only [add_lie, lie_add, smul_lie, lie_smul, wignerE2_bracket_J_T1, wignerE2_bracket_J_T2,
      wignerE2_bracket_T1_T2, lie_self, smul_zero, add_zero, zero_add]
    rw [show ⁅wignerE2Basis 2, wignerE2Basis 1⁆ = 0 by
      rw [← lie_skew, wignerE2_bracket_T1_T2, neg_zero]]
    simp only [smul_zero, add_zero]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.subset_span (by simp)))

instance : IsLieAbelian zN5Ideal := by
  constructor
  intro ⟨X, hX⟩ ⟨Y, hY⟩
  apply Subtype.ext
  change ⁅X, Y⁆ = 0
  change X ∈ Submodule.span ℝ ({wignerE2Basis 1, wignerE2Basis 2} : Set wignerE2) at hX
  change Y ∈ Submodule.span ℝ ({wignerE2Basis 1, wignerE2Basis 2} : Set wignerE2) at hY
  rw [Submodule.mem_span_pair] at hX hY
  rcases hX with ⟨a1, a2, rfl⟩
  rcases hY with ⟨b1, b2, rfl⟩
  have h21 : ⁅wignerE2Basis 2, wignerE2Basis 1⁆ = 0 := by
    rw [← lie_skew, wignerE2_bracket_T1_T2, neg_zero]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, wignerE2_bracket_T1_T2, h21,
    smul_zero, add_zero]

theorem wignerE2_semidirect_normalizes (X : wignerE2) (hX : X ∈ so2Subalgebra)
    (T : wignerE2) (hT : T ∈ zN5Ideal) : ⁅X, T⁆ ∈ zN5Ideal := by
  change X ∈ (ℝ ∙ wignerE2Basis 0) at hX
  rw [Submodule.mem_span_singleton] at hX
  rcases hX with ⟨r, rfl⟩
  rw [smul_lie]
  exact zN5Ideal.smul_mem r (zN5Ideal.lie_mem hT)

theorem wignerE2_semidirect_disjoint :
    Disjoint (so2Subalgebra : Submodule ℝ wignerE2) (zN5Ideal : Submodule ℝ wignerE2) := by
  rw [Submodule.disjoint_def]
  intro X hX1 hX2
  change X ∈ (ℝ ∙ wignerE2Basis 0) at hX1
  change X ∈ Submodule.span ℝ ({wignerE2Basis 1, wignerE2Basis 2} : Set wignerE2) at hX2
  rw [Submodule.mem_span_singleton] at hX1
  rw [Submodule.mem_span_pair] at hX2
  rcases hX1 with ⟨a, rfl⟩
  rcases hX2 with ⟨b1, b2, hEq⟩
  have hc := congrArg (fun V : wignerE2 => wignerE2Basis.repr V 0) hEq
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply] at hc
  norm_num at hc
  rw [← hc, zero_smul]

theorem wignerE2_semidirect_sup :
    (so2Subalgebra : Submodule ℝ wignerE2) ⊔ (zN5Ideal : Submodule ℝ wignerE2) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  have hX : X = wignerE2Basis.repr X 0 • wignerE2Basis 0 +
      (wignerE2Basis.repr X 1 • wignerE2Basis 1 + wignerE2Basis.repr X 2 • wignerE2Basis 2) := by
    conv_lhs => rw [← wignerE2Basis.sum_repr X, Fin.sum_univ_three, add_assoc]
  rw [hX]
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · exact Submodule.mem_sup_right (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

/-- Exact Killing form matrix of `e(2)` in the basis `(J, T₁, T₂)`:
`K = diag(-2, 0, 0)` (signature `(0, 1, 2)`). -/
theorem killingForm_wignerE2_matrix :
    Matrix.of (fun i j : Fin 3 =>
      killingForm ℝ wignerE2 (wignerE2Basis i) (wignerE2Basis j)) =
    Matrix.diagonal ![-2, 0, 0] := by
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply, killingForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℝ wignerE2Basis]
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
  have h21 : ⁅wignerE2Basis 2, wignerE2Basis 1⁆ = 0 := by
    rw [← lie_skew, wignerE2_bracket_T1_T2, neg_zero]
  have h10 : ⁅wignerE2Basis 1, wignerE2Basis 0⁆ = -wignerE2Basis 2 := by
    rw [← lie_skew, wignerE2_bracket_J_T1]
  have h20 : ⁅wignerE2Basis 2, wignerE2Basis 0⁆ = wignerE2Basis 1 := by
    rw [← lie_skew, wignerE2_bracket_J_T2, neg_neg]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, wignerE2_bracket_J_T1, wignerE2_bracket_J_T2,
      wignerE2_bracket_T1_T2, h21, h10, h20, lie_self, lie_neg,
      Module.Basis.repr_self, Finsupp.single_apply, map_neg, Finsupp.coe_neg,
      Pi.neg_apply, Matrix.diagonal] <;>
    norm_num

/-! ### Part 6: Center `Z(n₅)` Operators on `Im(𝕆')` (`T² = 0`, Rank `2`, `T^D = 0`) -/

/-- Restriction `toImEnd T : Module.End ℝ imOctSubmodule` of `T ∈ DerO'` to `Im(𝕆')`. -/
def toImEnd (T : DerO') : Module.End ℝ imOctSubmodule where
  toFun v := ⟨T.1 v.1, derO'_preserves_imOct T v.2⟩
  map_add' _ _ := by
    apply Subtype.ext
    simp
  map_smul' _ _ := by
    apply Subtype.ext
    simp

@[simp]
theorem toImEnd_apply (T : DerO') (v : imOctSubmodule) :
    (toImEnd T v).1 = T.1 v.1 := rfl

private lemma toImEnd_add (T₁ T₂ : DerO') : toImEnd (T₁ + T₂) = toImEnd T₁ + toImEnd T₂ := by
  ext v i
  rfl

private lemma toImEnd_smul (r : ℝ) (T : DerO') : toImEnd (r • T) = r • toImEnd T := by
  ext v i
  rfl

private lemma toImEnd_injective : Function.Injective toImEnd := by
  intro T₁ T₂ hEq
  apply Subtype.ext
  apply octBasis_basis.ext
  intro c
  rw [octBasis_basis_apply]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [derO'_map_one, derO'_map_one]
  · have hcMem : octBasis c ∈ imOctSubmodule := by
      rw [mem_imOctSubmodule_iff, octBasis, Pi.single_eq_of_ne hc.symm]
    exact congrArg (fun f : Module.End ℝ imOctSubmodule => (f ⟨octBasis c, hcMem⟩).1) hEq

private lemma centerN5_decomp {T : DerO'} (hT : T ∈ centerN5) :
    ∃ a b : ℝ, T = a • g7El 12 + b • g7El 13 := by
  have hMem : T ∈ Submodule.span ℝ (Set.image g7El {d : Fin 14 | g7Weight d = 3}) := by
    rw [← grade7_eq_span_filter 3]
    exact hT
  have hImg : Set.image g7El {d : Fin 14 | g7Weight d = 3} =
      Set.range (fun i : Fin 2 => g7El ⟨i.val + 12, by omega⟩) := by
    ext x
    constructor
    · rintro ⟨d, hd, rfl⟩
      rcases g7Weight_eq3 d hd with h12 | h13
      · exact ⟨0, congrArg g7El (Fin.ext (by dsimp; omega))⟩
      · exact ⟨1, congrArg g7El (Fin.ext (by dsimp; omega))⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨12, rfl, rfl⟩
      · exact ⟨13, rfl, rfl⟩
  rw [hImg, Finsupp.mem_span_range_iff_exists_finsupp] at hMem
  rcases hMem with ⟨f, hf⟩
  simp only [Finsupp.sum_fintype, zero_smul, implies_true] at hf
  refine ⟨f 0, f 1, ?_⟩
  rw [← hf, Fin.sum_univ_two]
  rfl

private lemma g12_13_comp_zero :
    (toEndInt (g7MatInt 12)).comp (toEndInt (g7MatInt 12)) = 0 ∧
    (toEndInt (g7MatInt 12)).comp (toEndInt (g7MatInt 13)) = 0 ∧
    (toEndInt (g7MatInt 13)).comp (toEndInt (g7MatInt 12)) = 0 ∧
    (toEndInt (g7MatInt 13)).comp (toEndInt (g7MatInt 13)) = 0 := by
  have h1212 : ∀ r c : Fin 8, matMulInt (g7MatInt 12) (g7MatInt 12) r c = 0 := by decide
  have h1213 : ∀ r c : Fin 8, matMulInt (g7MatInt 12) (g7MatInt 13) r c = 0 := by decide
  have h1312 : ∀ r c : Fin 8, matMulInt (g7MatInt 13) (g7MatInt 12) r c = 0 := by decide
  have h1313 : ∀ r c : Fin 8, matMulInt (g7MatInt 13) (g7MatInt 13) r c = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [toEndInt_comp]; apply octBasis_basis.ext; intro c; ext r;
      simp [toEndInt_apply_basis, h1212, h1213, h1312, h1313])

/-- Every `T ∈ Z(n₅)` is square-zero on `Im(𝕆')`: `(T|_{Im(𝕆')})² = 0`. -/
theorem centerN5_toImEnd_sq_zero {T : DerO'} (hT : T ∈ centerN5) :
    toImEnd T * toImEnd T = 0 := by
  obtain ⟨a, b, rfl⟩ := centerN5_decomp hT
  rcases g12_13_comp_zero with ⟨h1212, h1213, h1312, h1313⟩
  ext v r
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply, toImEnd_apply, toImEnd_apply,
    LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  have hApp : ∀ (A B : DerO'), (A.1.comp B.1 = 0) → A.1 (B.1 v.1) r = 0 := by
    intro A B hAB
    have h0 := congrArg (fun f : Module.End ℝ OctS => f v.1 r) hAB
    simpa [LinearMap.comp_apply] using h0
  change (a • (g7El 12).1 + b • (g7El 13).1) ((a • (g7El 12).1 + b • (g7El 13).1) v.1) r = 0
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [hApp (g7El 12) (g7El 12) h1212, hApp (g7El 12) (g7El 13) h1213,
    hApp (g7El 13) (g7El 12) h1312, hApp (g7El 13) (g7El 13) h1313]
  ring

theorem centerN5_toImEnd_isDrazinInverse {T : DerO'} (hT : T ∈ centerN5) :
    IsDrazinInverse (toImEnd T) 0 2 := by
  rw [drazin_zero_iff_power_zero, pow_two]
  exact centerN5_toImEnd_sq_zero hT

theorem centerN5_toImEnd_drazin_unique {T : DerO'} (hT : T ∈ centerN5)
    (d : Module.End ℝ imOctSubmodule) (k : ℕ)
    (hD : IsDrazinInverse (toImEnd T) d k) : d = 0 :=
  nilpotent_drazin_inverse_eq_zero (by rw [pow_two]; exact centerN5_toImEnd_sq_zero hT) hD

theorem centerN5_toImEnd_not_index_one {T : DerO'} (hT : T ∈ centerN5) (hT0 : T ≠ 0)
    (d : Module.End ℝ imOctSubmodule) : ¬ IsDrazinInverse (toImEnd T) d 1 := by
  intro hD
  have hZero := square_zero_eq_zero_of_drazin_index_one hD (centerN5_toImEnd_sq_zero hT)
  apply hT0
  apply toImEnd_injective
  exact hZero

theorem centerN5_toImEnd_fitting {T : DerO'} (hT : T ∈ centerN5) :
    drazinCore (toImEnd T) 0 = 0 ∧ drazinNilp (toImEnd T) 0 = toImEnd T := by
  have hComm := (centerN5_toImEnd_isDrazinInverse hT).comm
  have hCore : drazinCore (toImEnd T) 0 = 0 := by
    rw [drazinCore, hComm, zero_mul, mul_zero]
  have hNil : drazinNilp (toImEnd T) 0 = toImEnd T := by
    have hAdd := drazinCore_add_drazinNilp (toImEnd T) 0
    rw [hCore, zero_add] at hAdd
    exact hAdd
  exact ⟨hCore, hNil⟩

/-- Every nonzero `T ∈ Z(n₅)` has rank `2` on `Im(𝕆')`. -/
theorem centerN5_toImEnd_rank_two {T : DerO'} (hT : T ∈ centerN5) (hT0 : T ≠ 0) :
    Module.finrank ℝ (LinearMap.range (toImEnd T)) = 2 := by
  obtain ⟨a, b, rfl⟩ := centerN5_decomp hT
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hBoth
    push Not at hBoth
    apply hT0
    rw [hBoth.1, hBoth.2, zero_smul, zero_smul, add_zero]
  let w1 : imOctSubmodule := ⟨octBasis 1 + octBasis 4, by simp [octBasis]⟩
  let w2 : imOctSubmodule := ⟨octBasis 5, by simp [octBasis]⟩
  let w3 : imOctSubmodule := ⟨octBasis 2 + octBasis 7, by simp [octBasis]⟩
  let w4 : imOctSubmodule := ⟨octBasis 3 - octBasis 6, by simp [octBasis]⟩
  let u1 : imOctSubmodule := ⟨octBasis 1 - octBasis 4, by simp [octBasis]⟩
  let u2 : imOctSubmodule := ⟨octBasis 3 + octBasis 6, by simp [octBasis]⟩
  let u3 : imOctSubmodule := ⟨octBasis 2 - octBasis 7, by simp [octBasis]⟩
  have hg12_eval : ∀ c : Fin 8, (g7El 12).1 (octBasis c) =
      match c.val with
      | 1 => -octBasis 3 + octBasis 6
      | 3 => octBasis 1 + octBasis 4
      | 4 => octBasis 3 - octBasis 6
      | 6 => octBasis 1 + octBasis 4
      | _ => 0 := by
    intro c
    ext r
    change toEndInt (g7MatInt 12) (octBasis c) r = _
    rw [toEndInt_apply_basis]
    fin_cases c <;> fin_cases r <;> simp [g7MatInt, octBasis]
  have hg13_eval : ∀ c : Fin 8, (g7El 13).1 (octBasis c) =
      match c.val with
      | 1 => -octBasis 2 - octBasis 7
      | 2 => octBasis 1 + octBasis 4
      | 4 => octBasis 2 + octBasis 7
      | 7 => -octBasis 1 - octBasis 4
      | _ => 0 := by
    intro c
    ext r
    change toEndInt (g7MatInt 13) (octBasis c) r = _
    rw [toEndInt_apply_basis]
    fin_cases c <;> fin_cases r <;> simp [g7MatInt, octBasis]
  have hg12_1 : (g7El 12).1 (octBasis 1) = -octBasis 3 + octBasis 6 := hg12_eval 1
  have hg12_2 : (g7El 12).1 (octBasis 2) = 0 := hg12_eval 2
  have hg12_3 : (g7El 12).1 (octBasis 3) = octBasis 1 + octBasis 4 := hg12_eval 3
  have hg12_4 : (g7El 12).1 (octBasis 4) = octBasis 3 - octBasis 6 := hg12_eval 4
  have hg12_5 : (g7El 12).1 (octBasis 5) = 0 := hg12_eval 5
  have hg12_6 : (g7El 12).1 (octBasis 6) = octBasis 1 + octBasis 4 := hg12_eval 6
  have hg12_7 : (g7El 12).1 (octBasis 7) = 0 := hg12_eval 7
  have hg13_1 : (g7El 13).1 (octBasis 1) = -octBasis 2 - octBasis 7 := hg13_eval 1
  have hg13_2 : (g7El 13).1 (octBasis 2) = octBasis 1 + octBasis 4 := hg13_eval 2
  have hg13_3 : (g7El 13).1 (octBasis 3) = 0 := hg13_eval 3
  have hg13_4 : (g7El 13).1 (octBasis 4) = octBasis 2 + octBasis 7 := hg13_eval 4
  have hg13_5 : (g7El 13).1 (octBasis 5) = 0 := hg13_eval 5
  have hg13_6 : (g7El 13).1 (octBasis 6) = 0 := hg13_eval 6
  have hg13_7 : (g7El 13).1 (octBasis 7) = -octBasis 1 - octBasis 4 := hg13_eval 7
  have hKer_w : ∀ v ∈ ({w1, w2, w3, w4} : Finset imOctSubmodule),
      v ∈ LinearMap.ker (toImEnd (a • g7El 12 + b • g7El 13)) := by
    intro v hv
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [toImEnd_apply, ZeroMemClass.coe_zero]
    change (a • (g7El 12).1 + b • (g7El 13).1) v.1 = 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · simp only [w1, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        hg12_1, hg12_4, hg13_1, hg13_4]
      module
    · simp only [w2, LinearMap.add_apply, LinearMap.smul_apply, hg12_5, hg13_5]
      module
    · simp only [w3, LinearMap.add_apply, LinearMap.smul_apply, map_add,
        hg12_2, hg12_7, hg13_2, hg13_7]
      module
    · simp only [w4, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
        hg12_3, hg12_6, hg13_3, hg13_6]
      module
  let w5 : imOctSubmodule := b • u2 - a • u3
  have hw5Ker : w5 ∈ LinearMap.ker (toImEnd (a • g7El 12 + b • g7El 13)) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [toImEnd_apply, ZeroMemClass.coe_zero]
    change (a • (g7El 12).1 + b • (g7El 13).1) w5.1 = 0
    simp only [w5, u2, u3, Submodule.coe_sub, Submodule.coe_smul, LinearMap.add_apply,
      LinearMap.smul_apply, map_sub, map_smul, map_add,
      hg12_2, hg12_3, hg12_6, hg12_7, hg13_2, hg13_3, hg13_6, hg13_7]
    module
  let kerImVecs : Fin 5 → imOctSubmodule :=
    fun i => match i.val with
    | 0 => w1
    | 1 => w2
    | 2 => w3
    | 3 => w4
    | _ => w5
  have hKerLI : LinearIndependent ℝ kerImVecs := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc
    have hVal : c 0 • w1.1 + c 1 • w2.1 + c 2 • w3.1 + c 3 • w4.1 + c 4 • w5.1 = 0 := by
      have h0 := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero,
        Fin.sum_univ_five, kerImVecs, add_assoc] at h0
      simpa [add_assoc] using h0
    have hC0 : c 0 = 0 := by
      have hr := congrFun hVal 1
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis] at hr
      exact hr
    have hC1 : c 1 = 0 := by
      have hr := congrFun hVal 5
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis] at hr
      exact hr
    have hC2 : c 2 = 0 := by
      have hr2 := congrFun hVal 2
      have hr7 := congrFun hVal 7
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis] at hr2 hr7
      linarith
    have hC3 : c 3 = 0 := by
      have hr3 := congrFun hVal 3
      have hr6 := congrFun hVal 6
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis] at hr3 hr6
      linarith
    have hC4 : c 4 = 0 := by
      have hr2 := congrFun hVal 2
      have hr3 := congrFun hVal 3
      simp [w1, w2, w3, w4, w5, u2, u3, octBasis, hC2, hC3] at hr2 hr3
      rcases hab with ha | hb
      · exact hr2.resolve_right ha
      · exact hr3.resolve_right hb
    intro i
    fin_cases i <;> assumption
  have hKerSpanLe : Submodule.span ℝ (Set.range kerImVecs) ≤
      LinearMap.ker (toImEnd (a • g7El 12 + b • g7El 13)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hKer_w w1 (by simp)
    · exact hKer_w w2 (by simp)
    · exact hKer_w w3 (by simp)
    · exact hKer_w w4 (by simp)
    · exact hw5Ker
  have hKerLB : 5 ≤ Module.finrank ℝ (LinearMap.ker (toImEnd (a • g7El 12 + b • g7El 13))) := by
    have h1 := Submodule.finrank_mono hKerSpanLe
    rw [finrank_span_eq_card hKerLI, Fintype.card_fin] at h1
    exact h1
  let r1 : imOctSubmodule := toImEnd (a • g7El 12 + b • g7El 13) u1
  let r2_pre : imOctSubmodule := a • u2 + b • u3
  have hr2_eq : toImEnd (a • g7El 12 + b • g7El 13) r2_pre = (2 * (a ^ 2 + b ^ 2)) • w1 := by
    apply Subtype.ext
    rw [toImEnd_apply, Submodule.coe_smul]
    change (a • (g7El 12).1 + b • (g7El 13).1) r2_pre.1 = (2 * (a ^ 2 + b ^ 2)) • w1.1
    simp only [r2_pre, w1, u2, u3, Submodule.coe_add, Submodule.coe_smul,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, map_sub,
      hg12_2, hg12_3, hg12_6, hg12_7, hg13_2, hg13_3, hg13_6, hg13_7]
    ext k
    fin_cases k <;> simp [octBasis] <;> ring
  have hr1_eq : r1.1 = (-2 * a) • w4.1 + (-2 * b) • w3.1 := by
    change (a • (g7El 12).1 + b • (g7El 13).1) u1.1 = (-2 * a) • w4.1 + (-2 * b) • w3.1
    simp only [u1, w3, w4, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
      hg12_1, hg12_4, hg13_1, hg13_4]
    module
  have hPos : 2 * (a ^ 2 + b ^ 2) ≠ 0 := by
    have hsq : 0 < a ^ 2 + b ^ 2 := by
      rcases hab with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
    linarith
  have hw1Range : w1 ∈ LinearMap.range (toImEnd (a • g7El 12 + b • g7El 13)) := by
    refine ⟨(1 / (2 * (a ^ 2 + b ^ 2))) • r2_pre, ?_⟩
    rw [map_smul, hr2_eq, smul_smul, one_div_mul_cancel hPos, one_smul]
  let rangeVecs : Fin 2 → imOctSubmodule :=
    fun i => match i.val with
    | 0 => r1
    | _ => w1
  have hRangeLI : LinearIndependent ℝ rangeVecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hVal : c 0 • r1.1 + c 1 • w1.1 = 0 := by
      have h0 := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero,
        rangeVecs, Fin.sum_univ_two] using h0
    have hC1 : c 1 = 0 := by
      have hr := congrFun hVal 1
      rw [hr1_eq] at hr
      simp [w1, w3, w4, octBasis] at hr
      exact hr
    have hC0 : c 0 = 0 := by
      have hr2 := congrFun hVal 2
      have hr3 := congrFun hVal 3
      rw [hr1_eq] at hr2 hr3
      simp [w1, w3, w4, octBasis, hC1] at hr2 hr3
      rcases hab with ha | hb
      · exact hr3.resolve_right ha
      · exact hr2.resolve_right hb
    intro i
    fin_cases i <;> assumption
  have hSpanLe : Submodule.span ℝ (Set.range rangeVecs) ≤
      LinearMap.range (toImEnd (a • g7El 12 + b • g7El 13)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨u1, rfl⟩
    · exact hw1Range
  have hRangeLB : 2 ≤ Module.finrank ℝ (LinearMap.range (toImEnd (a • g7El 12 + b • g7El 13))) := by
    have h1 := Submodule.finrank_mono hSpanLe
    rw [finrank_span_eq_card hRangeLI, Fintype.card_fin] at h1
    exact h1
  have hrk := LinearMap.finrank_range_add_finrank_ker (toImEnd (a • g7El 12 + b • g7El 13))
  rw [finrank_imOctSubmodule] at hrk
  omega

/-! ### Part 7: Heisenberg `heis₃` Contrast `stab_e1_e2e4 := ker(ev_{e₁}) ∩ ker(ev_{e₂+e₄})` -/

/-- Joint stabilizer `ker(ev_{e₁}) ∩ ker(ev_{e₂+e₄}) ≅ heis₃` (3D Heisenberg algebra). -/
def stab_e1_e2e4 : LieSubalgebra ℝ DerO' :=
  stabVec (octBasis 1) ⊓ stabVec (octBasis 2 + octBasis 4)

private def e1Im7 : imOctSubmodule := ⟨octBasis 1, by simp [octBasis]⟩
private def e2e4Im7 : imOctSubmodule := ⟨octBasis 2 + octBasis 4, by simp [octBasis]⟩

private def pairConstraintsHeis (x y : imOctSubmodule) :
    (imOctSubmodule × imOctSubmodule) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![octPolar x.1 p.1.1, octPolar y.1 p.2.1,
    octPolar p.1.1 y.1 + octPolar x.1 p.2.1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [octPolar_add_right, octPolar_add_left] <;> ring
  map_smul' r p := by
    ext i
    fin_cases i <;> simp [octPolar_smul_right, octPolar_smul_left] <;> ring

private lemma evPairHeis_range_le_ker :
    LinearMap.range ((evVec e1Im7).prod (evVec e2e4Im7)) ≤
      LinearMap.ker (pairConstraintsHeis e1Im7 e2e4Im7) := by
  rintro _ ⟨D, rfl⟩
  rw [LinearMap.mem_ker]
  ext i
  fin_cases i
  · simp only [pairConstraintsHeis, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prod_apply,
      evVec_apply, Matrix.cons_val_zero, Pi.zero_apply]
    have hSkew := derO'_octPolar_skew D e1Im7.1 e1Im7.1
    rw [octPolar_symm (D.1 e1Im7.1) e1Im7.1] at hSkew
    exact add_self_eq_zero.mp hSkew
  · simp only [pairConstraintsHeis, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prod_apply,
      evVec_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
    have hSkew := derO'_octPolar_skew D e2e4Im7.1 e2e4Im7.1
    rw [octPolar_symm (D.1 e2e4Im7.1) e2e4Im7.1] at hSkew
    exact add_self_eq_zero.mp hSkew
  · simp only [pairConstraintsHeis, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prod_apply,
      evVec_apply, Matrix.cons_val, Pi.zero_apply]
    exact derO'_octPolar_skew D e1Im7.1 e2e4Im7.1

private def heisInvCoeff (m k : Fin 11) : ℤ :=
  match m.val, k.val with
  | 0, 3 => -1 | 0, 4 => -2 | 0, 8 => 1
  | 1, 5 => -1 | 1, 6 => 1
  | 2, 3 => -1
  | 3, 0 => -1 | 3, 5 => -1
  | 4, 1 => -1 | 4, 4 => 1
  | 5, 0 => -2 | 5, 2 => -2 | 5, 5 => -2 | 5, 6 => 2 | 5, 10 => 2
  | 6, 0 => -2 | 6, 5 => -2 | 6, 6 => 2 | 6, 10 => 2
  | 7, 1 => -2 | 7, 3 => 1 | 7, 4 => 4 | 7, 8 => -2 | 7, 9 => -2
  | 8, 3 => 1 | 8, 4 => 2 | 8, 7 => -2 | 8, 8 => -2
  | 9, 0 => -1 | 9, 6 => 1
  | 10, 1 => 1 | 10, 3 => -1 | 10, 4 => -1 | 10, 8 => 1
  | _, _ => 0

private def heisPairEntry (p : imOctSubmodule × imOctSubmodule) (k : Fin 11) : ℝ :=
  match k.val with
  | 0 => p.1.1 2
  | 1 => p.1.1 3
  | 2 => p.1.1 4
  | 3 => p.1.1 5
  | 4 => p.1.1 6
  | 5 => p.1.1 7
  | 6 => p.2.1 2
  | 7 => p.2.1 3
  | 8 => p.2.1 5
  | 9 => p.2.1 6
  | _ => p.2.1 7

private def coordProjHeis : (imOctSubmodule × imOctSubmodule) →ₗ[ℝ] (Fin 11 → ℝ) where
  toFun p m := ∑ k : Fin 11, (heisInvCoeff m k : ℝ) * heisPairEntry p k
  map_add' p q := by
    ext m
    have hAdd : ∀ k : Fin 11, heisPairEntry (p + q) k = heisPairEntry p k + heisPairEntry q k := by
      intro k
      fin_cases k <;> rfl
    simp_rw [hAdd, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' r p := by
    ext m
    have hSmul : ∀ k : Fin 11, heisPairEntry (r • p) k = r * heisPairEntry p k := by
      intro k
      fin_cases k <;> rfl
    simp_rw [hSmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RingHom.id_apply]
    ring

private def g7PairInt (d k : Fin 11) : ℤ :=
  match k.val with
  | 0 => g7MatInt ⟨d.val, by omega⟩ 2 1
  | 1 => g7MatInt ⟨d.val, by omega⟩ 3 1
  | 2 => g7MatInt ⟨d.val, by omega⟩ 4 1
  | 3 => g7MatInt ⟨d.val, by omega⟩ 5 1
  | 4 => g7MatInt ⟨d.val, by omega⟩ 6 1
  | 5 => g7MatInt ⟨d.val, by omega⟩ 7 1
  | 6 => g7MatInt ⟨d.val, by omega⟩ 2 2 + g7MatInt ⟨d.val, by omega⟩ 2 4
  | 7 => g7MatInt ⟨d.val, by omega⟩ 3 2 + g7MatInt ⟨d.val, by omega⟩ 3 4
  | 8 => g7MatInt ⟨d.val, by omega⟩ 5 2 + g7MatInt ⟨d.val, by omega⟩ 5 4
  | 9 => g7MatInt ⟨d.val, by omega⟩ 6 2 + g7MatInt ⟨d.val, by omega⟩ 6 4
  | _ => g7MatInt ⟨d.val, by omega⟩ 7 2 + g7MatInt ⟨d.val, by omega⟩ 7 4

private lemma coordProjHeis_witness_diag (d m : Fin 11) :
    coordProjHeis (((evVec e1Im7).prod (evVec e2e4Im7)) (g7El ⟨d.val, by omega⟩)) m =
      if m = d then (2 : ℝ) else 0 := by
  have hInt : ∀ a b : Fin 11,
      (∑ k : Fin 11, heisInvCoeff a k * g7PairInt b k) = if a = b then 2 else 0 := by
    decide
  have hEntry : ∀ k : Fin 11,
      heisPairEntry (((evVec e1Im7).prod (evVec e2e4Im7)) (g7El ⟨d.val, by omega⟩)) k =
        (g7PairInt d k : ℝ) := by
    intro k
    fin_cases k <;>
      simp [heisPairEntry, g7PairInt, LinearMap.prod_apply, Function.prod_apply,
        evVec_apply, e1Im7, e2e4Im7, g7El, toEndInt_apply_basis, map_add]
  change ∑ k : Fin 11, (heisInvCoeff m k : ℝ) *
      heisPairEntry (((evVec e1Im7).prod (evVec e2e4Im7)) (g7El ⟨d.val, by omega⟩)) k =
    if m = d then (2 : ℝ) else 0
  simp_rw [hEntry]
  have hCast := congrArg (Int.cast (R := ℝ)) (hInt m d)
  simp only [Int.cast_sum, Int.cast_mul] at hCast
  rw [hCast]
  split_ifs <;> norm_num

/-- `dim stab_e1_e2e4 = 3`, derived via `LinearMap.finrank_range_add_finrank_ker`
(`rank 11 + nullity 3 = 14`). -/
theorem finrank_stab_e1_e2e4 : Module.finrank ℝ stab_e1_e2e4 = 3 := by
  let evH := (evVec e1Im7).prod (evVec e2e4Im7)
  let e2Im7 : imOctSubmodule := ⟨octBasis 2, by simp [octBasis]⟩
  have hSurj : Function.Surjective (pairConstraintsHeis e1Im7 e2e4Im7) := fun c => by
    refine ⟨(c 0 • e1Im7 + c 2 • e2Im7, c 1 • e2Im7), ?_⟩
    ext i
    fin_cases i
    · simp [pairConstraintsHeis, e1Im7, e2Im7, octPolar_add_right, octPolar_smul_right,
        octPolar, octBasis]
    · simp [pairConstraintsHeis, e2e4Im7, e2Im7, octPolar_smul_right, octPolar, octBasis]
    · simp [pairConstraintsHeis, e1Im7, e2e4Im7, e2Im7, octPolar_add_left, octPolar_smul_left,
        octPolar_smul_right, octPolar, octBasis]
  have hRangeC : LinearMap.range (pairConstraintsHeis e1Im7 e2e4Im7) = ⊤ :=
    LinearMap.range_eq_top.mpr hSurj
  have hrkC := LinearMap.finrank_range_add_finrank_ker (pairConstraintsHeis e1Im7 e2e4Im7)
  have hDomC : Module.finrank ℝ (imOctSubmodule × imOctSubmodule) = 14 := by
    rw [Module.finrank_prod, finrank_imOctSubmodule]
  have hTopC : Module.finrank ℝ (LinearMap.range (pairConstraintsHeis e1Im7 e2e4Im7)) = 3 := by
    rw [hRangeC, finrank_top, Module.finrank_fin_fun]
  have hKerC : Module.finrank ℝ (LinearMap.ker (pairConstraintsHeis e1Im7 e2e4Im7)) = 11 := by
    omega
  have hUB : Module.finrank ℝ (LinearMap.range evH) ≤ 11 := by
    rw [← hKerC]
    exact Submodule.finrank_mono evPairHeis_range_le_ker
  have hLI : LinearIndependent ℝ (fun d : Fin 11 => coordProjHeis (evH (g7El ⟨d.val, by omega⟩))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc d0
    have hEv := congrFun hc d0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hEv
    have hEntry : ∀ d : Fin 11,
        coordProjHeis (evH (g7El ⟨d.val, by omega⟩)) d0 = if d0 = d then (2 : ℝ) else 0 := fun d =>
      coordProjHeis_witness_diag d d0
    simp_rw [hEntry] at hEv
    have hMul : c d0 * 2 = 0 := by
      rw [Finset.sum_eq_single d0] at hEv
      · simpa using hEv
      · intro d _ hd
        simp [hd.symm]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact (mul_eq_zero.mp hMul).resolve_right (by norm_num)
  have hLB : 11 ≤ Module.finrank ℝ (LinearMap.range evH) := by
    let g : Fin 11 → LinearMap.range evH :=
      fun d => ⟨evH (g7El ⟨d.val, by omega⟩), ⟨g7El ⟨d.val, by omega⟩, rfl⟩⟩
    have hLIG : LinearIndependent ℝ g :=
      LinearIndependent.of_comp (coordProjHeis.comp (LinearMap.range evH).subtype) hLI
    simpa using hLIG.fintype_card_le_finrank
  have hRank11 : Module.finrank ℝ (LinearMap.range evH) = 11 := by omega
  have hrk := LinearMap.finrank_range_add_finrank_ker evH
  rw [hRank11, finrank_derO'] at hrk
  have hKer3 : Module.finrank ℝ (LinearMap.ker evH) = 3 := by omega
  change Module.finrank ℝ stab_e1_e2e4.toSubmodule = 3
  rw [stab_e1_e2e4, show octBasis 1 = e1Im7.1 from rfl,
    show octBasis 2 + octBasis 4 = e2e4Im7.1 from rfl]
  rw [LieSubalgebra.inf_toSubmodule, stabVec_toSubmodule_eq_ker, stabVec_toSubmodule_eq_ker,
    ← LinearMap.ker_prod]
  exact hKer3

private def heisMatInt (i : Fin 3) (r c : Fin 8) : ℤ :=
  match i.val with
  | 0 => match r.val, c.val with
    | 2, 7 => 1 | 3, 6 => 1 | 4, 7 => 1 | 5, 6 => 1
    | 6, 3 => 1 | 6, 5 => -1 | 7, 2 => 1 | 7, 4 => -1 | _, _ => 0
  | 1 => match r.val, c.val with
    | 2, 6 => -1 | 3, 7 => 1 | 4, 6 => -1 | 5, 7 => 1
    | 6, 2 => -1 | 6, 4 => 1 | 7, 3 => 1 | 7, 5 => -1 | _, _ => 0
  | _ => match r.val, c.val with
    | 2, 3 => -1 | 2, 5 => 1 | 3, 2 => 1 | 3, 4 => -1
    | 4, 3 => -1 | 4, 5 => 1 | 5, 2 => 1 | 5, 4 => -1 | _, _ => 0

private lemma heisMatInt_ker_0 : ∀ i j k : Fin 8, leibnizFast7 (heisMatInt 0) i j k = 0 := by decide
private lemma heisMatInt_ker_1 : ∀ i j k : Fin 8, leibnizFast7 (heisMatInt 1) i j k = 0 := by decide
private lemma heisMatInt_ker_2 : ∀ i j k : Fin 8, leibnizFast7 (heisMatInt 2) i j k = 0 := by decide

private lemma heisMatInt_ker (i : Fin 3) :
    ∀ a b c : Fin 8, leibnizFast7 (heisMatInt i) a b c = 0 := by
  fin_cases i
  · exact heisMatInt_ker_0
  · exact heisMatInt_ker_1
  · exact heisMatInt_ker_2

private def heisDerEl (i : Fin 3) : DerO' :=
  ⟨toEndInt (heisMatInt i), toEndInt_mem_derO' (heisMatInt i) (heisMatInt_ker i)⟩

private lemma heisDerEl_mem_stab (i : Fin 3) : heisDerEl i ∈ stab_e1_e2e4 := by
  refine ⟨?_, ?_⟩
  · change heisDerEl i ∈ stabVec (octBasis 1)
    rw [mem_stabVec_iff]
    ext r
    change toEndInt (heisMatInt i) (octBasis 1) r = 0
    rw [toEndInt_apply_basis]
    have h0 : ∀ a : Fin 3, ∀ k : Fin 8, heisMatInt a k 1 = 0 := by decide
    simp [h0 i r]
  · change heisDerEl i ∈ stabVec (octBasis 2 + octBasis 4)
    rw [mem_stabVec_iff]
    ext r
    rw [map_add]
    change toEndInt (heisMatInt i) (octBasis 2) r + toEndInt (heisMatInt i) (octBasis 4) r = 0
    rw [toEndInt_apply_basis, toEndInt_apply_basis]
    have h0 : ∀ a : Fin 3, ∀ k : Fin 8, heisMatInt a k 2 + heisMatInt a k 4 = 0 := by decide
    have := congrArg (Int.cast (R := ℝ)) (h0 i r)
    simpa using this

private def heisStabEl (i : Fin 3) : stab_e1_e2e4 :=
  ⟨heisDerEl i, heisDerEl_mem_stab i⟩

private def heisCoordRC (i : Fin 3) : Fin 8 × Fin 8 :=
  match i.val with
  | 0 => (7, 2)
  | 1 => (6, 4)
  | _ => (3, 2)

private lemma heisStabEl_linearIndependent : LinearIndependent ℝ heisStabEl := by
  have hDiag : ∀ a b : Fin 3,
      heisMatInt a (heisCoordRC b).1 (heisCoordRC b).2 = if a = b then 1 else 0 := by
    decide
  rw [Fintype.linearIndependent_iff]
  intro c hc i0
  have hEv := congrArg (fun S : stab_e1_e2e4 =>
    (DerO'.incl.toLinearMap (stab_e1_e2e4.incl.toLinearMap S))
      (octBasis (heisCoordRC i0).2) (heisCoordRC i0).1) hc
  simp only [map_sum, map_smul, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ZeroMemClass.coe_zero, LinearMap.zero_apply, Pi.zero_apply] at hEv
  have hEntry : ∀ a : Fin 3,
      (heisStabEl a).1.1 (octBasis (heisCoordRC i0).2) (heisCoordRC i0).1 =
        if a = i0 then (1 : ℝ) else 0 := fun a => by
    change toEndInt (heisMatInt a) (octBasis (heisCoordRC i0).2) (heisCoordRC i0).1 =
      if a = i0 then (1 : ℝ) else 0
    rw [toEndInt_apply_basis]
    have hCast := congrArg (Int.cast (R := ℝ)) (hDiag a i0)
    rw [hCast]
    split_ifs <;> simp
  simp_rw [hEntry] at hEv
  simpa using hEv

/-- Heisenberg basis `(X, Y, Z)` of `stab_e1_e2e4` with `⁅X, Y⁆ = (-2 : ℝ) • Z` and central `Z`. -/
def heisBasis : Module.Basis (Fin 3) ℝ stab_e1_e2e4 :=
  Module.Basis.mk heisStabEl_linearIndependent
    (by
      rw [top_le_iff]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card heisStabEl_linearIndependent, Fintype.card_fin,
        finrank_stab_e1_e2e4])

@[simp]
theorem heisBasis_apply (i : Fin 3) : heisBasis i = heisStabEl i := by
  dsimp [heisBasis]
  rw [Module.Basis.mk_apply]

theorem heis_bracket_X_Y :
    ⁅heisBasis 0, heisBasis 1⁆ = (-2 : ℝ) • heisBasis 2 := by
  have hInt : ∀ r c : Fin 8, matCommInt (heisMatInt 0) (heisMatInt 1) r c = -2 * heisMatInt 2 r c := by
    decide
  apply Subtype.ext
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, SetLike.val_smul, LieSubalgebra.coe_bracket]
  simp only [heisBasis_apply, heisStabEl, heisDerEl]
  change ⁅toEndInt (heisMatInt 0), toEndInt (heisMatInt 1)⁆ = (-2 : ℝ) • toEndInt (heisMatInt 2)
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp only [octBasis_basis_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    toEndInt_apply_basis, hInt r c, Int.cast_mul]
  norm_num

theorem heis_bracket_X_Z : ⁅heisBasis 0, heisBasis 2⁆ = 0 := by
  have hInt : ∀ r c : Fin 8, matCommInt (heisMatInt 0) (heisMatInt 2) r c = 0 := by decide
  apply Subtype.ext
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  simp only [heisBasis_apply, heisStabEl, heisDerEl]
  change ⁅toEndInt (heisMatInt 0), toEndInt (heisMatInt 2)⁆ = 0
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp [toEndInt_apply_basis, hInt r c]

theorem heis_bracket_Y_Z : ⁅heisBasis 1, heisBasis 2⁆ = 0 := by
  have hInt : ∀ r c : Fin 8, matCommInt (heisMatInt 1) (heisMatInt 2) r c = 0 := by decide
  apply Subtype.ext
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]
  simp only [heisBasis_apply, heisStabEl, heisDerEl]
  change ⁅toEndInt (heisMatInt 1), toEndInt (heisMatInt 2)⁆ = 0
  rw [toEndInt_bracket]
  apply octBasis_basis.ext
  intro c
  ext r
  simp [toEndInt_apply_basis, hInt r c]

private lemma heis_elem_decomp (A : stab_e1_e2e4) :
    A = heisBasis.repr A 0 • heisBasis 0 +
      heisBasis.repr A 1 • heisBasis 1 +
      heisBasis.repr A 2 • heisBasis 2 := by
  simpa [Fin.sum_univ_three, add_assoc] using (heisBasis.sum_repr A).symm

theorem stab_e1_e2e4_nonabelian :
    ∃ A B : stab_e1_e2e4, ⁅A, B⁆ ≠ 0 := by
  refine ⟨heisBasis 0, heisBasis 1, ?_⟩
  rw [heis_bracket_X_Y]
  intro h0
  have hZ : heisBasis 2 = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
  have h1 : (1 : ℝ) = 0 := by
    have hc := congrArg (fun x => heisBasis.repr x 2) hZ
    rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.zero_apply] at hc
    exact hc
  norm_num at h1

theorem stab_e1_e2e4_two_step_nilpotent (A B C : stab_e1_e2e4) :
    ⁅A, ⁅B, C⁆⁆ = 0 := by
  have h10 : ⁅heisBasis 1, heisBasis 0⁆ = (2 : ℝ) • heisBasis 2 := by
    rw [← lie_skew, heis_bracket_X_Y, ← neg_smul]
    norm_num
  have h20 : ⁅heisBasis 2, heisBasis 0⁆ = 0 := by
    rw [← lie_skew, heis_bracket_X_Z, neg_zero]
  have h21 : ⁅heisBasis 2, heisBasis 1⁆ = 0 := by
    rw [← lie_skew, heis_bracket_Y_Z, neg_zero]
  have hBC_span : ∃ r : ℝ, ⁅B, C⁆ = r • heisBasis 2 := by
    rw [heis_elem_decomp B, heis_elem_decomp C]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, heis_bracket_X_Y,
      heis_bracket_X_Z, heis_bracket_Y_Z, h10, h20, h21, smul_zero, add_zero, zero_add]
    refine ⟨heisBasis.repr B 0 * heisBasis.repr C 1 * (-2) +
        heisBasis.repr B 1 * heisBasis.repr C 0 * 2, ?_⟩
    module
  rcases hBC_span with ⟨r, hr⟩
  rw [hr, lie_smul, heis_elem_decomp A]
  simp only [add_lie, smul_lie, heis_bracket_X_Z, heis_bracket_Y_Z, lie_self, smul_zero, add_zero]

theorem finrank_center_stab_e1_e2e4 :
    Module.finrank ℝ (LieAlgebra.center ℝ stab_e1_e2e4) = 1 := by
  have hEq : (LieAlgebra.center ℝ stab_e1_e2e4 : Submodule ℝ stab_e1_e2e4) =
      (ℝ ∙ heisBasis 2) := by
    ext A
    simp only [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule,
      Submodule.mem_span_singleton]
    have h10 : ⁅heisBasis 1, heisBasis 0⁆ = (2 : ℝ) • heisBasis 2 := by
      rw [← lie_skew, heis_bracket_X_Y, ← neg_smul]
      norm_num
    have h20 : ⁅heisBasis 2, heisBasis 0⁆ = 0 := by
      rw [← lie_skew, heis_bracket_X_Z, neg_zero]
    have h21 : ⁅heisBasis 2, heisBasis 1⁆ = 0 := by
      rw [← lie_skew, heis_bracket_Y_Z, neg_zero]
    constructor
    · intro hCenter
      have h0 : ⁅heisBasis 0, A⁆ = 0 := hCenter (heisBasis 0)
      have h1 : ⁅heisBasis 1, A⁆ = 0 := hCenter (heisBasis 1)
      rw [heis_elem_decomp A] at h0 h1
      simp only [lie_add, lie_smul, lie_self, heis_bracket_X_Y, heis_bracket_X_Z,
        heis_bracket_Y_Z, h10, smul_zero, add_zero, zero_add] at h0 h1
      have hA1 : heisBasis.repr A 1 = 0 := by
        have hc := congrArg (fun x => heisBasis.repr x 2) h0
        simp only [map_smul, Module.Basis.repr_self, smul_eq_mul, map_zero, Finsupp.coe_smul,
          Pi.smul_apply, Finsupp.single_apply] at hc
        norm_num at hc
        exact hc
      have hA0 : heisBasis.repr A 0 = 0 := by
        have hc := congrArg (fun x => heisBasis.repr x 2) h1
        simp only [map_smul, Module.Basis.repr_self, smul_eq_mul, map_zero, Finsupp.coe_smul,
          Pi.smul_apply, Finsupp.single_apply] at hc
        norm_num at hc
        exact hc
      refine ⟨heisBasis.repr A 2, ?_⟩
      conv_rhs => rw [heis_elem_decomp A, hA0, hA1, zero_smul, zero_smul, zero_add, zero_add]
    · rintro ⟨r, rfl⟩ B
      rw [heis_elem_decomp B, lie_smul]
      simp only [add_lie, smul_lie, heis_bracket_X_Z, heis_bracket_Y_Z, lie_self, smul_zero,
        add_zero]
  change Module.finrank ℝ (LieAlgebra.center ℝ stab_e1_e2e4 : Submodule ℝ stab_e1_e2e4) = 1
  rw [hEq, finrank_span_singleton (heisBasis.ne_zero 2)]

theorem killingForm_stab_e1_e2e4_eq_zero (A B : stab_e1_e2e4) :
    killingForm ℝ stab_e1_e2e4 A B = 0 := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ heisBasis]
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
    stab_e1_e2e4_two_step_nilpotent A B (heisBasis i), map_zero, Finsupp.zero_apply]

end InfoGeometry.Lie.SplitOctonionCDWignerE2
