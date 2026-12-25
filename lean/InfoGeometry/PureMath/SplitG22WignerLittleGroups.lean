/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
  InfoGeometry/PureMath/SplitG22WignerLittleGroups.lean

  Explicit Lean 4 formalization of the three 3-dimensional Lie subalgebras
  so(3), so(2,1), and e(2) = so(2) ⋉ ℝ² realized directly as 7x7 integer
  derivations inside Der(O') (the 14-dimensional split exceptional Lie algebra
  g_{2(2)} acting on the imaginary split octonions Im(O')):

  - Split octonion Cayley-Dickson multiplication over ℤ and 8-square composition law
  - Exact Leibniz derivation predicate `IsSplitOctDer` on `Matrix (Fin 7) (Fin 7) ℤ`
  - `so3Gen`  : pointwise stabilizer of (e₁, e₂, e₃), Killing = diag(-8, -8, -8)
  - `so21Gen` : pointwise stabilizer of (e₁, e₄, e₅), Killing = diag(-8,  8,  8)
  - `euc2Gen` : short-root parabolic subalgebra with J = so21Gen 0 and strictly
                abelian index-2 nilpotent generators T₁, T₂ (T₁² = T₂² = 0),
                Killing = diag(-2, 0, 0)
  - Linear independence over ℚ and explicit non-commutativity witnesses

  Zero sorry, zero custom axioms, zero physics prose.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace InfoGeometry.PureMath.SplitG22WignerLittleGroups

open scoped Matrix

/-- Quaternion product on 4-tuples over `ℤ`. -/
def quatMul (a0 a1 a2 a3 b0 b1 b2 b3 : ℤ) : Fin 4 → ℤ
  | 0 => a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3
  | 1 => a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2
  | 2 => a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1
  | 3 => a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0

/-- Split-octonion Cayley-Dickson product `(a, b)(c, d) = (a c + d̄ b, d a + b c̄)`. -/
def splitOctMul (x y : Fin 8 → ℤ) : Fin 8 → ℤ :=
  let ac  := quatMul (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)
  let dbb := quatMul (y 4) (-y 5) (-y 6) (-y 7) (x 4) (x 5) (x 6) (x 7)
  let da  := quatMul (y 4) (y 5) (y 6) (y 7) (x 0) (x 1) (x 2) (x 3)
  let bcb := quatMul (x 4) (x 5) (x 6) (x 7) (y 0) (-y 1) (-y 2) (-y 3)
  fun
    | 0 => ac 0 + dbb 0
    | 1 => ac 1 + dbb 1
    | 2 => ac 2 + dbb 2
    | 3 => ac 3 + dbb 3
    | 4 => da 0 + bcb 0
    | 5 => da 1 + bcb 1
    | 6 => da 2 + bcb 2
    | 7 => da 3 + bcb 3

/-- Split quadratic norm `N(x) = x₀²+x₁²+x₂²+x₃² - (x₄²+x₅²+x₆²+x₇²)` of signature `(4,4)`. -/
def splitOctNorm (x : Fin 8 → ℤ) : ℤ :=
  (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 - (x 4)^2 - (x 5)^2 - (x 6)^2 - (x 7)^2

/-- Universal split 8-square composition law `N(x · y) = N(x) · N(y)`. -/
theorem split_oct_norm_mul (x y : Fin 8 → ℤ) :
    splitOctNorm (splitOctMul x y) = splitOctNorm x * splitOctNorm y := by
  dsimp [splitOctNorm, splitOctMul, quatMul]
  ring

/-- Standard basis vector `e_i` of the split octonions. -/
def octBasis (i : Fin 8) : Fin 8 → ℤ := fun k => if k = i then 1 else 0

/-- Integer 7x7 matrix acting on imaginary split octonions. -/
abbrev Mat7 : Type := Matrix (Fin 7) (Fin 7) ℤ

/-- Integer 3x3 matrix for adjoint / Killing computations. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℤ

private lemma mat7_eq_of_fin49 {A B : Matrix (Fin 7) (Fin 7) ℤ}
    (h : ∀ k : Fin 49,
      A ⟨k.val / 7, by omega⟩ ⟨k.val % 7, by omega⟩ =
      B ⟨k.val / 7, by omega⟩ ⟨k.val % 7, by omega⟩) : A = B := by
  ext r c
  have h1 := h ⟨r.val * 7 + c.val, by omega⟩
  have hr : (r.val * 7 + c.val) / 7 = r.val := by omega
  have hc : (r.val * 7 + c.val) % 7 = c.val := by omega
  simpa [Fin.ext_iff, hr, hc] using h1

private lemma mat3_eq_of_fin9 {A B : Matrix (Fin 3) (Fin 3) ℤ}
    (h : ∀ k : Fin 9,
      A ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩ =
      B ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩) : A = B := by
  ext r c
  have h1 := h ⟨r.val * 3 + c.val, by omega⟩
  have hr : (r.val * 3 + c.val) / 3 = r.val := by omega
  have hc : (r.val * 3 + c.val) % 3 = c.val := by omega
  simpa [Fin.ext_iff, hr, hc] using h1

/-- Matrix commutator `[A, B] = A B - B A`. -/
def matComm (A B : Mat7) : Mat7 := A * B - B * A

/-- Action of a 7x7 operator `D` on `O'`, extended by `D(e₀) = 0`. -/
def applyDer7 (D : Mat7) (x : Fin 8 → ℤ) : Fin 8 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨r + 1, hr⟩ => ∑ c : Fin 7, D ⟨r, by omega⟩ c * x c.succ

/-- Exact Leibniz derivation predicate on all 49 pairs of imaginary basis units. -/
def isSplitOctDer (D : Mat7) : Prop :=
  ∀ (i j : Fin 7) (m : Fin 8),
    applyDer7 D (splitOctMul (octBasis i.succ) (octBasis j.succ)) m =
      splitOctMul (applyDer7 D (octBasis i.succ)) (octBasis j.succ) m +
      splitOctMul (octBasis i.succ) (applyDer7 D (octBasis j.succ)) m

instance instDecidableIsSplitOctDer (D : Mat7) : Decidable (isSplitOctDer D) := by
  unfold isSplitOctDer
  infer_instance

/-- Compact `so(3)` derivation basis (pointwise stabilizer of `e₁, e₂, e₃`). -/
def so3Gen : Fin 3 → Mat7
  | ⟨0, _⟩ => !![
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0;
      0, 0, 0, -1, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 0, -1, 0]
  | ⟨1, _⟩ => !![
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, -1;
      0, 0, 0, -1, 0, 0, 0;
      0, 0, 0, 0, 1, 0, 0]
  | ⟨2, _⟩ => !![
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, -1, 0, 0;
      0, 0, 0, -1, 0, 0, 0]

/-- Split `so(2,1) ≅ sl(2,ℝ)` derivation basis (pointwise stabilizer of `e₁, e₄, e₅`). -/
def so21Gen : Fin 3 → Mat7
  | ⟨0, _⟩ => !![
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0;
      0, -1, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 0, -1, 0]
  | ⟨1, _⟩ => !![
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, -1;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0;
      0, 0, -1, 0, 0, 0, 0]
  | ⟨2, _⟩ => !![
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 1;
      0, 0, 0, 0, 0, 1, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 0, 0, 0, 0, 0;
      0, 0, 1, 0, 0, 0, 0;
      0, 1, 0, 0, 0, 0, 0]

/-- Euclidean `e(2) = so(2) ⋉ ℝ²` derivation basis inside the short-root parabolic of `Der(O')`. -/
def euc2Gen : Fin 3 → Mat7
  | ⟨0, _⟩ => so21Gen 0
  | ⟨1, _⟩ => !![
      0, 1, 1, 0, 0, -1, 1;
      -1, 0, 0, -1, 0, 0, 0;
      -1, 0, 0, -1, 0, 0, 0;
      0, -1, -1, 0, 0, 1, -1;
      0, 0, 0, 0, 0, 0, 0;
      -1, 0, 0, -1, 0, 0, 0;
      1, 0, 0, 1, 0, 0, 0]
  | ⟨2, _⟩ => !![
      0, 1, -1, 0, 0, 1, 1;
      -1, 0, 0, -1, 0, 0, 0;
      1, 0, 0, 1, 0, 0, 0;
      0, -1, 1, 0, 0, -1, -1;
      0, 0, 0, 0, 0, 0, 0;
      1, 0, 0, 1, 0, 0, 0;
      1, 0, 0, 1, 0, 0, 0]

/-- All three `so3Gen` matrices satisfy the split-octonion Leibniz rule. -/
theorem so3_are_derivations (a : Fin 3) : isSplitOctDer (so3Gen a) := by
  revert a; decide

/-- All three `so21Gen` matrices satisfy the split-octonion Leibniz rule. -/
theorem so21_are_derivations (a : Fin 3) : isSplitOctDer (so21Gen a) := by
  revert a; decide

/-- All three `euc2Gen` matrices satisfy the split-octonion Leibniz rule. -/
theorem euc2_are_derivations (a : Fin 3) : isSplitOctDer (euc2Gen a) := by
  revert a; decide

/-- `euc2` shares its compact rotation generator `J` directly with `so(2,1)`. -/
theorem euc2_rotation_shared_with_so21 : euc2Gen 0 = so21Gen 0 := rfl

/-- Explicit non-commutativity witness in `Mat7`. -/
theorem so3_noncomm : so3Gen 0 * so3Gen 1 ≠ so3Gen 1 * so3Gen 0 := by
  intro h
  have h36 := congrArg (fun M : Mat7 => M 3 6) h
  revert h36
  decide

theorem mat7_noncomm : ∃ A B : Matrix (Fin 7) (Fin 7) ℤ, A * B ≠ B * A :=
  ⟨so3Gen 0, so3Gen 1, so3_noncomm⟩

/-- Every `so3Gen` annihilates `e₁, e₂, e₃` (pointwise stabilizer of the compact quaternion slice). -/
theorem so3_stabilizes_h_slice (a : Fin 3) (r : Fin 7) :
    so3Gen a r 0 = 0 ∧ so3Gen a r 1 = 0 ∧ so3Gen a r 2 = 0 := by
  revert a r; decide

/-- Every `so21Gen` annihilates `e₁, e₄, e₅` (pointwise stabilizer of the split-quaternion slice). -/
theorem so21_stabilizes_hprime_slice (a : Fin 3) (r : Fin 7) :
    so21Gen a r 0 = 0 ∧ so21Gen a r 3 = 0 ∧ so21Gen a r 4 = 0 := by
  revert a r; decide

/-- Exact Lie bracket relations for compact `so(3)`. -/
theorem so3_brackets :
    matComm (so3Gen 0) (so3Gen 1) = (-2 : ℤ) • so3Gen 2 ∧
    matComm (so3Gen 0) (so3Gen 2) = (2 : ℤ) • so3Gen 1 ∧
    matComm (so3Gen 1) (so3Gen 2) = (-2 : ℤ) • so3Gen 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (apply mat7_eq_of_fin49; decide)

/-- Exact Lie bracket relations for split `so(2,1) ≅ sl(2,ℝ)`. -/
theorem so21_brackets :
    matComm (so21Gen 0) (so21Gen 1) = (-2 : ℤ) • so21Gen 2 ∧
    matComm (so21Gen 0) (so21Gen 2) = (2 : ℤ) • so21Gen 1 ∧
    matComm (so21Gen 1) (so21Gen 2) = (2 : ℤ) • so21Gen 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (apply mat7_eq_of_fin49; decide)

/-- Exact Lie bracket relations for Euclidean `e(2) = so(2) ⋉ ℝ²`. -/
theorem euc2_brackets :
    matComm (euc2Gen 0) (euc2Gen 1) = euc2Gen 2 ∧
    matComm (euc2Gen 0) (euc2Gen 2) = -euc2Gen 1 ∧
    matComm (euc2Gen 1) (euc2Gen 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> (apply mat7_eq_of_fin49; decide)

/-- Both abelian translation generators of `e(2)` are nonzero and index-2 nilpotent (`T² = 0`). -/
theorem euc2_translations_nilpotent_index_two :
    euc2Gen 1 * euc2Gen 1 = 0 ∧
    euc2Gen 2 * euc2Gen 2 = 0 ∧
    euc2Gen 1 ≠ 0 ∧
    euc2Gen 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mat7_eq_of_fin49; decide
  · apply mat7_eq_of_fin49; decide
  · intro h; have h01 := congrArg (fun M : Mat7 => M 0 1) h; revert h01; decide
  · intro h; have h01 := congrArg (fun M : Mat7 => M 0 1) h; revert h01; decide

/-- The two explicit translation endomorphisms annihilate each other's image,
not merely commute. This is stronger than the abstract abelian-ideal relation. -/
theorem euc2_translation_products_zero :
    euc2Gen 1 * euc2Gen 2 = 0 ∧ euc2Gen 2 * euc2Gen 1 = 0 := by
  refine ⟨?_, ?_⟩ <;> apply mat7_eq_of_fin49 <;> decide

/-- The explicit `e(2)` triple fixes the rational null vector `e₁ − e₄`
in the split-octonion imaginary carrier. -/
theorem euc2_fixes_null_reference (a : Fin 3) (r : Fin 8) :
    applyDer7 (euc2Gen a) (octBasis 1 - octBasis 4) r = 0 := by
  revert a r; decide

/-- The reference vector fixed by `e(2)` is null for the `(4,4)` split norm. -/
theorem euc2_null_reference_norm :
    splitOctNorm (octBasis 1 - octBasis 4) = 0 := by
  decide

/-- Adjoint matrices `(ad_a)_{c, b} = f_{ab}^c` for `so(3)`, verified from `so3_brackets`. -/
def so3Ad : Fin 3 → Mat3
  | ⟨0, _⟩ => !![0, 0, 0; 0, 0, 2; 0, -2, 0]
  | ⟨1, _⟩ => !![0, 0, -2; 0, 0, 0; 2, 0, 0]
  | ⟨2, _⟩ => !![0, 2, 0; -2, 0, 0; 0, 0, 0]

/-- Adjoint matrices for `so(2,1)`, verified from `so21_brackets`. -/
def so21Ad : Fin 3 → Mat3
  | ⟨0, _⟩ => !![0, 0, 0; 0, 0, 2; 0, -2, 0]
  | ⟨1, _⟩ => !![0, 0, 2; 0, 0, 0; 2, 0, 0]
  | ⟨2, _⟩ => !![0, -2, 0; -2, 0, 0; 0, 0, 0]

/-- Adjoint matrices for `e(2)`, verified from `euc2_brackets`. -/
def euc2Ad : Fin 3 → Mat3
  | ⟨0, _⟩ => !![0, 0, 0; 0, 0, -1; 0, 1, 0]
  | ⟨1, _⟩ => !![0, 0, 0; 0, 0, 0; -1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0; 1, 0, 0; 0, 0, 0]

/-- Explicit non-commutativity witness for the `3×3` adjoint carrier `Mat3`. -/
theorem so3_ad_noncomm : so3Ad 0 * so3Ad 1 ≠ so3Ad 1 * so3Ad 0 := by
  intro h
  have h10 := congrArg (fun M : Mat3 => M 1 0) h
  revert h10
  decide

theorem mat3_noncomm : ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, A * B ≠ B * A :=
  ⟨so3Ad 0, so3Ad 1, so3_ad_noncomm⟩

/-- Consistency check: every `ad` matrix column reproduces the exact matrix commutator. -/
theorem so3_ad_matches_comm (a b : Fin 3) :
    matComm (so3Gen a) (so3Gen b) = ∑ c : Fin 3, so3Ad a c b • so3Gen c := by
  apply mat7_eq_of_fin49
  revert a b
  decide

theorem so21_ad_matches_comm (a b : Fin 3) :
    matComm (so21Gen a) (so21Gen b) = ∑ c : Fin 3, so21Ad a c b • so21Gen c := by
  apply mat7_eq_of_fin49
  revert a b
  decide

theorem euc2_ad_matches_comm (a b : Fin 3) :
    matComm (euc2Gen a) (euc2Gen b) = ∑ c : Fin 3, euc2Ad a c b • euc2Gen c := by
  apply mat7_eq_of_fin49
  revert a b
  decide

/-- Killing matrix `K_{ab} = Tr(ad_a * ad_b)` computed from an adjoint family. -/
def killingMat (ad : Fin 3 → Mat3) : Mat3 :=
  Matrix.of fun a b => Matrix.trace (ad a * ad b)

/-- Killing signature `(0, 3, 0)`: compact negative-definite `so(3)`. -/
theorem so3_killing_eq : killingMat so3Ad = Matrix.diagonal ![-8, -8, -8] := by
  apply mat3_eq_of_fin9; decide

/-- Killing signature `(2, 1, 0)`: non-compact simple `so(2,1) ≅ sl(2,ℝ)`. -/
theorem so21_killing_eq : killingMat so21Ad = Matrix.diagonal ![-8, 8, 8] := by
  apply mat3_eq_of_fin9; decide

/-- Killing signature `(0, 1, 2)`: degenerate Euclidean `e(2) = so(2) ⋉ ℝ²`. -/
theorem euc2_killing_eq : killingMat euc2Ad = Matrix.diagonal ![-2, 0, 0] := by
  apply mat3_eq_of_fin9; decide

/-- Cast a `Mat7` to `ℚ` entries for rational linear-independence proofs. -/
def toMat7Q (M : Mat7) : Matrix (Fin 7) (Fin 7) ℚ := M.map (Int.cast : ℤ → ℚ)

/-- Linear independence of the three `so(3)` derivation matrices over `ℚ`. -/
theorem so3_linear_independent_q :
    ∀ c : Fin 3 → ℚ, (∑ a : Fin 3, c a • toMat7Q (so3Gen a)) = 0 → ∀ a : Fin 3, c a = 0 := by
  intro c hc
  have h34 := congrArg (fun M => M 3 4) hc
  have h35 := congrArg (fun M => M 3 5) hc
  have h36 := congrArg (fun M => M 3 6) hc
  simp [Fin.sum_univ_three, toMat7Q, so3Gen] at h34 h35 h36
  intro a; fin_cases a <;> assumption

/-- Linear independence of the three `so(2,1)` derivation matrices over `ℚ`. -/
theorem so21_linear_independent_q :
    ∀ c : Fin 3 → ℚ, (∑ a : Fin 3, c a • toMat7Q (so21Gen a)) = 0 → ∀ a : Fin 3, c a = 0 := by
  intro c hc
  have h12 := congrArg (fun M => M 1 2) hc
  have h15 := congrArg (fun M => M 1 5) hc
  have h16 := congrArg (fun M => M 1 6) hc
  simp [Fin.sum_univ_three, toMat7Q, so21Gen] at h12 h15 h16
  intro a; fin_cases a <;> assumption

/-- Linear independence of the three `e(2)` derivation matrices over `ℚ`. -/
theorem euc2_linear_independent_q :
    ∀ c : Fin 3 → ℚ, (∑ a : Fin 3, c a • toMat7Q (euc2Gen a)) = 0 → ∀ a : Fin 3, c a = 0 := by
  intro c hc
  have h12 := congrArg (fun M => M 1 2) hc
  have h01 := congrArg (fun M => M 0 1) hc
  have h02 := congrArg (fun M => M 0 2) hc
  simp [Fin.sum_univ_three, toMat7Q, euc2Gen, so21Gen] at h12 h01 h02
  intro a; fin_cases a <;> (dsimp; linarith)

#print axioms split_oct_norm_mul
#print axioms so3_are_derivations
#print axioms so21_are_derivations
#print axioms euc2_are_derivations
#print axioms euc2_rotation_shared_with_so21
#print axioms mat7_noncomm
#print axioms mat3_noncomm
#print axioms so3_noncomm
#print axioms so3_stabilizes_h_slice
#print axioms so21_stabilizes_hprime_slice
#print axioms so3_brackets
#print axioms so21_brackets
#print axioms euc2_brackets
#print axioms euc2_translations_nilpotent_index_two
#print axioms so3_ad_noncomm
#print axioms so3_ad_matches_comm
#print axioms so21_ad_matches_comm
#print axioms euc2_ad_matches_comm
#print axioms so3_killing_eq
#print axioms so21_killing_eq
#print axioms euc2_killing_eq
#print axioms so3_linear_independent_q
#print axioms so21_linear_independent_q
#print axioms euc2_linear_independent_q

end InfoGeometry.PureMath.SplitG22WignerLittleGroups
