/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
import InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Orthogonal.O55CartanClassification

/-!
# Witt 3-Grading, Para-Kähler Levi Chains, Clifford Bivectors, and Cartan `k ⊕ p` of `so(5,5)`

This module establishes three connected algebraic structures for the split orthogonal Lie algebra
$\mathfrak{so}(5,5)$ and group $\mathrm{O}(5,5)$ without duplicating any repository owner:

1. **Clifford–Matrix Bridge and Bivector Soldering:**
   Identifies `InfoGeometry.Clifford.Cl55` with `InfoGeometry.Algebra.ClPQ 5 5` and hence with
   `Matrix (Fin 32) (Fin 32) ℝ` (`cl55EquivMat32Bridge`), then constructs the injective Lie algebra
   homomorphism `so55ToCl55BivectorLieHom : so55KreinLieSubalgebra →ₗ⁅ℝ⁆ Cl55` (and into
   `Matrix (Fin 32) (Fin 32) ℝ`) satisfying `[bivector55 X, ι55 v] = ι55 (X *ᵥ v)`.
2. **Witt / Para-Kähler 3-Grading and Levi Chains:**
   On `so55Witt55Lie`, constructs the 3-grading `g₀ ⊕ g₊ ⊕ g₋` (`25 + 10 + 10 = 45`), proves
   the grading bracket laws, lifts `SL(5, ℝ) →* SO⁰(5,5)` via `gl5ParaKahlerLeviHom`, and embeds
   `gl(4, ℝ)`, `sl(3, ℝ) × sl(2, ℝ) × ℝ`, `su(3) × su(2) × u(1) ≤ sl(5, ℂ)`, `so(3,1)`, and
   `so(3,2)` inside `wittGrade0Subalgebra` (and `O(3,1), O(3,2) →* O(5,5)`).
3. **Cartan Decomposition `so(5,5) = k ⊕ p` and Compact Subalgebras:**
   Realizes `compactKSubalgebra ≃ₗ⁅ℝ⁆ so(5) × so(5)` (`finrank = 20`), `noncompactPSubmodule`
   (`finrank = 25`), `IsCompl`, `[k, k] ⊆ k`, `[k, p] ⊆ p`, `[p, p] ⊆ k`, group/Lie inclusions of
   `SO(4) × SO(4)` and `SO(3) × SO(3)` into `K_SO5xSO5` / `compactKSubalgebra`, and the Clifford
   bivector split into spacelike (`eᵢ eⱼ`), timelike (`fᵢ fⱼ`), and mixed (`eᵢ fⱼ`) sectors.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras

open Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Canonical
open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Orthogonal.O55CartanClassification
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section RealScalarHelpers

private theorem real_mul3_cyc (a b c : ℝ) : (a * b) * c = (c * a) * b := by ring

private theorem real_mul3_neg_swap (a b c : ℝ) : a * (-(b * c)) = -(a * b * c) := by ring

private theorem real_krein_swap (a b c : ℝ) : (a * b) * (c * a) = (c * b) * (a * a) := by ring

private theorem real_krein_sq_cancel (x s : ℝ) (hs : s * s = 1) : (x * s) * (2 * s) = 2 * x := by
  calc (x * s) * (2 * s) = 2 * (x * (s * s)) := by ring
    _ = 2 * x := by rw [hs, mul_one]

private theorem real_krein_skew_cancel (x y s1 s2 : ℝ) (hs : s1 * x = -(y * s2))
    (hs2 : s2 * s2 = 1) : (x * s2) * (2 * s1) = -(2 * y) := by
  calc (x * s2) * (2 * s1) = 2 * ((s1 * x) * s2) := by ring
    _ = 2 * ((-(y * s2)) * s2) := by rw [hs]
    _ = -(2 * (y * (s2 * s2))) := by ring
    _ = -(2 * y) := by rw [hs2, mul_one]

private theorem mem_sl_iff {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    A ∈ LieAlgebra.SpecialLinear.sl (Fin n) R ↔ Matrix.trace A = 0 :=
  Iff.rfl

private theorem fin5_sum_two_single (a b : Fin 5) (hab : a ≠ b) :
    (∑ x : Fin 5, ((if x = a then (1 : ℝ) else 0) + if x = b then 1 else 0) ^ 2) = 2 := by
  have hx : ∀ x : Fin 5,
      ((if x = a then (1 : ℝ) else 0) + if x = b then 1 else 0) ^ 2 =
      (if x = a then 1 else 0) + if x = b then 1 else 0 := fun x => by
    by_cases h1 : x = a <;> by_cases h2 : x = b
    · exact absurd (h1.symm.trans h2) hab
    · subst h1; simp [hab]
    · subst h2; simp [hab.symm]
    · simp [h1, h2]
  simp_rw [hx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

end RealScalarHelpers

section CliffordBivectorSoldering

/-- Exact equality of quadratic forms `Q55 = realQuad 5 5` on `(Fin 5 → ℝ) × (Fin 5 → ℝ)`. -/
theorem Q55_eq_realQuad55 : Q55 = realQuad 5 5 := by
  ext v
  simp [Q55, realQuad, Q5, posQuad, fst55, snd55, coord5, sub_eq_add_neg]

/-- Algebra isomorphism identifying `Cl55` with `ClPQ 5 5`. -/
def cl55EquivClPQ55 : Cl55 ≃ₐ[ℝ] ClPQ 5 5 :=
  CliffordAlgebra.equivOfIsometry
    { LinearEquiv.refl ℝ V55 with
      map_app' := fun v => by simp [Q55_eq_realQuad55] }

/-- Explicit algebra isomorphism `Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`. -/
def cl55EquivMat32Bridge : Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  cl55EquivClPQ55.trans cl55EquivMat32

@[simp] theorem cl55EquivMat32Bridge_one :
    cl55EquivMat32Bridge (1 : Cl55) = (1 : Matrix (Fin 32) (Fin 32) ℝ) :=
  map_one cl55EquivMat32Bridge

theorem cl55_one_ne_zero : (1 : Cl55) ≠ 0 := by
  intro h
  have h1 := congrArg (fun M : Matrix (Fin 32) (Fin 32) ℝ => M 0 0)
    (congrArg cl55EquivMat32Bridge h)
  rw [cl55EquivMat32Bridge_one, map_zero] at h1
  norm_num at h1

/-- Standard Krein orthonormal frame on `V55` indexed by `Fin 10`, matching `J55` and `sign55`. -/
def kreinVec55 : Fin 10 → V55 :=
  fun k => Sum.elim e_pos f_neg (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv.symm k)

theorem kreinVec55_inl (a : Fin 5) :
    kreinVec55 (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inl a)) = e_pos a := by
  simp [kreinVec55]

theorem kreinVec55_inr (b : Fin 5) :
    kreinVec55 (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inr b)) = f_neg b := by
  simp [kreinVec55]

theorem Q55_kreinVec55 (k : Fin 10) : Q55 (kreinVec55 k) = sign55 k := by
  rcases h : InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv.symm k with a | b
  · have hk : k = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inl a) :=
      (Equiv.symm_apply_eq _).mp h
    subst hk
    rw [kreinVec55_inl, Q55_e_pos]
    simp [sign55]
  · have hk : k = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inr b) :=
      (Equiv.symm_apply_eq _).mp h
    subst hk
    rw [kreinVec55_inr, Q55_f_neg]
    simp [sign55]

theorem ι55_kreinVec55_sq (k : Fin 10) :
    ι55 (kreinVec55 k) * ι55 (kreinVec55 k) = algebraMap ℝ Cl55 (sign55 k) := by
  rw [CliffordAlgebra.ι_sq_scalar, Q55_kreinVec55]

theorem kreinVec55_isOrtho {i j : Fin 10} (hij : i ≠ j) :
    Q55.IsOrtho (kreinVec55 i) (kreinVec55 j) := by
  rcases hi : InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv.symm i with a | a <;>
    rcases hj : InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv.symm j with b | b
  · have hi' : i = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inl a) :=
      (Equiv.symm_apply_eq _).mp hi
    have hj' : j = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inl b) :=
      (Equiv.symm_apply_eq _).mp hj
    have hab : a ≠ b := fun h => hij (by rw [hi', hj', h])
    rw [hi', hj', kreinVec55_inl, kreinVec55_inl]
    rw [QuadraticMap.isOrtho_def, Q55_e_pos, Q55_e_pos, Q55_apply]
    simp only [e_pos, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.zero_apply, zero_add,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, sub_zero]
    rw [fin5_sum_two_single a b hab]
    norm_num
  · have hi' : i = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inl a) :=
      (Equiv.symm_apply_eq _).mp hi
    have hj' : j = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inr b) :=
      (Equiv.symm_apply_eq _).mp hj
    rw [hi', hj', kreinVec55_inl, kreinVec55_inr]
    exact e_pos_ortho_f_neg a b
  · have hi' : i = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inr a) :=
      (Equiv.symm_apply_eq _).mp hi
    have hj' : j = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inl b) :=
      (Equiv.symm_apply_eq _).mp hj
    rw [hi', hj', kreinVec55_inr, kreinVec55_inl]
    exact (e_pos_ortho_f_neg b a).symm
  · have hi' : i = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inr a) :=
      (Equiv.symm_apply_eq _).mp hi
    have hj' : j = InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inr b) :=
      (Equiv.symm_apply_eq _).mp hj
    have hab : a ≠ b := fun h => hij (by rw [hi', hj', h])
    rw [hi', hj', kreinVec55_inr, kreinVec55_inr]
    rw [QuadraticMap.isOrtho_def, Q55_f_neg, Q55_f_neg, Q55_apply]
    simp only [f_neg, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.zero_apply, zero_add,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_sub]
    rw [fin5_sum_two_single a b hab]
    norm_num

theorem ι55_kreinVec55_anticomm {i j : Fin 10} (hij : i ≠ j) :
    ι55 (kreinVec55 i) * ι55 (kreinVec55 j) = -(ι55 (kreinVec55 j) * ι55 (kreinVec55 i)) :=
  CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := Q55) (kreinVec55_isOrtho hij)

theorem ι55_kreinVec55_add_mul (i j : Fin 10) :
    ι55 (kreinVec55 i) * ι55 (kreinVec55 j) + ι55 (kreinVec55 j) * ι55 (kreinVec55 i) =
      if i = j then (2 * sign55 i) • (1 : Cl55) else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [← two_smul ℝ, ι55_kreinVec55_sq, Algebra.algebraMap_eq_smul_one, smul_smul]
  · simp [hij, ι55_kreinVec55_anticomm hij]

/-- Clifford commutator of a quadratic generator `ι55 (bᵢ) * ι55 (bⱼ)` with `ι55 (bₖ)`. -/
theorem bivector_basis_comm_ι55 (i j k : Fin 10) :
    ⁅ι55 (kreinVec55 i) * ι55 (kreinVec55 j), ι55 (kreinVec55 k)⁆ =
      (if j = k then (2 * sign55 j) • ι55 (kreinVec55 i) else 0) -
        (if i = k then (2 * sign55 i) • ι55 (kreinVec55 j) else 0) := by
  change ι55 (kreinVec55 i) * ι55 (kreinVec55 j) * ι55 (kreinVec55 k) -
      ι55 (kreinVec55 k) * (ι55 (kreinVec55 i) * ι55 (kreinVec55 j)) = _
  have hj := ι55_kreinVec55_add_mul j k
  have hi := ι55_kreinVec55_add_mul i k
  have h1 : ι55 (kreinVec55 j) * ι55 (kreinVec55 k) =
      (if j = k then (2 * sign55 j) • (1 : Cl55) else 0) -
        ι55 (kreinVec55 k) * ι55 (kreinVec55 j) := eq_sub_of_add_eq hj
  have h2 : ι55 (kreinVec55 k) * ι55 (kreinVec55 i) =
      (if i = k then (2 * sign55 i) • (1 : Cl55) else 0) -
        ι55 (kreinVec55 i) * ι55 (kreinVec55 k) := eq_sub_of_add_eq' hi
  rw [mul_assoc, h1, mul_sub, ← mul_assoc (ι55 (kreinVec55 i)),
    ← mul_assoc (ι55 (kreinVec55 k)), h2, sub_mul]
  by_cases hjk : j = k <;> by_cases hik : i = k <;>
    simp [hjk, hik, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
  abel

/-- Standard spinor bivector map `so(5,5) → Cl(5,5)`:
`Φ(X) = (1/4) ∑ᵢⱼ (Xᵢⱼ sⱼ) ι(bᵢ) ι(bⱼ)`. -/
def bivector55 (X : Matrix (Fin 10) (Fin 10) ℝ) : Cl55 :=
  (1 / 4 : ℝ) • ∑ i : Fin 10, ∑ j : Fin 10,
    (X i j * sign55 j) • (ι55 (kreinVec55 i) * ι55 (kreinVec55 j))

theorem bivector55_add (X Y : Matrix (Fin 10) (Fin 10) ℝ) :
    bivector55 (X + Y) = bivector55 X + bivector55 Y := by
  simp only [bivector55, Matrix.add_apply, add_mul, add_smul, Finset.sum_add_distrib, smul_add]

theorem bivector55_smul (c : ℝ) (X : Matrix (Fin 10) (Fin 10) ℝ) :
    bivector55 (c • X) = c • bivector55 X := by
  simp only [bivector55, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← smul_smul,
    ← Finset.smul_sum]
  rw [smul_comm]

theorem so55Krein_entry_symm {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (i j : Fin 10) :
    sign55 i * X i j = -(X j i * sign55 j) := by
  have h : Xᵀ * J55 + J55 * X = 0 := hX
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, J55,
    Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.zero_apply] at hij
  by_cases hi : i.1 < 5 <;> by_cases hj : j.1 < 5 <;>
    simp only [sign55, hi, hj, ite_true, ite_false] at hij ⊢ <;>
    exact eq_neg_of_add_eq_zero_right hij

theorem sign55_mul_self (i : Fin 10) : sign55 i * sign55 i = 1 := by
  unfold sign55
  split_ifs <;> norm_num

/-- Fundamental Clifford–orthogonal intertwining identity on the Krein basis:
`[bivector55 X, ι55 (bₖ)] = ∑ᵢ Xᵢₖ • ι55 (bᵢ)`. -/
theorem bivector55_comm_kreinVec55 {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (k : Fin 10) :
    ⁅bivector55 X, ι55 (kreinVec55 k)⁆ = ∑ i : Fin 10, X i k • ι55 (kreinVec55 i) := by
  unfold bivector55
  rw [smul_lie, sum_lie]
  have hsum : ∀ i : Fin 10,
      ⁅∑ j : Fin 10, (X i j * sign55 j) • (ι55 (kreinVec55 i) * ι55 (kreinVec55 j)),
        ι55 (kreinVec55 k)⁆ =
      ∑ j : Fin 10, (X i j * sign55 j) •
        ((if j = k then (2 * sign55 j) • ι55 (kreinVec55 i) else 0) -
         (if i = k then (2 * sign55 i) • ι55 (kreinVec55 j) else 0)) := fun i => by
    rw [sum_lie]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_lie, bivector_basis_comm_ι55]
  simp_rw [hsum, smul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin 10, ∑ j : Fin 10, (X i j * sign55 j) •
      (if j = k then (2 * sign55 j) • ι55 (kreinVec55 i) else 0)) =
      (2 : ℝ) • ∑ i : Fin 10, X i k • ι55 (kreinVec55 i) := by
    have hin : ∀ i : Fin 10, (∑ j : Fin 10, (X i j * sign55 j) •
        (if j = k then (2 * sign55 j) • ι55 (kreinVec55 i) else 0)) =
        (2 : ℝ) • (X i k • ι55 (kreinVec55 i)) := fun i => by
      rw [Finset.sum_eq_single k]
      · simp only [ite_true, smul_smul]
        congr 1
        exact real_krein_sq_cancel (X i k) (sign55 k) (sign55_mul_self k)
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    simp_rw [hin, ← Finset.smul_sum]
  have h2 : (∑ i : Fin 10, ∑ j : Fin 10, (X i j * sign55 j) •
      (if i = k then (2 * sign55 i) • ι55 (kreinVec55 j) else 0)) =
      -((2 : ℝ) • ∑ j : Fin 10, X j k • ι55 (kreinVec55 j)) := by
    have hout : ∀ i : Fin 10, (∑ j : Fin 10, (X i j * sign55 j) •
        (if i = k then (2 * sign55 i) • ι55 (kreinVec55 j) else 0)) =
        if i = k then ∑ j : Fin 10, (-(2 * X j k)) • ι55 (kreinVec55 j) else 0 := by
      intro i
      by_cases hik : i = k
      · subst hik
        simp only [ite_true]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        congr 1
        have hsym := so55Krein_entry_symm hX i j
        exact real_krein_skew_cancel (X i j) (X j i) (sign55 i) (sign55 j) hsym
          (sign55_mul_self j)
      · simp only [hik, ite_false]
        refine Finset.sum_eq_zero fun j _ => by simp
    simp_rw [hout, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_smul,
      Finset.sum_neg_distrib, ← smul_smul, ← Finset.smul_sum]
  rw [h1, h2, sub_neg_eq_add, ← two_smul ℝ, smul_smul, smul_smul]
  norm_num

/-- Vector-space action of a Krein `10×10` matrix on `V55` via `kreinVec55`. -/
def kreinActionV55 (X : Matrix (Fin 10) (Fin 10) ℝ) (v : V55) : V55 :=
  ∑ i : Fin 10, (∑ j : Fin 10, X i j *
    (sign55 j * QuadraticMap.polar Q55 v (kreinVec55 j) / 2)) • kreinVec55 i

private theorem ι55_kreinActionV55_kreinVec55 (X : Matrix (Fin 10) (Fin 10) ℝ) (k : Fin 10) :
    ι55 (kreinActionV55 X (kreinVec55 k)) = ∑ i : Fin 10, X i k • ι55 (kreinVec55 i) := by
  have hk_polar : ∀ j : Fin 10, QuadraticMap.polar Q55 (kreinVec55 k) (kreinVec55 j) =
      if j = k then 2 * sign55 k else 0 := by
    intro j
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true]
      rw [QuadraticMap.polar_self, Q55_kreinVec55, two_smul, ← two_mul]
    · simp only [hjk, ite_false]
      change Q55 (kreinVec55 k + kreinVec55 j) - Q55 (kreinVec55 k) - Q55 (kreinVec55 j) = 0
      rw [QuadraticMap.isOrtho_def.mp (kreinVec55_isOrtho (Ne.symm hjk)), add_sub_cancel_left,
        sub_self]
  have hvec : kreinActionV55 X (kreinVec55 k) = ∑ i : Fin 10, X i k • kreinVec55 i := by
    unfold kreinActionV55
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Finset.sum_eq_single k]
    · simp only [hk_polar, ite_true]
      rw [← mul_assoc, mul_comm (sign55 k) 2, mul_assoc 2, sign55_mul_self, mul_one]
      rw [div_self two_ne_zero, mul_one]
    · intro j _ hjk
      rw [hk_polar]
      simp only [hjk, ite_false, mul_zero, zero_div]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hvec, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul ι55 (X i k) (kreinVec55 i)

theorem bivector55_lie {X : Matrix (Fin 10) (Fin 10) ℝ}
    (hX : X ∈ so55KreinLieSubalgebra) (Y : Matrix (Fin 10) (Fin 10) ℝ) :
    ⁅bivector55 X, bivector55 Y⁆ = bivector55 (X * Y - Y * X) := by
  have hcomm_prod : ∀ k l : Fin 10,
      ⁅bivector55 X, ι55 (kreinVec55 k) * ι55 (kreinVec55 l)⁆ =
        (∑ m : Fin 10, X m k • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l))) +
        (∑ m : Fin 10, X m l • (ι55 (kreinVec55 k) * ι55 (kreinVec55 m))) := by
    intro k l
    have hderiv : ⁅bivector55 X, ι55 (kreinVec55 k) * ι55 (kreinVec55 l)⁆ =
        ⁅bivector55 X, ι55 (kreinVec55 k)⁆ * ι55 (kreinVec55 l) +
          ι55 (kreinVec55 k) * ⁅bivector55 X, ι55 (kreinVec55 l)⁆ := by
      change bivector55 X * (ι55 (kreinVec55 k) * ι55 (kreinVec55 l)) -
          (ι55 (kreinVec55 k) * ι55 (kreinVec55 l)) * bivector55 X =
        (bivector55 X * ι55 (kreinVec55 k) - ι55 (kreinVec55 k) * bivector55 X) *
            ι55 (kreinVec55 l) +
          ι55 (kreinVec55 k) *
            (bivector55 X * ι55 (kreinVec55 l) - ι55 (kreinVec55 l) * bivector55 X)
      noncomm_ring
    rw [hderiv, bivector55_comm_kreinVec55 hX k, bivector55_comm_kreinVec55 hX l,
      Finset.sum_mul, Finset.mul_sum]
    simp_rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hlhs : ⁅bivector55 X, bivector55 Y⁆ =
      (1 / 4 : ℝ) • ∑ k : Fin 10, ∑ l : Fin 10, (Y k l * sign55 l) •
        ((∑ m : Fin 10, X m k • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l))) +
         (∑ m : Fin 10, X m l • (ι55 (kreinVec55 k) * ι55 (kreinVec55 m)))) := by
    conv_lhs => arg 2; unfold bivector55
    rw [lie_smul, lie_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lie_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [lie_smul, hcomm_prod k l]
  rw [hlhs]
  have hlhs2 : (1 / 4 : ℝ) • ∑ k : Fin 10, ∑ l : Fin 10, (Y k l * sign55 l) •
      ((∑ m : Fin 10, X m k • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l))) +
       (∑ m : Fin 10, X m l • (ι55 (kreinVec55 k) * ι55 (kreinVec55 m)))) =
      (1 / 4 : ℝ) • ((∑ k : Fin 10, ∑ l : Fin 10, ∑ m : Fin 10,
        ((Y k l * sign55 l) • (X m k • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l))))) +
       (∑ k : Fin 10, ∑ l : Fin 10, ∑ m : Fin 10,
        ((Y k l * sign55 l) • (X m l • (ι55 (kreinVec55 k) * ι55 (kreinVec55 m)))))) := by
    congr 1
    simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib]
  rw [hlhs2]
  have t1 : (∑ k : Fin 10, ∑ l : Fin 10, ∑ m : Fin 10,
      ((Y k l * sign55 l) • (X m k • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l))))) =
      ∑ m : Fin 10, ∑ l : Fin 10,
        (((X * Y) m l * sign55 l) • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l))) := by
    calc (∑ k : Fin 10, ∑ l : Fin 10, ∑ m : Fin 10,
          ((Y k l * sign55 l) • (X m k • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l)))))
        = ∑ k : Fin 10, ∑ m : Fin 10, ∑ l : Fin 10,
          ((Y k l * sign55 l) • (X m k • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l)))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m : Fin 10, ∑ k : Fin 10, ∑ l : Fin 10,
          ((Y k l * sign55 l) • (X m k • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l)))) :=
          Finset.sum_comm
      _ = ∑ m : Fin 10, ∑ l : Fin 10, ∑ k : Fin 10,
          ((Y k l * sign55 l) • (X m k • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l)))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ m : Fin 10, ∑ l : Fin 10,
          (((X * Y) m l * sign55 l) • (ι55 (kreinVec55 m) * ι55 (kreinVec55 l))) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
          simp_rw [smul_smul, ← Finset.sum_smul]
          congr 1
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => real_mul3_cyc _ _ _
  have t2 : (∑ k : Fin 10, ∑ l : Fin 10, ∑ m : Fin 10,
      ((Y k l * sign55 l) • (X m l • (ι55 (kreinVec55 k) * ι55 (kreinVec55 m))))) =
      ∑ k : Fin 10, ∑ m : Fin 10,
        (-((Y * X) k m * sign55 m) • (ι55 (kreinVec55 k) * ι55 (kreinVec55 m))) := by
    calc (∑ k : Fin 10, ∑ l : Fin 10, ∑ m : Fin 10,
          ((Y k l * sign55 l) • (X m l • (ι55 (kreinVec55 k) * ι55 (kreinVec55 m)))))
        = ∑ k : Fin 10, ∑ m : Fin 10, ∑ l : Fin 10,
          ((Y k l * sign55 l) • (X m l • (ι55 (kreinVec55 k) * ι55 (kreinVec55 m)))) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin 10, ∑ m : Fin 10,
          (-((Y * X) k m * sign55 m) • (ι55 (kreinVec55 k) * ι55 (kreinVec55 m))) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
          simp_rw [smul_smul, ← Finset.sum_smul]
          congr 1
          rw [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          have hsym := so55Krein_entry_symm hX m l
          have hsym' : sign55 l * X m l = -(X l m * sign55 m) := by
            calc sign55 l * X m l
                = sign55 l * ((sign55 m * sign55 m) * X m l) := by
                    rw [sign55_mul_self, one_mul]
              _ = (sign55 l * sign55 m) * (sign55 m * X m l) := by
                    rw [mul_assoc (sign55 l), mul_assoc (sign55 m)]
              _ = (sign55 l * sign55 m) * -(X l m * sign55 l) := by rw [hsym]
              _ = -(X l m * sign55 m * (sign55 l * sign55 l)) := by
                    rw [mul_neg, neg_inj]
                    exact real_krein_swap _ _ _
              _ = -(X l m * sign55 m) := by rw [sign55_mul_self, mul_one]
          rw [mul_assoc, hsym', mul_neg, mul_assoc]
  rw [t1, t2, ← Finset.sum_add_distrib]
  change (1 / 4 : ℝ) • ∑ i : Fin 10, (∑ j : Fin 10,
      ((X * Y) i j * sign55 j) • (ι55 (kreinVec55 i) * ι55 (kreinVec55 j)) +
    ∑ j : Fin 10, (-((Y * X) i j * sign55 j)) • (ι55 (kreinVec55 i) * ι55 (kreinVec55 j))) = _
  unfold bivector55
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_smul, ← neg_mul, ← add_mul, ← sub_eq_add_neg, Matrix.sub_apply]

/-- Injective Lie algebra homomorphism embedding `so55KreinLieSubalgebra` into `Cl55` via
quadratic bivectors `bivector55`. -/
def so55ToCl55BivectorLieHom : so55KreinLieSubalgebra →ₗ⁅ℝ⁆ Cl55 where
  toFun X := bivector55 X.1
  map_add' X Y := bivector55_add X.1 Y.1
  map_smul' c X := bivector55_smul c X.1
  map_lie' {X Y} := (bivector55_lie X.2 Y.1).symm

theorem so55ToCl55BivectorLieHom_injective :
    Function.Injective so55ToCl55BivectorLieHom := by
  rw [injective_iff_map_eq_zero]
  intro X hX0
  apply Subtype.ext
  ext j k
  have hcomm : ⁅bivector55 X.1, ι55 (kreinVec55 k)⁆ = 0 := by
    change ⁅so55ToCl55BivectorLieHom X, ι55 (kreinVec55 k)⁆ = 0
    rw [hX0, zero_lie]
  rw [bivector55_comm_kreinVec55 X.2 k] at hcomm
  have hanti : ι55 (kreinVec55 j) * (∑ i : Fin 10, X.1 i k • ι55 (kreinVec55 i)) +
      (∑ i : Fin 10, X.1 i k • ι55 (kreinVec55 i)) * ι55 (kreinVec55 j) = 0 := by
    rw [hcomm, mul_zero, zero_mul, add_zero]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib] at hanti
  have hterm : ∀ i : Fin 10,
      ι55 (kreinVec55 j) * (X.1 i k • ι55 (kreinVec55 i)) +
        (X.1 i k • ι55 (kreinVec55 i)) * ι55 (kreinVec55 j) =
      if i = j then (2 * sign55 j * X.1 j k) • (1 : Cl55) else 0 := fun i => by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add,
      ι55_kreinVec55_add_mul j i]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, smul_smul]
      congr 1
      exact mul_comm _ _
    · simp [hij, Ne.symm hij]
  have hanti2 : (∑ i : Fin 10,
      (ι55 (kreinVec55 j) * (X.1 i k • ι55 (kreinVec55 i)) +
       (X.1 i k • ι55 (kreinVec55 i)) * ι55 (kreinVec55 j))) =
      (2 * sign55 j * X.1 j k) • (1 : Cl55) := by
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hanti2] at hanti
  rcases smul_eq_zero.mp hanti with hcoef | h1
  · have hsign : sign55 j ≠ 0 := by unfold sign55; split_ifs <;> norm_num
    have hj : 2 * sign55 j ≠ 0 := mul_ne_zero two_ne_zero hsign
    exact (mul_eq_zero.mp hcoef).resolve_left hj
  · exact absurd h1 cl55_one_ne_zero

/-- Lie algebra homomorphism underlying `cl55EquivMat32Bridge`. -/
def cl55EquivMat32_toLieHom : Cl55 →ₗ⁅ℝ⁆ Matrix (Fin 32) (Fin 32) ℝ where
  toFun := cl55EquivMat32Bridge
  map_add' := map_add cl55EquivMat32Bridge
  map_smul' := map_smul cl55EquivMat32Bridge
  map_lie' := fun {a b} => by
    change cl55EquivMat32Bridge (a * b - b * a) =
      cl55EquivMat32Bridge a * cl55EquivMat32Bridge b -
        cl55EquivMat32Bridge b * cl55EquivMat32Bridge a
    rw [map_sub, map_mul, map_mul]

/-- Spinor representation `so55KreinLieSubalgebra →ₗ⁅ℝ⁆ Matrix (Fin 32) (Fin 32) ℝ`. -/
def so55ToMat32LieHom : so55KreinLieSubalgebra →ₗ⁅ℝ⁆ Matrix (Fin 32) (Fin 32) ℝ :=
  cl55EquivMat32_toLieHom.comp so55ToCl55BivectorLieHom

theorem so55ToMat32LieHom_injective : Function.Injective so55ToMat32LieHom :=
  cl55EquivMat32Bridge.injective.comp so55ToCl55BivectorLieHom_injective

def clE0 : Cl55 := ι55 (e_pos 0)
def clF0 : Cl55 := ι55 (f_neg 0)
def mat32E0 : Matrix (Fin 32) (Fin 32) ℝ := cl55EquivMat32Bridge clE0
def mat32F0 : Matrix (Fin 32) (Fin 32) ℝ := cl55EquivMat32Bridge clF0

/-- **OpenGauss T16 Closed Non-Commutativity Witness** for `Cl55` and `Matrix (Fin 32) (Fin 32) ℝ`:
`clE0 * clF0 ≠ clF0 * clE0` and `mat32E0 * mat32F0 ≠ mat32F0 * mat32E0`. -/
theorem cl55_mat32_noncommutative :
    clE0 * clF0 ≠ clF0 * clE0 ∧ mat32E0 * mat32F0 ≠ mat32F0 * mat32E0 := by
  have hcl : clE0 * clF0 ≠ clF0 * clE0 := by
    intro h
    have hanti := orthogonal_anticomm 0 0
    have h2 : (2 : ℝ) • (clE0 * clF0) = 0 := by
      calc (2 : ℝ) • (clE0 * clF0)
          = clE0 * clF0 + clE0 * clF0 := two_smul ℝ _
        _ = clE0 * clF0 + clF0 * clE0 := by nth_rw 2 [h]
        _ = 0 := by simp only [clE0, clF0, hanti]
    have h0 : clE0 * clF0 = 0 :=
      (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hsq : clE0 * (clE0 * clF0) * clF0 = 0 := by
      rw [h0, mul_zero, zero_mul]
    have hcalc : clE0 * (clE0 * clF0) * clF0 = -(1 : Cl55) := by
      change ι55 (e_pos 0) * (ι55 (e_pos 0) * ι55 (f_neg 0)) * ι55 (f_neg 0) = -(1 : Cl55)
      rw [← mul_assoc, mul_assoc (ι55 (e_pos 0) * ι55 (e_pos 0)), ← sq, ← sq, e_pos_sq, f_neg_sq]
      simp
    rw [hcalc] at hsq
    exact cl55_one_ne_zero (neg_eq_zero.mp hsq)
  refine ⟨hcl, ?_⟩
  intro hm
  apply hcl
  apply cl55EquivMat32Bridge.injective
  rw [map_mul, map_mul]
  exact hm

end CliffordBivectorSoldering

section WittThreeGradingAndLevi

abbrev Mat5Witt := Matrix (Fin 5) (Fin 5) ℝ
abbrev Mat55Witt := InfoGeometry.Canonical.Witt44IntoWitt55Bridge.Mat10

private theorem sum_inl_inr_fin5 {M : Mat55Witt} (s t : Fin 5 ⊕ Fin 5) :
    (Mᵀ * InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 +
      InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 * M) s t =
    (∑ k : Fin 5, M (Sum.inl k) s *
      InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 (Sum.inl k) t +
     ∑ k : Fin 5, M (Sum.inr k) s *
      InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 (Sum.inr k) t) +
    (∑ k : Fin 5, InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 s (Sum.inl k) *
      M (Sum.inl k) t +
     ∑ k : Fin 5, InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 s (Sum.inr k) *
      M (Sum.inr k) t) := by
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type]

theorem mem_so55Witt55Lie_iff (M : Mat55Witt) :
    M ∈ so55Witt55Lie ↔
      (∀ i j : Fin 5, M (Sum.inr j) (Sum.inl i) + M (Sum.inr i) (Sum.inl j) = 0) ∧
      (∀ i j : Fin 5, M (Sum.inl j) (Sum.inr i) + M (Sum.inl i) (Sum.inr j) = 0) ∧
      (∀ i j : Fin 5, M (Sum.inl j) (Sum.inl i) + M (Sum.inr i) (Sum.inr j) = 0) := by
  rw [show M ∈ so55Witt55Lie ↔
      Mᵀ * InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 +
        InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5 * M = 0 from
    mem_skewAdjoint_iff_add_eq_zero _ _]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
      rw [sum_inl_inr_fin5] at hij
      simpa [InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5, Matrix.fromBlocks,
        Matrix.one_apply] using hij
    · intro i j
      have hij := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
      rw [sum_inl_inr_fin5] at hij
      simpa [InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5, Matrix.fromBlocks,
        Matrix.one_apply] using hij
    · intro i j
      have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
      rw [sum_inl_inr_fin5] at hij
      simpa [InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5, Matrix.fromBlocks,
        Matrix.one_apply] using hij
  · rintro ⟨h21, h12, hdiag⟩
    ext s t
    rcases s with i | i <;> rcases t with j | j
    · rw [sum_inl_inr_fin5]
      simpa [InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5, Matrix.fromBlocks,
        Matrix.one_apply] using h21 i j
    · rw [sum_inl_inr_fin5]
      simpa [InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5, Matrix.fromBlocks,
        Matrix.one_apply] using hdiag i j
    · rw [sum_inl_inr_fin5]
      have := hdiag j i
      rw [add_comm] at this
      simpa [InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5, Matrix.fromBlocks,
        Matrix.one_apply] using this
    · rw [sum_inl_inr_fin5]
      simpa [InfoGeometry.Canonical.Witt44IntoWitt55Bridge.etaW5, Matrix.fromBlocks,
        Matrix.one_apply] using h12 i j

theorem mem_so55Witt55Lie_fromBlocks (A B C D : Mat5Witt) :
    Matrix.fromBlocks A B C D ∈ so55Witt55Lie ↔
      Cᵀ = -C ∧ Bᵀ = -B ∧ D = -Aᵀ := by
  rw [mem_so55Witt55Lie_iff]
  constructor
  · rintro ⟨hC, hB, hD⟩
    refine ⟨?_, ?_, ?_⟩ <;> ext i j
    · exact eq_neg_of_add_eq_zero_left (by simpa using hC i j)
    · exact eq_neg_of_add_eq_zero_left (by simpa using hB i j)
    · exact eq_neg_of_add_eq_zero_right (by simpa using hD i j)
  · rintro ⟨hC, hB, hD⟩
    subst hD
    refine ⟨?_, ?_, ?_⟩ <;> intro i j
    · have := congrFun (congrFun hC i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      simp [Matrix.fromBlocks, this]
    · have := congrFun (congrFun hB i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      simp [Matrix.fromBlocks, this]
    · simp

/-- Grade-0 Levi matrix `diag(A, -Aᵀ)` inside `Mat55Witt`. -/
def wittGrade0Mat (A : Mat5Witt) : Mat55Witt :=
  Matrix.fromBlocks A 0 0 (-Aᵀ)

theorem wittGrade0Mat_mem (A : Mat5Witt) : wittGrade0Mat A ∈ so55Witt55Lie := by
  rw [wittGrade0Mat, mem_so55Witt55Lie_fromBlocks]
  exact ⟨by simp, by simp, rfl⟩

/-- Grade-0 Levi Lie subalgebra `g₀ ≃ gl(5, ℝ)` inside `so55Witt55Lie`. -/
def wittGrade0Subalgebra : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | (∀ i j : Fin 5, X.1 (Sum.inl i) (Sum.inr j) = 0) ∧
    (∀ i j : Fin 5, X.1 (Sum.inr i) (Sum.inl j) = 0)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨fun i j => by simp [hX.1 i j, hY.1 i j], fun i j => by simp [hX.2 i j, hY.2 i j]⟩
  smul_mem' := fun c {X} hX =>
    ⟨fun i j => by simp [hX.1 i j], fun i j => by simp [hX.2 i j]⟩
  lie_mem' := fun {X Y} hX hY => by
    constructor <;> intro i j
    · change (X.1 * Y.1 - Y.1 * X.1) (Sum.inl i) (Sum.inr j) = 0
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, hX.1, hY.1]
    · change (X.1 * Y.1 - Y.1 * X.1) (Sum.inr i) (Sum.inl j) = 0
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, hX.2, hY.2]

/-- Lie algebra isomorphism `wittGrade0Subalgebra ≃ₗ⁅ℝ⁆ Matrix (Fin 5) (Fin 5) ℝ`. -/
def wittGrade0_equiv_gl5 : wittGrade0Subalgebra ≃ₗ⁅ℝ⁆ Mat5Witt where
  toFun X i j := X.1.1 (Sum.inl i) (Sum.inl j)
  invFun A := ⟨⟨wittGrade0Mat A, wittGrade0Mat_mem A⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    ext s t
    have hdiag := (mem_so55Witt55Lie_iff X.1.1).mp X.1.2 |>.2.2
    rcases s with i | i <;> rcases t with j | j
    · rfl
    · exact (X.2.1 i j).symm
    · exact (X.2.2 i j).symm
    · change -(X.1.1 (Sum.inl j) (Sum.inl i)) = X.1.1 (Sum.inr i) (Sum.inr j)
      exact (eq_neg_of_add_eq_zero_right (hdiag i j)).symm
  right_inv A := by ext i j; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {X Y} := by
    ext i j
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, X.2.1, X.2.2, Y.2.1, Y.2.2, mul_zero,
      Finset.sum_const_zero, add_zero]
    rfl

theorem finrank_wittGrade0Subalgebra : Module.finrank ℝ wittGrade0Subalgebra = 25 := by
  rw [LinearEquiv.finrank_eq wittGrade0_equiv_gl5.toLinearEquiv,
    Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]

/-- `sl(5, ℝ)` inside `so55Witt55Lie`: trace-zero grade-0 elements. -/
def sl5WittSubalgebra : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | X ∈ wittGrade0Subalgebra ∧
    (∑ i : Fin 5, X.1 (Sum.inl i) (Sum.inl i)) = 0}
  zero_mem' := ⟨wittGrade0Subalgebra.zero_mem, by simp⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨wittGrade0Subalgebra.add_mem hX.1 hY.1, by
      simp [Finset.sum_add_distrib, hX.2, hY.2]⟩
  smul_mem' := fun c {X} hX =>
    ⟨wittGrade0Subalgebra.smul_mem c hX.1, by
      simp [← Finset.mul_sum, hX.2]⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨wittGrade0Subalgebra.lie_mem hX.1 hY.1, ?_⟩
    let AX : Mat5Witt := wittGrade0_equiv_gl5 ⟨X, hX.1⟩
    let AY : Mat5Witt := wittGrade0_equiv_gl5 ⟨Y, hY.1⟩
    have htr : Matrix.trace ⁅AX, AY⁆ = 0 := by
      change Matrix.trace (AX * AY - AY * AX) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    have hl : (wittGrade0_equiv_gl5 ⟨⁅X, Y⁆, wittGrade0Subalgebra.lie_mem hX.1 hY.1⟩) =
        ⁅AX, AY⁆ :=
      wittGrade0_equiv_gl5.map_lie (x := ⟨X, hX.1⟩) (y := ⟨Y, hY.1⟩)
    change Matrix.trace (wittGrade0_equiv_gl5 ⟨⁅X, Y⁆, wittGrade0Subalgebra.lie_mem hX.1 hY.1⟩) = 0
    rw [hl, htr]

theorem sl5WittSubalgebra_le_wittGrade0 : sl5WittSubalgebra ≤ wittGrade0Subalgebra :=
  fun _ h => h.1

/-- Lie algebra isomorphism `sl5WittSubalgebra ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 5) ℝ`. -/
def sl5Witt_equiv_sl5 :
    sl5WittSubalgebra ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 5) ℝ where
  toFun X := ⟨wittGrade0_equiv_gl5 ⟨X.1, X.2.1⟩, by
    rw [mem_sl_iff]
    exact X.2.2⟩
  invFun A :=
    ⟨(wittGrade0_equiv_gl5.symm A.1).1,
      ⟨(wittGrade0_equiv_gl5.symm A.1).2, by
        have h := (mem_sl_iff A.1).mp A.2
        change (∑ i : Fin 5, wittGrade0Mat A.1 (Sum.inl i) (Sum.inl i)) = 0
        simpa [wittGrade0Mat, Matrix.trace, Matrix.diag] using h⟩⟩
  left_inv X := by
    apply Subtype.ext
    exact congrArg (fun M : wittGrade0Subalgebra => M.1) (wittGrade0_equiv_gl5.left_inv ⟨X.1, X.2.1⟩)
  right_inv A := by
    apply Subtype.ext
    exact wittGrade0_equiv_gl5.right_inv A.1
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' {X Y} := by
    apply Subtype.ext
    exact wittGrade0_equiv_gl5.map_lie (x := ⟨X.1, X.2.1⟩) (y := ⟨Y.1, Y.2.1⟩)

/-- Grade `+1` abelian nilradical `g₊ ≃ Λ²(ℝ⁵)` inside `so55Witt55Lie` (`Bᵀ = -B`). -/
def wittGradePlusSubalgebra : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | (∀ i j : Fin 5, X.1 (Sum.inl i) (Sum.inl j) = 0) ∧
    (∀ i j : Fin 5, X.1 (Sum.inr i) (Sum.inr j) = 0) ∧
    (∀ i j : Fin 5, X.1 (Sum.inr i) (Sum.inl j) = 0)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨fun i j => by simp [hX.1 i j, hY.1 i j],
     fun i j => by simp [hX.2.1 i j, hY.2.1 i j],
     fun i j => by simp [hX.2.2 i j, hY.2.2 i j]⟩
  smul_mem' := fun c {X} hX =>
    ⟨fun i j => by simp [hX.1 i j],
     fun i j => by simp [hX.2.1 i j],
     fun i j => by simp [hX.2.2 i j]⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨?_, ?_, ?_⟩ <;> intro i j <;>
      change (X.1 * Y.1 - Y.1 * X.1) _ _ = 0 <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2]

/-- Grade `-1` abelian nilradical `g₋ ≃ Λ²((ℝ⁵)*)` inside `so55Witt55Lie` (`Cᵀ = -C`). -/
def wittGradeMinusSubalgebra : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | (∀ i j : Fin 5, X.1 (Sum.inl i) (Sum.inl j) = 0) ∧
    (∀ i j : Fin 5, X.1 (Sum.inr i) (Sum.inr j) = 0) ∧
    (∀ i j : Fin 5, X.1 (Sum.inl i) (Sum.inr j) = 0)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨fun i j => by simp [hX.1 i j, hY.1 i j],
     fun i j => by simp [hX.2.1 i j, hY.2.1 i j],
     fun i j => by simp [hX.2.2 i j, hY.2.2 i j]⟩
  smul_mem' := fun c {X} hX =>
    ⟨fun i j => by simp [hX.1 i j],
     fun i j => by simp [hX.2.1 i j],
     fun i j => by simp [hX.2.2 i j]⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨?_, ?_, ?_⟩ <;> intro i j <;>
      change (X.1 * Y.1 - Y.1 * X.1) _ _ = 0 <;>
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2]

instance : IsLieAbelian wittGradePlusSubalgebra := ⟨fun X Y => by
  apply Subtype.ext; apply Subtype.ext
  ext s t
  change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) s t = 0
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      X.2.1, X.2.2.1, X.2.2.2, Y.2.1, Y.2.2.1, Y.2.2.2]⟩

instance : IsLieAbelian wittGradeMinusSubalgebra := ⟨fun X Y => by
  apply Subtype.ext; apply Subtype.ext
  ext s t
  change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) s t = 0
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      X.2.1, X.2.2.1, X.2.2.2, Y.2.1, Y.2.2.1, Y.2.2.2]⟩

/-- Grading bracket laws for the Witt 3-grading: `[g₀, g₊] ≤ g₊`, `[g₀, g₋] ≤ g₋`,
`[g₊, g₋] ≤ g₀`. -/
theorem witt_bracket_grade0_plus {X Y : so55Witt55Lie}
    (hX : X ∈ wittGrade0Subalgebra) (hY : Y ∈ wittGradePlusSubalgebra) :
    ⁅X, Y⁆ ∈ wittGradePlusSubalgebra := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;>
    change (X.1 * Y.1 - Y.1 * X.1) _ _ = 0 <;>
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      hX.1, hX.2, hY.1, hY.2.1, hY.2.2]

theorem witt_bracket_grade0_minus {X Y : so55Witt55Lie}
    (hX : X ∈ wittGrade0Subalgebra) (hY : Y ∈ wittGradeMinusSubalgebra) :
    ⁅X, Y⁆ ∈ wittGradeMinusSubalgebra := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;>
    change (X.1 * Y.1 - Y.1 * X.1) _ _ = 0 <;>
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      hX.1, hX.2, hY.1, hY.2.1, hY.2.2]

theorem witt_bracket_plus_minus {X Y : so55Witt55Lie}
    (hX : X ∈ wittGradePlusSubalgebra) (hY : Y ∈ wittGradeMinusSubalgebra) :
    ⁅X, Y⁆ ∈ wittGrade0Subalgebra := by
  refine ⟨?_, ?_⟩ <;> intro i j <;>
    change (X.1 * Y.1 - Y.1 * X.1) _ _ = 0 <;>
    simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      hX.1, hX.2.1, hX.2.2, hY.1, hY.2.1, hY.2.2]

/-- Grading element `J_witt = (1/2) diag(I₅, -I₅)` in `wittGrade0Subalgebra`, whose adjoint
action has eigenvalues `0`, `+1`, `-1` on `g₀`, `g₊`, `g₋`. -/
def wittGradingElement : so55Witt55Lie :=
  ⟨wittGrade0Mat ((1 / 2 : ℝ) • (1 : Mat5Witt)), wittGrade0Mat_mem _⟩

theorem wittGradingElement_ad_zero {X : so55Witt55Lie} (hX : X ∈ wittGrade0Subalgebra) :
    ⁅wittGradingElement, X⁆ = 0 := by
  apply Subtype.ext; ext s t
  change (wittGradingElement.1 * X.1 - X.1 * wittGradingElement.1) s t = 0
  rcases s with i | i <;> rcases t with j | j <;>
    simp [wittGradingElement, wittGrade0Mat, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, hX.1, hX.2, mul_comm]

theorem wittGradingElement_ad_plus {X : so55Witt55Lie} (hX : X ∈ wittGradePlusSubalgebra) :
    ⁅wittGradingElement, X⁆ = X := by
  apply Subtype.ext; ext s t
  change (wittGradingElement.1 * X.1 - X.1 * wittGradingElement.1) s t = X.1 s t
  rcases s with i | i <;> rcases t with j | j
  · simp [wittGradingElement, wittGrade0Mat, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, hX.1, hX.2.2]
  · simp [wittGradingElement, wittGrade0Mat, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, hX.1, hX.2.1]
    ring
  · simp [wittGradingElement, wittGrade0Mat, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, hX.2.2]
  · simp [wittGradingElement, wittGrade0Mat, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, hX.2.1, hX.2.2]

theorem wittGradingElement_mem_grade0 : wittGradingElement ∈ wittGrade0Subalgebra :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- `sl(5, ℝ)` viewed as a Lie subalgebra inside `wittGrade0Subalgebra`. -/
def sl5InWittGrade0 : LieSubalgebra ℝ wittGrade0Subalgebra where
  carrier := {X | (∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i)) = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (∑ i : Fin 5, (X.1.1 + Y.1.1) (Sum.inl i) (Sum.inl i)) = 0
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
    rw [hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change (∑ i : Fin 5, (c • X.1.1) (Sum.inl i) (Sum.inl i)) = 0
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hX, mul_zero]
  lie_mem' {X Y} _ _ := by
    let AX : Mat5Witt := wittGrade0_equiv_gl5 X
    let AY : Mat5Witt := wittGrade0_equiv_gl5 Y
    have hl : wittGrade0_equiv_gl5 ⁅X, Y⁆ = ⁅AX, AY⁆ :=
      wittGrade0_equiv_gl5.map_lie (x := X) (y := Y)
    have htr : Matrix.trace ⁅AX, AY⁆ = 0 := by
      change Matrix.trace (AX * AY - AY * AX) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    change (∑ i : Fin 5, (wittGrade0_equiv_gl5 ⁅X, Y⁆) i i) = 0
    rw [hl]
    exact htr

def wittGradingInGrade0 : wittGrade0Subalgebra :=
  ⟨wittGradingElement, wittGradingElement_mem_grade0⟩

private theorem wittGradingElement_trace_inl :
    (∑ i : Fin 5, wittGradingElement.1 (Sum.inl i) (Sum.inl i)) = (5 / 2 : ℝ) := by
  simp [wittGradingElement, wittGrade0Mat, Matrix.fromBlocks]
  norm_num

/-- Direct-sum decomposition `gl(5, ℝ) = sl(5, ℝ) ⊕ ℝ` inside `wittGrade0Subalgebra`. -/
theorem sl5Witt_isCompl_gradingSpan :
    IsCompl sl5InWittGrade0.toSubmodule (Submodule.span ℝ {wittGradingInGrade0}) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext X
    simp only [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, Submodule.mem_span_singleton,
      Submodule.mem_bot]
    constructor
    · rintro ⟨hsl, ⟨c, rfl⟩⟩
      have htr : (∑ i : Fin 5, (c • wittGradingInGrade0).1.1 (Sum.inl i) (Sum.inl i)) = 0 := hsl
      have htr2 : c * (5 / 2 : ℝ) = 0 := by
        simpa [← Finset.mul_sum, wittGradingInGrade0, wittGradingElement_trace_inl] using htr
      have hc0 : c = 0 := (mul_eq_zero.mp htr2).resolve_right (by norm_num)
      rw [hc0, zero_smul]
    · rintro rfl
      exact ⟨sl5InWittGrade0.zero_mem, ⟨0, zero_smul ℝ _⟩⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    let t : ℝ := ∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i)
    let c : ℝ := (2 / 5 : ℝ) * t
    have hsl : X - c • wittGradingInGrade0 ∈ sl5InWittGrade0 := by
      change (∑ i : Fin 5, (X.1.1 - c • wittGradingElement.1) (Sum.inl i) (Sum.inl i)) = 0
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, wittGradingElement_trace_inl]
      change t - c * (5 / 2 : ℝ) = 0
      dsimp only [c]
      ring
    have hsp : c • wittGradingInGrade0 ∈ Submodule.span ℝ {wittGradingInGrade0} :=
      Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    have hsum : (X - c • wittGradingInGrade0) + c • wittGradingInGrade0 = X := sub_add_cancel _ _
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hsl) (Submodule.mem_sup_right hsp)

theorem sl5Witt_sup_gradingSpan_eq_wittGrade0 :
    sl5WittSubalgebra.toSubmodule ⊔ Submodule.span ℝ {wittGradingElement} =
      wittGrade0Subalgebra.toSubmodule := by
  apply le_antisymm
  · refine sup_le sl5WittSubalgebra_le_wittGrade0 ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact wittGradingElement_mem_grade0
  · intro X hX0
    let t : ℝ := ∑ i : Fin 5, X.1 (Sum.inl i) (Sum.inl i)
    let c : ℝ := (2 / 5 : ℝ) * t
    have hsl : X - c • wittGradingElement ∈ sl5WittSubalgebra := by
      refine ⟨wittGrade0Subalgebra.sub_mem hX0
        (wittGrade0Subalgebra.smul_mem c wittGradingElement_mem_grade0), ?_⟩
      change (∑ i : Fin 5, (X.1 - c • wittGradingElement.1) (Sum.inl i) (Sum.inl i)) = 0
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, wittGradingElement_trace_inl]
      change t - c * (5 / 2 : ℝ) = 0
      dsimp only [c]
      ring
    have hsp : c • wittGradingElement ∈ Submodule.span ℝ {wittGradingElement} :=
      Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
    have hsum : (X - c • wittGradingElement) + c • wittGradingElement = X := sub_add_cancel _ _
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hsl) (Submodule.mem_sup_right hsp)

/-- Explicit Lie algebra isomorphism `wittGrade0Subalgebra ≃ₗ⁅ℝ⁆ sl5WittSubalgebra × ℝ`
(`gl(5, ℝ) ≃ sl(5, ℝ) ⊕ ℝ`). -/
def wittGrade0_sl5_prod_R_equiv :
    wittGrade0Subalgebra ≃ₗ⁅ℝ⁆ (sl5WittSubalgebra × ℝ) where
  toFun X :=
    let t : ℝ := ∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i)
    let c : ℝ := (2 / 5 : ℝ) * t
    (⟨X.1 - c • wittGradingElement, wittGrade0Subalgebra.sub_mem X.2
        (wittGrade0Subalgebra.smul_mem c wittGradingElement_mem_grade0), by
        change (∑ i : Fin 5, (X.1.1 - c • wittGradingElement.1) (Sum.inl i) (Sum.inl i)) = 0
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, wittGradingElement_trace_inl]
        change t - c * (5 / 2 : ℝ) = 0
        dsimp only [c]; ring⟩,
     t)
  invFun p :=
    ⟨p.1.1 + ((2 / 5 : ℝ) * p.2) • wittGradingElement,
      wittGrade0Subalgebra.add_mem p.1.2.1
        (wittGrade0Subalgebra.smul_mem _ wittGradingElement_mem_grade0)⟩
  left_inv X := by
    apply Subtype.ext
    dsimp only
    exact sub_add_cancel _ _
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      have htr : (∑ i : Fin 5, (p.1.1.1 + ((2 / 5 : ℝ) * p.2) • wittGradingElement.1)
          (Sum.inl i) (Sum.inl i)) = p.2 := by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, wittGradingElement_trace_inl, p.1.2.2, zero_add]
        ring
      change p.1.1 + ((2 / 5 : ℝ) * p.2) • wittGradingElement -
        ((2 / 5 : ℝ) * (∑ i : Fin 5, (p.1.1.1 + ((2 / 5 : ℝ) * p.2) • wittGradingElement.1)
          (Sum.inl i) (Sum.inl i))) • wittGradingElement = p.1.1
      rw [htr]
      exact add_sub_cancel_right _ _
    · dsimp only
      change (∑ i : Fin 5, (p.1.1.1 + ((2 / 5 : ℝ) * p.2) • wittGradingElement.1)
        (Sum.inl i) (Sum.inl i)) = p.2
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, wittGradingElement_trace_inl, p.1.2.2, zero_add]
      ring
  map_add' X Y := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      change (X.1 + Y.1) - ((2 / 5 : ℝ) * ∑ i : Fin 5, (X.1.1 + Y.1.1) (Sum.inl i) (Sum.inl i)) •
          wittGradingElement =
        (X.1 - ((2 / 5 : ℝ) * ∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i)) • wittGradingElement) +
        (Y.1 - ((2 / 5 : ℝ) * ∑ i : Fin 5, Y.1.1 (Sum.inl i) (Sum.inl i)) • wittGradingElement)
      simp only [Matrix.add_apply, Finset.sum_add_distrib, mul_add, add_smul]
      abel
    · dsimp only
      change (∑ i : Fin 5, (X.1.1 + Y.1.1) (Sum.inl i) (Sum.inl i)) =
        (∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i)) +
          (∑ i : Fin 5, Y.1.1 (Sum.inl i) (Sum.inl i))
      simp only [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' r X := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      change (r • X.1) - ((2 / 5 : ℝ) * ∑ i : Fin 5, (r • X.1.1) (Sum.inl i) (Sum.inl i)) •
          wittGradingElement =
        r • (X.1 - ((2 / 5 : ℝ) * ∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i)) • wittGradingElement)
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [show (2 / 5 : ℝ) * (r * ∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i)) =
          r * ((2 / 5 : ℝ) * ∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i)) by ring,
        ← smul_smul, ← smul_sub]
    · dsimp only
      change (∑ i : Fin 5, (r • X.1.1) (Sum.inl i) (Sum.inl i)) = _
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rfl
  map_lie' {X Y} := by
    have htr : (∑ i : Fin 5, ⁅X, Y⁆.1.1 (Sum.inl i) (Sum.inl i)) = 0 := by
      have hl : wittGrade0_equiv_gl5 ⁅X, Y⁆ =
          ⁅wittGrade0_equiv_gl5 X, wittGrade0_equiv_gl5 Y⁆ :=
        wittGrade0_equiv_gl5.map_lie (x := X) (y := Y)
      have h0 : Matrix.trace (wittGrade0_equiv_gl5 ⁅X, Y⁆) = 0 := by
        rw [hl]
        change Matrix.trace (_ * _ - _ * _) = 0
        rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
      exact h0
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [htr, mul_zero, zero_smul, sub_zero]
      have hXY : ∀ A B : so55Witt55Lie, A ∈ wittGrade0Subalgebra → B ∈ wittGrade0Subalgebra →
          ⁅A - ((2 / 5 : ℝ) * ∑ i : Fin 5, A.1 (Sum.inl i) (Sum.inl i)) • wittGradingElement,
           B - ((2 / 5 : ℝ) * ∑ i : Fin 5, B.1 (Sum.inl i) (Sum.inl i)) • wittGradingElement⁆ =
          ⁅A, B⁆ := fun A B hA hB => by
        have hAw : ⁅A, wittGradingElement⁆ = 0 := by
          rw [← lie_skew, wittGradingElement_ad_zero hA, neg_zero]
        have hBw : ⁅wittGradingElement, B⁆ = 0 := wittGradingElement_ad_zero hB
        rw [sub_lie, lie_sub, lie_sub, smul_lie, lie_smul, lie_smul, smul_lie,
          hBw, hAw, lie_self]
        simp
      exact (hXY X.1 Y.1 X.2 Y.2).symm
    · dsimp only
      rw [htr]
      change (0 : ℝ) = (∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i)) *
          (∑ i : Fin 5, Y.1.1 (Sum.inl i) (Sum.inl i)) -
        (∑ i : Fin 5, Y.1.1 (Sum.inl i) (Sum.inl i)) *
          (∑ i : Fin 5, X.1.1 (Sum.inl i) (Sum.inl i))
      ring

theorem wittGradingElement_ad_minus {X : so55Witt55Lie} (hX : X ∈ wittGradeMinusSubalgebra) :
    ⁅wittGradingElement, X⁆ = -X := by
  apply Subtype.ext; ext s t
  change (wittGradingElement.1 * X.1 - X.1 * wittGradingElement.1) s t = -(X.1 s t)
  rcases s with i | i <;> rcases t with j | j
  · simp [wittGradingElement, wittGrade0Mat, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, hX.1, hX.2.2]
  · simp [wittGradingElement, wittGrade0Mat, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, hX.2.2]
  · simp [wittGradingElement, wittGrade0Mat, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, hX.1, hX.2.1]
    ring
  · simp [wittGradingElement, wittGrade0Mat, Matrix.sub_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply, hX.2.1, hX.2.2]

/-- Helper: dimension of `n × n` real skew-symmetric matrices is `n * (n - 1) / 2` via upper-triangular
basis `{p : Fin n × Fin n // p.1 < p.2}`. -/
def skewUpperPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

instance (n : ℕ) : Fintype (skewUpperPair n) :=
  Subtype.fintype (fun p : Fin n × Fin n => p.1 < p.2)

def skewUpperGen {n : ℕ} (p : skewUpperPair n) :
    skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.single p.1.1 p.1.2 1 - Matrix.single p.1.2 p.1.1 1, by
    rw [mem_skewAdjoint_iff_add_eq_zero, Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp [Matrix.add_apply, Matrix.single_apply]⟩

def skewUpperBasis (n : ℕ) :
    Module.Basis (skewUpperPair n) ℝ
      (skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  refine Module.Basis.mk (v := skewUpperGen) ?_ ?_
  · rw [linearIndependent_iff']
    intro s g hg p hp
    have hij := congrFun (congrFun (congrArg Subtype.val hg) p.1.1) p.1.2
    have hpne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    simp only [ZeroMemClass.coe_zero, Matrix.zero_apply] at hij
    have hsum : (∑ q ∈ s, g q • (skewUpperGen q).1) p.1.1 p.1.2 = g p := by
      rw [Matrix.sum_apply]
      rw [Finset.sum_eq_single p]
      · simp [skewUpperGen, hpne.symm]
      · intro q _ hqp
        simp only [Matrix.smul_apply, smul_eq_mul, skewUpperGen, Matrix.sub_apply,
          Matrix.single_apply]
        have hne1 : ¬(q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := by
          rintro ⟨h1, h2⟩
          exact hqp (Subtype.ext (Prod.ext h1 h2))
        have hne2 : ¬(q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := by
          rintro ⟨h1, h2⟩
          have : p.1.1 < p.1.2 := p.2
          have : q.1.1 < q.1.2 := q.2
          omega
        simp [hne1, hne2]
      · intro hnp
        exact absurd hp hnp
    have hsum' : (∑ q ∈ s, g q • skewUpperGen q).1 p.1.1 p.1.2 = g p := by
      have hmap : (∑ q ∈ s, g q • skewUpperGen q).1 = ∑ q ∈ s, g q • (skewUpperGen q).1 := by
        change (skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ)).toSubmodule.subtype
          (∑ q ∈ s, g q • skewUpperGen q) = _
        rw [map_sum]
        rfl
      rw [hmap]
      exact hsum
    exact hsum'.symm.trans hij
  · intro M _
    have hM : M.1ᵀ = -M.1 := by
      have h := (mem_skewAdjoint_iff_add_eq_zero 1 M.1).mp M.2
      simp only [Matrix.one_mul, Matrix.mul_one] at h
      exact eq_neg_of_add_eq_zero_left h
    have hdiag : ∀ i : Fin n, M.1 i i = 0 := fun i => by
      have h0 := (mem_skewAdjoint_iff_add_eq_zero 1 M.1).mp M.2
      simp only [Matrix.mul_one, Matrix.one_mul] at h0
      exact add_self_eq_zero.mp (congrFun (congrFun h0 i) i)
    have hrepr : M = ∑ p : skewUpperPair n, M.1 p.1.1 p.1.2 • skewUpperGen p := by
      have hmap : (∑ p : skewUpperPair n, M.1 p.1.1 p.1.2 • skewUpperGen p).1 =
          ∑ p : skewUpperPair n, M.1 p.1.1 p.1.2 • (skewUpperGen p).1 := by
        change (skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ)).toSubmodule.subtype
          (∑ p : skewUpperPair n, M.1 p.1.1 p.1.2 • skewUpperGen p) = _
        rw [map_sum]
        rfl
      apply Subtype.ext
      ext i j
      rw [hmap, Matrix.sum_apply]
      rcases lt_trichotomy i j with hij | rfl | hij
      · let p0 : skewUpperPair n := ⟨(i, j), hij⟩
        rw [Finset.sum_eq_single p0]
        · simp [p0, skewUpperGen, ne_of_lt hij, ne_of_gt hij]
        · intro q _ hqp
          simp only [Matrix.smul_apply, smul_eq_mul, skewUpperGen,
            Matrix.sub_apply, Matrix.single_apply]
          have hc1 : ¬(q.1.1 = i ∧ q.1.2 = j) := by
            rintro ⟨h1, h2⟩; exact hqp (Subtype.ext (Prod.ext h1 h2))
          have hc2 : ¬(q.1.2 = i ∧ q.1.1 = j) := by
            rintro ⟨h1, h2⟩; have := q.2; omega
          simp [hc1, hc2]
        · intro hp0; exact absurd (Finset.mem_univ p0) hp0
      · rw [hdiag i]
        symm
        refine Finset.sum_eq_zero fun q _ => ?_
        have hq : q.1.1 ≠ q.1.2 := ne_of_lt q.2
        simp [skewUpperGen, Matrix.single_apply]
        by_cases h1 : q.1.1 = i ∧ q.1.2 = i
        · exact absurd (h1.1.trans h1.2.symm) hq
        · by_cases h2 : q.1.2 = i ∧ q.1.1 = i
          · exact absurd (h2.2.trans h2.1.symm) hq
          · simp [h1, h2]
      · let p0 : skewUpperPair n := ⟨(j, i), hij⟩
        rw [Finset.sum_eq_single p0]
        · have hsym := congrFun (congrFun hM i) j
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at hsym
          simp [p0, skewUpperGen, ne_of_lt hij, ne_of_gt hij, hsym]
        · intro q _ hqp
          simp only [Matrix.smul_apply, smul_eq_mul, skewUpperGen,
            Matrix.sub_apply, Matrix.single_apply]
          have hc1 : ¬(q.1.1 = i ∧ q.1.2 = j) := by
            rintro ⟨h1, h2⟩; have := q.2; omega
          have hc2 : ¬(q.1.2 = i ∧ q.1.1 = j) := by
            rintro ⟨h1, h2⟩; exact hqp (Subtype.ext (Prod.ext h2 h1))
          simp [hc1, hc2]
        · intro hp0; exact absurd (Finset.mem_univ p0) hp0
    rw [hrepr]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

theorem finrank_skewAdjoint_one_5 :
    Module.finrank ℝ (skewAdjointMatricesLieSubalgebra (1 : Mat5Witt)) = 10 := by
  rw [Module.finrank_eq_card_basis (skewUpperBasis 5)]
  decide

theorem finrank_skewAdjoint_one_4 :
    Module.finrank ℝ (skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 6 := by
  rw [Module.finrank_eq_card_basis (skewUpperBasis 4)]
  decide

theorem finrank_skewAdjoint_one_3 :
    Module.finrank ℝ (skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 3 := by
  rw [Module.finrank_eq_card_basis (skewUpperBasis 3)]
  decide

/-- Linear equivalence identifying `wittGradePlusSubalgebra` with `so(5)` (`Λ² ℝ⁵`). -/
def wittGradePlusEquivSo5 :
    wittGradePlusSubalgebra ≃ₗ[ℝ] skewAdjointMatricesLieSubalgebra (1 : Mat5Witt) where
  toFun X := ⟨Matrix.of fun i j => X.1.1 (Sum.inl i) (Sum.inr j), by
    refine (mem_skewAdjoint_iff_add_eq_zero 1 _).mpr ?_
    rw [Matrix.mul_one, Matrix.one_mul]
    ext i j
    exact (mem_so55Witt55Lie_iff X.1.1).mp X.1.2 |>.2.1 i j⟩
  invFun B := ⟨⟨Matrix.fromBlocks 0 B.1 0 0, (mem_so55Witt55Lie_fromBlocks 0 B.1 0 0).mpr
    ⟨by simp, by
      have hB := (mem_skewAdjoint_iff_add_eq_zero 1 B.1).mp B.2
      simp only [Matrix.mul_one, Matrix.one_mul] at hB
      exact eq_neg_of_add_eq_zero_left hB, by simp⟩⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    ext s t
    rcases s with i | i <;> rcases t with j | j
    · exact (X.2.1 i j).symm
    · rfl
    · exact (X.2.2.2 i j).symm
    · exact (X.2.2.1 i j).symm
  right_inv B := by apply Subtype.ext; ext i j; rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Linear equivalence identifying `wittGradeMinusSubalgebra` with `so(5)` (`Λ² (ℝ⁵)*`). -/
def wittGradeMinusEquivSo5 :
    wittGradeMinusSubalgebra ≃ₗ[ℝ] skewAdjointMatricesLieSubalgebra (1 : Mat5Witt) where
  toFun X := ⟨Matrix.of fun i j => X.1.1 (Sum.inr i) (Sum.inl j), by
    refine (mem_skewAdjoint_iff_add_eq_zero 1 _).mpr ?_
    rw [Matrix.mul_one, Matrix.one_mul]
    ext i j
    exact (mem_so55Witt55Lie_iff X.1.1).mp X.1.2 |>.1 i j⟩
  invFun C := ⟨⟨Matrix.fromBlocks 0 0 C.1 0, (mem_so55Witt55Lie_fromBlocks 0 0 C.1 0).mpr
    ⟨by
      have hC := (mem_skewAdjoint_iff_add_eq_zero 1 C.1).mp C.2
      simp only [Matrix.mul_one, Matrix.one_mul] at hC
      exact eq_neg_of_add_eq_zero_left hC, by simp, by simp⟩⟩,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    ext s t
    rcases s with i | i <;> rcases t with j | j
    · exact (X.2.1 i j).symm
    · exact (X.2.2.2 i j).symm
    · rfl
    · exact (X.2.2.1 i j).symm
  right_inv C := by apply Subtype.ext; ext i j; rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem finrank_wittGradePlusSubalgebra : Module.finrank ℝ wittGradePlusSubalgebra = 10 := by
  rw [LinearEquiv.finrank_eq wittGradePlusEquivSo5, finrank_skewAdjoint_one_5]

theorem finrank_wittGradeMinusSubalgebra : Module.finrank ℝ wittGradeMinusSubalgebra = 10 := by
  rw [LinearEquiv.finrank_eq wittGradeMinusEquivSo5, finrank_skewAdjoint_one_5]

/-- Direct-sum linear equivalence `g₀ × g₊ × g₋ ≃ₗ[ℝ] so55Witt55Lie` (`25 + 10 + 10 = 45`). -/
def witt_three_grading_equiv :
    (wittGrade0Subalgebra × wittGradePlusSubalgebra × wittGradeMinusSubalgebra) ≃ₗ[ℝ]
      so55Witt55Lie where
  toFun p := p.1.1 + p.2.1.1 + p.2.2.1
  invFun X :=
    (⟨⟨wittGrade0Mat (fun i j => X.1 (Sum.inl i) (Sum.inl j)), wittGrade0Mat_mem _⟩,
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩,
     ⟨⟨Matrix.fromBlocks 0 (fun i j => X.1 (Sum.inl i) (Sum.inr j)) 0 0,
        (mem_so55Witt55Lie_fromBlocks 0 _ 0 0).mpr ⟨by simp, by
          ext i j
          have hB := (mem_so55Witt55Lie_iff X.1).mp X.2 |>.2.1 i j
          exact eq_neg_of_add_eq_zero_left hB, by simp⟩⟩,
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩,
     ⟨⟨Matrix.fromBlocks 0 0 (fun i j => X.1 (Sum.inr i) (Sum.inl j)) 0,
        (mem_so55Witt55Lie_fromBlocks 0 0 _ 0).mpr ⟨by
          ext i j
          have hC := (mem_so55Witt55Lie_iff X.1).mp X.2 |>.1 i j
          exact eq_neg_of_add_eq_zero_left hC, by simp, by simp⟩⟩,
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩)
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      apply Subtype.ext <;> apply Subtype.ext <;> ext s t <;>
      rcases s with i | i <;> rcases t with j | j <;>
      simp [wittGrade0Mat, Matrix.fromBlocks, p.1.2.1, p.1.2.2, p.2.1.2.1,
        p.2.1.2.2.1, p.2.1.2.2.2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2]
    have hdiag := (mem_so55Witt55Lie_iff p.1.1.1).mp p.1.1.2 |>.2.2 i j
    exact (eq_neg_of_add_eq_zero_right hdiag).symm
  right_inv X := by
    apply Subtype.ext
    ext s t
    have hdiag := (mem_so55Witt55Lie_iff X.1).mp X.2 |>.2.2
    rcases s with i | i <;> rcases t with j | j
    · simp [wittGrade0Mat, Matrix.fromBlocks]
    · simp [wittGrade0Mat, Matrix.fromBlocks]
    · simp [wittGrade0Mat, Matrix.fromBlocks]
    · have h := eq_neg_of_add_eq_zero_right (hdiag i j)
      simp [wittGrade0Mat, Matrix.fromBlocks]
      exact h.symm
  map_add' p q := by simp; abel
  map_smul' c p := by simp

theorem witt_three_grading_finrank :
    Module.finrank ℝ so55Witt55Lie = 45 ∧
    Module.finrank ℝ wittGrade0Subalgebra + Module.finrank ℝ wittGradePlusSubalgebra +
      Module.finrank ℝ wittGradeMinusSubalgebra = 45 := by
  have h45 : Module.finrank ℝ so55Witt55Lie = 45 := by
    rw [← LinearEquiv.finrank_eq witt_three_grading_equiv,
      Module.finrank_prod, Module.finrank_prod,
      finrank_wittGrade0Subalgebra, finrank_wittGradePlusSubalgebra,
      finrank_wittGradeMinusSubalgebra]
  exact ⟨h45, by rw [finrank_wittGrade0Subalgebra, finrank_wittGradePlusSubalgebra,
    finrank_wittGradeMinusSubalgebra]⟩

private theorem finrank_sl_n (n : ℕ) (hn : 0 < n) :
    Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) = n * n - 1 := by
  let trMap : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := Matrix.trace_smul }
  have hker : LinearMap.ker trMap = (LieAlgebra.SpecialLinear.sl (Fin n) ℝ).toSubmodule := by
    ext A; simp [trMap, mem_sl_iff]
  have hsurj : LinearMap.range trMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ r, ?_⟩
    simp [trMap, Matrix.trace, Matrix.diag, Matrix.single_apply]
  have hnd := LinearMap.finrank_range_add_finrank_ker trMap
  rw [hker, hsurj, finrank_top, Module.finrank_self, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one] at hnd
  change 1 + Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin n) ℝ) = n * n at hnd
  omega

theorem finrank_sl5WittSubalgebra : Module.finrank ℝ sl5WittSubalgebra = 24 := by
  rw [LinearEquiv.finrank_eq sl5Witt_equiv_sl5.toLinearEquiv, finrank_sl_n 5 (by decide)]

/-- Group homomorphism `SL(5, ℝ) →* OrthogonalGroup55` via `gl5ParaKahlerLeviHom`,
landing in `SO⁰(5,5)`. -/
def sl5ToO55Hom : Matrix.SpecialLinearGroup (Fin 5) ℝ →* OrthogonalGroup55 :=
  gl5ParaKahlerLeviHom.comp Matrix.SpecialLinearGroup.toGL

theorem sl5ToO55Hom_injective : Function.Injective sl5ToO55Hom :=
  gl5ParaKahlerLeviHom_injective.comp (fun _ _ h => Subtype.ext (congrArg Units.val h))

theorem sl5ToO55Hom_mem_SO0 (g : Matrix.SpecialLinearGroup (Fin 5) ℝ) :
    sl5ToO55Hom g ∈ SO0_55 := by
  change gl5ParaKahlerLeviHom (Matrix.SpecialLinearGroup.toGL g) ∈ SO0_55
  rw [gl5ParaKahlerLeviHom_mem_SO0_iff]
  change 0 < (g : Mat5Witt).det
  rw [Matrix.SpecialLinearGroup.det_coe]
  exact one_pos

/-- Group embedding `GL(4, ℝ) →* GL(5, ℝ)` as upper-left `4×4` block. -/
def gl4ToGL5Hom :
    Matrix.GeneralLinearGroup (Fin 4) ℝ →* Matrix.GeneralLinearGroup (Fin 5) ℝ where
  toFun g :=
    let g5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j =>
      if hi : i.1 < 4 then
        if hj : j.1 < 4 then (g : Matrix (Fin 4) (Fin 4) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0
    let g5i : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j =>
      if hi : i.1 < 4 then
        if hj : j.1 < 4 then ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℝ) :
          Matrix (Fin 4) (Fin 4) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0
    ⟨g5, g5i, by
      ext i j
      rcases lt_or_ge i.1 4 with hi | hi <;> rcases lt_or_ge j.1 4 with hj | hj
      · rw [Matrix.mul_apply, Matrix.one_apply,
          ← (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
            (fun x => x.1 < 4) (fun x => g5 i x * g5i x j))]
        have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬x.1 < 4), g5 i x * g5i x j = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hx' := (Finset.mem_filter.mp hx).2
            simp [g5, g5i, hi, hx']
        rw [hz, add_zero]
        have hm := congrFun (congrFun (Units.mul_inv g) ⟨i.1, hi⟩) ⟨j.1, hj⟩
        simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] at hm ⊢
        rw [← hm]
        refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
        · intro y _; exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          simp [g5, g5i, hi, hx', hj]
      · have hj4 : j = 4 := Fin.ext (by omega)
        subst hj4
        simp only [Matrix.mul_apply, Matrix.one_apply, show i ≠ 4 by intro h; subst h; omega, ite_false]
        exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : x.1 < 4
          · simp [g5, g5i, hx]
          · have hx4 : x = 4 := Fin.ext (by omega)
            subst hx4; simp [g5, g5i, hi]
      · have hi4 : i = 4 := Fin.ext (by omega)
        subst hi4
        simp only [Matrix.mul_apply, Matrix.one_apply, show (4 : Fin 5) ≠ j by intro h; subst h; omega, ite_false]
        exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : x.1 < 4
          · have hx4 : (4 : Fin 5) ≠ x := fun h => by subst h; exact absurd hx (by decide)
            simp [g5, g5i, hx, hx4]
          · have hx4 : x = 4 := Fin.ext (by omega)
            subst hx4
            have h4j : (4 : Fin 5) ≠ j := fun h => by subst h; exact absurd hj (by decide)
            simp [g5, g5i, h4j]
      · have hi4 : i = 4 := Fin.ext (by omega)
        have hj4 : j = 4 := Fin.ext (by omega)
        subst hi4 hj4
        simp [g5, g5i, Matrix.mul_apply, Fin.sum_univ_five], by
      ext i j
      rcases lt_or_ge i.1 4 with hi | hi <;> rcases lt_or_ge j.1 4 with hj | hj
      · rw [Matrix.mul_apply, Matrix.one_apply,
          ← (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
            (fun x => x.1 < 4) (fun x => g5i i x * g5 x j))]
        have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬x.1 < 4), g5i i x * g5 x j = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hx' := (Finset.mem_filter.mp hx).2
            simp [g5, g5i, hi, hx']
        rw [hz, add_zero]
        have hm := congrFun (congrFun (Units.inv_mul g) ⟨i.1, hi⟩) ⟨j.1, hj⟩
        simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] at hm ⊢
        rw [← hm]
        refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
        · intro y _; exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          simp [g5, g5i, hi, hx', hj]
      · have hj4 : j = 4 := Fin.ext (by omega)
        subst hj4
        simp only [Matrix.mul_apply, Matrix.one_apply, show i ≠ 4 by intro h; subst h; omega, ite_false]
        exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : x.1 < 4
          · simp [g5, g5i, hx]
          · have hx4 : x = 4 := Fin.ext (by omega)
            subst hx4; simp [g5, g5i, hi]
      · have hi4 : i = 4 := Fin.ext (by omega)
        subst hi4
        simp only [Matrix.mul_apply, Matrix.one_apply, show (4 : Fin 5) ≠ j by intro h; subst h; omega, ite_false]
        exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : x.1 < 4
          · have hx4 : (4 : Fin 5) ≠ x := fun h => by subst h; exact absurd hx (by decide)
            simp [g5, g5i, hx, hx4]
          · have hx4 : x = 4 := Fin.ext (by omega)
            subst hx4
            have h4j : (4 : Fin 5) ≠ j := fun h => by subst h; exact absurd hj (by decide)
            simp [g5, g5i, h4j]
      · have hi4 : i = 4 := Fin.ext (by omega)
        have hj4 : j = 4 := Fin.ext (by omega)
        subst hi4 hj4
        simp [g5, g5i, Matrix.mul_apply, Fin.sum_univ_five]⟩
  map_one' := by
    apply Units.ext; ext i j
    rcases lt_or_ge i.1 4 with hi | hi <;> rcases lt_or_ge j.1 4 with hj | hj
    · simp [Matrix.one_apply, Fin.ext_iff, hi, hj]
    · have hij : i ≠ j := fun h => by subst h; omega
      simp [Matrix.one_apply, hi, hj, hij]
    · have hij : i ≠ j := fun h => by subst h; omega
      simp [Matrix.one_apply, hi, hj, hij]
    · simp [Matrix.one_apply, Fin.ext_iff, hi, hj]
  map_mul' g h := by
    apply Units.ext; ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Matrix.of_apply]
    rcases lt_or_ge i.1 4 with hi | hi <;> rcases lt_or_ge j.1 4 with hj | hj
    · simp only [hi, hj, dite_true]
      have hbi := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
          (fun x => x.1 < 4) (fun x =>
            (if hx : x.1 < 4 then (g : Matrix (Fin 4) (Fin 4) ℝ) ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
            (if hx : x.1 < 4 then (h : Matrix (Fin 4) (Fin 4) ℝ) ⟨x.1, hx⟩ ⟨j.1, hj⟩
              else if x = j then 1 else 0))).symm
      rw [hbi]
      have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬x.1 < 4),
          (if hx : x.1 < 4 then (g : Matrix (Fin 4) (Fin 4) ℝ) ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
          (if hx : x.1 < 4 then (h : Matrix (Fin 4) (Fin 4) ℝ) ⟨x.1, hx⟩ ⟨j.1, hj⟩
            else if x = j then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by have hx' := (Finset.mem_filter.mp hx).2; simp [hx']
      rw [hz, add_zero]
      refine (Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_).symm
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
      · intro y _; exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
      · intro x hx; have hx' := (Finset.mem_filter.mp hx).2; simp [hx']
    · have hj4 : j = 4 := Fin.ext (by omega); subst hj4
      have hi4 : i ≠ 4 := fun he => by subst he; exact absurd hi (by decide)
      simp only [hi, hi4, show ¬(4 : Fin 5).1 < 4 by decide, dite_true, dite_false, ite_false]
      exact (Finset.sum_eq_zero fun x _ => by
        by_cases hx : x.1 < 4
        · simp [hx]
        · have hx4 : x = 4 := Fin.ext (by omega); subst hx4; simp).symm
    · have hi4 : i = 4 := Fin.ext (by omega); subst hi4
      have h4j : (4 : Fin 5) ≠ j := fun he => by subst he; exact absurd hj (by decide)
      simp only [hj, h4j, show ¬(4 : Fin 5).1 < 4 by decide, dite_false, dite_true, ite_false]
      exact (Finset.sum_eq_zero fun x _ => by
        by_cases hx : x.1 < 4
        · have hx4 : (4 : Fin 5) ≠ x := fun he => by subst he; exact absurd hx (by decide)
          simp [hx, hx4]
        · have hx4 : x = 4 := Fin.ext (by omega); subst hx4; simp [h4j]).symm
    · have hi4 : i = 4 := Fin.ext (by omega); have hj4 : j = 4 := Fin.ext (by omega)
      subst hi4 hj4; simp [Fin.sum_univ_five]

/-- Group embedding `GL(4, ℝ) →* OrthogonalGroup55` inside the para-Kähler Levi. -/
def gl4ToO55Hom : Matrix.GeneralLinearGroup (Fin 4) ℝ →* OrthogonalGroup55 :=
  gl5ParaKahlerLeviHom.comp gl4ToGL5Hom

theorem gl4ToO55Hom_injective : Function.Injective gl4ToO55Hom := by
  refine gl5ParaKahlerLeviHom_injective.comp ?_
  intro g h hgh
  apply Units.ext; ext i j
  have hij : (gl4ToGL5Hom g : Matrix (Fin 5) (Fin 5) ℝ) i.castSucc j.castSucc =
      (gl4ToGL5Hom h : Matrix (Fin 5) (Fin 5) ℝ) i.castSucc j.castSucc := by rw [hgh]
  simpa [gl4ToGL5Hom] using hij

/-- `gl(4, ℝ)` Lie subalgebra embedded in `wittGrade0Subalgebra` inside `so55Witt55Lie`. -/
def gl4WittSubalgebra : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | X ∈ wittGrade0Subalgebra ∧
    (∀ j : Fin 5, X.1 (Sum.inl 4) (Sum.inl j) = 0) ∧
    (∀ i : Fin 5, X.1 (Sum.inl i) (Sum.inl 4) = 0)}
  zero_mem' := ⟨wittGrade0Subalgebra.zero_mem, fun _ => rfl, fun _ => rfl⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨wittGrade0Subalgebra.add_mem hX.1 hY.1,
      fun j => by simp [hX.2.1 j, hY.2.1 j],
      fun i => by simp [hX.2.2 i, hY.2.2 i]⟩
  smul_mem' := fun c {X} hX =>
    ⟨wittGrade0Subalgebra.smul_mem c hX.1,
      fun j => by simp [hX.2.1 j],
      fun i => by simp [hX.2.2 i]⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨wittGrade0Subalgebra.lie_mem hX.1 hY.1, ?_, ?_⟩
    · intro j
      change (X.1 * Y.1 - Y.1 * X.1) (Sum.inl 4) (Sum.inl j) = 0
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        hX.1.1, hX.1.2, hY.1.1, hY.1.2, hX.2.1, hY.2.1]
    · intro i
      change (X.1 * Y.1 - Y.1 * X.1) (Sum.inl i) (Sum.inl 4) = 0
      simp [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        hX.1.1, hX.1.2, hY.1.1, hY.1.2, hX.2.2, hY.2.2]

theorem gl4WittSubalgebra_le_wittGrade0 : gl4WittSubalgebra ≤ wittGrade0Subalgebra :=
  fun _ h => h.1

/-- Lie algebra isomorphism `gl4WittSubalgebra ≃ₗ⁅ℝ⁆ Matrix (Fin 4) (Fin 4) ℝ`. -/
def gl4Witt_equiv_gl4 : gl4WittSubalgebra ≃ₗ⁅ℝ⁆ Matrix (Fin 4) (Fin 4) ℝ where
  toFun X i j := X.1.1 (Sum.inl i.castSucc) (Sum.inl j.castSucc)
  invFun A :=
    let A5 : Mat5Witt := Matrix.of fun i j =>
      if hi : i.1 < 4 then if hj : j.1 < 4 then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
    ⟨⟨wittGrade0Mat A5, wittGrade0Mat_mem A5⟩,
      ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩,
       fun j => by simp [wittGrade0Mat, A5],
       fun i => by simp [wittGrade0Mat, A5]⟩⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    ext s t
    have hdiag := (mem_so55Witt55Lie_iff X.1.1).mp X.1.2 |>.2.2
    rcases s with i | i <;> rcases t with j | j
    · fin_cases i <;> fin_cases j <;> simp [wittGrade0Mat, X.2.2.1, X.2.2.2, Fin.castSucc]
    · simp [wittGrade0Mat, X.2.1.1]
    · simp [wittGrade0Mat, X.2.1.2]
    · have hij : X.1.1 (Sum.inr i) (Sum.inr j) = -(X.1.1 (Sum.inl j) (Sum.inl i)) :=
        eq_neg_of_add_eq_zero_right (hdiag i j)
      change -(if h : j.1 < 4 then if h' : i.1 < 4 then
          X.1.1 (Sum.inl (⟨j.1, h⟩ : Fin 4).castSucc) (Sum.inl (⟨i.1, h'⟩ : Fin 4).castSucc)
          else 0 else 0) = X.1.1 (Sum.inr i) (Sum.inr j)
      rw [hij]
      by_cases hj : j.1 < 4 <;> by_cases hi : i.1 < 4
      · simp [hj, hi, Fin.castSucc]
      · have hi4 : i = 4 := Fin.ext (by omega)
        subst hi4; simp [hj, X.2.2.2 j]
      · have hj4 : j = 4 := Fin.ext (by omega)
        subst hj4; simp [X.2.2.1 i]
      · have hi4 : i = 4 := Fin.ext (by omega)
        have hj4 : j = 4 := Fin.ext (by omega)
        subst hi4 hj4; simp [X.2.2.1 4]
  right_inv A := by ext i j; simp [wittGrade0Mat]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {X Y} := by
    ext i j
    change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) (Sum.inl i.castSucc) (Sum.inl j.castSucc) =
      ((Matrix.of fun (a b : Fin 4) => X.1.1 (Sum.inl a.castSucc) (Sum.inl b.castSucc)) *
       (Matrix.of fun (a b : Fin 4) => Y.1.1 (Sum.inl a.castSucc) (Sum.inl b.castSucc)) -
       (Matrix.of fun (a b : Fin 4) => Y.1.1 (Sum.inl a.castSucc) (Sum.inl b.castSucc)) *
       (Matrix.of fun (a b : Fin 4) => X.1.1 (Sum.inl a.castSucc) (Sum.inl b.castSucc))) i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type,
      X.2.1.1, X.2.1.2, Y.2.1.1, Y.2.1.2, mul_zero, Finset.sum_const_zero, add_zero]
    have hsplit : ∀ (M N : gl4WittSubalgebra),
        (∑ x : Fin 5, M.1.1 (Sum.inl i.castSucc) (Sum.inl x) *
          N.1.1 (Sum.inl x) (Sum.inl j.castSucc)) =
        ∑ x : Fin 4, M.1.1 (Sum.inl i.castSucc) (Sum.inl x.castSucc) *
          N.1.1 (Sum.inl x.castSucc) (Sum.inl j.castSucc) := fun M N => by
      rw [← (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
        (fun x => x.1 < 4) (fun x => M.1.1 (Sum.inl i.castSucc) (Sum.inl x) *
          N.1.1 (Sum.inl x) (Sum.inl j.castSucc)))]
      have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬x.1 < 4),
          M.1.1 (Sum.inl i.castSucc) (Sum.inl x) * N.1.1 (Sum.inl x) (Sum.inl j.castSucc) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx4 : x = 4 := Fin.ext (by have := (Finset.mem_filter.mp hx).2; omega)
          subst hx4; rw [M.2.2.2 i.castSucc, zero_mul]
      rw [hz, add_zero]
      refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
      · intro y _; exact ⟨y.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
      · intro x _; rfl
    rw [hsplit X Y, hsplit Y X]

theorem finrank_gl4WittSubalgebra : Module.finrank ℝ gl4WittSubalgebra = 16 := by
  rw [LinearEquiv.finrank_eq gl4Witt_equiv_gl4.toLinearEquiv,
    Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]

/-- Standard Model Levi `sl(3, ℝ) × sl(2, ℝ) × ℝ` inside `sl5WittSubalgebra` (`finrank = 12`). -/
def sl3xSl2xU1Subalgebra : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | X ∈ sl5WittSubalgebra ∧
    (∀ i : Fin 5, ∀ j : Fin 5, (i.1 < 3 ∧ 3 ≤ j.1) ∨ (3 ≤ i.1 ∧ j.1 < 3) →
      X.1 (Sum.inl i) (Sum.inl j) = 0)}
  zero_mem' := ⟨sl5WittSubalgebra.zero_mem, fun _ _ _ => rfl⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨sl5WittSubalgebra.add_mem hX.1 hY.1, fun i j hij => by
      simp [hX.2 i j hij, hY.2 i j hij]⟩
  smul_mem' := fun c {X} hX =>
    ⟨sl5WittSubalgebra.smul_mem c hX.1, fun i j hij => by simp [hX.2 i j hij]⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨sl5WittSubalgebra.lie_mem hX.1 hY.1, ?_⟩
    intro i j hij
    change (X.1 * Y.1 - Y.1 * X.1) (Sum.inl i) (Sum.inl j) = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      hX.1.1.1, hX.1.1.2, hY.1.1.1, hY.1.1.2, mul_zero, Finset.sum_const_zero, add_zero]
    have hxy : ∑ k : Fin 5, X.1 (Sum.inl i) (Sum.inl k) * Y.1 (Sum.inl k) (Sum.inl j) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases lt_or_ge k.1 3 with hk | hk
      · rcases hij with ⟨_, hj⟩ | ⟨hi, _⟩
        · rw [hY.2 k j (Or.inl ⟨hk, hj⟩), mul_zero]
        · rw [hX.2 i k (Or.inr ⟨hi, hk⟩), zero_mul]
      · rcases hij with ⟨hi, _⟩ | ⟨_, hj⟩
        · rw [hX.2 i k (Or.inl ⟨hi, hk⟩), zero_mul]
        · rw [hY.2 k j (Or.inr ⟨hk, hj⟩), mul_zero]
    have hyx : ∑ k : Fin 5, Y.1 (Sum.inl i) (Sum.inl k) * X.1 (Sum.inl k) (Sum.inl j) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases lt_or_ge k.1 3 with hk | hk
      · rcases hij with ⟨_, hj⟩ | ⟨hi, _⟩
        · rw [hX.2 k j (Or.inl ⟨hk, hj⟩), mul_zero]
        · rw [hY.2 i k (Or.inr ⟨hi, hk⟩), zero_mul]
      · rcases hij with ⟨hi, _⟩ | ⟨_, hj⟩
        · rw [hY.2 i k (Or.inl ⟨hi, hk⟩), zero_mul]
        · rw [hX.2 k j (Or.inr ⟨hk, hj⟩), mul_zero]
    rw [hxy, hyx, sub_self]

theorem sl3xSl2xU1Subalgebra_le_sl5Witt : sl3xSl2xU1Subalgebra ≤ sl5WittSubalgebra :=
  fun _ h => h.1

/-- Explicit `ℝ`-linear equivalence `(Fin 2 → ℝ) × (Fin 3 × Fin 3 → ℝ) × ...`? More cleanly:
`sl3xSl2xU1Subalgebra ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 3) ℝ × LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × ℝ`. -/
private theorem mat_comm_sub_diag {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (c d : ℝ) :
    (Matrix.of fun a b => A a b - if a = b then c else 0) *
      (Matrix.of fun a b => B a b - if a = b then d else 0) -
    (Matrix.of fun a b => B a b - if a = b then d else 0) *
      (Matrix.of fun a b => A a b - if a = b then c else 0) =
      A * B - B * A := by
  have hsub : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (r : ℝ),
      (Matrix.of fun a b => M a b - if a = b then r else 0) =
        M - r • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro M r
    ext a b
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  rw [hsub A c, hsub B d]
  have expand : ∀ (M N : Matrix (Fin m) (Fin m) ℝ) (r s : ℝ),
      (M - r • (1 : Matrix (Fin m) (Fin m) ℝ)) * (N - s • 1) =
        M * N - s • M - r • N + (r * s) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro M N r s
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    abel
  rw [expand A B c d, expand B A d c, mul_comm d c]
  abel

private theorem mat_comm_add_diag {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (c d : ℝ) :
    (Matrix.of fun a b => A a b + if a = b then c else 0) *
      (Matrix.of fun a b => B a b + if a = b then d else 0) -
    (Matrix.of fun a b => B a b + if a = b then d else 0) *
      (Matrix.of fun a b => A a b + if a = b then c else 0) =
      A * B - B * A := by
  have h1 : ∀ M : Matrix (Fin m) (Fin m) ℝ, ∀ r : ℝ,
      (Matrix.of fun a b => M a b + if a = b then r else 0) =
        Matrix.of fun a b => M a b - if a = b then -r else 0 := fun M r => by
    ext a b; simp [Matrix.of_apply]; split_ifs <;> abel
  rw [h1 A c, h1 B d, mat_comm_sub_diag]

def sl3xSl2xU1_equiv :
    sl3xSl2xU1Subalgebra ≃ₗ⁅ℝ⁆
      (LieAlgebra.SpecialLinear.sl (Fin 3) ℝ ×
        LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × ℝ) where
  toFun X :=
    let A : Mat5Witt := wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩
    let tr3 : ℝ := ∑ i : Fin 3, A i.castSucc.castSucc i.castSucc.castSucc
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := fun i j =>
      A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ - if i = j then tr3 / 3 else 0
    let A2 : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
      A ⟨3 + i.1, by omega⟩ ⟨3 + j.1, by omega⟩ + if i = j then tr3 / 2 else 0
    (⟨A3, by
        rw [mem_sl_iff]
        change ∑ i : Fin 3, A3 i i = 0
        simp [A3, tr3, Finset.sum_sub_distrib, Fin.sum_univ_three]
        ring⟩,
     ⟨A2, by
        rw [mem_sl_iff]
        change ∑ i : Fin 2, A2 i i = 0
        have htr5 : (∑ i : Fin 5, A i i) = 0 := X.2.1.2
        have hsplit : (∑ i : Fin 5, A i i) =
            (∑ i : Fin 3, A ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) +
            (∑ i : Fin 2, A ⟨3 + i.1, by omega⟩ ⟨3 + i.1, by omega⟩) := by
          simp [Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two]; ring
        simp [A2, tr3, Finset.sum_add_distrib, Fin.sum_univ_two, Fin.sum_univ_three] at hsplit ⊢
        linarith⟩,
     tr3)
  invFun p :=
    let tr3 := p.2.2
    let A5 : Mat5Witt := Matrix.of fun i j =>
      if hi : i.1 < 3 then
        if hj : j.1 < 3 then p.1.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ + if i = j then tr3 / 3 else 0
        else 0
      else if hj : j.1 < 3 then 0
      else p.2.1.1 ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ - if i = j then tr3 / 2 else 0
    ⟨(wittGrade0_equiv_gl5.symm A5).1,
      ⟨⟨(wittGrade0_equiv_gl5.symm A5).2, by
        have h3 := (mem_sl_iff p.1.1).mp p.1.2
        have h2 := (mem_sl_iff p.2.1.1).mp p.2.1.2
        simp only [Matrix.trace, Matrix.diag] at h3 h2
        change (∑ i : Fin 5, A5 i i) = 0
        have hb0 : (0 : Fin 5).1 < 3 := by decide
        have hb1 : (1 : Fin 5).1 < 3 := by decide
        have hb2 : (2 : Fin 5).1 < 3 := by decide
        have hb3 : ¬(3 : Fin 5).1 < 3 := by decide
        have hb4 : ¬(4 : Fin 5).1 < 3 := by decide
        have h0 : (⟨(0 : Fin 5).1, hb0⟩ : Fin 3) = 0 := rfl
        have h1' : (⟨(1 : Fin 5).1, hb1⟩ : Fin 3) = 1 := rfl
        have h2' : (⟨(2 : Fin 5).1, hb2⟩ : Fin 3) = 2 := rfl
        have h3' : (⟨(3 : Fin 5).1 - 3, by decide⟩ : Fin 2) = 0 := rfl
        have h4' : (⟨(4 : Fin 5).1 - 3, by decide⟩ : Fin 2) = 1 := rfl
        simp only [Fin.sum_univ_five, A5, Matrix.of_apply, hb0, hb1, hb2, hb3, hb4,
          dite_true, dite_false, ite_true, h0, h1', h2', h3', h4']
        simp only [Fin.sum_univ_three, Fin.sum_univ_two] at h3 h2
        linarith⟩,
       fun i j hij => by
        rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
        · change A5 i j = 0; simp [A5, hi, show ¬j.1 < 3 by omega]
        · change A5 i j = 0; simp [A5, hj, show ¬i.1 < 3 by omega]⟩⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    ext s t
    have hdiag := (mem_so55Witt55Lie_iff X.1.1).mp X.1.2 |>.2.2
    have hent : ∀ i j : Fin 5,
        (Matrix.of (fun i j : Fin 5 =>
          if hi : i.1 < 3 then
            if hj : j.1 < 3 then
              (X.1.1 (Sum.inl ⟨i.1, by omega⟩) (Sum.inl ⟨j.1, by omega⟩) -
                if (⟨i.1, hi⟩ : Fin 3) = ⟨j.1, hj⟩ then
                  (∑ k : Fin 3, X.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 3
                else 0) +
              if i = j then (∑ k : Fin 3, X.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 3
              else 0
            else 0
          else if hj : j.1 < 3 then 0
          else (X.1.1 (Sum.inl ⟨3 + (i.1 - 3), by omega⟩) (Sum.inl ⟨3 + (j.1 - 3), by omega⟩) +
            if (⟨i.1 - 3, by omega⟩ : Fin 2) = ⟨j.1 - 3, by omega⟩ then
              (∑ k : Fin 3, X.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 2
            else 0) -
            if i = j then (∑ k : Fin 3, X.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 2
            else 0)) i j = X.1.1 (Sum.inl i) (Sum.inl j) := fun i j => by
      simp only [Matrix.of_apply]
      by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
      · simp [hi, hj, Fin.ext_iff]
      · simp [hi, hj, (X.2.2 i j (Or.inl ⟨hi, by omega⟩)).symm]
      · simp [hi, hj, (X.2.2 i j (Or.inr ⟨by omega, hj⟩)).symm]
      · have hi3 : 3 + (i.1 - 3) = i.1 := by omega
        have hj3 : 3 + (j.1 - 3) = j.1 := by omega
        by_cases hij : i = j
        · subst hij
          simp [hi, hi3]
        · have hij2 : (⟨i.1 - 3, by omega⟩ : Fin 2) ≠ ⟨j.1 - 3, by omega⟩ := by
            intro h
            have hv := congrArg Fin.val h
            simp only at hv
            exact hij (Fin.ext (by omega))
          simp [hi, hj, hij, hij2, hi3, hj3]
    rcases s with i | i <;> rcases t with j | j
    · exact hent i j
    · exact (X.2.1.1.1 i j).symm
    · exact (X.2.1.1.2 i j).symm
    · have hij := eq_neg_of_add_eq_zero_right (hdiag i j)
      have hsymm : ∀ (M : Mat5Witt), (wittGrade0_equiv_gl5.symm M).1.1 (Sum.inr i) (Sum.inr j) = -(M j i) :=
        fun _ => rfl
      change (wittGrade0_equiv_gl5.symm _).1.1 (Sum.inr i) (Sum.inr j) = X.1.1 (Sum.inr i) (Sum.inr j)
      rw [hsymm, hij]
      exact congrArg Neg.neg (hent j i)
  right_inv p := by
    have h3 := (mem_sl_iff p.1.1).mp p.1.2
    simp only [Matrix.trace, Matrix.diag] at h3
    let A5 : Mat5Witt := Matrix.of fun i j =>
      if hi : i.1 < 3 then
        if hj : j.1 < 3 then p.1.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ + if i = j then p.2.2 / 3 else 0
        else 0
      else if hj : j.1 < 3 then 0
      else p.2.1.1 ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ - if i = j then p.2.2 / 2 else 0
    have htr : (∑ k : Fin 3, A5 k.castSucc.castSucc k.castSucc.castSucc) = p.2.2 := by
      have hk : ∀ k : Fin 3, (k.castSucc.castSucc : Fin 5).1 < 3 := fun k => k.2
      simp only [A5, Matrix.of_apply, hk, dite_true, ite_true]
      have hterm : ∀ k : Fin 3,
          (p.1.1 ⟨(k.castSucc.castSucc : Fin 5).1, hk k⟩ ⟨(k.castSucc.castSucc : Fin 5).1, hk k⟩ +
            p.2.2 / 3) = p.1.1 k k + p.2.2 / 3 := fun k => rfl
      simp_rw [hterm, Finset.sum_add_distrib, h3, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA : wittGrade0_equiv_gl5 (wittGrade0_equiv_gl5.symm A5) = A5 :=
      wittGrade0_equiv_gl5.apply_symm_apply A5
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
    · ext i j
      change (wittGrade0_equiv_gl5 (wittGrade0_equiv_gl5.symm A5)) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ -
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 (wittGrade0_equiv_gl5.symm A5)) k.castSucc.castSucc k.castSucc.castSucc) / 3
          else 0) = p.1.1 i j
      rw [hA, htr]
      have hi3 : (⟨i.1, by omega⟩ : Fin 5).1 < 3 := i.2
      have hj3 : (⟨j.1, by omega⟩ : Fin 5).1 < 3 := j.2
      simp only [A5, Matrix.of_apply, hi3, hj3, dite_true]
      by_cases hij : i = j
      · subst hij; simp
      · have hij5 : (⟨i.1, by omega⟩ : Fin 5) ≠ ⟨j.1, by omega⟩ := fun h =>
          hij (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hij, hij5]
    · ext i j
      change (wittGrade0_equiv_gl5 (wittGrade0_equiv_gl5.symm A5)) ⟨3 + i.1, by omega⟩ ⟨3 + j.1, by omega⟩ +
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 (wittGrade0_equiv_gl5.symm A5)) k.castSucc.castSucc k.castSucc.castSucc) / 2
          else 0) = p.2.1.1 i j
      rw [hA, htr]
      have hi3 : ¬(⟨3 + i.1, by omega⟩ : Fin 5).1 < 3 := by dsimp only; omega
      have hj3 : ¬(⟨3 + j.1, by omega⟩ : Fin 5).1 < 3 := by dsimp only; omega
      simp only [A5, Matrix.of_apply, hi3, hj3, dite_false]
      have hi' : (⟨(⟨3 + i.1, by omega⟩ : Fin 5).1 - 3, by omega⟩ : Fin 2) = i := by
        apply Fin.ext; simp
      have hj' : (⟨(⟨3 + j.1, by omega⟩ : Fin 5).1 - 3, by omega⟩ : Fin 2) = j := by
        apply Fin.ext; simp
      rw [hi', hj']
      by_cases hij : i = j
      · subst hij; simp
      · have hij5 : (⟨3 + i.1, by omega⟩ : Fin 5) ≠ ⟨3 + j.1, by omega⟩ := by
          intro h; apply hij; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
        simp [hij, hij5]
    · change (∑ k : Fin 3,
        (wittGrade0_equiv_gl5 (wittGrade0_equiv_gl5.symm A5)) k.castSucc.castSucc k.castSucc.castSucc) = p.2.2
      rw [hA, htr]
  map_add' X Y := by
    have hA : wittGrade0_equiv_gl5 ⟨(X + Y).1, (X + Y).2.1.1⟩ =
        wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩ + wittGrade0_equiv_gl5 ⟨Y.1, Y.2.1.1⟩ :=
      wittGrade0_equiv_gl5.map_add ⟨X.1, X.2.1.1⟩ ⟨Y.1, Y.2.1.1⟩
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
    · ext i j
      change (wittGrade0_equiv_gl5 ⟨(X + Y).1, (X + Y).2.1.1⟩) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ -
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨(X + Y).1, (X + Y).2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 3
          else 0) =
        ((wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ -
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 3
          else 0)) +
        ((wittGrade0_equiv_gl5 ⟨Y.1, Y.2.1.1⟩) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ -
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨Y.1, Y.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 3
          else 0))
      rw [hA]
      simp only [Matrix.add_apply, Finset.sum_add_distrib, add_div]
      split_ifs <;> ring
    · ext i j
      change (wittGrade0_equiv_gl5 ⟨(X + Y).1, (X + Y).2.1.1⟩) ⟨3 + i.1, by omega⟩ ⟨3 + j.1, by omega⟩ +
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨(X + Y).1, (X + Y).2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 2
          else 0) =
        ((wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) ⟨3 + i.1, by omega⟩ ⟨3 + j.1, by omega⟩ +
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 2
          else 0)) +
        ((wittGrade0_equiv_gl5 ⟨Y.1, Y.2.1.1⟩) ⟨3 + i.1, by omega⟩ ⟨3 + j.1, by omega⟩ +
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨Y.1, Y.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 2
          else 0))
      rw [hA]
      simp only [Matrix.add_apply, Finset.sum_add_distrib, add_div]
      split_ifs <;> ring
    · change (∑ k : Fin 3,
        (wittGrade0_equiv_gl5 ⟨(X + Y).1, (X + Y).2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) = _
      rw [hA]
      simp only [Matrix.add_apply, Finset.sum_add_distrib]
      rfl
  map_smul' c X := by
    have hA : wittGrade0_equiv_gl5 ⟨(c • X).1, (c • X).2.1.1⟩ =
        c • wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩ :=
      wittGrade0_equiv_gl5.map_smul c ⟨X.1, X.2.1.1⟩
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
    · ext i j
      change (wittGrade0_equiv_gl5 ⟨(c • X).1, (c • X).2.1.1⟩) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ -
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨(c • X).1, (c • X).2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 3
          else 0) =
        c * ((wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ -
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 3
          else 0))
      rw [hA]
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
      split_ifs <;> ring
    · ext i j
      change (wittGrade0_equiv_gl5 ⟨(c • X).1, (c • X).2.1.1⟩) ⟨3 + i.1, by omega⟩ ⟨3 + j.1, by omega⟩ +
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨(c • X).1, (c • X).2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 2
          else 0) =
        c * ((wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) ⟨3 + i.1, by omega⟩ ⟨3 + j.1, by omega⟩ +
          (if i = j then (∑ k : Fin 3,
            (wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) / 2
          else 0))
      rw [hA]
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
      split_ifs <;> ring
    · change (∑ k : Fin 3,
        (wittGrade0_equiv_gl5 ⟨(c • X).1, (c • X).2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) = _
      rw [hA]
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rfl
  map_lie' {X Y} := by
    have hX := X.2.2
    have hY := Y.2.2
    have hX0 := X.2.1.1
    have hY0 := Y.2.1.1
    let X3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => X.1.1 (Sum.inl ⟨i.1, by omega⟩) (Sum.inl ⟨j.1, by omega⟩)
    let Y3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => Y.1.1 (Sum.inl ⟨i.1, by omega⟩) (Sum.inl ⟨j.1, by omega⟩)
    let X2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => X.1.1 (Sum.inl ⟨3 + i.1, by omega⟩) (Sum.inl ⟨3 + j.1, by omega⟩)
    let Y2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => Y.1.1 (Sum.inl ⟨3 + i.1, by omega⟩) (Sum.inl ⟨3 + j.1, by omega⟩)
    have hmul3 : ∀ i j : Fin 3,
        (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) (Sum.inl ⟨i.1, by omega⟩) (Sum.inl ⟨j.1, by omega⟩) =
          (X3 * Y3 - Y3 * X3) i j := fun i j => by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        hX0.1, hX0.2, hY0.1, hY0.2, mul_zero, Finset.sum_const_zero, add_zero]
      have hsplit : ∀ (M N : so55Witt55Lie)
          (hM : ∀ a b : Fin 5, (a.1 < 3 ∧ 3 ≤ b.1) ∨ (3 ≤ a.1 ∧ b.1 < 3) → M.1 (Sum.inl a) (Sum.inl b) = 0),
          (∑ x : Fin 5, M.1 (Sum.inl ⟨i.1, by omega⟩) (Sum.inl x) *
            N.1 (Sum.inl x) (Sum.inl ⟨j.1, by omega⟩)) =
          ((Matrix.of fun a b : Fin 3 => M.1 (Sum.inl ⟨a.1, by omega⟩) (Sum.inl ⟨b.1, by omega⟩)) *
           (Matrix.of fun a b : Fin 3 => N.1 (Sum.inl ⟨a.1, by omega⟩) (Sum.inl ⟨b.1, by omega⟩))) i j := by
        intro M N hM
        rw [← (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
          (fun x => x.1 < 3) (fun x => M.1 (Sum.inl ⟨i.1, by omega⟩) (Sum.inl x) *
            N.1 (Sum.inl x) (Sum.inl ⟨j.1, by omega⟩)))]
        have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬x.1 < 3),
            M.1 (Sum.inl ⟨i.1, by omega⟩) (Sum.inl x) * N.1 (Sum.inl x) (Sum.inl ⟨j.1, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hx' : 3 ≤ x.1 := by have := (Finset.mem_filter.mp hx).2; omega
            rw [hM ⟨i.1, by omega⟩ x (Or.inl ⟨i.2, hx'⟩), zero_mul]
        rw [hz, add_zero, Matrix.mul_apply]
        refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
        · intro y _; exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsplit X Y hX, hsplit Y X hY]
      rfl
    have hmul2 : ∀ i j : Fin 2,
        (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) (Sum.inl ⟨3 + i.1, by omega⟩) (Sum.inl ⟨3 + j.1, by omega⟩) =
          (X2 * Y2 - Y2 * X2) i j := fun i j => by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        hX0.1, hX0.2, hY0.1, hY0.2, mul_zero, Finset.sum_const_zero, add_zero]
      have hsplit : ∀ (M N : so55Witt55Lie)
          (hM : ∀ a b : Fin 5, (a.1 < 3 ∧ 3 ≤ b.1) ∨ (3 ≤ a.1 ∧ b.1 < 3) → M.1 (Sum.inl a) (Sum.inl b) = 0),
          (∑ x : Fin 5, M.1 (Sum.inl ⟨3 + i.1, by omega⟩) (Sum.inl x) *
            N.1 (Sum.inl x) (Sum.inl ⟨3 + j.1, by omega⟩)) =
          ((Matrix.of fun a b : Fin 2 => M.1 (Sum.inl ⟨3 + a.1, by omega⟩) (Sum.inl ⟨3 + b.1, by omega⟩)) *
           (Matrix.of fun a b : Fin 2 => N.1 (Sum.inl ⟨3 + a.1, by omega⟩) (Sum.inl ⟨3 + b.1, by omega⟩))) i j := by
        intro M N hM
        rw [← (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
          (fun x => ¬x.1 < 3) (fun x => M.1 (Sum.inl ⟨3 + i.1, by omega⟩) (Sum.inl x) *
            N.1 (Sum.inl x) (Sum.inl ⟨3 + j.1, by omega⟩)))]
        have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬¬x.1 < 3),
            M.1 (Sum.inl ⟨3 + i.1, by omega⟩) (Sum.inl x) *
              N.1 (Sum.inl x) (Sum.inl ⟨3 + j.1, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hx' : x.1 < 3 := by simpa using (Finset.mem_filter.mp hx).2
            rw [hM ⟨3 + i.1, by omega⟩ x (Or.inr ⟨by dsimp only; omega, hx'⟩), zero_mul]
        rw [hz, add_zero, Matrix.mul_apply]
        refine Finset.sum_bij (fun x hx => ⟨x.1 - 3, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          apply Fin.ext
          have := congrArg Fin.val hab
          simp only at this
          omega
        · intro y _; refine ⟨⟨3 + y.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          apply Fin.ext; simp
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          have h3x : 3 + (x.1 - 3) = x.1 := by omega
          simp [h3x]
      rw [hsplit X Y hX, hsplit Y X hY]
      rfl
    have htr3 : (∑ k : Fin 3, (X3 * Y3 - Y3 * X3) k k) = 0 := by
      change Matrix.trace (X3 * Y3 - Y3 * X3) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    have htr_inl : (∑ k : Fin 3, (X.1.1 * Y.1.1 - Y.1.1 * X.1.1)
        (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) = 0 := by
      have hceq : ∀ k : Fin 3, (k.castSucc.castSucc : Fin 5) = ⟨k.1, by omega⟩ := fun _ => rfl
      simp_rw [hceq, hmul3]
      exact htr3
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
    · ext i j
      change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) (Sum.inl ⟨i.1, by omega⟩) (Sum.inl ⟨j.1, by omega⟩) -
          (if i = j then (∑ k : Fin 3, (X.1.1 * Y.1.1 - Y.1.1 * X.1.1)
            (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 3 else 0) =
        ((Matrix.of fun a b => X3 a b - if a = b then
            (∑ k : Fin 3, X.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 3 else 0) *
         (Matrix.of fun a b => Y3 a b - if a = b then
            (∑ k : Fin 3, Y.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 3 else 0) -
         (Matrix.of fun a b => Y3 a b - if a = b then
            (∑ k : Fin 3, Y.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 3 else 0) *
         (Matrix.of fun a b => X3 a b - if a = b then
            (∑ k : Fin 3, X.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 3 else 0)) i j
      rw [hmul3, htr_inl, zero_div, ite_self, sub_zero, mat_comm_sub_diag]
    · ext i j
      change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) (Sum.inl ⟨3 + i.1, by omega⟩) (Sum.inl ⟨3 + j.1, by omega⟩) +
          (if i = j then (∑ k : Fin 3, (X.1.1 * Y.1.1 - Y.1.1 * X.1.1)
            (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 2 else 0) =
        ((Matrix.of fun a b => X2 a b + if a = b then
            (∑ k : Fin 3, X.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 2 else 0) *
         (Matrix.of fun a b => Y2 a b + if a = b then
            (∑ k : Fin 3, Y.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 2 else 0) -
         (Matrix.of fun a b => Y2 a b + if a = b then
            (∑ k : Fin 3, Y.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 2 else 0) *
         (Matrix.of fun a b => X2 a b + if a = b then
            (∑ k : Fin 3, X.1.1 (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) / 2 else 0)) i j
      rw [hmul2, htr_inl, zero_div, ite_self, add_zero, mat_comm_add_diag]
    · change (∑ k : Fin 3, (X.1.1 * Y.1.1 - Y.1.1 * X.1.1)
          (Sum.inl k.castSucc.castSucc) (Sum.inl k.castSucc.castSucc)) = _
      rw [htr_inl]
      change (0 : ℝ) =
        (∑ k : Fin 3, (wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) *
        (∑ k : Fin 3, (wittGrade0_equiv_gl5 ⟨Y.1, Y.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) -
        (∑ k : Fin 3, (wittGrade0_equiv_gl5 ⟨Y.1, Y.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc) *
        (∑ k : Fin 3, (wittGrade0_equiv_gl5 ⟨X.1, X.2.1.1⟩) k.castSucc.castSucc k.castSucc.castSucc)
      ring

theorem finrank_sl3xSl2xU1Subalgebra : Module.finrank ℝ sl3xSl2xU1Subalgebra = 12 := by
  rw [LinearEquiv.finrank_eq sl3xSl2xU1_equiv.toLinearEquiv,
    Module.finrank_prod, Module.finrank_prod,
    finrank_sl_n 3 (by decide), finrank_sl_n 2 (by decide), Module.finrank_self]

/-- Real Lie subalgebra `su(n) ⊂ Mₙ(ℂ)` of traceless skew-Hermitian matrices. -/
def suLieSubalgebra (n : ℕ) : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | X.conjTranspose = -X ∧ Matrix.trace X = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
     by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  smul_mem' := fun c {X} hX =>
    ⟨by
      change (c • X).conjTranspose = -(c • X)
      ext i j
      have h := congrFun (congrFun hX.1 i) j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
        Complex.real_smul] at h ⊢
      simp [Complex.conj_ofReal, h],
     by rw [Matrix.trace_smul, hX.2, smul_zero]⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨?_, ?_⟩
    · change (X * Y - Y * X).conjTranspose = -(X * Y - Y * X)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hX.1, hY.1]
      simp [neg_mul, mul_neg]
    · change Matrix.trace (X * Y - Y * X) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Helper equivalence `(Fin (n - 1) → ℝ) × (skewUpperPair n → ℂ) ≃ₗ[ℝ] suLieSubalgebra n`
for `0 < n`, certifying `dim su(n) = n² - 1`. -/
def suCoordEquiv (n : ℕ) (hn : 0 < n) :
    ((Fin (n - 1) → ℝ) × (skewUpperPair n → ℂ)) ≃ₗ[ℝ] suLieSubalgebra n where
  toFun p :=
    let last : ℝ := -(∑ k : Fin (n - 1), p.1 k)
    let diagIm : Fin n → ℝ := fun i =>
      if hi : i.1 < n - 1 then p.1 ⟨i.1, hi⟩ else last
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      if hij : i < j then p.2 ⟨(i, j), hij⟩
      else if hji : j < i then -star (p.2 ⟨(j, i), hji⟩)
      else Complex.I * (diagIm i : ℂ)
    ⟨M, by
      refine ⟨?_, ?_⟩
      · ext i j
        rcases lt_trichotomy i j with hij | rfl | hij
        · simp [M, hij, not_lt_of_gt hij]
        · simp [M, Complex.conj_I]
        · simp [M, hij, not_lt_of_gt hij]
      · change ∑ i : Fin n, M i i = 0
        have hdiag : ∀ i : Fin n, M i i = Complex.I * (diagIm i : ℂ) := fun i => by
          simp [M]
        simp_rw [hdiag, ← Finset.mul_sum]
        have hsum : (∑ i : Fin n, (diagIm i : ℂ)) = 0 := by
          norm_cast
          have hfin : (∑ i : Fin n, diagIm i) =
              (∑ k : Fin (n - 1), p.1 k) + last := by
            have hbi : (∑ i : Fin n, diagIm i) =
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < n - 1), diagIm i) +
                (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.1 < n - 1), diagIm i) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            rw [hbi]
            have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < n - 1), diagIm i) =
                ∑ k : Fin (n - 1), p.1 k := by
              refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
              · intro k _
                refine ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
              · intro i hi
                have hi' := (Finset.mem_filter.mp hi).2
                simp [diagIm, hi']
            have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬i.1 < n - 1), diagIm i) =
                last := by
              have hsing : Finset.univ.filter (fun i : Fin n => ¬i.1 < n - 1) =
                  {⟨n - 1, by omega⟩} := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_singleton, Fin.ext_iff]; omega
              rw [hsing, Finset.sum_singleton]
              simp [diagIm]
            rw [h1, h2]
          rw [hfin, add_neg_cancel]
        rw [hsum, mul_zero]⟩
  invFun X :=
    (fun k => (X.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).im,
     fun q => X.1 q.1.1 q.1.2)
  left_inv p := by
    refine Prod.ext (funext fun k => ?_) (funext fun q => ?_)
    · dsimp only
      simp [Matrix.of_apply, k.2]
    · dsimp only
      simp [Matrix.of_apply, q.2]
      exact congrArg p.2 (Subtype.ext rfl)
  right_inv X := by
    apply Subtype.ext; ext i j
    have hH := X.2.1
    have hT := X.2.2
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij]
    · have hii : star (X.1 i i) = -(X.1 i i) := congrFun (congrFun hH i) i
      have hre : (X.1 i i).re = 0 := by
        have hre0 := congrArg Complex.re hii
        simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre0
        exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp hre0)
      by_cases hi : i.1 < n - 1
      · simp [hi, Complex.ext_iff, hre]
      · have hi1 : i.1 = n - 1 := by have := i.2; omega
        have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext hi1
        have hre' : (X.1 ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩).re = 0 := hi_eq ▸ hre
        rw [hi_eq]
        have htr : ∑ m : Fin n, (X.1 m m).im = 0 := by
          have := congrArg Complex.im hT
          simpa [Matrix.trace, Matrix.diag] using this
        have hsplit : (∑ m : Fin n, (X.1 m m).im) =
            (∑ k : Fin (n - 1), (X.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).im) +
              (X.1 ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩).im := by
          have hbi := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
            (fun m => m.1 < n - 1) (fun m => (X.1 m m).im)).symm
          rw [hbi]
          congr 1
          · refine Finset.sum_bij (fun m hm => ⟨m.1, (Finset.mem_filter.mp hm).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
            · intro k _
              exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
            · intro m _; rfl
          · have hsing : Finset.univ.filter (fun m : Fin n => ¬m.1 < n - 1) =
                {⟨n - 1, by omega⟩} := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Fin.ext_iff]; omega
            rw [hsing, Finset.sum_singleton]
        rw [hsplit] at htr
        have him : -(∑ k : Fin (n - 1), (X.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).im) =
            (X.1 ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩).im :=
          (eq_neg_of_add_eq_zero_right htr).symm
        simp [Complex.ext_iff, hre', him]
    · have hij_star := congrFun (congrFun hH i) j
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hij_star
      simp [hij, not_lt_of_gt hij]
      rw [← Complex.star_def, hij_star, neg_neg]
  map_add' p q := by
    apply Subtype.ext; ext i j
    simp only [AddMemClass.coe_add, Matrix.add_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij, dite_true, Prod.snd_add]; rfl
    · simp only [lt_irrefl, dite_false, Prod.fst_add, Pi.add_apply, Finset.sum_add_distrib]
      by_cases hi : i.1 < n - 1 <;>
        simp [hi, Complex.ofReal_add, Complex.ofReal_neg, mul_add]
      ring
    · simp only [not_lt_of_gt hij, hij, dite_false, dite_true, Prod.snd_add]
      change -(star (p.2 ⟨(j, i), hij⟩ + q.2 ⟨(j, i), hij⟩)) =
        -(star (p.2 ⟨(j, i), hij⟩)) + -(star (q.2 ⟨(j, i), hij⟩))
      rw [star_add, neg_add]
  map_smul' c p := by
    apply Subtype.ext; ext i j
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij, dite_true, Prod.smul_snd]; rfl
    · simp only [lt_irrefl, dite_false, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
        Complex.real_smul, ← Finset.mul_sum]
      by_cases hi : i.1 < n - 1 <;>
        simp [hi, Complex.ofReal_mul, Complex.ofReal_neg, mul_neg]
      · exact mul_left_comm _ _ _
      · exact mul_left_comm _ _ _
    · simp only [not_lt_of_gt hij, hij, dite_false, dite_true, Prod.smul_snd]
      change -star (c • p.2 ⟨(j, i), hij⟩) = c • (-star (p.2 ⟨(j, i), hij⟩))
      simp [Complex.real_smul, star_mul']

theorem finrank_suLieSubalgebra_3 : Module.finrank ℝ (suLieSubalgebra 3) = 8 := by
  rw [← LinearEquiv.finrank_eq (suCoordEquiv 3 (by decide)),
    Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard1 : Fintype.card (Fin (3 - 1)) = 2 := by decide
  have hcard2 : Fintype.card (skewUpperPair 3) = 3 := by decide
  rw [hcard1, hcard2]
  norm_num

theorem finrank_suLieSubalgebra_2 : Module.finrank ℝ (suLieSubalgebra 2) = 3 := by
  rw [← LinearEquiv.finrank_eq (suCoordEquiv 2 (by decide)),
    Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard1 : Fintype.card (Fin (2 - 1)) = 1 := by decide
  have hcard2 : Fintype.card (skewUpperPair 2) = 1 := by decide
  rw [hcard1, hcard2]
  norm_num

/-- Weak-hypercharge generator `Y = diag(2i, 2i, 2i, -3i, -3i)` inside `su(5) ≤ sl(5, ℂ)`. -/
def smHyperchargeMat5C : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal fun i : Fin 5 =>
    if i.1 < 3 then (2 : ℂ) * Complex.I else (-3 : ℂ) * Complex.I

theorem smHyperchargeMat5C_mem : smHyperchargeMat5C ∈ suLieSubalgebra 5 := by
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, smHyperchargeMat5C,
        Matrix.diagonal_apply, ite_true]
      split_ifs <;> simp [Complex.conj_I]
    · simp [smHyperchargeMat5C, hij, Ne.symm hij]
  · simp [smHyperchargeMat5C, Matrix.trace, Matrix.diag, Fin.sum_univ_five]
    ring

/-- Real Lie algebra embedding `su(3) × su(2) × u(1) →ₗ⁅ℝ⁆ su(5) ≤ sl(5, ℂ)` (`finrank = 12`). -/
def su3_su2_u1_in_su5Hom :
    (suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ) →ₗ⁅ℝ⁆ suLieSubalgebra 5 where
  toFun p :=
    let M : Matrix (Fin 5) (Fin 5) ℂ := Matrix.of fun i j =>
      (if hi : i.1 < 3 then
        if hj : j.1 < 3 then p.1.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if hj : j.1 < 3 then 0
      else p.2.1.1 ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩) +
      p.2.2 • smHyperchargeMat5C i j
    ⟨M, by
      refine ⟨?_, ?_⟩
      · ext i j
        have h1 : ∀ a b : Fin 3, star (p.1.1 b a) = -p.1.1 a b := fun a b =>
          congrFun (congrFun p.1.2.1 a) b
        have h2 : ∀ a b : Fin 2, star (p.2.1.1 b a) = -p.2.1.1 a b := fun a b =>
          congrFun (congrFun p.2.1.2.1 a) b
        simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, M, Matrix.of_apply,
          smHyperchargeMat5C, Matrix.diagonal_apply, Complex.real_smul]
        by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
        · by_cases hij : j = i
          · subst hij
            simp [hi, Complex.conj_I, h1 ⟨j.1, hi⟩ ⟨j.1, hi⟩]; ring
          · simp [hi, hj, hij, Ne.symm hij, h1 ⟨i.1, hi⟩ ⟨j.1, hj⟩]
        · have hij : j ≠ i := fun h => hj (h ▸ hi)
          simp [hi, hj, hij, Ne.symm hij]
        · have hij : j ≠ i := fun h => hi (h ▸ hj)
          simp [hi, hj, hij, Ne.symm hij]
        · by_cases hij : j = i
          · subst hij
            simp [hi, Complex.conj_I, h2 ⟨j.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩]; ring
          · simp [hi, hj, hij, Ne.symm hij, h2 ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩]
      · have h1 : (∑ i : Fin 3, p.1.1 i i) = 0 := p.1.2.2
        have h2 : (∑ i : Fin 2, p.2.1.1 i i) = 0 := p.2.1.2.2
        change ∑ i : Fin 5, M i i = 0
        simp only [M, Matrix.of_apply, smHyperchargeMat5C, Matrix.diagonal_apply,
          ite_true, Complex.real_smul]
        have h0 : (⟨(0 : Fin 5).1, by decide⟩ : Fin 3) = 0 := rfl
        have h1' : (⟨(1 : Fin 5).1, by decide⟩ : Fin 3) = 1 := rfl
        have h2' : (⟨(2 : Fin 5).1, by decide⟩ : Fin 3) = 2 := rfl
        have h3' : (⟨(3 : Fin 5).1 - 3, by decide⟩ : Fin 2) = 0 := rfl
        have h4' : (⟨(4 : Fin 5).1 - 3, by decide⟩ : Fin 2) = 1 := rfl
        have hsplit2 : (∑ i : Fin 5, ((if hi : i.1 < 3 then
            (if _ : i.1 < 3 then p.1.1 ⟨i.1, hi⟩ ⟨i.1, hi⟩ else 0)
            else if _ : i.1 < 3 then 0
            else p.2.1.1 ⟨i.1 - 3, by omega⟩ ⟨i.1 - 3, by omega⟩) +
            (p.2.2 : ℂ) * if i.1 < 3 then 2 * Complex.I else -3 * Complex.I)) =
            (∑ i : Fin 3, p.1.1 i i) + (∑ i : Fin 2, p.2.1.1 i i) +
            (∑ i : Fin 5, (p.2.2 : ℂ) * if i.1 < 3 then 2 * Complex.I else -3 * Complex.I) := by
          simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue]
          have hb0 : (0 : Fin 5).1 < 3 := by decide
          have hb1 : (1 : Fin 5).1 < 3 := by decide
          have hb2 : (2 : Fin 5).1 < 3 := by decide
          have hb3 : ¬(3 : Fin 5).1 < 3 := by decide
          have hb4 : ¬(4 : Fin 5).1 < 3 := by decide
          simp only [hb0, hb1, hb2, hb3, hb4, dite_true, dite_false, ite_true, ite_false,
            h0, h1', h2', h3', h4']
          ring
        rw [hsplit2, h1, h2, zero_add, zero_add]
        simp only [Fin.sum_univ_five]
        have hb0 : (0 : Fin 5).1 < 3 := by decide
        have hb1 : (1 : Fin 5).1 < 3 := by decide
        have hb2 : (2 : Fin 5).1 < 3 := by decide
        have hb3 : ¬(3 : Fin 5).1 < 3 := by decide
        have hb4 : ¬(4 : Fin 5).1 < 3 := by decide
        simp only [hb0, hb1, hb2, hb3, hb4, ite_true, ite_false]
        ring⟩
  map_add' p q := by
    apply Subtype.ext; ext i j
    simp only [AddMemClass.coe_add, Matrix.add_apply, Matrix.of_apply,
      smHyperchargeMat5C, Matrix.diagonal_apply, Complex.real_smul, Prod.fst_add,
      Prod.snd_add, Complex.ofReal_add]
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3 <;> simp [hi, hj] <;> split_ifs <;> ring
  map_smul' c p := by
    apply Subtype.ext; ext i j
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, smHyperchargeMat5C,
      Matrix.diagonal_apply, Complex.real_smul, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Complex.ofReal_mul]
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3 <;> simp [hi, hj] <;> split_ifs <;> ring
  map_lie' {p q} := by
    apply Subtype.ext; ext i j
    simp only [LieSubalgebra.coe_bracket, Ring.lie_def]
    let entry : (suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ) → Fin 5 → Fin 5 → ℂ := fun r a b =>
      (if ha : a.1 < 3 then
        if hb : b.1 < 3 then r.1.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
      else if hb : b.1 < 3 then 0
      else r.2.1.1 ⟨a.1 - 3, by omega⟩ ⟨b.1 - 3, by omega⟩) +
      r.2.2 • smHyperchargeMat5C a b
    have hcomm3 : ∀ (A B : Matrix (Fin 3) (Fin 3) ℂ) (c d : ℂ),
        (A + c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (B + d • 1) -
        (B + d • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (A + c • 1) = A * B - B * A := fun A B c d => by
      have exp : ∀ (M N : Matrix (Fin 3) (Fin 3) ℂ) (u v : ℂ),
          (M + u • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * (N + v • 1) =
            M * N + v • M + u • N + (u * v) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := fun M N u v => by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
        abel
      rw [exp A B c d, exp B A d c, mul_comm d c]
      abel
    have hcomm2 : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (c d : ℂ),
        (A + c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (B + d • 1) -
        (B + d • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (A + c • 1) = A * B - B * A := fun A B c d => by
      have exp : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ) (u v : ℂ),
          (M + u • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (N + v • 1) =
            M * N + v • M + u • N + (u * v) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun M N u v => by
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul]
        abel
      rw [exp A B c d, exp B A d c, mul_comm d c]
      abel
    change entry ⁅p, q⁆ i j =
      (Matrix.of (entry p) * Matrix.of (entry q) -
        Matrix.of (entry q) * Matrix.of (entry p)) i j
    symm
    have hlt_zero : ∀ (r : suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ) (a b : Fin 5),
        a.1 < 3 → ¬b.1 < 3 → entry r a b = 0 := fun r a b ha hb => by
      have hne : a ≠ b := fun h => hb (h ▸ ha)
      simp [entry, ha, hb, smHyperchargeMat5C, hne]
    have hge_zero : ∀ (r : suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ) (a b : Fin 5),
        ¬a.1 < 3 → b.1 < 3 → entry r a b = 0 := fun r a b ha hb => by
      have hne : a ≠ b := fun h => ha (h ▸ hb)
      simp [entry, ha, hb, smHyperchargeMat5C, hne]
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
    · have hmul3 : ∀ r s : suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ,
          (Matrix.of (entry r) * Matrix.of (entry s)) i j =
            ((r.1.1 + ((r.2.2 : ℂ) * (2 * Complex.I)) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
             (s.1.1 + ((s.2.2 : ℂ) * (2 * Complex.I)) • 1)) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
        intro r s
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply]
        rw [← (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
          (fun x => x.1 < 3) (fun x => entry r i x * entry s x j))]
        have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬x.1 < 3),
            entry r i x * entry s x j = 0 :=
          Finset.sum_eq_zero fun x hx => by
            rw [hlt_zero r i x hi (Finset.mem_filter.mp hx).2, zero_mul]
        rw [hz, add_zero, Matrix.mul_apply]
        refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
        · intro y _; exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          have heq1 : (⟨i.1, hi⟩ : Fin 3) = ⟨x.1, hx'⟩ ↔ i = x := by
            simp only [Fin.ext_iff]
          have heq2 : (⟨x.1, hx'⟩ : Fin 3) = ⟨j.1, hj⟩ ↔ x = j := by
            simp only [Fin.ext_iff]
          simp [entry, hi, hx', hj, smHyperchargeMat5C, Matrix.diagonal_apply,
            Complex.real_smul, Matrix.one_apply, heq1, heq2]
      rw [Matrix.sub_apply, hmul3 p q, hmul3 q p, ← Matrix.sub_apply, hcomm3]
      simp only [entry, hi, hj, dite_true]
      rw [show (⁅p, q⁆ : suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ).1.1 =
            p.1.1 * q.1.1 - q.1.1 * p.1.1 from rfl,
          show (⁅p, q⁆ : suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ).2.2 = 0 from by
            change p.2.2 * q.2.2 - q.2.2 * p.2.2 = 0; ring,
          zero_smul, add_zero, Matrix.sub_apply]
    · have hz : ∀ r s, (Matrix.of (entry r) * Matrix.of (entry s)) i j = 0 := fun r s => by
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply]
        exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : x.1 < 3
          · rw [hlt_zero s x j hx hj, mul_zero]
          · rw [hlt_zero r i x hi hx, zero_mul]
      rw [Matrix.sub_apply, hz p q, hz q p, sub_zero, hlt_zero _ i j hi hj]
    · have hz : ∀ r s, (Matrix.of (entry r) * Matrix.of (entry s)) i j = 0 := fun r s => by
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply]
        exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : x.1 < 3
          · rw [hge_zero r i x hi hx, zero_mul]
          · rw [hge_zero s x j hx hj, mul_zero]
      rw [Matrix.sub_apply, hz p q, hz q p, sub_zero, hge_zero _ i j hi hj]
    · have hmul2 : ∀ r s : suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ,
          (Matrix.of (entry r) * Matrix.of (entry s)) i j =
            ((r.2.1.1 + ((r.2.2 : ℂ) * (-3 * Complex.I)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
             (s.2.1.1 + ((s.2.2 : ℂ) * (-3 * Complex.I)) • 1))
              ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ := by
        intro r s
        rw [Matrix.mul_apply]
        simp only [Matrix.of_apply]
        rw [← (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
          (fun x => ¬x.1 < 3) (fun x => entry r i x * entry s x j))]
        have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬¬x.1 < 3),
            entry r i x * entry s x j = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hx' : x.1 < 3 := by simpa using (Finset.mem_filter.mp hx).2
            rw [hge_zero r i x hi hx', zero_mul]
        rw [hz, add_zero, Matrix.mul_apply]
        refine Finset.sum_bij (fun x hx => ⟨x.1 - 3, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          apply Fin.ext
          have := congrArg Fin.val hab
          simp only at this
          omega
        · intro y _; refine ⟨⟨3 + y.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
          apply Fin.ext; simp
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          have heq1 : (⟨i.1 - 3, by omega⟩ : Fin 2) = ⟨x.1 - 3, by omega⟩ ↔ i = x := by
            simp only [Fin.ext_iff]; constructor <;> intro h <;> omega
          have heq2 : (⟨x.1 - 3, by omega⟩ : Fin 2) = ⟨j.1 - 3, by omega⟩ ↔ x = j := by
            simp only [Fin.ext_iff]; constructor <;> intro h <;> omega
          simp [entry, hi, hx', hj, smHyperchargeMat5C, Matrix.diagonal_apply,
            Complex.real_smul, Matrix.one_apply, heq1, heq2]
          split_ifs <;> ring
      rw [Matrix.sub_apply, hmul2 p q, hmul2 q p, ← Matrix.sub_apply, hcomm2]
      simp only [entry, hi, hj, dite_false]
      rw [show (⁅p, q⁆ : suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ).2.1.1 =
            p.2.1.1 * q.2.1.1 - q.2.1.1 * p.2.1.1 from rfl,
          show (⁅p, q⁆ : suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ).2.2 = 0 from by
            change p.2.2 * q.2.2 - q.2.2 * p.2.2 = 0; ring,
          zero_smul, add_zero, Matrix.sub_apply]

theorem su3_su2_u1_in_su5Hom_injective : Function.Injective su3_su2_u1_in_su5Hom := by
  intro p q hpq
  have hpqM := congrArg Subtype.val hpq
  have h1 : p.1 = q.1 := by
    have hdiag : ∀ i : Fin 3,
        (p.1.1 i i - q.1.1 i i) = ((q.2.2 - p.2.2 : ℝ) : ℂ) * ((2 : ℂ) * Complex.I) := fun i => by
      have hi := congrFun (congrFun hpqM ⟨i.1, by omega⟩) ⟨i.1, by omega⟩
      have hi3 : (⟨i.1, by omega⟩ : Fin 5).1 < 3 := i.2
      simp only [su3_su2_u1_in_su5Hom, LieHom.coe_mk, Matrix.of_apply, smHyperchargeMat5C,
        Matrix.diagonal_apply, Complex.real_smul, hi3, dite_true, ite_true] at hi
      push_cast; linear_combination hi
    have htr : Matrix.trace (p.1.1 - q.1.1) = 0 := by
      rw [Matrix.trace_sub, p.1.2.2, q.1.2.2, sub_self]
    have hdiff : ((q.2.2 - p.2.2 : ℝ) : ℂ) = 0 := by
      have hs : ∑ i : Fin 3, (p.1.1 i i - q.1.1 i i) =
          3 * (((q.2.2 - p.2.2 : ℝ) : ℂ) * ((2 : ℂ) * Complex.I)) := by
        simp [hdiag]
      change ∑ i : Fin 3, (p.1.1 - q.1.1) i i = 0 at htr
      simp only [Matrix.sub_apply] at htr
      rw [hs] at htr
      have hne : (3 : ℂ) * ((2 : ℂ) * Complex.I) ≠ 0 := by
        intro hc
        have := congrArg Complex.im hc
        norm_num at this
      exact mul_eq_zero.mp (by push_cast at htr ⊢; linear_combination htr) |>.resolve_right hne
    have h22 : p.2.2 = q.2.2 := by
      have := congrArg Complex.re hdiff
      simp at this
      linarith
    apply Subtype.ext; ext i j
    have hij := congrFun (congrFun hpqM ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
    have hi3 : (⟨i.1, by omega⟩ : Fin 5).1 < 3 := i.2
    have hj3 : (⟨j.1, by omega⟩ : Fin 5).1 < 3 := j.2
    simp only [su3_su2_u1_in_su5Hom, LieHom.coe_mk, Matrix.of_apply, smHyperchargeMat5C,
      Matrix.diagonal_apply, Complex.real_smul, hi3, hj3, dite_true, h22] at hij
    linear_combination hij
  have h22 : p.2.2 = q.2.2 := by
    have h00 := congrFun (congrFun hpqM 0) 0
    have h03 : (0 : Fin 5).1 < 3 := by decide
    have h00eq : p.1.1 ⟨(0 : Fin 5).1, h03⟩ ⟨(0 : Fin 5).1, h03⟩ =
        q.1.1 ⟨(0 : Fin 5).1, h03⟩ ⟨(0 : Fin 5).1, h03⟩ := by rw [h1]
    simp only [su3_su2_u1_in_su5Hom, LieHom.coe_mk, Matrix.of_apply, smHyperchargeMat5C,
      Matrix.diagonal_apply, Complex.real_smul, h03, dite_true, ite_true] at h00
    rw [h00eq] at h00
    have him := congrArg Complex.im h00
    simp at him
    linarith
  have h21 : p.2.1 = q.2.1 := by
    apply Subtype.ext; ext i j
    have hij := congrFun (congrFun hpqM ⟨3 + i.1, by omega⟩) ⟨3 + j.1, by omega⟩
    simp only [su3_su2_u1_in_su5Hom, LieHom.coe_mk, Matrix.of_apply, smHyperchargeMat5C,
      Matrix.diagonal_apply, Complex.real_smul, h22] at hij
    have hn1 : ¬(3 + i.1 < 3) := by omega
    have hn2 : ¬(3 + j.1 < 3) := by omega
    simp [hn1, hn2] at hij
    linear_combination hij
  exact Prod.ext h1 (Prod.ext h21 h22)

/-- Real Lie subalgebra `sl(5, ℂ)` viewed as a real Lie subalgebra of `M₅(ℂ)`. -/
def sl5ComplexAsRealLieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 5) (Fin 5) ℂ) where
  carrier := {X | Matrix.trace X = 0}
  zero_mem' := by simp
  add_mem' := fun {X Y} hX hY => by
    change Matrix.trace (X + Y) = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  smul_mem' := fun c {X} hX => by
    change Matrix.trace (c • X) = 0
    rw [Matrix.trace_smul, hX, smul_zero]
  lie_mem' := fun {X Y} _ _ => by
    change Matrix.trace (X * Y - Y * X) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Real Lie subalgebra `su3_su2_u1_in_sl5C` inside `sl(5, ℂ)` (viewed over `ℝ`), `finrank = 12`. -/
def su3_su2_u1_in_sl5C :
    (suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ) →ₗ⁅ℝ⁆ sl5ComplexAsRealLieSubalgebra where
  toFun p := ⟨(su3_su2_u1_in_su5Hom p).1, (su3_su2_u1_in_su5Hom p).2.2⟩
  map_add' p q := by
    apply Subtype.ext
    exact congrArg (fun Z : suLieSubalgebra 5 => Z.1) (su3_su2_u1_in_su5Hom.map_add p q)
  map_smul' c p := by
    apply Subtype.ext
    exact congrArg (fun Z : suLieSubalgebra 5 => Z.1) (su3_su2_u1_in_su5Hom.map_smul c p)
  map_lie' {p q} := by
    apply Subtype.ext
    exact congrArg (fun Z : suLieSubalgebra 5 => Z.1) (su3_su2_u1_in_su5Hom.map_lie (x := p) (y := q))

theorem su3_su2_u1_in_sl5C_injective : Function.Injective su3_su2_u1_in_sl5C := by
  intro p q hpq
  apply su3_su2_u1_in_su5Hom_injective
  apply Subtype.ext
  exact congrArg (fun Z : sl5ComplexAsRealLieSubalgebra => Z.1) hpq

/-- Generic `ℝ`-linear equivalence sending `skewAdjointMatricesLieSubalgebra (Matrix.diagonal s)`
to ordinary skew-symmetric matrices `skewAdjointMatricesLieSubalgebra 1` when `∀ i, s i * s i = 1`. -/
def skewDiagonalEquivSkewOne {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1) :
    skewAdjointMatricesLieSubalgebra (Matrix.diagonal s) ≃ₗ[ℝ]
      skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ) where
  toFun A := ⟨Matrix.diagonal s * A.1, by
    rw [mem_skewAdjoint_iff_add_eq_zero, Matrix.mul_one, Matrix.one_mul,
      Matrix.transpose_mul, Matrix.diagonal_transpose]
    exact (mem_skewAdjoint_iff_add_eq_zero (Matrix.diagonal s) A.1).mp A.2⟩
  invFun B := ⟨Matrix.diagonal s * B.1, by
    rw [mem_skewAdjoint_iff_add_eq_zero]
    have hsq : Matrix.diagonal s * Matrix.diagonal s = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.mul_apply, Matrix.one_apply, hs, hij]
    have hB := (mem_skewAdjoint_iff_add_eq_zero 1 B.1).mp B.2
    simp only [Matrix.mul_one, Matrix.one_mul] at hB
    calc (Matrix.diagonal s * B.1)ᵀ * Matrix.diagonal s +
          Matrix.diagonal s * (Matrix.diagonal s * B.1)
        = B.1ᵀ * (Matrix.diagonal s * Matrix.diagonal s) +
          (Matrix.diagonal s * Matrix.diagonal s) * B.1 := by
          rw [Matrix.transpose_mul, Matrix.diagonal_transpose, mul_assoc, mul_assoc]
      _ = B.1ᵀ + B.1 := by rw [hsq, Matrix.mul_one, Matrix.one_mul]
      _ = 0 := hB⟩
  left_inv A := by
    apply Subtype.ext
    dsimp only
    have hsq : Matrix.diagonal s * Matrix.diagonal s = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.mul_apply, Matrix.one_apply, hs, hij]
    rw [← mul_assoc, hsq, Matrix.one_mul]
  right_inv B := by
    apply Subtype.ext
    dsimp only
    have hsq : Matrix.diagonal s * Matrix.diagonal s = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.mul_apply, Matrix.one_apply, hs, hij]
    rw [← mul_assoc, hsq, Matrix.one_mul]
  map_add' A B := by apply Subtype.ext; simp [Matrix.mul_add]
  map_smul' c A := by apply Subtype.ext; dsimp only; rw [SetLike.val_smul, Matrix.mul_smul]; rfl

/-- Lorentz metric `η₃,₁ = diag(1, 1, 1, -1)` on `Fin 4`. -/
def sign31 : Fin 4 → ℝ := ![1, 1, 1, -1]

def eta31Mat4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal sign31

/-- Anti-de Sitter metric `η₃,₂ = diag(1, 1, 1, -1, -1)` on `Fin 5`. -/
def sign32 : Fin 5 → ℝ := ![1, 1, 1, -1, -1]

def eta32Mat5 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.diagonal sign32

private def topLeft4 (M : Mat55Witt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => M (Sum.inl i.castSucc) (Sum.inl j.castSucc)

private theorem topLeft4_add (M N : Mat55Witt) :
    topLeft4 (M + N) = topLeft4 M + topLeft4 N := rfl

private theorem topLeft4_smul (c : ℝ) (M : Mat55Witt) :
    topLeft4 (c • M) = c • topLeft4 M := rfl

private theorem topLeft4_lie_gl4 {X Y : so55Witt55Lie}
    (hX : X ∈ gl4WittSubalgebra) (hY : Y ∈ gl4WittSubalgebra) :
    topLeft4 ⁅X, Y⁆.1 = ⁅topLeft4 X.1, topLeft4 Y.1⁆ := by
  ext i j
  change (X.1 * Y.1 - Y.1 * X.1) (Sum.inl i.castSucc) (Sum.inl j.castSucc) =
    (topLeft4 X.1 * topLeft4 Y.1 - topLeft4 Y.1 * topLeft4 X.1) i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    hX.1.1, hX.1.2, hY.1.1, hY.1.2, mul_zero, Finset.sum_const_zero, add_zero]
  fin_cases i <;> fin_cases j <;>
    simp [topLeft4, Fin.sum_univ_five, Fin.sum_univ_four, Fin.castSucc,
      hX.2.1, hX.2.2, hY.2.1, hY.2.2]

/-- `so(3,1)` embedded inside `gl4WittSubalgebra ≤ wittGrade0Subalgebra ⊂ so(5,5)` (`finrank = 6`). -/
def so31InWittLevi : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | X ∈ gl4WittSubalgebra ∧
    (topLeft4 X.1)ᵀ * eta31Mat4 + eta31Mat4 * topLeft4 X.1 = 0}
  zero_mem' := ⟨gl4WittSubalgebra.zero_mem, by
    change (topLeft4 0)ᵀ * eta31Mat4 + eta31Mat4 * topLeft4 0 = 0
    have hz : topLeft4 0 = 0 := rfl
    rw [hz, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨gl4WittSubalgebra.add_mem hX.1 hY.1, by
      change (topLeft4 (X.1 + Y.1))ᵀ * eta31Mat4 + eta31Mat4 * topLeft4 (X.1 + Y.1) = 0
      rw [topLeft4_add, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      calc (topLeft4 X.1)ᵀ * eta31Mat4 + (topLeft4 Y.1)ᵀ * eta31Mat4 +
            (eta31Mat4 * topLeft4 X.1 + eta31Mat4 * topLeft4 Y.1)
          = ((topLeft4 X.1)ᵀ * eta31Mat4 + eta31Mat4 * topLeft4 X.1) +
            ((topLeft4 Y.1)ᵀ * eta31Mat4 + eta31Mat4 * topLeft4 Y.1) := by abel
        _ = 0 + 0 := by rw [hX.2, hY.2]
        _ = 0 := add_zero 0⟩
  smul_mem' := fun c {X} hX =>
    ⟨gl4WittSubalgebra.smul_mem c hX.1, by
      change (topLeft4 (c • X.1))ᵀ * eta31Mat4 + eta31Mat4 * topLeft4 (c • X.1) = 0
      rw [topLeft4_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
        hX.2, smul_zero]⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨gl4WittSubalgebra.lie_mem hX.1 hY.1, ?_⟩
    rw [topLeft4_lie_gl4 hX.1 hY.1]
    have hmem := (skewAdjointMatricesLieSubalgebra eta31Mat4).lie_mem
      ((mem_skewAdjoint_iff_add_eq_zero _ _).mpr hX.2)
      ((mem_skewAdjoint_iff_add_eq_zero _ _).mpr hY.2)
    exact (mem_skewAdjoint_iff_add_eq_zero _ _).mp hmem

theorem so31InWittLevi_le_gl4 : so31InWittLevi ≤ gl4WittSubalgebra := fun _ h => h.1

def so31InWittLevi_equiv :
    so31InWittLevi ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta31Mat4 where
  toFun X := ⟨topLeft4 X.1.1, (mem_skewAdjoint_iff_add_eq_zero _ _).mpr X.2.2⟩
  invFun A :=
    let X0 : gl4WittSubalgebra := gl4Witt_equiv_gl4.symm A.1
    ⟨X0.1, ⟨X0.2, by
      have hA := (mem_skewAdjoint_iff_add_eq_zero eta31Mat4 A.1).mp A.2
      have htop : topLeft4 X0.1.1 = A.1 := by
        ext i j; exact congrFun (congrFun (gl4Witt_equiv_gl4.right_inv A.1) i) j
      rw [htop]
      exact hA⟩⟩
  left_inv X := by
    apply Subtype.ext
    have h := congrArg (fun M : gl4WittSubalgebra => M.1)
      (gl4Witt_equiv_gl4.left_inv ⟨X.1, X.2.1⟩)
    exact h
  right_inv A := by
    apply Subtype.ext
    exact gl4Witt_equiv_gl4.right_inv A.1
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' {X Y} := by apply Subtype.ext; exact topLeft4_lie_gl4 X.2.1 Y.2.1

theorem finrank_so31InWittLevi : Module.finrank ℝ so31InWittLevi = 6 := by
  have hs : ∀ i : Fin 4, sign31 i * sign31 i = 1 := fun i => by
    fin_cases i <;> simp [sign31]
  rw [LinearEquiv.finrank_eq so31InWittLevi_equiv.toLinearEquiv]
  change Module.finrank ℝ (skewAdjointMatricesLieSubalgebra (Matrix.diagonal sign31)) = 6
  rw [LinearEquiv.finrank_eq (skewDiagonalEquivSkewOne sign31 hs),
    finrank_skewAdjoint_one_4]

/-- `so(3,2)` embedded inside `sl5WittSubalgebra ≤ wittGrade0Subalgebra ⊂ so(5,5)` (`finrank = 10`). -/
def so32InWittLevi : LieSubalgebra ℝ so55Witt55Lie where
  carrier := {X | X ∈ wittGrade0Subalgebra ∧
    (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j))ᵀ * eta32Mat5 +
      eta32Mat5 * (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j)) = 0}
  zero_mem' := ⟨wittGrade0Subalgebra.zero_mem, by
    change (Matrix.of fun i j : Fin 5 => (0 : Mat55Witt) (Sum.inl i) (Sum.inl j))ᵀ * eta32Mat5 +
      eta32Mat5 * (Matrix.of fun i j : Fin 5 => (0 : Mat55Witt) (Sum.inl i) (Sum.inl j)) = 0
    have hz : (Matrix.of fun i j : Fin 5 => (0 : Mat55Witt) (Sum.inl i) (Sum.inl j)) = 0 := rfl
    rw [hz, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨wittGrade0Subalgebra.add_mem hX.1 hY.1, by
      have ha : (Matrix.of fun i j : Fin 5 => (X + Y).1 (Sum.inl i) (Sum.inl j)) =
          (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j)) +
          (Matrix.of fun i j : Fin 5 => Y.1 (Sum.inl i) (Sum.inl j)) := by ext i j; rfl
      rw [ha, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      calc (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j))ᵀ * eta32Mat5 +
            (Matrix.of fun i j : Fin 5 => Y.1 (Sum.inl i) (Sum.inl j))ᵀ * eta32Mat5 +
            (eta32Mat5 * (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j)) +
            eta32Mat5 * (Matrix.of fun i j : Fin 5 => Y.1 (Sum.inl i) (Sum.inl j)))
          = ((Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j))ᵀ * eta32Mat5 +
              eta32Mat5 * (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j))) +
            ((Matrix.of fun i j : Fin 5 => Y.1 (Sum.inl i) (Sum.inl j))ᵀ * eta32Mat5 +
              eta32Mat5 * (Matrix.of fun i j : Fin 5 => Y.1 (Sum.inl i) (Sum.inl j))) := by abel
        _ = 0 + 0 := by rw [hX.2, hY.2]
        _ = 0 := add_zero 0⟩
  smul_mem' := fun c {X} hX =>
    ⟨wittGrade0Subalgebra.smul_mem c hX.1, by
      have hs : (Matrix.of fun i j : Fin 5 => (c • X).1 (Sum.inl i) (Sum.inl j)) =
          c • (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j)) := by ext i j; rfl
      rw [hs, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
        hX.2, smul_zero]⟩
  lie_mem' := fun {X Y} hX hY => by
    refine ⟨wittGrade0Subalgebra.lie_mem hX.1 hY.1, ?_⟩
    have hl : (Matrix.of fun i j : Fin 5 => ⁅X, Y⁆.1 (Sum.inl i) (Sum.inl j)) =
        ⁅wittGrade0_equiv_gl5 ⟨X, hX.1⟩, wittGrade0_equiv_gl5 ⟨Y, hY.1⟩⁆ :=
      wittGrade0_equiv_gl5.map_lie (x := ⟨X, hX.1⟩) (y := ⟨Y, hY.1⟩)
    rw [hl]
    have hmem := (skewAdjointMatricesLieSubalgebra eta32Mat5).lie_mem
      ((mem_skewAdjoint_iff_add_eq_zero _ _).mpr hX.2)
      ((mem_skewAdjoint_iff_add_eq_zero _ _).mpr hY.2)
    exact (mem_skewAdjoint_iff_add_eq_zero _ _).mp hmem

theorem so32InWittLevi_le_sl5Witt : so32InWittLevi ≤ sl5WittSubalgebra := by
  intro X hX
  refine ⟨hX.1, ?_⟩
  let A : Mat5Witt := Matrix.of fun i j => X.1 (Sum.inl i) (Sum.inl j)
  have hskew : Aᵀ * eta32Mat5 + eta32Mat5 * A = 0 := hX.2
  have hdiag : ∀ i : Fin 5, A i i = 0 := fun i => by
    have hii := congrFun (congrFun hskew i) i
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, eta32Mat5,
      Matrix.diagonal_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.zero_apply] at hii
    have hne : sign32 i ≠ 0 := by fin_cases i <;> simp [sign32]
    have : 2 * (sign32 i * A i i) = 0 := by linarith
    have : sign32 i * A i i = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hne
  change ∑ i : Fin 5, A i i = 0
  simp [hdiag]

def so32InWittLevi_equiv :
    so32InWittLevi ≃ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra eta32Mat5 where
  toFun X := ⟨wittGrade0_equiv_gl5 ⟨X.1, X.2.1⟩, (mem_skewAdjoint_iff_add_eq_zero _ _).mpr X.2.2⟩
  invFun A :=
    let X0 : wittGrade0Subalgebra := wittGrade0_equiv_gl5.symm A.1
    ⟨X0.1, ⟨X0.2, by
      have hA := (mem_skewAdjoint_iff_add_eq_zero eta32Mat5 A.1).mp A.2
      exact hA⟩⟩
  left_inv X := by
    apply Subtype.ext
    exact congrArg (fun M : wittGrade0Subalgebra => M.1) (wittGrade0_equiv_gl5.left_inv ⟨X.1, X.2.1⟩)
  right_inv A := by
    apply Subtype.ext
    exact wittGrade0_equiv_gl5.right_inv A.1
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' {X Y} := by
    apply Subtype.ext
    exact wittGrade0_equiv_gl5.map_lie (x := ⟨X.1, X.2.1⟩) (y := ⟨Y.1, Y.2.1⟩)

theorem finrank_so32InWittLevi : Module.finrank ℝ so32InWittLevi = 10 := by
  have hs : ∀ i : Fin 5, sign32 i * sign32 i = 1 := fun i => by
    fin_cases i <;> simp [sign32]
  rw [LinearEquiv.finrank_eq so32InWittLevi_equiv.toLinearEquiv]
  change Module.finrank ℝ (skewAdjointMatricesLieSubalgebra (Matrix.diagonal sign32)) = 10
  rw [LinearEquiv.finrank_eq (skewDiagonalEquivSkewOne sign32 hs),
    finrank_skewAdjoint_one_5]

/-- Orthogonal subgroup of `GL(n, ℝ)` preserving a symmetric bilinear form `eta`. -/
def etaOrthogonalSubgroup {n : ℕ} (eta : Matrix (Fin n) (Fin n) ℝ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * eta * g = eta}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh => by
    change ((g * h : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      eta * (g * h : Matrix.GeneralLinearGroup (Fin n) ℝ) = eta
    simp only [Units.val_mul, Matrix.transpose_mul]
    calc ((h : Matrix (Fin n) (Fin n) ℝ)ᵀ * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ) * eta *
          ((g : Matrix (Fin n) (Fin n) ℝ) * (h : Matrix (Fin n) (Fin n) ℝ))
        = (h : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * eta * g) * h := by noncomm_ring
      _ = (h : Matrix (Fin n) (Fin n) ℝ)ᵀ * eta * h := by rw [hg]
      _ = eta := hh
  inv_mem' := fun {g} hg => by
    change ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      eta * (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) = eta
    have hginv : (g : Matrix (Fin n) (Fin n) ℝ) *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have htinv : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        (g : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hginv, Matrix.transpose_one]
    calc ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ * eta *
          ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            ((g : Matrix (Fin n) (Fin n) ℝ)ᵀ * eta * g) *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hg]
      _ = (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            (g : Matrix (Fin n) (Fin n) ℝ)ᵀ) * eta *
            ((g : Matrix (Fin n) (Fin n) ℝ) *
            ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) := by
            noncomm_ring
      _ = eta := by rw [htinv, hginv, Matrix.one_mul, Matrix.mul_one]

/-- Group embedding `O(3,1) →* O(5,5)` via the para-Kähler `GL(4, ℝ) ≤ GL(5, ℝ)` Levi. -/
def so31ToO55Hom : etaOrthogonalSubgroup eta31Mat4 →* OrthogonalGroup55 :=
  gl4ToO55Hom.comp (etaOrthogonalSubgroup eta31Mat4).subtype

theorem so31ToO55Hom_injective : Function.Injective so31ToO55Hom :=
  gl4ToO55Hom_injective.comp Subtype.val_injective

/-- Group embedding `O(3,2) →* O(5,5)` via the para-Kähler `GL(5, ℝ)` Levi. -/
def so32ToO55Hom : etaOrthogonalSubgroup eta32Mat5 →* OrthogonalGroup55 :=
  gl5ParaKahlerLeviHom.comp (etaOrthogonalSubgroup eta32Mat5).subtype

theorem so32ToO55Hom_injective : Function.Injective so32ToO55Hom :=
  gl5ParaKahlerLeviHom_injective.comp Subtype.val_injective

/-- OpenGauss closed non-commutativity witness in `so55Witt55Lie`. -/
theorem so55Witt55_noncommutative :
    ∃ X Y : so55Witt55Lie, ⁅X, Y⁆ ≠ 0 := by
  let A : Mat5Witt := Matrix.single 0 1 1
  let B : Mat5Witt := Matrix.single 1 0 1
  refine ⟨⟨wittGrade0Mat A, wittGrade0Mat_mem A⟩, ⟨wittGrade0Mat B, wittGrade0Mat_mem B⟩, ?_⟩
  intro h
  have h00 := congrFun (congrFun (congrArg Subtype.val h) (Sum.inl 0)) (Sum.inl 0)
  simp [LieSubalgebra.coe_bracket, Ring.lie_def, wittGrade0Mat, Matrix.fromBlocks, A, B,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, Fintype.sum_sum_type] at h00

end WittThreeGradingAndLevi

section CartanDecompositionAndCompactSubgroups

abbrev so5Lie := skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 5) (Fin 5) ℝ)

/-- Compact Lie subalgebra `k = so(5) ⊕ so(5)` inside `so55SplitLie` (`finrank = 20`). -/
def compactKSubalgebra : LieSubalgebra ℝ so55SplitLie where
  carrier := {X | IsO55Even X.1}
  zero_mem' := ⟨by simp [IsO55Lie], by simp [IsEven, cartanInvolution]⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨(so55SplitLie.add_mem X.2 Y.2), by
      change cartanInvolution (X.1 + Y.1) = X.1 + Y.1
      rw [cartanInvolution_add, hX.2, hY.2]⟩
  smul_mem' := fun c {X} hX =>
    ⟨(so55SplitLie.smul_mem c X.2), by
      change cartanInvolution (c • X.1) = c • X.1
      unfold cartanInvolution
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg (c • ·) hX.2⟩
  lie_mem' := fun {X Y} hX hY => o55_even_even hX hY

/-- Lie algebra isomorphism linking `compactKSubalgebra` with `O55CartanClassification.so55EvenSubalgebra`. -/
def compactK_equiv_so55Even : compactKSubalgebra ≃ₗ⁅ℝ⁆ so55EvenSubalgebra where
  toFun X := ⟨⟨X.1.1, (mem_so55Mat55_iff X.1.1).mpr X.1.2⟩, X.2⟩
  invFun Y := ⟨⟨Y.1.1, (mem_so55Mat55_iff Y.1.1).mp Y.1.2⟩, Y.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := Subtype.ext (Subtype.ext rfl)

/-- Lie algebra isomorphism `compactKSubalgebra ≃ₗ⁅ℝ⁆ so5Lie × so5Lie`. -/
def compactK_equiv_so5_prod_so5 : compactKSubalgebra ≃ₗ⁅ℝ⁆ (so5Lie × so5Lie) where
  toFun X :=
    (⟨Matrix.of fun i j => X.1.1 (Sum.inl i) (Sum.inl j), by
        refine (mem_skewAdjoint_iff_add_eq_zero 1 _).mpr ?_
        rw [Matrix.mul_one, Matrix.one_mul]
        have he := isO55Even_transpose X.2
        ext i j
        have hij := congrFun (congrFun he (Sum.inl i)) (Sum.inl j)
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
        change (X.1.1 (Sum.inl j) (Sum.inl i) + X.1.1 (Sum.inl i) (Sum.inl j)) = 0
        rw [show X.1.1 (Sum.inl j) (Sum.inl i) = -X.1.1 (Sum.inl i) (Sum.inl j) from hij,
          neg_add_cancel]⟩,
     ⟨Matrix.of fun i j => X.1.1 (Sum.inr i) (Sum.inr j), by
        refine (mem_skewAdjoint_iff_add_eq_zero 1 _).mpr ?_
        rw [Matrix.mul_one, Matrix.one_mul]
        have he := isO55Even_transpose X.2
        ext i j
        have hij := congrFun (congrFun he (Sum.inr i)) (Sum.inr j)
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
        change (X.1.1 (Sum.inr j) (Sum.inr i) + X.1.1 (Sum.inr i) (Sum.inr j)) = 0
        rw [show X.1.1 (Sum.inr j) (Sum.inr i) = -X.1.1 (Sum.inr i) (Sum.inr j) from hij,
          neg_add_cancel]⟩)
  invFun p :=
    let M : Mat55 := Matrix.fromBlocks p.1.1 0 0 p.2.1
    have hA : p.1.1ᵀ + p.1.1 = 0 := by
      have h := (mem_skewAdjoint_iff_add_eq_zero 1 p.1.1).mp p.1.2
      simpa only [Matrix.mul_one, Matrix.one_mul] using h
    have hD : p.2.1ᵀ + p.2.1 = 0 := by
      have h := (mem_skewAdjoint_iff_add_eq_zero 1 p.2.1).mp p.2.2
      simpa only [Matrix.mul_one, Matrix.one_mul] using h
    have hev : IsO55Even M := (isO55Even_iff_fromBlocks p.1.1 0 0 p.2.1).mpr ⟨hA, hD, rfl, rfl⟩
    ⟨⟨M, hev.1⟩, hev⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    ext s t
    have hblk := isO55Even_iff_fromBlocks
      (fun i j => X.1.1 (Sum.inl i) (Sum.inl j))
      (fun i j => X.1.1 (Sum.inl i) (Sum.inr j))
      (fun i j => X.1.1 (Sum.inr i) (Sum.inl j))
      (fun i j => X.1.1 (Sum.inr i) (Sum.inr j)) |>.mp (by
        have heq : Matrix.fromBlocks
            (fun i j => X.1.1 (Sum.inl i) (Sum.inl j))
            (fun i j => X.1.1 (Sum.inl i) (Sum.inr j))
            (fun i j => X.1.1 (Sum.inr i) (Sum.inl j))
            (fun i j => X.1.1 (Sum.inr i) (Sum.inr j)) = X.1.1 := by
          ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
        rw [heq]; exact X.2)
    rcases s with i | i <;> rcases t with j | j
    · rfl
    · exact (congrFun (congrFun hblk.2.2.1 i) j).symm
    · exact (congrFun (congrFun hblk.2.2.2 i) j).symm
    · rfl
  right_inv p := by
    ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {X Y} := by
    have hX := (isO55Even_iff_fromBlocks
      (fun i j => X.1.1 (Sum.inl i) (Sum.inl j))
      (fun i j => X.1.1 (Sum.inl i) (Sum.inr j))
      (fun i j => X.1.1 (Sum.inr i) (Sum.inl j))
      (fun i j => X.1.1 (Sum.inr i) (Sum.inr j))).mp (by
        have : Matrix.fromBlocks
            (fun i j => X.1.1 (Sum.inl i) (Sum.inl j))
            (fun i j => X.1.1 (Sum.inl i) (Sum.inr j))
            (fun i j => X.1.1 (Sum.inr i) (Sum.inl j))
            (fun i j => X.1.1 (Sum.inr i) (Sum.inr j)) = X.1.1 := by
          ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
        rw [this]; exact X.2)
    have hY := (isO55Even_iff_fromBlocks
      (fun i j => Y.1.1 (Sum.inl i) (Sum.inl j))
      (fun i j => Y.1.1 (Sum.inl i) (Sum.inr j))
      (fun i j => Y.1.1 (Sum.inr i) (Sum.inl j))
      (fun i j => Y.1.1 (Sum.inr i) (Sum.inr j))).mp (by
        have : Matrix.fromBlocks
            (fun i j => Y.1.1 (Sum.inl i) (Sum.inl j))
            (fun i j => Y.1.1 (Sum.inl i) (Sum.inr j))
            (fun i j => Y.1.1 (Sum.inr i) (Sum.inl j))
            (fun i j => Y.1.1 (Sum.inr i) (Sum.inr j)) = Y.1.1 := by
          ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
        rw [this]; exact Y.2)
    have hX12 : ∀ a b : Fin 5, X.1.1 (Sum.inl a) (Sum.inr b) = 0 := fun a b =>
      congrFun (congrFun hX.2.2.1 a) b
    have hX21 : ∀ a b : Fin 5, X.1.1 (Sum.inr a) (Sum.inl b) = 0 := fun a b =>
      congrFun (congrFun hX.2.2.2 a) b
    have hY12 : ∀ a b : Fin 5, Y.1.1 (Sum.inl a) (Sum.inr b) = 0 := fun a b =>
      congrFun (congrFun hY.2.2.1 a) b
    have hY21 : ∀ a b : Fin 5, Y.1.1 (Sum.inr a) (Sum.inl b) = 0 := fun a b =>
      congrFun (congrFun hY.2.2.2 a) b
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext i j
    · change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) (Sum.inl i) (Sum.inl j) =
          ((Matrix.of fun a b => X.1.1 (Sum.inl a) (Sum.inl b)) *
            (Matrix.of fun a b => Y.1.1 (Sum.inl a) (Sum.inl b)) -
           (Matrix.of fun a b => Y.1.1 (Sum.inl a) (Sum.inl b)) *
            (Matrix.of fun a b => X.1.1 (Sum.inl a) (Sum.inl b))) i j
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type,
        hX12, hX21, hY12, hY21]
    · change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) (Sum.inr i) (Sum.inr j) =
          ((Matrix.of fun a b => X.1.1 (Sum.inr a) (Sum.inr b)) *
            (Matrix.of fun a b => Y.1.1 (Sum.inr a) (Sum.inr b)) -
           (Matrix.of fun a b => Y.1.1 (Sum.inr a) (Sum.inr b)) *
            (Matrix.of fun a b => X.1.1 (Sum.inr a) (Sum.inr b))) i j
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sum_type,
        hX12, hX21, hY12, hY21]

theorem finrank_compactKSubalgebra : Module.finrank ℝ compactKSubalgebra = 20 := by
  rw [LinearEquiv.finrank_eq compactK_equiv_so5_prod_so5.toLinearEquiv,
    Module.finrank_prod, finrank_skewAdjoint_one_5]

/-- Noncompact Cartan complement `p ≃ M₅(ℝ)` inside `so55SplitLie` (`finrank = 25`). -/
def noncompactPSubmodule : Submodule ℝ so55SplitLie where
  carrier := {X | IsO55Odd X.1}
  zero_mem' := ⟨by simp [IsO55Lie], by simp [IsOdd, cartanInvolution]⟩
  add_mem' := fun {X Y} hX hY =>
    ⟨so55SplitLie.add_mem X.2 Y.2, by
      change cartanInvolution (X.1 + Y.1) = -(X.1 + Y.1)
      rw [cartanInvolution_add, hX.2, hY.2, neg_add]⟩
  smul_mem' := fun c {X} hX =>
    ⟨so55SplitLie.smul_mem c X.2, by
      change splitMetric * (c • X.1) * splitMetric = -(c • X.1)
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact (congrArg (c • ·) hX.2).trans (smul_neg c X.1)⟩

/-- Linear equivalence `noncompactPSubmodule ≃ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ`. -/
def noncompactP_equiv_mat5 : noncompactPSubmodule ≃ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ where
  toFun X i j := X.1.1 (Sum.inl i) (Sum.inr j)
  invFun B :=
    let M : Mat55 := Matrix.fromBlocks 0 B Bᵀ 0
    have hodd : IsO55Odd M := (isO55Odd_iff_fromBlocks 0 B Bᵀ 0).mpr ⟨rfl, rfl, rfl⟩
    ⟨⟨M, hodd.1⟩, hodd⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext
    have hblk := isO55Odd_iff_fromBlocks
      (fun i j => X.1.1 (Sum.inl i) (Sum.inl j))
      (fun i j => X.1.1 (Sum.inl i) (Sum.inr j))
      (fun i j => X.1.1 (Sum.inr i) (Sum.inl j))
      (fun i j => X.1.1 (Sum.inr i) (Sum.inr j)) |>.mp (by
        have heq : Matrix.fromBlocks
            (fun i j => X.1.1 (Sum.inl i) (Sum.inl j))
            (fun i j => X.1.1 (Sum.inl i) (Sum.inr j))
            (fun i j => X.1.1 (Sum.inr i) (Sum.inl j))
            (fun i j => X.1.1 (Sum.inr i) (Sum.inr j)) = X.1.1 := by
          ext a b; rcases a with i | i <;> rcases b with j | j <;> rfl
        rw [heq]; exact X.2)
    ext s t
    rcases s with i | i <;> rcases t with j | j
    · exact (congrFun (congrFun hblk.1 i) j).symm
    · rfl
    · exact (congrFun (congrFun hblk.2.2 i) j).symm
    · exact (congrFun (congrFun hblk.2.1 i) j).symm
  right_inv B := by ext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_noncompactPSubmodule : Module.finrank ℝ noncompactPSubmodule = 25 := by
  rw [LinearEquiv.finrank_eq noncompactP_equiv_mat5, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin]

/-- Cartan direct-sum decomposition `so(5,5) = k ⊕ p` (`20 + 25 = 45`). -/
theorem cartan_kp_directSum : IsCompl compactKSubalgebra.toSubmodule noncompactPSubmodule := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext X
    simp only [Submodule.mem_inf, LieSubalgebra.mem_toSubmodule, Submodule.mem_bot]
    constructor
    · rintro ⟨hK, hP⟩
      have hev : splitMetric * X.1 * splitMetric = X.1 := hK.2
      have hodd : splitMetric * X.1 * splitMetric = -X.1 := hP.2
      apply Subtype.ext
      have hneg : X.1 = -X.1 := hev.symm.trans hodd
      have h2 : X.1 + X.1 = 0 := by
        conv_lhs => rhs; rw [hneg]
        exact add_neg_cancel X.1
      ext s t
      have hij := congrFun (congrFun h2 s) t
      simp only [Matrix.add_apply, Matrix.zero_apply] at hij
      exact add_self_eq_zero.mp hij
    · intro h0
      subst h0
      exact ⟨compactKSubalgebra.zero_mem, noncompactPSubmodule.zero_mem⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro X _
    let Xk : Mat55 := Matrix.fromBlocks
      (fun i j => X.1 (Sum.inl i) (Sum.inl j)) 0 0
      (fun i j => X.1 (Sum.inr i) (Sum.inr j))
    let Xp : Mat55 := Matrix.fromBlocks
      0 (fun i j => X.1 (Sum.inl i) (Sum.inr j))
      (fun i j => X.1 (Sum.inr i) (Sum.inl j)) 0
    have hlie : X.1ᵀ * splitMetric + splitMetric * X.1 = 0 := X.2
    have hA : (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j))ᵀ +
        (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inl j)) = 0 := by
      ext i j
      have hij := congrFun (congrFun hlie (Sum.inl i)) (Sum.inl j)
      rw [show splitMetric = Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 0 (-1) from rfl] at hij
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.one_apply, Matrix.transpose_apply, Matrix.zero_apply,
        mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const_zero, add_zero] at hij
      exact hij
    have hD : (Matrix.of fun i j : Fin 5 => X.1 (Sum.inr i) (Sum.inr j))ᵀ +
        (Matrix.of fun i j : Fin 5 => X.1 (Sum.inr i) (Sum.inr j)) = 0 := by
      ext i j
      have hij := congrFun (congrFun hlie (Sum.inr i)) (Sum.inr j)
      rw [show splitMetric = Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 0 (-1) from rfl] at hij
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, Matrix.transpose_apply, Matrix.zero_apply, Matrix.neg_apply,
        mul_ite, ite_mul, mul_neg, neg_mul, mul_one, one_mul, mul_zero, zero_mul,
        Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_const_zero, zero_add] at hij
      calc (Matrix.of fun a b : Fin 5 => X.1 (Sum.inr a) (Sum.inr b))ᵀ i j +
            (Matrix.of fun a b : Fin 5 => X.1 (Sum.inr a) (Sum.inr b)) i j
          = -(-(X.1 (Sum.inr j) (Sum.inr i)) + -(X.1 (Sum.inr i) (Sum.inr j))) := by
              simp only [Matrix.transpose_apply, Matrix.of_apply, neg_add, neg_neg]
        _ = -0 := congrArg Neg.neg hij
        _ = 0 := neg_zero
    have hCB : (Matrix.of fun i j : Fin 5 => X.1 (Sum.inr i) (Sum.inl j)) =
        (Matrix.of fun i j : Fin 5 => X.1 (Sum.inl i) (Sum.inr j))ᵀ := by
      ext i j
      have hij := congrFun (congrFun hlie (Sum.inl j)) (Sum.inr i)
      rw [show splitMetric = Matrix.fromBlocks (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 0 (-1) from rfl] at hij
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, Matrix.transpose_apply, Matrix.zero_apply, Matrix.neg_apply,
        mul_ite, ite_mul, mul_neg, mul_one, one_mul, mul_zero, zero_mul,
        Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Finset.sum_const_zero, add_zero, zero_add] at hij
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hij
      have hij' : -(X.1 (Sum.inr i) (Sum.inl j)) + X.1 (Sum.inl j) (Sum.inr i) = 0 := hij
      exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hij')).symm
    have hXk : IsO55Even Xk := (isO55Even_iff_fromBlocks _ 0 0 _).mpr ⟨hA, hD, rfl, rfl⟩
    have hXp : IsO55Odd Xp := (isO55Odd_iff_fromBlocks 0 _ _ 0).mpr ⟨rfl, rfl, hCB⟩
    have hsum : X = ⟨Xk, hXk.1⟩ + ⟨Xp, hXp.1⟩ := by
      apply Subtype.ext; ext s t
      change X.1 s t = (Xk + Xp) s t
      rcases s with i | i <;> rcases t with j | j <;>
        simp [Xk, Xp, Matrix.add_apply, Matrix.fromBlocks, Matrix.of_apply]
    rw [hsum]
    exact Submodule.add_mem_sup hXk hXp

theorem compactK_bracket_compactK {X Y : so55SplitLie}
    (hX : X ∈ compactKSubalgebra) (hY : Y ∈ compactKSubalgebra) :
    ⁅X, Y⁆ ∈ compactKSubalgebra :=
  compactKSubalgebra.lie_mem hX hY

theorem compactK_bracket_noncompactP {X Y : so55SplitLie}
    (hX : X ∈ compactKSubalgebra) (hY : Y ∈ noncompactPSubmodule) :
    ⁅X, Y⁆ ∈ noncompactPSubmodule :=
  o55_even_odd hX hY

theorem noncompactP_bracket_noncompactP {X Y : so55SplitLie}
    (hX : X ∈ noncompactPSubmodule) (hY : Y ∈ noncompactPSubmodule) :
    ⁅X, Y⁆ ∈ compactKSubalgebra :=
  o55_odd_odd hX hY

/-- Group-level embedding `SO(n) →* SO(5)` for `n ≤ 5` by upper-left block padding with `1`. -/
def embedSOnToSO5 {n : ℕ} (hn : n ≤ 5) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ →* Matrix.specialOrthogonalGroup (Fin 5) ℝ where
  toFun g :=
    let M : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j =>
      if hi : i.1 < n then
        if hj : j.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0
    ⟨M, by
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_orthogonalGroup_iff]
        have hg := (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1
        rw [Matrix.mem_orthogonalGroup_iff] at hg
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
        by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
        · have hsum : (∑ x : Fin 5,
              (if hx : x.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
              (if hx : x.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨j.1, hj⟩ ⟨x.1, hx⟩ else 0)) =
              ((g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ)
                ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
            have hbi := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
              (fun x => x.1 < n) (fun x =>
                (if hx : x.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
                (if hx : x.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨j.1, hj⟩ ⟨x.1, hx⟩ else 0))).symm
            rw [hbi]
            have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬x.1 < n),
                (if hx : x.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
                (if hx : x.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨j.1, hj⟩ ⟨x.1, hx⟩ else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hx' := (Finset.mem_filter.mp hx).2; simp [hx']
            rw [h2, add_zero, Matrix.mul_apply]
            refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
            · intro y _
              exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
            · intro x hx
              have hx' := (Finset.mem_filter.mp hx).2
              simp [hx']
          simpa [hi, hj, Matrix.one_apply, Fin.ext_iff, hg] using hsum
        · simp only [hi, hj, Matrix.one_apply, show i ≠ j by intro h; subst h; exact hj hi,
            dite_true, dite_false, ite_false]
          exact Finset.sum_eq_zero fun x _ => by
            by_cases hxj : x = j
            · subst hxj; simp [hj]
            · by_cases hx : x.1 < n <;> simp [hx, Ne.symm hxj]
        · simp only [hi, hj, Matrix.one_apply, show i ≠ j by intro h; subst h; exact hi hj,
            dite_false, ite_false]
          exact Finset.sum_eq_zero fun x _ => by
            by_cases hx : x.1 < n
            · have hxi : x ≠ i := fun h => by subst h; exact hi hx
              simp [hx, Ne.symm hxi]
            · simp [hx]
        · simp only [hi, hj, Matrix.one_apply, dite_false]
          by_cases hij : i = j
          · subst hij
            simp only [ite_true]
            rw [Finset.sum_eq_single i]
            · simp
            · intro x _ hxi
              by_cases hx : x.1 < n <;> simp [Ne.symm hxi]
            · intro hmem; exact absurd (Finset.mem_univ i) hmem
          · simp only [hij, ite_false]
            exact Finset.sum_eq_zero fun x _ => by
              split_ifs with h1 h2
              · exact absurd (h1.trans h2.symm) hij
              · simp
              · simp
              · simp
      · -- Determinant via block-diagonal formula
        have hgdet := (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2
        let e : Fin 5 ≃ Fin n ⊕ Fin (5 - n) :=
          { toFun := fun i => if hi : i.1 < n then Sum.inl ⟨i.1, hi⟩
              else Sum.inr ⟨i.1 - n, by omega⟩
            invFun := Sum.elim (fun k => ⟨k.1, by omega⟩) (fun k => ⟨n + k.1, by omega⟩)
            left_inv := fun i => by
              by_cases hi : i.1 < n
              · simp [hi]
              · simp only [hi, ↓reduceDIte, Sum.elim_inr]
                apply Fin.ext; dsimp only; omega
            right_inv := fun s => by
              rcases s with k | k
              · simp [k.2]
              · have hnk : ¬(n + k.1 < n) := by omega
                simp [hnk] }
        have hre : Matrix.reindex e e M =
            Matrix.fromBlocks (g : Matrix (Fin n) (Fin n) ℝ) 0 0 1 := by
          ext s t
          rw [Matrix.reindex_apply]
          rcases s with a | a <;> rcases t with b | b
          · change M ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = (g : Matrix (Fin n) (Fin n) ℝ) a b
            simp [M, a.2, b.2]
          · change M ⟨a.1, by omega⟩ ⟨n + b.1, by omega⟩ = 0
            simp [M, a.2, show ¬(n + b.1 < n) by omega]
          · change M ⟨n + a.1, by omega⟩ ⟨b.1, by omega⟩ = 0
            have hna : ¬(n + a.1 < n) := by omega
            have hne : (⟨n + a.1, by omega⟩ : Fin 5) ≠ ⟨b.1, by omega⟩ := fun h => by
              have hv := congrArg Fin.val h
              dsimp only at hv
              have := b.2
              omega
            simp [M, hna, hne]
          · change M ⟨n + a.1, by omega⟩ ⟨n + b.1, by omega⟩ =
              (1 : Matrix (Fin (5 - n)) (Fin (5 - n)) ℝ) a b
            have hna : ¬(n + a.1 < n) := by omega
            simp [M, hna, Matrix.one_apply, Fin.ext_iff, Nat.add_left_cancel_iff]
        rw [← Matrix.det_reindex_self e M, hre, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_one, mul_one]
        exact hgdet⟩
  map_one' := by
    apply Subtype.ext; ext i j
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;>
      simp [Matrix.one_apply, Fin.ext_iff, hi, hj]
    omega
  map_mul' g h := by
    apply Subtype.ext; ext i j
    change (if hi : i.1 < n then
        if hj : j.1 < n then ((g * h : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0) =
      ((Matrix.of fun (a b : Fin 5) =>
        if ha : a.1 < n then
          if hb : b.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
        else if a = b then 1 else 0) *
      (Matrix.of fun (a b : Fin 5) =>
        if ha : a.1 < n then
          if hb : b.1 < n then (h : Matrix (Fin n) (Fin n) ℝ) ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
        else if a = b then 1 else 0)) i j
    symm
    simp only [Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
    · have hbi := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
          (fun x => x.1 < n) (fun x =>
            (if hx : x.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
            (if hx : x.1 < n then (h : Matrix (Fin n) (Fin n) ℝ) ⟨x.1, hx⟩ ⟨j.1, hj⟩
              else if x = j then 1 else 0))).symm
      simp only [hi, hj, dite_true] at hbi ⊢
      rw [hbi]
      have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬x.1 < n),
          (if hx : x.1 < n then (g : Matrix (Fin n) (Fin n) ℝ) ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
          (if hx : x.1 < n then (h : Matrix (Fin n) (Fin n) ℝ) ⟨x.1, hx⟩ ⟨j.1, hj⟩
            else if x = j then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x hx => by have hx' := (Finset.mem_filter.mp hx).2; simp [hx']
      rw [hz, add_zero, MulMemClass.coe_mul, Matrix.mul_apply]
      refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
      · intro y _; exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
      · intro x hx; have hx' := (Finset.mem_filter.mp hx).2; simp [hx']
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hi, hj, hij, dite_true, dite_false, ite_false]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases hx : x.1 < n
        · simp [hx]
        · simp [hx]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hi, hj, hij, dite_false, dite_true, ite_false]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases hx : x.1 < n
        · simp [hx, show i ≠ x by intro he; subst he; exact hi hx]
        · have hxj : x ≠ j := fun he => absurd (he ▸ hj) hx
          simp [hx, hxj]
    · simp only [hi, hj, dite_false]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro x _ hxi
          by_cases hx : x.1 < n <;> simp [hx, hxi]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · simp only [hij, ite_false]
        exact Finset.sum_eq_zero fun x _ => by
          by_cases hx : x.1 < n
          · simp [hx, show i ≠ x by intro he; subst he; exact hi hx]
          · simp [hx]; intro hxj hix; exact hij (hix.trans hxj)

/-- `embedSOnToSO5` is injective for every `n ≤ 5`. -/
theorem embedSOnToSO5_injective {n : ℕ} (hn : n ≤ 5) :
    Function.Injective (@embedSOnToSO5 n hn) := by
  intro g h hgh
  apply Subtype.ext; ext i j
  have hij := congrFun (congrFun (congrArg (fun x : Matrix.specialOrthogonalGroup (Fin 5) ℝ =>
    (x : Matrix (Fin 5) (Fin 5) ℝ)) hgh) ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
  simpa [embedSOnToSO5, i.2, j.2] using hij

/-- `SO(4) × SO(4) →* K_SO5xSO5 ≤ SO⁰(5,5)` group embedding. -/
def embedSO4xSO4_in_K :
    (Matrix.specialOrthogonalGroup (Fin 4) ℝ × Matrix.specialOrthogonalGroup (Fin 4) ℝ) →*
      K_SO5xSO5 :=
  (K_SO5xSO5_mulEquiv.toMonoidHom).comp
    (MonoidHom.prodMap (@embedSOnToSO5 4 (by decide)) (@embedSOnToSO5 4 (by decide)))

theorem embedSO4xSO4_in_K_injective : Function.Injective embedSO4xSO4_in_K := by
  refine K_SO5xSO5_mulEquiv.injective.comp ?_
  exact Prod.map_injective.mpr ⟨embedSOnToSO5_injective (by decide),
    embedSOnToSO5_injective (by decide)⟩

/-- `SO(3) × SO(3) →* K_SO5xSO5 ≤ SO⁰(5,5)` group embedding. -/
def embedSO3xSO3_in_K :
    (Matrix.specialOrthogonalGroup (Fin 3) ℝ × Matrix.specialOrthogonalGroup (Fin 3) ℝ) →*
      K_SO5xSO5 :=
  (K_SO5xSO5_mulEquiv.toMonoidHom).comp
    (MonoidHom.prodMap (@embedSOnToSO5 3 (by decide)) (@embedSOnToSO5 3 (by decide)))

theorem embedSO3xSO3_in_K_injective : Function.Injective embedSO3xSO3_in_K := by
  refine K_SO5xSO5_mulEquiv.injective.comp ?_
  exact Prod.map_injective.mpr ⟨embedSOnToSO5_injective (by decide),
    embedSOnToSO5_injective (by decide)⟩

/-- Lie-algebraic `so(n) × so(n) →ₗ⁅ℝ⁆ compactKSubalgebra` embedding for `n ≤ 5`. -/
def embedSOnxSOn_in_K {n : ℕ} (hn : n ≤ 5) :
    (skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ) ×
      skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ)) →ₗ⁅ℝ⁆
      compactKSubalgebra :=
  let pad : skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ) →ₗ⁅ℝ⁆ so5Lie :=
    { toFun := fun A => ⟨Matrix.of fun i j =>
        if hi : i.1 < n then
          if hj : j.1 < n then A.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else 0, by
        rw [mem_skewAdjoint_iff_add_eq_zero, Matrix.mul_one, Matrix.one_mul]
        have hA := (mem_skewAdjoint_iff_add_eq_zero 1 A.1).mp A.2
        rw [Matrix.mul_one, Matrix.one_mul] at hA
        ext i j
        by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
        · have hij := congrFun (congrFun hA ⟨i.1, hi⟩) ⟨j.1, hj⟩
          simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, hi, hj, dite_true]
          exact hij
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]⟩
      map_add' := fun _ _ => by
        apply Subtype.ext; ext i j
        by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp [hi, hj]
      map_smul' := fun c _ => by
        apply Subtype.ext; ext i j
        by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp [hi, hj]
      map_lie' := fun {A B} => by
        apply Subtype.ext; ext i j
        change _ = ((Matrix.of (fun a b : Fin 5 =>
          if ha : a.1 < n then if hb : b.1 < n then A.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0) :
          Matrix (Fin 5) (Fin 5) ℝ) *
          Matrix.of (fun a b : Fin 5 =>
          if ha : a.1 < n then if hb : b.1 < n then B.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0) -
          Matrix.of (fun a b : Fin 5 =>
          if ha : a.1 < n then if hb : b.1 < n then B.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0) *
          Matrix.of (fun a b : Fin 5 =>
          if ha : a.1 < n then if hb : b.1 < n then A.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0)) i j
        by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
        · simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, hi, hj, dite_true]
          have hsub : ∀ X Y : Matrix (Fin n) (Fin n) ℝ,
              (∑ x : Fin 5,
                (if hx : x.1 < n then X ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
                (if hx : x.1 < n then Y ⟨x.1, hx⟩ ⟨j.1, hj⟩ else 0)) =
              (X * Y) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := fun X Y => by
            rw [← (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 5))
              (fun x => x.1 < n) (fun x =>
                (if hx : x.1 < n then X ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
                (if hx : x.1 < n then Y ⟨x.1, hx⟩ ⟨j.1, hj⟩ else 0)))]
            have hz : ∑ x ∈ Finset.univ.filter (fun x : Fin 5 => ¬x.1 < n),
                (if hx : x.1 < n then X ⟨i.1, hi⟩ ⟨x.1, hx⟩ else 0) *
                (if hx : x.1 < n then Y ⟨x.1, hx⟩ ⟨j.1, hj⟩ else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by have hx' := (Finset.mem_filter.mp hx).2; simp [hx']
            rw [hz, add_zero, Matrix.mul_apply]
            refine Finset.sum_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab; apply Fin.ext; simpa using congrArg Fin.val hab
            · intro y _; exact ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩
            · intro x hx; have hx' := (Finset.mem_filter.mp hx).2; simp [hx']
          rw [hsub A.1 B.1, hsub B.1 A.1]
          rfl
        · simp [Matrix.sub_apply, Matrix.mul_apply, hi, hj]
        · simp [Matrix.sub_apply, Matrix.mul_apply, hi, hj]
        · simp [Matrix.sub_apply, Matrix.mul_apply, hi, hj] }
  (compactK_equiv_so5_prod_so5.symm.toLieHom).comp
    ((pad.comp (LieHom.fst ℝ _ _)).prod (pad.comp (LieHom.snd ℝ _ _)))

theorem embedSOnxSOn_in_K_injective {n : ℕ} (hn : n ≤ 5) :
    Function.Injective (@embedSOnxSOn_in_K n hn) := by
  intro p q hpq
  have hpq' := congrArg compactK_equiv_so5_prod_so5 hpq
  simp only [embedSOnxSOn_in_K, LieHom.comp_apply, LieHom.prod_apply, LieHom.fst_apply,
    LieHom.snd_apply, LieEquiv.coe_toLieHom, compactK_equiv_so5_prod_so5.apply_symm_apply] at hpq'
  have h1 : p.1 = q.1 := by
    apply Subtype.ext; ext i j
    have hij := congrFun (congrFun (congrArg (fun x : so5Lie => x.1)
      (congrArg Prod.fst hpq')) ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
    simpa [i.2, j.2] using hij
  have h2 : p.2 = q.2 := by
    apply Subtype.ext; ext i j
    have hij := congrFun (congrFun (congrArg (fun x : so5Lie => x.1)
      (congrArg Prod.snd hpq')) ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
    simpa [i.2, j.2] using hij
  exact Prod.ext h1 h2

theorem finrank_embedSOnxSOn_in_K_range {n : ℕ} (hn : n ≤ 5) :
    Module.finrank ℝ (@embedSOnxSOn_in_K n hn).range = 2 * Fintype.card (skewUpperPair n) := by
  rw [← LinearEquiv.finrank_eq
    (LieEquiv.ofInjective (@embedSOnxSOn_in_K n hn) (embedSOnxSOn_in_K_injective hn)).toLinearEquiv]
  rw [Module.finrank_prod, Module.finrank_eq_card_basis (skewUpperBasis n), two_mul]

/-- Intrinsic Clifford spacelike bivector generators `{eᵢ eⱼ | i < j} ⊂ Cl(5,5)`. -/
def spacelikeBivectorGenSet : Set Cl55 :=
  {b | ∃ i j : Fin 5, i < j ∧ b = ι55 (e_pos i) * ι55 (e_pos j)}

/-- Intrinsic Clifford timelike bivector generators `{fᵢ fⱼ | i < j} ⊂ Cl(5,5)`. -/
def timelikeBivectorGenSet : Set Cl55 :=
  {b | ∃ i j : Fin 5, i < j ∧ b = ι55 (f_neg i) * ι55 (f_neg j)}

/-- Intrinsic Clifford mixed bivector generators `{eᵢ fⱼ | i, j} ⊂ Cl(5,5)`. -/
def mixedBivectorGenSet : Set Cl55 :=
  {b | ∃ i j : Fin 5, b = ι55 (e_pos i) * ι55 (f_neg j)}

/-- Spacelike Clifford bivector Lie subalgebra `lieSpan ℝ Cl55 {eᵢ eⱼ | i < j}` (`finrank = 10`). -/
def spacelikeBivectorSubalgebra : LieSubalgebra ℝ Cl55 :=
  LieSubalgebra.lieSpan ℝ Cl55 spacelikeBivectorGenSet

/-- Timelike Clifford bivector Lie subalgebra `lieSpan ℝ Cl55 {fᵢ fⱼ | i < j}` (`finrank = 10`). -/
def timelikeBivectorSubalgebra : LieSubalgebra ℝ Cl55 :=
  LieSubalgebra.lieSpan ℝ Cl55 timelikeBivectorGenSet

/-- Noncompact mixed Clifford bivector subspace `span ℝ {eᵢ fⱼ}` (`finrank = 25`). -/
def mixedBivectorSubmodule : Submodule ℝ Cl55 :=
  Submodule.span ℝ mixedBivectorGenSet

private theorem sign55_fin10Equiv_inl (a : Fin 5) :
    sign55 (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inl a)) = 1 := by
  have h := Q55_kreinVec55 (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inl a))
  rw [kreinVec55_inl, Q55_e_pos] at h
  exact h.symm

private theorem sign55_fin10Equiv_inr (b : Fin 5) :
    sign55 (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inr b)) = -1 := by
  have h := Q55_kreinVec55 (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv (Sum.inr b))
  rw [kreinVec55_inr, Q55_f_neg] at h
  exact h.symm

private theorem e_pos_anticomm {a b : Fin 5} (hab : a ≠ b) :
    ι55 (e_pos b) * ι55 (e_pos a) = -(ι55 (e_pos a) * ι55 (e_pos b)) := by
  have h := ι55_kreinVec55_anticomm
    (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv.injective.ne
      (by simp [hab.symm] : (Sum.inl b : Fin 5 ⊕ Fin 5) ≠ Sum.inl a))
  simpa only [kreinVec55_inl] using h

private theorem f_neg_anticomm {a b : Fin 5} (hab : a ≠ b) :
    ι55 (f_neg b) * ι55 (f_neg a) = -(ι55 (f_neg a) * ι55 (f_neg b)) := by
  have h := ι55_kreinVec55_anticomm
    (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv.injective.ne
      (by simp [hab.symm] : (Sum.inr b : Fin 5 ⊕ Fin 5) ≠ Sum.inr a))
  simpa only [kreinVec55_inr] using h

private theorem f_neg_e_pos_anticomm (a b : Fin 5) :
    ι55 (f_neg b) * ι55 (e_pos a) = -(ι55 (e_pos a) * ι55 (f_neg b)) := by
  have h := ι55_kreinVec55_anticomm
    (InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv.injective.ne
      (by simp : (Sum.inr b : Fin 5 ⊕ Fin 5) ≠ Sum.inl a))
  simpa only [kreinVec55_inl, kreinVec55_inr] using h

private theorem bivector55_kreinToSplit_symm_eq (X : so55SplitLie) :
    bivector55 (kreinToSplitLieEquiv.symm X).1 =
      (1 / 4 : ℝ) •
        ((∑ a : Fin 5, ∑ b : Fin 5, X.1 (Sum.inl a) (Sum.inl b) • (ι55 (e_pos a) * ι55 (e_pos b))) +
         (∑ a : Fin 5, ∑ b : Fin 5, (-X.1 (Sum.inl a) (Sum.inr b)) • (ι55 (e_pos a) * ι55 (f_neg b))) +
         (∑ a : Fin 5, ∑ b : Fin 5, X.1 (Sum.inr a) (Sum.inl b) • (ι55 (f_neg a) * ι55 (e_pos b))) +
         (∑ a : Fin 5, ∑ b : Fin 5, (-X.1 (Sum.inr a) (Sum.inr b)) • (ι55 (f_neg a) * ι55 (f_neg b)))) := by
  let f10 := InfoGeometry.Lie.Pin55NondegenerateKreinBridge.fin10Equiv
  unfold bivector55
  congr 1
  rw [← Equiv.sum_comp f10]
  have hin : ∀ i : Fin 10, (∑ j : Fin 10,
      ((kreinToSplitLieEquiv.symm X).1 i j * sign55 j) • (ι55 (kreinVec55 i) * ι55 (kreinVec55 j))) =
      ∑ t : Fin 5 ⊕ Fin 5,
        ((kreinToSplitLieEquiv.symm X).1 i (f10 t) * sign55 (f10 t)) •
          (ι55 (kreinVec55 i) * ι55 (kreinVec55 (f10 t))) := fun i =>
    (Equiv.sum_comp f10 _).symm
  simp_rw [hin, Fintype.sum_sum_type]
  have hent : ∀ s t : Fin 5 ⊕ Fin 5,
      (kreinToSplitLieEquiv.symm X).1 (f10 s) (f10 t) = X.1 s t := fun s t => by
    change Matrix.reindex f10 f10 X.1 (f10 s) (f10 t) = X.1 s t
    simp [Matrix.reindex_apply]
  simp only [hent]
  dsimp only [f10]
  simp only [kreinVec55_inl, kreinVec55_inr, sign55_fin10Equiv_inl,
    sign55_fin10Equiv_inr, mul_one, mul_neg, neg_smul, Finset.sum_add_distrib]
  abel

private theorem bivector55_compactK_inl_skewUpper (p : skewUpperPair 5) :
    so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm
      (compactKSubalgebra.incl (compactK_equiv_so5_prod_so5.symm (skewUpperGen p, 0)))) =
      (1 / 2 : ℝ) • (ι55 (e_pos p.1.1) * ι55 (e_pos p.1.2)) := by
  change bivector55 (kreinToSplitLieEquiv.symm
    (compactKSubalgebra.incl (compactK_equiv_so5_prod_so5.symm (skewUpperGen p, 0)))).1 = _
  rw [bivector55_kreinToSplit_symm_eq]
  have h01 : ∀ a b : Fin 5,
      (compactK_equiv_so5_prod_so5.symm (skewUpperGen p, (0 : so5Lie))).1.1
        (Sum.inl a) (Sum.inr b) = 0 := fun _ _ => rfl
  have h10 : ∀ a b : Fin 5,
      (compactK_equiv_so5_prod_so5.symm (skewUpperGen p, (0 : so5Lie))).1.1
        (Sum.inr a) (Sum.inl b) = 0 := fun _ _ => rfl
  have h11 : ∀ a b : Fin 5,
      (compactK_equiv_so5_prod_so5.symm (skewUpperGen p, (0 : so5Lie))).1.1
        (Sum.inr a) (Sum.inr b) = 0 := fun _ _ => rfl
  have h00 : ∀ a b : Fin 5,
      (compactK_equiv_so5_prod_so5.symm (skewUpperGen p, (0 : so5Lie))).1.1
        (Sum.inl a) (Sum.inl b) = (skewUpperGen p).1 a b := fun _ _ => rfl
  simp only [LieSubalgebra.coe_incl, h01, h10, h11, h00, neg_zero, zero_smul,
    Finset.sum_const_zero, add_zero]
  simp only [skewUpperGen, Matrix.sub_apply, Matrix.single_apply, sub_smul,
    Finset.sum_sub_distrib]
  have hs1 : (∑ a : Fin 5, ∑ b : Fin 5,
      (if p.1.1 = a ∧ p.1.2 = b then (1 : ℝ) else 0) • (ι55 (e_pos a) * ι55 (e_pos b))) =
      ι55 (e_pos p.1.1) * ι55 (e_pos p.1.2) := by
    rw [Finset.sum_eq_single p.1.1]
    · rw [Finset.sum_eq_single p.1.2]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs2 : (∑ a : Fin 5, ∑ b : Fin 5,
      (if p.1.2 = a ∧ p.1.1 = b then (1 : ℝ) else 0) • (ι55 (e_pos a) * ι55 (e_pos b))) =
      -(ι55 (e_pos p.1.1) * ι55 (e_pos p.1.2)) := by
    rw [Finset.sum_eq_single p.1.2]
    · rw [Finset.sum_eq_single p.1.1]
      · simp [e_pos_anticomm (ne_of_lt p.2)]
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hs1, hs2, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

private theorem bivector55_compactK_inr_skewUpper (p : skewUpperPair 5) :
    so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm
      (compactKSubalgebra.incl (compactK_equiv_so5_prod_so5.symm (0, skewUpperGen p)))) =
      -(1 / 2 : ℝ) • (ι55 (f_neg p.1.1) * ι55 (f_neg p.1.2)) := by
  change bivector55 (kreinToSplitLieEquiv.symm
    (compactKSubalgebra.incl (compactK_equiv_so5_prod_so5.symm (0, skewUpperGen p)))).1 = _
  rw [bivector55_kreinToSplit_symm_eq]
  have h00 : ∀ a b : Fin 5,
      (compactK_equiv_so5_prod_so5.symm ((0 : so5Lie), skewUpperGen p)).1.1
        (Sum.inl a) (Sum.inl b) = 0 := fun _ _ => rfl
  have h01 : ∀ a b : Fin 5,
      (compactK_equiv_so5_prod_so5.symm ((0 : so5Lie), skewUpperGen p)).1.1
        (Sum.inl a) (Sum.inr b) = 0 := fun _ _ => rfl
  have h10 : ∀ a b : Fin 5,
      (compactK_equiv_so5_prod_so5.symm ((0 : so5Lie), skewUpperGen p)).1.1
        (Sum.inr a) (Sum.inl b) = 0 := fun _ _ => rfl
  have h11 : ∀ a b : Fin 5,
      (compactK_equiv_so5_prod_so5.symm ((0 : so5Lie), skewUpperGen p)).1.1
        (Sum.inr a) (Sum.inr b) = (skewUpperGen p).1 a b := fun _ _ => rfl
  simp only [LieSubalgebra.coe_incl, h00, h01, h10, h11, neg_zero, zero_smul,
    Finset.sum_const_zero, add_zero, zero_add]
  simp only [skewUpperGen, Matrix.sub_apply, Matrix.single_apply, neg_sub, sub_smul,
    Finset.sum_sub_distrib]
  have hs1 : (∑ a : Fin 5, ∑ b : Fin 5,
      (if p.1.2 = a ∧ p.1.1 = b then (1 : ℝ) else 0) • (ι55 (f_neg a) * ι55 (f_neg b))) =
      -(ι55 (f_neg p.1.1) * ι55 (f_neg p.1.2)) := by
    rw [Finset.sum_eq_single p.1.2]
    · rw [Finset.sum_eq_single p.1.1]
      · simp [f_neg_anticomm (ne_of_lt p.2)]
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs2 : (∑ a : Fin 5, ∑ b : Fin 5,
      (if p.1.1 = a ∧ p.1.2 = b then (1 : ℝ) else 0) • (ι55 (f_neg a) * ι55 (f_neg b))) =
      ι55 (f_neg p.1.1) * ι55 (f_neg p.1.2) := by
    rw [Finset.sum_eq_single p.1.1]
    · rw [Finset.sum_eq_single p.1.2]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hs1, hs2, sub_eq_add_neg, ← neg_add, ← two_smul ℝ, smul_neg, smul_smul, neg_smul]
  norm_num

private def bivectorPosHom : so5Lie →ₗ⁅ℝ⁆ Cl55 :=
  so55ToCl55BivectorLieHom.comp (kreinToSplitLieEquiv.symm.toLieHom.comp
    (compactKSubalgebra.incl.comp
      (compactK_equiv_so5_prod_so5.symm.toLieHom.comp (LieHom.inl ℝ so5Lie so5Lie))))

private def bivectorNegHom : so5Lie →ₗ⁅ℝ⁆ Cl55 :=
  so55ToCl55BivectorLieHom.comp (kreinToSplitLieEquiv.symm.toLieHom.comp
    (compactKSubalgebra.incl.comp
      (compactK_equiv_so5_prod_so5.symm.toLieHom.comp (LieHom.inr ℝ so5Lie so5Lie))))

private theorem bivectorPosHom_injective : Function.Injective bivectorPosHom := by
  refine so55ToCl55BivectorLieHom_injective.comp (kreinToSplitLieEquiv.symm.injective.comp
    (Subtype.val_injective.comp (compactK_equiv_so5_prod_so5.symm.injective.comp ?_)))
  intro A B h
  exact congrArg Prod.fst h

private theorem bivectorNegHom_injective : Function.Injective bivectorNegHom := by
  refine so55ToCl55BivectorLieHom_injective.comp (kreinToSplitLieEquiv.symm.injective.comp
    (Subtype.val_injective.comp (compactK_equiv_so5_prod_so5.symm.injective.comp ?_)))
  intro A B h
  exact congrArg Prod.snd h

private theorem so5Lie_eq_sum_skewUpperGen (A : so5Lie) :
    A = ∑ p : skewUpperPair 5, A.1 p.1.1 p.1.2 • skewUpperGen p := by
  have hM : A.1ᵀ = -A.1 := by
    have h := (mem_skewAdjoint_iff_add_eq_zero 1 A.1).mp A.2
    simp only [Matrix.one_mul, Matrix.mul_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have hdiag : ∀ i : Fin 5, A.1 i i = 0 := fun i => by
    have h0 := (mem_skewAdjoint_iff_add_eq_zero 1 A.1).mp A.2
    simp only [Matrix.mul_one, Matrix.one_mul] at h0
    exact add_self_eq_zero.mp (congrFun (congrFun h0 i) i)
  have hmap : (∑ p : skewUpperPair 5, A.1 p.1.1 p.1.2 • skewUpperGen p).1 =
      ∑ p : skewUpperPair 5, A.1 p.1.1 p.1.2 • (skewUpperGen p).1 := by
    change (skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 5) (Fin 5) ℝ)).toSubmodule.subtype
      (∑ p : skewUpperPair 5, A.1 p.1.1 p.1.2 • skewUpperGen p) = _
    rw [map_sum]; rfl
  apply Subtype.ext; ext i j
  rw [hmap, Matrix.sum_apply]
  rcases lt_trichotomy i j with hij | rfl | hij
  · let p0 : skewUpperPair 5 := ⟨(i, j), hij⟩
    rw [Finset.sum_eq_single p0]
    · simp [p0, skewUpperGen, ne_of_lt hij, ne_of_gt hij]
    · intro q _ hqp
      simp only [Matrix.smul_apply, smul_eq_mul, skewUpperGen, Matrix.sub_apply, Matrix.single_apply]
      have h1 : ¬(q.1.1 = i ∧ q.1.2 = j) := fun ⟨a, b⟩ => hqp (Subtype.ext (Prod.ext a b))
      have h2 : ¬(q.1.2 = i ∧ q.1.1 = j) := fun ⟨a, b⟩ => by have := q.2; omega
      simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [hdiag i]
    exact (Finset.sum_eq_zero fun q _ => by
      have hq := q.2
      simp only [Matrix.smul_apply, smul_eq_mul, skewUpperGen, Matrix.sub_apply,
        Matrix.single_apply]
      split_ifs with h1 h2
      · omega
      · omega
      · omega
      · simp).symm
  · let p0 : skewUpperPair 5 := ⟨(j, i), hij⟩
    rw [Finset.sum_eq_single p0]
    · have hji : A.1 i j = -A.1 j i := by
        linarith [show A.1 j i = -A.1 i j from congrFun (congrFun hM i) j]
      simp [p0, skewUpperGen, hji, ne_of_lt hij, ne_of_gt hij]
    · intro q _ hqp
      simp only [Matrix.smul_apply, smul_eq_mul, skewUpperGen, Matrix.sub_apply, Matrix.single_apply]
      have h1 : ¬(q.1.1 = i ∧ q.1.2 = j) := fun ⟨a, b⟩ => by have := q.2; omega
      have h2 : ¬(q.1.2 = i ∧ q.1.1 = j) := fun ⟨a, b⟩ => hqp (Subtype.ext (Prod.ext b a))
      simp [h1, h2]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem bivectorPosHom_apply_eq (A : so5Lie) :
    bivectorPosHom A = (1 / 2 : ℝ) • ∑ p : skewUpperPair 5,
      A.1 p.1.1 p.1.2 • (ι55 (e_pos p.1.1) * ι55 (e_pos p.1.2)) := by
  conv_lhs => rw [so5Lie_eq_sum_skewUpperGen A]
  rw [map_sum]
  simp_rw [map_smul]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb := bivector55_compactK_inl_skewUpper p
  change bivectorPosHom (skewUpperGen p) = (1 / 2 : ℝ) • (ι55 (e_pos p.1.1) * ι55 (e_pos p.1.2)) at hb
  rw [hb, smul_comm]

private theorem bivectorNegHom_apply_eq (D : so5Lie) :
    bivectorNegHom D = -(1 / 2 : ℝ) • ∑ p : skewUpperPair 5,
      D.1 p.1.1 p.1.2 • (ι55 (f_neg p.1.1) * ι55 (f_neg p.1.2)) := by
  conv_lhs => rw [so5Lie_eq_sum_skewUpperGen D]
  rw [map_sum]
  simp_rw [map_smul]
  rw [neg_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb := bivector55_compactK_inr_skewUpper p
  change bivectorNegHom (skewUpperGen p) = -(1 / 2 : ℝ) • (ι55 (f_neg p.1.1) * ι55 (f_neg p.1.2)) at hb
  rw [hb, neg_smul, smul_neg, smul_comm]

theorem spacelikeBivectorSubalgebra_eq_range :
    spacelikeBivectorSubalgebra = bivectorPosHom.range := by
  apply le_antisymm
  · rw [spacelikeBivectorSubalgebra, LieSubalgebra.lieSpan_le]
    rintro _ ⟨i, j, hij, rfl⟩
    refine ⟨(2 : ℝ) • skewUpperGen ⟨(i, j), hij⟩, ?_⟩
    change bivectorPosHom ((2 : ℝ) • skewUpperGen ⟨(i, j), hij⟩) = _
    rw [map_smul]
    have hb := bivector55_compactK_inl_skewUpper ⟨(i, j), hij⟩
    change bivectorPosHom (skewUpperGen ⟨(i, j), hij⟩) = _ at hb
    rw [hb, smul_smul]
    norm_num
  · rintro _ ⟨A, rfl⟩
    change bivectorPosHom A ∈ spacelikeBivectorSubalgebra
    rw [bivectorPosHom_apply_eq A]
    change _ ∈ spacelikeBivectorSubalgebra.toSubmodule
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_)
    exact LieSubalgebra.subset_lieSpan ⟨p.1.1, p.1.2, p.2, rfl⟩

theorem timelikeBivectorSubalgebra_eq_range :
    timelikeBivectorSubalgebra = bivectorNegHom.range := by
  apply le_antisymm
  · rw [timelikeBivectorSubalgebra, LieSubalgebra.lieSpan_le]
    rintro _ ⟨i, j, hij, rfl⟩
    refine ⟨(-2 : ℝ) • skewUpperGen ⟨(i, j), hij⟩, ?_⟩
    change bivectorNegHom ((-2 : ℝ) • skewUpperGen ⟨(i, j), hij⟩) = _
    rw [map_smul]
    have hb := bivector55_compactK_inr_skewUpper ⟨(i, j), hij⟩
    change bivectorNegHom (skewUpperGen ⟨(i, j), hij⟩) = _ at hb
    rw [hb, smul_smul]
    norm_num
  · rintro _ ⟨D, rfl⟩
    change bivectorNegHom D ∈ timelikeBivectorSubalgebra
    rw [bivectorNegHom_apply_eq D]
    change _ ∈ timelikeBivectorSubalgebra.toSubmodule
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_)
    exact LieSubalgebra.subset_lieSpan ⟨p.1.1, p.1.2, p.2, rfl⟩

theorem spacelikeBivectorSubalgebra_toSubmodule :
    spacelikeBivectorSubalgebra.toSubmodule = Submodule.span ℝ spacelikeBivectorGenSet := by
  apply le_antisymm
  · rw [spacelikeBivectorSubalgebra_eq_range]
    rintro _ ⟨A, rfl⟩
    change bivectorPosHom A ∈ Submodule.span ℝ spacelikeBivectorGenSet
    rw [bivectorPosHom_apply_eq A]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨p.1.1, p.1.2, p.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, hij, rfl⟩
    exact LieSubalgebra.subset_lieSpan ⟨i, j, hij, rfl⟩

theorem timelikeBivectorSubalgebra_toSubmodule :
    timelikeBivectorSubalgebra.toSubmodule = Submodule.span ℝ timelikeBivectorGenSet := by
  apply le_antisymm
  · rw [timelikeBivectorSubalgebra_eq_range]
    rintro _ ⟨D, rfl⟩
    change bivectorNegHom D ∈ Submodule.span ℝ timelikeBivectorGenSet
    rw [bivectorNegHom_apply_eq D]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨p.1.1, p.1.2, p.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, j, hij, rfl⟩
    exact LieSubalgebra.subset_lieSpan ⟨i, j, hij, rfl⟩

/-- Non-tautological Lie isomorphism `spacelikeBivectorSubalgebra ≃ₗ⁅ℝ⁆ so5Lie` (`finrank = 10`). -/
def spacelikeBivector_equiv_so5 : spacelikeBivectorSubalgebra ≃ₗ⁅ℝ⁆ so5Lie :=
  ((LieEquiv.ofEq _ _ (congrArg SetLike.coe spacelikeBivectorSubalgebra_eq_range)).trans
    (LieEquiv.ofInjective bivectorPosHom bivectorPosHom_injective).symm)

/-- Non-tautological Lie isomorphism `timelikeBivectorSubalgebra ≃ₗ⁅ℝ⁆ so5Lie` (`finrank = 10`). -/
def timelikeBivector_equiv_so5 : timelikeBivectorSubalgebra ≃ₗ⁅ℝ⁆ so5Lie :=
  ((LieEquiv.ofEq _ _ (congrArg SetLike.coe timelikeBivectorSubalgebra_eq_range)).trans
    (LieEquiv.ofInjective bivectorNegHom bivectorNegHom_injective).symm)

theorem finrank_spacelikeBivectorSubalgebra :
    Module.finrank ℝ spacelikeBivectorSubalgebra = 10 := by
  rw [LinearEquiv.finrank_eq spacelikeBivector_equiv_so5.toLinearEquiv, finrank_skewAdjoint_one_5]

theorem finrank_timelikeBivectorSubalgebra :
    Module.finrank ℝ timelikeBivectorSubalgebra = 10 := by
  rw [LinearEquiv.finrank_eq timelikeBivector_equiv_so5.toLinearEquiv, finrank_skewAdjoint_one_5]

private theorem bivector55_noncompactP_single (i j : Fin 5) :
    so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm
      (noncompactPSubmodule.subtype (noncompactP_equiv_mat5.symm (Matrix.single i j 1)))) =
      -(1 / 2 : ℝ) • (ι55 (e_pos i) * ι55 (f_neg j)) := by
  change bivector55 (kreinToSplitLieEquiv.symm
    (noncompactPSubmodule.subtype (noncompactP_equiv_mat5.symm (Matrix.single i j 1)))).1 = _
  rw [bivector55_kreinToSplit_symm_eq]
  have h00 : ∀ a b : Fin 5, (noncompactP_equiv_mat5.symm (Matrix.single i j 1)).1.1
      (Sum.inl a) (Sum.inl b) = 0 := fun _ _ => rfl
  have h11 : ∀ a b : Fin 5, (noncompactP_equiv_mat5.symm (Matrix.single i j 1)).1.1
      (Sum.inr a) (Sum.inr b) = 0 := fun _ _ => rfl
  have h01 : ∀ a b : Fin 5, (noncompactP_equiv_mat5.symm (Matrix.single i j 1)).1.1
      (Sum.inl a) (Sum.inr b) = Matrix.single i j (1 : ℝ) a b := fun _ _ => rfl
  have h10 : ∀ a b : Fin 5, (noncompactP_equiv_mat5.symm (Matrix.single i j 1)).1.1
      (Sum.inr a) (Sum.inl b) = (Matrix.single i j (1 : ℝ))ᵀ a b := fun _ _ => rfl
  simp only [Submodule.coe_subtype, h00, h11, h01, h10, neg_zero, zero_smul,
    Finset.sum_const_zero, add_zero, zero_add]
  have hs1 : (∑ a : Fin 5, ∑ b : Fin 5,
      (-Matrix.single i j (1 : ℝ) a b) • (ι55 (e_pos a) * ι55 (f_neg b))) =
      -(ι55 (e_pos i) * ι55 (f_neg j)) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs2 : (∑ a : Fin 5, ∑ b : Fin 5,
      ((Matrix.single i j (1 : ℝ))ᵀ a b) • (ι55 (f_neg a) * ι55 (e_pos b))) =
      -(ι55 (e_pos i) * ι55 (f_neg j)) := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [f_neg_e_pos_anticomm]
      · intro b _ hb; simp [Matrix.transpose_apply, hb.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by
        simp [Matrix.transpose_apply, ha.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hs1, hs2, ← neg_add, ← two_smul ℝ, smul_neg, smul_smul, neg_smul]
  norm_num

private def bivectorMixedMap : noncompactPSubmodule →ₗ[ℝ] Cl55 :=
  so55ToCl55BivectorLieHom.toLinearMap.comp
    (kreinToSplitLieEquiv.symm.toLinearEquiv.toLinearMap.comp noncompactPSubmodule.subtype)

private theorem bivectorMixedMap_injective : Function.Injective bivectorMixedMap :=
  so55ToCl55BivectorLieHom_injective.comp
    (kreinToSplitLieEquiv.symm.injective.comp Subtype.val_injective)

private theorem bivectorMixedMap_apply_eq (Y : noncompactPSubmodule) :
    bivectorMixedMap Y = -(1 / 2 : ℝ) • ∑ i : Fin 5, ∑ j : Fin 5,
      (noncompactP_equiv_mat5 Y i j) • (ι55 (e_pos i) * ι55 (f_neg j)) := by
  let M := noncompactP_equiv_mat5 Y
  have hM : M = ∑ i : Fin 5, ∑ j : Fin 5, M i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · rw [Matrix.sum_apply, Finset.sum_eq_single b]
      · simp
      · intro y _ hy
        simp [Matrix.single_apply]
        intro hyb; exact False.elim (hy hyb)
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun y _ => by
        simp [Matrix.single_apply]
        intro hxa _; exact False.elim (hx hxa)
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hY : Y = noncompactP_equiv_mat5.symm M := (noncompactP_equiv_mat5.symm_apply_apply Y).symm
  conv_lhs => rw [hY, hM]
  rw [map_sum]
  simp_rw [map_sum, map_smul]
  rw [neg_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb := bivector55_noncompactP_single i j
  change bivectorMixedMap (noncompactP_equiv_mat5.symm (Matrix.single i j 1)) =
    -(1 / 2 : ℝ) • (ι55 (e_pos i) * ι55 (f_neg j)) at hb
  dsimp only [M]
  rw [hb, neg_smul, smul_neg, smul_comm]

theorem mixedBivectorSubmodule_eq_range :
    mixedBivectorSubmodule = LinearMap.range bivectorMixedMap := by
  apply le_antisymm
  · rw [mixedBivectorSubmodule, Submodule.span_le]
    rintro _ ⟨i, j, rfl⟩
    refine ⟨(-2 : ℝ) • noncompactP_equiv_mat5.symm (Matrix.single i j 1), ?_⟩
    rw [map_smul]
    have hb := bivector55_noncompactP_single i j
    change bivectorMixedMap (noncompactP_equiv_mat5.symm (Matrix.single i j 1)) = _ at hb
    rw [hb, smul_smul]
    norm_num
  · rintro _ ⟨Y, rfl⟩
    rw [bivectorMixedMap_apply_eq Y]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨i, j, rfl⟩

theorem finrank_mixedBivectorSubmodule : Module.finrank ℝ mixedBivectorSubmodule = 25 := by
  rw [mixedBivectorSubmodule_eq_range,
    ← LinearEquiv.finrank_eq (LinearEquiv.ofInjective bivectorMixedMap bivectorMixedMap_injective),
    finrank_noncompactPSubmodule]

theorem spacelike_timelike_bivector_commute (X Y : so5Lie) :
    ⁅so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm
        (compactKSubalgebra.incl (compactK_equiv_so5_prod_so5.symm (X, 0)))),
      so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm
        (compactKSubalgebra.incl (compactK_equiv_so5_prod_so5.symm (0, Y))))⁆ = 0 := by
  rw [← so55ToCl55BivectorLieHom.map_lie, ← LieEquiv.map_lie, ← LieHom.map_lie,
    ← LieEquiv.map_lie]
  have h0 : ⁅(X, (0 : so5Lie)), ((0 : so5Lie), Y)⁆ = 0 := by ext <;> simp
  rw [h0, map_zero, map_zero, map_zero, map_zero]

/-- Exact Clifford bivector realization of Cartan `k`:
`so55ToCl55BivectorLieHom` maps `compactKSubalgebra` into `spacelikeBivectorSubalgebra ⊔ timelikeBivectorSubalgebra`. -/
theorem bivector55_maps_compactK_to_spacelike_sup_timelike (X : compactKSubalgebra) :
    so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm X.1) ∈
      (spacelikeBivectorSubalgebra ⊔ timelikeBivectorSubalgebra : LieSubalgebra ℝ Cl55) := by
  let p := compactK_equiv_so5_prod_so5 X
  have hp : X = compactK_equiv_so5_prod_so5.symm (p.1, 0) +
      compactK_equiv_so5_prod_so5.symm (0, p.2) := by
    rw [← map_add]
    simp [p]
  have h1 : so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm
      (compactK_equiv_so5_prod_so5.symm (p.1, 0)).1) ∈ spacelikeBivectorSubalgebra := by
    rw [spacelikeBivectorSubalgebra_eq_range]
    exact ⟨p.1, rfl⟩
  have h2 : so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm
      (compactK_equiv_so5_prod_so5.symm (0, p.2)).1) ∈ timelikeBivectorSubalgebra := by
    rw [timelikeBivectorSubalgebra_eq_range]
    exact ⟨p.2, rfl⟩
  have hval : X.1 = (compactK_equiv_so5_prod_so5.symm (p.1, 0)).1 +
      (compactK_equiv_so5_prod_so5.symm (0, p.2)).1 := congrArg Subtype.val hp
  rw [hval, map_add, map_add]
  exact LieSubalgebra.add_mem _
    ((le_sup_left : spacelikeBivectorSubalgebra ≤
      spacelikeBivectorSubalgebra ⊔ timelikeBivectorSubalgebra) h1)
    ((le_sup_right : timelikeBivectorSubalgebra ≤
      spacelikeBivectorSubalgebra ⊔ timelikeBivectorSubalgebra) h2)

theorem bivector55_compactK_surj_spacelike_sup_timelike :
    ∀ Z ∈ (spacelikeBivectorSubalgebra ⊔ timelikeBivectorSubalgebra : LieSubalgebra ℝ Cl55),
      ∃ X : compactKSubalgebra,
        so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm X.1) = Z := by
  intro Z hZ
  have hsub : Z ∈ (spacelikeBivectorSubalgebra.toSubmodule ⊔ timelikeBivectorSubalgebra.toSubmodule) := by
    have heq : (spacelikeBivectorSubalgebra ⊔ timelikeBivectorSubalgebra : LieSubalgebra ℝ Cl55).toSubmodule =
        spacelikeBivectorSubalgebra.toSubmodule ⊔ timelikeBivectorSubalgebra.toSubmodule := by
      apply le_antisymm
      · have : spacelikeBivectorSubalgebra ≤
            ({ toSubmodule := spacelikeBivectorSubalgebra.toSubmodule ⊔
                timelikeBivectorSubalgebra.toSubmodule
               lie_mem' := by
                intro a b ha hb
                rcases Submodule.mem_sup.mp ha with ⟨a1, ha1, a2, ha2, rfl⟩
                rcases Submodule.mem_sup.mp hb with ⟨b1, hb1, b2, hb2, rfl⟩
                rw [add_lie, lie_add, lie_add]
                have h012 : ⁅a1, b2⁆ = 0 := by
                  rw [spacelikeBivectorSubalgebra_eq_range] at ha1
                  rw [timelikeBivectorSubalgebra_eq_range] at hb2
                  rcases ha1 with ⟨A, rfl⟩
                  rcases hb2 with ⟨B, rfl⟩
                  exact spacelike_timelike_bivector_commute A B
                have h021 : ⁅a2, b1⁆ = 0 := by
                  rw [timelikeBivectorSubalgebra_eq_range] at ha2
                  rw [spacelikeBivectorSubalgebra_eq_range] at hb1
                  rcases ha2 with ⟨B, rfl⟩
                  rcases hb1 with ⟨A, rfl⟩
                  rw [← lie_skew]
                  have hcom := spacelike_timelike_bivector_commute A B
                  rw [← neg_zero, neg_inj]
                  exact hcom
                rw [h012, h021, add_zero, zero_add]
                exact Submodule.add_mem _
                  (Submodule.mem_sup_left (spacelikeBivectorSubalgebra.lie_mem ha1 hb1))
                  (Submodule.mem_sup_right (timelikeBivectorSubalgebra.lie_mem ha2 hb2)) } :
              LieSubalgebra ℝ Cl55) := fun x hx => Submodule.mem_sup_left hx
        have hsup := sup_le this (fun x hx => Submodule.mem_sup_right hx)
        exact hsup
      · exact sup_le (le_sup_left : spacelikeBivectorSubalgebra ≤ _)
          (le_sup_right : timelikeBivectorSubalgebra ≤ _)
    rw [← heq]; exact hZ
  rcases Submodule.mem_sup.mp hsub with ⟨Z1, hZ1, Z2, hZ2, rfl⟩
  rw [spacelikeBivectorSubalgebra_eq_range] at hZ1
  rw [timelikeBivectorSubalgebra_eq_range] at hZ2
  rcases hZ1 with ⟨A, rfl⟩
  rcases hZ2 with ⟨D, rfl⟩
  refine ⟨compactK_equiv_so5_prod_so5.symm (A, D), ?_⟩
  have hp : compactK_equiv_so5_prod_so5.symm (A, D) =
      compactK_equiv_so5_prod_so5.symm (A, 0) + compactK_equiv_so5_prod_so5.symm (0, D) := by
    rw [← map_add]; simp
  have hval : (compactK_equiv_so5_prod_so5.symm (A, D)).1 =
      (compactK_equiv_so5_prod_so5.symm (A, 0)).1 + (compactK_equiv_so5_prod_so5.symm (0, D)).1 :=
    congrArg Subtype.val hp
  rw [hval, map_add, map_add]
  rfl

/-- Exact Clifford bivector realization of noncompact `p`:
`so55ToCl55BivectorLieHom` maps `noncompactPSubmodule` onto `mixedBivectorSubmodule`. -/
theorem bivector55_maps_noncompactP_to_mixed (X : noncompactPSubmodule) :
    so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm X.1) ∈ mixedBivectorSubmodule := by
  rw [mixedBivectorSubmodule_eq_range]
  exact ⟨X, rfl⟩

theorem bivector55_noncompactP_surj_mixed :
    ∀ Z ∈ mixedBivectorSubmodule,
      ∃ Y : noncompactPSubmodule,
        so55ToCl55BivectorLieHom (kreinToSplitLieEquiv.symm Y.1) = Z := by
  intro Z hZ
  rw [mixedBivectorSubmodule_eq_range] at hZ
  exact hZ

/-- OpenGauss closed non-commutativity witness for `compactKSubalgebra`. -/
theorem compactK_noncommutative : ∃ X Y : compactKSubalgebra, ⁅X, Y⁆ ≠ 0 := by
  let E01 : so5Lie := skewUpperGen ⟨(0, 1), by decide⟩
  let E12 : so5Lie := skewUpperGen ⟨(1, 2), by decide⟩
  refine ⟨compactK_equiv_so5_prod_so5.symm (E01, 0),
    compactK_equiv_so5_prod_so5.symm (E12, 0), ?_⟩
  intro h
  have h' := congrArg (fun Z => (compactK_equiv_so5_prod_so5 Z).1.1 0 2) h
  have h0 : (compactK_equiv_so5_prod_so5 ⁅compactK_equiv_so5_prod_so5.symm (E01, 0),
      compactK_equiv_so5_prod_so5.symm (E12, 0)⁆).1 = ⁅E01, E12⁆ := by
    rw [compactK_equiv_so5_prod_so5.map_lie]
    rfl
  rw [h0] at h'
  simp only [LieSubalgebra.coe_bracket, Ring.lie_def, E01, E12, skewUpperGen,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_five] at h'
  norm_num at h'

private theorem mat_single01_mul_single10_ne {n : ℕ} {R : Type*} [Semiring R] [Nontrivial R]
    (h1 : 0 < n) (h2 : 1 < n) :
    (Matrix.single (⟨0, h1⟩ : Fin n) (⟨1, h2⟩ : Fin n) (1 : R)) *
      (Matrix.single (⟨1, h2⟩ : Fin n) (⟨0, h1⟩ : Fin n) (1 : R)) ≠
      (Matrix.single (⟨1, h2⟩ : Fin n) (⟨0, h1⟩ : Fin n) (1 : R)) *
      (Matrix.single (⟨0, h1⟩ : Fin n) (⟨1, h2⟩ : Fin n) (1 : R)) := by
  intro h
  have h00 := congrFun (congrFun h (⟨0, h1⟩ : Fin n)) (⟨0, h1⟩ : Fin n)
  have h10 : (⟨1, h2⟩ : Fin n) ≠ ⟨0, h1⟩ := by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, Matrix.single_apply, h10, false_and, and_false, ite_false,
    mul_zero, Finset.sum_const_zero, true_and, and_true] at h00
  rw [Finset.sum_eq_single (⟨1, h2⟩ : Fin n)] at h00
  · simp only [ite_true, mul_one] at h00
    exact one_ne_zero h00
  · intro x _ hx
    simp [hx.symm]
  · intro hmem; exact absurd (Finset.mem_univ (⟨1, h2⟩ : Fin n)) hmem

def mat2R_A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1
def mat2R_B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 0 1
theorem mat2R_noncomm : mat2R_A * mat2R_B ≠ mat2R_B * mat2R_A :=
  mat_single01_mul_single10_ne (by decide) (by decide)

def mat3R_A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1
def mat3R_B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 0 1
theorem mat3R_noncomm : mat3R_A * mat3R_B ≠ mat3R_B * mat3R_A :=
  mat_single01_mul_single10_ne (by decide) (by decide)

def mat4R_A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 1 1
def mat4R_B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 1 0 1
theorem mat4R_noncomm : mat4R_A * mat4R_B ≠ mat4R_B * mat4R_A :=
  mat_single01_mul_single10_ne (by decide) (by decide)

def mat5R_A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single 0 1 1
def mat5R_B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single 1 0 1
theorem mat5R_noncomm : mat5R_A * mat5R_B ≠ mat5R_B * mat5R_A :=
  mat_single01_mul_single10_ne (by decide) (by decide)

def mat5C_A : Matrix (Fin 5) (Fin 5) ℂ := Matrix.single 0 1 1
def mat5C_B : Matrix (Fin 5) (Fin 5) ℂ := Matrix.single 1 0 1
theorem mat5C_noncomm : mat5C_A * mat5C_B ≠ mat5C_B * mat5C_A :=
  mat_single01_mul_single10_ne (by decide) (by decide)

def mat10R_A : Matrix (Fin 10) (Fin 10) ℝ := Matrix.single 0 1 1
def mat10R_B : Matrix (Fin 10) (Fin 10) ℝ := Matrix.single 1 0 1
theorem mat10R_noncomm : mat10R_A * mat10R_B ≠ mat10R_B * mat10R_A :=
  mat_single01_mul_single10_ne (by decide) (by decide)

def mat2C_A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
def mat2C_B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
theorem mat2C_noncomm : mat2C_A * mat2C_B ≠ mat2C_B * mat2C_A :=
  mat_single01_mul_single10_ne (by decide) (by decide)

def mat3C_A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1
def mat3C_B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 1 0 1
theorem mat3C_noncomm : mat3C_A * mat3C_B ≠ mat3C_B * mat3C_A :=
  mat_single01_mul_single10_ne (by decide) (by decide)

def mat32R_A : Matrix (Fin 32) (Fin 32) ℝ := Matrix.single 0 1 1
def mat32R_B : Matrix (Fin 32) (Fin 32) ℝ := Matrix.single 1 0 1
theorem mat32R_noncomm : mat32R_A * mat32R_B ≠ mat32R_B * mat32R_A :=
  mat_single01_mul_single10_ne (by decide) (by decide)

end CartanDecompositionAndCompactSubgroups

end InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras



