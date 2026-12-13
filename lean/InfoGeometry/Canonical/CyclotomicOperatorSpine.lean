/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Algebra.KantorTripleFiveGrading
import InfoGeometry.Lie.G2DoubleStarRootDecomposition
import InfoGeometry.Physics.Algebra.TripotentLeftRightPeirceProjectors
import Omega.Zeta.CyclotomicSectorIdentity

noncomputable section

namespace InfoGeometry.Canonical.CyclotomicOperatorSpine

open Polynomial
open InfoGeometry.Algebra.KantorTripleFiveGrading
open InfoGeometry.Lie.G2DoubleStarRootDecomposition
open InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition
open Omega.Zeta.CyclotomicSectorIdentity

/-!
This file records the theorem-safe algebraic content of the proposed
"cyclotomic operator spectrum" picture.

The factorization identities below are identities of polynomials evaluated on
one associative endomorphism.  They do **not** assert that an arbitrary
operator has this minimal polynomial, nor do they identify the native G2 root
weights or Leech-lattice data with eigenvalues of one universal operator.
-/

section OperatorPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "EndV" => Module.End ℂ V

/-- Every value of an eventually periodic sequence occurs before `k + r`. -/
theorem exists_lt_add_eq_of_eventually_periodic
    {α : Type*} (s : ℕ → α) (k r : ℕ) (hr : 0 < r)
    (hperiod : ∀ n, k ≤ n → s (n + r) = s n) (n : ℕ) :
    ∃ m, m < k + r ∧ s n = s m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hsmall : n < k + r
      · exact ⟨n, hsmall, rfl⟩
      · have hlarge : k + r ≤ n := Nat.le_of_not_gt hsmall
        have hk : k ≤ n - r := by omega
        have hn_pos : 0 < n := Nat.lt_of_lt_of_le hr (Nat.le_trans (Nat.le_add_left r k) hlarge)
        have hlt : n - r < n := Nat.sub_lt hn_pos hr
        obtain ⟨m, hm, hsm⟩ := ih (n - r) hlt
        refine ⟨m, hm, ?_⟩
        calc
          s n = s ((n - r) + r) := by congr 1 <;> omega
          _ = s (n - r) := hperiod (n - r) hk
          _ = s m := hsm

/-- Existence of an index satisfying any predicate reduces to the finite prefix. -/
theorem exists_iff_exists_lt_add_of_eventually_periodic
    {α : Type*} (s : ℕ → α) (k r : ℕ) {P : α → Prop} (hr : 0 < r)
    (hperiod : ∀ n, k ≤ n → s (n + r) = s n) :
    (∃ n, P (s n)) ↔ ∃ n, n < k + r ∧ P (s n) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm, hEq⟩ := exists_lt_add_eq_of_eventually_periodic s k r hr hperiod n
    exact ⟨m, hm, hEq ▸ hn⟩
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩

/-- A universal predicate on an eventually periodic sequence reduces to its finite prefix. -/
theorem forall_iff_forall_lt_add_of_eventually_periodic
    {α : Type*} (s : ℕ → α) (k r : ℕ) {P : α → Prop} (hr : 0 < r)
    (hperiod : ∀ n, k ≤ n → s (n + r) = s n) :
    (∀ n, P (s n)) ↔ ∀ n, n < k + r → P (s n) := by
  constructor
  · intro h n _
    exact h n
  · intro h n
    obtain ⟨m, hm, hEq⟩ := exists_lt_add_eq_of_eventually_periodic s k r hr hperiod n
    rw [hEq]
    exact h m hm

/-- Zero detection is a specialization of the predicate-independent reduction. -/
theorem exists_eq_zero_iff_exists_lt_of_eventually_periodic
    {α : Type*} [Zero α] (s : ℕ → α) (k r : ℕ) (hr : 0 < r)
    (hperiod : ∀ n, k ≤ n → s (n + r) = s n) :
    (∃ n, s n = 0) ↔ ∃ n, n < k + r ∧ s n = 0 := by
  exact exists_iff_exists_lt_add_of_eventually_periodic s k r (P := fun x => x = 0) hr hperiod

/-- Evaluation of Phi_1 at an endomorphism. -/
def phi1Eval (T : EndV) : EndV := T - 1

/-- Evaluation of Phi_2 at an endomorphism. -/
def phi2Eval (T : EndV) : EndV := T + 1

/-- Evaluation of Phi_3 at an endomorphism. -/
def phi3Eval (T : EndV) : EndV := T ^ 2 + T + 1

/-- Evaluation of Phi_4 at an endomorphism. -/
def phi4Eval (T : EndV) : EndV := T ^ 2 + 1

/-- Evaluation of Phi_6 at an endomorphism. -/
def phi6Eval (T : EndV) : EndV := T ^ 2 - T + 1

/-- Evaluation of Phi_8 at an endomorphism. -/
def phi8Eval (T : EndV) : EndV := T ^ 4 + 1

/-- Evaluation of Phi_12 at an endomorphism. -/
def phi12Eval (T : EndV) : EndV := T ^ 4 - T ^ 2 + 1

/-- Evaluation of Phi_24 at an endomorphism. -/
def phi24Eval (T : EndV) : EndV := T ^ 8 - T ^ 4 + 1

/-- Product of the cyclotomic factors indexed by the divisors of 6. -/
def divisorProduct6 (T : EndV) : EndV :=
  phi1Eval T * phi2Eval T * phi3Eval T * phi6Eval T

/-- Product of the cyclotomic factors indexed by the divisors of 12. -/
def divisorProduct12 (T : EndV) : EndV :=
  phi1Eval T * phi2Eval T * phi3Eval T * phi4Eval T *
    phi6Eval T * phi12Eval T

/-- Product of the cyclotomic factors indexed by the divisors of 24. -/
def divisorProduct24 (T : EndV) : EndV :=
  phi1Eval T * phi2Eval T * phi3Eval T * phi4Eval T *
    phi6Eval T * phi8Eval T * phi12Eval T * phi24Eval T

/-- The proposed degree-25 annihilating expression `T * (T^24 - 1)`. -/
def masterP25 (T : EndV) : EndV := T * (T ^ 24 - 1)

/-- Exact factorization `prod_{d|6} Phi_d(T) = T^6 - 1`. -/
theorem divisorProduct6_eq (T : EndV) :
    divisorProduct6 T = T ^ 6 - 1 := by
  unfold divisorProduct6 phi1Eval phi2Eval phi3Eval phi6Eval
  noncomm_ring

/-- Exact factorization `prod_{d|12} Phi_d(T) = T^12 - 1`. -/
theorem divisorProduct12_eq (T : EndV) :
    divisorProduct12 T = T ^ 12 - 1 := by
  unfold divisorProduct12 phi1Eval phi2Eval phi3Eval phi4Eval phi6Eval phi12Eval
  noncomm_ring

/-- Exact factorization `prod_{d|24} Phi_d(T) = T^24 - 1`. -/
theorem divisorProduct24_eq (T : EndV) :
    divisorProduct24 T = T ^ 24 - 1 := by
  unfold divisorProduct24 phi1Eval phi2Eval phi3Eval phi4Eval phi6Eval
    phi8Eval phi12Eval phi24Eval
  noncomm_ring

/-- Exact factorization of the degree-25 expression. -/
theorem masterP25_factorization (T : EndV) :
    masterP25 T = T * divisorProduct24 T := by
  rw [masterP25, divisorProduct24_eq]

/-- An operator of order dividing 24 is annihilated by the degree-25 expression. -/
theorem masterP25_eq_zero_of_pow24_eq_one
    (T : EndV) (hT : T ^ 24 = 1) :
    masterP25 T = 0 := by
  simp [masterP25, hT]

/-- The polynomial certificate `masterP25 T = 0` gives period 24 for positive
powers, and therefore for every linear observation of those powers. -/
theorem masterP25_observation_periodic
    (T : EndV) (v : V) (observe : V →ₗ[ℂ] ℂ)
    (hT : masterP25 T = 0) :
    ∀ n, 1 ≤ n → observe ((T ^ (n + 24)) v) = observe ((T ^ n) v) := by
  have hpow : T ^ 25 = T := by
    have hfactor : T ^ 25 - T = T * (T ^ 24 - 1) := by noncomm_ring
    have hzero : T ^ 25 - T = 0 := by
      rw [hfactor]
      simpa [masterP25] using hT
    exact (sub_eq_zero.mp hzero)
  have hperiod : ∀ n, 1 ≤ n → T ^ (n + 24) = T ^ n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    calc
      T ^ (m + 1 + 24) = T ^ (m + (24 + 1)) := by congr 1
      _ = T ^ m * T ^ (24 + 1) := by rw [pow_add]
      _ = T ^ m * T := by rw [hpow]
      _ = T ^ (m + 1) := by rw [pow_succ]
  intro n hn
  rw [hperiod n hn]

/-- A zero in a linear observation of an endomorphism annihilated by
`masterP25` occurs among indices `0` through `24`. -/
theorem masterP25_observation_eq_zero_iff_exists_lt_25
    (T : EndV) (v : V) (observe : V →ₗ[ℂ] ℂ)
    (hT : masterP25 T = 0) :
    (∃ n, observe ((T ^ n) v) = 0) ↔
      ∃ n, n < 25 ∧ observe ((T ^ n) v) = 0 := by
  simpa using
    (exists_eq_zero_iff_exists_lt_of_eventually_periodic
      (fun n => observe ((T ^ n) v)) 1 24 (by norm_num)
      (masterP25_observation_periodic T v observe hT))

/-- Any predicate of a linear observation under a `masterP25` operator is
decided by the first 25 terms. -/
theorem masterP25_observation_forall_iff_lt_25
    (T : EndV) (v : V) (observe : V →ₗ[ℂ] ℂ) (P : ℂ → Prop)
    (hT : masterP25 T = 0) :
    (∀ n, P (observe ((T ^ n) v))) ↔
      ∀ n, n < 25 → P (observe ((T ^ n) v)) := by
  exact forall_iff_forall_lt_add_of_eventually_periodic
    (fun n => observe ((T ^ n) v)) 1 24 (P := P) (by norm_num)
    (masterP25_observation_periodic T v observe hT)

/-- Tripotency gives the exact factor `T Phi_1(T) Phi_2(T) = 0`. -/
theorem tripotent_factor_zero
    (T : EndV) (hT : T ^ 3 = T) :
    T * phi1Eval T * phi2Eval T = 0 := by
  unfold phi1Eval phi2Eval
  calc
    T * (T - 1) * (T + 1) = T ^ 3 - T := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr hT

/-- The relation `T^3 = -T` gives the `T Phi_4(T)` factor. -/
theorem complex_cubic_factor_zero
    (T : EndV) (hT : T ^ 3 = -T) :
    T * phi4Eval T = 0 := by
  unfold phi4Eval
  calc
    T * (T ^ 2 + 1) = T ^ 3 + T := by noncomm_ring
    _ = 0 := by rw [hT]; abel

/-- A fourth root of `-1` is exactly a zero of the Phi_8 evaluation. -/
theorem phi8_zero_of_pow4_eq_neg_one
    (T : EndV) (hT : T ^ 4 = -1) :
    phi8Eval T = 0 := by
  unfold phi8Eval
  rw [hT]
  simp

/-- Order dividing six implies order dividing twelve. -/
theorem pow12_eq_one_of_pow6_eq_one
    (T : EndV) (hT : T ^ 6 = 1) :
    T ^ 12 = 1 := by
  calc
    T ^ 12 = (T ^ 6) ^ 2 := by
      rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul]
    _ = 1 := by rw [hT]; simp

/-- Order dividing twelve implies order dividing twenty-four. -/
theorem pow24_eq_one_of_pow12_eq_one
    (T : EndV) (hT : T ^ 12 = 1) :
    T ^ 24 = 1 := by
  calc
    T ^ 24 = (T ^ 12) ^ 2 := by
      rw [show (24 : ℕ) = 12 * 2 by norm_num, pow_mul]
    _ = 1 := by rw [hT]; simp

/-- Hence every order-six operator is annihilated by the 24-stage master expression. -/
theorem masterP25_eq_zero_of_pow6_eq_one
    (T : EndV) (hT : T ^ 6 = 1) :
    masterP25 T = 0 := by
  apply masterP25_eq_zero_of_pow24_eq_one
  exact pow24_eq_one_of_pow12_eq_one T (pow12_eq_one_of_pow6_eq_one T hT)

/-- Likewise for every order-twelve operator. -/
theorem masterP25_eq_zero_of_pow12_eq_one
    (T : EndV) (hT : T ^ 12 = 1) :
    masterP25 T = 0 :=
  masterP25_eq_zero_of_pow24_eq_one T (pow24_eq_one_of_pow12_eq_one T hT)

end OperatorPolynomial

section ConditionalSpectrum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [NoZeroSMulDivisors ℂ V]

local notation "EndV" => Module.End ℂ V

/-- Powers of an endomorphism act by powers of its eigenvalue on an eigenvector. -/
theorem pow_apply_of_eigenpair
    (T : EndV) {v : V} {lam : ℂ} (hv : T v = lam • v) :
    ∀ k : ℕ, (T ^ k) v = lam ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, hv, map_smul, ih, pow_succ, smul_smul]
      congr 1
      ring

/-- Evaluating `P25(T)` on an eigenvector evaluates the scalar polynomial on the eigenvalue. -/
theorem masterP25_apply_eigenpair
    (T : EndV) {v : V} {lam : ℂ} (hv : T v = lam • v) :
    masterP25 T v = (lam * (lam ^ 24 - 1)) • v := by
  rw [masterP25, Module.End.mul_apply]
  change T ((T ^ 24) v - v) = _
  rw [pow_apply_of_eigenpair T hv 24]
  rw [sub_eq_add_neg, map_add, map_neg, map_smul, hv, smul_smul]
  module

/-- If `P25(T)=0`, every eigenvalue is either zero or a 24th root of unity. -/
theorem eigenvalue_zero_or_pow24_eq_one_of_masterP25_eq_zero
    (T : EndV) {v : V} {lam : ℂ}
    (hv0 : v ≠ 0) (hv : T v = lam • v) (hP : masterP25 T = 0) :
    lam = 0 ∨ lam ^ 24 = 1 := by
  have hzero : (lam * (lam ^ 24 - 1)) • v = 0 := by
    rw [← masterP25_apply_eigenpair T hv, hP]
    rfl
  have hscalar : lam * (lam ^ 24 - 1) = 0 :=
    (smul_eq_zero.mp hzero).resolve_right hv0
  rcases mul_eq_zero.mp hscalar with hlam | hpow
  · exact Or.inl hlam
  · exact Or.inr (sub_eq_zero.mp hpow)

/-- Conditional spectral enumeration: every nonzero eigenvalue is one of the explicit 24th roots. -/
theorem eigenvalue_zero_or_rootOfUnity24_of_masterP25_eq_zero
    (T : EndV) {v : V} {lam : ℂ}
    (hv0 : v ≠ 0) (hv : T v = lam • v) (hP : masterP25 T = 0) :
    lam = 0 ∨ ∃ k : ℕ, k < 24 ∧ lam = rootOfUnity 24 k := by
  rcases eigenvalue_zero_or_pow24_eq_one_of_masterP25_eq_zero T hv0 hv hP with
    hlam | hpow
  · exact Or.inl hlam
  · right
    have hprimitive : IsPrimitiveRoot (rootOfUnity 24 1) 24 :=
      isPrimitiveRoot_rootOfUnity_one 24 (by norm_num)
    obtain ⟨k, hk, hkpow⟩ := hprimitive.eq_pow_of_pow_eq_one hpow
    refine ⟨k, hk, ?_⟩
    rw [rootOfUnity_eq_pow_rootOfUnity_one (q := 24) (k := k) (by norm_num)]
    exact hkpow.symm

end ConditionalSpectrum

section ComplexRoots

/-- The existing exact roots-of-unity owner specializes at conductor 24. -/
theorem root_of_unity_product_24 (x : ℂ) :
    ∏ k ∈ Finset.range 24, (1 - x * rootOfUnity 24 k) = 1 - x ^ 24 := by
  exact paper_finite_part_cyclic_lift_cyclotomic_sector 24 (by norm_num) x

end ComplexRoots

section KantorReadout

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The repository's native Kantor owner already proves the displayed first identity. -/
theorem kantor_first_identity_readout
    (K : KantorTripleSystem R V) (u v x y : V) :
    KantorTripleSystem.endCommutator (K.D u v) (K.D x y) =
      K.D (K.D u v x) y - K.D x (K.D v u y) :=
  K.D_comm_D u v x y

end KantorReadout

section PeirceFiveGradeReadout

open InfoGeometry.Physics.Algebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Tripotency of an algebra element induces tripotency of its left regular operator. -/
theorem tripotent_left_regular_readout
    {e : R} (he : e * e * e = e) :
    leftMulLinear e * leftMulLinear e * leftMulLinear e = leftMulLinear e :=
  leftMulLinear_tripotent he

/-- The native five grouped Peirce projectors reconstruct the whole endomorphism space. -/
theorem tripotent_five_grade_projectors_sum_eq_id (e : R) :
    gradeNegTwoProjector e + gradeNegOneProjector e + gradeZeroProjector e +
        gradePosOneProjector e + gradePosTwoProjector e = LinearMap.id :=
  fiveGradeProjectors_sum_eq_id e

/-- Every joint Peirce component is an adjoint eigenvector with weight lambda-mu. -/
theorem tripotent_joint_peirce_adjoint_weight
    {e : R} (he : e * e * e = e)
    (left right : PeirceSign) (x : R) :
    e * jointPeirceProjector e left right x -
        jointPeirceProjector e left right x * e =
      (peirceScalar left - peirceScalar right) •
        jointPeirceProjector e left right x :=
  jointPeirceProjector_adjoint_weight he left right x

end PeirceFiveGradeReadout

section G2Readout

/-- The native double-star readout consists of exactly twelve nonzero root channels. -/
theorem g2_double_star_card : doubleStarIndices.card = 12 :=
  doubleStarIndices_card

/-- The two zero-weight channels are exactly indices 6 and 13. -/
theorem g2_zero_weight_iff (j : Fin 14) :
    rootWeight j = 0 ↔ j = 6 ∨ j = 13 :=
  rootWeight_eq_zero_iff j

/-- The native short-root channel has cardinality six. -/
theorem g2_short_root_card : shortRootIndices.card = 6 :=
  shortRootIndices_card

/-- The native long-root channel has cardinality six. -/
theorem g2_long_root_card : longRootIndices.card = 6 :=
  longRootIndices_card

end G2Readout

section OperatorRecurrenceAndPositivity

set_option autoImplicit false

/-- Recurrence associated with a polynomial `p ∈ R[X]`:
`u (n + d) = ∑ i < d, (-p.coeff i) * u (n + i)`. -/
def recurrenceOfPoly {R : Type*} [CommRing R] (p : R[X]) : LinearRecurrence R where
  order := p.natDegree
  coeffs i := -p.coeff i

/-- Any monic annihilating polynomial `p ∈ R[X]` turns a linear observation
`u n = ℓ ((A ^ n) v)` into a solution of Mathlib's `LinearRecurrence` over `[CommRing R]`,
requiring neither a field nor finite dimensionality. -/
theorem isSolution_of_aeval_monic_eq_zero
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {p : R[X]} (hp : p.Monic) (A : Module.End R V)
    (hA : aeval A p = 0) (v : V) (ℓ : V →ₗ[R] R) :
    (recurrenceOfPoly p).IsSolution (fun n => ℓ ((A ^ n) v)) := by
  intro n
  have hp_sum :
      p = (∑ i ∈ Finset.range p.natDegree, C (p.coeff i) * X ^ i) + X ^ p.natDegree := by
    have h := p.as_sum_range_C_mul_X_pow
    rw [Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at h
    exact h
  have hzero : ℓ (((A ^ n) * aeval A p) v) = 0 := by simp [hA]
  rw [hp_sum, map_add, map_sum, mul_add, LinearMap.add_apply, map_add] at hzero
  have hpow : (A ^ n * aeval A ((X : R[X]) ^ p.natDegree)) v =
      (A ^ (n + p.natDegree)) v := by
    calc
      (A ^ n * aeval A ((X : R[X]) ^ p.natDegree)) v =
          (A ^ n * A ^ p.natDegree) v := by rw [Polynomial.aeval_X_pow]
      _ = (A ^ (n + p.natDegree)) v := by rw [← pow_add]
  have hsum :
      ℓ ((A ^ n * ∑ i ∈ Finset.range p.natDegree, aeval A (C (p.coeff i) * X ^ i)) v) =
        ∑ i : Fin p.natDegree, p.coeff i * ℓ ((A ^ (n + i)) v) := by
    rw [Finset.mul_sum, LinearMap.sum_apply, map_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * ℓ ((A ^ (n + k)) v))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, ← mul_assoc, ← Algebra.commutes,
      mul_assoc, ← pow_add, ← Algebra.smul_def, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [hsum, hpow] at hzero
  dsimp [recurrenceOfPoly]
  simp only [neg_mul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right hzero

/-- General associative-algebra readout: any monic annihilating polynomial `p ∈ R[X]`
turns `u n = ℓ (a ^ n)` into a solution of `LinearRecurrence R`. -/
theorem powerReadout_isSolution_of_aeval_monic_eq_zero
    {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    {p : R[X]} (hp : p.Monic) (a : B) (ha : aeval a p = 0) (ℓ : B →ₗ[R] R) :
    (recurrenceOfPoly p).IsSolution (fun n => ℓ (a ^ n)) := by
  have hL : aeval (Algebra.lmul R B a : Module.End R B) p = 0 := by
    rw [Polynomial.aeval_algHom_apply (Algebra.lmul R B) a p, ha, map_zero]
  have hsol := isSolution_of_aeval_monic_eq_zero hp (Algebra.lmul R B a : Module.End R B) hL (1 : B) ℓ
  have hpow : ∀ n : ℕ, ((Algebra.lmul R B a : Module.End R B) ^ n) (1 : B) = a ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        change a * a ^ n = a ^ (n + 1)
        rw [← pow_succ']
  refine (Eq.mp ?_ hsol)
  simp only [hpow]

/-- Every linear readout `ℓ (A ^ n)` (including trace and entries) of a finite matrix over any
`CommRing` satisfies its Cayley–Hamilton `LinearRecurrence`. -/
theorem matrix_powerReadout_isSolution
    {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (ℓ : Matrix n n R →ₗ[R] R) :
    (recurrenceOfPoly A.charpoly).IsSolution (fun k => ℓ (A ^ k)) :=
  powerReadout_isSolution_of_aeval_monic_eq_zero
    (Matrix.charpoly_monic A) A (Matrix.aeval_self_charpoly A) ℓ

/-- Matrix entry sequences `k ↦ (A ^ k) i j` satisfy the Cayley–Hamilton linear recurrence. -/
theorem matrix_entry_isSolution
    {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (i j : n) :
    (recurrenceOfPoly A.charpoly).IsSolution (fun k => (A ^ k) i j) :=
  matrix_powerReadout_isSolution A
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Mixed nilpotent-plus-rotation integer matrix witnessing genuine transient index `2` and
period `4` (`A ^ 6 = A ^ 2`, `A ^ 5 ≠ A`). -/
theorem nilpotent_rotation_block_pow_six_eq_pow_two :
    let A : Matrix (Fin 4) (Fin 4) ℤ :=
      !![0, 1, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, -1;
         0, 0, 1, 0]
    A ^ 6 = A ^ 2 ∧ A ^ 5 ≠ A := by
  decide

/-- Matrix units in the same `4 × 4` integer matrix carrier used above do not commute. -/
def matI : Matrix (Fin 4) (Fin 4) ℤ :=
  !![(0 : ℤ), 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

def matJ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![(0 : ℤ), 0, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

theorem matI_mul_matJ_ne_matJ_mul_matI : matI * matJ ≠ matJ * matI := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  norm_num [matI, matJ, Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Monic degree-25 annihilating polynomial `X * (X ^ 24 - 1)`. -/
def masterP25Poly (R : Type*) [CommRing R] : R[X] :=
  X * (X ^ 24 - 1)

theorem masterP25Poly_monic (R : Type*) [CommRing R] : (masterP25Poly R).Monic :=
  monic_X.mul (monic_X_pow_sub_C (1 : R) (by decide))

/-- Ring-general periodicity from `A * (A ^ 24 - 1) = 0`: `A ^ (n + 24) = A ^ n` for `1 ≤ n`. -/
theorem masterP25_pow_add_24_eq_pow
    {R : Type*} [Ring R] {A : R} (h25 : A * (A ^ 24 - 1) = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    A ^ (n + 24) = A ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hpow : A ^ 25 = A := by
    have hfactor : A ^ 25 - A = A * (A ^ 24 - 1) := by noncomm_ring
    exact sub_eq_zero.mp (hfactor.trans h25)
  calc
    A ^ (m + 1 + 24) = A ^ (m + 25) := by congr 1
    _ = A ^ m * A ^ 25 := pow_add A m 25
    _ = A ^ m * A := by rw [hpow]
    _ = A ^ (m + 1) := by rw [pow_succ]

/-- Linear observables of an operator annihilated by `X * (X ^ 24 - 1)` satisfy a
`LinearRecurrence` over any commutative ring `R`. -/
theorem masterP25_observation_isSolution
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {A : Module.End R V} (h25 : A * (A ^ 24 - 1) = 0) (v : V) (ℓ : V →ₗ[R] R) :
    (recurrenceOfPoly (masterP25Poly R)).IsSolution (fun n => ℓ ((A ^ n) v)) := by
  refine isSolution_of_aeval_monic_eq_zero (masterP25Poly_monic R) A ?_ v ℓ
  simpa [masterP25Poly] using h25

/-- Over any commutative ring `R`, zero detection of `ℓ ((A ^ n) v)` reduces to `n < 25`
whenever `A * (A ^ 24 - 1) = 0`. -/
theorem masterP25_observation_eq_zero_iff_exists_lt_25_of_commRing
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {A : Module.End R V} (h25 : A * (A ^ 24 - 1) = 0) (v : V) (ℓ : V →ₗ[R] R) :
    (∃ n, ℓ ((A ^ n) v) = 0) ↔ ∃ n, n < 25 ∧ ℓ ((A ^ n) v) = 0 := by
  refine exists_iff_exists_lt_add_of_eventually_periodic
    (fun n => ℓ ((A ^ n) v)) 1 24 (P := fun x => x = 0) (by decide) ?_
  intro n hn
  rw [masterP25_pow_add_24_eq_pow h25 hn]

/-- Over any preordered commutative ring `R` (e.g., `ℤ`, `ℚ`, `ℝ`), global nonnegativity of
`ℓ ((A ^ n) v)` reduces to the first 25 terms whenever `A * (A ^ 24 - 1) = 0`. -/
theorem masterP25_observation_nonneg_iff_forall_lt_25
    {R V : Type*} [CommRing R] [LE R] [AddCommGroup V] [Module R V]
    {A : Module.End R V} (h25 : A * (A ^ 24 - 1) = 0) (v : V) (ℓ : V →ₗ[R] R) :
    (∀ n, 0 ≤ ℓ ((A ^ n) v)) ↔ ∀ n, n < 25 → 0 ≤ ℓ ((A ^ n) v) := by
  refine forall_iff_forall_lt_add_of_eventually_periodic
    (fun n => ℓ ((A ^ n) v)) 1 24 (P := fun x => 0 ≤ x) (by decide) ?_
  intro n hn
  rw [masterP25_pow_add_24_eq_pow h25 hn]

end OperatorRecurrenceAndPositivity

end InfoGeometry.Canonical.CyclotomicOperatorSpine
