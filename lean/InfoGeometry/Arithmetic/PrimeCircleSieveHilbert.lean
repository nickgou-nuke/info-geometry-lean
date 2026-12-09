/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.PrimeCircleSieve
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-!
# The prime-coordinate projection and the collision operator on real ℓ²

Coordinate `i : ℕ` represents the integer `i + 2`. The prime-coordinate
projection is a bounded orthogonal projection. The collision operator is a
native `LinearPMap` with the explicit maximal square-summability domain of its
diagonal multiplier. Its kernel is precisely the range of the prime projection.

No operator-norm sum of all the proper-multiple projections is asserted.
The collision weights are unbounded, and the operator has no bounded extension.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.PrimeCircleSieve

open scoped BigOperators ENNReal

/-- Real square-summable sequences; coordinate `i` labels the integer `i + 2`. -/
abbrev SieveHilbert := lp (fun _ : ℕ => ℝ) 2

/-- Retaining a set of coordinates gives a native continuous linear map. -/
def coordinateProjection (p : ℕ → Prop) : SieveHilbert →L[ℝ] SieveHilbert := by
  classical
  exact lp.mapCLM 2 (fun i => if p i then ContinuousLinearMap.id ℝ ℝ else 0)
    (K := 1) (by norm_num) (fun i => by split_ifs <;> simp)

open scoped Classical in
@[simp]
theorem coordinateProjection_apply (p : ℕ → Prop) (x : SieveHilbert) (i : ℕ) :
    coordinateProjection p x i = if p i then x i else 0 := by
  classical
  by_cases hi : p i <;> simp [coordinateProjection, lp.mapCLM, hi]

theorem coordinateProjection_norm_le (p : ℕ → Prop) (x : SieveHilbert) :
    ‖coordinateProjection p x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  classical
  rw [coordinateProjection_apply]
  split_ifs <;> simp

theorem coordinateProjection_idempotent (p : ℕ → Prop) :
    coordinateProjection p * coordinateProjection p = coordinateProjection p := by
  classical
  ext x i
  by_cases hi : p i <;> simp [mul_apply_eq_comp, hi]

theorem coordinateProjection_isSelfAdjoint (p : ℕ → Prop) :
    IsSelfAdjoint (coordinateProjection p) := by
  classical
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  by_cases hi : p i <;> simp [hi]

/-- Every coordinate selection is an orthogonal projection in Mathlib's star algebra. -/
theorem coordinateProjection_isStarProjection (p : ℕ → Prop) :
    IsStarProjection (coordinateProjection p) :=
  ⟨coordinateProjection_idempotent p, coordinateProjection_isSelfAdjoint p⟩

/-- Projection onto the proper multiples of a chain step. Steps zero and one contribute zero. -/
def chainProjection (d : ℕ) : SieveHilbert →L[ℝ] SieveHilbert :=
  coordinateProjection (fun i => d ∈ collisionDivisors (i + 2))

theorem chainProjection_isStarProjection (d : ℕ) :
    IsStarProjection (chainProjection d) :=
  coordinateProjection_isStarProjection _

/-- The prime-coordinate projection on the infinite Hilbert space. -/
def primeProjection : SieveHilbert →L[ℝ] SieveHilbert :=
  coordinateProjection (fun i => Nat.Prime (i + 2))

@[simp]
theorem primeProjection_apply (x : SieveHilbert) (i : ℕ) :
    primeProjection x i = if Nat.Prime (i + 2) then x i else 0 := by
  rw [primeProjection]
  convert coordinateProjection_apply (fun j => Nat.Prime (j + 2)) x i

theorem primeProjection_isStarProjection : IsStarProjection primeProjection :=
  coordinateProjection_isStarProjection _

theorem primeProjection_norm_le (x : SieveHilbert) : ‖primeProjection x‖ ≤ ‖x‖ :=
  coordinateProjection_norm_le _ _

theorem primeProjection_eq_self_iff (x : SieveHilbert) :
    primeProjection x = x ↔ ∀ i, ¬Nat.Prime (i + 2) → x i = 0 := by
  constructor
  · intro hx i hi
    have heq := congrArg (fun y : SieveHilbert => y i) hx
    simpa [hi] using heq.symm
  · intro hx
    apply lp.ext
    funext i
    by_cases hi : Nat.Prime (i + 2) <;> simp [hi, hx]

theorem mem_range_primeProjection_iff (x : SieveHilbert) :
    x ∈ LinearMap.range primeProjection.toLinearMap ↔
      ∀ i, ¬Nat.Prime (i + 2) → x i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    simp [hi]
  · intro hx
    exact ⟨x, (primeProjection_eq_self_iff x).mpr hx⟩

/-- The coordinate formula defining the unbounded collision operator. -/
def collisionFunction (x : SieveHilbert) (i : ℕ) : ℝ :=
  (collisionCount (i + 2) : ℝ) * x i

/-- The maximal diagonal-multiplier domain: the weighted sequence must remain in ℓ². -/
def collisionDomain : Submodule ℝ SieveHilbert where
  carrier := {x | Memℓp (collisionFunction x) 2}
  zero_mem' := by
    change Memℓp (collisionFunction (0 : SieveHilbert)) 2
    have hzero : collisionFunction (0 : SieveHilbert) = (0 : ℕ → ℝ) := by
      funext i
      change (collisionCount (i + 2) : ℝ) * 0 = 0
      exact mul_zero _
    rw [hzero]
    exact zero_memℓp
  add_mem' := by
    intro x y hx hy
    change Memℓp (collisionFunction x) 2 at hx
    change Memℓp (collisionFunction y) 2 at hy
    change Memℓp (collisionFunction (x + y)) 2
    have hadd : collisionFunction (x + y) = collisionFunction x + collisionFunction y := by
      funext i
      change (collisionCount (i + 2) : ℝ) * (x i + y i) =
        (collisionCount (i + 2) : ℝ) * x i + (collisionCount (i + 2) : ℝ) * y i
      exact mul_add _ _ _
    rw [hadd]
    exact Memℓp.add hx hy
  smul_mem' := by
    intro c x hx
    change Memℓp (collisionFunction x) 2 at hx
    change Memℓp (collisionFunction (c • x)) 2
    have hsmul : collisionFunction (c • x) = c • collisionFunction x := by
      funext i
      change (collisionCount (i + 2) : ℝ) * (c * x i) =
        c * ((collisionCount (i + 2) : ℝ) * x i)
      exact mul_left_comm _ _ _
    rw [hsmul]
    exact Memℓp.const_smul hx c

/-- The collision operator, without an unjustified continuity assertion. -/
def collisionOperator : SieveHilbert →ₗ.[ℝ] SieveHilbert where
  domain := collisionDomain
  toFun :=
    { toFun := fun x => ⟨collisionFunction x.val, x.property⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        change (collisionCount (i + 2) : ℝ) *
            ((x : SieveHilbert) i + (y : SieveHilbert) i) =
          (collisionCount (i + 2) : ℝ) * (x : SieveHilbert) i +
            (collisionCount (i + 2) : ℝ) * (y : SieveHilbert) i
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        change (collisionCount (i + 2) : ℝ) * (c * (x : SieveHilbert) i) =
          c * ((collisionCount (i + 2) : ℝ) * (x : SieveHilbert) i)
        exact mul_left_comm _ _ _ }

@[simp]
theorem collisionOperator_apply (x : collisionDomain) (i : ℕ) :
    collisionOperator x i = (collisionCount (i + 2) : ℝ) * (x : SieveHilbert) i := rfl

theorem mem_collisionDomain_iff_summable (x : SieveHilbert) :
    x ∈ collisionDomain ↔
      Summable (fun i => ((collisionCount (i + 2) : ℝ) * x i) ^ 2) := by
  change Memℓp (collisionFunction x) 2 ↔ _
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
  simp only [collisionFunction, Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem collisionOperator_nonneg (x : collisionDomain) :
    0 ≤ inner ℝ (x : SieveHilbert) (collisionOperator x) := by
  rw [lp.inner_eq_tsum]
  apply tsum_nonneg
  intro i
  simp only [collisionOperator_apply, RCLike.inner_apply, conj_trivial]
  convert mul_nonneg
    (Nat.cast_nonneg (collisionCount (i + 2)) : (0 : ℝ) ≤ _)
    (sq_nonneg ((x : SieveHilbert) i)) using 1; ring

theorem collisionOperator_symmetric (x y : collisionDomain) :
    inner ℝ (collisionOperator x) (y : SieveHilbert) =
      inner ℝ (x : SieveHilbert) (collisionOperator y) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [collisionOperator_apply, RCLike.inner_apply, conj_trivial]
  ring

theorem collisionFunction_eq_zero_iff (x : SieveHilbert) :
    collisionFunction x = 0 ↔ ∀ i, ¬Nat.Prime (i + 2) → x i = 0 := by
  constructor
  · intro hx i hi
    have hc : (collisionCount (i + 2) : ℝ) ≠ 0 := by
      exact_mod_cast mt (collisionCount_eq_zero_iff_prime (by omega)).mp hi
    have h := congrFun hx i
    exact (mul_eq_zero.mp h).resolve_left hc
  · intro hx
    funext i
    by_cases hi : Nat.Prime (i + 2)
    · have hc := (collisionCount_eq_zero_iff_prime (by omega)).mpr hi
      simp [collisionFunction, hc]
    · simp [collisionFunction, hx i hi]

theorem mem_collisionOperator_ker_iff (x : SieveHilbert) :
    x ∈ collisionOperator.ker ↔ ∀ i, ¬Nat.Prime (i + 2) → x i = 0 := by
  rw [LinearPMap.mem_ker_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩
    apply (collisionFunction_eq_zero_iff _).mp
    exact congrArg (fun z : SieveHilbert => (z : ℕ → ℝ)) hy
  · intro hx
    have hz := (collisionFunction_eq_zero_iff x).mpr hx
    have hd : x ∈ collisionDomain := by
      change Memℓp (collisionFunction x) 2
      rw [hz]
      exact zero_memℓp
    refine ⟨⟨x, hd⟩, rfl, ?_⟩
    apply lp.ext
    exact hz

/-- The bounded orthogonal prime projection is the kernel projection of the unbounded count. -/
theorem range_primeProjection_eq_collisionOperator_ker :
    LinearMap.range primeProjection.toLinearMap = collisionOperator.ker := by
  ext x
  rw [mem_range_primeProjection_iff, mem_collisionOperator_ker_iff]

theorem single_mem_collisionDomain (i : ℕ) (a : ℝ) :
    lp.single 2 i a ∈ collisionDomain := by
  have heq : collisionFunction (lp.single 2 i a) =
      (lp.single 2 i ((collisionCount (i + 2) : ℝ) * a) : ℕ → ℝ) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [collisionFunction]
    · simp [collisionFunction, lp.single_apply, Pi.single_eq_of_ne hji]
  change Memℓp (collisionFunction _) 2
  rw [heq]
  exact lp.memℓp _

theorem collisionOperator_single (i : ℕ) (a : ℝ) :
    collisionOperator ⟨lp.single 2 i a, single_mem_collisionDomain i a⟩ =
      lp.single 2 i ((collisionCount (i + 2) : ℝ) * a) := by
  apply lp.ext
  funext j
  change (collisionCount (j + 2) : ℝ) * (lp.single 2 i a : SieveHilbert) j =
    (lp.single 2 i ((collisionCount (i + 2) : ℝ) * a) : SieveHilbert) j
  by_cases hji : j = i
  · subst j
    simp
  · simp [lp.single_apply, Pi.single_eq_of_ne hji]

/-- Powers of two give arbitrarily large collision coefficients. -/
theorem collisionCoefficients_unbounded (C : ℝ) :
    ∃ i : ℕ, C < (collisionCount (i + 2) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hn : 2 ≤ 2 ^ (m + 2) := by
    calc
      2 ≤ 2 ^ m * 4 := by nlinarith [Nat.one_le_pow m 2 (by omega)]
      _ = 2 ^ (m + 2) := by rw [pow_add]; norm_num
  refine ⟨2 ^ (m + 2) - 2, ?_⟩
  rw [Nat.sub_add_cancel hn, collisionCount_two_pow]
  exact hm.trans (by exact_mod_cast Nat.lt_succ_self m)

/-- There is no bounded operator agreeing with the collision multiplier on its domain. -/
theorem collisionOperator_no_bounded_extension :
    ¬∃ T : SieveHilbert →L[ℝ] SieveHilbert,
      ∀ x : collisionDomain, T (x : SieveHilbert) = collisionOperator x := by
  rintro ⟨T, hT⟩
  obtain ⟨i, hi⟩ := collisionCoefficients_unbounded ‖T‖
  have hval : T (lp.single 2 i 1) =
      lp.single 2 i ((collisionCount (i + 2) : ℝ) * 1) :=
    (hT ⟨lp.single 2 i 1, single_mem_collisionDomain i 1⟩).trans
      (collisionOperator_single i 1)
  have hbound := T.le_opNorm (lp.single 2 i 1)
  rw [hval] at hbound
  have hle : (collisionCount (i + 2) : ℝ) ≤ ‖T‖ := by
    simpa [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)] using hbound
  exact (not_le_of_gt hi) hle

/-- Unit coordinate vectors whose integer labels are prime. -/
def primeBasisVectors : Set SieveHilbert :=
  Set.range (fun i : {i : ℕ // Nat.Prime (i + 2)} => lp.single 2 i.val (1 : ℝ))

theorem prime_single_mem_range {i : ℕ} (hi : Nat.Prime (i + 2)) :
    lp.single 2 i (1 : ℝ) ∈ LinearMap.range primeProjection.toLinearMap := by
  apply (mem_range_primeProjection_iff _).mpr
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    exact hj hi
  exact lp.single_apply_ne 2 i 1 hji

/-- The prime projector selects exactly the closed span of the prime unit vectors. -/
theorem range_primeProjection_eq_closed_span :
    LinearMap.range primeProjection.toLinearMap =
      (Submodule.span ℝ primeBasisVectors).topologicalClosure := by
  classical
  apply le_antisymm
  · intro x hx
    have hxzero := (mem_range_primeProjection_iff x).mp hx
    have hsingle (i : ℕ) :
        lp.single 2 i (x i) ∈ Submodule.span ℝ primeBasisVectors := by
      by_cases hi : Nat.Prime (i + 2)
      · have hb : lp.single 2 i (1 : ℝ) ∈ Submodule.span ℝ primeBasisVectors :=
          Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
        have hs := (Submodule.span ℝ primeBasisVectors).smul_mem (x i) hb
        simpa only [← lp.single_smul, smul_eq_mul, mul_one] using hs
      · simpa only [hxzero i hi, lp.single_zero] using
          (Submodule.span ℝ primeBasisVectors).zero_mem
    rw [← (lp.hasSum_single ENNReal.ofNat_ne_top x).tsum_eq]
    exact tsum_mem (Submodule.span ℝ primeBasisVectors).isClosed_topologicalClosure
      (fun i => (Submodule.span ℝ primeBasisVectors).le_topologicalClosure (hsingle i))
  · apply Submodule.topologicalClosure_minimal
    · refine Submodule.span_le.mpr ?_
      rintro x ⟨i, rfl⟩
      exact prime_single_mem_range i.property
    · exact ContinuousLinearMap.IsIdempotentElem.isClosed_range
        primeProjection_isStarProjection.isIdempotentElem

/-- The count operator has the prime closed span as its kernel in the ambient Hilbert space. -/
theorem collisionOperator_ker_eq_closed_span :
    collisionOperator.ker =
      (Submodule.span ℝ primeBasisVectors).topologicalClosure := by
  rw [← range_primeProjection_eq_collisionOperator_ker,
    range_primeProjection_eq_closed_span]

/-- Finite coordinate sums give a dense subset of the maximal multiplier domain. -/
theorem collisionDomain_topologicalClosure :
    collisionDomain.topologicalClosure = ⊤ := by
  apply top_unique
  intro x _
  rw [← (lp.hasSum_single ENNReal.ofNat_ne_top x).tsum_eq]
  exact tsum_mem collisionDomain.isClosed_topologicalClosure
    (fun i => collisionDomain.le_topologicalClosure (single_mem_collisionDomain i (x i)))


end InfoGeometry.Arithmetic.PrimeCircleSieve
