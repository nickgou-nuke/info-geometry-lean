/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.PrimeCircleSieveKernel
import InfoGeometry.Arithmetic.PrimeCircleSieveHilbert

/-!
# Finite sieve windows inside the infinite Hilbert carrier

The finite matrix carrier is embedded into the real `lp` carrier by a finite
sum of actual coordinate vectors.  The prime projections and collision
operators commute with this embedding.  Each embedded vector belongs to the
explicit domain of the unbounded collision operator.

The chain-operator series is also realized on individual coordinate vectors
as a norm-convergent `HasSum`: only finitely many chain operators act nontrivially
on any one such vector.  This does not assert an operator-norm sum.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.PrimeCircleSieve

open scoped BigOperators Matrix

/-- Embed a finite window by a finite sum of native `lp` coordinate vectors. -/
def finiteEmbedding (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] SieveHilbert :=
  ∑ i : Fin N, (lp.lsingle (𝕜 := ℝ) 2 i.val).comp (LinearMap.proj i)

theorem finiteEmbedding_apply (N : ℕ) (x : Fin N → ℝ) :
    finiteEmbedding N x = ∑ i : Fin N, lp.single 2 i.val (x i) := by
  simp [finiteEmbedding]

/-- Every coordinate in the finite window is preserved. -/
@[simp] theorem finiteEmbedding_apply_coe (N : ℕ) (x : Fin N → ℝ) (i : Fin N) :
    finiteEmbedding N x i.val = x i := by
  rw [finiteEmbedding_apply]
  change ((∑ j : Fin N, lp.single 2 j.val (x j) : SieveHilbert) : ℕ → ℝ) i.val = _
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · exact lp.single_apply_self _ _ _
  · intro j _ hji
    exact lp.single_apply_ne _ _ _ (fun h => hji (Fin.ext h.symm))
  · simp

/-- Coordinates outside the finite window are zero. -/
theorem finiteEmbedding_apply_outside (N : ℕ) (x : Fin N → ℝ) (j : ℕ) (hj : N ≤ j) :
    finiteEmbedding N x j = 0 := by
  rw [finiteEmbedding_apply]
  change ((∑ i : Fin N, lp.single 2 i.val (x i) : SieveHilbert) : ℕ → ℝ) j = _
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  exact lp.single_apply_ne _ _ _ (ne_of_gt (lt_of_lt_of_le i.isLt hj))

theorem finiteEmbedding_apply_coordinate (N : ℕ) (x : Fin N → ℝ) (j : ℕ) :
    finiteEmbedding N x j = if h : j < N then x ⟨j, h⟩ else 0 := by
  by_cases hj : j < N
  · simpa only [dif_pos hj] using finiteEmbedding_apply_coe N x ⟨j, hj⟩
  · simp only [dif_neg hj]
    exact finiteEmbedding_apply_outside N x j (Nat.le_of_not_gt hj)

theorem finiteEmbedding_injective (N : ℕ) : Function.Injective (finiteEmbedding N) := by
  intro x y h
  funext i
  have heq := congrArg (fun z : SieveHilbert => z i.val) h
  simpa only [finiteEmbedding_apply_coe] using heq

/-- Every finite window lies in the actual domain of the collision multiplier. -/
theorem finiteEmbedding_mem_collisionDomain (N : ℕ) (x : Fin N → ℝ) :
    finiteEmbedding N x ∈ collisionDomain := by
  rw [finiteEmbedding_apply]
  exact collisionDomain.sum_mem (fun i _ => single_mem_collisionDomain i.val (x i))

/-- The same embedding, with its domain-membership proof supplied by construction. -/
def finiteDomainEmbedding (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] collisionDomain :=
  (finiteEmbedding N).codRestrict collisionDomain (finiteEmbedding_mem_collisionDomain N)

@[simp] theorem finiteDomainEmbedding_coe (N : ℕ) (x : Fin N → ℝ) :
    (finiteDomainEmbedding N x : SieveHilbert) = finiteEmbedding N x := rfl

/-- Finite and infinite prime projections agree under the actual carrier embedding. -/
theorem primeProjection_finiteEmbedding (N : ℕ) (x : Fin N → ℝ) :
    primeProjection (finiteEmbedding N x) = finiteEmbedding N (primeProjector N *ᵥ x) := by
  apply lp.ext
  funext j
  by_cases hj : j < N <;> by_cases hp : Nat.Prime (j + 2) <;>
    simp [finiteEmbedding_apply_coordinate, hj, hp]

/-- Every finite chain projector is the restriction of its infinite counterpart. -/
theorem chainProjection_finiteEmbedding (N d : ℕ) (x : Fin N → ℝ) :
    chainProjection d (finiteEmbedding N x) = finiteEmbedding N (chainProjector N d *ᵥ x) := by
  apply lp.ext
  funext j
  rw [chainProjection, coordinateProjection_apply]
  by_cases hj : j < N
  · have hx := finiteEmbedding_apply_coe N x ⟨j, hj⟩
    have hMx := finiteEmbedding_apply_coe N (chainProjector N d *ᵥ x) ⟨j, hj⟩
    rw [hx, hMx, chainProjector_mulVec]
    by_cases hd : d ∈ collisionDivisors (j + 2)
    · rw [if_pos hd]
      simp only [hd, if_true, one_mul]
    · rw [if_neg hd]
      simp only [hd, if_false, zero_mul]
  · have hleft := finiteEmbedding_apply_outside N x j (Nat.le_of_not_gt hj)
    have hright := finiteEmbedding_apply_outside N (chainProjector N d *ᵥ x) j
      (Nat.le_of_not_gt hj)
    rw [hleft, hright]
    simp

/-- The finite collision matrix agrees with the unbounded operator on the embedded domain. -/
theorem collisionOperator_finiteEmbedding (N : ℕ) (x : Fin N → ℝ) :
    collisionOperator (finiteDomainEmbedding N x) =
      finiteEmbedding N (collisionMatrix N *ᵥ x) := by
  apply lp.ext
  funext j
  change (collisionCount (j + 2) : ℝ) * (finiteEmbedding N x) j =
    finiteEmbedding N (collisionMatrix N *ᵥ x) j
  by_cases hj : j < N <;>
    simp [finiteEmbedding_apply_coordinate, hj]

/-- On a coordinate vector, a chain either preserves the vector or annihilates it. -/
theorem chainProjection_single (d i : ℕ) (a : ℝ) :
    chainProjection d (lp.single 2 i a) =
      if d ∈ collisionDivisors (i + 2) then lp.single 2 i a else 0 := by
  apply lp.ext
  funext j
  by_cases hji : j = i
  · subst j
    rw [chainProjection, coordinateProjection_apply]
    by_cases hd : d ∈ collisionDivisors (i + 2)
    · rw [if_pos hd]
      simp only [hd, if_true]
    · rw [if_neg hd]
      simp only [hd, if_false]
      simp
  · rw [chainProjection, coordinateProjection_apply]
    have hzero : (lp.single 2 i a : SieveHilbert) j = 0 :=
      lp.single_apply_ne _ _ _ hji
    by_cases hdj : d ∈ collisionDivisors (j + 2)
    · by_cases hd : d ∈ collisionDivisors (i + 2)
      · simp only [hdj, hd, if_true, hzero]
      · simp only [hdj, hd, if_true, if_false, hzero]
        change (0 : ℝ) = (0 : SieveHilbert) j
        rfl
    · rw [if_neg hdj]
      by_cases hd : d ∈ collisionDivisors (i + 2)
      · simp only [hdj, hd, if_false, if_true, hzero]
      · simp only [hdj, hd, if_false, hzero]
        change (0 : ℝ) = (0 : SieveHilbert) j
        rfl

/-- The chain series is locally finite on each coordinate vector and has the claimed sum. -/
theorem hasSum_chainProjection_single (i : ℕ) (a : ℝ) :
    HasSum (fun d : ℕ => chainProjection d (lp.single 2 i a))
      (collisionOperator ⟨lp.single 2 i a, single_mem_collisionDomain i a⟩) := by
  have hfinite :
      (∑ d ∈ collisionDivisors (i + 2), chainProjection d (lp.single 2 i a)) =
        lp.single 2 i ((collisionCount (i + 2) : ℝ) * a) := by
    calc
      (∑ d ∈ collisionDivisors (i + 2), chainProjection d (lp.single 2 i a)) =
          ∑ _d ∈ collisionDivisors (i + 2), lp.single 2 i a := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [chainProjection_single, if_pos hd]
      _ = lp.single 2 i ((collisionCount (i + 2) : ℝ) * a) := by
        rw [Finset.sum_const]
        simpa [collisionCount, nsmul_eq_mul] using
          (map_nsmul
            (lp.singleAddMonoidHom (E := fun _ : ℕ => ℝ) 2 i)
            (collisionDivisors (i + 2)).card a).symm
  rw [collisionOperator_single, ← hfinite]
  exact hasSum_sum_of_ne_finset_zero (fun d hd => by
    rw [chainProjection_single, if_neg hd])

end InfoGeometry.Arithmetic.PrimeCircleSieve
