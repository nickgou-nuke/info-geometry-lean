/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.IncidenceTripleRatio
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Elementary modification at a single leg

On the affine line the leg at zero has local parameter X. A covector on the
fiber of the free module cuts out a submodule by evaluation. For a nonzero
covector the quotient is one copy of the residue field, killed by X.
Twisting coefficients preserves the test when the covector is twisted too.
This describes one local modification. A global shtuka would additionally
require bundle data and an isomorphism away from the legs.
-/

noncomputable section

namespace InfoGeometry.Geometry.LegIncidence

open Polynomial Matrix
open InfoGeometry.Geometry.IncidenceTripleRatio

variable {K n : Type*} [Field K]

/-- Evaluate each entry at the marked point. -/
def fiber (f : n → K[X]) : n → K := fun i => (f i).eval 0

/-- Constant polynomials split evaluation on the fiber. -/
def constantLift (v : n → K) : n → K[X] := fun i => C (v i)

@[simp] theorem fiber_constantLift (v : n → K) : fiber (constantLift v) = v := by
  funext i
  exact eval_C

theorem fiber_smul (r : K[X]) (f : n → K[X]) :
    fiber (r • f) = r.eval 0 • fiber f := by
  funext i
  change (r * f i).eval 0 = r.eval 0 * (f i).eval 0
  exact eval_mul

variable [Fintype n]

/-- Pair the evaluated section with the covector defining the hyperplane. -/
def residue (α : n → K) : (n → K[X]) →ₗ[K] K where
  toFun f := dotProduct α (fiber f)
  map_add' f g := by
    have h : fiber (f + g) = fiber f + fiber g := by
      funext i
      exact eval_add
    rw [h, dotProduct_add]
  map_smul' c f := by
    have h : fiber (c • f) = c • fiber f := by
      funext i
      exact eval_smul c (f i) 0
    rw [h]
    exact dotProduct_smul c α (fiber f)

theorem residue_apply (α : n → K) (f : n → K[X]) :
    residue α f = dotProduct α (fiber f) := rfl

theorem residue_smul (α : n → K) (r : K[X]) (f : n → K[X]) :
    residue α (r • f) = r.eval 0 * residue α f := by
  rw [residue_apply, fiber_smul, dotProduct_smul, smul_eq_mul, residue_apply]

/-- The lower elementary modification, a submodule over the polynomial ring. -/
def modification (α : n → K) : Submodule K[X] (n → K[X]) where
  carrier := {f | residue α f = 0}
  zero_mem' := map_zero (residue α)
  add_mem' := by
    intro f g hf hg
    change residue α (f + g) = 0
    rw [map_add, show residue α f = 0 from hf, show residue α g = 0 from hg, add_zero]
  smul_mem' := by
    intro r f hf
    change residue α (r • f) = 0
    rw [residue_smul, show residue α f = 0 from hf, mul_zero]

theorem mem_modification (α : n → K) (f : n → K[X]) :
    f ∈ modification α ↔ residue α f = 0 := Iff.rfl

/-- Every section vanishing by a factor of the local parameter lies in the modification. -/
theorem X_smul_mem (α : n → K) (f : n → K[X]) :
    (X : K[X]) • f ∈ modification α := by
  rw [mem_modification, residue_smul, eval_X, zero_mul]

theorem constantLift_mem_iff_incident (α v : n → K) :
    constantLift v ∈ modification α ↔ dotProduct α v = 0 := by
  rw [mem_modification, residue_apply, fiber_constantLift]

/-- The same incident flag gives a square-zero outer product and an allowed lift. -/
theorem constantLift_mem_iff_square_zero (v α : n → K) (hv : v ≠ 0) (hα : α ≠ 0) :
    constantLift v ∈ modification α ↔ vecMulVec v α * vecMulVec v α = 0 := by
  rw [constantLift_mem_iff_incident, square_zero_iff_incident v α hv hα]

/-- Rescaling the covector leaves its projective hyperplane and modification unchanged. -/
theorem modification_smul (α : n → K) {c : K} (hc : c ≠ 0) :
    modification (c • α) = modification α := by
  ext f
  rw [mem_modification, mem_modification, residue_apply, residue_apply,
    smul_dotProduct, smul_eq_mul]
  simp [hc]

/-- A single constant coordinate realizes every prescribed residue. -/
theorem residue_surjective (α : n → K) (hα : α ≠ 0) :
    Function.Surjective (residue α) := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
  have hi' : α i ≠ 0 := hi
  intro a
  refine ⟨constantLift (Pi.single i ((α i)⁻¹ * a)), ?_⟩
  rw [residue_apply, fiber_constantLift, dotProduct_single, ← mul_assoc, mul_inv_cancel₀ hi',
    one_mul]

theorem restrict_modification (α : n → K) :
    (modification α).restrictScalars K = LinearMap.ker (residue α) := by
  ext f
  exact Iff.rfl

/-- The quotient is a single copy of the residue field as a K-vector space. -/
def quotientEquiv (α : n → K) (hα : α ≠ 0) :
    ((n → K[X]) ⧸ (modification α).restrictScalars K) ≃ₗ[K] K :=
  (Submodule.quotEquivOfEq _ _ (restrict_modification α)).trans
    ((residue α).quotKerEquivOfSurjective (residue_surjective α hα))

theorem quotientEquiv_mk (α : n → K) (hα : α ≠ 0) (f : n → K[X]) :
    quotientEquiv α hα (Submodule.Quotient.mk f) = residue α f := rfl

/-- The quotient identification realizes polynomial action by evaluation at the leg. -/
theorem quotientEquiv_smul_mk (α : n → K) (hα : α ≠ 0)
    (r : K[X]) (f : n → K[X]) :
    quotientEquiv α hα (Submodule.Quotient.mk (r • f)) =
      r.eval 0 * quotientEquiv α hα (Submodule.Quotient.mk f) := by
  rw [quotientEquiv_mk, quotientEquiv_mk, residue_smul]

/-- Apply a field endomorphism to coefficients only. The variable stays fixed. -/
def twist (σ : K →+* K) (f : n → K[X]) : n → K[X] := fun i => (f i).map σ

omit [Fintype n] in
theorem fiber_twist (σ : K →+* K) (f : n → K[X]) :
    fiber (twist σ f) = σ ∘ fiber f := by
  funext i
  change ((f i).map σ).eval 0 = σ ((f i).eval 0)
  rw [← eval_map_apply, map_zero]

theorem residue_twist (σ : K →+* K) (α : n → K) (f : n → K[X]) :
    residue (σ ∘ α) (twist σ f) = σ (residue α f) := by
  rw [residue_apply, fiber_twist, residue_apply, RingHom.map_dotProduct]

theorem twist_mem_iff (σ : K →+* K) (α : n → K) (f : n → K[X]) :
    twist σ f ∈ modification (σ ∘ α) ↔ f ∈ modification α := by
  rw [mem_modification, mem_modification, residue_twist]
  constructor
  · intro h
    by_contra hn
    have he := map_mul σ (residue α f) (residue α f)⁻¹
    rw [mul_inv_cancel₀ hn, map_one, h, zero_mul] at he
    exact one_ne_zero he
  · intro h
    rw [h, map_zero]

/-- In exponential characteristic p the partial Frobenius fixes the leg at zero. -/
theorem frobenius_mem_iff (p : ℕ) [ExpChar K p] (α : n → K) (f : n → K[X]) :
    twist (frobenius K p) f ∈ modification (fun i => α i ^ p) ↔
      f ∈ modification α :=
  twist_mem_iff (frobenius K p) α f

end InfoGeometry.Geometry.LegIncidence

end
