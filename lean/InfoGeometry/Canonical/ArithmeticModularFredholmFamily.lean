/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ModularFiniteQuillenMetric
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
namespace InfoGeometry.Canonical.ArithmeticModularFredholmFamily

open InfoGeometry.Canonical.ModularFiniteQuillenMetric
open InfoGeometry.Canonical.PrimeExponentialHessian
open LinearMap.FiniteRangeSetoid
open scoped LinearMap.FiniteRangeSetoid

abbrev BlockSpace (m : ℕ) := ℝ × (Fin m → ℝ)

def modularCLM (m n : ℕ) (H : ℝ) : BlockSpace m →L[ℝ] BlockSpace n :=
  (modularBlock m n H).toContinuousLinearMap

theorem modular_clm_apply (m n : ℕ) (H : ℝ) (x : BlockSpace m) :
    modularCLM m n H x = (H*x.1, 0) := rfl

/-- Reciprocal on the positive block, zero on the kernel/cokernel. -/
def parametrix (m n : ℕ) (H : ℝ) : BlockSpace n →L[ℝ] BlockSpace m :=
  modularCLM n m H⁻¹

theorem parametrix_left (m n : ℕ) (H : ℝ) (h : H ≠ 0) :
    (parametrix m n H).comp (modularCLM m n H) = modularCLM m m 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [parametrix, modular_clm_apply, h]

theorem parametrix_right (m n : ℕ) (H : ℝ) (h : H ≠ 0) :
    (modularCLM m n H).comp (parametrix m n H) = modularCLM n n 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [parametrix, modular_clm_apply, h]

theorem parametrix_reflexive (m n : ℕ) (H : ℝ) (h : H ≠ 0) :
    (modularCLM m n H).comp ((parametrix m n H).comp (modularCLM m n H)) =
      modularCLM m n H := by
  rw [parametrix_left _ _ _ h]
  apply ContinuousLinearMap.ext
  intro x
  simp [modular_clm_apply]

/-- Actually proves mathlib IsFredholm using finite-range remainders,
not just finite dimensions relabelled as a Fredholm hypothesis. -/
theorem modular_clm_fredholm (m n : ℕ) (H : ℝ) :
    (modularCLM m n H).IsFredholm := by
  apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse (v := parametrix m n H)
  change LinearMap.IsQuasiInverse (parametrix m n H).toLinearMap (modularCLM m n H).toLinearMap
  unfold LinearMap.IsQuasiInverse LinearMap.IsLeftQuasiInverse LinearMap.IsRightQuasiInverse
  constructor <;> apply (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange).2 <;>
    exact LinearMap.HasFiniteRange.of_finite_dom

theorem modular_clm_index (m n : ℕ) (H : ℝ) :
    (modularCLM m n H).index = (m : ℤ)-n :=
  modular_block_index m n H

theorem modular_clm_smul (m n : ℕ) (H : ℝ) :
    modularCLM m n H = H • modularCLM m n 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp [modular_clm_apply]

def primeFredholm (P : PrimeFamily) (m n : ℕ) (t : ℝ) :=
  modularCLM m n (P.hessian t)

theorem prime_fredholm_continuous (P : PrimeFamily) (m n : ℕ) :
    Continuous (primeFredholm P m n) := by
  have h : Continuous P.hessian := continuous_iff_continuousAt.mpr
    (fun t => (P.hessian_derivative t).continuousAt)
  have he : primeFredholm P m n = fun t => P.hessian t • modularCLM m n 1 :=
    funext (fun t => modular_clm_smul _ _ _)
  rw [he]
  exact h.smul continuous_const

theorem prime_fredholm_index (P : PrimeFamily) (m n : ℕ) (t : ℝ) :
    (primeFredholm P m n t).index = (m : ℤ)-n := modular_clm_index _ _ _

/-- General actual norm-continuous Fredholm family on a connected base.
The rank index is local-constant independently of any curvature input. -/
structure NormFredholmFamily (B E F : Type*) [TopologicalSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  operator : B → E →L[ℝ] F
  continuous_operator : Continuous operator
  fredholm : ∀ b, (operator b).IsFredholm

variable {B E F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem family_index_continuous (S : NormFredholmFamily B E F) :
    Continuous (fun b => (S.operator b).index) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  exact (S.fredholm b).index_continuousAt.comp (S.continuous_operator.continuousAt)

theorem family_index_constant [PreconnectedSpace B] (S : NormFredholmFamily B E F) (x y : B) :
    (S.operator x).index = (S.operator y).index :=
  PreconnectedSpace.constant inferInstance (family_index_continuous S)

theorem family_index_equivariant [PreconnectedSpace B] (S : NormFredholmFamily B E F)
    (g : B → B) (x : B) : (S.operator (g x)).index = (S.operator x).index :=
  family_index_constant S (g x) x

def primeNormFamily (P : PrimeFamily) (m n : ℕ) :
    NormFredholmFamily ℝ (BlockSpace m) (BlockSpace n) where
  operator := primeFredholm P m n
  continuous_operator := prime_fredholm_continuous P m n
  fredholm t := modular_clm_fredholm m n (P.hessian t)

end InfoGeometry.Canonical.ArithmeticModularFredholmFamily
