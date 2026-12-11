/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.Zorn.NativeGradedCochainTwist
import InfoGeometry.Algebra.Zorn.CochainTwistGroupCohomology
set_option autoImplicit false

/-!
# Candidate symmetric-coboundary shuffle obstruction

This file targets only the quotient of multiplicative three-cocycles by
coboundaries of symmetric two-cochains.  It makes no claim about
Eilenberg--Mac Lane abelian cohomology.
-/

namespace InfoGeometry.Canonical.Candidates.SymmetricShuffleObstruction

open CategoryTheory groupCohomology
open InfoGeometry.Algebra.Zorn.Z2ThreeCochainBridge
open InfoGeometry.Algebra.Zorn.NativeGradedCochainTwist

variable {G : Type*} [AddCommGroup G]

def symCoboundary (S : G → G → ℝˣ) (x y z : G) : ℝˣ :=
  S y z * (S (x + y) z)⁻¹ * S x (y + z) * (S x y)⁻¹

def shuffle3 (α : G → G → G → ℝˣ) (x y z : G) : ℝˣ :=
  α x y z * α z x y * (α x z y)⁻¹

theorem shuffle3_symCoboundary_eq_one (S : G → G → ℝˣ)
    (hS : ∀ x y, S x y = S y x) (x y z : G) :
    shuffle3 (symCoboundary S) x y z = 1 := by
  apply Units.ext
  simp [shuffle3, symCoboundary, hS, add_comm]
  field_simp

theorem nativeAssociator_shuffle_basis :
    shuffle3 (associatorCochain nativeTwist)
      ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] = -1 := by
  unfold shuffle3
  simp only [nativeTwist_coboundary]
  have h₁ := splitCochain_associator_basis
  have h₂ : associatorCochain splitCochain ![0, 0, 1] ![1, 0, 0] ![0, 1, 0] = -1 := by
    rw [splitCochain_associator]
    norm_num [associatorParity, signUnit]
  have h₃ : associatorCochain splitCochain ![1, 0, 0] ![0, 0, 1] ![0, 1, 0] = -1 := by
    rw [splitCochain_associator]
    norm_num [associatorParity, signUnit]
  rw [h₁, h₂, h₃]
  norm_num

theorem nativeAssociator_not_symmetric_coboundary :
    ¬ ∃ S : Z2Grade → Z2Grade → ℝˣ,
      (∀ x y, S x y = S y x) ∧
      ∀ x y z, associatorCochain nativeTwist x y z = symCoboundary S x y z := by
  rintro ⟨S, hS, hEq⟩
  have hval := nativeAssociator_shuffle_basis
  simp only [shuffle3] at hval
  rw [hEq ![1, 0, 0] ![0, 1, 0] ![0, 0, 1],
    hEq ![0, 0, 1] ![1, 0, 0] ![0, 1, 0],
    hEq ![1, 0, 0] ![0, 0, 1] ![0, 1, 0]] at hval
  have hzero :
      symCoboundary S ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] *
        symCoboundary S ![0, 0, 1] ![1, 0, 0] ![0, 1, 0] *
        (symCoboundary S ![1, 0, 0] ![0, 0, 1] ![0, 1, 0])⁻¹ = 1 := by
    simpa [shuffle3] using
      (shuffle3_symCoboundary_eq_one S hS ![1, 0, 0] ![0, 1, 0] ![0, 0, 1])
  rw [hzero] at hval
  norm_num at hval

/-- The native associator is a nonzero cochain with nontrivial symmetric-shuffle
obstruction, although its class vanishes in the ordinary group-cohomology
complex used by the repository. This keeps the two quotient notions separate. -/
theorem nativeAssociator_shuffle_and_ordinary_class :
    shuffle3 (associatorCochain nativeTwist)
        ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] = -1 ∧
      π (Rep.trivial ℤ (Multiplicative Z2Grade) (Additive ℝˣ)) 3
        (InfoGeometry.Algebra.Zorn.CochainTwistGroupCohomology.associatorCocycle
          nativeTwist) = 0 := by
  exact ⟨nativeAssociator_shuffle_basis,
    InfoGeometry.Algebra.Zorn.CochainTwistGroupCohomology.nativeAssociator_class_eq_zero⟩

end InfoGeometry.Canonical.Candidates.SymmetricShuffleObstruction

#print axioms InfoGeometry.Canonical.Candidates.SymmetricShuffleObstruction.shuffle3_symCoboundary_eq_one
#print axioms InfoGeometry.Canonical.Candidates.SymmetricShuffleObstruction.nativeAssociator_not_symmetric_coboundary
#print axioms InfoGeometry.Canonical.Candidates.SymmetricShuffleObstruction.nativeAssociator_shuffle_and_ordinary_class
