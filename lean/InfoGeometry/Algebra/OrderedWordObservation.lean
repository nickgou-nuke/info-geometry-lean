/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.ElementaryShearRoundtrip
import InfoGeometry.Core.ParabolicShearRelations
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Two different kernels on the free group on two generators

Every abelian observation erases the difference between the two orders.
The unit shears detect the generator exchange, yet their braid relation
also kills a nonidentity element of the commutator subgroup. All claims
are about group representations. No topological realization is assumed.
-/

namespace InfoGeometry.Algebra.OrderedWordObservation

open ElementaryMatrixOperators ElementaryShearRoundtrip

/-- The order used by the elementary shear round trip. -/
def exchange (u v : FreeGroup Bool) : FreeGroup Bool := (u * v)⁻¹ * (v * u)

theorem exchange_trivial_iff {G : Type*} [Group G] (ρ : FreeGroup Bool →* G)
    (u v : FreeGroup Bool) :
    ρ (exchange u v) = 1 ↔ Commute (ρ u) (ρ v) := by
  simp only [exchange, map_mul, map_inv, inv_mul_eq_one]
  rfl

theorem abelian_erases_exchange {A : Type*} [CommGroup A] (π : FreeGroup Bool →* A)
    (u v : FreeGroup Bool) : π (exchange u v) = 1 :=
  (exchange_trivial_iff π u v).mpr (mul_comm _ _)

/-- A retraced path has trivial image for every choice of generators. -/
theorem retrace {G : Type*} [Group G] (ρ : FreeGroup Bool →* G) (u v : FreeGroup Bool) :
    ρ (v⁻¹ * u⁻¹ * u * v) = 1 := by
  rw [mul_assoc (v⁻¹) (u⁻¹) u, inv_mul_cancel, mul_one, inv_mul_cancel, map_one]

variable {R : Type*} [Ring R]

/-- The ordered action assigns the upper shear to false and the lower shear to true. -/
def shearAction (a b : R) : FreeGroup Bool →* (Matrix (Fin 2) (Fin 2) R)ˣ :=
  FreeGroup.lift fun
    | false => elementaryUnit 0 1 (by decide) a
    | true => elementaryUnit 1 0 (by decide) b

theorem generator_exchange (a b : R) :
    shearAction a b (exchange (FreeGroup.of false) (FreeGroup.of true)) = roundtrip a b := by
  simp only [shearAction, exchange, map_mul, map_inv, FreeGroup.lift_apply_of,
    mul_inv_rev, roundtrip, mul_assoc]

/-- For a noncommutative coefficient ring both orders of multiplication matter. -/
theorem shear_generators_commute_iff (a b : R) :
    Commute (shearAction a b (FreeGroup.of false)) (shearAction a b (FreeGroup.of true)) ↔
      a * b = 0 ∧ b * a = 0 := by
  rw [← exchange_trivial_iff, generator_exchange, roundtrip_eq_one_iff]

/-- Even an arbitrary decoder of an abelian group observation cannot recover
the unit shear action on all words. -/
theorem no_abelian_decoder [Nontrivial R] {A : Type*} [CommGroup A]
    (π : FreeGroup Bool →* A) :
    ¬ ∃ f : A → (Matrix (Fin 2) (Fin 2) R)ˣ, ∀ w, f (π w) = shearAction 1 1 w := by
  rintro ⟨f, hf⟩
  have h := hf (exchange (FreeGroup.of false) (FreeGroup.of true))
  have h1 := hf 1
  rw [map_one, map_one] at h1
  rw [abelian_erases_exchange, h1, generator_exchange] at h
  exact one_ne_zero (by simpa using ((roundtrip_eq_one_iff (1 : R) 1).mp h.symm).1 :
    (1 : R) = 0)

/-- The products UV⁻¹U and V⁻¹UV⁻¹ coincide in the unit shear action.
Their two orders of concatenation are different reduced free words. -/
def braidExchange : FreeGroup Bool :=
  let x := FreeGroup.of false
  let y := (FreeGroup.of true)⁻¹
  exchange (x * y * x) (y * x * y)

theorem braidExchange_ne_one : braidExchange ≠ 1 := by
  intro h
  let a := (false, true)
  let b := (true, false)
  let s := [a,b,a,b,a,b]
  let t := [b,a,b,a,b,a]
  have hs : FreeGroup.IsReduced s := by simp [s, a, b]
  have ht : FreeGroup.IsReduced t := by simp [t, a, b]
  have he : FreeGroup.mk s = FreeGroup.mk t := inv_mul_eq_one.mp
    (show (FreeGroup.mk s)⁻¹ * FreeGroup.mk t = 1 from h)
  obtain ⟨w, hs', ht'⟩ := FreeGroup.Red.exact.mp he
  have hst := (hs.red_iff_eq.mp hs').symm.trans (ht.red_iff_eq.mp ht')
  simp [s, t, a, b] at hst

theorem braidExchange_in_commutator : braidExchange ∈ commutator (FreeGroup Bool) := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  exact abelian_erases_exchange Abelianization.of _ _

theorem braidExchange_in_shear_kernel :
    braidExchange ∈ (shearAction (1 : R) 1).ker := by
  rw [MonoidHom.mem_ker]
  let x := FreeGroup.of false
  let y := (FreeGroup.of true)⁻¹
  let ρ := shearAction (1 : R) 1
  have he : ρ (x * y * x) = ρ (y * x * y) := by
    simp only [ρ, shearAction, x, y, map_mul, map_inv, FreeGroup.lift_apply_of]
    apply Units.ext
    let d : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
    let b : Matrix (Fin 2) (Fin 2) R := Matrix.single 1 0 1
    change (1 + d) * (1 - b) * (1 + d) = (1 - b) * (1 + d) * (1 - b)
    apply InfoGeometry.Core.ParabolicShearRelations.shear_braid
    · exact single_mul_self_eq_zero 0 1 (by decide) 1
    · exact single_mul_self_eq_zero 1 0 (by decide) 1
    · simp [d, b]
    · simp [d, b]
  apply (exchange_trivial_iff ρ (x * y * x) (y * x * y)).mpr
  rw [he]
  exact Commute.refl _

end InfoGeometry.Algebra.OrderedWordObservation
