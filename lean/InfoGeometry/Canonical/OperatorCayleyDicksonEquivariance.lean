/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlbertCayleyDickson
import InfoGeometry.Algebra.AssociativityObstruction
import Mathlib.Algebra.Star.StarRingHom
import Mathlib.Algebra.Star.Unitary

/-!
# Equivariance and defects of the existing operator Cayley–Dickson product

The owner uses `(x*X + Ω*(Y*star y), star x*Y + X*y)`.
Consequently the lateral unitary acts on the right. All products below name
`cdMul` explicitly; no associative multiplication instance is introduced.
-/

noncomputable section

namespace InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion

variable {A B C : Type*} [Ring A] [StarRing A]
  [Ring B] [StarRing B] [Ring C] [StarRing C]

/-- A base star equivalence followed by a right lateral twist. The raw map is
defined for every coefficient; multiplicativity has a separate hypothesis. -/
def cdRightLift (φ : A ≃⋆+* B) (u : B) (z : OpCayleyDickson A) :
    OpCayleyDickson B := ⟨φ z.x, φ z.y * u⟩

@[simp] theorem cdRightLift_x (φ : A ≃⋆+* B) (u : B) (z : OpCayleyDickson A) :
    (cdRightLift φ u z).x = φ z.x := rfl

@[simp] theorem cdRightLift_y (φ : A ≃⋆+* B) (u : B) (z : OpCayleyDickson A) :
    (cdRightLift φ u z).y = φ z.y * u := rfl

@[simp] theorem cdRightLift_add (φ : A ≃⋆+* B) (u : B)
    (z w : OpCayleyDickson A) :
    cdRightLift φ u (z + w) = cdRightLift φ u z + cdRightLift φ u w := by
  ext <;> simp [cdRightLift, add_mul]

@[simp] theorem cdRightLift_zero (φ : A ≃⋆+* B) (u : B) :
    cdRightLift φ u 0 = 0 := by
  ext <;> simp [cdRightLift]

@[simp] theorem cdRightLift_one (φ : A ≃⋆+* B) (u : B) :
    cdRightLift φ u 1 = 1 := by
  ext <;> simp [cdRightLift]

@[simp] theorem cdRightLift_conj (φ : A ≃⋆+* B) (u : B)
    (z : OpCayleyDickson A) :
    cdRightLift φ u (cdConj z) = cdConj (cdRightLift φ u z) := by
  ext <;> simp [cdRightLift, map_star]

@[simp] theorem cdRightLift_grading (φ : A ≃⋆+* B) (u : B)
    (z : OpCayleyDickson A) :
    cdRightLift φ u (cdGaloisZ2 z) = cdGaloisZ2 (cdRightLift φ u z) := by
  ext <;> simp [cdRightLift, cdGaloisZ2]

@[simp] theorem cdRightLift_embed (φ : A ≃⋆+* B) (u : B) (a : A) :
    cdRightLift φ u (cdEmbed a) = cdEmbed (φ a) := by
  ext <;> simp [cdRightLift]

/-- The exact base-component defect, retaining the noncommutative order. -/
theorem cdRightLift_mul_defect_x (φ : A ≃⋆+* B) (u ΩB : B) (ΩA : A)
    (z w : OpCayleyDickson A) :
    (cdMul ΩB (cdRightLift φ u z) (cdRightLift φ u w) -
      cdRightLift φ u (cdMul ΩA z w)).x =
      ΩB * (φ w.y * (u * star u) * star (φ z.y)) -
        φ ΩA * (φ w.y * star (φ z.y)) := by
  simp [cdRightLift, map_star]
  noncomm_ring

/-- The lateral component is equivariant even before imposing unitarity. -/
theorem cdRightLift_mul_y (φ : A ≃⋆+* B) (u ΩB : B) (ΩA : A)
    (z w : OpCayleyDickson A) :
    (cdRightLift φ u (cdMul ΩA z w)).y =
      (cdMul ΩB (cdRightLift φ u z) (cdRightLift φ u w)).y := by
  simp [cdRightLift, map_star, add_mul, mul_assoc]

/-- Exact covariance criterion for an arbitrary lateral coefficient. The
unitary case below is a sufficient specialization, not a maximality claim. -/
theorem cdRightLift_mul_iff (φ : A ≃⋆+* B) (u ΩB : B) (ΩA : A) :
    (∀ z w : OpCayleyDickson A,
      cdRightLift φ u (cdMul ΩA z w) =
        cdMul ΩB (cdRightLift φ u z) (cdRightLift φ u w)) ↔
      ∀ b : B, φ ΩA * b = ΩB * (b * (u * star u)) := by
  constructor
  · intro h b
    have hx := congrArg OpCayleyDickson.x (h ⟨0, 1⟩ ⟨0, φ.symm b⟩)
    simpa [cdRightLift, map_star, mul_assoc] using hx
  · intro h z w
    ext
    · have hx := congrArg (fun t : B => φ z.x * φ w.x + t * star (φ z.y)) (h (φ w.y))
      simpa only [cdRightLift, cdMul, map_add, map_mul, map_star, star_mul, mul_assoc]
        using hx
    · exact cdRightLift_mul_y φ u ΩB ΩA z w

/-- A unitary right lift transports the parameter through the base map. -/
theorem cdRightLift_mul (φ : A ≃⋆+* B) (u : unitary B) (Ω : A)
    (z w : OpCayleyDickson A) :
    cdRightLift φ u (cdMul Ω z w) =
      cdMul (φ Ω) (cdRightLift φ u z) (cdRightLift φ u w) := by
  apply (cdRightLift_mul_iff φ (u : B) (φ Ω) Ω).mpr ?_ z w
  intro b
  rw [Unitary.mul_star_self_of_mem u.property, mul_one]

/-- Certified invertibility uses the native unitary inverse, never division
by an arbitrary ring element. -/
def cdRightLiftEquiv (φ : A ≃⋆+* B) (u : unitary B) :
    OpCayleyDickson A ≃ OpCayleyDickson B where
  toFun := cdRightLift φ u
  invFun z := ⟨φ.symm z.x, φ.symm (z.y * star (u : B))⟩
  left_inv z := by
    ext <;> simp [cdRightLift, mul_assoc]
  right_inv z := by
    ext <;> simp [cdRightLift, mul_assoc]

@[simp] theorem cdRightLiftEquiv_apply (φ : A ≃⋆+* B) (u : unitary B)
    (z : OpCayleyDickson A) :
    cdRightLiftEquiv φ u z = cdRightLift φ u z := rfl

/-- Composition determines the cocycle order: the outer base map acts on
the inner lateral coefficient, which is then multiplied by the outer one. -/
theorem cdRightLift_comp (φ : A ≃⋆+* B) (ψ : B ≃⋆+* C) (u : B) (v : C)
    (z : OpCayleyDickson A) :
    cdRightLift ψ v (cdRightLift φ u z) =
      cdRightLift (φ.trans ψ) (ψ u * v) z := by
  ext <;> simp [cdRightLift, mul_assoc]

@[simp] theorem cdRightLift_refl (z : OpCayleyDickson A) :
    cdRightLift StarRingEquiv.refl 1 z = z := by
  ext <;> simp [cdRightLift]

/-- The existing grading is the negative-unitary special case. -/
theorem cdRightLift_neg_one (z : OpCayleyDickson A) :
    cdRightLift StarRingEquiv.refl (-1) z = cdGaloisZ2 z := by
  ext <;> simp [cdRightLift, cdGaloisZ2]

/-- A left lateral twist instead meets this commutator already on a base
element and the doubling generator. -/
theorem cdLeftTwist_embed_generator_defect (Ω u p : A) :
    (⟨(cdMul Ω (cdEmbed p) cdGenE).x,
      u * (cdMul Ω (cdEmbed p) cdGenE).y⟩ -
      cdMul Ω (cdEmbed p) (⟨0, u⟩ : OpCayleyDickson A)).y =
      u * star p - star p * u := by
  simp

/-- Conjugation reversal fails only in the displayed base component. -/
theorem cdConj_mul_defect (Ω : A) (z w : OpCayleyDickson A) :
    cdConj (cdMul Ω z w) - cdMul Ω (cdConj w) (cdConj z) =
      cdEmbed (z.y * star w.y * star Ω - Ω * (z.y * star w.y)) := by
  ext <;> simp [star_add, star_mul]

/-- Exact criterion for universal conjugation reversal on this owner.
Self-adjointness alone is insufficient for a noncentral operator. -/
theorem cdConj_mul_iff (Ω : A) :
    (∀ z w : OpCayleyDickson A,
      cdConj (cdMul Ω z w) = cdMul Ω (cdConj w) (cdConj z)) ↔
      IsSelfAdjoint Ω ∧ ∀ a : A, Commute Ω a := by
  constructor
  · intro h
    have hs : star Ω = Ω := by
      have he := congrArg OpCayleyDickson.x (h cdGenE cdGenE)
      simpa using he
    refine ⟨hs, ?_⟩
    intro a
    have ha := congrArg OpCayleyDickson.x (h ⟨0, a⟩ cdGenE)
    have ha' : a * Ω = Ω * a := by simpa [star_mul, hs] using ha
    exact ha'.symm
  · rintro ⟨hs, hc⟩ z w
    apply OpCayleyDickson.ext
    · have hcomm := (hc (z.y * star w.y)).eq
      simp only [cdConj, cdMul, star_add, star_mul, star_star, star_neg, neg_mul,
        mul_neg, neg_neg]
      rw [hs, ← hcomm]
    · simp [star_mul, add_comm]

/-- This associator reads out a base commutator independently of Ω. -/
theorem cdAssociator_generator_embed (Ω p r : A) :
    cdMul Ω (cdMul Ω cdGenE (cdEmbed p)) (cdEmbed r) -
      cdMul Ω cdGenE (cdMul Ω (cdEmbed p) (cdEmbed r)) =
      (⟨0, r * p - p * r⟩ : OpCayleyDickson A) := by
  ext <;> simp

/-- A noncommuting base pair obstructs every injective multiplicative map
from this explicit doubled product into an associative semigroup. -/
theorem cd_no_injective_mul_map_of_noncommuting (Ω : A) {p r : A}
    (hpr : p * r ≠ r * p) (S : Type*) [Semigroup S] :
    ¬ ∃ f : OpCayleyDickson A → S, Function.Injective f ∧
      ∀ z w, f (cdMul Ω z w) = f z * f w := by
  let : Mul (OpCayleyDickson A) := ⟨cdMul Ω⟩
  apply InfoGeometry.Algebra.no_injective_mul_map_to_semigroup_of_nonassociative
  refine ⟨cdGenE, cdEmbed p, cdEmbed r, ?_⟩
  intro h
  have hy := congrArg OpCayleyDickson.y h
  change (cdMul Ω (cdMul Ω cdGenE (cdEmbed p)) (cdEmbed r)).y =
    (cdMul Ω cdGenE (cdMul Ω (cdEmbed p) (cdEmbed r))).y at hy
  have : r * p = p * r := by simpa using hy
  exact hpr this.symm

end InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion
