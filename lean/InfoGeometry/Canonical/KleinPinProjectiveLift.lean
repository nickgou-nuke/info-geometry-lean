/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinPinMultiplierComparison

noncomputable section
namespace InfoGeometry.Canonical.KleinPinProjectiveLift

open CategoryTheory groupCohomology
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison

/-- A projective unit lift with faithful central binary signs.
The law of its multiplier is derived below from associativity. -/
structure ProjectiveLift (H : Type*) [Group H] where
  z : F₂ → H
  z_zero : z 0 = 1
  z_add : ∀ x y, z (x + y) = z x * z y
  z_central : ∀ t x, z t * x = x * z t
  z_injective : Function.Injective z
  U : KleinGroup → H
  U_one : U 1 = 1
  c : KleinGroup → KleinGroup → F₂
  mul_rule : ∀ g h, U g * U h = z (c g h) * U (g * h)

namespace ProjectiveLift
variable {H : Type*} [Group H] (P : ProjectiveLift H)

theorem left_one (g : KleinGroup) : P.c 1 g = 0 := by
  apply P.z_injective
  have hh := P.mul_rule 1 g
  rw [P.U_one, one_mul, one_mul] at hh
  exact (mul_right_cancel (hh.symm.trans (one_mul _).symm)).trans P.z_zero.symm

theorem right_one (g : KleinGroup) : P.c g 1 = 0 := by
  apply P.z_injective
  have hh := P.mul_rule g 1
  rw [P.U_one, mul_one, mul_one] at hh
  exact (mul_right_cancel (hh.symm.trans (one_mul _).symm)).trans P.z_zero.symm

theorem cocycle_law (g h j : KleinGroup) :
    P.c (g * h) j + P.c g h = P.c h j + P.c g (h * j) := by
  apply P.z_injective
  apply mul_right_cancel (b := P.U (g * (h * j)))
  calc
    P.z (P.c (g * h) j + P.c g h) * P.U (g * (h * j)) =
        P.z (P.c g h) * (P.z (P.c (g * h) j) * P.U ((g * h) * j)) := by
          rw [add_comm, P.z_add, mul_assoc, mul_assoc g h j]
    _ = (P.U g * P.U h) * P.U j := by
          rw [← P.mul_rule, ← mul_assoc, ← P.mul_rule]
    _ = P.U g * (P.U h * P.U j) := mul_assoc _ _ _
    _ = P.z (P.c h j) * (P.U g * P.U (h * j)) := by
          rw [P.mul_rule h j, ← mul_assoc, ← P.z_central, mul_assoc]
    _ = P.z (P.c h j + P.c g (h * j)) * P.U (g * (h * j)) := by
          rw [P.mul_rule g (h * j), P.z_add, mul_assoc]

def multiplier : Multiplier where
  c := P.c
  left_one := P.left_one
  right_one := P.right_one
  law := P.cocycle_law

theorem z_neg (t : F₂) : P.z (-t) = (P.z t)⁻¹ := by
  have hh : P.z (-t) * P.z t = 1 := by rw [← P.z_add, neg_add_cancel, P.z_zero]
  exact eq_inv_of_mul_eq_one_left hh

theorem lift_inverse (g : KleinGroup) :
    (P.U g)⁻¹ = P.z (-P.c g g⁻¹) * P.U g⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  calc
    (P.z (-P.c g g⁻¹) * P.U g⁻¹) * P.U g =
        P.z (-P.c g g⁻¹) * (P.U g⁻¹ * P.U g) := mul_assoc _ _ _
    _ = P.z (-P.c g g⁻¹) * P.z (P.c g⁻¹ g) := by
      rw [P.mul_rule, inv_mul_cancel, P.U_one, mul_one]
    _ = 1 := by
      have hs : P.c g⁻¹ g = P.c g g⁻¹ := Extension.inverse_symmetric P.multiplier g
      rw [hs, ← P.z_add, neg_add_cancel, P.z_zero]

private theorem ab_eq' : a * b = b⁻¹ * a := by
  calc
    a * b = (a * b * a⁻¹) * a := by simp [mul_assoc]
    _ = b⁻¹ * a := by rw [klein_generator_relation]

/-- The projective defect is exactly the central sign of the Klein relator. -/
theorem relator_sign :
    P.U a * P.U b * (P.U a)⁻¹ * P.U b = P.z (defect P.multiplier) := by
  have h : P.z (defect P.multiplier) * ((P.U b)⁻¹ * P.U a) = P.U a * P.U b := by
    calc
      P.z (defect P.multiplier) * ((P.U b)⁻¹ * P.U a) =
          P.z (defect P.multiplier) * (P.z (-P.c b b⁻¹) * (P.U b⁻¹ * P.U a)) := by
        rw [P.lift_inverse b, mul_assoc]
      _ = P.z (defect P.multiplier) * (P.z (-P.c b b⁻¹) *
          (P.z (P.c b⁻¹ a) * P.U (b⁻¹ * a))) := by rw [← P.mul_rule b⁻¹ a]
      _ = P.z (defect P.multiplier + (-P.c b b⁻¹ + P.c b⁻¹ a)) *
          P.U (b⁻¹ * a) := by simp only [P.z_add, mul_assoc]
      _ = P.z (P.c a b) * P.U (a * b) := by
        rw [← ab_eq']
        congr 2
        change (P.c a b + P.c b b⁻¹ - P.c b⁻¹ a) +
          (-P.c b b⁻¹ + P.c b⁻¹ a) = P.c a b
        abel
      _ = P.U a * P.U b := (P.mul_rule a b).symm
  rw [← h]
  simp [mul_assoc]

/-- Native H² class recovered from a measured central relator sign. -/
theorem pin_comparison (d : F₂)
    (h : P.U a * P.U b * (P.U a)⁻¹ * P.U b = P.z d) :
    H2π Coeff (nativeCocycle P.multiplier) = kleinClass d := by
  rw [comparison_class]
  congr 1
  exact P.z_injective (P.relator_sign.symm.trans h)

/-- A genuine presented-group monodromy on the two generators has zero
relator anomaly, irrespective of the square of the glide lift. -/
theorem genuine_generator_class_zero (rho : KleinGroup →* H)
    (ha : P.U a = rho a) (hb : P.U b = rho b) :
    H2π Coeff (nativeCocycle P.multiplier) = 0 := by
  have hh : P.U a * P.U b * (P.U a)⁻¹ * P.U b = P.z 0 := by
    rw [ha, hb, P.z_zero, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
      klein_generator_relation, inv_mul_cancel, map_one]
  rw [P.pin_comparison 0 hh]
  exact (kleinClass_eq_zero_iff 0).2 rfl

end ProjectiveLift

end InfoGeometry.Canonical.KleinPinProjectiveLift
