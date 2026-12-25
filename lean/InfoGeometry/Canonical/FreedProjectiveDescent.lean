/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ProjectiveRepresentationCocycle

/-!
# Rephasing projective lifts

For the convention in `ProjectiveRepresentationCocycle.Data`, a lift obeys
`lift (g*h) = scalar (multiplier g h) * (lift g * lift h)`.
A phase change is strictly multiplicative precisely when its coboundary
is the given multiplier. This is an algebraic lifting criterion. It does
not construct a quantum field theory or a differential anomaly.
-/

namespace InfoGeometry.Canonical.FreedProjectiveDescent

open ProjectiveRepresentationCocycle

variable {G U C : Type*} [Group G] [Group U] [CommGroup C]
variable {scalar : C →* U}

/-- Change the chosen lift by a scalar at each group element. -/
def rephaseLift (P : Data G U C scalar) (f : G → C) (g : G) : U :=
  scalar (f g) * P.lift g

theorem rephaseLift_mul (P : Data G U C scalar) (f : G → C) (g h : G) :
    rephaseLift P f g * rephaseLift P f h =
      scalar (f g * f h) * (P.lift g * P.lift h) := by
  calc
    rephaseLift P f g * rephaseLift P f h =
        scalar (f g) * ((P.lift g * scalar (f h)) * P.lift h) := by
          simp only [rephaseLift, mul_assoc]
    _ = scalar (f g * f h) * (P.lift g * P.lift h) := by
          rw [← P.scalar_central (f h) (P.lift g), map_mul]
          simp only [mul_assoc]

/-- The multiplier convention determines the sign of the coboundary. -/
theorem rephaseLift_mul_iff (P : Data G U C scalar)
    (hscalar : Function.Injective scalar) (f : G → C) (g h : G) :
    rephaseLift P f (g * h) = rephaseLift P f g * rephaseLift P f h ↔
      f (g * h) * P.multiplier g h = f g * f h := by
  rw [rephaseLift_mul]
  simp only [rephaseLift, P.lift_mul, ← mul_assoc, ← map_mul]
  constructor
  · intro hEq
    exact hscalar (mul_right_cancel (mul_right_cancel hEq))
  · intro hEq
    rw [hEq]

/-- A trivializing cochain gives an honest homomorphism on the same carrier. -/
def homOfRephase (P : Data G U C scalar)
    (hscalar : Function.Injective scalar) (f : G → C)
    (hf : ∀ g h, f (g * h) * P.multiplier g h = f g * f h) : G →* U where
  toFun := rephaseLift P f
  map_mul' g h := (rephaseLift_mul_iff P hscalar f g h).2 (hf g h)
  map_one' := by
    have hm : rephaseLift P f 1 * rephaseLift P f 1 = rephaseLift P f 1 * 1 := by
      rw [← (rephaseLift_mul_iff P hscalar f 1 1).2 (hf 1 1), one_mul, mul_one]
    exact mul_left_cancel hm

@[simp] theorem homOfRephase_apply (P : Data G U C scalar)
    (hscalar : Function.Injective scalar) (f : G → C)
    (hf : ∀ g h, f (g * h) * P.multiplier g h = f g * f h) (g : G) :
    homOfRephase P hscalar f hf g = rephaseLift P f g := rfl

/-- Existence of a multiplicative lift in the given scalar gauge orbit. -/
theorem exists_strict_rephase_iff (P : Data G U C scalar)
    (hscalar : Function.Injective scalar) :
    (∃ f : G → C, ∀ g h, rephaseLift P f (g * h) =
        rephaseLift P f g * rephaseLift P f h) ↔
      ∃ f : G → C, ∀ g h, f (g * h) * P.multiplier g h = f g * f h := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun g h => (rephaseLift_mul_iff P hscalar f g h).1 (hf g h)⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, fun g h => (rephaseLift_mul_iff P hscalar f g h).2 (hf g h)⟩

/-- Two trivializations differ by a character of the base group. -/
def ratioCharacter (P : Data G U C scalar) (f d : G → C)
    (hf : ∀ g h, f (g * h) * P.multiplier g h = f g * f h)
    (hd : ∀ g h, d (g * h) * P.multiplier g h = d g * d h) : G →* C where
  toFun g := f g / d g
  map_one' := by
    have hf' := hf 1 1
    have hd' := hd 1 1
    simp only [one_mul] at hf' hd'
    have hνf : P.multiplier 1 1 = f 1 := mul_left_cancel hf'
    have hνd : P.multiplier 1 1 = d 1 := mul_left_cancel hd'
    rw [← hνf, hνd, div_self']
  map_mul' g h := by
    calc
      f (g * h) / d (g * h) =
          (f (g * h) * P.multiplier g h) /
            (d (g * h) * P.multiplier g h) := by
              simp
      _ = (f g * f h) / (d g * d h) := by rw [hf, hd]
      _ = (f g / d g) * (f h / d h) := mul_div_mul_comm _ _ _ _

/-- On commuting group elements, a scalar coboundary is symmetric.
An asymmetric multiplier therefore cannot be trivialized. -/
theorem no_trivialization_of_asymmetric (ν : G → G → C) (g h : G)
    (hcomm : g * h = h * g) (hne : ν g h ≠ ν h g) :
    ¬ ∃ f : G → C, ∀ a b, f (a * b) * ν a b = f a * f b := by
  rintro ⟨f, hf⟩
  apply hne
  apply mul_left_cancel (a := f (g * h))
  calc
    f (g * h) * ν g h = f g * f h := hf g h
    _ = f h * f g := mul_comm _ _
    _ = f (g * h) * ν h g := by rw [hcomm, hf]

/-- An asymmetric multiplier on commuting elements obstructs any strict
rephasing of the chosen lifts. -/
theorem no_strict_rephase_of_asymmetric (P : Data G U C scalar)
    (hscalar : Function.Injective scalar) (g h : G)
    (hcomm : g * h = h * g) (hne : P.multiplier g h ≠ P.multiplier h g) :
    ¬ ∃ f : G → C, ∀ a b, rephaseLift P f (a * b) =
      rephaseLift P f a * rephaseLift P f b := by
  intro hf
  exact no_trivialization_of_asymmetric P.multiplier g h hcomm hne
    ((exists_strict_rephase_iff P hscalar).1 hf)

section Descent

variable {B : Type*} [Group B] (q : G →* B) (hq : Function.Surjective q)
variable (ν : G → G → C)
variable (hν : ∀ a b c d, q a = q c → q b = q d → ν a b = ν c d)

/-- Descend a multiplier that is constant on pairs of fibres. -/
noncomputable def descendedFactor (b₁ b₂ : B) : C :=
  ν (Function.surjInv hq b₁) (Function.surjInv hq b₂)

include hν

omit [CommGroup C] in
theorem descendedFactor_pullback (a b : G) :
    descendedFactor q hq ν (q a) (q b) = ν a b :=
  hν _ _ _ _ (Function.surjInv_eq hq _) (Function.surjInv_eq hq _)

/-- The descended factor satisfies the same cocycle equation. -/
theorem descendedFactor_cocycle
    (hc : ∀ a b c, ν a b * ν (a * b) c = ν b c * ν a (b * c))
    (a b c : B) :
    descendedFactor q hq ν a b * descendedFactor q hq ν (a * b) c =
      descendedFactor q hq ν b c * descendedFactor q hq ν a (b * c) := by
  obtain ⟨x, rfl⟩ := hq a
  obtain ⟨y, rfl⟩ := hq b
  obtain ⟨z, rfl⟩ := hq c
  rw [← map_mul, ← map_mul]
  simp only [descendedFactor_pullback q hq ν hν]
  exact hc x y z

omit [CommGroup C] in
/-- A factor on the quotient with the specified pullback is unique. -/
theorem descendedFactor_unique (μ : B → B → C)
    (hμ : ∀ a b, μ (q a) (q b) = ν a b) :
    μ = descendedFactor q hq ν := by
  funext a b
  obtain ⟨x, rfl⟩ := hq a
  obtain ⟨y, rfl⟩ := hq b
  rw [hμ, descendedFactor_pullback q hq ν hν]

/-- A trivialization of the descended factor pulls back to one upstairs. -/
theorem descended_trivialization_pullback (f : B → C)
    (hf : ∀ a b, f (a * b) * descendedFactor q hq ν a b = f a * f b)
    (a b : G) :
    f (q (a * b)) * ν a b = f (q a) * f (q b) := by
  rw [map_mul, ← descendedFactor_pullback q hq ν hν a b]
  exact hf _ _

/-- An upstairs trivialization which is constant on fibres descends. -/
theorem trivialization_descends (f : G → C)
    (hf : ∀ a b, f (a * b) * ν a b = f a * f b)
    (hfib : ∀ a b, q a = q b → f a = f b) :
    ∃ d : B → C, (∀ a, d (q a) = f a) ∧
      ∀ a b, d (a * b) * descendedFactor q hq ν a b = d a * d b := by
  let d : B → C := fun b => f (Function.surjInv hq b)
  have hd (a : G) : d (q a) = f a :=
    hfib _ _ (Function.surjInv_eq hq _)
  refine ⟨d, hd, ?_⟩
  intro a b
  obtain ⟨x, rfl⟩ := hq a
  obtain ⟨y, rfl⟩ := hq b
  rw [← map_mul, hd, descendedFactor_pullback q hq ν hν, hd, hd]
  exact hf x y

omit ν hν in
/-- The cocycle law of the existing projective lift descends whenever
its multiplier is constant on pairs of fibres. -/
theorem descendedLift_cocycle (P : Data G U C scalar)
    (hscalar : Function.Injective scalar)
    (hp : ∀ a b c d, q a = q c → q b = q d →
      P.multiplier a b = P.multiplier c d) (a b c : B) :
    descendedFactor q hq P.multiplier a b *
        descendedFactor q hq P.multiplier (a * b) c =
      descendedFactor q hq P.multiplier b c *
        descendedFactor q hq P.multiplier a (b * c) :=
  descendedFactor_cocycle q hq P.multiplier hp
    (ProjectiveRepresentationCocycle.multiplier_cocycle hscalar P) a b c

end Descent

end InfoGeometry.Canonical.FreedProjectiveDescent
