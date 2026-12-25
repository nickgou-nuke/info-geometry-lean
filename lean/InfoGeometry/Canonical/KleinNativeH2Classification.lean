/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinPinMultiplierComparison

noncomputable section
namespace InfoGeometry.Canonical.KleinNativeH2Classification

open CategoryTheory groupCohomology
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison

/-- Normalize any native 2-cocycle by subtracting its constant value at (1,1). -/
def normalize (x : cocycles₂ Coeff) : Multiplier where
  c g h := x (g,h) - x (1,1)
  left_one g := by rw [cocycles₂_map_one_fst x g, sub_self]
  right_one g := by
    have h := cocycles₂_map_one_snd x g
    change x (g,1) = x (1,1) at h
    rw [h, sub_self]
  law g h j := by
    have hh := (mem_cocycles₂_iff _).1 x.property g h j
    change x (g*h,j) + x (g,h) = x (h,j) + x (g,h*j) at hh
    linear_combination hh

theorem normalize_class (x : cocycles₂ Coeff) :
    H2π Coeff x = H2π Coeff (nativeCocycle (normalize x)) := by
  rw [H2π_eq_iff]
  refine ⟨fun _ => x (1,1), ?_⟩
  funext p
  change x (1,1) - x (1,1) + x (1,1) = x p - (x (p.1,p.2) - x (1,1))
  have hp : (p.1,p.2) = p := Prod.eta _
  rw [hp]
  abel

theorem kleinClass_surjective : Function.Surjective kleinClass := by
  intro C
  induction C using H2_induction_on with
  | _ x =>
    refine ⟨defect (normalize x), ?_⟩
    rw [normalize_class x, comparison_class]

/-- Every element of native H² is exactly one of the two parity classes. -/
def cohomologyEquiv : F₂ ≃ H2 Coeff :=
  Equiv.ofBijective kleinClass
    ⟨fun _ _ h => (kleinClass_eq_iff _ _).1 h, kleinClass_surjective⟩

def classLinear : F₂ →ₗ[F₂] H2 Coeff where
  toFun := kleinClass
  map_add' d e := by
    change H2π Coeff (kleinCocycle (d + e)) =
      H2π Coeff (kleinCocycle d) + H2π Coeff (kleinCocycle e)
    rw [← map_add]
    apply congrArg (fun z : cocycles₂ Coeff => H2π Coeff z)
    apply cocycles₂_ext
    intro g h
    change cup (d+e) g h = cup d g h + cup e g h
    unfold cup
    ring
  map_smul' r d := by
    change H2π Coeff (kleinCocycle (r * d)) = r • H2π Coeff (kleinCocycle d)
    rw [← map_smul]
    apply congrArg (fun z : cocycles₂ Coeff => H2π Coeff z)
    apply cocycles₂_ext
    intro g h
    change cup (r*d) g h = r * cup d g h
    unfold cup
    ring

/-- Full native linear classification, not just a nonzero class. -/
def cohomologyLinearEquiv : F₂ ≃ₗ[F₂] H2 Coeff :=
  LinearEquiv.ofBijective classLinear
    ⟨fun _ _ h => (kleinClass_eq_iff _ _).1 h, kleinClass_surjective⟩

end InfoGeometry.Canonical.KleinNativeH2Classification
