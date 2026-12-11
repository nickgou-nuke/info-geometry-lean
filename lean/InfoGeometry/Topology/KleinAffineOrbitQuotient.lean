/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Topology.KleinQuotientDeckInvariants
import InfoGeometry.Topology.KleinDeckGroupRightInverse
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Topology.KleinDeckNormalForm
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Constructions
set_option autoImplicit false

/-!
# The affine orbit quotient of the Klein deck group

This file constructs the literal topological quotient of `ℝ²` by the free
normal-form deck action. It proves the orbit equivalence relation, continuity
and quotient-map property of the projection, the exact fibre criterion, and
that the projection is a covering map. Smooth-manifold charts,
fundamental-group identification, and homology remain separate theorems.
-/

noncomputable section

namespace InfoGeometry.Topology.KleinAffineOrbitQuotient

open InfoGeometry.Topology.KleinQuotientDeckInvariants

abbrev Plane := PlanePoint
abbrev Deck := KleinDeckGroup

local instance kleinDeckGroupStructure : Group Deck where
  mul := KleinDeckGroup.mul
  one := KleinDeckGroup.one
  inv := KleinDeckGroup.inv
  mul_assoc := KleinDeckGroup.mul_assoc
  one_mul := KleinDeckGroup.one_mul
  mul_one := KleinDeckGroup.mul_one
  inv_mul_cancel := KleinDeckGroup.mul_left_inv

def deckAct (g : Deck) (p : Plane) : Plane := deckAction g p

@[simp] theorem deckAct_one (p : Plane) : deckAct 1 p = p :=
  deckAction_one p

theorem deckAct_mul (g h : Deck) (p : Plane) :
    deckAct (g * h) p = deckAct g (deckAct h p) :=
  deckAction_mul g h p

local instance kleinDeckMulAction : MulAction Deck Plane where
  smul := deckAct
  one_smul := deckAct_one
  mul_smul := deckAct_mul

local instance kleinDeckContinuousSMul : ContinuousConstSMul Deck Plane where
  continuous_const_smul g := by
    change Continuous (fun p : Plane => deckAction g p)
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.mul continuous_fst).add continuous_const
    · exact continuous_snd.add continuous_const

local instance kleinDeckCancelSMul : IsCancelSMul Deck Plane :=
  (isCancelSMul_iff_eq_one_of_smul_eq).2 fun g p h => by
    have h' : deckAct g p = p := by change deckAct g p = p at h; exact h
    exact action_free g p h'

local instance kleinDeckProperlyDiscontinuous : ProperlyDiscontinuousSMul Deck Plane where
  finite_disjoint_inter_image {K L} hK hL := by
    let U : Set Plane := K ∪ L
    have hU : IsCompact U := hK.union hL
    have hfinite := action_properly_discontinuous U hU
    let T : Set Deck := {g | (deckAction g '' U ∩ U).Nonempty}
    let S : Set Deck := {g | ((g • ·) '' K ∩ L).Nonempty}
    have hS : S ⊆ T := by
      intro g hg
      rcases hg with ⟨q, hq⟩
      rcases hq with ⟨⟨p, hpK, hgp⟩, hqL⟩
      refine ⟨q, ?_⟩
      constructor
      · exact ⟨p, Or.inl hpK, hgp⟩
      · exact Or.inr hqL
    letI : Finite T := by
      simpa [T, Set.nonempty_iff_ne_empty] using hfinite
    letI : Finite S := Finite.of_injective
      (fun x : S => (⟨x.1, hS x.2⟩ : T))
      (by
        intro x y hxy
        apply Subtype.ext
        exact congrArg (fun z : T => (z : Deck)) hxy)
    exact Set.toFinite S

theorem deckAct_eq_self_iff (g : Deck) (p : Plane) :
    deckAct g p = p ↔ g = 1 := by
  constructor
  · intro h
    exact action_free g p h
  · intro h
    rw [h]
    exact deckAct_one p

theorem deck_mul_right_inv (g : Deck) : g * g⁻¹ = 1 := by
  exact KleinDeckGroup.mul_right_inv g

/-- Orbit relation for the full affine deck group. -/
def orbitSetoid : Setoid Plane where
  r p q := ∃ g : Deck, deckAct g p = q
  iseqv := by
    constructor
    · intro p
      exact ⟨1, deckAct_one p⟩
    · intro p q hpq
      rcases hpq with ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      calc
        deckAct g⁻¹ (deckAct g p) = deckAct (g⁻¹ * g) p :=
          (deckAct_mul g⁻¹ g p).symm
        _ = p := by
          rw [show g⁻¹ * g = 1 by exact KleinDeckGroup.mul_left_inv g]
          exact deckAct_one p
    · intro p q r hpq hqr
      rcases hpq with ⟨g, rfl⟩
      rcases hqr with ⟨h, rfl⟩
      exact ⟨h * g, deckAct_mul h g p⟩

/-- Topological orbit quotient. -/
abbrev KleinAffineQuotient := Quotient orbitSetoid

/-- Canonical quotient projection. -/
def quotientMap : Plane → KleinAffineQuotient :=
  @Quotient.mk' Plane orbitSetoid

/-- Every quotient class has a representative. -/
theorem quotientMap_surjective : Function.Surjective quotientMap := by
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  exact ⟨p, rfl⟩

/-- The canonical projection is continuous for the quotient topology. -/
theorem quotientMap_continuous : Continuous quotientMap :=
  continuous_quotient_mk'

/-- The canonical projection is a quotient map. -/
theorem quotientMap_isQuotient : Topology.IsQuotientMap quotientMap :=
  isQuotientMap_quotient_mk'

/-- Every deck transformation is invisible after projection. -/
@[simp] theorem quotientMap_deckAct (g : Deck) (p : Plane) :
    quotientMap (deckAct g p) = quotientMap p := by
  apply Quotient.sound
  exact ⟨g⁻¹, by
    calc
      deckAct g⁻¹ (deckAct g p) = deckAct (g⁻¹ * g) p :=
        (deckAct_mul g⁻¹ g p).symm
      _ = p := by
        rw [show g⁻¹ * g = 1 by exact KleinDeckGroup.mul_left_inv g]
        exact deckAct_one p⟩

/-- No continuous nowhere-zero real readout on the covering plane can
transform by the Klein deck orientation character. The orientation-reversing
generator changes its sign between `(0,0)` and `(0,1)`, so the intermediate
value theorem forces a zero along the vertical segment. This is the precise
cover-level obstruction; it does not assume smooth quotient charts. -/
theorem no_continuous_nonvanishing_orientation_character_readout
    (f : Plane → ℝ) (hf : Continuous f)
    (hnz : ∀ p, f p ≠ 0)
    (hchar : ∀ (g : Deck) (p : Plane),
      f (deckAct g p) = Matrix.det (deckLinearDiff g) * f p) : False := by
  let path : ℝ → ℝ := fun t => f (0, t)
  have hpath : Continuous path := by
    apply hf.comp
    exact continuous_const.prodMk continuous_id
  have hflip : path 1 = -path 0 := by
    have h := hchar KleinDeckGroup.b (0, 0)
    rw [deckLinearDiff_det] at h
    simpa [path, deckAct, deckAction, KleinDeckGroup.b,
      signR, signZ] using h
  have hpathOn : ContinuousOn path (Set.Icc (0 : ℝ) 1) :=
    hpath.continuousOn
  have hzero : (0 : ℝ) ∈ path '' Set.Icc (0 : ℝ) 1 := by
    by_cases hpos : 0 < path 0
    · have hleft : path 1 ≤ 0 := by rw [hflip]; linarith
      have hmem : (0 : ℝ) ∈ Set.Icc (path 1) (path 0) :=
        ⟨hleft, le_of_lt hpos⟩
      exact (intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
        hpathOn) hmem
    · have hneg : path 0 < 0 := by
        rcases lt_or_eq_of_le (le_of_not_gt hpos) with h | h
        · exact h
        · exact False.elim (hnz (0, 0) (by simpa [path] using h))
      have hright : 0 ≤ path 1 := by rw [hflip]; linarith
      have hmem : (0 : ℝ) ∈ Set.Icc (path 0) (path 1) :=
        ⟨le_of_lt hneg, hright⟩
      exact (intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
        hpathOn) hmem
  rcases hzero with ⟨t, ht, hft⟩
  exact hnz (0, t) (by simpa [path] using hft)

/-- Equality in the quotient is exactly membership in one affine orbit. -/
theorem quotientMap_eq_iff (p q : Plane) :
    quotientMap p = quotientMap q ↔
      ∃ g : Deck, deckAct g p = q := by
  exact Quotient.eq''

/-- Equality in the affine orbit quotient is exactly membership in the
`KleinDeckGroup` orbit for the corresponding topological action. -/
theorem quotientMap_eq_iff_orbit (p q : Plane) :
    quotientMap p = quotientMap q ↔ p ∈ MulAction.orbit Deck q := by
  rw [quotientMap_eq_iff, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    change deckAct g⁻¹ q = p
    calc
      deckAct g⁻¹ q = deckAct g⁻¹ (deckAct g p) := by rw [← hg]
      _ = deckAct (g⁻¹ * g) p := (deckAct_mul g⁻¹ g p).symm
      _ = p := by simp
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    change deckAct g q = p at hg
    calc
      deckAct g⁻¹ p = deckAct g⁻¹ (deckAct g q) := by rw [← hg]
      _ = deckAct (g⁻¹ * g) q := (deckAct_mul g⁻¹ g q).symm
      _ = q := by simp

/-- The literal `ℝ²` quotient by the affine Klein deck action is a covering
map. The proof combines the existing compact-intersection finiteness bound,
freeness, and the exact orbit fibre criterion. -/
theorem quotientMap_isQuotientCovering :
    IsQuotientCoveringMap quotientMap Deck := by
  exact quotientMap_isQuotient.isQuotientCoveringMap_of_properlyDiscontinuousSMul
    (by intro p q; exact quotientMap_eq_iff_orbit p q)

/-- The affine orbit projection is a topological covering map. -/
theorem quotientMap_isCovering : IsCoveringMap quotientMap :=
  quotientMap_isQuotientCovering.isCoveringMap

/-- The flat split bilinear form of signature `(1,1)` on covering-plane
displacements. -/
def minkowskiPair (v w : Plane) : ℝ := -v.1 * w.1 + v.2 * w.2

/-- In the null coordinates `v.2 + v.1` and `v.2 - v.1`, the plane form is
the difference of squares. This fixes the Lorentzian sign convention used by
the charge-to-cover readout. -/
theorem minkowskiPair_lightcone (v : Plane) :
    minkowskiPair v v = (v.2 + v.1) * (v.2 - v.1) := by
  rcases v with ⟨x, y⟩
  simp [minkowskiPair]
  ring_nf

/-- The two null directions and one positive/one negative directions of the
covering-plane quadratic form. -/
theorem minkowskiPair_signature_witnesses :
    minkowskiPair (1, 0) (1, 0) = -1 ∧
      minkowskiPair (0, 1) (0, 1) = 1 ∧
      minkowskiPair (1, 1) (1, 1) = 0 ∧
      minkowskiPair (1, -1) (1, -1) = 0 := by
  norm_num [minkowskiPair]

private theorem signR_sq (n : ℤ) : signR n * signR n = 1 := by
  unfold signR signZ
  split_ifs <;> norm_num

/-- The linear part of each affine deck transformation preserves the
Minkowski bilinear form. -/
theorem deckLinearDiff_preserves_minkowski (g : Deck) (v w : Plane) :
    minkowskiPair
        (signR g.n * v.1, v.2)
        (signR g.n * w.1, w.2) = minkowskiPair v w := by
  have hs := signR_sq g.n
  change -(signR g.n * v.1) * (signR g.n * w.1) + v.2 * w.2 = _
  calc
    -(signR g.n * v.1) * (signR g.n * w.1) + v.2 * w.2 =
        -(signR g.n * signR g.n) * v.1 * w.1 + v.2 * w.2 := by ring
    _ = -v.1 * w.1 + v.2 * w.2 := by rw [hs]; ring

/-- Affine deck transformations preserve the Minkowski pairing of
displacements. Translation parts disappear on differences, and the remaining
linear action is the isometry proved above. -/
theorem deckAction_difference_preserves_minkowski
    (g : Deck) (p q r s : Plane) :
    minkowskiPair (deckAction g p - deckAction g q)
        (deckAction g r - deckAction g s) =
      minkowskiPair (p - q) (r - s) := by
  have hp : deckAction g p - deckAction g q =
      (signR g.n * (p.1 - q.1), p.2 - q.2) := by
    ext <;> (simp [deckAction] <;> ring)
  have hr : deckAction g r - deckAction g s =
      (signR g.n * (r.1 - s.1), r.2 - s.2) := by
    ext <;> (simp [deckAction] <;> ring)
  rw [hp, hr]
  simpa [minkowskiPair] using deckLinearDiff_preserves_minkowski g (p - q) (r - s)

/-- In particular, every deck element acts by an affine Lorentz isometry on
the covering plane. This is the metric compatibility required for the local
flat Lorentzian structure to descend through the Klein covering. -/
theorem deckAction_is_affine_minkowski_isometry
    (g : Deck) (p q : Plane) :
    minkowskiPair (deckAction g p - deckAction g q)
        (deckAction g p - deckAction g q) =
      minkowskiPair (p - q) (p - q) := by
  exact deckAction_difference_preserves_minkowski g p q p q

/-- Freeness gives uniqueness of a deck element carrying one point to another. -/
theorem deck_element_unique {g h : Deck} {p q : Plane}
    (hg : deckAct g p = q) (hh : deckAct h p = q) :
    g = h := by
  have hfix : deckAct (h⁻¹ * g) p = p := by
    calc
      deckAct (h⁻¹ * g) p = deckAct h⁻¹ (deckAct g p) :=
        deckAct_mul h⁻¹ g p
      _ = deckAct h⁻¹ q := by rw [hg]
      _ = deckAct h⁻¹ (deckAct h p) := by rw [hh]
      _ = deckAct (h⁻¹ * h) p := (deckAct_mul h⁻¹ h p).symm
      _ = p := by
        rw [show h⁻¹ * h = 1 by exact KleinDeckGroup.mul_left_inv h]
        exact deckAct_one p
  have hid : h⁻¹ * g = 1 :=
    (deckAct_eq_self_iff (h⁻¹ * g) p).mp hfix
  apply_fun fun k => h * k at hid
  calc
    g = 1 * g := (KleinDeckGroup.one_mul g).symm
    _ = (h * h⁻¹) * g := by rw [deck_mul_right_inv h]
    _ = h * (h⁻¹ * g) := KleinDeckGroup.mul_assoc h h⁻¹ g
    _ = h * 1 := by rw [hid]
    _ = h := KleinDeckGroup.mul_one h

/-- Exact quotient packet. -/
theorem affine_orbit_quotient_packet :
    Function.Surjective quotientMap ∧
      Continuous quotientMap ∧
      Topology.IsQuotientMap quotientMap ∧
      (∀ g p, quotientMap (deckAct g p) = quotientMap p) ∧
      (∀ p q, quotientMap p = quotientMap q ↔
        ∃ g : Deck, deckAct g p = q) := by
  exact ⟨quotientMap_surjective,
    quotientMap_continuous,
    quotientMap_isQuotient,
    quotientMap_deckAct,
    quotientMap_eq_iff⟩

end InfoGeometry.Topology.KleinAffineOrbitQuotient
