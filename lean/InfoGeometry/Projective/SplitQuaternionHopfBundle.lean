/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SplitQuaternionTopology
import InfoGeometry.Projective.SplitQuaternionHopfAlgebra
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic.FunProp
set_option autoImplicit false

/-!
# The real split quaternion Hopf bundle

The source is the norm-one locus in `Q × Q`, the base is the real quadric
`t² + reducedNorm z = 1`, and the fiber is the native group `unitary Q`.
Two rational sections on `northScalar ≠ 0` and `southScalar ≠ 0` give actual
continuous local trivializations with explicit inverses. The topology on each
locus is the subtype topology from the ordinary finite-dimensional real topology.

The dependent `FiberBundle` total space is explicitly homeomorphic to the
original norm-one locus. The final quotient homeomorphism therefore identifies
the topological orbit quotient, not just an abstract set of equal readouts.
-/

noncomputable section

namespace InfoGeometry.Projective.SplitQuaternionHopf

open InfoGeometry.Canonical.SplitCayleyDicksonEquiv
open Topology Set Bundle

@[fun_prop]
theorem continuous_totalNorm : Continuous totalNorm := by
  unfold totalNorm
  fun_prop

@[fun_prop]
theorem continuous_hopfRaw : Continuous hopfRaw := by
  unfold hopfRaw
  fun_prop

@[fun_prop]
theorem continuous_hopf : Continuous hopf :=
  (continuous_hopfRaw.comp continuous_subtype_val).subtype_mk _

@[fun_prop]
theorem continuous_action : Continuous (fun p : (Q × Q) × Q => action p.1 p.2) := by
  unfold action
  fun_prop

@[fun_prop]
theorem continuous_rightAction : Continuous (fun p : Total × Gauge => rightAction p.1 p.2) := by
  apply Continuous.subtype_mk
  have h1 : Continuous (fun p : Total × Gauge => p.1.val) :=
    (continuous_subtype_val : Continuous (Subtype.val : Total → Q × Q)).comp continuous_fst
  have h2 : Continuous (fun p : Total × Gauge => p.2.val) :=
    (continuous_subtype_val : Continuous (Subtype.val : Gauge → Q)).comp continuous_snd
  simpa only [Function.comp_def] using continuous_action.comp (h1.prodMk h2)

instance gaugeOppositeContinuousSMul : ContinuousSMul Gaugeᵐᵒᵖ Total where
  continuous_smul := by
    change Continuous (fun p : Gaugeᵐᵒᵖ × Total => rightAction p.2 p.1.unop)
    have hcomp : Continuous (fun p : Gaugeᵐᵒᵖ × Total => (p.2, p.1.unop)) :=
      continuous_snd.prodMk (MulOpposite.continuous_unop.comp continuous_fst)
    simpa only [Function.comp_def] using continuous_rightAction.comp hcomp

@[fun_prop]
theorem continuous_pairing : Continuous (fun p : (Q × Q) × (Q × Q) => pairing p.1 p.2) := by
  unfold pairing
  fun_prop

@[fun_prop]
theorem continuous_northScalar : Continuous northScalar := by
  unfold northScalar
  fun_prop

@[fun_prop]
theorem continuous_southScalar : Continuous southScalar := by
  unfold southScalar
  fun_prop

/-- The first norm need only be nonzero; it need not be positive. -/
def northBase : Set Base := {b | northScalar b ≠ 0}

/-- The second norm need only be nonzero; it need not be positive. -/
def southBase : Set Base := {b | southScalar b ≠ 0}

theorem isOpen_northBase : IsOpen northBase :=
  isOpen_ne_fun continuous_northScalar continuous_const

theorem isOpen_southBase : IsOpen southBase :=
  isOpen_ne_fun continuous_southScalar continuous_const

theorem northBase_union_southBase : northBase ∪ southBase = univ := by
  ext b
  simp only [mem_union, mem_univ, iff_true]
  exact north_or_south_ne_zero b

def northSection (b : northBase) : Total :=
  ⟨northSectionRaw b.val, totalNorm_northSectionRaw b.val b.property⟩

def southSection (b : southBase) : Total :=
  ⟨southSectionRaw b.val, totalNorm_southSectionRaw b.val b.property⟩

@[simp] theorem hopf_northSection (b : northBase) : hopf (northSection b) = b.val :=
  Subtype.ext (hopfRaw_northSectionRaw b.val b.property)

@[simp] theorem hopf_southSection (b : southBase) : hopf (southSection b) = b.val :=
  Subtype.ext (hopfRaw_southSectionRaw b.val b.property)

@[fun_prop]
theorem continuous_northSection : Continuous northSection := by
  have ha : Continuous (fun b : northBase => northScalar b.val) :=
    continuous_northScalar.comp continuous_subtype_val
  have hi : Continuous (fun b : northBase => (2 * northScalar b.val)⁻¹) :=
    (continuous_const.mul ha).inv₀ (fun b => mul_ne_zero two_ne_zero b.property)
  apply Continuous.subtype_mk
  change Continuous (fun b : northBase =>
    (normSection (northScalar b.val),
      (2 * northScalar b.val)⁻¹ • (star b.val.val.2 * normSection (northScalar b.val))))
  exact (continuous_normSection.comp ha).prodMk
    (hi.smul (((continuous_subtype_val.comp continuous_subtype_val).snd.star).mul
      (continuous_normSection.comp ha)))

@[fun_prop]
theorem continuous_southSection : Continuous southSection := by
  have ha : Continuous (fun b : southBase => southScalar b.val) :=
    continuous_southScalar.comp continuous_subtype_val
  have hi : Continuous (fun b : southBase => (2 * southScalar b.val)⁻¹) :=
    (continuous_const.mul ha).inv₀ (fun b => mul_ne_zero two_ne_zero b.property)
  apply Continuous.subtype_mk
  change Continuous (fun b : southBase =>
    ((2 * southScalar b.val)⁻¹ • (b.val.val.2 * normSection (southScalar b.val)),
      normSection (southScalar b.val)))
  exact (hi.smul (((continuous_subtype_val.comp continuous_subtype_val).snd).mul
    (continuous_normSection.comp ha))).prodMk (continuous_normSection.comp ha)

/-- A fixed normalized column, used only for the junk values outside chart domains. -/
def northPole : Total := ⟨(1, 0), by simp [totalNorm]⟩

section LocalSection

variable (U : Set Base) (s : U → Total) (hsec : ∀ b : U, hopf (s b) = b.val)

/-- The base and gauge coordinates of a normalized column over a section domain. -/
def sectionCoordinates (v : hopf ⁻¹' U) : U × Gauge :=
  (⟨hopf v.val, v.property⟩,
    ⟨pairing (s ⟨hopf v.val, v.property⟩).val v.val.val,
      unitary_pairing (hsec ⟨hopf v.val, v.property⟩)⟩)

/-- Recover the normalized column by right multiplication of the section. -/
def sectionReconstruct (p : U × Gauge) : hopf ⁻¹' U :=
  ⟨rightAction (s p.1) p.2, by
    change hopf (rightAction (s p.1) p.2) ∈ U
    rw [hopf_rightAction, hsec]
    exact p.1.property⟩

theorem sectionReconstruct_coordinates (v : hopf ⁻¹' U) :
    sectionReconstruct U s hsec (sectionCoordinates U s hsec v) = v := by
  apply Subtype.ext
  apply Subtype.ext
  exact action_pairing (hsec ⟨hopf v.val, v.property⟩)

theorem sectionCoordinates_reconstruct (p : U × Gauge) :
    sectionCoordinates U s hsec (sectionReconstruct U s hsec p) = p := by
  have hb : (⟨hopf (sectionReconstruct U s hsec p).val,
      (sectionReconstruct U s hsec p).property⟩ : U) = p.1 :=
    Subtype.ext ((hopf_rightAction (s p.1) p.2).trans (hsec p.1))
  apply Prod.ext
  · exact hb
  · apply Subtype.ext
    change pairing (s _).val (rightAction (s p.1) p.2).val = (p.2 : Q)
    rw [hb]
    exact pairing_rightAction (s p.1) p.2

/-- In each chart the right gauge action is right multiplication on the model fiber. -/
theorem sectionCoordinates_rightAction (v : hopf ⁻¹' U) (u : Gauge) :
    (sectionCoordinates U s hsec
      ⟨rightAction v.val u, by simpa only [Set.mem_preimage, hopf_rightAction] using v.property⟩).2 =
      (sectionCoordinates U s hsec v).2 * u := by
  have hb : (⟨hopf (rightAction v.val u),
      by simpa only [Set.mem_preimage, hopf_rightAction] using v.property⟩ : U) =
      ⟨hopf v.val, v.property⟩ := Subtype.ext (hopf_rightAction v.val u)
  apply Subtype.ext
  change pairing (s _).val (action v.val.val (u : Q)) =
    pairing (s ⟨hopf v.val, v.property⟩).val v.val.val * (u : Q)
  rw [hb]
  exact pairing_action_right _ _ _

theorem continuous_sectionCoordinates (hs : Continuous s) :
    Continuous (sectionCoordinates U s hsec) := by
  have hb : Continuous (fun v : hopf ⁻¹' U => (⟨hopf v.val, v.property⟩ : U)) :=
    (continuous_hopf.comp continuous_subtype_val).subtype_mk _
  refine hb.prodMk ?_
  apply Continuous.subtype_mk
  have h1 : Continuous (fun v : hopf ⁻¹' U => (s ⟨hopf v.val, v.property⟩).val) :=
    (continuous_subtype_val : Continuous (Subtype.val : Total → Q × Q)).comp (hs.comp hb)
  have h2 : Continuous (fun v : hopf ⁻¹' U => v.val.val) :=
    (continuous_subtype_val : Continuous (Subtype.val : Total → Q × Q)).comp continuous_subtype_val
  simpa only [Function.comp_def] using continuous_pairing.comp (h1.prodMk h2)

theorem continuous_sectionReconstruct (hs : Continuous s) :
    Continuous (sectionReconstruct U s hsec) := by
  apply Continuous.subtype_mk
  have h1 : Continuous (fun p : U × Gauge => s p.1) := hs.comp continuous_fst
  simpa only [Function.comp_def] using continuous_rightAction.comp (h1.prodMk continuous_snd)

/-- A continuous local section and the proved unique gauge formula give a local product. -/
def sectionHomeomorph (hs : Continuous s) : (hopf ⁻¹' U) ≃ₜ U × Gauge where
  toFun := sectionCoordinates U s hsec
  invFun := sectionReconstruct U s hsec
  left_inv := sectionReconstruct_coordinates U s hsec
  right_inv := sectionCoordinates_reconstruct U s hsec
  continuous_toFun := continuous_sectionCoordinates U s hsec hs
  continuous_invFun := continuous_sectionReconstruct U s hsec hs

def sectionChartToFun (v : Total) : Base × Gauge := by
  classical
  exact (hopf v, if hv : hopf v ∈ U then (sectionCoordinates U s hsec ⟨v, hv⟩).2 else 1)

def sectionChartInvFun (p : Base × Gauge) : Total := by
  classical
  exact if hb : p.1 ∈ U then (sectionReconstruct U s hsec (⟨p.1, hb⟩, p.2)).val else northPole

theorem sectionChartToFun_of_mem (v : Total) (hv : hopf v ∈ U) :
    sectionChartToFun U s hsec v =
      ((sectionCoordinates U s hsec ⟨v, hv⟩).1.val,
        (sectionCoordinates U s hsec ⟨v, hv⟩).2) := by
  rw [sectionChartToFun, dite_eq_left hv]
  rfl

theorem sectionChartInvFun_of_mem (p : Base × Gauge) (hp : p.1 ∈ U) :
    sectionChartInvFun U s hsec p =
      (sectionReconstruct U s hsec (⟨p.1, hp⟩, p.2)).val := by
  rw [sectionChartInvFun, dite_eq_left hp]

/-- The local product is an actual native Mathlib bundle trivialization. -/
def sectionTrivialization (hU : IsOpen U) (hs : Continuous s) :
    Bundle.Trivialization Gauge hopf where
  toFun := sectionChartToFun U s hsec
  invFun := sectionChartInvFun U s hsec
  source := hopf ⁻¹' U
  target := U ×ˢ univ
  map_source' v hv := by
    exact ⟨hv, mem_univ _⟩
  map_target' p hp := by
    change hopf (sectionChartInvFun U s hsec p) ∈ U
    rw [sectionChartInvFun_of_mem U s hsec p hp.1]
    exact (sectionReconstruct U s hsec (⟨p.1, hp.1⟩, p.2)).property
  left_inv' v hv := by
    have hv' : hopf v ∈ U := hv
    rw [sectionChartToFun_of_mem U s hsec v hv']
    rw [sectionChartInvFun_of_mem U s hsec _
      (sectionCoordinates U s hsec ⟨v, hv'⟩).1.property]
    exact congrArg Subtype.val (sectionReconstruct_coordinates U s hsec ⟨v, hv'⟩)
  right_inv' p hp := by
    have hmem : hopf (sectionReconstruct U s hsec (⟨p.1, hp.1⟩, p.2)).val ∈ U :=
      (sectionReconstruct U s hsec (⟨p.1, hp.1⟩, p.2)).property
    rw [sectionChartInvFun_of_mem U s hsec p hp.1]
    rw [sectionChartToFun_of_mem U s hsec _ hmem]
    exact congrArg (fun q : U × Gauge => (q.1.val, q.2))
      (sectionCoordinates_reconstruct U s hsec (⟨p.1, hp.1⟩, p.2))
  open_source := hU.preimage continuous_hopf
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun v : hopf ⁻¹' U =>
        ((sectionCoordinates U s hsec v).1.val, (sectionCoordinates U s hsec v).2)) :=
      (continuous_subtype_val.comp (continuous_sectionCoordinates U s hsec hs).fst).prodMk
        (continuous_sectionCoordinates U s hsec hs).snd
    convert hc using 1
    funext v
    exact sectionChartToFun_of_mem U s hsec v.val v.property
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hb : Continuous (fun p : U ×ˢ (univ : Set Gauge) =>
        (⟨p.val.1, p.property.1⟩ : U)) :=
      (continuous_subtype_val.fst).subtype_mk _
    have hc := continuous_subtype_val.comp
      ((continuous_sectionReconstruct U s hsec hs).comp
        (hb.prodMk continuous_subtype_val.snd))
    convert hc using 1
    funext p
    exact sectionChartInvFun_of_mem U s hsec p.val p.property.1
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

@[simp] theorem sectionTrivialization_baseSet (hU : IsOpen U) (hs : Continuous s) :
    (sectionTrivialization U s hsec hU hs).baseSet = U := rfl

end LocalSection

/-- Rational local trivialization on the first norm-nonzero chart. -/
def northTrivialization : Bundle.Trivialization Gauge hopf :=
  sectionTrivialization northBase northSection hopf_northSection
    isOpen_northBase continuous_northSection

/-- Rational local trivialization on the second norm-nonzero chart. -/
def southTrivialization : Bundle.Trivialization Gauge hopf :=
  sectionTrivialization southBase southSection hopf_southSection
    isOpen_southBase continuous_southSection

/-- The actual fiber over a point of the real quadric. -/
abbrev Fiber (b : Base) := {v : Total // hopf v = b}

/-- The explicit gauge-to-fiber equivalence is a homeomorphism, with pairing as its inverse. -/
def fiberGaugeHomeomorph (v : Total) : Gauge ≃ₜ Fiber (hopf v) where
  toEquiv := fiberEquiv v
  continuous_toFun :=
    (continuous_rightAction.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun :=
    (continuous_pairing.comp (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _

/-- Forgetting the redundant base identifies the dependent total space with the original locus. -/
def bundleTotalEquiv : Bundle.TotalSpace Gauge Fiber ≃ Total where
  toFun p := p.snd.val
  invFun v := ⟨hopf v, ⟨v, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨b, ⟨v, hv⟩⟩
    cases hv
    rfl
  right_inv _ := rfl

instance bundleTotalTopologicalSpace : TopologicalSpace (Bundle.TotalSpace Gauge Fiber) :=
  TopologicalSpace.induced bundleTotalEquiv inferInstance

/-- This homeomorphism certifies that registering the dependent bundle preserves the original topology. -/
def bundleTotalHomeomorph : Bundle.TotalSpace Gauge Fiber ≃ₜ Total :=
  bundleTotalEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

@[simp] theorem hopf_bundleTotalHomeomorph (p : Bundle.TotalSpace Gauge Fiber) :
    hopf (bundleTotalHomeomorph p) = p.proj := p.snd.property

def bundleTrivialization (e : Bundle.Trivialization Gauge hopf) :
    Bundle.Trivialization Gauge (π Gauge Fiber) where
  toOpenPartialHomeomorph := (e.compHomeomorph bundleTotalHomeomorph).toOpenPartialHomeomorph
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := by
    rw [(e.compHomeomorph bundleTotalHomeomorph).source_eq]
    ext p
    change hopf (bundleTotalHomeomorph p) ∈ e.baseSet ↔ p.proj ∈ e.baseSet
    rw [hopf_bundleTotalHomeomorph]
  target_eq := (e.compHomeomorph bundleTotalHomeomorph).target_eq
  proj_toFun p hp :=
    ((e.compHomeomorph bundleTotalHomeomorph).proj_toFun p hp).trans p.snd.property

instance splitHopfFiberBundle : FiberBundle Gauge Fiber where
  totalSpaceMk_isInducing' b := by
    apply bundleTotalHomeomorph.isInducing.of_comp_iff.mp
    change IsInducing (@Subtype.val Total (fun v => hopf v = b))
    exact @IsInducing.subtypeVal Total _ {v : Total | hopf v = b}
  trivializationAtlas' := {e | e = bundleTrivialization northTrivialization ∨
    e = bundleTrivialization southTrivialization}
  trivializationAt' b := if northScalar b ≠ 0 then bundleTrivialization northTrivialization
    else bundleTrivialization southTrivialization
  mem_baseSet_trivializationAt' b := by
    split_ifs with hn
    · exact hn
    · exact (north_or_south_ne_zero b).resolve_left hn
  trivialization_mem_atlas' b := by
    split_ifs <;> simp

/-- Every actual Hopf fiber has the standard topology of the full real special linear group. -/
def fiberHomeomorphSL2 (b : Base) :
    Fiber b ≃ₜ Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  (FiberBundle.homeomorphAt Gauge Fiber b).trans unitaryHomeomorphSL2

/-- Both explicit rational sections prove surjectivity onto the full real base quadric. -/
theorem hopf_surjective : Function.Surjective hopf := by
  intro b
  rcases north_or_south_ne_zero b with hn | hs
  · exact ⟨northSection ⟨b, hn⟩, hopf_northSection ⟨b, hn⟩⟩
  · exact ⟨southSection ⟨b, hs⟩, hopf_southSection ⟨b, hs⟩⟩

/-- The split-quaternion Hopf base is not compact. Its scalar coordinate is
unbounded on the image of `hopf`, so this base cannot be a sphere carrier. -/
theorem base_not_compact : ¬ IsCompact (Set.univ : Set Base) := by
  intro hcompact
  have hbounded : BddAbove ((fun b : Base => b.val.1) '' (Set.univ : Set Base)) :=
    IsCompact.bddAbove_image hcompact
      ((continuous_fst.comp continuous_subtype_val).continuousOn)
  obtain ⟨C, hC⟩ := bddAbove_def.mp hbounded
  obtain ⟨v, hv⟩ := hopf_base_scalar_unbounded C
  have hmem : (hopf v).val.1 ∈
      (fun b : Base => b.val.1) '' (Set.univ : Set Base) :=
    ⟨hopf v, Set.mem_univ _, rfl⟩
  exact (not_lt_of_ge (hC _ hmem)) hv

theorem isOpenMap_hopf : IsOpenMap hopf :=
  (FiberBundle.isOpenMap_proj Gauge Fiber).comp bundleTotalHomeomorph.symm.isOpenMap

theorem isQuotientMap_hopf : IsQuotientMap hopf :=
  isOpenMap_hopf.isQuotientMap continuous_hopf hopf_surjective

/-- The quotient topology of equal Hopf fibers is exactly the base quadric topology. -/
def hopfQuotientHomeomorph : Quotient (Setoid.ker hopf) ≃ₜ Base :=
  Topology.IsQuotientMap.homeomorph
    (f := (⟨hopf, continuous_hopf⟩ : C(Total, Base))) isQuotientMap_hopf

theorem gaugeOrbit_iff_sameHopf (v w : Total) :
    MulAction.orbitRel Gaugeᵐᵒᵖ Total v w ↔ hopf v = hopf w := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu⟩
    change rightAction w (MulOpposite.unop u) = v at hu
    rw [← hu, hopf_rightAction]
  · intro h
    rcases (sameHopf_iff_existsUnique_gauge w v).mp h.symm with ⟨u, hu, _⟩
    exact ⟨MulOpposite.op u, hu⟩

/-- The topological quotient by the actual gauge orbits is homeomorphic to the real quadric. -/
def gaugeOrbitQuotientHomeomorph :
    Quotient (MulAction.orbitRel Gaugeᵐᵒᵖ Total) ≃ₜ Base :=
  (Homeomorph.Quotient.congrRight (r := MulAction.orbitRel Gaugeᵐᵒᵖ Total)
    (r' := Setoid.ker hopf) gaugeOrbit_iff_sameHopf).trans hopfQuotientHomeomorph

@[fun_prop]
theorem continuous_totalSwap : Continuous totalSwap :=
  (continuous_swap.comp continuous_subtype_val).subtype_mk _

@[fun_prop]
theorem continuous_baseSwap : Continuous baseSwap := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.fst.neg.prodMk continuous_subtype_val.snd.star

def totalSwapHomeomorph : Total ≃ₜ Total where
  toFun := totalSwap
  invFun := totalSwap
  left_inv := totalSwap_involutive
  right_inv := totalSwap_involutive
  continuous_toFun := continuous_totalSwap
  continuous_invFun := continuous_totalSwap

def baseSwapHomeomorph : Base ≃ₜ Base where
  toFun := baseSwap
  invFun := baseSwap
  left_inv := baseSwap_involutive
  right_inv := baseSwap_involutive
  continuous_toFun := continuous_baseSwap
  continuous_invFun := continuous_baseSwap

end InfoGeometry.Projective.SplitQuaternionHopf
