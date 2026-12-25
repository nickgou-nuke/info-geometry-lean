/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Tactic
import InfoGeometry.PureMath.FilteredColimitProjectiveLimit
import InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
import InfoGeometry.Canonical.StoneBridgeMathlib
import InfoGeometry.Canonical.StoneCantorMathlib
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit

set_option autoImplicit false

/-!
# Stone Duality and Pontryagin Character Duality for Colimit/Limit Systems

This module develops pure-mathematics Stone and Pontryagin duality bridges connecting filtered
inductive colimits (`varinjlim`) and cofiltered projective limits (`varprojlim`):

1. **Stone Duality (`varinjlim` Cylinder/Boolean Algebras ↔ `varprojlim` Profinite Spaces)**:
   * Finite-depth clopen Boolean algebra evaluation (`BooleanPointHom` / `BooleanUltrafilter` from
     `StoneBridgeMathlib`) induced by points of `CantorSpace B` and `CantorBoundary`, with finite
     ultrafilter atom recovery, stage compatibility, and point separation.
   * Locally constant algebras on `limit (prefixDiagramB B)`, `limit prefixDiagram`, and
     `CantorSpace B` identified with `DiagDirectLimitB B` via `directLimitLocallyConstantEquiv`.
   * Clopen fibers `ZHat.proj M ⁻¹' S` and finite-stage factorization of every
     `LocallyConstant ZHat R` map, yielding an explicit ring isomorphism from the `DivIndex`
     direct limit of stage functions `ZMod M.val → ℂ` onto `LocallyConstant ZHat ℂ`.

2. **Pontryagin Character Duality (`Hom(varinjlim A_i, T) ≃ varprojlim Hom(A_i, T)`)**:
   * Universal contravariance `directLimitAddHomEquivProjChar` for arbitrary directed systems
     `(A, f)` into any `AddCommGroup T`, specialized to `T = Additive Circle` (`AddChar` into
     `Circle`) and `T = AddCircle (1 : ℝ)`.
   * Exact Prüfer–`2`-adic pairing `pruferPadic2Pairing : Prufer2Colimit → PadicInt 2 → Circle`,
     proving stage compatibility, additivity/character homomorphisms in both slots, and both
     left and right non-degeneracy.
   * Exact `(ℚ / ℤ) × ZHat → Circle` pairing (`ratZHatPairingRaw`, `ratModIntZHatPairing`,
     matched to `DivModColimit` via `divModColimitEquivRatModInt`), proving additivity in both
     slots and left/right non-degeneracy.
   * Finite CRT character factorization `crtAddCharMulEquiv` between
     `AddChar (ZMod (∏ j, m j)) Circle` and `∀ j, AddChar (ZMod (m j)) Circle` via
     `crtPeirceIdemp` and `crtRingEquiv`.
-/

noncomputable section

namespace InfoGeometry.PureMath.StonePontryaginDuality

open scoped BigOperators Real
open CategoryTheory CategoryTheory.Limits
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.Canonical.StoneBridgeMathlib
open InfoGeometry.Canonical.StoneCantorMathlib
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit

/-! ## 1. Stone Duality for Cantor Spaces, Direct Limits, and `ZHat` -/

section StoneDualitySection

/-- Evaluation of a finite-depth `Bool`-valued cylinder algebra element at a finite word `w`. -/
def evalAtWord (B n : ℕ) (w : CantorWord B n) :
    BooleanUltrafilter.BooleanPointHom (CantorWord B n → Bool) :=
  BoundedLatticeHom.mk
    (LatticeHom.mk
      (SupHom.mk (fun f => f w) (fun _ _ => rfl))
      (fun _ _ => rfl))
    rfl rfl

@[simp]
theorem eval_at_word_apply (B n : ℕ) (w : CantorWord B n) (f : CantorWord B n → Bool) :
    evalAtWord B n w f = f w := rfl

/-- Pointwise evaluation at `x : CantorSpace B` on depth-`n` Boolean cylinder functions. -/
def cantorPrefixPointHom (B n : ℕ) (x : CantorSpace B) :
    BooleanUltrafilter.BooleanPointHom (CantorWord B n → Bool) :=
  evalAtWord B n (cantorPrefix B n x)

@[simp]
theorem cantor_prefix_point_hom_apply (B n : ℕ) (x : CantorSpace B)
    (f : CantorWord B n → Bool) :
    cantorPrefixPointHom B n x f = f (cantorPrefix B n x) := rfl

/-- Stone ultrafilter induced by evaluating depth-`n` Boolean functions at `x : CantorSpace B`. -/
def cantorPrefixUltrafilter (B n : ℕ) (x : CantorSpace B) :
    BooleanUltrafilter (CantorWord B n → Bool) :=
  BooleanUltrafilter.ofBooleanPointHom (cantorPrefixPointHom B n x)

@[simp]
theorem mem_cantor_prefix_ultrafilter_iff (B n : ℕ) (x : CantorSpace B)
    (f : CantorWord B n → Bool) :
    f ∈ (cantorPrefixUltrafilter B n x).carrier ↔ f (cantorPrefix B n x) = true :=
  Iff.rfl

/-- Pullback of a depth-`n` Boolean cylinder function along `initWord` to depth `n + 1`. -/
def boolCylinderEmbedSucc (B n : ℕ) :
    BoundedLatticeHom (CantorWord B n → Bool) (CantorWord B (n + 1) → Bool) :=
  BoundedLatticeHom.mk
    (LatticeHom.mk
      (SupHom.mk (fun f w => f (initWord w)) (fun _ _ => rfl))
      (fun _ _ => rfl))
    rfl rfl

theorem cantor_prefix_point_hom_succ_compat (B n : ℕ) (x : CantorSpace B)
    (f : CantorWord B n → Bool) :
    cantorPrefixPointHom B (n + 1) x (boolCylinderEmbedSucc B n f) =
      cantorPrefixPointHom B n x f := by
  rw [cantor_prefix_point_hom_apply]
  dsimp only [boolCylinderEmbedSucc, BoundedLatticeHom.coe_mk, LatticeHom.coe_mk, SupHom.coe_mk]
  rw [cantorPrefix_succ_eq_appendDigit, initWord_appendDigit]
  rfl

/-- Atomic indicator of a finite word `w : CantorWord B n` in `CantorWord B n → Bool`. -/
def wordAtomIndicator (B n : ℕ) (w : CantorWord B n) : CantorWord B n → Bool :=
  fun v => decide (v = w)

@[simp]
theorem word_atom_indicator_self (B n : ℕ) (w : CantorWord B n) :
    wordAtomIndicator B n w w = true := by
  simp [wordAtomIndicator]

theorem word_atom_indicator_ne (B n : ℕ) {w v : CantorWord B n} (h : v ≠ w) :
    wordAtomIndicator B n w v = false := by
  simp [wordAtomIndicator, h]

theorem word_atom_indicator_inf_ne (B n : ℕ) {w v : CantorWord B n} (h : w ≠ v) :
    wordAtomIndicator B n w ⊓ wordAtomIndicator B n v = ⊥ := by
  ext u
  by_cases huw : u = w
  · subst huw
    simp [wordAtomIndicator, h]
  · simp [wordAtomIndicator, huw]

theorem finset_sup_word_atom_indicator (B n : ℕ) :
    (Finset.univ : Finset (CantorWord B n)).sup (wordAtomIndicator B n) = ⊤ := by
  ext u
  have hmem : wordAtomIndicator B n u ≤
      (Finset.univ : Finset (CantorWord B n)).sup (wordAtomIndicator B n) :=
    Finset.le_sup (f := wordAtomIndicator B n) (Finset.mem_univ u)
  have hu : wordAtomIndicator B n u u ≤
      ((Finset.univ : Finset (CantorWord B n)).sup (wordAtomIndicator B n)) u :=
    hmem u
  rw [word_atom_indicator_self] at hu
  exact Bool.eq_true_of_true_le hu

private theorem finset_sup_mem_ultrafilter {α β : Type*} [BooleanAlgebra α]
    (U : BooleanUltrafilter α) (s : Finset β) (g : β → α) :
    s.sup g ∈ U.carrier → ∃ b ∈ s, g b ∈ U.carrier := by
  classical
  induction s using Finset.induction with
  | empty =>
      intro hbot
      simp only [Finset.sup_empty] at hbot
      exact False.elim (U.bot_not_mem hbot)
  | @insert a s has ih =>
      intro hsup
      rw [Finset.sup_insert] at hsup
      rcases (U.sup_mem_iff (g a) (s.sup g)).mp hsup with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, ha⟩
      · obtain ⟨b, hb, hgb⟩ := ih hs
        exact ⟨b, Finset.mem_insert_of_mem hb, hgb⟩

/-- Finite Stone duality: every ultrafilter on `CantorWord B n → Bool` is principal at a unique
finite word `w : CantorWord B n`. -/
theorem boolean_ultrafilter_exists_unique_word (B n : ℕ)
    (U : BooleanUltrafilter (CantorWord B n → Bool)) :
    ∃! w : CantorWord B n, U = BooleanUltrafilter.ofBooleanPointHom (evalAtWord B n w) := by
  have htop : (Finset.univ : Finset (CantorWord B n)).sup (wordAtomIndicator B n) ∈ U.carrier := by
    rw [finset_sup_word_atom_indicator]
    exact U.top_mem
  obtain ⟨w, _, hw⟩ := finset_sup_mem_ultrafilter U Finset.univ (wordAtomIndicator B n) htop
  refine ⟨w, ?_, ?_⟩
  · ext f
    change f ∈ U.carrier ↔ f w = true
    constructor
    · intro hf
      by_contra hf_false
      have hfc_true : fᶜ w = true := by
        cases hfw : f w
        · rw [Pi.compl_apply, hfw]
          rfl
        · exact False.elim (hf_false hfw)
      have hle : wordAtomIndicator B n w ≤ fᶜ := by
        intro u hu
        by_cases huw : u = w
        · subst huw
          simpa using hfc_true
        · have h0 : wordAtomIndicator B n w u = false := word_atom_indicator_ne B n huw
          simp [h0] at hu
      have hfc_mem : fᶜ ∈ U.carrier := U.upward hw hle
      exact U.compl_not_mem_of_mem hf hfc_mem
    · intro hfw
      have hle : wordAtomIndicator B n w ≤ f := by
        intro u hu
        by_cases huw : u = w
        · subst huw
          simpa using hfw
        · have h0 : wordAtomIndicator B n w u = false := word_atom_indicator_ne B n huw
          simp [h0] at hu
      exact U.upward hw hle
  · intro v hv
    have hv_mem : wordAtomIndicator B n v ∈ U.carrier := by
      rw [hv]
      change wordAtomIndicator B n v v = true
      exact word_atom_indicator_self B n v
    by_contra hne
    have hbot : (⊥ : CantorWord B n → Bool) ∈ U.carrier := by
      rw [← word_atom_indicator_inf_ne B n (Ne.symm hne)]
      exact U.inf_mem hw hv_mem
    exact U.bot_not_mem hbot

/-- Pointwise evaluation separates distinct points in `CantorSpace B` via finite Boolean
cylinder algebras and `BooleanPointHom` / `BooleanUltrafilter`. -/
theorem cantor_point_hom_separates {B : ℕ} {x y : CantorSpace B} (hxy : x ≠ y) :
    ∃ (n : ℕ) (f : CantorWord B n → Bool),
      cantorPrefixPointHom B n x f = true ∧
      cantorPrefixPointHom B n y f = false ∧
      cantorPrefixPointHom B n x ≠ cantorPrefixPointHom B n y ∧
      cantorPrefixUltrafilter B n x ≠ cantorPrefixUltrafilter B n y := by
  have hne : ∃ k : ℕ, x k ≠ y k := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨k, hk⟩ := hne
  let n : ℕ := k + 1
  let f : CantorWord B n → Bool := wordAtomIndicator B n (cantorPrefix B n x)
  have hpx_ne_py : cantorPrefix B n x ≠ cantorPrefix B n y := by
    intro hpref
    have hk' := congrFun hpref ⟨k, Nat.lt_succ_self k⟩
    exact hk hk'
  have hx : cantorPrefixPointHom B n x f = true := word_atom_indicator_self B n (cantorPrefix B n x)
  have hy : cantorPrefixPointHom B n y f = false :=
    word_atom_indicator_ne B n (Ne.symm hpx_ne_py)
  have hhom : cantorPrefixPointHom B n x ≠ cantorPrefixPointHom B n y := by
    intro heq
    have hf_eq := congrArg (fun φ => φ f) heq
    rw [hx, hy] at hf_eq
    exact Bool.noConfusion hf_eq
  have hult : cantorPrefixUltrafilter B n x ≠ cantorPrefixUltrafilter B n y := by
    intro heq
    have hmem : f ∈ (cantorPrefixUltrafilter B n y).carrier := by
      rw [← heq, mem_cantor_prefix_ultrafilter_iff]
      exact hx
    change f (cantorPrefix B n y) = true at hmem
    have hy' : f (cantorPrefix B n y) = false := hy
    rw [hy'] at hmem
    exact Bool.noConfusion hmem
  exact ⟨n, f, hx, hy, hhom, hult⟩

/-- Pointwise evaluation on `CantorBoundary` via `BitWord n → Bool`. -/
def cantorBoundaryPointHom (n : ℕ) (x : CantorBoundary) :
    BooleanUltrafilter.BooleanPointHom (BitWord n → Bool) :=
  BoundedLatticeHom.mk
    (LatticeHom.mk
      (SupHom.mk (fun f => f (boundaryPrefix n x)) (fun _ _ => rfl))
      (fun _ _ => rfl))
    rfl rfl

theorem cantor_boundary_point_hom_cylinder_iff (n : ℕ) (w : BitWord n) (x : CantorBoundary) :
    cantorBoundaryPointHom n x (fun v => decide (v = w)) = true ↔
      prefixCylinder n w ∈ (pure x : Ultrafilter CantorBoundary) := by
  rw [principalUltrafilter_prefixCylinder_eval]
  change decide (boundaryPrefix n x = w) = true ↔ boundaryPrefix n x = w
  simp

theorem cantor_boundary_point_hom_separates {x y : CantorBoundary} (hxy : x ≠ y) :
    ∃ (n : ℕ) (w : BitWord n),
      cantorBoundaryPointHom n x (fun v => decide (v = w)) = true ∧
      cantorBoundaryPointHom n y (fun v => decide (v = w)) = false := by
  have hne : ∃ k : ℕ, x k ≠ y k := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  obtain ⟨k, hk⟩ := hne
  refine ⟨k + 1, boundaryPrefix (k + 1) x, ?_, ?_⟩
  · change decide (boundaryPrefix (k + 1) x = boundaryPrefix (k + 1) x) = true
    exact decide_eq_true rfl
  · change decide (boundaryPrefix (k + 1) y = boundaryPrefix (k + 1) x) = false
    rw [decide_eq_false_iff_not]
    intro hpref
    have hk' := congrFun hpref ⟨k, Nat.lt_succ_self k⟩
    exact hk hk'.symm

/-- Re-exported Stone duality ring isomorphism
`DiagDirectLimitB B ≃+* LocallyConstant (↑(limit (prefixDiagramB B))) ℂ`. -/
def cantorDirectLimitEquivLocallyConstant (B : ℕ) [NeZero B] :
    DiagDirectLimitB B ≃+* LocallyConstant (↑(limit (prefixDiagramB B))) ℂ :=
  directLimitLocallyConstantEquiv B

/-- Pullback ring equivalence on `LocallyConstant` along a homeomorphism `X ≃ₜ Y`. -/
def locallyConstantCongrLeft {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CommRing R] (h : X ≃ₜ Y) : LocallyConstant Y R ≃+* LocallyConstant X R where
  toFun g := LocallyConstant.comap ⟨h, h.continuous⟩ g
  invFun f := LocallyConstant.comap ⟨h.symm, h.symm.continuous⟩ f
  left_inv g := by
    ext y
    exact congrArg g (h.apply_symm_apply y)
  right_inv f := by
    ext x
    exact congrArg f (h.symm_apply_apply x)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Ring equivalence identifying `DiagDirectLimitB B` with `LocallyConstant (CantorSpace B) ℂ`. -/
def diagDirectLimitEquivCantorLocallyConstant (B : ℕ) [NeZero B] :
    DiagDirectLimitB B ≃+* LocallyConstant (CantorSpace B) ℂ :=
  (directLimitLocallyConstantEquiv B).trans
    (locallyConstantCongrLeft (TopCat.homeoOfIso (prefixBoundaryLimitIsoB B)))

/-- Ring equivalence identifying `DiagDirectLimitB 2` with
`LocallyConstant (↑(limit prefixDiagram)) ℂ` via `prefixLimitBase2Iso`. -/
def base2DirectLimitEquivLocallyConstantLimit :
    DiagDirectLimitB 2 ≃+* LocallyConstant (↑(limit prefixDiagram)) ℂ :=
  (directLimitLocallyConstantEquiv 2).trans
    (locallyConstantCongrLeft (TopCat.homeoOfIso prefixLimitBase2Iso))

/-- Pullback of a finite-stage function `f : ZMod M → R` to `LocallyConstant ZHat R`. -/
def zHatLocallyConstantOfStage {R : Type*} (M : ℕ+) (f : ZMod M → R) :
    LocallyConstant ZHat R where
  toFun z := f (ZHat.proj M z)
  isLocallyConstant := (IsLocallyConstant.of_discrete f).comp_continuous (ZHat.continuous_proj M)

@[simp]
theorem zhat_locally_constant_of_stage_apply {R : Type*} (M : ℕ+) (f : ZMod M → R) (z : ZHat) :
    zHatLocallyConstantOfStage M f z = f (ZHat.proj M z) := rfl

theorem zhat_locally_constant_of_stage_compat {R : Type*} {M N : ℕ+}
    (h : (M : ℕ) ∣ (N : ℕ)) (f : ZMod M → R) :
    zHatLocallyConstantOfStage N (fun x => f (ZMod.castHom h (ZMod M) x)) =
      zHatLocallyConstantOfStage M f := by
  ext z
  simp only [zhat_locally_constant_of_stage_apply]
  rw [ZHat.proj_compat h z]

/-- Indicator of a clopen `ZHat` preimage `ZHat.proj M ⁻¹' S` as a `LocallyConstant ZHat ℂ`. -/
def zHatClopenIndicator (M : ℕ+) (S : Set (ZMod M)) : LocallyConstant ZHat ℂ :=
  letI : DecidablePred (· ∈ S) := Classical.decPred _
  zHatLocallyConstantOfStage M (fun x => if x ∈ S then 1 else 0)

theorem zhat_clopen_indicator_apply (M : ℕ+) (S : Set (ZMod M)) (z : ZHat) :
    zHatClopenIndicator M S z =
      @ite ℂ (z ∈ ZHat.proj M ⁻¹' S) (Classical.propDecidable _) 1 0 := by
  unfold zHatClopenIndicator
  rw [zhat_locally_constant_of_stage_apply]
  by_cases hz : ZHat.proj M z ∈ S
  · have hz' : z ∈ ZHat.proj M ⁻¹' S := hz
    simp only [ZHat.proj_apply] at hz
    simp [hz, hz']
  · have hz' : z ∉ ZHat.proj M ⁻¹' S := hz
    simp only [ZHat.proj_apply] at hz
    simp [hz, hz']

theorem zhat_clopen_indicator_eq_one_iff (M : ℕ+) (S : Set (ZMod M)) (z : ZHat) :
    zHatClopenIndicator M S z = 1 ↔ z ∈ ZHat.proj M ⁻¹' S := by
  rw [zhat_clopen_indicator_apply]
  by_cases hz : z ∈ ZHat.proj M ⁻¹' S <;> simp [hz]

/-- Every locally constant function on `ZHat` factors through `ZHat.proj M` for some `M : ℕ+`. -/
theorem zhat_locally_constant_factors_through_stage {R : Type*} (g : LocallyConstant ZHat R) :
    ∃ (M : ℕ+) (f : ZMod M → R), g = zHatLocallyConstantOfStage M f := by
  have hcoord : ∀ z : ZHat, ∃ F : Finset ℕ+,
      ∀ y : ZHat, (∀ i ∈ F, ZHat.proj i y = ZHat.proj i z) → g y = g z := by
    intro z
    have hopen : IsOpen (g ⁻¹' {g z}) := g.isLocallyConstant.isOpen_fiber (g z)
    change @IsOpen { f : ∀ M : ℕ+, ZMod M //
      ∀ {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)), ZMod.castHom h (ZMod M) (f N) = f M }
      instTopologicalSpaceSubtype (g ⁻¹' {g z}) at hopen
    rw [isOpen_induced_iff] at hopen
    obtain ⟨U, hU_open, hU_eq⟩ := hopen
    have hzU : z.1 ∈ U := by
      have hz_pre : z ∈ Subtype.val ⁻¹' U := by
        rw [hU_eq]
        rfl
      exact hz_pre
    rw [isOpen_pi_iff] at hU_open
    obtain ⟨F, V, hV, hFV⟩ := hU_open z.1 hzU
    refine ⟨F, fun y hy => ?_⟩
    have hyU : y.1 ∈ U := by
      apply hFV
      intro i hiF
      change y.1 i ∈ V i
      rw [show y.1 i = z.1 i from hy i hiF]
      exact (hV i hiF).2
    change y ∈ g ⁻¹' {g z}
    exact (Set.ext_iff.mp hU_eq y).mp hyU
  choose F_of hF_of using hcoord
  let M_of : ZHat → ℕ+ := fun z => ⟨∏ i ∈ F_of z, (i : ℕ), Finset.prod_pos fun i _ => i.pos⟩
  have hM_const : ∀ z y : ZHat, ZHat.proj (M_of z) y = ZHat.proj (M_of z) z → g y = g z := by
    intro z y hy
    apply hF_of z y
    intro i hiF
    have hdvd : (i : ℕ) ∣ (M_of z : ℕ) :=
      Finset.dvd_prod_of_mem (fun j : ℕ+ => (j : ℕ)) hiF
    calc
      ZHat.proj i y = ZMod.castHom hdvd (ZMod i) (ZHat.proj (M_of z) y) :=
        (ZHat.proj_compat hdvd y).symm
      _ = ZMod.castHom hdvd (ZMod i) (ZHat.proj (M_of z) z) := by rw [hy]
      _ = ZHat.proj i z := ZHat.proj_compat hdvd z
  have hcover : (Set.univ : Set ZHat) ⊆
      ⋃ z : ZHat, ZHat.proj (M_of z) ⁻¹' {ZHat.proj (M_of z) z} := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, rfl⟩
  have hopen_cov : ∀ z : ZHat, IsOpen (ZHat.proj (M_of z) ⁻¹' {ZHat.proj (M_of z) z}) :=
    fun z => (ZHat.isClopen_proj_fiber (M_of z) (ZHat.proj (M_of z) z)).isOpen
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z : ZHat => ZHat.proj (M_of z) ⁻¹' {ZHat.proj (M_of z) z}) hopen_cov hcover
  let M : ℕ+ := ⟨∏ z ∈ s, (M_of z : ℕ), Finset.prod_pos fun z _ => (M_of z).pos⟩
  have hM_eq : ∀ y₁ y₂ : ZHat, ZHat.proj M y₁ = ZHat.proj M y₂ → g y₁ = g y₂ := by
    intro y₁ y₂ hproj
    have hy₁_mem : y₁ ∈ ⋃ z ∈ s, ZHat.proj (M_of z) ⁻¹' {ZHat.proj (M_of z) z} :=
      hs (Set.mem_univ y₁)
    simp only [Set.mem_iUnion, exists_prop, Set.mem_preimage, Set.mem_singleton_iff] at hy₁_mem
    obtain ⟨z, hzs, hzy₁⟩ := hy₁_mem
    have hdvd : (M_of z : ℕ) ∣ (M : ℕ) :=
      Finset.dvd_prod_of_mem (fun w : ZHat => (M_of w : ℕ)) hzs
    have hzy₂ : ZHat.proj (M_of z) y₂ = ZHat.proj (M_of z) z := by
      calc
        ZHat.proj (M_of z) y₂
            = ZMod.castHom hdvd (ZMod (M_of z)) (ZHat.proj M y₂) :=
              (ZHat.proj_compat hdvd y₂).symm
        _ = ZMod.castHom hdvd (ZMod (M_of z)) (ZHat.proj M y₁) := by rw [hproj]
        _ = ZHat.proj (M_of z) y₁ := ZHat.proj_compat hdvd y₁
        _ = ZHat.proj (M_of z) z := hzy₁
    exact (hM_const z y₁ hzy₁).trans (hM_const z y₂ hzy₂).symm
  let f : ZMod M → R := fun a => g (Classical.choose (ZHat.proj_surjective M a))
  refine ⟨M, f, ?_⟩
  ext y
  change g y = g (Classical.choose (ZHat.proj_surjective M (ZHat.proj M y)))
  exact hM_eq y _ (Classical.choose_spec (ZHat.proj_surjective M (ZHat.proj M y))).symm

/-- Transition ring homomorphism `(ZMod N.val → ℂ) →+* (ZMod M.val → ℂ)` for `N ∣ M`. -/
def zHatStageFunTrans {N M : DivIndex} (h : N ≤ M) :
    (ZMod (N.val : ℕ) → ℂ) →+* (ZMod (M.val : ℕ) → ℂ) where
  toFun f x := f (ZMod.castHom (div_index_le_iff.mp h) (ZMod (N.val : ℕ)) x)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance zHatStageFun_directedSystem :
    DirectedSystem (fun N : DivIndex => ZMod (N.val : ℕ) → ℂ)
      (fun _ _ h => zHatStageFunTrans h) where
  map_self N f := by
    ext x
    change f (ZMod.castHom (dvd_refl (N.val : ℕ)) (ZMod (N.val : ℕ)) x) = f x
    simp
  map_map K M N hNM hMK f := by
    ext x
    change f (ZMod.castHom (div_index_le_iff.mp hNM) (ZMod (N.val : ℕ))
      (ZMod.castHom (div_index_le_iff.mp hMK) (ZMod (M.val : ℕ)) x)) =
      f (ZMod.castHom (div_index_le_iff.mp (le_trans hNM hMK)) (ZMod (N.val : ℕ)) x)
    have hcomp := RingHom.congr_fun
      (ZMod.castHom_comp (div_index_le_iff.mp hNM) (div_index_le_iff.mp hMK)) x
    simp only [RingHom.comp_apply] at hcomp
    rw [hcomp]

/-- Direct limit `varinjlim_{N ∈ DivIndex} (ZMod N.val → ℂ)` of finitely factored functions. -/
abbrev ZHatStageDirectLimit : Type :=
  Ring.DirectLimit (fun N : DivIndex => ZMod (N.val : ℕ) → ℂ)
    (fun _ _ h => zHatStageFunTrans h)

/-- Canonical ring homomorphism `ZHatStageDirectLimit →+* LocallyConstant ZHat ℂ`. -/
def zHatStageDirectLimitToLocallyConstant :
    ZHatStageDirectLimit →+* LocallyConstant ZHat ℂ :=
  Ring.DirectLimit.lift (fun N : DivIndex => ZMod (N.val : ℕ) → ℂ)
    (fun _ _ h => zHatStageFunTrans h)
    (LocallyConstant ZHat ℂ)
    (fun N => { toFun := zHatLocallyConstantOfStage N.val
                map_one' := by ext z; rfl
                map_mul' := fun _ _ => by ext z; rfl
                map_zero' := by ext z; rfl
                map_add' := fun _ _ => by ext z; rfl })
    (fun N M h f => by
      ext z
      exact congrArg (fun g : LocallyConstant ZHat ℂ => g z)
        (zhat_locally_constant_of_stage_compat (div_index_le_iff.mp h) f))

/-- Stone duality isomorphism for `ZHat`:
`varinjlim_{N ∈ DivIndex} (ZMod N → ℂ) ≃+* LocallyConstant ZHat ℂ`. -/
def zHatStageDirectLimitEquivLocallyConstant :
    ZHatStageDirectLimit ≃+* LocallyConstant ZHat ℂ :=
  RingEquiv.ofBijective zHatStageDirectLimitToLocallyConstant
    ⟨Ring.DirectLimit.lift_injective
      (G := fun N : DivIndex => ZMod (N.val : ℕ) → ℂ)
      (f := fun _ _ h => zHatStageFunTrans h)
      (P := LocallyConstant ZHat ℂ)
      _ _ fun N => by
      intro f₁ f₂ hf
      ext a
      obtain ⟨z, hz⟩ := ZHat.proj_surjective N.val a
      have hzf := congrArg (fun g : LocallyConstant ZHat ℂ => g z) hf
      simpa [hz] using hzf,
     fun g => by
      obtain ⟨M, f, rfl⟩ := zhat_locally_constant_factors_through_stage g
      refine ⟨Ring.DirectLimit.of (fun N : DivIndex => ZMod (N.val : ℕ) → ℂ)
        (fun _ _ h => zHatStageFunTrans h) ⟨M⟩ f, ?_⟩
      exact Ring.DirectLimit.lift_of
        (G := fun N : DivIndex => ZMod (N.val : ℕ) → ℂ)
        (f := fun _ _ h => zHatStageFunTrans h)
        (P := LocallyConstant ZHat ℂ) _ _ ⟨M⟩ f⟩

end StoneDualitySection

/-! ## 2. Universal Pontryagin Character Contravariance -/

section UniversalCharacterContravariance

/-- Universal Pontryagin character contravariance:
`AddMonoidHom (DirectLimit A f) T` is canonically equivalent to compatible projective
families in `∏ i, (A i →+ T)`. -/
def directLimitAddHomEquivProjChar {I : Type*} [Preorder I] [DecidableEq I]
    (A : I → Type*) [∀ i, AddCommGroup (A i)]
    (f : ∀ i j, i ≤ j → A i →+ A j)
    (T : Type*) [AddCommGroup T] :
    (AddCommGroup.DirectLimit A f →+ T) ≃
      { χ : ∀ i, A i →+ T // ∀ i j (h : i ≤ j), (χ j).comp (f i j h) = χ i } where
  toFun Φ :=
    ⟨fun i => Φ.comp (AddCommGroup.DirectLimit.of A f i),
     fun i j h => by
       ext x
       simp [AddCommGroup.DirectLimit.of_f]⟩
  invFun χ :=
    AddCommGroup.DirectLimit.lift A f T χ.1 (fun i j h x => by
      have hcomp := DFunLike.congr_fun (χ.2 i j h) x
      exact hcomp)
  left_inv Φ := by
    apply AddCommGroup.DirectLimit.hom_ext
    intro i
    ext x
    simp
  right_inv χ := by
    ext i x
    simp

@[simp]
theorem direct_limit_add_hom_equiv_proj_char_apply {I : Type*} [Preorder I] [DecidableEq I]
    (A : I → Type*) [∀ i, AddCommGroup (A i)]
    (f : ∀ i j, i ≤ j → A i →+ A j)
    (T : Type*) [AddCommGroup T]
    (Φ : AddCommGroup.DirectLimit A f →+ T) (i : I) (x : A i) :
    (directLimitAddHomEquivProjChar A f T Φ).1 i x =
      Φ (AddCommGroup.DirectLimit.of A f i x) := rfl

@[simp]
theorem direct_limit_add_hom_equiv_proj_char_symm_of {I : Type*} [Preorder I] [DecidableEq I]
    (A : I → Type*) [∀ i, AddCommGroup (A i)]
    (f : ∀ i j, i ≤ j → A i →+ A j)
    (T : Type*) [AddCommGroup T]
    (χ : { χ : ∀ i, A i →+ T // ∀ i j (h : i ≤ j), (χ j).comp (f i j h) = χ i })
    (i : I) (x : A i) :
    (directLimitAddHomEquivProjChar A f T).symm χ (AddCommGroup.DirectLimit.of A f i x) =
      χ.1 i x :=
  AddCommGroup.DirectLimit.lift_of _ _ _ i x

/-- Specialization of universal character contravariance to `T = Additive Circle`. -/
def directLimitAddHomEquivProjCharAdditiveCircle {I : Type*} [Preorder I] [DecidableEq I]
    (A : I → Type*) [∀ i, AddCommGroup (A i)]
    (f : ∀ i j, i ≤ j → A i →+ A j) :
    (AddCommGroup.DirectLimit A f →+ Additive Circle) ≃
      { χ : ∀ i, A i →+ Additive Circle //
        ∀ i j (h : i ≤ j), (χ j).comp (f i j h) = χ i } :=
  directLimitAddHomEquivProjChar A f (Additive Circle)

/-- Universal character contravariance for `AddChar (AddCommGroup.DirectLimit A f) Circle`. -/
def directLimitAddCharEquivProjCircle {I : Type*} [Preorder I] [DecidableEq I]
    (A : I → Type*) [∀ i, AddCommGroup (A i)]
    (f : ∀ i j, i ≤ j → A i →+ A j) :
    AddChar (AddCommGroup.DirectLimit A f) Circle ≃
      { χ : ∀ i, AddChar (A i) Circle //
        ∀ i j (h : i ≤ j), (χ j).compAddMonoidHom (f i j h) = χ i } where
  toFun Φ :=
    ⟨fun i => Φ.compAddMonoidHom (AddCommGroup.DirectLimit.of A f i),
     fun i j h => by
       ext x
       simp [AddCommGroup.DirectLimit.of_f]⟩
  invFun χ :=
    AddChar.toAddMonoidHomEquiv.symm <|
      (directLimitAddHomEquivProjChar A f (Additive Circle)).symm
        ⟨fun i => (χ.1 i).toAddMonoidHom, fun i j h => by
          apply AddMonoidHom.ext
          intro x
          exact congrArg (fun ψ : AddChar (A i) Circle => Additive.ofMul (ψ x)) (χ.2 i j h)⟩
  left_inv Φ := by
    apply AddChar.toAddMonoidHomEquiv.injective
    apply AddCommGroup.DirectLimit.hom_ext
    intro i
    ext x
    simp
  right_inv χ := by
    ext i x
    simp

/-- Specialization of universal character contravariance to `T = AddCircle (1 : ℝ)`. -/
def directLimitAddHomEquivProjAddCircle {I : Type*} [Preorder I] [DecidableEq I]
    (A : I → Type*) [∀ i, AddCommGroup (A i)]
    (f : ∀ i j, i ≤ j → A i →+ A j) :
    (AddCommGroup.DirectLimit A f →+ AddCircle (1 : ℝ)) ≃
      { χ : ∀ i, A i →+ AddCircle (1 : ℝ) //
        ∀ i j (h : i ≤ j), (χ j).comp (f i j h) = χ i } :=
  directLimitAddHomEquivProjChar A f (AddCircle (1 : ℝ))

end UniversalCharacterContravariance

/-! ## 3. Exact Prüfer–`2`-Adic Pontryagin Pairing -/

section PruferPadic2PairingSection

private lemma zmod_toCircle_eq_exp_mul (N : ℕ) [NeZero N] (a b : ZMod N) :
    Circle.exp (2 * π * ((a.val * b.val : ℝ) / N)) = ZMod.toCircle (a * b) := by
  have hcast : a * b = ((a.val * b.val : ℕ) : ZMod N) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast]
  ext
  rw [Circle.coe_exp, ZMod.toCircle_natCast]
  congr 1
  push_cast
  ring

private lemma prufer_stage_exp_eq (n : ℕ) (a : ZMod (2 ^ n)) (z : PadicInt 2) :
    Circle.exp (2 * π * ((a.val * (PadicInt.toZModPow n z).val : ℝ) / (2 : ℝ) ^ n)) =
      ZMod.toCircle (a * PadicInt.toZModPow n z) := by
  simpa using zmod_toCircle_eq_exp_mul (2 ^ n) a (PadicInt.toZModPow n z)

/-- Stage-`n` Prüfer–`2`-adic pairing `ZMod (2 ^ n) →+ Additive Circle` for fixed
`z : PadicInt 2`. -/
def pruferPadic2StageChar (z : PadicInt 2) (n : ℕ) : ZMod (2 ^ n) →+ Additive Circle where
  toFun a := Additive.ofMul (Circle.exp (2 * π * ((a.val * (PadicInt.toZModPow n z).val : ℝ) /
    (2 : ℝ) ^ n)))
  map_zero' := by simp
  map_add' a b := by
    change Additive.ofMul (Circle.exp (2 * π *
        (((a + b).val * (PadicInt.toZModPow n z).val : ℝ) / (2 : ℝ) ^ n))) =
      Additive.ofMul (Circle.exp (2 * π *
        ((a.val * (PadicInt.toZModPow n z).val : ℝ) / (2 : ℝ) ^ n))) +
      Additive.ofMul (Circle.exp (2 * π *
        ((b.val * (PadicInt.toZModPow n z).val : ℝ) / (2 : ℝ) ^ n)))
    rw [prufer_stage_exp_eq, prufer_stage_exp_eq, prufer_stage_exp_eq,
      ← AddChar.toAddMonoidHom_apply, ← AddChar.toAddMonoidHom_apply,
      ← AddChar.toAddMonoidHom_apply, add_mul, map_add]

@[simp]
theorem prufer_padic2_stage_char_apply (z : PadicInt 2) (n : ℕ) (a : ZMod (2 ^ n)) :
    (pruferPadic2StageChar z n a).toMul =
      Circle.exp (2 * π * ((a.val * (PadicInt.toZModPow n z).val : ℝ) / 2 ^ n)) := rfl

theorem prufer_padic2_stage_char_compat (z : PadicInt 2) (m n : ℕ) (h : m ≤ n)
    (a : ZMod (2 ^ m)) :
    pruferPadic2StageChar z n (prufer2Trans h a) = pruferPadic2StageChar z m a := by
  apply Additive.toMul.injective
  simp only [prufer_padic2_stage_char_apply, prufer2_trans_apply]
  have hcast_eq : ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ m)) (PadicInt.toZModPow n z) =
      PadicInt.toZModPow m z := by
    rw [ZMod.castHom_apply]
    exact PadicInt.cast_toZModPow m n h z
  have hlt_a : a.val * 2 ^ (n - m) < 2 ^ n := by
    have ha : a.val < 2 ^ m := ZMod.val_lt a
    have hexp : m + (n - m) = n := Nat.add_sub_cancel' h
    calc
      a.val * 2 ^ (n - m) < 2 ^ m * 2 ^ (n - m) :=
        Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = 2 ^ (m + (n - m)) := (pow_add 2 m (n - m)).symm
      _ = 2 ^ n := by rw [hexp]
  have hval_a : ((a.val * 2 ^ (n - m) : ℕ) : ZMod (2 ^ n)).val = a.val * 2 ^ (n - m) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_a]
  rw [hval_a]
  have hmod_z : (2 ^ m : ℤ) ∣
      ((PadicInt.toZModPow n z).val : ℤ) - ((PadicInt.toZModPow m z).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ m)).mp ?_
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have h1 : (((PadicInt.toZModPow n z).val : ℕ) : ZMod (2 ^ m)) =
        ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ m)) (PadicInt.toZModPow n z) := by
      rw [← map_natCast (ZMod.castHom (Nat.pow_dvd_pow 2 h) (ZMod (2 ^ m))),
        ZMod.natCast_zmod_val]
    rw [h1, hcast_eq, ZMod.natCast_zmod_val, sub_self]
  rcases hmod_z with ⟨q, hq⟩
  have hpow_nat : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hpow_real : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m := by
    exact_mod_cast hpow_nat
  have hpow_pos_m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hpow_pos_nm : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
  have hq_real : ((PadicInt.toZModPow n z).val : ℝ) =
      ((PadicInt.toZModPow m z).val : ℝ) + (2 : ℝ) ^ m * (q : ℝ) := by
    have hq' := congrArg (Int.cast (R := ℝ)) hq
    push_cast at hq'
    linarith
  have harg : 2 * π * (((a.val * 2 ^ (n - m) : ℕ) : ℝ) *
      ((PadicInt.toZModPow n z).val : ℝ) / 2 ^ n) =
      2 * π * ((a.val * (PadicInt.toZModPow m z).val : ℝ) / 2 ^ m) +
        ((a.val : ℤ) * q : ℤ) * (2 * π) := by
    push_cast
    rw [hq_real, hpow_real]
    field_simp [hpow_pos_m, hpow_pos_nm]
  rw [harg, Circle.exp_add, Circle.exp_eq_one.mpr ⟨(a.val : ℤ) * q, rfl⟩, mul_one]

/-- Exact Prüfer–`2`-adic Pontryagin pairing `Prufer2Colimit → PadicInt 2 → Circle`. -/
def pruferPadic2Pairing (a : Prufer2Colimit) (z : PadicInt 2) : Circle :=
  ((AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
    (Additive Circle) (pruferPadic2StageChar z) (prufer_padic2_stage_char_compat z)) a).toMul

@[simp]
theorem prufer_padic2_pairing_of (n : ℕ) (a : ZMod (2 ^ n)) (z : PadicInt 2) :
    pruferPadic2Pairing
      (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n a) z =
      Circle.exp (2 * π * ((a.val * (PadicInt.toZModPow n z).val : ℝ) / 2 ^ n)) := by
  unfold pruferPadic2Pairing
  rw [AddCommGroup.DirectLimit.lift_of]
  rfl

theorem prufer_padic2_pairing_of_eq_to_circle (n : ℕ) (a : ZMod (2 ^ n)) (z : PadicInt 2) :
    pruferPadic2Pairing
      (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n a) z =
      ZMod.toCircle (a * PadicInt.toZModPow n z) := by
  rw [prufer_padic2_pairing_of]
  simpa using zmod_toCircle_eq_exp_mul (2 ^ n) a (PadicInt.toZModPow n z)

/-- Left character homomorphism `Prufer2Colimit →+ Additive Circle` /
`AddChar Prufer2Colimit Circle`. -/
def pruferPadic2LeftChar (z : PadicInt 2) : AddChar Prufer2Colimit Circle where
  toFun a := pruferPadic2Pairing a z
  map_zero_eq_one' := by
    change ((AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
      (Additive Circle) (pruferPadic2StageChar z)
      (prufer_padic2_stage_char_compat z)) 0).toMul = 1
    rw [map_zero]
    rfl
  map_add_eq_mul' a b := by
    change ((AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
      (Additive Circle) (pruferPadic2StageChar z) (prufer_padic2_stage_char_compat z))
      (a + b)).toMul = _
    rw [map_add]
    rfl

theorem prufer_padic2_pairing_add_left (a b : Prufer2Colimit) (z : PadicInt 2) :
    pruferPadic2Pairing (a + b) z = pruferPadic2Pairing a z * pruferPadic2Pairing b z :=
  (pruferPadic2LeftChar z).map_add_eq_mul a b

theorem prufer_padic2_pairing_zero_right (a : Prufer2Colimit) :
    pruferPadic2Pairing a 0 = 1 := by
  induction a using AddCommGroup.DirectLimit.induction_on with
  | ih n x =>
      rw [prufer_padic2_pairing_of_eq_to_circle, map_zero, mul_zero, AddChar.map_zero_eq_one]

theorem prufer_padic2_pairing_add_right (a : Prufer2Colimit) (z w : PadicInt 2) :
    pruferPadic2Pairing a (z + w) = pruferPadic2Pairing a z * pruferPadic2Pairing a w := by
  induction a using AddCommGroup.DirectLimit.induction_on with
  | ih n x =>
      rw [prufer_padic2_pairing_of_eq_to_circle, prufer_padic2_pairing_of_eq_to_circle,
        prufer_padic2_pairing_of_eq_to_circle, map_add, mul_add, AddChar.map_add_eq_mul]

/-- Right character homomorphism `AddChar (PadicInt 2) Circle` for fixed `a : Prufer2Colimit`. -/
def pruferPadic2RightChar (a : Prufer2Colimit) : AddChar (PadicInt 2) Circle where
  toFun z := pruferPadic2Pairing a z
  map_zero_eq_one' := prufer_padic2_pairing_zero_right a
  map_add_eq_mul' z w := prufer_padic2_pairing_add_right a z w

/-- Left non-degeneracy of the Prüfer–`2`-adic pairing: if `⟨a, z⟩ = 1` for all `z : ℤ_[2]`,
then `a = 0`. -/
theorem prufer_padic2_pairing_nondegenerate_left {a : Prufer2Colimit}
    (ha : ∀ z : PadicInt 2, pruferPadic2Pairing a z = 1) : a = 0 := by
  induction a using AddCommGroup.DirectLimit.induction_on with
  | ih n x =>
      have h1 := ha (1 : PadicInt 2)
      rw [prufer_padic2_pairing_of_eq_to_circle, map_one, mul_one] at h1
      have hx0 : x = 0 := by
        apply ZMod.injective_toCircle
        rw [h1, AddChar.map_zero_eq_one]
      subst hx0
      simp

/-- Right non-degeneracy of the Prüfer–`2`-adic pairing: if `⟨a, z⟩ = 1` for all
`a : Prufer2Colimit`, then `z = 0`. -/
theorem prufer_padic2_pairing_nondegenerate_right {z : PadicInt 2}
    (hz : ∀ a : Prufer2Colimit, pruferPadic2Pairing a z = 1) : z = 0 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have hn := hz (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h)
    n (1 : ZMod (2 ^ n)))
  rw [prufer_padic2_pairing_of_eq_to_circle, one_mul] at hn
  rw [map_zero]
  apply ZMod.injective_toCircle
  simp [hn]

end PruferPadic2PairingSection

/-! ## 4. Exact `(ℚ / ℤ) × ZHat → Circle` Pontryagin Pairing -/

section RatModIntZHatPairingSection

private lemma zmod_toCircle_eq_exp_int_mul (N : ℕ) [NeZero N] (k : ℤ) (b : ZMod N) :
    Circle.exp (2 * π * ((k * b.val : ℝ) / N)) = ZMod.toCircle ((k : ZMod N) * b) := by
  have hcast : (k : ZMod N) * b = ((k * (b.val : ℤ) : ℤ) : ZMod N) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast]
  ext
  rw [Circle.coe_exp, ZMod.toCircle_intCast]
  congr 1
  push_cast
  ring

/-- Raw rational–profinite pairing `ℚ → ZHat → Circle`. -/
def ratZHatPairingRaw (q : ℚ) (zHat : ZHat) : Circle :=
  Circle.exp (2 * π * ((q.num * (ZHat.proj ⟨q.den, q.pos⟩ zHat).val : ℝ) / q.den))

theorem rat_zhat_pairing_raw_eq_to_circle (q : ℚ) (zHat : ZHat) :
    let N : ℕ+ := ⟨q.den, q.pos⟩
    ratZHatPairingRaw q zHat = ZMod.toCircle ((q.num : ZMod N) * ZHat.proj N zHat) := by
  intro N
  have : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  simpa [ratZHatPairingRaw, N] using
    zmod_toCircle_eq_exp_int_mul N (q.num) (ZHat.proj N zHat)

theorem rat_zhat_pairing_raw_eq_stage_multiple (q : ℚ) (zHat : ZHat) (M : ℕ+)
    (hqM : q.den ∣ (M : ℕ)) :
    let d : ℕ := (M : ℕ) / q.den
    ratZHatPairingRaw q zHat =
      ZMod.toCircle (((q.num * (d : ℤ) : ℤ) : ZMod M) * ZHat.proj M zHat) := by
  intro d
  let N : ℕ+ := ⟨q.den, q.pos⟩
  have : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
  have : NeZero (M : ℕ) := ⟨M.pos.ne'⟩
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd M.pos hqM) q.pos
  have hM_mul : (M : ℕ) = q.den * d := (Nat.mul_div_cancel' hqM).symm
  have hmod : (q.den : ℤ) ∣
      ((ZHat.proj M zHat).val : ℤ) - ((ZHat.proj N zHat).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q.den).mp ?_
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have h1 : (((ZHat.proj M zHat).val : ℕ) : ZMod N) =
        ZMod.castHom hqM (ZMod N) (ZHat.proj M zHat) := by
      rw [← map_natCast (ZMod.castHom hqM (ZMod N)), ZMod.natCast_zmod_val]
    have hcompat : ZMod.castHom hqM (ZMod N) (ZHat.proj M zHat) = ZHat.proj N zHat :=
      ZHat.proj_compat hqM zHat
    change (((ZHat.proj M zHat).val : ℕ) : ZMod N) -
        (((ZHat.proj N zHat).val : ℕ) : ZMod N) = 0
    rw [h1, hcompat, ZMod.natCast_zmod_val, sub_self]
  rcases hmod with ⟨t, ht⟩
  have ht_real : ((ZHat.proj M zHat).val : ℝ) =
      ((ZHat.proj N zHat).val : ℝ) + (q.den : ℝ) * (t : ℝ) := by
    have ht' := congrArg (Int.cast (R := ℝ)) ht
    push_cast at ht'
    linarith
  have hM_real : (M : ℝ) = (q.den : ℝ) * (d : ℝ) := by
    exact_mod_cast hM_mul
  have hq_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  rw [← zmod_toCircle_eq_exp_int_mul (M : ℕ) (q.num * (d : ℤ)) (ZHat.proj M zHat)]
  unfold ratZHatPairingRaw
  have harg : 2 * π * (((q.num * (d : ℤ) : ℤ) * (ZHat.proj M zHat).val : ℝ) / (M : ℕ)) =
      2 * π * ((q.num * (ZHat.proj N zHat).val : ℝ) / q.den) +
        (q.num * t : ℤ) * (2 * π) := by
    push_cast
    rw [ht_real, hM_real]
    field_simp [hq_ne, hd_ne]
  rw [harg, Circle.exp_add, Circle.exp_eq_one.mpr ⟨q.num * t, rfl⟩, mul_one]

theorem rat_zhat_pairing_raw_add_int (q : ℚ) (k : ℤ) (zHat : ZHat) :
    ratZHatPairingRaw (q + (k : ℚ)) zHat = ratZHatPairingRaw q zHat := by
  let N : ℕ+ := ⟨q.den, q.pos⟩
  let q' := q + (k : ℚ)
  let N' : ℕ+ := ⟨q'.den, q'.pos⟩
  let M : ℕ+ := ⟨q.den * q'.den, mul_pos q.pos q'.pos⟩
  have : NeZero (M : ℕ) := ⟨M.pos.ne'⟩
  have hdvd1 : q.den ∣ (M : ℕ) := dvd_mul_right q.den q'.den
  have hdvd2 : q'.den ∣ (M : ℕ) := dvd_mul_left q'.den q.den
  rw [rat_zhat_pairing_raw_eq_stage_multiple q' zHat M hdvd2,
    rat_zhat_pairing_raw_eq_stage_multiple q zHat M hdvd1]
  have hrat : (q'.num : ℚ) / (q'.den : ℚ) = (q.num : ℚ) / (q.den : ℚ) + (k : ℚ) := by
    rw [Rat.num_div_den q', Rat.num_div_den q]
  have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hq'den_ne : (q'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q'.pos.ne'
  have hdiv1 : ((M : ℕ) / q.den : ℕ) = q'.den := Nat.mul_div_cancel_left q'.den q.pos
  have hdiv2 : ((M : ℕ) / q'.den : ℕ) = q.den := Nat.mul_div_cancel q.den q'.pos
  have hcross_rat :
      ((q'.num * (q.den : ℤ) : ℤ) : ℚ) =
        ((q.num * (q'.den : ℤ) + k * ((q.den * q'.den : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    field_simp [hqden_ne, hq'den_ne] at hrat
    linarith [hrat]
  have hcross : q'.num * (q.den : ℤ) = q.num * (q'.den : ℤ) + k * ((M : ℕ) : ℤ) := by
    exact_mod_cast hcross_rat
  have hmod_eq : ((q'.num * (((M : ℕ) / q'.den : ℕ) : ℤ) : ℤ) : ZMod M) =
      ((q.num * (((M : ℕ) / q.den : ℕ) : ℤ) : ℤ) : ZMod M) := by
    simp [hdiv1, hdiv2, hcross]
  rw [hmod_eq]

theorem rat_zhat_pairing_raw_add_left (q₁ q₂ : ℚ) (zHat : ZHat) :
    ratZHatPairingRaw (q₁ + q₂) zHat =
      ratZHatPairingRaw q₁ zHat * ratZHatPairingRaw q₂ zHat := by
  let q₃ := q₁ + q₂
  let M : ℕ+ := ⟨q₁.den * q₂.den * q₃.den, mul_pos (mul_pos q₁.pos q₂.pos) q₃.pos⟩
  have : NeZero (M : ℕ) := ⟨M.pos.ne'⟩
  have hdvd1 : q₁.den ∣ (M : ℕ) := dvd_trans (dvd_mul_right q₁.den q₂.den) (dvd_mul_right _ q₃.den)
  have hdvd2 : q₂.den ∣ (M : ℕ) := dvd_trans (dvd_mul_left q₂.den q₁.den) (dvd_mul_right _ q₃.den)
  have hdvd3 : q₃.den ∣ (M : ℕ) := dvd_mul_left q₃.den (q₁.den * q₂.den)
  rw [rat_zhat_pairing_raw_eq_stage_multiple q₃ zHat M hdvd3,
    rat_zhat_pairing_raw_eq_stage_multiple q₁ zHat M hdvd1,
    rat_zhat_pairing_raw_eq_stage_multiple q₂ zHat M hdvd2]
  have hrat : (q₃.num : ℚ) / (q₃.den : ℚ) =
      (q₁.num : ℚ) / (q₁.den : ℚ) + (q₂.num : ℚ) / (q₂.den : ℚ) := by
    rw [Rat.num_div_den q₃, Rat.num_div_den q₁, Rat.num_div_den q₂]
  have hq1_ne : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
  have hq2_ne : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₂.pos.ne'
  have hq3_ne : (q₃.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₃.pos.ne'
  have hmul1 : (q₁.den : ℤ) * (((M : ℕ) / q₁.den : ℕ) : ℤ) = (M : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd1
  have hmul2 : (q₂.den : ℤ) * (((M : ℕ) / q₂.den : ℕ) : ℤ) = (M : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd2
  have hmul3 : (q₃.den : ℤ) * (((M : ℕ) / q₃.den : ℕ) : ℤ) = (M : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd3
  have hrat_scaled :
      (q₃.num : ℚ) * (((M : ℕ) / q₃.den : ℕ) : ℚ) =
        (q₁.num : ℚ) * (((M : ℕ) / q₁.den : ℕ) : ℚ) +
          (q₂.num : ℚ) * (((M : ℕ) / q₂.den : ℕ) : ℚ) := by
    have hmul1q : (q₁.den : ℚ) * (((M : ℕ) / q₁.den : ℕ) : ℚ) = (M : ℚ) := by
      exact_mod_cast hmul1
    have hmul2q : (q₂.den : ℚ) * (((M : ℕ) / q₂.den : ℕ) : ℚ) = (M : ℚ) := by
      exact_mod_cast hmul2
    have hmul3q : (q₃.den : ℚ) * (((M : ℕ) / q₃.den : ℕ) : ℚ) = (M : ℚ) := by
      exact_mod_cast hmul3
    have hmulM := congrArg (fun x : ℚ => x * (M : ℚ)) hrat
    rw [add_mul] at hmulM
    have hs3 : (q₃.num : ℚ) / (q₃.den : ℚ) * (M : ℚ) =
        (q₃.num : ℚ) * (((M : ℕ) / q₃.den : ℕ) : ℚ) := by
      rw [← hmul3q]
      field_simp [hq3_ne]
    have hs1 : (q₁.num : ℚ) / (q₁.den : ℚ) * (M : ℚ) =
        (q₁.num : ℚ) * (((M : ℕ) / q₁.den : ℕ) : ℚ) := by
      rw [← hmul1q]
      field_simp [hq1_ne]
    have hs2 : (q₂.num : ℚ) / (q₂.den : ℚ) * (M : ℚ) =
        (q₂.num : ℚ) * (((M : ℕ) / q₂.den : ℕ) : ℚ) := by
      rw [← hmul2q]
      field_simp [hq2_ne]
    rw [hs3, hs1, hs2] at hmulM
    exact hmulM
  have hint_eq :
      q₃.num * (((M : ℕ) / q₃.den : ℕ) : ℤ) =
        q₁.num * (((M : ℕ) / q₁.den : ℕ) : ℤ) + q₂.num * (((M : ℕ) / q₂.den : ℕ) : ℤ) :=
    Int.cast_injective (α := ℚ) (by push_cast; exact hrat_scaled)
  rw [hint_eq, Int.cast_add, add_mul, AddChar.map_add_eq_mul]

/-- Raw pairing as an `AddChar ℚ Circle` for fixed `zHat : ZHat`. -/
def ratZHatRawChar (zHat : ZHat) : AddChar ℚ Circle where
  toFun q := ratZHatPairingRaw q zHat
  map_zero_eq_one' := by simp [ratZHatPairingRaw]
  map_add_eq_mul' q₁ q₂ := rat_zhat_pairing_raw_add_left q₁ q₂ zHat

/-- Exact Pontryagin pairing `(ℚ / ℤ) → ZHat → Circle`. -/
def ratModIntZHatPairing (q : RatModInt) (zHat : ZHat) : Circle :=
  (QuotientAddGroup.lift (Int.castAddHom ℚ).range (ratZHatRawChar zHat).toAddMonoidHom
    (fun r hr => by
      rcases hr with ⟨k, rfl⟩
      apply Additive.toMul.injective
      change ratZHatPairingRaw (k : ℚ) zHat = 1
      have h0 := rat_zhat_pairing_raw_add_int 0 k zHat
      rw [zero_add] at h0
      simpa [ratZHatPairingRaw] using h0) q).toMul

@[simp]
theorem rat_mod_int_zhat_pairing_mk (q : ℚ) (zHat : ZHat) :
    ratModIntZHatPairing (QuotientAddGroup.mk q) zHat = ratZHatPairingRaw q zHat := rfl

/-- Left character homomorphism `AddChar RatModInt Circle` for fixed `zHat : ZHat`. -/
def ratModIntZHatLeftChar (zHat : ZHat) : AddChar RatModInt Circle where
  toFun q := ratModIntZHatPairing q zHat
  map_zero_eq_one' := by
    rw [← QuotientAddGroup.mk_zero, rat_mod_int_zhat_pairing_mk]
    simp [ratZHatPairingRaw]
  map_add_eq_mul' q₁ q₂ := by
    induction q₁ using QuotientAddGroup.induction_on with
    | H r₁ =>
      induction q₂ using QuotientAddGroup.induction_on with
      | H r₂ =>
        rw [← QuotientAddGroup.mk_add, rat_mod_int_zhat_pairing_mk,
          rat_mod_int_zhat_pairing_mk, rat_mod_int_zhat_pairing_mk,
          rat_zhat_pairing_raw_add_left]

theorem rat_mod_int_zhat_pairing_add_left (q₁ q₂ : RatModInt) (zHat : ZHat) :
    ratModIntZHatPairing (q₁ + q₂) zHat =
      ratModIntZHatPairing q₁ zHat * ratModIntZHatPairing q₂ zHat :=
  (ratModIntZHatLeftChar zHat).map_add_eq_mul q₁ q₂

theorem rat_mod_int_zhat_pairing_zero_right (q : RatModInt) :
    ratModIntZHatPairing q 0 = 1 := by
  induction q using QuotientAddGroup.induction_on with
  | H r =>
      rw [rat_mod_int_zhat_pairing_mk, rat_zhat_pairing_raw_eq_to_circle, map_zero, mul_zero,
        AddChar.map_zero_eq_one]

theorem rat_mod_int_zhat_pairing_add_right (q : RatModInt) (z₁ z₂ : ZHat) :
    ratModIntZHatPairing q (z₁ + z₂) =
      ratModIntZHatPairing q z₁ * ratModIntZHatPairing q z₂ := by
  induction q using QuotientAddGroup.induction_on with
  | H r =>
      rw [rat_mod_int_zhat_pairing_mk, rat_mod_int_zhat_pairing_mk,
        rat_mod_int_zhat_pairing_mk, rat_zhat_pairing_raw_eq_to_circle,
        rat_zhat_pairing_raw_eq_to_circle, rat_zhat_pairing_raw_eq_to_circle,
        map_add, mul_add, AddChar.map_add_eq_mul]

/-- Right character homomorphism `AddChar ZHat Circle` for fixed `q : RatModInt`. -/
def ratModIntZHatRightChar (q : RatModInt) : AddChar ZHat Circle where
  toFun zHat := ratModIntZHatPairing q zHat
  map_zero_eq_one' := rat_mod_int_zhat_pairing_zero_right q
  map_add_eq_mul' z₁ z₂ := rat_mod_int_zhat_pairing_add_right q z₁ z₂

/-- Matching `ratModIntZHatPairing` to `DivModColimit` via `divModColimitEquivRatModInt`. -/
theorem rat_mod_int_zhat_pairing_div_mod_colimit_of (N : DivIndex) (x : ZMod (N.val : ℕ))
    (zHat : ZHat) :
    letI : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
    ratModIntZHatPairing
      (divModColimitEquivRatModInt
        (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x))
      zHat = ZMod.toCircle (x * ZHat.proj N.val zHat) := by
  let _ : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
  change ratModIntZHatPairing (divModColimitToRatModInt
    (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x)) zHat = _
  rw [div_mod_colimit_to_rat_mod_int_of, rat_mod_int_zhat_pairing_mk]
  let q : ℚ := (x.val : ℚ) / (N.val : ℚ)
  have hden : q.den ∣ (N.val : ℕ) := by
    have hcross : (q.num : ℚ) / (q.den : ℚ) = (x.val : ℚ) / (N.val : ℚ) := by
      rw [Rat.num_div_den q]
    have hq_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hN_ne_q : (N.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.val.pos.ne'
    have hmul : q.num * (N.val : ℤ) = (x.val : ℤ) * (q.den : ℤ) := by
      exact_mod_cast (by field_simp [hq_ne, hN_ne_q] at hcross; linarith [hcross] :
        (q.num : ℚ) * (N.val : ℚ) = (x.val : ℚ) * (q.den : ℚ))
    have hdvd_int : (q.den : ℤ) ∣ q.num * (N.val : ℤ) := ⟨x.val, hmul.trans (mul_comm _ _)⟩
    have hdvd_nat : q.den ∣ q.num.natAbs * (N.val : ℕ) := by
      have h1 := Int.natCast_dvd.mp hdvd_int
      simpa [Int.natAbs_mul] using h1
    exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  rw [rat_zhat_pairing_raw_eq_stage_multiple q zHat N.val hden]
  have hcross : q.num * (((N.val : ℕ) / q.den : ℕ) : ℤ) = (x.val : ℤ) := by
    have hq_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hN_ne_q : (N.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.val.pos.ne'
    have hdiv_q : (N.val : ℚ) = (q.den : ℚ) * (((N.val : ℕ) / q.den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hden).symm
    have hcross_q : (q.num : ℚ) / (q.den : ℚ) = (x.val : ℚ) / (N.val : ℚ) := by
      rw [Rat.num_div_den q]
    have hmul_q : (q.num : ℚ) * (((N.val : ℕ) / q.den : ℕ) : ℚ) = (x.val : ℚ) := by
      rw [hdiv_q] at hcross_q
      field_simp [hq_ne, hN_ne_q] at hcross_q
      exact hcross_q
    exact Int.cast_injective (α := ℚ) (by push_cast; exact hmul_q)
  rw [hcross, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Left non-degeneracy of `(ℚ / ℤ) × ZHat → Circle`:
if `ratModIntZHatPairing q zHat = 1` for all `zHat : ZHat`, then `q = 0`. -/
theorem rat_mod_int_zhat_pairing_nondegenerate_left {q : RatModInt}
    (hq : ∀ zHat : ZHat, ratModIntZHatPairing q zHat = 1) : q = 0 := by
  induction q using QuotientAddGroup.induction_on with
  | H r =>
      have h1 := hq (1 : ZHat)
      rw [rat_mod_int_zhat_pairing_mk, rat_zhat_pairing_raw_eq_to_circle] at h1
      let N : ℕ+ := ⟨r.den, r.pos⟩
      have : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
      have hproj1 : ZHat.proj N (1 : ZHat) = 1 := map_one (ZHat.proj N)
      rw [hproj1, mul_one] at h1
      have hr_zero : (r.num : ZMod N) = 0 := by
        apply ZMod.injective_toCircle
        rw [h1, AddChar.map_zero_eq_one]
      have hdvd_int : (r.den : ℤ) ∣ r.num :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd r.num N).mp hr_zero
      have hdvd_nat : r.den ∣ r.num.natAbs := Int.natCast_dvd.mp hdvd_int
      have hden1 : r.den = 1 := Nat.eq_one_of_dvd_one (r.reduced.symm.dvd_of_dvd_mul_left
        (by simpa using hdvd_nat))
      have hr_int : r = (r.num : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den r]
        rw [hden1, Nat.cast_one, div_one]
      rw [hr_int]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨r.num, rfl⟩

/-- Right non-degeneracy of `(ℚ / ℤ) × ZHat → Circle`:
if `ratModIntZHatPairing q zHat = 1` for all `q : RatModInt`, then `zHat = 0`. -/
theorem rat_mod_int_zhat_pairing_nondegenerate_right {zHat : ZHat}
    (hz : ∀ q : RatModInt, ratModIntZHatPairing q zHat = 1) : zHat = 0 := by
  ext M
  by_cases hM1 : (M : ℕ) = 1
  · have hM_eq : M = 1 := PNat.eq hM1
    subst hM_eq
    exact @Subsingleton.elim (ZMod 1) _ (ZHat.proj 1 zHat) 0
  · have : NeZero (M : ℕ) := ⟨M.pos.ne'⟩
    let r : ℚ := 1 / (M : ℚ)
    have hcross_q : (r.num : ℚ) / (r.den : ℚ) = 1 / (M : ℚ) := by
      rw [Rat.num_div_den r]
    have hr_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.pos.ne'
    have hcross_int : r.num * (M : ℤ) = (r.den : ℤ) := by
      exact_mod_cast (by field_simp [hr_ne, hM_ne] at hcross_q; linarith [hcross_q] :
        (r.num : ℚ) * (M : ℚ) = (r.den : ℚ))
    have hr_pos : 0 < r.num := by
      by_contra hle
      have hle0 : r.num * (M : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by exact_mod_cast M.pos.le)
      have hden_pos : (0 : ℤ) < (r.den : ℤ) := by exact_mod_cast r.pos
      linarith
    have hcross_nat : r.num.natAbs * (M : ℕ) = r.den := by
      have heq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hr_pos.le
      exact Int.ofNat.inj (by simpa [heq] using hcross_int)
    have hdvd_r : r.num.natAbs ∣ r.den := ⟨M, hcross_nat.symm⟩
    have hnum_abs : r.num.natAbs = 1 :=
      Nat.eq_one_of_dvd_one (r.reduced.dvd_of_dvd_mul_left (by simpa using hdvd_r))
    have hnum : r.num = 1 := by
      have heq : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hr_pos.le
      rw [← heq, hnum_abs, Nat.cast_one]
    have hden : r.den = (M : ℕ) := by
      simpa [hnum_abs] using hcross_nat.symm
    have hq := hz (QuotientAddGroup.mk r)
    rw [rat_mod_int_zhat_pairing_mk, rat_zhat_pairing_raw_eq_to_circle] at hq
    have hN_eq : (⟨r.den, r.pos⟩ : ℕ+) = M := PNat.eq hden
    have hq' : ZMod.toCircle ((r.num : ZMod M) * ZHat.proj M zHat) = 1 := by
      have hcast : ∀ (K : ℕ+) (hK : K = M) (a : ℤ),
          ZMod.toCircle ((a : ZMod K) * ZHat.proj K zHat) =
            ZMod.toCircle ((a : ZMod M) * ZHat.proj M zHat) := by
        intro K hK a
        subst hK
        rfl
      rw [← hcast ⟨r.den, r.pos⟩ hN_eq r.num]
      exact hq
    rw [hnum, Int.cast_one, one_mul] at hq'
    change ZHat.proj M zHat = ZHat.proj M 0
    rw [map_zero]
    apply ZMod.injective_toCircle
    rw [hq', AddChar.map_zero_eq_one]

end RatModIntZHatPairingSection

/-! ## 5. Finite CRT Character Factorization via `crtPeirceIdemp` -/

section FiniteCRTCharacterSection

/-- Additive channel inclusion `ZMod (m j) →+ ZMod (∏ k, m k)` via CRT Peirce idempotents. -/
def crtChannelIncl {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (j : Fin L) :
    ZMod (m j) →+ ZMod (∏ k : Fin L, m k) :=
  (crtRingEquiv m hm_pos hm_cop).symm.toAddMonoidHom.comp
    (AddMonoidHom.single (fun i => ZMod (m i)) j)

theorem crt_channel_incl_apply {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (j : Fin L) (x : ZMod (m j)) :
    crtChannelIncl m hm_pos hm_cop j x =
      (x.val : ZMod (∏ k : Fin L, m k)) * crtPeirceIdemp m j := by
  classical
  change (crtRingEquiv m hm_pos hm_cop).symm (Pi.single j x) = _
  rw [crtRingEquiv_symm_apply]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

theorem crt_channel_incl_cast_self {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (j : Fin L) (x : ZMod (m j)) :
    ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (ZMod (m j))
      (crtChannelIncl m hm_pos hm_cop j x) = x := by
  have : NeZero (m j) := ⟨(hm_pos j).ne'⟩
  rw [crt_channel_incl_apply, map_mul, map_natCast, crtPeirceIdemp_cast_self m hm_pos hm_cop j,
    mul_one, ZMod.natCast_zmod_val]

theorem crt_channel_incl_cast_ne {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) {i j : Fin L} (hij : i ≠ j)
    (x : ZMod (m j)) :
    ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))
      (crtChannelIncl m hm_pos hm_cop j x) = 0 := by
  rw [crt_channel_incl_apply, map_mul, crtPeirceIdemp_cast_ne m hm_pos hij, mul_zero]

theorem crt_peirce_add_decomp {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (x : ZMod (∏ k : Fin L, m k)) :
    ∑ j : Fin L, crtChannelIncl m hm_pos hm_cop j
      (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (ZMod (m j)) x) = x := by
  have h1 : ∀ j : Fin L, crtChannelIncl m hm_pos hm_cop j
      (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (ZMod (m j)) x) =
      (((crtRingEquiv m hm_pos hm_cop x) j).val : ZMod (∏ k : Fin L, m k)) *
        crtPeirceIdemp m j := by
    intro j
    rw [crt_channel_incl_apply]
    rfl
  simp_rw [h1]
  rw [← crtRingEquiv_symm_apply]
  exact (crtRingEquiv m hm_pos hm_cop).symm_apply_apply x

private lemma addChar_map_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (χ : AddChar A M) (s : Finset ι) (g : ι → A) :
    χ (∑ i ∈ s, g i) = ∏ i ∈ s, χ (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has, χ.map_add_eq_mul, ih]

/-- Finite CRT character factorization equivalence:
`AddChar (ZMod (∏ j, m j)) Circle ≃* ∀ j : Fin L, AddChar (ZMod (m j)) Circle`. -/
def crtAddCharMulEquiv {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    AddChar (ZMod (∏ j : Fin L, m j)) Circle ≃* ∀ j : Fin L, AddChar (ZMod (m j)) Circle where
  toFun χ j := χ.compAddMonoidHom (crtChannelIncl m hm_pos hm_cop j)
  invFun ψ :=
    { toFun := fun x => ∏ j : Fin L, ψ j
        (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (ZMod (m j)) x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by
        simp_rw [map_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib] }
  left_inv χ := by
    apply AddChar.ext
    intro x
    change (∏ j : Fin L, χ (crtChannelIncl m hm_pos hm_cop j
      (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (ZMod (m j)) x))) = χ x
    rw [← addChar_map_sum]
    exact congrArg χ (crt_peirce_add_decomp m hm_pos hm_cop x)
  right_inv ψ := by
    funext j
    apply AddChar.ext
    intro x
    change (∏ i : Fin L, ψ i (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
      (ZMod (m i)) (crtChannelIncl m hm_pos hm_cop j x))) = ψ j x
    rw [Finset.prod_eq_single j]
    · rw [crt_channel_incl_cast_self]
    · intro i _ hij
      rw [crt_channel_incl_cast_ne m hm_pos hm_cop hij, AddChar.map_zero_eq_one]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  map_mul' χ₁ χ₂ := by
    funext j
    apply AddChar.ext
    intro x
    rfl

/-- Type-level `Equiv` specialization of `crtAddCharMulEquiv`. -/
def crtAddCharEquiv {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    AddChar (ZMod (∏ j : Fin L, m j)) Circle ≃ ∀ j : Fin L, AddChar (ZMod (m j)) Circle :=
  (crtAddCharMulEquiv m hm_pos hm_cop).toEquiv

theorem crt_add_char_eq_prod_crt_peirce {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (χ : AddChar (ZMod (∏ j : Fin L, m j)) Circle)
    (x : ZMod (∏ j : Fin L, m j)) :
    χ x = ∏ j : Fin L, χ (((ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ j))
      (ZMod (m j)) x).val : ZMod (∏ k : Fin L, m k)) * crtPeirceIdemp m j) := by
  have h := congrArg (fun φ : AddChar (ZMod (∏ j : Fin L, m j)) Circle => φ x)
    ((crtAddCharMulEquiv m hm_pos hm_cop).left_inv χ).symm
  simpa [crtAddCharMulEquiv, crt_channel_incl_apply] using h

/-- Additive-target CRT character factorization into `Additive Circle`. -/
def crtAddHomAdditiveCircleEquiv {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    (ZMod (∏ j : Fin L, m j) →+ Additive Circle) ≃
      ∀ j : Fin L, (ZMod (m j) →+ Additive Circle) :=
  (AddChar.toAddMonoidHomEquiv (A := ZMod (∏ j : Fin L, m j)) (M := Circle)).symm.trans
    ((crtAddCharEquiv m hm_pos hm_cop).trans
      (Equiv.piCongrRight fun j =>
        AddChar.toAddMonoidHomEquiv (A := ZMod (m j)) (M := Circle)))

end FiniteCRTCharacterSection

end InfoGeometry.PureMath.StonePontryaginDuality

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.StonePontryaginDuality.boolean_ultrafilter_exists_unique_word
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.cantor_point_hom_separates
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.cantorDirectLimitEquivLocallyConstant
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.base2DirectLimitEquivLocallyConstantLimit
#print axioms
  InfoGeometry.PureMath.StonePontryaginDuality.zhat_locally_constant_factors_through_stage
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.zHatStageDirectLimitEquivLocallyConstant
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.directLimitAddHomEquivProjChar
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.directLimitAddCharEquivProjCircle
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.directLimitAddHomEquivProjAddCircle
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.prufer_padic2_pairing_add_left
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.prufer_padic2_pairing_add_right
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.prufer_padic2_pairing_nondegenerate_left
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.prufer_padic2_pairing_nondegenerate_right
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.rat_mod_int_zhat_pairing_add_left
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.rat_mod_int_zhat_pairing_add_right
#print axioms
  InfoGeometry.PureMath.StonePontryaginDuality.rat_mod_int_zhat_pairing_div_mod_colimit_of
#print axioms
  InfoGeometry.PureMath.StonePontryaginDuality.rat_mod_int_zhat_pairing_nondegenerate_left
#print axioms
  InfoGeometry.PureMath.StonePontryaginDuality.rat_mod_int_zhat_pairing_nondegenerate_right
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.crtAddCharMulEquiv
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.crt_add_char_eq_prod_crt_peirce
#print axioms InfoGeometry.PureMath.StonePontryaginDuality.crtAddHomAdditiveCircleEquiv
