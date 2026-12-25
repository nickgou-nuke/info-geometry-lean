/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.NatIso
import Mathlib.LinearAlgebra.UnitaryGroup
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Physics.NuclearWignerSupermultipletSymmetry
import InfoGeometry.Physics.Cl55WignerSU4Embedding

/-!
# Klein Pair Category and Functorial Bridge to 5-Graded Superalgebras

This module implements Requirement R1 (Milestone M1):

1. **Lagrange Interpolation of Peirce Projections**: Over any characteristic-zero field `R`,
   the 5 Peirce projections `gradeP2, gradeP1, grade0, gradeM1, gradeM2` of a `TripotentFrame A`
   are expressed as explicit `R`-linear combinations of `x, ad(J)(x), ad(J)²(x), ad(J)³(x), ad(J)⁴(x)`.
2. **`KleinPairObj R` and `KleinToFiveGraded R`**: Defines `KleinPairObj R` with `(G, H, θ)`,
   `TripotentFrame`, and the single Cartan-normalization condition `ad_J_mem` (without pre-bundling
   `gradeP2_mem..gradeM2_mem`), `KleinPairHom` (without pre-bundling `map_gradeP2..map_gradeM2`),
   the `Category` instance, and `KleinToFiveGraded R : KleinPairObj R ⥤ FiveGradedObj R`.
3. **`complementKleinFunctor` & Commutativity**: Lifts `CoreSplitCat R` to `KleinPairObj R`
   and proves `kleinToFiveGraded_comp_complement` (`complementKleinFunctor ⋙ KleinToFiveGraded = complementFunctor`).
4. **Group-Level Klein Pairs, Constructors & Quotients**: Defines `GroupKleinPair`/`GroupKleinHom`
   instantiating `(O(5,5), K_O5xO5, Ad splitMetric)`, `(O(5,5), GL5_paraKahler_Levi, Ad paraKahlerK)`,
   and `no_orthogonal_complex_structure_55`; constructs `KleinPairObj.ofUnifiedCartan`,
   `KleinPairObj.ofTripotentFrame`, and surjective quotient morphisms in `KleinPairObj R`.
5. **Three Concrete Embeddings & `ThreeSectorRealization` Naturality Squares**:
   - `so(4,2) ↪ so(5,5)` (`so24KleinObj ⟶ o55KreinKleinObj`, `(1|4|1) ↪ (1|8|1)` with
     `Ad(splitMetric)` `dualSwap` and Lie-algebra equivalence to `so55Obj` `(4|2|4)`),
   - `osp(1|4) ↪ sl(4|1)` (`osp14KleinObj ⟶ sl41KleinObj`),
   - `SU(2)_S × SU(2)_T ↪ SU(4)` (both real unitary `su(2)_S ⊕ su(2)_T ↪ su(4)` and
     complexified `sl(2,ℂ)_S ⊕ sl(2,ℂ)_T ↪ sl(4,ℂ)` with `θ_SU4(X) = -(J_magic * Xᵀ * J_magic)`),
   along with explicit non-commutativity witnesses on `so(4,2)`, `osp(1|4)`, and `su(2)_S ⊕ su(2)_T`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Categorical.KleinPairFiveGradedFunctor

open CategoryTheory
open Matrix
open scoped TensorProduct BigOperators
open InfoGeometry.Algebra
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Clifford.ParaKahler55SUSYClosure
open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Physics.ChiralCausalCone
open InfoGeometry.Physics.NuclearSpinIsospinTensorRepresentation
open InfoGeometry.Physics.NuclearWignerSupermultiplet
open InfoGeometry.Physics.Cl55WignerSU4Embedding
open ChiralTensorRecoupling
open WeakIsospinSU2

universe u uR uA

/-! ## Section 1: `TripotentFrame` ↔ `SplitPeirceFrame` & Lagrange Interpolation -/

/-- Convert a `TripotentFrame A` into a `SplitPeirceFrame A`. -/
def ofTripotentFrame {A : Type uA} [Ring A] (F : TripotentFrame A) : SplitPeirceFrame A where
  Pp := F.Pp
  Pm := F.Pm
  hpp := F.hpp
  hmm := F.hmm
  hpm := F.hpm
  hmp := F.hmp

/-- Convert a `SplitPeirceFrame A` into a `TripotentFrame A`. -/
def toTripotentFrame {A : Type uA} [Ring A] (F : SplitPeirceFrame A) : TripotentFrame A where
  Pp := F.Pp
  Pm := F.Pm
  hpp := F.hpp
  hmm := F.hmm
  hpm := F.hpm
  hmp := F.hmp

@[simp]
theorem ofTripotentFrame_toTripotentFrame {A : Type uA} [Ring A] (F : SplitPeirceFrame A) :
    ofTripotentFrame (toTripotentFrame F) = F := by
  cases F; rfl

@[simp]
theorem toTripotentFrame_ofTripotentFrame {A : Type uA} [Ring A] (F : TripotentFrame A) :
    toTripotentFrame (ofTripotentFrame F) = F := by
  cases F; rfl

@[simp]
theorem ofTripotentFrame_Z_grade {A : Type uA} [Ring A] (F : TripotentFrame A) :
    (ofTripotentFrame F).Z_grade = F.J := rfl

section LagrangeInterpolation

section LinearOps

variable {R : Type uR} [Field R]
variable {A : Type uA} [Ring A] [Algebra R A]

/-- Adjoint derivation `ad_J(x) = [J, x]` as an `R`-linear endomorphism of `A`. -/
def adJOp (F : TripotentFrame A) : A →ₗ[R] A where
  toFun x := SupergradedBracket.commutator F.J x
  map_add' x y := by
    unfold SupergradedBracket.commutator
    noncomm_ring
  map_smul' r x := by
    unfold SupergradedBracket.commutator
    simp only [RingHom.id_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

/-- `n`-fold iterated `ad_J` operator. -/
def adJIter (F : TripotentFrame A) : ℕ → A →ₗ[R] A
  | 0 => LinearMap.id
  | n + 1 => (adJOp F).comp (adJIter F n)

lemma adJIter_mem_of_ad_J_mem (F : TripotentFrame A) (G : Submodule R A)
    (had : ∀ {x : A}, x ∈ G → SupergradedBracket.commutator F.J x ∈ G) :
    ∀ (n : ℕ) {x : A}, x ∈ G → adJIter (R := R) F n x ∈ G
  | 0, _, hx => hx
  | n + 1, _, hx => had (adJIter_mem_of_ad_J_mem F G had n hx)

lemma adJOp_apply_iter (F : TripotentFrame A) (n : ℕ) (x : A) :
    adJIter (R := R) F (n + 1) x = SupergradedBracket.commutator F.J (adJIter (R := R) F n x) :=
  rfl

private lemma adJOp_gradeP2 (F : TripotentFrame A) (x : A) :
    adJOp (R := R) F ((ofTripotentFrame F).gradeP2 x) = (2 : R) • (ofTripotentFrame F).gradeP2 x := by
  change SupergradedBracket.commutator (ofTripotentFrame F).Z_grade ((ofTripotentFrame F).gradeP2 x) = _
  rw [SplitPeirceFrame.Z_grade_comm_gradeP2, ← Int.cast_smul_eq_zsmul R]
  norm_num

private lemma adJOp_gradeP1 (F : TripotentFrame A) (x : A) :
    adJOp (R := R) F ((ofTripotentFrame F).gradeP1 x) = (1 : R) • (ofTripotentFrame F).gradeP1 x := by
  change SupergradedBracket.commutator (ofTripotentFrame F).Z_grade ((ofTripotentFrame F).gradeP1 x) = _
  rw [SplitPeirceFrame.Z_grade_comm_gradeP1, one_zsmul, one_smul]

private lemma adJOp_grade0 (F : TripotentFrame A) (x : A) :
    adJOp (R := R) F ((ofTripotentFrame F).grade0 x) = 0 := by
  change SupergradedBracket.commutator (ofTripotentFrame F).Z_grade ((ofTripotentFrame F).grade0 x) = _
  rw [SplitPeirceFrame.Z_grade_comm_grade0, zero_zsmul]

private lemma adJOp_gradeM1 (F : TripotentFrame A) (x : A) :
    adJOp (R := R) F ((ofTripotentFrame F).gradeM1 x) = (-1 : R) • (ofTripotentFrame F).gradeM1 x := by
  change SupergradedBracket.commutator (ofTripotentFrame F).Z_grade ((ofTripotentFrame F).gradeM1 x) = _
  rw [SplitPeirceFrame.Z_grade_comm_gradeM1, neg_one_zsmul, neg_one_smul]

private lemma adJOp_gradeM2 (F : TripotentFrame A) (x : A) :
    adJOp (R := R) F ((ofTripotentFrame F).gradeM2 x) = (-2 : R) • (ofTripotentFrame F).gradeM2 x := by
  change SupergradedBracket.commutator (ofTripotentFrame F).Z_grade ((ofTripotentFrame F).gradeM2 x) = _
  rw [SplitPeirceFrame.Z_grade_comm_gradeM2, ← Int.cast_smul_eq_zsmul R]
  norm_num

private lemma adJIter_eigen (F : TripotentFrame A) (c : R) (v : A)
    (hv : adJOp (R := R) F v = c • v) :
    ∀ n : ℕ, adJIter (R := R) F n v = (c ^ n) • v
  | 0 => by simp [adJIter]
  | n + 1 => by
    rw [adJIter, LinearMap.comp_apply, adJIter_eigen F c v hv n, map_smul, hv, smul_smul,
      pow_succ]

private lemma adJIter_pos_formula (F : TripotentFrame A) (x : A) :
    ∀ {n : ℕ}, 0 < n →
      adJIter (R := R) F n x =
        ((2 : R) ^ n) • (ofTripotentFrame F).gradeP2 x +
        ((1 : R) ^ n) • (ofTripotentFrame F).gradeP1 x +
        ((-1 : R) ^ n) • (ofTripotentFrame F).gradeM1 x +
        ((-2 : R) ^ n) • (ofTripotentFrame F).gradeM2 x := by
  intro n hn
  have hdecomp := (ofTripotentFrame F).grade_decomposition x
  conv_lhs => rw [hdecomp]
  simp only [map_add]
  have h2 := adJIter_eigen F (2 : R) _ (adJOp_gradeP2 F x) n
  have h1 := adJIter_eigen F (1 : R) _ (adJOp_gradeP1 F x) n
  have hm1 := adJIter_eigen F (-1 : R) _ (adJOp_gradeM1 F x) n
  have hm2 := adJIter_eigen F (-2 : R) _ (adJOp_gradeM2 F x) n
  have h0 : adJIter (R := R) F n ((ofTripotentFrame F).grade0 x) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
    rw [adJIter, LinearMap.comp_apply, adJIter_eigen F 0 _ (by simpa using adJOp_grade0 F x) m]
    simp [adJOp_grade0]
  rw [h2, h1, h0, hm1, hm2, add_zero]

end LinearOps

variable {R : Type uR} [Field R] [CharZero R]
variable {A : Type uA} [Ring A] [Algebra R A]

/-- Lagrange interpolation formula for `gradeP2`:
`(1/24) • (D⁴ x + 2 D³ x - D² x - 2 D¹ x)`. -/
theorem gradeP2_eq_lagrange (F : TripotentFrame A) (x : A) :
    (ofTripotentFrame F).gradeP2 x =
      (1 / 24 : R) •
        (adJIter (R := R) F 4 x + (2 : R) • adJIter (R := R) F 3 x -
          adJIter (R := R) F 2 x - (2 : R) • adJIter (R := R) F 1 x) := by
  rw [adJIter_pos_formula F x (by decide), adJIter_pos_formula F x (by decide),
    adJIter_pos_formula F x (by decide), adJIter_pos_formula F x (by decide)]
  norm_num
  module

/-- Lagrange interpolation formula for `gradeM2`:
`(1/24) • (D⁴ x - 2 D³ x - D² x + 2 D¹ x)`. -/
theorem gradeM2_eq_lagrange (F : TripotentFrame A) (x : A) :
    (ofTripotentFrame F).gradeM2 x =
      (1 / 24 : R) •
        (adJIter (R := R) F 4 x - (2 : R) • adJIter (R := R) F 3 x -
          adJIter (R := R) F 2 x + (2 : R) • adJIter (R := R) F 1 x) := by
  rw [adJIter_pos_formula F x (by decide), adJIter_pos_formula F x (by decide),
    adJIter_pos_formula F x (by decide), adJIter_pos_formula F x (by decide)]
  norm_num
  module

/-- Lagrange interpolation formula for `gradeP1`:
`(1/6) • (-D⁴ x - D³ x + 4 D² x + 4 D¹ x)`. -/
theorem gradeP1_eq_lagrange (F : TripotentFrame A) (x : A) :
    (ofTripotentFrame F).gradeP1 x =
      (1 / 6 : R) •
        (-adJIter (R := R) F 4 x - adJIter (R := R) F 3 x +
          (4 : R) • adJIter (R := R) F 2 x + (4 : R) • adJIter (R := R) F 1 x) := by
  rw [adJIter_pos_formula F x (by decide), adJIter_pos_formula F x (by decide),
    adJIter_pos_formula F x (by decide), adJIter_pos_formula F x (by decide)]
  norm_num
  module

/-- Lagrange interpolation formula for `gradeM1`:
`(1/6) • (-D⁴ x + D³ x + 4 D² x - 4 D¹ x)`. -/
theorem gradeM1_eq_lagrange (F : TripotentFrame A) (x : A) :
    (ofTripotentFrame F).gradeM1 x =
      (1 / 6 : R) •
        (-adJIter (R := R) F 4 x + adJIter (R := R) F 3 x +
          (4 : R) • adJIter (R := R) F 2 x - (4 : R) • adJIter (R := R) F 1 x) := by
  rw [adJIter_pos_formula F x (by decide), adJIter_pos_formula F x (by decide),
    adJIter_pos_formula F x (by decide), adJIter_pos_formula F x (by decide)]
  norm_num
  module

/-- Lagrange interpolation formula for `grade0`:
`x - (5/4) • D² x + (1/4) • D⁴ x`. -/
theorem grade0_eq_lagrange (F : TripotentFrame A) (x : A) :
    (ofTripotentFrame F).grade0 x =
      x - (5 / 4 : R) • adJIter (R := R) F 2 x + (1 / 4 : R) • adJIter (R := R) F 4 x := by
  have hdecomp := (ofTripotentFrame F).grade_decomposition x
  conv_rhs =>
    arg 1; arg 1; rw [hdecomp]
  rw [adJIter_pos_formula F x (by decide), adJIter_pos_formula F x (by decide)]
  norm_num
  module

/-- All 5 Peirce projections preserve `G` whenever `ad_J` preserves `G`. -/
theorem grades_mem_of_ad_J_mem (F : TripotentFrame A) (G : Submodule R A)
    (had : ∀ {x : A}, x ∈ G → SupergradedBracket.commutator F.J x ∈ G)
    {x : A} (hx : x ∈ G) :
    (ofTripotentFrame F).gradeP2 x ∈ G ∧
    (ofTripotentFrame F).gradeP1 x ∈ G ∧
    (ofTripotentFrame F).grade0 x ∈ G ∧
    (ofTripotentFrame F).gradeM1 x ∈ G ∧
    (ofTripotentFrame F).gradeM2 x ∈ G := by
  have h1 : adJIter (R := R) F 1 x ∈ G := adJIter_mem_of_ad_J_mem F G had 1 hx
  have h2 : adJIter (R := R) F 2 x ∈ G := adJIter_mem_of_ad_J_mem F G had 2 hx
  have h3 : adJIter (R := R) F 3 x ∈ G := adJIter_mem_of_ad_J_mem F G had 3 hx
  have h4 : adJIter (R := R) F 4 x ∈ G := adJIter_mem_of_ad_J_mem F G had 4 hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gradeP2_eq_lagrange (R := R) F x]
    exact G.smul_mem _ (G.sub_mem (G.sub_mem (G.add_mem h4 (G.smul_mem _ h3)) h2) (G.smul_mem _ h1))
  · rw [gradeP1_eq_lagrange (R := R) F x]
    exact G.smul_mem _ (G.add_mem (G.add_mem (G.sub_mem (G.neg_mem h4) h3) (G.smul_mem _ h2))
      (G.smul_mem _ h1))
  · rw [grade0_eq_lagrange (R := R) F x]
    exact G.add_mem (G.sub_mem hx (G.smul_mem _ h2)) (G.smul_mem _ h4)
  · rw [gradeM1_eq_lagrange (R := R) F x]
    exact G.smul_mem _ (G.sub_mem (G.add_mem (G.add_mem (G.neg_mem h4) h3) (G.smul_mem _ h2))
      (G.smul_mem _ h1))
  · rw [gradeM2_eq_lagrange (R := R) F x]
    exact G.smul_mem _ (G.add_mem (G.sub_mem (G.sub_mem h4 (G.smul_mem _ h3)) h2) (G.smul_mem _ h1))

end LagrangeInterpolation

private lemma nua_map_sub {R : Type uR} [CommRing R] {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (φ : A →ₙₐ[R] B) (x y : A) :
    φ (x - y) = φ x - φ y :=
  eq_sub_of_add_eq (by rw [← map_add, sub_add_cancel])

private lemma nua_map_neg {R : Type uR} [CommRing R] {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (φ : A →ₙₐ[R] B) (x : A) :
    φ (-x) = -φ x := by
  rw [← zero_sub, nua_map_sub, map_zero, zero_sub]

/-! ## Section 2: `KleinPairObj R`, `KleinPairHom`, and `KleinToFiveGraded R` -/

/-- A Klein-Cartan pair `(G, H, θ)` equipped with a `TripotentFrame` and Cartan-grading
normalization `ad_J_mem` over a characteristic-zero field `R`.
Notice `gradeP2_mem..gradeM2_mem` are NOT pre-bundled: they are constructed by
`KleinToFiveGraded` via Lagrange interpolation. -/
structure KleinPairObj (R : Type uR) [Field R] [CharZero R] where
  A : Type uA
  [ringInst : Ring A]
  [algInst : Algebra R A]
  G : Submodule R A
  H : Submodule R A
  H_le_G : H ≤ G
  θ : A →ₗ[R] A
  θ_involutive : ∀ x : A, θ (θ x) = x
  θ_maps_G : ∀ {x : A}, x ∈ G → θ x ∈ G
  H_fixed : ∀ {x : A}, x ∈ H → θ x = x
  tripotent : TripotentFrame A
  isSuperalgebra : Bool
  ad_J_mem : ∀ {x : A}, x ∈ G → SupergradedBracket.commutator tripotent.J x ∈ G
  bracket_mem : ∀ (p q : Bool) {x y : A},
    x ∈ G → y ∈ G →
    parityCond (ofTripotentFrame tripotent) p x →
    parityCond (ofTripotentFrame tripotent) q y →
    gradedBracket isSuperalgebra p q x y ∈ G
  θ_compat_bracket : ∀ (p q : Bool) {x y : A},
    x ∈ G → y ∈ G →
    parityCond (ofTripotentFrame tripotent) p x →
    parityCond (ofTripotentFrame tripotent) q y →
    θ (gradedBracket isSuperalgebra p q x y) = gradedBracket isSuperalgebra p q (θ x) (θ y)

attribute [instance] KleinPairObj.ringInst KleinPairObj.algInst

/-- Morphism in `KleinPairObj R`: a non-unital `R`-algebra homomorphism preserving `G`, `H`,
`θ`, `ad(J)` on `G`, and `gradedBracket` (without pre-bundling `map_gradeP2..map_gradeM2`). -/
structure KleinPairHom {R : Type uR} [Field R] [CharZero R]
    (K₁ K₂ : KleinPairObj.{uR, uA} R) where
  toNonUnitalAlgHom : K₁.A →ₙₐ[R] K₂.A
  map_G : ∀ {x : K₁.A}, x ∈ K₁.G → toNonUnitalAlgHom x ∈ K₂.G
  map_H : ∀ {x : K₁.A}, x ∈ K₁.H → toNonUnitalAlgHom x ∈ K₂.H
  equivariant_theta : ∀ {x : K₁.A}, x ∈ K₁.G →
    toNonUnitalAlgHom (K₁.θ x) = K₂.θ (toNonUnitalAlgHom x)
  compat_J : ∀ {x : K₁.A}, x ∈ K₁.G →
    toNonUnitalAlgHom (SupergradedBracket.commutator K₁.tripotent.J x) =
      SupergradedBracket.commutator K₂.tripotent.J (toNonUnitalAlgHom x)
  compat_bracket : ∀ (p q : Bool) {x y : K₁.A},
    x ∈ K₁.G → y ∈ K₁.G →
    parityCond (ofTripotentFrame K₁.tripotent) p x →
    parityCond (ofTripotentFrame K₁.tripotent) q y →
    toNonUnitalAlgHom (gradedBracket K₁.isSuperalgebra p q x y) =
      gradedBracket K₂.isSuperalgebra p q (toNonUnitalAlgHom x) (toNonUnitalAlgHom y)

namespace KleinPairHom

variable {R : Type uR} [Field R] [CharZero R]

@[ext]
theorem ext {K₁ K₂ : KleinPairObj.{uR, uA} R} {f g : KleinPairHom K₁ K₂}
    (h : f.toNonUnitalAlgHom = g.toNonUnitalAlgHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

private lemma map_adJIter {K₁ K₂ : KleinPairObj.{uR, uA} R}
    (f : KleinPairHom K₁ K₂) :
    ∀ (n : ℕ) {x : K₁.A}, x ∈ K₁.G →
      f.toNonUnitalAlgHom (adJIter (R := R) K₁.tripotent n x) =
        adJIter (R := R) K₂.tripotent n (f.toNonUnitalAlgHom x)
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    rw [adJOp_apply_iter, adJOp_apply_iter,
      f.compat_J (adJIter_mem_of_ad_J_mem K₁.tripotent K₁.G K₁.ad_J_mem n hx),
      map_adJIter f n hx]

/-- Derived grade `+2` preservation from `compat_J` via Lagrange interpolation. -/
theorem map_gradeP2 {K₁ K₂ : KleinPairObj.{uR, uA} R}
    (f : KleinPairHom K₁ K₂) {x : K₁.A} (hx : x ∈ K₁.G) :
    f.toNonUnitalAlgHom ((ofTripotentFrame K₁.tripotent).gradeP2 x) =
      (ofTripotentFrame K₂.tripotent).gradeP2 (f.toNonUnitalAlgHom x) := by
  rw [gradeP2_eq_lagrange (R := R) K₁.tripotent x,
    gradeP2_eq_lagrange (R := R) K₂.tripotent (f.toNonUnitalAlgHom x)]
  simp only [map_smul, nua_map_sub, map_add]
  rw [f.map_adJIter 4 hx, f.map_adJIter 3 hx, f.map_adJIter 2 hx, f.map_adJIter 1 hx]

/-- Derived grade `+1` preservation from `compat_J` via Lagrange interpolation. -/
theorem map_gradeP1 {K₁ K₂ : KleinPairObj.{uR, uA} R}
    (f : KleinPairHom K₁ K₂) {x : K₁.A} (hx : x ∈ K₁.G) :
    f.toNonUnitalAlgHom ((ofTripotentFrame K₁.tripotent).gradeP1 x) =
      (ofTripotentFrame K₂.tripotent).gradeP1 (f.toNonUnitalAlgHom x) := by
  rw [gradeP1_eq_lagrange (R := R) K₁.tripotent x,
    gradeP1_eq_lagrange (R := R) K₂.tripotent (f.toNonUnitalAlgHom x)]
  simp only [map_smul, nua_map_sub, map_add, nua_map_neg]
  rw [f.map_adJIter 4 hx, f.map_adJIter 3 hx, f.map_adJIter 2 hx, f.map_adJIter 1 hx]

/-- Derived grade `0` preservation from `compat_J` via Lagrange interpolation. -/
theorem map_grade0 {K₁ K₂ : KleinPairObj.{uR, uA} R}
    (f : KleinPairHom K₁ K₂) {x : K₁.A} (hx : x ∈ K₁.G) :
    f.toNonUnitalAlgHom ((ofTripotentFrame K₁.tripotent).grade0 x) =
      (ofTripotentFrame K₂.tripotent).grade0 (f.toNonUnitalAlgHom x) := by
  rw [grade0_eq_lagrange (R := R) K₁.tripotent x,
    grade0_eq_lagrange (R := R) K₂.tripotent (f.toNonUnitalAlgHom x)]
  simp only [map_add, nua_map_sub, map_smul]
  rw [f.map_adJIter 2 hx, f.map_adJIter 4 hx]

/-- Derived grade `-1` preservation from `compat_J` via Lagrange interpolation. -/
theorem map_gradeM1 {K₁ K₂ : KleinPairObj.{uR, uA} R}
    (f : KleinPairHom K₁ K₂) {x : K₁.A} (hx : x ∈ K₁.G) :
    f.toNonUnitalAlgHom ((ofTripotentFrame K₁.tripotent).gradeM1 x) =
      (ofTripotentFrame K₂.tripotent).gradeM1 (f.toNonUnitalAlgHom x) := by
  rw [gradeM1_eq_lagrange (R := R) K₁.tripotent x,
    gradeM1_eq_lagrange (R := R) K₂.tripotent (f.toNonUnitalAlgHom x)]
  simp only [map_smul, nua_map_sub, map_add, nua_map_neg]
  rw [f.map_adJIter 4 hx, f.map_adJIter 3 hx, f.map_adJIter 2 hx, f.map_adJIter 1 hx]

/-- Derived grade `-2` preservation from `compat_J` via Lagrange interpolation. -/
theorem map_gradeM2 {K₁ K₂ : KleinPairObj.{uR, uA} R}
    (f : KleinPairHom K₁ K₂) {x : K₁.A} (hx : x ∈ K₁.G) :
    f.toNonUnitalAlgHom ((ofTripotentFrame K₁.tripotent).gradeM2 x) =
      (ofTripotentFrame K₂.tripotent).gradeM2 (f.toNonUnitalAlgHom x) := by
  rw [gradeM2_eq_lagrange (R := R) K₁.tripotent x,
    gradeM2_eq_lagrange (R := R) K₂.tripotent (f.toNonUnitalAlgHom x)]
  simp only [map_smul, nua_map_sub, map_add]
  rw [f.map_adJIter 4 hx, f.map_adJIter 3 hx, f.map_adJIter 2 hx, f.map_adJIter 1 hx]

/-- Derived `Γ₅`-conjugation preservation on `K₁.G`. -/
theorem map_Gamma5_conj {K₁ K₂ : KleinPairObj.{uR, uA} R}
    (f : KleinPairHom K₁ K₂) {x : K₁.A} (hx : x ∈ K₁.G) :
    f.toNonUnitalAlgHom
        ((ofTripotentFrame K₁.tripotent).Gamma5 * x * (ofTripotentFrame K₁.tripotent).Gamma5) =
      (ofTripotentFrame K₂.tripotent).Gamma5 * f.toNonUnitalAlgHom x *
        (ofTripotentFrame K₂.tripotent).Gamma5 := by
  rw [(ofTripotentFrame K₁.tripotent).Gamma5_conj_eq_graded_sign x,
    (ofTripotentFrame K₂.tripotent).Gamma5_conj_eq_graded_sign]
  simp only [map_add, nua_map_sub, f.map_gradeP2 hx, f.map_gradeP1 hx, f.map_grade0 hx,
    f.map_gradeM1 hx, f.map_gradeM2 hx]

/-- Derived `Γ₅`-parity preservation on `K₁.G`. -/
theorem map_parityCond {K₁ K₂ : KleinPairObj.{uR, uA} R}
    (f : KleinPairHom K₁ K₂) (p : Bool) {x : K₁.A} (hx : x ∈ K₁.G)
    (hp : parityCond (ofTripotentFrame K₁.tripotent) p x) :
    parityCond (ofTripotentFrame K₂.tripotent) p (f.toNonUnitalAlgHom x) := by
  unfold parityCond at hp ⊢
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
    rw [← f.map_Gamma5_conj hx, hp]
  · simp only [↓reduceIte] at hp ⊢
    rw [← f.map_Gamma5_conj hx, hp, nua_map_neg]

/-- Identity morphism in `KleinPairObj R`. -/
def id (K : KleinPairObj.{uR, uA} R) : KleinPairHom K K where
  toNonUnitalAlgHom := NonUnitalAlgHom.id R K.A
  map_G := fun h => h
  map_H := fun h => h
  equivariant_theta := fun _ => rfl
  compat_J := fun _ => rfl
  compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl

/-- Composition of morphisms in `KleinPairObj R`. -/
def comp {K₁ K₂ K₃ : KleinPairObj.{uR, uA} R}
    (f : KleinPairHom K₁ K₂) (g : KleinPairHom K₂ K₃) : KleinPairHom K₁ K₃ where
  toNonUnitalAlgHom := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  map_G := fun hx => g.map_G (f.map_G hx)
  map_H := fun hx => g.map_H (f.map_H hx)
  equivariant_theta := fun hx => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.equivariant_theta hx, g.equivariant_theta (f.map_G hx)]
  compat_J := fun hx => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.compat_J hx, g.compat_J (f.map_G hx)]
  compat_bracket := fun p q {x y} hx hy hp hq => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [f.compat_bracket p q hx hy hp hq,
      g.compat_bracket p q (f.map_G hx) (f.map_G hy)
        (f.map_parityCond p hx hp) (f.map_parityCond q hy hq)]

end KleinPairHom

/-- Native Mathlib `CategoryTheory.Category` instance on `KleinPairObj R`. -/
instance instCategoryKleinPairObj (R : Type uR) [Field R] [CharZero R] :
    CategoryTheory.Category.{uA, max uR (uA + 1)} (KleinPairObj.{uR, uA} R) where
  Hom K₁ K₂ := KleinPairHom K₁ K₂
  id K := KleinPairHom.id K
  comp f g := KleinPairHom.comp f g
  id_comp _ := by apply KleinPairHom.ext; ext x; rfl
  comp_id _ := by apply KleinPairHom.ext; ext x; rfl
  assoc _ _ _ := by apply KleinPairHom.ext; ext x; rfl

/-- Exact functor `KleinToFiveGraded : KleinPairObj R ⥤ FiveGradedObj R`, constructing
all 5 Peirce grade closures and morphism grade-preservations from `ad_J_mem` and `compat_J`
via Lagrange interpolation on `ad(J)` eigenvalues `{+2, +1, 0, -1, -2}`. -/
def KleinToFiveGraded (R : Type uR) [Field R] [CharZero R] :
    KleinPairObj.{uR, uA} R ⥤ FiveGradedObj.{uR, uA} R where
  obj K :=
    { A := K.A
      ringInst := K.ringInst
      algInst := K.algInst
      frame := ofTripotentFrame K.tripotent
      sub := K.G
      isSuperalgebra := K.isSuperalgebra
      gradeP2_mem := fun hx => (grades_mem_of_ad_J_mem K.tripotent K.G K.ad_J_mem hx).1
      gradeP1_mem := fun hx => (grades_mem_of_ad_J_mem K.tripotent K.G K.ad_J_mem hx).2.1
      grade0_mem := fun hx => (grades_mem_of_ad_J_mem K.tripotent K.G K.ad_J_mem hx).2.2.1
      gradeM1_mem := fun hx => (grades_mem_of_ad_J_mem K.tripotent K.G K.ad_J_mem hx).2.2.2.1
      gradeM2_mem := fun hx => (grades_mem_of_ad_J_mem K.tripotent K.G K.ad_J_mem hx).2.2.2.2
      bracket_mem := K.bracket_mem }
  map f :=
    { toNonUnitalAlgHom := f.toNonUnitalAlgHom
      map_sub := f.map_G
      map_gradeP2 := fun hx => f.map_gradeP2 hx
      map_gradeP1 := fun hx => f.map_gradeP1 hx
      map_grade0 := fun hx => f.map_grade0 hx
      map_gradeM1 := fun hx => f.map_gradeM1 hx
      map_gradeM2 := fun hx => f.map_gradeM2 hx
      compat_bracket := f.compat_bracket }
  map_id _ := by apply FiveGradedHom.ext; rfl
  map_comp _ _ := by apply FiveGradedHom.ext; rfl

/-! ## Section 3: `complementKleinFunctor` & Commutativity with `KleinToFiveGraded` -/

section ComplementKlein

section Gamma5Theta

variable (R : Type uR) [Field R]

private def gamma5Theta {A : Type uA} [Ring A] [Algebra R A] (F : SplitPeirceFrame A) :
    A →ₗ[R] A where
  toFun X := F.Gamma5 * X * F.Gamma5
  map_add' X Y := by noncomm_ring
  map_smul' r X := by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

private lemma gamma5Theta_involutive {A : Type uA} [Ring A] [Algebra R A]
    (F : SplitPeirceFrame A) (X : A) :
    gamma5Theta R F (gamma5Theta R F X) = X := by
  dsimp [gamma5Theta]
  calc
    F.Gamma5 * (F.Gamma5 * X * F.Gamma5) * F.Gamma5
        = (F.Gamma5 * F.Gamma5) * X * (F.Gamma5 * F.Gamma5) := by noncomm_ring
    _ = X := by rw [F.Gamma5_sq, one_mul, mul_one]

private lemma gamma5Theta_mul {A : Type uA} [Ring A] [Algebra R A]
    (F : SplitPeirceFrame A) (X Y : A) :
    gamma5Theta R F (X * Y) = gamma5Theta R F X * gamma5Theta R F Y := by
  dsimp [gamma5Theta]
  calc
    F.Gamma5 * (X * Y) * F.Gamma5
        = F.Gamma5 * X * 1 * Y * F.Gamma5 := by noncomm_ring
    _ = F.Gamma5 * X * (F.Gamma5 * F.Gamma5) * Y * F.Gamma5 := by rw [F.Gamma5_sq]
    _ = (F.Gamma5 * X * F.Gamma5) * (F.Gamma5 * Y * F.Gamma5) := by noncomm_ring

private lemma gamma5Theta_compat_bracket {A : Type uA} [Ring A] [Algebra R A]
    (F : SplitPeirceFrame A) (isSuper p q : Bool) (X Y : A) :
    gamma5Theta R F (gradedBracket isSuper p q X Y) =
      gradedBracket isSuper p q (gamma5Theta R F X) (gamma5Theta R F Y) := by
  unfold gradedBracket SupergradedBracket.superBracket
    SupergradedBracket.anticommutator SupergradedBracket.commutator
  cases isSuper <;> cases p <;> cases q <;>
    simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true, map_add, map_sub,
      gamma5Theta_mul]

end Gamma5Theta

variable (R : Type uR) [Field R] [CharZero R]

/-- The ambient three-sector algebra `gl(p₊ | n | p₋)` packaged as a `KleinPairObj R`
with `θ(X) = Γ₅ X Γ₅` and `H = Fix(θ)` (the `Γ₅`-even subalgebra). -/
@[reducible]
def glThreeSectorKleinObj (pPlus n pMinus : ℕ) (isSuper : Bool := true) :
    KleinPairObj.{uR, uR} R where
  A := GLThreeSector pPlus n pMinus R
  G := ⊤
  H := LinearMap.ker (gamma5Theta R (threeSectorFrame pPlus n pMinus R) - LinearMap.id)
  H_le_G := fun _ _ => Submodule.mem_top
  θ := gamma5Theta R (threeSectorFrame pPlus n pMinus R)
  θ_involutive := gamma5Theta_involutive R (threeSectorFrame pPlus n pMinus R)
  θ_maps_G := fun _ => Submodule.mem_top
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  tripotent := toTripotentFrame (threeSectorFrame pPlus n pMinus R)
  isSuperalgebra := isSuper
  ad_J_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top
  θ_compat_bracket := fun p q {x y} _ _ _ _ =>
    gamma5Theta_compat_bracket R (threeSectorFrame pPlus n pMinus R) isSuper p q x y

omit [CharZero R] in
private lemma liftU_mul_Gamma5 {pPlus pMinus n m : ℕ} (u : Matrix (Fin m) (Fin n) R) :
    liftU pPlus pMinus u * Gamma5 pPlus n pMinus R =
      Gamma5 pPlus m pMinus R * liftU pPlus pMinus u := by
  unfold Gamma5 SplitPeirceFrame.Gamma5
  rw [threeSectorFrame_P0, threeSectorFrame_P0]
  change liftU pPlus pMinus u *
      (sectorPp pPlus n pMinus R - sectorP0 pPlus n pMinus R + sectorPm pPlus n pMinus R) =
    (sectorPp pPlus m pMinus R - sectorP0 pPlus m pMinus R + sectorPm pPlus m pMinus R) *
      liftU pPlus pMinus u
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    liftU_mul_sectorPp, liftU_mul_sectorP0, liftU_mul_sectorPm]

omit [CharZero R] in
private lemma Gamma5_mul_liftV {pPlus pMinus n m : ℕ} (v : Matrix (Fin n) (Fin m) R) :
    Gamma5 pPlus n pMinus R * liftV pPlus pMinus v =
      liftV pPlus pMinus v * Gamma5 pPlus m pMinus R := by
  unfold Gamma5 SplitPeirceFrame.Gamma5
  rw [threeSectorFrame_P0, threeSectorFrame_P0]
  change (sectorPp pPlus n pMinus R - sectorP0 pPlus n pMinus R + sectorPm pPlus n pMinus R) *
      liftV pPlus pMinus v =
    liftV pPlus pMinus v *
      (sectorPp pPlus m pMinus R - sectorP0 pPlus m pMinus R + sectorPm pPlus m pMinus R)
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    sectorPp_mul_liftV, sectorP0_mul_liftV, sectorPm_mul_liftV]

omit [CharZero R] in
private lemma liftU_mul_Z_grade {pPlus pMinus n m : ℕ} (u : Matrix (Fin m) (Fin n) R) :
    liftU pPlus pMinus u * Z_grade pPlus n pMinus R =
      Z_grade pPlus m pMinus R * liftU pPlus pMinus u := by
  unfold Z_grade SplitPeirceFrame.Z_grade
  change liftU pPlus pMinus u * (sectorPp pPlus n pMinus R - sectorPm pPlus n pMinus R) =
    (sectorPp pPlus m pMinus R - sectorPm pPlus m pMinus R) * liftU pPlus pMinus u
  simp only [Matrix.mul_sub, Matrix.sub_mul, liftU_mul_sectorPp, liftU_mul_sectorPm]

omit [CharZero R] in
private lemma Z_grade_mul_liftV {pPlus pMinus n m : ℕ} (v : Matrix (Fin n) (Fin m) R) :
    Z_grade pPlus n pMinus R * liftV pPlus pMinus v =
      liftV pPlus pMinus v * Z_grade pPlus m pMinus R := by
  unfold Z_grade SplitPeirceFrame.Z_grade
  change (sectorPp pPlus n pMinus R - sectorPm pPlus n pMinus R) * liftV pPlus pMinus v =
    liftV pPlus pMinus v * (sectorPp pPlus m pMinus R - sectorPm pPlus m pMinus R)
  simp only [Matrix.sub_mul, Matrix.mul_sub, sectorPp_mul_liftV, sectorPm_mul_liftV]

/-- Complement functor `CoreSplitCat R ⥤ KleinPairObj R` lifting split core embeddings
to `KleinPairHom`s on `gl(p₊ | n | p₋)`. -/
def complementKleinFunctor (pPlus pMinus : ℕ) (isSuper : Bool := true) :
    CoreSplitCat R ⥤ KleinPairObj.{uR, uR} R where
  obj n := glThreeSectorKleinObj R pPlus n.dim pMinus isSuper
  map {n m} f :=
    { toNonUnitalAlgHom := complementLiftAlgHom pPlus pMinus f
      map_G := fun _ => Submodule.mem_top
      map_H := fun {x} hx => by
        have hfix : gamma5Theta R (threeSectorFrame pPlus n.dim pMinus R) x = x :=
          sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
        change gamma5Theta R (threeSectorFrame pPlus m.dim pMinus R)
            (complementLiftAlgHom pPlus pMinus f x) -
          complementLiftAlgHom pPlus pMinus f x = 0
        rw [sub_eq_zero]
        dsimp [gamma5Theta, complementLiftAlgHom]
        change Gamma5 pPlus m.dim pMinus R *
            (liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v) *
            Gamma5 pPlus m.dim pMinus R =
          liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v
        calc
          Gamma5 pPlus m.dim pMinus R *
              (liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v) *
              Gamma5 pPlus m.dim pMinus R
              = (Gamma5 pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * x *
                  (liftV pPlus pMinus f.v * Gamma5 pPlus m.dim pMinus R) := by
                simp only [Matrix.mul_assoc]
          _ = (liftU pPlus pMinus f.u * Gamma5 pPlus n.dim pMinus R) * x *
                (Gamma5 pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
                rw [liftU_mul_Gamma5, Gamma5_mul_liftV]
          _ = liftU pPlus pMinus f.u *
                (Gamma5 pPlus n.dim pMinus R * x * Gamma5 pPlus n.dim pMinus R) *
                liftV pPlus pMinus f.v := by
                simp only [Matrix.mul_assoc]
          _ = liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v := by
                change liftU pPlus pMinus f.u *
                    (gamma5Theta R (threeSectorFrame pPlus n.dim pMinus R) x) *
                    liftV pPlus pMinus f.v = _
                rw [hfix]
      equivariant_theta := fun {x} _ => by
        dsimp [gamma5Theta, complementLiftAlgHom]
        change liftU pPlus pMinus f.u *
            (Gamma5 pPlus n.dim pMinus R * x * Gamma5 pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v =
          Gamma5 pPlus m.dim pMinus R *
            (liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v) *
            Gamma5 pPlus m.dim pMinus R
        calc
          liftU pPlus pMinus f.u *
              (Gamma5 pPlus n.dim pMinus R * x * Gamma5 pPlus n.dim pMinus R) *
              liftV pPlus pMinus f.v
              = (liftU pPlus pMinus f.u * Gamma5 pPlus n.dim pMinus R) * x *
                  (Gamma5 pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
                simp only [Matrix.mul_assoc]
          _ = (Gamma5 pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * x *
                (liftV pPlus pMinus f.v * Gamma5 pPlus m.dim pMinus R) := by
                rw [liftU_mul_Gamma5, Gamma5_mul_liftV]
          _ = Gamma5 pPlus m.dim pMinus R *
                (liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v) *
                Gamma5 pPlus m.dim pMinus R := by
                simp only [Matrix.mul_assoc]
      compat_J := fun {x} _ => by
        dsimp [complementLiftAlgHom, SupergradedBracket.commutator]
        change liftU pPlus pMinus f.u *
            (Z_grade pPlus n.dim pMinus R * x - x * Z_grade pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v =
          Z_grade pPlus m.dim pMinus R *
            (liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v) -
          (liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v) *
            Z_grade pPlus m.dim pMinus R
        rw [Matrix.mul_sub, Matrix.sub_mul]
        congr 1
        · calc
            liftU pPlus pMinus f.u * (Z_grade pPlus n.dim pMinus R * x) *
                liftV pPlus pMinus f.v
                = (liftU pPlus pMinus f.u * Z_grade pPlus n.dim pMinus R) * x *
                    liftV pPlus pMinus f.v := by simp only [Matrix.mul_assoc]
            _ = Z_grade pPlus m.dim pMinus R *
                  (liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v) := by
                  rw [liftU_mul_Z_grade]; simp only [Matrix.mul_assoc]
        · calc
            liftU pPlus pMinus f.u * (x * Z_grade pPlus n.dim pMinus R) *
                liftV pPlus pMinus f.v
                = liftU pPlus pMinus f.u * x *
                    (Z_grade pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
                  simp only [Matrix.mul_assoc]
            _ = (liftU pPlus pMinus f.u * x * liftV pPlus pMinus f.v) *
                  Z_grade pPlus m.dim pMinus R := by
                  rw [Z_grade_mul_liftV]; simp only [Matrix.mul_assoc]
      compat_bracket := fun p q {_ _} _ _ _ _ =>
        map_gradedBracket_of_eq (complementLiftAlgHom pPlus pMinus f) rfl p q _ _ }
  map_id n := by
    apply KleinPairHom.ext
    apply NonUnitalAlgHom.ext
    intro M
    dsimp [complementLiftAlgHom, KleinPairHom.id]
    have hu : CoreSplitHom.u (𝟙 n) = 1 := rfl
    have hv : CoreSplitHom.v (𝟙 n) = 1 := rfl
    rw [hu, hv, liftU_one, liftV_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  map_comp f g := by
    apply KleinPairHom.ext
    apply NonUnitalAlgHom.ext
    intro M
    dsimp [complementLiftAlgHom, KleinPairHom.comp, CategoryStruct.comp]
    rw [liftU_mul, liftV_mul]
    simp only [Matrix.mul_assoc]

/-- Exact functorial commutativity:
`complementKleinFunctor ⋙ KleinToFiveGraded = complementFunctor`. -/
theorem kleinToFiveGraded_comp_complement (pPlus pMinus : ℕ) (isSuper : Bool := true) :
    complementKleinFunctor R pPlus pMinus isSuper ⋙ KleinToFiveGraded R =
      complementFunctor R pPlus pMinus isSuper := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro n
    rfl
  · intro n m f
    simp only [Functor.comp_map]
    rfl

/-- Constructive `Inhabited` instance for `KleinPairObj R`. -/
instance instInhabitedKleinPairObj (R : Type uR) [Field R] [CharZero R] :
    Inhabited (KleinPairObj R) :=
  ⟨glThreeSectorKleinObj R 1 1 1 true⟩

/-- Constructive witness object in `KleinPairObj ℝ`. -/
def witnessKleinPairObj : KleinPairObj ℝ :=
  glThreeSectorKleinObj ℝ 1 1 1 true

/-- Constructive witness morphism in `KleinPairObj ℝ`. -/
def witnessKleinPairHom : KleinPairHom witnessKleinPairObj witnessKleinPairObj :=
  KleinPairHom.id witnessKleinPairObj

end ComplementKlein

/-! ## Section 4: `GroupKleinPair`, `ofUnifiedCartan`, `ofTripotentFrame`, & Quotients -/

/-- Group-level Klein-Cartan pair `(G, H, θ)` with `θ : G ≃* G` involutive and `H ≤ Fix(θ)`. -/
structure GroupKleinPair where
  G : Type u
  [groupInst : Group G]
  H : Subgroup G
  θ : G ≃* G
  θ_invol : ∀ g : G, θ (θ g) = g
  H_fixed : ∀ h ∈ H, θ h = h

attribute [instance] GroupKleinPair.groupInst

/-- Equivariant homomorphism of `GroupKleinPair`s (`f : G₁ →* G₂`, `f(H₁) ≤ H₂`, `f ∘ θ₁ = θ₂ ∘ f`). -/
structure GroupKleinHom (K₁ K₂ : GroupKleinPair.{u}) where
  toMonoidHom : K₁.G →* K₂.G
  map_H : Subgroup.map toMonoidHom K₁.H ≤ K₂.H
  equivariant_θ : ∀ g : K₁.G, toMonoidHom (K₁.θ g) = K₂.θ (toMonoidHom g)

namespace GroupKleinHom

@[ext]
theorem ext {K₁ K₂ : GroupKleinPair.{u}} {f g : GroupKleinHom K₁ K₂}
    (h : f.toMonoidHom = g.toMonoidHom) : f = g := by
  cases f; cases g; simp only at h; subst h; rfl

def id (K : GroupKleinPair.{u}) : GroupKleinHom K K where
  toMonoidHom := MonoidHom.id K.G
  map_H := by simp
  equivariant_θ := fun _ => rfl

def comp {K₁ K₂ K₃ : GroupKleinPair.{u}}
    (f : GroupKleinHom K₁ K₂) (g : GroupKleinHom K₂ K₃) : GroupKleinHom K₁ K₃ where
  toMonoidHom := g.toMonoidHom.comp f.toMonoidHom
  map_H := by
    rw [← Subgroup.map_map]
    exact le_trans (Subgroup.map_mono f.map_H) g.map_H
  equivariant_θ := fun x => by
    simp only [MonoidHom.comp_apply]
    rw [f.equivariant_θ, g.equivariant_θ]

end GroupKleinHom

instance instCategoryGroupKleinPair :
    CategoryTheory.Category.{u, u + 1} GroupKleinPair.{u} where
  Hom K₁ K₂ := GroupKleinHom K₁ K₂
  id K := GroupKleinHom.id K
  comp f g := GroupKleinHom.comp f g
  id_comp _ := by apply GroupKleinHom.ext; ext x; rfl
  comp_id _ := by apply GroupKleinHom.ext; ext x; rfl
  assoc _ _ _ := by apply GroupKleinHom.ext; ext x; rfl

section O55GroupKleinPairs

private theorem splitMetric_transpose_local : (splitMetric : Mat55)ᵀ = splitMetric := by
  rw [splitMetric, Matrix.fromBlocks_transpose]
  simp

/-- `splitMetric` packaged as an element of `OrthogonalGroup55`. -/
def splitMetricO55 : OrthogonalGroup55 :=
  let M : O55Matrix := mat55EquivO55Matrix splitMetric
  have hsq : M * M = 1 := by
    dsimp [M]
    rw [← map_mul, splitMetric_sq, _root_.map_one]
  let g : GL10 := ⟨M, M, hsq, hsq⟩
  ⟨g, (mem_OrthogonalGroup55_iff_splitMetric g).mpr (by
    have hg : gl10ToSplitMat g = splitMetric := by
      change mat55EquivO55Matrix.symm (mat55EquivO55Matrix splitMetric) = splitMetric
      simp
    rw [hg, splitMetric_transpose_local, splitMetric_sq, one_mul])⟩

theorem splitMetricO55_sq : splitMetricO55 * splitMetricO55 = 1 := by
  apply Subtype.ext; apply Units.ext
  change mat55EquivO55Matrix splitMetric * mat55EquivO55Matrix splitMetric = 1
  rw [← map_mul, splitMetric_sq, _root_.map_one]

theorem gl10ToSplitMat_splitMetricO55 : gl10ToSplitMat splitMetricO55.1 = splitMetric := by
  change mat55EquivO55Matrix.symm (mat55EquivO55Matrix splitMetric) = splitMetric
  simp

/-- `Ad splitMetric` on `OrthogonalGroup55`. -/
def splitMetricConjAut : MulAut OrthogonalGroup55 :=
  MulAut.conj splitMetricO55

theorem splitMetricConjAut_involutive : Function.Involutive splitMetricConjAut := by
  intro g
  change splitMetricO55 * (splitMetricO55 * g * splitMetricO55⁻¹) * splitMetricO55⁻¹ = g
  have hinv : splitMetricO55⁻¹ = splitMetricO55 :=
    inv_eq_of_mul_eq_one_right splitMetricO55_sq
  rw [hinv]
  calc
    splitMetricO55 * (splitMetricO55 * g * splitMetricO55) * splitMetricO55
        = (splitMetricO55 * splitMetricO55) * g * (splitMetricO55 * splitMetricO55) := by group
    _ = g := by rw [splitMetricO55_sq, one_mul, mul_one]

theorem gl10ToSplitMat_splitMetricConjAut (g : OrthogonalGroup55) :
    gl10ToSplitMat (splitMetricConjAut g).1 = splitMetric * gl10ToSplitMat g.1 * splitMetric := by
  have hinv : splitMetricO55⁻¹ = splitMetricO55 :=
    inv_eq_of_mul_eq_one_right splitMetricO55_sq
  change gl10ToSplitMat (splitMetricO55 * g * splitMetricO55⁻¹).1 = _
  rw [hinv]
  change gl10ToSplitMat (splitMetricO55.1 * g.1 * splitMetricO55.1) = _
  rw [gl10ToSplitMat_mul, gl10ToSplitMat_mul, gl10ToSplitMat_splitMetricO55]

theorem mem_K_O5xO5_iff_fixed_splitMetricConjAut (g : OrthogonalGroup55) :
    g ∈ K_O5xO5 ↔ splitMetricConjAut g = g := by
  rw [mem_K_O5xO5_iff_commutes_splitMetric]
  constructor
  · intro hcomm
    apply Subtype.ext; apply Units.ext; apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (splitMetricConjAut g).1 = gl10ToSplitMat g.1
    rw [gl10ToSplitMat_splitMetricConjAut, ← hcomm, mul_assoc, splitMetric_sq, mul_one]
  · intro hfix
    have h := congrArg (fun x : OrthogonalGroup55 => gl10ToSplitMat x.1) hfix
    rw [gl10ToSplitMat_splitMetricConjAut] at h
    calc
      gl10ToSplitMat g.1 * splitMetric
          = splitMetric * (splitMetric * gl10ToSplitMat g.1 * splitMetric) := by
            rw [← mul_assoc, ← mul_assoc, splitMetric_sq, one_mul]
      _ = splitMetric * gl10ToSplitMat g.1 := by rw [h]

/-- Group-level Klein pair `(O(5,5), K_O5xO5, Ad splitMetric)`. -/
@[reducible]
def o55CompactGroupKleinPair : GroupKleinPair.{0} where
  G := OrthogonalGroup55
  H := K_O5xO5
  θ := splitMetricConjAut
  θ_invol := splitMetricConjAut_involutive
  H_fixed := fun g hg => (mem_K_O5xO5_iff_fixed_splitMetricConjAut g).mp hg

private theorem wittMetric_transpose_local : (wittMetric : Mat55)ᵀ = wittMetric := by
  rw [wittMetric, Matrix.fromBlocks_transpose]
  simp

private theorem wittMetric_anti_splitMetric :
    (wittMetric : Mat55)ᵀ * splitMetric * wittMetric = -splitMetric := by
  rw [wittMetric_transpose_local, wittMetric, splitMetric, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

private theorem wittMetric_conj_preserves_splitMetric {G : Mat55}
    (hG : Gᵀ * splitMetric * G = splitMetric) :
    (wittMetric * G * wittMetric)ᵀ * splitMetric * (wittMetric * G * wittMetric) =
      splitMetric := by
  calc
    (wittMetric * G * wittMetric)ᵀ * splitMetric * (wittMetric * G * wittMetric)
        = wittMetric * Gᵀ * (wittMetricᵀ * splitMetric * wittMetric) * G * wittMetric := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, wittMetric_transpose_local]
          noncomm_ring
    _ = wittMetric * Gᵀ * (-splitMetric) * G * wittMetric := by
          rw [wittMetric_anti_splitMetric]
    _ = -(wittMetric * (Gᵀ * splitMetric * G) * wittMetric) := by noncomm_ring
    _ = -(wittMetric * splitMetric * wittMetric) := by rw [hG]
    _ = -((wittMetric : Mat55)ᵀ * splitMetric * wittMetric) := by rw [wittMetric_transpose_local]
    _ = -(-splitMetric) := by rw [wittMetric_anti_splitMetric]
    _ = splitMetric := neg_neg splitMetric

private def wittConjOrth (g : OrthogonalGroup55) : OrthogonalGroup55 :=
  let G : Mat55 := gl10ToSplitMat g.1
  let Gi : Mat55 := gl10ToSplitMat (g.1)⁻¹
  let M : Mat55 := wittMetric * G * wittMetric
  let Minv : Mat55 := wittMetric * Gi * wittMetric
  have hGGi : G * Gi = 1 := gl10ToSplitMat_mul_inv g.1
  have hGiG : Gi * G = 1 := gl10ToSplitMat_inv_mul g.1
  have hmul : M * Minv = 1 := by
    dsimp [M, Minv]
    calc
      (wittMetric * G * wittMetric) * (wittMetric * Gi * wittMetric)
          = wittMetric * G * (wittMetric * wittMetric) * Gi * wittMetric := by noncomm_ring
      _ = wittMetric * (G * Gi) * wittMetric := by rw [wittMetric_sq, mul_one]; noncomm_ring
      _ = wittMetric * wittMetric := by rw [hGGi, mul_one]
      _ = 1 := wittMetric_sq
  have hinvMul : Minv * M = 1 := by
    dsimp [M, Minv]
    calc
      (wittMetric * Gi * wittMetric) * (wittMetric * G * wittMetric)
          = wittMetric * Gi * (wittMetric * wittMetric) * G * wittMetric := by noncomm_ring
      _ = wittMetric * (Gi * G) * wittMetric := by rw [wittMetric_sq, mul_one]; noncomm_ring
      _ = wittMetric * wittMetric := by rw [hGiG, mul_one]
      _ = 1 := wittMetric_sq
  let gl : GL10 := ⟨mat55EquivO55Matrix M, mat55EquivO55Matrix Minv,
    by rw [← map_mul, hmul, _root_.map_one], by rw [← map_mul, hinvMul, _root_.map_one]⟩
  ⟨gl, (mem_OrthogonalGroup55_iff_splitMetric gl).mpr (by
    have hgl : gl10ToSplitMat gl = M := by
      change mat55EquivO55Matrix.symm (mat55EquivO55Matrix M) = M; simp
    rw [hgl]
    exact wittMetric_conj_preserves_splitMetric ((mem_OrthogonalGroup55_iff_splitMetric g.1).mp g.2))⟩

private theorem gl10ToSplitMat_wittConjOrth (g : OrthogonalGroup55) :
    gl10ToSplitMat (wittConjOrth g).1 = wittMetric * gl10ToSplitMat g.1 * wittMetric := by
  change mat55EquivO55Matrix.symm
    (mat55EquivO55Matrix (wittMetric * gl10ToSplitMat g.1 * wittMetric)) = _
  simp

/-- Outer involutive automorphism `Ad paraKahlerK` (`wittMetric` conjugation) on `OrthogonalGroup55`. -/
def paraKahlerConjAut : MulAut OrthogonalGroup55 where
  toFun := wittConjOrth
  invFun := wittConjOrth
  left_inv g := by
    apply Subtype.ext; apply Units.ext; apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (wittConjOrth (wittConjOrth g)).1 = gl10ToSplitMat g.1
    rw [gl10ToSplitMat_wittConjOrth, gl10ToSplitMat_wittConjOrth]
    calc
      wittMetric * (wittMetric * gl10ToSplitMat g.1 * wittMetric) * wittMetric
          = (wittMetric * wittMetric) * gl10ToSplitMat g.1 * (wittMetric * wittMetric) := by
            noncomm_ring
      _ = gl10ToSplitMat g.1 := by rw [wittMetric_sq, one_mul, mul_one]
  right_inv g := by
    apply Subtype.ext; apply Units.ext; apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (wittConjOrth (wittConjOrth g)).1 = gl10ToSplitMat g.1
    rw [gl10ToSplitMat_wittConjOrth, gl10ToSplitMat_wittConjOrth]
    calc
      wittMetric * (wittMetric * gl10ToSplitMat g.1 * wittMetric) * wittMetric
          = (wittMetric * wittMetric) * gl10ToSplitMat g.1 * (wittMetric * wittMetric) := by
            noncomm_ring
      _ = gl10ToSplitMat g.1 := by rw [wittMetric_sq, one_mul, mul_one]
  map_mul' g h := by
    apply Subtype.ext; apply Units.ext; apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (wittConjOrth (g * h)).1 =
      gl10ToSplitMat (wittConjOrth g * wittConjOrth h).1
    rw [gl10ToSplitMat_wittConjOrth,
      show (wittConjOrth g * wittConjOrth h).1 = (wittConjOrth g).1 * (wittConjOrth h).1 from rfl,
      gl10ToSplitMat_mul, gl10ToSplitMat_wittConjOrth, gl10ToSplitMat_wittConjOrth,
      show (g * h).1 = g.1 * h.1 from rfl, gl10ToSplitMat_mul]
    calc
      wittMetric * (gl10ToSplitMat g.1 * gl10ToSplitMat h.1) * wittMetric
          = wittMetric * gl10ToSplitMat g.1 * (wittMetric * wittMetric) *
              gl10ToSplitMat h.1 * wittMetric := by rw [wittMetric_sq, mul_one]; noncomm_ring
      _ = (wittMetric * gl10ToSplitMat g.1 * wittMetric) *
            (wittMetric * gl10ToSplitMat h.1 * wittMetric) := by noncomm_ring

private theorem v55EquivSplitVec_paraKahlerK_local (v : V55) :
    v55EquivSplitVec (paraKahlerK v) = wittMetric *ᵥ v55EquivSplitVec v := by
  ext s
  rcases s with i | i <;>
    simp [v55EquivSplitVec, paraKahlerK, wittMetric, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]

private theorem v55EquivSplitVec_gl10ToLinearEquiv55_local (h : GL10) (v : V55) :
    v55EquivSplitVec (gl10ToLinearEquiv55 h v) = gl10ToSplitMat h *ᵥ v55EquivSplitVec v := by
  have h10 : v55EquivFin10 (gl10ToLinearEquiv55 h v) = (h : O55Matrix) *ᵥ v55EquivFin10 v := by
    simp [gl10ToLinearEquiv55, LinearMap.GeneralLinearGroup.generalLinearEquiv]
  have hv_eq : v55EquivFin10 v = splitVecEquivFin10 (v55EquivSplitVec v) := rfl
  have hsplit : splitVecEquivFin10 (v55EquivSplitVec (gl10ToLinearEquiv55 h v)) =
      splitVecEquivFin10 (gl10ToSplitMat h *ᵥ v55EquivSplitVec v) := by
    calc
      splitVecEquivFin10 (v55EquivSplitVec (gl10ToLinearEquiv55 h v))
          = v55EquivFin10 (gl10ToLinearEquiv55 h v) := rfl
      _ = (h : O55Matrix) *ᵥ v55EquivFin10 v := h10
      _ = mat55EquivO55Matrix (gl10ToSplitMat h) *ᵥ splitVecEquivFin10 (v55EquivSplitVec v) := by
            rw [hv_eq]; simp [gl10ToSplitMat]
      _ = splitVecEquivFin10 (gl10ToSplitMat h *ᵥ v55EquivSplitVec v) :=
            mat55EquivO55Matrix_mulVec (gl10ToSplitMat h) (v55EquivSplitVec v)
  exact splitVecEquivFin10.injective hsplit

theorem mem_GL5_paraKahler_Levi_iff_fixed (g : OrthogonalGroup55) :
    g ∈ GL5_paraKahler_Levi ↔ paraKahlerConjAut g = g := by
  rw [mem_GL5_paraKahler_Levi_iff]
  have hcomm_iff :
      (∀ v : V55, gl10ToLinearEquiv55 g.1 (paraKahlerK v) =
        paraKahlerK (gl10ToLinearEquiv55 g.1 v)) ↔
      gl10ToSplitMat g.1 * wittMetric = wittMetric * gl10ToSplitMat g.1 := by
    constructor
    · intro hcomm
      ext s t
      have hv := congrFun (congrArg v55EquivSplitVec
        (hcomm (v55EquivSplitVec.symm (Pi.single t (1 : ℝ))))) s
      rw [v55EquivSplitVec_gl10ToLinearEquiv55_local, v55EquivSplitVec_paraKahlerK_local,
        v55EquivSplitVec_paraKahlerK_local, v55EquivSplitVec_gl10ToLinearEquiv55_local,
        v55EquivSplitVec.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hv
      simpa [Matrix.mulVec_single] using hv
    · intro hsplit v
      apply v55EquivSplitVec.injective
      rw [v55EquivSplitVec_gl10ToLinearEquiv55_local, v55EquivSplitVec_paraKahlerK_local,
        v55EquivSplitVec_paraKahlerK_local, v55EquivSplitVec_gl10ToLinearEquiv55_local,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsplit]
  rw [hcomm_iff]
  constructor
  · intro hcomm
    apply Subtype.ext; apply Units.ext; apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (wittConjOrth g).1 = gl10ToSplitMat g.1
    rw [gl10ToSplitMat_wittConjOrth, ← hcomm, mul_assoc, wittMetric_sq, mul_one]
  · intro hfix
    have h := congrArg (fun x : OrthogonalGroup55 => gl10ToSplitMat x.1) hfix
    change gl10ToSplitMat (wittConjOrth g).1 = gl10ToSplitMat g.1 at h
    rw [gl10ToSplitMat_wittConjOrth] at h
    calc
      gl10ToSplitMat g.1 * wittMetric
          = wittMetric * (wittMetric * gl10ToSplitMat g.1 * wittMetric) := by
            rw [← mul_assoc, ← mul_assoc, wittMetric_sq, one_mul]
      _ = wittMetric * gl10ToSplitMat g.1 := by rw [h]

/-- Group-level Klein pair `(O(5,5), GL5_paraKahler_Levi, Ad paraKahlerK)`. -/
@[reducible]
def o55LeviGroupKleinPair : GroupKleinPair.{0} where
  G := OrthogonalGroup55
  H := GL5_paraKahler_Levi
  θ := paraKahlerConjAut
  θ_invol := fun g => paraKahlerConjAut.left_inv g
  H_fixed := fun g hg => (mem_GL5_paraKahler_Levi_iff_fixed g).mp hg

/-- Complex-structure obstruction witness on `o55CompactGroupKleinPair` and `o55LeviGroupKleinPair`. -/
theorem o55_group_klein_no_complex_structure :
    (¬ ∃ J : Mat55, Jᵀ * splitMetric * J = splitMetric ∧ J * J = -1) ∧
    (¬ ∃ J : o55CompactGroupKleinPair.G,
      (((J : OrthogonalGroup55) : GL10) : O55Matrix) *
        (((J : OrthogonalGroup55) : GL10) : O55Matrix) = -1) ∧
    (¬ ∃ J : o55LeviGroupKleinPair.H,
      ((((J : o55LeviGroupKleinPair.H) : OrthogonalGroup55) : GL10) : O55Matrix) *
        ((((J : o55LeviGroupKleinPair.H) : OrthogonalGroup55) : GL10) : O55Matrix) = -1) := by
  refine ⟨no_orthogonal_complex_structure_55,
    no_orthogonal_complex_structure_orthogonalGroup55, ?_⟩
  rintro ⟨⟨J, _⟩, hJ⟩
  exact no_orthogonal_complex_structure_orthogonalGroup55 ⟨J, hJ⟩

/-- Constructive `Inhabited` instance for `GroupKleinPair`. -/
instance instInhabitedGroupKleinPair : Inhabited GroupKleinPair :=
  ⟨o55CompactGroupKleinPair⟩

/-- Constructive witness morphism in `GroupKleinPair`. -/
def witnessGroupKleinHom : GroupKleinHom o55CompactGroupKleinPair o55CompactGroupKleinPair :=
  GroupKleinHom.id o55CompactGroupKleinPair

end O55GroupKleinPairs

/-! ### Constructors `KleinPairObj.ofUnifiedCartan` & `KleinPairObj.ofTripotentFrame` -/

/-- Construct a `KleinPairObj ℝ` from any `U : UnifiedCartanStructure A`.
When `U.ε = 1` (`I₀² = 1`), `Pp = (1/2) • (1 + I₀)`, `Pm = 0`, `Γ₅ = I₀`, `grade0 = cartanK`,
and `gradeP1 + gradeM1 = cartanP`; when `U.ε ≠ 1` (e.g. `ε = -1`), uses the trivial-grade
`(Pp = 0, Pm = 0)` frame with `θ = U.theta` and `H = Fix(θ)`. -/
@[reducible]
def KleinPairObj.ofUnifiedCartan {A : Type uA} [Ring A] [Algebra ℝ A]
    (U : UnifiedCartanStructure A) (isSuper : Bool := false) : KleinPairObj.{0, uA} ℝ where
  A := A
  G := ⊤
  H := LinearMap.ker (U.toCartanInvolution.θ.toLinearMap - LinearMap.id)
  H_le_G := fun _ _ => Submodule.mem_top
  θ := U.toCartanInvolution.θ.toLinearMap
  θ_involutive := U.theta_involutive
  θ_maps_G := fun _ => Submodule.mem_top
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  tripotent :=
    if hε : U.ε = 1 then
      { Pp := (1 / 2 : ℝ) • (1 + U.I₀)
        Pm := 0
        hpp := by
          have hI : U.I₀ * U.I₀ = 1 := by rw [U.I₀_sq, hε, one_smul]
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          have h2 : (1 + U.I₀) * (1 + U.I₀) = (2 : ℝ) • (1 + U.I₀) := by
            calc
              (1 + U.I₀) * (1 + U.I₀) = 1 + U.I₀ + U.I₀ + U.I₀ * U.I₀ := by noncomm_ring
              _ = 1 + U.I₀ + U.I₀ + 1 := by rw [hI]
              _ = (2 : ℝ) • (1 + U.I₀) := by rw [two_smul]; abel
          rw [h2, smul_smul]
          norm_num
        hmm := zero_mul 0
        hpm := mul_zero _
        hmp := zero_mul _ }
    else default
  isSuperalgebra := isSuper
  ad_J_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top
  θ_compat_bracket := fun p q {x y} _ _ _ _ => by
    unfold gradedBracket SupergradedBracket.superBracket
      SupergradedBracket.anticommutator SupergradedBracket.commutator
    cases isSuper <;> cases p <;> cases q <;>
      simp only [Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true,
        AlgHom.toLinearMap_apply, map_add, map_sub, map_mul]

theorem KleinPairObj.ofUnifiedCartan_eps_one {A : Type uA} [Ring A] [Algebra ℝ A]
    (U : UnifiedCartanStructure A) (hε : U.ε = 1) (isSuper : Bool := false) (X : A) :
    let K := KleinPairObj.ofUnifiedCartan U isSuper
    let F := _root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame K.tripotent
    F.Gamma5 = U.I₀ ∧
    F.grade0 X = U.cartanK X ∧
    F.gradeP1 X + F.gradeM1 X = U.cartanP X ∧
    (X ∈ K.H ↔ U.theta X = X) := by
  intro K F
  have hPp : F.Pp = (1 / 2 : ℝ) • (1 + U.I₀) := by
    dsimp [F, K, KleinPairObj.ofUnifiedCartan,
      _root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame]
    split_ifs
    rfl
  have hPm : F.Pm = 0 := by
    dsimp [F, K, KleinPairObj.ofUnifiedCartan,
      _root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame]
    split_ifs
    rfl
  have hP0 : F.P0 = (1 / 2 : ℝ) • (1 - U.I₀) := by
    unfold SplitPeirceFrame.P0
    rw [hPp, hPm, sub_zero]
    have hhalf : (1 : A) = (1 / 2 : ℝ) • (1 : A) + (1 / 2 : ℝ) • (1 : A) := by
      rw [← add_smul, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul]
    conv_lhs => arg 1; rw [hhalf]
    rw [smul_add, smul_sub]
    abel
  have hG5 : F.Gamma5 = U.I₀ := by
    unfold SplitPeirceFrame.Gamma5
    rw [hPp, hPm, hP0, add_zero, smul_add, smul_sub]
    calc
      ((1 / 2 : ℝ) • (1 : A) + (1 / 2 : ℝ) • U.I₀) -
          ((1 / 2 : ℝ) • (1 : A) - (1 / 2 : ℝ) • U.I₀)
          = (1 / 2 : ℝ) • U.I₀ + (1 / 2 : ℝ) • U.I₀ := by abel
      _ = (1 / 2 + 1 / 2 : ℝ) • U.I₀ := (add_smul _ _ _).symm
      _ = U.I₀ := by norm_num
  have hth : U.theta X = U.I₀ * X * U.I₀ := by
    unfold UnifiedCartanStructure.theta
    rw [hε, one_smul]
  have hgr0 : F.grade0 X = U.cartanK X := by
    unfold SplitPeirceFrame.grade0 UnifiedCartanStructure.cartanK
    rw [hPp, hP0, hPm, zero_mul, zero_mul, add_zero, hth]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hmul1 : (1 + U.I₀) * X * (1 + U.I₀) = X + U.I₀ * X + X * U.I₀ + U.I₀ * X * U.I₀ := by
      noncomm_ring
    have hmul2 : (1 - U.I₀) * X * (1 - U.I₀) = X - U.I₀ * X - X * U.I₀ + U.I₀ * X * U.I₀ := by
      noncomm_ring
    rw [hmul1, hmul2, ← smul_add]
    have hsum : (X + U.I₀ * X + X * U.I₀ + U.I₀ * X * U.I₀) +
        (X - U.I₀ * X - X * U.I₀ + U.I₀ * X * U.I₀) =
        (2 : ℝ) • (X + U.I₀ * X * U.I₀) := by
      rw [two_smul]; abel
    rw [hsum, smul_smul]
    norm_num
  have hgr1 : F.gradeP1 X + F.gradeM1 X = U.cartanP X := by
    unfold SplitPeirceFrame.gradeP1 SplitPeirceFrame.gradeM1 UnifiedCartanStructure.cartanP
    rw [hPp, hP0, hPm, hth]
    simp only [zero_mul, mul_zero, add_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, smul_zero]
    have hmul1 : (1 + U.I₀) * X * (1 - U.I₀) = X + U.I₀ * X - X * U.I₀ - U.I₀ * X * U.I₀ := by
      noncomm_ring
    have hmul2 : (1 - U.I₀) * X * (1 + U.I₀) = X - U.I₀ * X + X * U.I₀ - U.I₀ * X * U.I₀ := by
      noncomm_ring
    rw [hmul1, hmul2, ← smul_add]
    have hsum : (X + U.I₀ * X - X * U.I₀ - U.I₀ * X * U.I₀) +
        (X - U.I₀ * X + X * U.I₀ - U.I₀ * X * U.I₀) =
        (2 : ℝ) • (X - U.I₀ * X * U.I₀) := by
      rw [two_smul]; abel
    rw [hsum, smul_smul]
    norm_num
  refine ⟨hG5, hgr0, hgr1, ?_⟩
  change X ∈ LinearMap.ker (U.toCartanInvolution.θ.toLinearMap - LinearMap.id) ↔ U.theta X = X
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
    UnifiedCartanStructure.toCartanInvolution_apply, LinearMap.id_apply, sub_eq_zero]

/-- Construct a `KleinPairObj R` from any `F : TripotentFrame A` and `ad_J`-invariant
graded Lie/superalgebra `G : Submodule R A`, with `θ(x) = Γ₅ x Γ₅` and `H = G ∩ Fix(θ)`. -/
@[reducible]
def KleinPairObj.ofTripotentFrame {R : Type uR} [Field R] [CharZero R]
    {A : Type uA} [Ring A] [Algebra R A]
    (F : TripotentFrame A) (G : Submodule R A) (isSuper : Bool)
    (ad_J_mem : ∀ {x : A}, x ∈ G → SupergradedBracket.commutator F.J x ∈ G)
    (bracket_mem : ∀ (p q : Bool) {x y : A},
      x ∈ G → y ∈ G →
      parityCond (_root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame F) p x →
      parityCond (_root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame F) q y →
      gradedBracket isSuper p q x y ∈ G) : KleinPairObj.{uR, uA} R where
  A := A
  G := G
  H := G ⊓ LinearMap.ker (gamma5Theta R
    (_root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame F) - LinearMap.id)
  H_le_G := inf_le_left
  θ := gamma5Theta R
    (_root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame F)
  θ_involutive := gamma5Theta_involutive R
    (_root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame F)
  θ_maps_G := fun {x} hx => by
    have hgr := grades_mem_of_ad_J_mem (R := R) F G ad_J_mem hx
    change (_root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame F).Gamma5 * x *
      (_root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame F).Gamma5 ∈ G
    rw [(_root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame F).Gamma5_conj_eq_graded_sign x]
    exact G.add_mem (G.sub_mem (G.add_mem (G.sub_mem hgr.1 hgr.2.1) hgr.2.2.1) hgr.2.2.2.1)
      hgr.2.2.2.2
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  tripotent := F
  isSuperalgebra := isSuper
  ad_J_mem := ad_J_mem
  bracket_mem := bracket_mem
  θ_compat_bracket := fun p q {x y} _ _ _ _ =>
    gamma5Theta_compat_bracket R
      (_root_.InfoGeometry.Categorical.KleinPairFiveGradedFunctor.ofTripotentFrame F) isSuper p q x y

/-! ### Surjective Quotient Morphisms in `KleinPairObj R` -/

section SurjectiveQuotients

variable {R : Type uR} [Field R] [CharZero R]

private def prodTripotent {A B : Type uA} [Ring A] [Ring B]
    (F₁ : TripotentFrame A) (F₂ : TripotentFrame B) : TripotentFrame (A × B) where
  Pp := (F₁.Pp, F₂.Pp)
  Pm := (F₁.Pm, F₂.Pm)
  hpp := Prod.ext F₁.hpp F₂.hpp
  hmm := Prod.ext F₁.hmm F₂.hmm
  hpm := Prod.ext F₁.hpm F₂.hpm
  hmp := Prod.ext F₁.hmp F₂.hmp

/-- Direct product `K₁ × K₂` in `KleinPairObj R` for compatible `isSuperalgebra` tags. -/
@[reducible]
def kleinPairProd (K₁ K₂ : KleinPairObj.{uR, uA} R)
    (hsuper : K₁.isSuperalgebra = K₂.isSuperalgebra) : KleinPairObj.{uR, uA} R where
  A := K₁.A × K₂.A
  G := K₁.G.prod K₂.G
  H := K₁.H.prod K₂.H
  H_le_G := fun _ hx => ⟨K₁.H_le_G hx.1, K₂.H_le_G hx.2⟩
  θ := K₁.θ.prodMap K₂.θ
  θ_involutive := fun x => Prod.ext (K₁.θ_involutive x.1) (K₂.θ_involutive x.2)
  θ_maps_G := fun hx => ⟨K₁.θ_maps_G hx.1, K₂.θ_maps_G hx.2⟩
  H_fixed := fun hx => Prod.ext (K₁.H_fixed hx.1) (K₂.H_fixed hx.2)
  tripotent := prodTripotent K₁.tripotent K₂.tripotent
  isSuperalgebra := K₁.isSuperalgebra
  ad_J_mem := fun hx => ⟨K₁.ad_J_mem hx.1, K₂.ad_J_mem hx.2⟩
  bracket_mem := fun p q {x y} hx hy hp hq => by
    have hfst : (gradedBracket K₁.isSuperalgebra p q x y).1 =
        gradedBracket K₁.isSuperalgebra p q x.1 y.1 := by
      cases K₁.isSuperalgebra <;> cases p <;> cases q <;> rfl
    have hsnd : (gradedBracket K₁.isSuperalgebra p q x y).2 =
        gradedBracket K₂.isSuperalgebra p q x.2 y.2 := by
      rw [hsuper]
      cases K₂.isSuperalgebra <;> cases p <;> cases q <;> rfl
    have hp1 : parityCond (ofTripotentFrame K₁.tripotent) p x.1 := by
      unfold parityCond at hp ⊢
      cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      · exact congrArg Prod.fst hp
      · exact congrArg Prod.fst hp
    have hq1 : parityCond (ofTripotentFrame K₁.tripotent) q y.1 := by
      unfold parityCond at hq ⊢
      cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
      · exact congrArg Prod.fst hq
      · exact congrArg Prod.fst hq
    have hp2 : parityCond (ofTripotentFrame K₂.tripotent) p x.2 := by
      unfold parityCond at hp ⊢
      cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢
      · exact congrArg Prod.snd hp
      · exact congrArg Prod.snd hp
    have hq2 : parityCond (ofTripotentFrame K₂.tripotent) q y.2 := by
      unfold parityCond at hq ⊢
      cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
      · exact congrArg Prod.snd hq
      · exact congrArg Prod.snd hq
    refine ⟨?_, ?_⟩
    · rw [hfst]
      exact K₁.bracket_mem p q hx.1 hy.1 hp1 hq1
    · rw [hsnd]
      exact K₂.bracket_mem p q hx.2 hy.2 hp2 hq2
  θ_compat_bracket := fun p q {x y} hx hy hp hq => by
    have hfst : (gradedBracket K₁.isSuperalgebra p q x y).1 =
        gradedBracket K₁.isSuperalgebra p q x.1 y.1 := by
      cases K₁.isSuperalgebra <;> cases p <;> cases q <;> rfl
    have hsnd : (gradedBracket K₁.isSuperalgebra p q x y).2 =
        gradedBracket K₂.isSuperalgebra p q x.2 y.2 := by
      rw [hsuper]
      cases K₂.isSuperalgebra <;> cases p <;> cases q <;> rfl
    have hp1 : parityCond (ofTripotentFrame K₁.tripotent) p x.1 := by
      unfold parityCond at hp ⊢
      cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;>
        exact congrArg Prod.fst hp
    have hq1 : parityCond (ofTripotentFrame K₁.tripotent) q y.1 := by
      unfold parityCond at hq ⊢
      cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢ <;>
        exact congrArg Prod.fst hq
    have hp2 : parityCond (ofTripotentFrame K₂.tripotent) p x.2 := by
      unfold parityCond at hp ⊢
      cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;>
        exact congrArg Prod.snd hp
    have hq2 : parityCond (ofTripotentFrame K₂.tripotent) q y.2 := by
      unfold parityCond at hq ⊢
      cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢ <;>
        exact congrArg Prod.snd hq
    apply Prod.ext
    · change K₁.θ (gradedBracket K₁.isSuperalgebra p q x y).1 =
        (gradedBracket K₁.isSuperalgebra p q (K₁.θ.prodMap K₂.θ x) (K₁.θ.prodMap K₂.θ y)).1
      rw [hfst, K₁.θ_compat_bracket p q hx.1 hy.1 hp1 hq1]
      cases K₁.isSuperalgebra <;> cases p <;> cases q <;> rfl
    · change K₂.θ (gradedBracket K₁.isSuperalgebra p q x y).2 =
        (gradedBracket K₁.isSuperalgebra p q (K₁.θ.prodMap K₂.θ x) (K₁.θ.prodMap K₂.θ y)).2
      rw [hsnd, K₂.θ_compat_bracket p q hx.2 hy.2 hp2 hq2, hsuper]
      cases K₂.isSuperalgebra <;> cases p <;> cases q <;> rfl

/-- Canonical surjective quotient morphism `(K₁ × K₂) ↠ K₁` in `KleinPairObj R`. -/
def kleinPairFstHom (K₁ K₂ : KleinPairObj.{uR, uA} R)
    (hsuper : K₁.isSuperalgebra = K₂.isSuperalgebra) :
    kleinPairProd K₁ K₂ hsuper ⟶ K₁ where
  toNonUnitalAlgHom := NonUnitalAlgHom.fst R K₁.A K₂.A
  map_G := fun hx => hx.1
  map_H := fun hx => hx.1
  equivariant_theta := fun _ => rfl
  compat_J := fun _ => rfl
  compat_bracket := fun p q {x y} _ _ _ _ => by
    change (gradedBracket K₁.isSuperalgebra p q x y).1 = _
    cases K₁.isSuperalgebra <;> cases p <;> cases q <;> rfl

/-- Canonical surjective quotient morphism `(K₁ × K₂) ↠ K₂` in `KleinPairObj R`. -/
def kleinPairSndHom (K₁ K₂ : KleinPairObj.{uR, uA} R)
    (hsuper : K₁.isSuperalgebra = K₂.isSuperalgebra) :
    kleinPairProd K₁ K₂ hsuper ⟶ K₂ where
  toNonUnitalAlgHom := NonUnitalAlgHom.snd R K₁.A K₂.A
  map_G := fun hx => hx.2
  map_H := fun hx => hx.2
  equivariant_theta := fun _ => rfl
  compat_J := fun _ => rfl
  compat_bracket := fun p q {x y} _ _ _ _ => by
    change (gradedBracket K₁.isSuperalgebra p q x y).2 = _
    rw [hsuper]
    cases K₂.isSuperalgebra <;> cases p <;> cases q <;> rfl

theorem kleinPairFstHom_surjective (K₁ K₂ : KleinPairObj.{uR, uA} R)
    (hsuper : K₁.isSuperalgebra = K₂.isSuperalgebra) :
    Function.Surjective (kleinPairFstHom K₁ K₂ hsuper).toNonUnitalAlgHom ∧
    Set.SurjOn (kleinPairFstHom K₁ K₂ hsuper).toNonUnitalAlgHom
      (kleinPairProd K₁ K₂ hsuper).G K₁.G ∧
    Set.SurjOn (kleinPairFstHom K₁ K₂ hsuper).toNonUnitalAlgHom
      (kleinPairProd K₁ K₂ hsuper).H K₁.H := by
  refine ⟨fun x => ⟨(x, 0), rfl⟩, fun x hx => ⟨(x, 0), ⟨hx, K₂.G.zero_mem⟩, rfl⟩,
    fun x hx => ⟨(x, 0), ⟨hx, K₂.H.zero_mem⟩, rfl⟩⟩

theorem kleinPairSndHom_surjective (K₁ K₂ : KleinPairObj.{uR, uA} R)
    (hsuper : K₁.isSuperalgebra = K₂.isSuperalgebra) :
    Function.Surjective (kleinPairSndHom K₁ K₂ hsuper).toNonUnitalAlgHom ∧
    Set.SurjOn (kleinPairSndHom K₁ K₂ hsuper).toNonUnitalAlgHom
      (kleinPairProd K₁ K₂ hsuper).G K₂.G ∧
    Set.SurjOn (kleinPairSndHom K₁ K₂ hsuper).toNonUnitalAlgHom
      (kleinPairProd K₁ K₂ hsuper).H K₂.H := by
  refine ⟨fun x => ⟨(0, x), rfl⟩, fun x hx => ⟨(0, x), ⟨K₁.G.zero_mem, hx⟩, rfl⟩,
    fun x hx => ⟨(0, x), ⟨K₁.H.zero_mem, hx⟩, rfl⟩⟩

end SurjectiveQuotients

/-! ## Section 5: Concrete Inclusion 1 — `so(4,2) ↪ so(5,5)` (`(1|4|1) ↪ (1|8|1)` + `(4|2|4)` Bridge) -/

section SO24IntoSO55

/-- `(1|8|1)` index equivalence onto `Fin 10`, isolating `{0, 5}` as the conformal null
pair `(Pp, Pm)` and `{1, 2, 3, 4, 6, 7, 8, 9}` as the `Fin 8` core. -/
def idx181ToFin10 : ThreeSectorIdx 1 8 1 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl 0) => 1
    | Sum.inr (Sum.inl 1) => 2
    | Sum.inr (Sum.inl 2) => 3
    | Sum.inr (Sum.inl 3) => 4
    | Sum.inr (Sum.inl 4) => 6
    | Sum.inr (Sum.inl 5) => 7
    | Sum.inr (Sum.inl 6) => 8
    | Sum.inr (Sum.inl 7) => 9
    | Sum.inr (Sum.inr _) => 5
  invFun k := match k with
    | 0 => Sum.inl 0
    | 1 => Sum.inr (Sum.inl 0)
    | 2 => Sum.inr (Sum.inl 1)
    | 3 => Sum.inr (Sum.inl 2)
    | 4 => Sum.inr (Sum.inl 3)
    | 5 => Sum.inr (Sum.inr 0)
    | 6 => Sum.inr (Sum.inl 4)
    | 7 => Sum.inr (Sum.inl 5)
    | 8 => Sum.inr (Sum.inl 6)
    | 9 => Sum.inr (Sum.inl 7)
  left_inv s := by
    rcases s with i | (i | i) <;> fin_cases i <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Core index embedding `Fin 4 ↪ Fin 8` mapping `{1, 7, 8, 9}` into `{1, 2, 3, 4, 6, 7, 8, 9}`. -/
def coreEmbed4To8 : Fin 4 → Fin 8
  | 0 => 0
  | 1 => 5
  | 2 => 6
  | 3 => 7

theorem coreEmbed4To8_injective : Function.Injective coreEmbed4To8 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [coreEmbed4To8] at hij ⊢

/-- Split core morphism `coreSplit_4_8 : ⟨4⟩ ⟶ ⟨8⟩` in `CoreSplitCat ℝ`. -/
def coreSplit_4_8 : CoreSplitHom (⟨4⟩ : CoreSplitCat ℝ) ⟨8⟩ where
  u := Matrix.of fun i j => if i = coreEmbed4To8 j then (1 : ℝ) else 0
  v := Matrix.of fun i j => if coreEmbed4To8 i = j then (1 : ℝ) else 0
  split := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (coreEmbed4To8 i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : coreEmbed4To8 i ≠ coreEmbed4To8 j :=
          fun h => hij (coreEmbed4To8_injective h)
        simp [hij, hne]
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- `(4,4)` core diagonal metric `diag(+1,+1,+1,+1, -1,-1,-1,-1)` on `Fin 8`. -/
def diag44 : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.diagonal fun k => if k.val < 4 then 1 else -1

/-- `(1,3)` core diagonal metric `diag(+1, -1, -1, -1)` on `Fin 4`. -/
def diag13 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal fun k => if k = 0 then 1 else -1

lemma diag44_sq : diag44 * diag44 = 1 := by
  rw [diag44, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma diag13_sq : diag13 * diag13 = 1 := by
  rw [diag13, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma diag44_transpose : diag44ᵀ = diag44 := by simp [diag44]
lemma diag13_transpose : diag13ᵀ = diag13 := by simp [diag13]

lemma diag44_mul_coreSplit_u : diag44 * coreSplit_4_8.u = coreSplit_4_8.u * diag13 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag44, diag13, coreSplit_4_8, coreEmbed4To8, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma coreSplit_v_mul_diag44 : coreSplit_4_8.v * diag44 = diag13 * coreSplit_4_8.v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag44, diag13, coreSplit_4_8, coreEmbed4To8, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- `(1|8|1)` Witt metric for `so(5,5)` (`u₊ = e₀ + e₅, u₋ = (e₀ - e₅)/2`). -/
def G181 : GLThreeSector 1 8 1 ℝ :=
  block3 0 0 1 0 diag44 0 1 0 0

/-- `(1|4|1)` Witt metric for `so(4,2)` (`u₊ = e₀ + e₅, u₋ = (e₀ - e₅)/2`). -/
def G141 : GLThreeSector 1 4 1 ℝ :=
  block3 0 0 1 0 diag13 0 1 0 0

/-- `splitMetric` (`Ad J55`) expressed in the `(1|8|1)` Witt basis. -/
def C181 : GLThreeSector 1 8 1 ℝ :=
  block3 0 0 ((1 / 2 : ℝ) • 1) 0 diag44 0 ((2 : ℝ) • 1) 0 0

/-- `splitMetric` restricted to `S24` in the `(1|4|1)` Witt basis. -/
def C141 : GLThreeSector 1 4 1 ℝ :=
  block3 0 0 ((1 / 2 : ℝ) • 1) 0 diag13 0 ((2 : ℝ) • 1) 0 0

lemma C181_sq : C181 * C181 = 1 := by
  unfold C181
  rw [block3_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero, add_zero, zero_add,
    diag44_sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  norm_num

lemma C141_sq : C141 * C141 = 1 := by
  unfold C141
  rw [block3_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero, add_zero, zero_add,
    diag13_sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  norm_num

lemma G181_mul_C181_eq_C181_transpose_mul_G181 : G181 * C181 = C181ᵀ * G181 := by
  unfold G181 C181
  rw [block3_transpose, block3_mul, block3_mul]
  simp only [Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_one,
    diag44_transpose, diag44_sq, Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

lemma G141_mul_C141_eq_C141_transpose_mul_G141 : G141 * C141 = C141ᵀ * G141 := by
  unfold G141 C141
  rw [block3_transpose, block3_mul, block3_mul]
  simp only [Matrix.transpose_zero, Matrix.transpose_smul, Matrix.transpose_one,
    diag13_transpose, diag13_sq, Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

/-- Conjugation by `C181` (`Ad splitMetric` in `(1|8|1)`) swaps `Pp ↔ Pm` (`dualSwap`)
while fixing `P0` and `Gamma5`. -/
theorem C181_conj_dualSwap :
    C181 * (threeSectorFrame 1 8 1 ℝ).Pp * C181 = (threeSectorFrame 1 8 1 ℝ).dualSwap.Pp ∧
    C181 * (threeSectorFrame 1 8 1 ℝ).Pm * C181 = (threeSectorFrame 1 8 1 ℝ).dualSwap.Pm ∧
    C181 * (threeSectorFrame 1 8 1 ℝ).P0 * C181 = (threeSectorFrame 1 8 1 ℝ).dualSwap.P0 ∧
    C181 * (threeSectorFrame 1 8 1 ℝ).Z_grade * C181 = (threeSectorFrame 1 8 1 ℝ).dualSwap.Z_grade ∧
    C181 * (threeSectorFrame 1 8 1 ℝ).Gamma5 * C181 = (threeSectorFrame 1 8 1 ℝ).dualSwap.Gamma5 := by
  rw [SplitPeirceFrame.dualSwap_P0, SplitPeirceFrame.dualSwap_Z_grade,
    SplitPeirceFrame.dualSwap_Gamma5]
  change C181 * sectorPp 1 8 1 ℝ * C181 = sectorPm 1 8 1 ℝ ∧
    C181 * sectorPm 1 8 1 ℝ * C181 = sectorPp 1 8 1 ℝ ∧
    C181 * (threeSectorFrame 1 8 1 ℝ).P0 * C181 = (threeSectorFrame 1 8 1 ℝ).P0 ∧
    C181 * Z_grade 1 8 1 ℝ * C181 = -Z_grade 1 8 1 ℝ ∧
    C181 * Gamma5 1 8 1 ℝ * C181 = Gamma5 1 8 1 ℝ
  rw [threeSectorFrame_P0, sectorPp_eq_block3, sectorPm_eq_block3, sectorP0_eq_block3,
    Z_grade_eq_block3, Gamma5_eq_block3]
  unfold C181
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [block3_mul, block3_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
      Matrix.mul_one, Matrix.mul_smul, smul_smul,
      add_zero, zero_add]
    norm_num
  · rw [block3_mul, block3_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
      Matrix.mul_one, Matrix.mul_smul, smul_smul,
      add_zero, zero_add]
    norm_num
  · rw [block3_mul, block3_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
      Matrix.mul_one, Matrix.mul_smul,
      diag44_sq, add_zero, zero_add]
    simp
  · rw [block3_mul, block3_mul, block3_neg]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
      Matrix.mul_one, Matrix.mul_smul, smul_smul,
      add_zero, zero_add, neg_mul, mul_neg, neg_zero]
    norm_num
  · rw [block3_mul, block3_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero,
      Matrix.mul_one, Matrix.mul_smul, smul_smul,
      diag44_sq, add_zero, zero_add, neg_mul, mul_neg]
    norm_num

/-- `so(5,5)` submodule inside `GLThreeSector 1 8 1 ℝ` (`(1|8|1)` Witt frame). -/
def so55Submodule181 : Submodule ℝ (GLThreeSector 1 8 1 ℝ) where
  carrier := { M | Mᵀ * G181 + G181 * M = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * G181 + G181 * (X + Y) = 0
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc (Xᵀ * G181 + Yᵀ * G181) + (G181 * X + G181 * Y)
        = (Xᵀ * G181 + G181 * X) + (Yᵀ * G181 + G181 * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change (c • X)ᵀ * G181 + G181 * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

/-- `so(4,2)` submodule inside `GLThreeSector 1 4 1 ℝ` (`(1|4|1)` Witt frame). -/
def so24Submodule141 : Submodule ℝ (GLThreeSector 1 4 1 ℝ) where
  carrier := { M | Mᵀ * G141 + G141 * M = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * G141 + G141 * (X + Y) = 0
    rw [Matrix.transpose_add, add_mul, mul_add]
    calc (Xᵀ * G141 + Yᵀ * G141) + (G141 * X + G141 * Y)
        = (Xᵀ * G141 + G141 * X) + (Yᵀ * G141 + G141 * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change (c • X)ᵀ * G141 + G141 * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

private lemma Z_grade_mem_so55_181 : Z_grade 1 8 1 ℝ ∈ so55Submodule181 := by
  change (Z_grade 1 8 1 ℝ)ᵀ * G181 + G181 * Z_grade 1 8 1 ℝ = 0
  rw [Z_grade_eq_block3]
  unfold G181
  rw [block3_transpose, block3_mul, block3_mul, block3_add]
  simp

private lemma Z_grade_mem_so24_141 : Z_grade 1 4 1 ℝ ∈ so24Submodule141 := by
  change (Z_grade 1 4 1 ℝ)ᵀ * G141 + G141 * Z_grade 1 4 1 ℝ = 0
  rw [Z_grade_eq_block3]
  unfold G141
  rw [block3_transpose, block3_mul, block3_mul, block3_add]
  simp

private lemma so55_181_bracket_mem {X Y : GLThreeSector 1 8 1 ℝ}
    (hX : X ∈ so55Submodule181) (hY : Y ∈ so55Submodule181) :
    X * Y - Y * X ∈ so55Submodule181 := by
  have hXG : Xᵀ * G181 = -(G181 * X) := eq_neg_of_add_eq_zero_left hX
  have hYG : Yᵀ * G181 = -(G181 * Y) := eq_neg_of_add_eq_zero_left hY
  change (X * Y - Y * X)ᵀ * G181 + G181 * (X * Y - Y * X) = 0
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    sub_mul, mul_sub, mul_assoc, hXG, mul_assoc, hYG,
    mul_neg, mul_neg, ← mul_assoc Yᵀ, hYG, ← mul_assoc Xᵀ, hXG]
  noncomm_ring

private lemma so24_141_bracket_mem {X Y : GLThreeSector 1 4 1 ℝ}
    (hX : X ∈ so24Submodule141) (hY : Y ∈ so24Submodule141) :
    X * Y - Y * X ∈ so24Submodule141 := by
  have hXG : Xᵀ * G141 = -(G141 * X) := eq_neg_of_add_eq_zero_left hX
  have hYG : Yᵀ * G141 = -(G141 * Y) := eq_neg_of_add_eq_zero_left hY
  change (X * Y - Y * X)ᵀ * G141 + G141 * (X * Y - Y * X) = 0
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    sub_mul, mul_sub, mul_assoc, hXG, mul_assoc, hYG,
    mul_neg, mul_neg, ← mul_assoc Yᵀ, hYG, ← mul_assoc Xᵀ, hXG]
  noncomm_ring

private def conjLinear {A : Type uA} [Ring A] [Algebra ℝ A] (C : A) : A →ₗ[ℝ] A where
  toFun X := C * X * C
  map_add' X Y := by noncomm_ring
  map_smul' r X := by simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

private lemma conjLinear_involutive {A : Type uA} [Ring A] [Algebra ℝ A] {C : A}
    (hC : C * C = 1) (X : A) :
    conjLinear C (conjLinear C X) = X := by
  dsimp [conjLinear]
  calc C * (C * X * C) * C = (C * C) * X * (C * C) := by noncomm_ring
    _ = X := by rw [hC, one_mul, mul_one]

private lemma conjLinear_commutator {A : Type uA} [Ring A] [Algebra ℝ A] {C : A}
    (hC : C * C = 1) (X Y : A) :
    conjLinear C (X * Y - Y * X) = conjLinear C X * conjLinear C Y - conjLinear C Y * conjLinear C X := by
  dsimp [conjLinear]
  calc
    C * (X * Y - Y * X) * C
        = C * X * (C * C) * Y * C - C * Y * (C * C) * X * C := by
          rw [hC, mul_one]; noncomm_ring
    _ = (C * X * C) * (C * Y * C) - (C * Y * C) * (C * X * C) := by noncomm_ring

/-- `so(5,5)` in the `(1|8|1)` Witt frame as a `KleinPairObj ℝ` with `θ = Ad(splitMetric)`
(`C181`) and `H = k = so(5) ⊕ so(5)`. -/
def o55KreinKleinObj : KleinPairObj.{0, 0} ℝ where
  A := GLThreeSector 1 8 1 ℝ
  G := so55Submodule181
  H := so55Submodule181 ⊓ LinearMap.ker (conjLinear C181 - LinearMap.id)
  H_le_G := inf_le_left
  θ := conjLinear C181
  θ_involutive := conjLinear_involutive C181_sq
  θ_maps_G := fun {X} hX => by
    change (C181 * X * C181)ᵀ * G181 + G181 * (C181 * X * C181) = 0
    have hX' : Xᵀ * G181 + G181 * X = 0 := hX
    calc
      (C181 * X * C181)ᵀ * G181 + G181 * (C181 * X * C181)
          = C181ᵀ * Xᵀ * (C181ᵀ * G181) + (G181 * C181) * X * C181 := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul]; noncomm_ring
      _ = C181ᵀ * Xᵀ * (G181 * C181) + (C181ᵀ * G181) * X * C181 := by
            rw [G181_mul_C181_eq_C181_transpose_mul_G181]
      _ = C181ᵀ * (Xᵀ * G181 + G181 * X) * C181 := by noncomm_ring
      _ = 0 := by rw [hX', Matrix.mul_zero, Matrix.zero_mul]
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  tripotent := toTripotentFrame (threeSectorFrame 1 8 1 ℝ)
  isSuperalgebra := false
  ad_J_mem := fun {_} hX => so55_181_bracket_mem Z_grade_mem_so55_181 hX
  bracket_mem := fun _ _ {_ _} hX hY _ _ => so55_181_bracket_mem hX hY
  θ_compat_bracket := fun _ _ {x y} _ _ _ _ => conjLinear_commutator C181_sq x y

/-- `so(4,2)` in the `(1|4|1)` Witt frame as a `KleinPairObj ℝ` with `θ = Ad(splitMetric|_24)`
(`C141`) and `H = k = so(4) ⊕ so(2)`. -/
def so24KleinObj : KleinPairObj.{0, 0} ℝ where
  A := GLThreeSector 1 4 1 ℝ
  G := so24Submodule141
  H := so24Submodule141 ⊓ LinearMap.ker (conjLinear C141 - LinearMap.id)
  H_le_G := inf_le_left
  θ := conjLinear C141
  θ_involutive := conjLinear_involutive C141_sq
  θ_maps_G := fun {X} hX => by
    change (C141 * X * C141)ᵀ * G141 + G141 * (C141 * X * C141) = 0
    have hX' : Xᵀ * G141 + G141 * X = 0 := hX
    calc
      (C141 * X * C141)ᵀ * G141 + G141 * (C141 * X * C141)
          = C141ᵀ * Xᵀ * (C141ᵀ * G141) + (G141 * C141) * X * C141 := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul]; noncomm_ring
      _ = C141ᵀ * Xᵀ * (G141 * C141) + (C141ᵀ * G141) * X * C141 := by
            rw [G141_mul_C141_eq_C141_transpose_mul_G141]
      _ = C141ᵀ * (Xᵀ * G141 + G141 * X) * C141 := by noncomm_ring
      _ = 0 := by rw [hX', Matrix.mul_zero, Matrix.zero_mul]
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  tripotent := toTripotentFrame (threeSectorFrame 1 4 1 ℝ)
  isSuperalgebra := false
  ad_J_mem := fun {_} hX => so24_141_bracket_mem Z_grade_mem_so24_141 hX
  bracket_mem := fun _ _ {_ _} hX hY _ _ => so24_141_bracket_mem hX hY
  θ_compat_bracket := fun _ _ {x y} _ _ _ _ => conjLinear_commutator C141_sq x y

private lemma liftU_1_1_transpose : (liftU 1 1 coreSplit_4_8.u)ᵀ = liftV 1 1 coreSplit_4_8.v := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [liftU, liftV, coreSplit_4_8, eq_comm]

private lemma liftV_1_1_transpose : (liftV 1 1 coreSplit_4_8.v)ᵀ = liftU 1 1 coreSplit_4_8.u := by
  rw [← liftU_1_1_transpose, Matrix.transpose_transpose]

private lemma liftU_1_1_mul_G141 :
    G181 * liftU 1 1 coreSplit_4_8.u = liftU 1 1 coreSplit_4_8.u * G141 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · fin_cases i; fin_cases j
    simp [G181, G141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [G181, G141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [G181, G141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [G181, G141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · have h := congrFun (congrFun diag44_mul_coreSplit_u i) j
    simpa [G181, G141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type] using h
  · simp [G181, G141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [G181, G141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [G181, G141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [G181, G141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma liftV_1_1_mul_G181 :
    liftV 1 1 coreSplit_4_8.v * G181 = G141 * liftV 1 1 coreSplit_4_8.v := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · fin_cases i; fin_cases j
    simp [G181, G141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [G181, G141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [G181, G141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [G181, G141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · have h := congrFun (congrFun coreSplit_v_mul_diag44 i) j
    simpa [G181, G141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type] using h
  · simp [G181, G141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [G181, G141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [G181, G141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [G181, G141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma liftU_1_1_mul_C141 :
    liftU 1 1 coreSplit_4_8.u * C141 = C181 * liftU 1 1 coreSplit_4_8.u := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · simp [C181, C141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [C181, C141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [C181, C141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [C181, C141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · have h := congrFun (congrFun diag44_mul_coreSplit_u i) j
    simpa [C181, C141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type] using h.symm
  · simp [C181, C141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [C181, C141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [C181, C141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [C181, C141, liftU, block3, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma C141_mul_liftV_1_1 :
    C141 * liftV 1 1 coreSplit_4_8.v = liftV 1 1 coreSplit_4_8.v * C181 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · simp [C181, C141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [C181, C141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [C181, C141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [C181, C141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · have h := congrFun (congrFun coreSplit_v_mul_diag44 i) j
    simpa [C181, C141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type] using h.symm
  · simp [C181, C141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · fin_cases i; fin_cases j
    simp [C181, C141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [C181, C141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [C181, C141, liftV, block3, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma so24_map_G_aux (X : GLThreeSector 1 4 1 ℝ) (hX : X ∈ so24Submodule141) :
    complementLiftAlgHom 1 1 coreSplit_4_8 X ∈ so55Submodule181 := by
  change (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v)ᵀ * G181 +
    G181 * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) = 0
  have hX' : Xᵀ * G141 + G141 * X = 0 := hX
  rw [Matrix.transpose_mul, Matrix.transpose_mul, liftU_1_1_transpose, liftV_1_1_transpose]
  rw [Matrix.mul_assoc (liftU 1 1 coreSplit_4_8.u) (Xᵀ * liftV 1 1 coreSplit_4_8.v) G181,
    Matrix.mul_assoc Xᵀ (liftV 1 1 coreSplit_4_8.v) G181,
    liftV_1_1_mul_G181,
    ← Matrix.mul_assoc Xᵀ G141 (liftV 1 1 coreSplit_4_8.v),
    ← Matrix.mul_assoc G181 (liftU 1 1 coreSplit_4_8.u * X) (liftV 1 1 coreSplit_4_8.v),
    ← Matrix.mul_assoc G181 (liftU 1 1 coreSplit_4_8.u) X,
    liftU_1_1_mul_G141,
    Matrix.mul_assoc (liftU 1 1 coreSplit_4_8.u) G141 X,
    ← Matrix.mul_assoc (liftU 1 1 coreSplit_4_8.u) (Xᵀ * G141) (liftV 1 1 coreSplit_4_8.v),
    ← Matrix.add_mul, ← Matrix.mul_add, hX', Matrix.mul_zero, Matrix.zero_mul]

private lemma so24_map_H_aux (X : GLThreeSector 1 4 1 ℝ)
    (hX : X ∈ (so24Submodule141 ⊓ LinearMap.ker (conjLinear C141 - LinearMap.id))) :
    complementLiftAlgHom 1 1 coreSplit_4_8 X ∈
      (so55Submodule181 ⊓ LinearMap.ker (conjLinear C181 - LinearMap.id)) := by
  have hG : complementLiftAlgHom 1 1 coreSplit_4_8 X ∈ so55Submodule181 :=
    so24_map_G_aux X hX.1
  have hfix : C141 * X * C141 = X := sub_eq_zero.mp (LinearMap.mem_ker.mp hX.2)
  refine ⟨hG, ?_⟩
  change C181 * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) * C181 -
    liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v = 0
  rw [sub_eq_zero]
  calc
    C181 * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) * C181
        = (C181 * liftU 1 1 coreSplit_4_8.u) * X * (liftV 1 1 coreSplit_4_8.v * C181) := by
          simp only [Matrix.mul_assoc]
    _ = (liftU 1 1 coreSplit_4_8.u * C141) * X * (C141 * liftV 1 1 coreSplit_4_8.v) := by
          rw [← liftU_1_1_mul_C141, ← C141_mul_liftV_1_1]
    _ = liftU 1 1 coreSplit_4_8.u * (C141 * X * C141) * liftV 1 1 coreSplit_4_8.v := by
          simp only [Matrix.mul_assoc]
    _ = liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v := by rw [hfix]

private lemma so24_equivariant_theta_aux (X : GLThreeSector 1 4 1 ℝ) :
    complementLiftAlgHom 1 1 coreSplit_4_8 (conjLinear C141 X) =
      conjLinear C181 (complementLiftAlgHom 1 1 coreSplit_4_8 X) := by
  change liftU 1 1 coreSplit_4_8.u * (C141 * X * C141) * liftV 1 1 coreSplit_4_8.v =
    C181 * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) * C181
  calc
    liftU 1 1 coreSplit_4_8.u * (C141 * X * C141) * liftV 1 1 coreSplit_4_8.v
        = (liftU 1 1 coreSplit_4_8.u * C141) * X * (C141 * liftV 1 1 coreSplit_4_8.v) := by
          simp only [Matrix.mul_assoc]
    _ = (C181 * liftU 1 1 coreSplit_4_8.u) * X * (liftV 1 1 coreSplit_4_8.v * C181) := by
          rw [liftU_1_1_mul_C141, C141_mul_liftV_1_1]
    _ = C181 * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) * C181 := by
          simp only [Matrix.mul_assoc]

private lemma so24_compat_J_aux (X : GLThreeSector 1 4 1 ℝ) :
    complementLiftAlgHom 1 1 coreSplit_4_8
        (SupergradedBracket.commutator (Z_grade 1 4 1 ℝ) X) =
      SupergradedBracket.commutator (Z_grade 1 8 1 ℝ)
        (complementLiftAlgHom 1 1 coreSplit_4_8 X) := by
  dsimp [complementLiftAlgHom, SupergradedBracket.commutator]
  change liftU 1 1 coreSplit_4_8.u * (Z_grade 1 4 1 ℝ * X - X * Z_grade 1 4 1 ℝ) *
      liftV 1 1 coreSplit_4_8.v =
    Z_grade 1 8 1 ℝ * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) -
    (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) * Z_grade 1 8 1 ℝ
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · calc
      liftU 1 1 coreSplit_4_8.u * (Z_grade 1 4 1 ℝ * X) * liftV 1 1 coreSplit_4_8.v
          = (liftU 1 1 coreSplit_4_8.u * Z_grade 1 4 1 ℝ) * X * liftV 1 1 coreSplit_4_8.v := by
            simp only [Matrix.mul_assoc]
      _ = Z_grade 1 8 1 ℝ * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) := by
            rw [liftU_mul_Z_grade]; simp only [Matrix.mul_assoc]
  · calc
      liftU 1 1 coreSplit_4_8.u * (X * Z_grade 1 4 1 ℝ) * liftV 1 1 coreSplit_4_8.v
          = liftU 1 1 coreSplit_4_8.u * X * (Z_grade 1 4 1 ℝ * liftV 1 1 coreSplit_4_8.v) := by
            simp only [Matrix.mul_assoc]
      _ = (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) * Z_grade 1 8 1 ℝ := by
            rw [Z_grade_mul_liftV]; simp only [Matrix.mul_assoc]

/-- Injective Klein-pair inclusion `so(4,2) ↪ so(5,5)` (`(1|4|1) ↪ (1|8|1)`). -/
def so24ToSo55KleinHom : so24KleinObj ⟶ o55KreinKleinObj where
  toNonUnitalAlgHom := complementLiftAlgHom 1 1 coreSplit_4_8
  map_G := fun {X} hX => so24_map_G_aux X hX
  map_H := fun {X} hX => so24_map_H_aux X hX
  equivariant_theta := fun {X} _ => so24_equivariant_theta_aux X
  compat_J := fun {X} _ => so24_compat_J_aux X
  compat_bracket := fun p q {_ _} _ _ _ _ =>
    map_gradedBracket_of_eq (complementLiftAlgHom 1 1 coreSplit_4_8) rfl p q _ _

private lemma so24_inj_aux (X Y : GLThreeSector 1 4 1 ℝ)
    (hXY : complementLiftAlgHom 1 1 coreSplit_4_8 X =
      complementLiftAlgHom 1 1 coreSplit_4_8 Y) : X = Y := by
  have hVU : liftV 1 1 coreSplit_4_8.v * liftU 1 1 coreSplit_4_8.u = 1 :=
    liftV_mul_liftU 1 1 coreSplit_4_8.u coreSplit_4_8.v coreSplit_4_8.split
  have h' :
      liftV 1 1 coreSplit_4_8.v *
          (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) *
          liftU 1 1 coreSplit_4_8.u =
        liftV 1 1 coreSplit_4_8.v *
          (liftU 1 1 coreSplit_4_8.u * Y * liftV 1 1 coreSplit_4_8.v) *
          liftU 1 1 coreSplit_4_8.u :=
    congrArg (fun (M : GLThreeSector 1 8 1 ℝ) =>
      liftV 1 1 coreSplit_4_8.v * M * liftU 1 1 coreSplit_4_8.u) hXY
  have hL :
      X = liftV 1 1 coreSplit_4_8.v *
        (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) *
        liftU 1 1 coreSplit_4_8.u := by
    calc X = 1 * X * 1 := by simp
      _ = (liftV 1 1 coreSplit_4_8.v * liftU 1 1 coreSplit_4_8.u) * X *
            (liftV 1 1 coreSplit_4_8.v * liftU 1 1 coreSplit_4_8.u) := by rw [hVU]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hR :
      Y = liftV 1 1 coreSplit_4_8.v *
        (liftU 1 1 coreSplit_4_8.u * Y * liftV 1 1 coreSplit_4_8.v) *
        liftU 1 1 coreSplit_4_8.u := by
    calc Y = 1 * Y * 1 := by simp
      _ = (liftV 1 1 coreSplit_4_8.v * liftU 1 1 coreSplit_4_8.u) * Y *
            (liftV 1 1 coreSplit_4_8.v * liftU 1 1 coreSplit_4_8.u) := by rw [hVU]
      _ = _ := by simp only [Matrix.mul_assoc]
  exact hL.trans (h'.trans hR.symm)

theorem so24ToSo55KleinHom_injective :
    Function.Injective so24ToSo55KleinHom.toNonUnitalAlgHom :=
  fun X Y hXY => so24_inj_aux X Y hXY

/-- `ThreeSectorRealization` of `(KleinToFiveGraded ℝ).obj so24KleinObj` inside `gl(1|4|1)`. -/
def so24Realization141 :
    ThreeSectorRealization ((KleinToFiveGraded ℝ).obj so24KleinObj) 1 4 1 where
  hom :=
    { toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ (GLThreeSector 1 4 1 ℝ)
      map_sub := fun _ => Submodule.mem_top
      map_gradeP2 := fun _ => rfl
      map_gradeP1 := fun _ => rfl
      map_grade0 := fun _ => rfl
      map_gradeM1 := fun _ => rfl
      map_gradeM2 := fun _ => rfl
      compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl }
  injective := Function.injective_id

/-- `ThreeSectorRealization` of `(KleinToFiveGraded ℝ).obj o55KreinKleinObj` inside `gl(1|8|1)`. -/
def o55Realization181 :
    ThreeSectorRealization ((KleinToFiveGraded ℝ).obj o55KreinKleinObj) 1 8 1 where
  hom :=
    { toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ (GLThreeSector 1 8 1 ℝ)
      map_sub := fun _ => Submodule.mem_top
      map_gradeP2 := fun _ => rfl
      map_gradeP1 := fun _ => rfl
      map_grade0 := fun _ => rfl
      map_gradeM1 := fun _ => rfl
      map_gradeM2 := fun _ => rfl
      compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl }
  injective := Function.injective_id

/-- `ThreeSectorRealization` naturality square for `so(4,2) ↪ so(5,5)` with `complementFunctor ℝ 1 1 false`. -/
theorem so24_to_so55_threeSector_naturality :
    (KleinToFiveGraded ℝ).map so24ToSo55KleinHom ≫ o55Realization181.hom =
      so24Realization141.hom ≫ (complementFunctor ℝ 1 1 false).map coreSplit_4_8 := by
  apply FiveGradedHom.ext
  rfl

/-! ### Bridge from `(1|8|1)` `so55Submodule181` to `O55RelativisticSubalgebras` & `so55Obj` `(4|2|4)` -/

private def P181 : GLThreeSector 1 8 1 ℝ :=
  block3 1 0 ((1 / 2 : ℝ) • 1) 0 1 0 1 0 (-(1 / 2 : ℝ) • 1)

private def Q181 : GLThreeSector 1 8 1 ℝ :=
  block3 ((1 / 2 : ℝ) • 1) 0 ((1 / 2 : ℝ) • 1) 0 1 0 1 0 (-1)

private lemma half_smul_add_half_smul :
    (2⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + (2⁻¹ : ℝ) • 1 = 1 := by
  rw [← add_smul]; norm_num

private lemma P181_mul_Q181 : P181 * Q181 = 1 := by
  unfold P181 Q181
  rw [block3_mul, ← block3_one]
  congr 1 <;> simp [half_smul_add_half_smul]

private lemma Q181_mul_P181 : Q181 * P181 = 1 := by
  unfold P181 Q181
  rw [block3_mul, ← block3_one]
  congr 1 <;> simp [half_smul_add_half_smul]

private lemma P181_transpose_mul_J181_mul_P181 :
    P181ᵀ * block3 1 0 0 0 diag44 0 0 0 (-1) * P181 = G181 := by
  unfold P181 G181
  rw [block3_transpose, block3_mul, block3_mul]
  congr 1 <;> simp [half_smul_add_half_smul]

private lemma J181_eq_reindex_J55 :
    block3 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 diag44 0 0 0 (-1) =
      Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm J55 := by
  ext s t
  rcases s with i | (i | i) <;> rcases t with j | (j | j)
  · fin_cases i; fin_cases j
    simp [block3, J55, idx181ToFin10]
  · fin_cases i; fin_cases j <;> simp [block3, J55, idx181ToFin10]
  · fin_cases i; fin_cases j; simp [block3, J55, idx181ToFin10]
  · fin_cases i <;> fin_cases j <;> simp [block3, J55, idx181ToFin10]
  · fin_cases i <;> fin_cases j <;> simp [block3, diag44, J55, idx181ToFin10]
  · fin_cases i <;> fin_cases j <;> simp [block3, J55, idx181ToFin10]
  · fin_cases i; fin_cases j; simp [block3, J55, idx181ToFin10]
  · fin_cases i; fin_cases j <;> simp [block3, J55, idx181ToFin10]
  · fin_cases i; fin_cases j; simp [block3, J55, idx181ToFin10]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- `so55Submodule181` packaged as a `LieSubalgebra ℝ (GLThreeSector 1 8 1 ℝ)`. -/
def so55LieSubalgebra181 : LieSubalgebra ℝ (GLThreeSector 1 8 1 ℝ) :=
  { so55Submodule181 with
    lie_mem' := fun hX hY => so55_181_bracket_mem hX hY }

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- `so24Submodule141` packaged as a `LieSubalgebra ℝ (GLThreeSector 1 4 1 ℝ)`. -/
def so24LieSubalgebra141 : LieSubalgebra ℝ (GLThreeSector 1 4 1 ℝ) :=
  { so24Submodule141 with
    lie_mem' := fun hX hY => so24_141_bracket_mem hX hY }

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- `so55Obj.sub` (`so55Submodule`) packaged as a `LieSubalgebra ℝ (GLThreeSector 4 2 4 ℝ)`. -/
def so55ObjLieSubalgebra : LieSubalgebra ℝ (GLThreeSector 4 2 4 ℝ) :=
  { so55Submodule with
    lie_mem' := fun {X Y} hX hY => by
      have hXG : Xᵀ * G55 = -(G55 * X) := eq_neg_of_add_eq_zero_left hX
      have hYG : Yᵀ * G55 = -(G55 * Y) := eq_neg_of_add_eq_zero_left hY
      change (X * Y - Y * X)ᵀ * G55 + G55 * (X * Y - Y * X) = 0
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        sub_mul, mul_sub, mul_assoc, hXG, mul_assoc, hYG,
        mul_neg, mul_neg, ← mul_assoc Yᵀ, hYG, ← mul_assoc Xᵀ, hXG]
      noncomm_ring }

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Ambient `LieEquiv` from `GLThreeSector 1 8 1 ℝ` to `Matrix (Fin 10) (Fin 10) ℝ`
via `X ↦ reindex idx181ToFin10 idx181ToFin10 (P181 * X * Q181)`. -/
def mat181ToMat10LieEquiv : GLThreeSector 1 8 1 ℝ ≃ₗ⁅ℝ⁆ Matrix (Fin 10) (Fin 10) ℝ where
  toFun X := Matrix.reindex idx181ToFin10 idx181ToFin10 (P181 * X * Q181)
  invFun A := Q181 * Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm A * P181
  left_inv X := by
    dsimp only
    have hre : Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm
        (Matrix.reindex idx181ToFin10 idx181ToFin10 (P181 * X * Q181)) = P181 * X * Q181 := by
      ext s t; simp [Matrix.reindex_apply]
    rw [hre]
    calc Q181 * (P181 * X * Q181) * P181
        = (Q181 * P181) * X * (Q181 * P181) := by noncomm_ring
      _ = X := by rw [Q181_mul_P181, Matrix.one_mul, Matrix.mul_one]
  right_inv A := by
    dsimp only
    have hmul : P181 * (Q181 * Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm A * P181) * Q181 =
        Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm A := by
      calc P181 * (Q181 * Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm A * P181) * Q181
          = (P181 * Q181) * Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm A *
              (P181 * Q181) := by noncomm_ring
        _ = Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm A := by
              rw [P181_mul_Q181, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]
    ext i j; simp [Matrix.reindex_apply]
  map_add' X Y := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    ext i j
    simp [Matrix.reindex_apply]
  map_lie' {X Y} := by
    change Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10 (P181 * (X * Y - Y * X) * Q181) =
      Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10 (P181 * X * Q181) *
        Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10 (P181 * Y * Q181) -
      Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10 (P181 * Y * Q181) *
        Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10 (P181 * X * Q181)
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    calc
      P181 * (X * Y - Y * X) * Q181
          = P181 * X * (Q181 * P181) * Y * Q181 - P181 * Y * (Q181 * P181) * X * Q181 := by
            rw [Q181_mul_P181, mul_one]; noncomm_ring
      _ = (P181 * X * Q181) * (P181 * Y * Q181) - (P181 * Y * Q181) * (P181 * X * Q181) := by
            noncomm_ring

private lemma mat181ToMat10_mem_iff (X : GLThreeSector 1 8 1 ℝ) :
    X ∈ so55LieSubalgebra181 ↔ mat181ToMat10LieEquiv X ∈ so55KreinLieSubalgebra := by
  have hQ_G : Q181ᵀ * G181 * Q181 = block3 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 diag44 0 0 0 (-1) := by
    have h := congrArg (fun M => Q181ᵀ * M * Q181) P181_transpose_mul_J181_mul_P181
    have hPQ_T : Q181ᵀ * P181ᵀ = 1 := by rw [← Matrix.transpose_mul, P181_mul_Q181, Matrix.transpose_one]
    have hPQ_T2 : P181ᵀ * Q181ᵀ = 1 := by rw [← Matrix.transpose_mul, Q181_mul_P181, Matrix.transpose_one]
    have hL : Q181ᵀ * (P181ᵀ * block3 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 diag44 0 0 0 (-1) * P181) * Q181 =
        block3 1 0 0 0 diag44 0 0 0 (-1) := by
      calc
        Q181ᵀ * (P181ᵀ * block3 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 diag44 0 0 0 (-1) * P181) * Q181
            = (Q181ᵀ * P181ᵀ) * block3 1 0 0 0 diag44 0 0 0 (-1) * (P181 * Q181) := by noncomm_ring
        _ = block3 1 0 0 0 diag44 0 0 0 (-1) := by rw [hPQ_T, P181_mul_Q181, Matrix.one_mul, Matrix.mul_one]
    exact h.symm.trans hL
  constructor
  · intro hX
    change (mat181ToMat10LieEquiv X)ᵀ * J55 + J55 * mat181ToMat10LieEquiv X = 0
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10)
      (show (P181 * X * Q181)ᵀ * block3 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 diag44 0 0 0 (-1) +
          block3 1 0 0 0 diag44 0 0 0 (-1) * (P181 * X * Q181) = 0 by
        rw [← hQ_G]
        have hPQ : P181 * Q181 = 1 := P181_mul_Q181
        have hPQ_T : Q181ᵀ * P181ᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
        calc
          (P181 * X * Q181)ᵀ * (Q181ᵀ * G181 * Q181) + (Q181ᵀ * G181 * Q181) * (P181 * X * Q181)
              = Q181ᵀ * Xᵀ * (P181ᵀ * Q181ᵀ) * G181 * Q181 +
                  Q181ᵀ * G181 * (Q181 * P181) * X * Q181 := by
                rw [Matrix.transpose_mul, Matrix.transpose_mul]; noncomm_ring
          _ = Q181ᵀ * (Xᵀ * G181 + G181 * X) * Q181 := by
                have hPQ_T2 : P181ᵀ * Q181ᵀ = 1 := by
                  rw [← Matrix.transpose_mul, Q181_mul_P181, Matrix.transpose_one]
                rw [hPQ_T2, Q181_mul_P181]; noncomm_ring
          _ = 0 := by rw [hX, Matrix.mul_zero, Matrix.zero_mul])
    rw [map_add, map_mul, map_mul, map_zero] at he
    have hJ : Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10
        (block3 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 diag44 0 0 0 (-1)) = J55 := by
      rw [J181_eq_reindex_J55]
      ext i j; simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    have hT : Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10 (P181 * X * Q181)ᵀ =
        (mat181ToMat10LieEquiv X)ᵀ := rfl
    rw [hT, hJ] at he
    exact he
  · intro hA
    change Xᵀ * G181 + G181 * X = 0
    have hA' : (mat181ToMat10LieEquiv X)ᵀ * J55 + J55 * mat181ToMat10LieEquiv X = 0 := hA
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10.symm) hA'
    rw [map_add, map_mul, map_mul, map_zero] at he
    have hJ : Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10.symm J55 =
        block3 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0 diag44 0 0 0 (-1) :=
      J181_eq_reindex_J55.symm
    have hX1 : Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10.symm (mat181ToMat10LieEquiv X) =
        P181 * X * Q181 := by
      change Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm
        (Matrix.reindex idx181ToFin10 idx181ToFin10 (P181 * X * Q181)) = P181 * X * Q181
      ext s t; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply]
    have hT : Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10.symm (mat181ToMat10LieEquiv X)ᵀ =
        (P181 * X * Q181)ᵀ := by
      rw [show (mat181ToMat10LieEquiv X)ᵀ =
        Matrix.reindexAlgEquiv ℝ ℝ idx181ToFin10 (P181 * X * Q181)ᵀ from rfl]
      change Matrix.reindex idx181ToFin10.symm idx181ToFin10.symm
        (Matrix.reindex idx181ToFin10 idx181ToFin10 (P181 * X * Q181)ᵀ) = (P181 * X * Q181)ᵀ
      ext s t; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply]
    rw [hT, hJ, hX1] at he
    set J181 : GLThreeSector 1 8 1 ℝ := block3 1 0 0 0 diag44 0 0 0 (-1)
    have hP := congrArg (fun M => P181ᵀ * M * P181) he
    have hPQ_T : P181ᵀ * Q181ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Q181_mul_P181, Matrix.transpose_one]
    have hL : P181ᵀ * ((P181 * X * Q181)ᵀ * J181 + J181 * (P181 * X * Q181)) * P181 =
        Xᵀ * G181 + G181 * X := by
      rw [← P181_transpose_mul_J181_mul_P181]
      calc
        P181ᵀ * ((P181 * X * Q181)ᵀ * J181 + J181 * (P181 * X * Q181)) * P181
            = (P181ᵀ * Q181ᵀ) * Xᵀ * (P181ᵀ * J181 * P181) +
                (P181ᵀ * J181 * P181) * X * (Q181 * P181) := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul]; noncomm_ring
        _ = Xᵀ * (P181ᵀ * J181 * P181) + (P181ᵀ * J181 * P181) * X := by
              rw [hPQ_T, Q181_mul_P181, Matrix.one_mul, Matrix.mul_one]
    rw [hL, Matrix.mul_zero, Matrix.zero_mul] at hP
    exact hP

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Explicit Lie algebra isomorphism `so55LieSubalgebra181 ≃ₗ⁅ℝ⁆ so55KreinLieSubalgebra`. -/
def so55Lie181EquivKrein : so55LieSubalgebra181 ≃ₗ⁅ℝ⁆ so55KreinLieSubalgebra where
  toFun X := ⟨mat181ToMat10LieEquiv X.1, (mat181ToMat10_mem_iff X.1).mp X.2⟩
  invFun A := ⟨mat181ToMat10LieEquiv.symm A.1, by
    rw [mat181ToMat10_mem_iff, mat181ToMat10LieEquiv.apply_symm_apply]
    exact A.2⟩
  left_inv X := Subtype.ext (mat181ToMat10LieEquiv.symm_apply_apply X.1)
  right_inv A := Subtype.ext (mat181ToMat10LieEquiv.apply_symm_apply A.1)
  map_add' _ _ := Subtype.ext (mat181ToMat10LieEquiv.map_add _ _)
  map_smul' _ _ := Subtype.ext (mat181ToMat10LieEquiv.map_smul _ _)
  map_lie' := Subtype.ext (mat181ToMat10LieEquiv.map_lie _ _)

/-- Integer change-of-basis matrices (scaled by `2`) mapping `(4|2|4)` (`G55`) to Krein `J55`. -/
private def idx424ToFin10 : ThreeSectorIdx 4 2 4 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 2 | Sum.inl 3 => 3
    | Sum.inr (Sum.inl 0) => 4 | Sum.inr (Sum.inl 1) => 5
    | Sum.inr (Sum.inr 0) => 6 | Sum.inr (Sum.inr 1) => 7
    | Sum.inr (Sum.inr 2) => 8 | Sum.inr (Sum.inr 3) => 9
  invFun k := match k with
    | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2 | 3 => Sum.inl 3
    | 4 => Sum.inr (Sum.inl 0) | 5 => Sum.inr (Sum.inl 1)
    | 6 => Sum.inr (Sum.inr 0) | 7 => Sum.inr (Sum.inr 1)
    | 8 => Sum.inr (Sum.inr 2) | 9 => Sum.inr (Sum.inr 3)
  left_inv s := by rcases s with i | (i | i) <;> fin_cases i <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Integer `10×10` Witt transform `W424Z`: `W424Zᵀ * G55Z * W424Z = 2 • J55Z`.
Pairs `(0,6)↔(0,5)`, `(1,7)↔(1,6)`, `(2,8)↔(2,7)`, `(3,9)↔(3,8)`, `(4,5)↔(4,9)`. -/
private def W424Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1 | 6, 0 => 1 | 0, 5 => 1 | 6, 5 => -1
    | 1, 1 => 1 | 7, 1 => 1 | 1, 6 => 1 | 7, 6 => -1
    | 2, 2 => 1 | 8, 2 => 1 | 2, 7 => 1 | 8, 7 => -1
    | 3, 3 => 1 | 9, 3 => 1 | 3, 8 => 1 | 9, 8 => -1
    | 4, 4 => 1 | 5, 4 => 1 | 4, 9 => 1 | 5, 9 => -1
    | _, _ => 0

private def G55Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if (i.val + 6 = j.val ∧ i.val < 4) ∨ (j.val + 6 = i.val ∧ j.val < 4) ∨
        (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) then 1 else 0

private theorem W424Z_transpose_mul_W424Z : W424Zᵀ * W424Z = (2 : ℤ) • 1 := by decide
private theorem W424Z_mul_W424Z_transpose : W424Z * W424Zᵀ = (2 : ℤ) • 1 := by decide
private theorem W424Z_transpose_mul_G55Z_mul_W424Z :
    W424Zᵀ * G55Z * W424Z = (2 : ℤ) • J55Z := by decide

private def W424 : Matrix (Fin 10) (Fin 10) ℝ := W424Z.map (Int.castRingHom ℝ)
private def V424 : Matrix (Fin 10) (Fin 10) ℝ := (1 / 2 : ℝ) • W424ᵀ

private lemma G55_reindexed_eq :
    Matrix.reindex idx424ToFin10 idx424ToFin10 G55 = G55Z.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, idx424ToFin10, G55, block3, eta0R, G55Z]

private lemma V424_mul_W424 : V424 * W424 = 1 := by
  rw [V424, smul_mul_assoc]
  have h : W424ᵀ * W424 = (2 : ℝ) • 1 := by
    ext i j
    have h0 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
      W424Z_transpose_mul_W424Z
    dsimp [W424]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h0 ⊢
    refine h0.trans ?_; split_ifs <;> norm_num
  rw [h, smul_smul]; norm_num

private lemma W424_mul_V424 : W424 * V424 = 1 := by
  rw [V424, mul_smul_comm]
  have h : W424 * W424ᵀ = (2 : ℝ) • 1 := by
    ext i j
    have h0 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
      W424Z_mul_W424Z_transpose
    dsimp [W424]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h0 ⊢
    refine h0.trans ?_; split_ifs <;> norm_num
  rw [h, smul_smul]; norm_num

private lemma W424_transpose_mul_G55_mul_W424 :
    W424ᵀ * Matrix.reindex idx424ToFin10 idx424ToFin10 G55 * W424 = (2 : ℝ) • J55 := by
  rw [G55_reindexed_eq, J55_eq_map_J55Z]
  ext i j
  have h0 := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
    W424Z_transpose_mul_G55Z_mul_W424Z
  dsimp [W424]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h0 ⊢
  simpa using h0

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Ambient `LieEquiv` from `Matrix (Fin 10) (Fin 10) ℝ` (`J55`) to `GLThreeSector 4 2 4 ℝ` (`G55`). -/
def mat10KreinTo424LieEquiv : Matrix (Fin 10) (Fin 10) ℝ ≃ₗ⁅ℝ⁆ GLThreeSector 4 2 4 ℝ where
  toFun A := Matrix.reindex idx424ToFin10.symm idx424ToFin10.symm (W424 * A * V424)
  invFun B := V424 * Matrix.reindex idx424ToFin10 idx424ToFin10 B * W424
  left_inv A := by
    dsimp only
    have hre : Matrix.reindex idx424ToFin10 idx424ToFin10
        (Matrix.reindex idx424ToFin10.symm idx424ToFin10.symm (W424 * A * V424)) = W424 * A * V424 := by
      ext i j; simp [Matrix.reindex_apply]
    rw [hre]
    calc V424 * (W424 * A * V424) * W424 = (V424 * W424) * A * (V424 * W424) := by noncomm_ring
      _ = A := by rw [V424_mul_W424, Matrix.one_mul, Matrix.mul_one]
  right_inv B := by
    dsimp only
    have hmul : W424 * (V424 * Matrix.reindex idx424ToFin10 idx424ToFin10 B * W424) * V424 =
        Matrix.reindex idx424ToFin10 idx424ToFin10 B := by
      calc W424 * (V424 * Matrix.reindex idx424ToFin10 idx424ToFin10 B * W424) * V424
          = (W424 * V424) * Matrix.reindex idx424ToFin10 idx424ToFin10 B * (W424 * V424) := by
            noncomm_ring
        _ = Matrix.reindex idx424ToFin10 idx424ToFin10 B := by
            rw [W424_mul_V424, Matrix.one_mul, Matrix.mul_one]
    rw [hmul]
    ext s t; simp [Matrix.reindex_apply]
  map_add' _ _ := by ext s t; simp [Matrix.reindex_apply, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by ext s t; simp [Matrix.reindex_apply]
  map_lie' {A₁ A₂} := by
    change Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10.symm (W424 * (A₁ * A₂ - A₂ * A₁) * V424) =
      Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10.symm (W424 * A₁ * V424) *
        Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10.symm (W424 * A₂ * V424) -
      Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10.symm (W424 * A₂ * V424) *
        Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10.symm (W424 * A₁ * V424)
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    calc W424 * (A₁ * A₂ - A₂ * A₁) * V424
        = W424 * A₁ * (V424 * W424) * A₂ * V424 - W424 * A₂ * (V424 * W424) * A₁ * V424 := by
          rw [V424_mul_W424, mul_one]; noncomm_ring
      _ = (W424 * A₁ * V424) * (W424 * A₂ * V424) - (W424 * A₂ * V424) * (W424 * A₁ * V424) := by
          noncomm_ring

private lemma mat10KreinTo424_mem_iff (A : Matrix (Fin 10) (Fin 10) ℝ) :
    A ∈ so55KreinLieSubalgebra ↔ mat10KreinTo424LieEquiv A ∈ so55ObjLieSubalgebra := by
  have hV_G : (2 : ℝ) • (V424ᵀ * J55 * V424) = Matrix.reindex idx424ToFin10 idx424ToFin10 G55 := by
    have h := congrArg (fun M => V424ᵀ * M * V424) W424_transpose_mul_G55_mul_W424
    have hWV_T : V424ᵀ * W424ᵀ = 1 := by rw [← Matrix.transpose_mul, W424_mul_V424, Matrix.transpose_one]
    have hL : V424ᵀ * (W424ᵀ * Matrix.reindex idx424ToFin10 idx424ToFin10 G55 * W424) * V424 =
        Matrix.reindex idx424ToFin10 idx424ToFin10 G55 := by
      calc V424ᵀ * (W424ᵀ * Matrix.reindex idx424ToFin10 idx424ToFin10 G55 * W424) * V424
          = (V424ᵀ * W424ᵀ) * Matrix.reindex idx424ToFin10 idx424ToFin10 G55 * (W424 * V424) := by
            noncomm_ring
        _ = Matrix.reindex idx424ToFin10 idx424ToFin10 G55 := by
            rw [hWV_T, W424_mul_V424, Matrix.one_mul, Matrix.mul_one]
    rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h
    exact h.symm
  have hWV_T2 : W424ᵀ * V424ᵀ = 1 := by rw [← Matrix.transpose_mul, V424_mul_W424, Matrix.transpose_one]
  constructor
  · intro hA
    change (mat10KreinTo424LieEquiv A)ᵀ * G55 + G55 * mat10KreinTo424LieEquiv A = 0
    have h10 : (W424 * A * V424)ᵀ * Matrix.reindex idx424ToFin10 idx424ToFin10 G55 +
        Matrix.reindex idx424ToFin10 idx424ToFin10 G55 * (W424 * A * V424) = 0 := by
      rw [← hV_G]
      calc
        (W424 * A * V424)ᵀ * ((2 : ℝ) • (V424ᵀ * J55 * V424)) +
            ((2 : ℝ) • (V424ᵀ * J55 * V424)) * (W424 * A * V424)
            = (2 : ℝ) • (V424ᵀ * Aᵀ * (W424ᵀ * V424ᵀ) * J55 * V424 +
                V424ᵀ * J55 * (V424 * W424) * A * V424) := by
              simp only [Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
              apply congrArg ((2 : ℝ) • ·)
              noncomm_ring
        _ = (2 : ℝ) • (V424ᵀ * (Aᵀ * J55 + J55 * A) * V424) := by
              rw [hWV_T2, V424_mul_W424]
              apply congrArg ((2 : ℝ) • ·); noncomm_ring
        _ = 0 := by rw [show Aᵀ * J55 + J55 * A = 0 from hA]; simp
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10.symm) h10
    rw [map_add, map_mul, map_mul, map_zero] at he
    have hG : Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10.symm
        (Matrix.reindex idx424ToFin10 idx424ToFin10 G55) = G55 := by
      ext s t; simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    have hT : Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10.symm (W424 * A * V424)ᵀ =
        (mat10KreinTo424LieEquiv A)ᵀ := rfl
    rw [hT, hG] at he
    exact he
  · intro hB
    change Aᵀ * J55 + J55 * A = 0
    have hB' : (mat10KreinTo424LieEquiv A)ᵀ * G55 + G55 * mat10KreinTo424LieEquiv A = 0 := hB
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10) hB'
    rw [map_add, map_mul, map_mul, map_zero] at he
    have hT : Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10 (mat10KreinTo424LieEquiv A)ᵀ =
        (W424 * A * V424)ᵀ := by
      rw [show (mat10KreinTo424LieEquiv A)ᵀ =
        Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10.symm (W424 * A * V424)ᵀ from rfl]
      change Matrix.reindex idx424ToFin10 idx424ToFin10
        (Matrix.reindex idx424ToFin10.symm idx424ToFin10.symm (W424 * A * V424)ᵀ) =
        (W424 * A * V424)ᵀ
      ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
    have hB1 : Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10 (mat10KreinTo424LieEquiv A) =
        W424 * A * V424 := by
      change Matrix.reindex idx424ToFin10 idx424ToFin10
        (Matrix.reindex idx424ToFin10.symm idx424ToFin10.symm (W424 * A * V424)) = W424 * A * V424
      ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
    have hG : Matrix.reindexAlgEquiv ℝ ℝ idx424ToFin10 G55 =
        Matrix.reindex idx424ToFin10 idx424ToFin10 G55 := rfl
    rw [hT, hB1, hG] at he
    have hW := congrArg (fun M => W424ᵀ * M * W424) he
    have hVW_T : V424ᵀ * W424ᵀ = 1 := by rw [← Matrix.transpose_mul, W424_mul_V424, Matrix.transpose_one]
    have hL : W424ᵀ * ((W424 * A * V424)ᵀ * Matrix.reindex idx424ToFin10 idx424ToFin10 G55 +
          Matrix.reindex idx424ToFin10 idx424ToFin10 G55 * (W424 * A * V424)) * W424 =
        (2 : ℝ) • (Aᵀ * J55 + J55 * A) := by
      calc
        W424ᵀ * ((W424 * A * V424)ᵀ * Matrix.reindex idx424ToFin10 idx424ToFin10 G55 +
            Matrix.reindex idx424ToFin10 idx424ToFin10 G55 * (W424 * A * V424)) * W424
            = (W424ᵀ * V424ᵀ) * Aᵀ * (W424ᵀ * Matrix.reindex idx424ToFin10 idx424ToFin10 G55 * W424) +
                (W424ᵀ * Matrix.reindex idx424ToFin10 idx424ToFin10 G55 * W424) * A *
                  (V424 * W424) := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul]; noncomm_ring
        _ = Aᵀ * ((2 : ℝ) • J55) + ((2 : ℝ) • J55) * A := by
              rw [hWV_T2, V424_mul_W424, W424_transpose_mul_G55_mul_W424]
              simp only [Matrix.one_mul, Matrix.mul_one]
        _ = (2 : ℝ) • (Aᵀ * J55 + J55 * A) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    rw [hL, Matrix.mul_zero, Matrix.zero_mul] at hW
    exact smul_eq_zero.mp hW |>.resolve_left two_ne_zero

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Explicit Lie algebra isomorphism `so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ so55Obj.sub` (`(4|2|4)`). -/
def so55KreinEquivSo55Obj : so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ so55ObjLieSubalgebra where
  toFun A := ⟨mat10KreinTo424LieEquiv A.1, (mat10KreinTo424_mem_iff A.1).mp A.2⟩
  invFun B := ⟨mat10KreinTo424LieEquiv.symm B.1, by
    rw [mat10KreinTo424_mem_iff, mat10KreinTo424LieEquiv.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (mat10KreinTo424LieEquiv.symm_apply_apply A.1)
  right_inv B := Subtype.ext (mat10KreinTo424LieEquiv.apply_symm_apply B.1)
  map_add' _ _ := Subtype.ext (mat10KreinTo424LieEquiv.map_add _ _)
  map_smul' _ _ := Subtype.ext (mat10KreinTo424LieEquiv.map_smul _ _)
  map_lie' := Subtype.ext (mat10KreinTo424LieEquiv.map_lie _ _)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Explicit Lie algebra isomorphism bridging `so55SplitLie` (`Mat55`, `splitMetric`) to
`FiveGradedSuperalgebraFamilies.so55Obj.sub` (`(4|2|4)`). -/
def so55SplitLieEquivSo55Obj : so55SplitLie ≃ₗ⁅ℝ⁆ so55ObjLieSubalgebra :=
  kreinToSplitLieEquiv.symm.trans so55KreinEquivSo55Obj

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Explicit Lie algebra isomorphism bridging `(1|8|1)` `so55LieSubalgebra181` to
`FiveGradedSuperalgebraFamilies.so55Obj.sub` (`(4|2|4)`). -/
def so55Lie181EquivSo55Obj : so55LieSubalgebra181 ≃ₗ⁅ℝ⁆ so55ObjLieSubalgebra :=
  so55Lie181EquivKrein.trans so55KreinEquivSo55Obj

private lemma not_mem_S24_cases {k : Fin 10} (hk : k ∉ S24) :
    k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 := by
  have hk_mem : k ∈ S31 := by
    have hcover : k ∈ S24 ∨ k ∈ S31 := by
      rcases k with ⟨v, hv⟩
      have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨
          v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by omega
      rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [S24, S31]
    exact hcover.resolve_left hk
  simpa [S31] using hk_mem

/-- Compatibility with `O55RelativisticSubalgebras`: the image of `so24Submodule141` under
`so24ToSo55KleinHom` maps via `mat181ToMat10LieEquiv` into `O55RelativisticSubalgebras.so24Subalgebra`
(and via `mat10ToMat55LieEquiv` into `so24SubalgebraSplit ≤ so55SplitLie`). -/
theorem so24ToSo55_compat_relativisticSubalgebras {X : GLThreeSector 1 4 1 ℝ}
    (hX : X ∈ so24Submodule141) :
    mat181ToMat10LieEquiv (so24ToSo55KleinHom.toNonUnitalAlgHom X) ∈ so24Subalgebra ∧
    mat10ToMat55LieEquiv (mat181ToMat10LieEquiv (so24ToSo55KleinHom.toNonUnitalAlgHom X)) ∈
      so24SubalgebraSplit := by
  have h1 : mat181ToMat10LieEquiv (so24ToSo55KleinHom.toNonUnitalAlgHom X) ∈ so24Subalgebra := by
    refine ⟨?_, ?_⟩
    · exact (mat181ToMat10_mem_iff _).mp (so24ToSo55KleinHom.map_G hX)
    · intro i j hij
      change Matrix.reindex idx181ToFin10 idx181ToFin10
          (P181 * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) * Q181) i j = 0
      rw [Matrix.reindex_apply, Matrix.submatrix_apply]
      have hP_row : ∀ k : Fin 10, k ∉ S24 →
          ∀ s : ThreeSectorIdx 1 8 1, P181 (idx181ToFin10.symm k) s ≠ 0 →
            s = idx181ToFin10.symm k := by
        intro k hk s hs
        rcases not_mem_S24_cases hk with rfl | rfl | rfl | rfl <;>
          (rcases s with a | (a | a) <;> fin_cases a <;>
            simp [idx181ToFin10, P181, block3] at hs ⊢)
      have hQ_col : ∀ k : Fin 10, k ∉ S24 →
          ∀ s : ThreeSectorIdx 1 8 1, Q181 s (idx181ToFin10.symm k) ≠ 0 →
            s = idx181ToFin10.symm k := by
        intro k hk s hs
        rcases not_mem_S24_cases hk with rfl | rfl | rfl | rfl <;>
          (rcases s with a | (a | a) <;> fin_cases a <;>
            simp [idx181ToFin10, Q181, block3] at hs ⊢)
      have hU_row : ∀ k : Fin 10, k ∉ S24 →
          ∀ s : ThreeSectorIdx 1 4 1, liftU 1 1 coreSplit_4_8.u (idx181ToFin10.symm k) s = 0 := by
        intro k hk s
        rcases not_mem_S24_cases hk with rfl | rfl | rfl | rfl <;>
          (rcases s with a | (a | a) <;> fin_cases a <;>
            simp [idx181ToFin10, liftU, coreSplit_4_8, coreEmbed4To8])
      have hV_col : ∀ k : Fin 10, k ∉ S24 →
          ∀ s : ThreeSectorIdx 1 4 1, liftV 1 1 coreSplit_4_8.v s (idx181ToFin10.symm k) = 0 := by
        intro k hk s
        rcases not_mem_S24_cases hk with rfl | rfl | rfl | rfl <;>
          (rcases s with a | (a | a) <;> fin_cases a <;>
            simp [idx181ToFin10, liftV, coreSplit_4_8, coreEmbed4To8])
      rcases hij with hi | hj
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hzero : (P181 * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v))
            (idx181ToFin10.symm i) c = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hPr : P181 (idx181ToFin10.symm i) r = 0
          · rw [hPr, zero_mul]
          · obtain rfl := hP_row i hi r hPr
            have hz2 : (liftU 1 1 coreSplit_4_8.u * X) (idx181ToFin10.symm i) = 0 := by
              ext t
              rw [Matrix.mul_apply]
              exact Finset.sum_eq_zero fun s _ => by rw [hU_row i hi s, zero_mul]
            have hz3 : (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v)
                (idx181ToFin10.symm i) c = 0 := by
              change ∑ t, (liftU 1 1 coreSplit_4_8.u * X) (idx181ToFin10.symm i) t *
                liftV 1 1 coreSplit_4_8.v t c = 0
              simp [hz2]
            rw [hz3, mul_zero]
        rw [hzero, zero_mul]
      · rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hzero : ((liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v) * Q181)
            c (idx181ToFin10.symm j) = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hQr : Q181 r (idx181ToFin10.symm j) = 0
          · rw [hQr, mul_zero]
          · obtain rfl := hQ_col j hj r hQr
            have hz3 : (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v)
                c (idx181ToFin10.symm j) = 0 := by
              rw [Matrix.mul_apply]
              exact Finset.sum_eq_zero fun t _ => by rw [hV_col j hj t, mul_zero]
            rw [hz3, zero_mul]
        change (P181 * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v))
            (idx181ToFin10.symm i) c * Q181 c (idx181ToFin10.symm j) = 0
        -- Actually rewrite `(P * M * Q) = P * (M * Q)`
        have hcol : ∀ r, (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v)
            r (idx181ToFin10.symm j) = 0 := by
          intro r
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun t _ => by rw [hV_col j hj t, mul_zero]
        have hQzero : ∀ c, Q181 c (idx181ToFin10.symm j) = 0 ∨
            (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v)
              c (idx181ToFin10.symm j) = 0 := fun c => Or.inr (hcol c)
        by_cases hQc : Q181 c (idx181ToFin10.symm j) = 0
        · rw [hQc, mul_zero]
        · obtain rfl := hQ_col j hj c hQc
          have hPmul : (P181 * (liftU 1 1 coreSplit_4_8.u * X * liftV 1 1 coreSplit_4_8.v))
              (idx181ToFin10.symm i) (idx181ToFin10.symm j) = 0 := by
            rw [Matrix.mul_apply]
            exact Finset.sum_eq_zero fun r _ => by rw [hcol r, mul_zero]
          rw [hPmul, zero_mul]
  exact ⟨h1, ⟨_, h1, rfl⟩⟩

end SO24IntoSO55

/-! ## Section 6: Concrete Inclusion 2 — `osp(1|4) ↪ sl(4|1)` -/

section Osp14IntoSl41

/-- `osp(1|4)` as a `KleinPairObj ℂ` over `GLThreeSector 2 1 2 ℂ` with `θ(X) = Γ₅ X Γ₅`
and `H = sp(4, ℂ)` (the `Γ₅`-even subalgebra). -/
@[reducible]
def osp14KleinObj : KleinPairObj.{0, 0} ℂ where
  A := GLThreeSector 2 1 2 ℂ
  G := osp14Submodule
  H := osp14Submodule ⊓
    LinearMap.ker (gamma5Theta ℂ (threeSectorFrame 2 1 2 ℂ) - LinearMap.id)
  H_le_G := inf_le_left
  θ := gamma5Theta ℂ (threeSectorFrame 2 1 2 ℂ)
  θ_involutive := gamma5Theta_involutive ℂ (threeSectorFrame 2 1 2 ℂ)
  θ_maps_G := fun {X} hX => by
    change (threeSectorFrame 2 1 2 ℂ).Gamma5 * X * (threeSectorFrame 2 1 2 ℂ).Gamma5 ∈
      osp14Submodule
    rw [(threeSectorFrame 2 1 2 ℂ).Gamma5_conj_eq_graded_sign X]
    exact osp14Submodule.add_mem
      (osp14Submodule.sub_mem
        (osp14Submodule.add_mem
          (osp14Submodule.sub_mem (osp14_gradeP2_mem hX) (osp14_gradeP1_mem hX))
          (osp14_grade0_mem hX))
        (osp14_gradeM1_mem hX))
      (osp14_gradeM2_mem hX)
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  tripotent := toTripotentFrame (threeSectorFrame 2 1 2 ℂ)
  isSuperalgebra := true
  ad_J_mem := fun {X} hX => by
    change SupergradedBracket.commutator (threeSectorFrame 2 1 2 ℂ).Z_grade X ∈ osp14Submodule
    rw [(threeSectorFrame 2 1 2 ℂ).Z_grade_comm_eq_weighted_sum X, two_zsmul, two_zsmul]
    exact osp14Submodule.sub_mem
      (osp14Submodule.sub_mem
        (osp14Submodule.add_mem
          (osp14Submodule.add_mem (osp14_gradeP2_mem hX) (osp14_gradeP2_mem hX))
          (osp14_gradeP1_mem hX))
        (osp14_gradeM1_mem hX))
      (osp14Submodule.add_mem (osp14_gradeM2_mem hX) (osp14_gradeM2_mem hX))
  bracket_mem := osp14_bracket_mem
  θ_compat_bracket := fun p q {x y} _ _ _ _ =>
    gamma5Theta_compat_bracket ℂ (threeSectorFrame 2 1 2 ℂ) true p q x y

/-- `sl(4|1)` as a `KleinPairObj ℂ` over `GLThreeSector 2 1 2 ℂ` with `θ(X) = Γ₅ X Γ₅`
and `H = s(gl(4, ℂ) ⊕ gl(1, ℂ))` (the `Γ₅`-even subalgebra). -/
@[reducible]
def sl41KleinObj : KleinPairObj.{0, 0} ℂ where
  A := GLThreeSector 2 1 2 ℂ
  G := sl41Submodule
  H := sl41Submodule ⊓
    LinearMap.ker (gamma5Theta ℂ (threeSectorFrame 2 1 2 ℂ) - LinearMap.id)
  H_le_G := inf_le_left
  θ := gamma5Theta ℂ (threeSectorFrame 2 1 2 ℂ)
  θ_involutive := gamma5Theta_involutive ℂ (threeSectorFrame 2 1 2 ℂ)
  θ_maps_G := fun {X} hX => by
    change (threeSectorFrame 2 1 2 ℂ).Gamma5 * X * (threeSectorFrame 2 1 2 ℂ).Gamma5 ∈
      sl41Submodule
    rw [(threeSectorFrame 2 1 2 ℂ).Gamma5_conj_eq_graded_sign X]
    exact sl41Submodule.add_mem
      (sl41Submodule.sub_mem
        (sl41Submodule.add_mem
          (sl41Submodule.sub_mem (sl41_gradeP2_mem hX) (sl41_gradeP1_mem hX))
          (sl41_grade0_mem hX))
        (sl41_gradeM1_mem hX))
      (sl41_gradeM2_mem hX)
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  tripotent := toTripotentFrame (threeSectorFrame 2 1 2 ℂ)
  isSuperalgebra := true
  ad_J_mem := fun {X} hX => by
    change SupergradedBracket.commutator (threeSectorFrame 2 1 2 ℂ).Z_grade X ∈ sl41Submodule
    rw [(threeSectorFrame 2 1 2 ℂ).Z_grade_comm_eq_weighted_sum X, two_zsmul, two_zsmul]
    exact sl41Submodule.sub_mem
      (sl41Submodule.sub_mem
        (sl41Submodule.add_mem
          (sl41Submodule.add_mem (sl41_gradeP2_mem hX) (sl41_gradeP2_mem hX))
          (sl41_gradeP1_mem hX))
        (sl41_gradeM1_mem hX))
      (sl41Submodule.add_mem (sl41_gradeM2_mem hX) (sl41_gradeM2_mem hX))
  bracket_mem := sl41_bracket_mem
  θ_compat_bracket := fun p q {x y} _ _ _ _ =>
    gamma5Theta_compat_bracket ℂ (threeSectorFrame 2 1 2 ℂ) true p q x y

/-- Injective Klein-pair morphism `osp(1|4) ↪ sl(4|1)`. -/
def osp14ToSl41KleinHom : osp14KleinObj ⟶ sl41KleinObj where
  toNonUnitalAlgHom := NonUnitalAlgHom.id ℂ (GLThreeSector 2 1 2 ℂ)
  map_G := osp14_mem_sl41
  map_H := fun hx => ⟨osp14_mem_sl41 hx.1, hx.2⟩
  equivariant_theta := fun _ => rfl
  compat_J := fun _ => rfl
  compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl

theorem osp14ToSl41KleinHom_injective :
    Function.Injective osp14ToSl41KleinHom.toNonUnitalAlgHom :=
  Function.injective_id

theorem kleinToFiveGraded_osp14_eq :
    (KleinToFiveGraded ℂ).obj osp14KleinObj = osp14Obj := rfl

theorem kleinToFiveGraded_sl41_eq :
    (KleinToFiveGraded ℂ).obj sl41KleinObj = sl41Obj := rfl

theorem kleinToFiveGraded_osp14ToSl41_eq :
    (KleinToFiveGraded ℂ).map osp14ToSl41KleinHom = osp14ToSl41 := by
  apply FiveGradedHom.ext
  rfl

/-- `ThreeSectorRealization` naturality square for `osp(1|4) ↪ sl(4|1)` with
`complementFunctor ℂ 2 2 true`. -/
theorem osp14_to_sl41_threeSector_naturality :
    (KleinToFiveGraded ℂ).map osp14ToSl41KleinHom ≫ sl41Realization.hom =
      osp14Realization.hom ≫ (complementFunctor ℂ 2 2 true).map (𝟙 (⟨1⟩ : CoreSplitCat ℂ)) := by
  apply FiveGradedHom.ext
  ext M i j
  let M' : GLThreeSector 2 1 2 ℂ := M
  change M' i j =
    (liftU 2 2 (CoreSplitHom.u (𝟙 (⟨1⟩ : CoreSplitCat ℂ))) * M' *
      liftV 2 2 (CoreSplitHom.v (𝟙 (⟨1⟩ : CoreSplitCat ℂ)))) i j
  rw [show CoreSplitHom.u (𝟙 (⟨1⟩ : CoreSplitCat ℂ)) = 1 from rfl,
    show CoreSplitHom.v (𝟙 (⟨1⟩ : CoreSplitCat ℂ)) = 1 from rfl,
    liftU_one, liftV_one, Matrix.one_mul, Matrix.mul_one]

end Osp14IntoSl41

/-! ## Section 7: Concrete Inclusion 3 — `SU(2)_S × SU(2)_T ↪ SU(4)` (Complexified & Real Unitary) -/

section SU2ProdIntoSU4

/-- Index equivalence `Fin 2 × Fin 2 ≃ ThreeSectorIdx 2 0 2`. -/
def spinPairIdxEquiv : Fin 2 × Fin 2 ≃ ThreeSectorIdx 2 0 2 where
  toFun p := match p with
    | (0, j) => Sum.inl j
    | (1, j) => Sum.inr (Sum.inr j)
  invFun s := match s with
    | Sum.inl j => (0, j)
    | Sum.inr (Sum.inl k) => Fin.elim0 k
    | Sum.inr (Sum.inr j) => (1, j)
  left_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> rfl
  right_inv s := by rcases s with i | (i | i) <;> [rfl; exact Fin.elim0 i; rfl]

private def spinLeftAlgHom : M2C →ₐ[ℂ] GLThreeSector 2 0 2 ℂ where
  toFun A := block3 (A 0 0 • 1) 0 (A 0 1 • 1) 0 0 0 (A 1 0 • 1) 0 (A 1 1 • 1)
  map_one' := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      first | exact Fin.elim0 i | exact Fin.elim0 j |
        (fin_cases i <;> fin_cases j <;> simp [block3, Matrix.one_apply])
  map_mul' A B := by
    rw [block3_mul]
    simp only [Matrix.zero_mul, Matrix.mul_zero, mul_zero, add_zero,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, smul_zero]
    congr 1 <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_smul, mul_comm]
  map_zero' := by simp
  map_add' A B := by
    rw [block3_add]
    simp [add_smul]
  commutes' c := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      first | exact Fin.elim0 i | exact Fin.elim0 j |
        (fin_cases i <;> fin_cases j <;> simp [block3, Algebra.algebraMap_eq_smul_one, Matrix.one_apply])

private def spinRightAlgHom : M2C →ₐ[ℂ] GLThreeSector 2 0 2 ℂ where
  toFun B := block3 B 0 0 0 0 0 0 0 B
  map_one' := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      first | exact Fin.elim0 i | exact Fin.elim0 j | simp [block3, Matrix.one_apply]
  map_mul' B₁ B₂ := by rw [block3_mul]; simp
  map_zero' := by simp
  map_add' B₁ B₂ := by rw [block3_add]; simp
  commutes' c := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      first | exact Fin.elim0 i | exact Fin.elim0 j |
        simp [block3, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

private lemma spinLeft_comm_spinRight (A B : M2C) :
    Commute (spinLeftAlgHom A) (spinRightAlgHom B) := by
  dsimp [Commute, SemiconjBy, spinLeftAlgHom, spinRightAlgHom]
  rw [block3_mul, block3_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mul, mul_zero, add_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_zero]

/-- Algebra homomorphism `SpinPair = M₂(ℂ) ⊗[ℂ] M₂(ℂ) →ₐ[ℂ] GLThreeSector 2 0 2 ℂ`. -/
def spinPairToThreeSector : SpinPair →ₐ[ℂ] GLThreeSector 2 0 2 ℂ :=
  Algebra.TensorProduct.lift spinLeftAlgHom spinRightAlgHom spinLeft_comm_spinRight

lemma spinPairToThreeSector_tmul (A B : M2C) :
    spinPairToThreeSector (A ⊗ₜ[ℂ] B) =
      block3 (A 0 0 • B) 0 (A 0 1 • B) 0 0 0 (A 1 0 • B) 0 (A 1 1 • B) := by
  rw [spinPairToThreeSector, Algebra.TensorProduct.lift_tmul]
  dsimp [spinLeftAlgHom, spinRightAlgHom]
  rw [block3_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, mul_zero, add_zero, zero_add,
    Matrix.smul_mul, Matrix.one_mul]

lemma spinPairToThreeSector_tmul_apply (A B : M2C) (a b c d : Fin 2) :
    spinPairToThreeSector (A ⊗ₜ[ℂ] B) (spinPairIdxEquiv (a, b)) (spinPairIdxEquiv (c, d)) =
      A a c * B b d := by
  rw [spinPairToThreeSector_tmul]
  fin_cases a <;> fin_cases c <;> simp [spinPairIdxEquiv, block3]

private def threeSectorToSpinPair : GLThreeSector 2 0 2 ℂ →ₗ[ℂ] SpinPair where
  toFun M :=
    ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
      M (spinPairIdxEquiv (a, b)) (spinPairIdxEquiv (c, d)) •
        (Matrix.single a c (1 : ℂ) ⊗ₜ[ℂ] Matrix.single b d (1 : ℂ))
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Explicit algebra isomorphism `SpinPair ≃ₐ[ℂ] GLThreeSector 2 0 2 ℂ`. -/
def spinPairEquivThreeSector : SpinPair ≃ₐ[ℂ] GLThreeSector 2 0 2 ℂ :=
  AlgEquiv.ofLinearEquiv
    { toLinearMap := spinPairToThreeSector.toLinearMap
      invFun := threeSectorToSpinPair
      left_inv := fun x => by
        induction x using TensorProduct.inductionOn with
        | tmul A B =>
          change threeSectorToSpinPair (spinPairToThreeSector (A ⊗ₜ[ℂ] B)) = A ⊗ₜ[ℂ] B
          dsimp [threeSectorToSpinPair]
          simp_rw [spinPairToThreeSector_tmul_apply]
          have hA : A = ∑ a : Fin 2, ∑ c : Fin 2, A a c • Matrix.single a c (1 : ℂ) := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Fin.sum_univ_two, Matrix.single]
          have hB : B = ∑ b : Fin 2, ∑ d : Fin 2, B b d • Matrix.single b d (1 : ℂ) := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Fin.sum_univ_two, Matrix.single]
          conv_rhs => rw [hA, hB]
          simp only [Fin.sum_univ_two, TensorProduct.add_tmul, TensorProduct.tmul_add,
            TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_add, smul_smul, mul_comm]
          abel_nf
        | add x y hx hy =>
          have hx' : threeSectorToSpinPair (spinPairToThreeSector x) = x := hx
          have hy' : threeSectorToSpinPair (spinPairToThreeSector y) = y := hy
          change threeSectorToSpinPair (spinPairToThreeSector (x + y)) = x + y
          rw [map_add, map_add, hx', hy']
      right_inv := fun M => by
        change spinPairToThreeSector (threeSectorToSpinPair M) = M
        dsimp [threeSectorToSpinPair]
        simp only [map_sum, map_smul]
        ext i j
        rcases hi : spinPairIdxEquiv.symm i with ⟨a₀, b₀⟩
        rcases hj : spinPairIdxEquiv.symm j with ⟨c₀, d₀⟩
        have hi' : i = spinPairIdxEquiv (a₀, b₀) := (Equiv.symm_apply_eq _).mp hi
        have hj' : j = spinPairIdxEquiv (c₀, d₀) := (Equiv.symm_apply_eq _).mp hj
        subst hi' hj'
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          spinPairToThreeSector_tmul_apply, Matrix.single_apply]
        fin_cases a₀ <;> fin_cases b₀ <;> fin_cases c₀ <;> fin_cases d₀ <;>
          simp [Fin.sum_univ_two] }
    (map_one spinPairToThreeSector)
    (map_mul spinPairToThreeSector)

/-- Magic involution `J_magic = σ₂ ⊗ σ₂` inside `GLThreeSector 2 0 2 ℂ`. -/
def J_magic : GLThreeSector 2 0 2 ℂ :=
  spinPairEquivThreeSector
    (InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 ⊗ₜ[ℂ]
      InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2)

lemma J_magic_eq_block3 :
    J_magic = block3 0 0 !![(0 : ℂ), -1; 1, 0] 0 0 0 !![(0 : ℂ), 1; -1, 0] 0 0 := by
  change spinPairToThreeSector
    (InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 ⊗ₜ[ℂ]
      InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2) = _
  rw [spinPairToThreeSector_tmul]
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    first | exact Fin.elim0 i | exact Fin.elim0 j |
      (fin_cases i <;> fin_cases j <;>
        simp [block3, InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2])

lemma J_magic_sq : J_magic * J_magic = 1 := by
  rw [J_magic_eq_block3, block3_mul]
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    first | exact Fin.elim0 i | exact Fin.elim0 j |
      (fin_cases i <;> fin_cases j <;> simp [block3])

lemma J_magic_transpose : J_magicᵀ = J_magic := by
  rw [J_magic_eq_block3, block3_transpose]
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    first | exact Fin.elim0 i | exact Fin.elim0 j |
      (fin_cases i <;> fin_cases j <;> simp [block3])

lemma J_magic_conjTranspose : J_magicᴴ = J_magic := by
  rw [J_magic_eq_block3]
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    first | exact Fin.elim0 i | exact Fin.elim0 j |
      (fin_cases i <;> fin_cases j <;> simp [block3, Matrix.conjTranspose_apply])

/-- Wigner `SU(4)` Cartan involution `θ_SU4(X) := -(J_magic * Xᵀ * J_magic)` on
`GLThreeSector 2 0 2 ℂ`. -/
def thetaSU4Linear : GLThreeSector 2 0 2 ℂ →ₗ[ℂ] GLThreeSector 2 0 2 ℂ where
  toFun X := -(J_magic * Xᵀ * J_magic)
  map_add' X Y := by rw [Matrix.transpose_add]; noncomm_ring
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_neg]

theorem thetaSU4_involutive (X : GLThreeSector 2 0 2 ℂ) :
    thetaSU4Linear (thetaSU4Linear X) = X := by
  dsimp [thetaSU4Linear]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
    J_magic_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  calc J_magic * (J_magic * (X * J_magic)) * J_magic
      = (J_magic * J_magic) * X * (J_magic * J_magic) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [J_magic_sq, Matrix.one_mul, Matrix.mul_one]

theorem thetaSU4_bracket (X Y : GLThreeSector 2 0 2 ℂ) :
    thetaSU4Linear (X * Y - Y * X) =
      thetaSU4Linear X * thetaSU4Linear Y - thetaSU4Linear Y * thetaSU4Linear X := by
  dsimp [thetaSU4Linear]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.mul_sub, Matrix.sub_mul, neg_sub]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hassoc : ∀ U V : GLThreeSector 2 0 2 ℂ,
      (J_magic * U * J_magic) * (J_magic * V * J_magic) = J_magic * (U * V) * J_magic :=
    fun U V => by
      calc (J_magic * U * J_magic) * (J_magic * V * J_magic)
          = J_magic * (U * ((J_magic * J_magic) * V)) * J_magic := by
            simp only [Matrix.mul_assoc]
        _ = J_magic * (U * V) * J_magic := by
            rw [J_magic_sq, Matrix.one_mul, Matrix.mul_assoc]
  rw [hassoc, hassoc]

theorem thetaSU4_trace (X : GLThreeSector 2 0 2 ℂ) :
    Matrix.trace (thetaSU4Linear X) = -Matrix.trace X := by
  dsimp [thetaSU4Linear]
  rw [Matrix.trace_neg, mul_assoc, Matrix.trace_mul_comm, mul_assoc,
    J_magic_sq, Matrix.mul_one, Matrix.trace_transpose]

theorem thetaSU4_Z_grade :
    thetaSU4Linear (Z_grade 2 0 2 ℂ) = Z_grade 2 0 2 ℂ := by
  dsimp [thetaSU4Linear]
  rw [Z_grade_eq_block3, block3_transpose, J_magic_eq_block3, block3_mul, block3_mul, block3_neg]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.transpose_zero, Matrix.transpose_one, Matrix.transpose_neg, neg_zero,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Embedded Wigner `SU(4)` spin generators `S_a` in `GLThreeSector 2 0 2 ℂ`. -/
def embSu4S (a : Fin 3) : GLThreeSector 2 0 2 ℂ :=
  spinPairEquivThreeSector (wignerS a)

/-- Embedded Wigner `SU(4)` isospin generators `T_b` in `GLThreeSector 2 0 2 ℂ`. -/
def embSu4T (b : Fin 3) : GLThreeSector 2 0 2 ℂ :=
  spinPairEquivThreeSector (wignerT b)

/-- Embedded Wigner `SU(4)` Gamow-Teller generators `Y_{ab}` in `GLThreeSector 2 0 2 ℂ`. -/
def embSu4Y (a b : Fin 3) : GLThreeSector 2 0 2 ℂ :=
  spinPairEquivThreeSector (wignerY a b)

private lemma pauli2_mul_transpose_pauliBasis (a : Fin 3) :
    InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 * (pauliBasis a)ᵀ *
      InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 = -pauliBasis a := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.neg_apply] <;>
      simp [InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2, pauliBasis,
        I₁, I₂, I₃, σPlus, σMinus, σ3c])

private lemma spinPair_transpose (A B : M2C) :
    (spinPairToThreeSector (A ⊗ₜ[ℂ] B))ᵀ = spinPairToThreeSector (Aᵀ ⊗ₜ[ℂ] Bᵀ) := by
  rw [spinPairToThreeSector_tmul, spinPairToThreeSector_tmul, block3_transpose]
  simp

theorem thetaSU4_on_wigner_generators (a b : Fin 3) :
    thetaSU4Linear (embSu4S a) = embSu4S a ∧
    thetaSU4Linear (embSu4T b) = embSu4T b ∧
    thetaSU4Linear (embSu4Y a b) = -embSu4Y a b ∧
    Matrix.trace (embSu4S a) = 0 ∧
    Matrix.trace (embSu4T b) = 0 ∧
    Matrix.trace (embSu4Y a b) = 0 := by
  have hS_eq : embSu4S a = spinPairToThreeSector (((1 / 2 : ℂ) • pauliBasis a) ⊗ₜ[ℂ] 1) := by
    dsimp [embSu4S, wignerS, spinGenVec, su4SpinGen, pauliTripleM2C]
    change spinPairToThreeSector ((1 / 2 : ℂ) • (pauliBasis a ⊗ₜ[ℂ] (1 : M2C))) = _
    rw [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul]
  have hT_eq : embSu4T b = spinPairToThreeSector ((1 : M2C) ⊗ₜ[ℂ] ((1 / 2 : ℂ) • pauliBasis b)) := by
    dsimp [embSu4T, wignerT, isospinGenVec, su4IsospinGen, pauliTripleM2C]
    change spinPairToThreeSector ((1 / 2 : ℂ) • ((1 : M2C) ⊗ₜ[ℂ] pauliBasis b)) = _
    rw [← TensorProduct.tmul_smul]
  have hY_eq : embSu4Y a b =
      spinPairToThreeSector (((1 / 2 : ℂ) • pauliBasis a) ⊗ₜ[ℂ] pauliBasis b) := by
    dsimp [embSu4Y, wignerY, gamowTellerGen, su4GamowTellerGen, pauliTripleM2C]
    change spinPairToThreeSector ((1 / 2 : ℂ) • (pauliBasis a ⊗ₜ[ℂ] pauliBasis b)) = _
    rw [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul]
  have hJ_eq : J_magic =
      spinPairToThreeSector
        (InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 ⊗ₜ[ℂ]
          InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2) := rfl
  have htr_pauli : ∀ k : Fin 3, Matrix.trace (pauliBasis k) = 0 := by
    intro k; fin_cases k <;> simp [pauliBasis, I₁, I₂, I₃, σPlus, σMinus, σ3c, Matrix.trace]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [thetaSU4Linear]
    rw [hS_eq, spinPair_transpose, hJ_eq, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.smul_mul,
      pauli2_mul_transpose_pauliBasis, pauli2_sq, mul_one, smul_neg,
      TensorProduct.neg_tmul, map_neg, neg_neg]
  · dsimp [thetaSU4Linear]
    rw [hT_eq, spinPair_transpose, hJ_eq, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul, Matrix.smul_mul,
      pauli2_mul_transpose_pauliBasis, pauli2_sq, mul_one, smul_neg,
      TensorProduct.tmul_neg, map_neg, neg_neg]
  · dsimp [thetaSU4Linear]
    rw [hY_eq, spinPair_transpose, hJ_eq, ← map_mul, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
      pauli2_mul_transpose_pauliBasis, smul_neg, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, neg_neg]
  · rw [hS_eq, spinPairToThreeSector_tmul]
    fin_cases a <;> simp [block3, pauliBasis, I₁, I₂, I₃, σPlus, σMinus, σ3c, Matrix.trace]
  · rw [hT_eq, spinPairToThreeSector_tmul]
    fin_cases b <;> simp [block3, pauliBasis, I₁, I₂, I₃, σPlus, σMinus, σ3c, Matrix.trace]
  · rw [hY_eq, spinPairToThreeSector_tmul]
    fin_cases a <;> fin_cases b <;>
      simp [block3, pauliBasis, I₁, I₂, I₃, σPlus, σMinus, σ3c, Matrix.trace]

/-- Complexified `sl(4, ℂ)` submodule inside `GLThreeSector 2 0 2 ℂ`. -/
def sl4CSubmodule : Submodule ℂ (GLThreeSector 2 0 2 ℂ) where
  carrier := { X | Matrix.trace X = 0 }
  zero_mem' := by change Matrix.trace (0 : GLThreeSector 2 0 2 ℂ) = 0; simp
  add_mem' {X Y} hX hY := by
    change Matrix.trace (X + Y) = 0
    rw [Matrix.trace_add, hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change Matrix.trace (c • X) = 0
    rw [Matrix.trace_smul, hX, smul_zero]

/-- Fixed-point subalgebra `sl(2, ℂ)_S ⊕ sl(2, ℂ)_T = { X ∈ sl(4, ℂ) | θ_SU4(X) = X }`. -/
def sl2SPlusSl2TSubmodule : Submodule ℂ (GLThreeSector 2 0 2 ℂ) :=
  sl4CSubmodule ⊓ LinearMap.ker (thetaSU4Linear - LinearMap.id)

private lemma Z_grade_202_mem_sl2SPlusSl2T :
    Z_grade 2 0 2 ℂ ∈ sl2SPlusSl2TSubmodule := by
  refine ⟨?_, ?_⟩
  · change Matrix.trace (Z_grade 2 0 2 ℂ) = 0
    rw [Z_grade_eq_block3]
    simp [Matrix.trace, Fintype.sum_sum_type, block3]
  · change thetaSU4Linear (Z_grade 2 0 2 ℂ) - Z_grade 2 0 2 ℂ = 0
    rw [thetaSU4_Z_grade, sub_self]

/-- Complexified `sl(4, ℂ)` as a `KleinPairObj ℂ` over `GLThreeSector 2 0 2 ℂ`. -/
@[reducible]
def sl4CKleinObj : KleinPairObj.{0, 0} ℂ where
  A := GLThreeSector 2 0 2 ℂ
  G := sl4CSubmodule
  H := sl2SPlusSl2TSubmodule
  H_le_G := inf_le_left
  θ := thetaSU4Linear
  θ_involutive := thetaSU4_involutive
  θ_maps_G := fun {X} hX => by
    change Matrix.trace (thetaSU4Linear X) = 0
    rw [thetaSU4_trace, show Matrix.trace X = 0 from hX, neg_zero]
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  tripotent := toTripotentFrame (threeSectorFrame 2 0 2 ℂ)
  isSuperalgebra := false
  ad_J_mem := fun {_} _ => by
    change Matrix.trace (Z_grade 2 0 2 ℂ * _ - _ * Z_grade 2 0 2 ℂ) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  bracket_mem := fun _ _ {_ _} _ _ _ _ => by
    change Matrix.trace (_ * _ - _ * _) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  θ_compat_bracket := fun _ _ {x y} _ _ _ _ => thetaSU4_bracket x y

/-- Complexified `sl(2, ℂ)_S ⊕ sl(2, ℂ)_T` as a `KleinPairObj ℂ` over `GLThreeSector 2 0 2 ℂ`. -/
@[reducible]
def sl2SPlusSl2TKleinObj : KleinPairObj.{0, 0} ℂ where
  A := GLThreeSector 2 0 2 ℂ
  G := sl2SPlusSl2TSubmodule
  H := sl2SPlusSl2TSubmodule
  H_le_G := le_rfl
  θ := thetaSU4Linear
  θ_involutive := thetaSU4_involutive
  θ_maps_G := fun {X} hX => by
    have hfix : thetaSU4Linear X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp hX.2)
    rw [hfix]; exact hX
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  tripotent := toTripotentFrame (threeSectorFrame 2 0 2 ℂ)
  isSuperalgebra := false
  ad_J_mem := fun {X} hX => by
    refine ⟨?_, ?_⟩
    · change Matrix.trace (Z_grade 2 0 2 ℂ * X - X * Z_grade 2 0 2 ℂ) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · change thetaSU4Linear (Z_grade 2 0 2 ℂ * X - X * Z_grade 2 0 2 ℂ) -
        (Z_grade 2 0 2 ℂ * X - X * Z_grade 2 0 2 ℂ) = 0
      rw [thetaSU4_bracket, thetaSU4_Z_grade,
        sub_eq_zero.mp (LinearMap.mem_ker.mp hX.2), LinearMap.id_apply, sub_self]
  bracket_mem := fun _ _ {X Y} hX hY _ _ => by
    refine ⟨?_, ?_⟩
    · change Matrix.trace (X * Y - Y * X) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · have hfx : thetaSU4Linear X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp hX.2)
      have hfy : thetaSU4Linear Y = Y := sub_eq_zero.mp (LinearMap.mem_ker.mp hY.2)
      change thetaSU4Linear (X * Y - Y * X) - (X * Y - Y * X) = 0
      rw [thetaSU4_bracket, hfx, hfy, sub_self]
  θ_compat_bracket := fun _ _ {x y} _ _ _ _ => thetaSU4_bracket x y

/-- Injective Klein-pair inclusion `sl(2, ℂ)_S ⊕ sl(2, ℂ)_T ↪ sl(4, ℂ)`. -/
def sl2SPlusSl2TToSl4CKleinHom : sl2SPlusSl2TKleinObj ⟶ sl4CKleinObj where
  toNonUnitalAlgHom := NonUnitalAlgHom.id ℂ (GLThreeSector 2 0 2 ℂ)
  map_G := fun hx => hx.1
  map_H := fun hx => hx
  equivariant_theta := fun _ => rfl
  compat_J := fun _ => rfl
  compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl

theorem sl2SPlusSl2TToSl4CKleinHom_injective :
    Function.Injective sl2SPlusSl2TToSl4CKleinHom.toNonUnitalAlgHom :=
  Function.injective_id

/-- `ThreeSectorRealization` of `(KleinToFiveGraded ℂ).obj sl4CKleinObj` inside `gl(2|0|2)`. -/
def sl4CRealization :
    ThreeSectorRealization ((KleinToFiveGraded ℂ).obj sl4CKleinObj) 2 0 2 where
  hom :=
    { toNonUnitalAlgHom := NonUnitalAlgHom.id ℂ (GLThreeSector 2 0 2 ℂ)
      map_sub := fun _ => Submodule.mem_top
      map_gradeP2 := fun _ => rfl
      map_gradeP1 := fun _ => rfl
      map_grade0 := fun _ => rfl
      map_gradeM1 := fun _ => rfl
      map_gradeM2 := fun _ => rfl
      compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl }
  injective := Function.injective_id

/-- `ThreeSectorRealization` of `(KleinToFiveGraded ℂ).obj sl2SPlusSl2TKleinObj` inside `gl(2|0|2)`. -/
def sl2SPlusSl2TRealization :
    ThreeSectorRealization ((KleinToFiveGraded ℂ).obj sl2SPlusSl2TKleinObj) 2 0 2 where
  hom :=
    { toNonUnitalAlgHom := NonUnitalAlgHom.id ℂ (GLThreeSector 2 0 2 ℂ)
      map_sub := fun _ => Submodule.mem_top
      map_gradeP2 := fun _ => rfl
      map_gradeP1 := fun _ => rfl
      map_grade0 := fun _ => rfl
      map_gradeM1 := fun _ => rfl
      map_gradeM2 := fun _ => rfl
      compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl }
  injective := Function.injective_id

/-- `ThreeSectorRealization` naturality square for `sl(2,ℂ)_S ⊕ sl(2,ℂ)_T ↪ sl(4,ℂ)`
with `(complementFunctor ℂ 2 2 false).map (𝟙 ⟨0⟩)`. -/
theorem sl2_to_sl4_threeSector_naturality :
    (KleinToFiveGraded ℂ).map sl2SPlusSl2TToSl4CKleinHom ≫ sl4CRealization.hom =
      sl2SPlusSl2TRealization.hom ≫ (complementFunctor ℂ 2 2 false).map (𝟙 (⟨0⟩ : CoreSplitCat ℂ)) := by
  apply FiveGradedHom.ext
  ext M i j
  let M' : GLThreeSector 2 0 2 ℂ := M
  change M' i j =
    (liftU 2 2 (CoreSplitHom.u (𝟙 (⟨0⟩ : CoreSplitCat ℂ))) * M' *
      liftV 2 2 (CoreSplitHom.v (𝟙 (⟨0⟩ : CoreSplitCat ℂ)))) i j
  rw [show CoreSplitHom.u (𝟙 (⟨0⟩ : CoreSplitCat ℂ)) = 1 from rfl,
    show CoreSplitHom.v (𝟙 (⟨0⟩ : CoreSplitCat ℂ)) = 1 from rfl,
    liftU_one, liftV_one, Matrix.one_mul, Matrix.mul_one]

/-- Generator membership and Cartan splitting for `sl(2,ℂ)_S ⊕ sl(2,ℂ)_T ↪ sl(4,ℂ)`:
1. `embSu4S a, embSu4T b ∈ sl2SPlusSl2TSubmodule` (`+1` fixed space of `θ_SU4`),
2. `embSu4Y a b ∈ sl4CSubmodule` with `θ_SU4(embSu4Y a b) = -embSu4Y a b` (`-1` eigenspace),
3. Every `X ∈ sl4CSubmodule` splits into `+1` (`sl(2,ℂ)_S ⊕ sl(2,ℂ)_T`) and `-1` parts. -/
theorem sl4C_cartan_split_wigner (a b : Fin 3) (X : GLThreeSector 2 0 2 ℂ)
    (hX : X ∈ sl4CSubmodule) :
    embSu4S a ∈ sl2SPlusSl2TSubmodule ∧
    embSu4T b ∈ sl2SPlusSl2TSubmodule ∧
    (embSu4Y a b ∈ sl4CSubmodule ∧ thetaSU4Linear (embSu4Y a b) = -embSu4Y a b) ∧
    ((1 / 2 : ℂ) • (X + thetaSU4Linear X) ∈ sl2SPlusSl2TSubmodule ∧
     thetaSU4Linear ((1 / 2 : ℂ) • (X - thetaSU4Linear X)) = -((1 / 2 : ℂ) • (X - thetaSU4Linear X)) ∧
     (1 / 2 : ℂ) • (X + thetaSU4Linear X) + (1 / 2 : ℂ) • (X - thetaSU4Linear X) = X) := by
  have hgen := thetaSU4_on_wigner_generators a b
  refine ⟨⟨hgen.2.2.2.1, sub_eq_zero.mpr hgen.1⟩,
    ⟨hgen.2.2.2.2.1, sub_eq_zero.mpr hgen.2.1⟩,
    ⟨hgen.2.2.2.2.2, hgen.2.2.1⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change Matrix.trace ((1 / 2 : ℂ) • (X + thetaSU4Linear X)) = 0
      rw [Matrix.trace_smul, Matrix.trace_add, thetaSU4_trace, show Matrix.trace X = 0 from hX,
        neg_zero, add_zero, smul_zero]
    · change thetaSU4Linear ((1 / 2 : ℂ) • (X + thetaSU4Linear X)) -
        (1 / 2 : ℂ) • (X + thetaSU4Linear X) = 0
      rw [map_smul, map_add, thetaSU4_involutive, add_comm, sub_self]
  · rw [map_smul, map_sub, thetaSU4_involutive, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ X, smul_smul]
    norm_num

/-! ### Real Unitary Lie Pair `su(2)_S ⊕ su(2)_T ↪ su(4)` & Group Pair `SU(2)_S × SU(2)_T ↪ SU(4)` -/

/-- Real unitary Lie algebra `su(4)` (`Xᴴ = -X ∧ trace X = 0`) as a `Submodule ℝ`. -/
def su4SubmoduleR : Submodule ℝ (GLThreeSector 2 0 2 ℂ) where
  carrier := { X | Xᴴ = -X ∧ Matrix.trace X = 0 }
  zero_mem' := ⟨by simp, by change Matrix.trace (0 : GLThreeSector 2 0 2 ℂ) = 0; simp⟩
  add_mem' {X Y} hX hY := ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
    by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  smul_mem' c {X} hX :=
    ⟨by
      rw [Matrix.conjTranspose_smul, hX.1, smul_neg]
      ext i j; simp [Complex.real_smul],
     by
      change Matrix.trace ((c : ℂ) • X) = 0
      rw [Matrix.trace_smul, hX.2, smul_zero]⟩

/-- `θ_SU4` restricted to `ℝ`-scalars. -/
def thetaSU4LinearR : GLThreeSector 2 0 2 ℂ →ₗ[ℝ] GLThreeSector 2 0 2 ℂ :=
  thetaSU4Linear.restrictScalars ℝ

/-- Real fixed-point subalgebra `su(2)_S ⊕ su(2)_T = { X ∈ su(4) | θ_SU4(X) = X }`. -/
def su2SPlusSu2TSubmoduleR : Submodule ℝ (GLThreeSector 2 0 2 ℂ) :=
  su4SubmoduleR ⊓ LinearMap.ker (thetaSU4LinearR - LinearMap.id)

private lemma thetaSU4_preserves_su4R {X : GLThreeSector 2 0 2 ℂ}
    (hX : X ∈ su4SubmoduleR) : thetaSU4LinearR X ∈ su4SubmoduleR := by
  refine ⟨?_, ?_⟩
  · change (-(J_magic * Xᵀ * J_magic))ᴴ = -(-(J_magic * Xᵀ * J_magic))
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      J_magic_conjTranspose]
    have hXT : (Xᵀ)ᴴ = -Xᵀ := by
      ext i j
      have hji := congrFun (congrFun hX.1 j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.neg_apply] using hji
    rw [hXT, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_neg]
  · change Matrix.trace (thetaSU4Linear X) = 0
    rw [thetaSU4_trace, hX.2, neg_zero]

/-- Real unitary `su(4)` as a `KleinPairObj ℝ` (`H = su(2)_S ⊕ su(2)_T`, trivial compact
cartan tripotent `default`). -/
def su4KleinObjR : KleinPairObj.{0, 0} ℝ where
  A := GLThreeSector 2 0 2 ℂ
  G := su4SubmoduleR
  H := su2SPlusSu2TSubmoduleR
  H_le_G := inf_le_left
  θ := thetaSU4LinearR
  θ_involutive := thetaSU4_involutive
  θ_maps_G := thetaSU4_preserves_su4R
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  tripotent := default
  isSuperalgebra := false
  ad_J_mem := fun {X} _ => by
    dsimp only [SupergradedBracket.commutator]
    have hJ : (default : TripotentFrame (GLThreeSector 2 0 2 ℂ)).J = 0 := by
      change (0 : GLThreeSector 2 0 2 ℂ) - 0 = 0; simp
    rw [hJ, zero_mul, mul_zero, sub_self]
    exact su4SubmoduleR.zero_mem
  bracket_mem := fun _ _ {X Y} hX hY _ _ => by
    refine ⟨?_, ?_⟩
    · change (X * Y - Y * X)ᴴ = -(X * Y - Y * X)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hX.1, hY.1]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      abel
    · change Matrix.trace (X * Y - Y * X) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  θ_compat_bracket := fun _ _ {x y} _ _ _ _ => thetaSU4_bracket x y

/-- Real unitary `su(2)_S ⊕ su(2)_T` as a `KleinPairObj ℝ`. -/
def su2SPlusSu2TKleinObjR : KleinPairObj.{0, 0} ℝ where
  A := GLThreeSector 2 0 2 ℂ
  G := su2SPlusSu2TSubmoduleR
  H := su2SPlusSu2TSubmoduleR
  H_le_G := le_rfl
  θ := thetaSU4LinearR
  θ_involutive := thetaSU4_involutive
  θ_maps_G := fun {X} hX => by
    have hfix : thetaSU4LinearR X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp hX.2)
    rw [hfix]; exact hX
  H_fixed := fun hx => sub_eq_zero.mp (LinearMap.mem_ker.mp hx.2)
  tripotent := default
  isSuperalgebra := false
  ad_J_mem := fun {X} _ => by
    dsimp only [SupergradedBracket.commutator]
    have hJ : (default : TripotentFrame (GLThreeSector 2 0 2 ℂ)).J = 0 := by
      change (0 : GLThreeSector 2 0 2 ℂ) - 0 = 0; simp
    rw [hJ, zero_mul, mul_zero, sub_self]
    exact su2SPlusSu2TSubmoduleR.zero_mem
  bracket_mem := fun _ _ {X Y} hX hY _ _ => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change (X * Y - Y * X)ᴴ = -(X * Y - Y * X)
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hX.1.1, hY.1.1]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      abel
    · change Matrix.trace (X * Y - Y * X) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · have hfx : thetaSU4LinearR X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp hX.2)
      have hfy : thetaSU4LinearR Y = Y := sub_eq_zero.mp (LinearMap.mem_ker.mp hY.2)
      change thetaSU4LinearR (X * Y - Y * X) - (X * Y - Y * X) = 0
      rw [show thetaSU4LinearR (X * Y - Y * X) = thetaSU4Linear (X * Y - Y * X) from rfl,
        thetaSU4_bracket, show thetaSU4Linear X = X from hfx,
        show thetaSU4Linear Y = Y from hfy, sub_self]
  θ_compat_bracket := fun _ _ {x y} _ _ _ _ => thetaSU4_bracket x y

/-- Injective real unitary Klein-pair inclusion `su(2)_S ⊕ su(2)_T ↪ su(4)`. -/
def su2ProdToSU4KleinHomR : su2SPlusSu2TKleinObjR ⟶ su4KleinObjR where
  toNonUnitalAlgHom := NonUnitalAlgHom.id ℝ (GLThreeSector 2 0 2 ℂ)
  map_G := fun hx => hx.1
  map_H := fun hx => hx
  equivariant_theta := fun _ => rfl
  compat_J := fun _ => rfl
  compat_bracket := fun _ _ {_ _} _ _ _ _ => rfl

theorem su2ProdToSU4KleinHomR_injective :
    Function.Injective su2ProdToSU4KleinHomR.toNonUnitalAlgHom :=
  Function.injective_id

private lemma pauliBasis_conjTranspose (k : Fin 3) : (pauliBasis k)ᴴ = pauliBasis k := by
  fin_cases k <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliBasis, I₁, I₂, I₃, σPlus, σMinus, σ3c, Matrix.conjTranspose_apply])

private lemma spinPairToThreeSector_conjTranspose (A B : M2C) :
    (spinPairToThreeSector (A ⊗ₜ[ℂ] B))ᴴ = spinPairToThreeSector (Aᴴ ⊗ₜ[ℂ] Bᴴ) := by
  rw [spinPairToThreeSector_tmul, spinPairToThreeSector_tmul]
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    first | exact Fin.elim0 i | exact Fin.elim0 j |
      (fin_cases i <;> fin_cases j <;>
        simp [block3, Matrix.conjTranspose_apply, mul_comm])

/-- Anti-Hermitian generators `i • embSu4S a`, `i • embSu4T b` lie in `su(2)_S ⊕ su(2)_T`,
while `i • embSu4Y a b` lies in `su(4)` with `θ_SU4`-eigenvalue `-1`. -/
theorem su4R_wigner_generators_mem (a b : Fin 3) :
    Complex.I • embSu4S a ∈ su2SPlusSu2TSubmoduleR ∧
    Complex.I • embSu4T b ∈ su2SPlusSu2TSubmoduleR ∧
    (Complex.I • embSu4Y a b ∈ su4SubmoduleR ∧
      thetaSU4LinearR (Complex.I • embSu4Y a b) = -(Complex.I • embSu4Y a b)) := by
  have hgen := thetaSU4_on_wigner_generators a b
  have hS_eq : embSu4S a = spinPairToThreeSector (((1 / 2 : ℂ) • pauliBasis a) ⊗ₜ[ℂ] 1) := by
    dsimp [embSu4S, wignerS, spinGenVec, su4SpinGen, pauliTripleM2C]
    change spinPairToThreeSector ((1 / 2 : ℂ) • (pauliBasis a ⊗ₜ[ℂ] (1 : M2C))) = _
    rw [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul]
  have hT_eq : embSu4T b = spinPairToThreeSector ((1 : M2C) ⊗ₜ[ℂ] ((1 / 2 : ℂ) • pauliBasis b)) := by
    dsimp [embSu4T, wignerT, isospinGenVec, su4IsospinGen, pauliTripleM2C]
    change spinPairToThreeSector ((1 / 2 : ℂ) • ((1 : M2C) ⊗ₜ[ℂ] pauliBasis b)) = _
    rw [← TensorProduct.tmul_smul]
  have hY_eq : embSu4Y a b =
      spinPairToThreeSector (((1 / 2 : ℂ) • pauliBasis a) ⊗ₜ[ℂ] pauliBasis b) := by
    dsimp [embSu4Y, wignerY, gamowTellerGen, su4GamowTellerGen, pauliTripleM2C]
    change spinPairToThreeSector ((1 / 2 : ℂ) • (pauliBasis a ⊗ₜ[ℂ] pauliBasis b)) = _
    rw [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul]
  have hS_herm : (embSu4S a)ᴴ = embSu4S a := by
    rw [hS_eq, spinPairToThreeSector_conjTranspose, Matrix.conjTranspose_smul,
      pauliBasis_conjTranspose, Matrix.conjTranspose_one]
    norm_num
  have hT_herm : (embSu4T b)ᴴ = embSu4T b := by
    rw [hT_eq, spinPairToThreeSector_conjTranspose, Matrix.conjTranspose_smul,
      pauliBasis_conjTranspose, Matrix.conjTranspose_one]
    norm_num
  have hY_herm : (embSu4Y a b)ᴴ = embSu4Y a b := by
    rw [hY_eq, spinPairToThreeSector_conjTranspose, Matrix.conjTranspose_smul,
      pauliBasis_conjTranspose, pauliBasis_conjTranspose]
    norm_num
  have hIS : (Complex.I • embSu4S a)ᴴ = -(Complex.I • embSu4S a) := by
    rw [Matrix.conjTranspose_smul, hS_herm, Complex.star_def, Complex.conj_I, neg_smul]
  have hIT : (Complex.I • embSu4T b)ᴴ = -(Complex.I • embSu4T b) := by
    rw [Matrix.conjTranspose_smul, hT_herm, Complex.star_def, Complex.conj_I, neg_smul]
  have hIY : (Complex.I • embSu4Y a b)ᴴ = -(Complex.I • embSu4Y a b) := by
    rw [Matrix.conjTranspose_smul, hY_herm, Complex.star_def, Complex.conj_I, neg_smul]
  refine ⟨⟨⟨hIS, ?_⟩, ?_⟩, ⟨⟨hIT, ?_⟩, ?_⟩, ⟨⟨hIY, ?_⟩, ?_⟩⟩
  · rw [Matrix.trace_smul, hgen.2.2.2.1, smul_zero]
  · change thetaSU4Linear (Complex.I • embSu4S a) - Complex.I • embSu4S a = 0
    rw [map_smul, hgen.1, sub_self]
  · rw [Matrix.trace_smul, hgen.2.2.2.2.1, smul_zero]
  · change thetaSU4Linear (Complex.I • embSu4T b) - Complex.I • embSu4T b = 0
    rw [map_smul, hgen.2.1, sub_self]
  · rw [Matrix.trace_smul, hgen.2.2.2.2.2, smul_zero]
  · change thetaSU4Linear (Complex.I • embSu4Y a b) = -(Complex.I • embSu4Y a b)
    rw [map_smul, hgen.2.2.1, smul_neg]

/-- Group-level `SU(2)_S × SU(2)_T →* SU(4)` embedding `(U, V) ↦ U ⊗ V`. -/
def embedSU2ProdSU4 :
    Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ →*
      Matrix.specialUnitaryGroup (ThreeSectorIdx 2 0 2) ℂ where
  toFun p :=
    let M : GLThreeSector 2 0 2 ℂ := spinPairEquivThreeSector (p.1.1 ⊗ₜ[ℂ] p.2.1)
    have hU : p.1.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := p.1.2.1
    have hV : p.2.1 ∈ Matrix.unitaryGroup (Fin 2) ℂ := p.2.2.1
    have hU1 : p.1.1ᴴ * p.1.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
    have hU2 : p.1.1 * p.1.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hU)
    have hV1 : p.2.1ᴴ * p.2.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp hV)
    have hV2 : p.2.1 * p.2.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hV)
    have hM_conj : Mᴴ = spinPairEquivThreeSector (p.1.1ᴴ ⊗ₜ[ℂ] p.2.1ᴴ) := by
      change (spinPairToThreeSector (p.1.1 ⊗ₜ[ℂ] p.2.1))ᴴ =
        spinPairToThreeSector (p.1.1ᴴ ⊗ₜ[ℂ] p.2.1ᴴ)
      exact spinPairToThreeSector_conjTranspose p.1.1 p.2.1
    have hM_unit : M ∈ Matrix.unitaryGroup (ThreeSectorIdx 2 0 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change M * Mᴴ = 1
      rw [hM_conj]
      dsimp [M]
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hU2, hV2,
        ← Algebra.TensorProduct.one_def, _root_.map_one]
    have hM_det : M.det = 1 := by
      have hdetU : p.1.1.det = 1 := p.1.2.2
      have hdetV : p.2.1.det = 1 := p.2.2.2
      -- Factor `M = (U ⊗ 1) * (1 ⊗ V)` so `det M = det(U ⊗ 1) * det(1 ⊗ V)`
      have hfac : M = spinPairToThreeSector (p.1.1 ⊗ₜ[ℂ] 1) *
          spinPairToThreeSector (1 ⊗ₜ[ℂ] p.2.1) := by
        change spinPairToThreeSector (p.1.1 ⊗ₜ[ℂ] p.2.1) = _
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hfac, Matrix.det_mul]
      have hdet1 : (spinPairToThreeSector (p.1.1 ⊗ₜ[ℂ] 1)).det = 1 := by
        let swapIdx : ThreeSectorIdx 2 0 2 ≃ ThreeSectorIdx 2 0 2 :=
          spinPairIdxEquiv.symm.trans ((Equiv.prodComm (Fin 2) (Fin 2)).trans spinPairIdxEquiv)
        have hswap : Matrix.reindex swapIdx swapIdx (spinPairToThreeSector (p.1.1 ⊗ₜ[ℂ] 1)) =
            spinPairToThreeSector (1 ⊗ₜ[ℂ] p.1.1) := by
          ext i j
          rcases hi : spinPairIdxEquiv.symm i with ⟨a, b⟩
          rcases hj : spinPairIdxEquiv.symm j with ⟨c, d⟩
          have hi' : i = spinPairIdxEquiv (a, b) := (Equiv.symm_apply_eq _).mp hi
          have hj' : j = spinPairIdxEquiv (c, d) := (Equiv.symm_apply_eq _).mp hj
          subst hi' hj'
          rw [Matrix.reindex_apply, Matrix.submatrix_apply]
          dsimp only [swapIdx]
          simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodComm_symm,
            Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
          rw [spinPairToThreeSector_tmul_apply, spinPairToThreeSector_tmul_apply,
            Matrix.one_apply, mul_comm]
        rw [← Matrix.det_reindex_self swapIdx (spinPairToThreeSector (p.1.1 ⊗ₜ[ℂ] 1)), hswap]
        let e202 : Fin 2 ⊕ Fin 2 ≃ ThreeSectorIdx 2 0 2 :=
          Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.emptySum (Fin 0) (Fin 2)).symm
        have hblock : Matrix.reindex e202.symm e202.symm (spinPairToThreeSector (1 ⊗ₜ[ℂ] p.1.1)) =
            Matrix.fromBlocks p.1.1 0 0 p.1.1 := by
          rw [spinPairToThreeSector_tmul]
          ext i j
          rcases i with i | i <;> rcases j with j | j <;>
            simp [e202, block3, Matrix.reindex_apply, Matrix.fromBlocks]
        rw [← Matrix.det_reindex_self e202.symm (spinPairToThreeSector (1 ⊗ₜ[ℂ] p.1.1)),
          hblock, Matrix.det_fromBlocks_zero₁₂, hdetU, mul_one]
      have hdet2 : (spinPairToThreeSector (1 ⊗ₜ[ℂ] p.2.1)).det = 1 := by
        let e202 : Fin 2 ⊕ Fin 2 ≃ ThreeSectorIdx 2 0 2 :=
          Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.emptySum (Fin 0) (Fin 2)).symm
        have hblock : Matrix.reindex e202.symm e202.symm (spinPairToThreeSector (1 ⊗ₜ[ℂ] p.2.1)) =
            Matrix.fromBlocks p.2.1 0 0 p.2.1 := by
          rw [spinPairToThreeSector_tmul]
          ext i j
          rcases i with i | i <;> rcases j with j | j <;>
            simp [e202, block3, Matrix.reindex_apply, Matrix.fromBlocks]
        rw [← Matrix.det_reindex_self e202.symm (spinPairToThreeSector (1 ⊗ₜ[ℂ] p.2.1)),
          hblock, Matrix.det_fromBlocks_zero₁₂, hdetV, mul_one]
      rw [hdet1, hdet2, mul_one]
    ⟨M, ⟨hM_unit, hM_det⟩⟩
  map_one' := by
    apply Subtype.ext
    change spinPairEquivThreeSector ((1 : M2C) ⊗ₜ[ℂ] (1 : M2C)) = 1
    rw [← Algebra.TensorProduct.one_def, _root_.map_one]
  map_mul' p q := by
    apply Subtype.ext
    change spinPairEquivThreeSector ((p.1.1 * q.1.1) ⊗ₜ[ℂ] (p.2.1 * q.2.1)) =
      spinPairEquivThreeSector (p.1.1 ⊗ₜ[ℂ] p.2.1) *
        spinPairEquivThreeSector (q.1.1 ⊗ₜ[ℂ] q.2.1)
    rw [← Algebra.TensorProduct.tmul_mul_tmul, map_mul]

/-- Group-level `SU(4)` involution `U ↦ J_magic * Ū * J_magic` on `Matrix.specialUnitaryGroup`. -/
def su4MagicConjAut : MulAut (Matrix.specialUnitaryGroup (ThreeSectorIdx 2 0 2) ℂ) where
  toFun U :=
    let Ubar : GLThreeSector 2 0 2 ℂ := U.1.map star
    let M : GLThreeSector 2 0 2 ℂ := J_magic * Ubar * J_magic
    have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2.1
    have hUstar : Ubar * Ubarᴴ = 1 := by
      ext i j
      have hij := congrFun (congrFun hU i) j
      simp only [Ubar, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.one_apply] at hij ⊢
      have := congrArg star hij
      simpa [map_sum, map_mul, star_star] using this
    have hM_unit : M ∈ Matrix.unitaryGroup (ThreeSectorIdx 2 0 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change M * Mᴴ = 1
      dsimp only [M]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, J_magic_conjTranspose]
      calc J_magic * Ubar * J_magic * (J_magic * (Ubarᴴ * J_magic))
          = J_magic * (Ubar * ((J_magic * J_magic) * Ubarᴴ) * J_magic) := by
            simp only [Matrix.mul_assoc]
        _ = J_magic * (Ubar * Ubarᴴ * J_magic) := by rw [J_magic_sq, Matrix.one_mul]
        _ = J_magic * J_magic := by rw [hUstar, Matrix.one_mul]
        _ = 1 := J_magic_sq
    have hM_det : M.det = 1 := by
      dsimp only [M, Ubar]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, J_magic_sq,
        Matrix.det_one, one_mul]
      have hdet : U.1.det = 1 := U.2.2
      change ((starRingEnd ℂ).mapMatrix U.1).det = 1
      rw [← RingHom.map_det, hdet, _root_.map_one]
    ⟨M, ⟨hM_unit, hM_det⟩⟩
  invFun U :=
    let Ubar : GLThreeSector 2 0 2 ℂ := U.1.map star
    let M : GLThreeSector 2 0 2 ℂ := J_magic * Ubar * J_magic
    have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2.1
    have hUstar : Ubar * Ubarᴴ = 1 := by
      ext i j
      have hij := congrFun (congrFun hU i) j
      simp only [Ubar, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        Matrix.one_apply] at hij ⊢
      have := congrArg star hij
      simpa [map_sum, map_mul, star_star] using this
    have hM_unit : M ∈ Matrix.unitaryGroup (ThreeSectorIdx 2 0 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      change M * Mᴴ = 1
      dsimp only [M]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, J_magic_conjTranspose]
      calc J_magic * Ubar * J_magic * (J_magic * (Ubarᴴ * J_magic))
          = J_magic * (Ubar * ((J_magic * J_magic) * Ubarᴴ) * J_magic) := by
            simp only [Matrix.mul_assoc]
        _ = J_magic * (Ubar * Ubarᴴ * J_magic) := by rw [J_magic_sq, Matrix.one_mul]
        _ = J_magic * J_magic := by rw [hUstar, Matrix.one_mul]
        _ = 1 := J_magic_sq
    have hM_det : M.det = 1 := by
      dsimp only [M, Ubar]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, J_magic_sq,
        Matrix.det_one, one_mul]
      have hdet : U.1.det = 1 := U.2.2
      change ((starRingEnd ℂ).mapMatrix U.1).det = 1
      rw [← RingHom.map_det, hdet, _root_.map_one]
    ⟨M, ⟨hM_unit, hM_det⟩⟩
  left_inv U := by
    apply Subtype.ext
    change J_magic * (J_magic * U.1.map star * J_magic).map star * J_magic = U.1
    have hJstar : J_magic.map star = J_magic := by
      rw [J_magic_eq_block3]
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
        first | exact Fin.elim0 i | exact Fin.elim0 j |
          (fin_cases i <;> fin_cases j <;> simp [block3])
    have hmul_map : ∀ A B : GLThreeSector 2 0 2 ℂ,
        (A * B).map star = A.map star * B.map star := by
      intro A B; ext i j
      simp [Matrix.mul_apply, map_mul]
    rw [hmul_map, hmul_map, hJstar]
    have hUU : (U.1.map star).map star = U.1 := by
      ext i j; simp
    rw [hUU]
    calc J_magic * (J_magic * U.1 * J_magic) * J_magic
        = (J_magic * J_magic) * U.1 * (J_magic * J_magic) := by simp only [Matrix.mul_assoc]
      _ = U.1 := by rw [J_magic_sq, Matrix.one_mul, Matrix.mul_one]
  right_inv U := by
    apply Subtype.ext
    change J_magic * (J_magic * U.1.map star * J_magic).map star * J_magic = U.1
    have hJstar : J_magic.map star = J_magic := by
      rw [J_magic_eq_block3]
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
        first | exact Fin.elim0 i | exact Fin.elim0 j |
          (fin_cases i <;> fin_cases j <;> simp [block3])
    have hmul_map : ∀ A B : GLThreeSector 2 0 2 ℂ,
        (A * B).map star = A.map star * B.map star := by
      intro A B; ext i j
      simp [Matrix.mul_apply, map_mul]
    rw [hmul_map, hmul_map, hJstar]
    have hUU : (U.1.map star).map star = U.1 := by
      ext i j; simp
    rw [hUU]
    calc J_magic * (J_magic * U.1 * J_magic) * J_magic
        = (J_magic * J_magic) * U.1 * (J_magic * J_magic) := by simp only [Matrix.mul_assoc]
      _ = U.1 := by rw [J_magic_sq, Matrix.one_mul, Matrix.mul_one]
  map_mul' U V := by
    apply Subtype.ext
    change J_magic * (U.1 * V.1).map star * J_magic =
      (J_magic * U.1.map star * J_magic) * (J_magic * V.1.map star * J_magic)
    have hmul_map : ∀ A B : GLThreeSector 2 0 2 ℂ,
        (A * B).map star = A.map star * B.map star := by
      intro A B; ext i j
      simp [Matrix.mul_apply, map_mul]
    rw [hmul_map]
    rw [show J_magic * (U.1.map star * V.1.map star) * J_magic =
        J_magic * U.1.map star * (J_magic * J_magic) * V.1.map star * J_magic by
      rw [J_magic_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]]
    simp only [Matrix.mul_assoc]

private lemma pauli2_mul_conj_mul_pauli2_of_su2
    (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 * U.1.map star *
      InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 = U.1 := by
  have hunit : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2.1
  have hdet : U.1.det = 1 := U.2.2
  have hadj : U.1.adjugate = U.1ᴴ := by
    calc U.1.adjugate = U.1.adjugate * (U.1 * U.1ᴴ) := by rw [hunit, Matrix.mul_one]
      _ = (U.1.adjugate * U.1) * U.1ᴴ := by rw [Matrix.mul_assoc]
      _ = (U.1.det • (1 : M2C)) * U.1ᴴ := by rw [Matrix.adjugate_mul]
      _ = U.1ᴴ := by rw [hdet, one_smul, Matrix.one_mul]
  have h00 : starRingEnd ℂ (U.1 0 0) = U.1 1 1 := by
    have := congrFun (congrFun hadj 0) 0
    simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have h11 : starRingEnd ℂ (U.1 1 1) = U.1 0 0 := by
    have := congrFun (congrFun hadj 1) 1
    simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have h01 : starRingEnd ℂ (U.1 0 1) = -U.1 1 0 := by
    have := congrFun (congrFun hadj 1) 0
    simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have h10 : starRingEnd ℂ (U.1 1 0) = -U.1 0 1 := by
    have := congrFun (congrFun hadj 0) 1
    simpa [Matrix.adjugate_fin_two, Matrix.conjTranspose_apply, Complex.star_def] using this.symm
  have hp00 : InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 0 0 = 0 := by
    simp [InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2]
  have hp01 : InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 0 1 = -Complex.I := by
    simp [InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2]
  have hp10 : InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 1 0 = Complex.I := by
    simp [InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2]
  have hp11 : InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 1 1 = 0 := by
    simp [InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2]
  have hIc : ∀ z : ℂ, -(Complex.I * z * Complex.I) = z := fun z => by
    rw [mul_right_comm, Complex.I_mul_I, neg_one_mul, neg_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp
     simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
       hp00, hp01, hp10, hp11, h00, h11, h01, h10,
       zero_mul, mul_zero, neg_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg]
     exact hIc _)

/-- Group-level Klein pair `(SU(4), SU(2)_S × SU(2)_T, Ad_conj J_magic)`. -/
@[reducible]
def su4GroupKleinPair : GroupKleinPair.{0} where
  G := Matrix.specialUnitaryGroup (ThreeSectorIdx 2 0 2) ℂ
  H := embedSU2ProdSU4.range
  θ := su4MagicConjAut
  θ_invol := fun g => su4MagicConjAut.left_inv g
  H_fixed := by
    rintro g ⟨⟨U, V⟩, rfl⟩
    apply Subtype.ext
    change J_magic * (spinPairEquivThreeSector (U.1 ⊗ₜ[ℂ] V.1)).map star * J_magic =
      spinPairEquivThreeSector (U.1 ⊗ₜ[ℂ] V.1)
    have hmap : (spinPairEquivThreeSector (U.1 ⊗ₜ[ℂ] V.1)).map star =
        spinPairEquivThreeSector (U.1.map star ⊗ₜ[ℂ] V.1.map star) := by
      change (spinPairToThreeSector (U.1 ⊗ₜ[ℂ] V.1)).map star =
        spinPairToThreeSector (U.1.map star ⊗ₜ[ℂ] V.1.map star)
      rw [spinPairToThreeSector_tmul, spinPairToThreeSector_tmul]
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
        first | exact Fin.elim0 i | exact Fin.elim0 j |
          (fin_cases i <;> fin_cases j <;> simp [block3])
    rw [hmap]
    change spinPairToThreeSector
        (InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 ⊗ₜ[ℂ]
          InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2) *
        spinPairToThreeSector (U.1.map star ⊗ₜ[ℂ] V.1.map star) *
        spinPairToThreeSector
          (InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2 ⊗ₜ[ℂ]
            InfoGeometry.Physics.NuclearWignerSupermultiplet.pauli2) =
      spinPairToThreeSector (U.1 ⊗ₜ[ℂ] V.1)
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul,
      pauli2_mul_conj_mul_pauli2_of_su2 U, pauli2_mul_conj_mul_pauli2_of_su2 V]

/-- Group-level Klein pair `(SU(2)_S × SU(2)_T, SU(2)_S × SU(2)_T, id)`. -/
@[reducible]
def su2ProdGroupKleinPair : GroupKleinPair.{0} where
  G := Matrix.specialUnitaryGroup (Fin 2) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ
  H := ⊤
  θ := MulEquiv.refl _
  θ_invol := fun _ => rfl
  H_fixed := fun _ _ => rfl

/-- Injective `GroupKleinHom` embedding `SU(2)_S × SU(2)_T ↪ SU(4)`. -/
def su2ProdToSU4GroupKleinHom : su2ProdGroupKleinPair ⟶ su4GroupKleinPair where
  toMonoidHom := embedSU2ProdSU4
  map_H := by
    rintro g ⟨p, _, rfl⟩
    exact ⟨p, rfl⟩
  equivariant_θ := fun p => by
    change embedSU2ProdSU4 p = su4MagicConjAut (embedSU2ProdSU4 p)
    exact (su4GroupKleinPair.H_fixed (embedSU2ProdSU4 p) ⟨p, rfl⟩).symm

end SU2ProdIntoSU4

/-! ## Section 8: Non-Commutativity Witnesses & Axiom Audits -/

section NonCommWitnesses

/-- Explicit `Matrix (Fin 2) (Fin 2) ℝ` non-commutativity witness (Trap T16). -/
theorem matrix_fin2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨matE2, matF2, matE2_mul_matF2_ne⟩

/-- Explicit `Matrix (Fin 2) (Fin 2) ℂ` non-commutativity witness (Trap T16). -/
theorem matrix_fin2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.pauli1,
    InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies.pauli2, pauli1_pauli2_ne⟩

/-- Explicit `Matrix (Fin 4) (Fin 4) ℝ` non-commutativity witness (Trap T16). -/
theorem matrix_fin4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply] at h00

/-- Explicit `Matrix (Fin 8) (Fin 8) ℝ` non-commutativity witness (Trap T16). -/
theorem matrix_fin8_real_noncomm_witness :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply] at h00

/-- Explicit `Matrix (Fin 10) (Fin 10) ℝ` non-commutativity witness (Trap T16). -/
theorem matrix_fin10_real_noncomm_witness :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply] at h00

/-- Explicit `Matrix (Fin 10) (Fin 10) ℤ` non-commutativity witness (Trap T16). -/
theorem matrix_fin10_int_noncomm_witness :
    ∃ A B : Matrix (Fin 10) (Fin 10) ℤ, A * B ≠ B * A :=
  ⟨P_wittZ, J55Z, P_wittZ_mul_J55Z_ne⟩

/-- Non-commutativity witness inside `so24Submodule141` (`so(4,2)`). -/
theorem so24_noncommutative :
    ∃ X Y : GLThreeSector 1 4 1 ℝ,
      X ∈ so24Submodule141 ∧ Y ∈ so24Submodule141 ∧ X * Y ≠ Y * X := by
  let P0 : GLThreeSector 1 4 1 ℝ :=
    block3 0 (Matrix.of fun _ j => if j = 0 then (1 : ℝ) else 0) 0
           0 0 (Matrix.of fun i _ => if i = 0 then (-1 : ℝ) else 0)
           0 0 0
  have hP0 : P0 ∈ so24Submodule141 := by
    change P0ᵀ * G141 + G141 * P0 = 0
    unfold P0 G141
    rw [block3_transpose, block3_mul, block3_mul, block3_add]
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [block3, diag13, Matrix.mul_apply, Function.swap]
  refine ⟨Z_grade 1 4 1 ℝ, P0, Z_grade_mem_so24_141, hP0, ?_⟩
  intro hcomm
  have h00 := congrFun (congrFun hcomm (Sum.inl 0)) (Sum.inr (Sum.inl 0))
  simp [Z_grade_eq_block3, P0, block3, Matrix.mul_apply] at h00

/-- Non-commutativity witness inside `osp14Submodule` (`osp(1|4)`). -/
theorem osp14_noncommutative :
    ∃ X Y : GLThreeSector 2 1 2 ℂ,
      X ∈ osp14Submodule ∧ Y ∈ osp14Submodule ∧ X * Y ≠ Y * X := by
  refine ⟨sl41Z_grade, osp14Q 0, sl41Z_grade_mem_osp14, osp14Q_mem_osp14 0, ?_⟩
  intro hcomm
  have h02 := congrFun (congrFun hcomm (Sum.inl 0)) (Sum.inr (Sum.inl 0))
  simp [sl41Z_grade, Z_grade_eq_block3, osp14Q, sl41Q, sl41Qb, block3,
    Matrix.mul_apply, Fintype.sum_sum_type] at h02

/-- Non-commutativity witness inside `su2SPlusSu2TSubmoduleR` (`su(2)_S ⊕ su(2)_T`),
alongside `gamowTeller_obstruction_generates_spin` (`[Y_{0j}, Y_{1j}] = i S₂ ≠ 0`). -/
theorem su2_prod_and_gamowTeller_noncommutative :
    (∃ X Y : GLThreeSector 2 0 2 ℂ,
      X ∈ su2SPlusSu2TSubmoduleR ∧ Y ∈ su2SPlusSu2TSubmoduleR ∧ X * Y ≠ Y * X) ∧
    (∀ j : Fin 3, tensorBracket (su4GamowTellerGen pauliTripleM2C 0 j)
        (su4GamowTellerGen pauliTripleM2C 1 j) = Complex.I • su4SpinGen pauliTripleM2C 2) := by
  refine ⟨⟨Complex.I • embSu4S 0, Complex.I • embSu4S 1,
    (su4R_wigner_generators_mem 0 0).1, (su4R_wigner_generators_mem 1 0).1, ?_⟩,
    fun j => gamowTeller_obstruction_generates_spin pauliTripleM2C j⟩
  intro hcomm
  have h1 : (Complex.I • embSu4S 0) * (Complex.I • embSu4S 1) =
      (Complex.I • embSu4S 1) * (Complex.I • embSu4S 0) := hcomm
  have h2 : embSu4S 0 * embSu4S 1 = embSu4S 1 * embSu4S 0 := by
    have hsm : (Complex.I * Complex.I) • (embSu4S 0 * embSu4S 1) =
        (Complex.I * Complex.I) • (embSu4S 1 * embSu4S 0) := by
      simpa [smul_mul_smul] using h1
    rw [Complex.I_mul_I, neg_one_smul, neg_one_smul] at hsm
    exact neg_inj.mp hsm
  have hS0 : embSu4S 0 = spinPairToThreeSector (((1 / 2 : ℂ) • pauliBasis 0) ⊗ₜ[ℂ] 1) := by
    dsimp [embSu4S, wignerS, spinGenVec, su4SpinGen, pauliTripleM2C]
    change spinPairToThreeSector ((1 / 2 : ℂ) • (pauliBasis 0 ⊗ₜ[ℂ] (1 : M2C))) = _
    rw [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul]
  have hS1 : embSu4S 1 = spinPairToThreeSector (((1 / 2 : ℂ) • pauliBasis 1) ⊗ₜ[ℂ] 1) := by
    dsimp [embSu4S, wignerS, spinGenVec, su4SpinGen, pauliTripleM2C]
    change spinPairToThreeSector ((1 / 2 : ℂ) • (pauliBasis 1 ⊗ₜ[ℂ] (1 : M2C))) = _
    rw [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul]
  rw [hS0, hS1, spinPairToThreeSector_tmul, spinPairToThreeSector_tmul] at h2
  have h00 := congrFun (congrFun h2 (Sum.inl 0)) (Sum.inl 0)
  simp [block3, pauliBasis, I₁, I₂, σPlus, σMinus, Matrix.mul_apply, Fintype.sum_sum_type] at h00
  rw [Complex.ext_iff] at h00
  norm_num at h00

end NonCommWitnesses

#print axioms KleinToFiveGraded
#print axioms complementKleinFunctor
#print axioms kleinToFiveGraded_comp_complement
#print axioms o55CompactGroupKleinPair
#print axioms o55LeviGroupKleinPair
#print axioms o55_group_klein_no_complex_structure
#print axioms KleinPairObj.ofUnifiedCartan
#print axioms KleinPairObj.ofTripotentFrame
#print axioms kleinPairFstHom_surjective
#print axioms so24ToSo55KleinHom
#print axioms so24_to_so55_threeSector_naturality
#print axioms so55Lie181EquivSo55Obj
#print axioms osp14ToSl41KleinHom
#print axioms osp14_to_sl41_threeSector_naturality
#print axioms sl2SPlusSl2TToSl4CKleinHom
#print axioms sl2_to_sl4_threeSector_naturality
#print axioms su2ProdToSU4KleinHomR
#print axioms su2ProdToSU4GroupKleinHom
#print axioms so24_noncommutative
#print axioms osp14_noncommutative
#print axioms su2_prod_and_gamowTeller_noncommutative

end InfoGeometry.Categorical.KleinPairFiveGradedFunctor

