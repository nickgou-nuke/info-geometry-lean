/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Yoneda
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import InfoGeometry.Superalgebra.GunaydinGurseyOctonionConfinement
import InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian

/-!
# Archetypes 7 & 8: Projective Encoding of the Associative Nucleus & Contextual Meaning

Formalizes Archetypes 7 and 8 in Lean 4:

1. **Archetype 7 (Projective Encoding of the Associative Nucleus)**:
   - General non-associative algebra `NonAssocAlg K A` with bilinear multiplication `mul` and
     trilinear `associator mul x y z = mul (mul x y) z - mul x (mul y z)`.
   - The associative nucleus `nucleusSubmodule mul : Submodule K A`, closed under `mul` via
     the four-term Teichmüller associator identity (`nucleus_mul_mem`) with associative
     restriction (`nucleus_mul_assoc`).
   - Projective embedding `projectiveNucleusEmbed : ℙ K (nucleusSubmodule mul) → ℙ K A`
     (`projectiveNucleusEmbed_injective`) whose image is `{p | IsInProjectiveNucleus mul p}`
     (`mem_range_projectiveNucleusEmbed_iff`).
   - Scoped `AddCommGroup (SplitOctonion K)` and `Module K (SplitOctonion K)` instances matching
     `SplitOctonion.add`/`neg`/`sub`/`scale`, bilinear `splitOctonionMulBilinear`, exact
     classification `splitOctonion_inNucleus_iff_scalar`, and uniqueness of the projective
     nucleus `splitOctonion_projectiveNucleus_unique` (`Nonempty` and `Subsingleton` of
     `ℙ K (SplitOctonionNucleus K)`).

2. **Archetype 8 (Contextual Meaning — Firthian Company & Yoneda)**:
   - Distributional context radical `contextRadical eval := LinearMap.ker eval`, quotient
     embedding `contextualMeaningEquiv`, and separation `proper_company_injective_iff`.
   - Concrete `2 × 2` matrix trace pairings: `diagCompanyTrace` has kernel equal to the
     fermionic `soulSubmodule K` (`diagCompanyTrace_ker_eq_soul`, `≠ ⊥`), whereas
     `fullCompanyTrace` has trivial kernel (`fullCompanyTrace_ker_eq_bot`) and separates all
     operators.
   - Categorical Yoneda meaning equivalence `yoneda_meaning_iso_iff` and hom bijection
     `yoneda_hom_company_equiv` via `CategoryTheory.Yoneda.fullyFaithful`, plus
     noncommutative matrix witness `matrix2K_noncomm_witness`.
-/

namespace InfoGeometry.Archetypes.ProjectiveNucleusContextualCompany

open scoped LinearAlgebra.Projectivization

section Archetype7

/-! ### Archetype 7: Projective Encoding of the Associative Nucleus -/

/-- A unital non-associative `K`-algebra with `K`-bilinear multiplication. -/
structure NonAssocAlg (K A : Type*) [Field K] [AddCommGroup A] [Module K A] where
  mul : A →ₗ[K] A →ₗ[K] A
  one : A
  one_mul : ∀ x : A, mul one x = x
  mul_one : ∀ x : A, mul x one = x

/-- The trilinear associator `(x * y) * z - x * (y * z)` for a bilinear multiplication. -/
def associator {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (mul : A →ₗ[K] A →ₗ[K] A) (x y z : A) : A :=
  mul (mul x y) z - mul x (mul y z)

/-- Predicate stating that `a` associates with all pairs `x, y : A` in all three slots. -/
def InNucleus {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    (mul : A →ₗ[K] A →ₗ[K] A) (a : A) : Prop :=
  ∀ x y : A,
    associator mul a x y = 0 ∧ associator mul x a y = 0 ∧ associator mul x y a = 0

section GeneralNucleus

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
variable (mul : A →ₗ[K] A →ₗ[K] A)

private lemma associator_zero_left (x y : A) : associator mul 0 x y = 0 := by
  simp [associator]

private lemma associator_zero_mid (x y : A) : associator mul x 0 y = 0 := by
  simp [associator]

private lemma associator_zero_right (x y : A) : associator mul x y 0 = 0 := by
  simp [associator]

private lemma associator_add_left (a b x y : A) :
    associator mul (a + b) x y = associator mul a x y + associator mul b x y := by
  simp only [associator, map_add, LinearMap.add_apply]
  abel

private lemma associator_add_mid (a b x y : A) :
    associator mul x (a + b) y = associator mul x a y + associator mul x b y := by
  simp only [associator, map_add, LinearMap.add_apply]
  abel

private lemma associator_add_right (a b x y : A) :
    associator mul x y (a + b) = associator mul x y a + associator mul x y b := by
  simp only [associator, map_add]
  abel

private lemma associator_smul_left (c : K) (a x y : A) :
    associator mul (c • a) x y = c • associator mul a x y := by
  simp only [associator, map_smul, LinearMap.smul_apply, smul_sub]

private lemma associator_smul_mid (c : K) (a x y : A) :
    associator mul x (c • a) y = c • associator mul x a y := by
  simp only [associator, map_smul, LinearMap.smul_apply, smul_sub]

private lemma associator_smul_right (c : K) (a x y : A) :
    associator mul x y (c • a) = c • associator mul x y a := by
  simp only [associator, map_smul, smul_sub]

/-- The four-term Teichmüller associator identity for any bilinear multiplication. -/
theorem teichmuller_associator_identity (w x y z : A) :
    associator mul (mul w x) y z - associator mul w (mul x y) z +
      associator mul w x (mul y z) =
    mul (associator mul w x y) z + mul w (associator mul x y z) := by
  simp only [associator, map_sub, LinearMap.sub_apply]
  abel

/-- The associative nucleus as a `K`-submodule of `A`. -/
def nucleusSubmodule : Submodule K A where
  carrier := {a : A | InNucleus mul a}
  zero_mem' x y :=
    ⟨associator_zero_left mul x y, associator_zero_mid mul x y, associator_zero_right mul x y⟩
  add_mem' {a b} ha hb x y := by
    refine ⟨?_, ?_, ?_⟩
    · rw [associator_add_left, (ha x y).1, (hb x y).1, add_zero]
    · rw [associator_add_mid, (ha x y).2.1, (hb x y).2.1, add_zero]
    · rw [associator_add_right, (ha x y).2.2, (hb x y).2.2, add_zero]
  smul_mem' c {a} ha x y := by
    refine ⟨?_, ?_, ?_⟩
    · rw [associator_smul_left, (ha x y).1, smul_zero]
    · rw [associator_smul_mid, (ha x y).2.1, smul_zero]
    · rw [associator_smul_right, (ha x y).2.2, smul_zero]

@[simp]
theorem mem_nucleusSubmodule {a : A} :
    a ∈ nucleusSubmodule mul ↔ InNucleus mul a :=
  Iff.rfl

/-- The associative nucleus is closed under multiplication via the Teichmüller identity. -/
theorem nucleus_mul_mem {a b : A} (ha : a ∈ nucleusSubmodule mul)
    (hb : b ∈ nucleusSubmodule mul) : mul a b ∈ nucleusSubmodule mul := by
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · have hT := teichmuller_associator_identity mul a b x y
    rw [(ha (mul b x) y).1, (ha b (mul x y)).1, (ha b x).1, (hb x y).1] at hT
    simpa only [map_zero, LinearMap.zero_apply, sub_zero, add_zero] using hT
  · have hT := teichmuller_associator_identity mul x a b y
    rw [(hb (mul x a) y).2.1, (ha x (mul b y)).2.1, (ha x b).2.1, (ha b y).1] at hT
    simpa only [map_zero, LinearMap.zero_apply, zero_sub, add_zero, neg_eq_zero] using hT
  · have hT := teichmuller_associator_identity mul x y a b
    rw [(ha (mul x y) b).2.1, (hb x (mul y a)).2.2, (ha x y).2.2, (ha y b).2.1] at hT
    simpa only [map_zero, LinearMap.zero_apply, sub_zero, zero_add] using hT

/-- Multiplication restricted to `nucleusSubmodule mul`. -/
def nucleusMul (a b : nucleusSubmodule mul) : nucleusSubmodule mul :=
  ⟨mul a.1 b.1, nucleus_mul_mem mul a.2 b.2⟩

/-- Multiplication on the associative nucleus is associative. -/
theorem nucleus_mul_assoc (a b c : nucleusSubmodule mul) :
    nucleusMul mul (nucleusMul mul a b) c = nucleusMul mul a (nucleusMul mul b c) := by
  ext
  change mul (mul a.1 b.1) c.1 = mul a.1 (mul b.1 c.1)
  exact sub_eq_zero.mp (a.2 b.1 c.1).1

private lemma nucleus_subtype_injective :
    Function.Injective (nucleusSubmodule mul).subtype :=
  Subtype.coe_injective

/-- Embedding of the projectivized associative nucleus into `ℙ K A`. -/
def projectiveNucleusEmbed : ℙ K (nucleusSubmodule mul) → ℙ K A :=
  Projectivization.map (nucleusSubmodule mul).subtype (nucleus_subtype_injective mul)

/-- The projective nucleus embedding is injective. -/
theorem projectiveNucleusEmbed_injective :
    Function.Injective (projectiveNucleusEmbed mul) :=
  Projectivization.map_injective (nucleusSubmodule mul).subtype (nucleus_subtype_injective mul)

/-- Predicate on `ℙ K A` characterizing rays contained in the associative nucleus. -/
def IsInProjectiveNucleus : ℙ K A → Prop :=
  Projectivization.lift
    (f := fun v : { v : A // v ≠ 0 } => (v : A) ∈ nucleusSubmodule mul)
    (hf := by
      intro a b t ht
      apply propext
      have ht0 : t ≠ 0 := by
        intro h0
        have : (a : A) = 0 := by simpa [h0] using ht
        exact a.2 this
      constructor
      · intro ha
        have hmem : t • (b : A) ∈ nucleusSubmodule mul := ht ▸ ha
        have hinv : t⁻¹ • (t • (b : A)) ∈ nucleusSubmodule mul :=
          (nucleusSubmodule mul).smul_mem t⁻¹ hmem
        simpa [inv_smul_smul₀ ht0] using hinv
      · intro hb
        rw [ht]
        exact (nucleusSubmodule mul).smul_mem t hb)

@[simp]
theorem isInProjectiveNucleus_mk_iff (v : A) (hv : v ≠ 0) :
    IsInProjectiveNucleus mul (Projectivization.mk K v hv) ↔ v ∈ nucleusSubmodule mul := by
  simp [IsInProjectiveNucleus]

/-- A projective point lies in the range of `projectiveNucleusEmbed` iff it lies in the
projective nucleus `IsInProjectiveNucleus`. -/
theorem mem_range_projectiveNucleusEmbed_iff (p : ℙ K A) :
    p ∈ Set.range (projectiveNucleusEmbed mul) ↔ IsInProjectiveNucleus mul p := by
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Projectivization.ind with | h v hv =>
    dsimp only [projectiveNucleusEmbed]
    rw [Projectivization.map_mk (nucleusSubmodule mul).subtype (nucleus_subtype_injective mul),
      isInProjectiveNucleus_mk_iff]
    exact v.2
  · induction p using Projectivization.ind with | h v hv =>
    intro hp
    rw [isInProjectiveNucleus_mk_iff] at hp
    refine ⟨Projectivization.mk K ⟨v, hp⟩ (fun h0 => hv (congrArg Subtype.val h0)), ?_⟩
    dsimp only [projectiveNucleusEmbed]
    rw [Projectivization.map_mk (nucleusSubmodule mul).subtype (nucleus_subtype_injective mul)]
    rfl

end GeneralNucleus

section SplitOctonionNucleusSection

open InfoGeometry.Superalgebra.GunaydinGursey

private lemma splitOctonion_add_assoc {R : Type*} [Ring R] (X Y Z : SplitOctonion R) :
    SplitOctonion.add (SplitOctonion.add X Y) Z =
      SplitOctonion.add X (SplitOctonion.add Y Z) := by
  ext <;> simp [SplitOctonion.add, ColorVec3.add, add_assoc]

private lemma splitOctonion_zero_add {R : Type*} [Ring R] (X : SplitOctonion R) :
    SplitOctonion.add SplitOctonion.zero X = X := by
  ext <;> simp [SplitOctonion.add, SplitOctonion.zero, ColorVec3.add, ColorVec3.zero]

private lemma splitOctonion_add_zero {R : Type*} [Ring R] (X : SplitOctonion R) :
    SplitOctonion.add X SplitOctonion.zero = X := by
  ext <;> simp [SplitOctonion.add, SplitOctonion.zero, ColorVec3.add, ColorVec3.zero]

private lemma splitOctonion_add_comm {R : Type*} [Ring R] (X Y : SplitOctonion R) :
    SplitOctonion.add X Y = SplitOctonion.add Y X := by
  ext <;> simp [SplitOctonion.add, ColorVec3.add, add_comm]

private lemma splitOctonion_neg_add_cancel {R : Type*} [Ring R] (X : SplitOctonion R) :
    SplitOctonion.add (SplitOctonion.neg X) X = SplitOctonion.zero := by
  ext <;> simp [SplitOctonion.add, SplitOctonion.neg, SplitOctonion.zero,
    ColorVec3.add, ColorVec3.neg, ColorVec3.zero]

private lemma splitOctonion_sub_eq_add_neg {R : Type*} [Ring R] (X Y : SplitOctonion R) :
    SplitOctonion.sub X Y = SplitOctonion.add X (SplitOctonion.neg Y) := by
  ext <;> simp [SplitOctonion.sub, SplitOctonion.add, SplitOctonion.neg,
    ColorVec3.sub, ColorVec3.add, ColorVec3.neg, sub_eq_add_neg]

private lemma splitOctonion_one_smul {K : Type*} [CommRing K] (X : SplitOctonion K) :
    SplitOctonion.scale 1 X = X := by
  ext <;> simp [SplitOctonion.scale, ColorVec3.smul]

private lemma splitOctonion_mul_smul {K : Type*} [CommRing K]
    (c d : K) (X : SplitOctonion K) :
    SplitOctonion.scale (c * d) X = SplitOctonion.scale c (SplitOctonion.scale d X) := by
  ext <;> simp [SplitOctonion.scale, ColorVec3.smul, mul_assoc]

private lemma splitOctonion_smul_zero {K : Type*} [CommRing K] (c : K) :
    SplitOctonion.scale c SplitOctonion.zero = SplitOctonion.zero := by
  ext <;> simp [SplitOctonion.scale, SplitOctonion.zero, ColorVec3.smul, ColorVec3.zero]

private lemma splitOctonion_smul_add {K : Type*} [CommRing K]
    (c : K) (X Y : SplitOctonion K) :
    SplitOctonion.scale c (SplitOctonion.add X Y) =
      SplitOctonion.add (SplitOctonion.scale c X) (SplitOctonion.scale c Y) := by
  ext <;> simp [SplitOctonion.scale, SplitOctonion.add, ColorVec3.smul, ColorVec3.add, mul_add]

private lemma splitOctonion_add_smul {K : Type*} [CommRing K]
    (c d : K) (X : SplitOctonion K) :
    SplitOctonion.scale (c + d) X =
      SplitOctonion.add (SplitOctonion.scale c X) (SplitOctonion.scale d X) := by
  ext <;> simp [SplitOctonion.scale, SplitOctonion.add, ColorVec3.smul, ColorVec3.add, add_mul]

private lemma splitOctonion_zero_smul {K : Type*} [CommRing K] (X : SplitOctonion K) :
    SplitOctonion.scale 0 X = SplitOctonion.zero := by
  ext <;> simp [SplitOctonion.scale, SplitOctonion.zero, ColorVec3.smul, ColorVec3.zero]

/-- Scoped `AddCommGroup` structure on `SplitOctonion R` matching `add`/`neg`/`sub`/`zero`. -/
scoped instance splitOctonionAddCommGroup (R : Type*) [Ring R] :
    AddCommGroup (SplitOctonion R) where
  add := SplitOctonion.add
  zero := SplitOctonion.zero
  neg := SplitOctonion.neg
  sub := SplitOctonion.sub
  nsmul := @nsmulRec (SplitOctonion R) ⟨SplitOctonion.zero⟩ ⟨SplitOctonion.add⟩
  zsmul := @zsmulRec (SplitOctonion R) ⟨SplitOctonion.zero⟩ ⟨SplitOctonion.add⟩
    ⟨SplitOctonion.neg⟩ (@nsmulRec (SplitOctonion R) ⟨SplitOctonion.zero⟩ ⟨SplitOctonion.add⟩)
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  add_assoc := splitOctonion_add_assoc
  zero_add := splitOctonion_zero_add
  add_zero := splitOctonion_add_zero
  add_comm := splitOctonion_add_comm
  neg_add_cancel := splitOctonion_neg_add_cancel
  sub_eq_add_neg := splitOctonion_sub_eq_add_neg

/-- Scoped `Module K` structure on `SplitOctonion K` matching `SplitOctonion.scale`. -/
scoped instance splitOctonionModule (K : Type*) [CommRing K] :
    Module K (SplitOctonion K) where
  smul := SplitOctonion.scale
  one_smul := splitOctonion_one_smul
  mul_smul := splitOctonion_mul_smul
  smul_zero := splitOctonion_smul_zero
  smul_add := splitOctonion_smul_add
  add_smul := splitOctonion_add_smul
  zero_smul := splitOctonion_zero_smul

@[simp]
theorem splitOctonion_smul_eq_scale {K : Type*} [CommRing K] (c : K) (X : SplitOctonion K) :
    c • X = SplitOctonion.scale c X :=
  rfl

@[simp]
theorem splitOctonion_zero_eq_zero {R : Type*} [Ring R] :
    (0 : SplitOctonion R) = SplitOctonion.zero :=
  rfl

@[simp]
theorem splitOctonion_add_eq_add {R : Type*} [Ring R] (X Y : SplitOctonion R) :
    X + Y = SplitOctonion.add X Y :=
  rfl

@[simp]
theorem splitOctonion_sub_eq_sub {R : Type*} [Ring R] (X Y : SplitOctonion R) :
    X - Y = SplitOctonion.sub X Y :=
  rfl

/-- Bilinear multiplication on `SplitOctonion K`. -/
def splitOctonionMulBilinear (K : Type*) [CommRing K] :
    SplitOctonion K →ₗ[K] SplitOctonion K →ₗ[K] SplitOctonion K where
  toFun X :=
    { toFun := fun Y => SplitOctonion.mul X Y
      map_add' := fun Y Z => by
        change SplitOctonion.mul X (SplitOctonion.add Y Z) =
          SplitOctonion.add (SplitOctonion.mul X Y) (SplitOctonion.mul X Z)
        dsimp [SplitOctonion.mul, SplitOctonion.add, ColorVec3.dot, ColorVec3.cross,
          ColorVec3.smul, ColorVec3.add, ColorVec3.sub]
        ext <;> ring
      map_smul' := fun c Y => by
        change SplitOctonion.mul X (SplitOctonion.scale c Y) =
          SplitOctonion.scale c (SplitOctonion.mul X Y)
        dsimp [SplitOctonion.mul, SplitOctonion.scale, ColorVec3.dot, ColorVec3.cross,
          ColorVec3.smul, ColorVec3.add, ColorVec3.sub]
        ext <;> ring }
  map_add' X Y := by
    refine LinearMap.ext fun Z => ?_
    change SplitOctonion.mul (SplitOctonion.add X Y) Z =
      SplitOctonion.add (SplitOctonion.mul X Z) (SplitOctonion.mul Y Z)
    dsimp [SplitOctonion.mul, SplitOctonion.add, ColorVec3.dot, ColorVec3.cross,
      ColorVec3.smul, ColorVec3.add, ColorVec3.sub]
    ext <;> ring
  map_smul' c X := by
    refine LinearMap.ext fun Z => ?_
    change SplitOctonion.mul (SplitOctonion.scale c X) Z =
      SplitOctonion.scale c (SplitOctonion.mul X Z)
    dsimp [SplitOctonion.mul, SplitOctonion.scale, ColorVec3.dot, ColorVec3.cross,
      ColorVec3.smul, ColorVec3.add, ColorVec3.sub]
    ext <;> ring

/-- Unital non-associative algebra instance for the split octonions over a field `K`. -/
def splitOctonionAlg (K : Type*) [Field K] : NonAssocAlg K (SplitOctonion K) where
  mul := splitOctonionMulBilinear K
  one := SplitOctonion.one
  one_mul X := by
    change SplitOctonion.mul SplitOctonion.one X = X
    dsimp [SplitOctonion.mul, SplitOctonion.one, ColorVec3.zero,
      ColorVec3.dot, ColorVec3.cross, ColorVec3.smul, ColorVec3.add, ColorVec3.sub]
    ext <;> ring
  mul_one X := by
    change SplitOctonion.mul X SplitOctonion.one = X
    dsimp [SplitOctonion.mul, SplitOctonion.one, ColorVec3.zero,
      ColorVec3.dot, ColorVec3.cross, ColorVec3.smul, ColorVec3.add, ColorVec3.sub]
    ext <;> ring

@[simp]
theorem associator_splitOctonionMulBilinear {K : Type*} [Field K] (X Y Z : SplitOctonion K) :
    associator (splitOctonionMulBilinear K) X Y Z = SplitOctonion.associator X Y Z :=
  rfl

/-- The associative nucleus submodule of `SplitOctonion K`. -/
abbrev SplitOctonionNucleus (K : Type*) [Field K] : Submodule K (SplitOctonion K) :=
  nucleusSubmodule (splitOctonionMulBilinear K)

/-- Exact classification of the associative nucleus of the split octonions:
an element lies in `SplitOctonionNucleus K` if and only if it is a scalar multiple of `1`. -/
theorem splitOctonion_inNucleus_iff_scalar {K : Type*} [Field K] (X : SplitOctonion K) :
    X ∈ SplitOctonionNucleus K ↔ ∃ c : K, X = SplitOctonion.scale c SplitOctonion.one := by
  constructor
  · intro hX
    rcases X with ⟨a, ⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩, b⟩
    have hU1 := (hX SplitOctonion.e1 (SplitOctonion.quark ColorVec3.e1)).1
    have hU2 := (hX SplitOctonion.e1 (SplitOctonion.quark ColorVec3.e2)).1
    have hV1 := (hX SplitOctonion.e2 (SplitOctonion.antiquark ColorVec3.e1)).1
    have hV2 := (hX SplitOctonion.e2 (SplitOctonion.antiquark ColorVec3.e2)).1
    rw [associator_splitOctonionMulBilinear] at hU1 hU2 hV1 hV2
    have hu1 : u1 = 0 := by
      have hc := congrArg (fun Z : SplitOctonion K => Z.v.c3) hU2
      simpa [SplitOctonion.associator, SplitOctonion.mul, SplitOctonion.e1,
        SplitOctonion.quark, SplitOctonion.zero, SplitOctonion.sub,
        ColorVec3.e2, ColorVec3.zero, ColorVec3.dot, ColorVec3.cross,
        ColorVec3.smul, ColorVec3.add, ColorVec3.sub] using hc
    have hu2 : u2 = 0 := by
      have hc := congrArg (fun Z : SplitOctonion K => Z.v.c3) hU1
      simpa [SplitOctonion.associator, SplitOctonion.mul, SplitOctonion.e1,
        SplitOctonion.quark, SplitOctonion.zero, SplitOctonion.sub,
        ColorVec3.e1, ColorVec3.zero, ColorVec3.dot, ColorVec3.cross,
        ColorVec3.smul, ColorVec3.add, ColorVec3.sub] using hc
    have hu3 : u3 = 0 := by
      have hc := congrArg (fun Z : SplitOctonion K => Z.v.c2) hU1
      simpa [SplitOctonion.associator, SplitOctonion.mul, SplitOctonion.e1,
        SplitOctonion.quark, SplitOctonion.zero, SplitOctonion.sub,
        ColorVec3.e1, ColorVec3.zero, ColorVec3.dot, ColorVec3.cross,
        ColorVec3.smul, ColorVec3.add, ColorVec3.sub] using hc
    have hv1 : v1 = 0 := by
      have hc := congrArg (fun Z : SplitOctonion K => Z.u.c3) hV2
      simpa [SplitOctonion.associator, SplitOctonion.mul, SplitOctonion.e2,
        SplitOctonion.antiquark, SplitOctonion.zero, SplitOctonion.sub,
        ColorVec3.e2, ColorVec3.zero, ColorVec3.dot, ColorVec3.cross,
        ColorVec3.smul, ColorVec3.add, ColorVec3.sub] using hc
    have hv2 : v2 = 0 := by
      have hc := congrArg (fun Z : SplitOctonion K => Z.u.c3) hV1
      simpa [SplitOctonion.associator, SplitOctonion.mul, SplitOctonion.e2,
        SplitOctonion.antiquark, SplitOctonion.zero, SplitOctonion.sub,
        ColorVec3.e1, ColorVec3.zero, ColorVec3.dot, ColorVec3.cross,
        ColorVec3.smul, ColorVec3.add, ColorVec3.sub] using hc
    have hv3 : v3 = 0 := by
      have hc := congrArg (fun Z : SplitOctonion K => Z.u.c2) hV1
      simpa [SplitOctonion.associator, SplitOctonion.mul, SplitOctonion.e2,
        SplitOctonion.antiquark, SplitOctonion.zero, SplitOctonion.sub,
        ColorVec3.e1, ColorVec3.zero, ColorVec3.dot, ColorVec3.cross,
        ColorVec3.smul, ColorVec3.add, ColorVec3.sub] using hc
    subst hu1 hu2 hu3 hv1 hv2 hv3
    have hAB := (hX (SplitOctonion.quark ColorVec3.e1) (SplitOctonion.quark ColorVec3.e2)).1
    rw [associator_splitOctonionMulBilinear] at hAB
    have hab : a - b = 0 := by
      have hc := congrArg (fun Z : SplitOctonion K => Z.v.c3) hAB
      simpa [SplitOctonion.associator, SplitOctonion.mul, SplitOctonion.quark,
        SplitOctonion.zero, SplitOctonion.sub, ColorVec3.e1, ColorVec3.e2,
        ColorVec3.zero, ColorVec3.dot, ColorVec3.cross, ColorVec3.smul,
        ColorVec3.add, ColorVec3.sub] using hc
    have heq : a = b := sub_eq_zero.mp hab
    subst heq
    refine ⟨a, ?_⟩
    ext <;> simp [SplitOctonion.scale, SplitOctonion.one, ColorVec3.smul, ColorVec3.zero]
  · rintro ⟨c, rfl⟩
    intro Y Z
    simpa [associator_splitOctonionMulBilinear] using
      SplitOctonion.color_singlet_in_associative_nucleus c Y Z

/-- The projectivized associative nucleus of the split octonions consists of a unique point
`[SplitOctonion.one]`. -/
theorem splitOctonion_projectiveNucleus_unique (K : Type*) [Field K] :
    Nonempty (ℙ K (SplitOctonionNucleus K)) ∧ Subsingleton (ℙ K (SplitOctonionNucleus K)) := by
  have hone_mem : SplitOctonion.one ∈ SplitOctonionNucleus K :=
    (splitOctonion_inNucleus_iff_scalar SplitOctonion.one).mpr
      ⟨1, by ext <;> simp [SplitOctonion.scale, SplitOctonion.one, ColorVec3.smul, ColorVec3.zero]⟩
  have hone_ne : (⟨SplitOctonion.one, hone_mem⟩ : SplitOctonionNucleus K) ≠ 0 := by
    intro h0
    have ha : (1 : K) = 0 := congrArg (fun Z : SplitOctonionNucleus K => Z.1.a) h0
    exact one_ne_zero ha
  refine ⟨⟨Projectivization.mk K ⟨SplitOctonion.one, hone_mem⟩ hone_ne⟩, ⟨fun p q => ?_⟩⟩
  induction p using Projectivization.ind with | h x hx =>
  induction q using Projectivization.ind with | h y hy =>
  rcases (splitOctonion_inNucleus_iff_scalar x.1).mp x.2 with ⟨cx, hcx⟩
  rcases (splitOctonion_inNucleus_iff_scalar y.1).mp y.2 with ⟨cy, hcy⟩
  have hcy0 : cy ≠ 0 := by
    intro h0
    apply hy
    apply Subtype.ext
    change y.1 = SplitOctonion.zero
    rw [hcy, h0]
    ext <;> simp [SplitOctonion.scale, SplitOctonion.one, SplitOctonion.zero,
      ColorVec3.smul, ColorVec3.zero]
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨cx * cy⁻¹, ?_⟩
  apply Subtype.ext
  change SplitOctonion.scale (cx * cy⁻¹) y.1 = x.1
  rw [hcx, hcy]
  ext <;> simp [SplitOctonion.scale, SplitOctonion.one, ColorVec3.smul, ColorVec3.zero,
    mul_assoc, inv_mul_cancel₀ hcy0]

end SplitOctonionNucleusSection

end Archetype7

section Archetype8

/-! ### Archetype 8: Contextual Meaning (Firthian Company & Yoneda) -/

section FirthianContext

variable {R W C : Type*} [Ring R] [AddCommGroup W] [Module R W]

/-- The Firthian context radical: words whose contextual profile vanishes across all `C`. -/
def contextRadical (eval : W →ₗ[R] (C → R)) : Submodule R W :=
  LinearMap.ker eval

/-- Two words keep the same contextual company iff their difference lies in `contextRadical`. -/
theorem same_company_iff_sub_mem_contextRadical (eval : W →ₗ[R] (C → R)) (w₁ w₂ : W) :
    eval w₁ = eval w₂ ↔ (w₁ - w₂) ∈ contextRadical eval := by
  rw [contextRadical, LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- Quotienting words by their context radical embeds them linearly onto their range of
contextual profiles. -/
noncomputable def contextualMeaningEquiv (eval : W →ₗ[R] (C → R)) :
    (W ⧸ contextRadical eval) ≃ₗ[R] LinearMap.range eval :=
  eval.quotKerEquivRange

/-- A context family `C` is a proper company (injective evaluation) iff its radical is `⊥`. -/
theorem proper_company_injective_iff (eval : W →ₗ[R] (C → R)) :
    Function.Injective eval ↔ contextRadical eval = ⊥ :=
  LinearMap.ker_eq_bot.symm

end FirthianContext

section MatrixCompanyContrast

open Matrix
open InfoGeometry.Algebra.DeWittPeirceSuperalgebra
open InfoGeometry.Algebra.SupermatrixKoszul
open InfoGeometry.SuperGrassmannian.WeylBerezinian
open InfoGeometry.Supergeometry.PeirceDeWittSupertraceBerezinian

attribute [local instance] mat2ChiralPeirceSystem

/-- The diagonal (even-part) subalgebra of `2 × 2` matrices as a `K`-submodule. -/
def DiagonalSubalgebra (K : Type*) [Field K] : Submodule K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {D : Matrix (Fin 2) (Fin 2) K | evenPart D = D}
  zero_mem' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [evenPart]
  add_mem' {A B} hA hB := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [evenPart]
    · have hA01 := congrFun (congrFun hA 0) 1
      have hB01 := congrFun (congrFun hB 0) 1
      simp only [evenPart, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hA01 hB01
      simp [evenPart, ← hA01, ← hB01]
    · have hA10 := congrFun (congrFun hA 1) 0
      have hB10 := congrFun (congrFun hB 1) 0
      simp only [evenPart, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hA10 hB10
      simp [evenPart, ← hA10, ← hB10]
    · simp [evenPart]
  smul_mem' c {A} hA := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [evenPart]
    · have hA01 := congrFun (congrFun hA 0) 1
      simp only [evenPart, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hA01
      simp [evenPart, ← hA01]
    · have hA10 := congrFun (congrFun hA 1) 0
      simp only [evenPart, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hA10
      simp [evenPart, ← hA10]
    · simp [evenPart]

/-- The fermionic DeWitt soul submodule `{X | soul X = X}` under `mat2ChiralPeirceSystem K`. -/
def soulSubmodule (K : Type*) [Field K] : Submodule K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {X : Matrix (Fin 2) (Fin 2) K | soul X = X}
  zero_mem' := by
    change soul (0 : Matrix (Fin 2) (Fin 2) K) = 0
    rw [mat2_soul_eq_oddPart]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oddPart]
  add_mem' {A B} hA hB := by
    change soul (A + B) = A + B
    rw [soul_add, hA, hB]
  smul_mem' c {A} hA := by
    change soul A = A at hA
    change soul (c • A) = c • A
    rw [mat2_soul_eq_oddPart] at hA ⊢
    ext i j
    fin_cases i <;> fin_cases j
    · have hA00 := congrFun (congrFun hA 0) 0
      simp only [oddPart, Matrix.of_apply, Matrix.cons_val_zero] at hA00
      simp [oddPart, ← hA00]
    · simp [oddPart]
    · simp [oddPart]
    · have hA11 := congrFun (congrFun hA 1) 1
      simp only [oddPart, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hA11
      simp [oddPart, ← hA11]

/-- Trace pairing against diagonal matrices only (`DiagonalSubalgebra K`). -/
def diagCompanyTrace (K : Type*) [Field K] :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] (DiagonalSubalgebra K → K) where
  toFun X D := (X * D.1).trace
  map_add' X Y := by
    ext D
    simp [add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext D
    simp [Matrix.trace_smul]

/-- Trace pairing against the full matrix algebra `Matrix (Fin 2) (Fin 2) K`. -/
def fullCompanyTrace (K : Type*) [Field K] :
    Matrix (Fin 2) (Fin 2) K →ₗ[K] (Matrix (Fin 2) (Fin 2) K → K) where
  toFun X B := (X * B).trace
  map_add' X Y := by
    ext B
    simp [add_mul, Matrix.trace_add]
  map_smul' c X := by
    ext B
    simp [Matrix.trace_smul]

private lemma evenBlock_mem_diagonalSubalgebra {K : Type*} [Field K] (a d : K) :
    evenBlock a d ∈ DiagonalSubalgebra K := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evenBlock, evenPart]

/-- Diagonal trace pairing fails to be a proper company: its kernel is the entire
non-trivial fermionic `soulSubmodule K`. -/
theorem diagCompanyTrace_ker_eq_soul (K : Type*) [Field K] :
    contextRadical (diagCompanyTrace K) = soulSubmodule K ∧ soulSubmodule K ≠ ⊥ := by
  constructor
  · ext X
    rw [contextRadical, LinearMap.mem_ker]
    change diagCompanyTrace K X = 0 ↔ soul X = X
    rw [mat2_soul_eq_oddPart]
    constructor
    · intro hX
      have h00 : X 0 0 = 0 := by
        have h := congrFun hX ⟨evenBlock 1 0, evenBlock_mem_diagonalSubalgebra 1 0⟩
        simpa [diagCompanyTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
          evenBlock, Matrix.mul_apply] using h
      have h11 : X 1 1 = 0 := by
        have h := congrFun hX ⟨evenBlock 0 1, evenBlock_mem_diagonalSubalgebra 0 1⟩
        simpa [diagCompanyTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
          evenBlock, Matrix.mul_apply] using h
      ext i j
      fin_cases i <;> fin_cases j <;> simp [oddPart, h00, h11]
    · intro hX
      have h00 : X 0 0 = 0 := by
        have h := congrFun (congrFun hX 0) 0
        simpa [oddPart] using h.symm
      have h11 : X 1 1 = 0 := by
        have h := congrFun (congrFun hX 1) 1
        simpa [oddPart] using h.symm
      ext ⟨D, hD⟩
      have hD01 : D 0 1 = 0 := by
        have h := congrFun (congrFun hD 0) 1
        simpa [evenPart] using h.symm
      have hD10 : D 1 0 = 0 := by
        have h := congrFun (congrFun hD 1) 0
        simpa [evenPart] using h.symm
      simp [diagCompanyTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
        Matrix.mul_apply, h00, h11, hD01, hD10]
  · intro hbot
    have hmem : oddBlock (1 : K) 0 ∈ soulSubmodule K := by
      change soul (oddBlock (1 : K) 0) = oddBlock 1 0
      rw [mat2_soul_eq_oddPart]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [oddBlock, oddPart]
    rw [hbot, Submodule.mem_bot] at hmem
    have h01 := congrFun (congrFun hmem 0) 1
    simp [oddBlock] at h01

/-- Full `M₂(K)` trace pairing is a proper company: its kernel is `⊥`, so every matrix
is uniquely determined by its trace pairings against `M₂(K)`. -/
theorem fullCompanyTrace_ker_eq_bot (K : Type*) [Field K] :
    contextRadical (fullCompanyTrace K) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro X hX
  rw [contextRadical, LinearMap.mem_ker] at hX
  have h00 : X 0 0 = 0 := by
    have h := congrFun hX (evenBlock 1 0)
    simpa [fullCompanyTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      evenBlock, Matrix.mul_apply] using h
  have h11 : X 1 1 = 0 := by
    have h := congrFun hX (evenBlock 0 1)
    simpa [fullCompanyTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      evenBlock, Matrix.mul_apply] using h
  have h01 : X 0 1 = 0 := by
    have h := congrFun hX (oddBlock 0 1)
    simpa [fullCompanyTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      oddBlock, Matrix.mul_apply] using h
  have h10 : X 1 0 = 0 := by
    have h := congrFun hX (oddBlock 1 0)
    simpa [fullCompanyTrace, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      oddBlock, Matrix.mul_apply] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

/-- Closed noncommutative matrix witness over any nontrivial ring `K` (Trap T16 guard). -/
theorem matrix2K_noncomm_witness (K : Type*) [Ring K] [Nontrivial K] :
    ∃ A B : Matrix (Fin 2) (Fin 2) K, A * B ≠ B * A := by
  refine ⟨evenBlock 1 0, oddBlock 1 0, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [evenBlock, oddBlock, Matrix.mul_apply, Fin.sum_univ_two] at h01

end MatrixCompanyContrast

section YonedaCompany

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- Two objects in any category `C` are isomorphic iff their incoming presheaf companies
`yoneda.obj X` and `yoneda.obj Y` are naturally isomorphic. -/
theorem yoneda_meaning_iso_iff (X Y : C) :
    Nonempty (X ≅ Y) ↔ Nonempty (yoneda.obj X ≅ yoneda.obj Y) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨yoneda.mapIso e⟩
  · rintro ⟨e⟩
    exact ⟨CategoryTheory.Yoneda.fullyFaithful.preimageIso e⟩

/-- The Yoneda embedding induces a canonical bijection between morphisms `X ⟶ Y` and
natural transformations between their incoming companies `yoneda.obj X ⟶ yoneda.obj Y`. -/
def yoneda_hom_company_equiv (X Y : C) :
    (X ⟶ Y) ≃ (yoneda.obj X ⟶ yoneda.obj Y) :=
  CategoryTheory.Yoneda.fullyFaithful.homEquiv

end YonedaCompany

end Archetype8

end InfoGeometry.Archetypes.ProjectiveNucleusContextualCompany
