/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Determinant

/-!
# Finite-group projection onto a character sector

Twist a native representation by the inverse of a genuine unit-valued
character, then use Mathlib's `Representation.averageMap`. The group need
not be abelian and the module need not be finite dimensional. Invertibility
of the group order is required only for the normalized projector.

The projected-span statements distinguish a spanning family from a family
whose projection happens to span. No inner product or orthogonality is
assumed. See `docs/OPBASIS_SYMMETRY_QUOTIENT_CONTRACT.md` for provenance.
-/

noncomputable section

namespace InfoGeometry.Algebra.FiniteGroupCharacterProjection

variable {k G V W : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The inverse-character twist is a native representation. -/
def twist (ρ : Representation k G V) (χ : G →* kˣ) : Representation k G V where
  toFun g := (↑((χ g)⁻¹) : k) • ρ g
  map_one' := by ext v; simp
  map_mul' g h := by
    ext v
    simp [Module.End.mul_apply, smul_smul, mul_comm]

@[simp] theorem twist_apply (ρ : Representation k G V) (χ : G →* kˣ)
    (g : G) (v : V) : twist ρ χ g v = (↑((χ g)⁻¹) : k) • ρ g v := rfl

/-- The scalar-character sector, represented as a native invariant submodule. -/
def sector (ρ : Representation k G V) (χ : G →* kˣ) : Submodule k V :=
  (twist ρ χ).invariants

theorem mem_sector_iff (ρ : Representation k G V) (χ : G →* kˣ) (v : V) :
    v ∈ sector ρ χ ↔ ∀ g, ρ g v = (χ g : k) • v := by
  change (∀ g, (↑((χ g)⁻¹) : k) • ρ g v = v) ↔ _
  constructor
  · intro hv g
    simpa only [smul_smul, Units.mul_inv, one_smul] using
      congrArg (fun w : V => (χ g : k) • w) (hv g)
  · intro hv g
    rw [hv g, smul_smul, Units.inv_mul, one_smul]

section Average

variable [Fintype G] [Invertible (Fintype.card G : k)]

/-- Normalized projection, with all averaging supplied by Mathlib. -/
def projector (ρ : Representation k G V) (χ : G →* kˣ) : V →ₗ[k] V :=
  (twist ρ χ).averageMap

theorem projector_apply (ρ : Representation k G V) (χ : G →* kˣ) (v : V) :
    projector ρ χ v =
      ⅟(Fintype.card G : k) • ∑ g : G, (↑((χ g)⁻¹) : k) • ρ g v := by
  simp [projector, Representation.averageMap, GroupAlgebra.average, map_sum,
    MonoidAlgebra.of_apply]

theorem projector_mem (ρ : Representation k G V) (χ : G →* kˣ) (v : V) :
    projector ρ χ v ∈ sector ρ χ :=
  Representation.averageMap_invariant (twist ρ χ) v

theorem projector_id (ρ : Representation k G V) (χ : G →* kˣ)
    (v : V) (hv : v ∈ sector ρ χ) : projector ρ χ v = v :=
  Representation.averageMap_id (twist ρ χ) v hv

theorem projector_isProj (ρ : Representation k G V) (χ : G →* kˣ) :
    LinearMap.IsProj (sector ρ χ) (projector ρ χ) :=
  Representation.isProj_averageMap (twist ρ χ)

theorem projector_idempotent (ρ : Representation k G V) (χ : G →* kˣ) :
    projector ρ χ * projector ρ χ = projector ρ χ :=
  (projector_isProj ρ χ).isIdempotentElem.eq

theorem range_projector (ρ : Representation k G V) (χ : G →* kˣ) :
    LinearMap.range (projector ρ χ) = sector ρ χ :=
  (projector_isProj ρ χ).range

/-- An equivariant linear map commutes with projection for the same character. -/
theorem projector_natural {ρ : Representation k G V} {σ : Representation k G W}
    (f : Representation.IntertwiningMap ρ σ) (χ : G →* kˣ) (v : V) :
    f (projector ρ χ v) = projector σ χ (f v) := by
  simp only [projector_apply, map_smul, map_sum, f.isIntertwining]

/-- A stable relation or candidate submodule is preserved by the projector. -/
theorem projector_mem_of_stable (ρ : Representation k G V) (χ : G →* kˣ)
    (U : Submodule k V) (hU : ∀ g, U ≤ U.comap (ρ g))
    (v : V) (hv : v ∈ U) : projector ρ χ v ∈ U := by
  rw [projector_apply]
  apply U.smul_mem
  exact U.sum_mem fun g _ => U.smul_mem _ (hU g hv)

/-- Exact completeness statement before any spanning or stability assumption. -/
theorem span_projector_image (ρ : Representation k G V) (χ : G →* kˣ)
    (C : Set V) :
    Submodule.span k (projector ρ χ '' C) = (Submodule.span k C).map (projector ρ χ) :=
  Submodule.span_image (projector ρ χ)

theorem span_projector_image_of_span_top (ρ : Representation k G V) (χ : G →* kˣ)
    (C : Set V) (hC : Submodule.span k C = ⊤) :
    Submodule.span k (projector ρ χ '' C) = sector ρ χ := by
  rw [span_projector_image, hC, Submodule.map_top, range_projector]

/-- For a projection-stable submodule the image is its intersection with the sector. -/
theorem map_projector_eq_inf (ρ : Representation k G V) (χ : G →* kˣ)
    (U : Submodule k V) (hU : ∀ v ∈ U, projector ρ χ v ∈ U) :
    U.map (projector ρ χ) = U ⊓ sector ρ χ := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hU w hw, projector_mem ρ χ w⟩
  · intro hv
    exact ⟨v, hv.1, projector_id ρ χ v hv.2⟩

theorem span_projector_image_of_stable (ρ : Representation k G V) (χ : G →* kˣ)
    (C : Set V) (hC : ∀ g, Submodule.span k C ≤ (Submodule.span k C).comap (ρ g)) :
    Submodule.span k (projector ρ χ '' C) = Submodule.span k C ⊓ sector ρ χ := by
  rw [span_projector_image]
  exact map_projector_eq_inf ρ χ _ (projector_mem_of_stable ρ χ _ hC)

end Average

section NormalizerAndSubgroupDefect

set_option autoImplicit false

/-- `H`-fixed subspace `V^H` of a `G`-representation `ρ`. -/
abbrev fixedSubspace {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) : Submodule k V :=
  Representation.invariants (MonoidHom.comp ρ H.subtype)

theorem fixedSubspace_eq_sector_one
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) :
    fixedSubspace ρ H = sector (MonoidHom.comp ρ H.subtype) 1 := by
  ext v
  simp [fixedSubspace, mem_sector_iff]

theorem mem_fixedSubspace_iff
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) (v : V) :
    v ∈ fixedSubspace ρ H ↔ ∀ h ∈ H, (ρ h) v = v := by
  rw [fixedSubspace, Representation.mem_invariants, Subtype.forall]
  rfl

/-- Characteristic-free restriction: any `g` normalizing `I` preserves `V^I`, with no
invertibility hypothesis on `|I|`. -/
theorem mem_fixedSubspace_of_conj_mem
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {I : Subgroup G} {g : G}
    (hg : ∀ h ∈ I, g⁻¹ * h * g ∈ I) {v : V} (hv : v ∈ fixedSubspace ρ I) :
    (ρ g) v ∈ fixedSubspace ρ I := by
  rw [mem_fixedSubspace_iff] at hv ⊢
  intro h hh
  have hconj : h * g = g * (g⁻¹ * h * g) := by
    rw [← mul_assoc, mul_inv_cancel_left]
  calc
    (ρ h) ((ρ g) v) = (ρ (h * g)) v := by rw [map_mul]; rfl
    _ = (ρ (g * (g⁻¹ * h * g))) v := by rw [hconj]
    _ = (ρ g) ((ρ (g⁻¹ * h * g)) v) := by rw [map_mul]; rfl
    _ = (ρ g) v := by rw [hv _ (hg h hh)]

theorem mem_fixedSubspace_of_mem_normalizer
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {I : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (I : Set G)) {v : V} (hv : v ∈ fixedSubspace ρ I) :
    (ρ g) v ∈ fixedSubspace ρ I :=
  mem_fixedSubspace_of_conj_mem ρ
    (fun h hh => by simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem hg) h).mp hh) hv

/-- Characteristic-free restricted endomorphism `ρ(g)|_{V^I}` for `g` normalizing `I`. -/
def restrictNormalizer
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {I : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (I : Set G)) :
    fixedSubspace ρ I →ₗ[k] fixedSubspace ρ I :=
  (ρ g).restrict (fun _ hv => mem_fixedSubspace_of_mem_normalizer ρ hg hv)

/-- Normalizer action on `V^I` packaged as a `Representation`, generalizing `toInvariants`
to arbitrary (not necessarily normal) subgroups `I ≤ G`. -/
def normalizerRepresentation
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (I : Subgroup G) :
    Representation k (Subgroup.normalizer (I : Set G)) (fixedSubspace ρ I) :=
  Representation.subrepresentation
    (MonoidHom.comp ρ (Subgroup.normalizer (I : Set G)).subtype)
    (fixedSubspace ρ I) (fun g _ hv => mem_fixedSubspace_of_mem_normalizer ρ g.2 hv)

/-- Multiplying a normalizing element on the right by `h ∈ I` leaves `ρ(-)|_{V^I}` unchanged. -/
theorem restrictNormalizer_mul_mem
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {I : Subgroup G} {g h : G}
    (hg : g ∈ Subgroup.normalizer (I : Set G)) (hh : h ∈ I) :
    restrictNormalizer ρ (mul_mem hg (I.le_normalizer hh)) = restrictNormalizer ρ hg := by
  ext ⟨v, hv⟩
  have hhv : (ρ h) v = v := (mem_fixedSubspace_iff ρ I v).mp hv h hh
  change (ρ (g * h)) v = (ρ g) v
  rw [map_mul, Module.End.mul_apply, hhv]

/-- Local Euler-factor determinant `det (1 - t • ρ(g)|_{V^I})` is independent of the choice
of coset representative modulo inertia `I`. -/
theorem det_one_sub_smul_restrictNormalizer_mul_mem
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {I : Subgroup G} {g h : G}
    (hg : g ∈ Subgroup.normalizer (I : Set G)) (hh : h ∈ I) (t : k) :
    LinearMap.det (LinearMap.id - t • restrictNormalizer ρ (mul_mem hg (I.le_normalizer hh))) =
      LinearMap.det (LinearMap.id - t • restrictNormalizer ρ hg) := by
  rw [restrictNormalizer_mul_mem (h := h) ρ hg hh]

/-- When `|I|` is invertible, any `g ∈ N_G(I)` commutes with the invariant projector `E_I`. -/
theorem normalizer_commute_projector_one
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {I : Subgroup G} [Fintype I] [Invertible (Fintype.card I : k)]
    {g : G} (hg : g ∈ Subgroup.normalizer (I : Set G)) (v : V) :
    (ρ g) (projector (MonoidHom.comp ρ I.subtype) 1 v) =
      projector (MonoidHom.comp ρ I.subtype) 1 ((ρ g) v) := by
  simp only [projector_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, MonoidHom.one_apply,
    inv_one, Units.val_one, one_smul, map_smul, map_sum]
  congr 1
  let e : I ≃ I :=
    { toFun := fun h => ⟨g * (h : G) * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg h.1).mp h.2⟩
      invFun := fun h =>
        ⟨g⁻¹ * (h : G) * g, by simpa using (Subgroup.mem_normalizer_iff.mp (inv_mem hg) h.1).mp h.2⟩
      left_inv := fun h => Subtype.ext (by group)
      right_inv := fun h => Subtype.ext (by group) }
  rw [← Equiv.sum_comp e (fun h : I => (ρ (h : G)) ((ρ g) v))]
  refine Finset.sum_congr rfl fun h _ => ?_
  change (ρ g) ((ρ (h : G)) v) = (ρ (g * (h : G) * g⁻¹)) ((ρ g) v)
  have hmul : (g * (h : G) * g⁻¹) * g = g * (h : G) := by group
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hmul]

/-- Pointwise stabilizer subgroup `{g ∈ G | ρ g v = v}`. -/
def stabilizerSubgroup
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (v : V) : Subgroup G where
  carrier := {g : G | (ρ g) v = v}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (ρ (a * b)) v = v
    rw [map_mul]
    change (ρ a) ((ρ b) v) = v
    rw [hb, ha]
  inv_mem' {g} hg := by
    change (ρ g⁻¹) v = v
    calc
      (ρ g⁻¹) v = (ρ g⁻¹) ((ρ g) v) := by rw [hg]
      _ = (ρ (g⁻¹ * g)) v := by rw [map_mul]; rfl
      _ = v := by simp

theorem mem_fixedSubspace_iff_le_stabilizer
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) (v : V) :
    v ∈ fixedSubspace ρ H ↔ H ≤ stabilizerSubgroup ρ v :=
  mem_fixedSubspace_iff ρ H v

theorem fixedSubspace_antitone
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    fixedSubspace ρ H₂ ≤ fixedSubspace ρ H₁ := by
  intro v hv
  rw [mem_fixedSubspace_iff_le_stabilizer] at hv ⊢
  exact le_trans h hv

theorem fixedSubspace_sup
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H₁ H₂ : Subgroup G) :
    fixedSubspace ρ (H₁ ⊔ H₂) = fixedSubspace ρ H₁ ⊓ fixedSubspace ρ H₂ := by
  ext v
  simp only [Submodule.mem_inf, mem_fixedSubspace_iff_le_stabilizer, sup_le_iff]

theorem sup_fixedSubspace_le_fixedSubspace_inf
    {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H₁ H₂ : Subgroup G) :
    fixedSubspace ρ H₁ ⊔ fixedSubspace ρ H₂ ≤ fixedSubspace ρ (H₁ ⊓ H₂) :=
  sup_le (fixedSubspace_antitone ρ inf_le_left) (fixedSubspace_antitone ρ inf_le_right)

/-- Additive Dedekind fixed-space inequality without `ℕ`-subtraction truncation:
`dim V^H₁ + dim V^H₂ ≤ dim V^(H₁ ∩ H₂) + dim V^⟨H₁, H₂⟩`. -/
theorem finrank_fixedSubspace_add_le
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (H₁ H₂ : Subgroup G) :
    Module.finrank k ↥(fixedSubspace ρ H₁) + Module.finrank k ↥(fixedSubspace ρ H₂) ≤
      Module.finrank k ↥(fixedSubspace ρ (H₁ ⊓ H₂)) +
        Module.finrank k ↥(fixedSubspace ρ (H₁ ⊔ H₂)) := by
  rw [fixedSubspace_sup, ← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right
    (Submodule.finrank_mono (sup_fixedSubspace_le_fixedSubspace_inf ρ H₁ H₂)) _

/-- Non-truncating Dedekind lattice defect `δ_V(H₁, H₂) = dim(V^(H₁ ∩ H₂) / (V^H₁ + V^H₂))`. -/
def fixedSpaceDefect
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H₁ H₂ : Subgroup G) : ℕ :=
  Module.finrank k
    (↥(fixedSubspace ρ (H₁ ⊓ H₂)) ⧸
      ((fixedSubspace ρ H₁ ⊔ fixedSubspace ρ H₂).comap (fixedSubspace ρ (H₁ ⊓ H₂)).subtype))

/-- Exact defect identity relating the quotient defect to the four fixed-subspace dimensions. -/
theorem finrank_fixedSubspace_add_defect_eq
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (H₁ H₂ : Subgroup G) :
    Module.finrank k ↥(fixedSubspace ρ H₁) + Module.finrank k ↥(fixedSubspace ρ H₂) +
        fixedSpaceDefect ρ H₁ H₂ =
      Module.finrank k ↥(fixedSubspace ρ (H₁ ⊓ H₂)) +
        Module.finrank k ↥(fixedSubspace ρ (H₁ ⊔ H₂)) := by
  let S : Submodule k ↥(fixedSubspace ρ (H₁ ⊓ H₂)) :=
    (fixedSubspace ρ H₁ ⊔ fixedSubspace ρ H₂).comap (fixedSubspace ρ (H₁ ⊓ H₂)).subtype
  have hS_finrank :
      Module.finrank k ↥S = Module.finrank k ↥(fixedSubspace ρ H₁ ⊔ fixedSubspace ρ H₂) := by
    have hmap : S.map (fixedSubspace ρ (H₁ ⊓ H₂)).subtype =
        fixedSubspace ρ H₁ ⊔ fixedSubspace ρ H₂ := by
      rw [Submodule.map_comap_eq_self]
      simpa using sup_fixedSubspace_le_fixedSubspace_inf ρ H₁ H₂
    have h := (Submodule.equivMapOfInjective (fixedSubspace ρ (H₁ ⊓ H₂)).subtype
      (Submodule.injective_subtype _) S).finrank_eq
    rw [hmap] at h
    exact h
  have hq :
      fixedSpaceDefect ρ H₁ H₂ + Module.finrank k ↥(fixedSubspace ρ H₁ ⊔ fixedSubspace ρ H₂) =
        Module.finrank k ↥(fixedSubspace ρ (H₁ ⊓ H₂)) := by
    rw [← hS_finrank]
    exact Submodule.finrank_quotient_add_finrank S
  have hlattice := Submodule.finrank_sup_add_finrank_inf_eq
    (fixedSubspace ρ H₁) (fixedSubspace ρ H₂)
  rw [← fixedSubspace_sup] at hlattice
  omega

/-- Explicit `C₂ × C₂` regression example showing strict positivity of `fixedSpaceDefect` (`0 < 1`):
two nontrivial subgroup projections can both vanish while the intersection fixed space is `⊤`. -/
theorem c2x2_fixedSpaceDefect_strict :
    let G := ℤˣ × ℤˣ
    let H₁ : Subgroup G := MonoidHom.ker (MonoidHom.fst ℤˣ ℤˣ)
    let H₂ : Subgroup G := MonoidHom.ker (MonoidHom.snd ℤˣ ℤˣ)
    let ρ : Representation ℚ G ℚ :=
      { toFun := fun g => ((g.1 : ℤ) * (g.2 : ℤ) : ℚ) • LinearMap.id
        map_one' := by ext; simp
        map_mul' := fun g₁ g₂ => by
          ext
          dsimp only [G]
          simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Int.cast_mul, smul_eq_mul,
            LinearMap.smul_apply, LinearMap.id_apply, Module.End.mul_apply]
          ring }
    Module.finrank ℚ ↥(fixedSubspace ρ H₁) = 0 ∧
      Module.finrank ℚ ↥(fixedSubspace ρ H₂) = 0 ∧
      Module.finrank ℚ ↥(fixedSubspace ρ (H₁ ⊓ H₂)) = 1 ∧
      fixedSpaceDefect ρ H₁ H₂ = 1 := by
  intro G H₁ H₂ ρ
  have h1 : fixedSubspace ρ H₁ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [mem_fixedSubspace_iff] at hv
    have hmem : ((1 : ℤˣ), (-1 : ℤˣ)) ∈ H₁ := rfl
    have hact := hv _ hmem
    dsimp [ρ, smul_eq_mul] at hact
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, mul_one,
      neg_mul] at hact
    simp only [Submodule.mem_bot]
    linarith
  have h2 : fixedSubspace ρ H₂ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [mem_fixedSubspace_iff] at hv
    have hmem : ((-1 : ℤˣ), (1 : ℤˣ)) ∈ H₂ := rfl
    have hact := hv _ hmem
    dsimp [ρ, smul_eq_mul] at hact
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, mul_one,
      neg_mul] at hact
    simp only [Submodule.mem_bot]
    linarith
  have hinf : H₁ ⊓ H₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact Prod.ext ha hb
  have h12 : fixedSubspace ρ (H₁ ⊓ H₂) = ⊤ := by
    rw [hinf, eq_top_iff]
    intro v _
    rw [mem_fixedSubspace_iff]
    intro h hh
    rw [Subgroup.mem_bot.mp hh, map_one, Module.End.one_apply]
  have hsup : fixedSubspace ρ (H₁ ⊔ H₂) = ⊥ := by
    rw [fixedSubspace_sup, h1, h2, bot_inf_eq]
  have hdef := finrank_fixedSubspace_add_defect_eq ρ H₁ H₂
  have hf1 : Module.finrank ℚ ↥(fixedSubspace ρ H₁) = 0 := by rw [h1, finrank_bot]
  have hf2 : Module.finrank ℚ ↥(fixedSubspace ρ H₂) = 0 := by rw [h2, finrank_bot]
  have hfinf : Module.finrank ℚ ↥(fixedSubspace ρ (H₁ ⊓ H₂)) = 1 := by
    rw [h12, finrank_top, Module.finrank_self (R := ℚ)]
  have hfsup : Module.finrank ℚ ↥(fixedSubspace ρ (H₁ ⊔ H₂)) = 0 := by rw [hsup, finrank_bot]
  refine ⟨hf1, hf2, hfinf, ?_⟩
  omega

end NormalizerAndSubgroupDefect

end InfoGeometry.Algebra.FiniteGroupCharacterProjection
