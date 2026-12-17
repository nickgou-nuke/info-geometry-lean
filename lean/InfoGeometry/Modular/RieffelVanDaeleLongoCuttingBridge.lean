/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.UniversalTwoIdempotentClifford
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Rieffel–van Daele–Longo cutting bridge

Sign convention: `B = P + Q - 1`, where `Q` projects onto the phase-rotated
subspace, not onto the symplectic complement. The latter is `ker Q`.
The cutting domain is the algebraic sum of the two cutting subspaces. No
surjectivity or bounded inverse of `B` is assumed for the partial map.

The ring results concern certified inverse charts; the real Hilbert-space
results use Mathlib's native partial linear maps and orthogonal projections.
The spectral identification with the modular operator of a general standard
subspace is not proved here.
-/

noncomputable section

namespace InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge

open InfoGeometry.Core.UniversalTwoIdempotentClifford

section RingChart

variable {A : Type*} [Ring A] {p q bInv rInv : A}

/-- The oblique cut on the certified overlap-inverse chart. -/
def boundedCut (p bInv : A) : A := p * bInv

/-- Rational Rieffel–van Daele coordinate. This is not a construction of an
unbounded modular operator. `rInv` must be separately certified. -/
def modularRatio (p q rInv : A) : A := (1 - overlap p q) * rInv

/-- The actual denominator for the modular ratio is `P + Q`. -/
theorem modular_denominator (p q : A) : 1 + overlap p q = p + q := by
  unfold overlap
  abel

theorem cut_eq_inverse_mul_q (hp : p * p = p) (hq : q * q = q)
    (hl : bInv * overlap p q = 1) (hr : overlap p q * bInv = 1) :
    boundedCut p bInv = bInv * q := by
  calc
    boundedCut p bInv = (bInv * overlap p q) * (p * bInv) := by
      rw [hl, one_mul, boundedCut]
    _ = bInv * ((overlap p q * p) * bInv) := by noncomm_ring
    _ = bInv * ((q * overlap p q) * bInv) := by
      rw [overlap_mul_p hp, q_mul_overlap hq]
    _ = bInv * q := by rw [mul_assoc q, hr, mul_one]

theorem cut_mul_p (hp : p * p = p) (hq : q * q = q)
    (hl : bInv * overlap p q = 1) (hr : overlap p q * bInv = 1) :
    boundedCut p bInv * p = p := by
  rw [cut_eq_inverse_mul_q hp hq hl hr, mul_assoc, ← overlap_mul_p hp,
    ← mul_assoc, hl, one_mul]

theorem p_mul_cut (hp : p * p = p) : p * boundedCut p bInv = boundedCut p bInv := by
  unfold boundedCut
  rw [← mul_assoc, hp]

theorem cut_mul_q (hp : p * p = p) (hq : q * q = q)
    (hl : bInv * overlap p q = 1) (hr : overlap p q * bInv = 1) :
    boundedCut p bInv * q = boundedCut p bInv := by
  rw [cut_eq_inverse_mul_q hp hq hl hr, mul_assoc, hq]

theorem q_mul_cut (hq : q * q = q) (hr : overlap p q * bInv = 1) :
    q * boundedCut p bInv = q := by
  unfold boundedCut
  rw [← mul_assoc, ← q_mul_overlap hq, mul_assoc, hr, mul_one]

theorem cut_idempotent (hp : p * p = p) (hq : q * q = q)
    (hl : bInv * overlap p q = 1) (hr : overlap p q * bInv = 1) :
    boundedCut p bInv * boundedCut p bInv = boundedCut p bInv := by
  calc
    boundedCut p bInv * boundedCut p bInv = (boundedCut p bInv * p) * bInv := by
      unfold boundedCut; noncomm_ring
    _ = boundedCut p bInv := by rw [cut_mul_p hp hq hl hr, boundedCut]

theorem cut_kills_complement (hp : p * p = p) (hq : q * q = q)
    (hl : bInv * overlap p q = 1) (hr : overlap p q * bInv = 1) :
    boundedCut p bInv * (1 - q) = 0 := by
  rw [mul_sub, mul_one, cut_mul_q hp hq hl hr, sub_self]

/-- Exact match to the Dereziński–Gaß mixed chart, with the supplied inverse
of `B²` represented by `bInv * bInv`. -/
theorem cut_eq_mixed (hp : p * p = p) (hq : q * q = q)
    (hl : bInv * overlap p q = 1) (hr : overlap p q * bInv = 1) :
    boundedCut p bInv = p * (bInv * bInv) * q := by
  calc
    boundedCut p bInv = boundedCut p bInv * boundedCut p bInv :=
      (cut_idempotent hp hq hl hr).symm
    _ = (p * bInv) * (bInv * q) := by
      change (p * bInv) * boundedCut p bInv = (p * bInv) * (bInv * q)
      rw [cut_eq_inverse_mul_q hp hq hl hr]
    _ = p * (bInv * bInv) * q := by noncomm_ring

/-- The mixed-chart inverse is itself certified on both sides. -/
theorem overlap_square_inverse (hl : bInv * overlap p q = 1)
    (hr : overlap p q * bInv = 1) :
    overlap p q ^ 2 * (bInv * bInv) = 1 ∧
      (bInv * bInv) * overlap p q ^ 2 = 1 := by
  constructor
  · rw [pow_two]
    calc
      (overlap p q * overlap p q) * (bInv * bInv) =
          overlap p q * (overlap p q * bInv) * bInv := by noncomm_ring
      _ = 1 := by rw [hr, mul_one, hr]
  · rw [pow_two]
    calc
      (bInv * bInv) * (overlap p q * overlap p q) =
          bInv * (bInv * overlap p q) * overlap p q := by noncomm_ring
      _ = 1 := by rw [hl, mul_one, hl]

theorem modularRatio_mul_denominator (hl : rInv * (1 + overlap p q) = 1) :
    modularRatio p q rInv * (1 + overlap p q) = 1 - overlap p q := by
  unfold modularRatio
  rw [mul_assoc, hl, mul_one]

theorem one_sub_modularRatio_mul_denominator
    (hl : rInv * (1 + overlap p q) = 1) :
    (1 - modularRatio p q rInv) * (1 + overlap p q) = overlap p q + overlap p q := by
  rw [sub_mul, one_mul, modularRatio_mul_denominator hl]
  abel

/-- Denominator-cleared bridge to the bounded Tomita relation `S (P + Q) = P - Q`.
The Tomita identity is an explicit hypothesis, not a purported construction of S. -/
theorem cut_mul_one_sub_modularRatio (s : A)
    (hs : s * (1 + overlap p q) = difference p q)
    (hb : bInv * overlap p q = 1)
    (hl : rInv * (1 + overlap p q) = 1)
    (hr : (1 + overlap p q) * rInv = 1) :
    boundedCut p bInv * (1 - modularRatio p q rInv) = 1 + s := by
  have h1 : (boundedCut p bInv * (1 - modularRatio p q rInv)) *
      (1 + overlap p q) = p + p := by
    rw [mul_assoc, one_sub_modularRatio_mul_denominator hl, boundedCut]
    simp only [mul_add, mul_assoc, hb, mul_one]
  have h2 : (1 + s) * (1 + overlap p q) = p + p := by
    rw [add_mul, one_mul, hs, difference, overlap]
    abel
  calc
    boundedCut p bInv * (1 - modularRatio p q rInv) =
        ((boundedCut p bInv * (1 - modularRatio p q rInv)) *
          (1 + overlap p q)) * rInv := by rw [mul_assoc, hr, mul_one]
    _ = ((1 + s) * (1 + overlap p q)) * rInv := by rw [h1, h2]
    _ = 1 + s := by rw [mul_assoc, hr, mul_one]

end RingChart

section PartialGraph

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {L M : Submodule ℝ E}

/-- Graph of the proposed cut: `y ∈ L` and `x - y ∈ M`. It exists as a
submodule even if the two summands meet, but is then not a functional graph. -/
def cuttingGraph (L M : Submodule ℝ E) : Submodule ℝ (E × E) where
  carrier := {z | z.2 ∈ L ∧ z.1 - z.2 ∈ M}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨x, y⟩ ⟨u, v⟩ hx hu
    change y ∈ L ∧ x - y ∈ M at hx
    change v ∈ L ∧ u - v ∈ M at hu
    change y + v ∈ L ∧ (x + u) - (y + v) ∈ M
    exact ⟨L.add_mem hx.1 hu.1, by
      rw [show (x + u) - (y + v) = (x - y) + (u - v) by abel]
      exact M.add_mem hx.2 hu.2⟩
  smul_mem' := by
    rintro a ⟨x, y⟩ hx
    change y ∈ L ∧ x - y ∈ M at hx
    change a • y ∈ L ∧ a • x - a • y ∈ M
    exact ⟨L.smul_mem a hx.1, by
      rw [← smul_sub]; exact M.smul_mem a hx.2⟩

@[simp] theorem mem_cuttingGraph (x y : E) :
    (x, y) ∈ cuttingGraph L M ↔ y ∈ L ∧ x - y ∈ M := Iff.rfl

theorem cuttingGraph_single (h : L ⊓ M = ⊥) (z : E × E)
    (hz : z ∈ cuttingGraph L M) (h0 : z.1 = 0) : z.2 = 0 := by
  rcases z with ⟨x, y⟩
  change x = 0 at h0
  subst x
  change y ∈ L ∧ 0 - y ∈ M at hz
  have hy : y ∈ M := by simpa using M.neg_mem hz.2
  have hm : y ∈ L ⊓ M := ⟨hz.1, hy⟩
  rw [h, Submodule.mem_bot] at hm
  exact hm

/-- Partial map, constructed only after certifying graph single-valuedness.
No generalized inverse and no ambient totalization are used. -/
def cutting (L M : Submodule ℝ E) (h : L ⊓ M = ⊥) : E →ₗ.[ℝ] E where
  domain := (cuttingGraph L M).map (LinearMap.fst ℝ E E)
  toFun := (cuttingGraph L M).toLinearPMapAux (cuttingGraph_single h)

theorem cutting_spec (h : L ⊓ M = ⊥) (x : (cutting L M h).domain) :
    cutting L M h x ∈ L ∧ (x : E) - cutting L M h x ∈ M := by
  change ((x : E), Submodule.valFromGraph (cuttingGraph_single h) x.property) ∈
    cuttingGraph L M
  exact Submodule.valFromGraph_mem (cuttingGraph_single h) x.property

theorem cutting_domain_eq (h : L ⊓ M = ⊥) : (cutting L M h).domain = L ⊔ M := by
  ext x
  change x ∈ (cuttingGraph L M).map (LinearMap.fst ℝ E E) ↔ x ∈ L ⊔ M
  rw [Submodule.mem_map, Submodule.mem_sup]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    change a = x at he
    subst a
    change b ∈ L ∧ x - b ∈ M at hab
    exact ⟨b, hab.1, x - b, hab.2, by abel⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨(x, a), ?_, rfl⟩
    change a ∈ L ∧ x - a ∈ M
    exact ⟨ha, by rw [← hab]; simpa using hb⟩

/-- Uniqueness, on the full algebraic sum, of the vector selected by the cut. -/
theorem cutting_eq_of_split (h : L ⊓ M = ⊥) (x : (cutting L M h).domain)
    (y : E) (hy : y ∈ L) (hx : (x : E) - y ∈ M) : cutting L M h x = y := by
  have hs := cutting_spec h x
  have hmem : cutting L M h x - y ∈ L ⊓ M := by
    refine ⟨L.sub_mem hs.1 hy, ?_⟩
    rw [show cutting L M h x - y = ((x : E) - y) -
      ((x : E) - cutting L M h x) by abel]
    exact M.sub_mem hx hs.2
  rw [h, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

theorem cutting_graph_eq (h : L ⊓ M = ⊥) : (cutting L M h).graph = cuttingGraph L M := by
  ext ⟨x, y⟩
  rw [LinearPMap.mem_graph_iff, mem_cuttingGraph]
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hs := cutting_spec h z
    rw [hz, hzy] at hs
    exact hs
  · intro hs
    have hx : x ∈ (cutting L M h).domain := by
      rw [cutting_domain_eq h, Submodule.mem_sup]
      exact ⟨y, hs.1, x - y, hs.2, by abel⟩
    exact ⟨⟨x, hx⟩, rfl, cutting_eq_of_split h ⟨x, hx⟩ y hs.1 hs.2⟩

end PartialGraph

section RealHilbertChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (L N : Submodule ℝ E) [L.HasOrthogonalProjection] [N.HasOrthogonalProjection]

/-- Closedness of the partial cut's graph follows from the two closed
subspaces, independently of any bounded overlap inverse. -/
theorem cutting_graph_closed {M : Submodule ℝ E} (h : L ⊓ M = ⊥)
    (hL : IsClosed (L : Set E)) (hM : IsClosed (M : Set E)) :
    IsClosed ((cutting L M h).graph : Set (E × E)) := by
  rw [cutting_graph_eq h]
  change IsClosed (Prod.snd ⁻¹' (L : Set E) ∩
    (fun z : E × E => z.1 - z.2) ⁻¹' (M : Set E))
  exact (hL.preimage continuous_snd).inter (hM.preimage (continuous_fst.sub continuous_snd))

/-- Here `N` is the phase-rotated subspace; the cutting complement is `Nᗮ`.
The equation below is the exact graph statement `Π B = P` on the range of B,
and makes sense without any inverse. -/
theorem overlap_mem_cuttingGraph (x : E) :
    (overlap L.starProjection N.starProjection x, L.starProjection x) ∈
      cuttingGraph L Nᗮ := by
  refine ⟨L.starProjection_apply_mem x, ?_⟩
  apply N.starProjection_apply_eq_zero_iff.mp
  change N.starProjection ((L.starProjection x + N.starProjection x - x) -
    L.starProjection x) = 0
  rw [show L.starProjection x + N.starProjection x - x - L.starProjection x =
    N.starProjection x - x by abel, map_sub,
    N.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem x), sub_self]

theorem overlap_mem_cutting_domain (h : L ⊓ Nᗮ = ⊥) (x : E) :
    overlap L.starProjection N.starProjection x ∈ (cutting L Nᗮ h).domain := by
  rw [cutting_domain_eq h, Submodule.mem_sup]
  have hs := (mem_cuttingGraph _ _).mp (overlap_mem_cuttingGraph L N x)
  exact ⟨L.starProjection x, hs.1, _, hs.2, by abel⟩

theorem cutting_apply_overlap (h : L ⊓ Nᗮ = ⊥) (x : E) :
    cutting L Nᗮ h ⟨overlap L.starProjection N.starProjection x,
      overlap_mem_cutting_domain L N h x⟩ = L.starProjection x := by
  have hs := (mem_cuttingGraph _ _).mp (overlap_mem_cuttingGraph L N x)
  exact cutting_eq_of_split h _ _ hs.1 hs.2

/-- If the overlap has a certified bounded right inverse, the genuine
partial map is defined on every vector and agrees there with `P B⁻¹`.
The algebraic mixed-chart theorem additionally uses the left inverse. -/
theorem bounded_cut_agrees (h : L ⊓ Nᗮ = ⊥) (bInv : E →L[ℝ] E)
    (hr : overlap L.starProjection N.starProjection * bInv = 1) (x : E) :
    ∃ hx : x ∈ (cutting L Nᗮ h).domain,
      cutting L Nᗮ h ⟨x, hx⟩ = boundedCut L.starProjection bInv x := by
  have he : overlap L.starProjection N.starProjection (bInv x) = x :=
    congrArg (fun f : E →L[ℝ] E => f x) hr
  have hx : x ∈ (cutting L Nᗮ h).domain := by
    rw [← he]
    exact overlap_mem_cutting_domain L N h (bInv x)
  refine ⟨hx, ?_⟩
  have ha := cutting_apply_overlap L N h (bInv x)
  have ht : (⟨x, hx⟩ : (cutting L Nᗮ h).domain) =
      ⟨overlap L.starProjection N.starProjection (bInv x),
        overlap_mem_cutting_domain L N h (bInv x)⟩ := Subtype.ext he.symm
  rw [ht, ha]
  rfl

/-- On the real Tomita domain `L + N`, the sum of the orthogonal projections
actually lands in the domain, without an inverse of the sum. -/
theorem projection_sum_mem_tomita_domain (h : L ⊓ N = ⊥) (x : E) :
    L.starProjection x + N.starProjection x ∈ (cutting L N h).domain := by
  rw [cutting_domain_eq h, Submodule.mem_sup]
  exact ⟨_, L.starProjection_apply_mem x, _, N.starProjection_apply_mem x, rfl⟩

/-- The actual Tomita action on the projection sum: on `L + N`, the
involution sends `a+b` to `a-b`. Writing it as `2 Π_{L,N} - 1` is legitimate
on this domain, not an assertion that Tomita is bounded. -/
theorem tomita_on_projection_sum (h : L ⊓ N = ⊥) (x : E) :
    let z : (cutting L N h).domain :=
      ⟨L.starProjection x + N.starProjection x, projection_sum_mem_tomita_domain L N h x⟩
    cutting L N h z + cutting L N h z - (z : E) =
      difference L.starProjection N.starProjection x := by
  dsimp only
  have he := cutting_eq_of_split h
    ⟨L.starProjection x + N.starProjection x, projection_sum_mem_tomita_domain L N h x⟩
    (L.starProjection x) (L.starProjection_apply_mem x) (by
      change L.starProjection x + N.starProjection x - L.starProjection x ∈ N
      rw [show L.starProjection x + N.starProjection x - L.starProjection x =
        N.starProjection x by abel]
      exact N.starProjection_apply_mem x)
  rw [he]
  change L.starProjection x + L.starProjection x - (L.starProjection x +
    N.starProjection x) = L.starProjection x - N.starProjection x
  abel

end RealHilbertChart

section InternalPhase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (L : Submodule ℝ E) [L.HasOrthogonalProjection]
variable (I : E ≃ₗᵢ[ℝ] E)

/-- Rotation by an internal orthogonal real-linear endomorphism. -/
def rotated : Submodule ℝ E := L.map (I.toLinearEquiv : E →ₗ[ℝ] E)

instance rotated_hasOrthogonalProjection : (rotated L I).HasOrthogonalProjection := by
  unfold rotated
  infer_instance

theorem phase_rotated_projection (x : E) :
    (rotated L I).starProjection (I x) = I (L.starProjection x) := by
  unfold rotated
  rw [Submodule.starProjection_map_apply I L (I x), I.symm_apply_apply]

/-- The inverse phase rotation follows from the actual real Clifford law. -/
theorem phase_projection_rotated (hI : ∀ x : E, I (I x) = -x) (x : E) :
    L.starProjection (I x) = I ((rotated L I).starProjection x) := by
  have he := phase_rotated_projection L I (I x)
  rw [hI, map_neg] at he
  have he' := congrArg (fun y : E => I y) he
  rw [map_neg, hI] at he'
  exact (neg_inj.mp he').symm

theorem overlap_commutes_phase (hI : ∀ x : E, I (I x) = -x) (x : E) :
    overlap L.starProjection (rotated L I).starProjection (I x) =
      I (overlap L.starProjection (rotated L I).starProjection x) := by
  change L.starProjection (I x) + (rotated L I).starProjection (I x) - I x =
    I (L.starProjection x + (rotated L I).starProjection x - x)
  rw [phase_projection_rotated L I hI, phase_rotated_projection L I, map_sub, map_add]
  abel

/-- Longo polarizer on the real subspace, represented in the ambient carrier.
With our sign convention it is `-P I`, not `+P I`. -/
def polarizer (x : E) : E := -L.starProjection (I x)

theorem polarizer_mem (x : E) : polarizer L I x ∈ L :=
  L.neg_mem (L.starProjection_apply_mem (I x))

theorem polarizer_eq_neg_phase_overlap (hI : ∀ x : E, I (I x) = -x)
    (x : E) (hx : x ∈ L) : polarizer L I x =
      -I (overlap L.starProjection (rotated L I).starProjection x) := by
  have hb : overlap L.starProjection (rotated L I).starProjection x =
      (rotated L I).starProjection x := by
    change L.starProjection x + (rotated L I).starProjection x - x =
      (rotated L I).starProjection x
    rw [L.starProjection_eq_self_iff.mpr hx]
    abel
  rw [polarizer, phase_projection_rotated L I hI, hb]

/-- Genuine inverse-domain equation for the polarizer: on its image the
partial cutting map selects the original vector. No total inverse is claimed. -/
theorem cutting_phase_polarizer (hI : ∀ x : E, I (I x) = -x)
    (h : L ⊓ (rotated L I)ᗮ = ⊥) (x : E) (hx : x ∈ L) :
    ∃ hz : I (polarizer L I x) ∈ (cutting L (rotated L I)ᗮ h).domain,
      cutting L (rotated L I)ᗮ h ⟨I (polarizer L I x), hz⟩ = x := by
  have he : I (polarizer L I x) =
      overlap L.starProjection (rotated L I).starProjection x := by
    rw [polarizer_eq_neg_phase_overlap L I hI x hx, map_neg, hI, neg_neg]
  have hz : I (polarizer L I x) ∈ (cutting L (rotated L I)ᗮ h).domain := by
    rw [he]
    exact overlap_mem_cutting_domain L (rotated L I) h x
  refine ⟨hz, ?_⟩
  have ht : (⟨I (polarizer L I x), hz⟩ : (cutting L (rotated L I)ᗮ h).domain) =
      ⟨overlap L.starProjection (rotated L I).starProjection x,
        overlap_mem_cutting_domain L (rotated L I) h x⟩ := Subtype.ext he
  rw [ht, cutting_apply_overlap L (rotated L I) h, L.starProjection_eq_self_iff.mpr hx]

/-- Factor condition: the kernel of the overlap disappears, because the two
exceptional sectors are exchanged by the internal square-minus-one phase. -/
theorem overlap_zero_of_factor (hI : ∀ x : E, I (I x) = -x)
    (h : L ⊓ (rotated L I)ᗮ = ⊥) (x : E)
    (hx : overlap L.starProjection (rotated L I).starProjection x = 0) : x = 0 := by
  let N := rotated L I
  have hsum : L.starProjection x + N.starProjection x = x := by
    change L.starProjection x + N.starProjection x - x = 0 at hx
    exact sub_eq_zero.mp hx
  have hpq : L.starProjection (N.starProjection x) = 0 := by
    have he := congrArg (fun y : E => L.starProjection y) hsum
    rw [map_add, L.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem x)] at he
    exact add_left_cancel (show L.starProjection x + L.starProjection (N.starProjection x) =
      L.starProjection x + 0 by simpa using he)
  have hqp : N.starProjection (L.starProjection x) = 0 := by
    have he := congrArg (fun y : E => N.starProjection y) hsum
    rw [map_add, N.starProjection_eq_self_iff.mpr (N.starProjection_apply_mem x)] at he
    exact add_right_cancel (show N.starProjection (L.starProjection x) + N.starProjection x =
      0 + N.starProjection x by simpa using he)
  have hp : L.starProjection x = 0 := by
    have hm : L.starProjection x ∈ L ⊓ Nᗮ :=
      ⟨L.starProjection_apply_mem x, N.starProjection_apply_eq_zero_iff.mp hqp⟩
    change L ⊓ Nᗮ = ⊥ at h
    rw [h, Submodule.mem_bot] at hm
    exact hm
  have hq : N.starProjection x = 0 := by
    have hm : I (N.starProjection x) ∈ L ⊓ Nᗮ := by
      constructor
      · apply L.starProjection_eq_self_iff.mp
        change L.starProjection (I ((rotated L I).starProjection x)) =
          I ((rotated L I).starProjection x)
        rw [phase_projection_rotated L I hI,
          (rotated L I).starProjection_eq_self_iff.mpr ((rotated L I).starProjection_apply_mem x)]
      · apply N.starProjection_apply_eq_zero_iff.mp
        change (rotated L I).starProjection (I ((rotated L I).starProjection x)) = 0
        rw [phase_rotated_projection L I]
        change I (L.starProjection (N.starProjection x)) = 0
        rw [hpq, map_zero]
    change L ⊓ Nᗮ = ⊥ at h
    rw [h, Submodule.mem_bot] at hm
    apply I.injective
    simpa using hm
  rw [hp, hq, add_zero] at hsum
  exact hsum.symm

theorem overlap_injective_of_factor (hI : ∀ x : E, I (I x) = -x)
    (h : L ⊓ (rotated L I)ᗮ = ⊥) :
    Function.Injective (overlap L.starProjection (rotated L I).starProjection : E →L[ℝ] E) := by
  intro x y he
  apply sub_eq_zero.mp
  apply overlap_zero_of_factor L I hI h
  rw [map_sub, he, sub_self]

/-- A real Hilbert-space proof of the dense-range conclusion, not an
assumption that a continuous inverse exists. -/
theorem overlap_denseRange_of_factor [CompleteSpace E] (hI : ∀ x : E, I (I x) = -x)
    (h : L ⊓ (rotated L I)ᗮ = ⊥) :
    DenseRange (overlap L.starProjection (rotated L I).starProjection : E →L[ℝ] E) := by
  let B : E →L[ℝ] E := overlap L.starProjection (rotated L I).starProjection
  have hSA : IsSelfAdjoint B := by
    unfold B overlap
    exact ((isSelfAdjoint_starProjection L).add
      (isSelfAdjoint_starProjection (rotated L I))).sub (IsSelfAdjoint.one _)
  have hInj : Function.Injective B := overlap_injective_of_factor L I hI h
  change Dense (B.range : Set E)
  rw [dense_iff_closure_eq]
  have hker : B.adjoint.ker = ⊥ := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hSA, Submodule.eq_bot_iff]
    intro x hx
    exact hInj (by simpa using hx)
  have htop : B.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range]
    exact hker
  exact congrArg (fun S : Submodule ℝ E => (S : Set E)) htop

theorem factor_cutting_dense_domain [CompleteSpace E] (hI : ∀ x : E, I (I x) = -x)
    (h : L ⊓ (rotated L I)ᗮ = ⊥) :
    Dense ((cutting L (rotated L I)ᗮ h).domain : Set E) := by
  have hd := overlap_denseRange_of_factor L I hI h
  change Dense (Set.range (overlap L.starProjection (rotated L I).starProjection : E →L[ℝ] E)) at hd
  apply hd.mono
  rintro x ⟨y, rfl⟩
  exact overlap_mem_cutting_domain L (rotated L I) h y

end InternalPhase

end InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge
