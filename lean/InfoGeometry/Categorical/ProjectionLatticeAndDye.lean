/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Symmetrized
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import InfoGeometry.Categorical.PartialIsometryGroupoid
import InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid
import InfoGeometry.OperatorAlgebra.RealProjectionMurrayVonNeumann
import InfoGeometry.Core.JordanPeirceDecomposition

/-!
# Projection lattices, Jordan *-homomorphisms, and Dye's reconstruction theorem

This module formalizes archetype `P1`:
1. The orthomodular poset structure on `PartialIsometryGroupoid.Projection A` for any `[Ring A] [StarRing A]`,
   and compatibility with the `StarOrderedRing` order in C*-algebras.
2. The complete orthomodular lattice `vNProjection M` for a `VonNeumannAlgebra H`.
3. Non-distributivity of the projection lattice of `M₂(ℂ)`.
4. Jordan product `a ∘ b = (1/2) • (a * b + b * a)`, `JordanStarHom`, `UnitalJordanStarHom`,
   `JordanStarIso`, inclusion of associative `StarAlgHom` and anti-homomorphisms, and the
   transpose counterexample on `M₂(ℂ)`.
5. Projection orthoisomorphisms `OrthoIso`, the explicit `NoTypeI2Summand` condition
   (failing in `M₂(ℂ)`, holding in `M_n(ℂ)` for `n ≥ 3`), `DyeReconstructionPackage` with
   uniqueness on Hermitian/complex matrix spans, and the mandatory `M₂(ℂ)` rank-1
   orthoisomorphism counterexample that extends to no additive map or Jordan *-homomorphism.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Categorical.ProjectionLatticeAndDye

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### Matrix noncommutativity witnesses -/

/-- Upper-right matrix unit in `M₂(ℂ)`. -/
def m2E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1

/-- Lower-left matrix unit in `M₂(ℂ)`. -/
def m2E10 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1

/-- Explicit noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem m2_noncommutative_witness : m2E01 * m2E10 ≠ m2E10 * m2E01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [m2E01, m2E10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit noncommutativity witness on `Matrix (Fin n) (Fin n) ℂ` for `n ≥ 2`. -/
theorem mn_noncommutative_witness (n : ℕ) (hn : 2 ≤ n) :
    let e01 : Matrix (Fin n) (Fin n) ℂ := Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1
    let e10 : Matrix (Fin n) (Fin n) ℂ := Matrix.single ⟨1, by omega⟩ ⟨0, by omega⟩ 1
    e01 * e10 ≠ e10 * e01 := by
  have hlt : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  intro e01 e10 h
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ⟨0, hlt⟩ ⟨0, hlt⟩) h
  have hL : (e01 * e10) ⟨0, hlt⟩ ⟨0, hlt⟩ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [e01, e10]
    · intro k _ hk
      simp [e01, hk.symm]
    · simp
  have hR : (e10 * e01) ⟨0, hlt⟩ ⟨0, hlt⟩ = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro k _
    have h01 : (⟨0, hlt⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp [e10, h01.symm]
  rw [hL, hR] at h00
  norm_num at h00

/-! ### Section 1: Orthomodular Projection Poset on Star Rings -/

/-- Canonical equivalence between `PartialIsometryGroupoid.Projection A` and
`StarProjectionUnitaryActionGroupoid.Point A`. -/
def projectionEquivUnitaryPoint (A : Type*) [Ring A] [StarRing A] :
    PartialIsometryGroupoid.Projection A ≃ StarProjectionUnitaryActionGroupoid.Point A :=
  Equiv.refl _

section StarRingPoset

variable {A : Type*} [Ring A] [StarRing A]

/-- Partial order on star projections defined by `p ≤ q ↔ (p : A) * (q : A) = (p : A)`. -/
instance instPartialOrderProjection :
    PartialOrder (PartialIsometryGroupoid.Projection A) where
  le p q := (p : A) * (q : A) = (p : A)
  le_refl p := p.2.isIdempotentElem.eq
  le_trans p q r hpq hqr := by
    calc
      (p : A) * (r : A) = ((p : A) * (q : A)) * (r : A) := by rw [hpq]
      _ = (p : A) * ((q : A) * (r : A)) := mul_assoc _ _ _
      _ = (p : A) * (q : A) := by rw [hqr]
      _ = (p : A) := hpq
  le_antisymm p q hpq hqp := by
    apply Subtype.ext
    have hstar : (q : A) * (p : A) = (p : A) := by
      have h := congrArg star hpq
      simpa [star_mul, p.2.isSelfAdjoint.star_eq, q.2.isSelfAdjoint.star_eq] using h
    exact hstar.symm.trans hqp

theorem le_iff_mul_eq_left {p q : PartialIsometryGroupoid.Projection A} :
    p ≤ q ↔ (p : A) * (q : A) = (p : A) := Iff.rfl

theorem le_iff_mul_eq_right {p q : PartialIsometryGroupoid.Projection A} :
    p ≤ q ↔ (q : A) * (p : A) = (p : A) := by
  constructor
  · intro hpq
    have h := congrArg star hpq
    simpa [star_mul, p.2.isSelfAdjoint.star_eq, q.2.isSelfAdjoint.star_eq] using h
  · intro hqp
    have h := congrArg star hqp
    change (p : A) * (q : A) = (p : A)
    simpa [star_mul, p.2.isSelfAdjoint.star_eq, q.2.isSelfAdjoint.star_eq] using h

instance instBoundedOrderProjection :
    BoundedOrder (PartialIsometryGroupoid.Projection A) where
  top := PartialIsometryGroupoid.unitProjection
  le_top p := mul_one (p : A)
  bot := PartialIsometryGroupoid.zeroProjection
  bot_le p := zero_mul (p : A)

@[simp]
theorem projection_bot_val :
    ((⊥ : PartialIsometryGroupoid.Projection A) : A) = 0 := rfl

@[simp]
theorem projection_top_val :
    ((⊤ : PartialIsometryGroupoid.Projection A) : A) = 1 := rfl

/-- Orthogonality of star projections: `p ⊥ q ↔ (p : A) * (q : A) = 0`. -/
def ortho (p q : PartialIsometryGroupoid.Projection A) : Prop :=
  (p : A) * (q : A) = 0

theorem ortho_symm {p q : PartialIsometryGroupoid.Projection A}
    (hpq : ortho p q) : ortho q p := by
  have h := congrArg star hpq
  simpa [ortho, star_mul, p.2.isSelfAdjoint.star_eq, q.2.isSelfAdjoint.star_eq] using h

theorem ortho_comm (p q : PartialIsometryGroupoid.Projection A) :
    ortho p q ↔ ortho q p :=
  ⟨ortho_symm, ortho_symm⟩

theorem ortho_zero_left (p : PartialIsometryGroupoid.Projection A) :
    ortho ⊥ p := zero_mul (p : A)

theorem ortho_zero_right (p : PartialIsometryGroupoid.Projection A) :
    ortho p ⊥ := mul_zero (p : A)

/-- Orthocomplement `p⊥ = 1 - p` on star projections. -/
def orthoCompl (p : PartialIsometryGroupoid.Projection A) :
    PartialIsometryGroupoid.Projection A :=
  ⟨1 - (p : A), p.2.one_sub⟩

@[simp]
theorem orthoCompl_val (p : PartialIsometryGroupoid.Projection A) :
    (orthoCompl p : A) = 1 - (p : A) := rfl

theorem orthoCompl_involutive :
    Function.Involutive (orthoCompl (A := A)) := by
  intro p
  apply Subtype.ext
  change 1 - (1 - (p : A)) = (p : A)
  abel

theorem orthoCompl_antitone {p q : PartialIsometryGroupoid.Projection A}
    (hpq : p ≤ q) : orthoCompl q ≤ orthoCompl p := by
  rw [le_iff_mul_eq_left]
  have hqp : (q : A) * (p : A) = (p : A) := le_iff_mul_eq_right.mp hpq
  change (1 - (q : A)) * (1 - (p : A)) = 1 - (q : A)
  calc
    (1 - (q : A)) * (1 - (p : A)) = 1 - (q : A) - (p : A) + (q : A) * (p : A) := by
      noncomm_ring
    _ = 1 - (q : A) - (p : A) + (p : A) := by rw [hqp]
    _ = 1 - (q : A) := by abel

theorem ortho_iff_le_orthoCompl {p q : PartialIsometryGroupoid.Projection A} :
    ortho p q ↔ p ≤ orthoCompl q := by
  rw [le_iff_mul_eq_left, orthoCompl_val, mul_sub, mul_one, sub_eq_self]
  rfl

theorem ortho_orthoCompl (p : PartialIsometryGroupoid.Projection A) :
    ortho p (orthoCompl p) := by
  rw [ortho_iff_le_orthoCompl, orthoCompl_involutive]

/-- Orthogonal join `p + q` of two orthogonal star projections. -/
def orthoAdd (p q : PartialIsometryGroupoid.Projection A) (hpq : ortho p q) :
    PartialIsometryGroupoid.Projection A :=
  ⟨(p : A) + (q : A), IsStarProjection.add p.2 q.2 hpq⟩

@[simp]
theorem orthoAdd_val (p q : PartialIsometryGroupoid.Projection A) (hpq : ortho p q) :
    (orthoAdd p q hpq : A) = (p : A) + (q : A) := rfl

theorem orthoAdd_isLUB (p q : PartialIsometryGroupoid.Projection A) (hpq : ortho p q) :
    IsLUB {p, q} (orthoAdd p q hpq) := by
  have hqp : (q : A) * (p : A) = 0 := ortho_symm hpq
  refine ⟨?_, ?_⟩
  · intro r hr
    rcases hr with hr1 | hr2
    · rw [hr1, le_iff_mul_eq_left, orthoAdd_val, mul_add, p.2.isIdempotentElem.eq, hpq, add_zero]
    · rw [Set.mem_singleton_iff.mp hr2, le_iff_mul_eq_left, orthoAdd_val, mul_add, hqp, zero_add,
        q.2.isIdempotentElem.eq]
  · intro r hr
    have hpr : (p : A) * (r : A) = (p : A) := hr (Set.mem_insert p {q})
    have hqr : (q : A) * (r : A) = (q : A) := hr (Set.mem_insert_of_mem p rfl)
    rw [le_iff_mul_eq_left, orthoAdd_val, add_mul, hpr, hqr]

/-- Orthogonal difference `q - p` when `p ≤ q`. -/
def diff (p q : PartialIsometryGroupoid.Projection A) (hpq : p ≤ q) :
    PartialIsometryGroupoid.Projection A :=
  ⟨(q : A) - (p : A), IsStarProjection.sub_of_mul_eq_left p.2 q.2 hpq⟩

@[simp]
theorem diff_val (p q : PartialIsometryGroupoid.Projection A) (hpq : p ≤ q) :
    (diff p q hpq : A) = (q : A) - (p : A) := rfl

theorem diff_ortho (p q : PartialIsometryGroupoid.Projection A) (hpq : p ≤ q) :
    ortho p (diff p q hpq) := by
  change (p : A) * ((q : A) - (p : A)) = 0
  rw [mul_sub, hpq, p.2.isIdempotentElem.eq, sub_self]

/-- Orthomodular law on `PartialIsometryGroupoid.Projection A`:
if `p ≤ q`, then `q = p + (q - p)` with `p ⊥ (q - p)` and `q` is the join of `{p, q - p}`. -/
theorem starProjection_orthomodular_law
    (p q : PartialIsometryGroupoid.Projection A) (hpq : p ≤ q) :
    (q : A) = (p : A) + (diff p q hpq : A) ∧
      ortho p (diff p q hpq) ∧
      IsLUB {p, diff p q hpq} q := by
  refine ⟨?_, diff_ortho p q hpq, ?_⟩
  · change (q : A) = (p : A) + ((q : A) - (p : A))
    abel
  · have hsum : orthoAdd p (diff p q hpq) (diff_ortho p q hpq) = q := by
      apply Subtype.ext
      change (p : A) + ((q : A) - (p : A)) = (q : A)
      abel
    simpa [hsum] using orthoAdd_isLUB p (diff p q hpq) (diff_ortho p q hpq)

end StarRingPoset

/-- Compatibility of the algebraic projection order with Mathlib's `StarOrderedRing` order
on any C*-algebra. -/
theorem le_iff_starOrder_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (p q : PartialIsometryGroupoid.Projection A) :
    p ≤ q ↔ (p : A) ≤ (q : A) := by
  rw [le_iff_mul_eq_left]
  exact (IsStarProjection.le_iff_mul_eq_left p.2 q.2).symm

/-! ### Section 2: Complete Orthomodular Lattice on `VonNeumannAlgebra H` -/

section VonNeumannLattice

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Star projections belonging to a von Neumann algebra `M : VonNeumannAlgebra H`. -/
def vNProjection (M : VonNeumannAlgebra H) : Type u :=
  { p : H →L[ℂ] H // p ∈ M ∧ IsStarProjection p }

instance (M : VonNeumannAlgebra H) : CoeOut (vNProjection M) (H →L[ℂ] H) :=
  ⟨Subtype.val⟩

/-- Equivalence between `vNProjection M` and `PartialIsometryGroupoid.Projection M`. -/
def vNProjectionEquiv (M : VonNeumannAlgebra H) :
    vNProjection M ≃ PartialIsometryGroupoid.Projection M.toStarSubalgebra where
  toFun p := ⟨⟨p.1, p.2.1⟩, by
    constructor
    · exact Subtype.ext p.2.2.isIdempotentElem.eq
    · exact Subtype.ext p.2.2.isSelfAdjoint.star_eq⟩
  invFun p := ⟨(p.1 : H →L[ℂ] H), p.1.2, by
    constructor
    · exact congrArg Subtype.val p.2.isIdempotentElem.eq
    · exact congrArg Subtype.val p.2.isSelfAdjoint.star_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Predicate expressing that a closed subspace `K` is invariant under every operator in
the commutant `M.commutant`. -/
def IsVNInvariant (M : VonNeumannAlgebra H) (K : ClosedSubmodule ℂ H) : Prop :=
  ∀ y ∈ M.commutant, K.toSubmodule ∈ Module.End.invtSubmodule y.toLinearMap

/-- Closed subspaces invariant under `M.commutant`. -/
def vNClosedSubmodule (M : VonNeumannAlgebra H) : Type u :=
  { K : ClosedSubmodule ℂ H // IsVNInvariant M K }

private lemma isVNInvariant_bot (M : VonNeumannAlgebra H) :
    IsVNInvariant M (⊥ : ClosedSubmodule ℂ H) := by
  intro y _
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  simp only [ClosedSubmodule.toSubmodule_bot, Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]

private lemma isVNInvariant_top (M : VonNeumannAlgebra H) :
    IsVNInvariant M (⊤ : ClosedSubmodule ℂ H) := by
  intro _ _ _ _
  simp

private lemma isVNInvariant_inf {M : VonNeumannAlgebra H} {K₁ K₂ : ClosedSubmodule ℂ H}
    (h₁ : IsVNInvariant M K₁) (h₂ : IsVNInvariant M K₂) :
    IsVNInvariant M (K₁ ⊓ K₂) := by
  intro y hy x hx
  exact ⟨h₁ y hy hx.1, h₂ y hy hx.2⟩

private lemma isVNInvariant_sInf {M : VonNeumannAlgebra H} (S : Set (vNClosedSubmodule M)) :
    IsVNInvariant M (sInf (Subtype.val '' S)) := by
  intro y hy
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  let T : Set (ClosedSubmodule ℂ H) := Subtype.val '' S
  have hx' : ∀ K ∈ T, x ∈ K := fun K hK => sInf_le hK hx
  have hy' : ∀ K ∈ T, y x ∈ K := by
    rintro K ⟨K', hK', rfl⟩
    exact K'.2 y hy (hx' K'.1 ⟨K', hK', rfl⟩)
  change y x ∈ (sInf T).toSubmodule
  rw [ClosedSubmodule.toSubmodule_sInf, Submodule.mem_iInf]
  intro K
  rw [Submodule.mem_iInf]
  intro hK
  exact hy' K hK

private lemma isVNInvariant_closure {M : VonNeumannAlgebra H} {U : Submodule ℂ H}
    (hU : ∀ y ∈ M.commutant, U ∈ Module.End.invtSubmodule y.toLinearMap) :
    IsVNInvariant M U.closure := by
  intro y hy
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  change x ∈ closure (U : Set H) at hx
  have himg : y '' (U : Set H) ⊆ (U : Set H) := by
    rintro _ ⟨u, hu, rfl⟩
    exact hU y hy hu
  have hmem : y x ∈ y '' closure (U : Set H) := Set.mem_image_of_mem y hx
  have hcl : y '' closure (U : Set H) ⊆ closure (y '' (U : Set H)) :=
    image_closure_subset_closure_image y.continuous
  exact closure_mono himg (hcl hmem)

private lemma isVNInvariant_sup {M : VonNeumannAlgebra H} {K₁ K₂ : ClosedSubmodule ℂ H}
    (h₁ : IsVNInvariant M K₁) (h₂ : IsVNInvariant M K₂) :
    IsVNInvariant M (K₁ ⊔ K₂) := by
  refine isVNInvariant_closure (fun y hy => ?_)
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  rw [Submodule.mem_sup] at hx
  rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (h₁ y hy hx₁))
    (Submodule.mem_sup_right (h₂ y hy hx₂))

private lemma isVNInvariant_sSup {M : VonNeumannAlgebra H} (S : Set (vNClosedSubmodule M)) :
    IsVNInvariant M (sSup (Subtype.val '' S)) := by
  refine isVNInvariant_closure (fun y hy => ?_)
  rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_le_iff_le_comap, iSup₂_le_iff]
  rintro K ⟨K', hK', rfl⟩
  rw [← Submodule.map_le_iff_le_comap]
  have hinv : Submodule.map y.toLinearMap K'.1.toSubmodule ≤ K'.1.toSubmodule :=
    (Module.End.mem_invtSubmodule_iff_map_le (f := y.toLinearMap)).mp (K'.2 y hy)
  exact le_trans hinv (le_iSup_of_le K'.1 (le_iSup_of_le ⟨K', hK', rfl⟩ le_rfl))

instance instCompleteLatticeVNClosedSubmodule (M : VonNeumannAlgebra H) :
    CompleteLattice (vNClosedSubmodule M) where
  le K₁ K₂ := K₁.1 ≤ K₂.1
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  sup K₁ K₂ := ⟨K₁.1 ⊔ K₂.1, isVNInvariant_sup K₁.2 K₂.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf K₁ K₂ := ⟨K₁.1 ⊓ K₂.1, isVNInvariant_inf K₁.2 K₂.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⟨⊤, isVNInvariant_top M⟩
  le_top _ := le_top
  bot := ⟨⊥, isVNInvariant_bot M⟩
  bot_le _ := bot_le
  sSup S := ⟨sSup (Subtype.val '' S), isVNInvariant_sSup S⟩
  sInf S := ⟨sInf (Subtype.val '' S), isVNInvariant_sInf S⟩
  isLUB_sSup S := ⟨fun a ha => le_sSup (α := ClosedSubmodule ℂ H) (Set.mem_image_of_mem Subtype.val ha),
    fun _ ha => sSup_le (α := ClosedSubmodule ℂ H)
      (fun _ hK => by rcases hK with ⟨K', hK', rfl⟩; exact ha hK')⟩
  isGLB_sInf S := ⟨fun a ha => sInf_le (α := ClosedSubmodule ℂ H) (Set.mem_image_of_mem Subtype.val ha),
    fun _ ha => le_sInf (α := ClosedSubmodule ℂ H)
      (fun _ hK => by rcases hK with ⟨K', hK', rfl⟩; exact ha hK')⟩

/-- Orthocomplement on `vNClosedSubmodule M`, preserved by `M.commutant`-invariance since
`M.commutant` is a `*`-subalgebra. -/
def vNClosedSubmoduleOrtho (M : VonNeumannAlgebra H) (K : vNClosedSubmodule M) :
    vNClosedSubmodule M :=
  ⟨K.1ᗮ, by
    intro y hy
    have hstar : star y ∈ M.commutant := star_mem hy
    have hinv := K.2 (star y) hstar
    rw [ContinuousLinearMap.star_eq_adjoint] at hinv
    exact ContinuousLinearMap.mem_invtSubmodule_adjoint_iff.mp hinv⟩

instance instPartialOrderVNProjection (M : VonNeumannAlgebra H) :
    PartialOrder (vNProjection M) where
  le p q := (p : H →L[ℂ] H) * (q : H →L[ℂ] H) = (p : H →L[ℂ] H)
  le_refl p := p.2.2.isIdempotentElem.eq
  le_trans p q r hpq hqr := by
    calc
      (p : H →L[ℂ] H) * (r : H →L[ℂ] H) = ((p : H →L[ℂ] H) * (q : H →L[ℂ] H)) * (r : H →L[ℂ] H) := by
        rw [hpq]
      _ = (p : H →L[ℂ] H) * ((q : H →L[ℂ] H) * (r : H →L[ℂ] H)) := mul_assoc _ _ _
      _ = (p : H →L[ℂ] H) := by rw [hqr, hpq]
  le_antisymm p q hpq hqp := by
    apply Subtype.ext
    have hstar : (q : H →L[ℂ] H) * (p : H →L[ℂ] H) = (p : H →L[ℂ] H) := by
      have h := congrArg star hpq
      simpa [star_mul, p.2.2.isSelfAdjoint.star_eq, q.2.2.isSelfAdjoint.star_eq] using h
    exact hstar.symm.trans hqp

private lemma range_closed_of_isStarProjection {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    IsClosed (p.range : Set H) := by
  have heq : (p.range : Set H) = {x : H | p x = x} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact congrArg (fun T : H →L[ℂ] H => T y) hp.isIdempotentElem.eq
    · intro hx
      exact ⟨x, hx⟩
  rw [heq]
  exact isClosed_eq p.continuous continuous_id

/-- Order isomorphism between `vNProjection M` and `M.commutant`-invariant closed subspaces. -/
def vNProjectionOrderIso (M : VonNeumannAlgebra H) :
    vNProjection M ≃o vNClosedSubmodule M where
  toFun p := ⟨⟨p.1.range, range_closed_of_isStarProjection p.2.2⟩,
    (VonNeumannAlgebra.IsStarProjection.mem_iff p.2.2 M).mp p.2.1⟩
  invFun K :=
    ⟨K.1.toSubmodule.starProjection,
      (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr (by
        rw [Submodule.range_starProjection]
        exact K.2),
      isStarProjection_starProjection⟩
  left_inv p := by
    apply Subtype.ext
    exact ((isStarProjection_iff_eq_starProjection_range.mp p.2.2).choose_spec).symm
  right_inv K := by
    apply Subtype.ext
    apply ClosedSubmodule.toSubmodule_injective
    exact Submodule.range_starProjection K.1.toSubmodule
  map_rel_iff' {p q} := by
    constructor
    · intro hr
      have hr' : (p.1 : H →L[ℂ] H).range ≤ (q.1 : H →L[ℂ] H).range := hr
      have hqp : (q.1 : H →L[ℂ] H) * (p.1 : H →L[ℂ] H) = (p.1 : H →L[ℂ] H) := by
        ext x
        have hx : (p.1 : H →L[ℂ] H) x ∈ (q.1 : H →L[ℂ] H).range := hr' ⟨x, rfl⟩
        rcases hx with ⟨y, hy⟩
        calc
          ((q.1 : H →L[ℂ] H) * (p.1 : H →L[ℂ] H)) x = (q.1 : H →L[ℂ] H) ((p.1 : H →L[ℂ] H) x) := rfl
          _ = (q.1 : H →L[ℂ] H) ((q.1 : H →L[ℂ] H) y) := congrArg (q.1 : H →L[ℂ] H) hy.symm
          _ = ((q.1 : H →L[ℂ] H) * (q.1 : H →L[ℂ] H)) y := rfl
          _ = (q.1 : H →L[ℂ] H) y := by rw [q.2.2.isIdempotentElem.eq]
          _ = (p.1 : H →L[ℂ] H) x := hy
      have h := congrArg star hqp
      change (p.1 : H →L[ℂ] H) * (q.1 : H →L[ℂ] H) = (p.1 : H →L[ℂ] H)
      simpa [star_mul, p.2.2.isSelfAdjoint.star_eq, q.2.2.isSelfAdjoint.star_eq] using h
    · intro hpq
      have hpq' : (p.1 : H →L[ℂ] H) * (q.1 : H →L[ℂ] H) = (p.1 : H →L[ℂ] H) := hpq
      change (p.1 : H →L[ℂ] H).range ≤ (q.1 : H →L[ℂ] H).range
      intro x hx
      rcases hx with ⟨y, rfl⟩
      have hqp : (q.1 : H →L[ℂ] H) * (p.1 : H →L[ℂ] H) = (p.1 : H →L[ℂ] H) := by
        have h := congrArg star hpq'
        simpa [star_mul, p.2.2.isSelfAdjoint.star_eq, q.2.2.isSelfAdjoint.star_eq] using h
      refine ⟨(p.1 : H →L[ℂ] H) y, ?_⟩
      change (q.1 : H →L[ℂ] H) ((p.1 : H →L[ℂ] H) y) = (p.1 : H →L[ℂ] H) y
      exact congrArg (fun T : H →L[ℂ] H => T y) hqp

/-- Complete lattice instance on `vNProjection M`, pulled back along `vNProjectionOrderIso M`. -/
instance instCompleteLatticeVNProjection (M : VonNeumannAlgebra H) :
    CompleteLattice (vNProjection M) where
  sup p q := (vNProjectionOrderIso M).symm (vNProjectionOrderIso M p ⊔ vNProjectionOrderIso M q)
  le_sup_left p q := by
    rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
    exact le_sup_left
  le_sup_right p q := by
    rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
    exact le_sup_right
  sup_le p q r hp hr := by
    rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
    exact sup_le ((vNProjectionOrderIso M).map_rel_iff.mpr hp)
      ((vNProjectionOrderIso M).map_rel_iff.mpr hr)
  inf p q := (vNProjectionOrderIso M).symm (vNProjectionOrderIso M p ⊓ vNProjectionOrderIso M q)
  inf_le_left p q := by
    rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
    exact inf_le_left
  inf_le_right p q := by
    rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
    exact inf_le_right
  le_inf p q r hp hq := by
    rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
    exact le_inf ((vNProjectionOrderIso M).map_rel_iff.mpr hp)
      ((vNProjectionOrderIso M).map_rel_iff.mpr hq)
  top := (vNProjectionOrderIso M).symm ⊤
  le_top p := by
    rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
    exact le_top
  bot := (vNProjectionOrderIso M).symm ⊥
  bot_le p := by
    rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
    exact bot_le
  sSup S := (vNProjectionOrderIso M).symm (sSup (vNProjectionOrderIso M '' S))
  sInf S := (vNProjectionOrderIso M).symm (sInf (vNProjectionOrderIso M '' S))
  isLUB_sSup S := by
    refine ⟨fun p hp => ?_, fun r hr => ?_⟩
    · rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
      exact le_sSup (Set.mem_image_of_mem _ hp)
    · rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
      exact sSup_le (by rintro _ ⟨p, hp, rfl⟩; exact (vNProjectionOrderIso M).map_rel_iff.mpr (hr hp))
  isGLB_sInf S := by
    refine ⟨fun p hp => ?_, fun r hr => ?_⟩
    · rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
      exact sInf_le (Set.mem_image_of_mem _ hp)
    · rw [← (vNProjectionOrderIso M).map_rel_iff, (vNProjectionOrderIso M).apply_symm_apply]
      exact le_sInf (by rintro _ ⟨p, hp, rfl⟩; exact (vNProjectionOrderIso M).map_rel_iff.mpr (hr hp))

/-- Orthocomplement on `vNProjection M`: `p⊥ = 1 - p`. -/
def vNProjectionCompl {M : VonNeumannAlgebra H} (p : vNProjection M) : vNProjection M :=
  ⟨1 - p.1, sub_mem (one_mem M) p.2.1, p.2.2.one_sub⟩

/-- Orthomodular law on `vNProjection M`:
if `p ≤ q`, then `p ⊔ ((vNProjectionCompl p) ⊓ q) = q` and `(q : H →L[ℂ] H) = p + (q - p)`. -/
theorem vNProjection_orthomodular_law (M : VonNeumannAlgebra H)
    {p q : vNProjection M} (hpq : p ≤ q) :
    p ⊔ (vNProjectionCompl p ⊓ q) = q ∧
      (q : H →L[ℂ] H) = (p : H →L[ℂ] H) + ((q : H →L[ℂ] H) - (p : H →L[ℂ] H)) := by
  refine ⟨?_, by abel⟩
  apply (vNProjectionOrderIso M).injective
  have hsup : vNProjectionOrderIso M (p ⊔ (vNProjectionCompl p ⊓ q)) =
      vNProjectionOrderIso M p ⊔
        (vNProjectionOrderIso M (vNProjectionCompl p) ⊓ vNProjectionOrderIso M q) := by
    change (vNProjectionOrderIso M)
      ((vNProjectionOrderIso M).symm (vNProjectionOrderIso M p ⊔
        vNProjectionOrderIso M ((vNProjectionOrderIso M).symm
          (vNProjectionOrderIso M (vNProjectionCompl p) ⊓ vNProjectionOrderIso M q)))) = _
    rw [(vNProjectionOrderIso M).apply_symm_apply, (vNProjectionOrderIso M).apply_symm_apply]
  rw [hsup]
  apply Subtype.ext
  apply ClosedSubmodule.toSubmodule_injective
  have hrange : p.1.range ≤ q.1.range := by
    have h := (vNProjectionOrderIso M).map_rel_iff.mpr hpq
    exact h
  have hp_proj : p.1.range.HasOrthogonalProjection :=
    (isStarProjection_iff_eq_starProjection_range.mp p.2.2).choose
  have hcompl : (vNProjectionCompl p).1.range = p.1.rangeᗮ := by
    have hsp : p.1 = p.1.range.starProjection :=
      (isStarProjection_iff_eq_starProjection_range.mp p.2.2).choose_spec
    have heq : (vNProjectionCompl p).1 = p.1.rangeᗮ.starProjection := by
      change ContinuousLinearMap.id ℂ H - p.1 = p.1.rangeᗮ.starProjection
      rw [Submodule.starProjection_orthogonal, ← hsp]
    rw [heq, Submodule.range_starProjection]
  have htop : (p.1.range ⊔ (p.1.rangeᗮ ⊓ q.1.range)) = q.1.range :=
    Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hrange
  show (p.1.range ⊔ (vNProjectionCompl p).1.range ⊓ q.1.range).topologicalClosure = q.1.range
  rw [hcompl, htop]
  exact (range_closed_of_isStarProjection q.2.2).submodule_topologicalClosure_eq

end VonNeumannLattice

/-! ### Section 3: Non-Distributivity Witness in `M₂(ℂ)` -/

/-- Projection onto the first coordinate axis in `M₂(ℂ)`. -/
def m2E00 : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨!![1, 0; 0, 0], by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Projection onto the second coordinate axis in `M₂(ℂ)`. -/
def m2E11 : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨!![0, 0; 0, 1], by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Diagonal rank-1 projection `(1/2) [[1, 1], [1, 1]]` in `M₂(ℂ)`. -/
def m2RPlus : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨(1 / 2 : ℂ) • !![1, 1; 1, 1], by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        · simp [Matrix.mul_apply, Fin.sum_univ_two]
          norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> simp⟩

private lemma le_m2E00_and_m2RPlus_eq_bot
    {x : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)}
    (hxR : x ≤ m2RPlus) (hx0 : x ≤ m2E00) : x = ⊥ := by
  have hx0_mul : (x : Matrix (Fin 2) (Fin 2) ℂ) * (m2E00 : Matrix (Fin 2) (Fin 2) ℂ) =
      (x : Matrix (Fin 2) (Fin 2) ℂ) := hx0
  have hxR_mul : (x : Matrix (Fin 2) (Fin 2) ℂ) * (m2RPlus : Matrix (Fin 2) (Fin 2) ℂ) =
      (x : Matrix (Fin 2) (Fin 2) ℂ) := hxR
  have hx01 : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hx0_mul
    simpa [m2E00, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have hx11 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hx0_mul
    simpa [m2E00, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have hx10 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) x.2.isSelfAdjoint.star_eq
    simp only [Matrix.star_apply] at h
    rw [← h, hx01, star_zero]
  have hx00 : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hxR_mul
    simp [m2RPlus, Matrix.mul_apply, Fin.sum_univ_two, hx01] at h
    have h2 : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (2⁻¹ : ℂ) =
        (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := h
    linear_combination -2 * h2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hx00, hx01, hx10, hx11]

private lemma le_m2E11_and_m2RPlus_eq_bot
    {x : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)}
    (hxR : x ≤ m2RPlus) (hx1 : x ≤ m2E11) : x = ⊥ := by
  have hx1_mul : (x : Matrix (Fin 2) (Fin 2) ℂ) * (m2E11 : Matrix (Fin 2) (Fin 2) ℂ) =
      (x : Matrix (Fin 2) (Fin 2) ℂ) := hx1
  have hxR_mul : (x : Matrix (Fin 2) (Fin 2) ℂ) * (m2RPlus : Matrix (Fin 2) (Fin 2) ℂ) =
      (x : Matrix (Fin 2) (Fin 2) ℂ) := hxR
  have hx00 : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hx1_mul
    simpa [m2E11, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have hx10 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hx1_mul
    simpa [m2E11, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have hx01 : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) x.2.isSelfAdjoint.star_eq
    simp only [Matrix.star_apply] at h
    rw [← h, hx10, star_zero]
  have hx11 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hxR_mul
    simp [m2RPlus, Matrix.mul_apply, Fin.sum_univ_two, hx10] at h
    have h2 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (2⁻¹ : ℂ) =
        (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := h
    linear_combination -2 * h2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hx00, hx01, hx10, hx11]

/-- Non-distributivity witness in `P(M₂(ℂ))`:
`m2E00 ∨ m2E11 = 1` so `m2RPlus ∧ (m2E00 ∨ m2E11) = m2RPlus ≠ 0`, whereas
`m2RPlus ∧ m2E00 = 0` and `m2RPlus ∧ m2E11 = 0`. -/
theorem m2_non_distributive_witness :
    IsLUB {m2E00, m2E11} (⊤ : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      IsGLB {m2RPlus, ⊤} m2RPlus ∧
      IsGLB {m2RPlus, m2E00} ⊥ ∧
      IsGLB {m2RPlus, m2E11} ⊥ ∧
      m2RPlus ≠ ⊥ := by
  have hortho : ortho m2E00 m2E11 := by
    change (m2E00 : Matrix (Fin 2) (Fin 2) ℂ) * (m2E11 : Matrix (Fin 2) (Fin 2) ℂ) = 0
    ext i j; fin_cases i <;> fin_cases j <;> simp [m2E00, m2E11, Matrix.mul_apply, Fin.sum_univ_two]
  have hsum : orthoAdd m2E00 m2E11 hortho = ⊤ := by
    apply Subtype.ext
    change (m2E00 : Matrix (Fin 2) (Fin 2) ℂ) + (m2E11 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [m2E00, m2E11]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [hsum] using orthoAdd_isLUB m2E00 m2E11 hortho
  · refine ⟨?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl
      · exact le_rfl
      · exact le_top
    · intro x hx
      exact hx (Set.mem_insert m2RPlus {⊤})
  · refine ⟨?_, ?_⟩
    · intro x _
      exact bot_le
    · intro x hx
      have hxR : x ≤ m2RPlus := hx (Set.mem_insert m2RPlus {m2E00})
      have hx0 : x ≤ m2E00 := hx (Set.mem_insert_of_mem m2RPlus rfl)
      rw [le_m2E00_and_m2RPlus_eq_bot hxR hx0]
  · refine ⟨?_, ?_⟩
    · intro x _
      exact bot_le
    · intro x hx
      have hxR : x ≤ m2RPlus := hx (Set.mem_insert m2RPlus {m2E11})
      have hx1 : x ≤ m2E11 := hx (Set.mem_insert_of_mem m2RPlus rfl)
      rw [le_m2E11_and_m2RPlus_eq_bot hxR hx1]
  · intro h
    have h00 := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
      (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [m2RPlus] at h00

/-! ### Section 4: Jordan Product, `JordanStarHom`, `UnitalJordanStarHom`, `JordanStarIso` -/

/-- Integral double Jordan product `a * b + b * a` without needing `Invertible 2`. -/
def jordanDouble {M : Type*} [Add M] [Mul M] (a b : M) : M :=
  a * b + b * a

/-- Jordan product `a ∘ b = ⅟(2 : R) • (a * b + b * a)`. -/
def jordanMul (R : Type*) {M : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring M]
    [Module R M] [Invertible (2 : R)] (a b : M) : M :=
  ⅟(2 : R) • (a * b + b * a)

theorem jordanMul_comm (R : Type*) {M : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring M]
    [Module R M] [Invertible (2 : R)] (a b : M) :
    jordanMul R a b = jordanMul R b a := by
  simp only [jordanMul, add_comm]

theorem jordanMul_self (R : Type*) {M : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring M]
    [Module R M] [Invertible (2 : R)] (a : M) :
    jordanMul R a a = a * a := by
  simp only [jordanMul, ← two_smul R (a * a), smul_smul, invOf_mul_self, one_smul]

theorem jordanMul_star (R : Type*) {M : Type*} [CommSemiring R] [StarRing R]
    [NonUnitalNonAssocRing M] [StarRing M] [Module R M] [StarModule R M] [Invertible (2 : R)]
    (a b : M) :
    star (jordanMul R a b) = jordanMul R (star a) (star b) := by
  have h2mul : (2 : R) * star (⅟(2 : R)) = 1 := by
    have h : star (⅟(2 : R) * (2 : R)) = star (1 : R) := congrArg star (invOf_mul_self (2 : R))
    rwa [star_mul, star_ofNat, star_one] at h
  have h2 : star (⅟(2 : R)) = ⅟(2 : R) := by
    calc
      star (⅟(2 : R)) = ⅟(2 : R) * ((2 : R) * star (⅟(2 : R))) := by
        rw [← mul_assoc, invOf_mul_self, one_mul]
      _ = ⅟(2 : R) := by rw [h2mul, mul_one]
  simp only [jordanMul, star_smul, h2, star_add, star_mul, add_comm]

theorem jordanMul_eq_symAlg (R : Type*) {M : Type*} [CommRing R] [Ring M] [Algebra R M]
    [Invertible (2 : R)] [Invertible (2 : M)] (a b : M) :
    SymAlg.unsym (SymAlg.sym a * SymAlg.sym b) = jordanMul R a b := by
  have h2M : ⅟(2 : M) = algebraMap R M (⅟(2 : R)) := by
    apply invOf_eq_right_inv
    have h : (2 : M) = algebraMap R M 2 := (map_ofNat (algebraMap R M) 2).symm
    rw [h, ← map_mul, mul_invOf_self, map_one]
  rw [SymAlg.sym_mul_sym, SymAlg.unsym_sym, jordanMul, h2M, Algebra.smul_def]

theorem jordanMul_real_eq_core {M : Type*} [Ring M] [Algebra ℝ M] (a b : M) :
    jordanMul ℝ a b = InfoGeometry.Core.JordanPeirceDecomposition.jordanMul a b := by
  simp only [jordanMul, InfoGeometry.Core.JordanPeirceDecomposition.jordanMul]
  have h : ⅟(2 : ℝ) = (1 / 2 : ℝ) := by norm_num
  rw [h]

/-- Predicate for a linear map preserving `*` and squaring (`JordanStarHom`). -/
def IsJordanStarHom (R : Type*) {A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    (f : A →ₗ[R] B) : Prop :=
  (∀ a : A, f (star a) = star (f a)) ∧ (∀ a : A, f (a * a) = f a * f a)

/-- Carrier of `R`-linear Jordan `*`-homomorphisms `A → B` as a subtype of `A →ₗ[R] B`. -/
def JordanStarHom (R A B : Type*) [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B] :=
  { f : A →ₗ[R] B // IsJordanStarHom R f }

/-- Underlying linear map of a `JordanStarHom`. -/
def JordanStarHom.toLinearMap {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    (Φ : JordanStarHom R A B) : A →ₗ[R] B :=
  Φ.1

instance instCoeFunJordanStarHom {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B] :
    CoeFun (JordanStarHom R A B) (fun _ => A → B) where
  coe Φ := Φ.toLinearMap

/-- Constructor for `JordanStarHom`. -/
def JordanStarHom.mk' {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    (f : A →ₗ[R] B) (hstar : ∀ a : A, f (star a) = star (f a))
    (hsq : ∀ a : A, f (a * a) = f a * f a) : JordanStarHom R A B :=
  ⟨f, hstar, hsq⟩

@[ext]
theorem JordanStarHom.ext {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    {Φ Ψ : JordanStarHom R A B} (h : ∀ a : A, Φ a = Ψ a) : Φ = Ψ :=
  Subtype.ext (LinearMap.ext h)

theorem JordanStarHom.map_add {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    (Φ : JordanStarHom R A B) (a b : A) : Φ (a + b) = Φ a + Φ b :=
  Φ.toLinearMap.map_add a b

theorem JordanStarHom.map_smul {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    (Φ : JordanStarHom R A B) (r : R) (a : A) : Φ (r • a) = r • Φ a :=
  Φ.toLinearMap.map_smul r a

theorem JordanStarHom.map_star {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    (Φ : JordanStarHom R A B) (a : A) : Φ (star a) = star (Φ a) :=
  Φ.2.1 a

theorem JordanStarHom.map_sq {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    (Φ : JordanStarHom R A B) (a : A) : Φ (a * a) = Φ a * Φ a :=
  Φ.2.2 a

theorem JordanStarHom.map_jordanDouble {R A B : Type*} [CommRing R]
    [Ring A] [Module R A] [Star A]
    [Ring B] [Module R B] [Star B]
    (Φ : JordanStarHom R A B) (a b : A) :
    Φ (a * b + b * a) = Φ a * Φ b + Φ b * Φ a := by
  have hsum : Φ.toLinearMap ((a + b) * (a + b)) =
      Φ.toLinearMap (a + b) * Φ.toLinearMap (a + b) := Φ.2.2 (a + b)
  have h1 : (a + b) * (a + b) = a * a + (a * b + b * a) + b * b := by noncomm_ring
  have h2 : Φ.toLinearMap (a + b) * Φ.toLinearMap (a + b) =
      Φ.toLinearMap a * Φ.toLinearMap a +
        (Φ.toLinearMap a * Φ.toLinearMap b + Φ.toLinearMap b * Φ.toLinearMap a) +
        Φ.toLinearMap b * Φ.toLinearMap b := by
    rw [map_add]
    noncomm_ring
  have ha : Φ.toLinearMap (a * a) = Φ.toLinearMap a * Φ.toLinearMap a := Φ.2.2 a
  have hb : Φ.toLinearMap (b * b) = Φ.toLinearMap b * Φ.toLinearMap b := Φ.2.2 b
  rw [h1, map_add, map_add, h2, ha, hb] at hsum
  exact add_left_cancel (add_right_cancel hsum)

theorem JordanStarHom.map_jordanMul {R A B : Type*} [CommRing R]
    [Ring A] [Module R A] [Star A]
    [Ring B] [Module R B] [Star B]
    [Invertible (2 : R)]
    (Φ : JordanStarHom R A B) (a b : A) :
    Φ (jordanMul R a b) = jordanMul R (Φ a) (Φ b) := by
  simp only [jordanMul, Φ.map_smul, Φ.map_jordanDouble]

/-- Construct a `JordanStarHom` from a map preserving `jordanMul R`. -/
def JordanStarHom.ofMapJordanMul {R A B : Type*} [CommRing R]
    [Ring A] [Module R A] [Star A]
    [Ring B] [Module R B] [Star B]
    [Invertible (2 : R)]
    (f : A →ₗ[R] B) (hstar : ∀ a : A, f (star a) = star (f a))
    (hjordan : ∀ a b : A, f (jordanMul R a b) = jordanMul R (f a) (f b)) :
    JordanStarHom R A B :=
  ⟨f, hstar, fun a => by
    have h := hjordan a a
    rwa [jordanMul_self, jordanMul_self] at h⟩

theorem JordanStarHom.map_isStarProjection {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    (Φ : JordanStarHom R A B) {p : A} (hp : IsStarProjection p) :
    IsStarProjection (Φ p) :=
  ⟨by change Φ p * Φ p = Φ p; rw [← Φ.map_sq, hp.isIdempotentElem.eq],
   by change star (Φ p) = Φ p; rw [← Φ.map_star, hp.isSelfAdjoint.star_eq]⟩

/-- Predicate for a unital Jordan `*`-homomorphism. -/
def IsUnitalJordanStarHom (R : Type*) {A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B]
    (f : A →ₗ[R] B) : Prop :=
  IsJordanStarHom R f ∧ f 1 = 1

/-- Carrier of unital `R`-linear Jordan `*`-homomorphisms. -/
def UnitalJordanStarHom (R A B : Type*) [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B] :=
  { f : A →ₗ[R] B // IsUnitalJordanStarHom R f }

def UnitalJordanStarHom.toLinearMap {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B]
    (Φ : UnitalJordanStarHom R A B) : A →ₗ[R] B :=
  Φ.1

instance instCoeFunUnitalJordanStarHom {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B] :
    CoeFun (UnitalJordanStarHom R A B) (fun _ => A → B) where
  coe Φ := Φ.toLinearMap

def UnitalJordanStarHom.toJordanStarHom {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B]
    (Φ : UnitalJordanStarHom R A B) : JordanStarHom R A B :=
  ⟨Φ.1, Φ.2.1⟩

theorem UnitalJordanStarHom.map_one {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B]
    (Φ : UnitalJordanStarHom R A B) : Φ 1 = 1 :=
  Φ.2.2

/-- Predicate for a Jordan `*`-isomorphism (a linear equivalence that is a unital Jordan `*`-hom). -/
def IsJordanStarIso (R : Type*) {A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B]
    (e : A ≃ₗ[R] B) : Prop :=
  IsUnitalJordanStarHom R (e : A →ₗ[R] B)

/-- Carrier of `R`-linear Jordan `*`-isomorphisms `A ≃ B` as a subtype of `A ≃ₗ[R] B`. -/
def JordanStarIso (R A B : Type*) [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B] :=
  { e : A ≃ₗ[R] B // IsJordanStarIso R e }

def JordanStarIso.toLinearEquiv {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B]
    (Φ : JordanStarIso R A B) : A ≃ₗ[R] B :=
  Φ.1

instance instCoeFunJordanStarIso {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B] :
    CoeFun (JordanStarIso R A B) (fun _ => A → B) where
  coe Φ := Φ.toLinearEquiv

def JordanStarIso.toUnitalJordanStarHom {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B]
    (Φ : JordanStarIso R A B) : UnitalJordanStarHom R A B :=
  ⟨(Φ.1 : A →ₗ[R] B), Φ.2⟩

def JordanStarIso.toJordanStarHom {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B]
    (Φ : JordanStarIso R A B) : JordanStarHom R A B :=
  Φ.toUnitalJordanStarHom.toJordanStarHom

/-- Inverse of a Jordan `*`-isomorphism. -/
def JordanStarIso.symm {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [One A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [One B] [Star B]
    (Φ : JordanStarIso R A B) : JordanStarIso R B A :=
  ⟨Φ.toLinearEquiv.symm,
    ⟨⟨fun b => by
        apply Φ.toLinearEquiv.injective
        have h := Φ.2.1.1 (Φ.toLinearEquiv.symm b)
        change Φ.toLinearEquiv (star (Φ.toLinearEquiv.symm b)) =
          star (Φ.toLinearEquiv (Φ.toLinearEquiv.symm b)) at h
        have happ : Φ.toLinearEquiv (Φ.toLinearEquiv.symm (star b)) = star b :=
          Φ.toLinearEquiv.apply_symm_apply (star b)
        have happ' : Φ.toLinearEquiv (Φ.toLinearEquiv.symm b) = b :=
          Φ.toLinearEquiv.apply_symm_apply b
        change Φ.toLinearEquiv (Φ.toLinearEquiv.symm (star b)) =
          Φ.toLinearEquiv (star (Φ.toLinearEquiv.symm b))
        rw [happ, h, happ'],
      fun b => by
        apply Φ.toLinearEquiv.injective
        have h := Φ.2.1.2 (Φ.toLinearEquiv.symm b)
        change Φ.toLinearEquiv (Φ.toLinearEquiv.symm b * Φ.toLinearEquiv.symm b) =
          Φ.toLinearEquiv (Φ.toLinearEquiv.symm b) * Φ.toLinearEquiv (Φ.toLinearEquiv.symm b) at h
        have happ : Φ.toLinearEquiv (Φ.toLinearEquiv.symm (b * b)) = b * b :=
          Φ.toLinearEquiv.apply_symm_apply (b * b)
        have happ' : Φ.toLinearEquiv (Φ.toLinearEquiv.symm b) = b :=
          Φ.toLinearEquiv.apply_symm_apply b
        change Φ.toLinearEquiv (Φ.toLinearEquiv.symm (b * b)) =
          Φ.toLinearEquiv (Φ.toLinearEquiv.symm b * Φ.toLinearEquiv.symm b)
        rw [happ, h, happ']⟩,
      by
        apply Φ.toLinearEquiv.injective
        change Φ.toLinearEquiv (Φ.toLinearEquiv.symm 1) = Φ.toLinearEquiv 1
        rw [Φ.toLinearEquiv.apply_symm_apply]
        exact Φ.2.2.symm⟩⟩

/-- Every associative non-unital `*`-algebra homomorphism is a `JordanStarHom`. -/
def jordanStarHom_of_nonUnitalStarAlgHom {R A B : Type*} [CommSemiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [Star A]
    [NonUnitalNonAssocSemiring B] [Module R B] [Star B]
    (φ : A →⋆ₙₐ[R] B) : JordanStarHom R A B :=
  ⟨(φ : A →ₗ[R] B), fun a => map_star φ a, fun a => map_mul φ a a⟩

/-- Every associative unital `*`-algebra homomorphism is a `UnitalJordanStarHom`. -/
def unitalJordanStarHom_of_starAlgHom {R A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Star A]
    [Semiring B] [Algebra R B] [Star B]
    (φ : A →⋆ₐ[R] B) : UnitalJordanStarHom R A B :=
  ⟨(φ : A →ₗ[R] B), ⟨fun a => map_star φ a, fun a => map_mul φ a a⟩, map_one φ⟩

/-- Every associative `*`-algebra isomorphism is a `JordanStarIso`. -/
def jordanStarIso_of_starAlgEquiv {R A B : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Star A]
    [Semiring B] [Algebra R B] [Star B]
    (φ : A ≃⋆ₐ[R] B) : JordanStarIso R A B :=
  ⟨{ toFun := φ
     invFun := φ.symm
     left_inv := φ.left_inv
     right_inv := φ.right_inv
     map_add' := map_add φ
     map_smul' := map_smul φ },
    ⟨⟨fun a => map_star φ a, fun a => map_mul φ a a⟩, map_one φ⟩⟩

/-- Any `R`-linear `*`-anti-homomorphism (`Φ (a * b) = Φ b * Φ a`) induces a `JordanStarHom`. -/
def jordanStarHom_of_starAntiAlgHom {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [Module R A] [Mul A] [Star A]
    [AddCommMonoid B] [Module R B] [Mul B] [Star B]
    (f : A →ₗ[R] B) (hstar : ∀ a : A, f (star a) = star (f a))
    (hanti : ∀ a b : A, f (a * b) = f b * f a) : JordanStarHom R A B :=
  ⟨f, hstar, fun a => hanti a a⟩

/-! ### Section 5: Transpose Jordan `*`-Isomorphism vs. Associative `*`-Homomorphism on `M₂(ℂ)` -/

/-- Matrix transpose on `M_n(ℂ)` as a `ℂ`-linear Jordan `*`-isomorphism. -/
def transposeJordanStarIso (n : Type*) [Fintype n] [DecidableEq n] :
    JordanStarIso ℂ (Matrix n n ℂ) (Matrix n n ℂ) :=
  ⟨Matrix.transposeLinearEquiv n n ℂ ℂ,
    ⟨⟨fun A => by
        simpa [Matrix.star_eq_conjTranspose] using
          (Matrix.conjTranspose_transpose_eq_transpose_conjTranspose A).symm,
      fun A => Matrix.transpose_mul A A⟩,
      Matrix.transpose_one⟩⟩

/-- Matrix transpose on `M_n(ℂ)` as an `ℝ`-linear Jordan `*`-isomorphism. -/
def transposeJordanStarIsoReal (n : Type*) [Fintype n] [DecidableEq n] :
    JordanStarIso ℝ (Matrix n n ℂ) (Matrix n n ℂ) :=
  ⟨{ toFun := Matrix.transpose
     invFun := Matrix.transpose
     left_inv := fun _ => Matrix.transpose_transpose _
     right_inv := fun _ => Matrix.transpose_transpose _
     map_add' := Matrix.transpose_add
     map_smul' := fun r A => Matrix.transpose_smul (r : ℂ) A },
    ⟨⟨fun A => by
        simpa [Matrix.star_eq_conjTranspose] using
          (Matrix.conjTranspose_transpose_eq_transpose_conjTranspose A).symm,
      fun A => Matrix.transpose_mul A A⟩,
      Matrix.transpose_one⟩⟩

/-- Matrix transpose on `M₂(ℂ)` is a Jordan `*`-isomorphism that is NOT an associative
algebra homomorphism (`(E₀₁ E₁₀)ᵀ = E₀₀ ≠ E₁₁ = E₀₁ᵀ E₁₀ᵀ`). -/
theorem jordanStarHom_transpose_not_algHom_on_M2 :
    (transposeJordanStarIso (Fin 2)) (m2E01 * m2E10) ≠
      (transposeJordanStarIso (Fin 2)) m2E01 * (transposeJordanStarIso (Fin 2)) m2E10 ∧
    ¬ ∃ ψ : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      ∀ A, ψ A = (transposeJordanStarIso (Fin 2)) A := by
  have hne : (transposeJordanStarIso (Fin 2)) (m2E01 * m2E10) ≠
      (transposeJordanStarIso (Fin 2)) m2E01 * (transposeJordanStarIso (Fin 2)) m2E10 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    simp [transposeJordanStarIso, JordanStarIso.toLinearEquiv, m2E01, m2E10, Matrix.mul_apply] at h00
  refine ⟨hne, ?_⟩
  rintro ⟨ψ, hψ⟩
  apply hne
  rw [← hψ (m2E01 * m2E10), ← hψ m2E01, ← hψ m2E10, map_mul]

/-! ### Section 6: `OrthoIso` and Explicit `NoTypeI2Summand` Hypothesis -/

/-- Orthogonality-preserving predicate for a bijection `P(A) ≃ P(B)`. -/
def IsOrthoIso {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (e : PartialIsometryGroupoid.Projection A ≃ PartialIsometryGroupoid.Projection B) : Prop :=
  ∀ p q : PartialIsometryGroupoid.Projection A, ortho p q ↔ ortho (e p) (e q)

/-- Orthoisomorphism between projection posets `P(A)` and `P(B)`. -/
def OrthoIso (A B : Type*) [Ring A] [StarRing A] [Ring B] [StarRing B] :=
  { e : PartialIsometryGroupoid.Projection A ≃ PartialIsometryGroupoid.Projection B //
    IsOrthoIso e }

def OrthoIso.toEquiv {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (θ : OrthoIso A B) :
    PartialIsometryGroupoid.Projection A ≃ PartialIsometryGroupoid.Projection B :=
  θ.1

instance instCoeFunOrthoIso {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B] :
    CoeFun (OrthoIso A B)
      (fun _ => PartialIsometryGroupoid.Projection A → PartialIsometryGroupoid.Projection B) where
  coe θ := θ.toEquiv

def OrthoIso.refl (A : Type*) [Ring A] [StarRing A] : OrthoIso A A :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

def OrthoIso.symm {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (θ : OrthoIso A B) : OrthoIso B A :=
  ⟨θ.toEquiv.symm, fun p q => by
    have hp : θ.toEquiv (θ.toEquiv.symm p) = p := θ.toEquiv.apply_symm_apply p
    have hq : θ.toEquiv (θ.toEquiv.symm q) = q := θ.toEquiv.apply_symm_apply q
    have h := (θ.2 (θ.toEquiv.symm p) (θ.toEquiv.symm q)).symm
    change ortho (θ.toEquiv (θ.toEquiv.symm p)) (θ.toEquiv (θ.toEquiv.symm q)) ↔
      ortho (θ.toEquiv.symm p) (θ.toEquiv.symm q) at h
    rwa [hp, hq] at h⟩

def OrthoIso.trans {A B C : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    [Ring C] [StarRing C] (θ₁ : OrthoIso A B) (θ₂ : OrthoIso B C) : OrthoIso A C :=
  ⟨θ₁.toEquiv.trans θ₂.toEquiv, fun p q => (θ₁.2 p q).trans (θ₂.2 (θ₁ p) (θ₁ q))⟩

theorem OrthoIso.map_ortho_iff {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (θ : OrthoIso A B) (p q : PartialIsometryGroupoid.Projection A) :
    ortho p q ↔ ortho (θ p) (θ q) :=
  θ.2 p q

theorem OrthoIso.map_bot {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (θ : OrthoIso A B) : θ ⊥ = ⊥ := by
  have h : ortho (θ ⊥) (θ ⊥) := (θ.map_ortho_iff ⊥ ⊥).mp (ortho_zero_left ⊥)
  have hsq : ((θ ⊥ : PartialIsometryGroupoid.Projection B) : B) *
      ((θ ⊥ : PartialIsometryGroupoid.Projection B) : B) = 0 := h
  rw [(θ ⊥).2.isIdempotentElem.eq] at hsq
  exact Subtype.ext hsq

theorem OrthoIso.map_top {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (θ : OrthoIso A B) : θ ⊤ = ⊤ := by
  let r : PartialIsometryGroupoid.Projection A := θ.symm (orthoCompl (θ ⊤))
  have hortho_r : ortho (θ r) (θ ⊤) := by
    have : θ r = orthoCompl (θ ⊤) := θ.toEquiv.apply_symm_apply _
    rw [this]
    exact ortho_symm (ortho_orthoCompl (θ ⊤))
  have hr_top : ortho r ⊤ := (θ.map_ortho_iff r ⊤).mpr hortho_r
  have hr0 : r = ⊥ := by
    apply Subtype.ext
    simpa [ortho] using hr_top
  have hcompl : orthoCompl (θ ⊤) = ⊥ := by
    calc
      orthoCompl (θ ⊤) = θ r := (θ.toEquiv.apply_symm_apply _).symm
      _ = θ ⊥ := by rw [hr0]
      _ = ⊥ := θ.map_bot
  have h1 : (1 : B) - ((θ ⊤ : PartialIsometryGroupoid.Projection B) : B) = 0 :=
    congrArg Subtype.val hcompl
  apply Subtype.ext
  exact (sub_eq_zero.mp h1).symm

theorem OrthoIso.map_orthoCompl {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (θ : OrthoIso A B) (p : PartialIsometryGroupoid.Projection A) :
    θ (orthoCompl p) = orthoCompl (θ p) := by
  have hp_ortho : ortho (θ (orthoCompl p)) (θ p) :=
    (θ.map_ortho_iff (orthoCompl p) p).mp (ortho_symm (ortho_orthoCompl p))
  have hle : θ (orthoCompl p) ≤ orthoCompl (θ p) :=
    ortho_iff_le_orthoCompl.mp hp_ortho
  let d : PartialIsometryGroupoid.Projection B := diff (θ (orthoCompl p)) (orthoCompl (θ p)) hle
  let x : PartialIsometryGroupoid.Projection A := θ.symm d
  have hxd : θ x = d := θ.toEquiv.apply_symm_apply d
  have hd_ortho_1 : ortho (θ x) (θ (orthoCompl p)) := by
    rw [hxd]
    exact ortho_symm (diff_ortho _ _ hle)
  have hd_ortho_2 : ortho (θ x) (θ p) := by
    rw [hxd]
    have hd_le : d ≤ orthoCompl (θ p) := by
      rw [le_iff_mul_eq_left]
      change ((orthoCompl (θ p) : B) - (θ (orthoCompl p) : B)) * (orthoCompl (θ p) : B) =
        (orthoCompl (θ p) : B) - (θ (orthoCompl p) : B)
      rw [sub_mul, (orthoCompl (θ p)).2.isIdempotentElem.eq,
        le_iff_mul_eq_left.mp hle]
    exact ortho_iff_le_orthoCompl.mpr hd_le
  have hx1 : ortho x (orthoCompl p) := (θ.map_ortho_iff x (orthoCompl p)).mpr hd_ortho_1
  have hx2 : ortho x p := (θ.map_ortho_iff x p).mpr hd_ortho_2
  have hx0 : x = ⊥ := by
    apply Subtype.ext
    have hsum : (x : A) * (p : A) + (x : A) * (1 - (p : A)) = (x : A) := by
      rw [← mul_add, add_sub_cancel, mul_one]
    have h1 : (x : A) * (p : A) = 0 := hx2
    have h2 : (x : A) * (1 - (p : A)) = 0 := hx1
    rw [h1, h2, add_zero] at hsum
    exact hsum.symm
  have hd0 : d = ⊥ := by
    calc
      d = θ x := hxd.symm
      _ = θ ⊥ := by rw [hx0]
      _ = ⊥ := θ.map_bot
  have hsub : (orthoCompl (θ p) : B) - (θ (orthoCompl p) : B) = 0 :=
    congrArg Subtype.val hd0
  apply Subtype.ext
  exact (sub_eq_zero.mp hsub).symm

theorem OrthoIso.map_le_iff {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (θ : OrthoIso A B) (p q : PartialIsometryGroupoid.Projection A) :
    p ≤ q ↔ θ p ≤ θ q := by
  have h1 : p ≤ q ↔ ortho p (orthoCompl q) := by
    rw [ortho_iff_le_orthoCompl, orthoCompl_involutive]
  have h2 : θ p ≤ θ q ↔ ortho (θ p) (orthoCompl (θ q)) := by
    rw [ortho_iff_le_orthoCompl, orthoCompl_involutive]
  rw [h1, h2, ← θ.map_orthoCompl q]
  exact θ.map_ortho_iff p (orthoCompl q)

theorem OrthoIso.map_orthoAdd {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (θ : OrthoIso A B) (p q : PartialIsometryGroupoid.Projection A) (hpq : ortho p q) :
    θ (orthoAdd p q hpq) = orthoAdd (θ p) (θ q) ((θ.map_ortho_iff p q).mp hpq) := by
  have hLUB := orthoAdd_isLUB p q hpq
  have hLUB' : IsLUB {θ p, θ q} (θ (orthoAdd p q hpq)) := by
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases hr with hr1 | hr2
      · rw [hr1]; exact (θ.map_le_iff _ _).mp (hLUB.1 (Set.mem_insert p {q}))
      · rw [Set.mem_singleton_iff.mp hr2]
        exact (θ.map_le_iff _ _).mp (hLUB.1 (Set.mem_insert_of_mem p rfl))
    · intro r hr
      have hsub : θ.symm r ∈ upperBounds {p, q} := by
        intro s hs
        rw [θ.map_le_iff s (θ.symm r)]
        change θ s ≤ θ (θ.toEquiv.symm r)
        rw [θ.toEquiv.apply_symm_apply]
        rcases hs with hs1 | hs2
        · rw [hs1]; exact hr (Set.mem_insert (θ p) {θ q})
        · rw [Set.mem_singleton_iff.mp hs2]; exact hr (Set.mem_insert_of_mem (θ p) rfl)
      have hle := hLUB.2 hsub
      rw [θ.map_le_iff] at hle
      change θ (orthoAdd p q hpq) ≤ θ (θ.toEquiv.symm r) at hle
      rwa [θ.toEquiv.apply_symm_apply] at hle
  exact hLUB'.unique (orthoAdd_isLUB (θ p) (θ q) ((θ.map_ortho_iff p q).mp hpq))

private lemma jordanDouble_eq_zero_iff_mul_eq_zero_of_starProj
    {R A : Type*} [CommRing R] [Ring A] [StarRing A] [Module R A] [Invertible (2 : R)]
    {p q : PartialIsometryGroupoid.Projection A} :
    (p : A) * (q : A) + (q : A) * (p : A) = 0 ↔ (p : A) * (q : A) = 0 := by
  constructor
  · intro h
    have hqp : (q : A) * (p : A) = -((p : A) * (q : A)) := eq_neg_of_add_eq_zero_right h
    have hpqp : (p : A) * (q : A) * (p : A) = -((p : A) * (q : A)) := by
      calc
        (p : A) * (q : A) * (p : A) = (p : A) * ((q : A) * (p : A)) := mul_assoc _ _ _
        _ = (p : A) * (-((p : A) * (q : A))) := by rw [hqp]
        _ = -(((p : A) * (p : A)) * (q : A)) := by noncomm_ring
        _ = -((p : A) * (q : A)) := by rw [p.2.isIdempotentElem.eq]
    have hpqp2 : (p : A) * (q : A) * (p : A) = (p : A) * (q : A) := by
      calc
        (p : A) * (q : A) * (p : A) = -((q : A) * (p : A)) * (p : A) := by
          rw [hqp, neg_neg]
        _ = -((q : A) * ((p : A) * (p : A))) := by noncomm_ring
        _ = -((q : A) * (p : A)) := by rw [p.2.isIdempotentElem.eq]
        _ = (p : A) * (q : A) := by rw [hqp, neg_neg]
    have hneg : (p : A) * (q : A) = -((p : A) * (q : A)) := hpqp2.symm.trans hpqp
    have h2 : (2 : R) • ((p : A) * (q : A)) = 0 := by
      rw [two_smul]
      calc
        (p : A) * (q : A) + (p : A) * (q : A) = (p : A) * (q : A) + (-((p : A) * (q : A))) := by
          conv_rhs => rw [← hneg]
        _ = 0 := add_neg_cancel _
    calc
      (p : A) * (q : A) = ⅟(2 : R) • ((2 : R) • ((p : A) * (q : A))) := by
        rw [smul_smul, invOf_mul_self, one_smul]
      _ = 0 := by rw [h2, smul_zero]
  · intro hpq
    have hqp : (q : A) * (p : A) = 0 := ortho_symm hpq
    rw [hpq, hqp, zero_add]

/-- Every `JordanStarIso` induces an `OrthoIso` on projection posets (whenever `Invertible (2 : R)`). -/
def JordanStarIso.toOrthoIso {R A B : Type*} [CommRing R]
    [Ring A] [StarRing A] [Module R A]
    [Ring B] [StarRing B] [Module R B]
    [Invertible (2 : R)]
    (Φ : JordanStarIso R A B) : OrthoIso A B :=
  ⟨{ toFun := fun p => ⟨Φ p, Φ.toJordanStarHom.map_isStarProjection p.2⟩
     invFun := fun q => ⟨Φ.symm q, Φ.symm.toJordanStarHom.map_isStarProjection q.2⟩
     left_inv := fun p => Subtype.ext (Φ.toLinearEquiv.left_inv p.1)
     right_inv := fun q => Subtype.ext (Φ.toLinearEquiv.right_inv q.1) },
    fun p q => by
      change (p : A) * (q : A) = 0 ↔ Φ (p : A) * Φ (q : A) = 0
      rw [← jordanDouble_eq_zero_iff_mul_eq_zero_of_starProj (R := R) (p := p) (q := q),
        ← jordanDouble_eq_zero_iff_mul_eq_zero_of_starProj (R := R)
          (p := ⟨Φ (p : A), Φ.toJordanStarHom.map_isStarProjection p.2⟩)
          (q := ⟨Φ (q : A), Φ.toJordanStarHom.map_isStarProjection q.2⟩)]
      have hD : Φ.toLinearEquiv ((p : A) * (q : A) + (q : A) * (p : A)) =
          Φ.toLinearEquiv (p : A) * Φ.toLinearEquiv (q : A) +
            Φ.toLinearEquiv (q : A) * Φ.toLinearEquiv (p : A) :=
        Φ.toJordanStarHom.map_jordanDouble (p : A) (q : A)
      change (p : A) * (q : A) + (q : A) * (p : A) = 0 ↔
        Φ.toLinearEquiv (p : A) * Φ.toLinearEquiv (q : A) +
          Φ.toLinearEquiv (q : A) * Φ.toLinearEquiv (p : A) = 0
      rw [← hD]
      exact ⟨fun h => by rw [h, map_zero], fun h => Φ.toLinearEquiv.injective (by simpa using h)⟩⟩

/-- Central projection predicate in a star ring. -/
def IsCentralProjection {M : Type*} [Ring M] [StarRing M] (z : M) : Prop :=
  IsStarProjection z ∧ ∀ x : M, z * x = x * z

/-- Abelian projection predicate: `e` is a star projection such that `e M e` is commutative. -/
def IsAbelianProjection (M : Type*) [Ring M] [StarRing M] (e : M) : Prop :=
  IsStarProjection e ∧ ∀ x y : M, (e * x * e) * (e * y * e) = (e * y * e) * (e * x * e)

/-- A nonzero central projection `z` splits as a Type `I₂` direct summand if it decomposes as a sum
of two orthogonal Murray–von Neumann equivalent abelian projections. -/
def IsTypeI2SummandProjection {M : Type*} [Ring M] [StarRing M] (z : M) : Prop :=
  z ≠ 0 ∧ IsCentralProjection z ∧
    ∃ e₁ e₂ : M,
      IsAbelianProjection M e₁ ∧ IsAbelianProjection M e₂ ∧
      e₁ * e₂ = 0 ∧ e₁ + e₂ = z ∧
      InfoGeometry.OperatorAlgebra.MurrayVonNeumannEquivalent e₁ e₂

/-- Explicit Dye hypothesis: `M` admits no nonzero Type `I₂` central summand. -/
def NoTypeI2Summand (M : Type*) [Ring M] [StarRing M] : Prop :=
  ∀ z : M, ¬ IsTypeI2SummandProjection z

/-- `M₂(ℂ)` fails `NoTypeI2Summand`: `z = 1` splits into `E₀₀ + E₁₁` intertwined by `E₁₀`. -/
theorem not_noTypeI2Summand_M2 : ¬ NoTypeI2Summand (Matrix (Fin 2) (Fin 2) ℂ) := by
  intro hno
  apply hno (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let e1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let e2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  refine ⟨one_ne_zero, ⟨IsStarProjection.one _, fun x => by simp⟩, e1, e2, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e1, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e1]
    · intro x y
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e1, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e2, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [e2]
    · intro x y
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2]
  · refine ⟨m2E10, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [m2E10, e1, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [m2E10, e2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma central_projection_matrix_eq_one {n : ℕ} (hn : 0 < n)
    {z : Matrix (Fin n) (Fin n) ℂ} (hz0 : z ≠ 0) (hz : IsCentralProjection z) :
    z = 1 := by
  let i0 : Fin n := ⟨0, hn⟩
  have hdiag : ∀ i j : Fin n, z i j = if i = j then z i0 i0 else 0 := by
    intro i j
    have hcomm := hz.2 (Matrix.single i0 i (1 : ℂ))
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i0 j) hcomm
    have hL : (z * Matrix.single i0 i (1 : ℂ)) i0 j = if i = j then z i0 i0 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i0]
      · by_cases hij' : i = j <;> simp [hij']
      · intro k _ hk
        simp [hk.symm]
      · simp
    have hR : (Matrix.single i0 i (1 : ℂ) * z) i0 j = z i j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [hk.symm]
      · simp
    rw [hL, hR] at hij
    exact hij.symm
  have hscalar : z = (z i0 i0) • 1 := by
    ext i j
    rw [hdiag i j]
    simp [Matrix.one_apply]
  have hidem : z * z = z := hz.1.isIdempotentElem.eq
  rw [hscalar] at hidem
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i0 i0) hidem
  simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hz00_ne : z i0 i0 ≠ 0 := by
    intro hzero
    apply hz0
    rw [hscalar, hzero, zero_smul]
  have hz00_one : z i0 i0 = 1 := by
    have hmul : z i0 i0 * (z i0 i0 - 1) = 0 := by linear_combination h00
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hz00_ne
    · exact sub_eq_zero.mp h
  rw [hscalar, hz00_one, one_smul]

private lemma single_mul_matrix_mul_single {n : ℕ} (e : Matrix (Fin n) (Fin n) ℂ)
    (i k l j : Fin n) :
    Matrix.single i k (1 : ℂ) * e * Matrix.single l j (1 : ℂ) = e k l • Matrix.single i j 1 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single l]
  · rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · by_cases ha : i = a <;> by_cases hb : j = b <;> simp [ha, hb, mul_comm]
    · intro x _ hx
      simp [hx.symm]
    · simp
  · intro y _ hy
    simp [hy.symm]
  · simp

private lemma entry_e_single_e {n : ℕ} (e : Matrix (Fin n) (Fin n) ℂ) (i j m r : Fin n) :
    (e * Matrix.single i j (1 : ℂ) * e) m r = e m i * e j r := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [hx.symm]
    · simp
  · intro y _ hy
    rw [Matrix.mul_apply]
    have hz : (∑ x : Fin n, e m x * Matrix.single i j (1 : ℂ) x y) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [hy.symm]
    rw [hz, zero_mul]
  · simp

private lemma abelian_projection_matrix_trace_cube {n : ℕ}
    {e : Matrix (Fin n) (Fin n) ℂ} (he : IsAbelianProjection (Matrix (Fin n) (Fin n) ℂ) e) :
    (Matrix.trace e) ^ 3 = Matrix.trace e := by
  have hcomm_entry : ∀ i j k l m r : Fin n,
      e k l * e m i * e j r = e j i * e m l * e k r := by
    intro i j k l m r
    have hxy := he.2 (Matrix.single i k 1) (Matrix.single l j 1)
    have hL_mat : (e * Matrix.single i k (1 : ℂ) * e) * (e * Matrix.single l j (1 : ℂ) * e) =
        e k l • (e * Matrix.single i j (1 : ℂ) * e) := by
      calc
        (e * Matrix.single i k 1 * e) * (e * Matrix.single l j 1 * e)
            = e * Matrix.single i k 1 * (e * e) * Matrix.single l j 1 * e := by
                simp only [Matrix.mul_assoc]
        _ = e * (Matrix.single i k 1 * e * Matrix.single l j 1) * e := by
                rw [he.1.isIdempotentElem.eq]
                simp only [Matrix.mul_assoc]
        _ = e * (e k l • Matrix.single i j 1) * e := by
                rw [single_mul_matrix_mul_single]
        _ = e k l • (e * Matrix.single i j 1 * e) := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
    have hR_mat : (e * Matrix.single l j (1 : ℂ) * e) * (e * Matrix.single i k (1 : ℂ) * e) =
        e j i • (e * Matrix.single l k (1 : ℂ) * e) := by
      calc
        (e * Matrix.single l j 1 * e) * (e * Matrix.single i k 1 * e)
            = e * Matrix.single l j 1 * (e * e) * Matrix.single i k 1 * e := by
                simp only [Matrix.mul_assoc]
        _ = e * (Matrix.single l j 1 * e * Matrix.single i k 1) * e := by
                rw [he.1.isIdempotentElem.eq]
                simp only [Matrix.mul_assoc]
        _ = e * (e j i • Matrix.single l k 1) * e := by
                rw [single_mul_matrix_mul_single]
        _ = e j i • (e * Matrix.single l k 1 * e) := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
    have hmr := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M m r)
      (hL_mat.symm.trans (hxy.trans hR_mat))
    simp only [Matrix.smul_apply, smul_eq_mul, entry_e_single_e] at hmr
    simpa [mul_assoc] using hmr
  have hidem3 : e * e * e = e := by
    rw [he.1.isIdempotentElem.eq, he.1.isIdempotentElem.eq]
  calc
    (Matrix.trace e) ^ 3
        = ((∑ k : Fin n, e k k) * (∑ m : Fin n, e m m)) * (∑ j : Fin n, e j j) := by
            simp only [Matrix.trace, Matrix.diag_apply, pow_three, ← mul_assoc]
    _ = (∑ k : Fin n, ∑ m : Fin n, e k k * e m m) * (∑ j : Fin n, e j j) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    _ = ∑ k : Fin n, ∑ m : Fin n, ∑ j : Fin n, e k k * e m m * e j j := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
    _ = ∑ k : Fin n, ∑ m : Fin n, ∑ j : Fin n, e j m * e m k * e k j := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun j _ => ?_
            exact hcomm_entry m j k k m j
    _ = ∑ j : Fin n, ∑ m : Fin n, ∑ k : Fin n, e j m * e m k * e k j := by
            rw [Finset.sum_comm]
            conv_lhs => enter [2, m]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
    _ = ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n, e j m * e m k * e k j := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j : Fin n, (e * e * e) j j := by
            simp only [Matrix.mul_apply, Finset.sum_mul]
    _ = Matrix.trace (e * e * e) := rfl
    _ = Matrix.trace e := by rw [hidem3]

private lemma abelian_projection_matrix_trace_re_le_one {n : ℕ}
    {e : Matrix (Fin n) (Fin n) ℂ} (he : IsAbelianProjection (Matrix (Fin n) (Fin n) ℂ) e) :
    (Matrix.trace e).re ≤ 1 := by
  have he_star_mul : e * star e = e := by
    rw [he.1.isSelfAdjoint.star_eq, he.1.isIdempotentElem.eq]
  have htr_real : Matrix.trace e = ((∑ i : Fin n, ∑ j : Fin n, Complex.normSq (e i j) : ℝ) : ℂ) := by
    conv_lhs => rw [← he_star_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => Complex.mul_conj (e i j)
  have hre_nonneg : 0 ≤ (Matrix.trace e).re := by
    rw [htr_real, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have him_zero : (Matrix.trace e).im = 0 := by
    rw [htr_real, Complex.ofReal_im]
  have hcube := abelian_projection_matrix_trace_cube he
  have hre_cube : ((Matrix.trace e).re) ^ 3 = (Matrix.trace e).re := by
    have htr_ofReal : Matrix.trace e = ((Matrix.trace e).re : ℂ) := by
      apply Complex.ext
      · simp
      · simp [him_zero]
    have h := congrArg Complex.re hcube
    rw [htr_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at h
    exact h
  have hfac : (Matrix.trace e).re * ((Matrix.trace e).re - 1) * ((Matrix.trace e).re + 1) = 0 := by
    linear_combination hre_cube
  rcases mul_eq_zero.mp hfac with h01 | hneg
  · rcases mul_eq_zero.mp h01 with h0 | h1
    · linarith
    · linarith
  · linarith

/-- Every matrix algebra `M_n(ℂ)` with `n ≥ 3` satisfies `NoTypeI2Summand`. -/
theorem noTypeI2Summand_matrix_ge_3 (n : ℕ) (hn : 3 ≤ n) :
    NoTypeI2Summand (Matrix (Fin n) (Fin n) ℂ) := by
  rintro z ⟨hz0, hzcent, e₁, e₂, he₁, he₂, _, hsum, _⟩
  have hz1 : z = 1 := central_projection_matrix_eq_one (by omega) hz0 hzcent
  rw [hz1] at hsum
  have htr : Matrix.trace e₁ + Matrix.trace e₂ = Matrix.trace (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Matrix.trace_add, hsum]
  have hre := congrArg Complex.re htr
  simp only [Complex.add_re, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re] at hre
  have h1 := abelian_projection_matrix_trace_re_le_one he₁
  have h2 := abelian_projection_matrix_trace_re_le_one he₂
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcontra : False := by linarith
  exact hcontra

/-! ### Section 7: Dye Reconstruction Package, Uniqueness & `M₂(ℂ)` Counterexample -/

private lemma isStarProjection_single_diag {n : ℕ} (i : Fin n) :
    IsStarProjection (Matrix.single i i (1 : ℂ)) := by
  constructor
  · ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases ha : i = a <;> by_cases hb : i = b <;>
        simp [Matrix.single_apply, ha, hb]
    · intro k _ hk; simp [hk.symm]
    · simp
  · ext a b
    simp [Matrix.single_apply, and_comm]

private lemma isStarProjection_pair_plus {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsStarProjection ((1 / 2 : ℂ) •
      (Matrix.single i i (1 : ℂ) + Matrix.single j j (1 : ℂ) +
        Matrix.single i j (1 : ℂ) + Matrix.single j i (1 : ℂ))) := by
  let p1 : Matrix (Fin n) (Fin n) ℂ := Matrix.single i i 1
  let p2 : Matrix (Fin n) (Fin n) ℂ := Matrix.single j j 1
  let pPlus : Matrix (Fin n) (Fin n) ℂ :=
    (1 / 2 : ℂ) • (p1 + p2 + Matrix.single i j 1 + Matrix.single j i 1)
  change IsStarProjection pPlus
  have hpentry : ∀ a b : Fin n, pPlus a b =
      if a = i then (if b = i then (1 / 2 : ℂ) else if b = j then (1 / 2 : ℂ) else 0)
      else if a = j then (if b = i then (1 / 2 : ℂ) else if b = j then (1 / 2 : ℂ) else 0)
      else 0 := by
    intro a b
    by_cases hai : a = i
    · by_cases hbi : b = i
      · simp [pPlus, p1, p2, *, Ne.symm hij]
      · by_cases hbj : b = j
        · simp [pPlus, p1, p2, *, Ne.symm hij]
        · simp [pPlus, p1, p2, *, Ne.symm hbi, Ne.symm hbj]
    · by_cases haj : a = j
      · by_cases hbi : b = i
        · simp [pPlus, p1, p2, *, Ne.symm hij]
        · by_cases hbj : b = j
          · simp [pPlus, p1, p2, *, Ne.symm hij]
          · simp [pPlus, p1, p2, *, Ne.symm hbi, Ne.symm hbj]
      · simp [pPlus, p1, p2, *, Ne.symm hai, Ne.symm haj]
  constructor
  · ext a b
    rw [Matrix.mul_apply]
    have hsum : ∀ x : Fin n, pPlus a x * pPlus x b =
        if x = i ∨ x = j then pPlus a x * pPlus x b else 0 := by
      intro x
      rw [hpentry x b]
      by_cases hx : x = i ∨ x = j
      · simp [hx]
      · rcases not_or.mp hx with ⟨hxi, hxj⟩
        simp [hxi, hxj]
    rw [Finset.sum_congr rfl (fun x _ => hsum x), Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hpair : (Finset.univ.filter (fun x : Fin n => x = i ∨ x = j)) = {i, j} := by
      ext x; simp
    rw [hpair, Finset.sum_pair hij]
    rw [hpentry a i, hpentry i b, hpentry a j, hpentry j b, hpentry a b]
    by_cases hai : a = i
    · by_cases hbi : b = i
      · simp [*]; norm_num
      · by_cases hbj : b = j
        · simp [*, Ne.symm hij]; norm_num
        · simp [*]
    · by_cases haj : a = j
      · by_cases hbi : b = i
        · simp [*]; norm_num
        · by_cases hbj : b = j
          · simp [*, Ne.symm hij]; norm_num
          · simp [*, Ne.symm hij]
      · simp [*]
  · ext a b
    simp only [Matrix.star_apply]
    rw [hpentry b a, hpentry a b]
    by_cases hai : a = i
    · by_cases hbi : b = i
      · simp [*]
      · by_cases hbj : b = j
        · simp [*]
        · simp [*]
    · by_cases haj : a = j
      · by_cases hbi : b = i
        · simp [*]
        · by_cases hbj : b = j
          · simp [*, Ne.symm hij]
          · simp [*, Ne.symm hij]
      · by_cases hbi : b = i
        · simp [*]
        · by_cases hbj : b = j
          · simp [*]
          · simp [*]

private lemma isStarProjection_pair_imag {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    IsStarProjection ((1 / 2 : ℂ) •
      (Matrix.single i i (1 : ℂ) + Matrix.single j j (1 : ℂ) +
        Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i (1 : ℂ))) := by
  let p1 : Matrix (Fin n) (Fin n) ℂ := Matrix.single i i 1
  let p2 : Matrix (Fin n) (Fin n) ℂ := Matrix.single j j 1
  let pImag : Matrix (Fin n) (Fin n) ℂ :=
    (1 / 2 : ℂ) • (p1 + p2 + Complex.I • Matrix.single i j 1 - Complex.I • Matrix.single j i 1)
  change IsStarProjection pImag
  have hpentry : ∀ a b : Fin n, pImag a b =
      if a = i then (if b = i then (1 / 2 : ℂ) else if b = j then (1 / 2 : ℂ) * Complex.I else 0)
      else if a = j then (if b = i then -(1 / 2 : ℂ) * Complex.I else if b = j then (1 / 2 : ℂ) else 0)
      else 0 := by
    intro a b
    by_cases hai : a = i
    · by_cases hbi : b = i
      · simp [pImag, p1, p2, *, Ne.symm hij]
      · by_cases hbj : b = j
        · simp [pImag, p1, p2, *, Ne.symm hij]
        · simp [pImag, p1, p2, *, Ne.symm hbi, Ne.symm hbj]
    · by_cases haj : a = j
      · by_cases hbi : b = i
        · simp [pImag, p1, p2, *, Ne.symm hij]
        · by_cases hbj : b = j
          · simp [pImag, p1, p2, *, Ne.symm hij]
          · simp [pImag, p1, p2, *, Ne.symm hbi, Ne.symm hbj]
      · simp [pImag, p1, p2, *, Ne.symm hai, Ne.symm haj]
  constructor
  · ext a b
    rw [Matrix.mul_apply]
    have hsum : ∀ x : Fin n, pImag a x * pImag x b =
        if x = i ∨ x = j then pImag a x * pImag x b else 0 := by
      intro x
      rw [hpentry x b]
      by_cases hx : x = i ∨ x = j
      · simp [hx]
      · rcases not_or.mp hx with ⟨hxi, hxj⟩
        simp [hxi, hxj]
    rw [Finset.sum_congr rfl (fun x _ => hsum x), Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hpair : (Finset.univ.filter (fun x : Fin n => x = i ∨ x = j)) = {i, j} := by
      ext x; simp
    rw [hpair, Finset.sum_pair hij]
    rw [hpentry a i, hpentry i b, hpentry a j, hpentry j b, hpentry a b]
    by_cases hai : a = i
    · by_cases hbi : b = i
      · simp [*, Ne.symm hij]; ring_nf; simp [Complex.I_sq]; norm_num
      · by_cases hbj : b = j
        · simp [*, Ne.symm hij]; ring
        · simp [*]
    · by_cases haj : a = j
      · by_cases hbi : b = i
        · simp [*, Ne.symm hij]; ring
        · by_cases hbj : b = j
          · simp [*, Ne.symm hij]; ring_nf; simp [Complex.I_sq]; norm_num
          · simp [*, Ne.symm hij]
      · simp [*]
  · ext a b
    simp only [Matrix.star_apply]
    rw [hpentry b a, hpentry a b]
    by_cases hai : a = i
    · by_cases hbi : b = i
      · simp [*]
      · by_cases hbj : b = j
        · simp [*, Ne.symm hij]
        · simp [*]
    · by_cases haj : a = j
      · by_cases hbi : b = i
        · simp [*, Ne.symm hij]
        · by_cases hbj : b = j
          · simp [*, Ne.symm hij]
          · simp [*, Ne.symm hij]
      · by_cases hbi : b = i
        · simp [*]
        · by_cases hbj : b = j
          · simp [*]
          · simp [*]

private lemma matrix_single_mem_complex_span {n : ℕ} (i j : Fin n) :
    Matrix.single i j (1 : ℂ) ∈
      Submodule.span ℂ { P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P } := by
  by_cases hij : i = j
  · subst hij
    exact Submodule.subset_span (isStarProjection_single_diag i)
  · let p1 : Matrix (Fin n) (Fin n) ℂ := Matrix.single i i 1
    let p2 : Matrix (Fin n) (Fin n) ℂ := Matrix.single j j 1
    let pPlus : Matrix (Fin n) (Fin n) ℂ :=
      (1 / 2 : ℂ) • (p1 + p2 + Matrix.single i j 1 + Matrix.single j i 1)
    let pImag : Matrix (Fin n) (Fin n) ℂ :=
      (1 / 2 : ℂ) • (p1 + p2 + Complex.I • Matrix.single i j 1 - Complex.I • Matrix.single j i 1)
    have hsp1 : p1 ∈ Submodule.span ℂ { P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P } :=
      Submodule.subset_span (isStarProjection_single_diag i)
    have hsp2 : p2 ∈ Submodule.span ℂ { P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P } :=
      Submodule.subset_span (isStarProjection_single_diag j)
    have hspPlus : pPlus ∈ Submodule.span ℂ { P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P } :=
      Submodule.subset_span (isStarProjection_pair_plus hij)
    have hspImag : pImag ∈ Submodule.span ℂ { P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P } :=
      Submodule.subset_span (isStarProjection_pair_imag hij)
    have hcomb : Matrix.single i j (1 : ℂ) =
        pPlus - (1 / 2 : ℂ) • p1 - (1 / 2 : ℂ) • p2 +
          (-Complex.I) • (pImag - (1 / 2 : ℂ) • p1 - (1 / 2 : ℂ) • p2) := by
      ext a b
      by_cases hai : a = i
      · by_cases hbi : b = i
        · simp [pPlus, pImag, p1, p2, *, Ne.symm hij]
        · by_cases hbj : b = j
          · simp [pPlus, pImag, p1, p2, *, Ne.symm hij]
            ring_nf; simp [Complex.I_sq]; norm_num
          · simp [pPlus, pImag, p1, p2, *, Ne.symm hbi, Ne.symm hbj]
      · by_cases haj : a = j
        · by_cases hbi : b = i
          · simp [pPlus, pImag, p1, p2, *, Ne.symm hij]
            ring_nf; simp [Complex.I_sq]
          · by_cases hbj : b = j
            · simp [pPlus, pImag, p1, p2, *]
            · simp [pPlus, pImag, p1, p2, *, Ne.symm hbi, Ne.symm hbj]
        · simp [pPlus, pImag, p1, p2, *, Ne.symm hai, Ne.symm haj]
    rw [hcomb]
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ hspPlus
      (Submodule.smul_mem _ _ hsp1)) (Submodule.smul_mem _ _ hsp2)) ?_
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ hspImag
      (Submodule.smul_mem _ _ hsp1)) (Submodule.smul_mem _ _ hsp2))

/-- Star projections `ℂ`-linearly span `M_n(ℂ)`. -/
theorem matrix_complex_span_projections (n : ℕ) :
    Submodule.span ℂ { P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P } = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hA : A = ∑ i : Fin n, ∑ j : Fin n, A i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hi]
    · simp
  rw [hA]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (matrix_single_mem_complex_span i j)

/-- Self-adjoint matrices in `M_n(ℂ)` lie in the `ℝ`-linear span of star projections. -/
theorem matrix_selfAdjoint_span_projections (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A ∈ selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) :
    A ∈ Submodule.span ℝ { P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P } := by
  have hstar : star A = A := hA
  let S := Submodule.span ℝ { P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P }
  have hdiag : ∀ i : Fin n, Matrix.single i i (1 : ℂ) ∈ S :=
    fun i => Submodule.subset_span (isStarProjection_single_diag i)
  have hoff : ∀ i j : Fin n, i ≠ j →
      (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) ∈ S ∧
      (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1) ∈ S := by
    intro i j hij
    let p1 : Matrix (Fin n) (Fin n) ℂ := Matrix.single i i 1
    let p2 : Matrix (Fin n) (Fin n) ℂ := Matrix.single j j 1
    let pPlus : Matrix (Fin n) (Fin n) ℂ :=
      (1 / 2 : ℂ) • (p1 + p2 + Matrix.single i j 1 + Matrix.single j i 1)
    let pImag : Matrix (Fin n) (Fin n) ℂ :=
      (1 / 2 : ℂ) • (p1 + p2 + Complex.I • Matrix.single i j 1 - Complex.I • Matrix.single j i 1)
    have hpPlus : pPlus ∈ S := Submodule.subset_span (isStarProjection_pair_plus hij)
    have hpImag : pImag ∈ S := Submodule.subset_span (isStarProjection_pair_imag hij)
    have hc1 : Matrix.single i j (1 : ℂ) + Matrix.single j i 1 =
        (2 : ℝ) • pPlus - p1 - p2 := by
      ext a b
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        (simp [pPlus, p1, p2, Matrix.single_apply, hij, Ne.symm hij, hai, haj, hbi, hbj,
          Complex.real_smul]; try ring)
    have hc2 : Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1 =
        (2 : ℝ) • pImag - p1 - p2 := by
      ext a b
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        (simp [pImag, p1, p2, Matrix.single_apply, hij, Ne.symm hij, hai, haj, hbi, hbj,
          Complex.real_smul]; try ring)
    rw [hc1, hc2]
    exact ⟨Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hpPlus) (hdiag i)) (hdiag j),
      Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hpImag) (hdiag i)) (hdiag j)⟩
  have hdecomp : A =
      (∑ i : Fin n, (A i i).re • Matrix.single i i (1 : ℂ)) +
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
        if h : i = j then 0 else
          (A i j).re • (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) +
          (A i j).im • (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1) := by
    ext a b
    have hba : A b a = star (A a b) := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M b a) hstar
      simpa [Matrix.star_apply] using h.symm
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul]
    by_cases hab : a = b
    · subst hab
      have him : (A a a).im = 0 := by
        have h := congrArg Complex.im (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M a a) hstar)
        simp only [Matrix.star_apply, Complex.star_def, Complex.conj_im] at h
        linarith
      have h1 : (∑ i : Fin n, (A i i).re * Matrix.single i i (1 : ℂ) a a) = A a a := by
        rw [Finset.sum_eq_single a]
        · apply Complex.ext <;> simp [him]
        · intro i _ hi; simp [hi]
        · simp
      have h2 : (∑ i : Fin n, ∑ j : Fin n,
          (if h : i = j then (0 : Matrix (Fin n) (Fin n) ℂ) else
            (A i j).re • (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) +
            (A i j).im • (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1)) a a) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · simp
        · by_cases ha : i = a <;> by_cases hb : j = a
          · exact absurd (ha.trans hb.symm) hij
          · simp [*]
          · simp [*]
          · simp [*]
      rw [h1, h2, mul_zero, add_zero]
    · have h1 : (∑ i : Fin n, (A i i).re * Matrix.single i i (1 : ℂ) a b) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases ha : i = a <;> simp [ha, hab]
      have h2 : (∑ i : Fin n, ∑ j : Fin n,
          (if h : i = j then (0 : Matrix (Fin n) (Fin n) ℂ) else
            (A i j).re • (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) +
            (A i j).im • (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1)) a b) =
          2 * A a b := by
        have hinner : ∀ i : Fin n, (∑ j : Fin n,
            (if h : i = j then (0 : Matrix (Fin n) (Fin n) ℂ) else
              (A i j).re • (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) +
              (A i j).im • (Complex.I • Matrix.single i j (1 : ℂ) - Complex.I • Matrix.single j i 1)) a b) =
            if i = a then A a b else if i = b then star (A b a) else 0 := by
          intro i
          by_cases hia : i = a
          · simp only [hia, ↓reduceIte]
            rw [Finset.sum_eq_single b]
            · apply Complex.ext <;> simp [*]
            · intro j _ hjb
              split_ifs with hj
              · simp
              · simp [*]
            · simp
          · by_cases hib : i = b
            · simp only [hib, ↓reduceIte]
              rw [Finset.sum_eq_single a]
              · apply Complex.ext <;> simp [*, Ne.symm hab]
              · intro j _ hja
                split_ifs with hj
                · simp
                · simp [*, Ne.symm hab]
              · simp
            · simp only [hia, hib, ↓reduceIte]
              refine Finset.sum_eq_zero fun j _ => ?_
              split_ifs with hj
              · simp
              · simp [*]
        have hite : ∀ i : Fin n,
            (if i = a then A a b else if i = b then star (A b a) else 0) =
              (if i = a then A a b else 0) + (if i = b then star (A b a) else 0) := by
          intro i
          by_cases hia : i = a <;> by_cases hib : i = b
          · exact absurd (hia.symm.trans hib) hab
          · simp [hia, hab]
          · simp [hib, Ne.symm hab]
          · simp [hia, hib]
        rw [Finset.sum_congr rfl (fun i _ => hinner i), Finset.sum_congr rfl (fun i _ => hite i),
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp [hba]
        ring
      rw [h1, h2, zero_add]
      norm_num
      ring
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hdiag i)) ?_
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
  split_ifs with hij
  · exact Submodule.zero_mem _
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hoff i j hij).1)
      (Submodule.smul_mem _ _ (hoff i j hij).2)

/-- Uniqueness on the `selfAdjoint` subspace (hence for `ℝ`-linear Jordan `*`-homs on Hermitian
elements) when projections span `selfAdjoint M`. -/
theorem jordanStarHom_eqOn_selfAdjoint_of_eqOn_projections
    {M N : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N]
    (hspan : ∀ x ∈ selfAdjoint M,
      x ∈ Submodule.span ℝ { P : M | IsStarProjection P })
    (Φ Ψ : JordanStarHom ℝ M N)
    (heq : ∀ p : PartialIsometryGroupoid.Projection M, Φ (p : M) = Ψ (p : M))
    {x : M} (hx : x ∈ selfAdjoint M) :
    Φ x = Ψ x := by
  have hmem := hspan x hx
  have hle : Submodule.span ℝ { P : M | IsStarProjection P } ≤
      LinearMap.eqLocus Φ.toLinearMap Ψ.toLinearMap := by
    rw [Submodule.span_le]
    intro p hp
    exact heq ⟨p, hp⟩
  exact hle hmem

/-- Uniqueness on the entire complex algebra when projections `ℂ`-linearly span `M`. -/
theorem jordanStarHom_eq_of_eqOn_projections_complex
    {M N : Type*} [Ring M] [StarRing M] [Algebra ℂ M]
    [Ring N] [StarRing N] [Algebra ℂ N]
    (hspan : Submodule.span ℂ { P : M | IsStarProjection P } = ⊤)
    (Φ Ψ : JordanStarHom ℂ M N)
    (heq : ∀ p : PartialIsometryGroupoid.Projection M, Φ (p : M) = Ψ (p : M)) :
    Φ = Ψ := by
  ext x
  have hx : x ∈ Submodule.span ℂ { P : M | IsStarProjection P } := by
    rw [hspan]; trivial
  have hle : Submodule.span ℂ { P : M | IsStarProjection P } ≤
      LinearMap.eqLocus Φ.toLinearMap Ψ.toLinearMap := by
    rw [Submodule.span_le]
    intro p hp
    exact heq ⟨p, hp⟩
  exact hle hx

/-- Remark on `ℝ`-linearity vs `ℂ`-linearity: on `M_n(ℂ)`, both `id` and `conjTranspose` are
`ℝ`-linear `JordanStarIso`s restricting to the identity on `P(M_n(ℂ))`, yet differing on `i • 1`. -/
theorem conjTranspose_jordanStarIso_real_eq_id_on_projections (n : ℕ) [NeZero n] :
    ∃ Φ : JordanStarIso ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ),
      (∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin n) (Fin n) ℂ),
        Φ (p : Matrix (Fin n) (Fin n) ℂ) = (p : Matrix (Fin n) (Fin n) ℂ)) ∧
      Φ (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) ≠
        Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := Matrix.conjTranspose
      invFun := Matrix.conjTranspose
      left_inv := Matrix.conjTranspose_conjTranspose
      right_inv := Matrix.conjTranspose_conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => by simp [Matrix.conjTranspose_smul] }
  let Φ : JordanStarIso ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) :=
    ⟨e,
      ⟨⟨fun _ => rfl,
        fun A => Matrix.conjTranspose_mul A A⟩,
        Matrix.conjTranspose_one⟩⟩
  refine ⟨Φ, ?_, ?_⟩
  · intro p
    change Matrix.conjTranspose (p : Matrix (Fin n) (Fin n) ℂ) = (p : Matrix (Fin n) (Fin n) ℂ)
    rw [← Matrix.star_eq_conjTranspose]
    exact p.2.isSelfAdjoint.star_eq
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M 0 0) h
    simp [Φ, JordanStarIso.toLinearEquiv, e] at h00
    have him := congrArg Complex.im h00
    norm_num at him

/-- Predicate packaging Dye's reconstruction data as a subtype of `OrthoIso M N × JordanStarIso ℝ M N`
with explicit `NoTypeI2Summand` hypotheses on both `M` and `N`. -/
def IsDyeReconstructionExtension (M N : Type*) [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N]
    (pair : OrthoIso M N × JordanStarIso ℝ M N) : Prop :=
  NoTypeI2Summand M ∧
  NoTypeI2Summand N ∧
  ∀ p : PartialIsometryGroupoid.Projection M, (pair.2 (p : M) : N) = (pair.1 p : N)

/-- `Type`-valued Dye reconstruction package pairing an `OrthoIso M N` with an extending
`JordanStarIso ℝ M N` under explicit `NoTypeI2Summand` hypotheses. -/
def DyeReconstructionPackage (M N : Type*) [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N] :=
  { pair : OrthoIso M N × JordanStarIso ℝ M N // IsDyeReconstructionExtension M N pair }

def DyeReconstructionPackage.orthoIso {M N : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N]
    (pkg : DyeReconstructionPackage M N) : OrthoIso M N :=
  pkg.1.1

def DyeReconstructionPackage.jordanExtension {M N : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N]
    (pkg : DyeReconstructionPackage M N) : JordanStarIso ℝ M N :=
  pkg.1.2

theorem DyeReconstructionPackage.sourceNoTypeI2 {M N : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N]
    (pkg : DyeReconstructionPackage M N) : NoTypeI2Summand M :=
  pkg.2.1

theorem DyeReconstructionPackage.targetNoTypeI2 {M N : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N]
    (pkg : DyeReconstructionPackage M N) : NoTypeI2Summand N :=
  pkg.2.2.1

theorem DyeReconstructionPackage.extends_orthoIso {M N : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N]
    (pkg : DyeReconstructionPackage M N) (p : PartialIsometryGroupoid.Projection M) :
    (pkg.jordanExtension (p : M) : N) = (pkg.orthoIso p : N) :=
  pkg.2.2.2 p

/-- Construct a `DyeReconstructionPackage` from any `StarAlgEquiv ℝ M N` when `M` and `N`
have no Type `I₂` summand. -/
def DyeReconstructionPackage.ofStarAlgEquiv {M N : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N]
    (hM : NoTypeI2Summand M) (hN : NoTypeI2Summand N) (φ : M ≃⋆ₐ[ℝ] N) :
    DyeReconstructionPackage M N :=
  let jiso : JordanStarIso ℝ M N := jordanStarIso_of_starAlgEquiv φ
  ⟨(jiso.toOrthoIso, jiso), hM, hN, fun _ => rfl⟩

/-- Concrete non-associative `DyeReconstructionPackage` on `M_n(ℂ)` (`n ≥ 3`) realized by
matrix transpose. -/
def DyeReconstructionPackage.transposeOnMatrixGe3 (n : ℕ) (hn : 3 ≤ n) :
    DyeReconstructionPackage (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) :=
  let jiso := transposeJordanStarIsoReal (Fin n)
  ⟨(jiso.toOrthoIso, jiso),
    noTypeI2Summand_matrix_ge_3 n hn,
    noTypeI2Summand_matrix_ge_3 n hn,
    fun _ => rfl⟩

/-- Uniqueness on self-adjoint elements for any `DyeReconstructionPackage` whose source projections
`ℝ`-linearly span `selfAdjoint M`. -/
theorem dye_reconstruction_unique_on_selfAdjoint {M N : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N]
    (hspan : ∀ x ∈ selfAdjoint M, x ∈ Submodule.span ℝ { P : M | IsStarProjection P })
    (pkg : DyeReconstructionPackage M N) (Ψ : JordanStarHom ℝ M N)
    (heq : ∀ p : PartialIsometryGroupoid.Projection M, Ψ (p : M) = (pkg.orthoIso p : N))
    {x : M} (hx : x ∈ selfAdjoint M) :
    Ψ x = pkg.jordanExtension x :=
  jordanStarHom_eqOn_selfAdjoint_of_eqOn_projections hspan Ψ
    pkg.jordanExtension.toJordanStarHom
    (fun p => (heq p).trans (pkg.extends_orthoIso p).symm) hx

/-- Uniqueness on all of `M_n(ℂ)` for `ℂ`-linear Jordan `*`-homomorphism extensions of an `OrthoIso`. -/
theorem dye_reconstruction_unique_complex (n : ℕ)
    {N : Type*} [Ring N] [StarRing N] [Algebra ℂ N]
    (θ : OrthoIso (Matrix (Fin n) (Fin n) ℂ) N)
    (Φ Ψ : JordanStarHom ℂ (Matrix (Fin n) (Fin n) ℂ) N)
    (hΦ : ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin n) (Fin n) ℂ), Φ (p : _) = (θ p : N))
    (hΨ : ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin n) (Fin n) ℂ), Ψ (p : _) = (θ p : N)) :
    Φ = Ψ :=
  jordanStarHom_eq_of_eqOn_projections_complex (matrix_complex_span_projections n) Φ Ψ
    (fun p => (hΦ p).trans (hΨ p).symm)

/-! ### Mandatory `M₂(ℂ)` Counterexample: Failure of Dye Reconstruction with Type `I₂` Summand -/

private def m2PPlus : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) := m2RPlus

private def m2PMinus : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨(1 / 2 : ℂ) • !![1, -1; -1, 1], by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def m2R1 : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨(1 / 5 : ℂ) • !![1, 2; 2, 4], by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private def m2R3 : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨(1 / 5 : ℂ) • !![1, -2; -2, 4], by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        · simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private lemma m2_ortho_e00_iff (q : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) :
    ortho m2E00 q ↔ q = ⊥ ∨ q = m2E11 := by
  constructor
  · intro h
    have h00 : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
      simpa [m2E00, Matrix.mul_apply, Fin.sum_univ_two] using h0
    have h01 : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
      simpa [m2E00, Matrix.mul_apply, Fin.sum_univ_two] using h0
    have h10 : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      have hs := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) q.2.isSelfAdjoint.star_eq
      simp only [Matrix.star_apply] at hs
      rw [← hs, h01, star_zero]
    have h11 : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
      have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) q.2.isIdempotentElem.eq
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] using hi
    have hfac : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
        ((q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 - 1) = 0 := by
      linear_combination h11
    rcases mul_eq_zero.mp hfac with hq11 | hq11
    · left; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, hq11]
    · right; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [m2E11, h00, h01, h10, sub_eq_zero.mp hq11]
  · rintro (rfl | rfl)
    · exact ortho_zero_right m2E00
    · ext i j; fin_cases i <;> fin_cases j <;> simp [m2E00, m2E11, Matrix.mul_apply, Fin.sum_univ_two]

private lemma m2_ortho_e11_iff (q : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) :
    ortho m2E11 q ↔ q = ⊥ ∨ q = m2E00 := by
  constructor
  · intro h
    have h10 : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
      simpa [m2E11, Matrix.mul_apply, Fin.sum_univ_two] using h0
    have h11 : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
      simpa [m2E11, Matrix.mul_apply, Fin.sum_univ_two] using h0
    have h01 : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      have hs := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) q.2.isSelfAdjoint.star_eq
      simp only [Matrix.star_apply] at hs
      rw [← hs, h10, star_zero]
    have h00 : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) q.2.isIdempotentElem.eq
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] using hi
    have hfac : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        ((q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) = 0 := by
      linear_combination h00
    rcases mul_eq_zero.mp hfac with hq00 | hq00
    · left; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [hq00, h01, h10, h11]
    · right; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [m2E00, sub_eq_zero.mp hq00, h01, h10, h11]
  · rintro (rfl | rfl)
    · exact ortho_zero_right m2E11
    · ext i j; fin_cases i <;> fin_cases j <;> simp [m2E11, m2E00, Matrix.mul_apply, Fin.sum_univ_two]

private lemma m2_ortho_pPlus_iff (q : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) :
    ortho m2PPlus q ↔ q = ⊥ ∨ q = m2PMinus := by
  constructor
  · intro h
    have h00 : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (q : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
      simp only [m2PPlus, m2RPlus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.zero_apply] at h0
      linear_combination 2 * h0
    have h01 : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 + (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
      simp only [m2PPlus, m2RPlus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.zero_apply] at h0
      linear_combination 2 * h0
    have h10_eq : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -((q : Matrix (Fin 2) (Fin 2) ℂ) 0 0) :=
      eq_neg_of_add_eq_zero_right h00
    have h11_eq : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -((q : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :=
      eq_neg_of_add_eq_zero_right h01
    have hstar00 : star ((q : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) q.2.isSelfAdjoint.star_eq
    have hstar01 : star ((q : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = (q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) q.2.isSelfAdjoint.star_eq
    have h01_eq : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -((q : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
      rw [← hstar01, h10_eq, star_neg, hstar00]
    have h11_eq' : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      rw [h11_eq, h01_eq, neg_neg]
    have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) q.2.isIdempotentElem.eq
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01_eq, h10_eq] at hi
    have hfac : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        (2 * (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) = 0 := by
      linear_combination hi
    rcases mul_eq_zero.mp hfac with hq00 | hq00
    · left; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hq00, h01_eq, h10_eq, h11_eq']
    · right
      have hhalf : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 / 2 := by
        linear_combination (1 / 2 : ℂ) * hq00
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [m2PMinus, hhalf, h01_eq, h10_eq, h11_eq']
  · rintro (rfl | rfl)
    · exact ortho_zero_right m2PPlus
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [m2PPlus, m2RPlus, m2PMinus, Matrix.mul_apply, Fin.sum_univ_two]

private lemma m2_ortho_pMinus_iff (q : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) :
    ortho m2PMinus q ↔ q = ⊥ ∨ q = m2PPlus := by
  constructor
  · intro h
    have h00 : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - (q : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
      simp only [m2PMinus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.zero_apply] at h0
      linear_combination 2 * h0
    have h01 : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 - (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
      simp only [m2PMinus, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        smul_eq_mul, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.zero_apply] at h0
      linear_combination 2 * h0
    have h10_eq : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      (sub_eq_zero.mp h00).symm
    have h11_eq : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
      (sub_eq_zero.mp h01).symm
    have hstar00 : star ((q : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) q.2.isSelfAdjoint.star_eq
    have hstar01 : star ((q : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = (q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) q.2.isSelfAdjoint.star_eq
    have h01_eq : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      rw [← hstar01, h10_eq, hstar00]
    have h11_eq' : (q : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      rw [h11_eq, h01_eq]
    have hi := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) q.2.isIdempotentElem.eq
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01_eq, h10_eq] at hi
    have hfac : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        (2 * (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - 1) = 0 := by
      linear_combination hi
    rcases mul_eq_zero.mp hfac with hq00 | hq00
    · left; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hq00, h01_eq, h10_eq, h11_eq']
    · right
      have hhalf : (q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 / 2 := by
        linear_combination (1 / 2 : ℂ) * hq00
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [m2PPlus, m2RPlus, hhalf, h01_eq, h10_eq, h11_eq']
  · rintro (rfl | rfl)
    · exact ortho_zero_right m2PMinus
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [m2PPlus, m2RPlus, m2PMinus, Matrix.mul_apply, Fin.sum_univ_two]

private noncomputable def m2SwapFun
    (p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) :
    PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) := by
  classical
  exact if p = m2E00 then m2PPlus
    else if p = m2E11 then m2PMinus
    else if p = m2PPlus then m2E00
    else if p = m2PMinus then m2E11
    else p

private lemma m2_distinct_four :
    m2E00 ≠ m2E11 ∧ m2E00 ≠ m2PPlus ∧ m2E00 ≠ m2PMinus ∧
    m2E11 ≠ m2PPlus ∧ m2E11 ≠ m2PMinus ∧ m2PPlus ≠ m2PMinus := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
      (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [m2E00, m2E11] at c
  · have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
      (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [m2E00, m2PPlus, m2RPlus] at c
  · have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
      (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [m2E00, m2PMinus] at c
  · have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
      (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [m2E11, m2PPlus, m2RPlus] at c
  · have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
      (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [m2E11, m2PMinus] at c
  · have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
      (p : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
    simp [m2PPlus, m2RPlus, m2PMinus] at c; norm_num at c

private lemma m2SwapFun_e00 : m2SwapFun m2E00 = m2PPlus := by
  classical
  simp [m2SwapFun]

private lemma m2SwapFun_e11 : m2SwapFun m2E11 = m2PMinus := by
  classical
  obtain ⟨h01, _, _, _, _, _⟩ := m2_distinct_four
  simp [m2SwapFun, h01.symm]

private lemma m2SwapFun_pPlus : m2SwapFun m2PPlus = m2E00 := by
  classical
  obtain ⟨_, h0p, _, h1p, _, _⟩ := m2_distinct_four
  simp [m2SwapFun, h0p.symm, h1p.symm]

private lemma m2SwapFun_pMinus : m2SwapFun m2PMinus = m2E11 := by
  classical
  obtain ⟨_, _, h0m, _, h1m, hpm⟩ := m2_distinct_four
  simp [m2SwapFun, h0m.symm, h1m.symm, hpm.symm]

private lemma m2SwapFun_other {p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)}
    (hp0 : p ≠ m2E00) (hp1 : p ≠ m2E11) (hpp : p ≠ m2PPlus) (hpm : p ≠ m2PMinus) :
    m2SwapFun p = p := by
  classical
  simp [m2SwapFun, hp0, hp1, hpp, hpm]

private lemma m2SwapFun_bot :
    m2SwapFun (⊥ : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) = ⊥ := by
  apply m2SwapFun_other <;> intro h <;>
    have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
      (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (p : Matrix (Fin 2) (Fin 2) ℂ) 1 1) h <;>
    simp [m2E00, m2E11, m2PPlus, m2RPlus, m2PMinus] at c <;> norm_num at c

private lemma m2SwapFun_involutive : Function.Involutive m2SwapFun := by
  intro p
  by_cases hp0 : p = m2E00
  · subst hp0; rw [m2SwapFun_e00, m2SwapFun_pPlus]
  · by_cases hp1 : p = m2E11
    · subst hp1; rw [m2SwapFun_e11, m2SwapFun_pMinus]
    · by_cases hpp : p = m2PPlus
      · subst hpp; rw [m2SwapFun_pPlus, m2SwapFun_e00]
      · by_cases hpm' : p = m2PMinus
        · subst hpm'; rw [m2SwapFun_pMinus, m2SwapFun_e11]
        · rw [m2SwapFun_other hp0 hp1 hpp hpm', m2SwapFun_other hp0 hp1 hpp hpm']

private lemma m2SwapFun_eq_bot_iff {b : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)} :
    m2SwapFun b = ⊥ ↔ b = ⊥ := by
  nth_rw 1 [← m2SwapFun_bot]
  exact m2SwapFun_involutive.injective.eq_iff

private lemma m2SwapFun_eq_e00_iff {b : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)} :
    m2SwapFun b = m2E00 ↔ b = m2PPlus := by
  rw [← m2SwapFun_pPlus]
  exact m2SwapFun_involutive.injective.eq_iff

private lemma m2SwapFun_eq_e11_iff {b : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)} :
    m2SwapFun b = m2E11 ↔ b = m2PMinus := by
  rw [← m2SwapFun_pMinus]
  exact m2SwapFun_involutive.injective.eq_iff

private lemma m2SwapFun_eq_pPlus_iff {b : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)} :
    m2SwapFun b = m2PPlus ↔ b = m2E00 := by
  rw [← m2SwapFun_e00]
  exact m2SwapFun_involutive.injective.eq_iff

private lemma m2SwapFun_eq_pMinus_iff {b : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)} :
    m2SwapFun b = m2PMinus ↔ b = m2E11 := by
  rw [← m2SwapFun_e11]
  exact m2SwapFun_involutive.injective.eq_iff

private def m2SwapOrthoIso :
    OrthoIso (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨⟨m2SwapFun, m2SwapFun, m2SwapFun_involutive, m2SwapFun_involutive⟩, by
    intro p q
    change ortho p q ↔ ortho (m2SwapFun p) (m2SwapFun q)
    have check_pair : ∀ a b,
        (a = m2E00 ∨ a = m2E11 ∨ a = m2PPlus ∨ a = m2PMinus) →
        (ortho a b ↔ ortho (m2SwapFun a) (m2SwapFun b)) := by
      intro a b ha
      rcases ha with rfl | rfl | rfl | rfl
      · rw [m2SwapFun_e00, m2_ortho_e00_iff, m2_ortho_pPlus_iff,
          m2SwapFun_eq_bot_iff, m2SwapFun_eq_pMinus_iff]
      · rw [m2SwapFun_e11, m2_ortho_e11_iff, m2_ortho_pMinus_iff,
          m2SwapFun_eq_bot_iff, m2SwapFun_eq_pPlus_iff]
      · rw [m2SwapFun_pPlus, m2_ortho_pPlus_iff, m2_ortho_e00_iff,
          m2SwapFun_eq_bot_iff, m2SwapFun_eq_e11_iff]
      · rw [m2SwapFun_pMinus, m2_ortho_pMinus_iff, m2_ortho_e11_iff,
          m2SwapFun_eq_bot_iff, m2SwapFun_eq_e00_iff]
    by_cases hp : p = m2E00 ∨ p = m2E11 ∨ p = m2PPlus ∨ p = m2PMinus
    · exact check_pair p q hp
    · by_cases hq : q = m2E00 ∨ q = m2E11 ∨ q = m2PPlus ∨ q = m2PMinus
      · rw [ortho_comm p q, ortho_comm (m2SwapFun p) (m2SwapFun q)]
        exact check_pair q p hq
      · simp only [not_or] at hp hq
        rw [m2SwapFun_other hp.1 hp.2.1 hp.2.2.1 hp.2.2.2,
          m2SwapFun_other hq.1 hq.2.1 hq.2.2.1 hq.2.2.2]⟩

/-- Mandatory `M₂(ℂ)` counterexample: Dye's reconstruction theorem fails when a Type `I₂` summand is
present. There exists an orthoisomorphism `θ : OrthoIso M₂(ℂ) M₂(ℂ)` that extends to NO additive map
`M₂(ℂ) →+ M₂(ℂ)` (hence to NO `JordanStarHom ℝ` and NO `JordanStarHom ℂ`). -/
theorem m2_orthoisomorphism_nonJordan_counterexample :
    ∃ θ : OrthoIso (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ,
        ¬ ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ),
          Φ (p : Matrix (Fin 2) (Fin 2) ℂ) = (θ p : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ Φ : JordanStarHom ℝ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
        ¬ ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ),
          Φ (p : Matrix (Fin 2) (Fin 2) ℂ) = (θ p : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ Φ : JordanStarHom ℂ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
        ¬ ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ),
          Φ (p : Matrix (Fin 2) (Fin 2) ℂ) = (θ p : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hNoAdd : ∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ,
      ¬ ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ),
        Φ (p : Matrix (Fin 2) (Fin 2) ℂ) = (m2SwapOrthoIso p : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro Φ hΦ
    have h_id : (8 : ℕ) • (m2PPlus : Matrix (Fin 2) (Fin 2) ℂ) +
        (5 : ℕ) • (m2R3 : Matrix (Fin 2) (Fin 2) ℂ) =
        (4 : ℕ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (5 : ℕ) • (m2R1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.smul_apply]
      fin_cases i <;> fin_cases j <;>
        · simp [m2PPlus, m2RPlus, m2R1, m2R3]; norm_num
    have happ := congrArg Φ h_id
    rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul] at happ
    have hθ_top : (m2SwapOrthoIso (⊤ : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      congrArg Subtype.val m2SwapOrthoIso.map_top
    have hθ_r1 : (m2SwapOrthoIso m2R1 : Matrix (Fin 2) (Fin 2) ℂ) = (m2R1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hne0 : m2R1 ≠ m2E00 := fun h => by
        have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
          (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
        simp [m2R1, m2E00] at c
      have hne1 : m2R1 ≠ m2E11 := fun h => by
        have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
          (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
        simp [m2R1, m2E11] at c
      have hnep : m2R1 ≠ m2PPlus := fun h => by
        have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
          (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
        simp [m2R1, m2PPlus, m2RPlus] at c
      have hnem : m2R1 ≠ m2PMinus := fun h => by
        have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
          (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
        simp [m2R1, m2PMinus] at c
      exact congrArg Subtype.val (m2SwapFun_other hne0 hne1 hnep hnem)
    have hθ_r3 : (m2SwapOrthoIso m2R3 : Matrix (Fin 2) (Fin 2) ℂ) = (m2R3 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hne0 : m2R3 ≠ m2E00 := fun h => by
        have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
          (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
        simp [m2R3, m2E00] at c
      have hne1 : m2R3 ≠ m2E11 := fun h => by
        have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
          (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
        simp [m2R3, m2E11] at c
      have hnep : m2R3 ≠ m2PPlus := fun h => by
        have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
          (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
        simp [m2R3, m2PPlus, m2RPlus] at c
      have hnem : m2R3 ≠ m2PMinus := fun h => by
        have c := congrArg (fun p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) =>
          (p : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
        simp [m2R3, m2PMinus] at c
      exact congrArg Subtype.val (m2SwapFun_other hne0 hne1 hnep hnem)
    have hθ_pp : (m2SwapOrthoIso m2PPlus : Matrix (Fin 2) (Fin 2) ℂ) = (m2E00 : Matrix (Fin 2) (Fin 2) ℂ) :=
      congrArg Subtype.val m2SwapFun_pPlus
    have h1 := hΦ m2PPlus
    have h2 := hΦ m2R3
    have h3 : Φ (1 : Matrix (Fin 2) (Fin 2) ℂ) = (m2SwapOrthoIso ⊤ : Matrix (Fin 2) (Fin 2) ℂ) := hΦ ⊤
    have h4 := hΦ m2R1
    change Φ (m2PPlus : Matrix (Fin 2) (Fin 2) ℂ) = (m2SwapOrthoIso m2PPlus : Matrix (Fin 2) (Fin 2) ℂ) at h1
    change Φ (m2R3 : Matrix (Fin 2) (Fin 2) ℂ) = (m2SwapOrthoIso m2R3 : Matrix (Fin 2) (Fin 2) ℂ) at h2
    change Φ (m2R1 : Matrix (Fin 2) (Fin 2) ℂ) = (m2SwapOrthoIso m2R1 : Matrix (Fin 2) (Fin 2) ℂ) at h4
    rw [h1, h2, h3, h4, hθ_pp, hθ_r3, hθ_top, hθ_r1] at happ
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) happ
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.smul_apply] at h01
    simp [m2E00, m2R1, m2R3] at h01
    norm_num at h01
  refine ⟨m2SwapOrthoIso, hNoAdd, ?_, ?_⟩
  · intro Φ hΦ
    exact hNoAdd Φ.toLinearMap.toAddMonoidHom hΦ
  · intro Φ hΦ
    exact hNoAdd Φ.toLinearMap.toAddMonoidHom hΦ

end InfoGeometry.Categorical.ProjectionLatticeAndDye
