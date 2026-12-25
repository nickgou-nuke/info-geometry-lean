/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Singular.MoorePenrose

set_option autoImplicit false

/-!
# Goldstone–Thouless–Valatin–Drazin structure

This file proves the common linear-algebraic theorem on one carrier `V` and one
endomorphism `M`: a nonzero chain `M q = 0`, `M u = q` lies in the nilpotent
part of a fixed-index-two Drazin splitting, and the radical operator recovers
the same alternating-form pairing. The Fitting decomposition and the
multi-mode contamination results are proved from the canonical Drazin laws.

The hypotheses are explicit. This file does not construct an RHB/QRPA
stability operator, a broken group action on a Super-Grassmannian, or a
cotangent-bundle identification; those require separate maps from a physical
model into this algebraic carrier.
-/

namespace InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin

/-- If `A` commutes with `P`, then every natural power of `A` commutes with `P`.
This is the finite-polynomial step behind transporting a commuting projector
through polynomial functions of a generator. -/
theorem comm_pow_of_comm {R : Type*} [Ring R] (A P : R)
    (h : A * P = P * A) (n : ℕ) : A ^ n * P = P * A ^ n := by
  have hcomm : Commute A P := h
  exact (hcomm.pow_left n).eq

section Index2DrazinSplitting

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- A canonical Drazin inverse witness with index at most two, represented by the
native `InfoGeometry.Canonical.Drazin.IsDrazinInverse` predicate. This covers both
index-one zero modes and index-two Goldstone Jordan chains. -/
structure Index2Drazin (𝕜 : Type*) [CommRing 𝕜] (V : Type*) [AddCommGroup V] [Module 𝕜 V] where
  M : Module.End 𝕜 V
  MD : Module.End 𝕜 V
  drazin : InfoGeometry.Canonical.Drazin.IsDrazinInverse M MD 2

namespace Index2Drazin

/-- Construct the index-at-most-two package from the canonical Drazin predicate. -/
def ofIsDrazinInverse {M MD : Module.End 𝕜 V}
    (h : InfoGeometry.Canonical.Drazin.IsDrazinInverse M MD 2) : Index2Drazin 𝕜 V where
  M := M
  MD := MD
  drazin := h

variable (D : Index2Drazin 𝕜 V)

/-- The underlying canonical Drazin witness. -/
theorem toIsDrazinInverse :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse D.M D.MD 2 := D.drazin

/-- Any canonical index-2 Drazin inverse of `D.M` equals `D.MD`. -/
theorem drazin_inverse_unique {N : Module.End 𝕜 V}
    (hN : InfoGeometry.Canonical.Drazin.IsDrazinInverse D.M N 2) :
    N = D.MD :=
  InfoGeometry.Canonical.Drazin.IsDrazinInverse.unique hN D.drazin

/-- Uniqueness of the index-2 Drazin inverse across `Index2Drazin` packages. -/
theorem unique {D₁ D₂ : Index2Drazin 𝕜 V} (hM : D₁.M = D₂.M) : D₁.MD = D₂.MD := by
  have h1 : InfoGeometry.Canonical.Drazin.IsDrazinInverse D₂.M D₁.MD 2 := by
    simpa only [hM] using D₁.drazin
  exact InfoGeometry.Canonical.Drazin.IsDrazinInverse.unique h1 D₂.drazin

/-- Commutation, derived from the canonical Drazin witness. -/
lemma comm : D.M.comp D.MD = D.MD.comp D.M := by
  change D.M * D.MD = D.MD * D.M
  exact D.drazin.comm

/-- Reflexive law, derived from the canonical Drazin witness. -/
lemma reflexive : D.MD.comp (D.M.comp D.MD) = D.MD := by
  simpa only [Module.End.mul_eq_comp, LinearMap.comp_assoc] using D.drazin.idempotent

/-- Index-at-most-two nilpotency of the complementary Drazin projector. -/
lemma index2 : (D.M.comp D.M).comp (LinearMap.id - D.M.comp D.MD) = 0 := by
  have h := InfoGeometry.Canonical.Drazin.IsDrazinInverse.power_mul_complementaryProjection_eq_zero
    D.drazin
  simpa only [InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection,
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection, pow_two,
    Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.comp_assoc] using h


/-- Active core projector `P_core = M MD`. -/
def Pcore : V →ₗ[𝕜] V := D.M.comp D.MD

/-- Nilpotent/Goldstone radical projector `Q_rad = I - P_core`. -/
def Qrad : V →ₗ[𝕜] V := LinearMap.id - D.Pcore

/-- Uniqueness of the core projector `Pcore` from `M`. -/
theorem Pcore_eq_of_M_eq {D₁ D₂ : Index2Drazin 𝕜 V} (hM : D₁.M = D₂.M) :
    D₁.Pcore = D₂.Pcore := by
  simp only [Pcore, hM, unique hM]

/-- Uniqueness of the radical projector `Qrad` from `M`. -/
theorem Qrad_eq_of_M_eq {D₁ D₂ : Index2Drazin 𝕜 V} (hM : D₁.M = D₂.M) :
    D₁.Qrad = D₂.Qrad := by
  simp only [Qrad, Pcore_eq_of_M_eq hM]

/-- Active core operator `M_core = M P_core`. -/
def Mcore : V →ₗ[𝕜] V := D.M.comp D.Pcore

/-- Nilpotent radical operator `N_rad = M Q_rad` carrying the Thouless--Valatin Jordan chains. -/
def Nrad : V →ₗ[𝕜] V := D.M.comp D.Qrad

lemma Pcore_comp_M : D.Pcore.comp D.M = D.M.comp D.Pcore := by
  calc D.Pcore.comp D.M = (D.M.comp D.MD).comp D.M := rfl
    _ = D.M.comp (D.MD.comp D.M) := LinearMap.comp_assoc _ _ _
    _ = D.M.comp (D.M.comp D.MD) := by rw [← D.comm]
    _ = D.M.comp D.Pcore := rfl

lemma Pcore_comp_MD : D.Pcore.comp D.MD = D.MD := by
  calc D.Pcore.comp D.MD = (D.MD.comp D.M).comp D.MD := by rw [Pcore, D.comm]
    _ = D.MD.comp (D.M.comp D.MD) := LinearMap.comp_assoc _ _ _
    _ = D.MD := D.reflexive

lemma MD_comp_Pcore : D.MD.comp D.Pcore = D.MD := D.reflexive

lemma Pcore_idem : D.Pcore.comp D.Pcore = D.Pcore := by
  calc D.Pcore.comp D.Pcore = D.M.comp (D.MD.comp D.Pcore) := LinearMap.comp_assoc _ _ _
    _ = D.M.comp D.MD := by rw [D.MD_comp_Pcore]
    _ = D.Pcore := rfl

lemma Pcore_add_Qrad : D.Pcore + D.Qrad = LinearMap.id := by
  dsimp [Qrad]
  rw [add_comm, sub_add_cancel]

lemma Pcore_comp_Qrad : D.Pcore.comp D.Qrad = 0 := by
  dsimp [Qrad]
  rw [LinearMap.comp_sub, LinearMap.comp_id, D.Pcore_idem, sub_self]

lemma Qrad_comp_Pcore : D.Qrad.comp D.Pcore = 0 := by
  dsimp [Qrad]
  rw [LinearMap.sub_comp, LinearMap.id_comp, D.Pcore_idem, sub_self]

lemma Qrad_idem : D.Qrad.comp D.Qrad = D.Qrad := by
  calc D.Qrad.comp D.Qrad = D.Qrad.comp (LinearMap.id - D.Pcore) := rfl
    _ = D.Qrad.comp LinearMap.id - D.Qrad.comp D.Pcore := LinearMap.comp_sub _ _ _
    _ = D.Qrad := by rw [LinearMap.comp_id, D.Qrad_comp_Pcore, sub_zero]

lemma Qrad_comp_M : D.Qrad.comp D.M = D.M.comp D.Qrad := by
  dsimp [Qrad]
  rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp, LinearMap.comp_id, D.Pcore_comp_M]

lemma M_eq_Mcore_add_Nrad : D.M = D.Mcore + D.Nrad := by
  calc D.M = D.M.comp LinearMap.id := (LinearMap.comp_id _).symm
    _ = D.M.comp (D.Pcore + D.Qrad) := by rw [D.Pcore_add_Qrad]
    _ = D.Mcore + D.Nrad := LinearMap.comp_add _ _ _

lemma Mcore_comp_Nrad : D.Mcore.comp D.Nrad = 0 := by
  ext x
  change D.M (D.Pcore (D.M (D.Qrad x))) = 0
  have h1 : D.Pcore (D.M (D.Qrad x)) = D.M (D.Pcore (D.Qrad x)) :=
    congrArg (fun f => f (D.Qrad x)) D.Pcore_comp_M
  have h2 : D.Pcore (D.Qrad x) = 0 :=
    congrArg (fun f => f x) D.Pcore_comp_Qrad
  rw [h1, h2, map_zero, map_zero]

lemma Nrad_comp_Mcore : D.Nrad.comp D.Mcore = 0 := by
  ext x
  change D.M (D.Qrad (D.M (D.Pcore x))) = 0
  have h1 : D.Qrad (D.M (D.Pcore x)) = D.M (D.Qrad (D.Pcore x)) :=
    congrArg (fun f => f (D.Pcore x)) D.Qrad_comp_M
  have h2 : D.Qrad (D.Pcore x) = 0 :=
    congrArg (fun f => f x) D.Qrad_comp_Pcore
  rw [h1, h2, map_zero, map_zero]

/-- Exact index-2 nilpotency of the radical operator `N_rad = M Q_rad`. -/
theorem Nrad_sq_eq_zero : D.Nrad.comp D.Nrad = 0 := by
  ext x
  change D.M (D.Qrad (D.M (D.Qrad x))) = 0
  have h1 : D.Qrad (D.M (D.Qrad x)) = D.M (D.Qrad (D.Qrad x)) :=
    congrArg (fun f => f (D.Qrad x)) D.Qrad_comp_M
  have h2 : D.Qrad (D.Qrad x) = D.Qrad x :=
    congrArg (fun f => f x) D.Qrad_idem
  have h3 : D.M (D.M (D.Qrad x)) = 0 :=
    congrArg (fun f => f x) D.index2
  rw [h1, h2, h3]

/-- The full operator annihilates the range of its Drazin radical. -/
theorem M_comp_Nrad_eq_zero : D.M.comp D.Nrad = 0 := by
  ext x
  change D.M (D.Nrad x) = 0
  have hcore : D.Mcore (D.Nrad x) = 0 := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f x) D.Mcore_comp_Nrad
    simpa [LinearMap.comp_apply] using h
  have hrad : D.Nrad (D.Nrad x) = 0 := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f x) D.Nrad_sq_eq_zero
    simpa [LinearMap.comp_apply] using h
  rw [D.M_eq_Mcore_add_Nrad, LinearMap.add_apply, hcore, hrad, add_zero]

/-- An injective operator has zero Drazin radical.  Thus every nonzero
index-two radical forces a nontrivial kernel of the full operator. -/
theorem Nrad_eq_zero_of_injective (hM : Function.Injective D.M) : D.Nrad = 0 := by
  ext x
  apply hM
  have h := congrArg (fun f : V →ₗ[𝕜] V => f x) D.M_comp_Nrad_eq_zero
  simpa [LinearMap.comp_apply] using h

lemma Pcore_eq_M_sq_comp_MD_sq : D.Pcore = (D.M.comp D.M).comp (D.MD.comp D.MD) := by
  ext x
  change D.M (D.MD x) = D.M (D.M (D.MD (D.MD x)))
  have h1 : D.Pcore (D.MD x) = D.MD x := congrArg (fun f => f x) D.Pcore_comp_MD
  conv_lhs => rw [← h1]
  rfl

lemma Pcore_eq_MD_sq_comp_M_sq : D.Pcore = (D.MD.comp D.MD).comp (D.M.comp D.M) := by
  ext x
  have hcomm : D.M (D.MD x) = D.MD (D.M x) := congrArg (fun f => f x) D.comm
  have h1 : D.MD (D.Pcore (D.M x)) = D.MD (D.M x) := congrArg (fun f => f (D.M x)) D.MD_comp_Pcore
  have h2 : D.M (D.MD (D.M x)) = D.MD (D.M (D.M x)) := congrArg (fun f => f (D.M x)) D.comm
  change D.M (D.MD x) = D.MD (D.MD (D.M (D.M x)))
  rw [hcomm, ← h1]
  change D.MD (D.M (D.MD (D.M x))) = D.MD (D.MD (D.M (D.M x)))
  rw [h2]

lemma Pcore_apply_eq_zero_of_M_sq_eq_zero {x : V} (hx : D.M (D.M x) = 0) : D.Pcore x = 0 := by
  rw [D.Pcore_eq_MD_sq_comp_M_sq]
  simp [LinearMap.comp_apply, hx]

lemma Qrad_apply_eq_self_of_M_sq_eq_zero {x : V} (hx : D.M (D.M x) = 0) : D.Qrad x = x := by
  have h0 := D.Pcore_apply_eq_zero_of_M_sq_eq_zero hx
  simp [Qrad, h0]

lemma M_sq_apply_eq_zero_of_Qrad_eq_self {x : V} (hx : D.Qrad x = x) : D.M (D.M x) = 0 := by
  have h : D.M (D.M (D.Qrad x)) = 0 := by
    have hidx := congrArg (fun f => f x) D.index2
    simpa [LinearMap.comp_apply, Qrad, Pcore] using hidx
  rwa [hx] at h

/-- Exact generalized-kernel characterization of the Drazin radical. -/
theorem mem_ker_sq_iff_Qrad_eq_self (x : V) : D.M (D.M x) = 0 ↔ D.Qrad x = x :=
  ⟨D.Qrad_apply_eq_self_of_M_sq_eq_zero, D.M_sq_apply_eq_zero_of_Qrad_eq_self⟩

/-- Index-two Fitting decomposition supplied by the canonical Drazin witness:
    every vector is a sum of an `M²`-image and a vector killed by `M²`. -/
theorem indexTwo_fitting_decomposition (x : V) :
    ∃ y z : V, x = D.M (D.M y) + z ∧ D.M (D.M z) = 0 := by
  refine ⟨D.MD (D.MD x), D.Qrad x, ?_, ?_⟩
  · have hcore : D.Pcore x = D.M (D.M (D.MD (D.MD x))) := by
      have h := congrArg (fun f : V →ₗ[𝕜] V => f x) D.Pcore_eq_M_sq_comp_MD_sq
      simpa [LinearMap.comp_apply] using h
    calc
      x = D.Pcore x + D.Qrad x := by
        have h := congrArg (fun f : V →ₗ[𝕜] V => f x) D.Pcore_add_Qrad
        simpa [LinearMap.add_apply] using h.symm
      _ = D.M (D.M (D.MD (D.MD x))) + D.Qrad x := by rw [hcore]
  · have h := congrArg (fun f : V →ₗ[𝕜] V => f x) D.index2
    simpa [LinearMap.comp_apply, Qrad, Pcore] using h

/-- The radical projector kills every vector in the image of `M²`. -/
lemma Qrad_apply_M_sq_eq_zero (x : V) : D.Qrad (D.M (D.M x)) = 0 := by
  calc
    D.Qrad (D.M (D.M x)) = D.M (D.M (D.Qrad x)) := by
      calc
        D.Qrad (D.M (D.M x)) = D.M (D.Qrad (D.M x)) := by
          exact congrArg (fun f : V →ₗ[𝕜] V => f (D.M x)) D.Qrad_comp_M
        _ = D.M (D.M (D.Qrad x)) := by
          exact congrArg D.M
            (congrArg (fun f : V →ₗ[𝕜] V => f x) D.Qrad_comp_M)
    _ = 0 := by
      have h := congrArg (fun f : V →ₗ[𝕜] V => f x) D.index2
      simpa [LinearMap.comp_apply, Qrad, Pcore] using h

/-- The core projector fixes every vector in the image of `M²`. -/
lemma Pcore_apply_M_sq_eq_self (x : V) : D.Pcore (D.M (D.M x)) = D.M (D.M x) := by
  have h := congrArg (fun f : V →ₗ[𝕜] V => f (D.M (D.M x))) D.Pcore_add_Qrad
  have h' : D.Pcore (D.M (D.M x)) + D.Qrad (D.M (D.M x)) = D.M (D.M x) := by
    simpa [LinearMap.add_apply] using h
  rw [D.Qrad_apply_M_sq_eq_zero, add_zero] at h'
  exact h'

/-- The Fitting components are unique: if `x = M² y + z` with `M² z = 0`,
    then `M² y` is exactly the Drazin core component and `z` is exactly the
    Drazin radical component. -/
theorem indexTwo_fitting_components_unique (x y z : V)
    (hdecomp : x = D.M (D.M y) + z) (hz : D.M (D.M z) = 0) :
    D.Pcore x = D.M (D.M y) ∧ D.Qrad x = z := by
  have hQz : D.Qrad z = z := D.Qrad_apply_eq_self_of_M_sq_eq_zero hz
  have hPz : D.Pcore z = 0 := D.Pcore_apply_eq_zero_of_M_sq_eq_zero hz
  have hQM2 := D.Qrad_apply_M_sq_eq_zero y
  have hPM2 := D.Pcore_apply_M_sq_eq_self y
  constructor
  · calc
      D.Pcore x = D.Pcore (D.M (D.M y) + z) := congrArg D.Pcore hdecomp
      _ = D.Pcore (D.M (D.M y)) + D.Pcore z := map_add _ _ _
      _ = D.M (D.M y) := by rw [hPM2, hPz, add_zero]
  · calc
      D.Qrad x = D.Qrad (D.M (D.M y) + z) := congrArg D.Qrad hdecomp
      _ = D.Qrad (D.M (D.M y)) + D.Qrad z := map_add _ _ _
      _ = z := by rw [hQM2, hQz, zero_add]

/-- The Drazin core is exactly the `M²`-range: its fixed vectors are precisely
the vectors of the form `M (M y)`. -/
theorem Pcore_eq_self_iff_mem_range_M_sq (x : V) :
    D.Pcore x = x ↔ ∃ y : V, D.M (D.M y) = x := by
  constructor
  · intro hx
    refine ⟨D.MD (D.MD x), ?_⟩
    have hcore : D.Pcore x = D.M (D.M (D.MD (D.MD x))) := by
      have h := congrArg (fun f : V →ₗ[𝕜] V => f x) D.Pcore_eq_M_sq_comp_MD_sq
      simpa [LinearMap.comp_apply] using h
    rw [hx] at hcore
    exact hcore.symm
  · rintro ⟨y, rfl⟩
    exact D.Pcore_apply_M_sq_eq_self y

/-- The core inverse `MD` is a two-sided inverse for `M` on the `M²`-range. -/
theorem M_MD_are_inverse_on_M_sq_range (x : V) :
    D.M (D.MD (D.M (D.M x))) = D.M (D.M x) ∧
    D.MD (D.M (D.M (D.M x))) = D.M (D.M x) := by
  have hcore : D.Pcore = D.MD.comp D.M := by
    change D.M.comp D.MD = D.MD.comp D.M
    exact D.comm
  constructor
  · change D.Pcore (D.M (D.M x)) = D.M (D.M x)
    exact D.Pcore_apply_M_sq_eq_self x
  · change (D.MD.comp D.M) (D.M (D.M x)) = D.M (D.M x)
    rw [← hcore]
    exact D.Pcore_apply_M_sq_eq_self x

/-- The Fitting core and generalized kernel have zero intersection. -/
theorem range_M_sq_ker_M_sq_intersection_eq_zero (x : V)
    (hrange : ∃ y : V, D.M (D.M y) = x)
    (hker : D.M (D.M x) = 0) : x = 0 := by
  have hQrange : D.Qrad x = 0 := by
    rcases hrange with ⟨y, rfl⟩
    exact D.Qrad_apply_M_sq_eq_zero y
  have hQker : D.Qrad x = x := D.Qrad_apply_eq_self_of_M_sq_eq_zero hker
  calc x = D.Qrad x := hQker.symm
    _ = 0 := hQrange

/-- Exact Fitting identification of the core range: `range (M²) = range Pcore`. -/
theorem range_M_sq_eq_range_Pcore :
    LinearMap.range (D.M.comp D.M) = LinearMap.range D.Pcore := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨D.M (D.M y), D.Pcore_apply_M_sq_eq_self y⟩
  · rintro ⟨y, rfl⟩
    refine ⟨D.MD (D.MD y), ?_⟩
    have h := congrArg (fun f : V →ₗ[𝕜] V => f y) D.Pcore_eq_M_sq_comp_MD_sq
    simpa [LinearMap.comp_apply] using h.symm

/-- Exact Fitting identification of the generalized kernel: `ker (M²) = range Qrad`. -/
theorem ker_M_sq_eq_range_Qrad :
    LinearMap.ker (D.M.comp D.M) = LinearMap.range D.Qrad := by
  ext x
  constructor
  · intro hx
    exact ⟨x, D.Qrad_apply_eq_self_of_M_sq_eq_zero hx⟩
  · rintro ⟨y, rfl⟩
    have h := congrArg (fun f : V →ₗ[𝕜] V => f y) D.index2
    simpa [LinearMap.comp_apply, Qrad, Pcore] using h

/-- `ker Pcore = range Qrad`. -/
theorem ker_Pcore_eq_range_Qrad :
    LinearMap.ker D.Pcore = LinearMap.range D.Qrad := by
  ext x
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    have h := congrArg (fun f : V →ₗ[𝕜] V => f x) D.Pcore_add_Qrad
    have hx0 : D.Pcore x = 0 := hx
    simpa [LinearMap.add_apply, hx0] using h
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f : V →ₗ[𝕜] V => f y) D.Pcore_comp_Qrad

/-- Exact Fitting direct-sum splitting `range (M²) ⊕ ker (M²) = V`. -/
theorem isCompl_range_M_sq_ker_M_sq :
    IsCompl (LinearMap.range (D.M.comp D.M)) (LinearMap.ker (D.M.comp D.M)) := by
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxrange hxker
    rcases hxrange with ⟨y, rfl⟩
    exact D.range_M_sq_ker_M_sq_intersection_eq_zero _ ⟨y, rfl⟩ hxker
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rcases D.indexTwo_fitting_decomposition x with ⟨y, z, rfl, hz⟩
    exact Submodule.add_mem_sup ⟨y, rfl⟩ hz

/-- Exact Fitting direct-sum splitting `range Pcore ⊕ range Qrad = V`. -/
theorem isCompl_range_Pcore_range_Qrad :
    IsCompl (LinearMap.range D.Pcore) (LinearMap.range D.Qrad) := by
  rw [← D.range_M_sq_eq_range_Pcore, ← D.ker_M_sq_eq_range_Qrad]
  exact D.isCompl_range_M_sq_ker_M_sq

/-- `M` leaves `range (M²)` invariant. -/
lemma M_mapsTo_range_M_sq :
    ∀ x ∈ LinearMap.range (D.M.comp D.M), D.M x ∈ LinearMap.range (D.M.comp D.M) := by
  rintro _ ⟨y, rfl⟩
  exact ⟨D.M y, rfl⟩

/-- `MD` leaves `range (M²)` invariant. -/
lemma MD_mapsTo_range_M_sq :
    ∀ x ∈ LinearMap.range (D.M.comp D.M), D.MD x ∈ LinearMap.range (D.M.comp D.M) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨D.MD y, ?_⟩
  have h1 : D.M (D.MD y) = D.MD (D.M y) := congrArg (fun f : V →ₗ[𝕜] V => f y) D.comm
  have h2 : D.M (D.MD (D.M y)) = D.MD (D.M (D.M y)) :=
    congrArg (fun f : V →ₗ[𝕜] V => f (D.M y)) D.comm
  change D.M (D.M (D.MD y)) = D.MD (D.M (D.M y))
  rw [h1, h2]

/-- `M` leaves `ker (M²)` invariant. -/
lemma M_mapsTo_ker_M_sq :
    ∀ x ∈ LinearMap.ker (D.M.comp D.M), D.M x ∈ LinearMap.ker (D.M.comp D.M) := by
  intro x hx
  change D.M (D.M (D.M x)) = 0
  have hx' : D.M (D.M x) = 0 := hx
  rw [hx', map_zero]

/-- `MD` vanishes identically on `ker (M²)`. -/
theorem MD_eq_zero_on_ker_M_sq :
    ∀ x ∈ LinearMap.ker (D.M.comp D.M), D.MD x = 0 := by
  intro x hx
  have hPx : D.Pcore x = 0 := D.Pcore_apply_eq_zero_of_M_sq_eq_zero hx
  have hMDP : D.MD (D.Pcore x) = D.MD x := congrArg (fun f : V →ₗ[𝕜] V => f x) D.MD_comp_Pcore
  rw [← hMDP, hPx, map_zero]

/-- `M (MD x) = x` for every `x ∈ range (M²)`. -/
theorem M_MD_on_range_M_sq :
    ∀ x ∈ LinearMap.range (D.M.comp D.M), D.M (D.MD x) = x := by
  rintro _ ⟨y, rfl⟩
  exact (D.M_MD_are_inverse_on_M_sq_range y).1

/-- `MD (M x) = x` for every `x ∈ range (M²)`. -/
theorem MD_M_on_range_M_sq :
    ∀ x ∈ LinearMap.range (D.M.comp D.M), D.MD (D.M x) = x := by
  rintro _ ⟨y, rfl⟩
  exact (D.M_MD_are_inverse_on_M_sq_range y).2

/-- Restriction of `M` to the Fitting core `range (M²)` as a linear equivalence,
    with inverse given by `MD`. -/
def coreLinearEquiv :
    LinearMap.range (D.M.comp D.M) ≃ₗ[𝕜] LinearMap.range (D.M.comp D.M) where
  toFun x := ⟨D.M x.1, D.M_mapsTo_range_M_sq x.1 x.2⟩
  map_add' x y := Subtype.ext (D.M.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (D.M.map_smul c x.1)
  invFun x := ⟨D.MD x.1, D.MD_mapsTo_range_M_sq x.1 x.2⟩
  left_inv x := Subtype.ext (D.MD_M_on_range_M_sq x.1 x.2)
  right_inv x := Subtype.ext (D.M_MD_on_range_M_sq x.1 x.2)

@[simp]
lemma coreLinearEquiv_coe_apply (x : LinearMap.range (D.M.comp D.M)) :
    (D.coreLinearEquiv x : V) = D.M x.1 := rfl

@[simp]
lemma coreLinearEquiv_symm_coe_apply (x : LinearMap.range (D.M.comp D.M)) :
    (D.coreLinearEquiv.symm x : V) = D.MD x.1 := rfl

/-- Restriction of `M` to the generalized kernel `ker (M²)`. -/
def radRestriction :
    LinearMap.ker (D.M.comp D.M) →ₗ[𝕜] LinearMap.ker (D.M.comp D.M) :=
  D.M.restrict D.M_mapsTo_ker_M_sq

/-- `M` restricted to `ker (M²)` has square zero. -/
theorem radRestriction_sq_eq_zero : D.radRestriction.comp D.radRestriction = 0 := by
  ext x
  exact x.2

end Index2Drazin

end Index2DrazinSplitting

namespace Index2Drazin

/-- Pointwise strict positivity of the imaginary quadratic form makes the
operator injective, so its index-at-most-two Drazin radical vanishes. This
statement uses a pointwise quadratic-form hypothesis; it does not assert a
transport from the C*-algebra order definition of `IsStrictPosIm`. -/
theorem Nrad_eq_zero_of_positive_imaginary_quadratic_form
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : Index2Drazin ℂ V)
    (hIm : ∀ x : V, x ≠ 0 → 0 < (inner ℂ x (D.M x)).im) :
    D.Nrad = 0 := by
  apply D.Nrad_eq_zero_of_injective
  intro x y hxy
  by_contra hne
  have hker : D.M (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hpositive := hIm (x - y) (sub_ne_zero.mpr hne)
  rw [hker] at hpositive
  simp at hpositive

end Index2Drazin

/-- Constructive zero witness for `Index2Drazin ℝ ℝ`. -/
def Index2Drazin.trivialReal : Index2Drazin ℝ ℝ where
  M := 0
  MD := 0
  drazin := InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk rfl (by simp) (by simp)

section SquareZeroFlow

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- The finite exponential polynomial `I + tN` for a square-zero linear map. -/
def squareZeroLinearFlow (N : Module.End 𝕜 V) (t : 𝕜) : Module.End 𝕜 V :=
  LinearMap.id + t • N

@[simp]
theorem squareZeroLinearFlow_apply (N : Module.End 𝕜 V) (t : 𝕜) (x : V) :
    squareZeroLinearFlow N t x = x + t • N x := by
  simp [squareZeroLinearFlow]

/-- The degree-one exponential polynomials form an additive one-parameter action
    whenever `N² = 0`. -/
theorem squareZeroLinearFlow_comp (N : Module.End 𝕜 V) (hN2 : N.comp N = 0)
    (t s : 𝕜) :
    (squareZeroLinearFlow N t).comp (squareZeroLinearFlow N s) =
      squareZeroLinearFlow N (t + s) := by
  ext x
  change (x + s • N x) + t • N (x + s • N x) = x + (t + s) • N x
  have hNx : N (N x) = 0 := by
    have h := congrArg (fun f : Module.End 𝕜 V => f x) hN2
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using h
  rw [map_add, map_smul, hNx, smul_zero, add_zero, add_smul]
  abel

/-- The inverse parameter gives the inverse of a square-zero flow. -/
theorem squareZeroLinearFlow_comp_neg (N : Module.End 𝕜 V) (hN2 : N.comp N = 0)
    (t : 𝕜) :
    (squareZeroLinearFlow N t).comp (squareZeroLinearFlow N (-t)) = LinearMap.id := by
  rw [squareZeroLinearFlow_comp N hN2, add_neg_cancel]
  simp [squareZeroLinearFlow]

/-- On a length-two Jordan chain, the square-zero flow is the coordinate shear
    `(a, b) ↦ (a + tb, b)`. -/
theorem squareZeroLinearFlow_chain (N : Module.End 𝕜 V) (q u : V)
    (hq : N q = 0) (hu : N u = q) (a b t : 𝕜) :
    squareZeroLinearFlow N t (a • q + b • u) = (a + t * b) • q + b • u := by
  have hNsum : N (a • q + b • u) = b • q := by
    simp [map_add, map_smul, hq, hu]
  rw [squareZeroLinearFlow_apply, hNsum, smul_smul]
  calc
    (a • q + b • u) + (t * b) • q = (a • q + (t * b) • q) + b • u := by abel
    _ = (a + t * b) • q + b • u := by rw [← add_smul]

end SquareZeroFlow

section SymplecticGoldstoneThoulessValatin

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Symplectic vector space equipped with an infinitesimally symplectic
    linear-response operator `M` admitting a canonical Drazin inverse of index
    at most two. -/
structure SymplecticIndex2Drazin (𝕜 : Type*) [CommRing 𝕜] (V : Type*) [AddCommGroup V] [Module 𝕜 V]
    extends Index2Drazin 𝕜 V where
  ω : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜
  ω_alt : ∀ x, ω x x = 0
  ω_nondegenerate : ∀ x, (∀ y, ω x y = 0) → x = 0
  ham : ∀ x y, ω (M x) y + ω x (M y) = 0

namespace SymplecticIndex2Drazin

variable (S : SymplecticIndex2Drazin 𝕜 V)

/-- Induced HFB/RHB stability Hessian `S(x, y) = ω(M x, y)`. -/
def stab (x y : V) : 𝕜 := S.ω (S.M x) y

lemma ω_skew (x y : V) : S.ω x y = -S.ω y x := by
  have h := S.ω_alt (x + y)
  simp only [map_add, LinearMap.add_apply, S.ω_alt x, S.ω_alt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

lemma ω_M_left (x y : V) : S.ω (S.M x) y = -S.ω x (S.M y) :=
  eq_neg_of_add_eq_zero_left (S.ham x y)

lemma ω_M_right (x y : V) : S.ω x (S.M y) = -S.ω (S.M x) y :=
  eq_neg_of_add_eq_zero_right (S.ham x y)

lemma ω_M_sq_left (x y : V) : S.ω (S.M (S.M x)) y = S.ω x (S.M (S.M y)) := by
  rw [S.ω_M_left, S.ω_M_left, neg_neg]

/-- Exact symplectic orthogonality of the active Drazin core and Goldstone radical:
    `ω(P_core x, Q_rad y) = 0`. -/
theorem ω_Pcore_Qrad (x y : V) : S.ω (S.Pcore x) (S.Qrad y) = 0 := by
  have hsq : S.M (S.M (S.Qrad y)) = 0 := by
    have h := congrArg (fun f => f y) S.index2
    simpa [LinearMap.comp_apply, Index2Drazin.Qrad, Index2Drazin.Pcore] using h
  calc S.ω (S.Pcore x) (S.Qrad y)
      = S.ω (S.M (S.M (S.MD (S.MD x)))) (S.Qrad y) := by
          rw [S.Pcore_eq_M_sq_comp_MD_sq]; rfl
    _ = S.ω (S.MD (S.MD x)) (S.M (S.M (S.Qrad y))) := S.ω_M_sq_left _ _
    _ = 0 := by rw [hsq, map_zero]

theorem ω_Qrad_Pcore (x y : V) : S.ω (S.Qrad x) (S.Pcore y) = 0 := by
  rw [S.ω_skew, S.ω_Pcore_Qrad, neg_zero]

/-- `P_core` is `ω`-self-adjoint. -/
theorem ω_Pcore_selfAdj (x y : V) : S.ω (S.Pcore x) y = S.ω x (S.Pcore y) := by
  have hy : y = S.Pcore y + S.Qrad y := by
    have h := congrArg (fun f => f y) S.Pcore_add_Qrad
    simpa [LinearMap.add_apply] using h.symm
  have hx : x = S.Pcore x + S.Qrad x := by
    have h := congrArg (fun f => f x) S.Pcore_add_Qrad
    simpa [LinearMap.add_apply] using h.symm
  calc S.ω (S.Pcore x) y
      = S.ω (S.Pcore x) (S.Pcore y + S.Qrad y) := by rw [← hy]
    _ = S.ω (S.Pcore x) (S.Pcore y) := by rw [map_add, S.ω_Pcore_Qrad, add_zero]
    _ = S.ω (S.Pcore x + S.Qrad x) (S.Pcore y) := by
          rw [map_add, LinearMap.add_apply, S.ω_Qrad_Pcore, add_zero]
    _ = S.ω x (S.Pcore y) := by rw [← hx]

/-- The Drazin inverse `MD` is automatically infinitesimally symplectic. -/
theorem MD_ham (x y : V) : S.ω (S.MD x) y + S.ω x (S.MD y) = 0 := by
  have h1 : S.MD x = S.Pcore (S.MD x) := by
    have h := congrArg (fun f => f x) S.Pcore_comp_MD
    simpa [LinearMap.comp_apply] using h.symm
  have h2 : S.MD y = S.Pcore (S.MD y) := by
    have h := congrArg (fun f => f y) S.Pcore_comp_MD
    simpa [LinearMap.comp_apply] using h.symm
  have hcalc : S.ω (S.MD x) y = -S.ω x (S.MD y) := by
    calc S.ω (S.MD x) y
        = S.ω (S.Pcore (S.MD x)) y := by rw [← h1]
      _ = S.ω (S.MD x) (S.Pcore y) := S.ω_Pcore_selfAdj _ _
      _ = S.ω (S.MD x) (S.M (S.MD y)) := rfl
      _ = -S.ω (S.M (S.MD x)) (S.MD y) := S.ω_M_right _ _
      _ = -S.ω (S.Pcore x) (S.MD y) := rfl
      _ = -S.ω x (S.Pcore (S.MD y)) := by rw [S.ω_Pcore_selfAdj]
      _ = -S.ω x (S.MD y) := by rw [← h2]
  rw [hcalc, neg_add_cancel]

/-- Symmetry of the induced stability Hessian `S(x, y) = ω(M x, y)`. -/
theorem stab_symm (x y : V) : S.stab x y = S.stab y x := by
  calc S.stab x y = S.ω (S.M x) y := rfl
    _ = -S.ω x (S.M y) := S.ω_M_left x y
    _ = -(-S.ω (S.M y) x) := by rw [S.ω_skew x (S.M y)]
    _ = S.stab y x := neg_neg _

lemma ω_Mcore_Qrad (x y : V) : S.ω (S.Mcore x) (S.Qrad y) = 0 := by
  have h : S.Mcore x = S.Pcore (S.M x) := by
    have hc := congrArg (fun f => f x) S.Pcore_comp_M
    simpa [Index2Drazin.Mcore, LinearMap.comp_apply] using hc.symm
  rw [h, S.ω_Pcore_Qrad]

lemma ω_Nrad_Pcore (x y : V) : S.ω (S.Nrad x) (S.Pcore y) = 0 := by
  have h : S.Nrad x = S.Qrad (S.M x) := by
    have hc := congrArg (fun f => f x) S.Qrad_comp_M
    simpa [Index2Drazin.Nrad, LinearMap.comp_apply] using hc.symm
  rw [h, S.ω_Qrad_Pcore]

/-- Exact energy decoupling of the stability Hessian into active core + nilpotent radical. -/
theorem stab_decouple (x y : V) :
    S.stab x y = S.ω (S.Mcore x) (S.Pcore y) + S.ω (S.Nrad x) (S.Qrad y) := by
  have hMx : S.M x = S.Mcore x + S.Nrad x := by
    have h := congrArg (fun f => f x) S.M_eq_Mcore_add_Nrad
    simpa [LinearMap.add_apply] using h
  have hy : y = S.Pcore y + S.Qrad y := by
    have h := congrArg (fun f => f y) S.Pcore_add_Qrad
    simpa [LinearMap.add_apply] using h.symm
  calc S.stab x y
      = S.ω (S.Mcore x + S.Nrad x) (S.Pcore y + S.Qrad y) := by
          dsimp [stab]; rw [← hMx, ← hy]
    _ = S.ω (S.Mcore x) (S.Pcore y) + S.ω (S.Nrad x) (S.Qrad y) := by
          simp only [map_add, LinearMap.add_apply, S.ω_Mcore_Qrad, S.ω_Nrad_Pcore,
            add_zero, zero_add]

/-- Single-mode Goldstone Jordan block → Thouless--Valatin inverse inertia extraction:
    for a canonical pair `(q, p)` with `M q = 0`, `M p = μ • q`, and `ω(q, p) = 1`,
    both vectors lie strictly in the Drazin radical and `μ = I_TV⁻¹ = ω(N_rad p, p) = S(p, p)`. -/
theorem goldstone_partner_extraction
    (q p : V) (μ : 𝕜)
    (hq : S.M q = 0) (hp : S.M p = μ • q) (hω : S.ω q p = 1) :
    S.Qrad q = q ∧ S.Pcore q = 0 ∧
    S.Qrad p = p ∧ S.Pcore p = 0 ∧
    S.Nrad p = μ • q ∧
    S.ω (S.Nrad p) p = μ ∧
    S.stab p p = μ := by
  have hq2 : S.M (S.M q) = 0 := by rw [hq, map_zero]
  have hp2 : S.M (S.M p) = 0 := by rw [hp, map_smul, hq, smul_zero]
  have hQq : S.Qrad q = q := S.Qrad_apply_eq_self_of_M_sq_eq_zero hq2
  have hPq : S.Pcore q = 0 := S.Pcore_apply_eq_zero_of_M_sq_eq_zero hq2
  have hQp : S.Qrad p = p := S.Qrad_apply_eq_self_of_M_sq_eq_zero hp2
  have hPp : S.Pcore p = 0 := S.Pcore_apply_eq_zero_of_M_sq_eq_zero hp2
  have hNp : S.Nrad p = μ • q := by
    change S.M (S.Qrad p) = μ • q
    rw [hQp, hp]
  have hωNp : S.ω (S.Nrad p) p = μ := by
    rw [hNp, map_smul, LinearMap.smul_apply, hω, smul_eq_mul, mul_one]
  have hStab : S.stab p p = μ := by
    dsimp [stab]
    rw [hp, map_smul, LinearMap.smul_apply, hω, smul_eq_mul, mul_one]
  exact ⟨hQq, hPq, hQp, hPp, hNp, hωNp, hStab⟩

/-- Exact gauge & core-contamination invariance of the Drazin radical inertia readout:
    perturbing `p` by any Goldstone shift `c • q` and any active-core vector `P_core v`
    leaves both `N_rad pTilde = μ • q` and `ω(N_rad pTilde, pTilde) = μ` strictly invariant. -/
theorem invInertia_contaminated
    (q p : V) (μ c : 𝕜) (v : V)
    (hq : S.M q = 0) (hp : S.M p = μ • q) (hω : S.ω q p = 1) :
    let pTilde := p + c • q + S.Pcore v
    S.Nrad pTilde = μ • q ∧ S.ω (S.Nrad pTilde) pTilde = μ := by
  intro pTilde
  obtain ⟨hQq, _, hQp, _, _, _, _⟩ := S.goldstone_partner_extraction q p μ hq hp hω
  have hQPv : S.Qrad (S.Pcore v) = 0 := by
    have h := congrArg (fun f => f v) S.Qrad_comp_Pcore
    simpa [LinearMap.comp_apply] using h
  have hQpTilde : S.Qrad pTilde = p + c • q := by
    dsimp [pTilde]
    rw [map_add, map_add, map_smul, hQp, hQq, hQPv, add_zero]
  have hNpTilde : S.Nrad pTilde = μ • q := by
    change S.M (S.Qrad pTilde) = μ • q
    rw [hQpTilde, map_add, map_smul, hp, hq, smul_zero, add_zero]
  have hωqPv : S.ω q (S.Pcore v) = 0 := by
    rw [← hQq, S.ω_Qrad_Pcore]
  have hωpTilde : S.ω (S.Nrad pTilde) pTilde = μ := by
    rw [hNpTilde]
    dsimp [pTilde]
    rw [map_smul, LinearMap.smul_apply, map_add, map_add, map_smul,
        hω, S.ω_alt q, smul_zero, add_zero, hωqPv, add_zero, smul_eq_mul, mul_one]
  exact ⟨hNpTilde, hωpTilde⟩

/-- Gauge independence of the Thouless--Valatin cranking inertia:
    any two solutions `u₁, u₂` of `M u = q` yield the exact same inertia `ω(q, u₁) = ω(q, u₂)`. -/
theorem thoulessValatin_wellDefined (q u₁ u₂ : V)
    (hu₁ : S.M u₁ = q) (hu₂ : S.M u₂ = q) :
    S.ω q u₁ = S.ω q u₂ := by
  have hsub : S.M (u₁ - u₂) = 0 := by rw [map_sub, hu₁, hu₂, sub_self]
  have h0 : S.ω q (u₁ - u₂) = 0 := by
    calc S.ω q (u₁ - u₂) = S.ω (S.M u₁) (u₁ - u₂) := by rw [hu₁]
      _ = -S.ω u₁ (S.M (u₁ - u₂)) := S.ω_M_left _ _
      _ = 0 := by rw [hsub, map_zero, neg_zero]
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

/-- Radical localization of a Thouless--Valatin cranking response `M u = q` (`M q = 0`). -/
theorem thoulessValatin_cranking_in_radical (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) :
    S.Qrad u = u ∧ S.Pcore u = 0 ∧ S.Nrad u = q ∧ S.ω q u = S.ω (S.Nrad u) u := by
  have hu2 : S.M (S.M u) = 0 := by rw [hu, hq]
  have hQu : S.Qrad u = u := S.Qrad_apply_eq_self_of_M_sq_eq_zero hu2
  have hPu : S.Pcore u = 0 := S.Pcore_apply_eq_zero_of_M_sq_eq_zero hu2
  have hNu : S.Nrad u = q := by
    change S.M (S.Qrad u) = q
    rw [hQu, hu]
  exact ⟨hQu, hPu, hNu, by rw [hNu]⟩

/-- On the same space carrying `M`, its restriction to the span of a Goldstone
    vector `q` and response vector `u` acts by the nilpotent Jordan shift whenever
    `M q = 0` and `M u = q`. -/
theorem goldstone_chain_action (q u : V) (hq : S.M q = 0) (hu : S.M u = q)
    (a b : 𝕜) : S.M (a • q + b • u) = b • q := by
  simp [map_add, map_smul, hq, hu]

/-- Goldstone and Thouless--Valatin data inhabit the same operator space:
    `q ∈ ker M`, `u` is a generalized zero-mode with `M u = q`, and the canonical
    Drazin split places both in the radical while `N_rad u = q`. The nonzero condition
    makes the Jordan chain genuinely length two. -/
theorem goldstone_thouless_valatin_same_operator (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0) :
    S.M (S.M u) = 0 ∧ S.M u ≠ 0 ∧ S.M q = 0 ∧
    S.Qrad q = q ∧ S.Pcore q = 0 ∧ S.Nrad q = 0 ∧
    S.Qrad u = u ∧ S.Pcore u = 0 ∧ S.Nrad u = q := by
  have hM2u : S.M (S.M u) = 0 := by rw [hu, hq]
  have hMu_ne : S.M u ≠ 0 := by rw [hu]; exact hq_ne
  have hq2 : S.M (S.M q) = 0 := by rw [hq, map_zero]
  have hQq : S.Qrad q = q := S.Qrad_apply_eq_self_of_M_sq_eq_zero hq2
  have hPq : S.Pcore q = 0 := S.Pcore_apply_eq_zero_of_M_sq_eq_zero hq2
  have hNq : S.Nrad q = 0 := by
    change S.M (S.Qrad q) = 0
    rw [hQq, hq]
  obtain ⟨hUrad, hUcore, hNu', _⟩ :=
    S.thoulessValatin_cranking_in_radical q u hq hu
  exact ⟨hM2u, hMu_ne, hq, hQq, hPq, hNq, hUrad, hUcore, hNu'⟩

/-- The Drazin radical contains the Goldstone–response span, and its nilpotent
    operator acts there by the same Jordan shift as `M`. -/
theorem goldstone_chain_radical_action (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0) (a b : 𝕜) :
    S.Qrad (a • q + b • u) = a • q + b • u ∧
    S.Nrad (a • q + b • u) = b • q := by
  obtain ⟨_, _, _, hQq, _, hNq, hQu, _, hNu⟩ :=
    S.goldstone_thouless_valatin_same_operator q u hq hu hq_ne
  constructor
  · simp [map_add, map_smul, hQq, hQu]
  · simp [map_add, map_smul, hNq, hNu]

/-- The Drazin radical flow on a Goldstone--Thouless--Valatin chain is exactly
    the finite shear `(a, b) ↦ (a + tb, b)`. -/
theorem goldstone_chain_radical_flow_shear (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0)
    (a b t : 𝕜) :
    squareZeroLinearFlow S.Nrad t (a • q + b • u) = (a + t * b) • q + b • u := by
  obtain ⟨_, _, _, _, _, hNq, _, _, hNu⟩ :=
    S.goldstone_thouless_valatin_same_operator q u hq hu hq_ne
  exact squareZeroLinearFlow_chain S.Nrad q u hNq hNu a b t

/-- The radical flow is an additive one-parameter action because `Nrad² = 0`. -/
theorem goldstone_radical_flow_comp (t s : 𝕜) :
    (squareZeroLinearFlow S.Nrad t).comp (squareZeroLinearFlow S.Nrad s) =
      squareZeroLinearFlow S.Nrad (t + s) :=
  squareZeroLinearFlow_comp S.Nrad S.Nrad_sq_eq_zero t s

/-- A nonzero Goldstone vector with a Thouless--Valatin response is a nonzero
    element of `ker M ∩ range M`, on the same carrier and for the same operator. -/
theorem goldstone_kernel_range_overlap_nontrivial (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0) :
    ∃ x : V, x ∈ LinearMap.ker S.M ∧ x ∈ LinearMap.range S.M ∧ x ≠ 0 := by
  refine ⟨q, ?_, ?_, hq_ne⟩
  · change S.M q = 0
    exact hq
  · change ∃ y : V, S.M y = q
    exact ⟨u, hu⟩

/-- The Goldstone–Thouless–Valatin–Drazin spine on one carrier and one operator:
    the nonzero zero-mode lies in `ker M ∩ range M`; its response partner is in
    the Drazin radical; and the radical operator recovers the symplectic inertia
    pairing without changing the bilinear form. -/
theorem goldstone_thouless_valatin_drazin_inertia (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0) :
    S.M (S.M u) = 0 ∧ S.M u ≠ 0 ∧
    (∃ x : V, x ∈ LinearMap.ker S.M ∧ x ∈ LinearMap.range S.M ∧ x ≠ 0) ∧
    S.Pcore q = 0 ∧ S.Qrad q = q ∧ S.Pcore u = 0 ∧ S.Qrad u = u ∧
    S.Nrad u = q ∧ S.ω (S.Nrad u) u = S.ω q u := by
  obtain ⟨hM2u, hMuNe, _, hQq, hPq, _, hQu, hPu, hNu⟩ :=
    S.goldstone_thouless_valatin_same_operator q u hq hu hq_ne
  obtain ⟨_, _, _, hω⟩ := S.thoulessValatin_cranking_in_radical q u hq hu
  have hOverlap := S.goldstone_kernel_range_overlap_nontrivial q u hq hu hq_ne
  exact ⟨hM2u, hMuNe, hOverlap, hPq, hQq, hPu, hQu, hNu, hω.symm⟩

/-- A nonzero chain `M q = 0`, `M u = q` rules out an index-one Drazin witness. -/
theorem goldstone_chain_forces_drazin_index_two (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0)
    {D₁ : Module.End 𝕜 V}
    (hD₁ : InfoGeometry.Canonical.Drazin.IsDrazinInverse S.M D₁ 1) : False := by
  have hcommu : S.M (D₁ u) = D₁ q := by
    have h := congrArg (fun f : Module.End 𝕜 V => f u) hD₁.comm
    simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply, hu] using h
  have hpoweru : S.M (S.M (D₁ u)) = q := by
    have h := congrArg (fun f : Module.End 𝕜 V => f u) hD₁.power
    simpa [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply, hu] using h
  have hcommq : S.M (D₁ q) = 0 := by
    calc
      S.M (D₁ q) = D₁ (S.M q) := by
        have h := congrArg (fun f : Module.End 𝕜 V => f q) hD₁.comm
        simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply] using h
      _ = 0 := by rw [hq, map_zero]
  apply hq_ne
  calc
    q = S.M (S.M (D₁ u)) := hpoweru.symm
    _ = S.M (D₁ q) := by rw [← hcommu]
    _ = 0 := hcommq

/-- A nonzero zero-mode rules out a Drazin witness of index zero. -/
theorem goldstone_chain_rules_out_drazin_index_zero (q : V)
    (hq : S.M q = 0) (hq_ne : q ≠ 0)
    {D₀ : Module.End 𝕜 V}
    (hD₀ : InfoGeometry.Canonical.Drazin.IsDrazinInverse S.M D₀ 0) : False := by
  have hpower : S.M (D₀ q) = q := by
    have h := congrArg (fun f : Module.End 𝕜 V => f q) hD₀.power
    simpa [pow_succ, Module.End.one_eq_id, Module.End.mul_eq_comp,
      LinearMap.comp_apply] using h
  have hcomm : S.M (D₀ q) = D₀ (S.M q) := by
    have h := congrArg (fun f : Module.End 𝕜 V => f q) hD₀.comm
    simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply] using h
  have hzero : S.M (D₀ q) = 0 := by rw [hcomm, hq, map_zero]
  exact hq_ne (hpower.symm.trans hzero)

/-- Every Drazin witness for an operator with a nonzero Goldstone–response
    chain has index at least two. -/
theorem goldstone_chain_drazin_index_lower_bound (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0)
    {k : ℕ} {D : Module.End 𝕜 V}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse S.M D k) : 2 ≤ k := by
  cases k with
  | zero => exact False.elim (S.goldstone_chain_rules_out_drazin_index_zero q hq hq_ne hD)
  | succ k =>
    cases k with
    | zero =>
      have hfalse := S.goldstone_chain_forces_drazin_index_two q u hq hu hq_ne
        (by simpa using hD)
      exact False.elim hfalse
    | succ k => simp

/-- The carried index-two witness is minimal: a nonzero Goldstone–response
    chain has least Drazin index exactly two. -/
theorem goldstone_chain_minimal_drazin_index_eq_two (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0) :
    (∃ D : Module.End 𝕜 V,
      InfoGeometry.Canonical.Drazin.IsDrazinInverse S.M D 2) ∧
    (∀ k (D : Module.End 𝕜 V),
      InfoGeometry.Canonical.Drazin.IsDrazinInverse S.M D k → 2 ≤ k) := by
  constructor
  · exact ⟨S.MD, S.drazin⟩
  · intro k D hD
    exact S.goldstone_chain_drazin_index_lower_bound q u hq hu hq_ne hD

/-- Exact symmetry of the multi-mode Thouless--Valatin inertia tensor
    `I_{ab} = ω(q_a, u_b)` (e.g. triaxial rotational inertia, mass, and pairing inertia). -/
theorem thoulessValatin_symm {ι : Type*} (q u : ι → V)
    (hu : ∀ a, S.M (u a) = q a) (a b : ι) :
    S.ω (q a) (u b) = S.ω (q b) (u a) := by
  calc S.ω (q a) (u b) = S.ω (S.M (u a)) (u b) := by rw [hu a]
    _ = -S.ω (u a) (S.M (u b)) := S.ω_M_left _ _
    _ = -S.ω (u a) (q b) := by rw [hu b]
    _ = -(-S.ω (q b) (u a)) := by rw [S.ω_skew]
    _ = S.ω (q b) (u a) := neg_neg _

/-- Exact gauge & active-core contamination invariance of the multi-mode
    Thouless--Valatin inertia tensor `I_{ab} = ω(N_rad uTilde_a, uTilde_b)`. -/
theorem thoulessValatin_contaminated {ι : Type*}
    (q u k v : ι → V)
    (hq : ∀ a, S.M (q a) = 0)
    (hu : ∀ a, S.M (u a) = q a)
    (hk : ∀ a, S.M (k a) = 0)
    (a b : ι) :
    let uTilde := fun i => u i + k i + S.Pcore (v i)
    S.Nrad (uTilde a) = q a ∧ S.ω (S.Nrad (uTilde a)) (uTilde b) = S.ω (q a) (u b) := by
  intro uTilde
  have hQa : S.Qrad (u a) = u a :=
    (S.thoulessValatin_cranking_in_radical (q a) (u a) (hq a) (hu a)).1
  have hQka : S.Qrad (k a) = k a :=
    S.Qrad_apply_eq_self_of_M_sq_eq_zero (by rw [hk a, map_zero])
  have hQPv : S.Qrad (S.Pcore (v a)) = 0 := by
    have h := congrArg (fun f => f (v a)) S.Qrad_comp_Pcore
    simpa [LinearMap.comp_apply] using h
  have hQuTilde : S.Qrad (uTilde a) = u a + k a := by
    dsimp [uTilde]
    rw [map_add, map_add, hQa, hQka, hQPv, add_zero]
  have hNuTilde : S.Nrad (uTilde a) = q a := by
    change S.M (S.Qrad (uTilde a)) = q a
    rw [hQuTilde, map_add, hu a, hk a, add_zero]
  have hQqa : S.Qrad (q a) = q a :=
    S.Qrad_apply_eq_self_of_M_sq_eq_zero (by rw [hq a, map_zero])
  have hωqk : S.ω (q a) (k b) = 0 := by
    calc S.ω (q a) (k b) = S.ω (S.M (u a)) (k b) := by rw [hu a]
      _ = -S.ω (u a) (S.M (k b)) := S.ω_M_left _ _
      _ = 0 := by rw [hk b, map_zero, neg_zero]
  have hωqPv : S.ω (q a) (S.Pcore (v b)) = 0 := by
    rw [← hQqa, S.ω_Qrad_Pcore]
  have hωuTilde : S.ω (S.Nrad (uTilde a)) (uTilde b) = S.ω (q a) (u b) := by
    rw [hNuTilde]
    dsimp [uTilde]
    rw [map_add, map_add, hωqk, add_zero, hωqPv, add_zero]
  exact ⟨hNuTilde, hωuTilde⟩

/-- A zero mode of `M` lies in the Drazin radical and is annihilated by the
    radical operator. This includes index-one Goldstone modes. -/
theorem kernel_mode_is_radical (q : V) (hq : S.M q = 0) :
    S.Qrad q = q ∧ S.Pcore q = 0 ∧ S.Nrad q = 0 := by
  have hq₂ : S.M (S.M q) = 0 := by rw [hq, map_zero]
  have hQ : S.Qrad q = q := S.Qrad_apply_eq_self_of_M_sq_eq_zero hq₂
  have hP : S.Pcore q = 0 := S.Pcore_apply_eq_zero_of_M_sq_eq_zero hq₂
  have hN : S.Nrad q = 0 := by
    change S.M (S.Qrad q) = 0
    rw [hQ, hq]
  exact ⟨hQ, hP, hN⟩

/-- **Type-B Goldstone Index-1 Obstruction:**
    If two Goldstone generators `q₁, q₂ ∈ ker M` have a non-vanishing symplectic commutator
    `ω(q₁, q₂) ≠ 0`, then `q₁` admits NO cranking partner `u` (`M u = q₁`). -/
theorem typeB_goldstone_no_cranking_partner (q₁ q₂ : V)
    (hq₂ : S.M q₂ = 0) (hω : S.ω q₁ q₂ ≠ 0) :
    ¬ ∃ u : V, S.M u = q₁ := by
  rintro ⟨u, hu⟩
  apply hω
  calc S.ω q₁ q₂ = S.ω (S.M u) q₂ := by rw [← hu]
    _ = -S.ω u (S.M q₂) := S.ω_M_left u q₂
    _ = 0 := by rw [hq₂, map_zero, neg_zero]

/-- **Thouless--Valatin Quadratic Form Identity:**
    For any finite family of cranking partners `M (u a) = q a`, the bilinear contraction
    `∑ a ∈ s, ∑ b ∈ s, c a * c b * ω(q a, u b)` equals the stability Hessian `stab U U`
    evaluated at `U = ∑ a ∈ s, c a • u a`. -/
theorem thoulessValatin_quadForm {ι : Type*} (s : Finset ι) (q u : ι → V)
    (hu : ∀ a ∈ s, S.M (u a) = q a) (c : ι → 𝕜) :
    (∑ a ∈ s, ∑ b ∈ s, c a * c b * S.ω (q a) (u b)) =
      S.stab (∑ a ∈ s, c a • u a) (∑ b ∈ s, c b • u b) := by
  dsimp [stab]
  have hM : S.M (∑ a ∈ s, c a • u a) = ∑ a ∈ s, c a • q a := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, hu a ha]
  rw [hM]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Thouless--Valatin Positive Semidefiniteness:**
    If the stability Hessian `stab x x = ω(M x, x)` is positive semidefinite,
    then the Thouless--Valatin inertia quadratic form is non-negative. -/
theorem thoulessValatin_posSemidef [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {ι : Type*} (s : Finset ι) (q u : ι → V)
    (hu : ∀ a ∈ s, S.M (u a) = q a)
    (hstab : ∀ x : V, 0 ≤ S.stab x x) (c : ι → 𝕜) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, c a * c b * S.ω (q a) (u b) := by
  rw [S.thoulessValatin_quadForm s q u hu c]
  exact hstab _

/-- **Thouless--Valatin Positive Definiteness:**
    If the stability Hessian is strictly positive away from `ker M` and `{q_a}_{a ∈ s}`
    are linearly independent, then the Thouless--Valatin inertia tensor is strictly
    positive definite for every nonzero collective velocity vector `c`. -/
theorem thoulessValatin_posDef [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {ι : Type*} (s : Finset ι) (q u : ι → V) (c : ι → 𝕜)
    (hu : ∀ a ∈ s, S.M (u a) = q a)
    (hstab : ∀ x : V, S.M x ≠ 0 → 0 < S.stab x x)
    (hlin : (∑ a ∈ s, c a • q a = 0) → ∀ a ∈ s, c a = 0)
    (hc : ∃ a ∈ s, c a ≠ 0) :
    0 < ∑ a ∈ s, ∑ b ∈ s, c a * c b * S.ω (q a) (u b) := by
  rw [S.thoulessValatin_quadForm s q u hu c]
  apply hstab
  intro hM0
  have hQ0 : ∑ a ∈ s, c a • q a = 0 := by
    calc ∑ a ∈ s, c a • q a
        = ∑ a ∈ s, c a • S.M (u a) := Finset.sum_congr rfl fun a ha => by rw [hu a ha]
      _ = S.M (∑ a ∈ s, c a • u a) := by simp only [map_sum, map_smul]
      _ = 0 := hM0
  obtain ⟨a, ha, hca⟩ := hc
  exact hca (hlin hQ0 a ha)

/-- **Thouless--Valatin Positive Definiteness (Kernel Formulation):**
    If `0 ≤ S.stab x x`, `S.stab x x = 0 → S.M x = 0`, and `∑ a ∈ s, c a • q a ≠ 0`,
    then the Thouless--Valatin inertia quadratic form is strictly positive. -/
theorem thoulessValatin_posDef_of_ker [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {ι : Type*} (s : Finset ι) (q u : ι → V) (c : ι → 𝕜)
    (hu : ∀ a ∈ s, S.M (u a) = q a)
    (hsemidef : ∀ x : V, 0 ≤ S.stab x x)
    (hker : ∀ x : V, S.stab x x = 0 → S.M x = 0)
    (hQne : ∑ a ∈ s, c a • q a ≠ 0) :
    0 < ∑ a ∈ s, ∑ b ∈ s, c a * c b * S.ω (q a) (u b) := by
  rw [S.thoulessValatin_quadForm s q u hu c]
  set U := ∑ a ∈ s, c a • u a
  have hle : 0 ≤ S.stab U U := hsemidef U
  refine lt_of_le_of_ne hle ?_
  intro hzero
  have hM0 : S.M U = 0 := hker U hzero.symm
  apply hQne
  calc ∑ a ∈ s, c a • q a
      = ∑ a ∈ s, c a • S.M (u a) := Finset.sum_congr rfl fun a ha => by rw [hu a ha]
    _ = S.M U := by simp only [U, map_sum, map_smul]
    _ = 0 := hM0

section ParabolicSouriauFlow

/-- `Q_rad` is `ω`-self-adjoint. -/
lemma ω_Qrad_selfAdj (x y : V) : S.ω (S.Qrad x) y = S.ω x (S.Qrad y) := by
  change S.ω (x - S.Pcore x) y = S.ω x (y - S.Pcore y)
  rw [map_sub, LinearMap.sub_apply, map_sub, S.ω_Pcore_selfAdj x y]

/-- One-parameter parabolic shear flow `Φ(t) = I + t N_rad` generated by the
    index-2 nilpotent radical operator `N_rad`. -/
def parabolicFlow (t : 𝕜) : V →ₗ[𝕜] V :=
  squareZeroLinearFlow S.Nrad t

@[simp]
theorem parabolicFlow_apply (t : 𝕜) (x : V) :
    S.parabolicFlow t x = x + t • S.Nrad x :=
  squareZeroLinearFlow_apply S.Nrad t x

/-- Identity at parameter zero: `Φ(0) = I`. -/
theorem parabolicFlow_zero : S.parabolicFlow 0 = LinearMap.id := by
  ext x
  simp [parabolicFlow]

/-- Group law `Φ(t₁) ∘ Φ(t₂) = Φ(t₁ + t₂)` for the parabolic radical flow. -/
theorem parabolicFlow_add (t₁ t₂ : 𝕜) :
    (S.parabolicFlow t₁).comp (S.parabolicFlow t₂) = S.parabolicFlow (t₁ + t₂) :=
  squareZeroLinearFlow_comp S.Nrad S.Nrad_sq_eq_zero t₁ t₂

/-- Inverse parameter yields the inverse flow: `Φ(t) ∘ Φ(-t) = I`. -/
theorem parabolicFlow_comp_neg (t : 𝕜) :
    (S.parabolicFlow t).comp (S.parabolicFlow (-t)) = LinearMap.id :=
  squareZeroLinearFlow_comp_neg S.Nrad S.Nrad_sq_eq_zero t

/-- Idempotence of `Q_rad` leaves `N_rad` invariant on `im Q_rad`. -/
lemma Nrad_Qrad (v : V) : S.Nrad (S.Qrad v) = S.Nrad v := by
  have hq : S.Qrad (S.Qrad v) = S.Qrad v :=
    congrArg (fun f : V →ₗ[𝕜] V => f v) S.Qrad_idem
  change S.M (S.Qrad (S.Qrad v)) = S.M (S.Qrad v)
  rw [hq]

/-- The nilpotent radical operator `N_rad` is infinitesimally symplectic. -/
theorem Nrad_ham (x y : V) : S.ω (S.Nrad x) y + S.ω x (S.Nrad y) = 0 := by
  have hy : y = S.Pcore y + S.Qrad y := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f y) S.Pcore_add_Qrad
    simpa [LinearMap.add_apply] using h.symm
  have hx : x = S.Pcore x + S.Qrad x := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f x) S.Pcore_add_Qrad
    simpa [LinearMap.add_apply] using h.symm
  have h1 : S.ω (S.Nrad x) y = S.ω (S.M (S.Qrad x)) (S.Qrad y) := by
    conv_lhs => rw [hy]
    rw [map_add, S.ω_Nrad_Pcore x y, zero_add]
    change S.ω (S.Nrad x) (S.Qrad y) = S.ω (S.M (S.Qrad x)) (S.Qrad y)
    rfl
  have h2 : S.ω x (S.Nrad y) = S.ω (S.Qrad x) (S.M (S.Qrad y)) := by
    conv_lhs => rw [hx]
    rw [map_add, LinearMap.add_apply, S.ω_skew (S.Pcore x) (S.Nrad y),
      S.ω_Nrad_Pcore y x, neg_zero, zero_add]
    rfl
  rw [h1, h2]
  exact S.ham (S.Qrad x) (S.Qrad y)

/-- Radical images are `ω`-isotropic with respect to one another. -/
lemma ω_Nrad_Nrad (x y : V) : S.ω (S.Nrad x) (S.Nrad y) = 0 := by
  have h := S.Nrad_ham x (S.Nrad y)
  have h2 : S.Nrad (S.Nrad y) = 0 :=
    congrArg (fun f : V →ₗ[𝕜] V => f y) S.Nrad_sq_eq_zero
  rw [h2, map_zero, add_zero] at h
  exact h

/-- The parabolic Souriau/Goldstone flow preserves the symplectic form `ω`. -/
theorem parabolicFlow_preserves_symp (t : 𝕜) (x y : V) :
    S.ω (S.parabolicFlow t x) (S.parabolicFlow t y) = S.ω x y := by
  rw [S.parabolicFlow_apply t x, S.parabolicFlow_apply t y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    S.ω_Nrad_Nrad, smul_zero, add_zero]
  rw [add_assoc, ← smul_add, S.Nrad_ham x y, smul_zero, add_zero]

/-- `N_rad` is invariant along the parabolic Souriau flow. -/
theorem parabolicFlow_Nrad_invariant (t : 𝕜) (x : V) :
    S.Nrad (S.parabolicFlow t x) = S.Nrad x := by
  have hN2 : S.Nrad (S.Nrad x) = 0 :=
    congrArg (fun f : V →ₗ[𝕜] V => f x) S.Nrad_sq_eq_zero
  rw [S.parabolicFlow_apply t x, map_add, map_smul, hN2, smul_zero, add_zero]

/-- The parabolic flow preserves the Thouless--Valatin radical inertia pairing. -/
theorem parabolicFlow_preserves_inertia (t : 𝕜) (x y : V) :
    S.ω (S.Nrad (S.parabolicFlow t x)) (S.parabolicFlow t y) = S.ω (S.Nrad x) y := by
  rw [S.parabolicFlow_Nrad_invariant t x, S.parabolicFlow_apply t y]
  rw [map_add, map_smul, S.ω_Nrad_Nrad, smul_zero, add_zero]

/-- The parabolic flow preserves the stability Hessian `stab x y = ω(M x, y)`. -/
theorem parabolicFlow_preserves_stab (t : 𝕜) (x y : V) :
    S.stab (S.parabolicFlow t x) (S.parabolicFlow t y) = S.stab x y := by
  have hMN : ∀ z : V, S.M (S.Nrad z) = 0 := fun z => by
    change S.M (S.M (S.Qrad z)) = 0
    have h := congrArg (fun f : V →ₗ[𝕜] V => f z) S.index2
    simpa [LinearMap.comp_apply, Index2Drazin.Qrad, Index2Drazin.Pcore] using h
  have hMflow : S.M (S.parabolicFlow t x) = S.M x := by
    rw [S.parabolicFlow_apply t x, map_add, map_smul, hMN x, smul_zero, add_zero]
  have hωMN : S.ω (S.M x) (S.Nrad y) = 0 := by
    rw [S.ω_M_left x (S.Nrad y), hMN y, map_zero, neg_zero]
  dsimp [stab]
  rw [hMflow, S.parabolicFlow_apply t y, map_add, map_smul, hωMN, smul_zero, add_zero]

end ParabolicSouriauFlow

end SymplecticIndex2Drazin

end SymplecticGoldstoneThoulessValatin

namespace ParabolicSouriauFlow

/-- Explicit-argument public alias for the one-parameter parabolic Souriau flow
    `Φ(t) = I + t N_rad`. -/
def parabolicFlow {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (t : 𝕜) : V →ₗ[𝕜] V :=
  S.parabolicFlow t

@[simp]
theorem parabolicFlow_apply {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (t : 𝕜) (x : V) :
    parabolicFlow S t x = x + t • S.Nrad x :=
  S.parabolicFlow_apply t x

theorem parabolicFlow_zero {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) :
    parabolicFlow S 0 = LinearMap.id :=
  S.parabolicFlow_zero

theorem parabolicFlow_add {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (t₁ t₂ : 𝕜) :
    (parabolicFlow S t₁).comp (parabolicFlow S t₂) = parabolicFlow S (t₁ + t₂) :=
  S.parabolicFlow_add t₁ t₂

theorem parabolicFlow_comp_neg {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (t : 𝕜) :
    (parabolicFlow S t).comp (parabolicFlow S (-t)) = LinearMap.id :=
  S.parabolicFlow_comp_neg t

lemma Nrad_Qrad {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (v : V) :
    S.Nrad (S.Qrad v) = S.Nrad v :=
  S.Nrad_Qrad v

theorem Nrad_ham {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (x y : V) :
    S.ω (S.Nrad x) y + S.ω x (S.Nrad y) = 0 :=
  S.Nrad_ham x y

lemma ω_Nrad_Nrad {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (x y : V) :
    S.ω (S.Nrad x) (S.Nrad y) = 0 :=
  S.ω_Nrad_Nrad x y

theorem parabolicFlow_preserves_symp {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] (S : SymplecticIndex2Drazin 𝕜 V) (t : 𝕜) (x y : V) :
    S.ω (parabolicFlow S t x) (parabolicFlow S t y) = S.ω x y :=
  S.parabolicFlow_preserves_symp t x y

theorem parabolicFlow_Nrad_invariant {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] (S : SymplecticIndex2Drazin 𝕜 V) (t : 𝕜) (x : V) :
    S.Nrad (parabolicFlow S t x) = S.Nrad x :=
  S.parabolicFlow_Nrad_invariant t x

theorem parabolicFlow_preserves_inertia {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] (S : SymplecticIndex2Drazin 𝕜 V) (t : 𝕜) (x y : V) :
    S.ω (S.Nrad (parabolicFlow S t x)) (parabolicFlow S t y) = S.ω (S.Nrad x) y :=
  S.parabolicFlow_preserves_inertia t x y

theorem parabolicFlow_preserves_stab {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V]
    [Module 𝕜 V] (S : SymplecticIndex2Drazin 𝕜 V) (t : 𝕜) (x y : V) :
    S.stab (parabolicFlow S t x) (parabolicFlow S t y) = S.stab x y :=
  S.parabolicFlow_preserves_stab t x y

end ParabolicSouriauFlow

section SymplecticFieldReciprocity

variable {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
variable (S : SymplecticIndex2Drazin 𝕜 V)

/-- A nonzero index-two Goldstone chain has two independent coordinates: the
    only linear combination `a q + b u` that vanishes has `a = b = 0`. -/
theorem SymplecticIndex2Drazin.goldstone_chain_coordinates_unique (q u : V)
    (hq : S.M q = 0) (hu : S.M u = q) (hq_ne : q ≠ 0) (a b : 𝕜) :
    a • q + b • u = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hM := congrArg S.M h
    have hbq : b • q = 0 := by
      simpa [map_add, map_smul, hq, hu] using hM
    have hb : b = 0 := (smul_eq_zero.mp hbq).resolve_right hq_ne
    have haq : a • q = 0 := by simpa [hb] using h
    have ha : a = 0 := (smul_eq_zero.mp haq).resolve_right hq_ne
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Exact reciprocity `I_TV · I_TV⁻¹ = 1` between the cranking inertia `ω(q, u)`
    and the nilpotent Jordan readout `ω(N_rad p, p)` for a non-degenerate block (`μ ≠ 0`). -/
theorem SymplecticIndex2Drazin.thoulessValatin_mul_invInertia
    (q p : V) (μ : 𝕜) (hμ : μ ≠ 0)
    (hq : S.M q = 0) (hp : S.M p = μ • q) (hω : S.ω q p = 1) :
    let u := μ⁻¹ • p
    S.M u = q ∧ S.ω q u * S.ω (S.Nrad p) p = 1 := by
  intro u
  obtain ⟨_, _, _, _, _, hωNp, _⟩ := S.goldstone_partner_extraction q p μ hq hp hω
  have hMu : S.M u = q := by
    dsimp [u]
    rw [map_smul, hp, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hprod : S.ω q u * S.ω (S.Nrad p) p = 1 := by
    dsimp [u]
    rw [map_smul, hω, smul_eq_mul, mul_one, hωNp, inv_mul_cancel₀ hμ]
  exact ⟨hMu, hprod⟩

end SymplecticFieldReciprocity

section MatrixDrazinGlue

variable {𝕜 : Type*} [Field 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix multiplication as a linear map `(n → 𝕜) →ₗ[𝕜] (n → 𝕜)`. -/
def mulVecLinear (A : Matrix n n 𝕜) : (n → 𝕜) →ₗ[𝕜] (n → 𝕜) where
  toFun := A.mulVec
  map_add' x y := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

omit [DecidableEq n] in
lemma dotProduct_mulVec_mulVec (A B : Matrix n n 𝕜) (v : n → 𝕜) :
    A.mulVec (B.mulVec v) = (A * B).mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [DecidableEq n] in
lemma mulVecLinear_mul (A B : Matrix n n 𝕜) :
    (mulVecLinear A).comp (mulVecLinear B) = mulVecLinear (A * B) :=
  LinearMap.ext fun x => funext fun i => congrFun (dotProduct_mulVec_mulVec A B x) i

lemma mulVecLinear_one : mulVecLinear (1 : Matrix n n 𝕜) = LinearMap.id :=
  LinearMap.ext fun x => funext fun i => by
    simp [mulVecLinear, Matrix.mulVec, dotProduct, Matrix.one_apply]

omit [DecidableEq n] in
lemma mulVecLinear_zero : mulVecLinear (0 : Matrix n n 𝕜) = 0 :=
  LinearMap.ext fun x => funext fun i => by
    simp [mulVecLinear, Matrix.mulVec, dotProduct]

omit [DecidableEq n] in
lemma mulVecLinear_sub (A B : Matrix n n 𝕜) :
    mulVecLinear (A - B) = mulVecLinear A - mulVecLinear B :=
  LinearMap.ext fun x => funext fun i => by
    simp [mulVecLinear, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

omit [DecidableEq n] in
lemma dotProduct_mulVec_eq_transpose (J : Matrix n n 𝕜) (x y : n → 𝕜) :
    dotProduct x (J.mulVec y) = dotProduct y (J.transpose.mulVec x) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [DecidableEq n] in
lemma dotProduct_mulVec_left (A J : Matrix n n 𝕜) (x y : n → 𝕜) :
    dotProduct (A.mulVec x) (J.mulVec y) = dotProduct x ((A.transpose * J).mulVec y) := by
  calc dotProduct (A.mulVec x) (J.mulVec y)
      = dotProduct y (J.transpose.mulVec (A.mulVec x)) :=
          dotProduct_mulVec_eq_transpose J (A.mulVec x) y
    _ = dotProduct y ((J.transpose * A).mulVec x) := by
          rw [dotProduct_mulVec_mulVec]
    _ = dotProduct x ((J.transpose * A).transpose.mulVec y) :=
          dotProduct_mulVec_eq_transpose (J.transpose * A) y x
    _ = dotProduct x ((A.transpose * J).mulVec y) := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Bilinear symplectic form `ω_J(x, y) = xᵀ J y`. -/
def sympForm (J : Matrix n n 𝕜) : (n → 𝕜) →ₗ[𝕜] (n → 𝕜) →ₗ[𝕜] 𝕜 where
  toFun x :=
    { toFun := fun y => dotProduct x (J.mulVec y)
      map_add' := fun y₁ y₂ => by
        have h := (mulVecLinear J).map_add y₁ y₂
        dsimp [mulVecLinear] at h
        rw [h]
        simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        have h := (mulVecLinear J).map_smul c y
        dsimp [mulVecLinear] at h
        rw [h]
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm] }
  map_add' x₁ x₂ := LinearMap.ext fun y => by
    simp [dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, dotProduct,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Matrix realization of the symplectic Drazin data. Skew-symmetry, Hamiltonian
    compatibility, and nondegeneracy of the form are explicit inputs. -/
def matrixSymplecticIndex2Drazin
    (h2 : (2 : 𝕜) ≠ 0)
    (A AD J : Matrix n n 𝕜)
    (hcomm : A * AD = AD * A)
    (hrefl : AD * A * AD = AD)
    (hidx2 : A * A * (1 - A * AD) = 0)
    (hJ : J.transpose = -J)
    (hHam : J * A + A.transpose * J = 0)
    (hJ_nondegenerate : ∀ x : n → 𝕜,
      (∀ y : n → 𝕜, dotProduct x (J.mulVec y) = 0) → x = 0) :
    SymplecticIndex2Drazin 𝕜 (n → 𝕜) where
  M := mulVecLinear A
  MD := mulVecLinear AD
  drazin := by
    refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
    · change (mulVecLinear A).comp (mulVecLinear AD) =
        (mulVecLinear AD).comp (mulVecLinear A)
      rw [mulVecLinear_mul, mulVecLinear_mul, hcomm]
    · change (mulVecLinear AD).comp
        ((mulVecLinear A).comp (mulVecLinear AD)) = mulVecLinear AD
      calc
        (mulVecLinear AD).comp ((mulVecLinear A).comp (mulVecLinear AD))
            = ((mulVecLinear AD).comp (mulVecLinear A)).comp (mulVecLinear AD) := by
                rw [← LinearMap.comp_assoc]
        _ = (mulVecLinear (AD * A)).comp (mulVecLinear AD) := by rw [mulVecLinear_mul]
        _ = mulVecLinear ((AD * A) * AD) := mulVecLinear_mul _ _
        _ = mulVecLinear AD := congrArg mulVecLinear hrefl
    · have hidx : A * A - A * A * (A * AD) = 0 := by
        simpa only [mul_sub, mul_one] using hidx2
      have hpower : A ^ 3 * AD = A ^ 2 := by
        have hfactor : A * A = A * A * (A * AD) := sub_eq_zero.mp hidx
        calc
          A ^ 3 * AD = A * A * A * AD := by simp [pow_succ, mul_assoc]
          _ = A * A * (A * AD) := by noncomm_ring
          _ = A * A := hfactor.symm
          _ = A ^ 2 := by simp [pow_two]
      have hmap := congrArg mulVecLinear hpower
      have hA2 : (mulVecLinear A) ^ 2 = mulVecLinear (A ^ 2) := by
        rw [pow_two, pow_two]
        exact mulVecLinear_mul A A
      have hA3 : (mulVecLinear A) ^ 3 = mulVecLinear (A ^ 3) := by
        rw [pow_succ, hA2]
        change (mulVecLinear (A ^ 2)).comp (mulVecLinear A) = _
        exact mulVecLinear_mul (A ^ 2) A
      calc
        (mulVecLinear A) ^ (2 + 1) * mulVecLinear AD
            = mulVecLinear (A ^ 3) * mulVecLinear AD := by
                rw [show 2 + 1 = 3 by norm_num, hA3]
        _ = mulVecLinear (A ^ 3 * AD) := by
              change (mulVecLinear (A ^ 3)).comp (mulVecLinear AD) = _
              exact mulVecLinear_mul _ _
        _ = mulVecLinear (A ^ 2) := hmap
        _ = (mulVecLinear A) ^ 2 := hA2.symm
  ω := sympForm J
  ω_alt x := by
    dsimp [sympForm]
    have hneg : dotProduct x (J.mulVec x) = -dotProduct x (J.mulVec x) := by
      calc dotProduct x (J.mulVec x)
          = dotProduct x (J.transpose.mulVec x) := dotProduct_mulVec_eq_transpose J x x
        _ = dotProduct x ((-J).mulVec x) := by rw [hJ]
        _ = -dotProduct x (J.mulVec x) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, neg_mul,
                Finset.sum_neg_distrib, mul_neg]
    have h2x : (2 : 𝕜) * dotProduct x (J.mulVec x) = 0 := by
      calc (2 : 𝕜) * dotProduct x (J.mulVec x)
          = dotProduct x (J.mulVec x) + dotProduct x (J.mulVec x) := by ring
        _ = dotProduct x (J.mulVec x) + (-dotProduct x (J.mulVec x)) :=
              congrArg (dotProduct x (J.mulVec x) + ·) hneg
        _ = 0 := add_neg_cancel _
    exact (mul_eq_zero.mp h2x).resolve_left h2
  ω_nondegenerate x hx := by
    apply hJ_nondegenerate x
    intro y
    simpa [sympForm] using hx y
  ham x y := by
    dsimp [sympForm, mulVecLinear]
    calc dotProduct (A.mulVec x) (J.mulVec y) + dotProduct x (J.mulVec (A.mulVec y))
        = dotProduct x ((A.transpose * J).mulVec y) + dotProduct x ((J * A).mulVec y) := by
            rw [dotProduct_mulVec_left, dotProduct_mulVec_mulVec]
      _ = dotProduct x ((J * A + A.transpose * J).mulVec y) := by
            simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, add_mul,
              Finset.sum_add_distrib, mul_add]
            rw [add_comm]
      _ = 0 := by
            rw [hHam]
            simp [dotProduct, Matrix.mulVec]

/-- Direct matrix-level contamination-invariant Thouless--Valatin inverse inertia readout:
    for `N = A (1 - A AD)`, `(N pTilde)ᵀ J pTilde = μ` for any `pTilde = p + c q + (A AD) v`. -/
theorem matrix_goldstone_invInertia_contaminated
    (h2 : (2 : 𝕜) ≠ 0)
    (A AD J : Matrix n n 𝕜)
    (hcomm : A * AD = AD * A)
    (hrefl : AD * A * AD = AD)
    (hidx2 : A * A * (1 - A * AD) = 0)
    (hJ : J.transpose = -J)
    (hHam : J * A + A.transpose * J = 0)
    (hJ_nondegenerate : ∀ x : n → 𝕜,
      (∀ y : n → 𝕜, dotProduct x (J.mulVec y) = 0) → x = 0)
    (q p v : n → 𝕜) (μ c : 𝕜)
    (hq : A.mulVec q = 0) (hp : A.mulVec p = μ • q) (hω : dotProduct q (J.mulVec p) = 1) :
    let N := A * (1 - A * AD)
    let pTilde := p + c • q + (A * AD).mulVec v
    N.mulVec pTilde = μ • q ∧ dotProduct (N.mulVec pTilde) (J.mulVec pTilde) = μ := by
  intro N pTilde
  let S := matrixSymplecticIndex2Drazin h2 A AD J hcomm hrefl hidx2 hJ hHam hJ_nondegenerate
  have hN_eq : ∀ z, S.Nrad z = N.mulVec z := by
    intro z
    calc S.Nrad z
        = A.mulVec (z - A.mulVec (AD.mulVec z)) := rfl
      _ = A.mulVec ((1 - A * AD).mulVec z) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_mulVec_mulVec]
      _ = (A * (1 - A * AD)).mulVec z := dotProduct_mulVec_mulVec A (1 - A * AD) z
  have hP_eq : S.Pcore v = (A * AD).mulVec v :=
    dotProduct_mulVec_mulVec A AD v
  have hω_eq : ∀ x y, S.ω x y = dotProduct x (J.mulVec y) := fun _ _ => rfl
  have hres := S.invInertia_contaminated q p μ c v hq hp hω
  dsimp only [pTilde] at hres ⊢
  rw [hN_eq, hP_eq, hω_eq] at hres
  exact hres

/-- Matrix-level multi-mode gauge/core contamination invariance. The certificate is
    conditional on actual cranking equations `A uₐ = qₐ` and zero-mode equations
    `A kₐ = 0`; it does not construct these responses from an RHB calculation. -/
theorem matrix_thoulessValatin_contaminated {ι : Type*}
    (h2 : (2 : 𝕜) ≠ 0)
    (A AD J : Matrix n n 𝕜)
    (hcomm : A * AD = AD * A)
    (hrefl : AD * A * AD = AD)
    (hidx2 : A * A * (1 - A * AD) = 0)
    (hJ : J.transpose = -J)
    (hHam : J * A + A.transpose * J = 0)
    (hJ_nondegenerate : ∀ x : n → 𝕜,
      (∀ y : n → 𝕜, dotProduct x (J.mulVec y) = 0) → x = 0)
    (q u k v : ι → n → 𝕜)
    (hq : ∀ a, A.mulVec (q a) = 0)
    (hu : ∀ a, A.mulVec (u a) = q a)
    (hk : ∀ a, A.mulVec (k a) = 0) (a b : ι) :
    let N := A * (1 - A * AD)
    let uTilde := fun i => u i + k i + (A * AD).mulVec (v i)
    N.mulVec (uTilde a) = q a ∧
      dotProduct (N.mulVec (uTilde a)) (J.mulVec (uTilde b)) =
        dotProduct (q a) (J.mulVec (u b)) := by
  intro N uTilde
  let S := matrixSymplecticIndex2Drazin h2 A AD J hcomm hrefl hidx2 hJ hHam hJ_nondegenerate
  have hN_eq : ∀ z, S.Nrad z = N.mulVec z := by
    intro z
    calc S.Nrad z
        = A.mulVec (z - A.mulVec (AD.mulVec z)) := rfl
      _ = A.mulVec ((1 - A * AD).mulVec z) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_mulVec_mulVec]
      _ = (A * (1 - A * AD)).mulVec z := dotProduct_mulVec_mulVec A (1 - A * AD) z
  have hP_eq : ∀ z, S.Pcore z = (A * AD).mulVec z :=
    dotProduct_mulVec_mulVec A AD
  have hω_eq : ∀ x y, S.ω x y = dotProduct x (J.mulVec y) := fun _ _ => rfl
  have hres := S.thoulessValatin_contaminated q u k v hq hu hk a b
  dsimp only [uTilde] at hres ⊢
  simp only [hN_eq, hP_eq, hω_eq] at hres
  exact hres

/-- Direct matrix-level symmetry of the multi-mode Thouless--Valatin inertia tensor
    `I_{ab} = q_aᵀ J u_b` for any cranking responses `A u_a = q_a`. -/
theorem matrix_thoulessValatin_symm
    (h2 : (2 : 𝕜) ≠ 0)
    (A AD J : Matrix n n 𝕜)
    (hcomm : A * AD = AD * A)
    (hrefl : AD * A * AD = AD)
    (hidx2 : A * A * (1 - A * AD) = 0)
    (hJ : J.transpose = -J)
    (hHam : J * A + A.transpose * J = 0)
    (hJ_nondegenerate : ∀ x : n → 𝕜,
      (∀ y : n → 𝕜, dotProduct x (J.mulVec y) = 0) → x = 0)
    {ι : Type*} (q u : ι → n → 𝕜) (hu : ∀ a, A.mulVec (u a) = q a) (a b : ι) :
    dotProduct (q a) (J.mulVec (u b)) = dotProduct (q b) (J.mulVec (u a)) := by
  let S := matrixSymplecticIndex2Drazin h2 A AD J hcomm hrefl hidx2 hJ hHam hJ_nondegenerate
  exact S.thoulessValatin_symm q u hu a b

end MatrixDrazinGlue

section Jordan2MoorePenroseContrast

/-- Canonical 2×2 index-2 Goldstone Jordan block `[[0, μ], [0, 0]]`. -/
def jordan2 (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then μ else 0

/-- Moore--Penrose pseudoinverse `[[0, 0], [μ⁻¹, 0]]` of `jordan2 μ`. -/
noncomputable def jordan2MP (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then μ⁻¹ else 0

/-- The zero matrix is the canonical Drazin inverse of the nilpotent Goldstone
    Jordan block. The parameter `2` is an upper bound on the Drazin index. -/
theorem jordan2_drazin_witness (μ : ℝ) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse (jordan2 μ) 0 2 := by
  have hsq : jordan2 μ * jordan2 μ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2, Matrix.mul_apply]
  refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
  · simp
  · simp
  · rw [show (2 + 1 : ℕ) = 3 by norm_num]
    simp [pow_succ, hsq]

/-- The displayed real matrix is a witness for the repository's native four-equation
    Moore--Penrose predicate; the star equations use the real-matrix adjoint. -/
theorem jordan2_moorePenrose_witness (μ : ℝ) (hμ : μ ≠ 0) :
    InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse (jordan2 μ) (jordan2MP μ) := by
  refine InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hμ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hμ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2, jordan2MP, Matrix.mul_apply, mul_inv_cancel₀ hμ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2, jordan2MP, Matrix.mul_apply]

/-- Why Drazin beats Moore--Penrose on index-2 Goldstone blocks:
    (1) `J₂(μ)² = 0` and the zero matrix is its canonical Drazin inverse, so `Q_rad = I`
    keeps the 2D block intact; (2) `J₂(μ)⁺` satisfies the native Moore--Penrose predicate,
    yet its projector `J₂ J₂⁺` fails to
        commute with `J₂`, cutting across the Goldstone--inertia eigenspace. -/
theorem jordan2_moorePenrose_vs_drazin (μ : ℝ) (hμ : μ ≠ 0) :
    jordan2 μ * jordan2 μ = 0 ∧
    InfoGeometry.Canonical.Drazin.IsDrazinInverse (jordan2 μ) 0 2 ∧
    InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse (jordan2 μ) (jordan2MP μ) ∧
    jordan2 μ * (jordan2 μ * jordan2MP μ) ≠ (jordan2 μ * jordan2MP μ) * jordan2 μ := by
  refine ⟨?_, jordan2_drazin_witness μ, jordan2_moorePenrose_witness μ hμ, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [jordan2, Matrix.mul_apply]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hμ] at h01
    exact hμ h01.symm

end Jordan2MoorePenroseContrast

def j2Mat : Matrix (Fin 2) (Fin 2) ℝ := jordan2 1
noncomputable def j2MPMat : Matrix (Fin 2) (Fin 2) ℝ := jordan2MP 1

theorem jordan2_real_noncomm : j2Mat * j2MPMat ≠ j2MPMat * j2Mat := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [j2Mat, j2MPMat, jordan2, jordan2MP, Matrix.mul_apply] at h00

/-- Constructive non-zero witness for `SymplecticIndex2Drazin ℝ (Fin 2 → ℝ)` via `jordan2 1`. -/
noncomputable def SymplecticIndex2Drazin.trivialReal : SymplecticIndex2Drazin ℝ (Fin 2 → ℝ) :=
  matrixSymplecticIndex2Drazin
    (by norm_num)
    (jordan2 1)
    0
    (Matrix.of fun i j => if i = 0 ∧ j = 1 then (1 : ℝ) else if i = 1 ∧ j = 0 then -1 else 0)
    (by simp)
    (by simp)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jordan2, Matrix.mul_apply])
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [jordan2, Matrix.mul_apply, Function.swap])
    (by
      intro x hx
      have h0 := hx ![0, 1]
      have h1 := hx ![1, 0]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h0 h1
      ext i
      fin_cases i
      · exact h0
      · exact neg_eq_zero.mp (by simpa using h1))

section AbstractProjectorObstruction

/-- For an idempotent `P` with `range P = range M`, commuting with `M` is equivalent
    to `ker P ≤ ker M` (valid over any commutative ring). -/
theorem projector_comm_of_range_eq_iff_ker_le
    {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (M P : Module.End 𝕜 V) (hP : P.comp P = P)
    (hR : LinearMap.range P = LinearMap.range M) :
    M.comp P = P.comp M ↔ LinearMap.ker P ≤ LinearMap.ker M := by
  have hPM : P.comp M = M := by
    ext x
    have hx : M x ∈ LinearMap.range P := hR ▸ ⟨x, rfl⟩
    rcases hx with ⟨y, hy⟩
    change P (M x) = M x
    rw [← hy]
    exact congrArg (fun f : Module.End 𝕜 V => f y) hP
  constructor
  · intro hcomm x hx
    have hMP : M.comp P = M := hcomm.trans hPM
    have hPx : P x = 0 := hx
    change M x = 0
    calc
      M x = M (P x) := (congrArg (fun f : Module.End 𝕜 V => f x) hMP).symm
      _ = 0 := by rw [hPx, map_zero]
  · intro hle
    rw [hPM]
    ext x
    have hker : x - P x ∈ LinearMap.ker P := by
      change P (x - P x) = 0
      have hPx : P (P x) = P x := congrArg (fun f : Module.End 𝕜 V => f x) hP
      rw [map_sub, hPx, sub_self]
    have hMx : M (x - P x) = 0 := hle hker
    rw [map_sub, sub_eq_zero] at hMx
    exact hMx.symm

/-- Any left-inverse projector (`M ∘ P = M`) whose kernel equals `ker M` cannot commute
    with `M` when `ker M ∩ range M ≠ ⊥` (valid in arbitrary dimension). -/
theorem leftInv_projector_not_commute_of_ker_inter_range_ne_bot
    {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (M P : Module.End 𝕜 V) (hMP : M.comp P = M)
    (hker : LinearMap.ker P = LinearMap.ker M)
    (hOverlap : LinearMap.ker M ⊓ LinearMap.range M ≠ ⊥) :
    M.comp P ≠ P.comp M := by
  intro hcomm
  obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hOverlap
  obtain ⟨hq_ker, u, hu⟩ := hq_mem
  have hPq : P q = 0 := by
    change q ∈ LinearMap.ker P
    rw [hker]
    exact hq_ker
  have h1 : M (P u) = q := by
    calc
      M (P u) = M u := congrArg (fun f : Module.End 𝕜 V => f u) hMP
      _ = q := hu
  have h2 : P (M u) = 0 := by
    rw [hu, hPq]
  have h12 : M (P u) = P (M u) := congrArg (fun f : Module.End 𝕜 V => f u) hcomm
  exact hq_ne (h1.symm.trans (h12.trans h2))

/-- A nonzero square-zero operator cannot commute with any projector onto its range
    (valid in arbitrary dimension). -/
theorem sq_zero_projector_range_not_commute
    {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (M P : Module.End 𝕜 V) (hM2 : M.comp M = 0) (hMne : M ≠ 0)
    (hP : P.comp P = P) (hR : LinearMap.range P = LinearMap.range M) :
    M.comp P ≠ P.comp M := by
  intro hcomm
  have hMP0 : M.comp P = 0 := by
    ext x
    have hx : P x ∈ LinearMap.range M := hR ▸ ⟨x, rfl⟩
    rcases hx with ⟨y, hy⟩
    change M (P x) = 0
    rw [← hy]
    exact congrArg (fun f : Module.End 𝕜 V => f y) hM2
  have hPM : P.comp M = M := by
    ext x
    have hx : M x ∈ LinearMap.range P := hR ▸ ⟨x, rfl⟩
    rcases hx with ⟨y, hy⟩
    change P (M x) = M x
    rw [← hy]
    exact congrArg (fun f : Module.End 𝕜 V => f y) hP
  exact hMne (hPM.symm.trans (hcomm.symm.trans hMP0))

/-- For an index-2 Drazin operator `D` in arbitrary dimension, no projector onto `range M`
    can commute with `M` whenever `ker M ∩ range M ≠ ⊥`. -/
theorem Index2Drazin.projector_range_not_commute_of_ker_inter_range_ne_bot
    {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (D : Index2Drazin 𝕜 V) (P : Module.End 𝕜 V)
    (hP : P.comp P = P)
    (hR : LinearMap.range P = LinearMap.range D.M)
    (hOverlap : LinearMap.ker D.M ⊓ LinearMap.range D.M ≠ ⊥) :
    D.M.comp P ≠ P.comp D.M := by
  intro hcomm
  obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hOverlap
  obtain ⟨hq_ker, u, hu⟩ := hq_mem
  have hPq : P q = q := by
    have hq_rangeP : q ∈ LinearMap.range P := hR ▸ ⟨u, hu⟩
    rcases hq_rangeP with ⟨y, hy⟩
    rw [← hy]
    exact congrArg (fun f : Module.End 𝕜 V => f y) hP
  have hM2u : D.M (D.M u) = 0 := by
    rw [hu]
    exact hq_ker
  have hPu_rangeM : P u ∈ LinearMap.range D.M := hR ▸ ⟨u, rfl⟩
  rcases hPu_rangeM with ⟨w, hw⟩
  have hc1 : D.M (P u) = P (D.M u) := congrArg (fun f : Module.End 𝕜 V => f u) hcomm
  have hc2 : D.M (P (D.M u)) = P (D.M (D.M u)) :=
    congrArg (fun f : Module.End 𝕜 V => f (D.M u)) hcomm
  have hM3w : D.M (D.M (D.M w)) = 0 := by
    calc
      D.M (D.M (D.M w)) = D.M (D.M (P u)) := by rw [hw]
      _ = D.M (P (D.M u)) := by rw [hc1]
      _ = P (D.M (D.M u)) := hc2
      _ = 0 := by rw [hM2u, map_zero]
  have hM2w_mem_range : D.M (D.M w) ∈ LinearMap.range (D.M.comp D.M) := ⟨w, rfl⟩
  have hM2w_mem_ker : D.M (D.M w) ∈ LinearMap.ker (D.M.comp D.M) := by
    change D.M (D.M (D.M (D.M w))) = 0
    rw [hM3w, map_zero]
  have hM2w : D.M (D.M w) = 0 :=
    (Submodule.disjoint_def.mp D.isCompl_range_M_sq_ker_M_sq.disjoint) _
      hM2w_mem_range hM2w_mem_ker
  have hPMu : P (D.M u) = 0 := by
    calc
      P (D.M u) = D.M (P u) := (congrArg (fun f : Module.End 𝕜 V => f u) hcomm).symm
      _ = D.M (D.M w) := by rw [hw]
      _ = 0 := hM2w
  rw [hu, hPq] at hPMu
  exact hq_ne hPMu

/-- In finite dimensions, NO projector onto `range M` commutes with `M` whenever
    `ker M ∩ range M ≠ ⊥`. -/
theorem projector_range_not_commute_of_ker_inter_range_ne_bot
    {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (M P : Module.End 𝕜 V)
    (hP : P.comp P = P)
    (hR : LinearMap.range P = LinearMap.range M)
    (hOverlap : LinearMap.ker M ⊓ LinearMap.range M ≠ ⊥) :
    M.comp P ≠ P.comp M := by
  intro hcomm
  have hle : LinearMap.ker P ≤ LinearMap.ker M :=
    (projector_comm_of_range_eq_iff_ker_le M P hP hR).mp hcomm
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hx
      have hPy : P (P y) = P y := congrArg (fun f : Module.End 𝕜 V => f y) hP
      have hPx : P (P y) = 0 := hx
      exact hPy.symm.trans hPx
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = P x + (x - P x) := (add_sub_cancel (P x) x).symm
      rw [hx]
      refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      change P (x - P x) = 0
      have hPx : P (P x) = P x := congrArg (fun f : Module.End 𝕜 V => f x) hP
      rw [map_sub, hPx, sub_self]
  have hfinP : Module.finrank 𝕜 (LinearMap.range P) + Module.finrank 𝕜 (LinearMap.ker P) =
      Module.finrank 𝕜 V := Submodule.finrank_add_eq_of_isCompl hcompl
  have hfinM : Module.finrank 𝕜 (LinearMap.range M) + Module.finrank 𝕜 (LinearMap.ker M) =
      Module.finrank 𝕜 V := LinearMap.finrank_range_add_finrank_ker M
  rw [hR] at hfinP
  have hker_fin : Module.finrank 𝕜 (LinearMap.ker P) = Module.finrank 𝕜 (LinearMap.ker M) :=
    Nat.add_left_cancel (hfinP.trans hfinM.symm)
  have hker_eq : LinearMap.ker P = LinearMap.ker M :=
    Submodule.eq_of_le_of_finrank_eq hle hker_fin
  apply hOverlap
  rw [← hker_eq, ← hR, inf_comm]
  exact hcompl.disjoint.eq_bot

/-- Neither `{1}`-inverse projector `M X` nor `X M` commutes with `M` when
    `ker M ∩ range M ≠ ⊥` (applies to every Moore--Penrose inverse `X`). -/
theorem matrix_gInv_projectors_not_commute
    {𝕜 : Type*} [Field 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
    (M X : Matrix n n 𝕜) (h1 : M * X * M = M)
    (hOverlap : LinearMap.ker (mulVecLinear M) ⊓ LinearMap.range (mulVecLinear M) ≠ ⊥) :
    M * (M * X) ≠ (M * X) * M ∧ M * (X * M) ≠ (X * M) * M := by
  have hidem1 : (mulVecLinear (M * X)).comp (mulVecLinear (M * X)) = mulVecLinear (M * X) := by
    rw [mulVecLinear_mul]
    congr 1
    calc
      (M * X) * (M * X) = (M * X * M) * X := by noncomm_ring
      _ = M * X := by rw [h1]
  have hrange1 : LinearMap.range (mulVecLinear (M * X)) = LinearMap.range (mulVecLinear M) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨X.mulVec v, ?_⟩
      change M.mulVec (X.mulVec v) = (M * X).mulVec v
      exact dotProduct_mulVec_mulVec M X v
    · rintro _ ⟨v, rfl⟩
      refine ⟨M.mulVec v, ?_⟩
      change (M * X).mulVec (M.mulVec v) = M.mulVec v
      rw [dotProduct_mulVec_mulVec, h1]
  have hMP : (mulVecLinear M).comp (mulVecLinear (X * M)) = mulVecLinear M := by
    rw [mulVecLinear_mul, ← mul_assoc, h1]
  have hker2 : LinearMap.ker (mulVecLinear (X * M)) = LinearMap.ker (mulVecLinear M) := by
    ext v
    constructor
    · intro hv
      change M.mulVec v = 0
      have hv' : (X * M).mulVec v = 0 := hv
      calc
        M.mulVec v = (M * X * M).mulVec v := by rw [h1]
        _ = (M * (X * M)).mulVec v := by rw [mul_assoc]
        _ = M.mulVec ((X * M).mulVec v) := (dotProduct_mulVec_mulVec M (X * M) v).symm
        _ = 0 := by rw [hv']; exact Matrix.mulVec_zero M
    · intro hv
      change (X * M).mulVec v = 0
      have hv' : M.mulVec v = 0 := hv
      rw [← dotProduct_mulVec_mulVec, hv']
      exact Matrix.mulVec_zero X
  constructor
  · intro h
    apply projector_range_not_commute_of_ker_inter_range_ne_bot
      (mulVecLinear M) (mulVecLinear (M * X)) hidem1 hrange1 hOverlap
    rw [mulVecLinear_mul, mulVecLinear_mul, h]
  · intro h
    apply leftInv_projector_not_commute_of_ker_inter_range_ne_bot
      (mulVecLinear M) (mulVecLinear (X * M)) hMP hker2 hOverlap
    rw [mulVecLinear_mul, mulVecLinear_mul, h]

/-- In a finite-dimensional inner product space, the orthogonal projector
    `starProjection (range M)` fails to commute with `M` whenever `ker M ∩ range M ≠ ⊥`. -/
theorem orthogonal_projector_range_not_commute_of_ker_inter_range_ne_bot
    {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (M : Module.End 𝕜 V)
    (hOverlap : LinearMap.ker M ⊓ LinearMap.range M ≠ ⊥) :
    M.comp (LinearMap.range M).starProjection.toLinearMap ≠
      (LinearMap.range M).starProjection.toLinearMap.comp M := by
  let P : Module.End 𝕜 V := (LinearMap.range M).starProjection.toLinearMap
  have hP : P.comp P = P := by
    ext x
    change (LinearMap.range M).starProjection ((LinearMap.range M).starProjection x) =
      (LinearMap.range M).starProjection x
    exact Submodule.starProjection_mem_subspace_eq_self
      ⟨(LinearMap.range M).starProjection x,
        Submodule.starProjection_apply_mem (LinearMap.range M) x⟩
  have hR : LinearMap.range P = LinearMap.range M := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Submodule.starProjection_apply_mem (LinearMap.range M) y
    · intro hx
      refine ⟨x, ?_⟩
      exact Submodule.starProjection_mem_subspace_eq_self ⟨x, hx⟩
  exact projector_range_not_commute_of_ker_inter_range_ne_bot M P hP hR hOverlap

end AbstractProjectorObstruction

section BlockRPASymplectic

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Block QRPA matrix `[[A, B], [-conj B, -conj A]]`. -/
def rpaMatrix (A B : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks A B (-B.map (starRingEnd ℂ)) (-A.map (starRingEnd ℂ))

/-- Krein fundamental symmetry `J = [[I, 0], [0, -I]]`. -/
def rpaMetric (n : Type*) [Fintype n] [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (1 : Matrix n n ℂ) 0 0 (-1 : Matrix n n ℂ)

/-- Canonical symplectic form `Ω = [[0, I], [-I, 0]]`. -/
def rpaSympForm (n : Type*) [Fintype n] [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (0 : Matrix n n ℂ) 1 (-1) 0

theorem rpaMetric_conjTranspose : (rpaMetric n)ᴴ = rpaMetric n := by
  dsimp [rpaMetric]
  rw [Matrix.fromBlocks_conjTranspose]
  simp

theorem rpaMetric_sq : rpaMetric n * rpaMetric n = 1 := by
  dsimp [rpaMetric]
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- The stability matrix `J * M_RPA` is Hermitian when `Aᴴ = A` and `Bᵀ = B`. -/
theorem rpaMetric_mul_rpaMatrix_hermitian (A B : Matrix n n ℂ)
    (hA : Aᴴ = A) (hB : Bᵀ = B) :
    (rpaMetric n * rpaMatrix A B)ᴴ = rpaMetric n * rpaMatrix A B := by
  have hmul : rpaMetric n * rpaMatrix A B =
      Matrix.fromBlocks A B (B.map (starRingEnd ℂ)) (A.map (starRingEnd ℂ)) := by
    dsimp [rpaMetric, rpaMatrix]
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [hmul, Matrix.fromBlocks_conjTranspose]
  have h1 : (B.map (starRingEnd ℂ))ᴴ = B := by
    ext i j
    have hBij : B i j = B j i := congrFun (congrFun hB j) i
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply, star_star]
    exact hBij.symm
  have h2 : Bᴴ = B.map (starRingEnd ℂ) := by
    ext i j
    have hBij : B i j = B j i := congrFun (congrFun hB j) i
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply]
    exact congrArg star hBij.symm
  have h3 : (A.map (starRingEnd ℂ))ᴴ = A.map (starRingEnd ℂ) := by
    ext i j
    have hAij : star (A j i) = A i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
    have hAji : star (A i j) = A j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA j) i
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, starRingEnd_apply, star_star]
    exact hAji.symm
  rw [hA, h1, h2, h3]

/-- `M_RPA` is Krein-self-adjoint: `J * M_RPA - M_RPAᴴ * J = 0`. -/
theorem rpaMatrix_krein_selfAdjoint (A B : Matrix n n ℂ)
    (hA : Aᴴ = A) (hB : Bᵀ = B) :
    rpaMetric n * rpaMatrix A B - (rpaMatrix A B)ᴴ * rpaMetric n = 0 := by
  have hH := rpaMetric_mul_rpaMatrix_hermitian A B hA hB
  have hconj : (rpaMetric n * rpaMatrix A B)ᴴ = (rpaMatrix A B)ᴴ * rpaMetric n := by
    rw [Matrix.conjTranspose_mul, rpaMetric_conjTranspose]
  rw [← hconj, hH, sub_self]

/-- The time-evolution generator `i M_RPA` is Krein-skew-adjoint:
    `J * (i M_RPA) + (i M_RPA)ᴴ * J = 0`. -/
theorem i_smul_rpaMatrix_krein_skew (A B : Matrix n n ℂ)
    (hA : Aᴴ = A) (hB : Bᵀ = B) :
    rpaMetric n * (Complex.I • rpaMatrix A B) +
      (Complex.I • rpaMatrix A B)ᴴ * rpaMetric n = 0 := by
  have hK := rpaMatrix_krein_selfAdjoint A B hA hB
  have hEq : rpaMetric n * rpaMatrix A B = (rpaMatrix A B)ᴴ * rpaMetric n := sub_eq_zero.mp hK
  have hI : star Complex.I = -Complex.I := by simp
  rw [Matrix.mul_smul, Matrix.conjTranspose_smul, hI, Matrix.smul_mul, neg_smul, ← hEq,
    add_neg_cancel]

theorem rpaSympForm_transpose : (rpaSympForm n)ᵀ = -rpaSympForm n := by
  dsimp [rpaSympForm]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  simp

/-- `M_RPA` is infinitesimally symplectic with respect to `Ω`: `Ω * M_RPA + M_RPAᵀ * Ω = 0`. -/
theorem rpaMatrix_infinitesimal_symplectic (A B : Matrix n n ℂ)
    (hA : Aᴴ = A) (hB : Bᵀ = B) :
    rpaSympForm n * rpaMatrix A B + (rpaMatrix A B)ᵀ * rpaSympForm n = 0 := by
  have hAT : Aᵀ = A.map (starRingEnd ℂ) := by
    ext i j
    have hAji : star (A i j) = A j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA j) i
    simp only [Matrix.transpose_apply, Matrix.map_apply, starRingEnd_apply]
    exact hAji.symm
  have hBT : (B.map (starRingEnd ℂ))ᵀ = B.map (starRingEnd ℂ) := by
    ext i j
    have hBij : B i j = B j i := congrFun (congrFun hB j) i
    simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg (starRingEnd ℂ) hBij.symm
  have hAstarT : (A.map (starRingEnd ℂ))ᵀ = A := by
    ext i j
    have hAij : star (A j i) = A i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA i) j
    exact hAij
  have hL : rpaSympForm n * rpaMatrix A B =
      Matrix.fromBlocks (-B.map (starRingEnd ℂ)) (-A.map (starRingEnd ℂ)) (-A) (-B) := by
    dsimp [rpaSympForm, rpaMatrix]
    rw [Matrix.fromBlocks_multiply]
    simp
  have hR : (rpaMatrix A B)ᵀ * rpaSympForm n =
      Matrix.fromBlocks (B.map (starRingEnd ℂ)) (A.map (starRingEnd ℂ)) A B := by
    dsimp [rpaSympForm, rpaMatrix]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [hB, hAT, hBT, hAstarT]
  rw [hL, hR, Matrix.fromBlocks_add, neg_add_cancel, neg_add_cancel, neg_add_cancel,
    neg_add_cancel]
  ext i j
  cases i <;> cases j <;> simp

/-- Explicit T16 non-commutativity witness on `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ`. -/
theorem rpaMetric_rpaSympForm_noncomm :
    rpaMetric (Fin 2) * rpaSympForm (Fin 2) ≠ rpaSympForm (Fin 2) * rpaMetric (Fin 2) := by
  intro h
  have h0 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  simp [rpaMetric, rpaSympForm, Matrix.fromBlocks_multiply] at h0
  norm_num at h0

end BlockRPASymplectic

section DikinEllipsoidFlatness

namespace SymplecticIndex2Drazin

/-- Shifting by any Goldstone zero mode `c • q` (`M q = 0`) leaves the stability
    Hessian quadratic form `S.stab x x = ω(M x, x)` strictly invariant. -/
theorem stab_add_ker {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (S : SymplecticIndex2Drazin 𝕜 V) (x q : V) (c : 𝕜) (hq : S.M q = 0) :
    S.stab (x + c • q) (x + c • q) = S.stab x x := by
  have hM : S.M (x + c • q) = S.M x := by
    rw [map_add, map_smul, hq, smul_zero, add_zero]
  have hω : S.ω (S.M x) q = 0 := by
    rw [S.ω_M_left x q, hq, map_zero, neg_zero]
  dsimp [stab]
  rw [hM, map_add, map_smul, hω, smul_zero, add_zero]

/-- Real Dikin ellipsoid of radius `r` centered at `x` for the stability Hessian
    `S.stab`. -/
def dikinEllipsoid {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SymplecticIndex2Drazin ℝ V) (x : V) (r : ℝ) : Set V :=
  { y : V | S.stab (y - x) (y - x) ≤ r ^ 2 }

/-- Cylindrical flatness of the Dikin ellipsoid along any Goldstone zero mode `q`
    (`M q = 0`): shifting by arbitrary amplitude `c : ℝ` leaves `S.stab` invariant
    and preserves membership in `dikinEllipsoid S x₀ r`. -/
theorem dikin_flat_along_radical {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : SymplecticIndex2Drazin ℝ V) (x₀ x q : V) (c r : ℝ) (hq : S.M q = 0) :
    S.stab (x + c • q) (x + c • q) = S.stab x x ∧
      (x ∈ dikinEllipsoid S x₀ r → x + c • q ∈ dikinEllipsoid S x₀ r) := by
  refine ⟨S.stab_add_ker x q c hq, ?_⟩
  intro hx
  change S.stab ((x + c • q) - x₀) ((x + c • q) - x₀) ≤ r ^ 2
  rw [add_sub_right_comm, S.stab_add_ker (x - x₀) q c hq]
  exact hx

end SymplecticIndex2Drazin

end DikinEllipsoidFlatness

section HyperpowerInvariance

open scoped BigOperators

section RingHyperpower

variable {R : Type*} [Ring R]

/-- Single `p`-th order hyperpower step `X ↦ X * ∑ j ∈ Finset.range p, (1 - M * X) ^ j`. -/
def hyperpowerStep (p : ℕ) (M X : R) : R :=
  X * ∑ j ∈ Finset.range p, (1 - M * X) ^ j

/-- `m`-fold `p`-th order hyperpower iteration starting from `X₀`. -/
def hyperpowerIter (p : ℕ) (M X₀ : R) (m : ℕ) : R :=
  Nat.rec X₀ (fun _ acc => hyperpowerStep p M acc) m

@[simp]
theorem hyperpowerIter_zero (p : ℕ) (M X₀ : R) :
    hyperpowerIter p M X₀ 0 = X₀ := rfl

@[simp]
theorem hyperpowerIter_succ (p : ℕ) (M X₀ : R) (m : ℕ) :
    hyperpowerIter p M X₀ (m + 1) = hyperpowerStep p M (hyperpowerIter p M X₀ m) := rfl

/-- Right residual decays as the `p`-th power under one hyperpower step:
    `1 - M * hyperpowerStep p M X = (1 - M * X) ^ p`. -/
theorem hyperpowerStep_residual_pow (p : ℕ) (M X : R) :
    1 - M * hyperpowerStep p M X = (1 - M * X) ^ p := by
  induction p with
  | zero =>
    simp [hyperpowerStep]
  | succ p ih =>
    unfold hyperpowerStep at ih ⊢
    rw [Finset.sum_range_succ, mul_add, mul_add]
    have hsplit :
        1 - (M * (X * ∑ j ∈ Finset.range p, (1 - M * X) ^ j) + M * (X * (1 - M * X) ^ p)) =
          (1 - M * (X * ∑ j ∈ Finset.range p, (1 - M * X) ^ j)) - M * X * (1 - M * X) ^ p := by
      noncomm_ring
    rw [hsplit, ih]
    calc
      (1 - M * X) ^ p - M * X * (1 - M * X) ^ p
          = (1 - M * X) * (1 - M * X) ^ p := by noncomm_ring
      _ = (1 - M * X) ^ (p + 1) := by rw [← pow_succ']

private lemma hyperpower_shift_pow (M X : R) :
    ∀ j : ℕ, X * (1 - M * X) ^ j = (1 - X * M) ^ j * X
  | 0 => by simp
  | j + 1 => by
    calc
      X * (1 - M * X) ^ (j + 1)
          = (X * (1 - M * X) ^ j) * (1 - M * X) := by rw [pow_succ, mul_assoc]
      _ = ((1 - X * M) ^ j * X) * (1 - M * X) := by rw [hyperpower_shift_pow M X j]
      _ = (1 - X * M) ^ j * (X * (1 - M * X)) := by rw [mul_assoc]
      _ = (1 - X * M) ^ j * ((1 - X * M) * X) := by
            congr 1
            noncomm_ring
      _ = ((1 - X * M) ^ j * (1 - X * M)) * X := by rw [mul_assoc]
      _ = (1 - X * M) ^ (j + 1) * X := by rw [← pow_succ]

/-- Right-annihilation invariance: `X * Q = 0 → hyperpowerStep p M X * Q = 0`. -/
theorem hyperpowerStep_mul_eq_zero (p : ℕ) {M X Q : R} (hXQ : X * Q = 0) :
    hyperpowerStep p M X * Q = 0 := by
  have hshift :
      hyperpowerStep p M X = (∑ j ∈ Finset.range p, (1 - X * M) ^ j) * X := by
    unfold hyperpowerStep
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hyperpower_shift_pow M X j
  rw [hshift, mul_assoc, hXQ, mul_zero]

/-- Left-annihilation invariance: `Q * X = 0 → Q * hyperpowerStep p M X = 0`. -/
theorem mul_hyperpowerStep_eq_zero (p : ℕ) {M X Q : R} (hQX : Q * X = 0) :
    Q * hyperpowerStep p M X = 0 := by
  unfold hyperpowerStep
  rw [← mul_assoc, hQX, zero_mul]

/-- Commutation invariance: `M * X = X * M → M * hyperpowerStep p M X = hyperpowerStep p M X * M`. -/
theorem hyperpowerStep_comm (p : ℕ) {M X : R} (hcomm : M * X = X * M) :
    M * hyperpowerStep p M X = hyperpowerStep p M X * M := by
  have hpow : ∀ j : ℕ, M * (1 - M * X) ^ j = (1 - M * X) ^ j * M := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep : M * (1 - M * X) = (1 - M * X) * M := by
        calc
          M * (1 - M * X) = M - M * (M * X) := by noncomm_ring
          _ = M - M * (X * M) := by rw [hcomm]
          _ = (1 - M * X) * M := by noncomm_ring
      calc
        M * (1 - M * X) ^ (j + 1)
            = (M * (1 - M * X) ^ j) * (1 - M * X) := by rw [pow_succ, mul_assoc]
        _ = ((1 - M * X) ^ j * M) * (1 - M * X) := by rw [ih]
        _ = (1 - M * X) ^ j * (M * (1 - M * X)) := by rw [mul_assoc]
        _ = (1 - M * X) ^ j * ((1 - M * X) * M) := by rw [hstep]
        _ = ((1 - M * X) ^ j * (1 - M * X)) * M := by rw [← mul_assoc]
        _ = (1 - M * X) ^ (j + 1) * M := by rw [← pow_succ]
  have hsum :
      M * ∑ j ∈ Finset.range p, (1 - M * X) ^ j =
        (∑ j ∈ Finset.range p, (1 - M * X) ^ j) * M := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => hpow j
  unfold hyperpowerStep
  calc
    M * (X * ∑ j ∈ Finset.range p, (1 - M * X) ^ j)
        = (M * X) * ∑ j ∈ Finset.range p, (1 - M * X) ^ j := by rw [mul_assoc]
    _ = (X * M) * ∑ j ∈ Finset.range p, (1 - M * X) ^ j := by rw [hcomm]
    _ = X * (M * ∑ j ∈ Finset.range p, (1 - M * X) ^ j) := by rw [mul_assoc]
    _ = X * ((∑ j ∈ Finset.range p, (1 - M * X) ^ j) * M) := by rw [hsum]
    _ = (X * ∑ j ∈ Finset.range p, (1 - M * X) ^ j) * M := by rw [mul_assoc]

/-- Iterative invariance of right/left annihilation and commutation along `hyperpowerIter`. -/
theorem hyperpowerIter_invariance (p : ℕ) {M X₀ Q : R}
    (hXQ : X₀ * Q = 0) (hQX : Q * X₀ = 0) (hcomm : M * X₀ = X₀ * M) :
    ∀ m : ℕ,
      hyperpowerIter p M X₀ m * Q = 0 ∧
      Q * hyperpowerIter p M X₀ m = 0 ∧
      M * hyperpowerIter p M X₀ m = hyperpowerIter p M X₀ m * M := by
  intro m
  induction m with
  | zero => exact ⟨hXQ, hQX, hcomm⟩
  | succ m ih =>
    obtain ⟨ihXQ, ihQX, ihcomm⟩ := ih
    exact ⟨hyperpowerStep_mul_eq_zero p ihXQ,
      mul_hyperpowerStep_eq_zero p ihQX,
      hyperpowerStep_comm p ihcomm⟩

/-- `m`-fold hyperpower residual decays as the `p ^ m`-th power:
    `1 - M * hyperpowerIter p M X₀ m = (1 - M * X₀) ^ (p ^ m)`. -/
theorem hyperpowerIter_residual_pow (p : ℕ) (M X₀ : R) :
    ∀ m : ℕ, 1 - M * hyperpowerIter p M X₀ m = (1 - M * X₀) ^ (p ^ m)
  | 0 => by simp [hyperpowerIter]
  | m + 1 => by
    rw [hyperpowerIter_succ, hyperpowerStep_residual_pow,
      hyperpowerIter_residual_pow p M X₀ m, ← pow_mul, Nat.pow_succ]

end RingHyperpower

section AlgebraPowSeed

/-- Polynomial/power-seed hyperpower invariance for `X₀ = α • M ^ l` with `k ≤ l`
    whenever `M ^ k * Q = 0` and `Q * M ^ k = 0`. -/
theorem hyperpowerIter_invariance_of_pow_seed
    {𝕜 : Type*} [CommRing 𝕜] {R : Type*} [Ring R] [Algebra 𝕜 R]
    (p : ℕ) {M Q : R} {k l : ℕ}
    (hMQ : M ^ k * Q = 0) (hQM : Q * M ^ k = 0) (hkl : k ≤ l)
    (α : 𝕜) (m : ℕ) :
    hyperpowerIter p M (α • M ^ l) m * Q = 0 ∧
    Q * hyperpowerIter p M (α • M ^ l) m = 0 ∧
    M * hyperpowerIter p M (α • M ^ l) m = hyperpowerIter p M (α • M ^ l) m * M := by
  let X₀ : R := α • M ^ l
  have hXQ : X₀ * Q = 0 := by
    have hl : l = (l - k) + k := (Nat.sub_add_cancel hkl).symm
    calc
      (α • M ^ l) * Q = α • (M ^ l * Q) := smul_mul_assoc α (M ^ l) Q
      _ = α • (M ^ ((l - k) + k) * Q) := by rw [← hl]
      _ = α • ((M ^ (l - k) * M ^ k) * Q) := by rw [pow_add]
      _ = α • (M ^ (l - k) * (M ^ k * Q)) := by rw [mul_assoc]
      _ = 0 := by rw [hMQ, mul_zero, smul_zero]
  have hQX : Q * X₀ = 0 := by
    have hl : l = k + (l - k) := (Nat.add_sub_cancel' hkl).symm
    calc
      Q * (α • M ^ l) = α • (Q * M ^ l) := mul_smul_comm α Q (M ^ l)
      _ = α • (Q * M ^ (k + (l - k))) := by rw [← hl]
      _ = α • (Q * (M ^ k * M ^ (l - k))) := by rw [pow_add]
      _ = α • ((Q * M ^ k) * M ^ (l - k)) := by rw [← mul_assoc]
      _ = 0 := by rw [hQM, zero_mul, smul_zero]
  have hcomm : M * X₀ = X₀ * M := by
    calc
      M * (α • M ^ l) = α • (M * M ^ l) := mul_smul_comm α M (M ^ l)
      _ = α • (M ^ (l + 1)) := by rw [← pow_succ']
      _ = α • (M ^ l * M) := by rw [pow_succ]
      _ = (α • M ^ l) * M := (smul_mul_assoc α (M ^ l) M).symm
  exact hyperpowerIter_invariance p hXQ hQX hcomm m

/-- Specialization of hyperpower invariance to an `Index2Drazin` package with
    radical projector `Q = D.Qrad`, index `k = 2`, and seed `X₀ = α • D.M ^ l` (`2 ≤ l`,
    in particular `X₀ = α • D.M ^ 3` for symplectic QRPA). -/
theorem Index2Drazin.hyperpowerIter_rad_invariance
    {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (D : Index2Drazin 𝕜 V) (p : ℕ) {l : ℕ} (hl : 2 ≤ l) (α : 𝕜) (m : ℕ) :
    let X₀ : Module.End 𝕜 V := α • D.M ^ l
    hyperpowerIter p D.M X₀ m * D.Qrad = 0 ∧
    D.Qrad * hyperpowerIter p D.M X₀ m = 0 ∧
    D.M * hyperpowerIter p D.M X₀ m = hyperpowerIter p D.M X₀ m * D.M := by
  have hMQ : D.M ^ 2 * D.Qrad = 0 := by
    simpa only [pow_two, Module.End.mul_eq_comp, Index2Drazin.Qrad, Index2Drazin.Pcore] using
      D.index2
  have hQM_comm : D.Qrad * D.M = D.M * D.Qrad := by
    simpa only [Module.End.mul_eq_comp] using D.Qrad_comp_M
  have hQM : D.Qrad * D.M ^ 2 = 0 := by
    calc
      D.Qrad * D.M ^ 2 = (D.Qrad * D.M) * D.M := by rw [pow_two, mul_assoc]
      _ = (D.M * D.Qrad) * D.M := by rw [hQM_comm]
      _ = D.M * (D.Qrad * D.M) := by rw [mul_assoc]
      _ = D.M * (D.M * D.Qrad) := by rw [hQM_comm]
      _ = D.M ^ 2 * D.Qrad := by rw [pow_two, mul_assoc]
      _ = 0 := hMQ
  exact hyperpowerIter_invariance_of_pow_seed p hMQ hQM hl α m

/-- Core error factorization under one hyperpower step (`1 ≤ p`):
    if `X` annihilates `D.Qrad` on both sides, then
    `D.Pcore - D.M * hyperpowerStep p D.M X = (D.Pcore - D.M * X) ^ p`. -/
theorem Index2Drazin.hyperpowerStep_core_error
    {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (D : Index2Drazin 𝕜 V) (p : ℕ) {X : Module.End 𝕜 V}
    (hXQ : X * D.Qrad = 0) (hQX : D.Qrad * X = 0) (hp : 1 ≤ p) :
    D.Pcore - D.M * hyperpowerStep p D.M X = (D.Pcore - D.M * X) ^ p := by
  have hPaddQ : D.Pcore + D.Qrad = (1 : Module.End 𝕜 V) := by
    simpa only [Module.End.one_eq_id] using D.Pcore_add_Qrad
  have hPM : D.Pcore * D.M = D.M * D.Pcore := by
    simpa only [Module.End.mul_eq_comp] using D.Pcore_comp_M
  have hQM : D.Qrad * D.M = D.M * D.Qrad := by
    simpa only [Module.End.mul_eq_comp] using D.Qrad_comp_M
  have hPeq : D.Pcore = (1 : Module.End 𝕜 V) - D.Qrad := eq_sub_of_add_eq hPaddQ
  have hP_MX : D.Pcore * (D.M * X) = D.M * X := by
    rw [hPeq, sub_mul, one_mul, ← mul_assoc D.Qrad, hQM, mul_assoc, hQX,
      mul_zero, sub_zero]
  have hMX_P : (D.M * X) * D.Pcore = D.M * X := by
    rw [hPeq, mul_sub, mul_one, mul_assoc, hXQ, mul_zero, sub_zero]
  have hP_sub : D.Pcore * (1 - D.M * X) = D.Pcore - D.M * X := by
    rw [mul_sub, mul_one, hP_MX]
  have hsub_P : (D.Pcore - D.M * X) * D.Pcore = D.Pcore - D.M * X := by
    have hPidem : D.Pcore * D.Pcore = D.Pcore := by
      simpa only [Module.End.mul_eq_comp] using D.Pcore_idem
    rw [sub_mul, hPidem, hMX_P]
  have hP_pow : ∀ n : ℕ, 1 ≤ n → D.Pcore * (1 - D.M * X) ^ n = (D.Pcore - D.M * X) ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simpa only [zero_add, pow_one] using hP_sub
      | succ n =>
        calc
          D.Pcore * (1 - D.M * X) ^ (n + 1 + 1)
              = (D.Pcore * (1 - D.M * X) ^ (n + 1)) * (1 - D.M * X) := by
                  rw [pow_succ, mul_assoc]
          _ = (D.Pcore - D.M * X) ^ (n + 1) * (1 - D.M * X) := by
                  rw [ih (Nat.succ_pos n)]
          _ = ((D.Pcore - D.M * X) ^ (n + 1) * D.Pcore) * (1 - D.M * X) := by
                  have hpowP : (D.Pcore - D.M * X) ^ (n + 1) * D.Pcore =
                      (D.Pcore - D.M * X) ^ (n + 1) := by
                    rw [pow_succ (D.Pcore - D.M * X) n, mul_assoc, hsub_P]
                  rw [hpowP]
          _ = (D.Pcore - D.M * X) ^ (n + 1) * (D.Pcore * (1 - D.M * X)) := by
                  rw [mul_assoc]
          _ = (D.Pcore - D.M * X) ^ (n + 1) * (D.Pcore - D.M * X) := by
                  rw [hP_sub]
          _ = (D.Pcore - D.M * X) ^ (n + 1 + 1) := by
                  rw [← pow_succ]
  have hQY : D.Qrad * hyperpowerStep p D.M X = 0 := mul_hyperpowerStep_eq_zero p hQX
  have hP_MY : D.Pcore * (D.M * hyperpowerStep p D.M X) = D.M * hyperpowerStep p D.M X := by
    rw [hPeq, sub_mul, one_mul, ← mul_assoc D.Qrad, hQM, mul_assoc, hQY,
      mul_zero, sub_zero]
  have hLHS : D.Pcore * (1 - D.M * hyperpowerStep p D.M X) =
      D.Pcore - D.M * hyperpowerStep p D.M X := by
    rw [mul_sub, mul_one, hP_MY]
  calc
    D.Pcore - D.M * hyperpowerStep p D.M X
        = D.Pcore * (1 - D.M * hyperpowerStep p D.M X) := hLHS.symm
    _ = D.Pcore * (1 - D.M * X) ^ p := by rw [hyperpowerStep_residual_pow]
    _ = (D.Pcore - D.M * X) ^ p := hP_pow p hp

/-- Iterative core error decay for `Index2Drazin` (`1 ≤ p`):
    `D.Pcore - D.M * hyperpowerIter p D.M X₀ m = (D.Pcore - D.M * X₀) ^ (p ^ m)`. -/
theorem Index2Drazin.hyperpowerIter_core_error
    {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (D : Index2Drazin 𝕜 V) (p : ℕ) {X₀ : Module.End 𝕜 V}
    (hXQ : X₀ * D.Qrad = 0) (hQX : D.Qrad * X₀ = 0) (hp : 1 ≤ p) :
    ∀ m : ℕ, D.Pcore - D.M * hyperpowerIter p D.M X₀ m = (D.Pcore - D.M * X₀) ^ (p ^ m)
  | 0 => by simp [hyperpowerIter]
  | m + 1 => by
    have hannih : ∀ n : ℕ,
        hyperpowerIter p D.M X₀ n * D.Qrad = 0 ∧
        D.Qrad * hyperpowerIter p D.M X₀ n = 0 := by
      intro n
      induction n with
      | zero => exact ⟨hXQ, hQX⟩
      | succ n ihn =>
        exact ⟨hyperpowerStep_mul_eq_zero p ihn.1, mul_hyperpowerStep_eq_zero p ihn.2⟩
    obtain ⟨hXQ_m, hQX_m⟩ := hannih m
    rw [hyperpowerIter_succ, D.hyperpowerStep_core_error p hXQ_m hQX_m hp,
      D.hyperpowerIter_core_error p hXQ hQX hp m, ← pow_mul, Nat.pow_succ]

end AlgebraPowSeed

section SymplecticHyperpower

namespace SymplecticIndex2Drazin

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
variable (S : SymplecticIndex2Drazin 𝕜 V)

/-- Alternating symplectic adjointness of powers of `S.M`. -/
lemma ω_pow_left (k : ℕ) (x y : V) :
    S.ω ((S.M ^ k) x) y = (-1 : 𝕜) ^ k * S.ω x ((S.M ^ k) y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have hmulL : (S.M ^ (k + 1)) x = S.M ((S.M ^ k) x) := by
      rw [pow_succ']
      rfl
    have hmulR : (S.M ^ (k + 1)) y = (S.M ^ k) (S.M y) := by
      rw [pow_succ]
      rfl
    rw [hmulL, S.ω_M_left, ih, hmulR, pow_succ']
    ring

/-- Every odd power `S.M ^ (2 * k + 1)` is infinitesimally symplectic. -/
theorem pow_odd_ham (k : ℕ) (x y : V) :
    S.ω ((S.M ^ (2 * k + 1)) x) y + S.ω x ((S.M ^ (2 * k + 1)) y) = 0 := by
  rw [S.ω_pow_left (2 * k + 1) x y]
  have hneg : (-1 : 𝕜) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]
    simp
  rw [hneg]
  ring

/-- A single hyperpower step preserves infinitesimal symplecticity for any
    `ω`-skew-adjoint operator `X` commuting with `S.M`. -/
theorem hyperpowerStep_ham (p : ℕ) {X : Module.End 𝕜 V}
    (hX : ∀ x y, S.ω (X x) y + S.ω x (X y) = 0)
    (hcomm : S.M * X = X * S.M) (x y : V) :
    S.ω (hyperpowerStep p S.M X x) y + S.ω x (hyperpowerStep p S.M X y) = 0 := by
  let B : Module.End 𝕜 V := 1 - S.M * X
  let T : Module.End 𝕜 V := ∑ j ∈ Finset.range p, B ^ j
  have hMX_selfAdj : ∀ u v, S.ω ((S.M * X) u) v = S.ω u ((S.M * X) v) := by
    intro u v
    have hX_left : S.ω (X u) (S.M v) = -S.ω u (X (S.M v)) :=
      eq_neg_of_add_eq_zero_left (hX u (S.M v))
    have hcm : X (S.M v) = S.M (X v) :=
      congrArg (fun f : Module.End 𝕜 V => f v) hcomm.symm
    calc
      S.ω ((S.M * X) u) v = S.ω (S.M (X u)) v := rfl
      _ = -S.ω (X u) (S.M v) := S.ω_M_left (X u) v
      _ = -(-S.ω u (X (S.M v))) := by rw [hX_left]
      _ = S.ω u (X (S.M v)) := neg_neg _
      _ = S.ω u ((S.M * X) v) := by rw [hcm]; rfl
  have hB_selfAdj : ∀ u v, S.ω (B u) v = S.ω u (B v) := by
    intro u v
    change S.ω (u - (S.M * X) u) v = S.ω u (v - (S.M * X) v)
    simp only [map_sub, LinearMap.sub_apply, hMX_selfAdj u v]
  have hBpow_selfAdj : ∀ j u v, S.ω ((B ^ j) u) v = S.ω u ((B ^ j) v) := by
    intro j
    induction j with
    | zero => intro u v; simp
    | succ j ih =>
      intro u v
      have hL : (B ^ (j + 1)) u = B ((B ^ j) u) := by rw [pow_succ']; rfl
      have hR : (B ^ (j + 1)) v = (B ^ j) (B v) := by rw [pow_succ]; rfl
      rw [hL, hB_selfAdj, ih, hR]
  have hT_selfAdj : ∀ u v, S.ω (T u) v = S.ω u (T v) := by
    intro u v
    simp only [T, LinearMap.sum_apply, map_sum, hBpow_selfAdj]
  have hBX_comm : B * X = X * B := by
    dsimp [B]
    calc
      (1 - S.M * X) * X = X - S.M * (X * X) := by noncomm_ring
      _ = X - (S.M * X) * X := by rw [← mul_assoc]
      _ = X - (X * S.M) * X := by rw [hcomm]
      _ = X * (1 - S.M * X) := by noncomm_ring
  have hBpow_comm : ∀ j, B ^ j * X = X * B ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        B ^ (j + 1) * X = B ^ j * (B * X) := by rw [pow_succ, mul_assoc]
        _ = B ^ j * (X * B) := by rw [hBX_comm]
        _ = (B ^ j * X) * B := by rw [← mul_assoc]
        _ = (X * B ^ j) * B := by rw [ih]
        _ = X * B ^ (j + 1) := by rw [mul_assoc, ← pow_succ]
  have hTX_comm : T * X = X * T := by
    dsimp [T]
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hBpow_comm j
  have hstep : hyperpowerStep p S.M X = X * T := rfl
  have hX_left : S.ω (X (T x)) y = -S.ω (T x) (X y) :=
    eq_neg_of_add_eq_zero_left (hX (T x) y)
  have hcm : T (X y) = X (T y) :=
    congrArg (fun f : Module.End 𝕜 V => f y) hTX_comm
  rw [hstep]
  calc
    S.ω ((X * T) x) y + S.ω x ((X * T) y)
        = S.ω (X (T x)) y + S.ω x (X (T y)) := rfl
    _ = -S.ω (T x) (X y) + S.ω x (X (T y)) := by rw [hX_left]
    _ = -S.ω x (T (X y)) + S.ω x (X (T y)) := by rw [hT_selfAdj]
    _ = -S.ω x (X (T y)) + S.ω x (X (T y)) := by rw [hcm]
    _ = 0 := neg_add_cancel _

/-- Every iterate of `hyperpowerIter` preserves infinitesimal symplecticity
    whenever `X₀` is infinitesimally symplectic and commutes with `S.M`. -/
theorem hyperpowerIter_ham (p : ℕ) {X₀ : Module.End 𝕜 V}
    (hX₀ : ∀ x y, S.ω (X₀ x) y + S.ω x (X₀ y) = 0)
    (hcomm : S.M * X₀ = X₀ * S.M) :
    ∀ m x y,
      S.ω (hyperpowerIter p S.M X₀ m x) y + S.ω x (hyperpowerIter p S.M X₀ m y) = 0 := by
  have hinv : ∀ m,
      (∀ x y, S.ω (hyperpowerIter p S.M X₀ m x) y + S.ω x (hyperpowerIter p S.M X₀ m y) = 0) ∧
      S.M * hyperpowerIter p S.M X₀ m = hyperpowerIter p S.M X₀ m * S.M := by
    intro m
    induction m with
    | zero => exact ⟨hX₀, hcomm⟩
    | succ m ih =>
      exact ⟨S.hyperpowerStep_ham p ih.1 ih.2, hyperpowerStep_comm p ih.2⟩
  exact fun m => (hinv m).1

/-- Full symplectic hyperpower invariance for odd power seeds `X₀ = α • S.M ^ (2 * k + 1)`
    with `1 ≤ k` (covering the canonical `k = 1`, `X₀ = α • S.M ^ 3` seed):
    every iterate is simultaneously infinitesimally symplectic, annihilates `S.Qrad`
    on both sides, and commutes with `S.M`. -/
theorem hyperpowerIter_ham_of_odd_pow_seed (p : ℕ) {k : ℕ} (hk : 1 ≤ k) (α : 𝕜) (m : ℕ) :
    let X₀ : Module.End 𝕜 V := α • S.M ^ (2 * k + 1)
    (∀ x y, S.ω (hyperpowerIter p S.M X₀ m x) y + S.ω x (hyperpowerIter p S.M X₀ m y) = 0) ∧
    hyperpowerIter p S.M X₀ m * S.Qrad = 0 ∧
    S.Qrad * hyperpowerIter p S.M X₀ m = 0 ∧
    S.M * hyperpowerIter p S.M X₀ m = hyperpowerIter p S.M X₀ m * S.M := by
  intro X₀
  have hX₀_ham : ∀ x y, S.ω (X₀ x) y + S.ω x (X₀ y) = 0 := by
    intro x y
    change S.ω (α • (S.M ^ (2 * k + 1)) x) y + S.ω x (α • (S.M ^ (2 * k + 1)) y) = 0
    rw [map_smul, LinearMap.smul_apply, map_smul, ← smul_add, S.pow_odd_ham k x y, smul_zero]
  have hX₀_comm : S.M * X₀ = X₀ * S.M := by
    calc
      S.M * (α • S.M ^ (2 * k + 1)) = α • (S.M * S.M ^ (2 * k + 1)) := mul_smul_comm α S.M _
      _ = α • (S.M ^ (2 * k + 1 + 1)) := by rw [← pow_succ']
      _ = α • (S.M ^ (2 * k + 1) * S.M) := by rw [pow_succ]
      _ = (α • S.M ^ (2 * k + 1)) * S.M := (smul_mul_assoc α _ S.M).symm
  have hkl : 2 ≤ 2 * k + 1 :=
    Nat.succ_le_succ (Nat.le_trans (by decide : 1 ≤ 2 * 1) (Nat.mul_le_mul_left 2 hk))
  have hrad := S.toIndex2Drazin.hyperpowerIter_rad_invariance p (l := 2 * k + 1) hkl α m
  exact ⟨S.hyperpowerIter_ham p hX₀_ham hX₀_comm m, hrad.1, hrad.2.1, hrad.2.2⟩

end SymplecticIndex2Drazin

end SymplecticHyperpower

end HyperpowerInvariance

#print axioms Index2Drazin.ofIsDrazinInverse
#print axioms Index2Drazin.toIsDrazinInverse
#print axioms Index2Drazin.drazin_inverse_unique
#print axioms Index2Drazin.unique
#print axioms Index2Drazin.Pcore_eq_of_M_eq
#print axioms Index2Drazin.Qrad_eq_of_M_eq
#print axioms Index2Drazin.Nrad_sq_eq_zero
#print axioms Index2Drazin.mem_ker_sq_iff_Qrad_eq_self
#print axioms Index2Drazin.indexTwo_fitting_decomposition
#print axioms Index2Drazin.Qrad_apply_M_sq_eq_zero
#print axioms Index2Drazin.Pcore_apply_M_sq_eq_self
#print axioms Index2Drazin.indexTwo_fitting_components_unique
#print axioms Index2Drazin.Pcore_eq_self_iff_mem_range_M_sq
#print axioms Index2Drazin.M_MD_are_inverse_on_M_sq_range
#print axioms Index2Drazin.range_M_sq_ker_M_sq_intersection_eq_zero
#print axioms Index2Drazin.range_M_sq_eq_range_Pcore
#print axioms Index2Drazin.ker_M_sq_eq_range_Qrad
#print axioms Index2Drazin.ker_Pcore_eq_range_Qrad
#print axioms Index2Drazin.isCompl_range_M_sq_ker_M_sq
#print axioms Index2Drazin.isCompl_range_Pcore_range_Qrad
#print axioms Index2Drazin.M_mapsTo_range_M_sq
#print axioms Index2Drazin.MD_mapsTo_range_M_sq
#print axioms Index2Drazin.M_mapsTo_ker_M_sq
#print axioms Index2Drazin.MD_eq_zero_on_ker_M_sq
#print axioms Index2Drazin.M_MD_on_range_M_sq
#print axioms Index2Drazin.MD_M_on_range_M_sq
#print axioms Index2Drazin.coreLinearEquiv
#print axioms Index2Drazin.radRestriction_sq_eq_zero
#print axioms Index2Drazin.trivialReal
#print axioms SymplecticIndex2Drazin.ω_Pcore_Qrad
#print axioms SymplecticIndex2Drazin.MD_ham
#print axioms SymplecticIndex2Drazin.stab_decouple
#print axioms SymplecticIndex2Drazin.goldstone_chain_action
#print axioms SymplecticIndex2Drazin.goldstone_chain_radical_action
#print axioms SymplecticIndex2Drazin.goldstone_thouless_valatin_same_operator
#print axioms SymplecticIndex2Drazin.goldstone_kernel_range_overlap_nontrivial
#print axioms SymplecticIndex2Drazin.goldstone_chain_forces_drazin_index_two
#print axioms SymplecticIndex2Drazin.goldstone_thouless_valatin_drazin_inertia
#print axioms SymplecticIndex2Drazin.goldstone_chain_coordinates_unique
#print axioms SymplecticIndex2Drazin.thoulessValatin_contaminated
#print axioms SymplecticIndex2Drazin.thoulessValatin_mul_invInertia
#print axioms SymplecticIndex2Drazin.kernel_mode_is_radical
#print axioms SymplecticIndex2Drazin.typeB_goldstone_no_cranking_partner
#print axioms SymplecticIndex2Drazin.thoulessValatin_quadForm
#print axioms SymplecticIndex2Drazin.thoulessValatin_posSemidef
#print axioms SymplecticIndex2Drazin.thoulessValatin_posDef
#print axioms SymplecticIndex2Drazin.thoulessValatin_posDef_of_ker
#print axioms SymplecticIndex2Drazin.ω_Qrad_selfAdj
#print axioms SymplecticIndex2Drazin.parabolicFlow
#print axioms SymplecticIndex2Drazin.parabolicFlow_apply
#print axioms SymplecticIndex2Drazin.parabolicFlow_zero
#print axioms SymplecticIndex2Drazin.parabolicFlow_add
#print axioms SymplecticIndex2Drazin.parabolicFlow_comp_neg
#print axioms SymplecticIndex2Drazin.Nrad_Qrad
#print axioms SymplecticIndex2Drazin.Nrad_ham
#print axioms SymplecticIndex2Drazin.ω_Nrad_Nrad
#print axioms SymplecticIndex2Drazin.parabolicFlow_preserves_symp
#print axioms SymplecticIndex2Drazin.parabolicFlow_Nrad_invariant
#print axioms SymplecticIndex2Drazin.parabolicFlow_preserves_inertia
#print axioms SymplecticIndex2Drazin.parabolicFlow_preserves_stab
#print axioms ParabolicSouriauFlow.parabolicFlow
#print axioms ParabolicSouriauFlow.parabolicFlow_apply
#print axioms ParabolicSouriauFlow.parabolicFlow_zero
#print axioms ParabolicSouriauFlow.parabolicFlow_add
#print axioms ParabolicSouriauFlow.parabolicFlow_comp_neg
#print axioms ParabolicSouriauFlow.Nrad_Qrad
#print axioms ParabolicSouriauFlow.Nrad_ham
#print axioms ParabolicSouriauFlow.ω_Nrad_Nrad
#print axioms ParabolicSouriauFlow.parabolicFlow_preserves_symp
#print axioms ParabolicSouriauFlow.parabolicFlow_Nrad_invariant
#print axioms ParabolicSouriauFlow.parabolicFlow_preserves_inertia
#print axioms ParabolicSouriauFlow.parabolicFlow_preserves_stab
#print axioms matrix_thoulessValatin_symm
#print axioms jordan2_moorePenrose_vs_drazin
#print axioms jordan2_drazin_witness
#print axioms jordan2_moorePenrose_witness
#print axioms jordan2_real_noncomm
#print axioms SymplecticIndex2Drazin.trivialReal
#print axioms projector_comm_of_range_eq_iff_ker_le
#print axioms leftInv_projector_not_commute_of_ker_inter_range_ne_bot
#print axioms sq_zero_projector_range_not_commute
#print axioms Index2Drazin.projector_range_not_commute_of_ker_inter_range_ne_bot
#print axioms projector_range_not_commute_of_ker_inter_range_ne_bot
#print axioms matrix_gInv_projectors_not_commute
#print axioms orthogonal_projector_range_not_commute_of_ker_inter_range_ne_bot
#print axioms rpaMetric_conjTranspose
#print axioms rpaMetric_sq
#print axioms rpaMetric_mul_rpaMatrix_hermitian
#print axioms rpaMatrix_krein_selfAdjoint
#print axioms i_smul_rpaMatrix_krein_skew
#print axioms rpaSympForm_transpose
#print axioms rpaMatrix_infinitesimal_symplectic
#print axioms rpaMetric_rpaSympForm_noncomm
#print axioms SymplecticIndex2Drazin.stab_add_ker
#print axioms SymplecticIndex2Drazin.dikin_flat_along_radical
#print axioms hyperpowerStep
#print axioms hyperpowerIter
#print axioms hyperpowerStep_residual_pow
#print axioms hyperpowerStep_mul_eq_zero
#print axioms mul_hyperpowerStep_eq_zero
#print axioms hyperpowerStep_comm
#print axioms hyperpowerIter_invariance
#print axioms hyperpowerIter_invariance_of_pow_seed
#print axioms Index2Drazin.hyperpowerIter_rad_invariance
#print axioms hyperpowerIter_residual_pow
#print axioms Index2Drazin.hyperpowerStep_core_error
#print axioms Index2Drazin.hyperpowerIter_core_error
#print axioms SymplecticIndex2Drazin.ω_pow_left
#print axioms SymplecticIndex2Drazin.pow_odd_ham
#print axioms SymplecticIndex2Drazin.hyperpowerStep_ham
#print axioms SymplecticIndex2Drazin.hyperpowerIter_ham
#print axioms SymplecticIndex2Drazin.hyperpowerIter_ham_of_odd_pow_seed

end InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
