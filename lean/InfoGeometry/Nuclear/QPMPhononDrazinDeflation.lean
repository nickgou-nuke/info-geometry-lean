/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge
import InfoGeometry.Nuclear.SolovievQuasiparticlePhononEigenproblem

/-!
# Multi-Phonon QPM Drazin Deflation & Secular Immunity

This module formalizes Drazin core/radical deflation for 1-, 2-, and 3-phonon
sectors and the coupled Soloviev Quasiparticle-Phonon Model (QPM) secular block
operator over a commutative ring `𝕜`:

1. `PhononDrazinSplit`, with bridges `ofIndex2Drazin` and
   `ofCoreRadicalPartition`, deriving `Q_rad = LinearMap.id - P_core` from
   `complement : P_core + Q_rad = LinearMap.id` via `eq_sub_of_add_eq'`, and
   proving `Q_rad_comp_P_core`, `P_core_comp_Q_rad`, and `Q_rad_idem`.
2. 2-phonon tensor core projector `tensorCore2` / `tensorCore2Of` and spurious
   projector `tensorSpurious2` on `V ⊗[𝕜] V`, with idempotence, left/right
   spurious annihilation, complementary direct-sum partition
   `IsCompl (LinearMap.range (tensorCore2Of S.P_core)) (LinearMap.range (tensorSpurious2 S.P_core S.Q_rad))`,
   and deflated operator `deflate2`.
3. 3-phonon tensor core projector `tensorCore3` / `tensorCore3Of` and spurious
   projector `tensorSpurious3` on `((V ⊗[𝕜] V) ⊗[𝕜] V)`, with idempotence,
   left/middle/right spurious annihilation, complementary direct-sum partition,
   and deflated operator `deflate3`.
4. Multi-phonon secular immunity on `W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V)`
   with block projector `P_multi`, eigenvalue immunity over `[Field 𝕜]`,
   bridge to `SolovievQuasiparticlePhononEigenproblem.secularDeterminant`, and
   the `Index2Drazin` additive tensor nilpotency bridge (`N₂^3 = 0`, `N₃^4 = 0`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.QPMPhononDrazinDeflation

open scoped TensorProduct
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.PartitionBridge
open InfoGeometry.Nuclear.SolovievQuasiparticlePhononEigenproblem

/-! ## Section 0: Preserved `Index2Drazin` Tensor-Core Declarations -/

section PreservedIndex2Drazin

variable {𝕜 : Type*} [CommRing 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Pointwise form of idempotence for the Drazin core projector. -/
lemma core_apply_core (D : Index2Drazin 𝕜 V) (v : V) :
    D.Pcore (D.Pcore v) = D.Pcore v := by
  have h := congrArg (fun f : V →ₗ[𝕜] V => f v) D.Pcore_idem
  simpa [LinearMap.comp_apply] using h

/-- The 2-phonon core map induced by the Drazin core projector. -/
def tensorCore2 (D : Index2Drazin 𝕜 V) :
    Module.End 𝕜 (V ⊗[𝕜] V) :=
  TensorProduct.map D.Pcore D.Pcore

/-- The lifted core map is idempotent. -/
theorem tensorCore2_idem (D : Index2Drazin 𝕜 V) :
    (tensorCore2 D).comp (tensorCore2 D) = tensorCore2 D := by
  ext v₁ v₂
  simp [tensorCore2, LinearMap.comp_apply, core_apply_core]

/-- A 2-phonon pure tensor with a radical vector in its first factor is
annihilated by the tensor core map. -/
theorem tensorCore2_annihilates_left_radical (D : Index2Drazin 𝕜 V)
    (v₁ v₂ : V) :
    tensorCore2 D (D.Qrad v₁ ⊗ₜ[𝕜] v₂) = 0 := by
  have h₁ : D.Pcore (D.Qrad v₁) = 0 := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f v₁) D.Pcore_comp_Qrad
    simpa [LinearMap.comp_apply] using h
  simp [tensorCore2, h₁]

/-- A 2-phonon pure tensor with a radical vector in its second factor is
annihilated by the tensor core map. -/
theorem tensorCore2_annihilates_right_radical (D : Index2Drazin 𝕜 V)
    (v₁ v₂ : V) :
    tensorCore2 D (v₁ ⊗ₜ[𝕜] D.Qrad v₂) = 0 := by
  have h₂ : D.Pcore (D.Qrad v₂) = 0 := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f v₂) D.Pcore_comp_Qrad
    simpa [LinearMap.comp_apply] using h
  simp [tensorCore2, h₂]

/-- The 3-phonon core map on the left-associated raw tensor product
`(V ⊗ V) ⊗ V`. -/
def tensorCore3 (D : Index2Drazin 𝕜 V) :
    Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  TensorProduct.map (tensorCore2 D) D.Pcore

/-- The lifted 3-phonon core map is idempotent. -/
theorem tensorCore3_idem (D : Index2Drazin 𝕜 V) :
    (tensorCore3 D).comp (tensorCore3 D) = tensorCore3 D := by
  ext v₁ v₂ v₃
  simp [tensorCore3, tensorCore2, LinearMap.comp_apply, core_apply_core]

/-- A 3-phonon pure tensor with a radical vector in the first factor is
annihilated by the tensor core map. -/
theorem tensorCore3_annihilates_pos1_radical (D : Index2Drazin 𝕜 V)
    (v₁ v₂ v₃ : V) :
    tensorCore3 D ((D.Qrad v₁ ⊗ₜ[𝕜] v₂) ⊗ₜ[𝕜] v₃) = 0 := by
  rw [tensorCore3, TensorProduct.map_tmul,
    tensorCore2_annihilates_left_radical, TensorProduct.zero_tmul]

/-- A 3-phonon pure tensor with a radical vector in the second factor is
annihilated by the tensor core map. -/
theorem tensorCore3_annihilates_pos2_radical (D : Index2Drazin 𝕜 V)
    (v₁ v₂ v₃ : V) :
    tensorCore3 D ((v₁ ⊗ₜ[𝕜] D.Qrad v₂) ⊗ₜ[𝕜] v₃) = 0 := by
  rw [tensorCore3, TensorProduct.map_tmul,
    tensorCore2_annihilates_right_radical, TensorProduct.zero_tmul]

/-- A 3-phonon pure tensor with a radical vector in the third factor is
annihilated by the tensor core map. -/
theorem tensorCore3_annihilates_pos3_radical (D : Index2Drazin 𝕜 V)
    (v₁ v₂ v₃ : V) :
    tensorCore3 D ((v₁ ⊗ₜ[𝕜] v₂) ⊗ₜ[𝕜] D.Qrad v₃) = 0 := by
  have h₃ : D.Pcore (D.Qrad v₃) = 0 := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f v₃) D.Pcore_comp_Qrad
    simpa [LinearMap.comp_apply] using h
  simp [tensorCore3, tensorCore2, h₃]

end PreservedIndex2Drazin

/-! ## Section 1: Abstract Complementary Projector Helpers -/

section ComplementaryProjectorHelpers

private lemma complementary_ker_eq_range {𝕜 : Type*} [CommRing 𝕜] {M : Type*}
    [AddCommGroup M] [Module 𝕜 M]
    {P Q : Module.End 𝕜 M}
    (hsum : P + Q = LinearMap.id)
    (hPQ : P.comp Q = 0) :
    LinearMap.ker P = LinearMap.range Q := by
  ext x
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    have h := congrArg (fun f : Module.End 𝕜 M => f x) hsum
    have hx0 : P x = 0 := hx
    simpa [LinearMap.add_apply, hx0] using h
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f : Module.End 𝕜 M => f y) hPQ

private lemma complementary_isCompl {𝕜 : Type*} [CommRing 𝕜] {M : Type*}
    [AddCommGroup M] [Module 𝕜 M]
    {P Q : Module.End 𝕜 M}
    (hsum : P + Q = LinearMap.id)
    (hPidem : P.comp P = P)
    (hPQ : P.comp Q = 0) :
    IsCompl (LinearMap.range P) (LinearMap.range Q) := by
  rw [isCompl_iff]
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxP hxQ
    rcases hxP with ⟨a, rfl⟩
    rcases hxQ with ⟨b, hb⟩
    have hPa : P (P a) = P a := congrArg (fun f : Module.End 𝕜 M => f a) hPidem
    have hPQ0 : P (Q b) = 0 := congrArg (fun f : Module.End 𝕜 M => f b) hPQ
    calc
      P a = P (P a) := hPa.symm
      _ = P (Q b) := congrArg P hb.symm
      _ = 0 := hPQ0
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : P x + Q x = x := by
      have h := congrArg (fun f : Module.End 𝕜 M => f x) hsum
      simpa [LinearMap.add_apply] using h
    rw [← hx]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

end ComplementaryProjectorHelpers

/-! ## Section 2: Base 1-Phonon `PhononDrazinSplit` -/

section BasePhononDrazinSplit

variable {𝕜 : Type*} [CommRing 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Complementary idempotent core/radical splitting of a 1-phonon state space `V`. -/
structure PhononDrazinSplit (𝕜 : Type*) [CommRing 𝕜] (V : Type*)
    [AddCommGroup V] [Module 𝕜 V] where
  P_core : V →ₗ[𝕜] V
  Q_rad : V →ₗ[𝕜] V
  P_core_idem : P_core.comp P_core = P_core
  complement : P_core + Q_rad = LinearMap.id

namespace PhononDrazinSplit

/-- Canonical `PhononDrazinSplit` induced by an `Index2Drazin` witness. -/
def ofIndex2Drazin (D : Index2Drazin 𝕜 V) : PhononDrazinSplit 𝕜 V where
  P_core := D.Pcore
  Q_rad := D.Qrad
  P_core_idem := D.Pcore_idem
  complement := D.Pcore_add_Qrad

/-- Canonical `PhononDrazinSplit` induced by a `CoreRadicalPartition`. -/
def ofCoreRadicalPartition (P : CoreRadicalPartition 𝕜 V) : PhononDrazinSplit 𝕜 V where
  P_core := P.P_core
  Q_rad := P.Q_rad
  P_core_idem := P.P_core_idem
  complement := P.sum_id

/-- Constructive Trap T17 witness for `PhononDrazinSplit ℝ ℝ`. -/
def trivialReal : PhononDrazinSplit ℝ ℝ :=
  ofIndex2Drazin Index2Drazin.trivialReal

instance : Inhabited (PhononDrazinSplit ℝ ℝ) :=
  ⟨trivialReal⟩

/-- Derive `Q_rad = LinearMap.id - P_core` from `complement` via `eq_sub_of_add_eq'`. -/
theorem Q_rad_eq_id_sub_P_core (S : PhononDrazinSplit 𝕜 V) :
    S.Q_rad = LinearMap.id - S.P_core := by
  exact eq_sub_of_add_eq' S.complement

/-- Orthogonality `Q_rad ∘ P_core = 0`, derived from `Q_rad_eq_id_sub_P_core` and `P_core_idem`. -/
theorem Q_rad_comp_P_core (S : PhononDrazinSplit 𝕜 V) :
    S.Q_rad.comp S.P_core = 0 := by
  rw [S.Q_rad_eq_id_sub_P_core, LinearMap.sub_comp, LinearMap.id_comp, S.P_core_idem, sub_self]

/-- Orthogonality `P_core ∘ Q_rad = 0`, derived from `Q_rad_eq_id_sub_P_core` and `P_core_idem`. -/
theorem P_core_comp_Q_rad (S : PhononDrazinSplit 𝕜 V) :
    S.P_core.comp S.Q_rad = 0 := by
  rw [S.Q_rad_eq_id_sub_P_core, LinearMap.comp_sub, LinearMap.comp_id, S.P_core_idem, sub_self]

/-- Idempotence `Q_rad ∘ Q_rad = Q_rad`. -/
theorem Q_rad_idem (S : PhononDrazinSplit 𝕜 V) :
    S.Q_rad.comp S.Q_rad = S.Q_rad := by
  calc
    S.Q_rad.comp S.Q_rad
        = S.Q_rad.comp (LinearMap.id - S.P_core) := by rw [S.Q_rad_eq_id_sub_P_core]
    _ = S.Q_rad.comp LinearMap.id - S.Q_rad.comp S.P_core := LinearMap.comp_sub _ _ _
    _ = S.Q_rad := by rw [LinearMap.comp_id, S.Q_rad_comp_P_core, sub_zero]

lemma P_core_apply_Q_rad (S : PhononDrazinSplit 𝕜 V) (v : V) :
    S.P_core (S.Q_rad v) = 0 := by
  have h := congrArg (fun f : V →ₗ[𝕜] V => f v) S.P_core_comp_Q_rad
  simpa [LinearMap.comp_apply] using h

lemma Q_rad_apply_P_core (S : PhononDrazinSplit 𝕜 V) (v : V) :
    S.Q_rad (S.P_core v) = 0 := by
  have h := congrArg (fun f : V →ₗ[𝕜] V => f v) S.Q_rad_comp_P_core
  simpa [LinearMap.comp_apply] using h

lemma P_core_apply_idem (S : PhononDrazinSplit 𝕜 V) (v : V) :
    S.P_core (S.P_core v) = S.P_core v := by
  have h := congrArg (fun f : V →ₗ[𝕜] V => f v) S.P_core_idem
  simpa [LinearMap.comp_apply] using h

end PhononDrazinSplit

/-- Top-level `Q_rad_eq_id_sub_P_core` specialization for `Index2Drazin` via `ofIndex2Drazin`. -/
theorem Q_rad_eq_id_sub_P_core (D : Index2Drazin 𝕜 V) :
    (PhononDrazinSplit.ofIndex2Drazin D).Q_rad =
      LinearMap.id - (PhononDrazinSplit.ofIndex2Drazin D).P_core :=
  (PhononDrazinSplit.ofIndex2Drazin D).Q_rad_eq_id_sub_P_core

/-- Top-level `Q_rad_comp_P_core` specialization for `Index2Drazin` via `ofIndex2Drazin`. -/
theorem Q_rad_comp_P_core (D : Index2Drazin 𝕜 V) :
    D.Qrad.comp D.Pcore = 0 :=
  (PhononDrazinSplit.ofIndex2Drazin D).Q_rad_comp_P_core

/-- Top-level `P_core_comp_Q_rad` specialization for `Index2Drazin` via `ofIndex2Drazin`. -/
theorem P_core_comp_Q_rad (D : Index2Drazin 𝕜 V) :
    D.Pcore.comp D.Qrad = 0 :=
  (PhononDrazinSplit.ofIndex2Drazin D).P_core_comp_Q_rad

/-- Top-level `Q_rad_idem` specialization for `Index2Drazin` via `ofIndex2Drazin`. -/
theorem Q_rad_idem (D : Index2Drazin 𝕜 V) :
    D.Qrad.comp D.Qrad = D.Qrad :=
  (PhononDrazinSplit.ofIndex2Drazin D).Q_rad_idem

end BasePhononDrazinSplit

/-! ## Section 3: 2-Phonon Tensor Core Projector & Spurious Partition on `V ⊗[𝕜] V` -/

section TwoPhononTensorDeflation

variable {𝕜 : Type*} [CommRing 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- 2-phonon core projector `P_core ⊗ P_core` on `V ⊗[𝕜] V`. -/
def tensorCore2Of (P_core : V →ₗ[𝕜] V) : Module.End 𝕜 (V ⊗[𝕜] V) :=
  TensorProduct.map P_core P_core

/-- 2-phonon left-slot radical projector `Q_rad ⊗ id` on `V ⊗[𝕜] V`. -/
def tensorLeftRad2 (Q_rad : V →ₗ[𝕜] V) : Module.End 𝕜 (V ⊗[𝕜] V) :=
  TensorProduct.map Q_rad LinearMap.id

/-- 2-phonon right-slot radical projector `id ⊗ Q_rad` on `V ⊗[𝕜] V`. -/
def tensorRightRad2 (Q_rad : V →ₗ[𝕜] V) : Module.End 𝕜 (V ⊗[𝕜] V) :=
  TensorProduct.map LinearMap.id Q_rad

/-- Complementary 2-phonon spurious projector `(Q_rad ⊗ id) + (P_core ⊗ Q_rad)` on `V ⊗[𝕜] V`. -/
def tensorSpurious2 (P_core Q_rad : V →ₗ[𝕜] V) : Module.End 𝕜 (V ⊗[𝕜] V) :=
  TensorProduct.map Q_rad LinearMap.id + TensorProduct.map P_core Q_rad

/-- Two-sided Drazin deflation of a 2-phonon operator `H₂` on `V ⊗[𝕜] V`. -/
def deflate2 (P_core : V →ₗ[𝕜] V) (H₂ : Module.End 𝕜 (V ⊗[𝕜] V)) :
    Module.End 𝕜 (V ⊗[𝕜] V) :=
  (tensorCore2Of P_core).comp (H₂.comp (tensorCore2Of P_core))

namespace PhononDrazinSplit

/-- 2-phonon core projector associated with a `PhononDrazinSplit`. -/
def tensorCore2 (S : PhononDrazinSplit 𝕜 V) : Module.End 𝕜 (V ⊗[𝕜] V) :=
  tensorCore2Of S.P_core

/-- Idempotence of the 2-phonon core projector for a `PhononDrazinSplit`. -/
theorem tensorCore2_idem (S : PhononDrazinSplit 𝕜 V) :
    S.tensorCore2.comp S.tensorCore2 = S.tensorCore2 := by
  ext v₁ v₂
  simp [tensorCore2, tensorCore2Of, LinearMap.comp_apply, S.P_core_apply_idem]

/-- 2-phonon core projector annihilates any map with `S.Q_rad` in the left tensor slot. -/
theorem tensorCore2_annihilates_left_spurious (S : PhononDrazinSplit 𝕜 V)
    (A : V →ₗ[𝕜] V) :
    S.tensorCore2.comp (TensorProduct.map S.Q_rad A) = 0 := by
  ext v₁ v₂
  simp [tensorCore2, tensorCore2Of, LinearMap.comp_apply, S.P_core_apply_Q_rad]

/-- Pure-tensor form of left-slot spurious annihilation on `V ⊗[𝕜] V`. -/
theorem tensorCore2_annihilates_left_spurious_tmul (S : PhononDrazinSplit 𝕜 V)
    (q v : V) :
    S.tensorCore2 ((S.Q_rad q) ⊗ₜ[𝕜] v) = 0 := by
  simp [tensorCore2, tensorCore2Of, S.P_core_apply_Q_rad]

/-- General `tensorLeftRad2` annihilation on `V ⊗[𝕜] V`. -/
theorem tensorCore2_annihilates_left_rad2 (S : PhononDrazinSplit 𝕜 V)
    (x : V ⊗[𝕜] V) :
    S.tensorCore2 (tensorLeftRad2 S.Q_rad x) = 0 := by
  have h := congrArg (fun f : Module.End 𝕜 (V ⊗[𝕜] V) => f x)
    (S.tensorCore2_annihilates_left_spurious LinearMap.id)
  simpa [tensorLeftRad2, LinearMap.comp_apply] using h

/-- 2-phonon core projector annihilates any map with `S.Q_rad` in the right tensor slot. -/
theorem tensorCore2_annihilates_right_spurious (S : PhononDrazinSplit 𝕜 V)
    (A : V →ₗ[𝕜] V) :
    S.tensorCore2.comp (TensorProduct.map A S.Q_rad) = 0 := by
  ext v₁ v₂
  simp [tensorCore2, tensorCore2Of, LinearMap.comp_apply, S.P_core_apply_Q_rad]

/-- Pure-tensor form of right-slot spurious annihilation on `V ⊗[𝕜] V`. -/
theorem tensorCore2_annihilates_right_spurious_tmul (S : PhononDrazinSplit 𝕜 V)
    (u q : V) :
    S.tensorCore2 (u ⊗ₜ[𝕜] (S.Q_rad q)) = 0 := by
  simp [tensorCore2, tensorCore2Of, S.P_core_apply_Q_rad]

/-- General `tensorRightRad2` annihilation on `V ⊗[𝕜] V`. -/
theorem tensorCore2_annihilates_right_rad2 (S : PhononDrazinSplit 𝕜 V)
    (x : V ⊗[𝕜] V) :
    S.tensorCore2 (tensorRightRad2 S.Q_rad x) = 0 := by
  have h := congrArg (fun f : Module.End 𝕜 (V ⊗[𝕜] V) => f x)
    (S.tensorCore2_annihilates_right_spurious LinearMap.id)
  simpa [tensorRightRad2, LinearMap.comp_apply] using h

/-- Complementary sum law `tensorCore2 + tensorSpurious2 = LinearMap.id` on `V ⊗[𝕜] V`. -/
theorem tensorCore2_add_spurious2 (S : PhononDrazinSplit 𝕜 V) :
    tensorCore2Of S.P_core + tensorSpurious2 S.P_core S.Q_rad = LinearMap.id := by
  ext u v
  have hv : S.P_core v + S.Q_rad v = v := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f v) S.complement
    simpa [LinearMap.add_apply] using h
  have hu : S.P_core u + S.Q_rad u = u := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f u) S.complement
    simpa [LinearMap.add_apply] using h
  change S.P_core u ⊗ₜ[𝕜] S.P_core v +
      (S.Q_rad u ⊗ₜ[𝕜] v + S.P_core u ⊗ₜ[𝕜] S.Q_rad v) = u ⊗ₜ[𝕜] v
  calc
    S.P_core u ⊗ₜ[𝕜] S.P_core v + (S.Q_rad u ⊗ₜ[𝕜] v + S.P_core u ⊗ₜ[𝕜] S.Q_rad v)
        = (S.P_core u ⊗ₜ[𝕜] S.P_core v + S.P_core u ⊗ₜ[𝕜] S.Q_rad v) + S.Q_rad u ⊗ₜ[𝕜] v := by
            abel
    _ = S.P_core u ⊗ₜ[𝕜] (S.P_core v + S.Q_rad v) + S.Q_rad u ⊗ₜ[𝕜] v := by
          rw [TensorProduct.tmul_add]
    _ = S.P_core u ⊗ₜ[𝕜] v + S.Q_rad u ⊗ₜ[𝕜] v := by rw [hv]
    _ = (S.P_core u + S.Q_rad u) ⊗ₜ[𝕜] v := by rw [TensorProduct.add_tmul]
    _ = u ⊗ₜ[𝕜] v := by rw [hu]

/-- `tensorCore2Of ∘ tensorSpurious2 = 0` on `V ⊗[𝕜] V`. -/
theorem tensorCore2_comp_spurious2 (S : PhononDrazinSplit 𝕜 V) :
    (tensorCore2Of S.P_core).comp (tensorSpurious2 S.P_core S.Q_rad) = 0 := by
  ext u v
  simp [tensorCore2Of, tensorSpurious2, LinearMap.comp_apply, S.P_core_apply_Q_rad]

/-- `tensorSpurious2 ∘ tensorCore2Of = 0` on `V ⊗[𝕜] V`. -/
theorem spurious2_comp_tensorCore2 (S : PhononDrazinSplit 𝕜 V) :
    (tensorSpurious2 S.P_core S.Q_rad).comp (tensorCore2Of S.P_core) = 0 := by
  ext u v
  simp [tensorCore2Of, tensorSpurious2, LinearMap.comp_apply, S.Q_rad_apply_P_core]

/-- Idempotence of the 2-phonon spurious projector on `V ⊗[𝕜] V`. -/
theorem tensorSpurious2_idem (S : PhononDrazinSplit 𝕜 V) :
    (tensorSpurious2 S.P_core S.Q_rad).comp (tensorSpurious2 S.P_core S.Q_rad) =
      tensorSpurious2 S.P_core S.Q_rad := by
  calc
    (tensorSpurious2 S.P_core S.Q_rad).comp (tensorSpurious2 S.P_core S.Q_rad)
        = (tensorSpurious2 S.P_core S.Q_rad).comp (tensorCore2Of S.P_core) +
          (tensorSpurious2 S.P_core S.Q_rad).comp (tensorSpurious2 S.P_core S.Q_rad) := by
            rw [S.spurious2_comp_tensorCore2, zero_add]
    _ = (tensorSpurious2 S.P_core S.Q_rad).comp
          (tensorCore2Of S.P_core + tensorSpurious2 S.P_core S.Q_rad) :=
          (LinearMap.comp_add _ _ _).symm
    _ = (tensorSpurious2 S.P_core S.Q_rad).comp LinearMap.id := by
          rw [S.tensorCore2_add_spurious2]
    _ = tensorSpurious2 S.P_core S.Q_rad := LinearMap.comp_id _

/-- Exact kernel/range identification `ker (tensorCore2Of S.P_core) = range (tensorSpurious2 S.P_core S.Q_rad)`. -/
theorem ker_tensorCore2_eq_range_spurious2 (S : PhononDrazinSplit 𝕜 V) :
    LinearMap.ker (tensorCore2Of S.P_core) =
      LinearMap.range (tensorSpurious2 S.P_core S.Q_rad) :=
  complementary_ker_eq_range S.tensorCore2_add_spurious2 S.tensorCore2_comp_spurious2

/-- Direct-sum splitting `range (tensorCore2Of S.P_core) ⊕ range (tensorSpurious2 S.P_core S.Q_rad) = V ⊗[𝕜] V`. -/
theorem isCompl_range_tensorCore2_spurious2 (S : PhononDrazinSplit 𝕜 V) :
    IsCompl (LinearMap.range (tensorCore2Of S.P_core))
      (LinearMap.range (tensorSpurious2 S.P_core S.Q_rad)) :=
  complementary_isCompl S.tensorCore2_add_spurious2 S.tensorCore2_idem S.tensorCore2_comp_spurious2

end PhononDrazinSplit

/-- Top-level `Index2Drazin` left-slot spurious annihilation on `V ⊗[𝕜] V`. -/
theorem tensorCore2_annihilates_left_spurious (D : Index2Drazin 𝕜 V)
    (A : V →ₗ[𝕜] V) :
    (tensorCore2 D).comp (TensorProduct.map D.Qrad A) = 0 :=
  (PhononDrazinSplit.ofIndex2Drazin D).tensorCore2_annihilates_left_spurious A

/-- Top-level `Index2Drazin` right-slot spurious annihilation on `V ⊗[𝕜] V`. -/
theorem tensorCore2_annihilates_right_spurious (D : Index2Drazin 𝕜 V)
    (A : V →ₗ[𝕜] V) :
    (tensorCore2 D).comp (TensorProduct.map A D.Qrad) = 0 :=
  (PhononDrazinSplit.ofIndex2Drazin D).tensorCore2_annihilates_right_spurious A

theorem tensorCore2_add_spurious2 (S : PhononDrazinSplit 𝕜 V) :
    tensorCore2Of S.P_core + tensorSpurious2 S.P_core S.Q_rad = LinearMap.id :=
  S.tensorCore2_add_spurious2

theorem tensorCore2_comp_spurious2 (S : PhononDrazinSplit 𝕜 V) :
    (tensorCore2Of S.P_core).comp (tensorSpurious2 S.P_core S.Q_rad) = 0 :=
  S.tensorCore2_comp_spurious2

theorem spurious2_comp_tensorCore2 (S : PhononDrazinSplit 𝕜 V) :
    (tensorSpurious2 S.P_core S.Q_rad).comp (tensorCore2Of S.P_core) = 0 :=
  S.spurious2_comp_tensorCore2

theorem tensorSpurious2_idem (S : PhononDrazinSplit 𝕜 V) :
    (tensorSpurious2 S.P_core S.Q_rad).comp (tensorSpurious2 S.P_core S.Q_rad) =
      tensorSpurious2 S.P_core S.Q_rad :=
  S.tensorSpurious2_idem

theorem ker_tensorCore2_eq_range_spurious2 (S : PhononDrazinSplit 𝕜 V) :
    LinearMap.ker (tensorCore2Of S.P_core) =
      LinearMap.range (tensorSpurious2 S.P_core S.Q_rad) :=
  S.ker_tensorCore2_eq_range_spurious2

theorem isCompl_range_tensorCore2_spurious2 (S : PhononDrazinSplit 𝕜 V) :
    IsCompl (LinearMap.range (tensorCore2Of S.P_core))
      (LinearMap.range (tensorSpurious2 S.P_core S.Q_rad)) :=
  S.isCompl_range_tensorCore2_spurious2

end TwoPhononTensorDeflation

/-! ## Section 4: 3-Phonon Tensor Core Projector & Spurious Partition on `(V ⊗[𝕜] V) ⊗[𝕜] V` -/

section ThreePhononTensorDeflation

variable {𝕜 : Type*} [CommRing 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- 3-phonon core projector `(P_core ⊗ P_core) ⊗ P_core` on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
def tensorCore3Of (P_core : V →ₗ[𝕜] V) :
    Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  TensorProduct.map (tensorCore2Of P_core) P_core

/-- 3-phonon slot-1 radical projector `(Q_rad ⊗ id) ⊗ id`. -/
def tensorLeftRad3 (Q_rad : V →ₗ[𝕜] V) :
    Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  TensorProduct.map (tensorLeftRad2 Q_rad) LinearMap.id

/-- 3-phonon slot-2 radical projector `(id ⊗ Q_rad) ⊗ id`. -/
def tensorMiddleRad3 (Q_rad : V →ₗ[𝕜] V) :
    Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  TensorProduct.map (tensorRightRad2 Q_rad) LinearMap.id

/-- 3-phonon slot-3 radical projector `(id ⊗ id) ⊗ Q_rad`. -/
def tensorRightRad3 (Q_rad : V →ₗ[𝕜] V) :
    Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  TensorProduct.map (LinearMap.id : Module.End 𝕜 (V ⊗[𝕜] V)) Q_rad

/-- Complementary 3-phonon spurious projector on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
def tensorSpurious3 (P_core Q_rad : V →ₗ[𝕜] V) :
    Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  TensorProduct.map (tensorSpurious2 P_core Q_rad) LinearMap.id +
    TensorProduct.map (tensorCore2Of P_core) Q_rad

/-- Two-sided Drazin deflation of a 3-phonon operator `H₃` on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
def deflate3 (P_core : V →ₗ[𝕜] V)
    (H₃ : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V)) :
    Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  (tensorCore3Of P_core).comp (H₃.comp (tensorCore3Of P_core))

namespace PhononDrazinSplit

/-- 3-phonon core projector associated with a `PhononDrazinSplit`. -/
def tensorCore3 (S : PhononDrazinSplit 𝕜 V) :
    Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  tensorCore3Of S.P_core

/-- Idempotence of the 3-phonon core projector for a `PhononDrazinSplit`. -/
theorem tensorCore3_idem (S : PhononDrazinSplit 𝕜 V) :
    S.tensorCore3.comp S.tensorCore3 = S.tensorCore3 := by
  ext v₁ v₂ v₃
  simp [tensorCore3, tensorCore3Of, tensorCore2Of, LinearMap.comp_apply, S.P_core_apply_idem]

/-- 3-phonon core projector annihilates any map with `S.Q_rad` in slot 1. -/
theorem tensorCore3_annihilates_left_spurious (S : PhononDrazinSplit 𝕜 V)
    (A B : V →ₗ[𝕜] V) :
    S.tensorCore3.comp (TensorProduct.map (TensorProduct.map S.Q_rad A) B) = 0 := by
  ext v₁ v₂ v₃
  simp [tensorCore3, tensorCore3Of, tensorCore2Of, LinearMap.comp_apply, S.P_core_apply_Q_rad]

/-- Pure-tensor form of slot-1 spurious annihilation on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_annihilates_left_spurious_tmul (S : PhononDrazinSplit 𝕜 V)
    (q v w : V) :
    S.tensorCore3 (((S.Q_rad q) ⊗ₜ[𝕜] v) ⊗ₜ[𝕜] w) = 0 := by
  simp [tensorCore3, tensorCore3Of, tensorCore2Of, S.P_core_apply_Q_rad]

/-- General `tensorLeftRad3` annihilation on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_annihilates_left_rad3 (S : PhononDrazinSplit 𝕜 V)
    (x : (V ⊗[𝕜] V) ⊗[𝕜] V) :
    S.tensorCore3 (tensorLeftRad3 S.Q_rad x) = 0 := by
  have h := congrArg (fun f : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) => f x)
    (S.tensorCore3_annihilates_left_spurious LinearMap.id LinearMap.id)
  simpa [tensorLeftRad3, tensorLeftRad2, LinearMap.comp_apply] using h

/-- 3-phonon core projector annihilates any map with `S.Q_rad` in slot 2. -/
theorem tensorCore3_annihilates_middle_spurious (S : PhononDrazinSplit 𝕜 V)
    (A B : V →ₗ[𝕜] V) :
    S.tensorCore3.comp (TensorProduct.map (TensorProduct.map A S.Q_rad) B) = 0 := by
  ext v₁ v₂ v₃
  simp [tensorCore3, tensorCore3Of, tensorCore2Of, LinearMap.comp_apply, S.P_core_apply_Q_rad]

/-- Pure-tensor form of slot-2 spurious annihilation on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_annihilates_middle_spurious_tmul (S : PhononDrazinSplit 𝕜 V)
    (u q w : V) :
    S.tensorCore3 ((u ⊗ₜ[𝕜] (S.Q_rad q)) ⊗ₜ[𝕜] w) = 0 := by
  simp [tensorCore3, tensorCore3Of, tensorCore2Of, S.P_core_apply_Q_rad]

/-- General `tensorMiddleRad3` annihilation on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_annihilates_middle_rad3 (S : PhononDrazinSplit 𝕜 V)
    (x : (V ⊗[𝕜] V) ⊗[𝕜] V) :
    S.tensorCore3 (tensorMiddleRad3 S.Q_rad x) = 0 := by
  have h := congrArg (fun f : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) => f x)
    (S.tensorCore3_annihilates_middle_spurious LinearMap.id LinearMap.id)
  simpa [tensorMiddleRad3, tensorRightRad2, LinearMap.comp_apply] using h

/-- 3-phonon core projector annihilates any map with `S.Q_rad` in slot 3. -/
theorem tensorCore3_annihilates_right_spurious (S : PhononDrazinSplit 𝕜 V)
    (C : Module.End 𝕜 (V ⊗[𝕜] V)) :
    S.tensorCore3.comp (TensorProduct.map C S.Q_rad) = 0 := by
  apply TensorProduct.ext
  refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
  simp [tensorCore3, tensorCore3Of, LinearMap.comp_apply, S.P_core_apply_Q_rad]

/-- Pure-tensor form of slot-3 spurious annihilation on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_annihilates_right_spurious_tmul (S : PhononDrazinSplit 𝕜 V)
    (u v q : V) :
    S.tensorCore3 ((u ⊗ₜ[𝕜] v) ⊗ₜ[𝕜] (S.Q_rad q)) = 0 := by
  simp [tensorCore3, tensorCore3Of, S.P_core_apply_Q_rad]

/-- General `tensorRightRad3` annihilation on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_annihilates_right_rad3 (S : PhononDrazinSplit 𝕜 V)
    (x : (V ⊗[𝕜] V) ⊗[𝕜] V) :
    S.tensorCore3 (tensorRightRad3 S.Q_rad x) = 0 := by
  have h := congrArg (fun f : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) => f x)
    (S.tensorCore3_annihilates_right_spurious LinearMap.id)
  simpa [tensorRightRad3, LinearMap.comp_apply] using h

/-- Complementary sum law `tensorCore3 + tensorSpurious3 = LinearMap.id` on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_add_spurious3 (S : PhononDrazinSplit 𝕜 V) :
    tensorCore3Of S.P_core + tensorSpurious3 S.P_core S.Q_rad = LinearMap.id := by
  apply TensorProduct.ext
  refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
  have hw : S.P_core w + S.Q_rad w = w := by
    have h := congrArg (fun f : V →ₗ[𝕜] V => f w) S.complement
    simpa [LinearMap.add_apply] using h
  have hx : tensorCore2Of S.P_core x + tensorSpurious2 S.P_core S.Q_rad x = x := by
    have h := congrArg (fun f : Module.End 𝕜 (V ⊗[𝕜] V) => f x) S.tensorCore2_add_spurious2
    simpa [LinearMap.add_apply] using h
  change tensorCore2Of S.P_core x ⊗ₜ[𝕜] S.P_core w +
      (tensorSpurious2 S.P_core S.Q_rad x ⊗ₜ[𝕜] w +
        tensorCore2Of S.P_core x ⊗ₜ[𝕜] S.Q_rad w) = x ⊗ₜ[𝕜] w
  calc
    tensorCore2Of S.P_core x ⊗ₜ[𝕜] S.P_core w +
        (tensorSpurious2 S.P_core S.Q_rad x ⊗ₜ[𝕜] w +
          tensorCore2Of S.P_core x ⊗ₜ[𝕜] S.Q_rad w)
        = (tensorCore2Of S.P_core x ⊗ₜ[𝕜] S.P_core w +
            tensorCore2Of S.P_core x ⊗ₜ[𝕜] S.Q_rad w) +
          tensorSpurious2 S.P_core S.Q_rad x ⊗ₜ[𝕜] w := by abel
    _ = tensorCore2Of S.P_core x ⊗ₜ[𝕜] (S.P_core w + S.Q_rad w) +
          tensorSpurious2 S.P_core S.Q_rad x ⊗ₜ[𝕜] w := by
            rw [TensorProduct.tmul_add]
    _ = tensorCore2Of S.P_core x ⊗ₜ[𝕜] w +
          tensorSpurious2 S.P_core S.Q_rad x ⊗ₜ[𝕜] w := by rw [hw]
    _ = (tensorCore2Of S.P_core x + tensorSpurious2 S.P_core S.Q_rad x) ⊗ₜ[𝕜] w := by
          rw [TensorProduct.add_tmul]
    _ = x ⊗ₜ[𝕜] w := by rw [hx]

/-- `tensorCore3Of ∘ tensorSpurious3 = 0` on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_comp_spurious3 (S : PhononDrazinSplit 𝕜 V) :
    (tensorCore3Of S.P_core).comp (tensorSpurious3 S.P_core S.Q_rad) = 0 := by
  apply TensorProduct.ext
  refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
  have h2 : tensorCore2Of S.P_core (tensorSpurious2 S.P_core S.Q_rad x) = 0 := by
    have h := congrArg (fun f : Module.End 𝕜 (V ⊗[𝕜] V) => f x) S.tensorCore2_comp_spurious2
    simpa [LinearMap.comp_apply] using h
  simp [tensorCore3Of, tensorSpurious3, LinearMap.comp_apply, h2, S.P_core_apply_Q_rad]

/-- `tensorSpurious3 ∘ tensorCore3Of = 0` on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem spurious3_comp_tensorCore3 (S : PhononDrazinSplit 𝕜 V) :
    (tensorSpurious3 S.P_core S.Q_rad).comp (tensorCore3Of S.P_core) = 0 := by
  apply TensorProduct.ext
  refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
  have h2 : tensorSpurious2 S.P_core S.Q_rad (tensorCore2Of S.P_core x) = 0 := by
    have h := congrArg (fun f : Module.End 𝕜 (V ⊗[𝕜] V) => f x) S.spurious2_comp_tensorCore2
    simpa [LinearMap.comp_apply] using h
  simp [tensorCore3Of, tensorSpurious3, LinearMap.comp_apply, h2, S.Q_rad_apply_P_core]

/-- Idempotence of the 3-phonon spurious projector on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorSpurious3_idem (S : PhononDrazinSplit 𝕜 V) :
    (tensorSpurious3 S.P_core S.Q_rad).comp (tensorSpurious3 S.P_core S.Q_rad) =
      tensorSpurious3 S.P_core S.Q_rad := by
  calc
    (tensorSpurious3 S.P_core S.Q_rad).comp (tensorSpurious3 S.P_core S.Q_rad)
        = (tensorSpurious3 S.P_core S.Q_rad).comp (tensorCore3Of S.P_core) +
          (tensorSpurious3 S.P_core S.Q_rad).comp (tensorSpurious3 S.P_core S.Q_rad) := by
            rw [S.spurious3_comp_tensorCore3, zero_add]
    _ = (tensorSpurious3 S.P_core S.Q_rad).comp
          (tensorCore3Of S.P_core + tensorSpurious3 S.P_core S.Q_rad) :=
          (LinearMap.comp_add _ _ _).symm
    _ = (tensorSpurious3 S.P_core S.Q_rad).comp LinearMap.id := by
          rw [S.tensorCore3_add_spurious3]
    _ = tensorSpurious3 S.P_core S.Q_rad := LinearMap.comp_id _

/-- Exact kernel/range identification `ker (tensorCore3Of S.P_core) = range (tensorSpurious3 S.P_core S.Q_rad)`. -/
theorem ker_tensorCore3_eq_range_spurious3 (S : PhononDrazinSplit 𝕜 V) :
    LinearMap.ker (tensorCore3Of S.P_core) =
      LinearMap.range (tensorSpurious3 S.P_core S.Q_rad) :=
  complementary_ker_eq_range S.tensorCore3_add_spurious3 S.tensorCore3_comp_spurious3

/-- Direct-sum splitting `range (tensorCore3Of S.P_core) ⊕ range (tensorSpurious3 S.P_core S.Q_rad) = (V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem isCompl_range_tensorCore3_spurious3 (S : PhononDrazinSplit 𝕜 V) :
    IsCompl (LinearMap.range (tensorCore3Of S.P_core))
      (LinearMap.range (tensorSpurious3 S.P_core S.Q_rad)) :=
  complementary_isCompl S.tensorCore3_add_spurious3 S.tensorCore3_idem S.tensorCore3_comp_spurious3

end PhononDrazinSplit

/-- Top-level `Index2Drazin` slot-1 spurious annihilation on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_annihilates_left_spurious (D : Index2Drazin 𝕜 V)
    (A B : V →ₗ[𝕜] V) :
    (tensorCore3 D).comp (TensorProduct.map (TensorProduct.map D.Qrad A) B) = 0 :=
  (PhononDrazinSplit.ofIndex2Drazin D).tensorCore3_annihilates_left_spurious A B

/-- Top-level `Index2Drazin` slot-2 spurious annihilation on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_annihilates_middle_spurious (D : Index2Drazin 𝕜 V)
    (A B : V →ₗ[𝕜] V) :
    (tensorCore3 D).comp (TensorProduct.map (TensorProduct.map A D.Qrad) B) = 0 :=
  (PhononDrazinSplit.ofIndex2Drazin D).tensorCore3_annihilates_middle_spurious A B

/-- Top-level `Index2Drazin` slot-3 spurious annihilation on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
theorem tensorCore3_annihilates_right_spurious (D : Index2Drazin 𝕜 V)
    (C : Module.End 𝕜 (V ⊗[𝕜] V)) :
    (tensorCore3 D).comp (TensorProduct.map C D.Qrad) = 0 :=
  (PhononDrazinSplit.ofIndex2Drazin D).tensorCore3_annihilates_right_spurious C

theorem tensorCore3_add_spurious3 (S : PhononDrazinSplit 𝕜 V) :
    tensorCore3Of S.P_core + tensorSpurious3 S.P_core S.Q_rad = LinearMap.id :=
  S.tensorCore3_add_spurious3

theorem tensorCore3_comp_spurious3 (S : PhononDrazinSplit 𝕜 V) :
    (tensorCore3Of S.P_core).comp (tensorSpurious3 S.P_core S.Q_rad) = 0 :=
  S.tensorCore3_comp_spurious3

theorem spurious3_comp_tensorCore3 (S : PhononDrazinSplit 𝕜 V) :
    (tensorSpurious3 S.P_core S.Q_rad).comp (tensorCore3Of S.P_core) = 0 :=
  S.spurious3_comp_tensorCore3

theorem tensorSpurious3_idem (S : PhononDrazinSplit 𝕜 V) :
    (tensorSpurious3 S.P_core S.Q_rad).comp (tensorSpurious3 S.P_core S.Q_rad) =
      tensorSpurious3 S.P_core S.Q_rad :=
  S.tensorSpurious3_idem

theorem ker_tensorCore3_eq_range_spurious3 (S : PhononDrazinSplit 𝕜 V) :
    LinearMap.ker (tensorCore3Of S.P_core) =
      LinearMap.range (tensorSpurious3 S.P_core S.Q_rad) :=
  S.ker_tensorCore3_eq_range_spurious3

theorem isCompl_range_tensorCore3_spurious3 (S : PhononDrazinSplit 𝕜 V) :
    IsCompl (LinearMap.range (tensorCore3Of S.P_core))
      (LinearMap.range (tensorSpurious3 S.P_core S.Q_rad)) :=
  S.isCompl_range_tensorCore3_spurious3

end ThreePhononTensorDeflation

/-! ## Section 5: 2-, 3-, and Coupled Multi-Phonon Secular Immunity -/

section MultiPhononSecularImmunity

variable {𝕜 : Type*} [CommRing 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- `deflate2` annihilates the 2-phonon spurious sector on the right. -/
theorem deflate2_annihilates_spurious (S : PhononDrazinSplit 𝕜 V)
    (H₂ : Module.End 𝕜 (V ⊗[𝕜] V)) :
    (deflate2 S.P_core H₂).comp (tensorSpurious2 S.P_core S.Q_rad) = 0 := by
  dsimp [deflate2]
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, S.tensorCore2_comp_spurious2,
    LinearMap.comp_zero, LinearMap.comp_zero]

/-- Pointwise annihilation of any vector in `ker (tensorCore2Of S.P_core)` by `deflate2`. -/
theorem deflate2_annihilates_spurious_apply (S : PhononDrazinSplit 𝕜 V)
    (H₂ : Module.End 𝕜 (V ⊗[𝕜] V)) {s : V ⊗[𝕜] V}
    (hs : tensorCore2Of S.P_core s = 0) :
    deflate2 S.P_core H₂ s = 0 := by
  simp [deflate2, LinearMap.comp_apply, hs]

/-- Invariance of `deflate2` under any spurious 2-phonon shift `s ∈ ker (tensorCore2Of S.P_core)`. -/
theorem deflate2_spurious_shift_invariant (S : PhononDrazinSplit 𝕜 V)
    (H₂ : Module.End 𝕜 (V ⊗[𝕜] V)) (x s : V ⊗[𝕜] V)
    (hs : tensorCore2Of S.P_core s = 0) :
    deflate2 S.P_core H₂ (x + s) = deflate2 S.P_core H₂ x := by
  rw [map_add, deflate2_annihilates_spurious_apply S H₂ hs, add_zero]

/-- `deflate2` has zero leakage into the 2-phonon spurious sector. -/
theorem deflate2_zero_leakage (S : PhononDrazinSplit 𝕜 V)
    (H₂ : Module.End 𝕜 (V ⊗[𝕜] V)) :
    (tensorSpurious2 S.P_core S.Q_rad).comp (deflate2 S.P_core H₂) = 0 := by
  dsimp [deflate2]
  rw [← LinearMap.comp_assoc, S.spurious2_comp_tensorCore2, LinearMap.zero_comp]

/-- `deflate3` annihilates the 3-phonon spurious sector on the right. -/
theorem deflate3_annihilates_spurious (S : PhononDrazinSplit 𝕜 V)
    (H₃ : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V)) :
    (deflate3 S.P_core H₃).comp (tensorSpurious3 S.P_core S.Q_rad) = 0 := by
  dsimp [deflate3]
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, S.tensorCore3_comp_spurious3,
    LinearMap.comp_zero, LinearMap.comp_zero]

/-- Pointwise annihilation of any vector in `ker (tensorCore3Of S.P_core)` by `deflate3`. -/
theorem deflate3_annihilates_spurious_apply (S : PhononDrazinSplit 𝕜 V)
    (H₃ : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V)) {s : (V ⊗[𝕜] V) ⊗[𝕜] V}
    (hs : tensorCore3Of S.P_core s = 0) :
    deflate3 S.P_core H₃ s = 0 := by
  simp [deflate3, LinearMap.comp_apply, hs]

/-- Invariance of `deflate3` under any spurious 3-phonon shift `s ∈ ker (tensorCore3Of S.P_core)`. -/
theorem deflate3_spurious_shift_invariant (S : PhononDrazinSplit 𝕜 V)
    (H₃ : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V)) (x s : (V ⊗[𝕜] V) ⊗[𝕜] V)
    (hs : tensorCore3Of S.P_core s = 0) :
    deflate3 S.P_core H₃ (x + s) = deflate3 S.P_core H₃ x := by
  rw [map_add, deflate3_annihilates_spurious_apply S H₃ hs, add_zero]

/-- `deflate3` has zero leakage into the 3-phonon spurious sector. -/
theorem deflate3_zero_leakage (S : PhononDrazinSplit 𝕜 V)
    (H₃ : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V)) :
    (tensorSpurious3 S.P_core S.Q_rad).comp (deflate3 S.P_core H₃) = 0 := by
  dsimp [deflate3]
  rw [← LinearMap.comp_assoc, S.spurious3_comp_tensorCore3, LinearMap.zero_comp]

/-- Total multi-phonon Drazin block projector on
`W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V)`. -/
def P_multi (W_qp : Type*) [AddCommGroup W_qp] [Module 𝕜 W_qp]
    (S : PhononDrazinSplit 𝕜 V) :
    Module.End 𝕜 (W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V)) :=
  LinearMap.prodMap LinearMap.id
    (LinearMap.prodMap S.P_core
      (LinearMap.prodMap (tensorCore2Of S.P_core) (tensorCore3Of S.P_core)))

/-- Two-sided Drazin-deflated coupled multi-phonon secular operator on
`W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V)`. -/
def deflatedSecularOp (W_qp : Type*) [AddCommGroup W_qp] [Module 𝕜 W_qp]
    (S : PhononDrazinSplit 𝕜 V)
    (H_sec : Module.End 𝕜 (W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V))) :
    Module.End 𝕜 (W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V)) :=
  (P_multi W_qp S).comp (H_sec.comp (P_multi W_qp S))

/-- Idempotence of the coupled multi-phonon block projector `P_multi`. -/
theorem P_multi_idem (W_qp : Type*) [AddCommGroup W_qp] [Module 𝕜 W_qp]
    (S : PhononDrazinSplit 𝕜 V) :
    (P_multi W_qp S).comp (P_multi W_qp S) = P_multi W_qp S := by
  apply LinearMap.ext
  intro x
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact S.P_core_apply_idem x.2.1
  · exact congrArg (fun f : Module.End 𝕜 (V ⊗[𝕜] V) => f x.2.2.1) S.tensorCore2_idem
  · exact congrArg (fun f : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) => f x.2.2.2) S.tensorCore3_idem

/-- Every spurious multi-phonon perturbation `(0, S.Q_rad v₁, s₂, s₃)` with
`s₂ ∈ range (tensorSpurious2 S.P_core S.Q_rad)` and
`s₃ ∈ range (tensorSpurious3 S.P_core S.Q_rad)` lies in `ker (P_multi W_qp S)`,
is annihilated by `deflatedSecularOp`, and induces zero coupling into `W_qp`. -/
theorem multiPhonon_secular_annihilates_spurious
    (W_qp : Type*) [AddCommGroup W_qp] [Module 𝕜 W_qp]
    (S : PhononDrazinSplit 𝕜 V)
    (H_sec : Module.End 𝕜 (W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V)))
    (v₁ : V) (s₂ : V ⊗[𝕜] V) (s₃ : (V ⊗[𝕜] V) ⊗[𝕜] V)
    (hs₂ : s₂ ∈ LinearMap.range (tensorSpurious2 S.P_core S.Q_rad))
    (hs₃ : s₃ ∈ LinearMap.range (tensorSpurious3 S.P_core S.Q_rad)) :
    P_multi W_qp S (0, S.Q_rad v₁, s₂, s₃) = 0 ∧
    deflatedSecularOp W_qp S H_sec (0, S.Q_rad v₁, s₂, s₃) = 0 ∧
    (deflatedSecularOp W_qp S H_sec (0, S.Q_rad v₁, s₂, s₃)).1 = 0 := by
  have h2 : tensorCore2Of S.P_core s₂ = 0 := by
    rw [← S.ker_tensorCore2_eq_range_spurious2] at hs₂
    exact hs₂
  have h3 : tensorCore3Of S.P_core s₃ = 0 := by
    rw [← S.ker_tensorCore3_eq_range_spurious3] at hs₃
    exact hs₃
  have hP : P_multi W_qp S (0, S.Q_rad v₁, s₂, s₃) = 0 := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact S.P_core_apply_Q_rad v₁
    · exact h2
    · exact h3
  have hD : deflatedSecularOp W_qp S H_sec (0, S.Q_rad v₁, s₂, s₃) = 0 := by
    simp [deflatedSecularOp, LinearMap.comp_apply, hP]
  exact ⟨hP, hD, congrArg Prod.fst hD⟩

/-- Shift invariance and core-range invariance of the deflated multi-phonon secular operator. -/
theorem multiPhonon_secular_shift_invariant
    (W_qp : Type*) [AddCommGroup W_qp] [Module 𝕜 W_qp]
    (S : PhononDrazinSplit 𝕜 V)
    (H_sec : Module.End 𝕜 (W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V)))
    (x s : W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V))
    (hs : P_multi W_qp S s = 0) :
    deflatedSecularOp W_qp S H_sec (x + s) = deflatedSecularOp W_qp S H_sec x ∧
    P_multi W_qp S (deflatedSecularOp W_qp S H_sec x) = deflatedSecularOp W_qp S H_sec x := by
  constructor
  · simp [deflatedSecularOp, LinearMap.comp_apply, map_add, hs]
  · have hidem := congrArg
      (fun f : Module.End 𝕜 (W_qp × V × (V ⊗[𝕜] V) × ((V ⊗[𝕜] V) ⊗[𝕜] V)) =>
        f (H_sec (P_multi W_qp S x)))
      (P_multi_idem W_qp S)
    simpa [deflatedSecularOp, LinearMap.comp_apply] using hidem

/-- Over a field `[Field 𝕜]`, any nonzero-energy eigenvector `c + s` of
`deflatedSecularOp` with `c ∈ im P_multi` and `s ∈ ker P_multi` has `s = 0`. -/
theorem multiPhonon_secular_eigen_immunity
    {F : Type*} [Field F] {U : Type*} [AddCommGroup U] [Module F U]
    (W_qp : Type*) [AddCommGroup W_qp] [Module F W_qp]
    (S : PhononDrazinSplit F U)
    (H_sec : Module.End F (W_qp × U × (U ⊗[F] U) × ((U ⊗[F] U) ⊗[F] U)))
    (c s : W_qp × U × (U ⊗[F] U) × ((U ⊗[F] U) ⊗[F] U))
    (E : F)
    (hc : P_multi W_qp S c = c)
    (hs : P_multi W_qp S s = 0)
    (hE : E ≠ 0)
    (heig : deflatedSecularOp W_qp S H_sec (c + s) = E • (c + s)) :
    s = 0 := by
  have hPleft : P_multi W_qp S (deflatedSecularOp W_qp S H_sec (c + s)) =
      deflatedSecularOp W_qp S H_sec (c + s) :=
    (multiPhonon_secular_shift_invariant W_qp S H_sec (c + s) 0 (map_zero _)).2
  have hPright : P_multi W_qp S (E • (c + s)) = E • c := by
    rw [map_smul, map_add, hc, hs, add_zero]
  have hEq : E • (c + s) = E • c := by
    calc
      E • (c + s) = deflatedSecularOp W_qp S H_sec (c + s) := heig.symm
      _ = P_multi W_qp S (deflatedSecularOp W_qp S H_sec (c + s)) := hPleft.symm
      _ = P_multi W_qp S (E • (c + s)) := congrArg (P_multi W_qp S) heig
      _ = E • c := hPright
  have hEs : E • s = 0 := by
    rw [smul_add] at hEq
    have hEq' : E • c + E • s = E • c + 0 := by simpa using hEq
    exact add_left_cancel hEq'
  exact (smul_eq_zero.mp hEs).resolve_left hE

end MultiPhononSecularImmunity

section RealSolovievSecularImmunity

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Effective Soloviev QPM coupling functional deflated through the 2- and 3-phonon
Drazin core projectors. -/
def deflatedCoupling23 (S : PhononDrazinSplit ℝ V)
    (V_couple : (V ⊗[ℝ] V) × ((V ⊗[ℝ] V) ⊗[ℝ] V) →ₗ[ℝ] ℝ)
    (x₂ : V ⊗[ℝ] V) (x₃ : (V ⊗[ℝ] V) ⊗[ℝ] V) : ℝ :=
  V_couple (tensorCore2Of S.P_core x₂, tensorCore3Of S.P_core x₃)

/-- Bridge to `SolovievQuasiparticlePhononEigenproblem.secularDeterminant`:
the effective secular determinant is strictly invariant under spurious 2- and 3-phonon
perturbations `s₂ ∈ range (tensorSpurious2 S.P_core S.Q_rad)` and
`s₃ ∈ range (tensorSpurious3 S.P_core S.Q_rad)`, and vanishes for any nonzero
quasiparticle-phonon eigenvector of the effective QPM Hamiltonian. -/
theorem multiPhonon_secularDeterminant_invariant
    (S : PhononDrazinSplit ℝ V)
    (V_couple : (V ⊗[ℝ] V) × ((V ⊗[ℝ] V) ⊗[ℝ] V) →ₗ[ℝ] ℝ)
    (Eqp Ephon E C D : ℝ)
    (c₂ : V ⊗[ℝ] V) (c₃ : (V ⊗[ℝ] V) ⊗[ℝ] V)
    (s₂ : V ⊗[ℝ] V) (s₃ : (V ⊗[ℝ] V) ⊗[ℝ] V)
    (hs₂ : s₂ ∈ LinearMap.range (tensorSpurious2 S.P_core S.Q_rad))
    (hs₃ : s₃ ∈ LinearMap.range (tensorSpurious3 S.P_core S.Q_rad)) :
    secularDeterminant Eqp Ephon (deflatedCoupling23 S V_couple (c₂ + s₂) (c₃ + s₃)) E =
      secularDeterminant Eqp Ephon (deflatedCoupling23 S V_couple c₂ c₃) E ∧
    (((qpnmHamiltonian Eqp Ephon (deflatedCoupling23 S V_couple (c₂ + s₂) (c₃ + s₃))).mulVec
        (qpnmState C D) = E • qpnmState C D ∧ (C ≠ 0 ∨ D ≠ 0)) →
      secularDeterminant Eqp Ephon (deflatedCoupling23 S V_couple c₂ c₃) E = 0) := by
  have h2 : tensorCore2Of S.P_core s₂ = 0 := by
    rw [← S.ker_tensorCore2_eq_range_spurious2] at hs₂
    exact hs₂
  have h3 : tensorCore3Of S.P_core s₃ = 0 := by
    rw [← S.ker_tensorCore3_eq_range_spurious3] at hs₃
    exact hs₃
  have hV : deflatedCoupling23 S V_couple (c₂ + s₂) (c₃ + s₃) =
      deflatedCoupling23 S V_couple c₂ c₃ := by
    simp [deflatedCoupling23, map_add, h2, h3]
  refine ⟨by rw [hV], ?_⟩
  rintro ⟨heig, hnz⟩
  rw [← hV]
  exact secularDeterminant_eq_zero_of_eigenvector Eqp Ephon
    (deflatedCoupling23 S V_couple (c₂ + s₂) (c₃ + s₃)) E C D heig hnz

end RealSolovievSecularImmunity

/-! ## Section 6: `Index2Drazin` Tensor Nilpotency Bridge (`M₂`, `M₃`, `N₂`, `N₃`) -/

section Index2DrazinTensorNilpotencyBridge

variable {𝕜 : Type*} [CommRing 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Additive 2-phonon generator `M ⊗ id + id ⊗ M` on `V ⊗[𝕜] V`. -/
def M₂ (D : Index2Drazin 𝕜 V) : Module.End 𝕜 (V ⊗[𝕜] V) :=
  TensorProduct.map D.M LinearMap.id + TensorProduct.map LinearMap.id D.M

/-- Additive 3-phonon generator `M₂ ⊗ id + id ⊗ M` on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
def M₃ (D : Index2Drazin 𝕜 V) : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  TensorProduct.map (M₂ D) (LinearMap.id : V →ₗ[𝕜] V) +
    TensorProduct.map (LinearMap.id : Module.End 𝕜 (V ⊗[𝕜] V)) D.M

/-- Additive 2-phonon radical generator `N_rad ⊗ id + id ⊗ N_rad` on `V ⊗[𝕜] V`. -/
def N₂ (D : Index2Drazin 𝕜 V) : Module.End 𝕜 (V ⊗[𝕜] V) :=
  TensorProduct.map D.Nrad LinearMap.id + TensorProduct.map LinearMap.id D.Nrad

/-- Additive 3-phonon radical generator `N₂ ⊗ id + id ⊗ N_rad` on `(V ⊗[𝕜] V) ⊗[𝕜] V`. -/
def N₃ (D : Index2Drazin 𝕜 V) : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
  TensorProduct.map (N₂ D) (LinearMap.id : V →ₗ[𝕜] V) +
    TensorProduct.map (LinearMap.id : Module.End 𝕜 (V ⊗[𝕜] V)) D.Nrad

private lemma Nrad_apply_Nrad (D : Index2Drazin 𝕜 V) (v : V) :
    D.Nrad (D.Nrad v) = 0 := by
  have h := congrArg (fun f : V →ₗ[𝕜] V => f v) D.Nrad_sq_eq_zero
  simpa [LinearMap.comp_apply] using h

private lemma Pcore_comp_Nrad (D : Index2Drazin 𝕜 V) :
    D.Pcore.comp D.Nrad = 0 := by
  calc
    D.Pcore.comp D.Nrad = D.Pcore.comp (D.M.comp D.Qrad) := rfl
    _ = (D.Pcore.comp D.M).comp D.Qrad := (LinearMap.comp_assoc _ _ _).symm
    _ = (D.M.comp D.Pcore).comp D.Qrad := by rw [D.Pcore_comp_M]
    _ = D.M.comp (D.Pcore.comp D.Qrad) := LinearMap.comp_assoc _ _ _
    _ = 0 := by rw [D.Pcore_comp_Qrad, LinearMap.comp_zero]

private lemma Pcore_apply_Nrad (D : Index2Drazin 𝕜 V) (v : V) :
    D.Pcore (D.Nrad v) = 0 := by
  have h := congrArg (fun f : V →ₗ[𝕜] V => f v) (Pcore_comp_Nrad D)
  simpa [LinearMap.comp_apply] using h

private lemma Pcore_apply_M (D : Index2Drazin 𝕜 V) (v : V) :
    D.Pcore (D.M v) = D.M (D.Pcore v) := by
  have h := congrArg (fun f : V →ₗ[𝕜] V => f v) D.Pcore_comp_M
  simpa [LinearMap.comp_apply] using h

/-- `M₂` commutes with `tensorCore2 D`. -/
theorem M₂_comm_tensorCore2 (D : Index2Drazin 𝕜 V) :
    (M₂ D).comp (tensorCore2 D) = (tensorCore2 D).comp (M₂ D) := by
  ext u v
  simp [M₂, tensorCore2, LinearMap.comp_apply, Pcore_apply_M, map_add]

/-- `M₃` commutes with `tensorCore3 D`. -/
theorem M₃_comm_tensorCore3 (D : Index2Drazin 𝕜 V) :
    (M₃ D).comp (tensorCore3 D) = (tensorCore3 D).comp (M₃ D) := by
  apply TensorProduct.ext
  refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
  have h2 : M₂ D (tensorCore2 D x) = tensorCore2 D (M₂ D x) := by
    have h := congrArg (fun f : Module.End 𝕜 (V ⊗[𝕜] V) => f x) (M₂_comm_tensorCore2 D)
    simpa [LinearMap.comp_apply] using h
  simp [M₃, tensorCore3, LinearMap.comp_apply, h2, Pcore_apply_M, map_add]

private lemma tensorMap_id_pow {U W : Type*}
    [AddCommGroup U] [Module 𝕜 U] [AddCommGroup W] [Module 𝕜 W]
    (f : Module.End 𝕜 U) (n : ℕ) :
    (TensorProduct.map f (LinearMap.id : Module.End 𝕜 W)) ^ n =
      TensorProduct.map (f ^ n) (LinearMap.id : Module.End 𝕜 W) := by
  induction n with
  | zero =>
      change LinearMap.id = TensorProduct.map LinearMap.id LinearMap.id
      exact TensorProduct.map_id.symm
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext x y
      simp [mul_apply_eq_comp]

private lemma id_tensorMap_pow {U W : Type*}
    [AddCommGroup U] [Module 𝕜 U] [AddCommGroup W] [Module 𝕜 W]
    (g : Module.End 𝕜 W) (n : ℕ) :
    (TensorProduct.map (LinearMap.id : Module.End 𝕜 U) g) ^ n =
      TensorProduct.map (LinearMap.id : Module.End 𝕜 U) (g ^ n) := by
  induction n with
  | zero =>
      change LinearMap.id = TensorProduct.map LinearMap.id LinearMap.id
      exact TensorProduct.map_id.symm
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext x y
      simp [mul_apply_eq_comp]

/-- The 2-phonon radical generator `N₂` has index at most 3 (`N₂ ^ 3 = 0`). -/
theorem N₂_pow_three_eq_zero (D : Index2Drazin 𝕜 V) :
    N₂ D ^ 3 = 0 := by
  let L : Module.End 𝕜 (V ⊗[𝕜] V) := TensorProduct.map D.Nrad (LinearMap.id : Module.End 𝕜 V)
  let R : Module.End 𝕜 (V ⊗[𝕜] V) := TensorProduct.map (LinearMap.id : Module.End 𝕜 V) D.Nrad
  have hcomm : Commute L R := by
    ext u v
    simp [L, R, mul_apply_eq_comp]
  have hN2 : D.Nrad ^ 2 = 0 := by
    rw [pow_two, Module.End.mul_eq_comp, D.Nrad_sq_eq_zero]
  have hL2 : L ^ 2 = 0 := by
    dsimp [L]
    rw [tensorMap_id_pow, hN2]
    ext u v
    simp
  have hR2 : R ^ 2 = 0 := by
    dsimp [R]
    rw [id_tensorMap_pow, hN2]
    ext u v
    simp
  change (L + R) ^ 3 = 0
  rw [hcomm.add_pow]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hi3 : i ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases Nat.lt_or_ge i 2 with hi_lt | hi_ge
  · have h3i : 2 ≤ 3 - i := by omega
    have hRpow : R ^ (3 - i) = 0 := by
      rw [← Nat.add_sub_of_le h3i, pow_add, hR2, zero_mul]
    rw [hRpow, mul_zero, zero_mul]
  · have hLpow : L ^ i = 0 := by
      rw [← Nat.add_sub_of_le hi_ge, pow_add, hL2, zero_mul]
    rw [hLpow, zero_mul, zero_mul]

/-- The 3-phonon radical generator `N₃` has index at most 4 (`N₃ ^ 4 = 0`). -/
theorem N₃_pow_four_eq_zero (D : Index2Drazin 𝕜 V) :
    N₃ D ^ 4 = 0 := by
  let C : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
    TensorProduct.map (N₂ D) (LinearMap.id : V →ₗ[𝕜] V)
  let R : Module.End 𝕜 ((V ⊗[𝕜] V) ⊗[𝕜] V) :=
    TensorProduct.map (LinearMap.id : Module.End 𝕜 (V ⊗[𝕜] V)) D.Nrad
  have hcomm : Commute C R := by
    change C * R = R * C
    apply TensorProduct.ext
    refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
    simp [C, R, mul_apply_eq_comp]
  have hN2 : D.Nrad ^ 2 = 0 := by
    rw [pow_two, Module.End.mul_eq_comp, D.Nrad_sq_eq_zero]
  have hC3 : C ^ 3 = 0 := by
    dsimp [C]
    rw [tensorMap_id_pow, N₂_pow_three_eq_zero D]
    apply TensorProduct.ext
    refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
    simp
  have hR2 : R ^ 2 = 0 := by
    dsimp [R]
    rw [id_tensorMap_pow, hN2]
    apply TensorProduct.ext
    refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
    simp
  change (C + R) ^ 4 = 0
  rw [hcomm.add_pow]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hi4 : i ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases Nat.lt_or_ge i 3 with hi_lt | hi_ge
  · have h4i : 2 ≤ 4 - i := by omega
    have hRpow : R ^ (4 - i) = 0 := by
      rw [← Nat.add_sub_of_le h4i, pow_add, hR2, zero_mul]
    rw [hRpow, mul_zero, zero_mul]
  · have hCpow : C ^ i = 0 := by
      rw [← Nat.add_sub_of_le hi_ge, pow_add, hC3, zero_mul]
    rw [hCpow, zero_mul, zero_mul]

/-- `tensorCore2 D` strictly annihilates the 2-phonon radical generator `N₂ D`. -/
theorem tensorCore2_comp_N₂_eq_zero (D : Index2Drazin 𝕜 V) :
    (tensorCore2 D).comp (N₂ D) = 0 := by
  ext u v
  simp [tensorCore2, N₂, LinearMap.comp_apply, Pcore_apply_Nrad]

/-- `tensorCore3 D` strictly annihilates the 3-phonon radical generator `N₃ D`. -/
theorem tensorCore3_comp_N₃_eq_zero (D : Index2Drazin 𝕜 V) :
    (tensorCore3 D).comp (N₃ D) = 0 := by
  apply TensorProduct.ext
  refine LinearMap.ext fun x => LinearMap.ext fun w => ?_
  have h2 : tensorCore2 D (N₂ D x) = 0 := by
    have h := congrArg (fun f : Module.End 𝕜 (V ⊗[𝕜] V) => f x) (tensorCore2_comp_N₂_eq_zero D)
    simpa [LinearMap.comp_apply] using h
  simp [tensorCore3, N₃, LinearMap.comp_apply, h2, Pcore_apply_Nrad]

end Index2DrazinTensorNilpotencyBridge

end InfoGeometry.Nuclear.QPMPhononDrazinDeflation
end noncomputable section
