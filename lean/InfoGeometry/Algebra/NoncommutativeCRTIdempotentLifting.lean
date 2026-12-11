/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.NoncommutativeCRT
import InfoGeometry.Core.IdempotentIdealLifting
set_option autoImplicit false

/-!
# CRT reconstruction followed by polynomial idempotent lifting

These theorems join explicit two-sided Bézout reconstruction to the existing
Newton–Peirce polynomial. They preserve both prescribed residues and produce
an exact ambient idempotent when the intersection ideal is nilpotent. The
result feeds the existing associative Peirce corner theorems; no centrality
or ambient direct-product decomposition is asserted.
-/

namespace InfoGeometry.Algebra.NoncommutativeCRT

open InfoGeometry.Core.IdempotentGraphGrassmannian

variable {R : Type*} [Ring R]
variable (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided]
variable {u v a b : R}

/-- Explicit two-stage lifting, with an arbitrary certified iteration bound. -/
theorem rightGlue_iterates_idempotent_lift
    (hu : u ∈ I) (hv : v ∈ J) (huv : u + v = 1)
    (ha : idempotencyDefect a ∈ I) (hb : idempotencyDefect b ∈ J)
    {m n : ℕ} (hK : (I ⊓ J) ^ m = ⊥) (hmn : m ≤ 2 ^ n) :
    IsIdempotentElem (newtonPeirceStep^[n] (rightGlue u v a b)) ∧
      newtonPeirceStep^[n] (rightGlue u v a b) - a ∈ I ∧
      newtonPeirceStep^[n] (rightGlue u v a b) - b ∈ J := by
  have hseed : idempotencyDefect (rightGlue u v a b) ∈ I ⊓ J :=
    rightGlue_sq_sub_mem_inf I J hu hv huv ha hb
  obtain ⟨he, hdiff⟩ :=
    newtonPeirceStep_iterates_lift_of_ideal_pow_eq_bot (I ⊓ J) hseed hK hmn
  obtain ⟨hI, hJ⟩ := rightGlue_sub_mem I J hu hv huv a b
  exact ⟨he, by simpa only [sub_add_sub_cancel] using I.add_mem hdiff.1 hI,
    by simpa only [sub_add_sub_cancel] using J.add_mem hdiff.2 hJ⟩

/-- `Nat.clog 2 m` is the specified sufficient number of corrections. -/
theorem rightGlue_clog_idempotent_lift
    (hu : u ∈ I) (hv : v ∈ J) (huv : u + v = 1)
    (ha : idempotencyDefect a ∈ I) (hb : idempotencyDefect b ∈ J)
    {m : ℕ} (hK : (I ⊓ J) ^ m = ⊥) :
    IsIdempotentElem (newtonPeirceStep^[Nat.clog 2 m] (rightGlue u v a b)) ∧
      newtonPeirceStep^[Nat.clog 2 m] (rightGlue u v a b) - a ∈ I ∧
      newtonPeirceStep^[Nat.clog 2 m] (rightGlue u v a b) - b ∈ J :=
  rightGlue_iterates_idempotent_lift I J hu hv huv ha hb hK
    (Nat.le_pow_clog (by decide) m)

/-- The exact lift supplies genuine square-zero off-diagonal Peirce corners. -/
theorem rightGlue_lift_peirce_offDiagonal_sq_zero
    (hu : u ∈ I) (hv : v ∈ J) (huv : u + v = 1)
    (ha : idempotencyDefect a ∈ I) (hb : idempotencyDefect b ∈ J)
    {m n : ℕ} (hK : (I ⊓ J) ^ m = ⊥) (hmn : m ≤ 2 ^ n) (x : R) :
    let e := newtonPeirceStep^[n] (rightGlue u v a b)
    InfoGeometry.Core.PeirceDecomposition.component10 e x *
        InfoGeometry.Core.PeirceDecomposition.component10 e x = 0 ∧
      InfoGeometry.Core.PeirceDecomposition.component01 e x *
        InfoGeometry.Core.PeirceDecomposition.component01 e x = 0 := by
  dsimp
  have he := (rightGlue_iterates_idempotent_lift I J hu hv huv ha hb hK hmn).1
  exact ⟨InfoGeometry.Core.PeirceDecomposition.component10_sq_eq_zero _ x he.eq,
    InfoGeometry.Core.PeirceDecomposition.component01_sq_eq_zero _ x he.eq⟩

section Finite

variable {ι : Type*} [Finite ι] (F : ι → Ideal R) [∀ i, (F i).IsTwoSided]

/-- Finitely many modular idempotents lift simultaneously to one ambient
idempotent when their common intersection is nilpotent. -/
theorem finite_idempotent_lift
    (hF : Pairwise fun i j => F i ⊔ F j = ⊤)
    (a : ι → R) (ha : ∀ i, idempotencyDefect (a i) ∈ F i)
    {m : ℕ} (hK : (⨅ i, F i) ^ m = ⊥) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ i, e - a i ∈ F i := by
  obtain ⟨q, hq⟩ := quotientInfToPiQuotient_surjective F hF
    (fun i => Ideal.Quotient.mk (F i) (a i))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hres (i : ι) : x - a i ∈ F i :=
    (Submodule.Quotient.eq (F i)).mp (congr_fun hq i)
  have hseed : idempotencyDefect x ∈ ⨅ i, F i := by
    apply (Submodule.mem_iInf F).mpr
    intro i
    have hd := sq_sub_congr (F i) (hres i)
    simpa only [idempotencyDefect, sub_add_cancel] using (F i).add_mem hd (ha i)
  obtain ⟨he, hc⟩ := newtonPeirceStep_clog_lift_of_ideal_pow_eq_bot
    (⨅ i, F i) hseed hK
  refine ⟨newtonPeirceStep^[Nat.clog 2 m] x, he, fun i => ?_⟩
  have hci : newtonPeirceStep^[Nat.clog 2 m] x - x ∈ F i :=
    (iInf_le F i) hc
  simpa only [sub_add_sub_cancel] using (F i).add_mem hci (hres i)

end Finite

end InfoGeometry.Algebra.NoncommutativeCRT
