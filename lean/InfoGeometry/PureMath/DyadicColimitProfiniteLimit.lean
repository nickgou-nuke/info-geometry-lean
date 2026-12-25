/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.FilteredColimitProjectiveLimit
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Dyadic Inductive Colimit and Profinite Inverse Limit

Pure-mathematics formalization of the two canonical limit arithmetic schemes:

1. **Dyadic Inductive Colimit Tower ($M_k := 2^{-kB}\mathbb{Z} \subset \mathbb{Q}$):**
   * `dyadicStage B k : AddSubgroup ℚ` representing $2^{-kB}\mathbb{Z} \subset \mathbb{Q}$,
     monotonicity `dyadic_stage_mono` ($k_1 \le k_2 \implies M_{k_1} \le M_{k_2}$),
     and the embedding `int_embed_dyadicStage B k : ℤ →+ dyadicStage B k` together with
     the stage scaling equivalence `dyadicStageScaleEquiv B k : ℤ ≃+ dyadicStage B k`.
   * `dyadicRationals : Subring ℚ` representing $\mathbb{Z}[1/2] \subset \mathbb{Q}$,
     identified with $\bigcup_k M_k$ for $0 < B$, with `Localization.Away ((2 ^ B : ℕ) : ℤ)`
     via `locAwayTwoPowEquivDyadicRationals`, and with
     `FilteredColimitProjectiveLimit.RadixDyadicColimit B` via
     `radixDyadicColimitEquivDyadicRationals`.

2. **Profinite Inverse Limit ($\varprojlim_n \mathbb{Z}/n\mathbb{Z}$):**
   * `ProfiniteCompatible` and `ProfiniteIntegers` (reusing `ZHat` from
     `InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge` and `zHatIsoLimit` from
     `InfoGeometry.PureMath.FilteredColimitProjectiveLimit`).
   * Surjectivity of transition maps `ZMod.castHom h (ZMod n₁)` and projections `profiniteProj n`.
   * Injective canonical embedding `intToProfinite : ℤ →+* ProfiniteIntegers` and exact
     stage-kernel characterization `int_to_profinite_kernel_stage`.

Naming mapping to `ORIGINAL_REQUEST.md` (R1):
* `dyadic_stage_mono` ↔ R1 `dyadicStage_mono` (`snake_case` theorem convention)
* `int_to_profinite_kernel_stage` ↔ R1 `intToProfinite_kernel_stage` (`snake_case` theorem convention)
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.DyadicColimitProfiniteLimit

open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit

/-! ## 1. Dyadic Inductive Colimit Tower $M_k := 2^{-kB}\mathbb{Z} \subset \mathbb{Q}$ -/

section DyadicColimitTower

/-- Stage-$k$ radix-$2^B$ additive subgroup $M_k := 2^{-kB}\mathbb{Z} \subset \mathbb{Q}$. -/
def dyadicStage (B k : ℕ) : AddSubgroup ℚ where
  carrier := { q : ℚ | ∃ z : ℤ, q = (z : ℚ) / (2 : ℚ) ^ (k * B) }
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩
    refine ⟨za + zb, ?_⟩
    push_cast
    ring
  neg_mem' := by
    rintro a ⟨za, rfl⟩
    refine ⟨-za, ?_⟩
    push_cast
    ring

@[simp]
theorem mem_dyadic_stage_iff (B k : ℕ) (q : ℚ) :
    q ∈ dyadicStage B k ↔ ∃ z : ℤ, q = (z : ℚ) / (2 : ℚ) ^ (k * B) :=
  Iff.rfl

/-- Stage inclusion monotonicity `M_{k₁} ≤ M_{k₂}` for `k₁ ≤ k₂`. -/
theorem dyadic_stage_mono {B k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    dyadicStage B k₁ ≤ dyadicStage B k₂ := by
  intro q hq
  rcases hq with ⟨z, rfl⟩
  refine ⟨z * (2 : ℤ) ^ ((k₂ - k₁) * B), ?_⟩
  have hexp : k₂ * B = k₁ * B + (k₂ - k₁) * B := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' h]
  rw [hexp, pow_add]
  have hpow : (2 : ℚ) ^ ((k₂ - k₁) * B) ≠ 0 := by positivity
  push_cast
  field_simp [hpow]

/-- Subring of dyadic rationals $\mathbb{Z}[1/2] \subset \mathbb{Q}$. -/
def dyadicRationals : Subring ℚ where
  carrier := { q : ℚ | ∃ k : ℕ, ∃ z : ℤ, q = (z : ℚ) / (2 : ℚ) ^ k }
  mul_mem' := by
    rintro a b ⟨ka, za, rfl⟩ ⟨kb, zb, rfl⟩
    refine ⟨ka + kb, za * zb, ?_⟩
    rw [pow_add]
    push_cast
    ring
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨ka, za, rfl⟩ ⟨kb, zb, rfl⟩
    refine ⟨ka + kb, za * (2 : ℤ) ^ kb + zb * (2 : ℤ) ^ ka, ?_⟩
    rw [pow_add]
    have hka : (2 : ℚ) ^ ka ≠ 0 := by positivity
    have hkb : (2 : ℚ) ^ kb ≠ 0 := by positivity
    push_cast
    field_simp [hka, hkb]
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨k, z, rfl⟩
    refine ⟨k, -z, ?_⟩
    push_cast
    ring

@[simp]
theorem mem_dyadic_rationals_iff (q : ℚ) :
    q ∈ dyadicRationals ↔ ∃ k : ℕ, ∃ z : ℤ, q = (z : ℚ) / (2 : ℚ) ^ k :=
  Iff.rfl

theorem dyadic_stage_le_dyadic_rationals (B k : ℕ) :
    (dyadicStage B k : Set ℚ) ⊆ (dyadicRationals : Set ℚ) := by
  intro q hq
  rcases hq with ⟨z, rfl⟩
  exact ⟨k * B, z, rfl⟩

/-- For positive radix width `0 < B`, $\mathbb{Z}[1/2] = \bigcup_{k \in \mathbb{N}} 2^{-kB}\mathbb{Z}$. -/
theorem dyadic_rationals_eq_iunion {B : ℕ} (hB : 0 < B) :
    (dyadicRationals : Set ℚ) = ⋃ k : ℕ, (dyadicStage B k : Set ℚ) := by
  ext q
  constructor
  · rintro ⟨m, z, rfl⟩
    have hm : m ≤ m * B := Nat.le_mul_of_pos_right m hB
    have hexp : m * B = m + (m * B - m) := (Nat.add_sub_cancel' hm).symm
    refine Set.mem_iUnion.mpr ⟨m, z * (2 : ℤ) ^ (m * B - m), ?_⟩
    rw [hexp, pow_add]
    have hpow : (2 : ℚ) ^ (m * B - m) ≠ 0 := by positivity
    push_cast
    field_simp [hpow]
    rw [Nat.add_sub_cancel_left]
  · intro hq
    rcases Set.mem_iUnion.mp hq with ⟨k, hk⟩
    exact dyadic_stage_le_dyadic_rationals B k hk

/-- Canonical additive embedding `ℤ →+ dyadicStage B k` sending `z` to `(z : ℚ)`. -/
def int_embed_dyadicStage (B k : ℕ) : ℤ →+ dyadicStage B k where
  toFun z := ⟨(z : ℚ), ⟨z * (2 : ℤ) ^ (k * B), by
    have hpow : (2 : ℚ) ^ (k * B) ≠ 0 := by positivity
    push_cast
    field_simp [hpow]⟩⟩
  map_zero' := by
    ext
    simp
  map_add' x y := by
    ext
    simp

@[simp]
theorem int_embed_dyadic_stage_coe (B k : ℕ) (z : ℤ) :
    ((int_embed_dyadicStage B k z : dyadicStage B k) : ℚ) = (z : ℚ) := rfl

theorem int_embed_dyadic_stage_injective (B k : ℕ) :
    Function.Injective (int_embed_dyadicStage B k) := by
  intro a b hab
  exact Int.cast_injective (congrArg Subtype.val hab)

/-- Canonical additive isomorphism `ℤ ≃+ dyadicStage B k` via scaling by `2 ^ (-(k * B))`. -/
def dyadicStageScaleEquiv (B k : ℕ) : ℤ ≃+ dyadicStage B k where
  toFun z := ⟨(z : ℚ) / (2 : ℚ) ^ (k * B), ⟨z, rfl⟩⟩
  invFun q := q.2.choose
  left_inv z := by
    have hz : ((⟨(z : ℚ) / (2 : ℚ) ^ (k * B), ⟨z, rfl⟩⟩ : dyadicStage B k) : ℚ) =
        ((⟨(z : ℚ) / (2 : ℚ) ^ (k * B), ⟨z, rfl⟩⟩ : dyadicStage B k).2.choose : ℚ) /
          (2 : ℚ) ^ (k * B) :=
      (⟨(z : ℚ) / (2 : ℚ) ^ (k * B), ⟨z, rfl⟩⟩ : dyadicStage B k).2.choose_spec
    have hpow : (2 : ℚ) ^ (k * B) ≠ 0 := by positivity
    have hmul : (z : ℚ) * (2 : ℚ) ^ (k * B) =
        ((⟨(z : ℚ) / (2 : ℚ) ^ (k * B), ⟨z, rfl⟩⟩ : dyadicStage B k).2.choose : ℚ) *
          (2 : ℚ) ^ (k * B) :=
      (div_eq_div_iff hpow hpow).mp hz
    exact (Int.cast_injective (mul_right_cancel₀ hpow hmul)).symm
  right_inv q := by
    ext
    exact q.2.choose_spec.symm
  map_add' x y := by
    ext
    push_cast
    ring

@[simp]
theorem dyadic_stage_scale_equiv_coe (B k : ℕ) (z : ℤ) :
    ((dyadicStageScaleEquiv B k z : dyadicStage B k) : ℚ) =
      (z : ℚ) / (2 : ℚ) ^ (k * B) := rfl

theorem dyadic_stage_scale_equiv_compat (B : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (z : ℤ) :
    AddSubgroup.inclusion (dyadic_stage_mono h) (dyadicStageScaleEquiv B k₁ z) =
      dyadicStageScaleEquiv B k₂ (radixDyadicTrans B h z) := by
  ext
  simp only [AddSubgroup.coe_inclusion, dyadic_stage_scale_equiv_coe,
    radix_dyadic_trans_apply]
  have hexp : k₂ * B = k₁ * B + (k₂ - k₁) * B := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' h]
  have hmul : ((2 ^ B : ℕ) : ℤ) ^ (k₂ - k₁) = (2 : ℤ) ^ ((k₂ - k₁) * B) := by
    push_cast
    rw [← pow_mul]
    congr 1
    ring
  rw [hmul, hexp, pow_add]
  have hpow : (2 : ℚ) ^ ((k₂ - k₁) * B) ≠ 0 := by positivity
  push_cast
  field_simp [hpow]

theorem int_embed_eq_dyadic_stage_scale (B k : ℕ) (z : ℤ) :
    int_embed_dyadicStage B k z =
      dyadicStageScaleEquiv B k (radixDyadicTrans B (Nat.zero_le k) z) := by
  ext
  simp only [int_embed_dyadic_stage_coe, dyadic_stage_scale_equiv_coe,
    radix_dyadic_trans_apply,
    Nat.sub_zero]
  have hmul : ((2 ^ B : ℕ) : ℤ) ^ k = (2 : ℤ) ^ (k * B) := by
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hmul]
  have hpow : (2 : ℚ) ^ (k * B) ≠ 0 := by positivity
  push_cast
  field_simp [hpow]

private lemma two_pow_is_unit_dyadic_rationals (B : ℕ) :
    IsUnit (algebraMap ℤ dyadicRationals ((2 ^ B : ℕ) : ℤ)) := by
  refine ⟨⟨algebraMap ℤ dyadicRationals ((2 ^ B : ℕ) : ℤ),
    ⟨1 / (2 : ℚ) ^ B, ⟨B, 1, by simp⟩⟩, ?_, ?_⟩, rfl⟩
  · ext
    change (((2 ^ B : ℕ) : ℤ) : ℚ) * (1 / (2 : ℚ) ^ B) = 1
    have hpow : (2 : ℚ) ^ B ≠ 0 := by positivity
    push_cast
    field_simp [hpow]
  · ext
    change (1 / (2 : ℚ) ^ B) * (((2 ^ B : ℕ) : ℤ) : ℚ) = 1
    have hpow : (2 : ℚ) ^ B ≠ 0 := by positivity
    push_cast
    field_simp [hpow]

private def locAwayTwoPowToDyadicRationals (B : ℕ) :
    Localization.Away ((2 ^ B : ℕ) : ℤ) →+* dyadicRationals :=
  IsLocalization.Away.lift ((2 ^ B : ℕ) : ℤ) (g := algebraMap ℤ dyadicRationals)
    (two_pow_is_unit_dyadic_rationals B)

private theorem loc_away_two_pow_to_dyadic_rationals_val (B k : ℕ) (x : ℤ) :
    (locAwayTwoPowToDyadicRationals B
      (IsLocalization.mk' (Localization.Away ((2 ^ B : ℕ) : ℤ)) x
        (⟨((2 ^ B : ℕ) : ℤ) ^ k, k, rfl⟩ : Submonoid.powers ((2 ^ B : ℕ) : ℤ))) : ℚ) =
      (x : ℚ) / (2 : ℚ) ^ (k * B) := by
  let den : Submonoid.powers ((2 ^ B : ℕ) : ℤ) := ⟨((2 ^ B : ℕ) : ℤ) ^ k, k, rfl⟩
  have hmk : IsLocalization.mk' (Localization.Away ((2 ^ B : ℕ) : ℤ)) x den *
      algebraMap ℤ (Localization.Away ((2 ^ B : ℕ) : ℤ)) (den : ℤ) =
      algebraMap ℤ (Localization.Away ((2 ^ B : ℕ) : ℤ)) x :=
    IsLocalization.mk'_spec (Localization.Away ((2 ^ B : ℕ) : ℤ)) x den
  have hmap := congrArg (locAwayTwoPowToDyadicRationals B) hmk
  rw [map_mul] at hmap
  have hcomp := IsLocalization.Away.lift_comp
    (S := Localization.Away ((2 ^ B : ℕ) : ℤ)) ((2 ^ B : ℕ) : ℤ)
    (two_pow_is_unit_dyadic_rationals B)
  have hlhs : locAwayTwoPowToDyadicRationals B
      (algebraMap ℤ (Localization.Away ((2 ^ B : ℕ) : ℤ)) (den : ℤ)) =
      algebraMap ℤ dyadicRationals (den : ℤ) :=
    RingHom.congr_fun hcomp (den : ℤ)
  have hrhs : locAwayTwoPowToDyadicRationals B
      (algebraMap ℤ (Localization.Away ((2 ^ B : ℕ) : ℤ)) x) =
      algebraMap ℤ dyadicRationals x :=
    RingHom.congr_fun hcomp x
  have hrat := congrArg Subtype.val hmap
  rw [hlhs, hrhs] at hrat
  change (locAwayTwoPowToDyadicRationals B
      (IsLocalization.mk' (Localization.Away ((2 ^ B : ℕ) : ℤ)) x den) : ℚ) *
      ((((2 ^ B : ℕ) : ℤ) ^ k : ℤ) : ℚ) = (x : ℚ) at hrat
  have hden_eq : ((((2 ^ B : ℕ) : ℤ) ^ k : ℤ) : ℚ) = (2 : ℚ) ^ (k * B) := by
    push_cast
    rw [← pow_mul, mul_comm]
  have hpow : (2 : ℚ) ^ (k * B) ≠ 0 := by positivity
  rw [hden_eq] at hrat
  exact eq_div_of_mul_eq hpow hrat

/-- Explicit ring isomorphism `Localization.Away ((2 ^ B : ℕ) : ℤ) ≃+* dyadicRationals`
for every positive radix width `0 < B`. -/
def locAwayTwoPowEquivDyadicRationals (B : ℕ) (hB : 0 < B) :
    Localization.Away ((2 ^ B : ℕ) : ℤ) ≃+* dyadicRationals :=
  let fwd := locAwayTwoPowToDyadicRationals B
  have hfwd_inj : Function.Injective fwd := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨x, ⟨s, k, hsk⟩⟩, hmk⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers ((2 ^ B : ℕ) : ℤ)) y
    dsimp only at hmk
    have hs_eq : (⟨((2 ^ B : ℕ) : ℤ) ^ k, k, rfl⟩ :
        Submonoid.powers ((2 ^ B : ℕ) : ℤ)) = ⟨s, k, hsk⟩ :=
      Subtype.ext hsk
    rw [← hs_eq] at hmk
    rw [← hmk] at hy ⊢
    have hval := loc_away_two_pow_to_dyadic_rationals_val B k x
    rw [hy, ZeroMemClass.coe_zero] at hval
    have hpow : (2 : ℚ) ^ (k * B) ≠ 0 := by positivity
    have hx0_q : (x : ℚ) = 0 := (div_eq_zero_iff.mp hval.symm).resolve_right hpow
    have hx0 : x = 0 := Int.cast_injective hx0_q
    subst hx0
    simp
  have hfwd_surj : Function.Surjective fwd := by
    intro q
    have hq_mem : (q : ℚ) ∈ (dyadicRationals : Set ℚ) := q.2
    rw [dyadic_rationals_eq_iunion hB] at hq_mem
    rcases Set.mem_iUnion.mp hq_mem with ⟨k, z, hz⟩
    refine ⟨IsLocalization.mk' (Localization.Away ((2 ^ B : ℕ) : ℤ)) z
      (⟨((2 ^ B : ℕ) : ℤ) ^ k, k, rfl⟩ : Submonoid.powers ((2 ^ B : ℕ) : ℤ)), ?_⟩
    ext
    rw [loc_away_two_pow_to_dyadic_rationals_val B k z, ← hz]
  RingEquiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩

/-- Explicit `AddEquiv` identifying `RadixDyadicColimit B` with `dyadicRationals` for `0 < B`. -/
def radixDyadicColimitEquivDyadicRationals (B : ℕ) (hB : 0 < B) :
    RadixDyadicColimit B ≃+ dyadicRationals :=
  (radixDyadicColimitEquivLoc B).trans (locAwayTwoPowEquivDyadicRationals B hB).toAddEquiv

theorem radix_dyadic_colimit_equiv_dyadic_rationals_of (B : ℕ) (hB : 0 < B)
    (k : ℕ) (z : ℤ) :
    ((radixDyadicColimitEquivDyadicRationals B hB
      (AddCommGroup.DirectLimit.of (radixDyadicStageSys B)
        (fun _ _ h => radixDyadicTrans B h) k z) : dyadicRationals) : ℚ) =
      (z : ℚ) / (2 : ℚ) ^ (k * B) := by
  change (locAwayTwoPowToDyadicRationals B
    (radixDyadicColimitToLoc B (AddCommGroup.DirectLimit.of (radixDyadicStageSys B)
      (fun _ _ h => radixDyadicTrans B h) k z)) : ℚ) = (z : ℚ) / (2 : ℚ) ^ (k * B)
  rw [radix_dyadic_colimit_to_loc_of]
  exact loc_away_two_pow_to_dyadic_rationals_val B k z

end DyadicColimitTower

/-! ## 2. Profinite Inverse Limit $\varprojlim_n \mathbb{Z}/n\mathbb{Z}$ -/

section ProfiniteInverseLimit

/-- Divisibility-compatibility predicate for sequences in `∀ n : ℕ+, ZMod n`. -/
def ProfiniteCompatible (x : ∀ n : ℕ+, ZMod n) : Prop :=
  ∀ {n₁ n₂ : ℕ+} (h : (n₁ : ℕ) ∣ (n₂ : ℕ)), ZMod.castHom h (ZMod n₁) (x n₂) = x n₁

/-- Profinite completion $\widehat{\mathbb{Z}} = \varprojlim_n \mathbb{Z}/n\mathbb{Z}$,
reusing `ZHat` from `InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge`. -/
abbrev ProfiniteIntegers : Type := ZHat

theorem profinite_integers_compat (x : ProfiniteIntegers) :
    ProfiniteCompatible x.1 :=
  fun h => x.2 h

/-- Canonical projection $\widehat{\mathbb{Z}} \to+* \mathbb{Z}/n\mathbb{Z}$. -/
def profiniteProj (n : ℕ+) : ProfiniteIntegers →+* ZMod n :=
  ZHat.proj n

@[simp]
theorem profinite_proj_apply (n : ℕ+) (x : ProfiniteIntegers) :
    profiniteProj n x = x.1 n := rfl

theorem profinite_proj_compat {n₁ n₂ : ℕ+} (h : (n₁ : ℕ) ∣ (n₂ : ℕ)) (x : ProfiniteIntegers) :
    ZMod.castHom h (ZMod n₁) (profiniteProj n₂ x) = profiniteProj n₁ x :=
  ZHat.proj_compat h x

/-- Transition map $\pi_{n_2, n_1} : \mathbb{Z}/n_2\mathbb{Z} \twoheadrightarrow \mathbb{Z}/n_1\mathbb{Z}$
is surjective for `n₁ ∣ n₂`. -/
theorem zmod_cast_hom_surjective {n₁ n₂ : ℕ+} (h : (n₁ : ℕ) ∣ (n₂ : ℕ)) :
    Function.Surjective (ZMod.castHom h (ZMod n₁)) := by
  intro a
  refine ⟨(a.val : ZMod n₂), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- Every stage projection `profiniteProj n : ProfiniteIntegers →+* ZMod n` is surjective. -/
theorem profinite_proj_surjective (n : ℕ+) :
    Function.Surjective (profiniteProj n) :=
  ZHat.proj_surjective n

/-- Canonical embedding `ℤ →+* ProfiniteIntegers`. -/
def intToProfinite : ℤ →+* ProfiniteIntegers :=
  ZHat.ofInt

@[simp]
theorem profinite_proj_int_to_profinite (n : ℕ+) (k : ℤ) :
    profiniteProj n (intToProfinite k) = (k : ZMod n) :=
  ZHat.proj_ofInt n k

theorem int_to_profinite_injective :
    Function.Injective intToProfinite :=
  ZHat.ofInt_injective

/-- Stage-$n$ kernel characterization: `profiniteProj n (intToProfinite k) = 0 ↔ (n : ℤ) ∣ k`. -/
theorem int_to_profinite_kernel_stage (n : ℕ+) (k : ℤ) :
    profiniteProj n (intToProfinite k) = 0 ↔ (n : ℤ) ∣ k := by
  rw [profinite_proj_int_to_profinite]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd k n

/-- Stage-$n$ congruence characterization for `intToProfinite`. -/
theorem int_to_profinite_eq_mod_iff (n : ℕ+) (a b : ℤ) :
    profiniteProj n (intToProfinite a) = profiniteProj n (intToProfinite b) ↔ (n : ℤ) ∣ (a - b) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  exact int_to_profinite_kernel_stage n (a - b)

/-- Categorical isomorphism identifying `ProfiniteIntegers` with `limit zHatDiagram`. -/
def profiniteIsoLimit : CommRingCat.of ProfiniteIntegers ≅ limit zHatDiagram :=
  zHatIsoLimit

end ProfiniteInverseLimit

end InfoGeometry.PureMath.DyadicColimitProfiniteLimit

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.dyadic_stage_mono
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.dyadic_rationals_eq_iunion
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.int_embed_dyadic_stage_injective
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.dyadicStageScaleEquiv
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.locAwayTwoPowEquivDyadicRationals
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.radixDyadicColimitEquivDyadicRationals
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.zmod_cast_hom_surjective
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.profinite_proj_surjective
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.int_to_profinite_injective
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.int_to_profinite_kernel_stage
#print axioms InfoGeometry.PureMath.DyadicColimitProfiniteLimit.profiniteIsoLimit
