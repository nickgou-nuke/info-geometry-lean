/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Category.AlgCat.FilteredColimits
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic
import InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
import InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit

set_option autoImplicit false

/-!
# Filtered Inductive Colimits vs. Cofiltered Projective Limits

This module develops the pure-mathematics distinction between filtered inductive colimits
(`varinjlim`) and cofiltered projective limits (`varprojlim`):

1. **Filtered and Cofiltered Index Categories**:
   * `DivIndex` (`ℕ+` ordered by divisibility `∣`) with `PartialOrder`, `IsFiltered DivIndex`,
     and `IsCofiltered DivIndexᵒᵖ`.
   * Natural-number order `IsFiltered ℕ` and opposite `IsCofiltered ℕᵒᵖ`.

2. **Filtered Inductive Colimits (`varinjlim`)**:
   * **Dyadic and radix-`2^B` rationals**: `AddCommGroup.DirectLimit` of `radixDyadicStageSys B`
     (specializing at `B = 1` to `dyadicStageSys`), `AddEquiv` to
     `Localization.Away ((2 ^ B : ℕ) : ℤ)`, `Localization.Away ((2 ^ B : ℕ) : ℤ) ≃+*
     Localization.Away (2 : ℤ)`, and matrix stage lifts / transition embeddings.
   * **Prüfer `2`-group**: `AddCommGroup.DirectLimit` of `prufer2Sys`, proving every element is
     annihilated by `2 ^ N` for some `N`.
   * **Rational torsion `ℚ / ℤ`**: `DivIndex`-directed `AddCommGroup.DirectLimit` of `divModSys`,
     explicitly identified via `AddEquiv` with `ℚ ⧸ (Int.castAddHom ℚ).range`.
   * **Bost–Connes / Hecke directed system**: pure-math `BostConnesHeckeAlgebra A`, Hecke range
     projections `P_n := μ n * star (μ n)`, finite-prime `PrimeFinset` directed reciprocity,
     and real-parameter Dirichlet partial sum positivity/monotonicity.
   * **Divisibility-directed group-algebra system**: `groupAlgDivDiagram R` sending `n` to
     `AddMonoidAlgebra R (ZMod n.val)` with injective transitions, `Ring.DirectLimit` and
     `AlgCat R` colimit, and `ZHatUnits ≃* ZHatˣ` automorphism action.
   * **AF / Bratteli matrix system**: `afMatrixDiagram R : ℕ ⥤ AlgCat.{0} R` sending `n` to
     `Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R` with injective block-diagonal embeddings `M ↦ M ⊗ I₂`,
     colimit in `AlgCat R`, and non-commutativity witnesses for `n ≥ 1`.

3. **Cofiltered Projective Limits (`varprojlim`)**:
   * **`2`-adic integers `PadicInt 2`**: `PadicInt 2 ≃+* PrimePowerLimit 2` and `IsLimit` cone.
   * **Profinite integers `ZHat` and Cantor boundary**: `DivIndexᵒᵖ` `IsLimit` cone for `ZHat`
     and `prefixBoundaryLimitIso` in `TopCat`.

4. **Sharp Colimit-vs-Limit and Cardinality Separations**:
   * `IsUnit (2 : Localization.Away (2 : ℤ))` vs. `¬ IsUnit (2 : PadicInt 2)` and
     `¬ IsUnit (2 : ZHat)`, injectivity of `ℤ →+* PadicInt 2` and `ZHat.ofInt` vs. Prüfer
     `2`-power torsion, and finite-stage countability (`2 ^ n`) vs. uncountability of `ℝ`.
-/

noncomputable section

namespace InfoGeometry.PureMath.FilteredColimitProjectiveLimit

open scoped BigOperators
open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit

/-! ## 1. Filtered vs. Cofiltered Index Categories -/

section IndexCategories

/-- Positive integers ordered by divisibility. -/
@[ext]
structure DivIndex where
  val : ℕ+
  deriving DecidableEq

instance : LE DivIndex where
  le a b := (a.val : ℕ) ∣ (b.val : ℕ)

theorem div_index_le_iff {a b : DivIndex} : a ≤ b ↔ (a.val : ℕ) ∣ (b.val : ℕ) :=
  Iff.rfl

instance : PartialOrder DivIndex where
  le := (· ≤ ·)
  le_refl a := dvd_refl (a.val : ℕ)
  le_trans _ _ _ hab hbc := dvd_trans hab hbc
  le_antisymm a b hab hba := by
    ext1
    exact PNat.eq (Nat.dvd_antisymm hab hba)

instance : Nonempty DivIndex := ⟨⟨1⟩⟩

instance : IsDirectedOrder DivIndex where
  directed a b := by
    refine ⟨⟨⟨Nat.lcm a.val b.val, Nat.lcm_pos a.val.pos b.val.pos⟩⟩, ?_, ?_⟩
    · exact Nat.dvd_lcm_left a.val b.val
    · exact Nat.dvd_lcm_right a.val b.val

instance : IsFiltered DivIndex := inferInstance

theorem div_index_is_filtered : IsFiltered DivIndex := inferInstance

theorem div_index_op_is_cofiltered : IsCofiltered DivIndexᵒᵖ := inferInstance

theorem nat_is_filtered : IsFiltered ℕ := inferInstance

theorem nat_op_is_cofiltered : IsCofiltered ℕᵒᵖ := inferInstance

end IndexCategories

/-! ## 2. Dyadic & Radix-`2^B` Rationals and Matrix Stage Lifts -/

section DyadicAndRadixColimitSection

/-- Stage family `s ↦ ℤ` for the radix-`2^B` directed system. -/
abbrev radixDyadicStageSys (_B : ℕ) : ℕ → Type := fun _ => ℤ

/-- Transition homomorphism `x ↦ (2 ^ B) ^ (t - s) * x` for `s ≤ t`. -/
def radixDyadicTrans (B : ℕ) {s t : ℕ} (_ : s ≤ t) : ℤ →+ ℤ where
  toFun x := ((2 ^ B : ℕ) : ℤ) ^ (t - s) * x
  map_zero' := mul_zero _
  map_add' x y := mul_add _ x y

@[simp]
theorem radix_dyadic_trans_apply (B : ℕ) {s t : ℕ} (h : s ≤ t) (x : ℤ) :
    radixDyadicTrans B h x = ((2 ^ B : ℕ) : ℤ) ^ (t - s) * x := rfl

instance radixDyadic_directedSystem (B : ℕ) :
    DirectedSystem (radixDyadicStageSys B) (fun _ _ h => radixDyadicTrans B h) where
  map_self s x := by simp
  map_map k j i hij hjk x := by
    simp only [radix_dyadic_trans_apply]
    have hexp : k - i = (k - j) + (j - i) := by omega
    rw [← mul_assoc, ← pow_add, ← hexp]

/-- Filtered inductive colimit `varinjlim_s ℤ` along multiplication by `(2 ^ B) ^ (t - s)`. -/
abbrev RadixDyadicColimit (B : ℕ) : Type :=
  AddCommGroup.DirectLimit (radixDyadicStageSys B) (fun _ _ h => radixDyadicTrans B h)

/-- Stage-`s` homomorphism `ℤ →+ Localization.Away ((2 ^ B : ℕ) : ℤ)` sending `x` to
`x / 2 ^ (s * B)`. -/
def radixDyadicStageToLoc (B s : ℕ) : ℤ →+ Localization.Away ((2 ^ B : ℕ) : ℤ) where
  toFun x := IsLocalization.mk' (Localization.Away ((2 ^ B : ℕ) : ℤ)) x
    (⟨((2 ^ B : ℕ) : ℤ) ^ s, s, rfl⟩ : Submonoid.powers ((2 ^ B : ℕ) : ℤ))
  map_zero' := by simp
  map_add' x y := by
    let den : Submonoid.powers ((2 ^ B : ℕ) : ℤ) := ⟨((2 ^ B : ℕ) : ℤ) ^ s, s, rfl⟩
    change IsLocalization.mk' (Localization.Away ((2 ^ B : ℕ) : ℤ)) (x + y) den =
      IsLocalization.mk' (Localization.Away ((2 ^ B : ℕ) : ℤ)) x den +
        IsLocalization.mk' (Localization.Away ((2 ^ B : ℕ) : ℤ)) y den
    rw [← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [Submonoid.coe_mul]
    ring

theorem radix_dyadic_stage_to_loc_compat (B : ℕ) (s t : ℕ) (h : s ≤ t) (x : ℤ) :
    radixDyadicStageToLoc B t (radixDyadicTrans B h x) = radixDyadicStageToLoc B s x := by
  simp only [radixDyadicStageToLoc, AddMonoidHom.coe_mk, ZeroHom.coe_mk, radix_dyadic_trans_apply]
  rw [IsLocalization.mk'_eq_iff_eq]
  congr 1
  change ((2 ^ B : ℕ) : ℤ) ^ s * (((2 ^ B : ℕ) : ℤ) ^ (t - s) * x) =
    ((2 ^ B : ℕ) : ℤ) ^ t * x
  have hexp : s + (t - s) = t := Nat.add_sub_cancel' h
  rw [← mul_assoc, ← pow_add, hexp]

/-- Canonical additive homomorphism
`RadixDyadicColimit B →+ Localization.Away ((2 ^ B : ℕ) : ℤ)`. -/
def radixDyadicColimitToLoc (B : ℕ) :
    RadixDyadicColimit B →+ Localization.Away ((2 ^ B : ℕ) : ℤ) :=
  AddCommGroup.DirectLimit.lift (radixDyadicStageSys B) (fun _ _ h => radixDyadicTrans B h)
    (Localization.Away ((2 ^ B : ℕ) : ℤ)) (radixDyadicStageToLoc B)
    (radix_dyadic_stage_to_loc_compat B)

@[simp]
theorem radix_dyadic_colimit_to_loc_of (B s : ℕ) (x : ℤ) :
    radixDyadicColimitToLoc B
      (AddCommGroup.DirectLimit.of (radixDyadicStageSys B)
        (fun _ _ h => radixDyadicTrans B h) s x) =
      IsLocalization.mk' (Localization.Away ((2 ^ B : ℕ) : ℤ)) x
        (⟨((2 ^ B : ℕ) : ℤ) ^ s, s, rfl⟩ : Submonoid.powers ((2 ^ B : ℕ) : ℤ)) :=
  AddCommGroup.DirectLimit.lift_of (Localization.Away ((2 ^ B : ℕ) : ℤ))
    (radixDyadicStageToLoc B) (radix_dyadic_stage_to_loc_compat B) s x

theorem radix_dyadic_colimit_to_loc_injective (B : ℕ) :
    Function.Injective (radixDyadicColimitToLoc B) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih s x =>
      rw [radix_dyadic_colimit_to_loc_of] at hz
      rw [IsLocalization.mk'_eq_zero_iff] at hz
      rcases hz with ⟨⟨c, k, hck⟩, hcx⟩
      have hc_ne : c ≠ 0 := by
        rw [← hck]
        positivity
      have hx0 : x = 0 := (mul_eq_zero.mp hcx).resolve_left hc_ne
      subst hx0
      simp

theorem radix_dyadic_colimit_to_loc_surjective (B : ℕ) :
    Function.Surjective (radixDyadicColimitToLoc B) := by
  intro y
  obtain ⟨⟨a, ⟨s, k, hsk⟩⟩, hy⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers ((2 ^ B : ℕ) : ℤ)) y
  dsimp only at hy
  refine ⟨AddCommGroup.DirectLimit.of (radixDyadicStageSys B)
    (fun _ _ h => radixDyadicTrans B h) k a, ?_⟩
  rw [radix_dyadic_colimit_to_loc_of]
  have hs_eq : (⟨((2 ^ B : ℕ) : ℤ) ^ k, k, rfl⟩ :
      Submonoid.powers ((2 ^ B : ℕ) : ℤ)) = ⟨s, k, hsk⟩ :=
    Subtype.ext hsk
  rw [hs_eq, hy]

/-- Explicit `AddEquiv` identifying `RadixDyadicColimit B` with `Localization.Away (2^B)`. -/
def radixDyadicColimitEquivLoc (B : ℕ) :
    RadixDyadicColimit B ≃+ Localization.Away ((2 ^ B : ℕ) : ℤ) :=
  AddEquiv.ofBijective (radixDyadicColimitToLoc B)
    ⟨radix_dyadic_colimit_to_loc_injective B, radix_dyadic_colimit_to_loc_surjective B⟩

/-- Dyadic specialization `B = 1`: `dyadicStageSys := radixDyadicStageSys 1`. -/
abbrev dyadicStageSys : ℕ → Type := radixDyadicStageSys 1

/-- Dyadic transition `x ↦ 2 ^ (n - m) * x` for `m ≤ n`. -/
def dyadicTrans {m n : ℕ} (h : m ≤ n) : ℤ →+ ℤ :=
  radixDyadicTrans 1 h

@[simp]
theorem dyadic_trans_apply {m n : ℕ} (h : m ≤ n) (x : ℤ) :
    dyadicTrans h x = (2 : ℤ) ^ (n - m) * x := by
  simp [dyadicTrans]

/-- Dyadic inductive colimit `varinjlim_n ℤ` along powers of `2`. -/
abbrev DyadicColimit : Type := RadixDyadicColimit 1

/-- Explicit `AddEquiv` identifying `DyadicColimit` with `Localization.Away (2 : ℤ)`. -/
def dyadicColimitEquivLoc : DyadicColimit ≃+ Localization.Away (2 : ℤ) := by
  have h2 : ((2 ^ 1 : ℕ) : ℤ) = (2 : ℤ) := by norm_num
  simpa [DyadicColimit, h2] using radixDyadicColimitEquivLoc 1

theorem dyadic_two_is_unit : IsUnit (2 : Localization.Away (2 : ℤ)) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ)

/-- Ring equivalence `Localization.Away ((2 ^ B : ℕ) : ℤ) ≃+* Localization.Away (2 : ℤ)`
for every positive radix width `0 < B`. -/
def localizationAwayTwoPowEquivTwo (B : ℕ) (hB : 0 < B) :
    Localization.Away ((2 ^ B : ℕ) : ℤ) ≃+* Localization.Away (2 : ℤ) :=
  let fwd : Localization.Away ((2 ^ B : ℕ) : ℤ) →+* Localization.Away (2 : ℤ) :=
    IsLocalization.Away.lift ((2 ^ B : ℕ) : ℤ) (g := algebraMap ℤ (Localization.Away (2 : ℤ)))
      (by
        have hpow : ((2 ^ B : ℕ) : ℤ) = (2 : ℤ) ^ B := by norm_cast
        rw [hpow, map_pow]
        exact IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away (2 : ℤ)) 2 B)
  let bwd : Localization.Away (2 : ℤ) →+* Localization.Away ((2 ^ B : ℕ) : ℤ) :=
    IsLocalization.Away.lift (2 : ℤ) (g := algebraMap ℤ (Localization.Away ((2 ^ B : ℕ) : ℤ)))
      (by
        have hdvd : (2 : ℤ) ∣ ((2 ^ B : ℕ) : ℤ) := by
          exact_mod_cast dvd_pow_self 2 hB.ne'
        exact IsLocalization.Away.isUnit_of_dvd ((2 ^ B : ℕ) : ℤ)
          (S := Localization.Away ((2 ^ B : ℕ) : ℤ)) hdvd)
  { toFun := fwd
    invFun := bwd
    left_inv := fun x => by
      have hid : bwd.comp fwd = RingHom.id _ := by
        apply IsLocalization.ringHom_ext (Submonoid.powers ((2 ^ B : ℕ) : ℤ))
        ext r
        simp [fwd, bwd]
      exact RingHom.congr_fun hid x
    right_inv := fun y => by
      have hid : fwd.comp bwd = RingHom.id _ := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ))
        ext r
        simp [fwd, bwd]
      exact RingHom.congr_fun hid y
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

/-- Matrix stage lift `Matrix (Fin N) (Fin N) ℤ →+ Matrix (Fin N) (Fin N) (Localization.Away (2^B))`
sending integer matrices to matrices over `ℤ[2^{-B}]` at stage `s`. -/
def matrixRadixStageToLoc (N B s : ℕ) :
    Matrix (Fin N) (Fin N) ℤ →+ Matrix (Fin N) (Fin N) (Localization.Away ((2 ^ B : ℕ) : ℤ)) where
  toFun M i j := radixDyadicStageToLoc B s (M i j)
  map_zero' := by ext i j; simp
  map_add' A B' := by ext i j; exact map_add (radixDyadicStageToLoc B s) (A i j) (B' i j)

/-- Stage transition on integer matrices `M_N(ℤ) →+ M_N(ℤ)` scaling entries by `(2^B)^(t-s)`. -/
def matrixRadixTrans (N B : ℕ) {s t : ℕ} (h : s ≤ t) :
    Matrix (Fin N) (Fin N) ℤ →+ Matrix (Fin N) (Fin N) ℤ where
  toFun M i j := radixDyadicTrans B h (M i j)
  map_zero' := by ext i j; simp
  map_add' A B' := by ext i j; exact map_add (radixDyadicTrans B h) (A i j) (B' i j)

theorem matrix_radix_trans_injective (N B : ℕ) {s t : ℕ} (h : s ≤ t) :
    Function.Injective (matrixRadixTrans N B h) := by
  intro A A' hAA'
  ext i j
  have hij := congrFun (congrFun hAA' i) j
  simp only [matrixRadixTrans, AddMonoidHom.coe_mk, radix_dyadic_trans_apply] at hij
  have hpow_ne : ((2 ^ B : ℕ) : ℤ) ^ (t - s) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpow_ne hij

theorem matrix_radix_stage_to_loc_compat (N B : ℕ) {s t : ℕ} (h : s ≤ t)
    (M : Matrix (Fin N) (Fin N) ℤ) :
    matrixRadixStageToLoc N B t (matrixRadixTrans N B h M) = matrixRadixStageToLoc N B s M := by
  ext i j
  exact radix_dyadic_stage_to_loc_compat B s t h (M i j)

/-- Ring homomorphism lifting `Matrix (Fin N) (Fin N) ℤ` into `Matrix (Fin N) (Fin N) ℤ[2^{-B}]`. -/
def matrixRadixRingLift (N B : ℕ) :
    Matrix (Fin N) (Fin N) ℤ →+*
      Matrix (Fin N) (Fin N) (Localization.Away ((2 ^ B : ℕ) : ℤ)) :=
  RingHom.mapMatrix (algebraMap ℤ (Localization.Away ((2 ^ B : ℕ) : ℤ)))

end DyadicAndRadixColimitSection

/-! ## 3. Prüfer `2`-Group as a Filtered Inductive Colimit -/

section Prufer2Section

/-- Well-definedness of multiplication by `2 ^ (n - m)` modulo `2 ^ m` into `ZMod (2 ^ n)`. -/
theorem prufer2_well_defined {m n : ℕ} (h : m ≤ n) {k k' : ℕ} (hk : 2 ^ m ∣ k - k') :
    2 ^ n ∣ 2 ^ (n - m) * (k - k') := by
  rcases hk with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hexp : (n - m) + m = n := Nat.sub_add_cancel h
  calc
    2 ^ (n - m) * (k - k') = 2 ^ (n - m) * (2 ^ m * q) := by rw [hq]
    _ = (2 ^ (n - m) * 2 ^ m) * q := by ring
    _ = 2 ^ ((n - m) + m) * q := by rw [pow_add]
    _ = 2 ^ n * q := by rw [hexp]

/-- Transition homomorphism `ZMod (2 ^ m) →+ ZMod (2 ^ n)` for `m ≤ n`. -/
def prufer2Trans {m n : ℕ} (h : m ≤ n) : ZMod (2 ^ m) →+ ZMod (2 ^ n) where
  toFun x := ((x.val * 2 ^ (n - m) : ℕ) : ZMod (2 ^ n))
  map_zero' := by simp
  map_add' x y := by
    have hle : (x + y).val ≤ x.val + y.val := by
      rw [ZMod.val_add]
      exact Nat.mod_le _ _
    have hmod : 2 ^ m ∣ x.val + y.val - (x + y).val := by
      have hx : ((x.val : ℕ) : ZMod (2 ^ m)) = x := ZMod.natCast_zmod_val x
      have hy : ((y.val : ℕ) : ZMod (2 ^ m)) = y := ZMod.natCast_zmod_val y
      have hxy : (((x + y).val : ℕ) : ZMod (2 ^ m)) = x + y := ZMod.natCast_zmod_val (x + y)
      have heq : (((x.val + y.val - (x + y).val : ℕ) : ZMod (2 ^ m))) = 0 := by
        rw [Nat.cast_sub hle, Nat.cast_add, hx, hy, hxy, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ (2 ^ m)).mp heq
    have hdvd : 2 ^ n ∣ (x.val + y.val) * 2 ^ (n - m) - (x + y).val * 2 ^ (n - m) := by
      have hsub : (x.val + y.val) * 2 ^ (n - m) - (x + y).val * 2 ^ (n - m) =
          2 ^ (n - m) * (x.val + y.val - (x + y).val) := by
        rw [← Nat.sub_mul, mul_comm]
      rw [hsub]
      exact prufer2_well_defined h hmod
    have hle2 : (x + y).val * 2 ^ (n - m) ≤ (x.val + y.val) * 2 ^ (n - m) :=
      Nat.mul_le_mul_right _ hle
    have hzero : ((((x.val + y.val) * 2 ^ (n - m) - (x + y).val * 2 ^ (n - m) : ℕ) :
        ZMod (2 ^ n))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (2 ^ n)).mpr hdvd
    rw [Nat.cast_sub hle2] at hzero
    have heq := sub_eq_zero.mp hzero
    rw [← heq, Nat.cast_mul, Nat.cast_add, add_mul, ← Nat.cast_mul, ← Nat.cast_mul]

/-- Stage family `n ↦ ZMod (2 ^ n)` for the Prüfer `2`-group. -/
abbrev prufer2Sys : ℕ → Type := fun n => ZMod (2 ^ n)

@[simp]
theorem prufer2_trans_apply {m n : ℕ} (h : m ≤ n) (x : ZMod (2 ^ m)) :
    prufer2Trans h x = ((x.val * 2 ^ (n - m) : ℕ) : ZMod (2 ^ n)) := rfl

instance prufer2_directedSystem :
    DirectedSystem prufer2Sys (fun _ _ h => prufer2Trans h) where
  map_self m x := by
    simp only [prufer2_trans_apply, Nat.sub_self, pow_zero, mul_one]
    exact ZMod.natCast_zmod_val x
  map_map k j i hij hjk x := by
    simp only [prufer2_trans_apply]
    have hle : x.val * 2 ^ (j - i) < 2 ^ j := by
      have hx : x.val < 2 ^ i := ZMod.val_lt x
      have hexp : i + (j - i) = j := Nat.add_sub_cancel' hij
      calc
        x.val * 2 ^ (j - i) < 2 ^ i * 2 ^ (j - i) :=
          Nat.mul_lt_mul_of_pos_right hx (by positivity)
        _ = 2 ^ (i + (j - i)) := (pow_add 2 i (j - i)).symm
        _ = 2 ^ j := by rw [hexp]
    have hval : ((x.val * 2 ^ (j - i) : ℕ) : ZMod (2 ^ j)).val = x.val * 2 ^ (j - i) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hle]
    rw [hval, mul_assoc, ← pow_add]
    have hexp : (j - i) + (k - j) = k - i := by omega
    rw [hexp]

/-- Prüfer `2`-group realized as `AddCommGroup.DirectLimit` of `ZMod (2 ^ n)`. -/
abbrev Prufer2Colimit : Type :=
  AddCommGroup.DirectLimit prufer2Sys (fun _ _ h => prufer2Trans h)

theorem prufer2_colimit_torsion (z : Prufer2Colimit) :
    ∃ N : ℕ, (2 ^ N) • z = 0 := by
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih n x =>
      refine ⟨n, ?_⟩
      rw [← map_nsmul]
      have hx0 : (2 ^ n) • x = 0 := by
        rw [nsmul_eq_mul]
        have hcast : ((2 ^ n : ℕ) : ZMod (2 ^ n)) = 0 := by simp
        rw [hcast, zero_mul]
      rw [hx0, map_zero]

end Prufer2Section

/-! ## 4. Rational Torsion `ℚ / ℤ` as a `DivIndex`-Directed Colimit -/

section DivModColimitSection

local instance (N : DivIndex) : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩

/-- Well-definedness of `k ↦ k * (M / N)` from `ZMod N` to `ZMod M` when `N ∣ M`. -/
theorem div_mod_well_defined {N M : DivIndex} (h : N ≤ M) {k k' : ℕ}
    (hk : (N.val : ℕ) ∣ k - k') :
    (M.val : ℕ) ∣ (k - k') * ((M.val : ℕ) / (N.val : ℕ)) := by
  rcases hk with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have hMN : (N.val : ℕ) * ((M.val : ℕ) / (N.val : ℕ)) = M.val :=
    Nat.mul_div_cancel' (div_index_le_iff.mp h)
  calc
    (k - k') * ((M.val : ℕ) / (N.val : ℕ))
        = ((N.val : ℕ) * q) * ((M.val : ℕ) / (N.val : ℕ)) := by rw [hq]
    _ = ((N.val : ℕ) * ((M.val : ℕ) / (N.val : ℕ))) * q := by ring
    _ = M.val * q := by rw [hMN]

/-- Transition homomorphism `ZMod N.val →+ ZMod M.val` for `N ≤ M` (`N ∣ M`). -/
def divModTrans {N M : DivIndex} (h : N ≤ M) :
    ZMod (N.val : ℕ) →+ ZMod (M.val : ℕ) where
  toFun x := ((x.val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ) : ZMod (M.val : ℕ))
  map_zero' := by simp
  map_add' x y := by
    have hle : (x + y).val ≤ x.val + y.val := by
      rw [ZMod.val_add]
      exact Nat.mod_le _ _
    have hmod : (N.val : ℕ) ∣ x.val + y.val - (x + y).val := by
      have hx : ((x.val : ℕ) : ZMod (N.val : ℕ)) = x := ZMod.natCast_zmod_val x
      have hy : ((y.val : ℕ) : ZMod (N.val : ℕ)) = y := ZMod.natCast_zmod_val y
      have hxy : (((x + y).val : ℕ) : ZMod (N.val : ℕ)) = x + y := ZMod.natCast_zmod_val (x + y)
      have heq : (((x.val + y.val - (x + y).val : ℕ) : ZMod (N.val : ℕ))) = 0 := by
        rw [Nat.cast_sub hle, Nat.cast_add, hx, hy, hxy, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ (N.val : ℕ)).mp heq
    have hdvd : (M.val : ℕ) ∣
        (x.val + y.val) * ((M.val : ℕ) / (N.val : ℕ)) -
          (x + y).val * ((M.val : ℕ) / (N.val : ℕ)) := by
      rw [← Nat.sub_mul]
      exact div_mod_well_defined h hmod
    have hle2 : (x + y).val * ((M.val : ℕ) / (N.val : ℕ)) ≤
        (x.val + y.val) * ((M.val : ℕ) / (N.val : ℕ)) :=
      Nat.mul_le_mul_right _ hle
    have hzero : ((((x.val + y.val) * ((M.val : ℕ) / (N.val : ℕ)) -
        (x + y).val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ) : ZMod (M.val : ℕ))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (M.val : ℕ)).mpr hdvd
    rw [Nat.cast_sub hle2] at hzero
    have heq := sub_eq_zero.mp hzero
    rw [← heq, Nat.cast_mul, Nat.cast_add, add_mul, ← Nat.cast_mul, ← Nat.cast_mul]

/-- Stage family `N ↦ ZMod N.val` over `DivIndex`. -/
abbrev divModSys : DivIndex → Type := fun N => ZMod (N.val : ℕ)

@[simp]
theorem div_mod_trans_apply {N M : DivIndex} (h : N ≤ M) (x : ZMod (N.val : ℕ)) :
    divModTrans h x = ((x.val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ) : ZMod (M.val : ℕ)) := rfl

theorem div_mod_trans_injective {N M : DivIndex} (h : N ≤ M) :
    Function.Injective (divModTrans h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [div_mod_trans_apply] at hx
  have hdvd : (M.val : ℕ) ∣ x.val * ((M.val : ℕ) / (N.val : ℕ)) :=
    (ZMod.natCast_eq_zero_iff _ (M.val : ℕ)).mp hx
  have hNM : (N.val : ℕ) ∣ (M.val : ℕ) := div_index_le_iff.mp h
  have hq_pos : 0 < (M.val : ℕ) / (N.val : ℕ) :=
    Nat.div_pos (Nat.le_of_dvd M.val.pos hNM) N.val.pos
  have hM_dvd : (N.val : ℕ) * ((M.val : ℕ) / (N.val : ℕ)) ∣
      x.val * ((M.val : ℕ) / (N.val : ℕ)) := by
    rwa [Nat.mul_div_cancel' hNM]
  rcases hM_dvd with ⟨k, hk⟩
  have hk' : x.val = (N.val : ℕ) * k := by
    have hmul : x.val * ((M.val : ℕ) / (N.val : ℕ)) =
        ((N.val : ℕ) * k) * ((M.val : ℕ) / (N.val : ℕ)) := by
      calc
        x.val * ((M.val : ℕ) / (N.val : ℕ)) = (N.val : ℕ) * ((M.val : ℕ) / (N.val : ℕ)) * k := hk
        _ = ((N.val : ℕ) * k) * ((M.val : ℕ) / (N.val : ℕ)) := by ring
    exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
  have hdvdN : (N.val : ℕ) ∣ x.val := ⟨k, hk'⟩
  have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN (ZMod.val_lt x)
  rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]

instance divMod_directedSystem :
    DirectedSystem divModSys (fun _ _ h => divModTrans h) where
  map_self N x := by
    simp only [div_mod_trans_apply, Nat.div_self N.val.pos, mul_one]
    exact ZMod.natCast_zmod_val x
  map_map K M N hNM hMK x := by
    simp only [div_mod_trans_apply]
    have hNM' : (N.val : ℕ) ∣ (M.val : ℕ) := div_index_le_iff.mp hNM
    have hMK' : (M.val : ℕ) ∣ (K.val : ℕ) := div_index_le_iff.mp hMK
    have hq_pos : 0 < (M.val : ℕ) / (N.val : ℕ) :=
      Nat.div_pos (Nat.le_of_dvd M.val.pos hNM') N.val.pos
    have hlt : x.val * ((M.val : ℕ) / (N.val : ℕ)) < (M.val : ℕ) := by
      calc
        x.val * ((M.val : ℕ) / (N.val : ℕ))
            < (N.val : ℕ) * ((M.val : ℕ) / (N.val : ℕ)) :=
          Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) hq_pos
        _ = (M.val : ℕ) := Nat.mul_div_cancel' hNM'
    have hval : ((x.val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ) : ZMod (M.val : ℕ)).val =
        x.val * ((M.val : ℕ) / (N.val : ℕ)) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval, mul_assoc]
    have hdiv : ((M.val : ℕ) / (N.val : ℕ)) * ((K.val : ℕ) / (M.val : ℕ)) =
        (K.val : ℕ) / (N.val : ℕ) := by
      rw [mul_comm]
      exact (Nat.div_mul_div hMK' hNM')
    rw [hdiv]

/-- Rational torsion `varinjlim_{N ∈ DivIndex} ZMod N`. -/
abbrev DivModColimit : Type :=
  AddCommGroup.DirectLimit divModSys (fun _ _ h => divModTrans h)

/-- Quotient additive group `ℚ / ℤ`. -/
abbrev RatModInt : Type := ℚ ⧸ (Int.castAddHom ℚ).range

/-- Stage-`N` embedding `ZMod N →+ ℚ / ℤ` sending `x` to `x.val / N` mod `ℤ`. -/
def divModStageToRatModInt (N : DivIndex) : ZMod (N.val : ℕ) →+ RatModInt where
  toFun x := QuotientAddGroup.mk ((x.val : ℚ) / (N.val : ℚ))
  map_zero' := by simp
  map_add' x y := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    have hle : (x + y).val ≤ x.val + y.val := by
      rw [ZMod.val_add]
      exact Nat.mod_le _ _
    have hmod : (N.val : ℕ) ∣ x.val + y.val - (x + y).val := by
      have hx : ((x.val : ℕ) : ZMod (N.val : ℕ)) = x := ZMod.natCast_zmod_val x
      have hy : ((y.val : ℕ) : ZMod (N.val : ℕ)) = y := ZMod.natCast_zmod_val y
      have hxy : (((x + y).val : ℕ) : ZMod (N.val : ℕ)) = x + y := ZMod.natCast_zmod_val (x + y)
      have heq : (((x.val + y.val - (x + y).val : ℕ) : ZMod (N.val : ℕ))) = 0 := by
        rw [Nat.cast_sub hle, Nat.cast_add, hx, hy, hxy, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ (N.val : ℕ)).mp heq
    rcases hmod with ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    have hN_ne : (N.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.val.pos.ne'
    have hq_rat : (x.val : ℚ) + (y.val : ℚ) - ((x + y).val : ℚ) = (N.val : ℚ) * (q : ℚ) := by
      have hq_nat : x.val + y.val = (N.val : ℕ) * q + (x + y).val := by omega
      have hq' := congrArg (Nat.cast (R := ℚ)) hq_nat
      push_cast at hq'
      linarith
    change (q : ℚ) = -(((x + y).val : ℚ) / (N.val : ℚ)) +
      ((x.val : ℚ) / (N.val : ℚ) + (y.val : ℚ) / (N.val : ℚ))
    field_simp [hN_ne]
    linarith

theorem div_mod_stage_to_rat_mod_int_compat (N M : DivIndex) (h : N ≤ M)
    (x : ZMod (N.val : ℕ)) :
    divModStageToRatModInt M (divModTrans h x) = divModStageToRatModInt N x := by
  simp only [divModStageToRatModInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, div_mod_trans_apply]
  have hNM : (N.val : ℕ) ∣ (M.val : ℕ) := div_index_le_iff.mp h
  have hq_pos : 0 < (M.val : ℕ) / (N.val : ℕ) :=
    Nat.div_pos (Nat.le_of_dvd M.val.pos hNM) N.val.pos
  have hlt : x.val * ((M.val : ℕ) / (N.val : ℕ)) < (M.val : ℕ) := by
    calc
      x.val * ((M.val : ℕ) / (N.val : ℕ))
          < (N.val : ℕ) * ((M.val : ℕ) / (N.val : ℕ)) :=
        Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) hq_pos
      _ = (M.val : ℕ) := Nat.mul_div_cancel' hNM
  have hval : ((x.val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ) : ZMod (M.val : ℕ)).val =
      x.val * ((M.val : ℕ) / (N.val : ℕ)) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hval]
  have hmul : (N.val : ℚ) * (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℚ) = (M.val : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' hNM
  have hN_ne : (N.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.val.pos.ne'
  congr 1
  push_cast
  rw [← hmul]
  field_simp [hN_ne]

/-- Canonical additive homomorphism from `DivModColimit` to `ℚ / ℤ`. -/
def divModColimitToRatModInt : DivModColimit →+ RatModInt :=
  AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h) RatModInt
    divModStageToRatModInt div_mod_stage_to_rat_mod_int_compat

@[simp]
theorem div_mod_colimit_to_rat_mod_int_of (N : DivIndex) (x : ZMod (N.val : ℕ)) :
    divModColimitToRatModInt
      (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x) =
      QuotientAddGroup.mk ((x.val : ℚ) / (N.val : ℚ)) :=
  AddCommGroup.DirectLimit.lift_of RatModInt divModStageToRatModInt
    div_mod_stage_to_rat_mod_int_compat N x

theorem div_mod_colimit_to_rat_mod_int_injective :
    Function.Injective divModColimitToRatModInt := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih N x =>
      rw [div_mod_colimit_to_rat_mod_int_of, QuotientAddGroup.eq_zero_iff] at hz
      rcases hz with ⟨k, hk⟩
      have hN_ne : (N.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.val.pos.ne'
      have hx_rat : (x.val : ℚ) = (k : ℚ) * (N.val : ℚ) := by
        have hk' : (k : ℚ) = (x.val : ℚ) / (N.val : ℚ) := hk
        rw [hk']
        field_simp [hN_ne]
      have hx_int : (x.val : ℤ) = k * (N.val : ℤ) := by exact_mod_cast hx_rat
      have hdvd : (N.val : ℕ) ∣ x.val := by
        refine ⟨k.natAbs, ?_⟩
        have hk0 : 0 ≤ k := by
          have hkN : (0 : ℤ) ≤ k * (N.val : ℤ) := hx_int ▸ Int.natCast_nonneg x.val
          exact nonneg_of_mul_nonneg_left hkN (by exact_mod_cast N.val.pos)
        have hnat : (x.val : ℤ) = (((N.val : ℕ) * k.natAbs : ℕ) : ℤ) := by
          rw [hx_int, Nat.cast_mul, Int.natAbs_of_nonneg hk0, mul_comm]
        exact Int.ofNat.inj hnat
      have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
      have hx_eq0 : x = 0 := by
        rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
      subst hx_eq0
      simp

theorem div_mod_colimit_to_rat_mod_int_surjective :
    Function.Surjective divModColimitToRatModInt := by
  intro qbar
  induction qbar using QuotientAddGroup.induction_on with
  | H q =>
      let N : DivIndex := ⟨⟨q.den, q.pos⟩⟩
      let x : ZMod (N.val : ℕ) := (q.num : ZMod (N.val : ℕ))
      refine ⟨AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x, ?_⟩
      rw [div_mod_colimit_to_rat_mod_int_of, QuotientAddGroup.eq]
      have hcast : ((x.val : ℤ) : ZMod (N.val : ℕ)) = (q.num : ZMod (N.val : ℕ)) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hdvd : (N.val : ℤ) ∣ (x.val : ℤ) - q.num :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (N.val : ℕ)).mp
          (by rw [Int.cast_sub, hcast, sub_self])
      rcases hdvd with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hk_rat : (x.val : ℚ) - (q.num : ℚ) = (q.den : ℚ) * (k : ℚ) := by
        simpa [N] using
          (show (x.val : ℚ) - (q.num : ℚ) = (N.val : ℚ) * (k : ℚ) by exact_mod_cast hk)
      have hq_eq : ((-k : ℤ) : ℚ) = -((x.val : ℚ) / (q.den : ℚ)) + (q.num : ℚ) / (q.den : ℚ) := by
        rw [← neg_div, ← add_div, eq_div_iff hden_ne]
        push_cast
        linarith [hk_rat]
      change ((-k : ℤ) : ℚ) = -((x.val : ℚ) / (q.den : ℚ)) + q
      simpa [Rat.num_div_den q] using hq_eq

/-- Explicit `AddEquiv` identifying `DivModColimit` with `ℚ / ℤ`. -/
def divModColimitEquivRatModInt : DivModColimit ≃+ RatModInt :=
  AddEquiv.ofBijective divModColimitToRatModInt
    ⟨div_mod_colimit_to_rat_mod_int_injective, div_mod_colimit_to_rat_mod_int_surjective⟩

end DivModColimitSection

/-! ## 5. Pure-Math Bost–Connes / Hecke Directed System -/

section BostConnesHeckeSection

/-- Pure-mathematics monoid crossed-product algebra over `ℚ` and `ℕ+`. -/
structure BostConnesHeckeAlgebra (A : Type*) [Ring A] [StarRing A] where
  e : ℚ → A
  mu : ℕ+ → A
  e_zero : e 0 = 1
  e_add : ∀ r s : ℚ, e (r + s) = e r * e s
  e_star : ∀ r : ℚ, star (e r) = e (-r)
  mu_isometry : ∀ n : ℕ+, star (mu n) * mu n = 1
  mu_mul : ∀ m n : ℕ+, mu (m * n) = mu m * mu n
  crossed_intertwining : ∀ (n : ℕ+) (r : ℚ), e r * mu n = mu n * e ((n : ℚ) * r)

/-- Hecke range projection `P_n := μ_n μ_n*` in `BostConnesHeckeAlgebra A`. -/
def heckeRangeProj {A : Type*} [Ring A] [StarRing A]
    (bc : BostConnesHeckeAlgebra A) (n : ℕ+) : A :=
  bc.mu n * star (bc.mu n)

theorem hecke_range_proj_idem {A : Type*} [Ring A] [StarRing A]
    (bc : BostConnesHeckeAlgebra A) (n : ℕ+) :
    heckeRangeProj bc n * heckeRangeProj bc n = heckeRangeProj bc n := by
  calc
    (bc.mu n * star (bc.mu n)) * (bc.mu n * star (bc.mu n))
        = bc.mu n * (star (bc.mu n) * bc.mu n) * star (bc.mu n) := by noncomm_ring
    _ = bc.mu n * 1 * star (bc.mu n) := by rw [bc.mu_isometry]
    _ = bc.mu n * star (bc.mu n) := by simp

theorem hecke_range_proj_star {A : Type*} [Ring A] [StarRing A]
    (bc : BostConnesHeckeAlgebra A) (n : ℕ+) :
    star (heckeRangeProj bc n) = heckeRangeProj bc n := by
  unfold heckeRangeProj
  rw [star_mul, star_star]

theorem hecke_range_proj_absorb_of_dvd {A : Type*} [Ring A] [StarRing A]
    (bc : BostConnesHeckeAlgebra A) {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) :
    heckeRangeProj bc n * heckeRangeProj bc m = heckeRangeProj bc n ∧
      heckeRangeProj bc m * heckeRangeProj bc n = heckeRangeProj bc n := by
  rcases h with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hk_eq0, mul_zero] at hk
    exact n.pos.ne' hk
  let kp : ℕ+ := ⟨k, hk_pos⟩
  have hmul : n = m * kp := PNat.eq hk
  have hmu : bc.mu n = bc.mu m * bc.mu kp := by
    rw [hmul, bc.mu_mul]
  have hright : heckeRangeProj bc m * heckeRangeProj bc n = heckeRangeProj bc n := by
    unfold heckeRangeProj
    rw [hmu, star_mul]
    calc
      (bc.mu m * star (bc.mu m)) * ((bc.mu m * bc.mu kp) * (star (bc.mu kp) * star (bc.mu m)))
          = bc.mu m * ((star (bc.mu m) * bc.mu m) * bc.mu kp) *
              (star (bc.mu kp) * star (bc.mu m)) := by noncomm_ring
      _ = bc.mu m * (1 * bc.mu kp) * (star (bc.mu kp) * star (bc.mu m)) := by
            rw [bc.mu_isometry]
      _ = (bc.mu m * bc.mu kp) * (star (bc.mu kp) * star (bc.mu m)) := by noncomm_ring
  have hleft : heckeRangeProj bc n * heckeRangeProj bc m = heckeRangeProj bc n := by
    have hstar := congrArg star hright
    rw [star_mul, hecke_range_proj_star, hecke_range_proj_star] at hstar
    exact hstar
  exact ⟨hleft, hright⟩

/-- Row- and column-finite operators on `ℕ+` over `ℂ` (witness carrier for
`BostConnesHeckeAlgebra`). -/
@[ext]
structure PNatShiftOp where
  toFun : ℕ+ → ℕ+ → ℂ
  row_fin : ∀ i : ℕ+, { j : ℕ+ | toFun i j ≠ 0 }.Finite
  col_fin : ∀ j : ℕ+, { i : ℕ+ | toFun i j ≠ 0 }.Finite

namespace PNatShiftOp

instance : Zero PNatShiftOp where
  zero := ⟨fun _ _ => 0, fun _ => by simp, fun _ => by simp⟩

instance : One PNatShiftOp where
  one :=
    ⟨fun i j => if i = j then 1 else 0,
     fun i => (Set.finite_singleton i).subset fun j hj => by
       simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
         not_not] at hj
       exact hj.symm,
     fun j => (Set.finite_singleton j).subset fun i hi => by
       simp only [Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
         not_not] at hi
       exact hi⟩

instance : Add PNatShiftOp where
  add A B :=
    ⟨fun i j => A.toFun i j + B.toFun i j,
     fun i => ((A.row_fin i).union (B.row_fin i)).subset fun j hj => by
       by_contra hnot
       simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
       simp only [Set.mem_ofPred_eq, hnot.1, hnot.2, add_zero, ne_eq, not_true_eq_false] at hj,
     fun j => ((A.col_fin j).union (B.col_fin j)).subset fun i hi => by
       by_contra hnot
       simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
       simp only [Set.mem_ofPred_eq, hnot.1, hnot.2, add_zero, ne_eq, not_true_eq_false] at hi⟩

instance : Neg PNatShiftOp where
  neg A :=
    ⟨fun i j => -A.toFun i j,
     fun i => (A.row_fin i).subset fun j hj => by simpa using hj,
     fun j => (A.col_fin j).subset fun i hi => by simpa using hi⟩

instance : Sub PNatShiftOp where
  sub A B := A + -B

private lemma mul_summable (A B : PNatShiftOp) (i k : ℕ+) :
    Summable (fun j : ℕ+ => A.toFun i j * B.toFun j k) := by
  refine summable_of_ne_finset_zero (s := (A.row_fin i).toFinset) fun j hj => ?_
  have hA : A.toFun i j = 0 := by
    by_contra hne
    exact hj ((A.row_fin i).mem_toFinset.mpr hne)
  simp [hA]

instance : Mul PNatShiftOp where
  mul A B :=
    ⟨fun i k => ∑' j : ℕ+, A.toFun i j * B.toFun j k,
     fun i => ((A.row_fin i).biUnion fun j _ => B.row_fin j).subset fun k hk => by
       by_contra hnot
       apply hk
       have hzero : ∀ j : ℕ+, A.toFun i j * B.toFun j k = 0 := by
         intro j
         by_cases hA : A.toFun i j = 0
         · simp [hA]
         · have hB : B.toFun j k = 0 := by
             by_contra hBne
             exact hnot (Set.mem_biUnion hA hBne)
           simp [hB]
       simp [hzero],
     fun k => ((B.col_fin k).biUnion fun j _ => A.col_fin j).subset fun i hi => by
       by_contra hnot
       apply hi
       have hzero : ∀ j : ℕ+, A.toFun i j * B.toFun j k = 0 := by
         intro j
         by_cases hB : B.toFun j k = 0
         · simp [hB]
         · have hA : A.toFun i j = 0 := by
             by_contra hAne
             exact hnot (Set.mem_biUnion hB hAne)
           simp [hA]
       simp [hzero]⟩

@[simp]
theorem mul_apply (A B : PNatShiftOp) (i k : ℕ+) :
    (A * B).toFun i k = ∑' j : ℕ+, A.toFun i j * B.toFun j k := rfl

@[simp]
theorem one_apply (i j : ℕ+) :
    (1 : PNatShiftOp).toFun i j = if i = j then 1 else 0 := rfl

@[simp]
theorem zero_apply (i j : ℕ+) :
    (0 : PNatShiftOp).toFun i j = 0 := rfl

@[simp]
theorem add_apply (A B : PNatShiftOp) (i j : ℕ+) :
    (A + B).toFun i j = A.toFun i j + B.toFun i j := rfl

@[simp]
theorem neg_apply (A : PNatShiftOp) (i j : ℕ+) :
    (-A).toFun i j = -A.toFun i j := rfl

instance : Inhabited PNatShiftOp := ⟨0⟩

instance : Ring PNatShiftOp where
  add_assoc a b c := by ext i j; simp [add_assoc]
  zero_add a := by ext i j; simp
  add_zero a := by ext i j; simp
  nsmul := nsmulRec
  add_comm a b := by ext i j; simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext i j; simp
  left_distrib a b c := by
    ext i k
    simp only [add_apply, mul_apply, mul_add]
    exact (mul_summable a b i k).tsum_add (mul_summable a c i k)
  right_distrib a b c := by
    ext i k
    simp only [add_apply, mul_apply, add_mul]
    exact (mul_summable a c i k).tsum_add (mul_summable b c i k)
  zero_mul a := by ext i k; simp
  mul_zero a := by ext i k; simp
  mul_assoc a b c := by
    ext i m
    simp only [mul_apply]
    let S := (a.row_fin i).toFinset
    let T := (c.col_fin m).toFinset
    have hA_zero : ∀ j ∉ S, a.toFun i j = 0 := fun j hj => by
      by_contra hne
      exact hj ((a.row_fin i).mem_toFinset.mpr hne)
    have hC_zero : ∀ l ∉ T, c.toFun l m = 0 := fun l hl => by
      by_contra hne
      exact hl ((c.col_fin m).mem_toFinset.mpr hne)
    have hs1 : ∀ l : ℕ+,
        (∑' j : ℕ+, a.toFun i j * b.toFun j l) = ∑ j ∈ S, a.toFun i j * b.toFun j l := fun l =>
      tsum_eq_sum fun j hj => by simp [hA_zero j hj]
    have hs2 : ∀ j : ℕ+,
        (∑' l : ℕ+, b.toFun j l * c.toFun l m) = ∑ l ∈ T, b.toFun j l * c.toFun l m := fun j =>
      tsum_eq_sum fun l hl => by simp [hC_zero l hl]
    simp_rw [hs1, hs2]
    have hL : (∑' l : ℕ+, (∑ j ∈ S, a.toFun i j * b.toFun j l) * c.toFun l m) =
        ∑ l ∈ T, (∑ j ∈ S, a.toFun i j * b.toFun j l) * c.toFun l m :=
      tsum_eq_sum fun l hl => by simp [hC_zero l hl]
    have hR : (∑' j : ℕ+, a.toFun i j * ∑ l ∈ T, b.toFun j l * c.toFun l m) =
        ∑ j ∈ S, a.toFun i j * ∑ l ∈ T, b.toFun j l * c.toFun l m :=
      tsum_eq_sum fun j hj => by simp [hA_zero j hj]
    rw [hL, hR]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  one_mul a := by
    ext i k
    simp only [mul_apply, one_apply]
    rw [tsum_eq_single i]
    · simp
    · intro j hj
      have h0 : (if i = j then (1 : ℂ) else 0) = 0 := by simp [Ne.symm hj]
      rw [h0, zero_mul]
  mul_one a := by
    ext i k
    simp only [mul_apply, one_apply]
    rw [tsum_eq_single k]
    · simp
    · intro j hj
      have h0 : (if j = k then (1 : ℂ) else 0) = 0 := by simp [hj]
      rw [h0, mul_zero]

instance : Star PNatShiftOp where
  star A :=
    ⟨fun i j => star (A.toFun j i),
     fun i => (A.col_fin i).subset fun j hj => by simpa using hj,
     fun j => (A.row_fin j).subset fun i hi => by simpa using hi⟩

@[simp]
theorem star_apply (A : PNatShiftOp) (i j : ℕ+) :
    (star A).toFun i j = star (A.toFun j i) := rfl

instance : StarRing PNatShiftOp where
  star_involutive A := by ext i j; simp
  star_mul A B := by
    ext i k
    simp only [star_apply, mul_apply]
    have hstar : star (∑' j : ℕ+, A.toFun k j * B.toFun j i) =
        ∑' j : ℕ+, star (A.toFun k j * B.toFun j i) := by
      rw [← (mul_summable A B k i).hasSum.tsum_eq]
      exact ((mul_summable A B k i).hasSum.map (starRingEnd ℂ) continuous_star).tsum_eq.symm
    rw [hstar]
    refine tsum_congr fun j => ?_
    rw [star_mul]
  star_add A B := by ext i j; simp [star_add]

/-- Diagonal character operator `e(r)` on `ℕ+` acting as `exp(2π i r k)` at index `k`. -/
def diagCharOp (r : ℚ) : PNatShiftOp where
  toFun i j := if i = j then Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i : ℂ)) else 0
  row_fin i := (Set.finite_singleton i).subset fun j hj => by
    by_contra hne
    apply hj
    simp [Ne.symm hne]
  col_fin j := (Set.finite_singleton j).subset fun i hi => by
    by_contra hne
    have hne' : i ≠ j := hne
    exact hi (by simp [hne'])

/-- Multiplicative shift isometry `μ(n)` on `ℕ+` sending `|k⟩ ↦ |n * k⟩`. -/
def shiftIsomOp (n : ℕ+) : PNatShiftOp where
  toFun i j := if i = n * j then 1 else 0
  row_fin i := by
    refine Set.Subsingleton.finite fun j₁ hj₁ j₂ hj₂ => ?_
    have h1 : i = n * j₁ := by
      by_contra hne
      exact hj₁ (by simp [hne])
    have h2 : i = n * j₂ := by
      by_contra hne
      exact hj₂ (by simp [hne])
    exact mul_left_cancel (h1.symm.trans h2)
  col_fin j := (Set.finite_singleton (n * j)).subset fun i hi => by
    by_contra hne
    have hne' : i ≠ n * j := hne
    exact hi (by simp [hne'])

@[simp]
theorem diag_char_op_apply (r : ℚ) (i j : ℕ+) :
    (diagCharOp r).toFun i j =
      if i = j then Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i : ℂ)) else 0 := rfl

@[simp]
theorem shift_isom_op_apply (n i j : ℕ+) :
    (shiftIsomOp n).toFun i j = if i = n * j then 1 else 0 := rfl

end PNatShiftOp

/-- Concrete non-commutative operator witness inhabiting `BostConnesHeckeAlgebra`. -/
def bostConnesHeckeWitness : BostConnesHeckeAlgebra PNatShiftOp where
  e := PNatShiftOp.diagCharOp
  mu := PNatShiftOp.shiftIsomOp
  e_zero := by
    ext i j
    by_cases h : i = j <;> simp [h]
  e_add r s := by
    ext i k
    simp only [PNatShiftOp.mul_apply, PNatShiftOp.diag_char_op_apply]
    rw [tsum_eq_single i]
    · by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      · simp [hik]
    · intro j hj
      simp [Ne.symm hj]
  e_star r := by
    ext i j
    simp only [PNatShiftOp.star_apply, PNatShiftOp.diag_char_op_apply]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj]
      congr 1
      rw [show (r : ℂ) = ((r : ℝ) : ℂ) from rfl]
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast, Rat.cast_neg]
      push_cast
      ring
    · simp [h, Ne.symm h]
  mu_isometry n := by
    ext i k
    simp only [PNatShiftOp.mul_apply, PNatShiftOp.star_apply, PNatShiftOp.shift_isom_op_apply,
      PNatShiftOp.one_apply]
    rw [tsum_eq_single (n * i)]
    · by_cases hik : i = k
      · subst hik
        simp
      · have hne : n * i ≠ n * k := fun h => hik (mul_left_cancel h)
        simp [hik, hne]
    · intro j hj
      have h0 : (if j = n * i then (1 : ℂ) else 0) = 0 := by simp [hj]
      rw [h0, star_zero, zero_mul]
  mu_mul m n := by
    ext i k
    simp only [PNatShiftOp.mul_apply, PNatShiftOp.shift_isom_op_apply]
    rw [tsum_eq_single (n * k)]
    · simp [mul_assoc]
    · intro j hj
      have h0 : (if j = n * k then (1 : ℂ) else 0) = 0 := by simp [hj]
      rw [h0, mul_zero]
  crossed_intertwining n r := by
    ext i k
    simp only [PNatShiftOp.mul_apply, PNatShiftOp.diag_char_op_apply,
      PNatShiftOp.shift_isom_op_apply]
    rw [tsum_eq_single i, tsum_eq_single k]
    · by_cases h : i = n * k
      · subst h
        simp only [↓reduceIte, mul_one, one_mul]
        congr 1
        push_cast
        ring
      · simp [h]
    · intro j hj
      have h0 : (if j = k then Complex.exp (2 * Real.pi * Complex.I * (n * r : ℚ) * (j : ℂ))
          else 0) = 0 := by simp [hj]
      rw [h0, mul_zero]
    · intro j hj
      have h0 : (if i = j then Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (i : ℂ))
          else 0) = 0 := by simp [Ne.symm hj]
      rw [h0, zero_mul]

theorem bost_connes_hecke_witness_noncomm :
    bostConnesHeckeWitness.e (1 / 2) * bostConnesHeckeWitness.mu 2 ≠
      bostConnesHeckeWitness.mu 2 * bostConnesHeckeWitness.e (1 / 2) := by
  intro h
  have h21 := congrArg (fun op : PNatShiftOp => op.toFun 2 1) h
  have hl : (bostConnesHeckeWitness.e (1 / 2) * bostConnesHeckeWitness.mu 2).toFun 2 1 = 1 := by
    change (∑' j : ℕ+, (PNatShiftOp.diagCharOp (1 / 2)).toFun 2 j *
      (PNatShiftOp.shiftIsomOp 2).toFun j 1) = 1
    rw [tsum_eq_single 2]
    · simp [PNatShiftOp.diag_char_op_apply, PNatShiftOp.shift_isom_op_apply,
        Complex.exp_two_pi_mul_I]
    · intro j hj
      have h0 : (PNatShiftOp.diagCharOp (1 / 2)).toFun 2 j = 0 := by
        simp [PNatShiftOp.diag_char_op_apply, Ne.symm hj]
      rw [h0, zero_mul]
  have hr : (bostConnesHeckeWitness.mu 2 * bostConnesHeckeWitness.e (1 / 2)).toFun 2 1 = -1 := by
    change (∑' j : ℕ+, (PNatShiftOp.shiftIsomOp 2).toFun 2 j *
      (PNatShiftOp.diagCharOp (1 / 2)).toFun j 1) = -1
    rw [tsum_eq_single 1]
    · have harg : 2 * ↑Real.pi * Complex.I * (1 / 2 : ℂ) = ↑Real.pi * Complex.I := by ring
      have hL1 : (PNatShiftOp.shiftIsomOp 2).toFun 2 1 = 1 := by
        simp [PNatShiftOp.shift_isom_op_apply]
      have hR1 : (PNatShiftOp.diagCharOp (1 / 2)).toFun 1 1 = -1 := by
        simp only [PNatShiftOp.diag_char_op_apply, ↓reduceIte]
        push_cast
        rw [mul_one, harg, Complex.exp_pi_mul_I]
      rw [hL1, hR1, one_mul]
    · intro j hj
      have h0 : (PNatShiftOp.diagCharOp (1 / 2)).toFun j 1 = 0 := by
        simp [PNatShiftOp.diag_char_op_apply, hj]
      rw [h0, mul_zero]
  rw [hl, hr] at h21
  have hne : (1 : ℂ) ≠ -1 := by norm_num
  exact hne h21

/-- Finite sets of primes ordered by inclusion `⊆`. -/
@[ext]
structure PrimeFinset where
  primes : Finset ℕ
  all_prime : ∀ p ∈ primes, p.Prime

instance : LE PrimeFinset where
  le S T := S.primes ⊆ T.primes

instance : PartialOrder PrimeFinset where
  le := (· ≤ ·)
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ := Finset.Subset.trans
  le_antisymm _ _ h₁ h₂ := PrimeFinset.ext (Finset.Subset.antisymm h₁ h₂)

instance : Nonempty PrimeFinset := ⟨⟨∅, fun _ hp => by simp at hp⟩⟩

instance : IsDirectedOrder PrimeFinset where
  directed S T := by
    refine ⟨⟨S.primes ∪ T.primes, fun p hp => ?_⟩, Finset.subset_union_left,
      Finset.subset_union_right⟩
    rcases Finset.mem_union.mp hp with hpS | hpT
    · exact S.all_prime p hpS
    · exact T.all_prime p hpT

instance : IsFiltered PrimeFinset := inferInstance

theorem prime_finset_is_filtered : IsFiltered PrimeFinset := inferInstance

/-- Construct a `PrimeFinset` from any `Finset ℕ` via `Finset.filter Nat.Prime`. -/
def primeFinsetOf (S : Finset ℕ) : PrimeFinset where
  primes := S.filter Nat.Prime
  all_prime _ hp := (Finset.mem_filter.mp hp).2

/-- Local Euler inverse factor `(1 - p ^ (-s))⁻¹`. -/
def eulerFactorInv (p : ℕ) (s : ℂ) : ℂ :=
  (1 - (p : ℂ) ^ (-s))⁻¹

/-- Local Euler denominator factor `1 - p ^ (-s)`. -/
def eulerDenomFactor (p : ℕ) (s : ℂ) : ℂ :=
  1 - (p : ℂ) ^ (-s)

theorem euler_factor_inv_mul_denom (p : ℕ) (s : ℂ) (hp : 1 - (p : ℂ) ^ (-s) ≠ 0) :
    eulerFactorInv p s * eulerDenomFactor p s = 1 :=
  inv_mul_cancel₀ hp

theorem euler_factor_inv_prod_mul_denom_eq_one (S : Finset ℕ) (s : ℂ)
    (hS : ∀ p ∈ S.filter Nat.Prime, 1 - (p : ℂ) ^ (-s) ≠ 0) :
    (∏ p ∈ S.filter Nat.Prime, eulerFactorInv p s) *
      (∏ p ∈ S.filter Nat.Prime, eulerDenomFactor p s) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp => ?_
  exact euler_factor_inv_mul_denom p s (hS p hp)

/-- Real-parameter Dirichlet partial sum `∑_{n=1}^N n^(-s)`. -/
def dirichletPartialSum (N : ℕ) (s : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s)

theorem dirichlet_partial_sum_nonneg (N : ℕ) (s : ℝ) :
    0 ≤ dirichletPartialSum N s := by
  unfold dirichletPartialSum
  refine Finset.sum_nonneg fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) (-s)

theorem dirichlet_partial_sum_pos {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    0 < dirichletPartialSum N s := by
  unfold dirichletPartialSum
  refine Finset.sum_pos' (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) (-s)) ?_
  exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, by simp⟩

theorem dirichlet_partial_sum_mono_stage {M N : ℕ} (hMN : M ≤ N) (s : ℝ) :
    dirichletPartialSum M s ≤ dirichletPartialSum N s := by
  unfold dirichletPartialSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN) ?_
  intro n _ _
  exact Real.rpow_nonneg (Nat.cast_nonneg n) (-s)

theorem dirichlet_partial_sum_antitone_param (N : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    dirichletPartialSum N s₂ ≤ dirichletPartialSum N s₁ := by
  unfold dirichletPartialSum
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hs)

theorem dirichlet_series_summable {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
  have h := (Real.summable_nat_rpow_inv (p := s)).mpr hs
  simpa [Real.rpow_neg (Nat.cast_nonneg _)] using h

end BostConnesHeckeSection

/-! ## 6. Divisibility-Directed Group-Algebra System and `ZHatUnits` Automorphisms -/

section GroupAlgebraDivisibilitySection

local instance (N : DivIndex) : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩

/-- Stage family `N ↦ AddMonoidAlgebra R (ZMod N.val)` over `DivIndex`. -/
abbrev groupAlgStageSys (R : Type*) [CommRing R] : DivIndex → Type _ :=
  fun N => AddMonoidAlgebra R (ZMod (N.val : ℕ))

/-- Transition `R`-algebra homomorphism `R[ZMod N] →ₐ[R] R[ZMod M]` for `N ∣ M`. -/
def groupAlgDivTrans (R : Type*) [CommRing R] {N M : DivIndex} (h : N ≤ M) :
    AddMonoidAlgebra R (ZMod (N.val : ℕ)) →ₐ[R] AddMonoidAlgebra R (ZMod (M.val : ℕ)) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (divModTrans h)

theorem group_alg_div_trans_injective (R : Type*) [CommRing R] {N M : DivIndex} (h : N ≤ M) :
    Function.Injective (groupAlgDivTrans R h) :=
  AddMonoidAlgebra.mapDomain_injective (div_mod_trans_injective h)

theorem group_alg_div_trans_id (R : Type*) [CommRing R] (N : DivIndex) :
    groupAlgDivTrans R (le_refl N) = AlgHom.id R (AddMonoidAlgebra R (ZMod (N.val : ℕ))) := by
  have htrans : divModTrans (N := N) (M := N) (le_refl N) =
      AddMonoidHom.id (ZMod (N.val : ℕ)) := by
    ext x
    simp only [AddMonoidHom.id_apply, div_mod_trans_apply, Nat.div_self N.val.pos, mul_one]
    exact ZMod.natCast_zmod_val x
  unfold groupAlgDivTrans
  rw [htrans]
  exact AddMonoidAlgebra.mapDomainAlgHom_id

theorem group_alg_div_trans_comp (R : Type*) [CommRing R] {N M K : DivIndex}
    (hNM : N ≤ M) (hMK : M ≤ K) :
    (groupAlgDivTrans R hMK).comp (groupAlgDivTrans R hNM) =
      groupAlgDivTrans R (le_trans hNM hMK) := by
  have htrans : (divModTrans hMK).comp (divModTrans hNM) =
      divModTrans (le_trans hNM hMK) := by
    ext x
    exact DirectedSystem.map_map (f := fun _ _ h => divModTrans h) hNM hMK x
  unfold groupAlgDivTrans
  rw [← AddMonoidAlgebra.mapDomainAlgHom_comp, htrans]

/-- Ring-directed system instance for `Ring.DirectLimit` over `DivIndex`. -/
instance groupAlg_directedSystem (R : Type*) [CommRing R] :
    DirectedSystem (groupAlgStageSys R) (fun _ _ h => (groupAlgDivTrans R h).toRingHom) where
  map_self N x := by
    change (groupAlgDivTrans R (le_refl N)) x = x
    rw [group_alg_div_trans_id]
    rfl
  map_map K M N hNM hMK x := by
    change (groupAlgDivTrans R hMK) ((groupAlgDivTrans R hNM) x) =
      groupAlgDivTrans R (le_trans hNM hMK) x
    rw [← AlgHom.comp_apply, group_alg_div_trans_comp]

/-- Commutative-ring direct limit `Ring.DirectLimit` of `R[ZMod N.val]`. -/
abbrev GroupAlgRingDirectLimit (R : Type*) [CommRing R] : Type _ :=
  Ring.DirectLimit (groupAlgStageSys R) (fun _ _ h => (groupAlgDivTrans R h).toRingHom)

/-- Categorical `DivIndex`-directed diagram `DivIndex ⥤ AlgCat.{0} R` for `R[ZMod N.val]`. -/
def groupAlgDivDiagram (R : Type) [CommRing R] : DivIndex ⥤ AlgCat.{0} R where
  obj N := AlgCat.of R (AddMonoidAlgebra R (ZMod (N.val : ℕ)))
  map f := AlgCat.ofHom (groupAlgDivTrans R (leOfHom f))
  map_id N := by
    apply AlgCat.hom_ext
    exact group_alg_div_trans_id R N
  map_comp f g := by
    apply AlgCat.hom_ext
    exact (group_alg_div_trans_comp R (leOfHom f) (leOfHom g)).symm

/-- Categorical colimit `colimit (groupAlgDivDiagram R)` in `AlgCat.{0} R`. -/
abbrev GroupAlgCatColimit (R : Type) [CommRing R] : AlgCat.{0} R :=
  CategoryTheory.Limits.colimit (groupAlgDivDiagram R)

/-- Profinite unit group `ZHatUnits = varprojlim_N (ZMod N)ˣ`. -/
@[ext]
structure ZHatUnits where
  val : ∀ N : ℕ+, (ZMod (N : ℕ))ˣ
  compat : ∀ {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)), ZMod.unitsMap h (val N) = val M

instance : Group ZHatUnits where
  mul u v :=
    { val := fun N => u.val N * v.val N
      compat := fun h => by rw [map_mul, u.compat h, v.compat h] }
  one :=
    { val := fun _ => 1
      compat := fun _ => map_one _ }
  inv u :=
    { val := fun N => (u.val N)⁻¹
      compat := fun h => by rw [map_inv, u.compat h] }
  mul_assoc a b c := by ext N; exact mul_assoc _ _ _
  one_mul a := by ext N; exact one_mul _
  mul_one a := by ext N; exact mul_one _
  inv_mul_cancel a := by ext N; exact Units.inv_mul (a.val N)

/-- Group isomorphism `ZHatUnits ≃* ZHatˣ`. -/
def zHatUnitsEquivZHatUnits : ZHatUnits ≃* ZHatˣ where
  toFun u :=
    { val := ⟨fun N => (u.val N : ZMod N), fun {M N} h => by
        change ZMod.castHom h (ZMod M) ((u.val N : (ZMod N)ˣ) : ZMod N) =
          ((u.val M : (ZMod M)ˣ) : ZMod M)
        rw [ZMod.castHom_apply, ← ZMod.unitsMap_val h (u.val N), u.compat h]⟩
      inv := ⟨fun N => (((u.val N)⁻¹ : (ZMod N)ˣ) : ZMod N), fun {M N} h => by
        change ZMod.castHom h (ZMod M) (((u.val N)⁻¹ : (ZMod N)ˣ) : ZMod N) =
          (((u.val M)⁻¹ : (ZMod M)ˣ) : ZMod M)
        rw [ZMod.castHom_apply, ← ZMod.unitsMap_val h (u.val N)⁻¹, map_inv, u.compat h]⟩
      val_inv := by ext N; exact Units.mul_inv _
      inv_val := by ext N; exact Units.inv_mul _ }
  invFun z :=
    { val := fun N => Units.map (ZHat.proj N).toMonoidHom z
      compat := fun {M N} h => by
        ext1
        have hc := ZHat.proj_compat h z.val
        change ZMod.castHom h (ZMod M) (ZHat.proj N z.val) = ZHat.proj M z.val at hc
        simpa [ZMod.unitsMap_val] using hc }
  left_inv u := by ext N; rfl
  right_inv z := by ext1; apply ZHat.ext; intro N; rfl
  map_mul' u v := by ext1; apply ZHat.ext; intro N; rfl

/-- Additive automorphism of `ZMod N` induced by multiplication by a unit `u : (ZMod N)ˣ`. -/
def zModUnitAddAut {N : ℕ} (u : (ZMod N)ˣ) : AddAut (ZMod N) where
  toFun x := (u : ZMod N) * x
  invFun x := ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc]
    have hinv : ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * (u : ZMod N) = 1 := by
      exact_mod_cast Units.inv_mul u
    rw [hinv, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc]
    have hinv : (u : ZMod N) * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
      exact_mod_cast Units.mul_inv u
    rw [hinv, one_mul]
  map_add' x y := mul_add _ x y

theorem zmod_unit_add_aut_compat {N M : DivIndex} (h : N ≤ M) (u : ZHatUnits)
    (x : ZMod (N.val : ℕ)) :
    divModTrans h (zModUnitAddAut (u.val N.val) x) =
      zModUnitAddAut (u.val M.val) (divModTrans h x) := by
  have hcompat : ZMod.castHom (div_index_le_iff.mp h) (ZMod (N.val : ℕ))
      ((u.val M.val : (ZMod (M.val : ℕ))ˣ) : ZMod (M.val : ℕ)) =
      ((u.val N.val : (ZMod (N.val : ℕ))ˣ) : ZMod (N.val : ℕ)) := by
    rw [ZMod.castHom_apply, ← ZMod.unitsMap_val (div_index_le_iff.mp h) (u.val M.val),
      u.compat (div_index_le_iff.mp h)]
  have hNM : (N.val : ℕ) ∣ (M.val : ℕ) := div_index_le_iff.mp h
  have hlhs_mod : (M.val : ℕ) ∣
      ((u.val N.val : ZMod (N.val : ℕ)).val * x.val) * ((M.val : ℕ) / (N.val : ℕ)) -
        ((u.val N.val : ZMod (N.val : ℕ)) * x).val * ((M.val : ℕ) / (N.val : ℕ)) := by
    have hle : ((u.val N.val : ZMod (N.val : ℕ)) * x).val ≤
        (u.val N.val : ZMod (N.val : ℕ)).val * x.val := by
      rw [ZMod.val_mul]
      exact Nat.mod_le _ _
    have hdvdN : (N.val : ℕ) ∣ (u.val N.val : ZMod (N.val : ℕ)).val * x.val -
        ((u.val N.val : ZMod (N.val : ℕ)) * x).val := by
      have heq : ((((u.val N.val : ZMod (N.val : ℕ)).val * x.val -
          ((u.val N.val : ZMod (N.val : ℕ)) * x).val : ℕ) : ZMod (N.val : ℕ))) = 0 := by
        rw [Nat.cast_sub hle, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ (N.val : ℕ)).mp heq
    rw [← Nat.sub_mul]
    exact div_mod_well_defined h hdvdN
  have hle_lhs : ((u.val N.val : ZMod (N.val : ℕ)) * x).val * ((M.val : ℕ) / (N.val : ℕ)) ≤
      ((u.val N.val : ZMod (N.val : ℕ)).val * x.val) * ((M.val : ℕ) / (N.val : ℕ)) := by
    apply Nat.mul_le_mul_right
    rw [ZMod.val_mul]
    exact Nat.mod_le _ _
  have hlhs : divModTrans h (zModUnitAddAut (u.val N.val) x) =
      ((((u.val N.val : ZMod (N.val : ℕ)).val * x.val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ)) :
        ZMod (M.val : ℕ)) := by
    change ((((u.val N.val : ZMod (N.val : ℕ)) * x).val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ) :
      ZMod (M.val : ℕ)) = _
    have hzero := (ZMod.natCast_eq_zero_iff _ (M.val : ℕ)).mpr hlhs_mod
    rw [Nat.cast_sub hle_lhs] at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hrhs : zModUnitAddAut (u.val M.val) (divModTrans h x) =
      ((((u.val M.val : ZMod (M.val : ℕ)).val * x.val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ)) :
        ZMod (M.val : ℕ)) := by
    change (u.val M.val : ZMod (M.val : ℕ)) *
        ((x.val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ) : ZMod (M.val : ℕ)) = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (u.val M.val : ZMod (M.val : ℕ))]
    rw [← Nat.cast_mul, ← mul_assoc]
  rw [hlhs, hrhs]
  have hdvd_int : (N.val : ℤ) ∣
      ((u.val M.val : ZMod (M.val : ℕ)).val : ℤ) -
        ((u.val N.val : ZMod (N.val : ℕ)).val : ℤ) := by
    have hcast : ((u.val M.val : ZMod (M.val : ℕ)).val : ZMod (N.val : ℕ)) =
        ((u.val N.val : ZMod (N.val : ℕ)).val : ZMod (N.val : ℕ)) := by
      calc
        ((u.val M.val : ZMod (M.val : ℕ)).val : ZMod (N.val : ℕ))
            = ZMod.castHom hNM (ZMod (N.val : ℕ))
                (((u.val M.val : ZMod (M.val : ℕ)).val : ℕ) : ZMod (M.val : ℕ)) := by
              rw [map_natCast]
        _ = ZMod.castHom hNM (ZMod (N.val : ℕ)) (u.val M.val : ZMod (M.val : ℕ)) := by
              rw [ZMod.natCast_zmod_val]
        _ = (u.val N.val : ZMod (N.val : ℕ)) := hcompat
        _ = ((u.val N.val : ZMod (N.val : ℕ)).val : ZMod (N.val : ℕ)) := by
              rw [ZMod.natCast_zmod_val]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (N.val : ℕ)).mp (by
      push_cast
      rw [hcast, sub_self])
  rcases hdvd_int with ⟨q, hq_int⟩
  have hM_dvd_int : (M.val : ℤ) ∣
      ((u.val M.val : ZMod (M.val : ℕ)).val : ℤ) * (x.val : ℤ) *
        (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ) -
      ((u.val N.val : ZMod (N.val : ℕ)).val : ℤ) * (x.val : ℤ) *
        (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ) := by
    refine ⟨q * (x.val : ℤ), ?_⟩
    have hM_int : ((M.val : ℕ) : ℤ) = (N.val : ℤ) * (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hNM).symm
    calc
      ((u.val M.val : ZMod (M.val : ℕ)).val : ℤ) * (x.val : ℤ) *
            (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ) -
          ((u.val N.val : ZMod (N.val : ℕ)).val : ℤ) * (x.val : ℤ) *
            (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ)
          = (((u.val M.val : ZMod (M.val : ℕ)).val : ℤ) -
              ((u.val N.val : ZMod (N.val : ℕ)).val : ℤ)) *
              (x.val : ℤ) * (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ) := by ring
      _ = (N.val : ℤ) * q * (x.val : ℤ) * (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ) := by
            rw [hq_int]
      _ = ((N.val : ℤ) * (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ)) * (q * (x.val : ℤ)) := by ring
      _ = (M.val : ℤ) * (q * (x.val : ℤ)) := by rw [← hM_int]
  have hzero_int : ((((u.val M.val : ZMod (M.val : ℕ)).val : ℤ) * (x.val : ℤ) *
      (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ) -
      ((u.val N.val : ZMod (N.val : ℕ)).val : ℤ) * (x.val : ℤ) *
        (((M.val : ℕ) / (N.val : ℕ) : ℕ) : ℤ) : ℤ) : ZMod (M.val : ℕ)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (M.val : ℕ)).mpr hM_dvd_int
  have heq_int := sub_eq_zero.mp (by simpa using hzero_int)
  rw [← Int.cast_natCast ((u.val N.val : ZMod (N.val : ℕ)).val * x.val *
      ((M.val : ℕ) / (N.val : ℕ))),
    ← Int.cast_natCast ((u.val M.val : ZMod (M.val : ℕ)).val * x.val *
      ((M.val : ℕ) / (N.val : ℕ)))]
  simpa [Int.cast_mul, Int.cast_natCast] using heq_int.symm

/-- Stage-`N` `R`-algebra automorphism of `R[ZMod N.val]` induced by `u : ZHatUnits`. -/
def zHatUnitStageAlgEquiv (R : Type*) [CommRing R] (u : ZHatUnits) (N : DivIndex) :
    AddMonoidAlgebra R (ZMod (N.val : ℕ)) ≃ₐ[R] AddMonoidAlgebra R (ZMod (N.val : ℕ)) :=
  AddMonoidAlgebra.domCongr R R (zModUnitAddAut (u.val N.val))

theorem zhat_unit_stage_alg_equiv_compat (R : Type*) [CommRing R] (u : ZHatUnits)
    {N M : DivIndex} (h : N ≤ M) :
    (groupAlgDivTrans R h).comp (zHatUnitStageAlgEquiv R u N : _ →ₐ[R] _) =
      (zHatUnitStageAlgEquiv R u M : _ →ₐ[R] _).comp (groupAlgDivTrans R h) := by
  ext x
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, zHatUnitStageAlgEquiv,
    groupAlgDivTrans, AddMonoidAlgebra.domCongr_single,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]
  rw [zmod_unit_add_aut_compat h u x]

/-- Natural automorphism of `groupAlgDivDiagram R` induced by `u : ZHatUnits`. -/
def zHatUnitDiagramIso (R : Type) [CommRing R] (u : ZHatUnits) :
    groupAlgDivDiagram R ≅ groupAlgDivDiagram R :=
  NatIso.ofComponents
    (fun N => (zHatUnitStageAlgEquiv R u N).toAlgebraIso)
    (fun {N M} f => by
      apply AlgCat.hom_ext
      exact (zhat_unit_stage_alg_equiv_compat R u (leOfHom f)).symm)

/-- Colimit automorphism of `GroupAlgCatColimit R` induced by `u : ZHatUnits`. -/
def zHatUnitColimitIso (R : Type) [CommRing R] (u : ZHatUnits) :
    GroupAlgCatColimit R ≅ GroupAlgCatColimit R :=
  CategoryTheory.Limits.HasColimit.isoOfNatIso (zHatUnitDiagramIso R u)

private lemma zHatUnitDiagramIso_one (R : Type) [CommRing R] :
    zHatUnitDiagramIso R 1 = Iso.refl (groupAlgDivDiagram R) := by
  refine Iso.ext (NatTrans.ext (funext fun N => ?_))
  apply AlgCat.hom_ext
  apply AddMonoidAlgebra.algHom_ext
  · intro y
    change (zHatUnitStageAlgEquiv R 1 N) (AddMonoidAlgebra.single y 1) =
      AddMonoidAlgebra.single y 1
    simp [zHatUnitStageAlgEquiv, zModUnitAddAut, show (1 : ZHatUnits).val N.val = 1 from rfl]
  · apply AlgHom.ext
    intro r
    change (zHatUnitStageAlgEquiv R 1 N) (AddMonoidAlgebra.single 0 r) =
      AddMonoidAlgebra.single 0 r
    simp [zHatUnitStageAlgEquiv]

private lemma zHatUnitDiagramIso_mul (R : Type) [CommRing R] (u v : ZHatUnits) :
    zHatUnitDiagramIso R (u * v) = zHatUnitDiagramIso R v ≪≫ zHatUnitDiagramIso R u := by
  refine Iso.ext (NatTrans.ext (funext fun N => ?_))
  apply AlgCat.hom_ext
  apply AddMonoidAlgebra.algHom_ext
  · intro y
    change (zHatUnitStageAlgEquiv R (u * v) N) (AddMonoidAlgebra.single y 1) =
      (zHatUnitStageAlgEquiv R u N) ((zHatUnitStageAlgEquiv R v N) (AddMonoidAlgebra.single y 1))
    simp [zHatUnitStageAlgEquiv, zModUnitAddAut,
      show (u * v).val N.val = u.val N.val * v.val N.val from rfl, mul_assoc]
  · apply AlgHom.ext
    intro r
    change (zHatUnitStageAlgEquiv R (u * v) N) (AddMonoidAlgebra.single 0 r) =
      (zHatUnitStageAlgEquiv R u N) ((zHatUnitStageAlgEquiv R v N) (AddMonoidAlgebra.single 0 r))
    simp [zHatUnitStageAlgEquiv]

/-- Group homomorphism `ZHatUnits →* MulAut ↑(GroupAlgCatColimit R)`. -/
def zHatUnitsColimitAut (R : Type) [CommRing R] :
    ZHatUnits →* MulAut (GroupAlgCatColimit R) where
  toFun u :=
    let e := (zHatUnitColimitIso R u).toAlgEquiv
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_mul' := e.map_mul }
  map_one' := by
    ext x
    have hcol : zHatUnitColimitIso R 1 = Iso.refl (GroupAlgCatColimit R) := by
      apply Iso.ext
      apply CategoryTheory.Limits.colimit.hom_ext
      intro N
      simp [zHatUnitColimitIso, zHatUnitDiagramIso_one]
    exact congrArg (fun iso : GroupAlgCatColimit R ≅ GroupAlgCatColimit R => iso.hom x) hcol
  map_mul' u v := by
    ext x
    have hcol : zHatUnitColimitIso R (u * v) =
        zHatUnitColimitIso R v ≪≫ zHatUnitColimitIso R u := by
      apply Iso.ext
      apply CategoryTheory.Limits.colimit.hom_ext
      intro N
      simp [zHatUnitColimitIso, zHatUnitDiagramIso_mul]
    exact congrArg (fun iso : GroupAlgCatColimit R ≅ GroupAlgCatColimit R => iso.hom x) hcol

end GroupAlgebraDivisibilitySection

/-! ## 7. AF / Bratteli Directed System of Finite-Dimensional Matrix Algebras -/

section AFMatrixBratteliSection

/-- Index equivalence `Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))`. -/
def afProdEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)

/-- Unital block-diagonal embedding `M ↦ M ⊗ I₂` from `M_{2^n}(R)` into `M_{2^(n+1)}(R)`. -/
def afMatrixEmbed (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R →ₐ[R]
      Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R :=
  let block : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R →ₐ[R]
      Matrix (Fin (2 ^ n) × Fin 2) (Fin (2 ^ n) × Fin 2) R :=
    { toFun := fun M => Matrix.blockDiagonal (fun _ : Fin 2 => M)
      map_one' := Matrix.blockDiagonal_one
      map_mul' := fun A B => Matrix.blockDiagonal_mul (fun _ => A) (fun _ => B)
      map_zero' := Matrix.blockDiagonal_zero
      map_add' := fun A B => Matrix.blockDiagonal_add (fun _ => A) (fun _ => B)
      commutes' := fun r => by
        ext i j
        by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2 = j.2 <;>
          simp [Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal_apply,
            Matrix.one_apply, Prod.ext_iff, h1, h2] }
  (Matrix.reindexAlgEquiv R R (afProdEquiv n)).toAlgHom.comp block

theorem af_matrix_embed_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (afMatrixEmbed R n) := by
  intro A B hAB
  ext i j
  have h1 := congrArg (fun M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) R =>
    M (afProdEquiv n (i, 0)) (afProdEquiv n (j, 0))) hAB
  simpa [afMatrixEmbed, Matrix.reindexAlgEquiv, Matrix.blockDiagonal_apply] using h1

/-- Iterated AF transition `M_{2^m}(R) →ₐ[R] M_{2^n}(R)` for `m ≤ n`. -/
def afMatrixTrans (R : Type*) [CommRing R] {m n : ℕ} (h : m ≤ n) :
    Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R →ₐ[R]
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
  Nat.leRecOn h
    (motive := fun k =>
      Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R →ₐ[R] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)
    (fun {k} ih => (afMatrixEmbed R k).comp ih)
    (AlgHom.id R _)

@[simp]
theorem af_matrix_trans_self (R : Type*) [CommRing R] (m : ℕ) :
    afMatrixTrans R (le_refl m) = AlgHom.id R _ := by
  simpa [afMatrixTrans] using
    (Nat.leRecOn_self
      (motive := fun k =>
        Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R →ₐ[R] Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)
      (next := fun {k} ih => (afMatrixEmbed R k).comp ih)
      (base := AlgHom.id R _))

theorem af_matrix_trans_succ (R : Type*) [CommRing R] {m n : ℕ} (h : m ≤ n) :
    afMatrixTrans R (Nat.le_trans h (Nat.le_succ n)) =
      (afMatrixEmbed R n).comp (afMatrixTrans R h) := by
  unfold afMatrixTrans
  rw [Nat.leRecOn_trans h (Nat.le_succ n), Nat.leRecOn_succ']

theorem af_matrix_trans_comp (R : Type*) [CommRing R] {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    (afMatrixTrans R hnk).comp (afMatrixTrans R hmn) = afMatrixTrans R (le_trans hmn hnk) := by
  induction hnk with
  | refl =>
      rw [af_matrix_trans_self, AlgHom.id_comp]
  | @step t hnt ih =>
      have hmt : m ≤ t := le_trans hmn hnt
      rw [af_matrix_trans_succ R hnt, af_matrix_trans_succ R hmt, AlgHom.comp_assoc, ih]

theorem af_matrix_trans_injective (R : Type*) [CommRing R] {m n : ℕ} (h : m ≤ n) :
    Function.Injective (afMatrixTrans R h) := by
  induction h with
  | refl =>
      rw [af_matrix_trans_self]
      exact Function.injective_id
  | @step t hmt ih =>
      rw [af_matrix_trans_succ R hmt]
      exact (af_matrix_embed_injective R t).comp ih

/-- Categorical AF / Bratteli diagram `ℕ ⥤ AlgCat.{0} R` of `2^n × 2^n` matrix algebras. -/
def afMatrixDiagram (R : Type) [CommRing R] : ℕ ⥤ AlgCat.{0} R where
  obj n := AlgCat.of R (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R)
  map f := AlgCat.ofHom (afMatrixTrans R (leOfHom f))
  map_id n := by
    apply AlgCat.hom_ext
    exact af_matrix_trans_self R n
  map_comp f g := by
    apply AlgCat.hom_ext
    exact (af_matrix_trans_comp R (leOfHom f) (leOfHom g)).symm

/-- Categorical AF colimit `colimit (afMatrixDiagram R)` in `AlgCat.{0} R`. -/
abbrev AfMatrixColimit (R : Type) [CommRing R] : AlgCat.{0} R :=
  CategoryTheory.Limits.colimit (afMatrixDiagram R)

/-- Non-commutativity witness (T16) for `Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R` when `1 ≤ n`. -/
theorem af_matrix_stage_noncomm (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R, A * B ≠ B * A := by
  have h2 : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  let i0 : Fin (2 ^ n) := ⟨0, lt_of_lt_of_le (by norm_num) h2⟩
  let i1 : Fin (2 ^ n) := ⟨1, lt_of_lt_of_le (by norm_num) h2⟩
  have hne : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
    Matrix.of fun i j => if i = i0 ∧ j = i1 then 1 else 0
  let B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R :=
    Matrix.of fun i j => if i = i1 ∧ j = i0 then 1 else 0
  refine ⟨A, B, fun hab => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R => M i0 i0) hab
  have hL : (A * B) i0 i0 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i1]
    · simp [A, B]
    · intro j _ hj
      simp [A, B, hj]
    · intro h
      exact absurd (Finset.mem_univ i1) h
  have hR : (B * A) i0 i0 = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i0]
    · simp [A, B, hne]
    · intro j _ hj
      simp [A, B, hj]
    · intro h
      exact absurd (Finset.mem_univ i0) h
  rw [hL, hR] at h00
  exact one_ne_zero h00

end AFMatrixBratteliSection

/-! ## 8. `2`-Adic Integers `PadicInt 2` and Categorical Projective Limit -/

section Padic2ProjectiveLimitSection

/-- Ring homomorphism `PadicInt 2 →+* PrimePowerLimit 2` via `PadicInt.toZModPow`. -/
def padic2ToPrimePowerLimit : PadicInt 2 →+* PrimePowerLimit 2 where
  toFun x := ⟨fun r => PadicInt.toZModPow r x, fun {r s} hrs => PadicInt.cast_toZModPow r s hrs x⟩
  map_one' := by
    apply PrimePowerLimit.ext
    intro r
    change PadicInt.toZModPow r 1 = 1
    simp
  map_mul' x y := by
    apply PrimePowerLimit.ext
    intro r
    change PadicInt.toZModPow r (x * y) = PadicInt.toZModPow r x * PadicInt.toZModPow r y
    simp
  map_zero' := by
    apply PrimePowerLimit.ext
    intro r
    change PadicInt.toZModPow r 0 = 0
    simp
  map_add' x y := by
    apply PrimePowerLimit.ext
    intro r
    change PadicInt.toZModPow r (x + y) = PadicInt.toZModPow r x + PadicInt.toZModPow r y
    simp

/-- Inverse ring homomorphism `PrimePowerLimit 2 →+* PadicInt 2` via `PadicInt.lift`. -/
def primePowerLimitToPadic2 : PrimePowerLimit 2 →+* PadicInt 2 :=
  PadicInt.lift (f := PrimePowerLimit.proj 2) fun k₁ k₂ hk => by
    ext g
    exact g.2 hk

@[simp]
theorem padic2_to_prime_power_limit_apply (x : PadicInt 2) (r : ℕ) :
    PrimePowerLimit.proj 2 r (padic2ToPrimePowerLimit x) = PadicInt.toZModPow r x := rfl

theorem prime_power_limit_to_padic2_left_inv (x : PadicInt 2) :
    primePowerLimitToPadic2 (padic2ToPrimePowerLimit x) = x := by
  apply PadicInt.ext_of_toZModPow.mp
  intro r
  have hspec := congrArg (fun φ : PrimePowerLimit 2 →+* ZMod (2 ^ r) =>
    φ (padic2ToPrimePowerLimit x)) (PadicInt.lift_spec
      (f := PrimePowerLimit.proj 2) (fun k₁ k₂ hk => by
        ext g
        exact g.2 hk) r)
  exact hspec

theorem prime_power_limit_to_padic2_right_inv (g : PrimePowerLimit 2) :
    padic2ToPrimePowerLimit (primePowerLimitToPadic2 g) = g := by
  apply PrimePowerLimit.ext
  intro r
  have hspec := congrArg (fun φ : PrimePowerLimit 2 →+* ZMod (2 ^ r) => φ g)
    (PadicInt.lift_spec (f := PrimePowerLimit.proj 2) (fun k₁ k₂ hk => by
      ext y
      exact y.2 hk) r)
  exact hspec

/-- Explicit ring isomorphism `PadicInt 2 ≃+* PrimePowerLimit 2`. -/
def padic2RingEquivPrimePowerLimit : PadicInt 2 ≃+* PrimePowerLimit 2 where
  toFun := padic2ToPrimePowerLimit
  invFun := primePowerLimitToPadic2
  left_inv := prime_power_limit_to_padic2_left_inv
  right_inv := prime_power_limit_to_padic2_right_inv
  map_mul' := padic2ToPrimePowerLimit.map_mul
  map_add' := padic2ToPrimePowerLimit.map_add

/-- Cofiltered diagram `ℕᵒᵖ ⥤ CommRingCat` sending `n` to `ZMod (2 ^ n)`. -/
def padic2TowerDiagram : ℕᵒᵖ ⥤ CommRingCat where
  obj n := CommRingCat.of (ZMod (2 ^ n.unop))
  map f := CommRingCat.ofHom
    (ZMod.castHom (Nat.pow_dvd_pow 2 (leOfHom f.unop)) (ZMod (2 ^ _)))
  map_id n := by
    apply CommRingCat.hom_ext
    ext x
    simp
  map_comp f g := by
    apply CommRingCat.hom_ext
    ext x
    have hf : _ ≤ _ := leOfHom f.unop
    have hg : _ ≤ _ := leOfHom g.unop
    have _hcomp := RingHom.congr_fun
      (ZMod.castHom_comp (Nat.pow_dvd_pow 2 hg) (Nat.pow_dvd_pow 2 hf)) x
    simp [CommRingCat.hom_comp]

/-- Canonical projective cone from `PadicInt 2` over `padic2TowerDiagram`. -/
def padic2Cone : Cone padic2TowerDiagram where
  pt := CommRingCat.of (PadicInt 2)
  π :=
    { app := fun n => CommRingCat.ofHom (PadicInt.toZModPow n.unop)
      naturality := by
        intro X Y f
        apply CommRingCat.hom_ext
        ext x
        have hf : Y.unop ≤ X.unop := leOfHom f.unop
        change PadicInt.toZModPow Y.unop x =
          ZMod.castHom (Nat.pow_dvd_pow 2 hf) (ZMod (2 ^ Y.unop))
            (PadicInt.toZModPow X.unop x)
        exact (PadicInt.cast_toZModPow Y.unop X.unop hf x).symm }

private theorem padic2_cone_compat (s : Cone padic2TowerDiagram) :
    ∀ k₁ k₂ (hk : k₁ ≤ k₂),
      (ZMod.castHom (Nat.pow_dvd_pow 2 hk) (ZMod (2 ^ k₁))).comp
        (s.π.app (Opposite.op k₂)).hom = (s.π.app (Opposite.op k₁)).hom := by
  intro k₁ k₂ hk
  ext r
  have hnat := s.π.naturality (homOfLE hk).op
  have hr := congrArg (fun φ : s.pt ⟶ padic2TowerDiagram.obj (Opposite.op k₁) =>
    φ.hom r) hnat
  change ((ZMod.castHom (Nat.pow_dvd_pow 2 hk) (ZMod (2 ^ k₁))).comp
    (s.π.app (Opposite.op k₂)).hom) r = (s.π.app (Opposite.op k₁)).hom r
  exact hr.symm

/-- Lift of an arbitrary cone over `padic2TowerDiagram` into `PadicInt 2`. -/
def padic2ConeLift (s : Cone padic2TowerDiagram) : s.pt ⟶ padic2Cone.pt :=
  CommRingCat.ofHom <|
    PadicInt.lift (p := 2) (f := fun n => (s.π.app (Opposite.op n)).hom) (padic2_cone_compat s)

/-- Universal `IsLimit` characterization of `PadicInt 2` as `varprojlim_n ZMod (2 ^ n)`. -/
def padic2ConeIsLimit : IsLimit padic2Cone where
  lift := padic2ConeLift
  fac s j := by
    apply CommRingCat.hom_ext
    have hspec : (PadicInt.toZModPow j.unop).comp (padic2ConeLift s).hom =
        (s.π.app (Opposite.op j.unop)).hom :=
      PadicInt.lift_spec (padic2_cone_compat s) j.unop
    exact hspec
  uniq s m hm := by
    apply CommRingCat.hom_ext
    have huniq := PadicInt.lift_unique (p := 2) (padic2_cone_compat s) m.hom fun n => by
      exact congrArg CommRingCat.Hom.hom (hm (Opposite.op n))
    exact huniq.symm

/-- Categorical isomorphism `CommRingCat.of (PadicInt 2) ≅ limit padic2TowerDiagram`. -/
def padic2IsoLimit : CommRingCat.of (PadicInt 2) ≅ limit padic2TowerDiagram :=
  padic2ConeIsLimit.conePointUniqueUpToIso (limit.isLimit padic2TowerDiagram)

end Padic2ProjectiveLimitSection

/-! ## 9. `ZHat` `DivIndexᵒᵖ` Projective Cone and Cantor Limit Connection -/

section ZHatAndCantorLimitSection

/-- Cofiltered diagram `DivIndexᵒᵖ ⥤ CommRingCat` sending `M` to `ZMod M.val`. -/
def zHatDiagram : DivIndexᵒᵖ ⥤ CommRingCat where
  obj M := CommRingCat.of (ZMod (M.unop.val : ℕ))
  map f := CommRingCat.ofHom
    (ZMod.castHom (div_index_le_iff.mp (leOfHom f.unop)) (ZMod _))
  map_id M := by
    apply CommRingCat.hom_ext
    ext x
    simp
  map_comp f g := by
    apply CommRingCat.hom_ext
    ext x
    have hf : _ ≤ _ := leOfHom f.unop
    have hg : _ ≤ _ := leOfHom g.unop
    have _hcomp := RingHom.congr_fun
      (ZMod.castHom_comp (div_index_le_iff.mp hg) (div_index_le_iff.mp hf)) x
    simp [CommRingCat.hom_comp]

/-- Canonical projective cone from `ZHat` over `zHatDiagram`. -/
def zHatCone : Cone zHatDiagram where
  pt := CommRingCat.of ZHat
  π :=
    { app := fun M => CommRingCat.ofHom (ZHat.proj M.unop.val)
      naturality := by
        intro X Y f
        apply CommRingCat.hom_ext
        ext x
        have hf : (Y.unop.val : ℕ) ∣ (X.unop.val : ℕ) :=
          div_index_le_iff.mp (leOfHom f.unop)
        change ZHat.proj Y.unop.val x =
          ZMod.castHom hf (ZMod (Y.unop.val : ℕ)) (ZHat.proj X.unop.val x)
        exact (ZHat.proj_compat hf x).symm }

/-- Lift of an arbitrary cone over `zHatDiagram` into `ZHat`. -/
def zHatConeLift (s : Cone zHatDiagram) : s.pt ⟶ zHatCone.pt :=
  CommRingCat.ofHom
    { toFun := fun x =>
        ⟨fun M => (s.π.app (Opposite.op ⟨M⟩)).hom x, fun {M N} h => by
          have hnat := s.π.naturality (homOfLE (div_index_le_iff.mpr h)).op
          have hx := congrArg (fun φ : s.pt ⟶ zHatDiagram.obj (Opposite.op ⟨M⟩) =>
            φ.hom x) hnat
          change (ZMod.castHom h (ZMod (M : ℕ)))
            ((s.π.app (Opposite.op ⟨N⟩)).hom x) = (s.π.app (Opposite.op ⟨M⟩)).hom x
          exact hx.symm⟩
      map_one' := by apply ZHat.ext; intro M; exact map_one _
      map_mul' := fun x y => by apply ZHat.ext; intro M; exact map_mul _ x y
      map_zero' := by apply ZHat.ext; intro M; exact map_zero _
      map_add' := fun x y => by apply ZHat.ext; intro M; exact map_add _ x y }

/-- Universal `IsLimit` characterization of `ZHat` as `varprojlim_{M ∈ DivIndex} ZMod M`. -/
def zHatConeIsLimit : IsLimit zHatCone where
  lift := zHatConeLift
  fac s j := by
    apply CommRingCat.hom_ext
    ext x
    rfl
  uniq s m hm := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply ZHat.ext
    intro M
    have hM := congrArg (fun φ : s.pt ⟶ zHatDiagram.obj (Opposite.op ⟨M⟩) =>
      φ.hom x) (hm (Opposite.op ⟨M⟩))
    exact hM

/-- Categorical isomorphism `CommRingCat.of ZHat ≅ limit zHatDiagram`. -/
def zHatIsoLimit : CommRingCat.of ZHat ≅ limit zHatDiagram :=
  zHatConeIsLimit.conePointUniqueUpToIso (limit.isLimit zHatDiagram)

theorem zhat_to_local_product_injective :
    Function.Injective ZHat.toLocalProduct :=
  ZHat.toLocalProduct_injective

theorem zhat_of_int_injective :
    Function.Injective ZHat.ofInt :=
  ZHat.ofInt_injective

theorem zhat_proj_surjective (M : ℕ+) :
    Function.Surjective (ZHat.proj M) :=
  ZHat.proj_surjective M

/-- Re-export of the topological isomorphism `CantorBoundary ≅ limit prefixDiagram` in `TopCat`. -/
def cantorBoundaryProjectiveLimitIso :
    TopCat.of CantorBoundary ≅ limit prefixDiagram :=
  prefixBoundaryLimitIso

theorem cantor_boundary_limit_projection (n : ℕ) (x : CantorBoundary) (i : Fin n) :
    (limit.π prefixDiagram (Opposite.op n)).hom
        (cantorBoundaryProjectiveLimitIso.hom.hom x) i = x i :=
  prefixBoundaryLimitIso_hom_apply n x i

end ZHatAndCantorLimitSection

/-! ## 10. Sharp Colimit-vs-Limit and Cardinality Separation Theorems -/

section SeparationSection

theorem padic2_two_not_is_unit : ¬ IsUnit (2 : PadicInt 2) := by
  intro hunit
  have h2 : PadicInt.toZModPow 1 (2 : PadicInt 2) = 0 := by
    change PadicInt.toZModPow 1 ((2 : ℕ) : PadicInt 2) = 0
    rw [map_natCast]
    decide
  have hunit_zmod : IsUnit (PadicInt.toZModPow 1 (2 : PadicInt 2)) :=
    hunit.map (PadicInt.toZModPow 1)
  rw [h2] at hunit_zmod
  rcases isUnit_iff_exists_inv.mp hunit_zmod with ⟨b, hb⟩
  rw [zero_mul] at hb
  exact absurd hb (by decide)

theorem zhat_two_not_is_unit : ¬ IsUnit (2 : ZHat) := by
  intro hunit
  have h2 : ZHat.proj ⟨2, Nat.succ_pos 1⟩ (2 : ZHat) = 0 := by
    change ((2 : ℕ) : ZMod 2) = 0
    decide
  have hunit_zmod : IsUnit (ZHat.proj ⟨2, Nat.succ_pos 1⟩ (2 : ZHat)) :=
    hunit.map (ZHat.proj ⟨2, Nat.succ_pos 1⟩)
  rw [h2] at hunit_zmod
  rcases isUnit_iff_exists_inv.mp hunit_zmod with ⟨b, hb⟩
  rw [zero_mul] at hb
  exact absurd hb (by decide)

theorem int_cast_padic2_injective : Function.Injective (Int.cast : ℤ → PadicInt 2) :=
  Int.cast_injective

theorem no_ring_hom_dyadic_to_padic2 :
    IsEmpty (Localization.Away (2 : ℤ) →+* PadicInt 2) := by
  refine ⟨fun f => ?_⟩
  have hunit : IsUnit (f ((2 : ℕ) : Localization.Away (2 : ℤ))) := by
    simpa using dyadic_two_is_unit.map f
  have hf2 : f ((2 : ℕ) : Localization.Away (2 : ℤ)) = (2 : PadicInt 2) := by
    rw [map_natCast, Nat.cast_two]
  rw [hf2] at hunit
  exact padic2_two_not_is_unit hunit

theorem no_ring_hom_dyadic_to_zhat :
    IsEmpty (Localization.Away (2 : ℤ) →+* ZHat) := by
  refine ⟨fun f => ?_⟩
  have hunit : IsUnit (f ((2 : ℕ) : Localization.Away (2 : ℤ))) := by
    simpa using dyadic_two_is_unit.map f
  have hf2 : f ((2 : ℕ) : Localization.Away (2 : ℤ)) = (2 : ZHat) := by
    rw [map_natCast, Nat.cast_two]
  rw [hf2] at hunit
  exact zhat_two_not_is_unit hunit

theorem bit_word_fintype_card (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

theorem zmod_pow_two_fintype_card (n : ℕ) : Fintype.card (ZMod (2 ^ n)) = 2 ^ n := by
  simp

theorem bit_word_countable (n : ℕ) : Countable (Fin n → Bool) := inferInstance

theorem zmod_pow_two_countable (n : ℕ) : Countable (ZMod (2 ^ n)) := inferInstance

theorem real_uncountable : ¬ Countable ℝ := by
  intro h
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr h)

/-- Sharp cardinality separation between finite stages and the real continuum `ℝ`. -/
theorem finite_stage_vs_continuum_cardinality_separation (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n ∧
      Fintype.card (ZMod (2 ^ n)) = 2 ^ n ∧
      Countable (Fin n → Bool) ∧
      Countable (ZMod (2 ^ n)) ∧
      ¬ Countable ℝ :=
  ⟨bit_word_fintype_card n,
   zmod_pow_two_fintype_card n,
   bit_word_countable n,
   zmod_pow_two_countable n,
   real_uncountable⟩

/-- Sharp mathematical separation between filtered colimits and cofiltered projective limits. -/
theorem colimit_vs_limit_separation :
    IsUnit (2 : Localization.Away (2 : ℤ)) ∧
      ¬ IsUnit (2 : PadicInt 2) ∧
      ¬ IsUnit (2 : ZHat) ∧
      Function.Injective (Int.cast : ℤ → PadicInt 2) ∧
      Function.Injective ZHat.ofInt ∧
      (∀ z : Prufer2Colimit, ∃ N : ℕ, (2 ^ N) • z = 0) ∧
      IsEmpty (Localization.Away (2 : ℤ) →+* PadicInt 2) ∧
      IsEmpty (Localization.Away (2 : ℤ) →+* ZHat) :=
  ⟨dyadic_two_is_unit,
   padic2_two_not_is_unit,
   zhat_two_not_is_unit,
   int_cast_padic2_injective,
   zhat_of_int_injective,
   prufer2_colimit_torsion,
   no_ring_hom_dyadic_to_padic2,
   no_ring_hom_dyadic_to_zhat⟩

end SeparationSection

end InfoGeometry.PureMath.FilteredColimitProjectiveLimit

/-! ## Axiom Verification -/

section AxiomVerification

open InfoGeometry.PureMath.FilteredColimitProjectiveLimit

#print axioms radixDyadicColimitEquivLoc
#print axioms localizationAwayTwoPowEquivTwo
#print axioms dyadicColimitEquivLoc
#print axioms matrix_radix_stage_to_loc_compat
#print axioms prufer2_colimit_torsion
#print axioms divModColimitEquivRatModInt
#print axioms hecke_range_proj_absorb_of_dvd
#print axioms euler_factor_inv_prod_mul_denom_eq_one
#print axioms zHatUnitsEquivZHatUnits
#print axioms zHatUnitsColimitAut
#print axioms af_matrix_trans_injective
#print axioms af_matrix_stage_noncomm
#print axioms padic2RingEquivPrimePowerLimit
#print axioms padic2IsoLimit
#print axioms zHatIsoLimit
#print axioms cantorBoundaryProjectiveLimitIso
#print axioms finite_stage_vs_continuum_cardinality_separation
#print axioms colimit_vs_limit_separation

end AxiomVerification
