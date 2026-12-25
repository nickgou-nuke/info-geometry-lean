/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Tactic
import InfoGeometry.Algebra.BostConnesGalois
import InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit
import InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Canonical.PureMathColimitDualityBridge
import InfoGeometry.PureMath.DyadicColimitProfiniteLimit
import InfoGeometry.PureMath.FilteredColimitProjectiveLimit
import InfoGeometry.PureMath.OzakiLimitDuality
import InfoGeometry.PureMath.StonePontryaginDuality

set_option autoImplicit false

/-!
# Abelian / Cyclotomic Galois Theory, CRT Units, and Profinite Limits

This module formalizes Milestone M1 of the unified Galois-theory bridges in
`InfoGeometry.PureMath`:

1. **CRT Unit `MulEquiv` Factorization**:
   * `zmodUnitsChineseRemainder`: `(ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ` for coprime `m, n`.
   * `zmod_units_chinese_remainder_apply`: explicit projection formulas via `ZMod.castHom` and
     `ZMod.unitsMap`.
   * `zmodUnitsFinProdEquiv`: `(ZMod (∏ i, m i))ˣ ≃* ∀ i : Fin L, (ZMod (m i))ˣ` for finite
     pairwise-coprime families.

2. **Cyclotomic Galois Realizations & CRT Decomposition**:
   * `cyclotomicGalEquivZModUnits`: `Gal(CyclotomicField n ℚ / ℚ) ≃* (ZMod n)ˣ`.
   * `cyclotomicGalCRTMulEquiv`:
     `Gal(CyclotomicField (m * n) ℚ / ℚ) ≃* Gal(CyclotomicField m ℚ / ℚ) × Gal(CyclotomicField n ℚ / ℚ)`.
   * `cyclotomic_gal_crt_restrict_compat` & `cyclotomic_gal_comm`.

3. **Profinite Cyclotomic Galois Limit ↔ `ZHatUnits` & `ProfiniteCyclotomicUnitLimit`**:
   * `ProfiniteCyclotomicGaloisLimit` with constructive `1` inhabitant and `Group` instance.
   * `profiniteCyclotomicGaloisEquivZHatUnits : ProfiniteCyclotomicGaloisLimit ≃* ZHatUnits`.
   * `profiniteCarrierToZHatUnits : ProfiniteCyclotomicUnitLimit.Carrier →* ZHatUnits` (injective)
     and `zHatUnitsEquivCyclotomicUnitLimit : ZHatUnits ≃ ProfiniteCyclotomicUnitLimit.cyclotomicUnitLimit`
     with universal limit cone compatibility.

4. **Bost–Connes Action on `ℚ/ℤ`, Ozaki-II CRT Units & Exact Pontryagin Duality**:
   * `zHatUnitsRatModIntAut : ZHatUnits → AddAut RatModInt`,
     `zHatUnitsRatModIntAutHom : ZHatUnits →* Multiplicative (AddAut RatModInt)`,
     and pairing adjointness `zhat_units_rat_mod_int_aut_pairing_adjoint`.
   * `bost_connes_algebra_phase_galois_compat`: explicit bridge to `InfoGeometry.Algebra.BostConnesGalois`.
   * `bost_connes_galois_ozaki_pontryagin_bridge`: unifies `zHatUnitsRatModIntAut`,
     `zHatUnitsColimitAut`, Ozaki-II CRT units (`gb10Moduli15`), and exact Pontryagin dualities
     `dyadicModIntDualHomeoPadic2` and `ratModIntDualHomeoProfinite`.
-/

noncomputable section

namespace InfoGeometry.PureMath.GaloisCyclotomicCRTUnits

open scoped BigOperators
open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Algebra.BostConnesGalois
open InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Canonical.PureMathColimitDualityBridge
open InfoGeometry.PureMath.DyadicColimitProfiniteLimit
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.OzakiLimitDuality
open InfoGeometry.PureMath.StonePontryaginDuality

/-! ## 1. CRT Unit `MulEquiv` Factorization -/

section CRTUnitFactorization

/-- CRT unit group isomorphism `(ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ`
for coprime natural numbers `m, n`. -/
def zmodUnitsChineseRemainder {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

/-- Explicit projection formulas for `zmodUnitsChineseRemainder` via `ZMod.castHom`
and `ZMod.unitsMap`. -/
theorem zmod_units_chinese_remainder_apply {m n : ℕ} (h : m.Coprime n)
    (u : (ZMod (m * n))ˣ) :
    ((zmodUnitsChineseRemainder h u).1 : ZMod m) =
        ZMod.castHom (dvd_mul_right m n) (ZMod m) (u : ZMod (m * n)) ∧
      ((zmodUnitsChineseRemainder h u).2 : ZMod n) =
        ZMod.castHom (dvd_mul_left n m) (ZMod n) (u : ZMod (m * n)) ∧
      (zmodUnitsChineseRemainder h u).1 = ZMod.unitsMap (dvd_mul_right m n) u ∧
      (zmodUnitsChineseRemainder h u).2 = ZMod.unitsMap (dvd_mul_left n m) u := by
  have h1 : (zmodUnitsChineseRemainder h u).1 = ZMod.unitsMap (dvd_mul_right m n) u := by
    apply Units.ext
    change ((ZMod.chineseRemainder h) (u : ZMod (m * n))).1 =
      ZMod.castHom (dvd_mul_right m n) (ZMod m) (u : ZMod (m * n))
    have hfst : (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom =
        ZMod.castHom (dvd_mul_right m n) (ZMod m) := Subsingleton.elim _ _
    exact congrArg (fun f : ZMod (m * n) →+* ZMod m => f (u : ZMod (m * n))) hfst
  have h2 : (zmodUnitsChineseRemainder h u).2 = ZMod.unitsMap (dvd_mul_left n m) u := by
    apply Units.ext
    change ((ZMod.chineseRemainder h) (u : ZMod (m * n))).2 =
      ZMod.castHom (dvd_mul_left n m) (ZMod n) (u : ZMod (m * n))
    have hsnd : (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom =
        ZMod.castHom (dvd_mul_left n m) (ZMod n) := Subsingleton.elim _ _
    exact congrArg (fun f : ZMod (m * n) →+* ZMod n => f (u : ZMod (m * n))) hsnd
  refine ⟨?_, ?_, h1, h2⟩
  · exact (congrArg Units.val h1).trans rfl
  · exact (congrArg Units.val h2).trans rfl

/-- Finite-family CRT unit group isomorphism
`(ZMod (∏ i, m i))ˣ ≃* ∀ i : Fin L, (ZMod (m i))ˣ` for pairwise-coprime positive moduli. -/
def zmodUnitsFinProdEquiv {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    (ZMod (∏ i : Fin L, m i))ˣ ≃* ∀ i : Fin L, (ZMod (m i))ˣ :=
  (Units.mapEquiv (crtRingEquiv m hm_pos hcop).toMulEquiv).trans MulEquiv.piUnits

@[simp]
theorem zmod_units_fin_prod_equiv_apply {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (u : (ZMod (∏ i : Fin L, m i))ˣ) (i : Fin L) :
    zmodUnitsFinProdEquiv m hm_pos hcop u i =
      ZMod.unitsMap (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) u := by
  apply Units.ext
  change (crtRingEquiv m hm_pos hcop (u : ZMod (∏ j : Fin L, m j))) i =
    ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))
      (u : ZMod (∏ j : Fin L, m j))
  rfl

end CRTUnitFactorization

/-! ## 2. Cyclotomic Galois Realizations & CRT Decomposition -/

section CyclotomicGaloisCRT

/-- Galois group isomorphism `Gal(CyclotomicField n ℚ / ℚ) ≃* (ZMod n)ˣ`. -/
def cyclotomicGalEquivZModUnits (n : ℕ) [NeZero n] :
    Gal(CyclotomicField n ℚ / ℚ) ≃* (ZMod n)ˣ :=
  letI : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ)

/-- CRT decomposition of the cyclotomic Galois group for coprime moduli `m, n`:
`Gal(CyclotomicField (m * n) ℚ / ℚ) ≃* Gal(CyclotomicField m ℚ / ℚ) × Gal(CyclotomicField n ℚ / ℚ)`. -/
def cyclotomicGalCRTMulEquiv {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    Gal(CyclotomicField (m * n) ℚ / ℚ) ≃*
      Gal(CyclotomicField m ℚ / ℚ) × Gal(CyclotomicField n ℚ / ℚ) :=
  (cyclotomicGalEquivZModUnits (m * n)).trans
    ((zmodUnitsChineseRemainder h).trans
      ((cyclotomicGalEquivZModUnits m).symm.prodCongr (cyclotomicGalEquivZModUnits n).symm))

/-- Compatibility of `cyclotomicGalCRTMulEquiv` with `ZMod.unitsMap` on both CRT factors
and with Galois action on roots of unity. -/
theorem cyclotomic_gal_crt_restrict_compat {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (σ : Gal(CyclotomicField (m * n) ℚ / ℚ)) :
    cyclotomicGalEquivZModUnits m (cyclotomicGalCRTMulEquiv h σ).1 =
        ZMod.unitsMap (dvd_mul_right m n) (cyclotomicGalEquivZModUnits (m * n) σ) ∧
      cyclotomicGalEquivZModUnits n (cyclotomicGalCRTMulEquiv h σ).2 =
        ZMod.unitsMap (dvd_mul_left n m) (cyclotomicGalEquivZModUnits (m * n) σ) ∧
      (∀ x : CyclotomicField (m * n) ℚ, x ^ (m * n) = 1 →
        σ x = x ^ (cyclotomicGalEquivZModUnits (m * n) σ).val.val) ∧
      (∀ y : CyclotomicField m ℚ, y ^ m = 1 →
        (cyclotomicGalCRTMulEquiv h σ).1 y =
          y ^ (ZMod.unitsMap (dvd_mul_right m n) (cyclotomicGalEquivZModUnits (m * n) σ)).val.val) ∧
      (∀ z : CyclotomicField n ℚ, z ^ n = 1 →
        (cyclotomicGalCRTMulEquiv h σ).2 z =
          z ^ (ZMod.unitsMap (dvd_mul_left n m)
            (cyclotomicGalEquivZModUnits (m * n) σ)).val.val) := by
  have hm : cyclotomicGalEquivZModUnits m (cyclotomicGalCRTMulEquiv h σ).1 =
      ZMod.unitsMap (dvd_mul_right m n) (cyclotomicGalEquivZModUnits (m * n) σ) := by
    change cyclotomicGalEquivZModUnits m
        ((cyclotomicGalEquivZModUnits m).symm
          (zmodUnitsChineseRemainder h (cyclotomicGalEquivZModUnits (m * n) σ)).1) = _
    rw [MulEquiv.apply_symm_apply]
    exact (zmod_units_chinese_remainder_apply h (cyclotomicGalEquivZModUnits (m * n) σ)).2.2.1
  have hn : cyclotomicGalEquivZModUnits n (cyclotomicGalCRTMulEquiv h σ).2 =
      ZMod.unitsMap (dvd_mul_left n m) (cyclotomicGalEquivZModUnits (m * n) σ) := by
    change cyclotomicGalEquivZModUnits n
        ((cyclotomicGalEquivZModUnits n).symm
          (zmodUnitsChineseRemainder h (cyclotomicGalEquivZModUnits (m * n) σ)).2) = _
    rw [MulEquiv.apply_symm_apply]
    exact (zmod_units_chinese_remainder_apply h (cyclotomicGalEquivZModUnits (m * n) σ)).2.2.2
  let _ : IsCyclotomicExtension {m * n} ℚ (CyclotomicField (m * n) ℚ) :=
    CyclotomicField.isCyclotomicExtension (m * n) ℚ
  let _ : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  let _ : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  refine ⟨hm, hn, ?_, ?_, ?_⟩
  · intro x hx
    exact IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq (m * n)
      (CyclotomicField (m * n) ℚ) σ hx
  · intro y hy
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m (CyclotomicField m ℚ)
      (cyclotomicGalCRTMulEquiv h σ).1 hy]
    change y ^ (cyclotomicGalEquivZModUnits m (cyclotomicGalCRTMulEquiv h σ).1).val.val = _
    rw [hm]
  · intro z hz
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq n (CyclotomicField n ℚ)
      (cyclotomicGalCRTMulEquiv h σ).2 hz]
    change z ^ (cyclotomicGalEquivZModUnits n (cyclotomicGalCRTMulEquiv h σ).2).val.val = _
    rw [hn]

/-- Every cyclotomic Galois group `Gal(CyclotomicField n ℚ / ℚ)` is abelian. -/
theorem cyclotomic_gal_comm (n : ℕ) [NeZero n] (σ τ : Gal(CyclotomicField n ℚ / ℚ)) :
    σ * τ = τ * σ := by
  apply (cyclotomicGalEquivZModUnits n).injective
  rw [map_mul, map_mul, mul_comm]

end CyclotomicGaloisCRT

/-! ## 3. Profinite Cyclotomic Galois Limit ↔ `ZHatUnits` & `ProfiniteCyclotomicUnitLimit` -/

section ProfiniteCyclotomicLimit

local instance (n : ℕ+) : NeZero (n : ℕ) := ⟨n.pos.ne'⟩

/-- Profinite projective limit `varprojlim_{n ∈ ℕ+} Gal(ℚ(ζ_n)/ℚ)` of compatible
cyclotomic Galois automorphisms under `ZMod.unitsMap` restriction. -/
@[ext]
structure ProfiniteCyclotomicGaloisLimit where
  val : ∀ n : ℕ+, Gal(CyclotomicField (n : ℕ) ℚ / ℚ)
  compat : ∀ {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)),
    ZMod.unitsMap h (cyclotomicGalEquivZModUnits (n : ℕ) (val n)) =
      cyclotomicGalEquivZModUnits (m : ℕ) (val m)

instance : Group ProfiniteCyclotomicGaloisLimit where
  mul g₁ g₂ :=
    { val := fun n => g₁.val n * g₂.val n
      compat := fun h => by
        rw [map_mul, map_mul, map_mul, g₁.compat h, g₂.compat h] }
  one :=
    { val := fun _ => 1
      compat := fun _ => by simp }
  inv g :=
    { val := fun n => (g.val n)⁻¹
      compat := fun h => by
        rw [map_inv, map_inv, map_inv, g.compat h] }
  mul_assoc a b c := by ext1; funext n; exact mul_assoc _ _ _
  one_mul a := by ext1; funext n; exact one_mul _
  mul_one a := by ext1; funext n; exact mul_one _
  inv_mul_cancel a := by ext1; funext n; exact inv_mul_cancel _

instance : Inhabited ProfiniteCyclotomicGaloisLimit := ⟨1⟩

/-- Constructive identity inhabitant of `ProfiniteCyclotomicGaloisLimit` (Trap T17 witness). -/
def profiniteCyclotomicGaloisOne : ProfiniteCyclotomicGaloisLimit := 1

/-- Group isomorphism identifying `ProfiniteCyclotomicGaloisLimit` with `ZHatUnits`. -/
def profiniteCyclotomicGaloisEquivZHatUnits :
    ProfiniteCyclotomicGaloisLimit ≃* ZHatUnits where
  toFun g :=
    { val := fun n => cyclotomicGalEquivZModUnits (n : ℕ) (g.val n)
      compat := fun h => g.compat h }
  invFun u :=
    { val := fun n => (cyclotomicGalEquivZModUnits (n : ℕ)).symm (u.val n)
      compat := fun h => by
        rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
        exact u.compat h }
  left_inv g := by
    ext1
    funext n
    exact (cyclotomicGalEquivZModUnits (n : ℕ)).symm_apply_apply (g.val n)
  right_inv u := by
    apply ZHatUnits.ext
    funext n
    exact (cyclotomicGalEquivZModUnits (n : ℕ)).apply_symm_apply (u.val n)
  map_mul' g₁ g₂ := by
    apply ZHatUnits.ext
    funext n
    exact map_mul (cyclotomicGalEquivZModUnits (n : ℕ)) (g₁.val n) (g₂.val n)

/-- Restriction homomorphism `ProfiniteCyclotomicUnitLimit.Carrier →* ZHatUnits`,
aligned with `PureMathColimitDualityBridge.profiniteCarrierToZHatUnits`. -/
def profiniteCarrierToZHatUnits :
    InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit.Carrier →* ZHatUnits :=
  InfoGeometry.Canonical.PureMathColimitDualityBridge.profiniteCarrierToZHatUnits

/-- Injectivity of `profiniteCarrierToZHatUnits`: the stage-`3` coordinate already
separates `±1` at stage `0` (`(ZMod 0)ˣ = ℤˣ`). -/
theorem profinite_carrier_to_zhat_units_injective :
    Function.Injective profiniteCarrierToZHatUnits := by
  intro x y hxy
  apply InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit.carrier_ext
  intro n
  cases n with
  | zero =>
      change x.1 0 = y.1 0
      have h3 : x.1 3 = y.1 3 := congrArg (fun u : ZHatUnits => u.val 3) hxy
      have hx3 : ZMod.unitsMap (dvd_zero 3) (x.1 0) = x.1 3 := x.2 (dvd_zero 3)
      have hy3 : ZMod.unitsMap (dvd_zero 3) (y.1 0) = y.1 3 := y.2 (dvd_zero 3)
      have hmap : ZMod.unitsMap (dvd_zero 3) (x.1 0) = ZMod.unitsMap (dvd_zero 3) (y.1 0) :=
        hx3.trans (h3.trans hy3.symm)
      rcases Int.units_eq_one_or (x.1 0) with hx | hx <;>
        rcases Int.units_eq_one_or (y.1 0) with hy | hy
      · exact hx.trans hy.symm
      · exfalso
        rw [hx, hy] at hmap
        have hval : (1 : ZMod 3) = (-1 : ZMod 3) := congrArg Units.val hmap
        exact absurd hval (by decide)
      · exfalso
        rw [hx, hy] at hmap
        have hval : (-1 : ZMod 3) = (1 : ZMod 3) := congrArg Units.val hmap
        exact absurd hval (by decide)
      · exact hx.trans hy.symm
  | succ k =>
      exact congrArg (fun u : ZHatUnits => u.val ⟨k + 1, Nat.succ_pos k⟩) hxy

/-- Categorical cone with point `ZHatUnits` over `ProfiniteCyclotomicUnitLimit.cyclotomicUnitDiagram`. -/
def zHatUnitsUnitCone : Cone cyclotomicUnitDiagram where
  pt := ZHatUnits
  π :=
    { app := fun i => TypeCat.ofHom fun u => u.val i.unop.value
      naturality := fun {X Y} f => by
        ext u
        exact (u.compat (CategoryTheory.leOfHom f.unop)).symm }

/-- Universal `IsLimit` proof for `zHatUnitsUnitCone`. -/
def zHatUnitsUnitConeIsLimit : IsLimit zHatUnitsUnitCone where
  lift s := TypeCat.ofHom fun x =>
    { val := fun N => (s.π.app (Opposite.op ⟨N⟩)) x
      compat := fun {M N} h => by
        have hnat := s.π.naturality
          (Quiver.Hom.op (CategoryTheory.homOfLE
            ((divisibilityIndex_le_iff (n := ⟨M⟩) (m := ⟨N⟩)).mpr h)))
        have hx := congrArg (fun φ : s.pt ⟶ cyclotomicUnitDiagram.obj (Opposite.op ⟨M⟩) => φ x) hnat
        exact hx.symm }
  fac s j := by
    ext x
    rfl
  uniq s m hm := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ZHatUnits.ext
    funext N
    have hN := congrArg (fun φ : s.pt ⟶ cyclotomicUnitDiagram.obj (Opposite.op ⟨N⟩) => φ x)
      (hm (Opposite.op ⟨N⟩))
    exact hN

/-- Categorical isomorphism identifying `ZHatUnits` with `ProfiniteCyclotomicUnitLimit.cyclotomicUnitLimit`. -/
def zHatUnitsIsoCyclotomicUnitLimit :
    (ZHatUnits : Type) ≅ cyclotomicUnitLimit :=
  zHatUnitsUnitConeIsLimit.conePointUniqueUpToIso cyclotomicUnitLimitCone_isLimit

/-- Explicit equivalence `ZHatUnits ≃ ProfiniteCyclotomicUnitLimit.cyclotomicUnitLimit`. -/
def zHatUnitsEquivCyclotomicUnitLimit : ZHatUnits ≃ cyclotomicUnitLimit :=
  zHatUnitsIsoCyclotomicUnitLimit.toEquiv

/-- Limit-cone projection compatibility for `zHatUnitsEquivCyclotomicUnitLimit`. -/
theorem zhat_units_equiv_cyclotomic_unit_limit_proj (i : DivisibilityIndex) (u : ZHatUnits) :
    (limit.π cyclotomicUnitDiagram (Opposite.op i)) (zHatUnitsEquivCyclotomicUnitLimit u) =
      u.val i.value := by
  have hfac := zHatUnitsUnitConeIsLimit.conePointUniqueUpToIso_hom_comp
    cyclotomicUnitLimitCone_isLimit (Opposite.op i)
  have hu := congrArg
    (fun φ : zHatUnitsUnitCone.pt ⟶ cyclotomicUnitDiagram.obj (Opposite.op i) => φ u) hfac
  exact hu

end ProfiniteCyclotomicLimit

/-! ## 4. Bost–Connes Action on `ℚ/ℤ`, Ozaki-II CRT Units & Exact Pontryagin Duality -/

section BostConnesOzakiPontryagin

open scoped InfoGeometry.PureMath.OzakiLimitDuality.DiscreteQuotientTopology

/-- Additive endomorphism of `DivModColimit` induced by `u : ZHatUnits`. -/
private def zHatUnitsDivModHom (u : ZHatUnits) : DivModColimit →+ DivModColimit :=
  AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h) DivModColimit
    (fun N => (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N).comp
      (zModUnitAddAut (u.val N.val)).toAddMonoidHom)
    (fun N M h x => by
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [← zmod_unit_add_aut_compat h u x]
      exact AddCommGroup.DirectLimit.of_f (G := divModSys) (f := fun _ _ h => divModTrans h)
        (i := N) (j := M) h (zModUnitAddAut (u.val N.val) x))

/-- Additive automorphism of `DivModColimit` induced by `u : ZHatUnits`. -/
def zHatUnitsDivModAut (u : ZHatUnits) : AddAut DivModColimit where
  toFun := zHatUnitsDivModHom u
  invFun := zHatUnitsDivModHom u⁻¹
  left_inv z := by
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih N x =>
        dsimp only [zHatUnitsDivModHom]
        rw [AddCommGroup.DirectLimit.lift_of]
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        rw [AddCommGroup.DirectLimit.lift_of]
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        congr 1
        change zModUnitAddAut ((u.val N.val)⁻¹) (zModUnitAddAut (u.val N.val) x) = x
        exact (zModUnitAddAut (u.val N.val)).left_inv x
  right_inv z := by
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih N x =>
        dsimp only [zHatUnitsDivModHom]
        rw [AddCommGroup.DirectLimit.lift_of]
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        rw [AddCommGroup.DirectLimit.lift_of]
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        congr 1
        change zModUnitAddAut (u.val N.val) (zModUnitAddAut ((u.val N.val)⁻¹) x) = x
        exact (zModUnitAddAut (u.val N.val)).right_inv x
  map_add' := (zHatUnitsDivModHom u).map_add

@[simp]
theorem zhat_units_div_mod_aut_of (u : ZHatUnits) (N : DivIndex) (x : ZMod (N.val : ℕ)) :
    zHatUnitsDivModAut u (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x) =
      AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N
        (zModUnitAddAut (u.val N.val) x) := by
  change zHatUnitsDivModHom u
    (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x) = _
  unfold zHatUnitsDivModHom
  exact AddCommGroup.DirectLimit.lift_of (G := divModSys) (f := fun _ _ h => divModTrans h)
    DivModColimit _ _ N x

/-- Additive automorphism of `RatModInt` (`ℚ / ℤ`) induced by `u : ZHatUnits` via
lifting `zModUnitAddAut` across `divModColimitEquivRatModInt`. -/
def zHatUnitsRatModIntAut (u : ZHatUnits) : AddAut RatModInt :=
  (divModColimitEquivRatModInt.symm.trans (zHatUnitsDivModAut u)).trans
    divModColimitEquivRatModInt

theorem zhat_units_rat_mod_int_aut_one : zHatUnitsRatModIntAut 1 = 0 := by
  ext q
  obtain ⟨z, rfl⟩ := divModColimitEquivRatModInt.surjective q
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih N x =>
      simp only [zHatUnitsRatModIntAut, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
        zhat_units_div_mod_aut_of, AddAut.zero_apply]
      have h1 : zModUnitAddAut ((1 : ZHatUnits).val N.val) x = x := by
        change ((1 : (ZMod (N.val : ℕ))ˣ) : ZMod (N.val : ℕ)) * x = x
        simp
      rw [h1]

theorem zhat_units_rat_mod_int_aut_mul (u v : ZHatUnits) :
    zHatUnitsRatModIntAut (u * v) = zHatUnitsRatModIntAut u + zHatUnitsRatModIntAut v := by
  ext q
  obtain ⟨z, rfl⟩ := divModColimitEquivRatModInt.surjective q
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih N x =>
      simp only [zHatUnitsRatModIntAut, AddAut.add_apply, AddEquiv.trans_apply,
        AddEquiv.symm_apply_apply, zhat_units_div_mod_aut_of]
      congr 2
      change ((u.val N.val * v.val N.val : (ZMod (N.val : ℕ))ˣ) : ZMod (N.val : ℕ)) * x =
        (u.val N.val : ZMod (N.val : ℕ)) * ((v.val N.val : ZMod (N.val : ℕ)) * x)
      rw [Units.val_mul, mul_assoc]

/-- Group homomorphism `ZHatUnits →* Multiplicative (AddAut RatModInt)`. -/
def zHatUnitsRatModIntAutHom : ZHatUnits →* Multiplicative (AddAut RatModInt) where
  toFun u := Multiplicative.ofAdd (zHatUnitsRatModIntAut u)
  map_one' := by
    apply Multiplicative.toAdd.injective
    exact zhat_units_rat_mod_int_aut_one
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    exact zhat_units_rat_mod_int_aut_mul u v

/-- Group homomorphism `ZHatUnits →* MulAut (Multiplicative RatModInt)`. -/
def zHatUnitsMultRatModIntAut : ZHatUnits →* MulAut (Multiplicative RatModInt) :=
  (MulAutMultiplicative RatModInt).symm.toMonoidHom.comp zHatUnitsRatModIntAutHom

/-- Adjointness of `zHatUnitsRatModIntAut` with respect to the Pontryagin pairing
`ratModIntZHatPairing : (ℚ / ℤ) → ZHat → Circle`. -/
theorem zhat_units_rat_mod_int_aut_pairing_adjoint (u : ZHatUnits) (q : RatModInt) (z : ZHat) :
    ratModIntZHatPairing (zHatUnitsRatModIntAut u q) z =
      ratModIntZHatPairing q ((zHatUnitsEquivZHatUnits u : ZHat) * z) := by
  obtain ⟨d, rfl⟩ := divModColimitEquivRatModInt.surjective q
  induction d using AddCommGroup.DirectLimit.induction_on with
  | ih N x =>
      have hact :
          zHatUnitsRatModIntAut u
              (divModColimitEquivRatModInt
                (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x)) =
            divModColimitEquivRatModInt
              (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N
                (zModUnitAddAut (u.val N.val) x)) := by
        simp only [zHatUnitsRatModIntAut, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
          zhat_units_div_mod_aut_of]
      rw [hact, rat_mod_int_zhat_pairing_div_mod_colimit_of,
        rat_mod_int_zhat_pairing_div_mod_colimit_of]
      let _ : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
      have hproj : ZHat.proj N.val ((zHatUnitsEquivZHatUnits u : ZHat) * z) =
          (u.val N.val : ZMod (N.val : ℕ)) * ZHat.proj N.val z := by
        rw [map_mul]
        rfl
      rw [hproj]
      change ZMod.toCircle (((u.val N.val : ZMod (N.val : ℕ)) * x) * ZHat.proj N.val z) =
        ZMod.toCircle (x * ((u.val N.val : ZMod (N.val : ℕ)) * ZHat.proj N.val z))
      ring_nf

private lemma ratModInt_mk_eq_divModColimit_of (r : ℚ) :
    let N : DivIndex := ⟨⟨r.den, r.pos⟩⟩
    divModColimitEquivRatModInt
        (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N
          (r.num : ZMod (N.val : ℕ))) =
      QuotientAddGroup.mk r := by
  intro N
  let x : ZMod (N.val : ℕ) := (r.num : ZMod (N.val : ℕ))
  change divModColimitToRatModInt
    (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x) = _
  rw [div_mod_colimit_to_rat_mod_int_of, QuotientAddGroup.eq]
  have hcast : ((x.val : ℤ) : ZMod (N.val : ℕ)) = (r.num : ZMod (N.val : ℕ)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd : (N.val : ℤ) ∣ (x.val : ℤ) - r.num :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (N.val : ℕ)).mp
      (by rw [Int.cast_sub, hcast, sub_self])
  rcases hdvd with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
  have hk_rat : (x.val : ℚ) - (r.num : ℚ) = (r.den : ℚ) * (k : ℚ) := by
    simpa [N] using
      (show (x.val : ℚ) - (r.num : ℚ) = (N.val : ℚ) * (k : ℚ) by exact_mod_cast hk)
  have hq_eq : ((-k : ℤ) : ℚ) = -((x.val : ℚ) / (r.den : ℚ)) + (r.num : ℚ) / (r.den : ℚ) := by
    rw [← neg_div, ← add_div, eq_div_iff hden_ne]
    push_cast
    linarith [hk_rat]
  change ((-k : ℤ) : ℚ) = -((x.val : ℚ) / (r.den : ℚ)) + r
  simpa [Rat.num_div_den r] using hq_eq

/-- Bridge connecting `InfoGeometry.Algebra.BostConnesGalois` (`cyclotomicPhase`,
`galoisAction`, `semigroupEndo`, `galois_semigroup_equivariance`) with
`ratModIntZHatPairing` and `zHatUnitsRatModIntAut`. -/
theorem bost_connes_algebra_phase_galois_compat (g : ℤ) (r : ℚ) (n : ℕ) :
    cyclotomicPhase (galoisAction g r) =
        (ratModIntZHatPairing (QuotientAddGroup.mk r) (ZHat.ofInt g) : ℂ) ∧
      galoisAction g (semigroupEndo n r) =
        semigroupEndo n (galoisAction g r) ∧
      (∀ u : ZHatUnits,
        (g : ZMod r.den) = (u.val ⟨r.den, r.pos⟩).val →
        zHatUnitsRatModIntAut u (QuotientAddGroup.mk r) =
          QuotientAddGroup.mk (galoisAction g r)) := by
  refine ⟨?_, galois_semigroup_equivariance g n r, ?_⟩
  · let N : ℕ+ := ⟨r.den, r.pos⟩
    have : NeZero r.den := ⟨r.pos.ne'⟩
    have hg_mod : ((ZHat.proj N (ZHat.ofInt g)).val : ℤ) ≡ g [ZMOD (r.den : ℤ)] := by
      rw [ZHat.proj_ofInt]
      refine (ZMod.intCast_eq_intCast_iff _ g r.den).mp ?_
      rw [Int.cast_natCast]
      change (((g : ZMod r.den).val : ℕ) : ZMod r.den) = (g : ZMod r.den)
      exact ZMod.natCast_zmod_val _
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hg_mod.symm
    have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hk_real : ((ZHat.proj N (ZHat.ofInt g)).val : ℝ) = (g : ℝ) + (r.den : ℝ) * (k : ℝ) := by
      have hk' := congrArg (Int.cast (R := ℝ)) hk
      push_cast at hk'
      linarith
    have hr_c : (r : ℂ) = (r.num : ℂ) / (r.den : ℂ) := by
      have hr_q : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      exact_mod_cast hr_q
    rw [rat_mod_int_zhat_pairing_mk]
    unfold cyclotomicPhase galoisAction ratZHatPairingRaw
    rw [Circle.coe_exp]
    have hk_c : ((ZHat.proj N (ZHat.ofInt g)).val : ℂ) = (g : ℂ) + (r.den : ℂ) * (k : ℂ) := by
      exact_mod_cast hk_real
    have harg : (2 : ℂ) * Real.pi * Complex.I * (((((g : ℚ) * r : ℚ) : ℝ) : ℂ)) =
        (2 * Real.pi * ((r.num * (ZHat.proj N (ZHat.ofInt g)).val : ℝ) / r.den) : ℝ) *
          Complex.I + ((-r.num * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      rw [hr_c, hk_c]
      have hden_c : (r.den : ℂ) ≠ 0 := by exact_mod_cast hden_ne
      field_simp [hden_c]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro u hgu
    let N : DivIndex := ⟨⟨r.den, r.pos⟩⟩
    rw [← ratModInt_mk_eq_divModColimit_of r]
    simp only [zHatUnitsRatModIntAut, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
      zhat_units_div_mod_aut_of]
    change divModColimitToRatModInt
      (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N
        (zModUnitAddAut (u.val N.val) (r.num : ZMod (N.val : ℕ)))) = _
    rw [div_mod_colimit_to_rat_mod_int_of, QuotientAddGroup.eq]
    have hprod_zmod :
        (((zModUnitAddAut (u.val N.val) (r.num : ZMod (N.val : ℕ))).val : ℤ) :
            ZMod (N.val : ℕ)) =
          ((g * r.num : ℤ) : ZMod (N.val : ℕ)) := by
      have hnat :
          (((zModUnitAddAut (u.val N.val) (r.num : ZMod (N.val : ℕ))).val : ℕ) :
              ZMod (N.val : ℕ)) =
            zModUnitAddAut (u.val N.val) (r.num : ZMod (N.val : ℕ)) :=
        ZMod.natCast_zmod_val _
      rw [Int.cast_natCast, hnat]
      change (u.val N.val : ZMod (N.val : ℕ)) * (r.num : ZMod (N.val : ℕ)) =
        ((g * r.num : ℤ) : ZMod (N.val : ℕ))
      have hgu' : (u.val N.val).val = (g : ZMod (N.val : ℕ)) := hgu.symm
      rw [hgu', Int.cast_mul]
    have hdvd : (N.val : ℤ) ∣
        ((zModUnitAddAut (u.val N.val) (r.num : ZMod (N.val : ℕ))).val : ℤ) - g * r.num :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (N.val : ℕ)).mp (by
        rw [Int.cast_sub, hprod_zmod, sub_self])
    rcases hdvd with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hk_rat :
        ((zModUnitAddAut (u.val N.val) (r.num : ZMod (N.val : ℕ))).val : ℚ) -
          (g : ℚ) * (r.num : ℚ) = (r.den : ℚ) * (k : ℚ) := by
      have hk' := congrArg (Int.cast (R := ℚ)) hk
      push_cast at hk'
      exact hk'
    change ((-k : ℤ) : ℚ) =
      -(((zModUnitAddAut (u.val N.val) (r.num : ZMod (N.val : ℕ))).val : ℚ) / (r.den : ℚ)) +
        galoisAction g r
    have hr_q : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    have hgal : galoisAction g r = (g : ℚ) * (r.num : ℚ) / (r.den : ℚ) := by
      unfold galoisAction
      conv_lhs => rw [hr_q]
      ring
    rw [hgal, Int.cast_neg]
    field_simp [hden_ne]
    linarith [hk_rat]

/-- Ozaki-II 15-modulus CRT unit factorization over `gb10Moduli15`:
`(ZMod gb10Moduli15.prod)ˣ ≃* ∀ i : Fin 15, (ZMod (gb10Moduli15[i]))ˣ`. -/
def gb10Moduli15UnitsCRTEquiv :
    (ZMod (∏ i : Fin gb10Moduli15.length, listModuli gb10Moduli15 i))ˣ ≃*
      ∀ i : Fin gb10Moduli15.length, (ZMod (listModuli gb10Moduli15 i))ˣ :=
  zmodUnitsFinProdEquiv (listModuli gb10Moduli15)
    (listModuli_pos gb10Moduli15_pos)
    (listModuli_pairwise_coprime gb10Moduli15_pairwise_coprime)

/-- Unified Bost–Connes Galois, Ozaki-II CRT unit, and exact Pontryagin duality bridge. -/
theorem bost_connes_galois_ozaki_pontryagin_bridge
    (u : ZHatUnits) (N : DivIndex) (x : ZMod (N.val : ℕ)) (q : RatModInt) (z : ZHat)
    (g : ℤ) (r : ℚ) (C : ℤ) (hC : |C| ≤ 2 ^ 113)
    (v : (ZMod (∏ i : Fin gb10Moduli15.length, listModuli gb10Moduli15 i))ˣ)
    (i : Fin gb10Moduli15.length) :
    (ratModIntZHatPairing (zHatUnitsRatModIntAut u q) z =
        ratModIntZHatPairing q ((zHatUnitsEquivZHatUnits u : ZHat) * z) ∧
      zHatUnitsColimitAut ℂ u
          ((colimit.ι (groupAlgDivDiagram ℂ) N) (AddMonoidAlgebra.single x 1)) =
        (colimit.ι (groupAlgDivDiagram ℂ) N)
          (AddMonoidAlgebra.single (zModUnitAddAut (u.val N.val) x) 1) ∧
      cyclotomicPhase (galoisAction g r) =
        (ratModIntZHatPairing (QuotientAddGroup.mk r) (ZHat.ofInt g) : ℂ)) ∧
    (gb10Moduli15UnitsCRTEquiv v i =
        ZMod.unitsMap (Finset.dvd_prod_of_mem (listModuli gb10Moduli15) (Finset.mem_univ i)) v ∧
      symmetricCenter gb10Moduli15.prod
        (garnerReconstruct gb10Moduli15 (gb10Moduli15.map fun m => C % (m : ℤ))) = C) ∧
    (Nonempty (PontryaginDual (Multiplicative DyadicModInt) ≃ₜ PadicInt 2) ∧
      Nonempty (PontryaginDual (Multiplicative RatModInt) ≃ₜ ProfiniteIntegers)) := by
  have hcol :
      zHatUnitsColimitAut ℂ u
          ((colimit.ι (groupAlgDivDiagram ℂ) N) (AddMonoidAlgebra.single x 1)) =
        (colimit.ι (groupAlgDivDiagram ℂ) N)
          (AddMonoidAlgebra.single (zModUnitAddAut (u.val N.val) x) 1) := by
    change (zHatUnitColimitIso ℂ u).hom
        ((colimit.ι (groupAlgDivDiagram ℂ) N) (AddMonoidAlgebra.single x 1)) = _
    have hfac := CategoryTheory.Limits.HasColimit.ι_isoOfNatIso_hom (zHatUnitDiagramIso ℂ u) N
    have hpt := ConcreteCategory.congr_hom hfac (AddMonoidAlgebra.single x 1)
    have hpt' :
        (zHatUnitColimitIso ℂ u).hom
            ((colimit.ι (groupAlgDivDiagram ℂ) N) (AddMonoidAlgebra.single x 1)) =
          (colimit.ι (groupAlgDivDiagram ℂ) N)
            ((zHatUnitStageAlgEquiv ℂ u N) (AddMonoidAlgebra.single x 1)) :=
      hpt
    refine hpt'.trans ?_
    exact congrArg (colimit.ι (groupAlgDivDiagram ℂ) N)
      (by simp [zHatUnitStageAlgEquiv]; rfl)
  exact ⟨⟨zhat_units_rat_mod_int_aut_pairing_adjoint u q z, hcol,
      (bost_connes_algebra_phase_galois_compat g r 1).1⟩,
    ⟨zmod_units_fin_prod_equiv_apply _ _ _ v i, gb10Moduli15_exact_fmd_recovery C hC⟩,
    ⟨⟨dyadicModIntDualHomeoPadic2⟩, ⟨ratModIntDualHomeoProfinite⟩⟩⟩

end BostConnesOzakiPontryagin

end InfoGeometry.PureMath.GaloisCyclotomicCRTUnits

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zmodUnitsChineseRemainder
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zmod_units_chinese_remainder_apply
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zmodUnitsFinProdEquiv
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.cyclotomicGalEquivZModUnits
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.cyclotomicGalCRTMulEquiv
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.cyclotomic_gal_crt_restrict_compat
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.cyclotomic_gal_comm
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.profiniteCyclotomicGaloisEquivZHatUnits
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.profiniteCarrierToZHatUnits
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.profinite_carrier_to_zhat_units_injective
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zHatUnitsEquivCyclotomicUnitLimit
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zhat_units_equiv_cyclotomic_unit_limit_proj
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zHatUnitsRatModIntAut
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zHatUnitsRatModIntAutHom
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zHatUnitsMultRatModIntAut
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.zhat_units_rat_mod_int_aut_pairing_adjoint
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.bost_connes_algebra_phase_galois_compat
#print axioms InfoGeometry.PureMath.GaloisCyclotomicCRTUnits.bost_connes_galois_ozaki_pontryagin_bridge
