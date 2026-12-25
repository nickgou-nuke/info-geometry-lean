/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.DyadicColimitProfiniteLimit
import InfoGeometry.PureMath.FilteredColimitProjectiveLimit
import InfoGeometry.PureMath.GolayLeechNarain
import InfoGeometry.PureMath.NarainBitwordLattice
import InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
import InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Pontryagin Limit Duality and Construction A Descent

Pure-mathematics formalization connecting the dyadic inductive colimit (`ℤ[1/2]`, `ℤ[1/2]/ℤ`,
`ℚ/ℤ`) and cofiltered projective limits (`ℤ₂`, `ℤ̂`) via Pontryagin duality, lattice
colimit embeddings, and Construction A / Construction B modular descent:

1. **Two-Adic Sequence & `ℤ[1/2]/ℤ` Identification:**
   * `TwoAdicSequence` (`PrimePowerLimit 2`), `twoAdicSequenceEquivPadic2 : TwoAdicSequence ≃+* PadicInt 2`,
     and `profiniteToTwoAdic : ProfiniteIntegers →+* TwoAdicSequence`.
   * `DyadicModInt := dyadicRationals ⧸ (Int.castAddHom dyadicRationals).range` and
     `prufer2ColimitEquivDyadicModInt : Prufer2Colimit ≃+ DyadicModInt`.

2. **Pontryagin Limit Duality:**
   * Scoped discrete topologies on `Prufer2Colimit`, `DyadicModInt`, `DivModColimit`, `RatModInt`.
   * `prufer2DualEquivPadic2` and `dyadicModIntDualEquivPadic2`, plus homeomorphism
     `dyadicModIntDualHomeoPadic2 : PontryaginDual (Multiplicative DyadicModInt) ≃ₜ PadicInt 2`
     realizing `Hom(ℤ[1/2]/ℤ, S¹) ≅ ℤ₂`.
   * `ratModIntDualEquivProfinite` and homeomorphism
     `ratModIntDualHomeoProfinite : PontryaginDual (Multiplicative RatModInt) ≃ₜ ProfiniteIntegers`
     realizing `Hom(ℚ/ℤ, S¹) ≅ ℤ̂`.

3. **Split Lattice Colimit Embedding:**
   * Injective embedding `narainColimitEmbedding` into `(Fin d → dyadicRationals) × (Fin d → dyadicRationals)`
     preserving the Witt quadratic form `wittQuad` and intertwining `SplitOrthogonalZ d` and
     `embedZToDyadic d 1`.

4. **Construction A & Construction B Inverse-Limit Descent:**
   * `isConstructionALattice`, `isConstructionAProfinite`, `isConstructionATwoAdic`,
     `construction_a_descends_to_inverse_limit`, `construction_a_descends_even_stage`,
     `golay_construction_a_norm_and_descent`, and `leech_construction_b_descends_mod_sixteen`.

Naming mapping to `ORIGINAL_REQUEST.md` (R3):
* `construction_a_descends_to_inverse_limit` ↔ R3 `constructionA_descends_to_inverse_limit`
  (`snake_case` theorem convention)
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.OzakiLimitDuality

open scoped BigOperators
open Complex Matrix Real
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.PureMath.DyadicColimitProfiniteLimit
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.GolayLeechNarain
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.PureMath.NarainBitwordLattice
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
open InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge

/-! ## 1. `TwoAdicSequence` and `ℤ[1/2] / ℤ` Identification -/

section TwoAdicAndDyadicModInt

/-- Compatible sequence `varprojlim_r ℤ / 2^r ℤ`. -/
abbrev TwoAdicSequence : Type := PrimePowerLimit 2

/-- Ring isomorphism identifying `TwoAdicSequence` with `PadicInt 2`. -/
def twoAdicSequenceEquivPadic2 : TwoAdicSequence ≃+* PadicInt 2 :=
  padic2RingEquivPrimePowerLimit.symm

@[simp]
theorem two_adic_sequence_equiv_symm_proj (p : PadicInt 2) (r : ℕ) :
    PrimePowerLimit.proj 2 r (twoAdicSequenceEquivPadic2.symm p) = PadicInt.toZModPow r p :=
  rfl

@[simp]
theorem to_zmod_pow_two_adic_sequence_equiv (g : TwoAdicSequence) (r : ℕ) :
    PadicInt.toZModPow r (twoAdicSequenceEquivPadic2 g) = g.1 r := by
  have h := two_adic_sequence_equiv_symm_proj (twoAdicSequenceEquivPadic2 g) r
  rw [twoAdicSequenceEquivPadic2.symm_apply_apply] at h
  exact h.symm

/-- Canonical projection `ℤ̂ →+* ℤ₂` (`ProfiniteIntegers →+* TwoAdicSequence`). -/
def profiniteToTwoAdic : ProfiniteIntegers →+* TwoAdicSequence :=
  ZHat.toLocalPrime 2 Nat.prime_two

@[simp]
theorem profinite_to_two_adic_proj (r : ℕ) (x : ProfiniteIntegers) :
    PrimePowerLimit.proj 2 r (profiniteToTwoAdic x) =
      profiniteProj ⟨2 ^ r, pow_pos (by decide) r⟩ x :=
  rfl

/-- Quotient group `ℤ[1/2] / ℤ`. -/
abbrev DyadicModInt : Type :=
  dyadicRationals ⧸ (Int.castAddHom dyadicRationals).range

/-- Stage-`n` homomorphism `ZMod (2 ^ n) →+ DyadicModInt` sending `x` to `x.val / 2^n` mod `ℤ`. -/
def prufer2StageToDyadicModInt (n : ℕ) : ZMod (2 ^ n) →+ DyadicModInt where
  toFun x := QuotientAddGroup.mk ⟨(x.val : ℚ) / (2 : ℚ) ^ n, ⟨n, x.val, rfl⟩⟩
  map_zero' := by
    simp only [ZMod.val_zero, Nat.cast_zero, zero_div]
    rfl
  map_add' x y := by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    have hle : (x + y).val ≤ x.val + y.val := by
      rw [ZMod.val_add]
      exact Nat.mod_le _ _
    have hmod : 2 ^ n ∣ x.val + y.val - (x + y).val := by
      have hx : ((x.val : ℕ) : ZMod (2 ^ n)) = x := ZMod.natCast_zmod_val x
      have hy : ((y.val : ℕ) : ZMod (2 ^ n)) = y := ZMod.natCast_zmod_val y
      have hxy : (((x + y).val : ℕ) : ZMod (2 ^ n)) = x + y := ZMod.natCast_zmod_val (x + y)
      have heq : (((x.val + y.val - (x + y).val : ℕ) : ZMod (2 ^ n))) = 0 := by
        rw [Nat.cast_sub hle, Nat.cast_add, hx, hy, hxy, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ (2 ^ n)).mp heq
    rcases hmod with ⟨q, hq⟩
    refine ⟨(q : ℤ), ?_⟩
    ext
    have hpow_ne : (2 : ℚ) ^ n ≠ 0 := by positivity
    have hq_nat : x.val + y.val = 2 ^ n * q + (x + y).val := by omega
    have hq_rat : (x.val : ℚ) + (y.val : ℚ) - ((x + y).val : ℚ) = (2 : ℚ) ^ n * (q : ℚ) := by
      have hq' := congrArg (Nat.cast (R := ℚ)) hq_nat
      push_cast at hq'
      linarith
    change ((q : ℤ) : ℚ) = -(((x + y).val : ℚ) / (2 : ℚ) ^ n) +
      ((x.val : ℚ) / (2 : ℚ) ^ n + (y.val : ℚ) / (2 : ℚ) ^ n)
    rw [Int.cast_natCast]
    field_simp [hpow_ne]
    linarith

theorem prufer2_stage_to_dyadic_mod_int_compat (m n : ℕ) (h : m ≤ n) (x : ZMod (2 ^ m)) :
    prufer2StageToDyadicModInt n (prufer2Trans h x) = prufer2StageToDyadicModInt m x := by
  simp only [prufer2StageToDyadicModInt, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    prufer2_trans_apply]
  congr 1
  ext
  have hlt : x.val * 2 ^ (n - m) < 2 ^ n := by
    have hexp : m + (n - m) = n := Nat.add_sub_cancel' h
    calc
      x.val * 2 ^ (n - m) < 2 ^ m * 2 ^ (n - m) :=
        Nat.mul_lt_mul_of_pos_right (ZMod.val_lt x) (by positivity)
      _ = 2 ^ (m + (n - m)) := (pow_add 2 m (n - m)).symm
      _ = 2 ^ n := by rw [hexp]
  have hval : ((x.val * 2 ^ (n - m) : ℕ) : ZMod (2 ^ n)).val = x.val * 2 ^ (n - m) := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hexp : m + (n - m) = n := Nat.add_sub_cancel' h
  have hpow : (2 : ℚ) ^ (n - m) ≠ 0 := by positivity
  change ((((x.val * 2 ^ (n - m) : ℕ) : ZMod (2 ^ n)).val : ℕ) : ℚ) / (2 : ℚ) ^ n =
    (x.val : ℚ) / (2 : ℚ) ^ m
  rw [hval, ← hexp, pow_add]
  push_cast
  field_simp [hpow]
  rw [Nat.add_sub_cancel_left]

/-- Canonical additive homomorphism `Prufer2Colimit →+ DyadicModInt`. -/
def prufer2ColimitToDyadicModInt : Prufer2Colimit →+ DyadicModInt :=
  AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h) DyadicModInt
    prufer2StageToDyadicModInt prufer2_stage_to_dyadic_mod_int_compat

@[simp]
theorem prufer2_colimit_to_dyadic_mod_int_of (n : ℕ) (x : ZMod (2 ^ n)) :
    prufer2ColimitToDyadicModInt
      (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n x) =
      QuotientAddGroup.mk ⟨(x.val : ℚ) / (2 : ℚ) ^ n, ⟨n, x.val, rfl⟩⟩ :=
  AddCommGroup.DirectLimit.lift_of DyadicModInt prufer2StageToDyadicModInt
    prufer2_stage_to_dyadic_mod_int_compat n x

theorem prufer2_colimit_to_dyadic_mod_int_injective :
    Function.Injective prufer2ColimitToDyadicModInt := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using AddCommGroup.DirectLimit.induction_on with
  | ih n x =>
      rw [prufer2_colimit_to_dyadic_mod_int_of, QuotientAddGroup.eq_zero_iff] at hz
      rcases hz with ⟨k, hk⟩
      have hk_q : ((k : ℤ) : ℚ) = (x.val : ℚ) / (2 : ℚ) ^ n := congrArg Subtype.val hk
      have hpow_ne : (2 : ℚ) ^ n ≠ 0 := by positivity
      have hx_rat : (x.val : ℚ) = (k : ℚ) * (2 : ℚ) ^ n := by
        rw [hk_q]
        field_simp [hpow_ne]
      have hx_int : (x.val : ℤ) = k * ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hx_rat
      have hdvd : 2 ^ n ∣ x.val := by
        refine ⟨k.natAbs, ?_⟩
        have hk0 : 0 ≤ k := by
          have hkN : (0 : ℤ) ≤ k * ((2 ^ n : ℕ) : ℤ) := hx_int ▸ Int.natCast_nonneg x.val
          exact nonneg_of_mul_nonneg_left hkN (by positivity)
        have hnat : (x.val : ℤ) = (((2 ^ n * k.natAbs : ℕ) : ℤ)) := by
          rw [hx_int, Nat.cast_mul, Int.natAbs_of_nonneg hk0, mul_comm]
        exact Int.ofNat.inj hnat
      have hx0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
      have hx_eq0 : x = 0 := by
        rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
      subst hx_eq0
      simp

theorem prufer2_colimit_to_dyadic_mod_int_surjective :
    Function.Surjective prufer2ColimitToDyadicModInt := by
  intro qbar
  induction qbar using QuotientAddGroup.induction_on with
  | H q =>
      rcases q.2 with ⟨n, z, hz⟩
      let x : ZMod (2 ^ n) := (z : ZMod (2 ^ n))
      refine ⟨AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n x, ?_⟩
      rw [prufer2_colimit_to_dyadic_mod_int_of, QuotientAddGroup.eq]
      have hcast : ((x.val : ℤ) : ZMod (2 ^ n)) = (z : ZMod (2 ^ n)) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ (x.val : ℤ) - z :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ n)).mp
          (by rw [Int.cast_sub, hcast, sub_self])
      rcases hdvd with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      ext
      have hpow_ne : (2 : ℚ) ^ n ≠ 0 := by positivity
      have hk_rat : (x.val : ℚ) - (z : ℚ) = (2 : ℚ) ^ n * (k : ℚ) := by
        have h' := congrArg (Int.cast (R := ℚ)) hk
        push_cast at h'
        exact h'
      change ((-k : ℤ) : ℚ) = -((x.val : ℚ) / (2 : ℚ) ^ n) + (q : ℚ)
      rw [hz, ← neg_div, ← add_div, eq_div_iff hpow_ne]
      push_cast
      linarith [hk_rat]

/-- Explicit `AddEquiv` identifying `Prufer2Colimit` with `DyadicModInt := ℤ[1/2]/ℤ`. -/
def prufer2ColimitEquivDyadicModInt : Prufer2Colimit ≃+ DyadicModInt :=
  AddEquiv.ofBijective prufer2ColimitToDyadicModInt
    ⟨prufer2_colimit_to_dyadic_mod_int_injective, prufer2_colimit_to_dyadic_mod_int_surjective⟩

@[simp]
theorem prufer2_colimit_equiv_dyadic_mod_int_of (n : ℕ) (x : ZMod (2 ^ n)) :
    prufer2ColimitEquivDyadicModInt
      (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n x) =
      QuotientAddGroup.mk ⟨(x.val : ℚ) / (2 : ℚ) ^ n, ⟨n, x.val, rfl⟩⟩ :=
  prufer2_colimit_to_dyadic_mod_int_of n x

end TwoAdicAndDyadicModInt

/-! ## 2. Scoped Discrete Topologies and Pontryagin Limit Duality -/

namespace DiscreteQuotientTopology

scoped instance : TopologicalSpace Prufer2Colimit := ⊥
scoped instance : DiscreteTopology Prufer2Colimit := ⟨rfl⟩

scoped instance : TopologicalSpace DyadicModInt := ⊥
scoped instance : DiscreteTopology DyadicModInt := ⟨rfl⟩

scoped instance : TopologicalSpace DivModColimit := ⊥
scoped instance : DiscreteTopology DivModColimit := ⟨rfl⟩

scoped instance : TopologicalSpace RatModInt := ⊥
scoped instance : DiscreteTopology RatModInt := ⟨rfl⟩

end DiscreteQuotientTopology

section PontryaginDualities

open scoped DiscreteQuotientTopology

/-- Additive equivalence `ZMod N ≃+ Additive (rootsOfUnity N Circle)`. -/
def zmodRootsOfUnityEquiv (N : ℕ) [NeZero N] :
    ZMod N ≃+ Additive (rootsOfUnity N Circle) :=
  AddEquiv.ofBijective (ZMod.rootsOfUnityAddChar N).toAddMonoidHom
    (Additive.ofMul.bijective.comp (bijective_rootsOfUnityAddChar N))

@[simp]
theorem zmod_roots_of_unity_equiv_apply (N : ℕ) [NeZero N] (x : ZMod N) :
    ((zmodRootsOfUnityEquiv N x).toMul : Circleˣ).val = ZMod.toCircle x :=
  rfl

/-- Character on `ZMod N` determined by `c : ZMod N`. -/
private def zmodCharOf (N : ℕ) [NeZero N] : ZMod N →+ (ZMod N →+ Additive Circle) where
  toFun c :=
    { toFun := fun x => Additive.ofMul (ZMod.toCircle (c * x))
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, AddChar.map_add_eq_mul] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    simp
  map_add' c₁ c₂ := by
    apply AddMonoidHom.ext
    intro x
    simp [add_mul, AddChar.map_add_eq_mul]

/-- Value of an additive character at `1 : ZMod N` as an `N`-th root of unity in `Circle`. -/
private def unitOfCharVal (N : ℕ) [NeZero N] (φ : ZMod N →+ Additive Circle) :
    rootsOfUnity N Circle :=
  ⟨toUnits (φ 1).toMul, by
    rw [mem_rootsOfUnity']
    change (φ 1).toMul ^ N = 1
    change (N • φ 1).toMul = 1
    rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
    rfl⟩

/-- Recover the coefficient in `ZMod N` from an additive character `ZMod N →+ Additive Circle`. -/
private def zmodCharTo (N : ℕ) [NeZero N] : (ZMod N →+ Additive Circle) →+ ZMod N where
  toFun φ := (zmodRootsOfUnityEquiv N).symm (Additive.ofMul (unitOfCharVal N φ))
  map_zero' := by
    apply (zmodRootsOfUnityEquiv N).injective
    rw [map_zero, AddEquiv.apply_symm_apply]
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp [unitOfCharVal]
  map_add' φ ψ := by
    apply (zmodRootsOfUnityEquiv N).injective
    rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp [unitOfCharVal]

private lemma zmod_char_to_of (N : ℕ) [NeZero N] (c : ZMod N) :
    zmodCharTo N (zmodCharOf N c) = c := by
  apply (zmodRootsOfUnityEquiv N).injective
  dsimp [zmodCharTo]
  rw [AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  simp [unitOfCharVal, zmodCharOf]

private lemma zmod_char_of_to (N : ℕ) [NeZero N] (φ : ZMod N →+ Additive Circle) :
    zmodCharOf N (zmodCharTo N φ) = φ := by
  apply AddMonoidHom.ext
  intro x
  apply Additive.toMul.injective
  have h1 : ZMod.toCircle (zmodCharTo N φ) = (φ 1).toMul := by
    have h := congrArg
      (fun u : Additive (rootsOfUnity N Circle) => ((u.toMul : Circleˣ) : Circle))
      (AddEquiv.apply_symm_apply (zmodRootsOfUnityEquiv N) (Additive.ofMul (unitOfCharVal N φ)))
    change ((zmodRootsOfUnityEquiv N (zmodCharTo N φ)).toMul : Circleˣ).val = (φ 1).toMul at h
    rwa [zmod_roots_of_unity_equiv_apply] at h
  have hmul : zmodCharTo N φ * x = x.val • zmodCharTo N φ := by
    rw [nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val]
  have hx : x = x.val • (1 : ZMod N) := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  change ZMod.toCircle (zmodCharTo N φ * x) = (φ x).toMul
  rw [hmul, AddChar.map_nsmul_eq_pow, h1]
  conv_rhs => rw [hx, map_nsmul]
  rfl

/-- Additive equivalence `ZMod N ≃+ (ZMod N →+ Additive Circle)`. -/
private def zmodCharEquiv (N : ℕ) [NeZero N] : ZMod N ≃+ (ZMod N →+ Additive Circle) where
  toFun := zmodCharOf N
  invFun := zmodCharTo N
  left_inv := zmod_char_to_of N
  right_inv := zmod_char_of_to N
  map_add' := (zmodCharOf N).map_add

/-- Shared scaling identity for `ZMod.toCircle` along divisibility transitions `N ∣ M`. -/
private lemma toCircle_mul_scaled {N M : ℕ} [NeZero N] [NeZero M] (h : N ∣ M)
    (c : ZMod M) (x : ZMod N) :
    ZMod.toCircle (c * ((x.val * (M / N) : ℕ) : ZMod M)) =
      ZMod.toCircle ((ZMod.castHom h (ZMod N) c) * x) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hq_pos : 0 < M / N := Nat.div_pos (Nat.le_of_dvd hM_pos h) hN_pos
  have hq_ne : ((M / N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hMN_nat : N * (M / N) = M := Nat.mul_div_cancel' h
  have hMN_c : (N : ℂ) * ((M / N : ℕ) : ℂ) = (M : ℂ) := by exact_mod_cast hMN_nat
  have hc_eq : ((c.val : ℕ) : ZMod M) = c := ZMod.natCast_zmod_val c
  have hc_cast : ZMod.castHom h (ZMod N) c = (c.val : ZMod N) := by
    conv_lhs => rw [← hc_eq]
    rw [map_natCast]
  have hx_eq : ((x.val : ℕ) : ZMod N) = x := ZMod.natCast_zmod_val x
  rw [hc_cast]
  nth_rw 1 [← hc_eq]
  nth_rw 2 [← hx_eq]
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  ext
  rw [ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  push_cast
  rw [← hMN_c]
  field_simp [hN_ne, hq_ne]

/-- Convert an additive character `G →+ Additive Circle` on a discrete group to `PontryaginDual`. -/
private def addCharToPontryaginDual {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] :
    (G →+ Additive Circle) →+ Additive (PontryaginDual (Multiplicative G)) where
  toFun φ := Additive.ofMul
    { toFun := fun x => (φ x.toAdd).toMul
      map_one' := by simp
      map_mul' := fun x y => by simp [map_add]
      continuous_toFun := continuous_of_discreteTopology }
  map_zero' := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    rfl
  map_add' φ ψ := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    rfl

private def pontryaginDualToAddChar {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] :
    Additive (PontryaginDual (Multiplicative G)) →+ (G →+ Additive Circle) where
  toFun χ :=
    { toFun := fun x => Additive.ofMul (χ.toMul (Multiplicative.ofAdd x))
      map_zero' := by simp
      map_add' := fun x y => by simp [map_mul] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    rfl
  map_add' χ₁ χ₂ := by
    apply AddMonoidHom.ext
    intro x
    rfl

private def addCharEquivPontryaginDual {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] :
    (G →+ Additive Circle) ≃+ Additive (PontryaginDual (Multiplicative G)) where
  toFun := addCharToPontryaginDual
  invFun := pontryaginDualToAddChar
  left_inv φ := by
    apply AddMonoidHom.ext
    intro x
    rfl
  right_inv χ := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    rfl
  map_add' := addCharToPontryaginDual.map_add

/-- Transport Pontryagin duals across an additive isomorphism of discrete groups. -/
private def pontryaginDualCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace H] [DiscreteTopology H]
    (e : G ≃+ H) :
    Additive (PontryaginDual (Multiplicative G)) ≃+
      Additive (PontryaginDual (Multiplicative H)) :=
  let mid : (G →+ Additive Circle) ≃+ (H →+ Additive Circle) :=
    { toFun := fun φ => φ.comp e.symm.toAddMonoidHom
      invFun := fun ψ => ψ.comp e.toAddMonoidHom
      left_inv := fun φ => by
        apply AddMonoidHom.ext
        intro x
        simp
      right_inv := fun ψ => by
        apply AddMonoidHom.ext
        intro y
        simp
      map_add' := fun φ₁ φ₂ => by
        apply AddMonoidHom.ext
        intro y
        rfl }
  addCharEquivPontryaginDual.symm.trans (mid.trans addCharEquivPontryaginDual)

/-! ### Duality 1: `Hom(ℤ[1/2]/ℤ, S¹) ≅ ℤ₂` -/

private lemma prufer2_char_compat (g : TwoAdicSequence) (m n : ℕ) (h : m ≤ n)
    (x : ZMod (2 ^ m)) :
    zmodCharOf (2 ^ n) (g.1 n) (prufer2Trans h x) = zmodCharOf (2 ^ m) (g.1 m) x := by
  have hdvd : 2 ^ m ∣ 2 ^ n := pow_dvd_pow 2 h
  have hcast : ZMod.castHom hdvd (ZMod (2 ^ m)) (g.1 n) = g.1 m := g.2 h
  have hdiv : 2 ^ n / 2 ^ m = 2 ^ (n - m) := by
    have hexp : m + (n - m) = n := Nat.add_sub_cancel' h
    conv_lhs => rw [← hexp, pow_add]
    exact Nat.mul_div_cancel_left _ (by positivity)
  change Additive.ofMul (ZMod.toCircle (g.1 n * ((x.val * 2 ^ (n - m) : ℕ) : ZMod (2 ^ n)))) =
    Additive.ofMul (ZMod.toCircle (g.1 m * x))
  rw [← hdiv, toCircle_mul_scaled hdvd (g.1 n) x, hcast]

private def twoAdicToPrufer2Dual :
    TwoAdicSequence →+ Additive (PontryaginDual (Multiplicative Prufer2Colimit)) where
  toFun g := addCharToPontryaginDual <|
    AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h) (Additive Circle)
      (fun n => zmodCharOf (2 ^ n) (g.1 n)) (prufer2_char_compat g)
  map_zero' := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    induction x using Multiplicative.rec with
    | ofAdd z =>
      induction z using AddCommGroup.DirectLimit.induction_on with
      | ih n y =>
        change (AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
          (Additive Circle) (fun n => zmodCharOf (2 ^ n) ((0 : TwoAdicSequence).1 n))
          (prufer2_char_compat 0)
          (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n y)).toMul = 1
        rw [AddCommGroup.DirectLimit.lift_of]
        change ZMod.toCircle ((0 : ZMod (2 ^ n)) * y) = 1
        simp
  map_add' g₁ g₂ := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    induction x using Multiplicative.rec with
    | ofAdd z =>
      induction z using AddCommGroup.DirectLimit.induction_on with
      | ih n y =>
        change (AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
          (Additive Circle) (fun n => zmodCharOf (2 ^ n) ((g₁ + g₂).1 n))
          (prufer2_char_compat (g₁ + g₂))
          (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n y)).toMul =
          (AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
            (Additive Circle) (fun n => zmodCharOf (2 ^ n) (g₁.1 n))
            (prufer2_char_compat g₁)
            (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n y)).toMul *
          (AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
            (Additive Circle) (fun n => zmodCharOf (2 ^ n) (g₂.1 n))
            (prufer2_char_compat g₂)
            (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n y)).toMul
        rw [AddCommGroup.DirectLimit.lift_of, AddCommGroup.DirectLimit.lift_of,
          AddCommGroup.DirectLimit.lift_of]
        change ZMod.toCircle ((g₁.1 n + g₂.1 n) * y) =
          ZMod.toCircle (g₁.1 n * y) * ZMod.toCircle (g₂.1 n * y)
        rw [add_mul, AddChar.map_add_eq_mul]

private def prufer2DualToTwoAdic :
    Additive (PontryaginDual (Multiplicative Prufer2Colimit)) →+ TwoAdicSequence where
  toFun χ :=
    let φ := pontryaginDualToAddChar χ
    ⟨fun n => zmodCharTo (2 ^ n) (φ.comp (AddCommGroup.DirectLimit.of prufer2Sys _ n)), by
      intro m n h
      have hcompat :
          zmodCharOf (2 ^ m)
              (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m))
                (zmodCharTo (2 ^ n) (φ.comp (AddCommGroup.DirectLimit.of prufer2Sys _ n)))) =
            zmodCharOf (2 ^ m)
              (zmodCharTo (2 ^ m) (φ.comp (AddCommGroup.DirectLimit.of prufer2Sys _ m))) := by
        apply AddMonoidHom.ext
        intro x
        rw [zmod_char_of_to]
        have hdiv : 2 ^ n / 2 ^ m = 2 ^ (n - m) := by
          have hexp : m + (n - m) = n := Nat.add_sub_cancel' h
          conv_lhs => rw [← hexp, pow_add]
          exact Nat.mul_div_cancel_left _ (by positivity)
        have h1 :
            zmodCharOf (2 ^ m)
                (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m))
                  (zmodCharTo (2 ^ n) (φ.comp (AddCommGroup.DirectLimit.of prufer2Sys _ n)))) x =
              zmodCharOf (2 ^ n)
                (zmodCharTo (2 ^ n) (φ.comp (AddCommGroup.DirectLimit.of prufer2Sys _ n)))
                (prufer2Trans h x) := by
          apply Additive.toMul.injective
          change ZMod.toCircle _ = ZMod.toCircle _
          simp only [prufer2_trans_apply]
          rw [← hdiv, toCircle_mul_scaled (pow_dvd_pow 2 h)]
        rw [h1, zmod_char_of_to]
        change φ (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n
          (prufer2Trans h x)) =
          φ (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) m x)
        rw [AddCommGroup.DirectLimit.of_f]
      exact (zmodCharEquiv (2 ^ m)).injective hcompat⟩
  map_zero' := by
    apply PrimePowerLimit.ext
    intro n
    have h0 : pontryaginDualToAddChar
        (0 : Additive (PontryaginDual (Multiplicative Prufer2Colimit))) = 0 :=
      map_zero _
    change zmodCharTo (2 ^ n) ((pontryaginDualToAddChar 0).comp _) = 0
    rw [h0, AddMonoidHom.zero_comp, map_zero]
  map_add' χ₁ χ₂ := by
    apply PrimePowerLimit.ext
    intro n
    have hadd : pontryaginDualToAddChar (χ₁ + χ₂) =
        pontryaginDualToAddChar χ₁ + pontryaginDualToAddChar χ₂ :=
      map_add _ χ₁ χ₂
    change zmodCharTo (2 ^ n) ((pontryaginDualToAddChar (χ₁ + χ₂)).comp _) =
      zmodCharTo (2 ^ n) ((pontryaginDualToAddChar χ₁).comp _) +
        zmodCharTo (2 ^ n) ((pontryaginDualToAddChar χ₂).comp _)
    rw [hadd, AddMonoidHom.add_comp, map_add]

private def twoAdicEquivPrufer2Dual :
    TwoAdicSequence ≃+ Additive (PontryaginDual (Multiplicative Prufer2Colimit)) where
  toFun := twoAdicToPrufer2Dual
  invFun := prufer2DualToTwoAdic
  left_inv g := by
    apply PrimePowerLimit.ext
    intro n
    have hstage :
        (pontryaginDualToAddChar (twoAdicToPrufer2Dual g)).comp
          (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n) =
          zmodCharOf (2 ^ n) (g.1 n) := by
      apply AddMonoidHom.ext
      intro x
      apply Additive.toMul.injective
      change (AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
        (Additive Circle) (fun n => zmodCharOf (2 ^ n) (g.1 n)) (prufer2_char_compat g)
        (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n x)).toMul =
        ZMod.toCircle (g.1 n * x)
      rw [AddCommGroup.DirectLimit.lift_of]
      rfl
    change zmodCharTo (2 ^ n) ((pontryaginDualToAddChar (twoAdicToPrufer2Dual g)).comp
      (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n)) = g.1 n
    rw [hstage, zmod_char_to_of]
  right_inv χ := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    induction x using Multiplicative.rec with
    | ofAdd z =>
      induction z using AddCommGroup.DirectLimit.induction_on with
      | ih n y =>
        have hstage := zmod_char_of_to (2 ^ n)
          ((pontryaginDualToAddChar χ).comp
            (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n))
        have hy := congrArg (fun f : ZMod (2 ^ n) →+ Additive Circle => (f y).toMul) hstage
        change (AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
          (Additive Circle)
          (fun m => zmodCharOf (2 ^ m) ((prufer2DualToTwoAdic χ).1 m))
          (prufer2_char_compat (prufer2DualToTwoAdic χ))
          (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n y)).toMul =
          χ.toMul (Multiplicative.ofAdd
            (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n y))
        rw [AddCommGroup.DirectLimit.lift_of]
        exact hy
  map_add' := twoAdicToPrufer2Dual.map_add

/-- Canonical additive homomorphism `ℤ₂ →+ Additive (PontryaginDual (Multiplicative Prufer2Colimit))`. -/
def padic2ToPrufer2Dual :
    PadicInt 2 →+ Additive (PontryaginDual (Multiplicative Prufer2Colimit)) :=
  twoAdicToPrufer2Dual.comp twoAdicSequenceEquivPadic2.symm.toAddMonoidHom

/-- Canonical additive homomorphism `ℤ₂ →+ Additive (PontryaginDual (Multiplicative DyadicModInt))`. -/
def padic2ToDyadicModIntDual :
    PadicInt 2 →+ Additive (PontryaginDual (Multiplicative DyadicModInt)) :=
  (pontryaginDualCongr prufer2ColimitEquivDyadicModInt).toAddMonoidHom.comp padic2ToPrufer2Dual

/-- Algebraic Pontryagin duality `Hom(Prufer2Colimit, S¹) ≃+ ℤ₂`. -/
def prufer2DualEquivPadic2 :
    Additive (PontryaginDual (Multiplicative Prufer2Colimit)) ≃+ PadicInt 2 :=
  twoAdicEquivPrufer2Dual.symm.trans twoAdicSequenceEquivPadic2.toAddEquiv

/-- Algebraic Pontryagin duality `Hom(ℤ[1/2]/ℤ, S¹) ≃+ ℤ₂`. -/
def dyadicModIntDualEquivPadic2 :
    Additive (PontryaginDual (Multiplicative DyadicModInt)) ≃+ PadicInt 2 :=
  (pontryaginDualCongr prufer2ColimitEquivDyadicModInt).symm.trans prufer2DualEquivPadic2

@[simp]
theorem padic2_to_dyadic_mod_int_dual_eq_symm (p : PadicInt 2) :
    padic2ToDyadicModIntDual p = dyadicModIntDualEquivPadic2.symm p := rfl

private lemma continuous_toZModPow_two (n : ℕ) :
    Continuous (PadicInt.toZModPow n : PadicInt 2 → ZMod (2 ^ n)) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  have hps : PadicInt.toZModPow n p ∈ s := mem_of_mem_nhds hs
  refine Filter.eventually_iff_exists_mem.mpr
    ⟨Metric.ball p ((2 : ℝ) ^ (-((n : ℤ)))), Metric.ball_mem_nhds p (by positivity), ?_⟩
  intro q hq
  have hle : ‖q - p‖ ≤ (2 : ℝ) ^ (-((n : ℤ))) := by
    rw [← dist_eq_norm]
    exact hq.le
  have hker : q - p ∈ RingHom.ker (PadicInt.toZModPow n : PadicInt 2 →+* ZMod (2 ^ n)) := by
    rw [PadicInt.ker_toZModPow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow (q - p) n).mp hle
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hker
  simpa [hker] using hps

private lemma continuous_to_pontryaginDual {X A : Type*} [TopologicalSpace X]
    [Monoid A] [TopologicalSpace A] [DiscreteTopology A]
    (f : X → PontryaginDual A) (hf : ∀ a : A, Continuous (fun x => f x a)) :
    Continuous f := by
  let g : X → (A →ₜ* Circle) := f
  change Continuous g
  exact (ContinuousMonoidHom.isClosedEmbedding_coe (A := A) (B := Circle)).isInducing.continuous_iff.mpr
    (continuous_pi hf)

private lemma continuous_padic2_to_dyadic_mod_int_dual :
    Continuous (fun p : PadicInt 2 => (padic2ToDyadicModIntDual p).toMul) := by
  refine continuous_to_pontryaginDual _ fun q => ?_
  induction q using Multiplicative.rec with
  | ofAdd qbar =>
    obtain ⟨z, rfl⟩ := prufer2ColimitEquivDyadicModInt.surjective qbar
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih n x =>
      have hfun : (fun p : PadicInt 2 =>
          (padic2ToDyadicModIntDual p).toMul
            (Multiplicative.ofAdd (prufer2ColimitEquivDyadicModInt
              (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n x)))) =
          fun p : PadicInt 2 => ZMod.toCircle (PadicInt.toZModPow n p * x) := by
        ext1 p
        change (AddCommGroup.DirectLimit.lift prufer2Sys (fun _ _ h => prufer2Trans h)
          (Additive Circle)
          (fun m => zmodCharOf (2 ^ m) ((twoAdicSequenceEquivPadic2.symm p).1 m))
          (prufer2_char_compat (twoAdicSequenceEquivPadic2.symm p))
          (prufer2ColimitEquivDyadicModInt.symm (prufer2ColimitEquivDyadicModInt
            (AddCommGroup.DirectLimit.of prufer2Sys (fun _ _ h => prufer2Trans h) n x)))).toMul =
          ZMod.toCircle (PadicInt.toZModPow n p * x)
        rw [prufer2ColimitEquivDyadicModInt.symm_apply_apply, AddCommGroup.DirectLimit.lift_of]
        rfl
      rw [hfun]
      exact (continuous_of_discreteTopology
        (f := fun y : ZMod (2 ^ n) => ZMod.toCircle (y * x))).comp (continuous_toZModPow_two n)

/-- Topological Pontryagin duality homeomorphism `Hom(ℤ[1/2]/ℤ, S¹) ≃ₜ ℤ₂`. -/
def dyadicModIntDualHomeoPadic2 :
    PontryaginDual (Multiplicative DyadicModInt) ≃ₜ PadicInt 2 :=
  let e : PadicInt 2 ≃ PontryaginDual (Multiplicative DyadicModInt) :=
    { toFun := fun p => (dyadicModIntDualEquivPadic2.symm p).toMul
      invFun := fun ψ => dyadicModIntDualEquivPadic2 (Additive.ofMul ψ)
      left_inv := fun p => by simp
      right_inv := fun ψ => by simp }
  (Continuous.homeoOfEquivCompactToT2 (f := e)
    continuous_padic2_to_dyadic_mod_int_dual).symm

/-! ### Duality 2: `Hom(ℚ/ℤ, S¹) ≅ ℤ̂` -/

private lemma divMod_char_compat (z : ProfiniteIntegers) (N M : DivIndex) (h : N ≤ M)
    (x : ZMod (N.val : ℕ)) :
    letI : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
    letI : NeZero (M.val : ℕ) := ⟨M.val.pos.ne'⟩
    zmodCharOf (M.val : ℕ) (profiniteProj M.val z) (divModTrans h x) =
      zmodCharOf (N.val : ℕ) (profiniteProj N.val z) x := by
  let _ : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
  let _ : NeZero (M.val : ℕ) := ⟨M.val.pos.ne'⟩
  have hdvd : (N.val : ℕ) ∣ (M.val : ℕ) := div_index_le_iff.mp h
  have hcast : ZMod.castHom hdvd (ZMod (N.val : ℕ)) (profiniteProj M.val z) =
      profiniteProj N.val z :=
    profinite_proj_compat hdvd z
  change Additive.ofMul (ZMod.toCircle (profiniteProj M.val z *
      ((x.val * ((M.val : ℕ) / (N.val : ℕ)) : ℕ) : ZMod (M.val : ℕ)))) =
    Additive.ofMul (ZMod.toCircle (profiniteProj N.val z * x))
  rw [toCircle_mul_scaled hdvd (profiniteProj M.val z) x, hcast]

private def profiniteToDivModDual :
    ProfiniteIntegers →+ Additive (PontryaginDual (Multiplicative DivModColimit)) where
  toFun z := addCharToPontryaginDual <|
    AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h) (Additive Circle)
      (fun N => letI : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
        zmodCharOf (N.val : ℕ) (profiniteProj N.val z))
      (divMod_char_compat z)
  map_zero' := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    induction x using Multiplicative.rec with
    | ofAdd u =>
      induction u using AddCommGroup.DirectLimit.induction_on with
      | ih N y =>
        let _ : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
        change (AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h)
          (Additive Circle)
          (fun N => letI : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
            zmodCharOf (N.val : ℕ) (profiniteProj N.val (0 : ProfiniteIntegers)))
          (divMod_char_compat 0)
          (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N y)).toMul = 1
        rw [AddCommGroup.DirectLimit.lift_of]
        change ZMod.toCircle ((0 : ZMod (N.val : ℕ)) * y) = 1
        simp
  map_add' z₁ z₂ := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    induction x using Multiplicative.rec with
    | ofAdd u =>
      induction u using AddCommGroup.DirectLimit.induction_on with
      | ih N y =>
        let _ : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
        change (AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h)
          (Additive Circle)
          (fun N => letI : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
            zmodCharOf (N.val : ℕ) (profiniteProj N.val (z₁ + z₂)))
          (divMod_char_compat (z₁ + z₂))
          (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N y)).toMul =
          (AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h)
            (Additive Circle)
            (fun N => letI : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
              zmodCharOf (N.val : ℕ) (profiniteProj N.val z₁))
            (divMod_char_compat z₁)
            (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N y)).toMul *
          (AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h)
            (Additive Circle)
            (fun N => letI : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
              zmodCharOf (N.val : ℕ) (profiniteProj N.val z₂))
            (divMod_char_compat z₂)
            (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N y)).toMul
        rw [AddCommGroup.DirectLimit.lift_of, AddCommGroup.DirectLimit.lift_of,
          AddCommGroup.DirectLimit.lift_of]
        change ZMod.toCircle ((profiniteProj N.val z₁ + profiniteProj N.val z₂) * y) =
          ZMod.toCircle (profiniteProj N.val z₁ * y) * ZMod.toCircle (profiniteProj N.val z₂ * y)
        rw [add_mul, AddChar.map_add_eq_mul]

private def divModDualToProfinite :
    Additive (PontryaginDual (Multiplicative DivModColimit)) →+ ProfiniteIntegers where
  toFun χ :=
    let φ := pontryaginDualToAddChar χ
    ⟨fun N =>
      letI : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
      zmodCharTo (N : ℕ) (φ.comp (AddCommGroup.DirectLimit.of divModSys _ ⟨N⟩)), by
      intro M N h
      let _ : NeZero (M : ℕ) := ⟨M.pos.ne'⟩
      let _ : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
      have hle : (⟨M⟩ : DivIndex) ≤ ⟨N⟩ := div_index_le_iff.mpr h
      have hcompat :
          zmodCharOf (M : ℕ)
              (ZMod.castHom h (ZMod (M : ℕ))
                (zmodCharTo (N : ℕ) (φ.comp (AddCommGroup.DirectLimit.of divModSys _ ⟨N⟩)))) =
            zmodCharOf (M : ℕ)
              (zmodCharTo (M : ℕ) (φ.comp (AddCommGroup.DirectLimit.of divModSys _ ⟨M⟩))) := by
        apply AddMonoidHom.ext
        intro x
        rw [zmod_char_of_to]
        have h1 :
            zmodCharOf (M : ℕ)
                (ZMod.castHom h (ZMod (M : ℕ))
                  (zmodCharTo (N : ℕ)
                    (φ.comp (AddCommGroup.DirectLimit.of divModSys _ ⟨N⟩)))) x =
              zmodCharOf (N : ℕ)
                (zmodCharTo (N : ℕ)
                  (φ.comp (AddCommGroup.DirectLimit.of divModSys _ ⟨N⟩)))
                (divModTrans hle x) := by
          apply Additive.toMul.injective
          change ZMod.toCircle _ =
            ZMod.toCircle (_ * ((x.val * ((N : ℕ) / (M : ℕ)) : ℕ) : ZMod (N : ℕ)))
          rw [toCircle_mul_scaled h]
        rw [h1, zmod_char_of_to]
        change φ (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) ⟨N⟩
          (divModTrans hle x)) =
          φ (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) ⟨M⟩ x)
        rw [AddCommGroup.DirectLimit.of_f]
      exact (zmodCharEquiv (M : ℕ)).injective hcompat⟩
  map_zero' := by
    apply ZHat.ext
    intro N
    let _ : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
    have h0 : pontryaginDualToAddChar
        (0 : Additive (PontryaginDual (Multiplicative DivModColimit))) = 0 :=
      map_zero _
    change zmodCharTo (N : ℕ) ((pontryaginDualToAddChar 0).comp _) = 0
    rw [h0, AddMonoidHom.zero_comp, map_zero]
  map_add' χ₁ χ₂ := by
    apply ZHat.ext
    intro N
    let _ : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
    have hadd : pontryaginDualToAddChar (χ₁ + χ₂) =
        pontryaginDualToAddChar χ₁ + pontryaginDualToAddChar χ₂ :=
      map_add _ χ₁ χ₂
    change zmodCharTo (N : ℕ) ((pontryaginDualToAddChar (χ₁ + χ₂)).comp _) =
      zmodCharTo (N : ℕ) ((pontryaginDualToAddChar χ₁).comp _) +
        zmodCharTo (N : ℕ) ((pontryaginDualToAddChar χ₂).comp _)
    rw [hadd, AddMonoidHom.add_comp, map_add]

private def profiniteEquivDivModDual :
    ProfiniteIntegers ≃+ Additive (PontryaginDual (Multiplicative DivModColimit)) where
  toFun := profiniteToDivModDual
  invFun := divModDualToProfinite
  left_inv z := by
    apply ZHat.ext
    intro N
    let _ : NeZero (N : ℕ) := ⟨N.pos.ne'⟩
    have hstage :
        (pontryaginDualToAddChar (profiniteToDivModDual z)).comp
          (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) ⟨N⟩) =
          zmodCharOf (N : ℕ) (profiniteProj N z) := by
      apply AddMonoidHom.ext
      intro x
      apply Additive.toMul.injective
      change (AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h)
        (Additive Circle)
        (fun M => letI : NeZero (M.val : ℕ) := ⟨M.val.pos.ne'⟩
          zmodCharOf (M.val : ℕ) (profiniteProj M.val z))
        (divMod_char_compat z)
        (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) ⟨N⟩ x)).toMul =
        ZMod.toCircle (profiniteProj N z * x)
      rw [AddCommGroup.DirectLimit.lift_of]
      rfl
    change zmodCharTo (N : ℕ) ((pontryaginDualToAddChar (profiniteToDivModDual z)).comp
      (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) ⟨N⟩)) = z.1 N
    rw [hstage, zmod_char_to_of]
    rfl
  right_inv χ := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    induction x using Multiplicative.rec with
    | ofAdd u =>
      induction u using AddCommGroup.DirectLimit.induction_on with
      | ih N y =>
        let _ : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
        have hstage := zmod_char_of_to (N.val : ℕ)
          ((pontryaginDualToAddChar χ).comp
            (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N))
        have hy := congrArg (fun f : ZMod (N.val : ℕ) →+ Additive Circle => (f y).toMul) hstage
        change (AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h)
          (Additive Circle)
          (fun M => letI : NeZero (M.val : ℕ) := ⟨M.val.pos.ne'⟩
            zmodCharOf (M.val : ℕ) (profiniteProj M.val (divModDualToProfinite χ)))
          (divMod_char_compat (divModDualToProfinite χ))
          (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N y)).toMul =
          χ.toMul (Multiplicative.ofAdd
            (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N y))
        rw [AddCommGroup.DirectLimit.lift_of]
        exact hy
  map_add' := profiniteToDivModDual.map_add

/-- Canonical additive homomorphism `ℤ̂ →+ Additive (PontryaginDual (Multiplicative RatModInt))`. -/
def profiniteToRatModIntDual :
    ProfiniteIntegers →+ Additive (PontryaginDual (Multiplicative RatModInt)) :=
  (pontryaginDualCongr divModColimitEquivRatModInt).toAddMonoidHom.comp profiniteToDivModDual

/-- Algebraic Pontryagin duality `Hom(ℚ/ℤ, S¹) ≃+ ℤ̂`. -/
def ratModIntDualEquivProfinite :
    Additive (PontryaginDual (Multiplicative RatModInt)) ≃+ ProfiniteIntegers :=
  (pontryaginDualCongr divModColimitEquivRatModInt).symm.trans profiniteEquivDivModDual.symm

@[simp]
theorem profinite_to_rat_mod_int_dual_eq_symm (z : ProfiniteIntegers) :
    profiniteToRatModIntDual z = ratModIntDualEquivProfinite.symm z := rfl

private lemma continuous_profinite_to_rat_mod_int_dual :
    Continuous (fun z : ProfiniteIntegers => (profiniteToRatModIntDual z).toMul) := by
  refine continuous_to_pontryaginDual _ fun q => ?_
  induction q using Multiplicative.rec with
  | ofAdd qbar =>
    obtain ⟨u, rfl⟩ := divModColimitEquivRatModInt.surjective qbar
    induction u using AddCommGroup.DirectLimit.induction_on with
    | ih N x =>
      let _ : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
      have hfun : (fun z : ProfiniteIntegers =>
          (profiniteToRatModIntDual z).toMul
            (Multiplicative.ofAdd (divModColimitEquivRatModInt
              (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x)))) =
          fun z : ProfiniteIntegers => ZMod.toCircle (ZHat.proj N.val z * x) := by
        ext1 z
        change (AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h)
          (Additive Circle)
          (fun M => letI : NeZero (M.val : ℕ) := ⟨M.val.pos.ne'⟩
            zmodCharOf (M.val : ℕ) (profiniteProj M.val z))
          (divMod_char_compat z)
          (divModColimitEquivRatModInt.symm (divModColimitEquivRatModInt
            (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x)))).toMul =
          ZMod.toCircle (ZHat.proj N.val z * x)
        rw [divModColimitEquivRatModInt.symm_apply_apply, AddCommGroup.DirectLimit.lift_of]
        rfl
      rw [hfun]
      exact (continuous_of_discreteTopology
        (f := fun y : ZMod (N.val : ℕ) => ZMod.toCircle (y * x))).comp
        (ZHat.continuous_proj N.val)

/-- Topological Pontryagin duality homeomorphism `Hom(ℚ/ℤ, S¹) ≃ₜ ℤ̂`. -/
def ratModIntDualHomeoProfinite :
    PontryaginDual (Multiplicative RatModInt) ≃ₜ ProfiniteIntegers :=
  let e : ProfiniteIntegers ≃ PontryaginDual (Multiplicative RatModInt) :=
    { toFun := fun z => (ratModIntDualEquivProfinite.symm z).toMul
      invFun := fun ψ => ratModIntDualEquivProfinite (Additive.ofMul ψ)
      left_inv := fun z => by simp
      right_inv := fun ψ => by simp }
  (Continuous.homeoOfEquivCompactToT2 (f := e)
    continuous_profinite_to_rat_mod_int_dual).symm

end PontryaginDualities

/-! ## 3. Narain Colimit Embedding & Split Orthogonal Compatibility -/

section NarainColimitEmbeddingSection

/-- Injective additive embedding `ℤ^d × ℤ^d →+ (ℤ[1/2])^d × (ℤ[1/2])^d`. -/
def narainColimitEmbedding (d : ℕ) :
    (Fin d → ℤ) × (Fin d → ℤ) →+ (Fin d → dyadicRationals) × (Fin d → dyadicRationals) where
  toFun p := (fun i => (p.1 i : dyadicRationals), fun i => (p.2 i : dyadicRationals))
  map_zero' := by ext i <;> simp
  map_add' p₁ p₂ := by ext i <;> simp

theorem narain_colimit_embedding_injective (d : ℕ) :
    Function.Injective (narainColimitEmbedding d) := by
  intro p₁ p₂ h
  have h1 : ∀ i : Fin d, ((p₁.1 i : dyadicRationals) : ℚ) = ((p₂.1 i : dyadicRationals) : ℚ) :=
    fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
  have h2 : ∀ i : Fin d, ((p₁.2 i : dyadicRationals) : ℚ) = ((p₂.2 i : dyadicRationals) : ℚ) :=
    fun i => congrArg Subtype.val (congrFun (congrArg Prod.snd h) i)
  ext i
  · exact Int.cast_injective (h1 i)
  · exact Int.cast_injective (h2 i)

/-- The Narain colimit embedding preserves the hyperbolic Witt quadratic form. -/
theorem narain_colimit_embedding_preserves_witt (d : ℕ) (n w : Fin d → ℤ) :
    wittQuad (narainColimitEmbedding d (n, w)).1 (narainColimitEmbedding d (n, w)).2 =
      ((wittQuad n w : ℤ) : dyadicRationals) := by
  simp [narainColimitEmbedding, wittQuad]

/-- Equivalence between paired vectors `(R^d) × (R^d)` and interleaved vectors `R^(d * 2)`
via `blockFinEquiv d 2`. -/
def narainPairToSplitVec {R : Type*} (d : ℕ) : (Fin d → R) × (Fin d → R) ≃ (Fin (d * 2) → R) where
  toFun p i :=
    if ((blockFinEquiv d 2).symm i).1 = 0 then p.1 ((blockFinEquiv d 2).symm i).2
    else p.2 ((blockFinEquiv d 2).symm i).2
  invFun v := (fun k => v (blockFinEquiv d 2 (0, k)), fun k => v (blockFinEquiv d 2 (1, k)))
  left_inv p := by
    ext k <;> simp
  right_inv v := by
    ext i
    rcases h : (blockFinEquiv d 2).symm i with ⟨a, k⟩
    have hi : i = blockFinEquiv d 2 (a, k) := (Equiv.symm_apply_eq (blockFinEquiv d 2)).mp h
    fin_cases a <;> simp [hi]

/-- Canonical embedding `(Fin (d * 2) → ℤ) →+ (Fin (d * 2) → dyadicRationals)`. -/
def splitVecColimitEmbedding (d : ℕ) :
    (Fin (d * 2) → ℤ) →+ (Fin (d * 2) → dyadicRationals) where
  toFun v i := (v i : dyadicRationals)
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

/-- Ring isomorphism `DyadicRing 1 ≃+* dyadicRationals`. -/
def dyadicRingOneEquivRationals : DyadicRing 1 ≃+* dyadicRationals :=
  locAwayTwoPowEquivDyadicRationals 1 Nat.one_pos

/-- Compatibility of `narainColimitEmbedding`, `SplitOrthogonalZ d`, `embedZToDyadic d 1`,
and the hyperbolic pairing in `dyadicRationals`. -/
theorem narain_colimit_orthogonal_compat (d : ℕ) (g : SplitOrthogonalZ d)
    (n w n' w' : Fin d → ℤ) :
    splitVecColimitEmbedding d (narainPairToSplitVec d (n, w)) =
        narainPairToSplitVec d (narainColimitEmbedding d (n, w)) ∧
      ((embedZToDyadic d 1 g).1.map dyadicRingOneEquivRationals.toRingHom) *ᵥ
          (splitVecColimitEmbedding d (narainPairToSplitVec d (n, w))) =
        splitVecColimitEmbedding d (g.1 *ᵥ narainPairToSplitVec d (n, w)) ∧
      dotProduct (narainPairToSplitVec d (n, w))
          (standardHyperbolicGram d *ᵥ narainPairToSplitVec d (n', w')) =
        wittBilin n w n' w' ∧
      dotProduct (splitVecColimitEmbedding d (g.1 *ᵥ narainPairToSplitVec d (n, w)))
          ((standardHyperbolicGram d).map (Int.castRingHom dyadicRationals) *ᵥ
            splitVecColimitEmbedding d (g.1 *ᵥ narainPairToSplitVec d (n', w'))) =
        ((wittBilin n w n' w' : ℤ) : dyadicRationals) := by
  have h1 : splitVecColimitEmbedding d (narainPairToSplitVec d (n, w)) =
      narainPairToSplitVec d (narainColimitEmbedding d (n, w)) := by
    ext i
    simp only [splitVecColimitEmbedding, narainPairToSplitVec, narainColimitEmbedding,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  have h2 :
      ((embedZToDyadic d 1 g).1.map dyadicRingOneEquivRationals.toRingHom) *ᵥ
          (splitVecColimitEmbedding d (narainPairToSplitVec d (n, w))) =
        splitVecColimitEmbedding d (g.1 *ᵥ narainPairToSplitVec d (n, w)) := by
    funext i
    change ∑ j : Fin (d * 2),
        dyadicRingOneEquivRationals ((g.1 i j : ℤ) : DyadicRing 1) *
          (narainPairToSplitVec (R := ℤ) d (n, w) j : dyadicRationals) =
      ((∑ j : Fin (d * 2), g.1 i j * narainPairToSplitVec (R := ℤ) d (n, w) j : ℤ) :
        dyadicRationals)
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_intCast, Int.cast_mul]
  have h3 :
      dotProduct (narainPairToSplitVec d (n, w))
          (standardHyperbolicGram d *ᵥ narainPairToSplitVec d (n', w')) =
        wittBilin n w n' w' := by
    let u := narainPairToSplitVec d (n, w)
    let v := narainPairToSplitVec d (n', w')
    have hmul : ∀ k : Fin d,
        (standardHyperbolicGram d *ᵥ v) (blockFinEquiv d 2 (0, k)) = w' k ∧
          (standardHyperbolicGram d *ᵥ v) (blockFinEquiv d 2 (1, k)) = n' k := by
      intro k
      constructor
      · simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (blockFinEquiv d 2 (1, k))]
        · have hgram : standardHyperbolicGram d (blockFinEquiv d 2 (0, k))
              (blockFinEquiv d 2 (1, k)) = 1 := by
            unfold standardHyperbolicGram rank2rSuperGram assembleBlockDiag
            rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Equiv.symm_apply_apply, Matrix.blockDiagonal_apply_eq]
            simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
              InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2]
          have hv : v (blockFinEquiv d 2 (1, k)) = w' k := by
            simp [v, narainPairToSplitVec]
          rw [hgram, hv, one_mul]
        · intro j _ hj
          rcases hjp : (blockFinEquiv d 2).symm j with ⟨a, k'⟩
          have hj_eq : j = blockFinEquiv d 2 (a, k') :=
            (Equiv.symm_apply_eq (blockFinEquiv d 2)).mp hjp
          have hgram : standardHyperbolicGram d (blockFinEquiv d 2 (0, k)) j = 0 := by
            rw [hj_eq]
            unfold standardHyperbolicGram rank2rSuperGram assembleBlockDiag
            rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Equiv.symm_apply_apply]
            by_cases hk : k = k'
            · subst hk
              have ha : a ≠ 1 := fun ha1 => hj (by rw [hj_eq, ha1])
              rw [Matrix.blockDiagonal_apply_eq]
              fin_cases a
              · simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
                  InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2]
              · exact absurd rfl ha
            · exact Matrix.blockDiagonal_apply_ne _ _ _ hk
          rw [hgram, zero_mul]
        · intro hab
          exact absurd (Finset.mem_univ _) hab
      · simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single (blockFinEquiv d 2 (0, k))]
        · have hgram : standardHyperbolicGram d (blockFinEquiv d 2 (1, k))
              (blockFinEquiv d 2 (0, k)) = 1 := by
            unfold standardHyperbolicGram rank2rSuperGram assembleBlockDiag
            rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Equiv.symm_apply_apply, Matrix.blockDiagonal_apply_eq]
            simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
              InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2]
          have hv : v (blockFinEquiv d 2 (0, k)) = n' k := by
            simp [v, narainPairToSplitVec]
          rw [hgram, hv, one_mul]
        · intro j _ hj
          rcases hjp : (blockFinEquiv d 2).symm j with ⟨a, k'⟩
          have hj_eq : j = blockFinEquiv d 2 (a, k') :=
            (Equiv.symm_apply_eq (blockFinEquiv d 2)).mp hjp
          have hgram : standardHyperbolicGram d (blockFinEquiv d 2 (1, k)) j = 0 := by
            rw [hj_eq]
            unfold standardHyperbolicGram rank2rSuperGram assembleBlockDiag
            rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
              Equiv.symm_apply_apply]
            by_cases hk : k = k'
            · subst hk
              have ha : a ≠ 0 := fun ha0 => hj (by rw [hj_eq, ha0])
              rw [Matrix.blockDiagonal_apply_eq]
              fin_cases a
              · exact absurd rfl ha
              · simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
                  InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2]
            · exact Matrix.blockDiagonal_apply_ne _ _ _ hk
          rw [hgram, zero_mul]
        · intro hab
          exact absurd (Finset.mem_univ _) hab
    unfold dotProduct
    rw [← Fintype.sum_equiv (blockFinEquiv d 2)
      (fun p : Fin 2 × Fin d => u (blockFinEquiv d 2 p) *
        (standardHyperbolicGram d *ᵥ v) (blockFinEquiv d 2 p)) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [← Finset.sum_add_distrib]
    unfold wittBilin
    refine Finset.sum_congr rfl fun k _ => ?_
    have hu0 : u (blockFinEquiv d 2 (0, k)) = n k := by simp [u, narainPairToSplitVec]
    have hu1 : u (blockFinEquiv d 2 (1, k)) = w k := by simp [u, narainPairToSplitVec]
    rw [hu0, hu1, (hmul k).1, (hmul k).2]
  have h4 :
      dotProduct (splitVecColimitEmbedding d (g.1 *ᵥ narainPairToSplitVec d (n, w)))
          ((standardHyperbolicGram d).map (Int.castRingHom dyadicRationals) *ᵥ
            splitVecColimitEmbedding d (g.1 *ᵥ narainPairToSplitVec d (n', w'))) =
        ((wittBilin n w n' w' : ℤ) : dyadicRationals) := by
    have hcast :
        dotProduct (splitVecColimitEmbedding d (g.1 *ᵥ narainPairToSplitVec d (n, w)))
            ((standardHyperbolicGram d).map (Int.castRingHom dyadicRationals) *ᵥ
              splitVecColimitEmbedding d (g.1 *ᵥ narainPairToSplitVec d (n', w'))) =
          ((dotProduct (g.1 *ᵥ narainPairToSplitVec d (n, w))
              (standardHyperbolicGram d *ᵥ (g.1 *ᵥ narainPairToSplitVec d (n', w'))) : ℤ) :
            dyadicRationals) := by
      simp [dotProduct, Matrix.mulVec, splitVecColimitEmbedding, Int.cast_sum, Int.cast_mul]
    rw [hcast, split_orthogonal_z_preserves_pairing, h3]
  exact ⟨h1, h2, h3, h4⟩

end NarainColimitEmbeddingSection

/-! ## 4. Construction A and Construction B Inverse-Limit Descent -/

section ConstructionADescent

/-- Construction A membership in `ℤ^D` for a binary code `C ⊆ (ZMod 2)^D`. -/
def isConstructionALattice {D : ℕ} (C : Set (Fin D → ZMod 2)) (v : Fin D → ℤ) : Prop :=
  (fun r => (v r : ZMod 2)) ∈ C

/-- Construction A membership in `(ℤ̂)^D` via the stage-2 projection. -/
def isConstructionAProfinite {D : ℕ} (C : Set (Fin D → ZMod 2))
    (x : Fin D → ProfiniteIntegers) : Prop :=
  (fun r => profiniteProj ⟨2, by decide⟩ (x r)) ∈ C

/-- Construction A membership in `(ℤ₂)^D` via the stage-1 projection `mod 2^1`. -/
def isConstructionATwoAdic {D : ℕ} (C : Set (Fin D → ZMod 2))
    (x : Fin D → TwoAdicSequence) : Prop :=
  (fun r => PrimePowerLimit.proj 2 1 (x r)) ∈ C

/-- Construction A membership descends equivalently to `ℤ̂` and `ℤ₂`. -/
theorem construction_a_descends_to_inverse_limit {D : ℕ} (C : Set (Fin D → ZMod 2))
    (v : Fin D → ℤ) :
    isConstructionALattice C v ↔
      isConstructionAProfinite C (fun r => intToProfinite (v r)) ∧
        isConstructionATwoAdic C (fun r => profiniteToTwoAdic (intToProfinite (v r))) := by
  have hp : (fun r => profiniteProj ⟨2, by decide⟩ (intToProfinite (v r))) =
      fun r => (v r : ZMod 2) := by
    ext1 r
    exact profinite_proj_int_to_profinite ⟨2, by decide⟩ (v r)
  have h2 : (fun r => PrimePowerLimit.proj 2 1 (profiniteToTwoAdic (intToProfinite (v r)))) =
      fun r => (v r : ZMod 2) := by
    ext1 r
    rw [profinite_to_two_adic_proj]
    exact profinite_proj_int_to_profinite ⟨2 ^ 1, pow_pos (by decide) 1⟩ (v r)
  unfold isConstructionALattice isConstructionAProfinite isConstructionATwoAdic
  rw [hp, h2]
  exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩

/-- Construction A membership descends through every even stage `2 ∣ m` of `ℤ̂`. -/
theorem construction_a_descends_even_stage {D : ℕ} (C : Set (Fin D → ZMod 2))
    (v : Fin D → ℤ) {m : ℕ+} (hm : 2 ∣ (m : ℕ)) :
    isConstructionALattice C v ↔
      (fun r => ZMod.castHom hm (ZMod 2) (profiniteProj m (intToProfinite (v r)))) ∈ C := by
  have heq : (fun r => ZMod.castHom hm (ZMod 2) (profiniteProj m (intToProfinite (v r)))) =
      fun r => (v r : ZMod 2) := by
    ext1 r
    rw [profinite_proj_int_to_profinite, map_intCast]
  unfold isConstructionALattice
  rw [heq]

private lemma zmod2_add_val (a b : ZMod 2) :
    ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - 2 * ((a.val : ℤ) * (b.val : ℤ)) := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma golay_dot_comm (x y : Fin 24 → ZMod 2) :
    golayDot x y = golayDot y x := by
  unfold golayDot
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

private lemma zmod2_doubly_even_add (x y : Fin 24 → ZMod 2)
    (hx : (∑ r : Fin 24, (x r).val) % 4 = 0)
    (hy : (∑ r : Fin 24, (y r).val) % 4 = 0)
    (hxy : golayDot x y = 0) :
    (∑ r : Fin 24, (x r + y r).val) % 4 = 0 := by
  rcases Nat.dvd_of_mod_eq_zero hx with ⟨a, ha⟩
  rcases Nat.dvd_of_mod_eq_zero hy with ⟨b, hb⟩
  have hwt_x : (∑ r : Fin 24, ((x r).val : ℤ)) = 4 * (a : ℤ) := by
    have hz := congrArg (Nat.cast (R := ℤ)) ha
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hz
  have hwt_y : (∑ r : Fin 24, ((y r).val : ℤ)) = 4 * (b : ℤ) := by
    have hz := congrArg (Nat.cast (R := ℤ)) hb
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hz
  have hdot_even : (2 : ℤ) ∣ ∑ r : Fin 24, ((x r).val : ℤ) * ((y r).val : ℤ) := by
    have hcast : ((∑ r : Fin 24, ((x r).val : ℤ) * ((y r).val : ℤ) : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sum]
      have hsum :
          (∑ r : Fin 24, ((((x r).val : ℤ) * ((y r).val : ℤ) : ℤ) : ZMod 2)) = golayDot x y := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]
      rw [hsum, hxy]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hcast
  have hwt_z :
      (∑ r : Fin 24, ((x r + y r).val : ℤ)) =
        (∑ r : Fin 24, ((x r).val : ℤ)) + (∑ r : Fin 24, ((y r).val : ℤ)) -
          2 * ∑ r : Fin 24, ((x r).val : ℤ) * ((y r).val : ℤ) := by
    calc
      ∑ r : Fin 24, ((x r + y r).val : ℤ)
          = ∑ r : Fin 24, (((x r).val : ℤ) + ((y r).val : ℤ) -
              2 * (((x r).val : ℤ) * ((y r).val : ℤ))) :=
            Finset.sum_congr rfl fun r _ => zmod2_add_val (x r) (y r)
      _ = (∑ r : Fin 24, (((x r).val : ℤ) + ((y r).val : ℤ))) -
            ∑ r : Fin 24, 2 * (((x r).val : ℤ) * ((y r).val : ℤ)) := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ r : Fin 24, ((x r).val : ℤ)) + (∑ r : Fin 24, ((y r).val : ℤ)) -
            2 * ∑ r : Fin 24, ((x r).val : ℤ) * ((y r).val : ℤ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  rcases hdot_even with ⟨c, hc⟩
  have hdiv4 : (4 : ℤ) ∣ ∑ r : Fin 24, ((x r + y r).val : ℤ) := by
    refine ⟨(a : ℤ) + (b : ℤ) - c, ?_⟩
    rw [hwt_z, hwt_x, hwt_y, hc]
    ring
  have hnat_div4 : 4 ∣ ∑ r : Fin 24, (x r + y r).val := by
    have hz : ((∑ r : Fin 24, (x r + y r).val : ℕ) : ℤ) =
        ∑ r : Fin 24, ((x r + y r).val : ℤ) := by
      simp only [Nat.cast_sum]
    rw [← hz] at hdiv4
    exact Int.ofNat_dvd.mp hdiv4
  exact Nat.mod_eq_zero_of_dvd hnat_div4

private lemma golay_sum_doubly_even_and_orth (s : Finset (Fin 12)) :
    let w : Fin 24 → ZMod 2 := fun r => ∑ i ∈ s, golayG i r
    (∑ r : Fin 24, (w r).val) % 4 = 0 ∧ ∀ j : Fin 12, golayDot w (golayG j) = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp [golayDot]
  | @insert i s his ih =>
      rcases ih with ⟨ih_wt, ih_orth⟩
      let w : Fin 24 → ZMod 2 := fun r => ∑ k ∈ s, golayG k r
      have hsum : (fun r : Fin 24 => ∑ k ∈ insert i s, golayG k r) =
          fun r => golayG i r + w r := by
        ext1 r
        exact Finset.sum_insert his
      constructor
      · rw [hsum]
        exact zmod2_doubly_even_add (golayG i) w
          (golay_generator_rows_doubly_even i) ih_wt
          (by rw [golay_dot_comm]; exact ih_orth i)
      · intro j
        rw [hsum]
        have hadd :
            golayDot (fun r => golayG i r + w r) (golayG j) =
              golayDot (golayG i) (golayG j) + golayDot w (golayG j) := by
          unfold golayDot
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => add_mul _ _ _
        rw [hadd, golay_generator_self_orthogonal i j, ih_orth j, add_zero]

private lemma golay_encode_doubly_even (m : Fin 12 → ZMod 2) :
    (∑ r : Fin 24, (golayEncode m r).val) % 4 = 0 := by
  classical
  let s : Finset (Fin 12) := Finset.univ.filter fun i => m i = 1
  have hcode : golayEncode m = fun r => ∑ i ∈ s, golayG i r := by
    ext1 r
    unfold golayEncode
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmi : m i = 0 ∨ m i = 1 := by
      have h2 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      exact h2 (m i)
    rcases hmi with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hcode]
  exact (golay_sum_doubly_even_and_orth s).1

private lemma int_emod_two_eq_zmod_val (z : ℤ) : z % 2 = ((z : ZMod 2).val : ℤ) := by
  have h01 : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h01 with h0 | h1
  · rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
    have hz : ((2 * k : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    rw [h0, hz, ZMod.val_zero, Nat.cast_zero]
  · have hk : z = 2 * (z / 2) + 1 := by omega
    have hz : (z : ZMod 2) = 1 := by
      conv_lhs => rw [hk]
      rw [Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, zero_add,
        Int.cast_one]
    rw [h1, hz, ZMod.val_one, Nat.cast_one]

/-- Golay Construction A vectors have squared norm divisible by 4 and descend into `ℤ̂`. -/
theorem golay_construction_a_norm_and_descent (v : Fin 24 → ℤ)
    (hv : isConstructionALattice (Set.range golayEncode) v) :
    (∑ r : Fin 24, v r ^ 2) ≡ 0 [ZMOD 4] ∧
      isConstructionAProfinite (Set.range golayEncode) (fun r => intToProfinite (v r)) := by
  rcases hv with ⟨m, hm⟩
  have hbit : (∑ r : Fin 24, v r % 2) ≡ 0 [ZMOD 4] := by
    have hsum_eq : (∑ r : Fin 24, v r % 2) = ∑ r : Fin 24, ((golayEncode m r).val : ℤ) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [int_emod_two_eq_zmod_val, congrFun hm r]
    rw [hsum_eq, Int.modEq_zero_iff_dvd]
    exact_mod_cast Nat.dvd_of_mod_eq_zero (golay_encode_doubly_even m)
  refine ⟨construction_a_norm_div_four v hbit, ?_⟩
  exact ((construction_a_descends_to_inverse_limit (Set.range golayEncode) v).mp ⟨m, hm⟩).1

/-- Construction B even-frame and odd-frame mod-16 norm congruences descend through
`profiniteProj ⟨16, _⟩` and `PrimePowerLimit.proj 2 4`. -/
theorem leech_construction_b_descends_mod_sixteen (x : Fin 24 → ℤ)
    (hx : ((∀ r : Fin 24, 2 ∣ x r) ∧ (∑ r : Fin 24, (x r / 2) % 2) ≡ 0 [ZMOD 4]) ∨
      ((∀ r : Fin 24, x r % 2 = 1) ∧ (∑ r : Fin 24, ((x r - 1) / 2) % 2) ≡ 0 [ZMOD 4] ∧
        (∑ r : Fin 24, x r) ≡ 4 [ZMOD 8])) :
    (∑ r : Fin 24, x r ^ 2) ≡ 0 [ZMOD 16] ∧
      (∑ r : Fin 24, (profiniteProj ⟨16, by decide⟩ (intToProfinite (x r))) ^ 2) = 0 ∧
      (∑ r : Fin 24,
        (PrimePowerLimit.proj 2 4 (profiniteToTwoAdic (intToProfinite (x r)))) ^ 2) = 0 := by
  have hmod16 : (∑ r : Fin 24, x r ^ 2) ≡ 0 [ZMOD 16] := by
    rcases hx with ⟨heven, hcode⟩ | ⟨hodd, hcode, hsum⟩
    · exact even_frame_sq_mod_sixteen x heven hcode
    · exact odd_frame_sq_mod_sixteen x hodd hcode hsum
  have hdvd : (16 : ℤ) ∣ ∑ r : Fin 24, x r ^ 2 := Int.modEq_zero_iff_dvd.mp hmod16
  have hzmod16 : (∑ r : Fin 24, (x r : ZMod 16) ^ 2) = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ r : Fin 24, x r ^ 2) 16).mpr hdvd
    simpa [Int.cast_sum, Int.cast_pow] using h0
  refine ⟨hmod16, ?_, ?_⟩
  · have hsum : (∑ r : Fin 24, (profiniteProj ⟨16, by decide⟩ (intToProfinite (x r))) ^ 2) =
        ∑ r : Fin 24, (x r : ZMod 16) ^ 2 :=
      Finset.sum_congr rfl fun r _ =>
        congrArg (· ^ 2) (profinite_proj_int_to_profinite ⟨16, by decide⟩ (x r))
    exact hsum.trans hzmod16
  · have hsum : (∑ r : Fin 24,
        (PrimePowerLimit.proj 2 4 (profiniteToTwoAdic (intToProfinite (x r)))) ^ 2) =
        ∑ r : Fin 24, (x r : ZMod 16) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hp := profinite_to_two_adic_proj 4 (intToProfinite (x r))
      have hq := profinite_proj_int_to_profinite ⟨2 ^ 4, pow_pos (by decide) 4⟩ (x r)
      exact congrArg (· ^ 2) (hp.trans hq)
    exact hsum.trans hzmod16

end ConstructionADescent

end InfoGeometry.PureMath.OzakiLimitDuality

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.OzakiLimitDuality.twoAdicSequenceEquivPadic2
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.profiniteToTwoAdic
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.prufer2ColimitEquivDyadicModInt
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.zmodRootsOfUnityEquiv
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.padic2ToPrufer2Dual
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.padic2ToDyadicModIntDual
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.prufer2DualEquivPadic2
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.dyadicModIntDualEquivPadic2
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.dyadicModIntDualHomeoPadic2
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.profiniteToRatModIntDual
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.ratModIntDualEquivProfinite
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.ratModIntDualHomeoProfinite
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.narain_colimit_embedding_injective
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.narain_colimit_embedding_preserves_witt
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.narain_colimit_orthogonal_compat
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.construction_a_descends_to_inverse_limit
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.construction_a_descends_even_stage
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.golay_construction_a_norm_and_descent
#print axioms InfoGeometry.PureMath.OzakiLimitDuality.leech_construction_b_descends_mod_sixteen
