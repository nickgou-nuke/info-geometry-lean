/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Constructions
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Combinatorics.BinaryCyclicGolayPolynomial
import InfoGeometry.Combinatorics.BinaryGolayRootField
import InfoGeometry.Combinatorics.BinaryGolayCyclotomicCosets
import InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge
import InfoGeometry.PureMath.GolayLeechNarain
import InfoGeometry.Combinatorics.BinaryPCGolayBridge
import InfoGeometry.Topology.KleinBrillouinBase
import InfoGeometry.Topology.KleinBottleOrbitQuotient
import InfoGeometry.Topology.KleinRealOperatorDescent
import InfoGeometry.PureMath.OzakiLimitDuality
import InfoGeometry.PureMath.ColimitLimitLatticeBridge
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Canonical.UHFInductiveColimitBoundaryTopology
import InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit

/-!
# Finite-Field Frobenius Galois Theory and Covering Galois Theory

Native Mathlib v4.36.0 formalization of four interrelated Galois / covering-space bridges:

1. **Part A — Finite-Field Frobenius Galois Theory for Golay `𝒢₂₄`:**
   * Frobenius Galois automorphism `golayFrobeniusAut : RootField ≃ₐ[ZMod 2] RootField`
     (`x ↦ x ^ 2`) of exact order `11`.
   * Factorization `(X ^ 23 - 1 : Polynomial (ZMod 2)) = (X - 1) * generator * checkPolynomial`,
     irreducibility of both degree-11 factors via `minpoly (ZMod 2) a` and `minpoly (ZMod 2) a⁻¹`,
     and linkage to the two 11-element mod-23 Frobenius orbits and the doubly-even
     self-orthogonal extended binary Golay code `𝒢₂₄`.

2. **Part B — `Gal(𝔽₄/𝔽₂) ≅ ℤ/2ℤ` and Conway's Hexacode:**
   * Native `F4 := GaloisField 2 2`, Frobenius involution `f4FrobeniusAut`, and
     `galF4OverF2EquivZMod2 : (F4 ≃ₐ[ZMod 2] F4) ≃* Multiplicative (ZMod 2)`.
   * Primitive generator `hexOmega` (`ω ^ 2 + ω + 1 = 0`), Conway's `[6, 3, 4]` Hexacode
     `hexacodeEncode`, injectivity, exact weight distribution `{0, 4, 6}` (minimum weight `4`),
     Hermitian self-orthogonality, `Gal(𝔽₄/𝔽₂)`-equivariant sheet-conjugation / parity-swap
     symmetry (`Equiv.swap 4 5`), and MOG 24-bit doubly-even lifting via `BinaryPCGolayBridge`.

3. **Part C — Klein Bottle Degree-2 Normal Galois Cover `Gal(T²/K²) ≅ ℤ/2ℤ`:**
   * Deck transformation group `KleinCoverDeckAut` over `quotientMap : BrillouinTorus → KleinBrillouinQuotient`.
   * Connected-clopen exhaustion (`klein_deck_exhaustion`) using `ConnectedSpace BrillouinTorus` and
     `T2Space BrillouinTorus`, yielding `galTorusKleinEquivZMod2 : KleinCoverDeckAut ≃* Multiplicative (ZMod 2)`,
     free action, cardinality-2 fibers, and descent correspondence with
     `KleinRealOperatorDescent.crosscapContinuousRingEquiv`.

4. **Part D — Cantor Space Pro-2 Odometer Limit `{0,1}^ℕ = varprojlim_k ℤ/2^kℤ`:**
   * Explicit homeomorphism `cantorBoundaryHomeoTwoAdicSequence : CantorBoundary ≃ₜ TwoAdicSequence`,
     composed with `prefixBoundaryLimitIso` and `twoAdicSequenceEquivPadic2` (`PadicInt 2`).
   * Bit-carry odometer `cantorCarryOdometer` intertwining `odometerStepTwoAdic` (`z ↦ z + 1`).
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.FiniteFieldCoveringGalois

/-! ## Part A: Finite-Field Frobenius Galois Theory for Golay `𝒢₂₄` -/

section GolayFrobeniusGalois

open InfoGeometry.Combinatorics.BinaryCyclicGolayPolynomial
open InfoGeometry.Combinatorics.BinaryGolayRootField
open InfoGeometry.Combinatorics.BinaryGolayCyclotomicCosets
open InfoGeometry.PureMath.GolayLeechNarain

open Classical in
noncomputable local instance : DecidableEq RootField := Classical.decEq RootField

/-- Frobenius Galois automorphism `σ(x) = x ^ 2` on the Golay splitting field `𝔽₂¹¹` over `𝔽₂`. -/
noncomputable def golayFrobeniusAut : RootField ≃ₐ[ZMod 2] RootField :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) RootField

@[simp]
theorem golay_frobenius_apply (x : RootField) : golayFrobeniusAut x = x ^ 2 := by
  rw [golayFrobeniusAut, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

theorem golay_root_field_finrank : Module.finrank (ZMod 2) RootField = 11 := by
  have hcard : Nat.card RootField = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) RootField :=
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := RootField)
  have hroot : Nat.card RootField = 2 ^ 11 := by
    rw [Nat.card_eq_fintype_card, rootField_card]
    norm_num
  have hz2 : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  rw [hroot, hz2] at hcard
  exact (Nat.pow_right_injective (by norm_num : 1 < 2) hcard).symm

theorem golay_frobenius_order : orderOf golayFrobeniusAut = 11 := by
  rw [golayFrobeniusAut, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, golay_root_field_finrank]

theorem golay_frobenius_pow_eleven : golayFrobeniusAut ^ 11 = 1 := by
  calc
    golayFrobeniusAut ^ 11 = golayFrobeniusAut ^ orderOf golayFrobeniusAut := by
      rw [golay_frobenius_order]
    _ = 1 := pow_orderOf_eq_one golayFrobeniusAut

theorem golay_frobenius_pow_apply (k : ℕ) (x : RootField) :
    (golayFrobeniusAut ^ k) x = x ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, golay_frobenius_apply, ih, pow_two, pow_succ, ← pow_add]
      congr 1
      omega

/-- Factorization `X ^ 23 - 1 = (X - 1) * g₁(X) * g₂(X)` over `𝔽₂ = ZMod 2`. -/
theorem x23_sub_one_factorization_f2 :
    (Polynomial.X ^ 23 - 1 : Polynomial (ZMod 2)) =
      (Polynomial.X - 1) * generator * checkPolynomial := by
  have hneg1 : -(1 : Polynomial (ZMod 2)) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← Polynomial.C_1, ← map_add]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, map_zero]
  rw [sub_eq_add_neg, sub_eq_add_neg, hneg1]
  exact generator_factorization.symm

private lemma golay_generator_degree_and_monic :
    generator.Monic ∧ generator.natDegree = 11 := by
  have hle10 : (10 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle6 : (6 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle5 : (5 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle4 : (4 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle2 : (2 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle0 : (0 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hdeg_le : generator.degree ≤ (11 : ℕ) := by
    unfold generator
    refine (Polynomial.degree_add_le _ _).trans (max_le ?_ (Polynomial.degree_X_pow_le 11))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 10).trans hle10))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 6).trans hle6))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 5).trans hle5))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 4).trans hle4))
    exact (Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.degree_one_le.trans hle0) ((Polynomial.degree_X_pow_le 2).trans hle2))
  have hcoeff11 : generator.coeff 11 = 1 := by
    simp [generator, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hdeg : generator.degree = (11 : ℕ) :=
    le_antisymm hdeg_le (Polynomial.le_degree_of_ne_zero (by rw [hcoeff11]; exact one_ne_zero))
  have hnat : generator.natDegree = 11 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  refine ⟨?_, hnat⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hcoeff11]

private lemma golay_check_degree_and_monic :
    checkPolynomial.Monic ∧ checkPolynomial.natDegree = 11 := by
  have hle9 : (9 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle7 : (7 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle6 : (6 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle5 : (5 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle1 : (1 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle0 : (0 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hdeg_le : checkPolynomial.degree ≤ (11 : ℕ) := by
    unfold checkPolynomial
    refine (Polynomial.degree_add_le _ _).trans (max_le ?_ (Polynomial.degree_X_pow_le 11))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 9).trans hle9))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 7).trans hle7))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 6).trans hle6))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 5).trans hle5))
    exact (Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.degree_one_le.trans hle0) (Polynomial.degree_X_le.trans hle1))
  have hcoeff11 : checkPolynomial.coeff 11 = 1 := by
    simp [checkPolynomial, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      Polynomial.coeff_X]
  have hdeg : checkPolynomial.degree = (11 : ℕ) :=
    le_antisymm hdeg_le (Polynomial.le_degree_of_ne_zero (by rw [hcoeff11]; exact one_ne_zero))
  have hnat : checkPolynomial.natDegree = 11 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  refine ⟨?_, hnat⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hcoeff11]

private lemma order23_root_minpoly_eq {a : RootField} (ha23 : orderOf a = 23)
    {p : Polynomial (ZMod 2)} (hp_monic : p.Monic) (hp_deg : p.natDegree = 11)
    (hp_root : Polynomial.eval₂ (algebraMap (ZMod 2) RootField) a p = 0) :
    minpoly (ZMod 2) a = p ∧ Irreducible p := by
  classical
  have ha_pow23 : a ^ 23 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [ha23])
  have ha_ne0 : a ≠ 0 := by
    intro h0
    rw [h0] at ha_pow23
    norm_num at ha_pow23
  let u : RootFieldˣ := Units.mk0 a ha_ne0
  have hu23 : orderOf u = 23 := by
    rw [← orderOf_units]
    exact ha23
  have hinj23 : Function.Injective (fun i : Fin 23 => a ^ (i : ℕ)) :=
    root_powers_injective u hu23
  have hinj11 : Function.Injective (fun k : Fin 11 => a ^ (2 ^ (k : ℕ))) := by
    intro i j hij
    have hi :=
      InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.power_eq_power_mod_twentyThree
        ha_pow23 (2 ^ (i : ℕ))
    have hj :=
      InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.power_eq_power_mod_twentyThree
        ha_pow23 (2 ^ (j : ℕ))
    have hpow :
        a ^ (InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.frobeniusExponent i : ℕ) =
          a ^ (InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.frobeniusExponent j : ℕ) := by
      calc
        a ^ (InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.frobeniusExponent i : ℕ)
            = a ^ (2 ^ (i : ℕ)) := hi.symm
        _ = a ^ (2 ^ (j : ℕ)) := hij
        _ = a ^ (InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.frobeniusExponent j : ℕ) :=
            hj
    exact InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.frobeniusExponent_injective
      (hinj23 hpow)
  let orbit : Finset RootField :=
    Finset.image (fun k : Fin 11 => a ^ (2 ^ (k : ℕ))) (Finset.univ : Finset (Fin 11))
  have horbit_card : orbit.card = 11 := by
    rw [Finset.card_image_of_injective _ hinj11, Finset.card_fin]
  have hint : IsIntegral (ZMod 2) a := Algebra.IsIntegral.isIntegral a
  have hmin_ne0 : minpoly (ZMod 2) a ≠ 0 := minpoly.ne_zero hint
  have hmap_ne0 :
      Polynomial.map (algebraMap (ZMod 2) RootField) (minpoly (ZMod 2) a) ≠ 0 :=
    Polynomial.map_ne_zero hmin_ne0
  have horbit_sub :
      orbit ⊆ (Polynomial.map (algebraMap (ZMod 2) RootField) (minpoly (ZMod 2) a)).roots.toFinset := by
    intro x hx
    dsimp [orbit] at hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne0, Polynomial.IsRoot,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    rw [← golay_frobenius_pow_apply (k : ℕ) a]
    have haeval : Polynomial.aeval ((golayFrobeniusAut ^ (k : ℕ)) a) (minpoly (ZMod 2) a) =
        (golayFrobeniusAut ^ (k : ℕ)) (Polynomial.aeval a (minpoly (ZMod 2) a)) := by
      rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply]
      rfl
    rw [haeval, minpoly.aeval, map_zero]
  have hcard_le : 11 ≤ (minpoly (ZMod 2) a).natDegree := by
    calc
      11 = orbit.card := horbit_card.symm
      _ ≤ (Polynomial.map (algebraMap (ZMod 2) RootField) (minpoly (ZMod 2) a)).roots.toFinset.card :=
          Finset.card_le_card horbit_sub
      _ ≤ (Polynomial.map (algebraMap (ZMod 2) RootField) (minpoly (ZMod 2) a)).roots.card :=
          Multiset.toFinset_card_le _
      _ ≤ (Polynomial.map (algebraMap (ZMod 2) RootField) (minpoly (ZMod 2) a)).natDegree :=
          Polynomial.card_roots' _
      _ = (minpoly (ZMod 2) a).natDegree := Polynomial.natDegree_map_eq_of_injective
          (RingHom.injective (algebraMap (ZMod 2) RootField)) _
  have hdvd : minpoly (ZMod 2) a ∣ p := by
    apply minpoly.dvd
    simpa [Polynomial.aeval_def] using hp_root
  have hmin_eq : minpoly (ZMod 2) a = p := by
    rcases hdvd with ⟨q, hq⟩
    have hm_min : (minpoly (ZMod 2) a).Monic := minpoly.monic hint
    have hq_monic : q.Monic := hm_min.of_mul_monic_left (hq ▸ hp_monic)
    have hq_ne0 : q ≠ 0 := hq_monic.ne_zero
    have hdeg_mul : p.natDegree = (minpoly (ZMod 2) a).natDegree + q.natDegree := by
      rw [hq]
      exact Polynomial.natDegree_mul hm_min.ne_zero hq_ne0
    rw [hp_deg] at hdeg_mul
    have hq_deg : q.natDegree = 0 := by omega
    have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
    rw [hq, hq_one, mul_one]
  refine ⟨hmin_eq, ?_⟩
  rw [← hmin_eq]
  exact minpoly.irreducible hint

/-- Both degree-11 factors `generator` and `checkPolynomial` of `X^23 - 1` over `𝔽₂`
are irreducible, realized as minimal polynomials of `a` and `a⁻¹` in `𝔽₂¹¹`. -/
theorem golay_generator_and_check_irreducible :
    Irreducible generator ∧ Irreducible checkPolynomial := by
  obtain ⟨a, ha⟩ := exists_generator_root
  have hchar : (1 : RootField) + 1 = 0 := by
    have hbase : (1 : F₂) + 1 = 0 := by decide
    simpa only [map_add, map_zero, map_one] using congrArg (algebraMap F₂ RootField) hbase
  have hneg1 : -(1 : RootField) = 1 := neg_eq_iff_add_eq_zero.mpr hchar
  have ha23_pow : a ^ 23 = 1 := by
    rcases generator_dvd_x23_add_one with ⟨q, hq⟩
    have heval : Polynomial.eval₂ (algebraMap F₂ RootField) a (Polynomial.X ^ 23 + 1) = 0 := by
      rw [hq, Polynomial.eval₂_mul, ha, zero_mul]
    have hpow' : a ^ 23 + 1 = 0 := by
      simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X] using heval
    simpa [hneg1] using eq_neg_of_add_eq_zero_left hpow'
  have ha_ne1 : a ≠ 1 := by
    intro h1
    rw [h1] at ha
    have ha' : (1 : RootField) + 1 + 1 + 1 + 1 + 1 + 1 = 0 := by
      simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, generator] using ha
    have hsum : (1 : RootField) + 1 + 1 + 1 + 1 + 1 + 1 = 1 := by simp [hchar]
    rw [hsum] at ha'
    exact one_ne_zero ha'
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have ha_ord : orderOf a = 23 := (orderOf_eq_prime_iff).2 ⟨ha23_pow, ha_ne1⟩
  have ha_ne0 : a ≠ 0 := by
    intro h0
    rw [h0] at ha23_pow
    norm_num at ha23_pow
  have hgen_irr := (order23_root_minpoly_eq ha_ord golay_generator_degree_and_monic.1
    golay_generator_degree_and_monic.2 ha).2
  let b : RootField := a⁻¹
  have hb23_pow : b ^ 23 = 1 := by
    dsimp [b]
    rw [inv_pow, ha23_pow, inv_one]
  have hb_ne1 : b ≠ 1 := by
    intro h1
    apply ha_ne1
    have := congrArg Inv.inv h1
    simpa [b] using this
  have hb_ord : orderOf b = 23 := (orderOf_eq_prime_iff).2 ⟨hb23_pow, hb_ne1⟩
  have hb_root : Polynomial.eval₂ (algebraMap F₂ RootField) b checkPolynomial = 0 := by
    have hgen_expand :
        1 + a ^ 2 + a ^ 4 + a ^ 5 + a ^ 6 + a ^ 10 + a ^ 11 = 0 := by
      simpa [generator, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X] using ha
    have hmul : b ^ 11 * (1 + a ^ 2 + a ^ 4 + a ^ 5 + a ^ 6 + a ^ 10 + a ^ 11) = 0 := by
      rw [hgen_expand, mul_zero]
    have hcheck_expand :
        Polynomial.eval₂ (algebraMap F₂ RootField) b checkPolynomial =
          1 + b + b ^ 5 + b ^ 6 + b ^ 7 + b ^ 9 + b ^ 11 := by
      simp [checkPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rw [hcheck_expand]
    have hb_inv_a : b * a = 1 := inv_mul_cancel₀ ha_ne0
    have hrel :
        b ^ 11 * (1 + a ^ 2 + a ^ 4 + a ^ 5 + a ^ 6 + a ^ 10 + a ^ 11) =
          1 + b + b ^ 5 + b ^ 6 + b ^ 7 + b ^ 9 + b ^ 11 := by
      have hpow1 : b ^ 11 * a ^ 11 = 1 := by rw [← mul_pow, hb_inv_a, one_pow]
      have hpow2 : b ^ 11 * a ^ 10 = b := by
        calc
          b ^ 11 * a ^ 10 = b * (b ^ 10 * a ^ 10) := by ring
          _ = b * (b * a) ^ 10 := by rw [mul_pow]
          _ = b := by rw [hb_inv_a, one_pow, mul_one]
      have hpow3 : b ^ 11 * a ^ 6 = b ^ 5 := by
        calc
          b ^ 11 * a ^ 6 = b ^ 5 * (b ^ 6 * a ^ 6) := by ring
          _ = b ^ 5 * (b * a) ^ 6 := by rw [mul_pow]
          _ = b ^ 5 := by rw [hb_inv_a, one_pow, mul_one]
      have hpow4 : b ^ 11 * a ^ 5 = b ^ 6 := by
        calc
          b ^ 11 * a ^ 5 = b ^ 6 * (b ^ 5 * a ^ 5) := by ring
          _ = b ^ 6 * (b * a) ^ 5 := by rw [mul_pow]
          _ = b ^ 6 := by rw [hb_inv_a, one_pow, mul_one]
      have hpow5 : b ^ 11 * a ^ 4 = b ^ 7 := by
        calc
          b ^ 11 * a ^ 4 = b ^ 7 * (b ^ 4 * a ^ 4) := by ring
          _ = b ^ 7 * (b * a) ^ 4 := by rw [mul_pow]
          _ = b ^ 7 := by rw [hb_inv_a, one_pow, mul_one]
      have hpow6 : b ^ 11 * a ^ 2 = b ^ 9 := by
        calc
          b ^ 11 * a ^ 2 = b ^ 9 * (b ^ 2 * a ^ 2) := by ring
          _ = b ^ 9 * (b * a) ^ 2 := by rw [mul_pow]
          _ = b ^ 9 := by rw [hb_inv_a, one_pow, mul_one]
      calc
        b ^ 11 * (1 + a ^ 2 + a ^ 4 + a ^ 5 + a ^ 6 + a ^ 10 + a ^ 11)
            = b ^ 11 + b ^ 11 * a ^ 2 + b ^ 11 * a ^ 4 + b ^ 11 * a ^ 5 +
                b ^ 11 * a ^ 6 + b ^ 11 * a ^ 10 + b ^ 11 * a ^ 11 := by ring
        _ = b ^ 11 + b ^ 9 + b ^ 7 + b ^ 6 + b ^ 5 + b + 1 := by
            rw [hpow6, hpow5, hpow4, hpow3, hpow2, hpow1]
        _ = 1 + b + b ^ 5 + b ^ 6 + b ^ 7 + b ^ 9 + b ^ 11 := by ring
    rw [← hrel, hmul]
  have hchk_irr := (order23_root_minpoly_eq hb_ord golay_check_degree_and_monic.1
    golay_check_degree_and_monic.2 hb_root).2
  exact ⟨hgen_irr, hchk_irr⟩

/-- Unified Golay Frobenius Galois theorem: the two 11-element mod-23 Frobenius orbits,
the 11-element Galois orbit of a primitive 23rd root of `generator`, and the doubly-even
self-orthogonal extended binary Golay code `𝒢₂₄`. -/
theorem golay_two_eleven_orbits_and_code :
    (quadraticResidueCoset.card = 11 ∧ nonResidueCoset.card = 11 ∧
      Disjoint quadraticResidueCoset nonResidueCoset ∧
      quadraticResidueCoset ∪ nonResidueCoset = Finset.Icc 1 22) ∧
    (∃ a : RootField, orderOf a = 23 ∧
      Polynomial.eval₂ (algebraMap F₂ RootField) a generator = 0 ∧
      (InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.generatorFrobeniusOrbit a).card = 11 ∧
      (∀ x ∈ InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.generatorFrobeniusOrbit a,
        Polynomial.eval₂ (algebraMap F₂ RootField) x generator = 0) ∧
      (∀ k : Fin 11,
        (golayFrobeniusAut ^ (k : ℕ)) a ∈
          InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.generatorFrobeniusOrbit a)) ∧
    ((∀ i : Fin 12, (∑ k : Fin 24, (golayG i k).val) % 4 = 0) ∧
      (∀ m₁ m₂ : Fin 12 → ZMod 2, golayDot (golayEncode m₁) (golayEncode m₂) = 0) ∧
      Function.Injective golayEncode) := by
  refine ⟨⟨quadraticResidueCoset_card, nonResidueCoset_card, cosets_disjoint,
    cosets_cover_nonzero_mod_23⟩, ?_,
    ⟨golay_generator_rows_doubly_even, golay_code_self_orthogonal, golay_encode_injective⟩⟩
  obtain ⟨a, ha⟩ := exists_generator_root
  have hchar : (1 : RootField) + 1 = 0 := by
    have hbase : (1 : F₂) + 1 = 0 := by decide
    simpa only [map_add, map_zero, map_one] using congrArg (algebraMap F₂ RootField) hbase
  have hneg1 : -(1 : RootField) = 1 := neg_eq_iff_add_eq_zero.mpr hchar
  have ha23 : a ^ 23 = 1 := by
    rcases generator_dvd_x23_add_one with ⟨q, hq⟩
    have heval : Polynomial.eval₂ (algebraMap F₂ RootField) a (Polynomial.X ^ 23 + 1) = 0 := by
      rw [hq, Polynomial.eval₂_mul, ha, zero_mul]
    have hpow' : a ^ 23 + 1 = 0 := by
      simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X] using heval
    simpa [hneg1] using eq_neg_of_add_eq_zero_left hpow'
  have ha_ne1 : a ≠ 1 := by
    intro h1
    rw [h1] at ha
    have ha' : (1 : RootField) + 1 + 1 + 1 + 1 + 1 + 1 = 0 := by
      simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, generator] using ha
    have hsum : (1 : RootField) + 1 + 1 + 1 + 1 + 1 + 1 = 1 := by simp [hchar]
    rw [hsum] at ha'
    exact one_ne_zero ha'
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have ha_ord : orderOf a = 23 := (orderOf_eq_prime_iff).2 ⟨ha23, ha_ne1⟩
  have ha_ne0 : a ≠ 0 := by
    intro h0
    rw [h0] at ha23
    norm_num at ha23
  let u : RootFieldˣ := Units.mk0 a ha_ne0
  have hu_ord : orderOf u = 23 := by
    rw [← orderOf_units]
    exact ha_ord
  have hinj : Function.Injective (fun i : Fin 23 => a ^ (i : ℕ)) :=
    root_powers_injective u hu_ord
  refine ⟨a, ha_ord, ha,
    InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.generatorFrobeniusOrbit_card_of_power_injective
      ha23 hinj, ?_, ?_⟩
  · intro x hx
    exact InfoGeometry.Combinatorics.BinaryGolayFrobeniusQRBridge.generatorFrobeniusOrbit_mem_generatorRoots
      ha hx
  · intro k
    rw [golay_frobenius_pow_apply]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

end GolayFrobeniusGalois

/-! ## Part B: `Gal(𝔽₄/𝔽₂) ≅ ℤ/2ℤ` and Conway's Hexacode -/

section F4HexacodeGalois

open InfoGeometry.Combinatorics.BinaryPCGolayBridge

/-- Native 4-element finite field `𝔽₄` over `𝔽₂ = ZMod 2`. -/
abbrev F4 : Type := GaloisField 2 2

open Classical in
noncomputable local instance : DecidableEq F4 := Classical.decEq F4

/-- Frobenius Galois automorphism `x ↦ x ^ 2` of `𝔽₄` over `𝔽₂`. -/
noncomputable def f4FrobeniusAut : F4 ≃ₐ[ZMod 2] F4 :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F4

@[simp]
theorem f4_frobenius_apply (x : F4) : f4FrobeniusAut x = x ^ 2 := by
  rw [f4FrobeniusAut, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]

theorem f4_finrank : Module.finrank (ZMod 2) F4 = 2 :=
  GaloisField.finrank 2 (by norm_num)

theorem f4_card : Nat.card F4 = 4 := by
  rw [GaloisField.card 2 2 (by norm_num)]
  norm_num

theorem f4_frobenius_order : orderOf f4FrobeniusAut = 2 := by
  rw [f4FrobeniusAut, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, f4_finrank]

theorem f4_frobenius_sq : f4FrobeniusAut ^ 2 = 1 := by
  calc
    f4FrobeniusAut ^ 2 = f4FrobeniusAut ^ orderOf f4FrobeniusAut := by rw [f4_frobenius_order]
    _ = 1 := pow_orderOf_eq_one f4FrobeniusAut

theorem f4_frobenius_ne_one : f4FrobeniusAut ≠ 1 := by
  intro h
  have hord := f4_frobenius_order
  rw [h, orderOf_one] at hord
  norm_num at hord

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨n, hn⟩
  interval_cases n
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def zmod2ToGalF4 : Multiplicative (ZMod 2) →* (F4 ≃ₐ[ZMod 2] F4) where
  toFun n := f4FrobeniusAut ^ (Multiplicative.toAdd n).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul]
    have h0v : (0 : ZMod 2).val = 0 := rfl
    have h1v : (1 : ZMod 2).val = 1 := rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hsq : f4FrobeniusAut * f4FrobeniusAut = 1 := by
      simpa [pow_two] using f4_frobenius_sq
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
      rw [ha, hb]
    · simp [h0v]
    · simp [h0v, h1v]
    · simp [h0v, h1v]
    · rw [h11, h0v, h1v, pow_zero, pow_one, hsq]

private theorem zmod2ToGalF4_bijective : Function.Bijective zmod2ToGalF4 := by
  constructor
  · intro a b hab
    apply Multiplicative.toAdd.injective
    change f4FrobeniusAut ^ (Multiplicative.toAdd a).val =
      f4FrobeniusAut ^ (Multiplicative.toAdd b).val at hab
    have h0v : (0 : ZMod 2).val = 0 := rfl
    have h1v : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
      rw [ha, hb] at hab ⊢
    · exfalso
      rw [h0v, h1v, pow_zero, pow_one] at hab
      exact f4_frobenius_ne_one hab.symm
    · exfalso
      rw [h0v, h1v, pow_zero, pow_one] at hab
      exact f4_frobenius_ne_one hab
  · intro σ
    have hbij := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2) F4
    obtain ⟨m, hm⟩ := hbij.2 σ
    let k : ZMod 2 := (m.val : ZMod 2)
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    change f4FrobeniusAut ^ k.val = σ
    have hmk : m.val = k.val := by
      have hm_lt : m.val < 2 := by
        simpa [f4_finrank] using m.isLt
      dsimp [k]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
    rw [← hmk]
    simpa [f4FrobeniusAut] using hm

/-- Explicit group isomorphism `Gal(𝔽₄/𝔽₂) ≃* ℤ/2ℤ`. -/
noncomputable def galF4OverF2EquivZMod2 :
    (F4 ≃ₐ[ZMod 2] F4) ≃* Multiplicative (ZMod 2) :=
  (MulEquiv.ofBijective zmod2ToGalF4 zmod2ToGalF4_bijective).symm

theorem gal_f4_over_f2_card : Nat.card (F4 ≃ₐ[ZMod 2] F4) = 2 := by
  rw [Nat.card_congr galF4OverF2EquivZMod2.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

theorem exists_hex_omega :
    ∃ ω : F4, ω ≠ 1 ∧ ω ^ 3 = 1 ∧ ω ^ 2 + ω + 1 = 0 ∧ f4FrobeniusAut ω = ω ^ 2 := by
  have hucard : Nat.card F4ˣ = 3 := by
    rw [Nat.card_units, f4_card]
  let : Fintype F4ˣ := Fintype.ofFinite F4ˣ
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := F4ˣ) 3
    (by rw [← Nat.card_eq_fintype_card, hucard])
  refine ⟨(u : F4), ?_, ?_, ?_, f4_frobenius_apply (u : F4)⟩
  · intro h1
    have hu1 : u = 1 := Units.ext (show ((u : F4)) = ((1 : F4ˣ) : F4) from h1)
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  · have hord : orderOf (u : F4) = 3 := by
      rw [orderOf_units]
      exact hu
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hord])
  · have hne1 : (u : F4) ≠ 1 := by
      intro h1
      have hu1 : u = 1 := Units.ext (show ((u : F4)) = ((1 : F4ˣ) : F4) from h1)
      rw [hu1, orderOf_one] at hu
      norm_num at hu
    have hpow3 : (u : F4) ^ 3 = 1 := by
      have hord : orderOf (u : F4) = 3 := by
        rw [orderOf_units]
        exact hu
      exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hord])
    have hfac : ((u : F4) - 1) * ((u : F4) ^ 2 + (u : F4) + 1) = 0 := by
      calc
        ((u : F4) - 1) * ((u : F4) ^ 2 + (u : F4) + 1) = (u : F4) ^ 3 - 1 := by ring
        _ = 0 := by rw [hpow3, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

/-- Chosen primitive cube root of unity `ω ∈ 𝔽₄ \ 𝔽₂` satisfying `ω ^ 2 + ω + 1 = 0`. -/
noncomputable def hexOmega : F4 :=
  Classical.choose exists_hex_omega

theorem hex_omega_ne_one : hexOmega ≠ 1 :=
  (Classical.choose_spec exists_hex_omega).1

theorem hex_omega_cube : hexOmega ^ 3 = 1 :=
  (Classical.choose_spec exists_hex_omega).2.1

theorem hex_omega_minimal_poly : hexOmega ^ 2 + hexOmega + 1 = 0 :=
  (Classical.choose_spec exists_hex_omega).2.2.1

theorem f4_frobenius_hex_omega : f4FrobeniusAut hexOmega = hexOmega ^ 2 :=
  (Classical.choose_spec exists_hex_omega).2.2.2

/-- Generator encoding map for Conway's `[6, 3, 4]` Hexacode over `𝔽₄`. -/
noncomputable def hexacodeEncode (ω : F4) : (Fin 3 → F4) →+ (Fin 6 → F4) where
  toFun c :=
    ![c 0, c 1, c 2, c 0 + c 1 + c 2, c 0 + c 1 * ω + c 2 * ω ^ 2, c 0 + c 1 * ω ^ 2 + c 2 * ω]
  map_zero' := by
    ext i
    fin_cases i <;> simp
  map_add' c₁ c₂ := by
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring

theorem hexacode_encode_injective (ω : F4) : Function.Injective (hexacodeEncode ω) := by
  intro c₁ c₂ h
  ext j
  fin_cases j
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2

/-- Hamming weight of a 6-coordinate `𝔽₄`-word. -/
noncomputable def hexacodeWeight (v : Fin 6 → F4) : ℕ :=
  (Finset.univ.filter (fun i : Fin 6 => v i ≠ 0)).card

private lemma f4_two_eq_zero : (2 : F4) = 0 := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  have hm := congrArg (algebraMap (ZMod 2) F4) h2
  rw [map_natCast, map_zero] at hm
  exact hm

private lemma f4_cube_eq_one_of_ne_zero {x : F4} (hx : x ≠ 0) : x ^ 3 = 1 := by
  let : Fintype F4 := Fintype.ofFinite F4
  have hcard : Fintype.card F4 = 4 := by
    rw [Fintype.card_eq_nat_card, f4_card]
  have hpow4 : x ^ 4 = x := by
    simpa [hcard] using FiniteField.pow_card x
  have hmul : x * x ^ 3 = x * 1 := by
    calc
      x * x ^ 3 = x ^ 4 := by ring
      _ = x := hpow4
      _ = x * 1 := by ring
  exact mul_left_cancel₀ hx hmul

private lemma f4_sq_add_mul_add_sq_eq_zero {x y : F4} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    x ^ 2 + x * y + y ^ 2 = 0 := by
  have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by
    calc
      (x - y) * (x ^ 2 + x * y + y ^ 2) = x ^ 3 - y ^ 3 := by ring
      _ = 1 - 1 := by rw [f4_cube_eq_one_of_ne_zero hx, f4_cube_eq_one_of_ne_zero hy]
      _ = 0 := sub_self 1
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hxy)

private lemma f4_omega_ne_zero {ω : F4} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 0 := by
  intro h0
  rw [h0] at hω
  norm_num at hω

private lemma f4_omega_ne_one {ω : F4} (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 1 := by
  intro h1
  rw [h1, one_pow] at hω
  have h3 : (1 : F4) + 1 + 1 = 1 := by
    calc
      (1 : F4) + 1 + 1 = (2 : F4) + 1 := by ring
      _ = 0 + 1 := by rw [f4_two_eq_zero]
      _ = 1 := zero_add 1
  rw [h3] at hω
  exact one_ne_zero hω

private lemma f4_omega_cube {ω : F4} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 :=
  f4_cube_eq_one_of_ne_zero (f4_omega_ne_zero hω)

private lemma hexacode_weight_eq_sum (v : Fin 6 → F4) :
    hexacodeWeight v = ∑ i : Fin 6, if v i = 0 then 0 else 1 := by
  unfold hexacodeWeight
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : v i = 0 <;> simp [h]

private lemma hexacode_pair_one_zero (a b ω : F4) (ha : a ≠ 0) (hb : b ≠ 0)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (if a + b = 0 then 0 else 1) + (if a + b * ω = 0 then 0 else 1) +
      (if a + b * ω ^ 2 = 0 then 0 else 1) = 2 := by
  have hω0 : ω ≠ 0 := f4_omega_ne_zero hω
  have hω1 : ω ≠ 1 := f4_omega_ne_one hω
  have hω3 : ω ^ 3 = 1 := f4_omega_cube hω
  have hneg : ∀ x : F4, -x = x := fun x => by
    apply neg_eq_iff_add_eq_zero.mpr
    calc
      x + x = (2 : F4) * x := by ring
      _ = 0 := by rw [f4_two_eq_zero, zero_mul]
  have hprod : (a + b) * (a + b * ω) * (a + b * ω ^ 2) = 0 := by
    have hfac : (a + b) * (a + b * ω) * (a + b * ω ^ 2) = a ^ 3 + b ^ 3 := by
      calc
        (a + b) * (a + b * ω) * (a + b * ω ^ 2)
            = a ^ 3 + a ^ 2 * b * (1 + ω + ω ^ 2) +
                a * b ^ 2 * (ω + ω ^ 2 + ω ^ 3) + b ^ 3 * ω ^ 3 := by ring
        _ = a ^ 3 + a ^ 2 * b * (ω ^ 2 + ω + 1) +
                a * b ^ 2 * (ω ^ 3 + ω ^ 2 + ω) + b ^ 3 * ω ^ 3 := by ring
        _ = a ^ 3 + 0 + 0 + b ^ 3 * 1 := by
            rw [hω, hω3]
            have hsum0 : (1 : F4) + ω ^ 2 + ω = 0 := by
              calc
                (1 : F4) + ω ^ 2 + ω = ω ^ 2 + ω + 1 := by ring
                _ = 0 := hω
            rw [hsum0]
            ring
        _ = a ^ 3 + b ^ 3 := by ring
    rw [hfac, f4_cube_eq_one_of_ne_zero ha, f4_cube_eq_one_of_ne_zero hb]
    exact by
      calc
        (1 : F4) + 1 = (2 : F4) := by ring
        _ = 0 := f4_two_eq_zero
  have hd1 : a + b ≠ a + b * ω := by
    intro heq
    have h0 : b * (1 - ω) = 0 := by
      calc
        b * (1 - ω) = (a + b) - (a + b * ω) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    rcases mul_eq_zero.mp h0 with hb0 | h1ω
    · exact hb hb0
    · exact hω1 (sub_eq_zero.mp h1ω).symm
  have hd2 : a + b ≠ a + b * ω ^ 2 := by
    intro heq
    have h0 : b * (1 - ω ^ 2) = 0 := by
      calc
        b * (1 - ω ^ 2) = (a + b) - (a + b * ω ^ 2) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    rcases mul_eq_zero.mp h0 with hb0 | h1ω2
    · exact hb hb0
    · have hsq1 : ω ^ 2 = 1 := (sub_eq_zero.mp h1ω2).symm
      have hω1_eq : ω = 1 := by
        calc
          ω = ω * 1 := (mul_one ω).symm
          _ = ω * ω ^ 2 := by rw [hsq1]
          _ = ω ^ 3 := by ring
          _ = 1 := hω3
      exact hω1 hω1_eq
  have hd3 : a + b * ω ≠ a + b * ω ^ 2 := by
    intro heq
    have h0 : b * ω * (1 - ω) = 0 := by
      calc
        b * ω * (1 - ω) = (a + b * ω) - (a + b * ω ^ 2) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    rcases mul_eq_zero.mp h0 with hbω | h1ω
    · rcases mul_eq_zero.mp hbω with hb0 | hω0'
      · exact hb hb0
      · exact hω0 hω0'
    · exact hω1 (sub_eq_zero.mp h1ω).symm
  rcases mul_eq_zero.mp hprod with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have h2ne : a + b * ω ≠ 0 := by intro h; rw [h1, h] at hd1; exact hd1 rfl
      have h3ne : a + b * ω ^ 2 ≠ 0 := by intro h; rw [h1, h] at hd2; exact hd2 rfl
      simp only [h1, ↓reduceIte, h2ne, h3ne]
    · have h1ne : a + b ≠ 0 := by intro h; rw [h, h2] at hd1; exact hd1 rfl
      have h3ne : a + b * ω ^ 2 ≠ 0 := by intro h; rw [h2, h] at hd3; exact hd3 rfl
      simp only [h1ne, ↓reduceIte, h2, h3ne]
  · have h1ne : a + b ≠ 0 := by intro h; rw [h, h3] at hd2; exact hd2 rfl
    have h2ne : a + b * ω ≠ 0 := by intro h; rw [h, h3] at hd3; exact hd3 rfl
    simp only [h1ne, ↓reduceIte, h2ne, h3]

/-- Weight spectrum of Conway's Hexacode: every codeword has Hamming weight `0`, `4`, or `6`. -/
theorem hexacode_weight_distribution (ω : F4) (hω : ω ^ 2 + ω + 1 = 0) (c : Fin 3 → F4) :
    hexacodeWeight (hexacodeEncode ω c) = 0 ∨
      hexacodeWeight (hexacodeEncode ω c) = 4 ∨
      hexacodeWeight (hexacodeEncode ω c) = 6 := by
  have hω0 : ω ≠ 0 := f4_omega_ne_zero hω
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hω3 : ω ^ 3 = 1 := f4_omega_cube hω
  have hω4 : ω ^ 4 = ω := by
    calc
      ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have hneg_all : ∀ x : F4, -x = x := fun x => by
    apply neg_eq_iff_add_eq_zero.mpr
    calc
      x + x = (2 : F4) * x := by ring
      _ = 0 := by rw [f4_two_eq_zero, zero_mul]
  have h1ω : 1 + ω = ω ^ 2 := by
    calc
      1 + ω = 1 + ω + (ω ^ 2 + ω + 1) := by rw [hω, add_zero]
      _ = ω ^ 2 + (2 : F4) * ω + (2 : F4) := by ring
      _ = ω ^ 2 := by rw [f4_two_eq_zero]; ring
  have h1ω2 : 1 + ω ^ 2 = ω := by
    calc
      1 + ω ^ 2 = 1 + ω ^ 2 + (ω ^ 2 + ω + 1) := by rw [hω, add_zero]
      _ = ω + (2 : F4) * ω ^ 2 + (2 : F4) := by ring
      _ = ω := by rw [f4_two_eq_zero]; ring
  have hωω2 : ω + ω ^ 2 = 1 := by
    calc
      ω + ω ^ 2 = (ω ^ 2 + ω + 1) - 1 := by ring
      _ = -1 := by rw [hω, zero_sub]
      _ = 1 := hneg_all 1
  have hsum :
      hexacodeWeight (hexacodeEncode ω c) =
        (if c 0 = 0 then 0 else 1) + (if c 1 = 0 then 0 else 1) + (if c 2 = 0 then 0 else 1) +
        (if c 0 + c 1 + c 2 = 0 then 0 else 1) +
        (if c 0 + c 1 * ω + c 2 * ω ^ 2 = 0 then 0 else 1) +
        (if c 0 + c 1 * ω ^ 2 + c 2 * ω = 0 then 0 else 1) := by
    rw [hexacode_weight_eq_sum, Fin.sum_univ_six]
    simp only [hexacodeEncode, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
  rw [hsum]
  by_cases h0 : c 0 = 0 <;> by_cases h1 : c 1 = 0 <;> by_cases h2 : c 2 = 0
  · simp [h0, h1, h2]
  · simp [h0, h1, h2, mul_ne_zero h2 hω2, mul_ne_zero h2 hω0]
  · simp [h0, h1, h2, mul_ne_zero h1 hω0, mul_ne_zero h1 hω2]
  · have hp := hexacode_pair_one_zero (c 1) (c 2) ω h1 h2 hω
    have h4 : (if c 1 + c 2 = 0 then 0 else 1) +
        (if c 1 * ω + c 2 * ω ^ 2 = 0 then 0 else 1) +
        (if c 1 * ω ^ 2 + c 2 * ω = 0 then 0 else 1) = 2 := by
      have heq1 : (c 1 * ω + c 2 * ω ^ 2 = 0) ↔ (c 1 + c 2 * ω = 0) := by
        have hm : c 1 * ω + c 2 * ω ^ 2 = ω * (c 1 + c 2 * ω) := by ring
        rw [hm, mul_eq_zero]
        simp [hω0]
      have heq2 : (c 1 * ω ^ 2 + c 2 * ω = 0) ↔ (c 1 + c 2 * ω ^ 2 = 0) := by
        have hm : c 1 * ω ^ 2 + c 2 * ω = ω ^ 2 * (c 1 + c 2 * ω ^ 2) := by
          calc
            c 1 * ω ^ 2 + c 2 * ω = c 1 * ω ^ 2 + c 2 * ω ^ 4 := by rw [hω4]
            _ = ω ^ 2 * (c 1 + c 2 * ω ^ 2) := by ring
        rw [hm, mul_eq_zero]
        simp [hω2]
      simpa [heq1, heq2] using hp
    right; left
    simp only [h0, ↓reduceIte, h1, h2, zero_add]
    omega
  · simp [h0, h1, h2]
  · have hp := hexacode_pair_one_zero (c 0) (c 2) ω h0 h2 hω
    right; left
    simp only [h0, h1, h2, ↓reduceIte, add_zero, zero_mul]
    omega
  · have hp := hexacode_pair_one_zero (c 0) (c 1) ω h0 h1 hω
    right; left
    simp only [h0, h1, h2, ↓reduceIte, add_zero, zero_mul]
    omega
  · by_cases hp0 : c 0 + c 1 + c 2 = 0
    · have hp0' : c 0 + (c 1 + c 2) = 0 := by rw [← add_assoc]; exact hp0
      have hc0' : c 0 = c 1 + c 2 := by
        rw [eq_neg_of_add_eq_zero_left hp0', hneg_all]
      have hc12_ne : c 1 ≠ c 2 := by
        intro heq
        apply h0
        rw [hc0', heq]
        calc
          c 2 + c 2 = (2 : F4) * c 2 := by ring
          _ = 0 := by rw [f4_two_eq_zero, zero_mul]
      have hp12 : (c 0 + c 1 * ω + c 2 * ω ^ 2) * (c 0 + c 1 * ω ^ 2 + c 2 * ω) = 0 := by
        rw [hc0']
        have hf1 : c 1 + c 2 + c 1 * ω + c 2 * ω ^ 2 = c 1 * ω ^ 2 + c 2 * ω := by
          calc
            c 1 + c 2 + c 1 * ω + c 2 * ω ^ 2 = c 1 * (1 + ω) + c 2 * (1 + ω ^ 2) := by ring
            _ = c 1 * ω ^ 2 + c 2 * ω := by rw [h1ω, h1ω2]
        have hf2 : c 1 + c 2 + c 1 * ω ^ 2 + c 2 * ω = c 1 * ω + c 2 * ω ^ 2 := by
          calc
            c 1 + c 2 + c 1 * ω ^ 2 + c 2 * ω = c 1 * (1 + ω ^ 2) + c 2 * (1 + ω) := by ring
            _ = c 1 * ω + c 2 * ω ^ 2 := by rw [h1ω2, h1ω]
        rw [hf1, hf2]
        calc
          (c 1 * ω ^ 2 + c 2 * ω) * (c 1 * ω + c 2 * ω ^ 2)
              = c 1 ^ 2 * ω ^ 3 + c 1 * c 2 * (ω ^ 4 + ω ^ 2) + c 2 ^ 2 * ω ^ 3 := by ring
          _ = c 1 ^ 2 + c 1 * c 2 + c 2 ^ 2 := by rw [hω3, hω4, hωω2]; ring
          _ = 0 := f4_sq_add_mul_add_sq_eq_zero h1 h2 hc12_ne
      have hne_both : c 0 + c 1 * ω + c 2 * ω ^ 2 ≠ c 0 + c 1 * ω ^ 2 + c 2 * ω := by
        intro heq
        have hsub : (c 1 + c 2) * (ω - ω ^ 2) = 0 := by
          have hsub' : (c 0 + c 1 * ω + c 2 * ω ^ 2) - (c 0 + c 1 * ω ^ 2 + c 2 * ω) = 0 :=
            sub_eq_zero.mpr heq
          calc
            (c 1 + c 2) * (ω - ω ^ 2) =
                (c 0 + c 1 * ω + c 2 * ω ^ 2) - (c 0 + c 1 * ω ^ 2 + c 2 * ω) +
                  (2 : F4) * c 2 * (ω - ω ^ 2) := by ring
            _ = 0 := by rw [hsub', f4_two_eq_zero]; ring
        rcases mul_eq_zero.mp hsub with hc00 | hωdiff
        · exact h0 (hc0'.trans hc00)
        · have h1ω' : ω ^ 2 = ω := (sub_eq_zero.mp hωdiff).symm
          have hω1' : ω = 1 :=
            mul_left_cancel₀ hω0 (by rw [← pow_two, h1ω', mul_one])
          exact f4_omega_ne_one hω hω1'
      right; left
      rcases mul_eq_zero.mp hp12 with hp1 | hp2
      · have hp2_ne : c 0 + c 1 * ω ^ 2 + c 2 * ω ≠ 0 := by
          intro h2'; rw [hp1, h2'] at hne_both; exact hne_both rfl
        simp only [h0, h1, h2, hp0, hp1, hp2_ne, ↓reduceIte]
      · have hp1_ne : c 0 + c 1 * ω + c 2 * ω ^ 2 ≠ 0 := by
          intro h1'; rw [h1', hp2] at hne_both; exact hne_both rfl
        simp only [h0, h1, h2, hp0, hp1_ne, hp2, ↓reduceIte]
    · by_cases hp1 : c 0 + c 1 * ω + c 2 * ω ^ 2 = 0
      · have hp1' : c 0 + (c 1 * ω + c 2 * ω ^ 2) = 0 := by rw [← add_assoc]; exact hp1
        have hc0' : c 0 = c 1 * ω + c 2 * ω ^ 2 := by
          rw [eq_neg_of_add_eq_zero_left hp1', hneg_all]
        have hc_ne : c 1 * ω ≠ c 2 * ω ^ 2 := by
          intro heq
          apply h0
          rw [hc0', heq]
          calc
            c 2 * ω ^ 2 + c 2 * ω ^ 2 = (2 : F4) * (c 2 * ω ^ 2) := by ring
            _ = 0 := by rw [f4_two_eq_zero, zero_mul]
        have hsq : (c 1 * ω) ^ 2 + (c 1 * ω) * (c 2 * ω ^ 2) + (c 2 * ω ^ 2) ^ 2 = 0 :=
          f4_sq_add_mul_add_sq_eq_zero (mul_ne_zero h1 hω0) (mul_ne_zero h2 hω2) hc_ne
        have hp2 : c 0 + c 1 * ω ^ 2 + c 2 * ω = 0 := by
          have hp02 : (c 0 + c 1 + c 2) * (c 0 + c 1 * ω ^ 2 + c 2 * ω) = 0 := by
            rw [hc0']
            have hf1 : c 1 * ω + c 2 * ω ^ 2 + c 1 + c 2 = c 1 * ω ^ 2 + c 2 * ω := by
              calc
                c 1 * ω + c 2 * ω ^ 2 + c 1 + c 2 = c 1 * (1 + ω) + c 2 * (1 + ω ^ 2) := by ring
                _ = c 1 * ω ^ 2 + c 2 * ω := by rw [h1ω, h1ω2]
            have hf2 : c 1 * ω + c 2 * ω ^ 2 + c 1 * ω ^ 2 + c 2 * ω = c 1 + c 2 := by
              calc
                c 1 * ω + c 2 * ω ^ 2 + c 1 * ω ^ 2 + c 2 * ω =
                    (c 1 + c 2) * (ω + ω ^ 2) := by ring
                _ = c 1 + c 2 := by rw [hωω2, mul_one]
            rw [hf1, hf2]
            calc
              (c 1 * ω ^ 2 + c 2 * ω) * (c 1 + c 2)
                  = c 1 ^ 2 * ω ^ 2 + c 1 * c 2 * (ω + ω ^ 2) + c 2 ^ 2 * ω := by ring
              _ = c 1 ^ 2 * ω ^ 2 + c 1 * c 2 * ω ^ 3 + c 2 ^ 2 * ω ^ 4 := by
                  rw [hωω2, hω3, hω4]
              _ = (c 1 * ω) ^ 2 + (c 1 * ω) * (c 2 * ω ^ 2) + (c 2 * ω ^ 2) ^ 2 := by ring
              _ = 0 := hsq
          exact (mul_eq_zero.mp hp02).resolve_left hp0
        right; left
        simp only [h0, h1, h2, hp0, hp1, hp2, ↓reduceIte]
      · by_cases hp2 : c 0 + c 1 * ω ^ 2 + c 2 * ω = 0
        · have hp2' : c 0 + (c 1 * ω ^ 2 + c 2 * ω) = 0 := by rw [← add_assoc]; exact hp2
          have hc0' : c 0 = c 1 * ω ^ 2 + c 2 * ω := by
            rw [eq_neg_of_add_eq_zero_left hp2', hneg_all]
          have hc_ne : c 1 * ω ^ 2 ≠ c 2 * ω := by
            intro heq
            apply h0
            rw [hc0', heq]
            calc
              c 2 * ω + c 2 * ω = (2 : F4) * (c 2 * ω) := by ring
              _ = 0 := by rw [f4_two_eq_zero, zero_mul]
          have hsq : (c 1 * ω ^ 2) ^ 2 + (c 1 * ω ^ 2) * (c 2 * ω) + (c 2 * ω) ^ 2 = 0 :=
            f4_sq_add_mul_add_sq_eq_zero (mul_ne_zero h1 hω2) (mul_ne_zero h2 hω0) hc_ne
          have hp01 : (c 0 + c 1 + c 2) * (c 0 + c 1 * ω + c 2 * ω ^ 2) = 0 := by
            rw [hc0']
            have hf1 : c 1 * ω ^ 2 + c 2 * ω + c 1 + c 2 = c 1 * ω + c 2 * ω ^ 2 := by
              calc
                c 1 * ω ^ 2 + c 2 * ω + c 1 + c 2 = c 1 * (1 + ω ^ 2) + c 2 * (1 + ω) := by ring
                _ = c 1 * ω + c 2 * ω ^ 2 := by rw [h1ω2, h1ω]
            have hf2 : c 1 * ω ^ 2 + c 2 * ω + c 1 * ω + c 2 * ω ^ 2 = c 1 + c 2 := by
              calc
                c 1 * ω ^ 2 + c 2 * ω + c 1 * ω + c 2 * ω ^ 2 =
                    (c 1 + c 2) * (ω + ω ^ 2) := by ring
                _ = c 1 + c 2 := by rw [hωω2, mul_one]
            rw [hf1, hf2]
            calc
              (c 1 * ω + c 2 * ω ^ 2) * (c 1 + c 2)
                  = c 1 ^ 2 * ω + c 1 * c 2 * (ω + ω ^ 2) + c 2 ^ 2 * ω ^ 2 := by ring
              _ = c 1 ^ 2 * ω ^ 4 + c 1 * c 2 * ω ^ 3 + c 2 ^ 2 * ω ^ 2 := by
                  rw [hωω2, hω3, hω4]
              _ = (c 1 * ω ^ 2) ^ 2 + (c 1 * ω ^ 2) * (c 2 * ω) + (c 2 * ω) ^ 2 := by ring
              _ = 0 := hsq
          rcases mul_eq_zero.mp hp01 with h_a | h_b
          · exact False.elim (hp0 h_a)
          · exact False.elim (hp1 h_b)
        · right; right
          simp only [h0, h1, h2, hp0, hp1, hp2, ↓reduceIte]

/-- Every nonzero Hexacode codeword has Hamming weight at least `4`. -/
theorem hexacode_min_weight_four (ω : F4) (hω : ω ^ 2 + ω + 1 = 0) {c : Fin 3 → F4}
    (hc : c ≠ 0) :
    4 ≤ hexacodeWeight (hexacodeEncode ω c) := by
  rcases hexacode_weight_distribution ω hω c with h0 | h4 | h6
  · exfalso
    apply hc
    apply hexacode_encode_injective ω
    rw [map_zero]
    ext i
    by_contra hne
    have hne' : hexacodeEncode ω c i ≠ 0 := hne
    have hpos : 0 < hexacodeWeight (hexacodeEncode ω c) := by
      rw [hexacodeWeight]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩⟩
    omega
  · omega
  · omega

/-- The Hexacode is Hermitian self-orthogonal under Frobenius conjugation `x ↦ x ^ 2`. -/
theorem hexacode_hermitian_self_orthogonal (ω : F4) (hω : ω ^ 2 + ω + 1 = 0)
    (c₁ c₂ : Fin 3 → F4) :
    ∑ i : Fin 6, hexacodeEncode ω c₁ i * f4FrobeniusAut (hexacodeEncode ω c₂ i) = 0 := by
  have hω3 : ω ^ 3 = 1 := f4_omega_cube hω
  have hω4 : ω ^ 4 = ω := by
    calc
      ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have h2 : (2 : F4) = 0 := f4_two_eq_zero
  have hsq : ∀ x y : F4, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    calc
      (x + y) ^ 2 = x ^ 2 + (2 : F4) * (x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2]; ring
  rw [Fin.sum_univ_six]
  simp only [hexacodeEncode, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    f4_frobenius_apply, hsq, mul_pow]
  have h1 : (1 : F4) + ω ^ 2 + ω = 0 := by
    calc
      (1 : F4) + ω ^ 2 + ω = ω ^ 2 + ω + 1 := by ring
      _ = 0 := hω
  have h4 : (4 : F4) = 0 := by
    calc
      (4 : F4) = (2 : F4) * 2 := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hω22 : (ω ^ 2) ^ 2 = ω := by
    calc
      (ω ^ 2) ^ 2 = ω ^ 4 := by ring
      _ = ω := hω4
  rw [hω22]
  have h_id :
      c₁ 0 * c₂ 0 ^ 2 + c₁ 1 * c₂ 1 ^ 2 + c₁ 2 * c₂ 2 ^ 2 +
          (c₁ 0 + c₁ 1 + c₁ 2) * (c₂ 0 ^ 2 + c₂ 1 ^ 2 + c₂ 2 ^ 2) +
          (c₁ 0 + c₁ 1 * ω + c₁ 2 * ω ^ 2) * (c₂ 0 ^ 2 + c₂ 1 ^ 2 * ω ^ 2 + c₂ 2 ^ 2 * ω) +
          (c₁ 0 + c₁ 1 * ω ^ 2 + c₁ 2 * ω) * (c₂ 0 ^ 2 + c₂ 1 ^ 2 * ω + c₂ 2 ^ 2 * ω ^ 2) =
        c₁ 0 * c₂ 0 ^ 2 * 4 +
        c₁ 0 * c₂ 1 ^ 2 * (1 + ω ^ 2 + ω) +
        c₁ 0 * c₂ 2 ^ 2 * (1 + ω + ω ^ 2) +
        c₁ 1 * c₂ 0 ^ 2 * (1 + ω + ω ^ 2) +
        c₁ 1 * c₂ 1 ^ 2 * (2 + 2 * ω ^ 3) +
        c₁ 1 * c₂ 2 ^ 2 * (1 + ω ^ 2 + ω ^ 4) +
        c₁ 2 * c₂ 0 ^ 2 * (1 + ω ^ 2 + ω) +
        c₁ 2 * c₂ 1 ^ 2 * (1 + ω ^ 4 + ω ^ 2) +
        c₁ 2 * c₂ 2 ^ 2 * (2 + 2 * ω ^ 3) := by
    ring
  have h1' : (1 : F4) + ω + ω ^ 2 = 0 := by rw [← h1]; ring
  rw [h_id, hω4, h1, h1', h4, h2]
  ring

/-- Frobenius `Gal(𝔽₄/𝔽₂)`-equivariant sheet conjugation and parity-sheet swap (`Equiv.swap 4 5`)
symmetry on Conway's Hexacode. -/
theorem hexacode_frobenius_sheet_symmetry (ω : F4) (hω : ω ^ 2 + ω + 1 = 0) (c : Fin 3 → F4) :
    ((f4FrobeniusAut ω) ^ 2 + f4FrobeniusAut ω + 1 = 0) ∧
    ((fun i => f4FrobeniusAut (hexacodeEncode ω c i)) =
      hexacodeEncode (f4FrobeniusAut ω) (fun j => f4FrobeniusAut (c j))) ∧
    ((fun i => f4FrobeniusAut (hexacodeEncode ω c i)) =
      (hexacodeEncode ω (fun j => f4FrobeniusAut (c j))) ∘ Equiv.swap 4 5) := by
  have hω3 : ω ^ 3 = 1 := f4_omega_cube hω
  have hω4 : ω ^ 4 = ω := by
    calc
      ω ^ 4 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3, one_mul]
  have hconj :
      (fun i => f4FrobeniusAut (hexacodeEncode ω c i)) =
        hexacodeEncode (f4FrobeniusAut ω) (fun j => f4FrobeniusAut (c j)) := by
    ext i
    fin_cases i <;>
      simp [hexacodeEncode, map_add, map_mul, map_pow]
  refine ⟨?_, hconj, ?_⟩
  · calc
      (f4FrobeniusAut ω) ^ 2 + f4FrobeniusAut ω + 1
          = f4FrobeniusAut (ω ^ 2 + ω + 1) := by
            simp only [map_add, map_pow, map_one]
      _ = 0 := by rw [hω, map_zero]
  · rw [hconj]
    ext i
    fin_cases i <;>
      simp [hexacodeEncode, Equiv.swap_apply_def, f4_frobenius_apply, hω4,
        show (ω ^ 2) ^ 2 = ω ^ 4 by ring]

/-- Support bitword `Fin 6 → 𝔽₂` of a 6-coordinate `𝔽₄`-word for 24-bit MOG lifting. -/
noncomputable def hexSupportWord6 (v : Fin 6 → F4) : Word6 :=
  fun i => if v i = 0 then 0 else 1

theorem hex_support_word6_weight (v : Fin 6 → F4) :
    hammingWeight6 (hexSupportWord6 v) = hexacodeWeight v := by
  unfold hammingWeight6 hexacodeWeight hexSupportWord6
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  by_cases h : v i = 0 <;> simp [h]

/-- MOG 24-bit lifting of any Hexacode codeword via `BinaryPCGolayBridge.embed6to24`
has quadrupled doubly-even Hamming weight (`0`, `16`, or `24`, and `≥ 16` for `c ≠ 0`). -/
theorem hexacode_mog_lift_doubly_even (ω : F4) (hω : ω ^ 2 + ω + 1 = 0) (c : Fin 3 → F4) :
    hammingWeight24 (embed6to24 (hexSupportWord6 (hexacodeEncode ω c))) =
      4 * hexacodeWeight (hexacodeEncode ω c) ∧
    4 ∣ hammingWeight24 (embed6to24 (hexSupportWord6 (hexacodeEncode ω c))) ∧
    (c ≠ 0 → 16 ≤ hammingWeight24 (embed6to24 (hexSupportWord6 (hexacodeEncode ω c)))) := by
  have hwt := embed6to24_hammingWeight (hexSupportWord6 (hexacodeEncode ω c))
  rw [hex_support_word6_weight] at hwt
  refine ⟨hwt, embed6to24_doubly_even _, ?_⟩
  intro hc
  have hmin := hexacode_min_weight_four ω hω hc
  omega

end F4HexacodeGalois

/-! ## Part C: Klein Bottle Degree-2 Normal Galois Cover `Gal(T²/K²) ≅ ℤ/2ℤ` -/

section KleinBottleGaloisCover

open KleinBrillouinBase KleinBottleOrbitQuotient

local instance : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-- Glide involution on the Brillouin 2-torus as a self-homeomorphism. -/
noncomputable def torusGlideHomeo : BrillouinTorus ≃ₜ BrillouinTorus where
  toFun := torusGlide
  invFun := torusGlide
  left_inv := torusGlide_involutive
  right_inv := torusGlide_involutive
  continuous_toFun := torusGlide_continuous
  continuous_invFun := torusGlide_continuous

/-- Deck transformation group `Gal(T²/K²)` of the Klein bottle covering `quotientMap : T² → K²`. -/
structure KleinCoverDeckAut where
  toHomeomorph : BrillouinTorus ≃ₜ BrillouinTorus
  quotient_comp : ∀ k : BrillouinTorus, quotientMap (toHomeomorph k) = quotientMap k

namespace KleinCoverDeckAut

@[ext]
theorem ext {f g : KleinCoverDeckAut}
    (h : ∀ k : BrillouinTorus, f.toHomeomorph k = g.toHomeomorph k) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      congr 1
      exact Homeomorph.ext h

end KleinCoverDeckAut

noncomputable instance : Group KleinCoverDeckAut where
  one := ⟨Homeomorph.refl BrillouinTorus, fun _ => rfl⟩
  mul f g := ⟨g.toHomeomorph.trans f.toHomeomorph, fun k => by
    change quotientMap (f.toHomeomorph (g.toHomeomorph k)) = quotientMap k
    rw [f.quotient_comp, g.quotient_comp]⟩
  inv f := ⟨f.toHomeomorph.symm, fun k => by
    have h := f.quotient_comp (f.toHomeomorph.symm k)
    rw [f.toHomeomorph.apply_symm_apply] at h
    exact h.symm⟩
  mul_assoc f g h := by
    apply KleinCoverDeckAut.ext
    intro k
    rfl
  one_mul f := by
    apply KleinCoverDeckAut.ext
    intro k
    rfl
  mul_one f := by
    apply KleinCoverDeckAut.ext
    intro k
    rfl
  inv_mul_cancel f := by
    apply KleinCoverDeckAut.ext
    intro k
    exact f.toHomeomorph.symm_apply_apply k

/-- Constructive inhabitant `1 : KleinCoverDeckAut`. -/
noncomputable instance : Inhabited KleinCoverDeckAut := ⟨1⟩

/-- The nontrivial glide deck transformation in `Gal(T²/K²)`. -/
noncomputable def torusGlideDeck : KleinCoverDeckAut where
  toHomeomorph := torusGlideHomeo
  quotient_comp := quotientMap_glide

theorem torus_glide_deck_sq : torusGlideDeck ^ 2 = 1 := by
  apply KleinCoverDeckAut.ext
  intro k
  change torusGlide (torusGlide k) = k
  exact torusGlide_involutive k

theorem torus_glide_deck_ne_one : torusGlideDeck ≠ 1 := by
  intro h
  have hk := congrArg (fun g : KleinCoverDeckAut => g.toHomeomorph 0) h
  exact torusGlide_ne_self 0 hk

/-- Connected-clopen exhaustion: every deck transformation of `T² → K²` is either `1` or `torusGlideDeck`. -/
theorem klein_deck_exhaustion (f : KleinCoverDeckAut) :
    f = 1 ∨ f = torusGlideDeck := by
  let S₁ : Set BrillouinTorus := {k | f.toHomeomorph k = k}
  let S₂ : Set BrillouinTorus := {k | f.toHomeomorph k = torusGlide k}
  have hS₁_closed : IsClosed S₁ :=
    isClosed_eq f.toHomeomorph.continuous continuous_id
  have hS₂_closed : IsClosed S₂ :=
    isClosed_eq f.toHomeomorph.continuous torusGlide_continuous
  have hcover : S₁ ∪ S₂ = Set.univ := by
    ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂]
    exact (quotientMap_eq_iff k (f.toHomeomorph k)).mp (f.quotient_comp k).symm
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro k hk1 hk2
    change f.toHomeomorph k = k at hk1
    change f.toHomeomorph k = torusGlide k at hk2
    exact torusGlide_ne_self k (hk2.symm.trans hk1)
  have hcompl : S₁ᶜ = S₂ := by
    ext k
    constructor
    · intro hk
      have huniv : k ∈ S₁ ∪ S₂ := by rw [hcover]; exact Set.mem_univ k
      exact huniv.resolve_left hk
    · intro hk2 hk1
      exact Set.disjoint_left.mp hdisj hk1 hk2
  have hS₁_open : IsOpen S₁ := by
    rw [← compl_compl S₁, hcompl]
    exact hS₂_closed.isOpen_compl
  have hS₁_clopen : IsClopen S₁ := ⟨hS₁_closed, hS₁_open⟩
  have hconn : ConnectedSpace BrillouinTorus := by infer_instance
  rcases isClopen_iff.mp hS₁_clopen with hempty | huniv
  · right
    apply KleinCoverDeckAut.ext
    intro k
    have hk_not : k ∉ S₁ := by rw [hempty]; exact Set.notMem_empty k
    have hk2 : k ∈ S₂ := by rw [← hcompl]; exact hk_not
    exact hk2
  · left
    apply KleinCoverDeckAut.ext
    intro k
    have hk1 : k ∈ S₁ := by rw [huniv]; exact Set.mem_univ k
    exact hk1

/-- Group homomorphism `ℤ/2ℤ →* Gal(T²/K²)` sending `0 ↦ 1`, `1 ↦ torusGlideDeck`. -/
noncomputable def kleinDeckMap : Multiplicative (ZMod 2) →* KleinCoverDeckAut where
  toFun n := if Multiplicative.toAdd n = 0 then 1 else torusGlideDeck
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hmul : torusGlideDeck * torusGlideDeck = 1 := by
      simpa [pow_two] using torus_glide_deck_sq
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
      rw [ha, hb]
    · simp
    · simp [h10]
    · simp [h10]
    · simp [h10, h11, hmul]

/-- Explicit group isomorphism `Gal(T²/K²) ≃* ℤ/2ℤ`. -/
noncomputable def galTorusKleinEquivZMod2 :
    KleinCoverDeckAut ≃* Multiplicative (ZMod 2) := by
  refine (MulEquiv.ofBijective kleinDeckMap ?_).symm
  constructor
  · intro a b hab
    apply Multiplicative.toAdd.injective
    change (if Multiplicative.toAdd a = 0 then (1 : KleinCoverDeckAut) else torusGlideDeck) =
      (if Multiplicative.toAdd b = 0 then 1 else torusGlideDeck) at hab
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd b) with hb | hb <;>
      rw [ha, hb] at hab ⊢
    · exfalso
      simp [h10] at hab
      exact torus_glide_deck_ne_one hab.symm
    · exfalso
      simp [h10] at hab
      exact torus_glide_deck_ne_one hab
  · intro f
    rcases klein_deck_exhaustion f with rfl | rfl
    · refine ⟨Multiplicative.ofAdd 0, ?_⟩
      simp [kleinDeckMap]
    · refine ⟨Multiplicative.ofAdd 1, ?_⟩
      simp [kleinDeckMap]

theorem klein_deck_card : Nat.card KleinCoverDeckAut = 2 := by
  rw [Nat.card_congr galTorusKleinEquivZMod2.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- The Klein cover deck group acts freely on `BrillouinTorus`. -/
theorem klein_deck_free_action (f : KleinCoverDeckAut) (hf : f ≠ 1) (k : BrillouinTorus) :
    f.toHomeomorph k ≠ k := by
  rcases klein_deck_exhaustion f with rfl | rfl
  · exact absurd rfl hf
  · exact torusGlide_ne_self k

/-- Explicit 2-element bijection between any fiber of `quotientMap` and `ZMod 2`. -/
noncomputable def kleinCoverFiberEquivZMod2 (k : BrillouinTorus) :
    {x : BrillouinTorus // quotientMap x = quotientMap k} ≃ ZMod 2 where
  toFun x :=
    if x.1 = k then 0 else 1
  invFun n :=
    if n = 0 then ⟨k, rfl⟩ else ⟨torusGlide k, quotientMap_glide k⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    rcases (quotientMap_eq_iff k x.1).mp x.2.symm with h | h
    · simp [h]
    · have hne : x.1 ≠ k := by
        rw [h]
        exact torusGlide_ne_self k
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp [hne, h10, h.symm]
  right_inv n := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    dsimp only
    rcases zmod2_eq_zero_or_one n with rfl | rfl
    · simp
    · change (if (if (1 : ZMod 2) = 0 then k else torusGlide k) = k then (0 : ZMod 2) else 1) = 1
      simp [h10, torusGlide_ne_self k]

/-- Every fiber of the Klein covering `quotientMap : T² → K²` has cardinality `2`. -/
theorem klein_cover_fiber_card (q : KleinBrillouinQuotient) :
    Nat.card {x : BrillouinTorus // quotientMap x = q} = 2 := by
  obtain ⟨k, rfl⟩ := quotientMap_surjective q
  rw [Nat.card_congr (kleinCoverFiberEquivZMod2 k), Nat.card_zmod]

/-- Compatibility of `KleinCoverDeckAut` invariance with `KleinRealOperatorDescent.crosscapContinuousRingEquiv`. -/
theorem klein_deck_invariant_iff_crosscap_subring
    {M : Type*} [Ring M] [StarRing M] [TopologicalSpace M] [IsTopologicalRing M]
    (D : InfoGeometry.Canonical.KleinBottleTomitaCrosscap.CrosscapDatum M)
    (field : C(BrillouinTorus, M)) :
    (∃ f : InfoGeometry.Topology.KleinRealOperatorDescent.crosscapInvariantContinuousSubring D,
        f.1 = field) ↔
      ((∀ k : BrillouinTorus,
          field k ∈ InfoGeometry.Canonical.KleinBottleTomitaCrosscap.crosscapFixedSubring D) ∧
        (∀ (g : KleinCoverDeckAut) (k : BrillouinTorus), field (g.toHomeomorph k) = field k)) := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨f.2.1, fun g k => ?_⟩
    rcases klein_deck_exhaustion g with rfl | rfl
    · rfl
    · exact f.2.2 k
  · rintro ⟨hfix, hinv⟩
    refine ⟨⟨field, hfix, fun k => hinv torusGlideDeck k⟩, rfl⟩

theorem klein_crosscap_descent_deck_equivariant
    {M : Type*} [Ring M] [StarRing M] [TopologicalSpace M] [IsTopologicalRing M]
    (D : InfoGeometry.Canonical.KleinBottleTomitaCrosscap.CrosscapDatum M)
    (qfield : InfoGeometry.Topology.KleinRealOperatorDescent.crosscapQuotientContinuousSubring D)
    (g : KleinCoverDeckAut) (k : BrillouinTorus) :
    (InfoGeometry.Topology.KleinRealOperatorDescent.crosscapContinuousRingEquiv D qfield).1
        (g.toHomeomorph k) =
      (InfoGeometry.Topology.KleinRealOperatorDescent.crosscapContinuousRingEquiv D qfield).1 k := by
  change qfield.1 (quotientMap (g.toHomeomorph k)) = qfield.1 (quotientMap k)
  rw [g.quotient_comp]

end KleinBottleGaloisCover

/-! ## Part D: Cantor Space Pro-2 Odometer Limit `{0,1}^ℕ = varprojlim_k ℤ/2^kℤ` -/

section CantorTwoAdicOdometer

open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.UHFInductiveColimitBoundaryTopology
open InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit
open InfoGeometry.PureMath.OzakiLimitDuality
open InfoGeometry.PureMath.ColimitLimitLatticeBridge
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge

/-- Binary prefix integer `∑_{i < k} b_i · 2^i ∈ ℕ` of a Cantor boundary sequence. -/
def cantorPrefixNat (k : ℕ) (b : CantorBoundary) : ℕ :=
  ∑ i : Fin k, if b i then 2 ^ (i : ℕ) else 0

private lemma cantor_prefix_nat_zero (b : CantorBoundary) : cantorPrefixNat 0 b = 0 := by
  simp [cantorPrefixNat]

private lemma cantor_prefix_nat_succ (k : ℕ) (b : CantorBoundary) :
    cantorPrefixNat (k + 1) b = cantorPrefixNat k b + (if b k then 2 ^ k else 0) := by
  unfold cantorPrefixNat
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma cantor_prefix_nat_lt (k : ℕ) (b : CantorBoundary) :
    cantorPrefixNat k b < 2 ^ k := by
  induction k with
  | zero =>
      rw [cantor_prefix_nat_zero]
      norm_num
  | succ k ih =>
      rw [cantor_prefix_nat_succ, pow_succ]
      by_cases hb : b k <;> simp [hb] <;> omega

private lemma cantor_prefix_nat_step_mod (k : ℕ) (b : CantorBoundary) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))
        ((cantorPrefixNat (k + 1) b : ℕ) : ZMod (2 ^ (k + 1))) =
      ((cantorPrefixNat k b : ℕ) : ZMod (2 ^ k)) := by
  rw [map_natCast, cantor_prefix_nat_succ, Nat.cast_add]
  have hzero : (((if b k then 2 ^ k else 0 : ℕ) : ZMod (2 ^ k))) = 0 := by
    by_cases hb : b k
    · simp only [hb, ↓reduceIte]
      exact ZMod.natCast_self (2 ^ k)
    · simp [hb]
  rw [hzero, add_zero]

/-- Canonical map `CantorBoundary → TwoAdicSequence` (`{0,1}^ℕ → varprojlim_k ℤ/2^kℤ`). -/
def cantorToTwoAdicSequence (b : CantorBoundary) : TwoAdicSequence :=
  ⟨fun k => ((cantorPrefixNat k b : ℕ) : ZMod (2 ^ k)), fun {r s} hrs => by
    refine Nat.le_induction ?_ ?_ s hrs
    · simp
    · intro s hrs ih
      have hdvd1 : 2 ^ r ∣ 2 ^ s := pow_dvd_pow 2 hrs
      have hdvd2 : 2 ^ s ∣ 2 ^ (s + 1) := pow_dvd_pow 2 (Nat.le_succ s)
      have hdvd12 : 2 ^ r ∣ 2 ^ (s + 1) := hdvd1.trans hdvd2
      have hcomp :
          ZMod.castHom hdvd12 (ZMod (2 ^ r)) =
            (ZMod.castHom hdvd1 (ZMod (2 ^ r))).comp (ZMod.castHom hdvd2 (ZMod (2 ^ s))) := by
        ext1
        simp
      rw [hcomp, RingHom.comp_apply, cantor_prefix_nat_step_mod, ih]⟩

/-- Canonical inverse map `TwoAdicSequence → CantorBoundary` extracting the `k`-th binary digit. -/
def twoAdicSequenceToCantor (z : TwoAdicSequence) : CantorBoundary :=
  fun k => (z.1 (k + 1)).val.testBit k

private lemma cantor_to_two_adic_left_inv (b : CantorBoundary) :
    twoAdicSequenceToCantor (cantorToTwoAdicSequence b) = b := by
  ext k
  dsimp [twoAdicSequenceToCantor, cantorToTwoAdicSequence]
  have hval : ((cantorPrefixNat (k + 1) b : ℕ) : ZMod (2 ^ (k + 1))).val =
      cantorPrefixNat (k + 1) b := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (cantor_prefix_nat_lt (k + 1) b)]
  rw [hval, cantor_prefix_nat_succ]
  have hlt : cantorPrefixNat k b < 2 ^ k := cantor_prefix_nat_lt k b
  have hpow_pos : 0 < 2 ^ k := by positivity
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hb : b k
  · have hdiv : (cantorPrefixNat k b + 2 ^ k) / 2 ^ k = 1 := by
      rw [Nat.add_div_right _ hpow_pos, Nat.div_eq_of_lt hlt]
    simp [hb, hdiv]
  · have hdiv : cantorPrefixNat k b / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
    simp [hb, hdiv]

private lemma two_adic_to_cantor_right_inv (z : TwoAdicSequence) :
    cantorToTwoAdicSequence (twoAdicSequenceToCantor z) = z := by
  apply PrimePowerLimit.ext
  intro k
  change ((cantorPrefixNat k (twoAdicSequenceToCantor z) : ℕ) : ZMod (2 ^ k)) = z.1 k
  induction k with
  | zero =>
      have : Subsingleton (ZMod (2 ^ 0)) := by
        rw [pow_zero]
        infer_instance
      exact Subsingleton.elim _ _
  | succ k ih =>
      have hcast_eq :
          ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (z.1 (k + 1)) = z.1 k :=
        z.2 (Nat.le_succ k)
      have hval_mod : (z.1 (k + 1)).val % 2 ^ k = (z.1 k).val := by
        have h1 : ((z.1 (k + 1)).val : ZMod (2 ^ k)) = z.1 k := by
          calc
            ((z.1 (k + 1)).val : ZMod (2 ^ k)) =
                ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))
                  (((z.1 (k + 1)).val : ℕ) : ZMod (2 ^ (k + 1))) := by rw [map_natCast]
            _ = ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (z.1 (k + 1)) := by
                rw [ZMod.natCast_zmod_val]
            _ = z.1 k := hcast_eq
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast] at h2
        exact h2
      have hprefix_eq : cantorPrefixNat k (twoAdicSequenceToCantor z) = (z.1 k).val := by
        have hval := congrArg ZMod.val ih
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (cantor_prefix_nat_lt k _)] at hval
        exact hval
      have hdiv_lt : (z.1 (k + 1)).val / 2 ^ k < 2 := by
        have hlt : (z.1 (k + 1)).val < 2 ^ k * 2 := by
          simpa [pow_succ] using ZMod.val_lt (z.1 (k + 1))
        exact Nat.div_lt_of_lt_mul hlt
      have hbit : twoAdicSequenceToCantor z k =
          decide ((z.1 (k + 1)).val / 2 ^ k = 1) := by
        dsimp [twoAdicSequenceToCantor]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hdiv_lt]
      have hnat_eq : cantorPrefixNat (k + 1) (twoAdicSequenceToCantor z) = (z.1 (k + 1)).val := by
        rw [cantor_prefix_nat_succ, hprefix_eq, ← hval_mod, hbit]
        have hdm :
            (z.1 (k + 1)).val % 2 ^ k + 2 ^ k * ((z.1 (k + 1)).val / 2 ^ k) =
              (z.1 (k + 1)).val :=
          Nat.mod_add_div (z.1 (k + 1)).val (2 ^ k)
        have hd : (z.1 (k + 1)).val / 2 ^ k = 0 ∨ (z.1 (k + 1)).val / 2 ^ k = 1 := by
          match hq : (z.1 (k + 1)).val / 2 ^ k with
          | 0 => exact Or.inl rfl
          | 1 => exact Or.inr rfl
          | n + 2 =>
              exfalso
              rw [hq] at hdiv_lt
              exact Nat.not_lt.mpr (by omega) hdiv_lt
        rcases hd with h0 | h1
        · simp [h0]
          rw [h0, mul_zero, add_zero] at hdm
          exact hdm
        · simp [h1]
          rw [h1, mul_one] at hdm
          exact hdm
      rw [hnat_eq, ZMod.natCast_zmod_val]

theorem continuous_cantor_to_two_adic_sequence : Continuous cantorToTwoAdicSequence := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  have hfactor :
      (fun b : CantorBoundary => ((cantorPrefixNat k b : ℕ) : ZMod (2 ^ k))) =
        (fun w : BitWord k => ((∑ i : Fin k, if w i then 2 ^ (i : ℕ) else 0 : ℕ) : ZMod (2 ^ k))) ∘
          boundaryPrefix k := by
    ext b
    rfl
  rw [hfactor]
  exact continuous_of_discreteTopology.comp (continuous_boundaryPrefix k)

theorem continuous_two_adic_sequence_to_cantor : Continuous twoAdicSequenceToCantor := by
  refine continuous_pi fun k => ?_
  have hproj : Continuous (fun z : TwoAdicSequence => z.1 (k + 1)) :=
    (continuous_apply (k + 1)).comp continuous_subtype_val
  have hfactor :
      (fun z : TwoAdicSequence => twoAdicSequenceToCantor z k) =
        (fun x : ZMod (2 ^ (k + 1)) => x.val.testBit k) ∘
          (fun z : TwoAdicSequence => z.1 (k + 1)) := rfl
  rw [hfactor]
  exact continuous_of_discreteTopology.comp hproj

/-- Topological homeomorphism `CantorBoundary ≃ₜ TwoAdicSequence` (`{0,1}^ℕ ≃ₜ varprojlim_k ℤ/2^kℤ`). -/
def cantorBoundaryHomeoTwoAdicSequence : CantorBoundary ≃ₜ TwoAdicSequence where
  toFun := cantorToTwoAdicSequence
  invFun := twoAdicSequenceToCantor
  left_inv := cantor_to_two_adic_left_inv
  right_inv := two_adic_to_cantor_right_inv
  continuous_toFun := continuous_cantor_to_two_adic_sequence
  continuous_invFun := continuous_two_adic_sequence_to_cantor

/-- Homeomorphism identifying the categorical inverse limit `limit prefixDiagram` with `TwoAdicSequence`. -/
noncomputable def prefixLimitHomeoTwoAdicSequence :
    ↑(CategoryTheory.Limits.limit prefixDiagram) ≃ₜ TwoAdicSequence :=
  (TopCat.homeoOfIso prefixBoundaryLimitIso).symm.trans cantorBoundaryHomeoTwoAdicSequence

private lemma continuous_toZModPow_two_local (n : ℕ) :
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

/-- Topological homeomorphism `TwoAdicSequence ≃ₜ PadicInt 2`. -/
noncomputable def twoAdicSequenceHomeoPadic2 : TwoAdicSequence ≃ₜ PadicInt 2 :=
  let hcont : Continuous (twoAdicSequenceEquivPadic2.symm : PadicInt 2 → TwoAdicSequence) := by
    refine Continuous.subtype_mk (continuous_pi fun r => ?_) _
    exact continuous_toZModPow_two_local r
  (Continuous.homeoOfEquivCompactToT2 (f := twoAdicSequenceEquivPadic2.symm.toEquiv) hcont).symm

/-- Topological homeomorphism `CantorBoundary ≃ₜ PadicInt 2`. -/
noncomputable def cantorBoundaryHomeoPadic2 : CantorBoundary ≃ₜ PadicInt 2 :=
  cantorBoundaryHomeoTwoAdicSequence.trans twoAdicSequenceHomeoPadic2

/-- Bit-carry odometer on `CantorBoundary`: flip bit `k` iff all lower bits `j < k` are `true`. -/
def cantorCarryOdometer (b : CantorBoundary) : CantorBoundary :=
  fun k => if (∀ j : Fin k, b j = true) then !(b k) else b k

theorem cantor_carry_odometer_continuous : Continuous cantorCarryOdometer := by
  refine continuous_pi fun k => ?_
  change Continuous (fun b : CantorBoundary => if (∀ j : Fin k, b j = true) then !(b k) else b k)
  have hfactor :
      (fun b : CantorBoundary => if (∀ j : Fin k, b j = true) then !(b k) else b k) =
        (fun w : BitWord (k + 1) =>
          if (∀ j : Fin k, w j.castSucc = true) then !(w (Fin.last k)) else w (Fin.last k)) ∘
          boundaryPrefix (k + 1) := by
    ext b
    rfl
  rw [hfactor]
  exact continuous_of_discreteTopology.comp (continuous_boundaryPrefix (k + 1))

private lemma cantor_prefix_all_true_iff (k : ℕ) (b : CantorBoundary) :
    (∀ j : Fin k, b j = true) ↔ cantorPrefixNat k b = 2 ^ k - 1 := by
  induction k with
  | zero =>
      simp [cantorPrefixNat]
  | succ k ih =>
      rw [cantor_prefix_nat_succ, pow_succ]
      have hlt : cantorPrefixNat k b < 2 ^ k := cantor_prefix_nat_lt k b
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      constructor
      · intro hall
        have hk : b k = true := hall (Fin.last k)
        have hprev : ∀ j : Fin k, b j = true := fun j => hall j.castSucc
        rw [ih.mp hprev]
        simp [hk]
        omega
      · intro heq j
        cases j using Fin.lastCases with
        | last =>
            by_contra hfalse
            have hbf : b k = false := Bool.eq_false_iff.mpr hfalse
            simp [hbf] at heq
            omega
        | cast j =>
            apply (ih.mpr ?_) j
            by_cases hk : b k
            · simp [hk] at heq
              omega
            · simp [hk] at heq
              omega

private lemma cantor_prefix_odometer_nat (k : ℕ) (b : CantorBoundary) :
    cantorPrefixNat k (cantorCarryOdometer b) =
      if (∀ j : Fin k, b j = true) then 0 else cantorPrefixNat k b + 1 := by
  induction k with
  | zero =>
      simp [cantorPrefixNat]
  | succ k ih =>
      rw [cantor_prefix_nat_succ, cantor_prefix_nat_succ, ih]
      by_cases hallk : ∀ j : Fin k, b j = true
      · have hodo_k : cantorCarryOdometer b k = !(b k) := by
          simp [cantorCarryOdometer, hallk]
        have hpre_k : cantorPrefixNat k b = 2 ^ k - 1 := (cantor_prefix_all_true_iff k b).mp hallk
        by_cases hbk : b k
        · have hall_succ : ∀ j : Fin (k + 1), b j = true := by
            intro j
            cases j using Fin.lastCases with
            | last => exact hbk
            | cast j => exact hallk j
          simp [hallk, hall_succ, hodo_k, hbk]
        · have nhall_succ : ¬ ∀ j : Fin (k + 1), b j = true := by
            intro h
            exact hbk (h (Fin.last k))
          have hbf : b k = false := Bool.eq_false_iff.mpr hbk
          simp [hallk, nhall_succ, hodo_k, hbf, hpre_k]
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          omega
      · have nhall_succ : ¬ ∀ j : Fin (k + 1), b j = true := by
          intro h
          exact hallk fun j => h j.castSucc
        have hodo_k : cantorCarryOdometer b k = b k := by
          simp [cantorCarryOdometer, hallk]
        simp only [hallk, ↓reduceIte, nhall_succ, hodo_k]
        omega

/-- The bit-carry odometer on `CantorBoundary` intertwines `odometerStepTwoAdic` (`z ↦ z + 1`). -/
theorem cantor_odometer_intertwines_two_adic (b : CantorBoundary) :
    cantorToTwoAdicSequence (cantorCarryOdometer b) =
      odometerStepTwoAdic (cantorToTwoAdicSequence b) := by
  apply PrimePowerLimit.ext
  intro k
  change ((cantorPrefixNat k (cantorCarryOdometer b) : ℕ) : ZMod (2 ^ k)) =
    ((cantorPrefixNat k b : ℕ) : ZMod (2 ^ k)) + 1
  rw [cantor_prefix_odometer_nat]
  by_cases hall : ∀ j : Fin k, b j = true
  · have hpre := (cantor_prefix_all_true_iff k b).mp hall
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    split_ifs
    rw [Nat.cast_zero, hpre]
    symm
    calc
      ((2 ^ k - 1 : ℕ) : ZMod (2 ^ k)) + 1
          = ((2 ^ k - 1 + 1 : ℕ) : ZMod (2 ^ k)) := by rw [Nat.cast_add, Nat.cast_one]
      _ = ((2 ^ k : ℕ) : ZMod (2 ^ k)) := by rw [show 2 ^ k - 1 + 1 = 2 ^ k by omega]
      _ = 0 := ZMod.natCast_self (2 ^ k)
  · split_ifs
    rw [Nat.cast_add, Nat.cast_one]

/-- Transported odometer equivalence on `limit prefixDiagram` intertwining `odometerStepTwoAdic`. -/
theorem prefix_limit_odometer_intertwines_two_adic
    (x : ↑(CategoryTheory.Limits.limit prefixDiagram)) :
    prefixLimitHomeoTwoAdicSequence
        (prefixBoundaryLimitIso.hom.hom
          (cantorCarryOdometer ((TopCat.homeoOfIso prefixBoundaryLimitIso).symm x))) =
      odometerStepTwoAdic (prefixLimitHomeoTwoAdicSequence x) := by
  dsimp [prefixLimitHomeoTwoAdicSequence, cantorBoundaryHomeoTwoAdicSequence]
  have hsymm :
      (TopCat.homeoOfIso prefixBoundaryLimitIso).symm
          (prefixBoundaryLimitIso.hom.hom
            (cantorCarryOdometer ((TopCat.homeoOfIso prefixBoundaryLimitIso).symm x))) =
        cantorCarryOdometer ((TopCat.homeoOfIso prefixBoundaryLimitIso).symm x) :=
    (TopCat.homeoOfIso prefixBoundaryLimitIso).symm_apply_apply _
  rw [hsymm]
  exact cantor_odometer_intertwines_two_adic _

end CantorTwoAdicOdometer

end InfoGeometry.PureMath.FiniteFieldCoveringGalois

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.golay_frobenius_apply
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.golay_frobenius_order
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.x23_sub_one_factorization_f2
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.golay_generator_and_check_irreducible
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.golay_two_eleven_orbits_and_code
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.galF4OverF2EquivZMod2
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.hexacode_encode_injective
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.hexacode_min_weight_four
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.hexacode_hermitian_self_orthogonal
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.hexacode_frobenius_sheet_symmetry
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.hexacode_mog_lift_doubly_even
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.klein_deck_exhaustion
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.galTorusKleinEquivZMod2
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.klein_cover_fiber_card
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.klein_deck_invariant_iff_crosscap_subring
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.cantorBoundaryHomeoTwoAdicSequence
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.prefixLimitHomeoTwoAdicSequence
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.cantorBoundaryHomeoPadic2
#print axioms InfoGeometry.PureMath.FiniteFieldCoveringGalois.cantor_odometer_intertwines_two_adic
