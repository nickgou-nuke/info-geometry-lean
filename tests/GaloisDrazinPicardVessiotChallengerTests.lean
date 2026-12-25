/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.GaloisDrazinPicardVessiot
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gate 2 Challenger Boundary & Non-Triviality Probes for Unified Galois Bridges

Adversarial boundary, edge-case, faithfulness, and non-degeneracy probes covering R1–R4:
1. **R1 Boundary Probes**:
   - Coprime edge cases `m = 1` (`(ZMod (1 * n))ˣ ≃* (ZMod 1)ˣ × (ZMod n)ˣ`,
     `Gal(ℚ(ζ_{1*5})/ℚ) ≃* Gal(ℚ(ζ_1)/ℚ) × Gal(ℚ(ζ_5)/ℚ)`) and `m = 15, n = 7`
     (`gcd = 1`, `φ(105) = 48`).
   - Non-trivial `ProfiniteCyclotomicUnitLimit.Carrier` element `-1` mapping injectively into
     `ZHatUnits` and acting non-trivially by inversion on `ℚ/ℤ`.
   - Full faithfulness (`Function.Injective`) of `zHatUnitsRatModIntAut`.
2. **R2 Boundary Probes**:
   - Genuine non-commutativity obstruction `exp(A + B) ≠ exp(A) * exp(B)` for non-commuting
     `2 × 2` matrices, contrasted with Jordan–Chevalley Drazin splitting.
   - Non-trivial `t ≠ 0` parabolic unipotent inverse `(1 + t N)⁻¹ = 1 - t N`, `det = 1`,
     and loxodromic `γ ≠ 0, ω ≠ 0, t ≠ 0` (`det = 1`, `eta4` preserved, Euclidean metric
     NOT preserved).
   - Concrete `mat4WitnessM` Drazin index 2 non-triviality (`drazinRadPart ≠ 0`, explicit
     matrix entries of `exp(t • mat4WitnessM)`).
3. **R3 Boundary Probes**:
   - Distinct non-symmetric `J = 2` roots `![0, 1, 2, -1]` (`quarticCrossA/B/C` distinct and
     non-zero, Ferrari resolvent cubic, `I₂ ≠ 0`, `I₃ ≠ 0`, `V₄` vs `S₄` separation).
   - Degenerate/repeated root boundaries (`J = 0`, `![1, 1, 0, 0]`, and characteristic `2`
     over `ZMod 2`) without division-by-zero bugs.
4. **R4 Boundary Probes**:
   - `IsCoprime generator checkPolynomial` in `𝔽₂[X]` and `eval 1 ≠ 0` for both.
   - Exact Hexacode codewords of weights `0`, `4`, and `6`, and `f4FrobeniusAut` swapping
     `ω ≠ ω²`.
   - Klein cover deck action moving `0` (`torusGlideDeck.toHomeomorph 0 ≠ 0`) while preserving
     `quotientMap`, and `cantorCarryOdometer` carry-cascade `true, true, false, ...` matching
     `odometerStepTwoAdic` at stage `k = 3`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisDrazinPicardVessiotChallengerTests

open scoped BigOperators Matrix Polynomial
open CategoryTheory CategoryTheory.Limits

open InfoGeometry.Algebra.BostConnesGalois
open InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Combinatorics.BinaryCyclicGolayPolynomial
open InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock
open InfoGeometry.PureMath.ColimitLimitLatticeBridge
open InfoGeometry.PureMath.DrazinCoreCartanBridge
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.OzakiLimitDuality

open InfoGeometry.PureMath.GaloisCyclotomicCRTUnits
open InfoGeometry.PureMath.PicardVessiotKreinDrazin
open InfoGeometry.PureMath.MajoranaPolynomialGalois
open InfoGeometry.PureMath.FiniteFieldCoveringGalois
open InfoGeometry.PureMath.GaloisDrazinPicardVessiot

-- ============================================================================
-- Section 0: Trap T16 Non-Commutativity Witnesses for Carrier Rings
-- ============================================================================

section NonCommutativityWitnesses

theorem challenger_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  pv_mat2_real_noncomm

theorem challenger_mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  mat3_real_not_commute

theorem challenger_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  pv_mat4_real_noncomm

end NonCommutativityWitnesses

-- ============================================================================
-- Section 1: R1 Boundary Probes
-- ============================================================================

section R1BoundaryProbes

theorem test_r1_coprime_one_left_edge (n : ℕ) [NeZero n] :
    Nonempty ((ZMod (1 * n))ˣ ≃* (ZMod 1)ˣ × (ZMod n)ˣ) ∧
    (∀ u : (ZMod 1)ˣ, u = 1) ∧
    (∀ u : (ZMod (1 * n))ˣ,
      (zmodUnitsChineseRemainder (Nat.coprime_one_left n) u).2 =
        ZMod.unitsMap (dvd_mul_left n 1) u) := by
  refine ⟨⟨zmodUnitsChineseRemainder (Nat.coprime_one_left n)⟩, fun u => Subsingleton.elim u 1,
    fun u => (zmod_units_chinese_remainder_apply (Nat.coprime_one_left n) u).2.2.2⟩

theorem test_r1_cyclotomic_coprime_one_five_and_15_7 :
    Nonempty (Gal(CyclotomicField (1 * 5) ℚ / ℚ) ≃*
        Gal(CyclotomicField 1 ℚ / ℚ) × Gal(CyclotomicField 5 ℚ / ℚ)) ∧
    Subsingleton Gal(CyclotomicField 1 ℚ / ℚ) ∧
    Nonempty (Gal(CyclotomicField (15 * 7) ℚ / ℚ) ≃*
        Gal(CyclotomicField 15 ℚ / ℚ) × Gal(CyclotomicField 7 ℚ / ℚ)) ∧
    Fintype.card (ZMod (15 * 7))ˣ = 48 ∧
    Fintype.card ((ZMod 15)ˣ × (ZMod 7)ˣ) = 48 ∧
    Nat.card Gal(CyclotomicField (15 * 7) ℚ / ℚ) = 48 := by
  have hcop15 : Nat.Coprime 1 5 := Nat.coprime_one_left 5
  have hcop157 : Nat.Coprime 15 7 := by decide
  have hsub1 : Subsingleton Gal(CyclotomicField 1 ℚ / ℚ) :=
    (cyclotomicGalEquivZModUnits 1).toEquiv.subsingleton
  have hcard105 : Fintype.card (ZMod (15 * 7))ˣ = 48 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_mul hcop157]
    have h15 : Nat.totient 15 = 8 := by decide
    have h7 : Nat.totient 7 = 6 := by decide
    rw [h15, h7]
  have hcard_prod : Fintype.card ((ZMod 15)ˣ × (ZMod 7)ˣ) = 48 := by
    rw [← Fintype.card_congr (zmodUnitsChineseRemainder hcop157).toEquiv]
    exact hcard105
  have hgal105 : Nat.card Gal(CyclotomicField (15 * 7) ℚ / ℚ) = 48 := by
    rw [Nat.card_congr (cyclotomicGalEquivZModUnits (15 * 7)).toEquiv, Nat.card_eq_fintype_card]
    exact hcard105
  exact ⟨⟨cyclotomicGalCRTMulEquiv hcop15⟩, hsub1, ⟨cyclotomicGalCRTMulEquiv hcop157⟩,
    hcard105, hcard_prod, hgal105⟩

private def unit2Mod105 : (ZMod (15 * 7))ˣ where
  val := 2
  inv := 53
  val_inv := by decide
  inv_val := by decide

private def unit2Mod15 : (ZMod 15)ˣ where
  val := 2
  inv := 8
  val_inv := by decide
  inv_val := by decide

private def unit2Mod7 : (ZMod 7)ˣ where
  val := 2
  inv := 4
  val_inv := by decide
  inv_val := by decide

theorem test_r1_crt_mod_15_7_concrete_unit :
    zmodUnitsChineseRemainder (by decide : Nat.Coprime 15 7) unit2Mod105 =
      (unit2Mod15, unit2Mod7) := by
  have h := zmod_units_chinese_remainder_apply (by decide : Nat.Coprime 15 7) unit2Mod105
  ext1
  · exact Units.ext (by
      rw [h.1]
      change ZMod.castHom (dvd_mul_right 15 7) (ZMod 15) (2 : ZMod 105) = (2 : ZMod 15)
      decide)
  · exact Units.ext (by
      rw [h.2.1]
      change ZMod.castHom (dvd_mul_left 7 15) (ZMod 7) (2 : ZMod 105) = (2 : ZMod 7)
      decide)

private def carrierNegOne : InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit.Carrier :=
  ⟨fun _ => -1, fun {n m} h => by
    apply Units.ext
    change (ZMod.castHom h (ZMod n)) (-1 : ZMod m) = (-1 : ZMod n)
    rw [map_neg, map_one]⟩

private lemma rat_mod_int_one_third_ne_neg :
    (QuotientAddGroup.mk (-1 / 3 : ℚ) : RatModInt) ≠ QuotientAddGroup.mk (1 / 3 : ℚ) := by
  intro heq
  rw [QuotientAddGroup.eq] at heq
  rcases heq with ⟨k, hk⟩
  change ((k : ℤ) : ℚ) = -(-1 / 3 : ℚ) + (1 / 3 : ℚ) at hk
  have hk' : ((k : ℤ) : ℚ) = (2 / 3 : ℚ) := by linarith
  have hk_mul : (3 : ℚ) * (k : ℤ) = 2 := by linarith
  have hk_int : (3 : ℤ) * k = 2 := by exact_mod_cast hk_mul
  omega

theorem test_r1_carrier_neg_one_nontrivial_action :
    carrierNegOne ≠ 1 ∧
    profiniteCarrierToZHatUnits carrierNegOne ≠ 1 ∧
    zHatUnitsRatModIntAut (profiniteCarrierToZHatUnits carrierNegOne)
        (QuotientAddGroup.mk (1 / 3 : ℚ)) =
      QuotientAddGroup.mk (-1 / 3 : ℚ) ∧
    zHatUnitsRatModIntAut (profiniteCarrierToZHatUnits carrierNegOne)
        (QuotientAddGroup.mk (1 / 3 : ℚ)) ≠
      QuotientAddGroup.mk (1 / 3 : ℚ) := by
  have hcar_ne : carrierNegOne ≠ 1 := by
    intro h
    have h3 := congrArg (fun c : Carrier => (coordinate c 3 : ZMod 3)) h
    have hne : (-1 : ZMod 3) ≠ 1 := by decide
    exact hne h3
  have hz_ne : profiniteCarrierToZHatUnits carrierNegOne ≠ 1 := by
    intro h
    apply hcar_ne
    apply profinite_carrier_to_zhat_units_injective
    simpa only [map_one] using h
  have hval3 : ((-1 : ℤ) : ZMod (1 / 3 : ℚ).den) =
      ((profiniteCarrierToZHatUnits carrierNegOne).val ⟨(1 / 3 : ℚ).den, (1 / 3 : ℚ).pos⟩).val := by
    change ((-1 : ℤ) : ZMod (1 / 3 : ℚ).den) = ((-1 : (ZMod (1 / 3 : ℚ).den)ˣ) : ZMod (1 / 3 : ℚ).den)
    simp
  have hact :
      zHatUnitsRatModIntAut (profiniteCarrierToZHatUnits carrierNegOne)
          (QuotientAddGroup.mk (1 / 3 : ℚ)) =
        QuotientAddGroup.mk (-1 / 3 : ℚ) := by
    have hcompat := (bost_connes_algebra_phase_galois_compat (-1) (1 / 3 : ℚ) 1).2.2
      (profiniteCarrierToZHatUnits carrierNegOne) hval3
    rw [hcompat]
    congr 1
    unfold galoisAction
    norm_num
  refine ⟨hcar_ne, hz_ne, hact, ?_⟩
  rw [hact]
  exact rat_mod_int_one_third_ne_neg

/-- Full faithfulness probe: `zHatUnitsRatModIntAut` is injective on `ZHatUnits`, so every
`u ≠ 1` acts non-trivially on `ℚ/ℤ`. -/
theorem test_r1_zhat_units_rat_mod_int_aut_faithful :
    Function.Injective zHatUnitsRatModIntAut := by
  intro u v huv
  apply ZHatUnits.ext
  funext N
  rcases eq_or_ne (N : ℕ) 1 with h1 | hne1
  · have hN1 : N = 1 := PNat.coe_inj.mp h1
    rw [hN1]
    have hZ1 : Subsingleton (ZMod ((1 : ℕ+) : ℕ)) := by
      change Subsingleton (ZMod 1)
      infer_instance
    exact Units.ext (Subsingleton.elim _ _)
  · have h2le : 2 ≤ (N : ℕ) := by
      have hpos : 0 < (N : ℕ) := N.pos
      omega
    let r : ℚ := (1 : ℚ) / (N : ℕ)
    have hr_den : r.den = (N : ℕ) := by
      dsimp [r]
      simp
    have hcast_u : ∀ (M : ℕ+), M = N →
        ((((u.val N).val : ZMod (N : ℕ)).val : ℤ) : ZMod (M : ℕ)) = (u.val M).val := by
      rintro M rfl
      simp
    have hcast_v : ∀ (M : ℕ+), M = N →
        ((((v.val N).val : ZMod (N : ℕ)).val : ℤ) : ZMod (M : ℕ)) = (v.val M).val := by
      rintro M rfl
      simp
    have hact_u : zHatUnitsRatModIntAut u (QuotientAddGroup.mk r) =
        QuotientAddGroup.mk (galoisAction (((u.val N).val : ZMod (N : ℕ)).val : ℤ) r) :=
      (bost_connes_algebra_phase_galois_compat
        (((u.val N).val : ZMod (N : ℕ)).val : ℤ) r 1).2.2 u
        (hcast_u ⟨r.den, r.pos⟩ (PNat.coe_inj.mp hr_den))
    have hact_v : zHatUnitsRatModIntAut v (QuotientAddGroup.mk r) =
        QuotientAddGroup.mk (galoisAction (((v.val N).val : ZMod (N : ℕ)).val : ℤ) r) :=
      (bost_connes_algebra_phase_galois_compat
        (((v.val N).val : ZMod (N : ℕ)).val : ℤ) r 1).2.2 v
        (hcast_v ⟨r.den, r.pos⟩ (PNat.coe_inj.mp hr_den))
    have hq_eq : zHatUnitsRatModIntAut u (QuotientAddGroup.mk r) =
        zHatUnitsRatModIntAut v (QuotientAddGroup.mk r) := by
      rw [huv]
    rw [hact_u, hact_v, QuotientAddGroup.eq] at hq_eq
    rcases hq_eq with ⟨k, hk⟩
    have hne0 : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
    have hgal_u : galoisAction (((u.val N).val : ZMod (N : ℕ)).val : ℤ) r =
        (((u.val N).val : ZMod (N : ℕ)).val : ℚ) / (N : ℕ) := by
      unfold galoisAction
      dsimp [r]
      simp only [Int.cast_natCast]
      ring
    have hgal_v : galoisAction (((v.val N).val : ZMod (N : ℕ)).val : ℤ) r =
        (((v.val N).val : ZMod (N : ℕ)).val : ℚ) / (N : ℕ) := by
      unfold galoisAction
      dsimp [r]
      simp only [Int.cast_natCast]
      ring
    change ((k : ℤ) : ℚ) =
        -(galoisAction (((u.val N).val : ZMod (N : ℕ)).val : ℤ) r) +
          galoisAction (((v.val N).val : ZMod (N : ℕ)).val : ℤ) r at hk
    rw [hgal_u, hgal_v] at hk
    have hdiff_q : ((((v.val N).val : ZMod (N : ℕ)).val : ℚ) -
        (((u.val N).val : ZMod (N : ℕ)).val : ℚ)) = (N : ℕ) * (k : ℤ) := by
      field_simp [hne0] at hk
      linarith
    have hdiff_z : (((v.val N).val : ZMod (N : ℕ)).val : ℤ) -
        (((u.val N).val : ZMod (N : ℕ)).val : ℤ) = (N : ℤ) * k := by
      exact_mod_cast hdiff_q
    have hdvd : (N : ℤ) ∣ (((v.val N).val : ZMod (N : ℕ)).val : ℤ) -
        (((u.val N).val : ZMod (N : ℕ)).val : ℤ) := ⟨k, hdiff_z⟩
    have hzmod := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (N : ℕ)).mpr hdvd
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hzmod
    exact Units.ext hzmod.symm

end R1BoundaryProbes

-- ============================================================================
-- Section 2: R2 Boundary Probes
-- ============================================================================

section R2BoundaryProbes

open scoped Matrix.Norms.Operator

private def noncommA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
private def noncommB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private def shearUnit2 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := !![1, -1; 0, 1]
  inv := !![1, 1; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-commutativity probe: when `A * B ≠ B * A`, `exp(A + B) ≠ exp(A) * exp(B)`, in sharp
contrast to the commuting Jordan–Chevalley Drazin exponential splitting. -/
theorem test_r2_noncommuting_exp_fails_split :
    noncommA * noncommB ≠ noncommB * noncommA ∧
    NormedSpace.exp (noncommA + noncommB) ≠
      NormedSpace.exp noncommA * NormedSpace.exp noncommB := by
  have hnc : noncommA * noncommB ≠ noncommB * noncommA := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [noncommA, noncommB, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hconj : noncommA + noncommB =
      (shearUnit2 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, 0] *
        ((shearUnit2⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [noncommA, noncommB, shearUnit2, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.add_apply]; norm_num)
  have hdiagA : noncommA = Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [noncommA]
  have hexp_diag : NormedSpace.exp (Matrix.diagonal ![(1 : ℝ), 0]) =
      Matrix.diagonal ![Real.exp 1, 1] := by
    rw [Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  have hexp_sum : NormedSpace.exp (noncommA + noncommB) =
      (shearUnit2 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![Real.exp 1, 1] *
        ((shearUnit2⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hconj, Matrix.exp_units_conj, hexp_diag]
  have hexp_A : NormedSpace.exp noncommA = Matrix.diagonal ![Real.exp 1, 1] := by
    rw [hdiagA, hexp_diag]
  have hB_eq : noncommB = parabolicNilp2 := rfl
  have hexp_B : NormedSpace.exp noncommB = 1 + noncommB := by
    rw [hB_eq]
    simpa [one_smul] using parabolic_unipotent_exp_eq 1
  refine ⟨hnc, ?_⟩
  intro h_eq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h_eq
  rw [hexp_sum, hexp_A, hexp_B] at h01
  have hL :
      ((shearUnit2 : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![Real.exp 1, 1] *
        ((shearUnit2⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 =
      Real.exp 1 - 1 := by
    simp only [shearUnit2, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hR : (Matrix.diagonal ![Real.exp 1, 1] * (1 + noncommB)) 0 1 = Real.exp 1 := by
    simp only [noncommB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hL, hR] at h01
  linarith

theorem test_r2_parabolic_nontrivial_inverse_and_loxodromic_indefinite_signature
    {t γ ω : ℝ} (ht : t ≠ 0) (hγ : γ ≠ 0) :
    (1 + t • parabolicNilp2) * (1 - t • parabolicNilp2) = 1 ∧
    NormedSpace.exp (t • parabolicNilp2) ≠ 1 ∧
    Matrix.det (NormedSpace.exp (t • parabolicNilp2)) = 1 ∧
    Matrix.det (NormedSpace.exp (t • aLox γ ω)) = 1 ∧
    (NormedSpace.exp (t • aLox γ ω))ᵀ * eta4 * NormedSpace.exp (t • aLox γ ω) = eta4 ∧
    (NormedSpace.exp (t • aLox γ ω))ᵀ * (1 : M4) * NormedSpace.exp (t • aLox γ ω) ≠ 1 := by
  have hinv : (1 + t • parabolicNilp2) * (1 - t • parabolicNilp2) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [parabolicNilp2, Matrix.mul_apply, Fin.sum_univ_two]
  have hne1 : NormedSpace.exp (t • parabolicNilp2) ≠ 1 := by
    rw [parabolic_unipotent_exp_eq]
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    simp [parabolicNilp2] at h01
    exact ht h01
  have hdet_lox : Matrix.det (NormedSpace.exp (t • aLox γ ω)) = 1 := by
    rw [loxodromic_exp_closed_form]
    have hhyp : Real.cosh (t * γ) • (1 : M4) + Real.sinh (t * γ) • jPara =
        Matrix.diagonal ![Real.exp (t * γ), Real.exp (t * γ),
          Real.exp (-(t * γ)), Real.exp (-(t * γ))] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jPara, Real.cosh_eq, Real.sinh_eq] <;> ring
    have hdet_hyp : Matrix.det (Real.cosh (t * γ) • (1 : M4) + Real.sinh (t * γ) • jPara) = 1 := by
      rw [hhyp, Matrix.det_diagonal, Fin.prod_univ_four]
      simp [← Real.exp_add]
    have hrot : Real.cos (t * ω) • (1 : M4) + Real.sin (t * ω) • iOsc =
        !![Real.cos (t * ω), -Real.sin (t * ω), 0, 0;
           Real.sin (t * ω), Real.cos (t * ω), 0, 0;
           0, 0, Real.cos (t * ω), -Real.sin (t * ω);
           0, 0, Real.sin (t * ω), Real.cos (t * ω)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [iOsc]
    have hdet_rot : Matrix.det (Real.cos (t * ω) • (1 : M4) + Real.sin (t * ω) • iOsc) = 1 := by
      rw [hrot, Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp [Matrix.det_fin_three, Fin.succAbove]
      have hcs : Real.cos (t * ω) ^ 2 + Real.sin (t * ω) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (t * ω)
      have hid : Real.cos (t * ω) * (Real.cos (t * ω) * Real.cos (t * ω) * Real.cos (t * ω) +
            Real.cos (t * ω) * Real.sin (t * ω) * Real.sin (t * ω)) +
          Real.sin (t * ω) * (Real.sin (t * ω) * Real.cos (t * ω) * Real.cos (t * ω) +
            Real.sin (t * ω) * Real.sin (t * ω) * Real.sin (t * ω)) =
          (Real.cos (t * ω) ^ 2 + Real.sin (t * ω) ^ 2) ^ 2 := by ring
      rw [hid, hcs, one_pow]
    rw [Matrix.det_mul, hdet_hyp, hdet_rot, mul_one]
  have heuc_ne :
      (NormedSpace.exp (t • aLox γ ω))ᵀ * (1 : M4) * NormedSpace.exp (t • aLox γ ω) ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : M4 => M 0 0) h
    rw [loxodromic_exp_closed_form] at h00
    have hhyp : Real.cosh (t * γ) • (1 : M4) + Real.sinh (t * γ) • jPara =
        Matrix.diagonal ![Real.exp (t * γ), Real.exp (t * γ),
          Real.exp (-(t * γ)), Real.exp (-(t * γ))] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jPara, Real.cosh_eq, Real.sinh_eq] <;> ring
    have h00_val :
        ((Matrix.diagonal ![Real.exp (t * γ), Real.exp (t * γ),
            Real.exp (-(t * γ)), Real.exp (-(t * γ))] *
            (Real.cos (t * ω) • (1 : M4) + Real.sin (t * ω) • iOsc))ᵀ * (1 : M4) *
          (Matrix.diagonal ![Real.exp (t * γ), Real.exp (t * γ),
            Real.exp (-(t * γ)), Real.exp (-(t * γ))] *
            (Real.cos (t * ω) • (1 : M4) + Real.sin (t * ω) • iOsc))) 0 0 =
          Real.exp (t * γ) ^ 2 := by
      have hcs : Real.cos (t * ω) ^ 2 + Real.sin (t * ω) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (t * ω)
      simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      simp [iOsc]
      calc
        Real.exp (t * γ) * Real.cos (t * ω) * (Real.exp (t * γ) * Real.cos (t * ω)) +
            Real.exp (t * γ) * Real.sin (t * ω) * (Real.exp (t * γ) * Real.sin (t * ω))
            = Real.exp (t * γ) ^ 2 * (Real.cos (t * ω) ^ 2 + Real.sin (t * ω) ^ 2) := by ring
        _ = Real.exp (t * γ) ^ 2 := by rw [hcs, mul_one]
    rw [hhyp, h00_val] at h00
    have hexp_pos : 0 < Real.exp (t * γ) := Real.exp_pos (t * γ)
    have hsq1 : Real.exp (t * γ) = 1 := by
      have h1' : (Real.exp (t * γ) - 1) * (Real.exp (t * γ) + 1) = 0 := by
        calc
          (Real.exp (t * γ) - 1) * (Real.exp (t * γ) + 1) = Real.exp (t * γ) ^ 2 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr (by simpa using h00)
      rcases mul_eq_zero.mp h1' with hsub | hadd
      · exact sub_eq_zero.mp hsub
      · linarith
    have htγ : t * γ = 0 := Real.exp_injective (by simpa [Real.exp_zero] using hsq1)
    rcases mul_eq_zero.mp htγ with ht0 | hγ0
    · exact ht ht0
    · exact hγ hγ0
  exact ⟨hinv, hne1, parabolic_unipotent_det t, hdet_lox,
    loxodromic_exp_preserves_krein γ ω t, heuc_ne⟩

theorem test_r2_mat4_witness_nontrivial_radical {t : ℝ} (ht : t ≠ 0) :
    drazinRadPart mat4WitnessM mat4WitnessMD ≠ 0 ∧
    (1 + t • drazinRadPart mat4WitnessM mat4WitnessMD) ≠ 1 ∧
    NormedSpace.exp (t • mat4WitnessM) 0 0 = Real.exp t ∧
    NormedSpace.exp (t • mat4WitnessM) 2 3 = t := by
  have hrad_ne : drazinRadPart mat4WitnessM mat4WitnessMD ≠ 0 := by
    intro h
    have h23 := congrArg (fun M : M4 => M 2 3) h
    rw [mat4_witness_rad_part_eq] at h23
    norm_num at h23
  have hpoly_ne : (1 + t • drazinRadPart mat4WitnessM mat4WitnessMD) ≠ 1 := by
    intro h
    have h23 := congrArg (fun M : M4 => M 2 3) h
    rw [mat4_witness_rad_part_eq] at h23
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] at h23
    norm_num at h23
    exact ht h23
  have hcore_exp : NormedSpace.exp (t • drazinCorePart mat4WitnessM mat4WitnessMD) =
      Matrix.diagonal ![Real.exp t, Real.exp t, 1, 1] := by
    rw [mat4_witness_core_part_eq]
    have hdiag : t • mat4WitnessMD = Matrix.diagonal ![t, t, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat4WitnessMD]
    rw [hdiag, Matrix.exp_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  have hexp := (mat4_witness_drazin_exp_splitting t).1
  rw [hcore_exp, mat4_witness_rad_part_eq] at hexp
  have h00 : NormedSpace.exp (t • mat4WitnessM) 0 0 = Real.exp t := by
    rw [hexp]
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  have h23 : NormedSpace.exp (t • mat4WitnessM) 2 3 = t := by
    rw [hexp]
    simp [Matrix.mul_apply, Fin.sum_univ_four]
  exact ⟨hrad_ne, hpoly_ne, h00, h23⟩

end R2BoundaryProbes

-- ============================================================================
-- Section 3: R3 Boundary Probes
-- ============================================================================

section R3BoundaryProbes

private def quarticRootsDistinct : Fin 4 → ℝ := ![0, 1, 2, -1]
private def quarticRootsRepeated : Fin 4 → ℝ := ![1, 1, 0, 0]

theorem test_r3_distinct_quartic_v4_vs_s4_and_invariants :
    quarticCrossA quarticRootsDistinct = -3 ∧
    quarticCrossB quarticRootsDistinct = -4 ∧
    quarticCrossC quarticRootsDistinct = -1 ∧
    quarticCrossA quarticRootsDistinct ≠ quarticCrossB quarticRootsDistinct ∧
    quarticCrossB quarticRootsDistinct ≠ quarticCrossC quarticRootsDistinct ∧
    quarticCrossA quarticRootsDistinct ≠ quarticCrossC quarticRootsDistinct ∧
    quarticRootI2 quarticRootsDistinct = 13 ∧
    quarticClearedApolarI2 (majoranaElemSymm 4 1 quarticRootsDistinct)
      (majoranaElemSymm 4 2 quarticRootsDistinct)
      (majoranaElemSymm 4 3 quarticRootsDistinct)
      (majoranaElemSymm 4 4 quarticRootsDistinct) = 156 ∧
    quarticCatalecticantI3 (12 : ℝ) (-3 * 2) (2 * (-1)) (-3 * (-2)) (12 * 0) = -280 ∧
    (Polynomial.X - Polynomial.C (quarticMatchPairA quarticRootsDistinct)) *
      (Polynomial.X - Polynomial.C (quarticMatchPairB quarticRootsDistinct)) *
      (Polynomial.X - Polynomial.C (quarticMatchPairC quarticRootsDistinct)) =
        Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C (4 : ℝ) * Polynomial.X -
          Polynomial.C (4 : ℝ) ∧
    Equiv.swap (1 : Fin 4) 2 ∉ kleinFourSubgroup ∧
    quarticCrossA (quarticRootsDistinct ∘ Equiv.swap 1 2) ≠
      quarticCrossA quarticRootsDistinct ∧
    quarticRootI2 (quarticRootsDistinct ∘ Equiv.swap 1 2) =
      quarticRootI2 quarticRootsDistinct := by
  have hca : quarticCrossA quarticRootsDistinct = -3 := by
    unfold quarticCrossA; norm_num [quarticRootsDistinct]
  have hcb : quarticCrossB quarticRootsDistinct = -4 := by
    unfold quarticCrossB; norm_num [quarticRootsDistinct]
  have hcc : quarticCrossC quarticRootsDistinct = -1 := by
    unfold quarticCrossC; norm_num [quarticRootsDistinct]
  have he1 : majoranaElemSymm 4 1 quarticRootsDistinct = 2 := by
    rw [majorana_elem_symm_one, Fin.sum_univ_four]; norm_num [quarticRootsDistinct]
  have he2 : majoranaElemSymm 4 2 quarticRootsDistinct = -1 := by
    rw [majorana_elem_symm_eq_multiset_esymm, Finset.esymm_map_val quarticRootsDistinct Finset.univ 2]
    have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
        {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
    rw [hcards, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [quarticRootsDistinct]
  have he3 : majoranaElemSymm 4 3 quarticRootsDistinct = -2 := by
    rw [majorana_elem_symm_eq_multiset_esymm, Finset.esymm_map_val quarticRootsDistinct Finset.univ 3]
    have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
        {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by decide
    rw [hcards, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [quarticRootsDistinct]
  have he4 : majoranaElemSymm 4 4 quarticRootsDistinct = 0 := by
    rw [majorana_elem_symm_eq_multiset_esymm, Finset.esymm_map_val quarticRootsDistinct Finset.univ 4]
    have hcards : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {{0, 1, 2, 3}} := by decide
    rw [hcards, Finset.sum_singleton]
    norm_num [quarticRootsDistinct]
  have hi2 : quarticRootI2 quarticRootsDistinct = 13 := by
    unfold quarticRootI2; rw [he1, he2, he3, he4]; norm_num
  have hcl : quarticClearedApolarI2 (majoranaElemSymm 4 1 quarticRootsDistinct)
      (majoranaElemSymm 4 2 quarticRootsDistinct)
      (majoranaElemSymm 4 3 quarticRootsDistinct)
      (majoranaElemSymm 4 4 quarticRootsDistinct) = 156 := by
    rw [(quartic_root_i2_newton_girard_and_cross_identities quarticRootsDistinct).1, hi2]
    norm_num
  have hi3 : quarticCatalecticantI3 (12 : ℝ) (-3 * 2) (2 * (-1)) (-3 * (-2)) (12 * 0) = -280 := by
    rw [quartic_catalecticant_i3_formula]
    norm_num
  have hferrari :
      (Polynomial.X - Polynomial.C (quarticMatchPairA quarticRootsDistinct)) *
        (Polynomial.X - Polynomial.C (quarticMatchPairB quarticRootsDistinct)) *
        (Polynomial.X - Polynomial.C (quarticMatchPairC quarticRootsDistinct)) =
          Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C (4 : ℝ) * Polynomial.X -
            Polynomial.C (4 : ℝ) := by
    rw [quartic_ferrari_resolvent_cubic, he1, he2, he3, he4]
    norm_num
    ring
  have hnot_v4 : Equiv.swap (1 : Fin 4) 2 ∉ kleinFourSubgroup := by
    intro h
    rcases h with h1 | h2 | h3 | h4
    · have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) => τ 1) h1
      exact absurd h0 (by decide)
    · have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) => τ 0) h2
      change (0 : Fin 4) = 1 at h0
      exact absurd h0 (by decide)
    · have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) => τ 0) h3
      change (0 : Fin 4) = 2 at h0
      exact absurd h0 (by decide)
    · have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) => τ 0) h4
      change (0 : Fin 4) = 3 at h0
      exact absurd h0 (by decide)
  have hcross_chg : quarticCrossA (quarticRootsDistinct ∘ Equiv.swap 1 2) ≠
      quarticCrossA quarticRootsDistinct := by
    have hval : quarticCrossA (quarticRootsDistinct ∘ Equiv.swap 1 2) = -4 := by
      unfold quarticCrossA
      have hs0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have hs1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
      have hs2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
      have hs3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
      simp [hs0, hs1, hs2, hs3, quarticRootsDistinct]
      norm_num
    rw [hval, hca]
    norm_num
  have hi2_inv := (quartic_root_i2_perm_invariant quarticRootsDistinct (Equiv.swap 1 2)).1
  exact ⟨hca, hcb, hcc, by rw [hca, hcb]; norm_num, by rw [hcb, hcc]; norm_num,
    by rw [hca, hcc]; norm_num, hi2, hcl, hi3, hferrari, hnot_v4, hcross_chg, hi2_inv⟩

theorem test_r3_degenerate_j0_repeated_and_char2 (r0 : Fin (2 * 0) → ℚ) :
    majoranaPolyOfRoots 0 r0 = 1 ∧
    (majoranaPolyOfRoots 0 r0).natDegree = 0 ∧
    (majoranaPolyOfRoots 2 quarticRootsRepeated).natDegree = 4 ∧
    quarticCrossA quarticRootsRepeated = 0 ∧
    quarticCrossB quarticRootsRepeated = 1 ∧
    quarticCrossC quarticRootsRepeated = 1 ∧
    quarticRootI2 quarticRootsRepeated = 1 ∧
    ((2 : ℝ) * majoranaElemSymm 4 2 quarticRootsRepeated =
      (-1 : ℝ) ^ (2 + 1) *
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal 2 with a.1 < 2,
          (-1 : ℝ) ^ a.1 * majoranaElemSymm 4 a.1 quarticRootsRepeated *
            majoranaPowerSum 4 a.2 quarticRootsRepeated) ∧
    (4 * quarticRootI2 (![(0 : ZMod 2), 1, 0, 1]) =
      majoranaPowerSum 4 1 (![(0 : ZMod 2), 1, 0, 1]) ^ 4 -
        8 * majoranaPowerSum 4 1 (![(0 : ZMod 2), 1, 0, 1]) ^ 2 *
          majoranaPowerSum 4 2 (![(0 : ZMod 2), 1, 0, 1]) +
        12 * majoranaPowerSum 4 1 (![(0 : ZMod 2), 1, 0, 1]) *
          majoranaPowerSum 4 3 (![(0 : ZMod 2), 1, 0, 1]) +
        7 * majoranaPowerSum 4 2 (![(0 : ZMod 2), 1, 0, 1]) ^ 2 -
        12 * majoranaPowerSum 4 4 (![(0 : ZMod 2), 1, 0, 1])) := by
  have hp0 : majoranaPolyOfRoots 0 r0 = 1 := by
    unfold majoranaPolyOfRoots
    simp
  have hca : quarticCrossA quarticRootsRepeated = 0 := by
    unfold quarticCrossA; norm_num [quarticRootsRepeated]
  have hcb : quarticCrossB quarticRootsRepeated = 1 := by
    unfold quarticCrossB; norm_num [quarticRootsRepeated]
  have hcc : quarticCrossC quarticRootsRepeated = 1 := by
    unfold quarticCrossC; norm_num [quarticRootsRepeated]
  have hi2 : quarticRootI2 quarticRootsRepeated = 1 := by
    have h := (quartic_root_i2_newton_girard_and_cross_identities quarticRootsRepeated).2.1
    rw [hca, hcb, hcc] at h
    linarith
  have hng2 := majorana_newton_girard_recurrence 4 2 quarticRootsRepeated
  have hchar2 := (quartic_root_i2_newton_girard_and_cross_identities
    (![(0 : ZMod 2), 1, 0, 1])).2.2
  exact ⟨hp0, majorana_poly_of_roots_nat_degree 0 r0,
    majorana_poly_of_roots_nat_degree 2 quarticRootsRepeated, hca, hcb, hcc, hi2, hng2, hchar2⟩

end R3BoundaryProbes

-- ============================================================================
-- Section 4: R4 Boundary Probes
-- ============================================================================

section R4BoundaryProbes

theorem test_r4_golay_coprime_and_eval_one :
    IsCoprime generator checkPolynomial ∧
    Polynomial.eval 1 generator ≠ 0 ∧
    Polynomial.eval 1 checkPolynomial ≠ 0 := by
  have hirr := golay_generator_and_check_irreducible
  have hne : generator ≠ checkPolynomial := by
    intro h
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 1) h
    have h1 : generator.coeff 1 = 0 := by
      simp [generator, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have h2 : checkPolynomial.coeff 1 = 1 := by
      simp [checkPolynomial, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
    rw [h1, h2] at hc
    exact zero_ne_one hc
  have hndvd : ¬ generator ∣ checkPolynomial := by
    rintro ⟨q, hq⟩
    rcases hirr.2.isUnit_or_isUnit hq with hu | hu
    · exact hirr.1.not_isUnit hu
    · have hassoc : Associated generator checkPolynomial := ⟨hu.unit, by simp [← hq]⟩
      have hmonic1 : generator.Monic := by
        have hcoeff11 : generator.coeff 11 = 1 := by
          simp [generator, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        have hdeg_le : generator.degree ≤ (11 : ℕ) := by
          have hle10 : (10 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle6 : (6 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle5 : (5 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle4 : (4 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle2 : (2 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle0 : (0 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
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
        have hdeg : generator.degree = (11 : ℕ) :=
          le_antisymm hdeg_le (Polynomial.le_degree_of_ne_zero (by rw [hcoeff11]; exact one_ne_zero))
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          Polynomial.natDegree_eq_of_degree_eq_some hdeg, hcoeff11]
      have hmonic2 : checkPolynomial.Monic := by
        have hcoeff11 : checkPolynomial.coeff 11 = 1 := by
          simp [checkPolynomial, Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X]
        have hdeg_le : checkPolynomial.degree ≤ (11 : ℕ) := by
          have hle9 : (9 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle7 : (7 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle6 : (6 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle5 : (5 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle1 : (1 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
          have hle0 : (0 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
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
        have hdeg : checkPolynomial.degree = (11 : ℕ) :=
          le_antisymm hdeg_le (Polynomial.le_degree_of_ne_zero (by rw [hcoeff11]; exact one_ne_zero))
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          Polynomial.natDegree_eq_of_degree_eq_some hdeg, hcoeff11]
      exact hne (Polynomial.eq_of_monic_of_associated hmonic1 hmonic2 hassoc)
  have hcop : IsCoprime generator checkPolynomial :=
    (hirr.1.coprime_iff_not_dvd).mpr hndvd
  have hev1 : Polynomial.eval 1 generator ≠ 0 := by
    simp [generator]
  have hev2 : Polynomial.eval 1 checkPolynomial ≠ 0 := by
    simp [checkPolynomial]
  exact ⟨hcop, hev1, hev2⟩

private noncomputable def hexMsgWeight4 : Fin 3 → F4 := ![1, 0, 0]
private noncomputable def hexMsgWeight6 : Fin 3 → F4 := ![1, hexOmega, 1]

theorem test_r4_hexacode_weights_0_4_6_and_frobenius_swap :
    hexacodeWeight (hexacodeEncode hexOmega 0) = 0 ∧
    hexacodeWeight (hexacodeEncode hexOmega hexMsgWeight4) = 4 ∧
    hexacodeWeight (hexacodeEncode hexOmega hexMsgWeight6) = 6 ∧
    hexOmega ≠ hexOmega ^ 2 ∧
    f4FrobeniusAut hexOmega = hexOmega ^ 2 ∧
    f4FrobeniusAut (hexOmega ^ 2) = hexOmega := by
  have h2 : (2 : F4) = 0 := by
    have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
    have hm := congrArg (algebraMap (ZMod 2) F4) h2z
    rwa [map_natCast, map_zero] at hm
  have hω0 : hexOmega ≠ 0 := by
    intro h0
    have hm := hex_omega_minimal_poly
    rw [h0] at hm
    norm_num at hm
  have hω_ne_sq : hexOmega ≠ hexOmega ^ 2 := by
    intro h
    have h1 : hexOmega = 1 :=
      mul_left_cancel₀ hω0 (by rw [← pow_two, ← h, mul_one])
    exact hex_omega_ne_one h1
  have hw0 : hexacodeWeight (hexacodeEncode hexOmega 0) = 0 := by
    rw [map_zero]
    unfold hexacodeWeight
    simp
  have hw4 : hexacodeWeight (hexacodeEncode hexOmega hexMsgWeight4) = 4 := by
    have hvec : hexacodeEncode hexOmega hexMsgWeight4 = ![1, 0, 0, 1, 1, 1] := by
      ext i
      fin_cases i <;> simp [hexacodeEncode, hexMsgWeight4]
    rw [hvec, hexacodeWeight, Finset.card_filter, Fin.sum_univ_six]
    simp
  have hw6 : hexacodeWeight (hexacodeEncode hexOmega hexMsgWeight6) = 6 := by
    have h3 : (1 : F4) + hexOmega + 1 = hexOmega := by
      calc
        (1 : F4) + hexOmega + 1 = (2 : F4) + hexOmega := by ring
        _ = 0 + hexOmega := by rw [h2]
        _ = hexOmega := zero_add _
    have h4 : (1 : F4) + hexOmega * hexOmega + hexOmega ^ 2 = 1 := by
      calc
        (1 : F4) + hexOmega * hexOmega + hexOmega ^ 2
            = 1 + (2 : F4) * hexOmega ^ 2 := by ring
        _ = 1 + 0 * hexOmega ^ 2 := by rw [h2]
        _ = 1 := by ring
    have h5 : (1 : F4) + hexOmega * hexOmega ^ 2 = 0 := by
      calc
        (1 : F4) + hexOmega * hexOmega ^ 2 = 1 + hexOmega ^ 3 := by ring
        _ = 1 + 1 := by rw [hex_omega_cube]
        _ = (2 : F4) := by ring
        _ = 0 := h2
    have hvec : hexacodeEncode hexOmega hexMsgWeight6 =
        ![1, hexOmega, 1, hexOmega, 1, hexOmega] := by
      ext i
      fin_cases i <;> simp [hexacodeEncode, hexMsgWeight6]
      · exact h3
      · exact h4
      · exact h5
    rw [hvec, hexacodeWeight, Finset.card_filter, Fin.sum_univ_six]
    simp [hω0]
  have hfrob_sq : f4FrobeniusAut (hexOmega ^ 2) = hexOmega := by
    calc
      f4FrobeniusAut (hexOmega ^ 2) = (hexOmega ^ 2) ^ 2 := f4_frobenius_apply _
      _ = hexOmega ^ 3 * hexOmega := by ring
      _ = hexOmega := by rw [hex_omega_cube, one_mul]
  exact ⟨hw0, hw4, hw6, hω_ne_sq, f4_frobenius_hex_omega, hfrob_sq⟩

private def cantorCascadePrefix : CantorBoundary := fun k => decide (k < 2)

theorem test_r4_klein_deck_and_cantor_cascade :
    torusGlideDeck.toHomeomorph 0 ≠ 0 ∧
    KleinBottleOrbitQuotient.quotientMap (torusGlideDeck.toHomeomorph 0) =
      KleinBottleOrbitQuotient.quotientMap 0 ∧
    torusGlideDeck * torusGlideDeck = 1 ∧
    torusGlideDeck ≠ 1 ∧
    cantorCarryOdometer cantorCascadePrefix 0 = false ∧
    cantorCarryOdometer cantorCascadePrefix 1 = false ∧
    cantorCarryOdometer cantorCascadePrefix 2 = true ∧
    cantorCarryOdometer cantorCascadePrefix 3 = false ∧
    ((cantorToTwoAdicSequence cantorCascadePrefix).1 3 = (3 : ZMod (2 ^ 3))) ∧
    ((cantorToTwoAdicSequence (cantorCarryOdometer cantorCascadePrefix)).1 3 =
      (4 : ZMod (2 ^ 3))) ∧
    ((odometerStepTwoAdic (cantorToTwoAdicSequence cantorCascadePrefix)).1 3 =
      (4 : ZMod (2 ^ 3))) ∧
    cantorToTwoAdicSequence (cantorCarryOdometer cantorCascadePrefix) =
      odometerStepTwoAdic (cantorToTwoAdicSequence cantorCascadePrefix) := by
  have hmul : torusGlideDeck * torusGlideDeck = 1 := by
    simpa [pow_two] using torus_glide_deck_sq
  have hb0 : cantorCarryOdometer cantorCascadePrefix 0 = false := by decide
  have hb1 : cantorCarryOdometer cantorCascadePrefix 1 = false := by decide
  have hb2 : cantorCarryOdometer cantorCascadePrefix 2 = true := by decide
  have hb3 : cantorCarryOdometer cantorCascadePrefix 3 = false := by decide
  have hz3 : (cantorToTwoAdicSequence cantorCascadePrefix).1 3 = (3 : ZMod (2 ^ 3)) := by
    decide
  have hodo_k3 :
      (cantorToTwoAdicSequence (cantorCarryOdometer cantorCascadePrefix)).1 3 =
        (4 : ZMod (2 ^ 3)) := by
    decide
  have hstep_k3 :
      (odometerStepTwoAdic (cantorToTwoAdicSequence cantorCascadePrefix)).1 3 =
        (4 : ZMod (2 ^ 3)) := by
    change (cantorToTwoAdicSequence cantorCascadePrefix).1 3 + 1 = (4 : ZMod (2 ^ 3))
    rw [hz3]
    decide
  exact ⟨klein_deck_free_action torusGlideDeck torus_glide_deck_ne_one 0,
    torusGlideDeck.quotient_comp 0, hmul, torus_glide_deck_ne_one,
    hb0, hb1, hb2, hb3, hz3, hodo_k3, hstep_k3,
    cantor_odometer_intertwines_two_adic cantorCascadePrefix⟩

end R4BoundaryProbes

-- ============================================================================
-- Section 5: `#print axioms` Spot Checks on Challenger Probes
-- ============================================================================

#print axioms test_r1_coprime_one_left_edge
#print axioms test_r1_cyclotomic_coprime_one_five_and_15_7
#print axioms test_r1_crt_mod_15_7_concrete_unit
#print axioms test_r1_carrier_neg_one_nontrivial_action
#print axioms test_r1_zhat_units_rat_mod_int_aut_faithful
#print axioms test_r2_noncommuting_exp_fails_split
#print axioms test_r2_parabolic_nontrivial_inverse_and_loxodromic_indefinite_signature
#print axioms test_r2_mat4_witness_nontrivial_radical
#print axioms test_r3_distinct_quartic_v4_vs_s4_and_invariants
#print axioms test_r3_degenerate_j0_repeated_and_char2
#print axioms test_r4_golay_coprime_and_eval_one
#print axioms test_r4_hexacode_weights_0_4_6_and_frobenius_swap
#print axioms test_r4_klein_deck_and_cantor_cascade

end GaloisDrazinPicardVessiotChallengerTests

end
