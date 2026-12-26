/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.PureMath.SquaredSResolventDrazinLanger
import InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume
import InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Black-Box Acceptance & Kernel-Audit Tests: Four-Pillar Operator Geometry

Independent acceptance checks, concrete non-vacuous numerical/matrix/algebraic
instantiations, and programmatic `Lean.collectAxioms` + `#print axioms` verification
across all three Four-Pillar modules:
- `InfoGeometry.PureMath.SquaredSResolventDrazinLanger`
- `InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume`
- `InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge`
-/

set_option autoImplicit false

noncomputable section

namespace FourPillarOperatorGeometryAcceptanceTests

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
open InfoGeometry.PureMath.SquaredSResolventDrazinLanger
open InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume
open InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[`InfoGeometry.PureMath.SquaredSResolventDrazinLanger,
      `InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume,
      `InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalDecls : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if (info.isUnsafe || info.isPartial) && !name.toString.endsWith "_unsafe_rec" then
      throwError "Unsafe or partial declaration in audited module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    totalDecls := totalDecls + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
  for target in targets do
    let c := (ownerCounts.find? target).getD 0
    if c == 0 then
      throwError "Zero declarations audited in module: {target}"
    IO.println s!"AUDIT_MODULE|{target}|{c}"
  if totalDecls == 0 then
    throwError "Zero declarations audited across target modules"
  logInfo m!"FOUR_PILLAR_AUDIT_COUNT: {totalDecls}"
  logInfo m!"FOUR_PILLAR_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: `SquaredSResolventDrazinLanger` Black-Box Acceptance Checks
-- ============================================================================

section SquaredSResolventAcceptance

private def mat4WitnessD : IndexTwoDrazin mat4OscJordanA :=
  mat4OscJordanGroupInv.toIndexTwoDrazin mat4_osc_jordan_b_eq

private def mat4WitnessQInvAtTwo : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(3 / 25 : ℝ), -(4 / 25 : ℝ), 0, 0;
     (4 / 25 : ℝ), (3 / 25 : ℝ), 0, 0;
     0, 0, (1 / 4 : ℝ), (1 / 4 : ℝ);
     0, 0, 0, (1 / 4 : ℝ)]

private lemma mat4_quad_poly_at_two_eq :
    quadPoly (2 : ℝ) mat4OscJordanA =
      !![3,  4, 0, 0;
        -4,  3, 0, 0;
         0,  0, 4, -4;
         0,  0, 0, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadPoly, mat4OscJordanA, Matrix.mul_apply, Fin.sum_univ_four]

private lemma mat4_quad_poly_at_two_right_inv :
    quadPoly (2 : ℝ) mat4OscJordanA * mat4WitnessQInvAtTwo = 1 := by
  rw [mat4_quad_poly_at_two_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mat4WitnessQInvAtTwo, Matrix.mul_apply, Fin.sum_univ_four]

private lemma mat4_quad_poly_at_two_left_inv :
    mat4WitnessQInvAtTwo * quadPoly (2 : ℝ) mat4OscJordanA = 1 := by
  rw [mat4_quad_poly_at_two_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [mat4WitnessQInvAtTwo, Matrix.mul_apply, Fin.sum_univ_four]

private def mat4LinA : Module.End ℝ (Fin 4 → ℝ) :=
  Matrix.toLin' mat4OscJordanA

private def mat4SympOmega : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x =>
      { toFun := fun y => dotProduct x (mat4OscJordanJ *ᵥ y)
        map_add' := fun y₁ y₂ => by simp [Matrix.mulVec_add, dotProduct_add]
        map_smul' := fun c y => by simp [Matrix.mulVec_smul, dotProduct_smul] }
    map_add' := fun x₁ x₂ => by
      ext y; simp [add_dotProduct]
    map_smul' := fun c x => by
      ext y; simp [smul_dotProduct] }

private lemma mat4_symp_omega_alt (x : Fin 4 → ℝ) : mat4SympOmega x x = 0 := by
  dsimp [mat4SympOmega]
  simp [mat4OscJordanJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma mat4_symp_omega_skew (x y : Fin 4 → ℝ) :
    mat4SympOmega x y = -mat4SympOmega y x := by
  dsimp [mat4SympOmega]
  simp [mat4OscJordanJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma mat4_symp_omega_nondeg (x : Fin 4 → ℝ)
    (hx : ∀ y, mat4SympOmega x y = 0) : x = 0 := by
  have h0 := hx ![0, 1, 0, 0]
  have h1 := hx ![1, 0, 0, 0]
  have h2 := hx ![0, 0, 0, 1]
  have h3 := hx ![0, 0, 1, 0]
  dsimp [mat4SympOmega] at h0 h1 h2 h3
  simp [mat4OscJordanJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four] at h0 h1 h2 h3
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

private lemma mat4_ham_scalar (x y : Fin 4 → ℝ) :
    dotProduct (mat4OscJordanA *ᵥ x) (mat4OscJordanJ *ᵥ y) +
      dotProduct x (mat4OscJordanJ *ᵥ (mat4OscJordanA *ᵥ y)) = 0 := by
  simp [mat4OscJordanA, mat4OscJordanJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma mat4_pos_scalar (x : Fin 4 → ℝ) :
    dotProduct (mat4OscJordanA *ᵥ x) (mat4OscJordanJ *ᵥ x) =
      x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 := by
  simp [mat4OscJordanA, mat4OscJordanJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma mat4_gap_one_scalar (x : Fin 4 → ℝ) :
    dotProduct (mat4OscJordanA *ᵥ (x + mat4OscJordanA *ᵥ (mat4OscJordanA *ᵥ x)))
      (mat4OscJordanJ *ᵥ x) = x 3 ^ 2 := by
  simp [mat4OscJordanA, mat4OscJordanJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma mat4_lin_ham (x y : Fin 4 → ℝ) :
    mat4SympOmega (mat4LinA x) y + mat4SympOmega x (mat4LinA y) = 0 := by
  simpa [mat4SympOmega, mat4LinA, Matrix.toLin'_apply] using mat4_ham_scalar x y

private lemma mat4_lin_pos (x : Fin 4 → ℝ) : 0 ≤ mat4SympOmega (mat4LinA x) x := by
  dsimp [mat4SympOmega]
  rw [mat4LinA, Matrix.toLin'_apply, mat4_pos_scalar]
  positivity

private lemma mat4_lin_gap_one (x : Fin 4 → ℝ) :
    0 ≤ mat4SympOmega (mat4LinA (((1 : ℝ) ^ 2 • (1 : Module.End ℝ (Fin 4 → ℝ)) + mat4LinA ^ 2) x)) x := by
  dsimp [mat4SympOmega]
  have harg :
      (1 : ℝ) ^ 2 • (1 : Module.End ℝ (Fin 4 → ℝ)) x + (mat4LinA ^ 2) x =
        x + mat4OscJordanA *ᵥ (mat4OscJordanA *ᵥ x) := by
    simp [pow_two, mat4LinA, Matrix.toLin'_apply]
  rw [harg, mat4LinA, Matrix.toLin'_apply, mat4_gap_one_scalar]
  positivity

private def mat4OscEigVec : Fin 4 → ℝ := ![1, 0, 0, 0]

private lemma mat4_osc_eig_sq :
    (mat4LinA ^ 2) mat4OscEigVec = -((1 : ℝ) ^ 2 • mat4OscEigVec) := by
  ext i
  fin_cases i <;>
    simp [pow_two, mat4LinA, mat4OscEigVec, mat4OscJordanA, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem squared_s_resolvent_bijection_and_commutant_acceptance :
    ((indexTwoDrazinEquivNegSqGroupInverse mat4OscJordanA).symm
        (indexTwoDrazinEquivNegSqGroupInverse mat4OscJordanA mat4WitnessD)).inv =
      mat4WitnessD.inv ∧
    (mat4WitnessD.toNegSqGroupInverse.toIndexTwoDrazin rfl).inv = mat4WitnessD.inv ∧
    ((mat4OscJordanGroupInv.toIndexTwoDrazin mat4_osc_jordan_b_eq).toNegSqGroupInverse).inv =
      mat4OscJordanGroupInv.inv ∧
    InfoGeometry.Canonical.Drazin.IsDrazinInverse mat4OscJordanA mat4WitnessD.inv 2 ∧
    InfoGeometry.Canonical.Drazin.IsDrazinInverse mat4OscJordanB mat4OscJordanGroupInv.inv 1 ∧
    mat4OscJordanA * mat4OscJordanGroupInv.inv = mat4OscJordanGroupInv.inv * mat4OscJordanA := by
  have hAB : mat4OscJordanA * mat4OscJordanB = mat4OscJordanB * mat4OscJordanA := by
    rw [mat4_osc_jordan_b_eq]
    noncomm_ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [indexTwoDrazinEquivNegSqGroupInverse] using to_neg_sq_to_index_two_inv mat4WitnessD
  · exact to_neg_sq_to_index_two_inv mat4WitnessD
  · exact to_index_two_to_neg_sq_inv mat4OscJordanGroupInv mat4_osc_jordan_b_eq
  · exact (index_two_drazin_iff_is_drazin_two mat4OscJordanA mat4WitnessD.inv).mp
      ⟨mat4WitnessD.comm, mat4WitnessD.idemp, mat4WitnessD.power⟩
  · exact (group_inverse_iff_is_drazin_one mat4OscJordanB mat4OscJordanGroupInv.inv).mp
      ⟨mat4OscJordanGroupInv.comm, mat4OscJordanGroupInv.idemp, mat4OscJordanGroupInv.power⟩
  · exact group_inverse_comm_of_comm mat4OscJordanGroupInv hAB

theorem squared_s_resolvent_calculus_and_witness_acceptance :
    Polynomial.aeval mat4OscJordanA (quadPolyPoly 2) = quadPoly 2 mat4OscJordanA ∧
    quadPoly 0 mat4OscJordanA = quadPolyZero mat4OscJordanA ∧
    ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - mat4OscJordanA) *
        rightSResolvent 2 mat4OscJordanA mat4WitnessQInvAtTwo = 1 ∧
    leftSResolvent 2 mat4OscJordanA mat4WitnessQInvAtTwo *
        ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - mat4OscJordanA) = 1 ∧
    mat4OscJordanA * rightSResolvent 2 mat4OscJordanA mat4WitnessQInvAtTwo =
      (2 : ℝ) • rightSResolvent 2 mat4OscJordanA mat4WitnessQInvAtTwo - 1 ∧
    (let A := mat4OscJordanA
     let B := mat4OscJordanB
     let G := mat4OscJordanGroupInv
     let D := G.toIndexTwoDrazin mat4_osc_jordan_b_eq
     let nRad := A * (1 - A * D.inv)
     B = -(A * A) ∧
       D.inv = mat4OscJordanAD ∧
       ¬ InfoGeometry.Canonical.Drazin.IsDrazinInverse A D.inv 1 ∧
       D.inv = -sResolventZero A (-G.inv) ∧
       D.inv = -(A * G.inv) ∧
       nRad ≠ 0 ∧
       nRad * nRad = 0 ∧
       mat4OscJordanJ * A + A.transpose * mat4OscJordanJ = 0 ∧
       (∀ x : Fin 4 → ℝ, 0 ≤ dotProduct (A *ᵥ x) (mat4OscJordanJ *ᵥ x))) := by
  have hunit := right_s_resolvent_eq_of_unit (s := 2)
    mat4_quad_poly_at_two_right_inv mat4_quad_poly_at_two_left_inv
  refine ⟨quadPoly_aeval_eq 2 mat4OscJordanA, quadPoly_zero_eq mat4OscJordanA, ?_, ?_, ?_, ?_⟩
  · simpa [Algebra.algebraMap_eq_smul_one] using hunit.1
  · simpa [Algebra.algebraMap_eq_smul_one] using hunit.2.1
  · exact hunit.2.2
  · exact mat4_squared_s_resolvent_langer_witness

private lemma mat4_lin_b_eq :
    -(mat4LinA * mat4LinA) = Matrix.toLin' mat4OscJordanB := by
  dsimp [mat4LinA]
  simp only [Module.End.mul_eq_comp]
  rw [← Matrix.toLin'_mul, ← map_neg, ← mat4_osc_jordan_b_eq]

private def mat4LinGroupInv : GroupInverse (-(mat4LinA * mat4LinA)) where
  inv := Matrix.toLin' mat4OscJordanGInv
  comm := by
    have hcomm : mat4OscJordanB * mat4OscJordanGInv = mat4OscJordanGInv * mat4OscJordanB :=
      mat4OscJordanGroupInv.comm
    rw [mat4_lin_b_eq]
    simp only [Module.End.mul_eq_comp]
    rw [← Matrix.toLin'_mul, hcomm, Matrix.toLin'_mul]
  idemp := by
    have hidemp :
        mat4OscJordanGInv * mat4OscJordanB * mat4OscJordanGInv = mat4OscJordanGInv :=
      mat4OscJordanGroupInv.idemp
    rw [mat4_lin_b_eq]
    simp only [Module.End.mul_eq_comp]
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hidemp]
  power := by
    have hpow : mat4OscJordanB ^ 2 * mat4OscJordanGInv = mat4OscJordanB :=
      mat4OscJordanGroupInv.power
    rw [mat4_lin_b_eq, pow_two]
    simp only [Module.End.mul_eq_comp]
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← pow_two, hpow]

theorem squared_s_resolvent_end_and_langer_acceptance (t : ℝ) :
    (Nonempty (IndexTwoDrazin mat4LinA) ∧
      (∀ x y : Fin 4 → ℝ,
        mat4SympOmega
            ((mat4LinGroupInv.toIndexTwoDrazin rfl).toGTV.Nrad
              (InfoGeometry.PureMath.SingularSymplecticDrazin.parabolicLinearEquiv
                { toIndex2Drazin := (mat4LinGroupInv.toIndexTwoDrazin rfl).toGTV
                  ω := mat4SympOmega
                  ω_alt := mat4_symp_omega_alt
                  ω_nondegenerate := mat4_symp_omega_nondeg
                  ham := mat4_lin_ham } t x))
            (InfoGeometry.PureMath.SingularSymplecticDrazin.parabolicLinearEquiv
              { toIndex2Drazin := (mat4LinGroupInv.toIndexTwoDrazin rfl).toGTV
                ω := mat4SympOmega
                ω_alt := mat4_symp_omega_alt
                ω_nondegenerate := mat4_symp_omega_nondeg
                ham := mat4_lin_ham } t y) =
          mat4SympOmega ((mat4LinGroupInv.toIndexTwoDrazin rfl).toGTV.Nrad x) y)) ∧
    LinearMap.ker (mat4LinA ^ 3) = LinearMap.ker (mat4LinA ^ 2) ∧
    (0 < mat4SympOmega (mat4LinA mat4OscEigVec) mat4OscEigVec ∧ (1 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A) := by
  have hend := index_two_drazin_of_end_equiv mat4LinGroupInv rfl mat4SympOmega
    mat4_symp_omega_alt mat4_symp_omega_nondeg mat4_lin_ham t
  have hker := real_skew_bilinear_order_one_ker_stabilizes mat4SympOmega
    mat4_symp_omega_skew mat4_symp_omega_nondeg mat4LinA mat4_lin_ham mat4_lin_pos
  have hgap := real_skew_bilinear_gapped_spectral_bound_of_pos mat4SympOmega
    mat4_symp_omega_skew mat4_symp_omega_nondeg mat4LinA 1 1 mat4OscEigVec
    mat4_lin_ham mat4_lin_pos mat4_lin_gap_one
    (by
      intro h0
      have h00 := congrFun h0 0
      simp [mat4OscEigVec] at h00)
    one_ne_zero mat4_osc_eig_sq
  refine ⟨⟨⟨mat4LinGroupInv.toIndexTwoDrazin rfl⟩, hend.2.2.2.2⟩, hker.1, hgap,
    mat2_real_noncomm, mat4_real_noncomm⟩

end SquaredSResolventAcceptance

-- ============================================================================
-- Section 3: `HalmosBogoliubovBerezinianVolume` Black-Box Acceptance Checks
-- ============================================================================

section HalmosBogoliubovAcceptance

private def halmosPiOverThree : ℝ := Real.pi / 3

private lemma cos_half_pi_over_three_pos : 0 < cosHalf halmosPiOverThree := by
  unfold cosHalf halmosPiOverThree
  have h : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  rw [h, Real.cos_pi_div_six]
  positivity

private lemma sin_half_pi_over_three_pos : 0 < sinHalf halmosPiOverThree := by
  unfold sinHalf halmosPiOverThree
  have h : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  rw [h, Real.sin_pi_div_six]
  positivity

private def twoModeAngles : Fin 2 → ℝ
  | 0 => Real.pi / 3
  | 1 => Real.pi / 2

private lemma two_mode_cos_half_ne_zero (k : Fin 2) : cosHalf (twoModeAngles k) ≠ 0 := by
  fin_cases k
  · exact cos_half_pi_over_three_pos.ne'
  · unfold cosHalf twoModeAngles
    have h : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [h, Real.cos_pi_div_four]
    positivity

private def unitarySwap2C : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1;
     1, 0]

private lemma unitary_swap_2c_unitary : unitarySwap2Cᴴ * unitarySwap2C = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitarySwap2C, Matrix.mul_apply, Fin.sum_univ_two]

private def testWEven : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)

private def testWOdd : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)

private lemma test_w_even_det_val :
    Matrix.det (1 - testWEvenᵀ * testWEven) = (9 / 16 : ℝ) := by
  have hmat : (1 - testWEvenᵀ * testWEven) =
      (3 / 4 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [testWEven, Matrix.mul_apply]
  rw [hmat, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin, Matrix.det_one]
  norm_num

private lemma test_w_odd_det_val :
    Matrix.det (1 + testWOddᵀ * testWOdd) = (4 : ℝ) := by
  have hmat : (1 + testWOddᵀ * testWOdd) =
      (2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [testWOdd, Matrix.mul_apply]
  rw [hmat, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin, Matrix.det_one]
  norm_num

theorem halmos_plane_and_bogoliubov_odds_acceptance :
    (halmosProjP - halmosProjQ halmosPiOverThree) ^ 2 +
        (halmosProjP + halmosProjQ halmosPiOverThree - 1) ^ 2 = 1 ∧
      (halmosProjP + halmosProjQ halmosPiOverThree) *
          (2 - (halmosProjP + halmosProjQ halmosPiOverThree)) =
        (halmosProjP - halmosProjQ halmosPiOverThree) ^ 2 ∧
      (halmosProjP - halmosProjQ halmosPiOverThree) ^ 2 =
        (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      normalRatio halmosPiOverThree = (1 / 4 : ℝ) ∧
      normalRatio halmosPiOverThree * (1 - normalRatio halmosPiOverThree) =
        (pairingCoeff halmosPiOverThree) ^ 2 ∧
      normalRatio halmosPiOverThree =
        InfoGeometry.PureMath.OddsDensityResolventPolar.oddsToDensityOfInv
          ((stereoRatio halmosPiOverThree) ^ 2)
          ((1 + (stereoRatio halmosPiOverThree) ^ 2)⁻¹) ∧
      -Real.log (1 - normalRatio halmosPiOverThree) =
        Real.log (1 + Real.exp (-logOddsParam halmosPiOverThree)) := by
  have hring := halmos_two_idempotents halmos_proj_p_idempotent
    (halmos_proj_q_idempotent halmosPiOverThree)
  have hrvd := rieffel_van_daele_barrier halmos_proj_p_idempotent
    (halmos_proj_q_idempotent halmosPiOverThree)
  have hdiff := halmos_plane_diff_sq halmosPiOverThree
  have hsin : (Real.sin halmosPiOverThree) ^ 2 = (3 / 4 : ℝ) := by
    unfold halmosPiOverThree
    rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdisp := angle_pairing_dispersion_identities halmosPiOverThree
  have hr : normalRatio halmosPiOverThree = (1 / 4 : ℝ) := by
    rw [hdisp.1]
    unfold halmosPiOverThree
    rw [Real.cos_pi_div_three]
    norm_num
  have hst := stereo_odds_density_bridge halmosPiOverThree cos_half_pi_over_three_pos.ne'
  have hlog := log_odds_normalization_identity halmosPiOverThree
    cos_half_pi_over_three_pos sin_half_pi_over_three_pos
  rw [hsin] at hdiff
  exact ⟨hring, hrvd, hdiff, hr, hdisp.2.2.1, hst.2.2, hlog.1⟩

theorem halmos_multimode_berezinian_clifford_acceptance (a ω : ℝ) :
    (let W := diagWeightMatrix (fun k => stereoRatio (twoModeAngles k));
     -∑ k : Fin 2, Real.log (1 - normalRatio (twoModeAngles k)) =
       Real.log (Matrix.det (1 + Wᵀ * W)) ∧
     Real.log (Matrix.det (1 + Wᵀ * W)) = Matrix.trace (CFC.log (1 + Wᵀ * W))) ∧
    (let Wc := unitarySwap2C * complexDiagWeightMatrix (fun k => stereoRatio (twoModeAngles k));
     -∑ k : Fin 2, Real.log (1 - normalRatio (twoModeAngles k)) =
       Real.log (Matrix.det (1 + Wcᴴ * Wc)).re ∧
     Real.log (Matrix.det (1 + Wcᴴ * Wc)).re = (Matrix.trace (CFC.log (1 + Wcᴴ * Wc))).re) ∧
    (evenOddGramLogBerezinian testWEven testWOdd (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
       InfoGeometry.NCG.superLogDetBarrierDiag
         (1 - testWEvenᵀ * testWEven) (1 + testWOddᵀ * testWOdd) ∧
     evenOddGramLogBerezinian testWEven testWOdd (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
       Real.log (64 / 9 : ℝ) ∧
     0 ≤ evenOddGramLogBerezinian testWEven testWOdd
       (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∧
     -Real.log (InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.berezinianRatio
         (Matrix.fromBlocks (1 + testWOddᵀ * testWOdd) 0 0 (1 - testWEvenᵀ * testWEven))
         (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) =
       -(evenOddGramLogBerezinian testWEven testWOdd
           (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))) ∧
    (canonicalCliffordTomitaTriple.jSwap *
        (Real.cosh a • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
          Real.sinh a • canonicalCliffordTomitaTriple.jPara) *
        canonicalCliffordTomitaTriple.jSwap =
      Real.cosh a • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        (-Real.sinh a) • canonicalCliffordTomitaTriple.jPara ∧
     canonicalCliffordTomitaTriple.jSwap *
        NormedSpace.exp (a • canonicalCliffordTomitaTriple.jPara) *
        canonicalCliffordTomitaTriple.jSwap =
      NormedSpace.exp ((-a) • canonicalCliffordTomitaTriple.jPara) ∧
     canonicalCliffordTomitaTriple.jSwap *
        NormedSpace.exp (ω • canonicalCliffordTomitaTriple.iOsc) *
        canonicalCliffordTomitaTriple.jSwap =
      NormedSpace.exp (ω • canonicalCliffordTomitaTriple.iOsc)) ∧
    ((∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
     (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
     (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A) ∧
     halmosProjP * halmosProjQ (Real.pi / 4) ≠ halmosProjQ (Real.pi / 4) * halmosProjP) := by
  have hreal := sum_log_one_sub_normal_eq_log_det_gram twoModeAngles two_mode_cos_half_ne_zero
  have hcplx := complex_sum_log_one_sub_normal_eq_log_det_gram twoModeAngles
    unitarySwap2C unitary_swap_2c_unitary two_mode_cos_half_ne_zero
  have hApos : 0 < Matrix.det (1 - testWEvenᵀ * testWEven) := by
    rw [test_w_even_det_val]; norm_num
  have hAle : Matrix.det (1 - testWEvenᵀ * testWEven) ≤ 1 := by
    rw [test_w_even_det_val]; norm_num
  have hDge : 1 ≤ Matrix.det (1 + testWOddᵀ * testWOdd) := by
    rw [test_w_odd_det_val]; norm_num
  have hber_eq := even_odd_gram_log_berezinian_eq_barrier testWEven testWOdd 1 hApos
  have hber_split := even_odd_gram_log_berezinian_split testWEven testWOdd 1 hApos
  have hber_val : evenOddGramLogBerezinian testWEven testWOdd 1 = Real.log (64 / 9 : ℝ) := by
    rw [hber_split, test_w_even_det_val, test_w_odd_det_val]
    have hinv : Real.log (9 / 16 : ℝ) = -Real.log (16 / 9 : ℝ) := by
      rw [← Real.log_inv]
      norm_num
    rw [hinv, neg_neg, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hber_nonneg := even_odd_gram_log_berezinian_nonneg testWEven testWOdd 1 hApos hAle hDge
  have hber_flip := even_odd_swapped_sign_flip testWEven testWOdd 1 1 hApos
  have hcosh := clifford_tomita_cosh_sinh_reflection canonicalCliffordTomitaTriple a
  have hexp := clifford_tomita_exp_reflection canonicalCliffordTomitaTriple a ω
  refine ⟨hreal, hcplx, ⟨hber_eq.1, hber_val, hber_nonneg, hber_flip⟩,
    ⟨hcosh, hexp.1, hexp.2⟩,
    ⟨halmos_mat2_real_noncomm, halmos_mat2_complex_noncomm,
     clifford_mat4_real_noncomm, halmos_proj_noncomm_witness⟩⟩

/-- Acceptance test for the general `Fin (n + 2)` T16 non-commutativity witnesses over `ℝ`
and `ℂ`, instantiated concretely at `n = 1` (`3 × 3`), `n = 3` (`5 × 5`), and arbitrary `n`. -/
theorem halmos_n_add_two_noncomm_witness_acceptance (n : ℕ) :
    (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 5) (Fin 5) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ, A * B ≠ B * A) :=
  ⟨halmos_mat_n_add_two_real_noncomm 1,
   halmos_mat_n_add_two_complex_noncomm 1,
   halmos_mat_n_add_two_real_noncomm 3,
   halmos_mat_n_add_two_complex_noncomm 3,
   halmos_mat_n_add_two_real_noncomm n,
   halmos_mat_n_add_two_complex_noncomm n⟩

end HalmosBogoliubovAcceptance

-- ============================================================================
-- Section 4: `FourPillarOperatorGeometryBridge` Black-Box Acceptance Checks
-- ============================================================================

section FourPillarBridgeAcceptance

private def bridgeFrame2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => !![0, 1; 0, 0]
  | 1 => !![0, 0; 1, 0]

private def bridgeGibbsE : Fin 2 → ℝ := ![0, 1]

private def bridgeGibbsDeltaRho : Fin 2 → ℝ := ![1, -1]

private lemma bridge_delta_rho_trace_zero : ∑ m : Fin 2, bridgeGibbsDeltaRho m = 0 := by
  simp [bridgeGibbsDeltaRho, Fin.sum_univ_two]

private lemma bridge_z_pos : (0 : ℝ) < 1 + Real.exp (-1) := by positivity

/-- Concrete Pillar 1 synthesis acceptance test exercising `left_mul_split_oct_defect_eq_associator`,
`split_oct_cd_nonassociative_witness`, and `pillar_one_noncomm_defect_synthesis`. -/
theorem pillar_one_bridge_acceptance :
    let u0 := InfoGeometry.PureMath.SplitOctonionZornCore.zornToCd
      (InfoGeometry.Algebra.ZornVectorMatrix.U 0)
    let u1 := InfoGeometry.PureMath.SplitOctonionZornCore.zornToCd
      (InfoGeometry.Algebra.ZornVectorMatrix.U 1)
    let u2 := InfoGeometry.PureMath.SplitOctonionZornCore.zornToCd
      (InfoGeometry.Algebra.ZornVectorMatrix.U 2)
    (leftMulSplitOct u0 (leftMulSplitOct u1 u2) - leftMulSplitOct (u0 * u1) u2 =
      -cdAssociator u0 u1 u2) ∧
    (∃ o₁ o₂ o₃ : InfoGeometry.PureMath.SplitOctonionZornCore.SplitOctonionCD ℝ,
      leftMulSplitOct o₁ (leftMulSplitOct o₂ o₃) - leftMulSplitOct (o₁ * o₂) o₃ ≠ 0) ∧
    (InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge.anholonomity bridgeFrame2 0 1 =
      -InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge.anholonomity bridgeFrame2 1 0) ∧
    (InfoGeometry.PureMath.WeylDikinAnomalyClock.koszulBilinear
        InfoGeometry.PureMath.WeylDikinAnomalyClock.su2StructureConstants 0 1 =
      InfoGeometry.PureMath.WeylDikinAnomalyClock.koszulBilinear
        InfoGeometry.PureMath.WeylDikinAnomalyClock.su2StructureConstants 1 0) ∧
    (⁅InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition.rootDerivation 0,
        InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition.rootDerivation 1⁆ =
      ∑ m : Fin 14,
        InfoGeometry.Lie.CanonicalZornG2NativeMatrixExport.structureConstant 0 1 m •
          InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition.rootDerivation m) ∧
    (∑ m : Fin 2, bridgeGibbsDeltaRho m *
        InfoGeometry.Synthesis.LogarithmicTimeVacuumSurprisalSynthesis.modularSurprisal
          (InfoGeometry.Synthesis.LogarithmicTimeVacuumSurprisalSynthesis.gibbsState
            1 (1 + Real.exp (-1)) bridgeGibbsE m) =
      1 * ∑ m : Fin 2, bridgeGibbsDeltaRho m * bridgeGibbsE m) ∧
    ((InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT.paraQGT
        InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge.so55SouriauParaQGTObj.paraDatum
        (InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility.solder
          (0 : InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket.observables
            InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge.so55SouriauParaQGTObj.J))
        (InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility.solder
          (InfoGeometry.Thermo.RealMatrixGibbs.surprisalObservable
            InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge.so55SouriauParaQGTObj.K
            InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge.so55SouriauParaQGTObj.J
            InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge.so55SouriauParaQGTObj.hK
            InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge.so55SouriauParaQGTObj.hJK))).ep = 0) := by
  intro u0 u1 u2
  have hsyn := pillar_one_noncomm_defect_synthesis bridgeFrame2 0 1 0
    InfoGeometry.PureMath.WeylDikinAnomalyClock.su2StructureConstants 0 1
    (bridgeFrame2 0) (bridgeFrame2 1) (bridgeFrame2 1 + bridgeFrame2 0 * bridgeFrame2 0) rfl
    0 1 1 (1 + Real.exp (-1)) bridgeGibbsE bridgeGibbsDeltaRho
    bridge_z_pos bridge_delta_rho_trace_zero
    InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge.so55SouriauParaQGTObj 0 0
  exact ⟨left_mul_split_oct_defect_eq_associator u0 u1 u2,
    split_oct_cd_nonassociative_witness,
    hsyn.1, hsyn.2.2.2.1, hsyn.2.2.2.2.2.2.2.1,
    hsyn.2.2.2.2.2.2.2.2.2.1, hsyn.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Concrete Pillar 2 synthesis acceptance test exercising
`pillar_two_drazin_souriau_langer_synthesis`. -/
theorem pillar_two_bridge_acceptance (t : ℝ) :
    let D := mat4OscJordanGroupInv.toIndexTwoDrazin mat4_osc_jordan_b_eq
    (mat4OscJordanA * mat4OscJordanGroupInv.inv = mat4OscJordanGroupInv.inv * mat4OscJordanA) ∧
    D.inv = -sResolventZero mat4OscJordanA (-mat4OscJordanGroupInv.inv) ∧
    D.inv = -(mat4OscJordanA * mat4OscJordanGroupInv.inv) ∧
    (∀ x y : Fin 4 → ℝ,
      mat4SympOmega
          ((mat4LinGroupInv.toIndexTwoDrazin rfl).toGTV.Nrad
            (InfoGeometry.PureMath.SingularSymplecticDrazin.parabolicLinearEquiv
              { toIndex2Drazin := (mat4LinGroupInv.toIndexTwoDrazin rfl).toGTV
                ω := mat4SympOmega
                ω_alt := mat4_symp_omega_alt
                ω_nondegenerate := mat4_symp_omega_nondeg
                ham := mat4_lin_ham } t x))
          (InfoGeometry.PureMath.SingularSymplecticDrazin.parabolicLinearEquiv
            { toIndex2Drazin := (mat4LinGroupInv.toIndexTwoDrazin rfl).toGTV
              ω := mat4SympOmega
              ω_alt := mat4_symp_omega_alt
              ω_nondegenerate := mat4_symp_omega_nondeg
              ham := mat4_lin_ham } t y) =
        mat4SympOmega ((mat4LinGroupInv.toIndexTwoDrazin rfl).toGTV.Nrad x) y) ∧
    LinearMap.ker (mat4LinA ^ 3) = LinearMap.ker (mat4LinA ^ 2) ∧
    ¬ InfoGeometry.Canonical.Drazin.IsDrazinInverse mat4OscJordanA D.inv 1 := by
  intro D
  have hsyn := pillar_two_drazin_souriau_langer_synthesis
    mat4OscJordanGroupInv mat4_osc_jordan_b_eq
    mat4LinGroupInv rfl mat4SympOmega
    mat4_symp_omega_alt mat4_symp_omega_nondeg mat4_lin_ham mat4_lin_pos t
  exact ⟨hsyn.1, hsyn.2.2.2.1, hsyn.2.2.2.2.1, hsyn.2.2.2.2.2.2.2.1,
    hsyn.2.2.2.2.2.2.2.2.1, hsyn.2.2.2.2.2.2.2.2.2.2⟩

private def testModeSubspaceM : Submodule ℂ BogoliubovModeSpace :=
  Submodule.span ℂ {WithLp.toLp 2 ![(1 : ℂ), 0]}

private def testModeSubspaceN : Submodule ℂ BogoliubovModeSpace :=
  Submodule.span ℂ {bogoliubovModeState halmosPiOverThree}

private lemma two_mode_sin_half_pos (k : Fin 2) : 0 < sinHalf (twoModeAngles k) := by
  fin_cases k
  · exact sin_half_pi_over_three_pos
  · unfold sinHalf twoModeAngles
    have h : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [h, Real.sin_pi_div_four]
    positivity

/-- Concrete Pillar 3 synthesis acceptance test exercising `bogoliubov_mode_state_norm_sq`,
`rel_mod_delta_expectation_eq_one`, `araki_relative_entropy_bogoliubov_eq_vacuum_norm`,
`multi_mode_araki_vacuum_gram_eq`, and `pillar_three_halmos_bogoliubov_araki_berezinian_synthesis`. -/
theorem pillar_three_bridge_acceptance :
    @inner ℂ BogoliubovModeSpace _ (bogoliubovModeState halmosPiOverThree)
        (bogoliubovModeState halmosPiOverThree) = 1 ∧
    @inner ℂ BogoliubovModeSpace _ (bogoliubovModeState halmosPiOverThree)
        (relModDelta halmosPiOverThree (1 / 2) (1 / 2)
          (bogoliubovModeState halmosPiOverThree)) = 1 ∧
    (InfoGeometry.Canonical.ArakiItakuraSaitoEquivalence.arakiRelativeEntropyVector
        (relModLog halmosPiOverThree (1 / 2) (1 / 2))
        (bogoliubovModeState halmosPiOverThree)).re =
      (3 / 4 : ℝ) * Real.log (3 / 2 : ℝ) + (1 / 4 : ℝ) * Real.log (1 / 2 : ℝ) ∧
    (let W := diagWeightMatrix (fun k => stereoRatio (twoModeAngles k));
     Real.log (Matrix.det (1 + Wᵀ * W)) =
       ∑ k : Fin 2,
         (Real.log 2 -
           (InfoGeometry.Canonical.ArakiItakuraSaitoEquivalence.arakiRelativeEntropyVector
             (relModLog (twoModeAngles k) (1 / 2) (1 / 2))
             (bogoliubovModeState (twoModeAngles k))).re -
           normalRatio (twoModeAngles k) * logOddsParam (twoModeAngles k))) ∧
    (bogoliubovModeState halmosPiOverThree =
      (InfoGeometry.Analysis.HalmosTwoSubspaces.m11 testModeSubspaceM testModeSubspaceN).starProjection
          (bogoliubovModeState halmosPiOverThree) +
        (InfoGeometry.Analysis.HalmosTwoSubspaces.m10 testModeSubspaceM testModeSubspaceN).starProjection
          (bogoliubovModeState halmosPiOverThree) +
        (InfoGeometry.Analysis.HalmosTwoSubspaces.m01 testModeSubspaceM testModeSubspaceN).starProjection
          (bogoliubovModeState halmosPiOverThree) +
        (InfoGeometry.Analysis.HalmosTwoSubspaces.m00 testModeSubspaceM testModeSubspaceN).starProjection
          (bogoliubovModeState halmosPiOverThree) +
        (InfoGeometry.Analysis.HalmosTwoSubspaces.mGen testModeSubspaceM testModeSubspaceN).starProjection
          (bogoliubovModeState halmosPiOverThree)) ∧
    evenOddGramLogBerezinian testWEven testWOdd
        (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
      InfoGeometry.NCG.superLogDetBarrierDiag
        (1 - testWEvenᵀ * testWEven) (1 + testWOddᵀ * testWOdd) := by
  have hApos : 0 < Matrix.det (1 - testWEvenᵀ * testWEven) := by
    rw [test_w_even_det_val]; norm_num
  have hsyn := pillar_three_halmos_bogoliubov_araki_berezinian_synthesis
    testModeSubspaceM testModeSubspaceN (bogoliubovModeState halmosPiOverThree)
    halmos_proj_p_idempotent (halmos_proj_q_idempotent halmosPiOverThree)
    halmosPiOverThree cos_half_pi_over_three_pos sin_half_pi_over_three_pos
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    twoModeAngles (fun k => (two_mode_cos_half_ne_zero k).lt_of_le' (by
      fin_cases k
      · exact cos_half_pi_over_three_pos.le
      · unfold cosHalf twoModeAngles
        rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
        positivity))
    two_mode_sin_half_pos
    (1 : ℝ) one_pos (InfoGeometry.Jordan.SPD.identity 2) (InfoGeometry.Jordan.SPD.identity 2)
    testWEven testWOdd 1 1 hApos
  have haraki := araki_relative_entropy_bogoliubov_eq_vacuum_norm
    halmosPiOverThree (1 / 2) (1 / 2) cos_half_pi_over_three_pos sin_half_pi_over_three_pos
    (by norm_num) (by norm_num) (by norm_num)
  have hdisp := angle_pairing_dispersion_identities halmosPiOverThree
  have hr : normalRatio halmosPiOverThree = (1 / 4 : ℝ) := by
    rw [hdisp.1]
    unfold halmosPiOverThree
    rw [Real.cos_pi_div_three]
    norm_num
  have haraki_num :
      (InfoGeometry.Canonical.ArakiItakuraSaitoEquivalence.arakiRelativeEntropyVector
          (relModLog halmosPiOverThree (1 / 2) (1 / 2))
          (bogoliubovModeState halmosPiOverThree)).re =
        (3 / 4 : ℝ) * Real.log (3 / 2 : ℝ) + (1 / 4 : ℝ) * Real.log (1 / 2 : ℝ) := by
    rw [haraki.2.1, hr]
    norm_num
  refine ⟨bogoliubov_mode_state_norm_sq halmosPiOverThree,
    rel_mod_delta_expectation_eq_one halmosPiOverThree (1 / 2) (1 / 2)
      cos_half_pi_over_three_pos.ne' sin_half_pi_over_three_pos.ne' (by norm_num),
    haraki_num,
    hsyn.2.2.2.2.2.2.2.1.2,
    hsyn.1,
    hsyn.2.2.2.2.2.2.2.2.2.1⟩

private def bridgeTripotentFrame :
    InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame
      (Matrix (Fin 4) (Fin 4) ℝ) :=
  default

private def bridgeNRad : Matrix (Fin 4) (Fin 4) ℝ :=
  mat4OscJordanA * (1 - mat4OscJordanA * mat4WitnessD.inv)

private lemma bridge_nrad_eq :
    bridgeNRad = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] := by
  have hD : mat4WitnessD.inv = mat4OscJordanAD :=
    mat4_squared_s_resolvent_langer_witness.2.1
  dsimp [bridgeNRad]
  rw [hD]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat4OscJordanA, mat4OscJordanAD, Matrix.mul_apply, Fin.sum_univ_four]

private lemma bridge_nrad_sq_zero : bridgeNRad * bridgeNRad = 0 := by
  rw [bridge_nrad_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four]

private lemma bridge_nrad_ne_zero : bridgeNRad ≠ 0 := by
  intro h0
  have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) h0
  rw [bridge_nrad_eq] at h23
  norm_num at h23

private def bridgeSouriauTomitaCtx :
    InfoGeometry.Canonical.SouriauTomitaModularFlowBridge.SouriauTomitaLogContext
      (H := EuclideanSpace ℝ (Fin 2)) (Symmetry := ℝ) where
  momentOperator := fun c => c • 1
  geometricTemperature := 1

private lemma bridge_orthant_diam (u v : Fin 1 → ℝ)
    (hu : u ∈ InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone 1) (hu0 : u ≠ 0)
    (hv : v ∈ InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone 1) (hv0 : v ≠ 0) :
    InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.birkhoffHilbertMetric
      (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone 1) u v ≤ 0 := by
  have hu_pos : 0 < u 0 := lt_of_le_of_ne (hu 0) (fun h => hu0 (by ext i; fin_cases i; exact h.symm))
  have hv_pos : 0 < v 0 := lt_of_le_of_ne (hv 0) (fun h => hv0 (by ext i; fin_cases i; exact h.symm))
  have hray : u = (u 0 / v 0) • v := by
    ext i
    fin_cases i
    simp [div_mul_cancel₀ _ hv_pos.ne']
  have hzero :
      InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.birkhoffHilbertMetric
        (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone 1) u v = 0 :=
    (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.birkhoffHilbertMetric_eq_zero_iff_same_ray
      (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone 1)
      (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone_salient 1)
      (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.mem_interior_orthantProperCone_of_pos
        (fun i => by fin_cases i; exact hu_pos))
      (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.mem_interior_orthantProperCone_of_pos
        (fun i => by fin_cases i; exact hv_pos))).mpr
      ⟨u 0 / v 0, div_pos hu_pos hv_pos, hray⟩
  exact hzero.le

/-- Concrete Pillar 4 synthesis acceptance test exercising
`pillar_four_arrow_of_time_modular_metriplectic_synthesis`. -/
theorem pillar_four_bridge_acceptance (t t₁ t₂ a ωcl : ℝ) :
    let S : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.SymplecticIndex2Drazin ℝ
        (Fin 4 → ℝ) :=
      { toIndex2Drazin := (mat4LinGroupInv.toIndexTwoDrazin rfl).toGTV
        ω := mat4SympOmega
        ω_alt := mat4_symp_omega_alt
        ω_nondegenerate := mat4_symp_omega_nondeg
        ham := mat4_lin_ham }
    (InfoGeometry.PureMath.WeylDikinAnomalyClock.unipotentClockStep bridgeNRad 3 =
        1 + (3 : Matrix (Fin 4) (Fin 4) ℝ) * bridgeNRad ∧
      InfoGeometry.PureMath.WeylDikinAnomalyClock.unipotentClockStep bridgeNRad 3 ≠ 1) ∧
    (InfoGeometry.PureMath.SingularSymplecticDrazin.parabolicSymplecticGroupHom S
        (Multiplicative.ofAdd (t₁ + t₂)) =
      InfoGeometry.PureMath.SingularSymplecticDrazin.parabolicSymplecticGroupHom S
          (Multiplicative.ofAdd t₁) *
        InfoGeometry.PureMath.SingularSymplecticDrazin.parabolicSymplecticGroupHom S
          (Multiplicative.ofAdd t₂)) ∧
    (InfoGeometry.Canonical.SouriauTomitaModularFlowBridge.SouriauTomitaLogContext.tomitaAdditiveModularFlow
        bridgeSouriauTomitaCtx =
      InfoGeometry.Canonical.SouriauTomitaModularFlowBridge.SouriauTomitaLogContext.souriauAdditiveModularFlow
        bridgeSouriauTomitaCtx) ∧
    (canonicalCliffordTomitaTriple.jSwap *
        NormedSpace.exp (a • canonicalCliffordTomitaTriple.jPara) *
        canonicalCliffordTomitaTriple.jSwap =
      NormedSpace.exp ((-a) • canonicalCliffordTomitaTriple.jPara) ∧
     canonicalCliffordTomitaTriple.jSwap *
        NormedSpace.exp (ωcl • canonicalCliffordTomitaTriple.iOsc) *
        canonicalCliffordTomitaTriple.jSwap =
      NormedSpace.exp (ωcl • canonicalCliffordTomitaTriple.iOsc)) := by
  intro S
  have hcx : (![1] : Fin 1 → ℝ) ∈
      interior (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone 1 :
        Set (Fin 1 → ℝ)) :=
    InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.mem_interior_orthantProperCone_of_pos
      (fun i => by fin_cases i; exact one_pos)
  have hcy : (![2] : Fin 1 → ℝ) ∈
      interior (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone 1 :
        Set (Fin 1 → ℝ)) :=
    InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.mem_interior_orthantProperCone_of_pos
      (fun i => by fin_cases i; norm_num)
  have hsyn := pillar_four_arrow_of_time_modular_metriplectic_synthesis
    bridgeTripotentFrame
    (InfoGeometry.PureMath.ParabolicBoundaryDrazinLog.parabolicNilradical bridgeTripotentFrame).zero_mem
    bridge_nrad_sq_zero bridge_nrad_ne_zero (k := 3) (by decide)
    S t t₁ t₂ (LinearEquiv.refl ℝ (Fin 4 → ℝ)) mat4SympOmega ![1, 0, 0, 0] ![0, 1, 0, 0]
    (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone 1)
    (InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.orthantProperCone_salient 1)
    LinearMap.id
    (fun w hw hw0 =>
      InfoGeometry.Erlangen.BirkhoffHilbertConeMetric.mem_interior_orthantProperCone_of_pos
        (fun i => by
          fin_cases i
          exact lt_of_le_of_ne (hw 0) (fun h => hw0 (by ext j; fin_cases j; exact h.symm))))
    (Δ := 0) le_rfl
    bridge_orthant_diam
    hcx hcy
    (ADikin := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (BDikin := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    Matrix.isHermitian_one
    (Matrix.PosDef.one (n := Fin 2) (R := ℝ))
    Matrix.isHermitian_one
    (rDikin := 0) le_rfl one_pos
    (by
      rw [sub_self]
      simp [InfoGeometry.Erlangen.ThompsonSymmetricConeMetric.normalizedSymmMat])
    InfoGeometry.PureMath.MetriplecticAndSU11.MetriplecticSystem.canonicalReal
    bridgeSouriauTomitaCtx
    canonicalCliffordTomitaTriple a ωcl
  exact ⟨hsyn.2.2.1, hsyn.2.1.1, hsyn.2.2.2.2.2.2.2.1, hsyn.2.2.2.2.2.2.2.2⟩

/-- End-to-end acceptance test for `canonicalFourPillarSystem`,
`four_pillar_unified_theorem`, and all four bridge T16 non-commutativity witnesses. -/
theorem four_pillar_unified_system_acceptance (a ωcl : ℝ) {k : ℕ} (hk : k ≠ 0) :
    let sys := canonicalFourPillarSystem
    let D := sys.groupInv.toIndexTwoDrazin sys.hB_neg_sq
    let nRad := sys.matA * (1 - sys.matA * D.inv)
    let W := diagWeightMatrix (fun m => stereoRatio (sys.modeAngles m))
    (InfoGeometry.PureMath.WeylDikinAnomalyClock.koszulBilinear
        sys.lieConsts sys.frameIdxA sys.frameIdxB =
      InfoGeometry.PureMath.WeylDikinAnomalyClock.koszulBilinear
        sys.lieConsts sys.frameIdxB sys.frameIdxA ∧
     leftMulSplitOct sys.octA (leftMulSplitOct sys.octB sys.octX) -
        leftMulSplitOct (sys.octA * sys.octB) sys.octX ≠ 0) ∧
    (D.inv = -sResolventZero sys.matA (-sys.groupInv.inv) ∧
      D.inv = -(sys.matA * sys.groupInv.inv) ∧
      nRad * nRad = 0 ∧
      sys.sympJ * sys.matA + sys.matA.transpose * sys.sympJ = 0 ∧
      (∀ x : Fin 4 → ℝ, 0 ≤ dotProduct (sys.matA *ᵥ x) (sys.sympJ *ᵥ x))) ∧
    (Real.log (Matrix.det (1 + Wᵀ * W)) =
        ∑ m : Fin sys.nModes,
          (Real.log 2 -
            (InfoGeometry.Canonical.ArakiItakuraSaitoEquivalence.arakiRelativeEntropyVector
              (relModLog (sys.modeAngles m) (1 / 2) (1 / 2))
              (bogoliubovModeState (sys.modeAngles m))).re -
            normalRatio (sys.modeAngles m) * logOddsParam (sys.modeAngles m)) ∧
      evenOddGramLogBerezinian sys.wEven sys.wOdd sys.dInv =
        InfoGeometry.NCG.superLogDetBarrierDiag
          (1 - sys.wEvenᵀ * sys.wEven) (1 + sys.wOddᵀ * sys.wOdd)) ∧
    (InfoGeometry.PureMath.WeylDikinAnomalyClock.unipotentClockStep nRad k =
        1 + (k : Matrix (Fin 4) (Fin 4) ℝ) * nRad ∧
      (nRad ≠ 0 → InfoGeometry.PureMath.WeylDikinAnomalyClock.unipotentClockStep nRad k ≠ 1) ∧
      sys.metriplectic.bracket sys.metriplectic.H (sys.metriplectic.H + sys.metriplectic.S) = 0 ∧
      0 ≤ sys.metriplectic.bracket sys.metriplectic.S (sys.metriplectic.H + sys.metriplectic.S) ∧
      0 < sys.carnotCycle.netWork ∧
      sys.tomitaTriple.jSwap * NormedSpace.exp (a • sys.tomitaTriple.jPara) *
          sys.tomitaTriple.jSwap =
        NormedSpace.exp ((-a) • sys.tomitaTriple.jPara) ∧
      sys.tomitaTriple.jSwap * NormedSpace.exp (ωcl • sys.tomitaTriple.iOsc) *
          sys.tomitaTriple.jSwap =
        NormedSpace.exp (ωcl • sys.tomitaTriple.iOsc)) ∧
    ((∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
     (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
     (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
     (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A)) := by
  have hunif := four_pillar_unified_theorem canonicalFourPillarSystem a ωcl hk
  exact ⟨hunif.1, hunif.2.1, hunif.2.2.1, hunif.2.2.2,
    ⟨bridge_mat2_real_noncomm, bridge_mat2_complex_noncomm,
     bridge_mat3_real_noncomm, bridge_mat4_real_noncomm⟩⟩

end FourPillarBridgeAcceptance

-- ============================================================================
-- Section 5: Explicit `#print axioms` on Key Exports & Acceptance Theorems
-- ============================================================================

-- Milestone 1 Module 1: `SquaredSResolventDrazinLanger`
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.group_inverse_iff_is_drazin_one
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.index_two_drazin_iff_is_drazin_two
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.group_inverse_comm_of_comm
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.to_neg_sq_to_index_two_inv
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.to_index_two_to_neg_sq_inv
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.s_resolvent_zero_eq_neg_drazin
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.index_two_drazin_of_end_equiv
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.real_skew_bilinear_order_one_ker_stabilizes
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.real_skew_bilinear_gapped_spectral_bound
#print axioms InfoGeometry.PureMath.SquaredSResolventDrazinLanger.mat4_squared_s_resolvent_langer_witness

-- Milestone 1 Module 2: `HalmosBogoliubovBerezinianVolume`
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.halmos_two_idempotents
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.rieffel_van_daele_barrier
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.halmos_plane_diff_sq
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.angle_pairing_dispersion_identities
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.stereo_odds_density_bridge
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.log_odds_normalization_identity
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.sum_log_one_sub_normal_eq_log_det_gram
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.complex_sum_log_one_sub_normal_eq_log_det_gram
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.even_odd_gram_log_berezinian_eq_barrier
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.even_odd_swapped_sign_flip
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.clifford_tomita_cosh_sinh_reflection
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.clifford_tomita_exp_reflection
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.halmos_mat_n_add_two_real_noncomm
#print axioms InfoGeometry.PureMath.HalmosBogoliubovBerezinianVolume.halmos_mat_n_add_two_complex_noncomm

-- Milestone 2 Module: `FourPillarOperatorGeometryBridge`
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.left_mul_split_oct_defect_eq_associator
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.split_oct_cd_nonassociative_witness
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.pillar_one_noncomm_defect_synthesis
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.pillar_two_drazin_souriau_langer_synthesis
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.bogoliubov_mode_state_norm_sq
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.rel_mod_delta_expectation_eq_one
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.araki_relative_entropy_bogoliubov_eq_vacuum_norm
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.multi_mode_araki_vacuum_gram_eq
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.pillar_three_halmos_bogoliubov_araki_berezinian_synthesis
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.pillar_four_arrow_of_time_modular_metriplectic_synthesis
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.four_pillar_unified_theorem
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.bridge_mat2_real_noncomm
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.bridge_mat2_complex_noncomm
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.bridge_mat3_real_noncomm
#print axioms InfoGeometry.Synthesis.FourPillarOperatorGeometryBridge.bridge_mat4_real_noncomm

-- Acceptance Theorems
#print axioms squared_s_resolvent_bijection_and_commutant_acceptance
#print axioms squared_s_resolvent_calculus_and_witness_acceptance
#print axioms squared_s_resolvent_end_and_langer_acceptance
#print axioms halmos_plane_and_bogoliubov_odds_acceptance
#print axioms halmos_multimode_berezinian_clifford_acceptance
#print axioms halmos_n_add_two_noncomm_witness_acceptance
#print axioms pillar_one_bridge_acceptance
#print axioms pillar_two_bridge_acceptance
#print axioms pillar_three_bridge_acceptance
#print axioms pillar_four_bridge_acceptance
#print axioms four_pillar_unified_system_acceptance

end FourPillarOperatorGeometryAcceptanceTests

end noncomputable section
