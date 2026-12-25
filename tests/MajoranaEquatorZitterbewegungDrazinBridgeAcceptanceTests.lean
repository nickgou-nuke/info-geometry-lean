/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Acceptance & Axiom-Audit Tests: Majorana Equator, Zitterbewegung & Drazin Bridge

Black-box acceptance tests, concrete non-vacuity witnesses, and module-wide
foundational safety audits for
`InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge`:
1. Programmatic `Lean.collectAxioms` audit over ALL declarations in
   `InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge` (`> 0`
   declarations, zero `unsafe`/`partial`, foundational dependencies strictly
   `⊆ [propext, Classical.choice, Quot.sound]`).
2. Explicit `#print axioms` checks on headline theorems from Sections A–F.
3. Section A: Drazin (1958) ring-theoretic uniqueness on a concrete
   non-commutative `3 × 3` real matrix (no involution/metric).
4. Section B: Concrete `WittDouble` two-sheeted decomposition (`ℝ` and `ℂ`),
   `IsMaximalIsotropic` for both sheets, `wittChargeGrading` + `wittOffDiagBridge`,
   and exact 1D identification with `zitterOp`.
5. Section C: `zitterOp ε Δ` across all three regimes: elliptic `(0, 1)`,
   hyperbolic `(2, 1)`, and parabolic `(1, 1)` & `(-1, 1)` (`Mᴰ = 0`, `Q_rad = 1`,
   `M q = 0`, `M u = q`, `ω(q, u) ≠ 0`, nilpotent shear flow).
6. Section D: Concrete `2 × 2` Dirac matrices `diracAlpha`, `diracBeta`,
   commutator identity, and `HasDerivAt` Heisenberg evolution.
7. Section E: Concrete Anderson pseudospin on the equator (`u = 1/√2`, `v = I/√2`),
   off-equator (`(1, 0)` and `(√3/2, 1/2)`), Goldstone `U(1)` rotation, and
   concrete `Mat2C` CAR Majorana self-conjugacy `star γ = γ`.
8. Section F: Concrete Cayley transform tests (`w = I`, `w = 1`, `w = -I/2`),
   elliptic rotation vs. parabolic shear affine translation `w ↦ w + t` and
   unique fixed point `![1, 0]`.
-/

set_option autoImplicit false

namespace MajoranaEquatorZitterbewegungDrazinBridgeAcceptanceTests

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge

-- ============================================================================
-- Section 0: Module-Wide `Lean.collectAxioms` Audit & Explicit `#print axioms`
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let target : Name := `InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge
  unless env.header.moduleNames.contains target do
    throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if owner != target then continue
    let isCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed foundational dependency {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
  if count == 0 then
    throwError "Zero declarations audited in {target}"
  logInfo m!"MEZDB_AUDIT_COUNT: {count}"
  logInfo m!"MEZDB_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.drazin_unique_of_ring_axioms
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.wittSheetPos_isMaximalIsotropic
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.wittSheetNeg_isMaximalIsotropic
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.witt1D_zitterOp_eq
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.zitterEllipticFlow_preserves_omega2
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.zitterEllipticFlow_hasDerivAt
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.zitterOp_hyperbolic_eigenvectors
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.zitterOp_parabolic_drazin_zero
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.parabolic_goldstone_tv_symplectic_pairing
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.dirac_velocity_commutator
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.dirac_heisenberg_hasDerivAt
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.majorana_equator_equiv
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.goldstoneU1Spinor_bloch_action
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.majoranaSuperposition_selfAdjoint
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.majoranaSuperposition_sq_of_car
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.one_sub_normSq_cayleyTransform
#print axioms InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge.parabolicShear_unique_fixed_point

end ModuleAxiomAudit

-- ============================================================================
-- Section A: Concrete Non-Commutative `3 × 3` Ring Drazin Uniqueness
-- ============================================================================

section SectionADrazinUniqueness

private def mat3DrazinA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 0, 0;
     0, 0, 1;
     0, 0, 0]

private noncomputable def mat3DrazinX : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 0;
     0, 0, 0;
     0, 0, 0]

theorem acceptance_sectionA_noncomm_mat3_drazin_uniqueness :
    (∃ P Q : Matrix (Fin 3) (Fin 3) ℝ, P * Q ≠ Q * P) ∧
    (∀ y : Matrix (Fin 3) (Fin 3) ℝ, ∀ m : ℕ,
      mat3DrazinA * y = y * mat3DrazinA →
      y * mat3DrazinA * y = y →
      y * mat3DrazinA ^ (m + 1) = mat3DrazinA ^ m →
      mat3DrazinX = y) := by
  refine ⟨?_, ?_⟩
  · refine ⟨mat3DrazinA, !![0, 1, 0; 0, 0, 0; 0, 0, 0], ?_⟩
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
    simp [mat3DrazinA, Matrix.mul_apply, Fin.sum_univ_three] at h01
  · intro y m hay hyay hypow
    have hcomm : mat3DrazinA * mat3DrazinX = mat3DrazinX * mat3DrazinA := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3DrazinA, mat3DrazinX, Matrix.mul_apply, Fin.sum_univ_three]
    have hidem : mat3DrazinX * mat3DrazinA * mat3DrazinX = mat3DrazinX := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3DrazinA, mat3DrazinX, Matrix.mul_apply, Fin.sum_univ_three]
    have hpow : mat3DrazinX * mat3DrazinA ^ (2 + 1) = mat3DrazinA ^ 2 := by
      rw [show (2 + 1 : ℕ) = 3 by norm_num, pow_succ, pow_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3DrazinA, mat3DrazinX, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    exact drazin_unique_of_ring_axioms hcomm hidem hpow hay hyay hypow

end SectionADrazinUniqueness

-- ============================================================================
-- Section B: Concrete Witt Polarization & 1D `zitterOp` Identification
-- ============================================================================

section SectionBWittPolarization

theorem acceptance_sectionB_witt_sheets_and_bridge (ε Δ : ℝ) :
    IsCompl (wittSheetPos (𝕜 := ℝ) (W := ℝ)) wittSheetNeg ∧
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := ℝ) (W := ℝ)) wittSheetPos ∧
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := ℝ) (W := ℝ)) wittSheetNeg ∧
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := ℂ) (W := ℂ)) wittSheetPos ∧
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := ℂ) (W := ℂ)) wittSheetNeg ∧
    (wittChargeGrading (𝕜 := ℝ) (W := ℝ)).comp wittChargeGrading = LinearMap.id ∧
    IsInfinitesimallySymplectic (wittSymplecticForm (𝕜 := ℝ) (W := ℝ)) wittChargeGrading ∧
    (wittChargeGrading ∘ₗ wittOffDiagBridge (witt1DBridgeB Δ) (witt1DBridgeC Δ) +
      wittOffDiagBridge (witt1DBridgeB Δ) (witt1DBridgeC Δ) ∘ₗ wittChargeGrading = 0) ∧
    IsInfinitesimallySymplectic (wittSymplecticForm (𝕜 := ℝ) (W := ℝ))
      (wittOffDiagBridge (witt1DBridgeB Δ) (witt1DBridgeC Δ)) ∧
    (∀ u v : WittDouble ℝ ℝ,
      witt1DToVec ((ε • (wittChargeGrading (𝕜 := ℝ) (W := ℝ)) +
        wittOffDiagBridge (witt1DBridgeB Δ) (witt1DBridgeC Δ)) u) =
        (zitterOp ε Δ).mulVec (witt1DToVec u) ∧
      wittSymplecticForm u v = -omega2 (witt1DToVec u) (witt1DToVec v)) := by
  refine ⟨realWittDouble_sheets_maximal.1,
    realWittDouble_sheets_maximal.2.1,
    realWittDouble_sheets_maximal.2.2,
    complexWittDouble_sheets_maximal.2.1,
    complexWittDouble_sheets_maximal.2.2,
    wittChargeGrading_sq,
    wittChargeGrading_infSymplectic,
    wittOffDiagBridge_anticomm_chargeGrading _ _,
    wittOffDiagBridge_infSymplectic (witt1DBridgeB Δ) (witt1DBridgeC Δ)
      (witt1DBridgeB_symm Δ) (witt1DBridgeC_symm Δ),
    fun u v => ⟨witt1D_zitterOp_eq ε Δ u, witt1D_symplectic_eq u v⟩⟩

theorem acceptance_sectionB_concrete_witt_vectors :
    let u : WittDouble ℝ ℝ := (3, LinearMap.id)
    let v : WittDouble ℝ ℝ := (-2, (5 : ℝ) • LinearMap.id)
    wittSymplecticForm (3, (0 : Module.Dual ℝ ℝ)) (-2, (0 : Module.Dual ℝ ℝ)) = 0 ∧
    wittSymplecticForm (0, (LinearMap.id : Module.Dual ℝ ℝ))
      (0, ((5 : ℝ) • LinearMap.id : Module.Dual ℝ ℝ)) = 0 ∧
    wittSymplecticForm u v = -17 ∧
    omega2 (witt1DToVec u) (witt1DToVec v) = 17 := by
  intro u v
  refine ⟨by simp only [wittSymplecticForm_apply, LinearMap.zero_apply, sub_self],
    by simp only [wittSymplecticForm_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, mul_zero, sub_self], ?_, ?_⟩
  · simp only [u, v, wittSymplecticForm_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul]
    norm_num
  · simp only [u, v, omega2_eq, witt1DToVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    norm_num

end SectionBWittPolarization

-- ============================================================================
-- Section C: `zitterOp ε Δ` Across Elliptic, Hyperbolic, and Parabolic Regimes
-- ============================================================================

section SectionCZitterbewegungRegimes

theorem acceptance_sectionC_elliptic_0_1 (t : ℝ) :
    let M := zitterOp 0 1
    J2 * M + Mᵀ * J2 = 0 ∧
    M * M = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    IsUnit M ∧
    zitterEllipticFreq 0 1 = 1 ∧
    zitterEllipticFlow 0 1 0 = 1 ∧
    zitterEllipticFlow 0 1 t * zitterEllipticFlow 0 1 (-t) = 1 ∧
    omega2 ((zitterEllipticFlow 0 1 t).mulVec ![1, 0])
      ((zitterEllipticFlow 0 1 t).mulVec ![0, 1]) = 1 ∧
    HasDerivAt (zitterEllipticFlow 0 1) (M * zitterEllipticFlow 0 1 t) t := by
  intro M
  have hlt : (0 : ℝ) ^ 2 < (1 : ℝ) ^ 2 := by norm_num
  have hne : (0 : ℝ) ^ 2 ≠ (1 : ℝ) ^ 2 := ne_of_lt hlt
  have hfreq : zitterEllipticFreq 0 1 = 1 := by
    simp [zitterEllipticFreq]
  have hadd : zitterEllipticFlow 0 1 t * zitterEllipticFlow 0 1 (-t) = 1 := by
    rw [zitterEllipticFlow_add hlt t (-t), add_neg_cancel, zitterEllipticFlow_zero]
  have homega0 : omega2 (![1, 0] : Fin 2 → ℝ) (![0, 1] : Fin 2 → ℝ) = 1 := by
    rw [omega2_eq]
    norm_num
  refine ⟨zitterOp_infSymplectic 0 1, ?_, zitterOp_isUnit hne, hfreq,
    zitterEllipticFlow_zero 0 1, hadd, ?_, zitterEllipticFlow_hasDerivAt hlt t⟩
  · simpa using zitterOp_sq 0 1
  · rw [zitterEllipticFlow_preserves_omega2 hlt t ![1, 0] ![0, 1], homega0]

theorem acceptance_sectionC_hyperbolic_2_1 :
    let M := zitterOp 2 1
    IsUnit M ∧
    zitterHyperbolicRate 2 1 = Real.sqrt 3 ∧
    Matrix.det (M - Real.sqrt 3 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
    (∃ v_pos : Fin 2 → ℝ, v_pos ≠ 0 ∧ M.mulVec v_pos = Real.sqrt 3 • v_pos) ∧
    (∃ v_neg : Fin 2 → ℝ, v_neg ≠ 0 ∧ M.mulVec v_neg = (-Real.sqrt 3) • v_neg) := by
  intro M
  have hgt : (1 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by norm_num
  have hne : (2 : ℝ) ^ 2 ≠ (1 : ℝ) ^ 2 := by norm_num
  have hrate : zitterHyperbolicRate 2 1 = Real.sqrt 3 := by
    simp [zitterHyperbolicRate]
    norm_num
  have hdet : Matrix.det (M - Real.sqrt 3 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    rw [← hrate, zitterOp_hyperbolic_eigen_factor hgt]
    ring
  have heig := zitterOp_hyperbolic_eigenvectors hgt
  rw [hrate] at heig
  exact ⟨zitterOp_isUnit hne, hrate, hdet, heig⟩

theorem acceptance_sectionC_parabolic_regimes (t : ℝ) :
    let Mpos := zitterOp 1 1
    let Mneg := zitterOp (-1) 1
    let qPos := goldstoneNullVec 1
    let uPos := thoulessValatinPartner 1 1
    let qNeg := goldstoneNullVec (-1)
    let uNeg := thoulessValatinPartner (-1) 1
    (Mpos * Mpos = 0 ∧ Mpos ≠ 0 ∧
      InfoGeometry.Canonical.Drazin.IsDrazinInverse Mpos 0 2 ∧
      IsDrazinInverse.projection Mpos 0 = 0 ∧
      IsDrazinInverse.complementaryProjection Mpos 0 = 1 ∧
      IsDrazinInverse.fittingNilpotentPart Mpos 0 = Mpos ∧
      qPos ≠ 0 ∧ Mpos.mulVec qPos = 0 ∧ Mpos.mulVec uPos = qPos ∧
      omega2 qPos uPos = 1 ∧ omega2 qPos uPos ≠ 0 ∧
      (NormedSpace.exp (t • Mpos)).mulVec uPos = uPos + t • qPos) ∧
    (Mneg * Mneg = 0 ∧ Mneg ≠ 0 ∧
      InfoGeometry.Canonical.Drazin.IsDrazinInverse Mneg 0 2 ∧
      IsDrazinInverse.projection Mneg 0 = 0 ∧
      IsDrazinInverse.complementaryProjection Mneg 0 = 1 ∧
      IsDrazinInverse.fittingNilpotentPart Mneg 0 = Mneg ∧
      qNeg ≠ 0 ∧ Mneg.mulVec qNeg = 0 ∧ Mneg.mulVec uNeg = qNeg ∧
      omega2 qNeg uNeg = 1 ∧ omega2 qNeg uNeg ≠ 0 ∧
      (NormedSpace.exp (t • Mneg)).mulVec uNeg = uNeg + t • qNeg) := by
  intro Mpos Mneg qPos uPos qNeg uNeg
  have hεPos : (1 : ℝ) = 1 * 1 := by norm_num
  have hsgnPos : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hεNeg : (-1 : ℝ) = (-1) * 1 := by norm_num
  have hsgnNeg : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hprojPos := zitterOp_parabolic_projectors 1 1
  have hprojNeg := zitterOp_parabolic_projectors (-1) 1
  have hpairPos := parabolic_goldstone_tv_symplectic_pairing (Δ := 1) (sgn := 1) hsgnPos one_ne_zero
  have hpairNeg := parabolic_goldstone_tv_symplectic_pairing (Δ := 1) (sgn := -1) hsgnNeg one_ne_zero
  rw [div_one] at hpairPos hpairNeg
  refine ⟨⟨zitterOp_parabolic_sq_zero hεPos hsgnPos,
      zitterOp_parabolic_ne_zero one_ne_zero,
      zitterOp_parabolic_drazin_zero hεPos hsgnPos,
      hprojPos.1, hprojPos.2.1, hprojPos.2.2,
      goldstoneNullVec_ne_zero 1,
      zitterOp_parabolic_goldstone_null hεPos hsgnPos,
      zitterOp_parabolic_tv_chain hεPos hsgnPos one_ne_zero,
      hpairPos.1, hpairPos.2,
      zitterOp_parabolic_flow_on_tv hεPos hsgnPos one_ne_zero t⟩,
    ⟨zitterOp_parabolic_sq_zero hεNeg hsgnNeg,
      zitterOp_parabolic_ne_zero one_ne_zero,
      zitterOp_parabolic_drazin_zero hεNeg hsgnNeg,
      hprojNeg.1, hprojNeg.2.1, hprojNeg.2.2,
      goldstoneNullVec_ne_zero (-1),
      zitterOp_parabolic_goldstone_null hεNeg hsgnNeg,
      zitterOp_parabolic_tv_chain hεNeg hsgnNeg one_ne_zero,
      hpairNeg.1, hpairNeg.2,
      zitterOp_parabolic_flow_on_tv hεNeg hsgnNeg one_ne_zero t⟩⟩

end SectionCZitterbewegungRegimes

-- ============================================================================
-- Section D: Concrete `2 × 2` Dirac Matrices & Heisenberg Zitterbewegung ODE
-- ============================================================================

section SectionDDiracZitterbewegung

theorem acceptance_sectionD_dirac_matrices_and_heisenberg (p m : ℂ) (t : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := p • diracAlpha + m • diracBeta
    let αt : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * diracAlpha *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)
    diracAlpha * diracAlpha = 1 ∧
    diracBeta * diracBeta = 1 ∧
    diracAlpha * diracBeta + diracBeta * diracAlpha = 0 ∧
    Complex.I • (H * diracAlpha - diracAlpha * H) =
      (2 * Complex.I) • (p • (1 : Matrix (Fin 2) (Fin 2) ℂ) - diracAlpha * H) ∧
    HasDerivAt αt ((2 * Complex.I) • (p • (1 : Matrix (Fin 2) (Fin 2) ℂ) - αt t * H)) t :=
  ⟨diracAlpha_sq, diracBeta_sq, diracAlpha_anticomm_beta,
    dirac_heisenberg_bracket diracAlpha_sq diracAlpha_anticomm_beta,
    dirac_heisenberg_hasDerivAt p m t⟩

end SectionDDiracZitterbewegung

-- ============================================================================
-- Section E: Anderson Pseudospin Equator, Goldstone `U(1)` & CAR Majorana
-- ============================================================================

section SectionEMajoranaEquatorCAR

private def carAnnihilator : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

private lemma carAnnihilator_sq_zero : carAnnihilator * carAnnihilator = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [carAnnihilator]

private lemma carAnnihilator_anticomm :
    carAnnihilator * star carAnnihilator + star carAnnihilator * carAnnihilator = 1 := by
  have hstar : star carAnnihilator = !![(0 : ℂ), 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [carAnnihilator]
  rw [hstar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [carAnnihilator]

theorem acceptance_sectionE_equator_and_off_equator :
    let uEq : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let vEq : ℂ := Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let uPole : ℂ := 1
    let vPole : ℂ := 0
    let uOff : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
    let vOff : ℂ := ((1 / 2 : ℝ) : ℂ)
    (‖uEq‖ ^ 2 + ‖vEq‖ ^ 2 = 1 ∧
      blochNormSq (blochVector uEq vEq) = 1 ∧
      ‖uEq‖ = ‖vEq‖ ∧
      ‖majoranaStar uEq vEq‖ = 1 ∧
      blochVector uEq vEq 2 = 0 ∧
      majoranaStar uEq vEq = Complex.I) ∧
    (‖uPole‖ ^ 2 + ‖vPole‖ ^ 2 = 1 ∧
      blochNormSq (blochVector uPole vPole) = 1 ∧
      ‖uPole‖ ≠ ‖vPole‖ ∧
      ‖majoranaStar uPole vPole‖ ≠ 1 ∧
      blochVector uPole vPole 2 = 1) ∧
    (‖uOff‖ ^ 2 + ‖vOff‖ ^ 2 = 1 ∧
      blochNormSq (blochVector uOff vOff) = 1 ∧
      ‖uOff‖ ≠ ‖vOff‖ ∧
      ‖majoranaStar uOff vOff‖ ≠ 1 ∧
      blochVector uOff vOff 2 = 1 / 2) := by
  intro uEq vEq uPole vPole uOff vOff
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsqrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pos)
  have huEq_ne : uEq ≠ 0 := by
    simp only [uEq, Complex.ofReal_ne_zero, one_div]
    exact inv_ne_zero hsqrt2
  have huEq_norm : ‖uEq‖ = 1 / Real.sqrt 2 := by
    simp only [uEq, Complex.norm_real, Real.norm_eq_abs, one_div, abs_inv]
    rw [abs_of_pos (Real.sqrt_pos.mpr h2pos)]
  have hvEq_norm : ‖vEq‖ = 1 / Real.sqrt 2 := by
    simp only [vEq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      one_div, abs_inv]
    rw [abs_of_pos (Real.sqrt_pos.mpr h2pos)]
  have hnorm_eq : ‖uEq‖ = ‖vEq‖ := by rw [huEq_norm, hvEq_norm]
  have hunitEq : ‖uEq‖ ^ 2 + ‖vEq‖ ^ 2 = 1 := by
    rw [huEq_norm, hvEq_norm]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2pos.le
    field_simp [hsqrt2]
    nlinarith [hsq]
  have hequivEq := majorana_equator_equiv huEq_ne vEq
  have hstarEq : majoranaStar uEq vEq = Complex.I := by
    simp only [majoranaStar, uEq, vEq]
    field_simp [huEq_ne]
  have huPole_ne : uPole ≠ 0 := one_ne_zero
  have hunitPole : ‖uPole‖ ^ 2 + ‖vPole‖ ^ 2 = 1 := by simp [uPole, vPole]
  have hnePole : ‖uPole‖ ≠ ‖vPole‖ := by simp [uPole, vPole]
  have hequivPole := majorana_equator_equiv huPole_ne vPole
  have hbzPole : blochVector uPole vPole 2 = 1 := by simp [blochVector, uPole, vPole]
  have huOff_ne : uOff ≠ 0 := by
    simp only [uOff, Complex.ofReal_ne_zero, div_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, and_true]
    exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have huOff_norm : ‖uOff‖ = Real.sqrt 3 / 2 := by
    simp only [uOff, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num))]
  have hvOff_norm : ‖vOff‖ = 1 / 2 := by
    simp [vOff]
  have hunitOff : ‖uOff‖ ^ 2 + ‖vOff‖ ^ 2 = 1 := by
    rw [huOff_norm, hvOff_norm]
    linarith [h3sq]
  have hneOff : ‖uOff‖ ≠ ‖vOff‖ := by
    rw [huOff_norm, hvOff_norm]
    intro h
    have hsq : (Real.sqrt 3 / 2) ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [h]
    linarith [h3sq]
  have hequivOff := majorana_equator_equiv huOff_ne vOff
  have hbzOff : blochVector uOff vOff 2 = 1 / 2 := by
    simp only [blochVector, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [huOff_norm, hvOff_norm]
    linarith [h3sq]
  refine ⟨⟨hunitEq, blochVector_unit_sphere hunitEq, hnorm_eq,
      hequivEq.1.mp hnorm_eq, hequivEq.2.mp (hequivEq.1.mp hnorm_eq), hstarEq⟩,
    ⟨hunitPole, blochVector_unit_sphere hunitPole, hnePole,
      fun h => hnePole (hequivPole.1.mpr h), hbzPole⟩,
    ⟨hunitOff, blochVector_unit_sphere hunitOff, hneOff,
      fun h => hneOff (hequivOff.1.mpr h), hbzOff⟩⟩

theorem acceptance_sectionE_goldstone_U1_and_car_majorana (φ : ℝ) :
    let uEq : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let vEq : ℂ := Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let uv' := goldstoneU1Spinor φ uEq vEq
    let γ₁ := majoranaSuperposition (1 : ℂ) carAnnihilator
    let γ₂ := majoranaSuperposition Complex.I carAnnihilator
    (‖uv'.1‖ = ‖uv'.2‖ ∧
      ‖majoranaStar uv'.1 uv'.2‖ = 1 ∧
      blochVector uv'.1 uv'.2 0 = Real.sin φ ∧
      blochVector uv'.1 uv'.2 1 = Real.cos φ ∧
      blochVector uv'.1 uv'.2 2 = 0) ∧
    (star γ₁ = γ₁ ∧ star γ₂ = γ₂ ∧
      γ₁ * γ₁ = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      γ₂ * γ₂ = (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      γ₁ * γ₂ + γ₂ * γ₁ = 0) := by
  intro uEq vEq uv' γ₁ γ₂
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsqrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2pos)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2pos.le
  have huEq_ne : uEq ≠ 0 := by
    simp only [uEq, Complex.ofReal_ne_zero, one_div]
    exact inv_ne_zero hsqrt2
  have hnorm_uv : ‖uEq‖ = ‖vEq‖ := by
    simp only [uEq, vEq, norm_mul, Complex.norm_I, one_mul]
  have hpres := goldstoneU1Spinor_preserves_norm φ uEq vEq
  have hstar := goldstoneU1Spinor_majoranaStar huEq_ne φ vEq
  have hbloch := goldstoneU1Spinor_bloch_action φ uEq vEq
  have hb0 : blochVector uEq vEq 0 = 0 := by
    simp [blochVector, uEq, vEq]
  have hb1 : blochVector uEq vEq 1 = 1 := by
    simp only [blochVector, Matrix.cons_val_one, Matrix.cons_val_zero, uEq, vEq]
    have h1 : (star ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))).im = 1 / 2 := by
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero]
      field_simp [hsqrt2]
      nlinarith [hsq2]
    rw [h1]
    norm_num
  have hb2 : blochVector uEq vEq 2 = 0 := by
    rw [← norm_eq_iff_bloch_z_zero]
    exact hnorm_uv
  have hstarEq : ‖majoranaStar uEq vEq‖ = 1 := (norm_eq_iff_majoranaStar_norm_one huEq_ne vEq).mp hnorm_uv
  have horth : (1 : ℂ) * star Complex.I + star (1 : ℂ) * Complex.I = 0 := by simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨majoranaSuperposition_selfAdjoint 1 carAnnihilator,
      majoranaSuperposition_selfAdjoint Complex.I carAnnihilator, ?_, ?_,
      majoranaSuperposition_anticomm_of_car 1 Complex.I carAnnihilator
        carAnnihilator_sq_zero carAnnihilator_anticomm horth⟩⟩
  · rw [hpres.1, hpres.2, hnorm_uv]
  · rw [hstar.2, hstarEq]
  · rw [hbloch.1, hb0, hb1]
    ring
  · rw [hbloch.2.1, hb0, hb1]
    ring
  · rw [hbloch.2.2, hb2]
  · simpa using majoranaSuperposition_sq_of_car 1 carAnnihilator
      carAnnihilator_sq_zero carAnnihilator_anticomm
  · simpa using majoranaSuperposition_sq_of_car Complex.I carAnnihilator
      carAnnihilator_sq_zero carAnnihilator_anticomm

end SectionEMajoranaEquatorCAR

-- ============================================================================
-- Section F: Cayley Transform & Parabolic vs. Elliptic Möbius Translation
-- ============================================================================

section SectionFCayleyMobius

theorem acceptance_sectionF_cayley_and_mobius (ω s t : ℝ) (w z : ℂ) :
    (cayleyTransform Complex.I = 0 ∧ ‖cayleyTransform Complex.I‖ < 1) ∧
    (cayleyTransform 1 = -Complex.I ∧ ‖cayleyTransform 1‖ = 1) ∧
    (cayleyTransform (-Complex.I / 2) = (-3 : ℂ) ∧
      1 < ‖cayleyTransform (-Complex.I / 2)‖) ∧
    (‖ellipticMobius ω t z‖ = ‖z‖ ∧
      ellipticMobius ω t 0 = 0 ∧
      ellipticMobius ω s (ellipticMobius ω t z) = ellipticMobius ω (s + t) z) ∧
    (parabolicShear * parabolicShear = 0 ∧
      NormedSpace.exp ((t : ℂ) • parabolicShear) = 1 + (t : ℂ) • parabolicShear ∧
      (NormedSpace.exp ((t : ℂ) • parabolicShear)).mulVec ![w, 1] = ![w + t, 1] ∧
      ((w.im = 0) →
        (((NormedSpace.exp ((t : ℂ) • parabolicShear)).mulVec ![w, 1]) 0 /
          ((NormedSpace.exp ((t : ℂ) • parabolicShear)).mulVec ![w, 1]) 1).im = 0) ∧
      ((t ≠ 0) →
        (NormedSpace.exp ((t : ℂ) • parabolicShear)).mulVec ![1, 0] = ![1, 0] ∧
        ∀ w' z' lam : ℂ, z' ≠ 0 →
          (NormedSpace.exp ((t : ℂ) • parabolicShear)).mulVec ![w', z'] = lam • ![w', z'] →
            False)) := by
  have hI_ne : Complex.I + Complex.I ≠ 0 := by
    apply add_I_ne_zero_of_im_nonneg
    simp
  have h1_ne : (1 : ℂ) + Complex.I ≠ 0 := by
    apply add_I_ne_zero_of_im_nonneg
    simp
  have hm_ne : (-Complex.I / 2 : ℂ) + Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
    norm_num at him
  have hCI : cayleyTransform Complex.I = 0 := by
    simp [cayleyTransform]
  have hC1 : cayleyTransform 1 = -Complex.I := by
    rw [cayleyTransform, div_eq_iff h1_ne]
    calc
      (1 : ℂ) - Complex.I = -Complex.I * 1 - Complex.I * Complex.I := by
        rw [mul_one, Complex.I_mul_I]; ring
      _ = -Complex.I * (1 + Complex.I) := by ring
  have hCm : cayleyTransform (-Complex.I / 2) = (-3 : ℂ) := by
    rw [cayleyTransform, div_eq_iff hm_ne]
    ring
  refine ⟨⟨hCI, (cayleyTransform_norm_lt_one_iff hI_ne).mpr (by simp)⟩,
    ⟨hC1, (cayleyTransform_norm_eq_one_iff h1_ne).mpr (by simp)⟩,
    ⟨hCm, (cayleyTransform_one_lt_norm_iff hm_ne).mpr (by simp; norm_num)⟩,
    ⟨ellipticMobius_norm ω t z, ellipticMobius_zero_fixed ω t, ellipticMobius_group ω s t z⟩,
    ⟨parabolicShear_sq_zero, parabolicShear_exp (t : ℂ), parabolicShear_action_affine (t : ℂ) w,
      fun hw => parabolicShear_preserves_shilov_boundary t hw,
      fun ht => parabolicShear_unique_fixed_point (Complex.ofReal_ne_zero.mpr ht)⟩⟩

end SectionFCayleyMobius

-- ============================================================================
-- Section G: OpenGauss T16 Matrix Non-Commutativity Witnesses
-- ============================================================================

section T16NoncommutativityWitnesses

theorem fin2_real_matrix_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  mat2R_noncomm_witness

theorem fin2_complex_matrix_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2C_noncomm_witness

theorem fin3_real_matrix_noncommutative :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨mat3DrazinA, !![0, 1, 0; 0, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  simp [mat3DrazinA, Matrix.mul_apply, Fin.sum_univ_three] at h01

theorem acceptance_matrix_carriers_noncommutative :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) :=
  ⟨fin2_real_matrix_noncommutative, fin2_complex_matrix_noncommutative,
    fin3_real_matrix_noncommutative⟩

end T16NoncommutativityWitnesses

end MajoranaEquatorZitterbewegungDrazinBridgeAcceptanceTests
