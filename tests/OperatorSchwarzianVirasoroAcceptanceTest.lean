/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.ModularForms.OperatorSiegelModularExtensions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# M3 (R3) Acceptance Tests: Noncommutative Operator Schwarzian, Source Virasoro & Witt Bridge

Black-box acceptance tests for `InfoGeometry.ModularForms.OperatorSiegelExtensions` on concrete
noncommutative `Matrix (Fin 2) (Fin 2) ℂ` curves and 3-jets, verifying jet–derivative
identities, target-Möbius similarity under `autJ` / `autJTilde`, Möbius orbit annihilation,
cyclic trace invariance, source-reparametrization Virasoro cocycle and relative cancellation,
bipolar specialization, Witt/Virasoro `sl₂` annihilator/witness, Schwinger central extension,
and `#print axioms` / `Lean.collectAxioms` kernel cleanliness.
-/

noncomputable section

namespace OperatorSchwarzianVirasoroAcceptanceTest

open Matrix
open InfoGeometry.ModularForms.OperatorSiegel
open InfoGeometry.ModularForms.OperatorSiegelExtensions
open InfoGeometry.Conformal.BipolarVirasoroProjectiveConnection
open InfoGeometry.OperatorAlgebra.RestrictedGlVirasoroBridge
open VirasoroProject
open VirasoroProject.WittAlgebra

open scoped Matrix.Norms.Operator

private abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

/-! ## 1. Noncommutative `Matrix (Fin 2) (Fin 2) ℂ` Curve & Jet Equivalence -/

private def W_nc (t : ℝ) : Mat2C :=
  (t ^ 3 : ℝ) • !![(0 : ℂ), 1; 0, 1] +
  (t ^ 2 : ℝ) • !![(1 : ℂ), 1; 0, 0] +
  t • !![(1 : ℂ), 1; 0, 2] +
  !![(2 : ℂ), 0; 0, 3]

private lemma W_nc_contDiff : ContDiff ℝ 3 W_nc := by
  unfold W_nc
  fun_prop

private lemma W_nc_deriv_0 : deriv W_nc 0 = !![(1 : ℂ), 1; 0, 2] := by
  have h0 := ((hasDerivAt_id (0 : ℝ)).pow 3).smul_const (!![(0 : ℂ), 1; 0, 1] : Mat2C)
  have h1 := ((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (!![(1 : ℂ), 1; 0, 0] : Mat2C)
  have h2 := (hasDerivAt_id (0 : ℝ)).smul_const (!![(1 : ℂ), 1; 0, 2] : Mat2C)
  have h3 := hasDerivAt_const (0 : ℝ) (!![(2 : ℂ), 0; 0, 3] : Mat2C)
  have hd : HasDerivAt W_nc !![(1 : ℂ), 1; 0, 2] 0 := by
    refine (((h0.add h1).add h2).add h3).congr_deriv ?_
    simp
  exact hd.deriv

private lemma unit_upper_2x2 (a b d : ℂ) (ha : a ≠ 0) (hd : d ≠ 0) :
    IsUnit (!![a, b; 0, d] : Mat2C) := by
  let u : Mat2Cˣ :=
    { val := !![a, b; 0, d]
      inv := !![a⁻¹, -a⁻¹ * b * d⁻¹; 0, d⁻¹]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · exact mul_inv_cancel₀ ha
        · field_simp [ha, hd]; ring
        · exact mul_inv_cancel₀ hd
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        · exact inv_mul_cancel₀ ha
        · field_simp [ha, hd]; ring
        · exact inv_mul_cancel₀ hd }
  exact ⟨u, rfl⟩

private lemma W_nc_0_unit : IsUnit (W_nc 0) := by
  have h0 : W_nc 0 = !![(2 : ℂ), 0; 0, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W_nc]
  rw [h0]
  exact unit_upper_2x2 2 0 3 (by norm_num) (by norm_num)

private lemma W_nc_deriv_0_unit : IsUnit (deriv W_nc 0) := by
  rw [W_nc_deriv_0]
  exact unit_upper_2x2 1 1 2 (by norm_num) (by norm_num)

theorem m3_curve_jet_and_siegel_similarity :
    let M : SymplecticBlock2 Mat2C := SymplecticBlock2.gyratorInv
    (W_nc 0 * deriv W_nc 0 ≠ deriv W_nc 0 * W_nc 0) ∧
    (curveSchwarzianNC W_nc 0 = NoncommDiffJet3.schwarzianNC (curveJet3 W_nc 0)) ∧
    (curveLeftSchwarzianNC W_nc 0 = NoncommDiffJet3.leftSchwarzianNC (curveJet3 W_nc 0)) ∧
    (curveSchwarzianNC (fun s => siegelAction M (W_nc s)) 0 =
      Ring.inverse (M.autJTilde (W_nc 0)) * curveSchwarzianNC W_nc 0 * M.autJTilde (W_nc 0)) ∧
    (curveLeftSchwarzianNC (fun s => siegelAction M (W_nc s)) 0 =
      M.autJ (W_nc 0) * curveLeftSchwarzianNC W_nc 0 * Ring.inverse (M.autJ (W_nc 0))) ∧
    (NoncommDiffJet3.leftSchwarzianNC (siegelActionJet M (curveJet3 W_nc 0)) =
      M.autJ (W_nc 0) * NoncommDiffJet3.leftSchwarzianNC (curveJet3 W_nc 0) *
        Ring.inverse (M.autJ (W_nc 0))) ∧
    (Matrix.traceAddMonoidHom (Fin 2) ℂ
        (curveSchwarzianNC (fun s => siegelAction M (W_nc s)) 0) =
      Matrix.traceAddMonoidHom (Fin 2) ℂ (curveSchwarzianNC W_nc 0)) := by
  intro M
  have hcd : ContDiffAt ℝ 3 W_nc 0 := W_nc_contDiff.contDiffAt
  have hJ : IsUnit (M.autJ (W_nc 0)) := by
    simpa [M, SymplecticBlock2.gyratorInv, SymplecticBlock2.autJ] using W_nc_0_unit
  have hWu : IsUnit (deriv W_nc 0) := W_nc_deriv_0_unit
  refine ⟨?_, curveSchwarzianNC_eq_jet hcd hWu, curveLeftSchwarzianNC_eq_jet hcd hWu,
    curveSchwarzianNC_siegelAction M hcd hJ hWu,
    curveLeftSchwarzianNC_siegelAction M hcd hJ hWu,
    leftSchwarzianNC_siegelAction M hJ hWu,
    trace_curveSchwarzianNC_siegelAction (Matrix.traceAddMonoidHom (Fin 2) ℂ)
      Matrix.trace_mul_comm M hcd hJ hWu⟩
  rw [W_nc_deriv_0]
  intro h
  have h01 := congrArg (fun A : Mat2C => A 0 1) h
  norm_num [W_nc, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem m3_moebius_orbit_and_projective_comp :
    let M : SymplecticBlock2 Mat2C := SymplecticBlock2.gyratorInv
    let A₀ : Mat2C := !![(1 : ℂ), 1; 0, 2]
    let W₀ : Mat2C := !![(2 : ℂ), 0; 0, 3]
    let φ : ℝ → ℝ := fun t => 2 * t + t ^ 2
    (A₀ * W₀ ≠ W₀ * A₀) ∧
    (curveSchwarzianNC (fun s : ℝ => siegelAction M (s • A₀ + W₀)) 0 = 0) ∧
    (ncProjectiveConnection 24 (W_nc ∘ φ) 0 =
      ((deriv φ 0) ^ 2) • ncProjectiveConnection 24 W_nc (φ 0) -
        ((24 / 12 : ℝ) * schwarzianScalar φ 0) • (1 : Mat2C)) := by
  intro M A₀ W₀ φ
  have hA₀ : IsUnit A₀ := unit_upper_2x2 1 1 2 (by norm_num) (by norm_num)
  have hJ₀ : IsUnit (M.autJ ((0 : ℝ) • A₀ + W₀)) := by
    simpa [M, SymplecticBlock2.gyratorInv, SymplecticBlock2.autJ] using
      unit_upper_2x2 2 0 3 (by norm_num) (by norm_num)
  have hφ : ContDiffAt ℝ 3 φ 0 := (by fun_prop : ContDiff ℝ 3 φ).contDiffAt
  have hφ1 : deriv φ 0 ≠ 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 2)
    have hd' : HasDerivAt φ 2 0 := hd.congr_deriv (by simp)
    rw [hd'.deriv]
    norm_num
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hW : ContDiffAt ℝ 3 W_nc (φ 0) := by
    rw [hφ0]; exact W_nc_contDiff.contDiffAt
  have hWu : IsUnit (deriv W_nc (φ 0)) := by
    rw [hφ0]; exact W_nc_deriv_0_unit
  refine ⟨?_, curveSchwarzianNC_moebius_orbit_eq_zero M A₀ W₀ hA₀ hJ₀,
    ncProjectiveConnection_comp 24 hφ hφ1 hW hWu⟩
  intro h
  have h01 := congrArg (fun X : Mat2C => X 0 1) h
  norm_num [A₀, W₀, Matrix.mul_apply, Fin.sum_univ_two] at h01

private def U₂_unit : Mat2Cˣ where
  val := !![(1 : ℂ), 1; 0, 2]
  inv := !![(1 : ℂ), -1 / 2; 0, 1 / 2]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private def M_scale_nd : SymplecticBlock2 Mat2C where
  A := (U₂_unit : Mat2C)
  B₀ := 0
  C := 0
  D := star ((U₂_unit⁻¹ : Mat2Cˣ) : Mat2C)
  hAC := by simp
  hBD := by simp
  hAD := by
    simp only [mul_zero, star_zero, sub_zero]
    rw [← star_mul]
    have hmul : ((U₂_unit⁻¹ : Mat2Cˣ) : Mat2C) * (U₂_unit : Mat2C) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hmul, star_one]
  hAB := by simp
  hCD := by simp
  hDA := by
    simp only [star_zero, mul_zero, sub_zero, star_star]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

private def M_nd : SymplecticBlock2 Mat2C :=
  SymplecticBlock2.comp SymplecticBlock2.gyratorInv M_scale_nd

private lemma W_nc_deriv_fun : deriv W_nc = fun t : ℝ =>
    (3 * t ^ 2 : ℝ) • !![(0 : ℂ), 1; 0, 1] + (2 * t : ℝ) • !![(1 : ℂ), 1; 0, 0] +
      !![(1 : ℂ), 1; 0, 2] := by
  funext t
  have ha := ((hasDerivAt_id t).pow 3).smul_const (!![(0 : ℂ), 1; 0, 1] : Mat2C)
  have hb := ((hasDerivAt_id t).pow 2).smul_const (!![(1 : ℂ), 1; 0, 0] : Mat2C)
  have hc := (hasDerivAt_id t).smul_const (!![(1 : ℂ), 1; 0, 2] : Mat2C)
  have hd := hasDerivAt_const t (!![(2 : ℂ), 0; 0, 3] : Mat2C)
  have hsum : HasDerivAt W_nc
      ((3 * t ^ 2 : ℝ) • !![(0 : ℂ), 1; 0, 1] + (2 * t : ℝ) • !![(1 : ℂ), 1; 0, 0] +
        !![(1 : ℂ), 1; 0, 2]) t := by
    refine (((ha.add hb).add hc).add hd).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
  exact hsum.deriv

private lemma W_nc_deriv2_0 : deriv^[2] W_nc 0 = !![(2 : ℂ), 2; 0, 0] := by
  change deriv (deriv W_nc) 0 = !![(2 : ℂ), 2; 0, 0]
  rw [W_nc_deriv_fun]
  have ha := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (3 : ℝ)).smul_const
    (!![(0 : ℂ), 1; 0, 1] : Mat2C))
  have hb := (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).smul_const
    (!![(1 : ℂ), 1; 0, 0] : Mat2C))
  have hc := hasDerivAt_const (0 : ℝ) (!![(1 : ℂ), 1; 0, 2] : Mat2C)
  have hd : HasDerivAt (fun t : ℝ =>
      (3 * t ^ 2 : ℝ) • !![(0 : ℂ), 1; 0, 1] + (2 * t : ℝ) • !![(1 : ℂ), 1; 0, 0] +
        !![(1 : ℂ), 1; 0, 2]) !![(2 : ℂ), 2; 0, 0] 0 := by
    refine ((ha.add hb).add hc).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
  exact hd.deriv

private lemma W_nc_deriv3_0 : deriv^[3] W_nc 0 = !![(0 : ℂ), 6; 0, 6] := by
  have h2 : deriv^[2] W_nc = fun t : ℝ =>
      (6 * t : ℝ) • !![(0 : ℂ), 1; 0, 1] + !![(2 : ℂ), 2; 0, 0] := by
    funext t
    change deriv (deriv W_nc) t = _
    rw [W_nc_deriv_fun]
    have ha := ((((hasDerivAt_id t).pow 2).const_mul (3 : ℝ)).smul_const
      (!![(0 : ℂ), 1; 0, 1] : Mat2C))
    have hb := (((hasDerivAt_id t).const_mul (2 : ℝ)).smul_const
      (!![(1 : ℂ), 1; 0, 0] : Mat2C))
    have hc := hasDerivAt_const t (!![(1 : ℂ), 1; 0, 2] : Mat2C)
    have hd : HasDerivAt (fun s : ℝ =>
        (3 * s ^ 2 : ℝ) • !![(0 : ℂ), 1; 0, 1] + (2 * s : ℝ) • !![(1 : ℂ), 1; 0, 0] +
          !![(1 : ℂ), 1; 0, 2])
        ((6 * t : ℝ) • !![(0 : ℂ), 1; 0, 1] + !![(2 : ℂ), 2; 0, 0]) t := by
      refine ((ha.add hb).add hc).congr_deriv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring
    exact hd.deriv
  change deriv (deriv^[2] W_nc) 0 = !![(0 : ℂ), 6; 0, 6]
  rw [h2]
  have ha := (((hasDerivAt_id (0 : ℝ)).const_mul (6 : ℝ)).smul_const
    (!![(0 : ℂ), 1; 0, 1] : Mat2C))
  have hb := hasDerivAt_const (0 : ℝ) (!![(2 : ℂ), 2; 0, 0] : Mat2C)
  have hd : HasDerivAt (fun t : ℝ =>
      (6 * t : ℝ) • !![(0 : ℂ), 1; 0, 1] + !![(2 : ℂ), 2; 0, 0])
      !![(0 : ℂ), 6; 0, 6] 0 := by
    refine (ha.add hb).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]
  exact hd.deriv

theorem m3_nondiagonal_moebius_autJTilde_vs_autJ_separation :
    (M_nd.autJTilde (W_nc 0) ≠ M_nd.autJ (W_nc 0)) ∧
    (curveSchwarzianNC (fun s => siegelAction M_nd (W_nc s)) 0 =
      Ring.inverse (M_nd.autJTilde (W_nc 0)) * curveSchwarzianNC W_nc 0 *
        M_nd.autJTilde (W_nc 0)) ∧
    (curveSchwarzianNC (fun s => siegelAction M_nd (W_nc s)) 0 ≠
      Ring.inverse (M_nd.autJ (W_nc 0)) * curveSchwarzianNC W_nc 0 * M_nd.autJ (W_nc 0)) ∧
    (curveSchwarzianNC (fun s => siegelAction M_nd (W_nc s)) 0 ≠
      M_nd.autJ (W_nc 0) * curveSchwarzianNC W_nc 0 * Ring.inverse (M_nd.autJ (W_nc 0))) ∧
    (curveSchwarzianNC (fun s => siegelAction M_nd (W_nc s)) 0 ≠ curveSchwarzianNC W_nc 0) := by
  have hW0 : W_nc 0 = !![(2 : ℂ), 0; 0, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W_nc]
  have hJ_val : M_nd.autJ (W_nc 0) = !![(2 : ℂ), 3; 0, 6] := by
    rw [hW0]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [M_nd, M_scale_nd, SymplecticBlock2.comp, SymplecticBlock2.gyratorInv,
        SymplecticBlock2.autJ, U₂_unit, Matrix.mul_apply, Fin.sum_univ_two]
  have hJT_val : M_nd.autJTilde (W_nc 0) = !![(2 : ℂ), 0; 3, 6] := by
    have hMC : M_nd.C = !![(1 : ℂ), 1; 0, 2] := by
      simp [M_nd, M_scale_nd, SymplecticBlock2.comp, SymplecticBlock2.gyratorInv, U₂_unit]
    have hMD : M_nd.D = 0 := by
      simp [M_nd, M_scale_nd, SymplecticBlock2.comp, SymplecticBlock2.gyratorInv]
    have hU2star : star (!![(1 : ℂ), 1; 0, 2] : Mat2C) = !![(1 : ℂ), 0; 1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
    unfold SymplecticBlock2.autJTilde
    rw [hMC, hMD, hW0, hU2star]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hJ_unit : IsUnit (M_nd.autJ (W_nc 0)) := by
    rw [hJ_val]
    exact unit_upper_2x2 2 3 6 (by norm_num) (by norm_num)
  have hJ_inv : Ring.inverse (M_nd.autJ (W_nc 0)) = !![(1 / 2 : ℂ), -1 / 4; 0, 1 / 6] := by
    have hu : (!![(2 : ℂ), 3; 0, 6] : Mat2C) * !![(1 / 2 : ℂ), -1 / 4; 0, 1 / 6] = 1 ∧
        !![(1 / 2 : ℂ), -1 / 4; 0, 1 / 6] * (!![(2 : ℂ), 3; 0, 6] : Mat2C) = 1 := by
      constructor <;>
        (ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    let u : Mat2Cˣ := ⟨!![(2 : ℂ), 3; 0, 6], !![(1 / 2 : ℂ), -1 / 4; 0, 1 / 6], hu.1, hu.2⟩
    have hinv : Ring.inverse (u : Mat2C) = (u⁻¹ : Mat2Cˣ) := Ring.inverse_unit u
    simpa [u, hJ_val] using hinv
  have hJT_inv : Ring.inverse (M_nd.autJTilde (W_nc 0)) = !![(1 / 2 : ℂ), 0; -1 / 4, 1 / 6] := by
    have hu : (!![(2 : ℂ), 0; 3, 6] : Mat2C) * !![(1 / 2 : ℂ), 0; -1 / 4, 1 / 6] = 1 ∧
        !![(1 / 2 : ℂ), 0; -1 / 4, 1 / 6] * (!![(2 : ℂ), 0; 3, 6] : Mat2C) = 1 := by
      constructor <;>
        (ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    let u : Mat2Cˣ := ⟨!![(2 : ℂ), 0; 3, 6], !![(1 / 2 : ℂ), 0; -1 / 4, 1 / 6], hu.1, hu.2⟩
    have hinv : Ring.inverse (u : Mat2C) = (u⁻¹ : Mat2Cˣ) := Ring.inverse_unit u
    simpa [u, hJT_val] using hinv
  have hd1_inv : Ring.inverse (deriv W_nc 0) = !![(1 : ℂ), -1 / 2; 0, 1 / 2] := by
    have hu : (!![(1 : ℂ), 1; 0, 2] : Mat2C) * !![(1 : ℂ), -1 / 2; 0, 1 / 2] = 1 ∧
        !![(1 : ℂ), -1 / 2; 0, 1 / 2] * (!![(1 : ℂ), 1; 0, 2] : Mat2C) = 1 := by
      constructor <;>
        (ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    let u : Mat2Cˣ := ⟨!![(1 : ℂ), 1; 0, 2], !![(1 : ℂ), -1 / 2; 0, 1 / 2], hu.1, hu.2⟩
    have hinv : Ring.inverse (u : Mat2C) = (u⁻¹ : Mat2Cˣ) := Ring.inverse_unit u
    simpa [u, W_nc_deriv_0] using hinv
  have hS0 : curveSchwarzianNC W_nc 0 = !![(-6 : ℂ), 3; 0, 3] := by
    rw [curveSchwarzianNC_eq_jet W_nc_contDiff.contDiffAt W_nc_deriv_0_unit]
    unfold NoncommDiffJet3.schwarzianNC
    rw [show (curveJet3 W_nc 0).d2 = !![(2 : ℂ), 2; 0, 0] from W_nc_deriv2_0,
      show (curveJet3 W_nc 0).d3 = !![(0 : ℂ), 6; 0, 6] from W_nc_deriv3_0,
      show (curveJet3 W_nc 0).d1 = deriv W_nc 0 from rfl, hd1_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, pow_two, Rat.smul_def]
  have hsim : curveSchwarzianNC (fun s => siegelAction M_nd (W_nc s)) 0 =
      Ring.inverse (M_nd.autJTilde (W_nc 0)) * curveSchwarzianNC W_nc 0 *
        M_nd.autJTilde (W_nc 0) :=
    curveSchwarzianNC_siegelAction M_nd W_nc_contDiff.contDiffAt hJ_unit W_nc_deriv_0_unit
  have hsim_10 : (curveSchwarzianNC (fun s => siegelAction M_nd (W_nc s)) 0) 1 0 = (9 / 4 : ℂ) := by
    rw [hsim, hJT_inv, hS0, hJT_val]
    norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, hsim, ?_, ?_, ?_⟩
  · intro h
    have h01 := congrArg (fun X : Mat2C => X 0 1) h
    rw [hJT_val, hJ_val] at h01
    norm_num at h01
  · intro h
    have h10 := congrArg (fun X : Mat2C => X 1 0) h
    rw [hsim_10, hJ_inv, hJ_val, hS0] at h10
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h10
  · intro h
    have h10 := congrArg (fun X : Mat2C => X 1 0) h
    rw [hsim_10, hJ_inv, hJ_val, hS0] at h10
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h10
  · intro h
    have h10 := congrArg (fun X : Mat2C => X 1 0) h
    rw [hsim_10, hS0] at h10
    norm_num at h10

/-! ## 2. Source Virasoro Cocycle, Relative Cancellation & Bipolar Specialization -/

theorem m3_source_virasoro_and_bipolar :
    let Γ₁ : Mat2C := !![(1 : ℂ), 2; 0, 3]
    let dΓ₁ : Mat2C := !![(0 : ℂ), 1; 1, 0]
    let Γ₂ : Mat2C := !![(2 : ℂ), 0; 1, 1]
    let dΓ₂ : Mat2C := !![(1 : ℂ), 1; 0, 2]
    let σ' : ℂ := 2
    let γ_σ : ℂ := 3
    let dγ_σ : ℂ := 5
    let σ'' := γ_σ * σ'
    (Γ₁ * dΓ₁ ≠ dΓ₁ * Γ₁) ∧
    (schwarzian2 (algebraMap ℂ Mat2C γ_σ + σ' • Γ₁)
        (algebraMap ℂ Mat2C dγ_σ + σ'' • Γ₁ + (σ' * σ') • dΓ₁) =
      (σ' * σ') • schwarzian2 Γ₁ dΓ₁ +
        algebraMap ℂ Mat2C (scalarSchwarzian2 γ_σ dγ_σ)) ∧
    (schwarzian2 (algebraMap ℂ Mat2C γ_σ + σ' • Γ₁)
        (algebraMap ℂ Mat2C dγ_σ + σ'' • Γ₁ + (σ' * σ') • dΓ₁) -
      schwarzian2 (algebraMap ℂ Mat2C γ_σ + σ' • Γ₂)
        (algebraMap ℂ Mat2C dγ_σ + σ'' • Γ₂ + (σ' * σ') • dΓ₂) =
      (σ' * σ') • (schwarzian2 Γ₁ dΓ₁ - schwarzian2 Γ₂ dΓ₂)) ∧
    (scalarSchwarzian2 (3 : ℂ) 5 = 1 ∧ (1 : ℂ) ≠ 0) ∧
    (-(24 / 12 : ℂ) • NoncommDiffJet3.schwarzianNC (bipolarLogJet (1 / 2 : ℂ)) =
      bipolarProjectiveConnection 24 (1 / 2 : ℂ)) := by
  intro Γ₁ dΓ₁ Γ₂ dΓ₂ σ' γ_σ dγ_σ σ''
  have hp : (1 / 2 : ℂ) ∈ InfoGeometry.Analysis.BipolarCrossRatioLog.punctured01 := by
    constructor <;> norm_num
  refine ⟨?_, schwarzian2_source_virasoro σ' γ_σ dγ_σ Γ₁ dΓ₁,
    schwarzian2_relative_source_covariant σ' γ_σ dγ_σ Γ₁ dΓ₁ Γ₂ dΓ₂,
    ⟨by norm_num [scalarSchwarzian2], by norm_num⟩,
    bipolarProjectiveConnection_eq_noncommDiffJet3 24 hp⟩
  intro h
  have h00 := congrArg (fun X : Mat2C => X 0 0) h
  norm_num [Γ₁, dΓ₁, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ## 3. Witt/Virasoro `sl₂` Bridge & Schwinger Central Extension -/

@[ext]
private structure CentralScalar : Type where
  val : ℂ

private instance : Add CentralScalar where
  add x y := ⟨x.val + y.val⟩

private instance : Zero CentralScalar where
  zero := ⟨0⟩

private instance : Neg CentralScalar where
  neg x := ⟨-x.val⟩

private instance : AddCommGroup CentralScalar where
  add_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  zero_add x := by ext; exact zero_add x.val
  add_zero x := by ext; exact add_zero x.val
  neg_add_cancel x := by ext; exact neg_add_cancel x.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm x y := by ext; exact add_comm x.val y.val

private instance : Module ℂ CentralScalar where
  smul c x := ⟨c * x.val⟩
  one_smul x := by ext; exact one_mul x.val
  mul_smul c d x := by ext; exact mul_assoc c d x.val
  smul_zero c := by ext; exact mul_zero c
  smul_add c x y := by ext; exact mul_add c x.val y.val
  add_smul c d x := by ext; exact add_mul c d x.val
  zero_smul x := by ext; exact zero_mul x.val

private instance : LieRing CentralScalar where
  bracket _ _ := 0
  add_lie _ _ _ := by ext; change (0 : ℂ) = 0 + 0; ring
  lie_add _ _ _ := by ext; change (0 : ℂ) = 0 + 0; ring
  lie_self _ := rfl
  leibniz_lie _ _ _ := by ext; change (0 : ℂ) = 0 + 0; ring

private instance : LieAlgebra ℂ CentralScalar where
  lie_smul c _ _ := by ext; change (0 : ℂ) = c * 0; ring

private instance : IsLieAbelian CentralScalar := ⟨fun _ _ => rfl⟩

private def mat2SchattenLinearData : SchattenLinearData ℂ Mat2C CentralScalar where
  P := !![(1 : ℂ), 0; 0, 0]
  idem := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  I1 := ⊤
  I2 := ⊤
  I1_mul_left := fun _ {_} _ => AddSubgroup.mem_top _
  I1_mul_right := fun {_} _ _ => AddSubgroup.mem_top _
  I2_mul_left := fun _ {_} _ => AddSubgroup.mem_top _
  I2_mul_right := fun {_} _ _ => AddSubgroup.mem_top _
  I2_mul_I2 := fun {_ _} _ _ => AddSubgroup.mem_top _
  τₗ :=
    { toFun := fun M => ⟨Matrix.traceLinearMap (Fin 2) ℂ ℂ M⟩
      map_add' := fun M N => by ext; exact (Matrix.traceLinearMap (Fin 2) ℂ ℂ).map_add M N
      map_smul' := fun c M => by ext; exact (Matrix.traceLinearMap (Fin 2) ℂ ℂ).map_smul c M }
  τ_comm_I1 a k _ := by ext; exact Matrix.trace_mul_comm a k

theorem m3_witt_virasoro_and_schwinger_bridge :
    (∀ m ∈ ({-1, 0, 1} : Set ℤ), ∀ n ∈ ({-1, 0, 1} : Set ℤ),
      virasoroCocycle ℂ (lgen ℂ m) (lgen ℂ n) = 0) ∧
    (virasoroCocycle ℂ (lgen ℂ 2) (lgen ℂ (-2)) = (1 / 2 : ℂ) ∧
      virasoroCocycle ℂ (lgen ℂ 2) (lgen ℂ (-2)) ≠ 0) ∧
    (∀ (c : ℂ) (v : ProjectiveVectorField) (s : ℂ), (c / 12) * v.third s = 0) ∧
    (∀ (c : ℝ) (M : SymplecticBlock2 Mat2C) (W₀ : Mat2C) (t : ℝ),
      IsUnit (M.autJ (t • (1 : Mat2C) + W₀)) →
        curveSchwarzianNC (fun s : ℝ => siegelAction M (s • (1 : Mat2C) + W₀)) t = 0 ∧
          ncProjectiveConnection c (fun s : ℝ => siegelAction M (s • (1 : Mat2C) + W₀)) t = 0) ∧
    VirasoroProject.LieAlgebra.IsCentralExtension
      (VirasoroProject.LieTwoCocycle.CentralExtension.emb
        (schwingerLieTwoCocycle mat2SchattenLinearData))
      (VirasoroProject.LieTwoCocycle.CentralExtension.proj
        (schwingerLieTwoCocycle mat2SchattenLinearData)) := by
  have hbridge := virasoro_sl2_projective_bridge ℂ (B := Mat2C)
  exact ⟨fun _ hm _ hn => witt_virasoroCocycle_sl2_zero ℂ hm hn,
    witt_virasoroCocycle_two_neg_two ℂ,
    hbridge.2.2.1,
    hbridge.2.2.2,
    schwinger_virasoro_central_extension mat2SchattenLinearData⟩

/-! ## 4. Kernel Axiom Audit -/

#print axioms m3_curve_jet_and_siegel_similarity
#print axioms m3_moebius_orbit_and_projective_comp
#print axioms m3_nondiagonal_moebius_autJTilde_vs_autJ_separation
#print axioms m3_source_virasoro_and_bipolar
#print axioms m3_witt_virasoro_and_schwinger_bridge

#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.curveSchwarzianNC_eq_jet
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.curveLeftSchwarzianNC_eq_jet
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.curveSchwarzianNC_siegelAction
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.leftSchwarzianNC_siegelAction
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.schwarzian2_source_virasoro
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.schwarzian2_relative_source_covariant
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.curveSchwarzianNC_moebius_orbit_eq_zero
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.trace_curveSchwarzianNC_siegelAction
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.ncProjectiveConnection_comp
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.bipolarProjectiveConnection_eq_noncommDiffJet3
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.witt_virasoroCocycle_sl2_zero
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.witt_virasoroCocycle_two_neg_two
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.virasoro_sl2_projective_bridge
#print axioms InfoGeometry.ModularForms.OperatorSiegelExtensions.schwinger_virasoro_central_extension

run_cmd do
  let prefixes : Array Lean.Name := #[
    `OperatorSchwarzianVirasoroAcceptanceTest,
    `InfoGeometry.ModularForms.OperatorSiegelExtensions]
  let env ← Lean.getEnv
  let names := env.constants.fold (init := #[]) fun acc name info =>
    if name.isInternal || name.hasMacroScopes || !prefixes.any (·.isPrefixOf name) then acc
    else match info with
      | .thmInfo _ => acc.push name
      | _ => acc
  if names.size < 40 then
    throwError "Expected at least 40 named theorems in M3 and acceptance test, found {names.size}"
  for name in names do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  Lean.logInfo m!"OperatorSchwarzianVirasoroAcceptanceTest axiom audit passed for {names.size} named theorems."

end OperatorSchwarzianVirasoroAcceptanceTest
