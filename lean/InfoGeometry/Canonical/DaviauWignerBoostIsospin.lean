/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Canonical.RelativisticFMDCl13Rotors
import InfoGeometry.Canonical.RelativisticFMD5Graded

set_option autoImplicit false

/-!
# Daviau `Cl⁺(1,3)` Covariant Projectors, Wigner Boost Obstruction, and `16D` Isospin Fiber

This module locks down the spin–isospin representation repairs from the Relativistic FMD audit
inside Daviau's real `8 × 8` Dirac algebra (`Mat8R`) and its `16 × 16` proton–neutron extension:

1. **Slashed Momentum & Covariant Positive-Energy Projector `Λ₊(p) = (p̸ + m) / (2m)`:**
   * `p̸² = η(p,p) I₈`, `Γ⁰ p̸ + p̸ Γ⁰ = 2 p₀ I₈`, Krein self-adjointness, and commutation with
     Daviau's internal quaternion algebra `quatPR j`.
   * Exact idempotency `Λ₊(p)² = Λ₊(p)` on `H_m⁺` and Lorentz intertwining
     `L Λ₊(p) L⁻¹ = Λ₊(Λ p)` (both abstractly and instantiated along `boostRotor`).
2. **Canonical Wigner Boost `L(p)` & Thomas–Wigner Non-Commutativity:**
   * Exact algebraic proof of `L̃(p) L(p) = 1`, `L(p) L̃(p) = 1`, Krein isometry `L(p)ᵀ Γ⁰ L(p) = Γ⁰`,
     and rest-to-momentum transport `L(p) Γ⁰ L̃(p) = m⁻¹ p̸`.
   * Exact proof that perpendicular boosts do not commute (`[boostRotor 0 ζ₁, boostRotor 1 ζ₂]`
     is a nonzero multiple of `spinBiv 2`), showing why `e^{ip·z} L(p) ξ₀` picks up momentum-
     dependent Wigner rotations unless promoted to `e^{ip·z} (p̸ + m) Ξ`.
3. **16D Daviau–Isospin Fiber (`Mat16R = M₂(Mat8R)`):**
   * Realizes the proton–neutron isospin `su(2)` algebra `(τ₁, τ₂, τ₃)` over Daviau's real
     pseudoscalar/quaternionic center `quatPR 2`, and proves that every spacetime Lorentz/chiral
     operator lifts diagonally and commutes identically with all three isospin generators.
-/

noncomputable section

namespace InfoGeometry.Canonical.DaviauWignerBoostIsospin

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.DaviauRealDirac8x8
open InfoGeometry.Canonical.RelativisticFMDCl13Rotors
open InfoGeometry.Canonical.RelativisticFMD5Graded

/-! ## 1. Slashed Momentum `p̸` and Covariant Projector `(p̸ + m) / (2m)` -/

/-- Slashed Minkowski 4-momentum `p̸ = p₀ Γ⁰ + p₁ Γ¹ + p₂ Γ² + p₃ Γ³` in Daviau's `Mat8R`. -/
def slashedP (p : Fin 4 → ℝ) : Mat8R :=
  p 0 • gammaR 0 + p 1 • gammaR 1 + p 2 • gammaR 2 + p 3 • gammaR 3

private lemma gammaR_sq_eq (μ : Fin 4) :
    gammaR μ * gammaR μ = minkowskiMetricR μ • (1 : Mat8R) := by
  have h := gammaR_anticomm μ μ
  simp only [↓reduceIte] at h
  have h2 : (2 : ℝ) • (gammaR μ * gammaR μ) = (2 : ℝ) • (minkowskiMetricR μ • (1 : Mat8R)) := by
    rw [two_smul, h, mul_smul, smul_smul]
  calc
    gammaR μ * gammaR μ
        = (2⁻¹ : ℝ) • ((2 : ℝ) • (gammaR μ * gammaR μ)) := by rw [smul_smul]; norm_num
    _ = (2⁻¹ : ℝ) • ((2 : ℝ) • (minkowskiMetricR μ • (1 : Mat8R))) := by rw [h2]
    _ = minkowskiMetricR μ • (1 : Mat8R) := by rw [smul_smul]; norm_num

private lemma gammaR_anticomm_pair {μ ν : Fin 4} (hne : μ ≠ ν) :
    gammaR ν * gammaR μ = -(gammaR μ * gammaR ν) := by
  have h := gammaR_anticomm μ ν
  simp only [hne, ↓reduceIte, zero_smul] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma gammaR_metric_vals :
    minkowskiMetricR 0 = 1 ∧ minkowskiMetricR 1 = -1 ∧
      minkowskiMetricR 2 = -1 ∧ minkowskiMetricR 3 = -1 := by
  simp [minkowskiMetricR, minkowskiMetricZ]

/-- Exact Clifford contraction `p̸ * p̸ = η(p, p) I₈`. -/
theorem slashedP_mul_self (p : Fin 4 → ℝ) :
    slashedP p * slashedP p = minkEta p p • (1 : Mat8R) := by
  rcases gammaR_metric_vals with ⟨hm0, hm1, hm2, hm3⟩
  have h00 : gammaR 0 * gammaR 0 = (1 : Mat8R) := by
    rw [gammaR_sq_eq 0, hm0, one_smul]
  have h11 : gammaR 1 * gammaR 1 = -(1 : Mat8R) := by
    rw [gammaR_sq_eq 1, hm1, neg_one_smul]
  have h22 : gammaR 2 * gammaR 2 = -(1 : Mat8R) := by
    rw [gammaR_sq_eq 2, hm2, neg_one_smul]
  have h33 : gammaR 3 * gammaR 3 = -(1 : Mat8R) := by
    rw [gammaR_sq_eq 3, hm3, neg_one_smul]
  have h10 : gammaR 1 * gammaR 0 = -(gammaR 0 * gammaR 1) :=
    gammaR_anticomm_pair (by decide : (0 : Fin 4) ≠ 1)
  have h20 : gammaR 2 * gammaR 0 = -(gammaR 0 * gammaR 2) :=
    gammaR_anticomm_pair (by decide : (0 : Fin 4) ≠ 2)
  have h30 : gammaR 3 * gammaR 0 = -(gammaR 0 * gammaR 3) :=
    gammaR_anticomm_pair (by decide : (0 : Fin 4) ≠ 3)
  have h21 : gammaR 2 * gammaR 1 = -(gammaR 1 * gammaR 2) :=
    gammaR_anticomm_pair (by decide : (1 : Fin 4) ≠ 2)
  have h31 : gammaR 3 * gammaR 1 = -(gammaR 1 * gammaR 3) :=
    gammaR_anticomm_pair (by decide : (1 : Fin 4) ≠ 3)
  have h32 : gammaR 3 * gammaR 2 = -(gammaR 2 * gammaR 3) :=
    gammaR_anticomm_pair (by decide : (2 : Fin 4) ≠ 3)
  dsimp [slashedP, minkEta]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  simp only [smul_neg]
  module

/-- Anticommutation relation `{Γ⁰, p̸} = 2 p₀ I₈`. -/
theorem gamma0_anticomm_slashedP (p : Fin 4 → ℝ) :
    gammaR 0 * slashedP p + slashedP p * gammaR 0 = (2 * p 0) • (1 : Mat8R) := by
  have hm0 : minkowskiMetricR 0 = 1 := gammaR_metric_vals.1
  have h00 : gammaR 0 * gammaR 0 = (1 : Mat8R) := by
    rw [gammaR_sq_eq 0, hm0, one_smul]
  have h10 : gammaR 1 * gammaR 0 = -(gammaR 0 * gammaR 1) :=
    gammaR_anticomm_pair (by decide : (0 : Fin 4) ≠ 1)
  have h20 : gammaR 2 * gammaR 0 = -(gammaR 0 * gammaR 2) :=
    gammaR_anticomm_pair (by decide : (0 : Fin 4) ≠ 2)
  have h30 : gammaR 3 * gammaR 0 = -(gammaR 0 * gammaR 3) :=
    gammaR_anticomm_pair (by decide : (0 : Fin 4) ≠ 3)
  dsimp [slashedP]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [h00, h10, h20, h30]
  simp only [smul_neg]
  module

theorem slashedP_krein_adjoint (p : Fin 4 → ℝ) :
    (slashedP p)ᵀ * gammaR 0 = gammaR 0 * slashedP p := by
  dsimp [slashedP]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, gammaR_krein_adjoint]

theorem slashedP_comm_quatPR (p : Fin 4 → ℝ) (j : Fin 3) :
    slashedP p * quatPR j = quatPR j * slashedP p := by
  dsimp [slashedP]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, gammaR_comm_quatPR]

/-- Covariant on-shell positive-energy projector `Λ₊(p) = (p̸ + m) / (2 m)`. -/
def covDiracProj (p : Fin 4 → ℝ) (m : ℝ) : Mat8R :=
  (2 * m)⁻¹ • (slashedP p + m • (1 : Mat8R))

theorem covDiracProj_idem {p : Fin 4 → ℝ} {m : ℝ} (hm : m ≠ 0)
    (hp : minkEta p p = m ^ 2) :
    covDiracProj p m * covDiracProj p m = covDiracProj p m := by
  dsimp [covDiracProj]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hsq : (slashedP p + m • (1 : Mat8R)) * (slashedP p + m • (1 : Mat8R)) =
      (2 * m) • (slashedP p + m • (1 : Mat8R)) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      slashedP_mul_self p, hp]
    module
  rw [hsq, smul_smul]
  have hden : (2 * m)⁻¹ * (2 * m)⁻¹ * (2 * m) = (2 * m)⁻¹ := by
    field_simp [hm]
  rw [hden]

theorem covDiracProj_krein_selfAdjoint (p : Fin 4 → ℝ) (m : ℝ) :
    (covDiracProj p m)ᵀ * gammaR 0 = gammaR 0 * covDiracProj p m := by
  dsimp [covDiracProj]
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one,
    smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    slashedP_krein_adjoint]

theorem covDiracProj_comm_quatPR (p : Fin 4 → ℝ) (m : ℝ) (j : Fin 3) :
    covDiracProj p m * quatPR j = quatPR j * covDiracProj p m := by
  dsimp [covDiracProj]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    slashedP_comm_quatPR]

/-- Exact Lorentz intertwining of the covariant positive-energy projector `Λ₊(p)`. -/
theorem covDiracProj_lorentz_intertwine (L Linv : Mat8R)
    (p p' : Fin 4 → ℝ) (m : ℝ)
    (hLinv : L * Linv = 1) (hconj : L * slashedP p * Linv = slashedP p') :
    L * covDiracProj p m * Linv = covDiracProj p' m := by
  dsimp [covDiracProj]
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hconj, mul_smul_comm,
    Matrix.mul_one, smul_mul_assoc, hLinv]

/-- Concrete boost-rotor instantiation mapping the rest-frame projector `Λ₊(m e₀)` to
the boosted momentum `p = (m cosh ζ, m sinh ζ e_{i+1})`. -/
theorem covDiracProj_boostRotor_rest (i : Fin 3) (m ζ : ℝ) :
    boostRotor i ζ * covDiracProj ![m, 0, 0, 0] m * boostRotor i (-ζ) =
      covDiracProj (fun μ => if μ = 0 then m * Real.cosh ζ
        else if μ = i.succ then m * Real.sinh ζ else 0) m := by
  refine covDiracProj_lorentz_intertwine (boostRotor i ζ) (boostRotor i (-ζ)) _ _ m
    (boostRotor_mul_neg i ζ) ?_
  have hrest : slashedP ![m, 0, 0, 0] = m • gammaR 0 := by
    dsimp [slashedP]
    simp
  have hdst : slashedP (fun μ => if μ = 0 then m * Real.cosh ζ
      else if μ = i.succ then m * Real.sinh ζ else 0) =
      (m * Real.cosh ζ) • gammaR 0 + (m * Real.sinh ζ) • gammaR i.succ := by
    dsimp [slashedP]
    fin_cases i <;> simp
  rw [hrest, hdst, mul_smul_comm, smul_mul_assoc, boostRotor_conj_gamma0 i ζ, smul_add,
    smul_smul, smul_smul]

/-! ## 2. Canonical Boost Rotor `L(p)` & Exact Thomas–Wigner Non-Commutativity -/

/-- Canonical momentum-space boost rotor `L(p) = (p̸ Γ⁰ + m) / √(2m(p₀ + m))` lifting `m e₀` to `p`. -/
def canonicalBoostL (p : Fin 4 → ℝ) (m : ℝ) : Mat8R :=
  (Real.sqrt (2 * m * (p 0 + m)))⁻¹ • (slashedP p * gammaR 0 + m • (1 : Mat8R))

/-- Clifford reverse `L̃(p) = (Γ⁰ p̸ + m) / √(2m(p₀ + m))`. -/
def canonicalBoostLRev (p : Fin 4 → ℝ) (m : ℝ) : Mat8R :=
  (Real.sqrt (2 * m * (p 0 + m)))⁻¹ • (gammaR 0 * slashedP p + m • (1 : Mat8R))

private lemma boostDenom_pos {p : Fin 4 → ℝ} {m : ℝ} (hm : 0 < m) (hp0 : 0 < p 0) :
    0 < 2 * m * (p 0 + m) := by
  nlinarith [add_pos hp0 hm]

theorem canonicalBoostLRev_mul_self {p : Fin 4 → ℝ} {m : ℝ}
    (hm : 0 < m) (hp0 : 0 < p 0) (hp : minkEta p p = m ^ 2) :
    canonicalBoostLRev p m * canonicalBoostL p m = 1 := by
  have hm0 : minkowskiMetricR 0 = 1 := gammaR_metric_vals.1
  have h00 : gammaR 0 * gammaR 0 = (1 : Mat8R) := by
    rw [gammaR_sq_eq 0, hm0, one_smul]
  have hanti := gamma0_anticomm_slashedP p
  have hprod : (gammaR 0 * slashedP p + m • (1 : Mat8R)) *
      (slashedP p * gammaR 0 + m • (1 : Mat8R)) =
      (2 * m * (p 0 + m)) • (1 : Mat8R) := by
    calc
      (gammaR 0 * slashedP p + m • (1 : Mat8R)) *
          (slashedP p * gammaR 0 + m • (1 : Mat8R))
          = gammaR 0 * (slashedP p * slashedP p) * gammaR 0 +
              m • (gammaR 0 * slashedP p + slashedP p * gammaR 0) +
              (m * m) • (1 : Mat8R) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
              Matrix.mul_one, Matrix.mul_assoc]
            module
      _ = gammaR 0 * (m ^ 2 • (1 : Mat8R)) * gammaR 0 +
            m • ((2 * p 0) • (1 : Mat8R)) + (m * m) • (1 : Mat8R) := by
          rw [slashedP_mul_self p, hp, hanti]
      _ = (2 * m * (p 0 + m)) • (1 : Mat8R) := by
          rw [mul_smul_comm, smul_mul_assoc, Matrix.mul_one, h00, smul_smul]
          module
  have hdenPos := boostDenom_pos hm hp0
  have hdenSq : Real.sqrt (2 * m * (p 0 + m)) * Real.sqrt (2 * m * (p 0 + m)) =
      2 * m * (p 0 + m) := Real.mul_self_sqrt (le_of_lt hdenPos)
  dsimp [canonicalBoostLRev, canonicalBoostL]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hprod, smul_smul]
  have hcoeff : (Real.sqrt (2 * m * (p 0 + m)))⁻¹ * (Real.sqrt (2 * m * (p 0 + m)))⁻¹ *
      (2 * m * (p 0 + m)) = 1 := by
    set s := Real.sqrt (2 * m * (p 0 + m))
    have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdenPos)
    have hss : 2 * m * (p 0 + m) = s * s := hdenSq.symm
    rw [hss]
    calc
      s⁻¹ * s⁻¹ * (s * s) = (s⁻¹ * s) * (s⁻¹ * s) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hsne, one_mul]
  rw [hcoeff, one_smul]

theorem canonicalBoostL_mul_rev {p : Fin 4 → ℝ} {m : ℝ}
    (hm : 0 < m) (hp0 : 0 < p 0) (hp : minkEta p p = m ^ 2) :
    canonicalBoostL p m * canonicalBoostLRev p m = 1 := by
  have hm0 : minkowskiMetricR 0 = 1 := gammaR_metric_vals.1
  have h00 : gammaR 0 * gammaR 0 = (1 : Mat8R) := by
    rw [gammaR_sq_eq 0, hm0, one_smul]
  have hanti := gamma0_anticomm_slashedP p
  have hprod : (slashedP p * gammaR 0 + m • (1 : Mat8R)) *
      (gammaR 0 * slashedP p + m • (1 : Mat8R)) =
      (2 * m * (p 0 + m)) • (1 : Mat8R) := by
    calc
      (slashedP p * gammaR 0 + m • (1 : Mat8R)) *
          (gammaR 0 * slashedP p + m • (1 : Mat8R))
          = slashedP p * (gammaR 0 * gammaR 0) * slashedP p +
              m • (slashedP p * gammaR 0 + gammaR 0 * slashedP p) +
              (m * m) • (1 : Mat8R) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
              Matrix.mul_one, Matrix.mul_assoc]
            module
      _ = slashedP p * slashedP p + m • ((2 * p 0) • (1 : Mat8R)) +
            (m * m) • (1 : Mat8R) := by
          rw [h00, Matrix.mul_one, add_comm (slashedP p * gammaR 0), hanti]
      _ = (2 * m * (p 0 + m)) • (1 : Mat8R) := by
          rw [slashedP_mul_self p, hp, smul_smul]
          module
  have hdenPos := boostDenom_pos hm hp0
  have hdenSq : Real.sqrt (2 * m * (p 0 + m)) * Real.sqrt (2 * m * (p 0 + m)) =
      2 * m * (p 0 + m) := Real.mul_self_sqrt (le_of_lt hdenPos)
  dsimp [canonicalBoostL, canonicalBoostLRev]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hprod, smul_smul]
  have hcoeff : (Real.sqrt (2 * m * (p 0 + m)))⁻¹ * (Real.sqrt (2 * m * (p 0 + m)))⁻¹ *
      (2 * m * (p 0 + m)) = 1 := by
    set s := Real.sqrt (2 * m * (p 0 + m))
    have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdenPos)
    have hss : 2 * m * (p 0 + m) = s * s := hdenSq.symm
    rw [hss]
    calc
      s⁻¹ * s⁻¹ * (s * s) = (s⁻¹ * s) * (s⁻¹ * s) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hsne, one_mul]
  rw [hcoeff, one_smul]

/-- Exact momentum-transport identity `L(p) Γ⁰ L̃(p) = m⁻¹ p̸`. -/
theorem canonicalBoostL_transport_gamma0 {p : Fin 4 → ℝ} {m : ℝ}
    (hm : 0 < m) (hp0 : 0 < p 0) (hp : minkEta p p = m ^ 2) :
    canonicalBoostL p m * gammaR 0 * canonicalBoostLRev p m = m⁻¹ • slashedP p := by
  have hm0 : minkowskiMetricR 0 = 1 := gammaR_metric_vals.1
  have h00 : gammaR 0 * gammaR 0 = (1 : Mat8R) := by
    rw [gammaR_sq_eq 0, hm0, one_smul]
  have hanti := gamma0_anticomm_slashedP p
  have hSG : slashedP p * (gammaR 0 * slashedP p) =
      (2 * p 0) • slashedP p - m ^ 2 • gammaR 0 := by
    have hGS : gammaR 0 * slashedP p = (2 * p 0) • (1 : Mat8R) - slashedP p * gammaR 0 :=
      eq_sub_of_add_eq hanti
    rw [hGS, mul_sub, mul_smul_comm, Matrix.mul_one, ← Matrix.mul_assoc,
      slashedP_mul_self p, hp, smul_mul_assoc, Matrix.one_mul]
  have hprod : (slashedP p * gammaR 0 + m • (1 : Mat8R)) * gammaR 0 *
      (gammaR 0 * slashedP p + m • (1 : Mat8R)) =
      (2 * (p 0 + m)) • slashedP p := by
    have hleft : (slashedP p * gammaR 0 + m • (1 : Mat8R)) * gammaR 0 =
        slashedP p + m • gammaR 0 := by
      rw [add_mul, Matrix.mul_assoc, h00, Matrix.mul_one, smul_mul_assoc, Matrix.one_mul]
    rw [hleft, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_one, smul_smul]
    rw [← Matrix.mul_assoc (gammaR 0) (gammaR 0) (slashedP p), h00, Matrix.one_mul, hSG]
    module
  have hdenPos := boostDenom_pos hm hp0
  have hdenSq : Real.sqrt (2 * m * (p 0 + m)) * Real.sqrt (2 * m * (p 0 + m)) =
      2 * m * (p 0 + m) := Real.mul_self_sqrt (le_of_lt hdenPos)
  dsimp [canonicalBoostL, canonicalBoostLRev]
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hprod, smul_smul]
  have hcoeff : (Real.sqrt (2 * m * (p 0 + m)))⁻¹ * (Real.sqrt (2 * m * (p 0 + m)))⁻¹ *
      (2 * (p 0 + m)) = m⁻¹ := by
    set s := Real.sqrt (2 * m * (p 0 + m))
    have hpm : p 0 + m ≠ 0 := ne_of_gt (add_pos hp0 hm)
    have hmne : m ≠ 0 := ne_of_gt hm
    have hss : s * s = 2 * m * (p 0 + m) := hdenSq
    calc
      s⁻¹ * s⁻¹ * (2 * (p 0 + m))
          = (s * s)⁻¹ * (2 * (p 0 + m)) := by rw [mul_inv]
      _ = (2 * m * (p 0 + m))⁻¹ * (2 * (p 0 + m)) := by rw [hss]
      _ = m⁻¹ := by field_simp [hmne, hpm]
  rw [hcoeff]

theorem canonicalBoostL_transpose (p : Fin 4 → ℝ) (m : ℝ) :
    (canonicalBoostL p m)ᵀ = canonicalBoostL p m := by
  have hm0 : minkowskiMetricR 0 = 1 := gammaR_metric_vals.1
  have h00 : gammaR 0 * gammaR 0 = (1 : Mat8R) := by
    rw [gammaR_sq_eq 0, hm0, one_smul]
  have h0T : (gammaR 0)ᵀ = gammaR 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gammaR, gammaZ, gamma0Z, castZ8]
  have hPT : (slashedP p * gammaR 0)ᵀ = slashedP p * gammaR 0 := by
    rw [Matrix.transpose_mul, h0T]
    have hmul := congrArg (fun M : Mat8R => gammaR 0 * M * gammaR 0) (slashedP_krein_adjoint p)
    calc
      gammaR 0 * (slashedP p)ᵀ
          = gammaR 0 * ((slashedP p)ᵀ * gammaR 0) * gammaR 0 := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, h00, Matrix.mul_one]
      _ = gammaR 0 * (gammaR 0 * slashedP p) * gammaR 0 := hmul
      _ = slashedP p * gammaR 0 := by
            rw [← Matrix.mul_assoc, h00, Matrix.one_mul]
  dsimp [canonicalBoostL]
  simp only [Matrix.transpose_smul, Matrix.transpose_add, hPT, Matrix.transpose_one]

theorem canonicalBoostL_krein_isometry {p : Fin 4 → ℝ} {m : ℝ}
    (hm : 0 < m) (hp0 : 0 < p 0) (hp : minkEta p p = m ^ 2) :
    (canonicalBoostL p m)ᵀ * gammaR 0 * canonicalBoostL p m = gammaR 0 := by
  have hm0 : minkowskiMetricR 0 = 1 := gammaR_metric_vals.1
  have h00 : gammaR 0 * gammaR 0 = (1 : Mat8R) := by
    rw [gammaR_sq_eq 0, hm0, one_smul]
  have hleft : canonicalBoostL p m * gammaR 0 = gammaR 0 * canonicalBoostLRev p m := by
    dsimp [canonicalBoostL, canonicalBoostLRev]
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [add_mul, mul_add, Matrix.mul_assoc, h00, Matrix.mul_one, smul_mul_assoc, Matrix.one_mul,
      ← Matrix.mul_assoc (gammaR 0) (gammaR 0) (slashedP p), h00, Matrix.one_mul, mul_smul_comm,
      Matrix.mul_one]
  rw [canonicalBoostL_transpose, hleft, Matrix.mul_assoc,
    canonicalBoostLRev_mul_self hm hp0 hp, Matrix.mul_one]

theorem canonicalBoostL_comm_quatPR (p : Fin 4 → ℝ) (m : ℝ) (j : Fin 3) :
    canonicalBoostL p m * quatPR j = quatPR j * canonicalBoostL p m := by
  dsimp [canonicalBoostL]
  have hcomm : (slashedP p * gammaR 0) * quatPR j = quatPR j * (slashedP p * gammaR 0) := by
    calc
      slashedP p * gammaR 0 * quatPR j
          = slashedP p * (gammaR 0 * quatPR j) := by rw [Matrix.mul_assoc]
      _ = slashedP p * (quatPR j * gammaR 0) := by rw [gammaR_comm_quatPR]
      _ = (slashedP p * quatPR j) * gammaR 0 := by rw [← Matrix.mul_assoc]
      _ = (quatPR j * slashedP p) * gammaR 0 := by rw [slashedP_comm_quatPR]
      _ = quatPR j * (slashedP p * gammaR 0) := by rw [Matrix.mul_assoc]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    hcomm]

/-- Exact non-Abelian Thomas–Wigner commutator of orthogonal boost rotors:
`[B₀(ζ₁), B₁(ζ₂)] = -2 sinh(ζ₁/2) sinh(ζ₂/2) spinBiv 2`. -/
theorem thomasWigner_boostRotor_comm (ζ₁ ζ₂ : ℝ) :
    boostRotor 0 ζ₁ * boostRotor 1 ζ₂ - boostRotor 1 ζ₂ * boostRotor 0 ζ₁ =
      (-2 * Real.sinh (ζ₁ / 2) * Real.sinh (ζ₂ / 2)) • spinBiv 2 := by
  dsimp [boostRotor]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
  have hcomm : (-2 * Real.sinh (ζ₁ / 2) * Real.sinh (ζ₂ / 2)) • spinBiv 2 =
      (Real.sinh (ζ₁ / 2) * Real.sinh (ζ₂ / 2)) •
        (boostBiv 0 * boostBiv 1 - boostBiv 1 * boostBiv 0) := by
    rw [boostBiv_comm_01, smul_smul]
    congr 1
    ring
  rw [hcomm, smul_sub]
  module

theorem thomasWigner_boostRotor_noncomm {ζ₁ ζ₂ : ℝ} (h₁ : ζ₁ ≠ 0) (h₂ : ζ₂ ≠ 0) :
    boostRotor 0 ζ₁ * boostRotor 1 ζ₂ ≠ boostRotor 1 ζ₂ * boostRotor 0 ζ₁ := by
  intro h
  have hzero := sub_eq_zero.mpr h
  rw [thomasWigner_boostRotor_comm] at hzero
  have hs1 : Real.sinh (ζ₁ / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero h₁ (by norm_num))
  have hs2 : Real.sinh (ζ₂ / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero h₂ (by norm_num))
  have hcne : (-2 * Real.sinh (ζ₁ / 2) * Real.sinh (ζ₂ / 2)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hs1) hs2
  have hspin : spinBiv 2 = 0 := (smul_eq_zero.mp hzero).resolve_left hcne
  have hsq : spinBiv 2 * spinBiv 2 = -(1 : Mat8R) := spinBiv_sq 2
  rw [hspin, Matrix.zero_mul] at hsq
  have h00 := congrArg (fun M : Mat8R => M 0 0) hsq
  norm_num at h00

/-! ## 3. 16D Daviau–Isospin Fiber (`Mat16R = M₂(Mat8R)`) -/

/-- `16 × 16` real proton–neutron isospin carrier `Mat8R ⊗_ℝ ℝ²` represented in blocks. -/
@[reducible] def Mat16R := Matrix (Fin 2) (Fin 2) Mat8R

/-- Diagonal embedding of Daviau `8 × 8` spacetime/chiral operators into `Mat16R`. -/
def lorentzLift16 (M : Mat8R) : Mat16R :=
  !![M, 0; 0, M]

/-- Isospin Pauli generators over Daviau's central pseudoscalar phase `quatPR 2` (`i ↦ P₃`). -/
def isoTau1 : Mat16R := !![0, (1 : Mat8R); (1 : Mat8R), 0]
def isoTau2 : Mat16R := !![0, -quatPR 2; quatPR 2, 0]
def isoTau3 : Mat16R := !![(1 : Mat8R), 0; 0, -(1 : Mat8R)]

theorem isoTau_su2_relations :
    isoTau1 * isoTau1 = 1 ∧
    isoTau2 * isoTau2 = 1 ∧
    isoTau3 * isoTau3 = 1 ∧
    isoTau1 * isoTau2 = lorentzLift16 (quatPR 2) * isoTau3 ∧
    isoTau1 * isoTau2 = -(isoTau2 * isoTau1) := by
  have hq : quatPR 2 * quatPR 2 = -(1 : Mat8R) := quatPR_sq 2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [isoTau1, Matrix.mul_apply]
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [isoTau2, Matrix.mul_apply, hq]
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [isoTau3, Matrix.mul_apply]
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
      simp [isoTau1, isoTau2, isoTau3, lorentzLift16, Matrix.mul_apply]
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
      simp [isoTau1, isoTau2, Matrix.mul_apply]

/-- Any `Mat8R` operator commuting with `quatPR 2` commutes identically with all three
isospin generators `isoTau1, isoTau2, isoTau3` inside `Mat16R`. -/
theorem lorentzLift16_comm_isoTau {M : Mat8R} (hM : M * quatPR 2 = quatPR 2 * M) :
    lorentzLift16 M * isoTau1 = isoTau1 * lorentzLift16 M ∧
    lorentzLift16 M * isoTau2 = isoTau2 * lorentzLift16 M ∧
    lorentzLift16 M * isoTau3 = isoTau3 * lorentzLift16 M := by
  refine ⟨?_, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [lorentzLift16, isoTau1, Matrix.mul_apply]
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [lorentzLift16, isoTau2, Matrix.mul_apply, hM]
  · refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [lorentzLift16, isoTau3, Matrix.mul_apply]

theorem boostRotor16_comm_isoTau (i : Fin 3) (ζ : ℝ) :
    lorentzLift16 (boostRotor i ζ) * isoTau1 = isoTau1 * lorentzLift16 (boostRotor i ζ) ∧
    lorentzLift16 (boostRotor i ζ) * isoTau2 = isoTau2 * lorentzLift16 (boostRotor i ζ) ∧
    lorentzLift16 (boostRotor i ζ) * isoTau3 = isoTau3 * lorentzLift16 (boostRotor i ζ) :=
  lorentzLift16_comm_isoTau (boostRotor_comm_quatPR i 2 ζ)

theorem spinRotor16_comm_isoTau (k : Fin 3) (θ : ℝ) :
    lorentzLift16 (spinRotor k θ) * isoTau1 = isoTau1 * lorentzLift16 (spinRotor k θ) ∧
    lorentzLift16 (spinRotor k θ) * isoTau2 = isoTau2 * lorentzLift16 (spinRotor k θ) ∧
    lorentzLift16 (spinRotor k θ) * isoTau3 = isoTau3 * lorentzLift16 (spinRotor k θ) :=
  lorentzLift16_comm_isoTau (spinRotor_comm_quatPR k 2 θ)

theorem covDiracProj16_comm_isoTau (p : Fin 4 → ℝ) (m : ℝ) :
    lorentzLift16 (covDiracProj p m) * isoTau1 = isoTau1 * lorentzLift16 (covDiracProj p m) ∧
    lorentzLift16 (covDiracProj p m) * isoTau2 = isoTau2 * lorentzLift16 (covDiracProj p m) ∧
    lorentzLift16 (covDiracProj p m) * isoTau3 = isoTau3 * lorentzLift16 (covDiracProj p m) :=
  lorentzLift16_comm_isoTau (covDiracProj_comm_quatPR p m 2)

private def dwMatA : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def dwMatB : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem dwMat_noncomm : dwMatA * dwMatB ≠ dwMatB * dwMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [dwMatA, dwMatB, Matrix.mul_apply] at h01

theorem dwMat8_noncomm :
    ∃ a b : Matrix (Fin 2) (Fin 2) Mat8R, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply] at h01

end InfoGeometry.Canonical.DaviauWignerBoostIsospin
