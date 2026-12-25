/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual-Number FAM-QRPA, Resolvent / Haydock Strength, & Real-Time Cayley TD-RHB

Formalizes the three finite-dimensional operator and algebraic structures behind:

1. **Dual-Number Finite-Amplitude Method (`DualNumberFAM`)**:
   - Exact nilpotent ring of dual numbers `Dual R` (`ε² = 0`), proving that evaluating
     NL3 scalar-meson nonlinearities `g₂ σ² - g₃ σ³` and `g₂ σ³ - g₃ σ⁴` on `⟨σ, δσ⟩`
     recovers the exact analytical derivatives `(2 g₂ σ - 3 g₃ σ²) δσ` and
     `(3 g₂ σ² - 4 g₃ σ³) δσ`, and linearizing the noncommutative Liouville commutator
     `[h + ε δh, R + ε δR]` at order `ε¹`.

2. **Resolvent Identity & Haydock Lorentzian Strength (`ResolventAndHaydock`)**:
   - First resolvent identity `Rz - Rw = Rw * ((w - z) * Rz)` over an associative ring,
     plus nonnegativity and single-pole resonance height `d₀² / η` of the smeared
     Lorentzian dipole strength function.

3. **Real-Time Cayley Time-Dependent RHB (`RealTimeCayleyTDRHB`)**:
   - Unitarity of the Cayley step operator `C = (1 - a) * inv` for skew-adjoint `a`
     (`a⋆ = -a`, `(1 + a) * inv = inv * (1 + a) = 1`), and exact preservation of
     idempotency (`R² = R`), Hermiticity (`R⋆ = R`), and Krein symmetry (`[R, J] = 0`)
     along `R ↦ C * R * C⋆`.

## Honest Scope Boundary
Complex contour quadrature error bounds, full self-consistent 3D Dirac spatial grids, and
Fourier-transformed TD-RHB continuum damping lie outside this finite algebraic module.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.DualFAMContourCayleyBridge

open scoped BigOperators

/-- First-order nilpotent dual number `re + ε * im` (`ε² = 0`). -/
structure Dual (R : Type*) where
  re : R
  im : R

/-- Concrete witness inhabiting `Dual ℝ`. -/
def witnessDual : Dual ℝ := ⟨1, 0⟩

section DualNumberFAM

variable {R : Type*} [CommRing R]

def dualAdd (x y : Dual R) : Dual R := ⟨x.re + y.re, x.im + y.im⟩
def dualSub (x y : Dual R) : Dual R := ⟨x.re - y.re, x.im - y.im⟩
def dualScale (c : R) (x : Dual R) : Dual R := ⟨c * x.re, c * x.im⟩
def dualMul (x y : Dual R) : Dual R := ⟨x.re * y.re, x.re * y.im + x.im * y.re⟩

def dualPow2 (x : Dual R) : Dual R := dualMul x x
def dualPow3 (x : Dual R) : Dual R := dualMul (dualPow2 x) x
def dualPow4 (x : Dual R) : Dual R := dualMul (dualPow3 x) x

/-- Exact nilpotency of the dual unit `ε = ⟨0, 1⟩`: `ε * ε = 0`. -/
theorem dual_eps_sq :
    dualMul (⟨0, 1⟩ : Dual R) ⟨0, 1⟩ = ⟨0, 0⟩ := by
  unfold dualMul
  simp

/-- **Exact Dual-Number NL3 Nonlinear Source Derivative:**
evaluating `g₂ σ² - g₃ σ³` on `⟨σ, δσ⟩` extracts `(2 g₂ σ - 3 g₃ σ²) * δσ` identically. -/
theorem dual_nl3_nonlinear_source (g2 g3 σ δσ : R) :
    (dualSub (dualScale g2 (dualPow2 ⟨σ, δσ⟩)) (dualScale g3 (dualPow3 ⟨σ, δσ⟩))).im =
      (2 * g2 * σ - 3 * g3 * σ ^ 2) * δσ := by
  unfold dualSub dualScale dualPow3 dualPow2 dualMul
  dsimp
  ring

/-- **Exact Dual-Number NL3 Energy Density Variation:**
evaluating `g₂ σ³ - g₃ σ⁴` on `⟨σ, δσ⟩` extracts `(3 g₂ σ² - 4 g₃ σ³) * δσ` identically. -/
theorem dual_nl3_energy_variation (g2 g3 σ δσ : R) :
    (dualSub (dualScale g2 (dualPow3 ⟨σ, δσ⟩)) (dualScale g3 (dualPow4 ⟨σ, δσ⟩))).im =
      (3 * g2 * σ ^ 2 - 4 * g3 * σ ^ 3) * δσ := by
  unfold dualSub dualScale dualPow4 dualPow3 dualPow2 dualMul
  dsimp
  ring

end DualNumberFAM

section DualFAMCommutator

variable {A : Type*} [Ring A]

/-- **Dual-Number Noncommutative FAM Liouville Linearization:**
the `ε¹` coefficient of `[h + ε δh, R + ε δR]` equals `[h, δR] + [δh, R]`. -/
theorem dual_fam_commutator_linearization (h δh R δR : A) :
    (h * δR + δh * R) - (R * δh + δR * h) =
      (h * δR - δR * h) + (δh * R - R * δh) := by
  abel

end DualFAMCommutator

section ResolventAndHaydock

variable {A : Type*} [Ring A]

/-- **First Resolvent Identity (FEAST / Sakurai–Sugiura & Haydock):**
if `(z - H) * Rz = 1` and `Rw * (w - H) = 1`, then `Rz - Rw = Rw * ((w - z) * Rz)`. -/
theorem resolvent_first_identity (z w H Rz Rw : A)
    (hz : (z - H) * Rz = 1)
    (hw : Rw * (w - H) = 1) :
    Rz - Rw = Rw * ((w - z) * Rz) := by
  have hdiff : (w - H) - (z - H) = w - z := by abel
  calc
    Rz - Rw = 1 * Rz - Rw * 1 := by rw [one_mul, mul_one]
    _ = (Rw * (w - H)) * Rz - Rw * ((z - H) * Rz) := by rw [hw, hz]
    _ = Rw * (((w - H) - (z - H)) * Rz) := by noncomm_ring
    _ = Rw * ((w - z) * Rz) := by rw [hdiff]

/-- Smeared Lorentzian response function `∑_i (η d_i²) / ((ω - E_i)² + η²)`. -/
noncomputable def lorentzianStrength {n : ℕ} (E d : Fin n → ℝ) (ω η : ℝ) : ℝ :=
  ∑ i : Fin n, (η * (d i) ^ 2) / ((ω - E i) ^ 2 + η ^ 2)

/-- Haydock / Cauchy–Riesz Lorentzian strength is nonnegative for `η > 0`. -/
theorem haydock_lorentzian_strength_nonneg {n : ℕ} (E d : Fin n → ℝ) (ω η : ℝ)
    (hη : 0 < η) :
    0 ≤ lorentzianStrength E d ω η := by
  unfold lorentzianStrength
  refine Finset.sum_nonneg ?_
  intro i _
  have hnum : 0 ≤ η * (d i) ^ 2 := mul_nonneg hη.le (sq_nonneg (d i))
  have hden : 0 ≤ (ω - E i) ^ 2 + η ^ 2 := by positivity
  exact div_nonneg hnum hden

/-- Exact resonance peak height `S(E₀; η) = d₀² / η` for a single collective mode. -/
theorem haydock_single_pole_peak (E0 d0 η : ℝ) (hη : 0 < η) :
    lorentzianStrength (fun _ : Fin 1 => E0) (fun _ => d0) E0 η = d0 ^ 2 / η := by
  unfold lorentzianStrength
  simp only [Fin.sum_univ_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add]
  have hne : η ≠ 0 := hη.ne'
  field_simp [hne]

end ResolventAndHaydock

section RealTimeCayleyTDRHB

variable {A : Type*} [Ring A] [StarRing A]

/-- **Unitarity of the Real-Time TD-RHB Cayley Step:**
for any skew-adjoint generator `a` (`a⋆ = -a`) with two-sided inverse `inv` of `1 + a`,
`C = (1 - a) * inv` satisfies `C * C⋆ = 1` and `C⋆ * C = 1`. -/
theorem cayley_unitary_of_skew (a inv : A)
    (hskew : star a = -a)
    (hL : inv * (1 + a) = 1)
    (hR : (1 + a) * inv = 1) :
    let C := (1 - a) * inv
    C * star C = 1 ∧ star C * C = 1 := by
  intro C
  have h_inv_comm : (1 - a) * inv = inv * (1 - a) := by
    have h1 : inv * a = 1 - inv := by
      calc inv * a = inv * (1 + a) - inv := by noncomm_ring
        _ = 1 - inv := by rw [hL]
    have h2 : a * inv = 1 - inv := by
      calc a * inv = (1 + a) * inv - inv := by noncomm_ring
        _ = 1 - inv := by rw [hR]
    calc (1 - a) * inv = inv - a * inv := by noncomm_ring
      _ = inv - inv * a := by rw [h2, ← h1]
      _ = inv * (1 - a) := by noncomm_ring
  have h_star_invL : (1 - a) * star inv = 1 := by
    have hs := congrArg star hL
    simp only [star_mul, star_add, star_one, hskew] at hs
    simpa [sub_eq_add_neg] using hs
  have h_star_invR : star inv * (1 - a) = 1 := by
    have hs := congrArg star hR
    simp only [star_mul, star_add, star_one, hskew] at hs
    simpa [sub_eq_add_neg] using hs
  have hstarC : star C = star inv * (1 + a) := by
    dsimp [C]
    rw [star_mul]
    simp only [star_sub, star_one, hskew, sub_neg_eq_add]
  have h1a : (1 + a) * (1 - a) = (1 - a) * (1 + a) := by noncomm_ring
  constructor
  · rw [hstarC]
    dsimp [C]
    calc ((1 - a) * inv) * (star inv * (1 + a))
        = (inv * (1 - a)) * (star inv * (1 + a)) := by rw [h_inv_comm]
      _ = inv * ((1 - a) * star inv) * (1 + a) := by noncomm_ring
      _ = inv * (1 + a) := by rw [h_star_invL]; noncomm_ring
      _ = 1 := hL
  · rw [hstarC]
    dsimp [C]
    calc (star inv * (1 + a)) * ((1 - a) * inv)
        = star inv * ((1 + a) * (1 - a)) * inv := by noncomm_ring
      _ = star inv * ((1 - a) * (1 + a)) * inv := by rw [h1a]
      _ = (star inv * (1 - a)) * ((1 + a) * inv) := by noncomm_ring
      _ = 1 * 1 := by rw [h_star_invR, hR]
      _ = 1 := one_mul 1

/-- Real-time Cayley evolution `R ↦ C R C⋆` preserves generalized density idempotency `R² = R`. -/
theorem tdrhb_cayley_preserves_idem (C R : A)
    (hCu : star C * C = 1)
    (hR : R * R = R) :
    (C * R * star C) * (C * R * star C) = C * R * star C := by
  calc
    (C * R * star C) * (C * R * star C)
        = C * R * (star C * C) * R * star C := by noncomm_ring
    _ = C * (R * R) * star C := by rw [hCu]; noncomm_ring
    _ = C * R * star C := by rw [hR]

/-- Real-time Cayley evolution `R ↦ C R C⋆` preserves Hermiticity `R⋆ = R`. -/
theorem tdrhb_cayley_preserves_hermitian (C R : A)
    (hR : star R = R) :
    star (C * R * star C) = C * R * star C := by
  calc
    star (C * R * star C) = star (star C) * star (C * R) := by rw [star_mul]
    _ = C * (star R * star C) := by rw [star_star, star_mul]
    _ = C * R * star C := by rw [hR]; noncomm_ring

/-- Real-time Cayley evolution preserves Krein Dirac-sea symmetry `[R, J] = 0` whenever
the step operator commutes with `J` (`[C, J] = 0`, `[C⋆, J] = 0`). -/
theorem tdrhb_cayley_preserves_krein_comm (C R J : A)
    (hRJ : R * J = J * R)
    (hCJ : C * J = J * C)
    (hCsJ : star C * J = J * star C) :
    (C * R * star C) * J = J * (C * R * star C) := by
  calc
    (C * R * star C) * J = C * R * (star C * J) := by noncomm_ring
    _ = C * (R * J) * star C := by rw [hCsJ]; noncomm_ring
    _ = (C * J) * R * star C := by rw [hRJ]; noncomm_ring
    _ = J * (C * R * star C) := by rw [hCJ]; noncomm_ring

/-- **$\mathrm{SO}(2M)$ Bogoliubov Symmetry Preservation under Cayley TD-RHB:**
if `Sigma_x` satisfies `Sigma_x * R * Sigma_x = 1 - R`, `C * C⋆ = 1`, `[Sigma_x, C] = 0`, and `[Sigma_x, C⋆] = 0`,
then the evolved generalized density `C R C⋆` preserves `Sigma_x (C R C⋆) Sigma_x = 1 - C R C⋆`. -/
theorem tdrhb_so2m_preserves_bogoliubov_symmetry (C R Sigma_x : A)
    (hCu : C * star C = 1)
    (hSC : Sigma_x * C = C * Sigma_x)
    (hSCs : Sigma_x * star C = star C * Sigma_x)
    (hBog : Sigma_x * R * Sigma_x = 1 - R) :
    Sigma_x * (C * R * star C) * Sigma_x = 1 - C * R * star C := by
  calc
    Sigma_x * (C * R * star C) * Sigma_x
        = (Sigma_x * C) * R * (star C * Sigma_x) := by noncomm_ring
    _ = (C * Sigma_x) * R * (Sigma_x * star C) := by rw [hSC, ← hSCs]
    _ = C * (Sigma_x * R * Sigma_x) * star C := by noncomm_ring
    _ = C * (1 - R) * star C := by rw [hBog]
    _ = C * star C - C * R * star C := by noncomm_ring
    _ = 1 - C * R * star C := by rw [hCu]

end RealTimeCayleyTDRHB

section CauchyRieszFEASTAndHaydockMoments

section DualPow

variable {R : Type*} [CommRing R]

/-- Arbitrary `n`-th power on nilpotent dual numbers `Dual R` (`ε² = 0`). -/
def dualPow (x : Dual R) : ℕ → Dual R
  | 0 => ⟨1, 0⟩
  | n + 1 => dualMul (dualPow x n) x

@[simp]
theorem dualPow_re (x : Dual R) (n : ℕ) :
    (dualPow x n).re = x.re ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    rfl
  | succ n ih =>
    unfold dualPow dualMul
    dsimp
    rw [ih, pow_succ]

theorem dualPow_succ_im (x : Dual R) (n : ℕ) :
    (dualPow x (n + 1)).im = ((n + 1 : ℕ) : R) * x.re ^ n * x.im := by
  induction n with
  | zero =>
    simp [dualPow, dualMul]
  | succ n ih =>
    change (dualPow x (n + 1)).re * x.im + (dualPow x (n + 1)).im * x.re =
      (((n + 2 : ℕ) : R)) * x.re ^ (n + 1) * x.im
    rw [dualPow_re, ih]
    push_cast
    ring

end DualPow

section FEASTProjector

variable {A : Type*} [Ring A]

/-- If `P` commutes with `H` and `z`, it commutes with the two-sided resolvent `Rz` of `z - H`. -/
theorem resolvent_commutes_with_spectral_proj (z H Rz P : A)
    (hzL : Rz * (z - H) = 1)
    (hzR : (z - H) * Rz = 1)
    (hPH : P * H = H * P)
    (hPz : P * z = z * P) :
    P * Rz = Rz * P := by
  have hPzmH : P * (z - H) = (z - H) * P := by
    calc P * (z - H) = P * z - P * H := by noncomm_ring
      _ = z * P - H * P := by rw [hPz, hPH]
      _ = (z - H) * P := by noncomm_ring
  calc P * Rz = (Rz * (z - H)) * (P * Rz) := by rw [hzL, one_mul]
    _ = Rz * ((z - H) * P) * Rz := by noncomm_ring
    _ = Rz * (P * (z - H)) * Rz := by rw [← hPzmH]
    _ = Rz * P * ((z - H) * Rz) := by noncomm_ring
    _ = Rz * P := by rw [hzR, mul_one]

/-- Finite-subspace FEAST / Cauchy–Riesz projector from pairwise orthogonal idempotents
is idempotent: `(∑ i ∈ S, P i)² = ∑ i ∈ S, P i`. -/
theorem feast_subspace_projector_idem {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → A)
    (h_orth : ∀ i j, P i * P j = if i = j then P i else 0) :
    (∑ i ∈ S, P i) * (∑ j ∈ S, P j) = ∑ i ∈ S, P i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mul_sum]
  calc ∑ j ∈ S, P i * P j
      = ∑ j ∈ S, (if i = j then P i else (0 : A)) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          exact h_orth i j
    _ = P i := by
          simp [hi]

/-- FEAST subspace projector acts as the identity on any mode `k ∈ S` inside the contour. -/
theorem feast_subspace_absorbs_inside {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → A)
    (h_orth : ∀ i j, P i * P j = if i = j then P i else 0)
    {k : ι} (hk : k ∈ S) :
    (∑ i ∈ S, P i) * P k = P k := by
  rw [Finset.sum_mul]
  calc ∑ i ∈ S, P i * P k
      = ∑ i ∈ S, (if i = k then P i else (0 : A)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact h_orth i k
    _ = P k := by
          simp [hk]

/-- FEAST subspace projector annihilates every mode `k ∉ S` outside the contour. -/
theorem feast_subspace_annihilates_outside {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → A)
    (h_orth : ∀ i j, P i * P j = if i = j then P i else 0)
    {k : ι} (hk : k ∉ S) :
    (∑ i ∈ S, P i) * P k = 0 := by
  rw [Finset.sum_mul]
  calc ∑ i ∈ S, P i * P k
      = ∑ i ∈ S, (if i = k then P i else (0 : A)) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact h_orth i k
    _ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro i hi
          have hne : i ≠ k := fun h => hk (h ▸ hi)
          simp [hne]

end FEASTProjector

section HaydockStieltjesMoments

/-- Non-energy-weighted dipole sum rule `m₀ = ∑ d_i²`. -/
noncomputable def nonEnergyWeightedMoment {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (d i) ^ 2

/-- Static dipole polarizability moment `m_{-1} = ∑ d_i² / E_i`. -/
noncomputable def polarizabilityMoment {n : ℕ} (E d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (d i) ^ 2 / E i

/-- Energy-weighted dipole sum rule (TRK moment) `m₁ = ∑ E_i d_i²`. -/
noncomputable def ewsrMoment {n : ℕ} (E d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, E i * (d i) ^ 2

theorem polarizabilityMoment_nonneg {n : ℕ} (E d : Fin n → ℝ)
    (hE : ∀ i, 0 < E i) :
    0 ≤ polarizabilityMoment E d := by
  unfold polarizabilityMoment
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg (d i)) (hE i).le

theorem ewsrMoment_nonneg {n : ℕ} (E d : Fin n → ℝ)
    (hE : ∀ i, 0 ≤ E i) :
    0 ≤ ewsrMoment E d := by
  unfold ewsrMoment
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hE i) (sq_nonneg (d i))

/-- **Haydock / Stieltjes Spectral Cauchy–Schwarz Bound:**
`m₀² ≤ m_{-1} * m₁` for all positive excitation energies `E_i > 0`. -/
theorem stieltjes_polarizability_ewsr_cauchy_schwarz {n : ℕ} (E d : Fin n → ℝ)
    (hE : ∀ i, 0 < E i) :
    (nonEnergyWeightedMoment d) ^ 2 ≤ polarizabilityMoment E d * ewsrMoment E d := by
  have hlag :
      2 * (polarizabilityMoment E d * ewsrMoment E d - (nonEnergyWeightedMoment d) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ((d i * d j) ^ 2 * (E i - E j) ^ 2) / (E i * E j) := by
    unfold polarizabilityMoment ewsrMoment nonEnergyWeightedMoment
    have hterm : ∀ i j : Fin n,
        ((d i * d j) ^ 2 * (E i - E j) ^ 2) / (E i * E j) =
          ((d i) ^ 2 / E i) * (E j * (d j) ^ 2) + ((d j) ^ 2 / E j) * (E i * (d i) ^ 2) -
            2 * ((d i) ^ 2 * (d j) ^ 2) := by
      intro i j
      have hi : E i ≠ 0 := (hE i).ne'
      have hj : E j ≠ 0 := (hE j).ne'
      field_simp [hi, hj]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 :
        (∑ i : Fin n, ∑ j : Fin n, ((d i) ^ 2 / E i) * (E j * (d j) ^ 2)) =
          (∑ i : Fin n, (d i) ^ 2 / E i) * (∑ j : Fin n, E j * (d j) ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
    have hs2 :
        (∑ i : Fin n, ∑ j : Fin n, ((d j) ^ 2 / E j) * (E i * (d i) ^ 2)) =
          (∑ i : Fin n, (d i) ^ 2 / E i) * (∑ j : Fin n, E j * (d j) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
    have hs3 :
        (∑ i : Fin n, ∑ j : Fin n, 2 * ((d i) ^ 2 * (d j) ^ 2)) =
          2 * (∑ i : Fin n, (d i) ^ 2) ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [sq, Finset.sum_mul]
    rw [hs1, hs2, hs3]
    ring
  have hnonneg :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((d i * d j) ^ 2 * (E i - E j) ^ 2) / (E i * E j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_pos (hE i) (hE j)).le
  linarith

end HaydockStieltjesMoments

end CauchyRieszFEASTAndHaydockMoments

end InfoGeometry.Nuclear.DualFAMContourCayleyBridge
