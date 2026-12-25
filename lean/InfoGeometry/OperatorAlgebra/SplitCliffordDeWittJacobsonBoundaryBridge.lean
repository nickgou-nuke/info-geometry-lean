/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.NoncommGrassmannMetriplecticObstruction
import InfoGeometry.OperatorAlgebra.EulerArnoldBrockettGrassmannBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Split Clifford vs. Definite Clifford, DeWitt Volume Acceleration, Jacobson Clausius & Boundary Dichotomy

Formalizes the remaining operator-algebraic and thermodynamic bridges connecting the
nuclear-droplet stack and emergent spacetime kinematics in native Mathlib `v4.36.0`
(zero `sorry`, `admit`, or custom axioms):

1. **Definite `Cl(2N, 0)` vs. Split Krein `Cl(N, N)` Structural Separation (`SplitVsDefiniteClifford`)**:
   - Split generators (`x² = 1`, `y² = -1`, `{x, y} = 0`) generate genuine CAR Witt
     annihilation/creation modes `wittAnnihilate`, `wittCreate` (`a² = 0`, `(a†)² = 0`,
     `{a, a†} = 1`, `(a† a)² = a† a`).
   - Definite Euclidean generators (`γ₁² = 1`, `γ₂² = 1`, `{γ₁, γ₂} = 0`) obey
     `(γ₁ + γ₂)² = 2 ≠ 0`, obstructing the direct real Witt polarization.
2. **DeWitt Lorentzian Volume-Acceleration Split & 4D Einstein Trace-Reversal (`DeWittLorentzianEinstein`)**:
   - `dewittVolAccel X := (trace X)² - trace (X * X)` splits orthogonally on `ϕ • 1 + X₀`
     (`trace X₀ = 0`) into a timelike Weyl volume ray `+n(n - 1) ϕ² > 0` (`n ≥ 2`) minus
     the spacelike symmetric shear `trace (X₀ * X₀) ≥ 0`.
   - `einsteinTraceRev R := R - ((1 / 2) * trace R) • 1` has trace `(1 - n / 2) * trace R`
     and is strictly involutive (`einsteinTraceRev (einsteinTraceRev R) = R`) in dimension `4`.
3. **Algebraic Jacobson–Clausius Null-Horizon Balance (`JacobsonClausiusHorizon`)**:
   - `clausius_gibbs_relation` (`δS = β * δQ` and `δQ = β⁻¹ * δS`) and
     `jacobson_null_cosmological_ambiguity` (`∀ k, g k = 0 → R k + Λ * g k = κ * T k`).
4. **Pure-Boundary vs. Interior-Cone Dissipation Dichotomy & Weyl-Invariant `η/s`**:
   - Pure states (`R² = R`) obey `jordanMetric_pure_eq_zero` (`Ṡ = 0`) and monotone
     Brockett energy cooling (`brockett_energy_nonincreasing`, `Ė ≤ 0`), whereas interior
     Peirce eigenvalues `0 < p_k < 1` yield strictly positive entropy quadratic forms,
     and the ratio `η / s` is strictly invariant under Weyl rescaling `(η, s) ↦ (λ η, λ s)`.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.SplitCliffordDeWittJacobsonBoundaryBridge

open InfoGeometry.OperatorAlgebra.NoncommGrassmannMetriplecticObstruction
open InfoGeometry.OperatorAlgebra.EulerArnoldBrockettGrassmannBridge

/-! ## Part 1: Split Krein CAR vs. Definite Euclidean Clifford Obstruction -/

section SplitVsDefiniteClifford

variable {A : Type*} [Ring A]

/-- Witt null annihilation combination `a = (1/2) (x + y)` in split Clifford `Cl(1, 1)`. -/
noncomputable def wittAnnihilate [Algebra ℝ A] (x y : A) : A :=
  (1 / 2 : ℝ) • (x + y)

/-- Witt null creation combination `a† = (1/2) (x - y)` in split Clifford `Cl(1, 1)`. -/
noncomputable def wittCreate [Algebra ℝ A] (x y : A) : A :=
  (1 / 2 : ℝ) • (x - y)

theorem wittAnnihilate_sq [Algebra ℝ A] {x y : A}
    (hx : x * x = 1) (hy : y * y = -1) (hxy : x * y + y * x = 0) :
    wittAnnihilate x y * wittAnnihilate x y = 0 := by
  dsimp only [wittAnnihilate]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hzero : (x + y) * (x + y) = 0 := by
    calc
      (x + y) * (x + y) = x * x + (x * y + y * x) + y * y := by noncomm_ring
      _ = 1 + 0 + (-1) := by rw [hx, hxy, hy]
      _ = 0 := by abel
  rw [hzero, smul_zero]

theorem wittCreate_sq [Algebra ℝ A] {x y : A}
    (hx : x * x = 1) (hy : y * y = -1) (hxy : x * y + y * x = 0) :
    wittCreate x y * wittCreate x y = 0 := by
  dsimp only [wittCreate]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hzero : (x - y) * (x - y) = 0 := by
    calc
      (x - y) * (x - y) = x * x - (x * y + y * x) + y * y := by noncomm_ring
      _ = 1 - 0 + (-1) := by rw [hx, hxy, hy]
      _ = 0 := by abel
  rw [hzero, smul_zero]

theorem witt_car_anticomm [Algebra ℝ A] {x y : A}
    (hx : x * x = 1) (hy : y * y = -1) :
    wittAnnihilate x y * wittCreate x y + wittCreate x y * wittAnnihilate x y = 1 := by
  dsimp only [wittAnnihilate, wittCreate]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← smul_add]
  have h4 : (x + y) * (x - y) + (x - y) * (x + y) = (4 : ℝ) • (1 : A) := by
    calc
      (x + y) * (x - y) + (x - y) * (x + y)
          = (x * x - y * y) + (x * x - y * y) := by noncomm_ring
      _ = ((1 : A) - (-1)) + ((1 : A) - (-1)) := by rw [hx, hy]
      _ = (4 : ℝ) • (1 : A) := by
          rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
          noncomm_ring
  rw [h4, smul_smul]
  norm_num

theorem witt_number_idem [Algebra ℝ A] {x y : A}
    (hx : x * x = 1) (hy : y * y = -1) (hxy : x * y + y * x = 0) :
    (wittCreate x y * wittAnnihilate x y) * (wittCreate x y * wittAnnihilate x y) =
      wittCreate x y * wittAnnihilate x y := by
  have ha2 := wittAnnihilate_sq hx hy hxy
  have hc2 := wittCreate_sq hx hy hxy
  have hcar := witt_car_anticomm hx hy
  calc
    (wittCreate x y * wittAnnihilate x y) * (wittCreate x y * wittAnnihilate x y)
        = wittCreate x y * ((wittAnnihilate x y * wittCreate x y +
            wittCreate x y * wittAnnihilate x y) * wittAnnihilate x y) -
            (wittCreate x y * wittCreate x y) * (wittAnnihilate x y * wittAnnihilate x y) := by
          noncomm_ring
    _ = wittCreate x y * (1 * wittAnnihilate x y) - 0 * 0 := by rw [hcar, hc2, ha2]
    _ = wittCreate x y * wittAnnihilate x y := by simp only [one_mul, mul_zero, sub_zero]

/-- In definite Euclidean Clifford algebra `Cl(2N, 0)`, `γ₁² = γ₂² = +1` and `{γ₁, γ₂} = 0`
force `(γ₁ + γ₂)² = 2 ≠ 0`, obstructing nilpotent real Witt pairs without complexification. -/
theorem definite_clifford_sum_sq_eq_two {γ₁ γ₂ : A}
    (h1 : γ₁ * γ₁ = 1) (h2 : γ₂ * γ₂ = 1) (h12 : γ₁ * γ₂ + γ₂ * γ₁ = 0) :
    (γ₁ + γ₂) * (γ₁ + γ₂) = 2 := by
  calc
    (γ₁ + γ₂) * (γ₁ + γ₂) = γ₁ * γ₁ + (γ₁ * γ₂ + γ₂ * γ₁) + γ₂ * γ₂ := by noncomm_ring
    _ = 1 + 0 + 1 := by rw [h1, h12, h2]
    _ = 2 := by simp only [add_zero]; exact one_add_one_eq_two

theorem definite_clifford_sum_sq_ne_zero [CharZero A] [Nontrivial A] {γ₁ γ₂ : A}
    (h1 : γ₁ * γ₁ = 1) (h2 : γ₂ * γ₂ = 1) (h12 : γ₁ * γ₂ + γ₂ * γ₁ = 0) :
    (γ₁ + γ₂) * (γ₁ + γ₂) ≠ 0 := by
  rw [definite_clifford_sum_sq_eq_two h1 h2 h12]
  exact two_ne_zero

end SplitVsDefiniteClifford

/-! ## Part 2: DeWitt Lorentzian Volume Acceleration & 4D Einstein Trace-Reversal -/

section DeWittLorentzianEinstein

/-- Relative volume second variation `(Tr X)² - Tr(X²) = -G_DW(X, X)` on the unnormalized cone. -/
def dewittVolAccel {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Matrix.trace X) ^ 2 - Matrix.trace (X * X)

/-- Orthogonal Weyl (`ϕ • 1`) + traceless (`Tr X₀ = 0`) splitting of the DeWitt acceleration:
`+n(n - 1) ϕ²` (timelike volume ray) minus `Tr(X₀²)` (spacelike shear). -/
theorem dewittVolAccel_weyl_traceless_split {n : ℕ} (ϕ : ℝ)
    {X₀ : Matrix (Fin n) (Fin n) ℝ} (htr : Matrix.trace X₀ = 0) :
    dewittVolAccel (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) =
      (n : ℝ) * ((n : ℝ) - 1) * ϕ ^ 2 - Matrix.trace (X₀ * X₀) := by
  dsimp only [dewittVolAccel]
  have htr1 :
      Matrix.trace (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) = (n : ℝ) * ϕ := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, mul_comm, htr, add_zero]
  have hsq :
      (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) *
          (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) =
        (ϕ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + (2 * ϕ) • X₀ + X₀ * X₀ := by
    calc
      (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) *
            (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀)
          = (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
              (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ)) * X₀ +
              X₀ * (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ)) + X₀ * X₀ := by
            rw [add_mul, mul_add, mul_add]; abel
      _ = (ϕ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + (2 * ϕ) • X₀ + X₀ * X₀ := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, one_mul]
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
            have hp : ϕ * ϕ = ϕ ^ 2 := by ring
            have h2 : (ϕ • X₀) + (ϕ • X₀) = (2 * ϕ) • X₀ := by
              rw [← add_smul]; congr 1; ring
            rw [hp, add_assoc ((ϕ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)), h2]
  have htr2 :
      Matrix.trace ((ϕ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) *
          (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀)) =
        (n : ℝ) * ϕ ^ 2 + Matrix.trace (X₀ * X₀) := by
    rw [hsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul, htr, mul_zero, add_zero,
      mul_comm]
  rw [htr1, htr2]
  ring

theorem dewittVolAccel_weyl_pos {n : ℕ} (hn : 2 ≤ n) {ϕ : ℝ} (hϕ : ϕ ≠ 0) :
    0 < dewittVolAccel (ϕ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have h := dewittVolAccel_weyl_traceless_split (n := n) ϕ
    (X₀ := (0 : Matrix (Fin n) (Fin n) ℝ)) (Matrix.trace_zero (Fin n) ℝ)
  rw [add_zero, Matrix.mul_zero, Matrix.trace_zero, sub_zero] at h
  rw [h]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) := by linarith
  have h2 : 0 < (n : ℝ) - 1 := by linarith
  have h3 : 0 < ϕ ^ 2 := sq_pos_of_ne_zero hϕ
  exact mul_pos (mul_pos h1 h2) h3

theorem dewittVolAccel_traceless_symm_nonpos {n : ℕ}
    {X₀ : Matrix (Fin n) (Fin n) ℝ} (hsym : X₀.transpose = X₀) (htr : Matrix.trace X₀ = 0) :
    dewittVolAccel X₀ ≤ 0 := by
  dsimp only [dewittVolAccel]
  rw [htr, zero_pow (by norm_num), zero_sub]
  have htr_nonneg : 0 ≤ Matrix.trace (X₀ * X₀) := by
    dsimp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_nonneg (fun i _ => ?_)
    rw [Matrix.mul_apply]
    refine Finset.sum_nonneg (fun j _ => ?_)
    have heq : X₀ j i = X₀ i j := by
      have h := congrFun (congrFun hsym i) j
      simpa [Matrix.transpose_apply] using h
    rw [heq]
    exact mul_self_nonneg (X₀ i j)
  exact neg_nonpos.mpr htr_nonneg

/-- Einstein trace-reversal map `R ↦ R - (1/2) (Tr R) I`. -/
noncomputable def einsteinTraceRev {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  R - ((1 / 2 : ℝ) * Matrix.trace R) • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem trace_einsteinTraceRev {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (einsteinTraceRev R) = (1 - (n : ℝ) / 2) * Matrix.trace R := by
  dsimp only [einsteinTraceRev]
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring

/-- In dimension `n = 4`, Einstein trace-reversal is an exact involution: `G = eTR(Ric) ↔ Ric = eTR(G)`. -/
theorem einsteinTraceRev_involutive_4d (R : Matrix (Fin 4) (Fin 4) ℝ) :
    einsteinTraceRev (einsteinTraceRev R) = R := by
  have htr4 : Matrix.trace (einsteinTraceRev R) = -Matrix.trace R := by
    rw [trace_einsteinTraceRev]
    norm_num
  dsimp only [einsteinTraceRev]
  have htr4' :
      Matrix.trace (R - ((1 / 2 : ℝ) * Matrix.trace R) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =
        -Matrix.trace R := htr4
  rw [htr4', sub_sub]
  have hcomb :
      ((1 / 2 : ℝ) * Matrix.trace R) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
          ((1 / 2 : ℝ) * -Matrix.trace R) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
    rw [← add_smul]
    have hc : (1 / 2 : ℝ) * Matrix.trace R + (1 / 2 : ℝ) * -Matrix.trace R = 0 := by
      rw [← mul_add, add_neg_cancel, mul_zero]
    rw [hc, zero_smul]
  rw [hcomb, sub_zero]

end DeWittLorentzianEinstein

/-! ## Part 3: Algebraic Jacobson–Clausius Null-Horizon Balance -/

section JacobsonClausiusHorizon

/-- Modular Clausius relation: when the modular Hamiltonian scales linearly as `K = β • H`,
`δS = τ((β • H) * δρ) = β * δQ`. -/
theorem clausius_gibbs_relation {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : A →ₗ[ℝ] ℝ) (β : ℝ) (hβ : β ≠ 0) (H δρ : A) :
    τ ((β • H) * δρ) = β * τ (H * δρ) ∧
      τ (H * δρ) = β⁻¹ * τ ((β • H) * δρ) := by
  have hs : τ ((β • H) * δρ) = β * τ (H * δρ) := by
    rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
  refine ⟨hs, ?_⟩
  rw [hs, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]

/-- Null-horizon projection invariance: on causal null generators `g k = 0`, any equality
`R k = κ * T k` leaves the cosmological term `Λ * g k` undetermined. -/
theorem jacobson_null_cosmological_ambiguity {V : Type*}
    (R T g : V → ℝ) (κ Λ : ℝ)
    (hnull : ∀ k : V, g k = 0 → R k = κ * T k) :
    ∀ k : V, g k = 0 → R k + Λ * g k = κ * T k := by
  intro k hk
  rw [hnull k hk, hk, mul_zero, add_zero]

end JacobsonClausiusHorizon

/-! ## Part 4: Pure-Boundary vs. Interior Dissipation Dichotomy & Weyl-Invariant `η/s` -/

section BoundaryInteriorDichotomy

/-- On the pure-state boundary `R² = R`:
1. Thermal Jordan entropy production vanishes identically (`jordanMetric R X = 0`), while
2. Double-bracket flow `-[R, [R, H]]` drives monotone Brockett energy descent (`≤ 0`). -/
theorem boundary_vs_interior_dichotomy {A : Type*} [Ring A] [StarRing A]
    (τ : A →+ ℝ) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    {R H : A} (hR : R * R = R) (hRsa : star R = R) (hHsa : star H = H) (X : A) :
    jordanMetric R X = 0 ∧ τ (H * (-brockettGrad R H)) ≤ 0 :=
  ⟨jordanMetric_pure_eq_zero hR X, brockett_energy_nonincreasing τ hcyc hpos hRsa hHsa⟩

/-- On the interior positive cone (`0 < p k < 1`), any non-zero gradient mode `g k₀ ≠ 0`
produces strictly positive Bures–Jordan entropy production `0 < ∑ p_k (1 - p_k) g_k²`. -/
theorem interior_peirce_entropy_pos {m : ℕ} (p g : Fin m → ℝ)
    (hp : ∀ k : Fin m, 0 < p k ∧ p k < 1) (hg : ∃ k₀ : Fin m, g k₀ ≠ 0) :
    0 < ∑ k : Fin m, p k * (1 - p k) * (g k) ^ 2 := by
  rcases hg with ⟨k₀, hk₀⟩
  have hnonneg : ∀ k : Fin m, 0 ≤ p k * (1 - p k) * (g k) ^ 2 := by
    intro k
    have hk := hp k
    have h1 : 0 < 1 - p k := sub_pos.mpr hk.2
    exact mul_nonneg (mul_nonneg hk.1.le h1.le) (sq_nonneg (g k))
  have hpos₀ : 0 < p k₀ * (1 - p k₀) * (g k₀) ^ 2 := by
    have hk := hp k₀
    exact mul_pos (mul_pos hk.1 (sub_pos.mpr hk.2)) (sq_pos_of_ne_zero hk₀)
  exact lt_of_lt_of_le hpos₀ (Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ k₀))

/-- Weyl scaling invariance of the viscosity-to-entropy-density ratio `η / s`. -/
theorem kss_ratio_weyl_invariant {η s lam c : ℝ} (hlam : lam ≠ 0) :
    (lam * η) / (lam * s) = η / s ∧ (c ≤ η / s → c ≤ (lam * η) / (lam * s)) := by
  have heq : (lam * η) / (lam * s) = η / s := by
    rw [mul_div_mul_left η s hlam]
  exact ⟨heq, fun hc => heq ▸ hc⟩

end BoundaryInteriorDichotomy

end InfoGeometry.OperatorAlgebra.SplitCliffordDeWittJacobsonBoundaryBridge
