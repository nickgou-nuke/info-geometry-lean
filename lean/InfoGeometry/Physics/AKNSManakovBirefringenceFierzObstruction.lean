/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.CubicNLSAKNSLaxPair

/-!
# Primal–Dual AKNS Nilpotents, P¹ Riccati Reduction, Manakov Birefringence & Fierz Collapse

This module extends `InfoGeometry.Physics.CubicNLSAKNSLaxPair` with five self-contained,
kernel-checked pillars on the exact boundary between integrable zero-curvature dynamics and
non-integrable symmetry breaking:

1. **Primal–dual nilpotent `N⁺ / N⁻` split and linear collapse (`r = 0`)**:
   - `spatial spectral q r = (-I * spectral) • matZ + q • nilpPlus + r • nilpMinus`.
   - `nilpPlus^2 = 0`, `nilpMinus^2 = 0`, and `[nilpPlus, nilpMinus] = matZ`.
   - Switching off the dual nilpotent (`r = 0, rx = 0, rt = 0, rxx = 0`) collapses flatness
     to the linear Schrödinger residual `qt - I * qxx = 0`.
2. **Focusing (`su(2)`) vs. defocusing (`su(1,1)`) involution asymmetry**:
   - At real spectral parameter `λ : ℝ`, the focusing spatial matrix (`r = -star q`) is
     skew-Hermitian (`Uᴴ = -U`).
   - The defocusing spatial matrix (`r = star q`) is `matZ`-skew-Hermitian
     (`matZ * Uᴴ * matZ = -U`), and fails skew-Hermiticity on an explicit countermodel.
3. **P¹ projective Riccati reduction (`Γ = ψ₂ / ψ₁`)**:
   - Both the algebraic quotient-rule identity and the analytic `Mathlib` `HasDerivAt`
     theorem converting `ψ₁' = -Iλ ψ₁ + q ψ₂`, `ψ₂' = r ψ₁ + Iλ ψ₂` (`ψ₁ ≠ 0`) into
     `Γ' = r + 2Iλ Γ - q Γ²`.
4. **3×3 Manakov Lax pair (`B = 1`) and birefringence curvature obstruction (`B ≠ 1`)**:
   - Exact 3×3 zero-curvature residual identity for `(q₁, q₂, r₁, r₂)`.
   - Substituting the focusing birefringent equation `I q₁t + q₁xx + 2(|q₁|² + B |q₂|²)q₁ = 0`
     leaves residual `(0,1)` curvature `2I (1 - B) |q₂|² q₁`, which vanishes iff `B = 1`
     (for `q₁, q₂ ≠ 0`) and fails at `B = 2/3`.
5. **1+1D Dirac Fierz chiral collapse vs. 3+1D `ℂ⁴` countermodel**:
   - In 1+1D (`Fin 2 → ℂ`), explicit Clifford matrices satisfy
     `V_μ V^μ = -A_μ A^μ = 4 |ψ₀|² |ψ₁|²` and `V_μ V^μ + A_μ A^μ = 0`.
   - In 3+1D (`Fin 4 → ℂ`), `ψ = ![1, 0, 0, 1]` has `4 ‖ψ_L‖² ‖ψ_R‖² = 4 ≠ 0` yet
     `V_μ V^μ = 0` (`[countermodel_found]`).

## Explicit `[bucket_3_open_debt]` Scope Boundary
This finite-dimensional and pointwise `HasDerivAt` module does **not** prove global
Riemann–Hilbert factorization `M₊ = M₋ J`, global Schwartz/Sobolev inverse scattering
bijection, absence of `L²` bound-state eigenvalues for defocusing Dirac operators, or
Painlevé / Zakharov–Schulman non-existence of *arbitrary* higher-rank Lax pairs for `B ∉ {0, 1}`.
-/

namespace InfoGeometry.Physics.AKNSManakovBirefringenceFierzObstruction

open InfoGeometry.Physics.CubicNLSAKNSLaxPair

/-! ## 1. Primal–Dual Nilpotent `N⁺ / N⁻` Split & Linear Collapse -/

/-- Cartan/boost diagonal generator `Z = diag(1, -1)`. -/
def matZ : Mat2 := !![1, 0; 0, -1]

/-- Primal upper-triangular nilpotent `N⁺ = E₁₂`. -/
def nilpPlus : Mat2 := !![0, 1; 0, 0]

/-- Dual lower-triangular nilpotent `N⁻ = E₂₁`. -/
def nilpMinus : Mat2 := !![0, 0; 1, 0]

theorem matZ_sq : matZ * matZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matZ]

theorem nilpPlus_sq : nilpPlus * nilpPlus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nilpPlus]

theorem nilpMinus_sq : nilpMinus * nilpMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nilpMinus]

theorem comm_nilpPlus_nilpMinus : nilpPlus * nilpMinus - nilpMinus * nilpPlus = matZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nilpPlus, nilpMinus, matZ]

theorem spatial_eq_nilp_decomp (spectral q r : ℂ) :
    spatial spectral q r =
      (-Complex.I * spectral) • matZ + q • nilpPlus + r • nilpMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spatial, matZ, nilpPlus, nilpMinus]

/-- Switching off the dual nilpotent sector (`r = 0`) eliminates the `[N⁺, N⁻]`
cubic coupling and collapses AKNS zero-curvature flatness to linear dispersion. -/
theorem curvature_flat_iff_linear_of_r_zero (spectral q qx qt qxx : ℂ) :
    curvature spectral q 0 qx 0 qt 0 qxx 0 = 0 ↔ qt - Complex.I * qxx = 0 := by
  rw [flat_iff_nls_residuals_zero]
  simp

/-! ## 2. Focusing (`su(2)`) vs. Defocusing (`su(1,1)`) Involution Split -/

/-- At real spectral parameter `λ`, the focusing reduction `r = -star q` puts
`spatial (λ : ℂ) q (-star q)` in the skew-Hermitian Lie algebra `su(2)`. -/
theorem spatial_conjTranspose_focusing (spectral : ℝ) (q : ℂ) :
    (spatial (spectral : ℂ) q (-star q)).conjTranspose =
      -spatial (spectral : ℂ) q (-star q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spatial, Matrix.conjTranspose]

/-- At real spectral parameter `λ`, the defocusing reduction `r = star q` puts
`spatial (λ : ℂ) q (star q)` in the split-signature Lie algebra `su(1,1)`:
`matZ * Uᴴ * matZ = -U`. -/
theorem spatial_J_conjTranspose_defocusing (spectral : ℝ) (q : ℂ) :
    matZ * (spatial (spectral : ℂ) q (star q)).conjTranspose * matZ =
      -spatial (spectral : ℂ) q (star q) := by
  have hH :
      (spatial (spectral : ℂ) q (star q)).conjTranspose =
        !![Complex.I * spectral, q; star q, -Complex.I * spectral] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spatial, Matrix.conjTranspose]
  rw [hH]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matZ, spatial]

/-- `[countermodel_found]` The defocusing spatial matrix is not skew-Hermitian (`su(2)`). -/
theorem spatial_defocusing_not_skewHermitian :
    (spatial (0 : ℂ) 1 (star (1 : ℂ))).conjTranspose ≠
      -spatial (0 : ℂ) 1 (star (1 : ℂ)) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [spatial, Matrix.conjTranspose] at h01
  norm_num at h01

/-- Scalar defocusing cubic NLS residual `i q_t + q_{xx} - 2 (q q̄) q`. -/
def defocusingResidual (q qt qxx : ℂ) : ℂ :=
  Complex.I * qt + qxx - 2 * (q * star q) * q

theorem upper_residual_defocusing_reduction (q qt qxx : ℂ) :
    qt - Complex.I * qxx + 2 * Complex.I * q ^ 2 * (star q) =
      -Complex.I * defocusingResidual q qt qxx := by
  have hI : Complex.I ^ 2 = (-1 : ℂ) := by
    norm_num [pow_two, Complex.I_mul_I]
  unfold defocusingResidual
  calc
    qt - Complex.I * qxx + 2 * Complex.I * q ^ 2 * (star q) =
        qt - Complex.I * qxx + 2 * Complex.I * (q * star q) * q := by ring
    _ = -Complex.I * (Complex.I * qt + qxx - 2 * (q * star q) * q) := by
      linear_combination hI * qt

theorem upper_residual_zero_iff_defocusing_nls (q qt qxx : ℂ) :
    qt - Complex.I * qxx + 2 * Complex.I * q ^ 2 * (star q) = 0 ↔
      defocusingResidual q qt qxx = 0 := by
  rw [upper_residual_defocusing_reduction]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hI | hN
    · exact (neg_ne_zero.mpr Complex.I_ne_zero hI).elim
    · exact hN
  · intro h
    rw [h, mul_zero]

/-! ## 3. `P¹` Projective Riccati Reduction (`Γ = ψ₂ / ψ₁`) -/

/-- Pure algebraic quotient-rule identity converting the linear 2×2 AKNS system
`(ψ₁', ψ₂') = U(λ) (ψ₁, ψ₂)` into the projective Riccati RHS. -/
theorem riccati_from_akns_jet (spectral q r ψ₁ ψ₂ : ℂ) (hψ₁ : ψ₁ ≠ 0) :
    ((r * ψ₁ + Complex.I * spectral * ψ₂) * ψ₁ -
        ψ₂ * (-Complex.I * spectral * ψ₁ + q * ψ₂)) / ψ₁ ^ 2 =
      r + 2 * Complex.I * spectral * (ψ₂ / ψ₁) - q * (ψ₂ / ψ₁) ^ 2 := by
  field_simp [hψ₁]
  ring

/-- Analytic `HasDerivAt` Riccati flow on the affine `P¹` chart `Γ = ψ₂ / ψ₁`. -/
theorem hasDerivAt_riccati_of_akns
    {ψ₁ ψ₂ : ℝ → ℂ} {x : ℝ} (spectral q r : ℂ)
    (h1 : HasDerivAt ψ₁ (-Complex.I * spectral * ψ₁ x + q * ψ₂ x) x)
    (h2 : HasDerivAt ψ₂ (r * ψ₁ x + Complex.I * spectral * ψ₂ x) x)
    (hψ₁ : ψ₁ x ≠ 0) :
    HasDerivAt (fun t => ψ₂ t / ψ₁ t)
      (r + 2 * Complex.I * spectral * (ψ₂ x / ψ₁ x) - q * (ψ₂ x / ψ₁ x) ^ 2) x := by
  convert h2.div h1 hψ₁ using 1
  exact (riccati_from_akns_jet spectral q r (ψ₁ x) (ψ₂ x) hψ₁).symm

/-! ## 4. 3×3 Manakov Lax Pair (`B = 1`) & Birefringence Obstruction (`B ≠ 1`) -/

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

/-- Spatial 3×3 Manakov Lax operator `U(λ)`. -/
def manakovU (spectral q₁ q₂ r₁ r₂ : ℂ) : Mat3 :=
  !![-Complex.I * spectral, q₁, q₂;
     r₁, Complex.I * spectral, 0;
     r₂, 0, Complex.I * spectral]

/-- Temporal 3×3 Manakov Lax operator `V(λ)`. -/
def manakovV (spectral q₁ q₂ r₁ r₂ q₁x q₂x r₁x r₂x : ℂ) : Mat3 :=
  !![-2 * Complex.I * spectral ^ 2 - Complex.I * (q₁ * r₁ + q₂ * r₂),
     2 * spectral * q₁ + Complex.I * q₁x,
     2 * spectral * q₂ + Complex.I * q₂x;
     2 * spectral * r₁ - Complex.I * r₁x,
     2 * Complex.I * spectral ^ 2 + Complex.I * q₁ * r₁,
     Complex.I * r₁ * q₂;
     2 * spectral * r₂ - Complex.I * r₂x,
     Complex.I * r₂ * q₁,
     2 * Complex.I * spectral ^ 2 + Complex.I * q₂ * r₂]

/-- Formal time jet `U_t`. -/
def manakovUt (q₁t q₂t r₁t r₂t : ℂ) : Mat3 :=
  !![0, q₁t, q₂t; r₁t, 0, 0; r₂t, 0, 0]

/-- Formal spatial jet `V_x`. -/
def manakovVx (spectral q₁ q₂ r₁ r₂ q₁x q₂x r₁x r₂x q₁xx q₂xx r₁xx r₂xx : ℂ) : Mat3 :=
  !![-Complex.I * (q₁x * r₁ + q₁ * r₁x + q₂x * r₂ + q₂ * r₂x),
     2 * spectral * q₁x + Complex.I * q₁xx,
     2 * spectral * q₂x + Complex.I * q₂xx;
     2 * spectral * r₁x - Complex.I * r₁xx,
     Complex.I * (q₁x * r₁ + q₁ * r₁x),
     Complex.I * (r₁x * q₂ + r₁ * q₂x);
     2 * spectral * r₂x - Complex.I * r₂xx,
     Complex.I * (r₂x * q₁ + r₂ * q₁x),
     Complex.I * (q₂x * r₂ + q₂ * r₂x)]

/-- 3×3 zero-curvature tensor `U_t - V_x + [U, V]`. -/
def manakovCurvature
    (spectral q₁ q₂ r₁ r₂ q₁x q₂x r₁x r₂x q₁t q₂t r₁t r₂t q₁xx q₂xx r₁xx r₂xx : ℂ) : Mat3 :=
  manakovUt q₁t q₂t r₁t r₂t -
    manakovVx spectral q₁ q₂ r₁ r₂ q₁x q₂x r₁x r₂x q₁xx q₂xx r₁xx r₂xx +
    (manakovU spectral q₁ q₂ r₁ r₂ * manakovV spectral q₁ q₂ r₁ r₂ q₁x q₂x r₁x r₂x -
      manakovV spectral q₁ q₂ r₁ r₂ q₁x q₂x r₁x r₂x * manakovU spectral q₁ q₂ r₁ r₂)

theorem manakovCurvature_eq_residuals
    (spectral q₁ q₂ r₁ r₂ q₁x q₂x r₁x r₂x q₁t q₂t r₁t r₂t q₁xx q₂xx r₁xx r₂xx : ℂ) :
    manakovCurvature spectral q₁ q₂ r₁ r₂ q₁x q₂x r₁x r₂x q₁t q₂t r₁t r₂t q₁xx q₂xx r₁xx r₂xx =
      !![0,
         q₁t - Complex.I * q₁xx + 2 * Complex.I * (q₁ * r₁ + q₂ * r₂) * q₁,
         q₂t - Complex.I * q₂xx + 2 * Complex.I * (q₁ * r₁ + q₂ * r₂) * q₂;
         r₁t + Complex.I * r₁xx - 2 * Complex.I * (q₁ * r₁ + q₂ * r₂) * r₁,
         0, 0;
         r₂t + Complex.I * r₂xx - 2 * Complex.I * (q₁ * r₁ + q₂ * r₂) * r₂,
         0, 0] := by
  have hI : Complex.I ^ 2 = (-1 : ℂ) := by
    norm_num [pow_two, Complex.I_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [manakovCurvature, manakovUt, manakovVx, manakovU, manakovV] <;> ring_nf
  all_goals rw [hI]
  all_goals ring

/-- Birefringent coupled NLS first-component residual with XPM ratio `B`. -/
def birefringentResidual (B q₁ q₂ q₁t q₁xx : ℂ) : ℂ :=
  Complex.I * q₁t + q₁xx + 2 * (q₁ * star q₁ + B * (q₂ * star q₂)) * q₁

/-- `[accepted_limited_scope]` Evaluating the `(0, 1)` component of the standard 3×3
Manakov Lax curvature on a focusing solution with birefringence parameter `B` isolates
the exact anisotropy defect `2I (B - 1) |q₂|² q₁`. -/
theorem manakov_birefringent_curvature_entry01
    (spectral B q₁ q₂ q₁x q₂x q₁t q₂t q₁xx q₂xx : ℂ)
    (hB : birefringentResidual B q₁ q₂ q₁t q₁xx = 0) :
    manakovCurvature spectral q₁ q₂ (-star q₁) (-star q₂)
        q₁x q₂x (-star q₁x) (-star q₂x)
        q₁t q₂t (-star q₁t) (-star q₂t)
        q₁xx q₂xx (-star q₁xx) (-star q₂xx) 0 1 =
      2 * Complex.I * (B - 1) * (q₂ * star q₂) * q₁ := by
  rw [manakovCurvature_eq_residuals]
  have hI : Complex.I ^ 2 = (-1 : ℂ) := by
    norm_num [pow_two, Complex.I_mul_I]
  have hqt : q₁t = Complex.I * q₁xx + 2 * Complex.I * (q₁ * star q₁ + B * (q₂ * star q₂)) * q₁ := by
    have hmul := congrArg (Complex.I * ·) hB
    rw [mul_zero] at hmul
    unfold birefringentResidual at hmul
    have hlin : -q₁t + Complex.I * q₁xx +
        2 * Complex.I * (q₁ * star q₁ + B * (q₂ * star q₂)) * q₁ = 0 := by
      calc
        -q₁t + Complex.I * q₁xx + 2 * Complex.I * (q₁ * star q₁ + B * (q₂ * star q₂)) * q₁ =
            Complex.I * (Complex.I * q₁t + q₁xx + 2 * (q₁ * star q₁ + B * (q₂ * star q₂)) * q₁) := by
              linear_combination -hI * q₁t
        _ = 0 := hmul
    linear_combination -hlin
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hqt]
  ring

/-- For nonzero coupled modes `q₁, q₂ ≠ 0`, the standard 3×3 Manakov `(0,1)` curvature
vanishes iff the XPM parameter is isotropic (`B = 1`). -/
theorem manakov_birefringent_flat_iff_B_eq_one
    (spectral B q₁ q₂ q₁x q₂x q₁t q₂t q₁xx q₂xx : ℂ)
    (h1 : q₁ ≠ 0) (h2 : q₂ ≠ 0)
    (hB : birefringentResidual B q₁ q₂ q₁t q₁xx = 0) :
    manakovCurvature spectral q₁ q₂ (-star q₁) (-star q₂)
        q₁x q₂x (-star q₁x) (-star q₂x)
        q₁t q₂t (-star q₁t) (-star q₂t)
        q₁xx q₂xx (-star q₁xx) (-star q₂xx) 0 1 = 0 ↔ B = 1 := by
  rw [manakov_birefringent_curvature_entry01 spectral B q₁ q₂ q₁x q₂x q₁t q₂t q₁xx q₂xx hB]
  have hq2sq : q₂ * star q₂ ≠ 0 := mul_ne_zero h2 (star_ne_zero.mpr h2)
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hleft | hq1
    · rcases mul_eq_zero.mp hleft with hcoef | hq2s
      · rcases mul_eq_zero.mp hcoef with h2I0 | h1B
        · exact (h2I h2I0).elim
        · exact sub_eq_zero.mp h1B
      · exact (hq2sq hq2s).elim
    · exact (h1 hq1).elim
  · intro hBeq
    rw [hBeq]
    simp

/-- `[countermodel_found]` Linearly birefringent optical fiber (`B = 2/3`) violates the
standard 3×3 Manakov zero-curvature identity at nonzero coupled modes. -/
theorem manakov_birefringent_two_thirds_nonzero
    (spectral q₁x q₂x q₁t q₂t q₁xx q₂xx : ℂ)
    (hB : birefringentResidual (2 / 3 : ℂ) 1 1 q₁t q₁xx = 0) :
    manakovCurvature spectral 1 1 (-star (1 : ℂ)) (-star (1 : ℂ))
        q₁x q₂x (-star q₁x) (-star q₂x)
        q₁t q₂t (-star q₁t) (-star q₂t)
        q₁xx q₂xx (-star q₁xx) (-star q₂xx) 0 1 ≠ 0 := by
  intro hzero
  have hflat :=
    (manakov_birefringent_flat_iff_B_eq_one spectral (2 / 3 : ℂ) 1 1
      q₁x q₂x q₁t q₂t q₁xx q₂xx one_ne_zero one_ne_zero hB).mp hzero
  norm_num at hflat

/-! ## 5. 1+1D Dirac Fierz Chiral Collapse vs. 3+1D `ℂ⁴` Countermodel -/

/-- Explicit 1+1D Dirac matrices (`γ⁰² = I`, `(γ¹)² = -I`, `γ⁰γ¹ = -γ¹γ⁰`). -/
def gamma0_2d : Mat2 := !![0, 1; 1, 0]
def gamma1_2d : Mat2 := !![0, -1; 1, 0]
def gamma5_2d : Mat2 := gamma0_2d * gamma1_2d

theorem clifford_2d_relations :
    gamma0_2d * gamma0_2d = 1 ∧
    gamma1_2d * gamma1_2d = -1 ∧
    gamma0_2d * gamma1_2d + gamma1_2d * gamma0_2d = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gamma0_2d, gamma1_2d]

/-- Bilinear expectation `(star ψ) ⬝ᵥ (gamma0_2d *ᵥ M *ᵥ ψ)`. -/
def diracBilinear2d (M : Mat2) (ψ : Fin 2 → ℂ) : ℂ :=
  dotProduct (star ψ) ((gamma0_2d * M).mulVec ψ)

/-- 1+1D vector and axial bilinear currents computed from explicit Clifford matrices. -/
def vec2d0 (ψ : Fin 2 → ℂ) : ℂ := diracBilinear2d gamma0_2d ψ
def vec2d1 (ψ : Fin 2 → ℂ) : ℂ := diracBilinear2d gamma1_2d ψ
def ax2d0 (ψ : Fin 2 → ℂ) : ℂ := diracBilinear2d (gamma0_2d * gamma5_2d) ψ
def ax2d1 (ψ : Fin 2 → ℂ) : ℂ := diracBilinear2d (gamma1_2d * gamma5_2d) ψ

theorem fierz_1p1d_vector_sq (ψ : Fin 2 → ℂ) :
    vec2d0 ψ ^ 2 - vec2d1 ψ ^ 2 =
      4 * (ψ 0 * star (ψ 0)) * (ψ 1 * star (ψ 1)) := by
  simp [vec2d0, vec2d1, diracBilinear2d, gamma0_2d, gamma1_2d, dotProduct,
    Matrix.mulVec, Fin.sum_univ_two]
  ring

theorem fierz_1p1d_axial_sq (ψ : Fin 2 → ℂ) :
    ax2d0 ψ ^ 2 - ax2d1 ψ ^ 2 =
      -(4 * (ψ 0 * star (ψ 0)) * (ψ 1 * star (ψ 1))) := by
  simp [ax2d0, ax2d1, diracBilinear2d, gamma0_2d, gamma1_2d, gamma5_2d, dotProduct,
    Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- In 1+1D, vector–vector and axial–axial squared currents cancel identically and
both collapse onto the single chiral scalar product `4 |ψ₀|² |ψ₁|²`. -/
theorem fierz_1p1d_vector_plus_axial_zero (ψ : Fin 2 → ℂ) :
    (vec2d0 ψ ^ 2 - vec2d1 ψ ^ 2) + (ax2d0 ψ ^ 2 - ax2d1 ψ ^ 2) = 0 := by
  rw [fierz_1p1d_vector_sq, fierz_1p1d_axial_sq]
  ring

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ

/-- Explicit 3+1D Weyl-basis Dirac matrices `γ⁰, γ¹, γ², γ³`. -/
def gamma0_4d : Mat4 :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0]

def gamma1_4d : Mat4 :=
  !![0, 0, 0, 1;
     0, 0, 1, 0;
     0, -1, 0, 0;
     -1, 0, 0, 0]

def gamma2_4d : Mat4 :=
  !![0, 0, 0, -Complex.I;
     0, 0, Complex.I, 0;
     0, Complex.I, 0, 0;
     -Complex.I, 0, 0, 0]

def gamma3_4d : Mat4 :=
  !![0, 0, 1, 0;
     0, 0, 0, -1;
     -1, 0, 0, 0;
     0, 1, 0, 0]

def diracBilinear4d (M : Mat4) (ψ : Fin 4 → ℂ) : ℂ :=
  dotProduct (star ψ) ((gamma0_4d * M).mulVec ψ)

def chiralLeftNormSq (ψ : Fin 4 → ℂ) : ℂ :=
  ψ 0 * star (ψ 0) + ψ 1 * star (ψ 1)

def chiralRightNormSq (ψ : Fin 4 → ℂ) : ℂ :=
  ψ 2 * star (ψ 2) + ψ 3 * star (ψ 3)

/-- `[countermodel_found]` Failure of the 1+1D Fierz collapse `V_μ V^μ = 4 ‖ψ_L‖² ‖ψ_R‖²`
in 3+1D: for `ψ = ![1, 0, 0, 1]`, `4 ‖ψ_L‖² ‖ψ_R‖² = 4` whereas `V_0² - V_1² - V_2² - V_3² = 0`. -/
theorem fierz_3p1d_chiral_collapse_countermodel :
    let ψ : Fin 4 → ℂ := ![1, 0, 0, 1]
    diracBilinear4d gamma0_4d ψ ^ 2 - diracBilinear4d gamma1_4d ψ ^ 2 -
        diracBilinear4d gamma2_4d ψ ^ 2 - diracBilinear4d gamma3_4d ψ ^ 2 = 0 ∧
      4 * chiralLeftNormSq ψ * chiralRightNormSq ψ ≠ 0 := by
  intro ψ
  have hv0 : diracBilinear4d gamma0_4d ψ = 2 := by
    simp [ψ, diracBilinear4d, gamma0_4d, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    norm_num
  have hv1 : diracBilinear4d gamma1_4d ψ = 0 := by
    simp [ψ, diracBilinear4d, gamma0_4d, gamma1_4d, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  have hv2 : diracBilinear4d gamma2_4d ψ = 0 := by
    simp [ψ, diracBilinear4d, gamma0_4d, gamma2_4d, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  have hv3 : diracBilinear4d gamma3_4d ψ = -2 := by
    simp [ψ, diracBilinear4d, gamma0_4d, gamma3_4d, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    norm_num
  constructor
  · rw [hv0, hv1, hv2, hv3]
    norm_num
  · simp [ψ, chiralLeftNormSq, chiralRightNormSq]

end InfoGeometry.Physics.AKNSManakovBirefringenceFierzObstruction
