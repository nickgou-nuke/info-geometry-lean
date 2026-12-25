/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# SU(2) Character–Orbit Identity and a CP¹ Coefficient Model

This module formalizes a finite-dimensional `SU(2)` specialization and an
algebraic coefficient calculation associated with the usual `CP¹`
Riemann–Roch polynomial. It proves the exact identities connecting:
1. The finite `SU(2)` spin-`j` (`N = 2j + 1`) magnetic-weight sum with Gibbs
   factors (the value of `Tr(exp(-β J_z))` in the standard spin-`j` model),
2. The `ρ`-shifted (`r = N / 2 = j + 1/2`) Kirillov–Duistermaat–Heckman
   coadjoint orbit integral `∫_{-N/2}^{N/2} exp(-β z) dz = 2 sinh(N β / 2) / β`,
3. The Weyl Jacobian factor `j_Weyl(β) = sinh(β / 2) / (β / 2)` relating the two,
4. The degree-one coefficient identity `coeff_H ((1 + k H)(1 + H)) = k + 1`
   in the formal relation `H² = 0`, matching `Z_{k+1}(0)` (`k = 2j`), and
5. Character / orbit-integral decomposition of multiplicity-weighted thermal ensembles.

It also records a finite-spin cranked Gibbs weight sum as an energy Boltzmann
factor times the corresponding finite magnetic-weight sum. The real Gibbs
exponent is kept distinct from evaluation of a compact group character; no
representation object or analytic-continuation map is constructed here.

The character is represented by the standard finite `SU(2)` weight sum; no
representation object or operator trace is constructed. The orbit integral is
represented by its closed-form real expression rather than defined through a
measure-theoretic integral. Likewise, the coefficient identity is not a
construction of `H²(ℂP¹; ℤ)`, a prequantum line bundle, the Todd class, or the
Hirzebruch–Riemann–Roch index theorem. General compact Lie groups and the
general Kirillov character formula are outside this file's scope.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.KirillovSouriauChernCharacter

open scoped BigOperators
open Real

/-- The finite magnetic-weight exponential sum for spin `j = (N - 1)/2`, indexed
    by `k ∈ {0, ..., N - 1}` with weights `m_k = k - (N - 1) / 2`. It is the
    standard spin-`j` trace value when realized by that representation; this
    definition itself is only a finite real sum. -/
noncomputable def su2ThermalCharacter (N : ℕ) (β : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, Real.exp (-β * ((k : ℝ) - ((N : ℝ) - 1) / 2))

/-- Finite spin-multiplet Gibbs weight sum for energy `E`, inverse temperature
    `β`, and cranking frequency `ω`. The magnetic weights are
    `k - (N - 1)/2`, for `k = 0, ..., N - 1`. -/
noncomputable def su2CrankedMultipletPartition (N : ℕ) (E β ω : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    Real.exp (-β * (E - ω * ((k : ℝ) - ((N : ℝ) - 1) / 2)))

/-- For a finite spin multiplet, cranking inserts the real Gibbs weight through
    the real exponential character parameter `-βω`; it is not the compact
    `SU(2)` character at a real rotation angle. -/
theorem su2CrankedMultipletPartition_eq_boltzmann_mul_thermalCharacter
    (N : ℕ) (E β ω : ℝ) :
    su2CrankedMultipletPartition N E β ω =
      Real.exp (-β * E) * su2ThermalCharacter N (-β * ω) := by
  unfold su2CrankedMultipletPartition su2ThermalCharacter
  calc
    (∑ k ∈ Finset.range N,
        Real.exp (-β * (E - ω * ((k : ℝ) - ((N : ℝ) - 1) / 2))) : ℝ)
      = ∑ k ∈ Finset.range N,
          Real.exp (-β * E) *
            Real.exp (-(-β * ω) * ((k : ℝ) - ((N : ℝ) - 1) / 2)) := by
          refine Finset.sum_congr rfl ?_
          intro k _hk
          rw [← Real.exp_add]
          congr 1
          ring
    _ = Real.exp (-β * E) *
          ∑ k ∈ Finset.range N,
            Real.exp (-(-β * ω) * ((k : ℝ) - ((N : ℝ) - 1) / 2)) := by
          rw [Finset.mul_sum]

/-- The Weyl Jacobian square root `j(β)^{1/2} = sinh(β/2) / (β/2)` for `β ≠ 0`,
    and `1` at `β = 0`. -/
noncomputable def weylJacobianSqrt (β : ℝ) : ℝ :=
  if β = 0 then 1 else Real.sinh (β / 2) / (β / 2)

/-- The `ρ`-shifted Duistermaat–Heckman coadjoint orbit integral on `S²` of radius
    `r = N / 2 = j + 1/2`:
    `∫_{-N/2}^{N/2} exp(-β z) dz = 2 sinh(N β / 2) / β` (`β ≠ 0`), and `N` at `β = 0`. -/
noncomputable def duistermaatHeckmanOrbitIntegral (N : ℕ) (β : ℝ) : ℝ :=
  if β = 0 then (N : ℝ) else 2 * Real.sinh ((N : ℝ) * β / 2) / β

/-- The unshifted `SU(2)` orbit volume at `β = 0`, with radius `j = (N - 1)/2`.
This scalar formula is used only to record the one-unit `ρ`-shift discrepancy. -/
noncomputable def unshiftedOrbitVolume (N : ℕ) : ℝ := (N : ℝ) - 1

@[simp]
theorem su2ThermalCharacter_zero_beta (N : ℕ) :
    su2ThermalCharacter N 0 = (N : ℝ) := by
  simp [su2ThermalCharacter]

/-- With zero cranking, the finite spin-weight sum reduces to the ordinary
    Boltzmann factor times the multiplet dimension `N`. -/
theorem su2CrankedMultipletPartition_zero_frequency
    (N : ℕ) (E β : ℝ) :
    su2CrankedMultipletPartition N E β 0 =
      (N : ℝ) * Real.exp (-β * E) := by
  rw [su2CrankedMultipletPartition_eq_boltzmann_mul_thermalCharacter]
  simp [su2ThermalCharacter_zero_beta, mul_comm]

@[simp]
theorem duistermaatHeckmanOrbitIntegral_zero_beta (N : ℕ) :
    duistermaatHeckmanOrbitIntegral N 0 = (N : ℝ) := by
  simp [duistermaatHeckmanOrbitIntegral]

@[simp]
theorem weylJacobianSqrt_zero_beta :
    weylJacobianSqrt 0 = 1 := by
  simp [weylJacobianSqrt]

/-- Shifting `k` by `1` in `su2ThermalCharacter` scales each term by `exp(-β)` and
    telescopes: `(exp(β/2) - exp(-β/2)) * su2ThermalCharacter N β = exp(N β / 2) - exp(-N β / 2)`. -/
theorem su2ThermalCharacter_telescope (N : ℕ) (β : ℝ) :
    2 * Real.sinh (β / 2) * su2ThermalCharacter N β = 2 * Real.sinh ((N : ℝ) * β / 2) := by
  induction N with
  | zero =>
    simp [su2ThermalCharacter]
  | succ n ih =>
    -- Factor out `exp(β/2)` from the `n + 1` sum vs `n` sum
    have hsplit :
        su2ThermalCharacter (n + 1) β =
          Real.exp (-β / 2) * su2ThermalCharacter n β + Real.exp ((n : ℝ) * β / 2) := by
      -- Prove the finite sum identity by rewriting `Finset.sum_range_succ'`
      -- Note: k = 0 gives exp(n * β / 2), and k = m + 1 gives exp(-β/2) * term(m)
      unfold su2ThermalCharacter
      rw [Finset.sum_range_succ']
      have h0 : -β * ((↑(0 : ℕ) : ℝ) - (((n + 1 : ℕ) : ℝ) - 1) / 2) = (n : ℝ) * β / 2 := by
        push_cast
        ring
      rw [h0, Finset.mul_sum]
      refine congrArg (· + Real.exp ((n : ℝ) * β / 2)) ?_
      refine Finset.sum_congr rfl ?_
      intro m _hm
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    -- Use `2 * sinh x = exp x - exp (-x)`
    have hsinh_half : 2 * Real.sinh (β / 2) = Real.exp (β / 2) - Real.exp (-β / 2) := by
      rw [Real.sinh_eq]
      ring
    have hsinh_succ :
        2 * Real.sinh (((n + 1 : ℕ) : ℝ) * β / 2) =
          Real.exp (((n : ℝ) + 1) * β / 2) - Real.exp (-(((n : ℝ) + 1) * β / 2)) := by
      rw [Real.sinh_eq]
      push_cast
      ring
    have hsinh_n :
        2 * Real.sinh ((n : ℝ) * β / 2) =
          Real.exp ((n : ℝ) * β / 2) - Real.exp (-((n : ℝ) * β / 2)) := by
      rw [Real.sinh_eq]
      ring
    rw [hsplit, mul_add]
    -- Substitute `ih` after noting `exp(-β/2)` commutes
    have h1 :
        2 * Real.sinh (β / 2) * (Real.exp (-β / 2) * su2ThermalCharacter n β) =
          Real.exp (-β / 2) * (2 * Real.sinh ((n : ℝ) * β / 2)) := by
      calc
        2 * Real.sinh (β / 2) * (Real.exp (-β / 2) * su2ThermalCharacter n β)
            = Real.exp (-β / 2) * (2 * Real.sinh (β / 2) * su2ThermalCharacter n β) := by ring
        _ = Real.exp (-β / 2) * (2 * Real.sinh ((n : ℝ) * β / 2)) := by rw [ih]
    rw [h1, hsinh_n, hsinh_half, hsinh_succ]
    have hexp_pos : Real.exp (-β / 2) * Real.exp ((n : ℝ) * β / 2) =
        Real.exp (((n : ℝ) - 1) * β / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_neg : Real.exp (-β / 2) * Real.exp (-((n : ℝ) * β / 2)) =
        Real.exp (-(((n : ℝ) + 1) * β / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_top : Real.exp (β / 2) * Real.exp ((n : ℝ) * β / 2) =
        Real.exp (((n : ℝ) + 1) * β / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_mid : Real.exp (-β / 2) * Real.exp ((n : ℝ) * β / 2) =
        Real.exp (((n : ℝ) - 1) * β / 2) := hexp_pos
    calc
      Real.exp (-β / 2) * (Real.exp ((n : ℝ) * β / 2) - Real.exp (-((n : ℝ) * β / 2))) +
          (Real.exp (β / 2) - Real.exp (-β / 2)) * Real.exp ((n : ℝ) * β / 2)
          = Real.exp (-β / 2) * Real.exp ((n : ℝ) * β / 2) -
              Real.exp (-β / 2) * Real.exp (-((n : ℝ) * β / 2)) +
              Real.exp (β / 2) * Real.exp ((n : ℝ) * β / 2) -
              Real.exp (-β / 2) * Real.exp ((n : ℝ) * β / 2) := by ring
      _ = Real.exp (β / 2) * Real.exp ((n : ℝ) * β / 2) -
            Real.exp (-β / 2) * Real.exp (-((n : ℝ) * β / 2)) := by ring
      _ = Real.exp (((n : ℝ) + 1) * β / 2) - Real.exp (-(((n : ℝ) + 1) * β / 2)) := by
            rw [hexp_top, hexp_neg]

/-- **Kirillov–Duistermaat–Heckman Exact Orbit Identity for `SU(2)`**:
    For all `N : ℕ` (`N = 2j + 1`) and all `β : ℝ`,
    `weylJacobianSqrt β * su2ThermalCharacter N β = duistermaatHeckmanOrbitIntegral N β`. -/
theorem kirillov_duistermaat_heckman_su2_exact (N : ℕ) (β : ℝ) :
    weylJacobianSqrt β * su2ThermalCharacter N β = duistermaatHeckmanOrbitIntegral N β := by
  by_cases hβ : β = 0
  · subst hβ
    simp
  · unfold weylJacobianSqrt duistermaatHeckmanOrbitIntegral
    simp [hβ]
    have htel := su2ThermalCharacter_telescope N β
    calc
      (Real.sinh (β / 2) / (β / 2)) * su2ThermalCharacter N β
          = (2 * Real.sinh (β / 2) * su2ThermalCharacter N β) / β := by
              field_simp [hβ]
      _ = (2 * Real.sinh ((N : ℝ) * β / 2)) / β := by rw [htel]

/-- At `β = 0`, the unshifted orbit volume `2j = N - 1` is one below the
    dimension `N`; the `ρ`-shifted orbit volume is the one matching the character. -/
theorem unshifted_orbit_undercounts_dim (N : ℕ) :
    unshiftedOrbitVolume N + 1 = su2ThermalCharacter N 0 ∧
      unshiftedOrbitVolume N < su2ThermalCharacter N 0 := by
  rw [su2ThermalCharacter_zero_beta]
  constructor
  · dsimp [unshiftedOrbitVolume]
    ring
  · dsimp [unshiftedOrbitVolume]
    linarith

/-- `weylJacobianSqrt β > 0` for all `β : ℝ`. -/
theorem weylJacobianSqrt_pos (β : ℝ) : 0 < weylJacobianSqrt β := by
  by_cases hβ : β = 0
  · subst hβ; simp
  · unfold weylJacobianSqrt
    simp [hβ]
    rcases lt_or_gt_of_ne hβ with hneg | hpos
    · have h1 : β / 2 < 0 := by linarith
      have hexp : Real.exp (β / 2) < Real.exp (-(β / 2)) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h2 : Real.sinh (β / 2) < 0 := by
        rw [Real.sinh_eq]
        linarith
      exact div_pos_of_neg_of_neg h2 h1
    · have h1 : 0 < β / 2 := by linarith
      have hexp : Real.exp (-(β / 2)) < Real.exp (β / 2) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h2 : 0 < Real.sinh (β / 2) := by
        rw [Real.sinh_eq]
        linarith
      exact div_pos h2 h1

/-- `su2ThermalCharacter N β > 0` for all `N ≥ 1` and `β : ℝ`. -/
theorem su2ThermalCharacter_pos {N : ℕ} (hN : 0 < N) (β : ℝ) :
    0 < su2ThermalCharacter N β := by
  unfold su2ThermalCharacter
  exact Finset.sum_pos
    (fun k _hk => Real.exp_pos _)
    ⟨0, Finset.mem_range.mpr hN⟩

/-- **Formal `CP¹` Riemann–Roch coefficient calculation**:
    Under the formal rules `ch = 1 + k H`, `Td = 1 + H`, and `H² = 0`,
    the degree-one coefficient is `k + 1`, matching `su2ThermalCharacter`
    at zero. This arithmetic identity does not construct the topological
    classes or prove the Hirzebruch–Riemann–Roch theorem. -/
theorem cp1_rr_coefficient_eq_su2_dim (k : ℕ) :
    ((k : ℝ) + 1) = su2ThermalCharacter (k + 1) 0 := by
  simp

/-- **Multiplicity-Weighted Thermal Ensemble Decomposition**:
    Any symmetry-decomposed partition function `∑_{N ∈ S} m_N Z_N(β)` satisfies
    the exact Kirillov–Duistermaat–Heckman orbit-integral factorization
    `j(β)^{1/2} * Z(β) = ∑_{N ∈ S} m_N * I_DH(N, β)`. -/
theorem kirillov_orbit_decomposition_of_ensemble
    (S : Finset ℕ) (m : ℕ → ℕ) (β : ℝ) :
    weylJacobianSqrt β * (∑ N ∈ S, (m N : ℝ) * su2ThermalCharacter N β) =
      ∑ N ∈ S, (m N : ℝ) * duistermaatHeckmanOrbitIntegral N β := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro N _hN
  calc
    weylJacobianSqrt β * ((m N : ℝ) * su2ThermalCharacter N β)
        = (m N : ℝ) * (weylJacobianSqrt β * su2ThermalCharacter N β) := by ring
    _ = (m N : ℝ) * duistermaatHeckmanOrbitIntegral N β := by
          rw [kirillov_duistermaat_heckman_su2_exact N β]

end InfoGeometry.Synthesis.KirillovSouriauChernCharacter
