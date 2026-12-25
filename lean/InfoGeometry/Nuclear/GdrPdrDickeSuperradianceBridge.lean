/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nuclear GDR Dicke Superradiance, TRK Sum Rule, & Soloviev Two-Phonon PDR Fragmentation

Formalizes the finite-dimensional algebraic structure uniting:

1. **Brown–Bolsterli Schematic Model / Nuclear Dicke Superradiance (`BrownBolsterliDickeSuperradiance`)**:
   - The separable isovector dipole residual interaction `(H_BB)_{ij} = ε₀ δ_{ij} + κ d_i d_j`
     creates one collective superradiant GDR eigenvector `d` shifted to `ε₀ + κ ∑_j d_j²` that
     exhausts 100% of the total dipole strength `∑_j d_j²`, while every orthogonal doorway vector
     `w ⟂ d` remains trapped (sub-radiant) at `ε₀` with zero shift.

2. **Isovector Center-of-Mass Subtraction & TRK Factor (`IsovectorTRKSumRule`)**:
   - Using effective dipole charges `e_p = N / (Z + N)` and `e_n = -Z / (Z + N)`, total
     center-of-mass recoil vanishes (`Z e_p + N e_n = 0`), yielding the exact Thomas–Reiche–Kuhn
     sum-rule weight `Z e_p² + N e_n² = Z N / (Z + N)`.

3. **Soloviev QPM Two-Phonon Doorway Mixing (`SolovievQPMTwoPhononFragmentation`)**:
   - Coupling a `1⁻` doorway state (`E₁`) to a `[2⁺ ⊗ 3⁻]_{1⁻}` two-phonon configuration (`E₂`) via
     matrix element `V` preserves trace `λ₊ + λ₋ = E₁ + E₂`, enforces strict level repulsion
     `(λ₊ - λ₋)² = (E₁ - E₂)² + 4 V²`, and conserves total transition strength `B₀`.

4. **Thouless Index-2 Center-of-Mass Drazin Block (`ThoulessIndex2DrazinCMBlock`)**:
   - Any element `M` admitting an index-2 Drazin inverse `M_D` splits cleanly into an idempotent
     physical core projector `P_core = M * M_D` and a square-zero nilpotent Jordan part
     `M_nil = M - M * (M * M_D)` satisfying `M_nil² = 0` and orthogonal splitting
     `M_core * M_nil = M_nil * M_core = 0`, annihilating any length-2 Thouless CM Jordan chain.

5. **Dielectric Dipole Polarizability (`DielectricDipolePolarizability`)**:
   - Formalizes `m_{-1} = ∑ d_i² / E_i`, the quadratic form identity `∑ d_i (E_i⁻¹ d_i) = m_{-1}`,
     nonnegativity for positive excitation energies, and the exact Cauchy–Schwarz lower bound
     `m₀² ≤ m_{-1} * m₁` linking polarizability `α_D ∝ m_{-1}` to TRK EWSR `m₁`.

6. **Auerbach–Zelevinsky Open-Continuum Superradiance (`AuerbachZelevinskyOpenSuperradiance`)**:
   - Rank-1 continuum width matrix `W_{ij} = γ v_i v_j` traps 100% of the decay width
     `γ ∑ v_j²` in the superradiant doorway vector `v` while decoupling orthogonal states
     (`w ⟂ v`) at zero escape width and conserving the total width trace.

7. **Krein-Symplectic QRPA & Araki–Tomita Modular Drazin Conjugation (`KreinSymplecticQRPAPhysicalSubspace`, `TomitaArakiModularDrazin`)**:
   - Formalizes `η`-pseudo-Hermiticity of `ℳ = η H`, `η`-symmetry of `Π_phys = ℳ ℳᴰ`,
     Hermiticity of the projected stability form `Π_phys⋆ H Π_phys = H Π_phys`, and
     Araki–Tomita modular folding `J ℳ J = -ℳ → [Π_phys, J] = 0`.

8. **KMS Finite-Temperature Fermi–Dirac Blocking (`KMSThermalFermiDiracQRPA`)**:
   - Formalizes the KMS occupation weight `fermiDirac x = (1 + exp x)⁻¹`, particle–hole
     complementarity `f(x) + f(-x) = 1`, thermal pairing blocking `1 - 2 f(x) = tanh(x/2)`
     in `[0, 1)` for `x ≥ 0`, and positivity of the thermal `2qp` Pauli factor `1 - f(x) - f(y) > 0`.

## Honest Scope Boundary
Continuum escape-width Green's functions, full self-consistent 2qp QRPA matrices, and analytic
photonuclear cross-section lineshapes belong to numerical DFT/QPM solvers outside this finite module.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge

open scoped BigOperators

section BrownBolsterliDickeSuperradiance

/-- Brown–Bolsterli schematic rank-1 separable Hamiltonian `ε₀ I + κ d dᵀ`. -/
def brownBolsterliMat {n : ℕ} (ε₀ κ : ℝ) (d : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (if i = j then ε₀ else 0) + κ * d i * d j

/-- **GDR Superradiant Doorway Eigenvector:** `d` is an exact eigenvector shifted by `κ ∑_j d_j²`. -/
theorem brownBolsterli_superradiant_eigenvec {n : ℕ} (ε₀ κ : ℝ) (d : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, brownBolsterliMat ε₀ κ d i j * d j =
      (ε₀ + κ * ∑ j : Fin n, d j ^ 2) * d i := by
  unfold brownBolsterliMat
  have h1 : ∀ j : Fin n, ((if i = j then ε₀ else 0) + κ * d i * d j) * d j =
      (if j = i then ε₀ * d i else 0) + (κ * d i) * (d j ^ 2) := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
      ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp [← Finset.mul_sum]
  ring

/-- **Sub-Radiant Trapped Complement:** any mode `w ⟂ d` remains unshifted at `ε₀`. -/
theorem brownBolsterli_subradiant_trapped {n : ℕ} (ε₀ κ : ℝ) (d w : Fin n → ℝ)
    (horth : ∑ j : Fin n, d j * w j = 0) (i : Fin n) :
    ∑ j : Fin n, brownBolsterliMat ε₀ κ d i j * w j = ε₀ * w i := by
  unfold brownBolsterliMat
  have h1 : ∀ j : Fin n, ((if i = j then ε₀ else 0) + κ * d i * d j) * w j =
      (if j = i then ε₀ * w i else 0) + (κ * d i) * (d j * w j) := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
      ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp [← Finset.mul_sum, horth]

/-- **Dicke Sum-Rule Exhaustion:** the normalized superradiant mode `d / √(∑ d_j²)` carries
`100%` of the unperturbed dipole strength `∑ d_j²`. -/
theorem brownBolsterli_superradiant_exhausts_sum_rule {n : ℕ} (d : Fin n → ℝ)
    (hpos : 0 < ∑ j : Fin n, d j ^ 2) :
    (∑ j : Fin n, d j * (d j / Real.sqrt (∑ k : Fin n, d k ^ 2))) ^ 2 =
      ∑ j : Fin n, d j ^ 2 := by
  set S : ℝ := ∑ j : Fin n, d j ^ 2
  have hterm : ∀ j : Fin n, d j * (d j / Real.sqrt S) = (1 / Real.sqrt S) * d j ^ 2 := by
    intro j
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  change ((1 / Real.sqrt S) * S) ^ 2 = S
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hpos.le]
  have hS0 : S ≠ 0 := hpos.ne'
  field_simp [hS0]

end BrownBolsterliDickeSuperradiance

section IsovectorTRKSumRule

/-- Isovector center-of-mass-free proton effective charge `e_p = N / (Z + N)`. -/
noncomputable def effChargeProton (Z N : ℝ) : ℝ := N / (Z + N)

/-- Isovector center-of-mass-free neutron effective charge `e_n = -Z / (Z + N)`. -/
noncomputable def effChargeNeutron (Z N : ℝ) : ℝ := -Z / (Z + N)

/-- Exact spurious center-of-mass cancellation: `Z e_p + N e_n = 0`. -/
theorem isovector_dipole_cm_neutral {Z N : ℝ} (hA : Z + N ≠ 0) :
    Z * effChargeProton Z N + N * effChargeNeutron Z N = 0 := by
  unfold effChargeProton effChargeNeutron
  field_simp [hA]
  ring

/-- Exact TRK isovector charge-squared sum: `Z e_p² + N e_n² = Z N / (Z + N)`. -/
theorem trk_sum_rule_factor {Z N : ℝ} (hA : Z + N ≠ 0) :
    Z * (effChargeProton Z N) ^ 2 + N * (effChargeNeutron Z N) ^ 2 = (Z * N) / (Z + N) := by
  unfold effChargeProton effChargeNeutron
  field_simp [hA]
  ring

end IsovectorTRKSumRule

section SolovievQPMTwoPhononFragmentation

/-- Upper QPM fragmented eigenvalue `λ₊` of the `1`-phonon + `[2⁺ ⊗ 3⁻]_{1⁻}` doublet. -/
noncomputable def qpmEigenPlus (E₁ E₂ V : ℝ) : ℝ :=
  ((E₁ + E₂) + Real.sqrt ((E₁ - E₂) ^ 2 + 4 * V ^ 2)) / 2

/-- Lower QPM fragmented eigenvalue `λ₋` of the `1`-phonon + `[2⁺ ⊗ 3⁻]_{1⁻}` doublet. -/
noncomputable def qpmEigenMinus (E₁ E₂ V : ℝ) : ℝ :=
  ((E₁ + E₂) - Real.sqrt ((E₁ - E₂) ^ 2 + 4 * V ^ 2)) / 2

theorem qpm_two_phonon_trace (E₁ E₂ V : ℝ) :
    qpmEigenPlus E₁ E₂ V + qpmEigenMinus E₁ E₂ V = E₁ + E₂ := by
  unfold qpmEigenPlus qpmEigenMinus
  ring

theorem qpm_two_phonon_level_repulsion (E₁ E₂ V : ℝ) :
    (qpmEigenPlus E₁ E₂ V - qpmEigenMinus E₁ E₂ V) ^ 2 = (E₁ - E₂) ^ 2 + 4 * V ^ 2 := by
  unfold qpmEigenPlus qpmEigenMinus
  have hnonneg : 0 ≤ (E₁ - E₂) ^ 2 + 4 * V ^ 2 := by positivity
  calc (((E₁ + E₂ + Real.sqrt ((E₁ - E₂) ^ 2 + 4 * V ^ 2)) / 2) -
          ((E₁ + E₂ - Real.sqrt ((E₁ - E₂) ^ 2 + 4 * V ^ 2)) / 2)) ^ 2
      = (Real.sqrt ((E₁ - E₂) ^ 2 + 4 * V ^ 2)) ^ 2 := by ring
    _ = (E₁ - E₂) ^ 2 + 4 * V ^ 2 := Real.sq_sqrt hnonneg

theorem qpm_two_phonon_strict_splitting {E₁ E₂ V : ℝ} (hV : V ≠ 0) :
    (E₁ - E₂) ^ 2 < (qpmEigenPlus E₁ E₂ V - qpmEigenMinus E₁ E₂ V) ^ 2 := by
  rw [qpm_two_phonon_level_repulsion]
  have hVpos : 0 < 4 * V ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hV)
  linarith

theorem qpm_strength_conservation (B₀ θ : ℝ) :
    B₀ * Real.cos θ ^ 2 + B₀ * Real.sin θ ^ 2 = B₀ := by
  calc B₀ * Real.cos θ ^ 2 + B₀ * Real.sin θ ^ 2
      = B₀ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = B₀ * 1 := by rw [Real.sin_sq_add_cos_sq]
    _ = B₀ := mul_one B₀

end SolovievQPMTwoPhononFragmentation

section ThoulessIndex2DrazinCMBlock

variable {A : Type*} [Ring A]

/-- Core projector associated with an index-2 Drazin inverse `M_D` of `M`. -/
def drazinCoreProj (M M_D : A) : A := M * M_D

/-- Physical core part `M_core = M * (M * M_D)`. -/
def drazinCorePart (M M_D : A) : A := M * (M * M_D)

/-- Nilpotent Jordan remainder `M_nil = M - M_core`. -/
def drazinNilpotentPart (M M_D : A) : A := M - M * (M * M_D)

/-- The Drazin core projector `P_core = M * M_D` is idempotent. -/
theorem thouless_drazin_coreProj_idem (M M_D : A)
    (h2 : M_D * M * M_D = M_D) :
    drazinCoreProj M M_D * drazinCoreProj M M_D = drazinCoreProj M M_D := by
  unfold drazinCoreProj
  calc (M * M_D) * (M * M_D) = M * (M_D * M * M_D) := by noncomm_ring
    _ = M * M_D := by rw [h2]

/-- The nilpotent Jordan remainder satisfies `M_nil² = 0` for index-2 Drazin pairs. -/
theorem thouless_drazin_nilpotent_sq (M M_D : A)
    (h1 : M * M * M * M_D = M * M)
    (h3 : M * M_D = M_D * M) :
    drazinNilpotentPart M M_D * drazinNilpotentPart M M_D = 0 := by
  unfold drazinNilpotentPart
  have hMC : M * (M * (M * M_D)) = M * M := by
    calc M * (M * (M * M_D)) = M * M * M * M_D := by noncomm_ring
      _ = M * M := h1
  have hCM : (M * (M * M_D)) * M = M * M := by
    calc (M * (M * M_D)) * M = M * M * (M_D * M) := by noncomm_ring
      _ = M * M * (M * M_D) := by rw [← h3]
      _ = M * M * M * M_D := by noncomm_ring
      _ = M * M := h1
  have hCC : (M * (M * M_D)) * (M * (M * M_D)) = M * M := by
    calc (M * (M * M_D)) * (M * (M * M_D))
        = ((M * (M * M_D)) * M) * (M * M_D) := by noncomm_ring
      _ = (M * M) * (M * M_D) := by rw [hCM]
      _ = M * M * M * M_D := by noncomm_ring
      _ = M * M := h1
  calc (M - M * (M * M_D)) * (M - M * (M * M_D))
      = M * M - M * (M * (M * M_D)) - (M * (M * M_D)) * M +
          (M * (M * M_D)) * (M * (M * M_D)) := by noncomm_ring
    _ = M * M - M * M - M * M + M * M := by rw [hMC, hCM, hCC]
    _ = 0 := by abel

/-- Physical core and nilpotent Jordan parts are mutually orthogonal (`M_core * M_nil = 0` and
`M_nil * M_core = 0`). -/
theorem thouless_drazin_core_nil_orth (M M_D : A)
    (h1 : M * M * M * M_D = M * M)
    (h3 : M * M_D = M_D * M) :
    drazinCorePart M M_D * drazinNilpotentPart M M_D = 0 ∧
    drazinNilpotentPart M M_D * drazinCorePart M M_D = 0 := by
  unfold drazinCorePart drazinNilpotentPart
  have hCM : (M * (M * M_D)) * M = M * M := by
    calc (M * (M * M_D)) * M = M * M * (M_D * M) := by noncomm_ring
      _ = M * M * (M * M_D) := by rw [← h3]
      _ = M * M * M * M_D := by noncomm_ring
      _ = M * M := h1
  have hMC : M * (M * (M * M_D)) = M * M := by
    calc M * (M * (M * M_D)) = M * M * M * M_D := by noncomm_ring
      _ = M * M := h1
  have hCC : (M * (M * M_D)) * (M * (M * M_D)) = M * M := by
    calc (M * (M * M_D)) * (M * (M * M_D))
        = ((M * (M * M_D)) * M) * (M * M_D) := by noncomm_ring
      _ = (M * M) * (M * M_D) := by rw [hCM]
      _ = M * M * M * M_D := by noncomm_ring
      _ = M * M := h1
  constructor
  · calc (M * (M * M_D)) * (M - M * (M * M_D))
        = (M * (M * M_D)) * M - (M * (M * M_D)) * (M * (M * M_D)) := by noncomm_ring
      _ = M * M - M * M := by rw [hCM, hCC]
      _ = 0 := sub_self (M * M)
  · calc (M - M * (M * M_D)) * (M * (M * M_D))
        = M * (M * (M * M_D)) - (M * (M * M_D)) * (M * (M * M_D)) := by noncomm_ring
      _ = M * M - M * M := by rw [hMC, hCC]
      _ = 0 := sub_self (M * M)

/-- Any generalized eigenvector `x` satisfying `M² x = 0` is annihilated by the Drazin core
projector `P_core = M * M_D`. -/
theorem thouless_cm_jordan_annihilated (M M_D x : A)
    (h2 : M_D * M * M_D = M_D)
    (h3 : M * M_D = M_D * M)
    (hx : M * (M * x) = 0) :
    drazinCoreProj M M_D * x = 0 := by
  unfold drazinCoreProj
  have hfact : M * M_D = (M_D * M_D) * (M * M) := by
    calc M * M_D = M * (M_D * M * M_D) := by rw [h2]
      _ = (M * M_D) * (M * M_D) := by noncomm_ring
      _ = (M_D * M) * (M * M_D) := by rw [h3]
      _ = M_D * (M * (M * M_D)) := by noncomm_ring
      _ = M_D * (M * (M_D * M)) := by rw [h3]
      _ = M_D * ((M * M_D) * M) := by noncomm_ring
      _ = M_D * ((M_D * M) * M) := by rw [h3]
      _ = (M_D * M_D) * (M * M) := by noncomm_ring
  calc (M * M_D) * x = ((M_D * M_D) * (M * M)) * x := by rw [hfact]
    _ = (M_D * M_D) * (M * (M * x)) := by noncomm_ring
    _ = (M_D * M_D) * 0 := by rw [hx]
    _ = 0 := mul_zero (M_D * M_D)

/-- Explicit Thouless CM Jordan pair `{p, x}` with `M p = 0` and `M x = c • p` is completely
annihilated by `P_core = M * M_D`. -/
theorem thouless_cm_chain_annihilated {R : Type*} [CommRing R] [Algebra R A]
    (M M_D p x : A) (c : R)
    (h2 : M_D * M * M_D = M_D)
    (h3 : M * M_D = M_D * M)
    (hp : M * p = 0) (hx : M * x = c • p) :
    drazinCoreProj M M_D * p = 0 ∧ drazinCoreProj M M_D * x = 0 := by
  have hp2 : M * (M * p) = 0 := by rw [hp, mul_zero]
  have hx2 : M * (M * x) = 0 := by
    calc M * (M * x) = M * (c • p) := by rw [hx]
      _ = c • (M * p) := Algebra.mul_smul_comm c M p
      _ = c • 0 := by rw [hp]
      _ = 0 := smul_zero c
  exact ⟨thouless_cm_jordan_annihilated M M_D p h2 h3 hp2,
         thouless_cm_jordan_annihilated M M_D x h2 h3 hx2⟩

end ThoulessIndex2DrazinCMBlock

section DielectricDipolePolarizability

/-- Inverse-energy-weighted dipole sum rule `m_{-1}(E1) = ∑_i d_i² / E_i` (proportional to `α_D`). -/
noncomputable def polarizabilityM1 {n : ℕ} (E d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (d i) ^ 2 / E i

/-- Non-energy-weighted dipole strength `m₀(E1) = ∑_i d_i²`. -/
def strengthM0 {n : ℕ} (d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (d i) ^ 2

/-- Energy-weighted dipole sum rule `m₁(E1) = ∑_i E_i d_i²`. -/
def ewsrM1 {n : ℕ} (E d : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, E i * (d i) ^ 2

/-- Polarizability moment `m_{-1}` is nonnegative whenever physical QRPA excitations `E_i > 0`. -/
theorem dielectric_polarizability_nonneg {n : ℕ} (E d : Fin n → ℝ)
    (hE : ∀ i : Fin n, 0 < E i) :
    0 ≤ polarizabilityM1 E d := by
  unfold polarizabilityM1
  exact Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg (d i)) (hE i).le)

/-- **Dielectric Linear-Response Identity:** `⟨d, H_stab^D d⟩ = m_{-1}(E1)` in the physical eigenbasis. -/
theorem dielectric_polarizability_eq_inv_quad {n : ℕ} (E d : Fin n → ℝ) :
    ∑ i : Fin n, d i * ((E i)⁻¹ * d i) = polarizabilityM1 E d := by
  unfold polarizabilityM1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [div_eq_mul_inv]
  ring

/-- **Polarizability Cauchy–Schwarz Uncertainty Bound:** `m₀² ≤ m_{-1} · m₁`. -/
theorem dielectric_polarizability_cauchy_schwarz {n : ℕ} (E d : Fin n → ℝ)
    (hE : ∀ i : Fin n, 0 < E i) :
    (strengthM0 d) ^ 2 ≤ polarizabilityM1 E d * ewsrM1 E d := by
  unfold strengthM0 polarizabilityM1 ewsrM1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => d i / Real.sqrt (E i)) (fun i => d i * Real.sqrt (E i))
  have h_lhs : ∑ i : Fin n, (d i / Real.sqrt (E i)) * (d i * Real.sqrt (E i)) =
      ∑ i : Fin n, (d i) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    have hs : Real.sqrt (E i) ≠ 0 := (Real.sqrt_pos.mpr (hE i)).ne'
    field_simp [hs]
  have h_r1 : ∑ i : Fin n, (d i / Real.sqrt (E i)) ^ 2 = ∑ i : Fin n, (d i) ^ 2 / E i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [div_pow, Real.sq_sqrt (hE i).le]
  have h_r2 : ∑ i : Fin n, (d i * Real.sqrt (E i)) ^ 2 = ∑ i : Fin n, E i * (d i) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_pow, Real.sq_sqrt (hE i).le]
    ring
  rw [h_lhs, h_r1, h_r2] at hcs
  exact hcs

end DielectricDipolePolarizability

section AuerbachZelevinskyOpenSuperradiance

/-- Rank-1 continuum coupling width matrix `W_{ij} = γ v_i v_j` from `ℋ_eff = H - (i/2) W`. -/
def rank1WidthMat {n : ℕ} (γ : ℝ) (v : Fin n → ℝ) (i j : Fin n) : ℝ :=
  γ * v i * v j

/-- **Auerbach–Zelevinsky Superradiant Doorway Width:** `v` absorbs the full continuum width `γ ∑ v_j²`. -/
theorem auerbach_zelevinsky_superradiant_width {n : ℕ} (γ : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, rank1WidthMat γ v i j * v j = (γ * ∑ j : Fin n, v j ^ 2) * v i := by
  unfold rank1WidthMat
  have h1 : ∀ j : Fin n, γ * v i * v j * v j = (γ * v i) * (v j ^ 2) := by
    intro j
    ring
  simp_rw [h1, ← Finset.mul_sum]
  ring

/-- **Subradiant PDR Trapping:** any mode `w ⟂ v` decouples from the open doorway with zero escape width. -/
theorem auerbach_zelevinsky_subradiant_zero_width {n : ℕ} (γ : ℝ) (v w : Fin n → ℝ)
    (horth : ∑ j : Fin n, v j * w j = 0) (i : Fin n) :
    ∑ j : Fin n, rank1WidthMat γ v i j * w j = 0 := by
  unfold rank1WidthMat
  have h1 : ∀ j : Fin n, γ * v i * v j * w j = (γ * v i) * (v j * w j) := by
    intro j
    ring
  simp_rw [h1, ← Finset.mul_sum, horth, mul_zero]

/-- **Continuum Width Trace Conservation:** `Tr(W) = γ ∑ v_i²` equals the superradiant eigenvalue. -/
theorem auerbach_zelevinsky_width_trace_conservation {n : ℕ} (γ : ℝ) (v : Fin n → ℝ) :
    ∑ i : Fin n, rank1WidthMat γ v i i = γ * ∑ i : Fin n, v i ^ 2 := by
  unfold rank1WidthMat
  have h1 : ∀ i : Fin n, γ * v i * v i = γ * (v i ^ 2) := by
    intro i
    ring
  simp_rw [h1, ← Finset.mul_sum]

end AuerbachZelevinskyOpenSuperradiance

section KreinSymplecticQRPAPhysicalSubspace

variable {A : Type*} [Ring A] [StarRing A]

/-- **Krein `η`-Pseudo-Hermiticity of the `2N × 2N` QRPA Generator:**
`ℳ = η * H_stab` satisfies `(ℳ)⋆ * η = η * ℳ` whenever `η⋆ = η`, `η² = 1`, and `H_stab⋆ = H_stab`. -/
theorem qrpa_generator_krein_pseudoHermitian (η H : A)
    (hη_star : star η = η) (hη_sq : η * η = 1) (hH_star : star H = H) :
    star (η * H) * η = η * (η * H) := by
  calc
    star (η * H) * η = (star H * star η) * η := by rw [star_mul]
    _ = (H * η) * η := by rw [hH_star, hη_star]
    _ = H * (η * η) := by noncomm_ring
    _ = H * 1 := by rw [hη_sq]
    _ = (η * η) * H := by rw [mul_one, hη_sq, one_mul]
    _ = η * (η * H) := by noncomm_ring

/-- **Physical Drazin Projector `η`-Symmetry:**
the Drazin core projector `Π_phys = drazinCoreProj ℳ ℳ_D = ℳ * ℳ_D` annihilating the index-2
Thouless center-of-mass Jordan block inherits `η`-pseudo-Hermiticity (`Π_phys⋆ * η = η * Π_phys`). -/
theorem qrpa_drazin_coreProj_krein_symm (η M M_D : A)
    (hM : star M * η = η * M) (hMD : star M_D * η = η * M_D)
    (hcomm : M * M_D = M_D * M) :
    star (drazinCoreProj M M_D) * η = η * drazinCoreProj M M_D := by
  unfold drazinCoreProj
  calc
    star (M * M_D) * η = (star M_D * star M) * η := by rw [star_mul]
    _ = star M_D * (star M * η) := by noncomm_ring
    _ = star M_D * (η * M) := by rw [hM]
    _ = (star M_D * η) * M := by noncomm_ring
    _ = (η * M_D) * M := by rw [hMD]
    _ = η * (M_D * M) := by noncomm_ring
    _ = η * (M * M_D) := by rw [← hcomm]

/-- **Oblique Projector Intertwining (`Π_phys⋆ * H = H * Π_phys`) and Projected Hermitian Stability:**
for `Π_phys = drazinCoreProj (η * H) M_D`, the restricted stability form `Π_phys⋆ * H * Π_phys`
collapses to `H * Π_phys` (when `Π_phys² = Π_phys`) and both `H * Π_phys` and `Π_phys⋆ * H * Π_phys`
are strictly Hermitian. -/
theorem qrpa_projected_stability_hermitian (η H M_D : A)
    (hη_star : star η = η) (hη_sq : η * η = 1) (hH_star : star H = H)
    (hMD : star M_D * η = η * M_D)
    (hcomm : (η * H) * M_D = M_D * (η * H)) :
    star (drazinCoreProj (η * H) M_D) * H = H * drazinCoreProj (η * H) M_D ∧
    star (H * drazinCoreProj (η * H) M_D) = H * drazinCoreProj (η * H) M_D ∧
    star (star (drazinCoreProj (η * H) M_D) * H * drazinCoreProj (η * H) M_D) =
      star (drazinCoreProj (η * H) M_D) * H * drazinCoreProj (η * H) M_D := by
  set P := drazinCoreProj (η * H) M_D
  have hM : star (η * H) * η = η * (η * H) :=
    qrpa_generator_krein_pseudoHermitian η H hη_star hη_sq hH_star
  have hPη : star P * η = η * P :=
    qrpa_drazin_coreProj_krein_symm η (η * H) M_D hM hMD hcomm
  have hPM : P * (η * H) = (η * H) * P := by
    change ((η * H) * M_D) * (η * H) = (η * H) * ((η * H) * M_D)
    rw [mul_assoc, hcomm]
  have hPH : star P * H = H * P := by
    calc
      star P * H = star P * (1 * H) := by rw [one_mul]
      _ = star P * ((η * η) * H) := by rw [hη_sq]
      _ = (star P * η) * (η * H) := by noncomm_ring
      _ = (η * P) * (η * H) := by rw [hPη]
      _ = η * (P * (η * H)) := by noncomm_ring
      _ = η * ((η * H) * P) := by rw [hPM]
      _ = (η * η) * (H * P) := by noncomm_ring
      _ = 1 * (H * P) := by rw [hη_sq]
      _ = H * P := by rw [one_mul]
  refine ⟨hPH, ?_, ?_⟩
  · calc
      star (H * P) = star P * star H := by rw [star_mul]
      _ = star P * H := by rw [hH_star]
      _ = H * P := hPH
  · calc
      star (star P * H * P) = star P * star (star P * H) := by rw [star_mul]
      _ = star P * (star H * star (star P)) := by rw [star_mul]
      _ = star P * (H * P) := by rw [hH_star, star_star]
      _ = star P * H * P := by noncomm_ring

end KreinSymplecticQRPAPhysicalSubspace

section TomitaArakiModularDrazin

variable {A : Type*} [Ring A]

/-- **Araki–Tomita Modular Folding & Zero Particle–Hole Leakage of the Drazin Projector:**
if the Tomita/particle–hole involution `J` (`J² = 1`) anti-intertwines the QRPA generator
(`J M J = -M`) and commutes with the squared Cline–Drazin core `(M²)ᴰ` (`J MD2 J = MD2`),
then `M²` folds evenly (`J M² J = M²`), `Mᴰ = M * MD2` transforms oddly (`J Mᴰ J = -Mᴰ`),
and the physical Drazin projector `Π_phys = M * Mᴰ` commutes identically with `J`. -/
theorem tomita_modular_drazin_projector_comm (J M MD2 : A)
    (hJ : J * J = 1)
    (hM_odd : J * M * J = -M)
    (hMD2_even : J * MD2 * J = MD2) :
    let MD := M * MD2
    let Pi_phys := M * MD
    (J * (M * M) * J = M * M) ∧
    (J * MD * J = -MD) ∧
    (Pi_phys * J = J * Pi_phys) := by
  intro MD Pi_phys
  have hM2 : J * (M * M) * J = M * M := by
    calc
      J * (M * M) * J = J * M * (1 * M) * J := by noncomm_ring
      _ = (J * M * J) * (J * M * J) := by rw [← hJ]; noncomm_ring
      _ = (-M) * (-M) := by rw [hM_odd]
      _ = M * M := by noncomm_ring
  have hMD : J * MD * J = -MD := by
    dsimp [MD]
    calc
      J * (M * MD2) * J = J * M * (1 * MD2) * J := by noncomm_ring
      _ = (J * M * J) * (J * MD2 * J) := by rw [← hJ]; noncomm_ring
      _ = (-M) * MD2 := by rw [hM_odd, hMD2_even]
      _ = -(M * MD2) := by noncomm_ring
  refine ⟨hM2, hMD, ?_⟩
  have hPi : J * Pi_phys * J = Pi_phys := by
    dsimp [Pi_phys]
    calc
      J * (M * MD) * J = J * M * (1 * MD) * J := by noncomm_ring
      _ = (J * M * J) * (J * MD * J) := by rw [← hJ]; noncomm_ring
      _ = (-M) * (-MD) := by rw [hM_odd, hMD]
      _ = M * MD := by noncomm_ring
  calc
    Pi_phys * J = 1 * Pi_phys * J := by noncomm_ring
    _ = (J * J) * Pi_phys * J := by rw [hJ]
    _ = J * (J * Pi_phys * J) := by noncomm_ring
    _ = J * Pi_phys := by rw [hPi]

end TomitaArakiModularDrazin

section KMSThermalFermiDiracQRPA

/-- Finite-temperature KMS Fermi–Dirac occupation weight `f(x) = (1 + exp x)⁻¹` (`x = E / T`). -/
noncomputable def fermiDirac (x : ℝ) : ℝ :=
  (1 + Real.exp x)⁻¹

/-- **KMS Particle–Hole Complementarity:** `f(x) + f(-x) = 1`. -/
theorem kms_fermi_complement (x : ℝ) :
    fermiDirac x + fermiDirac (-x) = 1 := by
  unfold fermiDirac
  have hp : 0 < Real.exp x := Real.exp_pos x
  have h1 : 1 + Real.exp x ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-x) ≠ 0 := by positivity
  rw [Real.exp_neg]
  field_simp [hp.ne', h1, h2]
  ring

/-- **Thermal BCS Gap-Equation Kernel (`tanh(x/2)`):** `1 - 2 f(x) = (exp x - 1) / (exp x + 1)`. -/
theorem kms_fermi_blocking_factor (x : ℝ) :
    1 - 2 * fermiDirac x = (Real.exp x - 1) / (Real.exp x + 1) := by
  unfold fermiDirac
  have hp : 0 < Real.exp x := Real.exp_pos x
  have h1 : 1 + Real.exp x ≠ 0 := by positivity
  have h2 : Real.exp x + 1 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- For `E ≥ 0`, thermal gap blocking is nonnegative (`0 ≤ 1 - 2 f(E/T)`). -/
theorem kms_fermi_blocking_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - 2 * fermiDirac x := by
  rw [kms_fermi_blocking_factor]
  have h1 : 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x, hx]
  have h2 : 0 < Real.exp x + 1 := by positivity
  exact div_nonneg (sub_nonneg.mpr h1) h2.le

/-- Thermal Fermi blocking is strictly below `1` at every finite temperature. -/
theorem kms_fermi_blocking_lt_one (x : ℝ) :
    1 - 2 * fermiDirac x < 1 := by
  unfold fermiDirac
  have hp : 0 < Real.exp x := Real.exp_pos x
  have hf : 0 < (1 + Real.exp x)⁻¹ := inv_pos.mpr (by positivity)
  linarith

/-- **Thermal `2qp` QRPA Pauli Blocking Positivity:**
for positive quasiparticle ratios `x, y > 0`, `1 - f(x) - f(y) > 0`. -/
theorem kms_thermal_pauli_factor_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < 1 - fermiDirac x - fermiDirac y := by
  unfold fermiDirac
  have hxe : 2 < 1 + Real.exp x := by linarith [Real.add_one_le_exp x, hx]
  have hye : 2 < 1 + Real.exp y := by linarith [Real.add_one_le_exp y, hy]
  have hfx : (1 + Real.exp x)⁻¹ < (2 : ℝ)⁻¹ := by
    nlinarith [inv_mul_cancel₀ (show 1 + Real.exp x ≠ 0 by positivity)]
  have hfy : (1 + Real.exp y)⁻¹ < (2 : ℝ)⁻¹ := by
    nlinarith [inv_mul_cancel₀ (show 1 + Real.exp y ≠ 0 by positivity)]
  linarith

end KMSThermalFermiDiracQRPA

section DikinDIISAndKMSThermodynamics

open scoped BigOperators

/-- **Dikin-DIIS Fixed-Point Preservation:**
any normalized DIIS affine combination `∑ c_i = 1` leaves fixed points invariant. -/
theorem dikin_diis_preserves_fixed_point {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∑ i ∈ s, c i = 1) (xStar : ℝ) :
    ∑ i ∈ s, c i * xStar = xStar := by
  rw [← Finset.sum_mul, hc, one_mul]

/-- **Dikin-DIIS Affine Residual Decomposition:**
for `∑ c_i = 1`, the extrapolated error separates into affine-mixed state error plus step residual. -/
theorem dikin_diis_residual_affine_error {ι : Type*} (s : Finset ι) (c x r : ι → ℝ)
    (hc : ∑ i ∈ s, c i = 1) (α xStar : ℝ) :
    ∑ i ∈ s, c i * (x i + α * r i) - xStar =
      ∑ i ∈ s, c i * (x i - xStar) + α * ∑ i ∈ s, c i * r i := by
  calc
    ∑ i ∈ s, c i * (x i + α * r i) - xStar
        = ∑ i ∈ s, (c i * x i + c i * (α * r i)) - (∑ i ∈ s, c i) * xStar := by
            simp_rw [mul_add, hc, one_mul]
    _ = ∑ i ∈ s, c i * (x i - xStar) + α * ∑ i ∈ s, c i * r i := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            have hcomm : (∑ i ∈ s, α * (c i * r i)) = ∑ i ∈ s, c i * (α * r i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
            rw [hcomm]
            ring

/-- Weighted Dikin interior metric squared norm is nonnegative for nonnegative barrier weights. -/
theorem dikin_weighted_norm_sq_nonneg {ι : Type*} (s : Finset ι) (w e : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ ∑ i ∈ s, w i * (e i) ^ 2 := by
  exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg (e i))

/-- Strictly positive KMS Fermi–Dirac occupation weight `0 < f(x)` for all real `x`. -/
theorem kms_fermi_pos (x : ℝ) : 0 < fermiDirac x := by
  unfold fermiDirac
  exact inv_pos.mpr (by positivity)

/-- Strictly sub-unit KMS Fermi–Dirac occupation weight `f(x) < 1` for all real `x`. -/
theorem kms_fermi_lt_one (x : ℝ) : fermiDirac x < 1 := by
  unfold fermiDirac
  have hp : 0 < Real.exp x := Real.exp_pos x
  have hden : 1 < 1 + Real.exp x := by linarith
  exact inv_lt_one_of_one_lt₀ hden

/-- Finite-temperature Bogoliubov natural occupation
`v²(T) = (1 - (Δε / √(Δε² + Δ²)) (1 - 2f)) / 2`. -/
noncomputable def thermalBCSOcc (de di f : ℝ) : ℝ :=
  (1 - (de / Real.sqrt (de ^ 2 + di ^ 2)) * (1 - 2 * f)) / 2

/-- **KMS BCS Dikin-Interiority Theorem:**
for any quasiparticle energy `√(de² + di²) > 0` and strictly interior thermal occupancy `0 < f < 1`,
`0 < thermalBCSOcc de di f < 1`. -/
theorem kms_bcs_thermal_occ_interior {de di f : ℝ}
    (hE : 0 < de ^ 2 + di ^ 2) (hf0 : 0 < f) (hf1 : f < 1) :
    0 < thermalBCSOcc de di f ∧ thermalBCSOcc de di f < 1 := by
  have hsq_pos : 0 < Real.sqrt (de ^ 2 + di ^ 2) := Real.sqrt_pos.mpr hE
  have hle_sq : |de| ^ 2 ≤ (Real.sqrt (de ^ 2 + di ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hE.le, sq_abs]
    linarith [sq_nonneg di]
  have hle_abs : |de| ≤ Real.sqrt (de ^ 2 + di ^ 2) := by
    nlinarith [abs_nonneg de, hsq_pos]
  have hcos_abs : |de / Real.sqrt (de ^ 2 + di ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hsq_pos]
    exact (div_le_one hsq_pos).mpr hle_abs
  have hf_abs : |1 - 2 * f| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hprod_lt : |(de / Real.sqrt (de ^ 2 + di ^ 2)) * (1 - 2 * f)| < 1 := by
    rw [abs_mul]
    calc |de / Real.sqrt (de ^ 2 + di ^ 2)| * |1 - 2 * f|
        ≤ 1 * |1 - 2 * f| := mul_le_mul_of_nonneg_right hcos_abs (abs_nonneg _)
      _ = |1 - 2 * f| := one_mul _
      _ < 1 := hf_abs
  have hbounds := abs_lt.mp hprod_lt
  unfold thermalBCSOcc
  constructor <;> linarith

/-- Fermionic binary entropy `S(f) = -(f log f + (1 - f) log(1 - f))`. -/
noncomputable def fermiEntropy (f : ℝ) : ℝ :=
  -(f * Real.log f + (1 - f) * Real.log (1 - f))

/-- Grand-canonical KMS Helmholtz / Landau free energy `-T log(1 + exp(-E / T))`. -/
noncomputable def fermiFreeEnergy (E T : ℝ) : ℝ :=
  -T * Real.log (1 + Real.exp (-E / T))

/-- Binary fermionic entropy is nonnegative for `0 < f < 1`. -/
theorem kms_fermi_entropy_nonneg {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    0 ≤ fermiEntropy f := by
  unfold fermiEntropy
  have h1 : Real.log f ≤ 0 := Real.log_nonpos hf0.le hf1.le
  have h2 : Real.log (1 - f) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hp1 : f * Real.log f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hf0.le h1
  have hp2 : (1 - f) * Real.log (1 - f) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
  linarith

/-- Auxiliary identity `1 - fermiDirac x = Real.exp x / (1 + Real.exp x)`. -/
private lemma one_sub_fermiDirac (x : ℝ) :
    1 - fermiDirac x = Real.exp x / (1 + Real.exp x) := by
  unfold fermiDirac
  have hden : 1 + Real.exp x ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Auxiliary identity `fermiDirac x = Real.exp (-x) / (1 + Real.exp (-x))`. -/
private lemma fermiDirac_eq_neg_exp (x : ℝ) :
    fermiDirac x = Real.exp (-x) / (1 + Real.exp (-x)) := by
  unfold fermiDirac
  have hp : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : 1 + Real.exp x ≠ 0 := by positivity
  rw [Real.exp_neg]
  have h2 : 1 + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp [hp, h1, h2]
  ring

/-- **KMS Legendre Duality Identity:**
`E * f(E/T) - T * S(f(E/T)) = -T * log(1 + exp(-E/T))` for `T > 0`. -/
theorem kms_legendre_free_energy_identity (E : ℝ) {T : ℝ} (hT : 0 < T) :
    E * fermiDirac (E / T) - T * fermiEntropy (fermiDirac (E / T)) = fermiFreeEnergy E T := by
  set x := E / T
  set f := fermiDirac x
  have hTne : T ≠ 0 := hT.ne'
  have hp : 0 < Real.exp x := Real.exp_pos x
  have hpm : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have h1p : 0 < 1 + Real.exp x := by positivity
  have h1m : 0 < 1 + Real.exp (-x) := by positivity
  have hf_eq : f = Real.exp (-x) / (1 + Real.exp (-x)) := fermiDirac_eq_neg_exp x
  have h1f_eq : 1 - f = 1 / (1 + Real.exp (-x)) := by
    rw [hf_eq]
    field_simp [h1m.ne']
    ring
  have hlog_f : Real.log f = -x - Real.log (1 + Real.exp (-x)) := by
    rw [hf_eq, Real.log_div hpm.ne' h1m.ne', Real.log_exp]
  have hlog_1f : Real.log (1 - f) = -Real.log (1 + Real.exp (-x)) := by
    rw [h1f_eq, Real.log_div one_ne_zero h1m.ne', Real.log_one, zero_sub]
  have hmx : -x = -E / T := by
    dsimp [x]
    ring
  unfold fermiEntropy fermiFreeEnergy
  change E * f - T * (-(f * Real.log f + (1 - f) * Real.log (1 - f))) =
    -T * Real.log (1 + Real.exp (-E / T))
  rw [hlog_f, hlog_1f, ← hmx]
  have hE : E = T * x := by
    dsimp [x]
    field_simp [hTne]
  rw [hE]
  ring

/-- **Exact KMS Thermodynamic Identity `∂F/∂T = -S(T)`:**
for every `E : ℝ` and `T > 0`, the derivative of `fermiFreeEnergy E` with respect to `T`
equals `-fermiEntropy (fermiDirac (E / T))`. -/
theorem kms_free_energy_hasDerivAt_neg_entropy (E : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t => fermiFreeEnergy E t) (-fermiEntropy (fermiDirac (E / T))) T := by
  have hTne : T ≠ 0 := hT.ne'
  have hpow : HasDerivAt (fun t : ℝ => -E / t) (E / T ^ 2) T := by
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(T ^ 2)⁻¹) T := hasDerivAt_inv hTne
    convert hinv.const_mul (-E) using 1
    · ext t; simp [div_eq_mul_inv]
    · field_simp [hTne]
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-E / t)) (Real.exp (-E / T) * (E / T ^ 2)) T :=
    hpow.exp
  have hadd : HasDerivAt (fun t : ℝ => 1 + Real.exp (-E / t)) (Real.exp (-E / T) * (E / T ^ 2)) T :=
    hexp.const_add 1
  have hpos : 1 + Real.exp (-E / T) ≠ 0 := by positivity
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp (-E / t)))
      ((Real.exp (-E / T) * (E / T ^ 2)) / (1 + Real.exp (-E / T))) T :=
    hadd.log hpos
  have hprod : HasDerivAt (fun t : ℝ => -t * Real.log (1 + Real.exp (-E / t)))
      ((-1) * Real.log (1 + Real.exp (-E / T)) +
        (-T) * ((Real.exp (-E / T) * (E / T ^ 2)) / (1 + Real.exp (-E / T)))) T :=
    (hasDerivAt_id T).neg.mul hlog
  have hleg := kms_legendre_free_energy_identity E hT
  have hf : fermiDirac (E / T) = Real.exp (-E / T) / (1 + Real.exp (-E / T)) := by
    simpa [neg_div] using fermiDirac_eq_neg_exp (E / T)
  have hS : -fermiEntropy (fermiDirac (E / T)) =
      (-1) * Real.log (1 + Real.exp (-E / T)) +
        (-T) * ((Real.exp (-E / T) * (E / T ^ 2)) / (1 + Real.exp (-E / T))) := by
    have h1m : 1 + Real.exp (-E / T) ≠ 0 := by positivity
    unfold fermiFreeEnergy at hleg
    have hmul : E * fermiDirac (E / T) = E * (Real.exp (-E / T) / (1 + Real.exp (-E / T))) := by
      rw [hf]
    rw [hmul] at hleg
    field_simp [hTne, h1m] at hleg ⊢
    linarith
  rw [hS]
  simpa [fermiFreeEnergy] using hprod

end DikinDIISAndKMSThermodynamics

end InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge
