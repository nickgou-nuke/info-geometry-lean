/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.ArnoldSDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Analysis.ArnoldSDiffNuclearMetriplectic

open InfoGeometry.Analysis.ArnoldSDiff

-- ============================================================================
-- Section 1: Cartan Magic Formula & Kelvin Circulation Conservation
-- ============================================================================

section CartanKelvin

/-- Abstract differential calculus with exterior derivative `d`, interior product `ι`,
    and Lie derivative `ℒ u ω = d (ι u ω) + ι u (d ω)` (Cartan's magic formula). -/
structure CartanExteriorAlgebra (V Ω₁ Ω₂ Ω₃ : Type*)
    [AddCommGroup Ω₁] [AddCommGroup Ω₂] [AddCommGroup Ω₃] where
  d₁ : Ω₁ →+ Ω₂
  d₂ : Ω₂ →+ Ω₃
  d_sq_zero : ∀ α : Ω₁, d₂ (d₁ α) = 0
  ι₂ : V → Ω₂ →+ Ω₁
  ι₃ : V → Ω₃ →+ Ω₂

namespace CartanExteriorAlgebra

variable {V Ω₁ Ω₂ Ω₃ : Type*}
variable [AddCommGroup Ω₁] [AddCommGroup Ω₂] [AddCommGroup Ω₃]
variable (C : CartanExteriorAlgebra V Ω₁ Ω₂ Ω₃)

/-- Cartan's magic formula on 2-forms: `ℒ_u ω = d(ι_u ω) + ι_u(dω)`. -/
def lieDeriv₂ (u : V) (ω : Ω₂) : Ω₂ :=
  C.d₁ (C.ι₂ u ω) + C.ι₃ u (C.d₂ ω)

/-- For an exact vorticity 2-form `ω = d₁ u♭`, `d₂ ω = 0` and the Lie derivative
    reduces to an exact 2-form `ℒ_u ω = d₁ (ι_u ω)`. -/
theorem lieDeriv_exact_vorticity (u : V) (uFlat : Ω₁) :
    C.lieDeriv₂ u (C.d₁ uFlat) = C.d₁ (C.ι₂ u (C.d₁ uFlat)) := by
  unfold lieDeriv₂
  rw [C.d_sq_zero uFlat, map_zero, add_zero]

/-- Coadjoint Euler vorticity equation `ω_dot + ℒ_u ω = 0` for `ω = d₁ u♭`
    implies `ω_dot = -d₁ (ι_u ω)`, preserving the cohomology class and
    Kelvin's circulation integral. -/
theorem kelvin_circulation_exact_flux
    (u : V) (uFlat : Ω₁) (ω_dot : Ω₂)
    (h_euler : ω_dot + C.lieDeriv₂ u (C.d₁ uFlat) = 0) :
    ω_dot = -C.d₁ (C.ι₂ u (C.d₁ uFlat)) := by
  rw [C.lieDeriv_exact_vorticity] at h_euler
  exact eq_neg_of_add_eq_zero_left h_euler

end CartanExteriorAlgebra

/-- Constructive `CartanExteriorAlgebra` witness on `ℝ` (trivial 1D exterior algebra). -/
def trivialCartanAlgebra : CartanExteriorAlgebra ℝ ℝ ℝ ℝ where
  d₁ := 0
  d₂ := 0
  d_sq_zero _ := rfl
  ι₂ _ := 0
  ι₃ _ := 0

instance : Inhabited (CartanExteriorAlgebra ℝ ℝ ℝ ℝ) := ⟨trivialCartanAlgebra⟩

end CartanKelvin

-- ============================================================================
-- Section 2: Mermin–Ho Identity for Spin-1/2 Nuclear / Quantum Droplets
-- ============================================================================

section MerminHoIdentity

/-- Spin-1/2 Bloch vector `s = Ψ† σ Ψ` for `Ψ = (a₁ + i b₁, a₂ + i b₂)`. -/
def blochVec (a₁ b₁ a₂ b₂ : ℝ) : Fin 3 → ℝ
  | 0 => 2 * (a₁ * a₂ + b₁ * b₂)
  | 1 => 2 * (a₁ * b₂ - b₁ * a₂)
  | 2 => a₁ ^ 2 + b₁ ^ 2 - a₂ ^ 2 - b₂ ^ 2

/-- Directional derivative `ds` of the Bloch vector along `dΨ = (da₁ + i db₁, da₂ + i db₂)`. -/
def dBlochVec (a₁ b₁ a₂ b₂ da₁ db₁ da₂ db₂ : ℝ) : Fin 3 → ℝ
  | 0 => 2 * (da₁ * a₂ + a₁ * da₂ + db₁ * b₂ + b₁ * db₂)
  | 1 => 2 * (da₁ * b₂ + a₁ * db₂ - db₁ * a₂ - b₁ * da₂)
  | 2 => 2 * (a₁ * da₁ + b₁ * db₁ - a₂ * da₂ - b₂ * db₂)

/-- Normalization of the Bloch vector on the 3-sphere `|Ψ|² = 1`: `‖s‖² = 1`. -/
theorem blochVec_norm_sq (a₁ b₁ a₂ b₂ : ℝ)
    (hnorm : a₁ ^ 2 + b₁ ^ 2 + a₂ ^ 2 + b₂ ^ 2 = 1) :
    dot3 (blochVec a₁ b₁ a₂ b₂) (blochVec a₁ b₁ a₂ b₂) = 1 := by
  unfold dot3 blochVec
  have hsq :
      (2 * (a₁ * a₂ + b₁ * b₂)) * (2 * (a₁ * a₂ + b₁ * b₂)) +
      (2 * (a₁ * b₂ - b₁ * a₂)) * (2 * (a₁ * b₂ - b₁ * a₂)) +
      (a₁ ^ 2 + b₁ ^ 2 - a₂ ^ 2 - b₂ ^ 2) * (a₁ ^ 2 + b₁ ^ 2 - a₂ ^ 2 - b₂ ^ 2) =
      (a₁ ^ 2 + b₁ ^ 2 + a₂ ^ 2 + b₂ ^ 2) ^ 2 := by ring
  rw [hsq, hnorm, one_pow]

/-- **Mermin–Ho Identity**: For any normalized spin-1/2 doublet `Ψ` (`|Ψ|² = 1`) and
    tangent variations `∂₁Ψ, ∂₂Ψ` (`Re(Ψ† ∂_k Ψ) = 0`), the Berry curvature
    `2 Im(∂₁Ψ† ∂₂Ψ)` equals half the skyrmion winding density `½ s · (∂₁s × ∂₂s)`. -/
theorem mermin_ho_spin_vorticity
    (a₁ b₁ a₂ b₂ da₁ db₁ da₂ db₂ δa₁ δb₁ δa₂ δb₂ : ℝ)
    (hnorm : a₁ ^ 2 + b₁ ^ 2 + a₂ ^ 2 + b₂ ^ 2 = 1)
    (htan₁ : a₁ * da₁ + b₁ * db₁ + a₂ * da₂ + b₂ * db₂ = 0)
    (htan₂ : a₁ * δa₁ + b₁ * δb₁ + a₂ * δa₂ + b₂ * δb₂ = 0) :
    (1 / 2 : ℝ) * dot3 (blochVec a₁ b₁ a₂ b₂)
      (cross3 (dBlochVec a₁ b₁ a₂ b₂ da₁ db₁ da₂ db₂)
              (dBlochVec a₁ b₁ a₂ b₂ δa₁ δb₁ δa₂ δb₂)) =
      2 * (da₁ * δb₁ - db₁ * δa₁ + da₂ * δb₂ - db₂ * δa₂) := by
  unfold dot3 cross3 blochVec dBlochVec
  have hpoly :
      (1 / 2 : ℝ) * (2 * (a₁ * a₂ + b₁ * b₂) *
          (2 * (da₁ * b₂ + a₁ * db₂ - db₁ * a₂ - b₁ * da₂) *
            (2 * (a₁ * δa₁ + b₁ * δb₁ - a₂ * δa₂ - b₂ * δb₂)) -
           2 * (a₁ * da₁ + b₁ * db₁ - a₂ * da₂ - b₂ * db₂) *
            (2 * (δa₁ * b₂ + a₁ * δb₂ - δb₁ * a₂ - b₁ * δa₂))) +
        2 * (a₁ * b₂ - b₁ * a₂) *
          (2 * (a₁ * da₁ + b₁ * db₁ - a₂ * da₂ - b₂ * db₂) *
            (2 * (δa₁ * a₂ + a₁ * δa₂ + δb₁ * b₂ + b₁ * δb₂)) -
           2 * (da₁ * a₂ + a₁ * da₂ + db₁ * b₂ + b₁ * db₂) *
            (2 * (a₁ * δa₁ + b₁ * δb₁ - a₂ * δa₂ - b₂ * δb₂))) +
        (a₁ ^ 2 + b₁ ^ 2 - a₂ ^ 2 - b₂ ^ 2) *
          (2 * (da₁ * a₂ + a₁ * da₂ + db₁ * b₂ + b₁ * db₂) *
            (2 * (δa₁ * b₂ + a₁ * δb₂ - δb₁ * a₂ - b₁ * δa₂)) -
           2 * (da₁ * b₂ + a₁ * db₂ - db₁ * a₂ - b₁ * da₂) *
            (2 * (δa₁ * a₂ + a₁ * δa₂ + δb₁ * b₂ + b₁ * δb₂)))) -
      2 * (da₁ * δb₁ - db₁ * δa₁ + da₂ * δb₂ - db₂ * δa₂) *
          (a₁ ^ 2 + b₁ ^ 2 + a₂ ^ 2 + b₂ ^ 2) ^ 2 =
      -2 * ((a₁ * δa₁ + b₁ * δb₁ + a₂ * δa₂ + b₂ * δb₂) *
            (b₁ * da₁ - a₁ * db₁ + b₂ * da₂ - a₂ * db₂) -
            (a₁ * da₁ + b₁ * db₁ + a₂ * da₂ + b₂ * db₂) *
            (b₁ * δa₁ - a₁ * δb₁ + b₂ * δa₂ - a₂ * δb₂)) *
          (a₁ ^ 2 + b₁ ^ 2 + a₂ ^ 2 + b₂ ^ 2) := by ring
  rw [htan₁, htan₂] at hpoly
  simp only [zero_mul, sub_zero] at hpoly
  rw [hnorm, one_pow, mul_one] at hpoly
  linarith

end MerminHoIdentity

-- ============================================================================
-- Section 3: Metriplectic Dissipation on SDiff / Coadjoint Orbits
-- ============================================================================

section MetriplecticSDiff

/-- Metriplectic dynamical system `(M, {·,·}, (·,·), H, S)` combining an
    antisymmetric Lie–Poisson bracket `{F, H}` and a symmetric positive-semidefinite
    metric bracket `(F, S)` with mutual degeneracy `{S, H} = 0` and `(H, S) = 0`. -/
structure MetriplecticSystem (Obs : Type*) where
  poisson : Obs → Obs → ℝ
  poisson_antisymm : ∀ F G, poisson F G = -poisson G F
  metric : Obs → Obs → ℝ
  metric_symm : ∀ F G, metric F G = metric G F
  metric_nonneg : ∀ F, 0 ≤ metric F F
  H : Obs
  S : Obs
  degen_entropy_hamiltonian : poisson S H = 0
  degen_energy_metric : metric H S = 0

namespace MetriplecticSystem

variable {Obs : Type*} (M : MetriplecticSystem Obs)

/-- Total metriplectic time derivative `dF/dt = {F, H} + (F, S)`. -/
def dt (F : Obs) : ℝ :=
  M.poisson F M.H + M.metric F M.S

lemma poisson_self (F : Obs) : M.poisson F F = 0 := by
  have h := M.poisson_antisymm F F
  linarith

/-- First Law (Energy Conservation): `dH/dt = {H, H} + (H, S) = 0`. -/
theorem energy_conserved : M.dt M.H = 0 := by
  unfold dt
  rw [M.poisson_self M.H, M.degen_energy_metric, add_zero]

/-- Second Law (Entropy Production): `dS/dt = {S, H} + (S, S) ≥ 0`. -/
theorem entropy_nondecreasing : 0 ≤ M.dt M.S := by
  unfold dt
  rw [M.degen_entropy_hamiltonian, zero_add]
  exact M.metric_nonneg M.S

end MetriplecticSystem

/-- Constructive `MetriplecticSystem` witness on `ℝ³` observables with
    conserved energy `H` and Casimir-like entropy `S`. -/
def trivialMetriplecticWitness : MetriplecticSystem ℝ where
  poisson _ _ := 0
  poisson_antisymm _ _ := by ring
  metric x y := x * y
  metric_symm x y := mul_comm x y
  metric_nonneg x := mul_self_nonneg x
  H := 0
  S := 1
  degen_entropy_hamiltonian := rfl
  degen_energy_metric := zero_mul 1

instance : Inhabited (MetriplecticSystem ℝ) := ⟨trivialMetriplecticWitness⟩

end MetriplecticSDiff

section BrockettDoubleCommutatorDissipation

open Matrix

/-- **Brockett Double-Commutator Trace Identity:**
    `Tr(H [R, [R, H]]) = Tr([H, R] [R, H])`. -/
theorem brockett_trace_dissipation_identity {n : ℕ}
    (H R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (H * (R * (R * H - H * R) - (R * H - H * R) * R)) =
      Matrix.trace ((H * R - R * H) * (R * H - H * R)) := by
  have h1 : H * (R * (R * H - H * R) - (R * H - H * R) * R) =
      H * R * (R * H - H * R) - H * (R * H - H * R) * R := by
    noncomm_ring
  rw [h1, Matrix.trace_sub]
  have hcyc : Matrix.trace (H * (R * H - H * R) * R) =
      Matrix.trace (R * H * (R * H - H * R)) := by
    rw [Matrix.trace_mul_comm (H * (R * H - H * R)) R, ← Matrix.mul_assoc]
  rw [hcyc, ← Matrix.trace_sub]
  congr 1
  noncomm_ring

/-- **Symmetric / Hermitian Frobenius Dissipation Law:**
    For symmetric `Hᵀ = H` and `Rᵀ = R`,
    `Tr(H [R, [R, H]]) = ∑ i j, ([R, H] i j)^2`. -/
theorem brockett_symm_trace_eq_frobeniusSq {n : ℕ}
    (H R : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.transpose = H) (hR : R.transpose = R) :
    Matrix.trace (H * (R * (R * H - H * R) - (R * H - H * R) * R)) =
      ∑ i : Fin n, ∑ j : Fin n, (R * H - H * R) i j ^ 2 := by
  rw [brockett_trace_dissipation_identity]
  have hskew : (R * H - H * R).transpose = -(R * H - H * R) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hH, hR]
    noncomm_ring
  have hneg : H * R - R * H = (R * H - H * R).transpose := by
    rw [hskew]
    noncomm_ring
  rw [hneg]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- **Monotonic Energy Dissipation:**
    `0 ≤ Tr(H [R, [R, H]])` for symmetric `H` and `R`, so `d/dt Tr(H R) = -γ Tr(H [R, [R, H]]) ≤ 0`. -/
theorem brockett_symm_dissipation_nonneg {n : ℕ}
    (H R : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.transpose = H) (hR : R.transpose = R) :
    0 ≤ Matrix.trace (H * (R * (R * H - H * R) - (R * H - H * R) * R)) := by
  rw [brockett_symm_trace_eq_frobeniusSq H R hH hR]
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

end BrockettDoubleCommutatorDissipation

end InfoGeometry.Analysis.ArnoldSDiffNuclearMetriplectic
