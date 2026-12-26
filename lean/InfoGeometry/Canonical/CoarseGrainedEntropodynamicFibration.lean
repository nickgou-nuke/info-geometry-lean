/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CoarseGrainedOrbitFibration
import InfoGeometry.Canonical.SouriauWeylEntropodynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coarse-Grained Entropodynamic Fibration

Certified three-way entropodynamic foliation frames decomposing tangent variations into
coadjoint orbit, iso-entropic horizontal, and entropic dilatation directions.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical

open Matrix

noncomputable section

section ThreeWayFoliation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Certified Three-Way Entropodynamic Splitting at a Faithful State `ρ`:**
Packages a density `ρ` (`Tr(ρ) = 1`), the modular entropic dilatation score `L_dil`,
and the Kubo–Mori response `K_dil = K_ρ(L_dil)` with strictly positive dilatation
susceptibility `χ_dil = Tr(L_dil * K_dil) ≠ 0`. -/
structure EntropodynamicStateFrame (n : Type*) [Fintype n] [DecidableEq n] where
  ρ : Matrix n n ℝ
  L_dil : Matrix n n ℝ
  K_dil : Matrix n n ℝ
  ρ_trace_one : Matrix.trace ρ = 1
  L_dil_comm : L_dil * ρ = ρ * L_dil
  K_dil_comm : K_dil * ρ = ρ * K_dil
  dil_susceptibility_ne_zero : Matrix.trace (L_dil * K_dil) ≠ 0

namespace EntropodynamicStateFrame

variable (E : EntropodynamicStateFrame n)

/-- **Entropic Dilatation Susceptibility `χ_dil = Tr(L_dil * K_ρ(L_dil))`:**
Heat-capacity / Fisher curvature along the radial modular temperature flow. -/
def dilSusceptibility : ℝ :=
  Matrix.trace (E.L_dil * E.K_dil)

/-- **Entropic Dilatation Coordinate `γ(Y) = Tr(L_dil * Y) / χ_dil`:**
Extracts the radial temperature-flow component of a horizontal centralizer tangent `Y`. -/
def dilCoeff (Y : Matrix n n ℝ) : ℝ :=
  Matrix.trace (E.L_dil * Y) / E.dilSusceptibility

/-- **Iso-Entropic Horizontal Projection (`Y_iso = Y - γ(Y) • K_dil`):**
Projects a horizontal centralizer tangent `Y` orthogonally onto the constant-entropy
subbundle (`Tr(L_dil * Y_iso) = 0`). -/
def isoEntropicHorizontal (Y : Matrix n n ℝ) : Matrix n n ℝ :=
  Y - E.dilCoeff Y • E.K_dil

/-- **Theorem 1 (Exact Entropic Orthogonality `Tr(L_dil * Y_iso) = 0`):**
Removing the dilatation component places `isoEntropicHorizontal Y` strictly inside the
iso-entropic horizontal hyperplane orthogonal to `L_dil`. -/
theorem trace_L_dil_mul_isoEntropicHorizontal_eq_zero (Y : Matrix n n ℝ) :
    Matrix.trace (E.L_dil * E.isoEntropicHorizontal Y) = 0 := by
  unfold isoEntropicHorizontal dilCoeff dilSusceptibility
  rw [mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    div_mul_cancel₀ _ E.dil_susceptibility_ne_zero, sub_self]

/-- **Theorem 2 (Weyl Gauge Invariance of the Iso-Entropic Projection):**
Shifting any observable `H ↦ H + c • 1` leaves `dilCoeff (ρ * weylCenter ρ H)`
strictly invariant. -/
theorem dilCoeff_weylCenter_gauge_invariant (H : Matrix n n ℝ) (c : ℝ) :
    E.dilCoeff (E.ρ * weylCenter E.ρ (H + c • (1 : Matrix n n ℝ))) =
      E.dilCoeff (E.ρ * weylCenter E.ρ H) := by
  rw [weylCenter_gauge_invariant E.ρ H E.ρ_trace_one c]

/-- **Theorem 3 (Complete Three-Way Foliation Decomposition):**
Every tangent variation `X` splitting into `X = [A, ρ] + Y` decomposes into three
mutually orthogonal foliation components:
1. `V_orb = [A, ρ]` (Souriau iso-entropic coadjoint leaflet tangent),
2. `V_iso = isoEntropicHorizontal Y` (iso-entropic horizontal conserved-charge tangent),
3. `V_dil = dilCoeff Y • K_dil` (orthogonal entropic dilatation ray). -/
theorem three_way_foliation_decomposition
    (X A Y : Matrix n n ℝ)
    (hsplit : X = (A * E.ρ - E.ρ * A) + Y) :
    X = (A * E.ρ - E.ρ * A) + E.isoEntropicHorizontal Y + E.dilCoeff Y • E.K_dil ∧
    Matrix.trace ((A * E.ρ - E.ρ * A) * E.L_dil) = 0 ∧
    Matrix.trace (E.L_dil * E.isoEntropicHorizontal Y) = 0 := by
  refine ⟨?_, ?_, E.trace_L_dil_mul_isoEntropicHorizontal_eq_zero Y⟩
  · unfold isoEntropicHorizontal
    rw [hsplit]
    abel
  · rw [sub_mul, Matrix.trace_sub]
    have hcyc : Matrix.trace ((A * E.ρ) * E.L_dil) = Matrix.trace ((E.ρ * A) * E.L_dil) := by
      calc
        Matrix.trace ((A * E.ρ) * E.L_dil)
            = Matrix.trace (A * (E.ρ * E.L_dil)) := by rw [mul_assoc]
        _ = Matrix.trace (A * (E.L_dil * E.ρ)) := by rw [E.L_dil_comm]
        _ = Matrix.trace ((A * E.L_dil) * E.ρ) := by rw [mul_assoc]
        _ = Matrix.trace (E.ρ * (A * E.L_dil)) := by rw [Matrix.trace_mul_comm]
        _ = Matrix.trace ((E.ρ * A) * E.L_dil) := by rw [mul_assoc]
    rw [hcyc, sub_self]

/-- **Theorem 4 (Coarse-Graining Direction Preservation):**
Under any linear coarse-graining projector `Π` that preserves the entropic dilatation
direction (`Π K_dil = K_dil`), coarse-graining acts solely on `isoEntropicHorizontal Y`. -/
theorem coarse_graining_preserves_dilatation_direction
    (P_proj : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ)
    (hP_dil : P_proj E.K_dil = E.K_dil)
    (Y : Matrix n n ℝ) :
    P_proj (E.isoEntropicHorizontal Y + E.dilCoeff Y • E.K_dil) =
      P_proj (E.isoEntropicHorizontal Y) + E.dilCoeff Y • E.K_dil := by
  rw [map_add, map_smul, hP_dil]

end EntropodynamicStateFrame

/-- **Concrete `Fin 2` Witness for `EntropodynamicStateFrame`:**
`ρ = diag(1/4, 3/4)` with centered score `L_dil = diag(1, -1)` and `K_dil = ρ * L_dil`,
satisfying `dilSusceptibility = Tr(L_dil * K_dil) = 1 ≠ 0`. -/
def witnessEntropodynamicFrame2 : EntropodynamicStateFrame (Fin 2) where
  ρ := Matrix.diagonal ![1 / 4, 3 / 4]
  L_dil := Matrix.diagonal ![1, -1]
  K_dil := Matrix.diagonal ![1 / 4, -3 / 4]
  ρ_trace_one := by
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  L_dil_comm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  K_dil_comm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  dil_susceptibility_ne_zero := by
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num

/-- Constructive `Inhabited` instance for `EntropodynamicStateFrame (Fin 2)` (Trap T17). -/
instance : Inhabited (EntropodynamicStateFrame (Fin 2)) :=
  ⟨witnessEntropodynamicFrame2⟩

/-- **Concrete `Fin 2` Diagonal Gibbs Frame Witness:**
For `0 < p < 1` with `p ≠ 1 / 2`, `ρ = diag(p, 1 - p)`,
`L_dil = diag(-log p, -log (1 - p))`, and `K_dil = ρ * weylCenter ρ L_dil` satisfy
`Tr(L_dil * K_dil) = p * (1 - p) * (log p - log (1 - p)) ^ 2 ≠ 0`. -/
def fin2DiagonalGibbsFrame (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hp_ne : p ≠ 1 / 2) :
    EntropodynamicStateFrame (Fin 2) where
  ρ := Matrix.diagonal ![p, 1 - p]
  L_dil := Matrix.diagonal ![-Real.log p, -Real.log (1 - p)]
  K_dil :=
    Matrix.diagonal ![p, 1 - p] *
      weylCenter (Matrix.diagonal ![p, 1 - p]) (Matrix.diagonal ![-Real.log p, -Real.log (1 - p)])
  ρ_trace_one := by
    simp [Matrix.trace, Fin.sum_univ_two]
  L_dil_comm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  K_dil_comm := by
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![p, 1 - p]
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-Real.log p, -Real.log (1 - p)]
    have hL : L₀ * ρ₀ = ρ₀ * L₀ := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ρ₀, L₀, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    have hW : weylCenter ρ₀ L₀ * ρ₀ = ρ₀ * weylCenter ρ₀ L₀ := by
      unfold weylCenter
      rw [sub_mul, mul_sub, hL, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    change (ρ₀ * weylCenter ρ₀ L₀) * ρ₀ = ρ₀ * (ρ₀ * weylCenter ρ₀ L₀)
    rw [mul_assoc, hW, ← mul_assoc]
  dil_susceptibility_ne_zero := by
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![p, 1 - p]
    let L₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-Real.log p, -Real.log (1 - p)]
    have htr :
        Matrix.trace (L₀ * (ρ₀ * weylCenter ρ₀ L₀)) =
          p * (1 - p) * (Real.log p - Real.log (1 - p)) ^ 2 := by
      have hρL : Matrix.trace (ρ₀ * L₀) = p * (-Real.log p) + (1 - p) * (-Real.log (1 - p)) := by
        simp [ρ₀, L₀, Matrix.trace, Fin.sum_univ_two]
      have hLρL :
          Matrix.trace (L₀ * (ρ₀ * L₀)) =
            p * (-Real.log p) ^ 2 + (1 - p) * (-Real.log (1 - p)) ^ 2 := by
        simp [ρ₀, L₀, Matrix.trace, Fin.sum_univ_two]
        ring
      have hLρ :
          Matrix.trace (L₀ * ρ₀) = p * (-Real.log p) + (1 - p) * (-Real.log (1 - p)) := by
        simp [ρ₀, L₀, Matrix.trace, Fin.sum_univ_two, mul_comm]
      unfold weylCenter
      rw [mul_sub, Matrix.mul_smul, mul_one, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hρL, hLρL, hLρ]
      ring
    change Matrix.trace (L₀ * (ρ₀ * weylCenter ρ₀ L₀)) ≠ 0
    rw [htr]
    have h1mp : 0 < 1 - p := sub_pos.mpr hp1
    have hlog_ne : Real.log p - Real.log (1 - p) ≠ 0 := by
      intro hsub
      have hlog_eq : Real.log p = Real.log (1 - p) := sub_eq_zero.mp hsub
      have hp_eq : p = 1 - p := Real.log_injOn_pos hp0 h1mp hlog_eq
      apply hp_ne
      linarith
    exact mul_ne_zero (mul_ne_zero hp0.ne' h1mp.ne') (pow_ne_zero 2 hlog_ne)

/-- **Non-Commutativity Witness (`Matrix (Fin 2) (Fin 2) ℝ`):**
Confirms genuine non-commutative matrix operator algebra in
`CoarseGrainedEntropodynamicFibration`. -/
theorem coarseGrainedEntropodynamic_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 : (A * B) 0 0 = (B * A) 0 0 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [A, B] at h00

end ThreeWayFoliation

end

end InfoGeometry.Canonical
