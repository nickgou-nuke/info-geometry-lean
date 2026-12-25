/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Emergent Collective Metric Bridge (Drazin Radical, BKM Hessian, and Poincaré Casimir)

Fixes and completes the `EmergentCollectiveMetric` construction without `sorry`
and without duplicating `InfoGeometry.Canonical.Drazin` or
`InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge`:

1. Reuses `IsDrazinInverse` (`k = 2`) from `InfoGeometry.Canonical.Drazin` on
   `Module.End R V` (`P_core = M * M_D`, `Q_rad = 1 - P_core`, `N_rad = M * Q_rad`).
2. Replaces the `sorry` Hessian with an explicit `MassieuHessian` bilinear form
   and proves `N_rad_goldstone_zero` (`M q = 0 ⟹ N_rad q = 0`) together with
   `goldstone_inertia_isolation` on the **conjugate generalized eigenvector** `u`
   (`M u = q`, `M q = 0`, `hessian Φ x u u = 0 ⟹ totalMetric x u u = ω q u`).
3. Reuses `TwistorPluckerSolderingChartBridge.minkowskiSq4` and
   `PauliSoldering.solder` for `poincareCasimir` (`poincareCasimir_eq_solder_det`).
4. Provides a concrete `2 × 2` non-vacuous matrix witness (`M² = 0`, `M u = q`,
   `ω(q, u) = 1 ≠ 0`, `M ω ≠ ω M`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.EmergentCollectiveMetricBridge

open scoped Matrix
open InfoGeometry.Canonical.Drazin
open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.Quantum.PauliSoldering

section Core

variable {R : Type*} [Field R]
variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Index-2 Drazin data on `Module.End R V`, reusing `IsDrazinInverse`. -/
structure DrazinData (R V : Type*) [Field R] [AddCommGroup V] [Module R V] where
  M : Module.End R V
  M_D : Module.End R V
  h_drazin : IsDrazinInverse M M_D 2

namespace DrazinData

def P_core (D : DrazinData R V) : Module.End R V := D.M * D.M_D

def Q_rad (D : DrazinData R V) : Module.End R V := 1 - D.P_core

def N_rad (D : DrazinData R V) : Module.End R V := D.M * D.Q_rad

theorem N_rad_eq_Q_rad_mul_M (D : DrazinData R V) :
    D.N_rad = D.Q_rad * D.M := by
  dsimp [N_rad, Q_rad, P_core]
  rw [mul_sub, sub_mul, mul_one, one_mul, D.h_drazin.comm, ← mul_assoc, D.h_drazin.comm]

/-- On the Goldstone eigenvector `q` (`M q = 0`), `N_rad q = 0`. -/
theorem N_rad_goldstone_zero (D : DrazinData R V) (q : V) (hq : D.M q = 0) :
    D.N_rad q = 0 := by
  rw [N_rad_eq_Q_rad_mul_M]
  change D.Q_rad (D.M q) = 0
  rw [hq, map_zero]

/-- On a Goldstone eigenvector `q` (`M q = 0`), `M_D q = 0`. -/
theorem M_D_goldstone_zero (D : DrazinData R V) (q : V) (hq : D.M q = 0) :
    D.M_D q = 0 := by
  have h1 : D.M_D = D.M_D * D.M_D * D.M := by
    calc
      D.M_D = D.M_D * D.M * D.M_D := D.h_drazin.idempotent.symm
      _ = D.M_D * (D.M * D.M_D) := by rw [mul_assoc]
      _ = D.M_D * (D.M_D * D.M) := by rw [D.h_drazin.comm]
      _ = D.M_D * D.M_D * D.M := by rw [mul_assoc]
  rw [h1]
  change (D.M_D * D.M_D) (D.M q) = 0
  rw [hq, map_zero]

/-- On the conjugate generalized eigenvector `u` (`M u = q`, `M q = 0`), `N_rad u = q`. -/
theorem N_rad_conjugate_eq_goldstone (D : DrazinData R V) (q u : V)
    (hq : D.M q = 0) (hu : D.M u = q) :
    D.N_rad u = q := by
  have hP : D.P_core u = 0 := by
    dsimp [P_core]
    rw [D.h_drazin.comm]
    change D.M_D (D.M u) = 0
    rw [hu, M_D_goldstone_zero D q hq]
  have hQ : D.Q_rad u = u := by
    change u - D.P_core u = u
    rw [hP, sub_zero]
  dsimp [N_rad]
  change D.M (D.Q_rad u) = q
  rw [hQ, hu]

end DrazinData

/-- Massieu potential paired with its symmetric Hessian bilinear form. -/
structure MassieuHessian (R V : Type*) [Field R] [AddCommGroup V] [Module R V] where
  Φ : V → R
  hessian : V → LinearMap.BilinForm R V
  hessian_symm : ∀ x u v, hessian x u v = hessian x v u

/-- Thouless–Valatin inertia bilinear form `(u, v) ↦ ω (N_rad u) v`. -/
def InertiaTensor (D : DrazinData R V) (ω : LinearMap.BilinForm R V) :
    LinearMap.BilinForm R V :=
  ω.comp D.N_rad LinearMap.id

/-- Maurer–Cartan soldering coframe mapping collective tangents into `G`. -/
abbrev MaurerCartanVielbein (G R V : Type*) [Field R] [LieRing G] [LieAlgebra R G]
    [AddCommGroup V] [Module R V] :=
  V →ₗ[R] G

/-- Unified emergent collective metric combining BKM Hessian stiffness and
Drazin–Souriau inertia, together with the 4-momentum map into `ℂ × ℂ × ℂ × ℂ`. -/
structure EmergentCollectiveMetric (G R V : Type*) [Field R] [LieRing G] [LieAlgebra R G]
    [AddCommGroup V] [Module R V] where
  e : MaurerCartanVielbein G R V
  ω : LinearMap.BilinForm R V
  drazin : DrazinData R V
  potential : MassieuHessian R V
  momentum : V → ℂ × ℂ × ℂ × ℂ

def EmergentCollectiveMetric.totalMetric {G : Type*} [LieRing G] [LieAlgebra R G]
    (ECM : EmergentCollectiveMetric G R V) (x : V) : LinearMap.BilinForm R V :=
  ECM.potential.hessian x + InertiaTensor ECM.drazin ECM.ω

/-- On the Goldstone eigenvector `q` itself (`M q = 0`), the Drazin inertia form vanishes. -/
theorem goldstone_eigenvector_inertia_zero {G : Type*} [LieRing G] [LieAlgebra R G]
    (ECM : EmergentCollectiveMetric G R V) (q : V) (hq : ECM.drazin.M q = 0) :
    InertiaTensor ECM.drazin ECM.ω q q = 0 := by
  change ECM.ω (ECM.drazin.N_rad q) q = 0
  rw [DrazinData.N_rad_goldstone_zero ECM.drazin q hq, map_zero, LinearMap.zero_apply]

/-- On the conjugate generalized eigenvector `u` (`M u = q`, `M q = 0`) in the kernel
of the BKM stiffness (`hessian x u u = 0`), the total collective metric isolates the
non-zero Thouless–Valatin pairing `ω q u`. -/
theorem goldstone_inertia_isolation {G : Type*} [LieRing G] [LieAlgebra R G]
    (ECM : EmergentCollectiveMetric G R V) (x q u : V)
    (hq : ECM.drazin.M q = 0) (hu : ECM.drazin.M u = q)
    (h_bkm : ECM.potential.hessian x u u = 0) :
    ECM.totalMetric x u u = ECM.ω q u := by
  dsimp [EmergentCollectiveMetric.totalMetric, InertiaTensor]
  rw [h_bkm, zero_add]
  change ECM.ω (ECM.drazin.N_rad u) u = ECM.ω q u
  rw [DrazinData.N_rad_conjugate_eq_goldstone ECM.drazin q u hq hu]

/-- Covariant Poincaré Casimir readout `P² = E² - |p|²` via `minkowskiSq4`. -/
def poincareCasimir {G : Type*} [LieRing G] [LieAlgebra R G]
    (ECM : EmergentCollectiveMetric G R V) (v : V) : ℂ :=
  minkowskiSq4 (ECM.momentum v)

/-- The Poincaré Casimir equals the determinant of the Pauli-soldered 4-momentum. -/
theorem poincareCasimir_eq_solder_det {G : Type*} [LieRing G] [LieAlgebra R G]
    (ECM : EmergentCollectiveMetric G R V) (v : V) :
    poincareCasimir ECM v = (InfoGeometry.Quantum.PauliSoldering.solder (ECM.momentum v)).det := by
  rcases h : ECM.momentum v with ⟨E, px, py, pz⟩
  rw [poincareCasimir, h, casimir_as_determinant]
  rfl

end Core

section Witness

/-- Concrete `2 × 2` nilpotent Jordan block witness (`M² = 0`, `M u = q`, `ω(q, u) = 1 ≠ 0`). -/
def witnessM : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def witnessOmega : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
def witnessQ : Fin 2 → ℂ := ![1, 0]
def witnessU : Fin 2 → ℂ := ![0, 1]

theorem witness_drazin : IsDrazinInverse witnessM (0 : Matrix (Fin 2) (Fin 2) ℂ) 2 := by
  refine IsDrazinInverse.mk (by simp) (by simp) ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessM, pow_two, pow_three]

theorem witness_noncomm : witnessM * witnessOmega ≠ witnessOmega * witnessM := by
  intro h
  have h00 := congrArg (fun A => A 0 0) h
  simp [witnessM, witnessOmega, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem witness_conjugate_inertia_nonzero :
    witnessM *ᵥ witnessQ = 0 ∧
      witnessM *ᵥ witnessU = witnessQ ∧
      (witnessQ ⬝ᵥ (witnessOmega *ᵥ witnessU)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [witnessM, witnessQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [witnessM, witnessU, witnessQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [witnessQ, witnessOmega, witnessU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Constructive inhabitant of `DrazinData` from the `2 × 2` Jordan witness. -/
def witnessDrazinData : DrazinData ℂ (Fin 2 → ℂ) where
  M := Matrix.toLin' witnessM
  M_D := 0
  h_drazin := by
    refine IsDrazinInverse.mk (by simp) (by simp) ?_
    have hm2 : witnessM * witnessM = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [witnessM, Matrix.mul_apply, Fin.sum_univ_two]
    have hpow : (Matrix.toLin' witnessM) ^ 2 = 0 := by
      rw [pow_two]
      change (Matrix.toLin' witnessM).comp (Matrix.toLin' witnessM) = 0
      rw [← Matrix.toLin'_mul, hm2, map_zero]
    simp [hpow]

/-- Constructive inhabitant of `MassieuHessian` (flat zero-stiffness witness). -/
def witnessMassieuHessian : MassieuHessian ℂ (Fin 2 → ℂ) where
  Φ _ := 0
  hessian _ := 0
  hessian_symm _ _ _ := rfl

local instance : LieRing (Matrix (Fin 2) (Fin 2) ℂ) := LieRing.ofAssociativeRing
local instance : LieAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := LieAlgebra.ofAssociativeAlgebra

/-- Constructive inhabitant of `EmergentCollectiveMetric` using the `2 × 2` witness. -/
def witnessECM : EmergentCollectiveMetric (Matrix (Fin 2) (Fin 2) ℂ) ℂ (Fin 2 → ℂ) where
  e := 0
  ω := Matrix.toBilin' witnessOmega
  drazin := witnessDrazinData
  potential := witnessMassieuHessian
  momentum _ := (1, 0, 0, 0)

theorem witnessECM_inertia_isolated :
    witnessECM.totalMetric 0 witnessU witnessU = 1 := by
  have hq : witnessECM.drazin.M witnessQ = 0 := by
    simpa [witnessECM, witnessDrazinData] using witness_conjugate_inertia_nonzero.1
  have hu : witnessECM.drazin.M witnessU = witnessQ := by
    simpa [witnessECM, witnessDrazinData] using witness_conjugate_inertia_nonzero.2.1
  rw [goldstone_inertia_isolation witnessECM 0 witnessQ witnessU hq hu rfl]
  simp [witnessECM, Matrix.toBilin'_apply', witnessQ, witnessOmega, witnessU,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Witness

end InfoGeometry.Nuclear.EmergentCollectiveMetricBridge
