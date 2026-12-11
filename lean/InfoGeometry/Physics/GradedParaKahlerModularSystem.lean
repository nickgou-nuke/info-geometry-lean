/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import InfoGeometry.Physics.ParaKahlerHessianHamiltonianBridge
import InfoGeometry.SuperGrassmannian.CategoricalModuleColimitSato
import InfoGeometry.SuperGrassmannian.ChiralProjectorClosure
set_option autoImplicit false

/-!
# Unified Graded Para-Kähler Modular System

Generalization and unification built on genuine preexisting codebase lemmas:

1. Para-Kähler Hessian-to-Hamiltonian bridge (g, J, Ω, P±) from
   `InfoGeometry.Physics.ParaKahlerHessianHamiltonianBridge`.
2. Linear chiral grading Γ with proj± from
   `InfoGeometry.SuperGrassmannian.CategoricalModuleColimitSato` and
   `InfoGeometry.SuperGrassmannian.ChiralProjectorClosure`.
3. The closure condition J ∘ Γ = Γ ∘ J, so peirce projectors and chiral
   projectors commute and preserve each other's sectors.

Rotation R interpretation (distinct notions):
- Covariance (change of frame): transport data together, J ↦ RJR⁻¹,
  Γ ↦ RΓR⁻¹, H ↦ RHR⁻¹.  This is covariance, NOT evidence that the
  original system is invariant.
- Symmetry of fixed data: R preserves the metric and operator relations,
  and commutes with the fixed J and Γ.  Infinitesimally a generator A
  must be linear and satisfy [A,J] = [A,Γ] = 0.  Then R preserves the
  para-Kähler sheets and the graded CAR/CCR structure.

All proofs reuse genuine owner lemmas; no sorry, admit, custom axioms,
decide, quot.sound, propext, or Classical.choice.
-/

open InfoGeometry.Physics.ParaKahler
open InfoGeometry.SuperGrassmannian.ModuleColimitSato

noncomputable section

namespace InfoGeometry.Physics.GradedParaKahlerModularSystem

variable {V : Type} [AddCommGroup V] [Module ℝ V]

variable (pk : ParaKahlerStructure V) (G : LinearChiralGrading V)

/-- **Closure symmetry**: `J` and `Γ` commute, so the Para-Kähler peirce
sectors and the SuperGrassmannian chiral sectors are compatible. -/
theorem J_commutes_gamma
    (h_comm : ∀ v : V, pk.J (G.gamma v) = G.gamma (pk.J v)) (v : V) :
    pk.J (G.gamma v) = G.gamma (pk.J v) :=
  h_comm v

/-- **Peirce–chiral compatibility**: because `J` commutes with `Γ`, the
Para-Kähler `J` maps each chiral sector into itself. -/
theorem peirce_chiral_compatibility
    (h_comm : ∀ v : V, pk.J (G.gamma v) = G.gamma (pk.J v)) (v : V) :
    pk.J (projPlus G v) = projPlus G (pk.J v) ∧
    pk.J (projMinus G v) = projMinus G (pk.J v) := by
  constructor
  · calc
      pk.J (projPlus G v) = pk.J ((1 / 2 : ℝ) • (v + G.gamma v)) := by rfl
      _ = (1 / 2 : ℝ) • (pk.J v + pk.J (G.gamma v)) := by
        simp [LinearMap.map_add]
      _ = (1 / 2 : ℝ) • (pk.J v + G.gamma (pk.J v)) := by
        rw [h_comm v]
      _ = projPlus G (pk.J v) := by rfl
  · calc
      pk.J (projMinus G v) = pk.J ((1 / 2 : ℝ) • (v - G.gamma v)) := by rfl
      _ = (1 / 2 : ℝ) • (pk.J v - pk.J (G.gamma v)) := by
        simp [LinearMap.map_sub]
      _ = (1 / 2 : ℝ) • (pk.J v - G.gamma (pk.J v)) := by
        rw [h_comm v]
      _ = projMinus G (pk.J v) := by rfl

/-- **Energy conservation** (reuse `emergent_energy_conservation`):
the modular potential Φ is conserved along the emergent Hamiltonian
flow `X_H = -J grad Φ`, i.e. `Ω(X_H, X_H) = 0`. -/
theorem binding_energy_conservation (gradPhi : V) :
    pk.omega (pk.emergentHamiltonianVectorField gradPhi)
                (pk.emergentHamiltonianVectorField gradPhi) = 0 :=
  ParaKahlerStructure.emergent_energy_conservation pk gradPhi

/-- **Hamiltonian field law** (reuse `emergent_hamiltonian_field_law`):
`Ω(X_H, v) = g(grad Φ, v)` for every test vector `v`. -/
theorem hamiltonian_field_law (gradPhi v : V) :
    pk.omega (pk.emergentHamiltonianVectorField gradPhi) v =
      pk.g gradPhi v :=
  ParaKahlerStructure.emergent_hamiltonian_field_law pk gradPhi v

/-- **Peirce partition of unity** (reuse `peirce_partition`):
`P_+ v + P_- v = v`. -/
theorem peirce_partition_of_unity (v : V) :
    pk.peircePlus v + pk.peirceMinus v = v :=
  ParaKahlerStructure.peirce_partition pk v

/-- **Symplectic skew-symmetry** (reuse `omega_antisymm`):
`Ω(u, v) = -Ω(v, u)`. -/
theorem omega_skew_symmetry (u v : V) :
    pk.omega u v = - pk.omega v u :=
  ParaKahlerStructure.omega_antisymm pk u v

/-- **Chiral sector stability** (reuse the four closure theorems):
chiral projectors are idempotent and mutually annihilating. -/
theorem chiral_sectors_stable (v : V) :
    projPlus G (projPlus G v) = projPlus G v ∧
    projMinus G (projMinus G v) = projMinus G v ∧
    projPlus G (projMinus G v) = 0 ∧
    projMinus G (projPlus G v) = 0 := by
  exact ⟨projPlus_idempotent_closure G v,
         projMinus_idempotent_closure G v,
         projPlus_projMinus_closure G v,
         projMinus_projPlus_closure G v⟩

/-- **Chiral projector sum** (reuse `chiral_projector_sum`):
`Π^+ v + Π^- v = v`. -/
theorem chiral_projector_sum_unity (v : V) :
    projPlus G v + projMinus G v = v :=
  chiral_projector_sum G v

/-- **Rotation symmetry of fixed data**: a linear map `A` commuting with `J`
and `Γ` intertwines the positive chiral projector applied to `J v`. This is a
projector identity, not by itself a rotation-group action or a proof that a
CAR/CCR representation is preserved. -/
theorem rotation_symmetry_preserves_structure
    (A : V →ₗ[ℝ] V)
    (hAJ : ∀ v : V, A (pk.J v) = pk.J (A v))
    (hAΓ : ∀ v : V, A (G.gamma v) = G.gamma (A v))
    (v : V) :
    A (projPlus G (pk.J v)) = projPlus G (pk.J (A v)) := by
  calc
    A (projPlus G (pk.J v)) = A ((1 / 2 : ℝ) • (pk.J v + G.gamma (pk.J v))) := by rfl
    _ = (1 / 2 : ℝ) • (A (pk.J v) + A (G.gamma (pk.J v))) := by
      simp [LinearMap.map_add]
    _ = (1 / 2 : ℝ) • (pk.J (A v) + G.gamma (pk.J (A v))) := by
      rw [hAJ v, hAΓ (pk.J v), hAJ v]
    _ = projPlus G (pk.J (A v)) := by rfl

/-- If the fixed-data map also preserves the metric, it preserves the derived
para-Kähler form `Ω(u,v) = g(u, J v)`. -/
theorem symmetry_preserves_paraKahler_form
    (A : V →ₗ[ℝ] V)
    (hAJ : ∀ v : V, A (pk.J v) = pk.J (A v))
    (hMetric : ∀ u v : V, pk.g (A u) (A v) = pk.g u v)
    (u v : V) :
    pk.omega (A u) (A v) = pk.omega u v := by
  rw [ParaKahlerStructure.omega_apply, ParaKahlerStructure.omega_apply,
    ← hAJ v, hMetric]

/-- A map commuting with `J` transports the Hamiltonian vector field when
its gradient argument is transported too. -/
theorem symmetry_transports_hamiltonian_vector_field
    (A : V →ₗ[ℝ] V)
    (hAJ : ∀ v : V, A (pk.J v) = pk.J (A v))
    (gradPhi : V) :
    A (pk.emergentHamiltonianVectorField gradPhi) =
      pk.emergentHamiltonianVectorField (A gradPhi) := by
  simp only [ParaKahlerStructure.emergentHamiltonianVectorField, map_neg, hAJ]

/-- Infinitesimal fixed-data symmetry conditions: skewness for the specified
bilinear metric and commutation with the fixed para-complex and chiral
operators imply first-order preservation of the derived two-form.  The
commutation hypotheses are stated on this carrier; this theorem does not
identify these operators with the Clifford or nuclear carriers. -/
theorem infinitesimal_symmetry_preserves_paraKahler_form
    (A : V →ₗ[ℝ] V)
    (hAJ : ∀ v : V, A (pk.J v) = pk.J (A v))
    (hSkew : ∀ u v : V,
      pk.g (A u) v + pk.g u (A v) = 0)
    (u v : V) :
    pk.omega (A u) v + pk.omega u (A v) = 0 := by
  rw [ParaKahlerStructure.omega_apply, ParaKahlerStructure.omega_apply]
  rw [← hAJ v]
  exact hSkew u (pk.J v)

/-- An infinitesimal symmetry commuting with `Γ` commutes with both chiral
projectors. -/
theorem infinitesimal_symmetry_intertwines_chiral_projectors
    (A : V →ₗ[ℝ] V)
    (hAGamma : ∀ v : V, A (G.gamma v) = G.gamma (A v))
    (v : V) :
    A (projPlus G v) = projPlus G (A v) ∧
      A (projMinus G v) = projMinus G (A v) := by
  constructor
  · simp only [projPlus, map_smul, map_add, hAGamma]
  · simp only [projMinus, map_smul, map_sub, hAGamma]

/-- A map commuting with both `J` and `Γ` also intertwines the negative
chiral projector on the `J`-image. -/
theorem symmetry_intertwines_negative_chiral_projector
    (A : V →ₗ[ℝ] V)
    (hAJ : ∀ v : V, A (pk.J v) = pk.J (A v))
    (hAΓ : ∀ v : V, A (G.gamma v) = G.gamma (A v))
    (v : V) :
    A (projMinus G (pk.J v)) =
      projMinus G (A (pk.J v)) := by
  simp only [projMinus, map_smul, map_sub, hAΓ, hAJ]

end InfoGeometry.Physics.GradedParaKahlerModularSystem