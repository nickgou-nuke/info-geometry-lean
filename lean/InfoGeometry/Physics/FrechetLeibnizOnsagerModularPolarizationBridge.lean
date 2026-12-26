/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FrechetLeibnizOnsagerBridge
import InfoGeometry.OperatorAlgebra.PeirceQuantumGeometricTensor
import InfoGeometry.Physics.ArithmeticSpectralMonodromyExplicitFormula
import InfoGeometry.Canonical.DeterminantPeirceConnection
import Mathlib.Tactic.Linarith

/-!
# Fréchet–Leibniz–Onsager–Modular Polarization Bridge

Unifies quadratic polarization of `OnsagerCasimirSystem`, the second Fréchet derivative of the
Gibbs log-partition function (`FrechetLeibnizOnsagerBridge`), Lie–Jordan Peirce polarization
(`PeirceQuantumGeometricTensor`), projected Maurer–Cartan curvature trace
(`DeterminantPeirceConnection`), and reflection-twisted arithmetic BKM positivity
(`ArithmeticSpectralMonodromyExplicitFormula`).
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.FrechetLeibnizOnsagerModularPolarizationBridge

open InfoGeometry.Thermo.OnsagerClosure
open InfoGeometry.Canonical.FrechetLeibnizOnsagerBridge
open InfoGeometry.Canonical.NoncommutativeGibbsCenteredBKMCovariance
open InfoGeometry.Canonical.NoncommutativeGibbsFaithfulNormalizationBridge
open InfoGeometry.Canonical.NoncommutativeGibbsBKMHessianBridge
open InfoGeometry.Canonical.DeterminantPeirceConnection
open InfoGeometry.OperatorAlgebra.PeirceQuantumGeometricTensor
open InfoGeometry.Physics.ArithmeticSpectralMonodromyExplicitFormula

noncomputable section

section OnsagerPolarization

/-- **Theorem 1 (Onsager–Casimir Quadratic Polarization):**
For any `OnsagerCasimirSystem E`, polarizing the quadratic entropy production
`q(X) = S.totalGenerator X X` recovers `4 * S.dissipative X Y`, cancelling the
skew-symmetric `reversible` sector identically. -/
theorem onsager_polarization_recovery {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : OnsagerCasimirSystem E) (X Y : E) :
    S.totalGenerator (X + Y) (X + Y) - S.totalGenerator (X - Y) (X - Y) =
      4 * S.dissipative X Y := by
  simp only [OnsagerCasimirSystem.totalGenerator, LinearMap.add_apply,
    map_add, map_sub, LinearMap.sub_apply]
  have hsym : S.dissipative Y X = S.dissipative X Y := S.dissipative_symm Y X
  have hr1 : S.reversible X X = 0 := by have h := S.reversible_skew X X; linarith
  have hr2 : S.reversible Y Y = 0 := by have h := S.reversible_skew Y Y; linarith
  have hr3 : S.reversible Y X = -S.reversible X Y := S.reversible_skew Y X
  linarith

/-- **Theorem 2 (Fréchet Second Derivative of Log-Partition via BKM Polarization):**
The real part of `secondFDerivLogPartitionReadout H A B` is recovered by polarizing the
quadratic entropy production of `faithfulDensityBKMOnsagerCasimirSystem` on centered
observables. -/
theorem frechet_secondDeriv_polarization_eq_bkmOnsager
    {n : ℕ} (H : InfoGeometry.Canonical.FrechetLeibnizOnsagerBridge.Operator n)
    (hH : IsSelfAdjoint H) (hZ : 0 < gibbsPartitionReal H)
    (A B : InfoGeometry.Canonical.FrechetLeibnizOnsagerBridge.Operator n)
    (hA : IsSelfAdjoint A) :
    4 * (secondFDerivLogPartitionReadout H A B).re =
      (faithfulDensityBKMOnsagerCasimirSystem
        (faithfulGibbsDensity H hH hZ)
        (continuous_faithfulGibbsDensity_rpow H hH hZ)).totalGenerator
          (centeredStatistic (faithfulGibbsDensity H hH hZ) A +
            centeredStatistic (faithfulGibbsDensity H hH hZ) B)
          (centeredStatistic (faithfulGibbsDensity H hH hZ) A +
            centeredStatistic (faithfulGibbsDensity H hH hZ) B) -
      (faithfulDensityBKMOnsagerCasimirSystem
        (faithfulGibbsDensity H hH hZ)
        (continuous_faithfulGibbsDensity_rpow H hH hZ)).totalGenerator
          (centeredStatistic (faithfulGibbsDensity H hH hZ) A -
            centeredStatistic (faithfulGibbsDensity H hH hZ) B)
          (centeredStatistic (faithfulGibbsDensity H hH hZ) A -
            centeredStatistic (faithfulGibbsDensity H hH hZ) B) := by
  rw [secondFDeriv_logPartition_eq_bkmOnsagerCasimir_centered H hH hZ A B hA,
    faithfulDensityBKMOnsagerCasimirSystem_total_apply, onsager_polarization_recovery]
  rfl

end OnsagerPolarization

section LieJordanPeirceBridge

/-- **Theorem 3 (Lie–Jordan Peirce Split and Projected Curvature Trace):**
Combines the associative Lie–Jordan polarization `2 • (x * y) = [x, y] + {x, y}`,
even-sector stability of tangent Lie/Jordan products, and the projected Maurer–Cartan
curvature trace `(projectorCurvature P A B).trace = -(P * comm A B * P).trace`. -/
theorem lie_jordan_peirce_and_curvature_bridge
    {m : Type*} [Fintype m] [DecidableEq m]
    (P A B : Matrix m m ℝ) (hP : P * P = P) :
    (2 : ℕ) • (A * B) = operatorComm A B + operatorJordan A B ∧
    operatorComm (peirceTangent P A) (peirceTangent P B) ∈
      LinearMap.range (InfoGeometry.Core.PeirceGrading.even P) ∧
    (InfoGeometry.Canonical.SynthesisProjectorCurvature.projectorCurvature P A B).trace =
      -(P * InfoGeometry.Canonical.ProjectorChernWeilBianchi.comm A B * P).trace := by
  have hp : IsIdempotentElem P := hP
  exact ⟨lie_jordan_product_split A B,
    (tangent_lie_jordan_products_mem_even hp A B).1,
    determinant_peirce_curvature P A B hP⟩

/-- Explicit `Matrix (Fin 2) (Fin 2) ℝ` non-commutativity witness for the operator
polarization algebra. -/
theorem matrix2_noncomm_polarization_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end LieJordanPeirceBridge

section MasterUnification

/-- **Theorem 4 (Fréchet–Leibniz–Onsager–Modular–Weil Polarization Unification):**
Packages all four layers together:
1. Polarized second Fréchet derivative of the Gibbs log-partition function;
2. Lie–Jordan polarization of the associative operator product;
3. Projected Maurer–Cartan curvature trace;
4. Vanishing of reflection-odd arithmetic channels under `ApproximateRealization`. -/
theorem polarized_onsager_bkm_weil_unification
    {n : ℕ} (H : InfoGeometry.Canonical.FrechetLeibnizOnsagerBridge.Operator n)
    (hH : IsSelfAdjoint H) (hZ : 0 < gibbsPartitionReal H)
    (A B : InfoGeometry.Canonical.FrechetLeibnizOnsagerBridge.Operator n)
    (hA : IsSelfAdjoint A)
    {m : Type*} [Fintype m] [DecidableEq m]
    (P C D : Matrix m m ℝ) (hP : P * P = P)
    {k : ℕ} {a : Type*} [Fintype a] [DecidableEq a] {Test : Type*}
    (rho : KuboMoriBogoliubov.FaithfulDensityState a)
    (z : Fin k → ℂ) (sigma : Fin k → Fin k) (F : Fin k → ℕ → Matrix a a ℂ)
    (Weil : Test → ℝ) (E : ApproximateRealization z sigma F rho Weil)
    (hw : ∀ g, 0 ≤ Weil g)
    (s : InfoGeometry.Canonical.PrimeMellinJetSynthesis.Stage)
    (u : Fin k → ℂ)
    (hu : InfoGeometry.Canonical.ArithmeticSpectralRelativeFaithfulness.reflection sigma u = -u) :
    4 * (secondFDerivLogPartitionReadout H A B).re =
      (faithfulDensityBKMOnsagerCasimirSystem
        (faithfulGibbsDensity H hH hZ)
        (continuous_faithfulGibbsDensity_rpow H hH hZ)).totalGenerator
          (centeredStatistic (faithfulGibbsDensity H hH hZ) A +
            centeredStatistic (faithfulGibbsDensity H hH hZ) B)
          (centeredStatistic (faithfulGibbsDensity H hH hZ) A +
            centeredStatistic (faithfulGibbsDensity H hH hZ) B) -
      (faithfulDensityBKMOnsagerCasimirSystem
        (faithfulGibbsDensity H hH hZ)
        (continuous_faithfulGibbsDensity_rpow H hH hZ)).totalGenerator
          (centeredStatistic (faithfulGibbsDensity H hH hZ) A -
            centeredStatistic (faithfulGibbsDensity H hH hZ) B)
          (centeredStatistic (faithfulGibbsDensity H hH hZ) A -
            centeredStatistic (faithfulGibbsDensity H hH hZ) B) ∧
    (2 : ℕ) • (C * D) = operatorComm C D + operatorJordan C D ∧
    (InfoGeometry.Canonical.SynthesisProjectorCurvature.projectorCurvature P C D).trace =
      -(P * InfoGeometry.Canonical.ProjectorChernWeilBianchi.comm C D * P).trace ∧
    InfoGeometry.Canonical.PrimeMellinJetSynthesis.channel z F s u = 0 :=
  ⟨frechet_secondDeriv_polarization_eq_bkmOnsager H hH hZ A B hA,
    lie_jordan_product_split C D,
    determinant_peirce_curvature P C D hP,
    approximate_odd_zero rho z sigma F Weil E hw s u hu⟩

end MasterUnification

end

end InfoGeometry.Physics.FrechetLeibnizOnsagerModularPolarizationBridge
