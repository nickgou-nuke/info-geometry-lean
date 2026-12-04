/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FiniteIncidenceGaussBonnetStokes
import InfoGeometry.Canonical.DiscreteGaussBonnetKleinBridge
import InfoGeometry.Geometry.BilingualAnalyticity
import InfoGeometry.Canonical.HestenesAnalyticity
import InfoGeometry.Canonical.BilingualRealHestenesDictionary
import InfoGeometry.Canonical.ZeroHolonomyAnalyticity
import InfoGeometry.Canonical.AnalyticalIndexCore
import InfoGeometry.Analytic.HKColimitAnalyticity
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false

/-!
# Multilingual Rosetta: Hestenes–Krein–Gauss–Bonnet–Stokes Analyticity & Fredholm Index

Corridor 1 synthesis under the four-part **Multilingual Rosetta** discipline:
1. **Repo-native**: Reuses `FiniteIncidenceGaussBonnetStokes`, `DiscreteGaussBonnetKleinBridge`,
   `ZeroHolonomyAnalyticity`, `BilingualAnalyticity`, `HestenesAnalyticity`,
   `BilingualRealHestenesDictionary`, `AnalyticalIndexCore`, `HKColimitAnalyticity`, and
   `UHFInductiveColimitBoundary` (the cylinder-coherence owner underlying
   `SouriauBostConnesAnalytic`), plus `hodgeGamma`, `hodgeDirac`,
   `krein_mckean_singer_gauss_bonnet`, `riemRotor`, and `kreinRotor`.
2. **Mathlib-native**: Finite-dim `IsFredholm`, `LinearMap.index`, `ContinuousLinearMap.adjoint`,
   and `HasDerivAt` in `Matrix (Fin 2) (Fin 2) ℝ` (`Pi.topologicalSpace`).
3. **Comparison theorems**: `bilingual_zeroHolonomy_rosetta_bundle`,
   `analyticalIndex_hodgeDiracOp_eq_linearMap_index`, `hodgeDirac_matrix_fredholm_index_bridge`,
   `riemRotor_logarithmic_soldering_hasDerivAt`, `kreinRotor_logarithmic_soldering_hasDerivAt`,
   and `riemRotor_eq_bivectorRotor`.
4. **Descent note & `BUCKET 3` boundary**: All Gauss–Bonnet–Stokes, McKean–Singer, and
   `analyticalIndex`/`LinearMap.index` results proven here are `[finite stage]` or
   `[algebraic direct limit]` (`SenseD`). Smooth de Rham–Stokes, infinite-dim Sobolev Dirac
   Fredholmness, and heat-kernel `t → 0⁺` asymptotics remain quarantined in **`BUCKET 3`**.
-/

noncomputable section

open scoped BigOperators Matrix InnerProductSpace
open Matrix

namespace InfoGeometry.Canonical.GaussBonnetStokesHestenesKrein

open InfoGeometry.Canonical.FiniteIncidenceGaussBonnetStokes DiscreteGaussBonnetKleinBridge
  InfoGeometry.Geometry.BilingualAnalyticity InfoGeometry.Canonical.HestenesAnalyticity
  InfoGeometry.Canonical.BilingualRealHestenesDictionary InfoGeometry.Canonical.ZeroHolonomyAnalyticity
  InfoGeometry.Canonical.AnalyticalIndex InfoGeometry.Analytic.HKColimitAnalyticity
  InfoGeometry.Canonical.UHFInductiveColimitBoundary

/-! ### Section 1: Four Disjoint Semantic Senses (`SenseA..SenseD`) -/

/-- The four strictly disjoint repository senses of "analytic". -/
inductive AnalyticSemanticSense : Type
  | SenseA_NativeMathlibDifferentialIntegralOperator
  | SenseB_PhaseLinearCauchyRiemannHestenesKrein
  | SenseC_ChiralAnalyticalIndexAtiyahSingerBottDirac
  | SenseD_FilteredColimitFiniteStageContinuumTransport
  deriving DecidableEq, Repr

/-- All four semantic senses of "analytic" are pairwise distinct. -/
theorem AnalyticSemanticSense.pairwise_distinct :
    AnalyticSemanticSense.SenseA_NativeMathlibDifferentialIntegralOperator ≠
      AnalyticSemanticSense.SenseB_PhaseLinearCauchyRiemannHestenesKrein ∧
    AnalyticSemanticSense.SenseA_NativeMathlibDifferentialIntegralOperator ≠
      AnalyticSemanticSense.SenseC_ChiralAnalyticalIndexAtiyahSingerBottDirac ∧
    AnalyticSemanticSense.SenseA_NativeMathlibDifferentialIntegralOperator ≠
      AnalyticSemanticSense.SenseD_FilteredColimitFiniteStageContinuumTransport ∧
    AnalyticSemanticSense.SenseB_PhaseLinearCauchyRiemannHestenesKrein ≠
      AnalyticSemanticSense.SenseC_ChiralAnalyticalIndexAtiyahSingerBottDirac ∧
    AnalyticSemanticSense.SenseB_PhaseLinearCauchyRiemannHestenesKrein ≠
      AnalyticSemanticSense.SenseD_FilteredColimitFiniteStageContinuumTransport ∧
    AnalyticSemanticSense.SenseC_ChiralAnalyticalIndexAtiyahSingerBottDirac ≠
      AnalyticSemanticSense.SenseD_FilteredColimitFiniteStageContinuumTransport :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Rosetta Part 2 (Mathlib-native Fredholmness)**: every continuous `ℝ`-linear map
between finite-dimensional normed real spaces satisfies `ContinuousLinearMap.IsFredholm`. -/
theorem isFredholm_of_finiteDimensional
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (u : E →L[ℝ] F) :
    u.IsFredholm :=
  ⟨ContinuousLinearMap.isStrictMap_of_finiteDimensional u, u.range.closed_of_finiteDimensional,
    inferInstance, Submodule.CoFG.of_finite, u.ker_closedComplemented_of_finiteDimensional_range⟩

/-- `SenseA` witness: native Mathlib `AnalyticAt ℂ` and `ContinuousLinearMap.IsFredholm`. -/
theorem senseA_witness {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hU : IsOpen U) (hz : z ∈ U) (hf : Complex.IsConservativeOn f U) (hc : ContinuousOn f U) :
    AnalyticAt ℂ f z ∧ ContinuousLinearMap.IsFredholm (ContinuousLinearMap.id ℝ ℂ) :=
  ⟨zeroRectangularHolonomyOn_to_analyticAt hU hz
      (isConservativeOn_iff_zeroRectangularHolonomyOn.mp hf) hc,
    isFredholm_of_finiteDimensional (ContinuousLinearMap.id ℝ ℂ)⟩

/-- `SenseB` witness: phase-linear Hestenes differentials and zero rectangular holonomy. -/
theorem senseB_witness {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (dF : InfoGeometry.Krein.DoubledSpace E →L[ℝ] InfoGeometry.Krein.DoubledSpace F)
    (f : ℂ → ℂ) (U : Set ℂ) :
    (Complex.IsConservativeOn f U ↔ ZeroRectangularHolonomyOn f U) ∧
      (IsHestenesHolomorphicDifferential (E := E) (F := F) dF ↔
        (clockPhaseStructure (E := E)).IsPhaseLinearMap dF (clockPhaseStructure (E := F))) :=
  ⟨isConservativeOn_iff_zeroRectangularHolonomyOn,
    isHestenesHolomorphicDifferential_iff_isPhaseLinearMap dF⟩

/-- `SenseC` witness: finite-dimensional chiral `analyticalIndex`. -/
theorem senseC_witness {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D Γ : InfoGeometry.Canonical.BottDirac.Endomorphism V) :
    analyticalIndex D (-Γ) = -analyticalIndex D Γ :=
  analyticalIndex_neg_grading_eq_neg D Γ

/-- `SenseD` witness: algebraic `AddCommGroup.DirectLimit` phase law and cylinder coherence. -/
theorem senseD_witness {Stage : ℕ → Type*} [∀ n, AddCommGroup (Stage n)]
    {f : ∀ m n : ℕ, m ≤ n → Stage m →+ Stage n}
    (J : FilteredKreinPhaseFamily Stage f) (z : AddCommGroup.DirectLimit Stage f)
    (n : ℕ) (obs : InfoGeometry.Canonical.UHFInductiveColimitBoundary.DiagAlg n) :
    FilteredKreinPhaseFamily.directLimitPhase Stage f J
        (FilteredKreinPhaseFamily.directLimitPhase Stage f J z) = -z ∧
      cylinder (n + 1)
        (InfoGeometry.Canonical.UHFInductiveColimitBoundary.diagEmbedSucc n obs) =
          cylinder n obs :=
  ⟨FilteredKreinPhaseFamily.directLimitPhase_sq_apply Stage f J z,
    cylinder_compatible_succ n obs⟩

/-! ### Section 2: Rosetta Part 1a — Discrete Gauss–Bonnet–Stokes Reuse & `SenseB` Coherence -/

/-- **Discrete Combinatorial Gauss–Bonnet Theorem** (`FiniteIncidenceGaussBonnetStokes.incidence_curvature_sum`). -/
theorem discrete_gauss_bonnet
    {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    (edgeInc : V → E → ℝ) (faceInc : V → F → ℝ) (faceCard : F → ℝ)
    (hFaceNe : ∀ f : F, faceCard f ≠ 0) (hEdge : ∀ e : E, (∑ v : V, edgeInc v e) = 2)
    (hFace : ∀ f : F, (∑ v : V, faceInc v f) = faceCard f) :
    (∑ v : V, (1 - (1 / 2 : ℝ) * (∑ e : E, edgeInc v e) +
      ∑ f : F, faceInc v f / faceCard f)) =
      (Fintype.card V : ℝ) - (Fintype.card E : ℝ) + (Fintype.card F : ℝ) :=
  incidence_curvature_sum edgeInc faceInc faceCard hFaceNe hEdge hFace

/-- **Discrete 2D Stokes / Green Boundary Inflow Theorem** (`FiniteIncidenceGaussBonnetStokes.rectangular_stokes`). -/
theorem discrete_2d_stokes_boundary_inflow (vx vy : ℕ → ℕ → ℝ) (M N : ℕ) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, cellCirculation vx vy i j) =
      (∑ i ∈ Finset.range M, (vx i 0 - vx i N)) + (∑ j ∈ Finset.range N, (vy M j - vy 0 j)) :=
  rectangular_stokes vx vy M N

/-- **Klein Bottle 5–7 Dipole Pairing** (`DiscreteGaussBonnetKleinBridge`). -/
theorem klein_bottle_5_7_dipole_pairing (L : HexagonalLatticeWithDefects)
    (hgb : L.totalDiscreteCurvature = 6 * HexagonalLatticeWithDefects.eulerCharacteristicKleinBottle) :
    L.N5 = L.N7 :=
  L.klein_bottle_forces_5_7_dipole_pairing hgb

/-- **Rosetta Coherence Bundle (`SenseA` ↔ `SenseB`)**. -/
theorem bilingual_zeroHolonomy_rosetta_bundle
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ} (hU : IsOpen U) (hz : z ∈ U)
    (hZero : ZeroRectangularHolonomyOn f U) (hCont : ContinuousOn f U)
    (dF : InfoGeometry.Krein.DoubledSpace E →L[ℝ] InfoGeometry.Krein.DoubledSpace F)
    {x : ℝ} (hx : 0 < x) :
    (Complex.IsConservativeOn f U ↔ ZeroRectangularHolonomyOn f U) ∧ AnalyticAt ℂ f z ∧
      Nonempty (CauchyAnalyticAt complexPhaseStructure complexPhaseStructure f z) ∧
      (IsHestenesHolomorphicDifferential (E := E) (F := F) dF ↔
        (clockPhaseStructure (E := E)).IsPhaseLinearMap dF (clockPhaseStructure (E := F))) ∧
      InfoGeometry.Krein.cl11_relations
        (InfoGeometry.Krein.modular_j (E := E)) (InfoGeometry.Krein.spectral_epsilon (E := E)) ∧
      dikinFilter x = weylVicinityFilter (fun t => -Real.log t) x :=
  ⟨isConservativeOn_iff_zeroRectangularHolonomyOn,
    zeroRectangularHolonomyOn_to_analyticAt hU hz hZero hCont,
    ⟨zeroRectangularHolonomyOn_to_cauchyAnalyticAt hU hz hZero hCont⟩,
    isHestenesHolomorphicDifferential_iff_isPhaseLinearMap dF,
    realDoubled_cl11_relations (E := E), dikinFilter_eq_weylVicinityFilter hx⟩

/-! ### Section 3: Rosetta Part 1b — Krein–McKean–Singer Hodge–Dirac (`SenseC`) -/

/-- Graded cochain cut `Γ = diag(+I_{nP}, -I_{nM})` on `Fin nP ⊕ Fin nM`. -/
def hodgeGamma (nP nM : ℕ) : Matrix (Fin nP ⊕ Fin nM) (Fin nP ⊕ Fin nM) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

/-- Hestenes–Peirce Hodge–Dirac operator `D = [[0, dᵀ], [d, 0]]` on `Fin nP ⊕ Fin nM`. -/
def hodgeDirac {nP nM : ℕ} (d : Matrix (Fin nM) (Fin nP) ℝ) :
    Matrix (Fin nP ⊕ Fin nM) (Fin nP ⊕ Fin nM) ℝ :=
  Matrix.of fun i j => match i, j with
    | .inl _, .inl _ => 0 | .inl a, .inr b => d b a
    | .inr b, .inl a => d b a | .inr _, .inr _ => 0

/-- **Krein–McKean–Singer Gauss–Bonnet–Hodge Theorem (`SenseC`, `[finite stage]`)**. -/
theorem krein_mckean_singer_gauss_bonnet {nP nM : ℕ}
    (d : Matrix (Fin nM) (Fin nP) ℝ) (N : ℕ) (c : ℕ → ℝ) (hc0 : c 0 = 1) :
    let Γ := hodgeGamma nP nM
    let D := hodgeDirac d
    (Γ * D = -(D * Γ)) ∧ (Dᵀ = D) ∧
    (Matrix.trace Γ = (nP : ℝ) - (nM : ℝ)) ∧
    (∀ k : ℕ, Matrix.trace (Γ * D ^ (2 * (k + 1))) = 0) ∧
    (Matrix.trace (Γ * ∑ k ∈ Finset.range (N + 1), c k • D ^ (2 * k)) =
      (nP : ℝ) - (nM : ℝ)) := by
  have hOdd : hodgeGamma nP nM * hodgeDirac d = -(hodgeDirac d * hodgeGamma nP nM) := by
    ext i j
    simp only [hodgeGamma, hodgeDirac, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.neg_apply, Matrix.of_apply]
    cases i <;> cases j <;> simp
  have hSym : (hodgeDirac d)ᵀ = hodgeDirac d := by
    ext i j; cases i <;> cases j <;> simp [hodgeDirac]
  have hTraceG : Matrix.trace (hodgeGamma nP nM) = (nP : ℝ) - (nM : ℝ) := by
    simp [hodgeGamma, Matrix.trace, Matrix.diag]; ring
  have hEvenZero : ∀ k : ℕ, Matrix.trace (hodgeGamma nP nM * hodgeDirac d ^ (2 * (k + 1))) = 0 := by
    intro k
    have hFlip : ∀ X : Matrix (Fin nP ⊕ Fin nM) (Fin nP ⊕ Fin nM) ℝ,
        Matrix.trace (hodgeGamma nP nM * (X * hodgeDirac d)) =
          -Matrix.trace (hodgeGamma nP nM * (hodgeDirac d * X)) := fun X => by
      calc Matrix.trace (hodgeGamma nP nM * (X * hodgeDirac d))
          = Matrix.trace (hodgeDirac d * (hodgeGamma nP nM * X)) := by
              rw [← Matrix.mul_assoc]; exact Matrix.trace_mul_comm _ _
        _ = Matrix.trace (-(hodgeGamma nP nM * hodgeDirac d) * X) := by
              rw [← Matrix.mul_assoc, hOdd, neg_neg]
        _ = -Matrix.trace (hodgeGamma nP nM * (hodgeDirac d * X)) := by
              rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
    have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have h1 : hodgeDirac d ^ (2 * (k + 1)) = hodgeDirac d * hodgeDirac d ^ (2 * k + 1) := by
      rw [heq, pow_succ']
    have h2 : hodgeDirac d ^ (2 * (k + 1)) = hodgeDirac d ^ (2 * k + 1) * hodgeDirac d := by
      rw [heq, pow_succ]
    have hDouble : 2 * Matrix.trace (hodgeGamma nP nM * hodgeDirac d ^ (2 * (k + 1))) = 0 := by
      calc 2 * Matrix.trace (hodgeGamma nP nM * hodgeDirac d ^ (2 * (k + 1)))
          = Matrix.trace (hodgeGamma nP nM * (hodgeDirac d * hodgeDirac d ^ (2 * k + 1))) +
            Matrix.trace (hodgeGamma nP nM * (hodgeDirac d ^ (2 * k + 1) * hodgeDirac d)) := by
              rw [two_mul]; nth_rw 1 [h1]; rw [h2]
        _ = 0 := by rw [hFlip (hodgeDirac d ^ (2 * k + 1)), add_neg_cancel]
    linarith
  refine ⟨hOdd, hSym, hTraceG, hEvenZero, ?_⟩
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, hc0, one_smul, mul_one, hTraceG]
  rw [Finset.sum_eq_zero (fun k _ => by rw [Matrix.mul_smul, Matrix.trace_smul, hEvenZero k, smul_zero]), zero_add]

/-! ### Section 4: Rosetta Parts 2 & 3a — Mathlib `IsFredholm` / `LinearMap.index` ↔ `analyticalIndex` -/

/-- Chiral splitting involution `Γ(x, y) = (x, -y)` on `Hp × Hm`. -/
def chiralSplitOp (Hp Hm : Type*) [AddCommGroup Hp] [Module ℝ Hp] [AddCommGroup Hm] [Module ℝ Hm] :
    InfoGeometry.Canonical.BottDirac.Endomorphism (Hp × Hm) where
  toFun p := (p.1, -p.2)
  map_add' _ _ := by ext <;> (dsimp; try abel)
  map_smul' _ _ := by ext <;> simp [smul_neg]

/-- Block off-diagonal Hodge–Dirac operator `D(x, y) = (dAdj y, d x)` on `Hp × Hm`. -/
def hodgeDiracOp {Hp Hm : Type*} [AddCommGroup Hp] [Module ℝ Hp] [AddCommGroup Hm] [Module ℝ Hm]
    (d : Hp →ₗ[ℝ] Hm) (dAdj : Hm →ₗ[ℝ] Hp) :
    InfoGeometry.Canonical.BottDirac.Endomorphism (Hp × Hm) where
  toFun p := (dAdj p.2, d p.1)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

theorem chiralSplitOp_comp_self (Hp Hm : Type*) [AddCommGroup Hp] [Module ℝ Hp]
    [AddCommGroup Hm] [Module ℝ Hm] :
    (chiralSplitOp Hp Hm).comp (chiralSplitOp Hp Hm) = LinearMap.id := by ext p <;> simp [chiralSplitOp]

theorem hodgeDiracOp_anticomm_chiralSplitOp {Hp Hm : Type*} [AddCommGroup Hp] [Module ℝ Hp]
    [AddCommGroup Hm] [Module ℝ Hm] (d : Hp →ₗ[ℝ] Hm) (dAdj : Hm →ₗ[ℝ] Hp) :
    (hodgeDiracOp d dAdj).comp (chiralSplitOp Hp Hm) +
      (chiralSplitOp Hp Hm).comp (hodgeDiracOp d dAdj) = 0 := by ext p <;> simp [hodgeDiracOp, chiralSplitOp]

/-- Positive chiral kernel slice of `hodgeDiracOp d dAdj` is linearly equivalent to `ker d`. -/
def chiralKernelSlicePlusEquivKer {Hp Hm : Type*} [AddCommGroup Hp] [Module ℝ Hp]
    [AddCommGroup Hm] [Module ℝ Hm] (d : Hp →ₗ[ℝ] Hm) (dAdj : Hm →ₗ[ℝ] Hp) :
    chiralKernelSlicePlus (hodgeDiracOp d dAdj) (chiralSplitOp Hp Hm) ≃ₗ[ℝ] LinearMap.ker d where
  toFun p := ⟨p.1.1, by simpa [hodgeDiracOp] using congrArg Prod.snd p.2.1⟩
  invFun x := ⟨(x.1, 0), by
    refine ⟨by ext <;> simp [hodgeDiracOp, LinearMap.mem_ker.mp x.2], ⟨(x.1, 0), ?_⟩⟩
    ext <;> simp [chiralProjectorPlus, chiralSplitOp]
    rw [← add_smul]; norm_num⟩
  left_inv p := by
    ext; · rfl
    · obtain ⟨⟨_, _⟩, hp⟩ := p.2.2; simpa [chiralProjectorPlus, chiralSplitOp] using congrArg Prod.snd hp
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Negative chiral kernel slice of `hodgeDiracOp d dAdj` is linearly equivalent to `ker dAdj`. -/
def chiralKernelSliceMinusEquivKer {Hp Hm : Type*} [AddCommGroup Hp] [Module ℝ Hp]
    [AddCommGroup Hm] [Module ℝ Hm] (d : Hp →ₗ[ℝ] Hm) (dAdj : Hm →ₗ[ℝ] Hp) :
    chiralKernelSliceMinus (hodgeDiracOp d dAdj) (chiralSplitOp Hp Hm) ≃ₗ[ℝ] LinearMap.ker dAdj where
  toFun p := ⟨p.1.2, by simpa [hodgeDiracOp] using congrArg Prod.fst p.2.1⟩
  invFun y := ⟨(0, y.1), by
    refine ⟨by ext <;> simp [hodgeDiracOp, LinearMap.mem_ker.mp y.2], ⟨(0, y.1), ?_⟩⟩
    ext <;> simp [chiralProjectorMinus, chiralSplitOp]
    rw [← add_smul]; norm_num⟩
  left_inv p := by
    ext
    · obtain ⟨⟨_, _⟩, hp⟩ := p.2.2; simpa [chiralProjectorMinus, chiralSplitOp] using congrArg Prod.fst hp
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Rosetta Part 3a (`SenseC` `analyticalIndex` ↔ Mathlib `LinearMap.index`)**. -/
theorem analyticalIndex_hodgeDiracOp_eq_linearMap_index
    {Hp Hm : Type*}
    [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [FiniteDimensional ℝ Hp] [CompleteSpace Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] [FiniteDimensional ℝ Hm] [CompleteSpace Hm]
    (d : Hp →L[ℝ] Hm) :
    analyticalIndex (hodgeDiracOp (d : Hp →ₗ[ℝ] Hm) (d.adjoint : Hm →ₗ[ℝ] Hp))
        (chiralSplitOp Hp Hm) = (d : Hp →ₗ[ℝ] Hm).index ∧
    (d : Hp →ₗ[ℝ] Hm).index = (Module.finrank ℝ Hp : ℤ) - (Module.finrank ℝ Hm : ℤ) := by
  have hPlus := (chiralKernelSlicePlusEquivKer (d : Hp →ₗ[ℝ] Hm) (d.adjoint : Hm →ₗ[ℝ] Hp)).finrank_eq
  have hMinus := (chiralKernelSliceMinusEquivKer (d : Hp →ₗ[ℝ] Hm) (d.adjoint : Hm →ₗ[ℝ] Hp)).finrank_eq
  have hCoker : Module.finrank ℝ (LinearMap.ker (d.adjoint : Hm →ₗ[ℝ] Hp)) =
      Module.finrank ℝ (Hm ⧸ LinearMap.range (d : Hp →ₗ[ℝ] Hm)) := by
    have h1 := d.range.finrank_add_finrank_orthogonal
    have h2 := d.range.finrank_quotient_add_finrank
    have h3 : Module.finrank ℝ d.rangeᗮ =
        Module.finrank ℝ (LinearMap.ker (d.adjoint : Hm →ₗ[ℝ] Hp)) := by rw [d.orthogonal_range]
    have h4 : (d.range : Submodule ℝ Hm) = LinearMap.range (d : Hp →ₗ[ℝ] Hm) := rfl
    omega
  refine ⟨?_, LinearMap.index_eq_of_finiteDimensional⟩
  unfold analyticalIndex
  rw [hPlus, hMinus, hCoker, LinearMap.index_eq_finrank_sub]

/-- **Matrix Hodge–Dirac Fredholm & Supertrace Bridge**. -/
theorem hodgeDirac_matrix_fredholm_index_bridge {nP nM : ℕ} (d : Matrix (Fin nM) (Fin nP) ℝ) :
    let dCLM : EuclideanSpace ℝ (Fin nP) →L[ℝ] EuclideanSpace ℝ (Fin nM) :=
      d.toEuclideanLin.toContinuousLinearMap
    dCLM.IsFredholm ∧
      (d.transpose.toEuclideanLin = (dCLM.adjoint : EuclideanSpace ℝ (Fin nM) →ₗ[ℝ] EuclideanSpace ℝ (Fin nP))) ∧
      analyticalIndex (hodgeDiracOp (dCLM : EuclideanSpace ℝ (Fin nP) →ₗ[ℝ] EuclideanSpace ℝ (Fin nM))
          (dCLM.adjoint : EuclideanSpace ℝ (Fin nM) →ₗ[ℝ] EuclideanSpace ℝ (Fin nP)))
          (chiralSplitOp (EuclideanSpace ℝ (Fin nP)) (EuclideanSpace ℝ (Fin nM))) =
        (dCLM : EuclideanSpace ℝ (Fin nP) →ₗ[ℝ] EuclideanSpace ℝ (Fin nM)).index ∧
      (dCLM : EuclideanSpace ℝ (Fin nP) →ₗ[ℝ] EuclideanSpace ℝ (Fin nM)).index = (nP : ℤ) - (nM : ℤ) ∧
      Matrix.trace (hodgeGamma nP nM) = (((nP : ℤ) - (nM : ℤ)) : ℝ) := by
  intro dCLM
  obtain ⟨hAna, hIdx⟩ := analyticalIndex_hodgeDiracOp_eq_linearMap_index dCLM
  have hAdj : d.transpose.toEuclideanLin =
      (dCLM.adjoint : EuclideanSpace ℝ (Fin nM) →ₗ[ℝ] EuclideanSpace ℝ (Fin nP)) := by
    have hct := Matrix.toEuclideanLin_conjTranspose_eq_adjoint d
    have hReal : dᴴ = dᵀ := rfl
    rw [← hReal, hct, ← dCLM.adjoint_toLinearMap]; rfl
  have hDim : (dCLM : EuclideanSpace ℝ (Fin nP) →ₗ[ℝ] EuclideanSpace ℝ (Fin nM)).index =
      (nP : ℤ) - (nM : ℤ) := by rw [hIdx, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hTr : Matrix.trace (hodgeGamma nP nM) = (((nP : ℤ) - (nM : ℤ)) : ℝ) := by
    simpa [Int.cast_sub, Int.cast_natCast] using (krein_mckean_singer_gauss_bonnet d 0 (fun _ => 1) rfl).2.2.1
  exact ⟨isFredholm_of_finiteDimensional dCLM, hAdj, hAna, hDim, hTr⟩

/-! ### Section 5: Rosetta Parts 1c, 2b & 3b — Hestenes `SO(2)` vs. Krein `SO⁺(1,1)` Rotors & Soldering -/

def zCut2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def eps2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Explicit non-commutativity and `Cl(1,1)` anticommutator witness for `(zCut2, eps2)`. -/
theorem zCut2_eps2_anticomm_ne :
    zCut2 * eps2 = -(eps2 * zCut2) ∧ zCut2 * eps2 ≠ eps2 * zCut2 := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
      simp [zCut2, eps2, Matrix.mul_apply, Fin.sum_univ_two], fun h => ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [zCut2, eps2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Hestenes Riemannian spin rotor `R(θ) = cos θ • I₂ + sin θ • ε` (`ε² = -I₂`, zero complex `i`). -/
def riemRotor (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • eps2

/-- Hestenes Krein/Lorentzian boost rotor `B(η) = cosh η • I₂ + sinh η • Z` (`Z² = +I₂`). -/
def kreinRotor (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cosh η • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh η • zCut2

/-- Directional derivative of `riemRotor (θ ·)` along tangent speed `dθ`. -/
def riemRotorDeriv (θ dθ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-dθ * Real.sin θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (dθ * Real.cos θ) • eps2

/-- Directional derivative of `kreinRotor (η ·)` along tangent rapidity `dη`. -/
def kreinRotorDeriv (η dη : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (dη * Real.sinh η) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (dη * Real.cosh η) • zCut2

/-- **Hestenes Riemannian vs. Krein Rotor & Spin-Connection Theorem** (`SO(2)` vs. `SO⁺(1,1)`
group law, unit determinant, and algebraic logarithmic soldering `g⁻¹ D g`). -/
theorem hestenes_riem_vs_krein_rotor_connections (θ₁ θ₂ η₁ η₂ dθ dη : ℝ) :
    (riemRotor θ₁ * riemRotor θ₂ = riemRotor (θ₁ + θ₂)) ∧ ((riemRotor θ₁).det = 1) ∧
    (riemRotor (-θ₁) * riemRotorDeriv θ₁ dθ = dθ • eps2) ∧
    (kreinRotor η₁ * kreinRotor η₂ = kreinRotor (η₁ + η₂)) ∧ ((kreinRotor η₁).det = 1) ∧
    (kreinRotor (-η₁) * kreinRotorDeriv η₁ dη = dη • zCut2) := by
  have hz2 : zCut2 * zCut2 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [zCut2, Matrix.mul_apply, Fin.sum_univ_two]
  have hdetK : ∀ a b : ℝ, (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • zCut2).det = a ^ 2 - b ^ 2 := by
    intro a b; simp [zCut2, Matrix.det_fin_two]; ring
  have hR : dθ * Real.cos θ₁ ^ 2 + dθ * Real.sin θ₁ ^ 2 = dθ := by
    calc dθ * Real.cos θ₁ ^ 2 + dθ * Real.sin θ₁ ^ 2
        = dθ * (Real.cos θ₁ ^ 2 + Real.sin θ₁ ^ 2) := by ring
      _ = dθ := by rw [Real.cos_sq_add_sin_sq θ₁, mul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [riemRotor, eps2, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · simp [riemRotor, eps2, Matrix.det_fin_two]; linarith [Real.cos_sq_add_sin_sq θ₁]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [riemRotor, riemRotorDeriv, eps2, Real.cos_neg, Real.sin_neg,
        Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hR]
  · unfold kreinRotor
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hz2, Real.cosh_add, Real.sinh_add,
      add_smul, smul_smul]
    simp only [mul_comm (Real.cosh η₂), mul_comm (Real.sinh η₂)]
    abel
  · rw [kreinRotor, hdetK]; exact Real.cosh_sq_sub_sinh_sq η₁
  · unfold kreinRotor kreinRotorDeriv
    rw [add_mul, mul_add, mul_add]
    simp only [Real.cosh_neg, Real.sinh_neg, neg_smul, neg_mul, smul_mul_smul_comm,
      one_mul, mul_one, hz2]
    have h0 : Real.cosh η₁ * (dη * Real.sinh η₁) - Real.sinh η₁ * (dη * Real.cosh η₁) = 0 := by ring
    have h1 : Real.cosh η₁ * (dη * Real.cosh η₁) - Real.sinh η₁ * (dη * Real.sinh η₁) = dη := by
      calc Real.cosh η₁ * (dη * Real.cosh η₁) - Real.sinh η₁ * (dη * Real.sinh η₁)
          = dη * (Real.cosh η₁ ^ 2 - Real.sinh η₁ ^ 2) := by ring
        _ = dη := by rw [Real.cosh_sq_sub_sinh_sq η₁, mul_one]
    trans ((Real.cosh η₁ * (dη * Real.sinh η₁) + -(Real.sinh η₁ * (dη * Real.cosh η₁))) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (Real.cosh η₁ * (dη * Real.cosh η₁) + -(Real.sinh η₁ * (dη * Real.sinh η₁))) • zCut2)
    · simp only [add_smul, neg_smul]; abel
    · rw [← sub_eq_add_neg, ← sub_eq_add_neg, h0, h1, zero_smul, zero_add]

/-- **Comparison with `BilingualAnalyticity.bivectorRotor` (`SenseB`)**. -/
theorem riemRotor_eq_bivectorRotor (θ : ℝ) :
    eps2 * eps2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) ∧ riemRotor θ = bivectorRotor eps2 θ := by
  refine ⟨?_, rfl⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [eps2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hasDerivAt_matrix_deriv {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {f' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    deriv f t = f' := by
  rw [deriv, h.hasFDerivAt.fderiv]
  simp

/-- **Rosetta Part 2b (Mathlib `HasDerivAt` for `riemRotor`)**. -/
theorem hasDerivAt_riemRotor {θ : ℝ → ℝ} {dθ t : ℝ} (hθ : HasDerivAt θ dθ t) :
    HasDerivAt (fun s => riemRotor (θ s)) (riemRotorDeriv (θ t) dθ) t := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  convert ((((Real.hasDerivAt_cos (θ t)).comp t hθ).mul_const
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).add
    (((Real.hasDerivAt_sin (θ t)).comp t hθ).mul_const (eps2 i j))) using 1
  · funext s; rfl
  · simp only [riemRotorDeriv, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **Rosetta Part 2b (Mathlib `HasDerivAt` for `kreinRotor`)**. -/
theorem hasDerivAt_kreinRotor {η : ℝ → ℝ} {dη t : ℝ} (hη : HasDerivAt η dη t) :
    HasDerivAt (fun s => kreinRotor (η s)) (kreinRotorDeriv (η t) dη) t := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  convert ((((Real.hasDerivAt_cosh (η t)).comp t hη).mul_const
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).add
    (((Real.hasDerivAt_sinh (η t)).comp t hη).mul_const (zCut2 i j))) using 1
  · funext s; rfl
  · simp only [kreinRotorDeriv, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **Rosetta Part 3b (Analytic Riemannian Logarithmic Soldering `g⁻¹ D g`)**. -/
theorem riemRotor_logarithmic_soldering_hasDerivAt {θ : ℝ → ℝ} {dθ t : ℝ} (hθ : HasDerivAt θ dθ t) :
    riemRotor (-θ t) * deriv (fun s => riemRotor (θ s)) t = dθ • eps2 := by
  rw [hasDerivAt_matrix_deriv (hasDerivAt_riemRotor hθ)]
  exact (hestenes_riem_vs_krein_rotor_connections (θ t) 0 0 0 dθ 0).2.2.1

/-- **Rosetta Part 3b (Analytic Krein/Lorentzian Logarithmic Soldering `g⁻¹ D g`)**. -/
theorem kreinRotor_logarithmic_soldering_hasDerivAt {η : ℝ → ℝ} {dη t : ℝ} (hη : HasDerivAt η dη t) :
    kreinRotor (-η t) * deriv (fun s => kreinRotor (η s)) t = dη • zCut2 := by
  rw [hasDerivAt_matrix_deriv (hasDerivAt_kreinRotor hη)]
  exact (hestenes_riem_vs_krein_rotor_connections 0 0 (η t) 0 0 dη).2.2.2.2.2

/-! ### Section 6: Rosetta Part 4 — Explicit `BUCKET 3` & Sense Separation Boundary -/

/-- **Rosetta Part 4 (`SenseC` / `SenseD` Non-Conflation & Finite-Stage Boundary Note)**:
Smooth manifold de Rham–Stokes, infinite-dimensional Sobolev Dirac Fredholmness, and
heat-kernel `t → 0⁺` asymptotics remain quarantined in `BUCKET 3`. -/
theorem senseC_senseD_nonConflation_summary {nP nM : ℕ}
    (d : Matrix (Fin nM) (Fin nP) ℝ) (vx vy : ℕ → ℕ → ℝ) (M N : ℕ)
    {Stage : ℕ → Type*} [∀ k, AddCommGroup (Stage k)]
    {f : ∀ m n : ℕ, m ≤ n → Stage m →+ Stage n}
    (J : FilteredKreinPhaseFamily Stage f) (z : AddCommGroup.DirectLimit Stage f) :
    AnalyticSemanticSense.SenseC_ChiralAnalyticalIndexAtiyahSingerBottDirac ≠
      AnalyticSemanticSense.SenseD_FilteredColimitFiniteStageContinuumTransport ∧
    ((∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, cellCirculation vx vy i j) =
      (∑ i ∈ Finset.range M, (vx i 0 - vx i N)) +
      (∑ j ∈ Finset.range N, (vy M j - vy 0 j))) ∧
    ((d.toEuclideanLin.toContinuousLinearMap).IsFredholm ∧
      Matrix.trace (hodgeGamma nP nM) = (((nP : ℤ) - (nM : ℤ)) : ℝ)) ∧
    FilteredKreinPhaseFamily.directLimitPhase Stage f J
      (FilteredKreinPhaseFamily.directLimitPhase Stage f J z) = -z :=
  ⟨AnalyticSemanticSense.pairwise_distinct.2.2.2.2.2,
    discrete_2d_stokes_boundary_inflow vx vy M N,
    ⟨(hodgeDirac_matrix_fredholm_index_bridge d).1,
      (hodgeDirac_matrix_fredholm_index_bridge d).2.2.2.2⟩,
    FilteredKreinPhaseFamily.directLimitPhase_sq_apply Stage f J z⟩

end InfoGeometry.Canonical.GaussBonnetStokesHestenesKrein
