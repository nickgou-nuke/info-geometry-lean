/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.IdempotentGrassmannianActionGroupoid
import InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid
import InfoGeometry.Categorical.PartialIsometryGroupoid
import InfoGeometry.Categorical.StarProjectionPartialIsometryBridge
import InfoGeometry.Categorical.GroupoidLayerSeparation
import InfoGeometry.Categorical.ProjectionLatticeAndDye
import InfoGeometry.OperatorAlgebra.RealProjectionMurrayVonNeumann
import InfoGeometry.Cocycle.GroupoidCocycle
import InfoGeometry.Categorical.FinitePairGroupoidConvolution
import InfoGeometry.OperatorAlgebra.TwistedCrossedProduct
import InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle
import InfoGeometry.OperatorAlgebra.CartanWeylGroupoid
import InfoGeometry.Canonical.FilteredGNSHilbertColimit
import InfoGeometry.Canonical.FilteredGNSTailRepresentation
import InfoGeometry.Canonical.CStarAlgebraStateColimit
import InfoGeometry.OperatorAlgebra.GNSMathlibBridge
import InfoGeometry.Canonical.GNSColimitRepresentation
import InfoGeometry.Clifford.Cl11Matrix
import InfoGeometry.Algebra.Cl11Fermions
import InfoGeometry.Clifford.Cl11GradedMorita
import InfoGeometry.Clifford.Cl11GradedTensorMorita
import InfoGeometry.Algebra.FiniteSuperTensorKoszul
import InfoGeometry.Algebra.Z2GradedKoszulTensor
import InfoGeometry.OperatorAlgebra.TracialGNSRightMultiplication
import InfoGeometry.Canonical.Cl11MoritaNeutralStabilization
import InfoGeometry.Modular.TomitaCommutantDuality
import InfoGeometry.Modular.ComplexMatrixTomitaDuality
import InfoGeometry.Canonical.StandardFormCore
import InfoGeometry.OperatorAlgebra.BimoduleCorrespondence
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Algebra.DualNumber
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# End-to-End Test Suite: Operator Algebras, Groupoids, and Erlangen Correspondences

Phase B requirement-driven Lean 4 E2E suite integrating all R2 & R3 anchor
modules and completed M2–M6 modules across Tiers 1–4 (with M7 `lakefile.lean`
`InfoGeometryTestSuite` wiring and Tier 5 hardening tracked for the final gate):

- **Tier 1 (`t1_*`)**: Isolated feature coverage (`>= 5` checks per implemented
  anchor feature `G1`, `G2`, `P1`, `G3a`, `G3b`, `E1`, `E2`, `E3a`, `E3b`).
- **Tier 2 (`t2_*`)**: Boundary, corner, noncommutativity, and counterexample
  witnesses (non-fullness of `projectionToIdempotentFunctor` via non-unitary
  stabilizer, rank-1 partial isometry separation, $M_2(\mathbb{R})$ transpose
  Jordan-vs-associative counterexample, odd-odd Koszul sign flip, nilpotent CAR
  operators, non-tracial $M_2(\mathbb{C})$ modular operator $\Delta \ne \mathrm{id}$).
- **Tier 3 (`t3_*`)**: Pairwise cross-feature integrations (`G1 × G2`, `G2 × P1`,
  `G1 × P1`, `G3a × G3b`, `G3b × E3b`, `E1 × E3b`, `E2 × E3a`, `E1 × E2`,
  `E3a × E3b`, `G2 × E3a`, `P1 × E3b`).
- **Tier 4 (`t4_*`)**: Composite end-to-end acceptance workflows (`S3`–`S7`).
- **`E2EAxiomAudit`**: Inline `CollectAxioms` verification restricting every local
  declaration to `[propext, Classical.choice, Quot.sound]` with zero `unsafe`/`partial`.

Integrated Phase B M2–M6 Modules:
- M2 (`ProjectionLatticeAndDye`, `GroupoidLayerSeparation`): orthomodular lattice
  laws, Dye's Jordan reconstruction under no-$I_2$-summand, and full MvN-vs-unitary
  layer separation witnesses.
- M3 (`MeasuredGroupoidCocycle`, `CartanWeylGroupoid`): countable measured groupoid
  2-cocycle $W^*(R,\sigma)$, diagonal Cartan MASA $A \cong L^\infty(X)$, Renault
  normalizers, and Weyl-twist / étale Hausdorff groupoid reconstruction.
- M4 (`GNSColimitRepresentation`): global limit-algebra $*$-representation
  $\pi_\infty$ on `GNSHilbertColimit`, cyclic vector $\Omega_\infty$, and state recovery.
- M5 (`Z2GradedKoszulTensor`): general $\mathbb{Z}_2$-graded Koszul product
  `A ⊠[R] B` and `Cl(1,1)` graded module actions.
- M6 (`BimoduleCorrespondence`): general $A$-$B$ correspondences, relative tensor
  composition $H \otimes_B K$, Morita invertibility, and standard-form $J M J = M'$
  right-action constructors.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E

open scoped Matrix Matrix.Module TensorProduct ComplexOrder InnerProductSpace Kronecker
open CategoryTheory Matrix Complex

/-! ## Concrete Matrix & Algebra Witnesses (Helper Definitions) -/

private def mat2E00 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
private def mat2E11 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
private def mat2E01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def mat2E10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
private def mat2HalfDiag : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
private def mat2NonSymIdemp : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]
private def mat2Swap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private def mat2DiagTwoOne : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]
private def mat2DiagHalfOne : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 0; 0, 1]

private theorem mat2E00_isStarProj : IsStarProjection mat2E00 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2E00, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2E00, Matrix.star_apply]

private theorem mat2E11_isStarProj : IsStarProjection mat2E11 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2E11, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2E11, Matrix.star_apply]

private theorem mat2HalfDiag_isStarProj : IsStarProjection mat2HalfDiag := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [mat2HalfDiag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2HalfDiag, Matrix.star_apply]

private def mat2Swap_unitary : unitary (Matrix (Fin 2) (Fin 2) ℝ) :=
  ⟨mat2Swap, by
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat2Swap, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat2Swap, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two]⟩

private def mat2DiagTwoOne_unit : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
  ⟨mat2DiagTwoOne, mat2DiagHalfOne,
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat2DiagTwoOne, mat2DiagHalfOne, Matrix.mul_apply, Fin.sum_univ_two],
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat2DiagTwoOne, mat2DiagHalfOne, Matrix.mul_apply, Fin.sum_univ_two]⟩

private def cmat2E00 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def cmat2E11 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
private def cmat2E01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def cmat2E10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

private def mat3CE01 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 0 1 1
private def mat3CE10 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single 1 0 1
private def mat3RE01 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1
private def mat3RE10 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 0 1

private theorem mat3C_noncomm_witness : mat3CE01 * mat3CE10 ≠ mat3CE10 * mat3CE01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
  simp [mat3CE01, mat3CE10, Matrix.mul_apply, Fin.sum_univ_three] at h00

private theorem mat3R_noncomm_witness : mat3RE01 * mat3RE10 ≠ mat3RE10 * mat3RE01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp [mat3RE01, mat3RE10, Matrix.mul_apply, Fin.sum_univ_three] at h00

private def nonTracialDensityFactor2 :
    InfoGeometry.Modular.ComplexMatrixTomitaDuality.PositiveComplexDensityFactor 2 where
  r := !![(2 : ℂ), 0; 0, 1]
  rInv := !![(1 / 2 : ℂ), 0; 0, 1]
  r_herm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rInv_herm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  r_mul_rInv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rInv_mul_r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ## M4 Strictly Dense `C(Fin (n + 1), ℂ) → C(OnePoint ℕ, ℂ)` Witness Helpers -/

section M4StrictCoconeHelpers

open scoped Topology OnePoint
open Filter

private def clampFin {n m : ℕ} (_h : n ≤ m) (k : Fin (m + 1)) : Fin (n + 1) :=
  if hk : k.1 ≤ n then ⟨k.1, Nat.lt_succ_of_le hk⟩ else Fin.last n

private theorem clampFin_self (n : ℕ) (k : Fin (n + 1)) :
    clampFin (le_refl n) k = k := by
  have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  simp [clampFin, hk]

private theorem clampFin_comp {n m p : ℕ} (hij : n ≤ m) (hjk : m ≤ p) (k : Fin (p + 1)) :
    clampFin hij (clampFin hjk k) = clampFin (le_trans hij hjk) k := by
  by_cases hkn : k.1 ≤ n
  · have hkm : k.1 ≤ m := le_trans hkn hij
    simp [clampFin, hkm, hkn]
  · by_cases hkm : k.1 ≤ m
    · simp [clampFin, hkm, hkn]
    · simp only [clampFin, hkm, hkn, ↓reduceDIte, Fin.val_last]
      split_ifs with hmn
      · have heq : m = n := le_antisymm hmn hij
        subst heq
        rfl
      · rfl

private def clampInf (n : ℕ) : OnePoint ℕ → Fin (n + 1)
  | OnePoint.infty => Fin.last n
  | OnePoint.some k => if _hk : k ≤ n then ⟨k, Nat.lt_succ_of_le _hk⟩ else Fin.last n

private theorem clampInf_continuous (n : ℕ) : Continuous (clampInf n) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, continuous_of_discreteTopology⟩
  rw [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨n, fun k hk => ?_⟩)
  by_cases hkn : k ≤ n
  · have heq : k = n := le_antisymm hkn hk
    subst heq
    ext
    simp [clampInf]
  · simp [clampInf, hkn]

private theorem clampFin_clampInf {n m : ℕ} (hij : n ≤ m) (x : OnePoint ℕ) :
    clampFin hij (clampInf m x) = clampInf n x := by
  cases x using OnePoint.rec with
  | infty =>
    change clampFin hij (Fin.last m) = Fin.last n
    simp only [clampFin, Fin.val_last]
    split_ifs with hmn
    · have heq : m = n := le_antisymm hmn hij
      subst heq
      rfl
    · rfl
  | coe k =>
    by_cases hkn : k ≤ n
    · have hkm : k ≤ m := le_trans hkn hij
      simp [clampInf, clampFin, hkm, hkn]
    · by_cases hkm : k ≤ m
      · simp [clampInf, clampFin, hkm, hkn]
      · simp only [clampInf, clampFin, hkm, hkn, ↓reduceDIte, Fin.val_last]
        split_ifs with hmn
        · have heq : m = n := le_antisymm hmn hij
          subst heq
          rfl
        · rfl

private def finSys :
    CStarStateColimit.Native.ContinuousStarInductiveSystem (fun n => C(Fin (n + 1), ℂ)) where
  map {n m} hij := ContinuousMap.compStarAlgHom' ℂ ℂ ⟨clampFin hij, continuous_of_discreteTopology⟩
  map_id n := by
    ext u k
    change u (clampFin (le_refl n) k) = u k
    rw [clampFin_self]
  map_comp hij hjk := by
    ext u k
    change u (clampFin hij (clampFin hjk k)) = u (clampFin (le_trans hij hjk) k)
    rw [clampFin_comp]

private def onePointCocone :
    CStarStateColimit.Native.ContinuousStarInductiveSystem.StarInductiveCocone
      (Ainf := C(OnePoint ℕ, ℂ)) (fun n => C(Fin (n + 1), ℂ)) finSys where
  ι n := ContinuousMap.compStarAlgHom' ℂ ℂ ⟨clampInf n, clampInf_continuous n⟩
  ι_comm hij := by
    ext u x
    change u (clampFin hij (clampInf _ x)) = u (clampInf _ x)
    rw [clampFin_clampInf]

private theorem onePointCocone_injective (n : ℕ) :
    Function.Injective (onePointCocone.ι n) := by
  intro u v huv
  ext k
  have hk := congrArg (fun f : C(OnePoint ℕ, ℂ) => f (OnePoint.some k.1)) huv
  have hle : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  simpa [onePointCocone, clampInf, hle] using hk

private def onePointTracialLinear : C(OnePoint ℕ, ℂ) →ₗ[ℂ] ℂ where
  toFun f := (1 / 2 : ℂ) * f (OnePoint.some 0) + (1 / 2 : ℂ) * f OnePoint.infty
  map_add' f g := by simp only [ContinuousMap.add_apply]; ring
  map_smul' c f := by simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem oneHalf_nonneg_complex : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
  rw [Complex.nonneg_iff]
  constructor <;> norm_num

private def onePointTracialState : CStarStateColimit.Native.State C(OnePoint ℕ, ℂ) where
  functional :=
    { toLinearMap := onePointTracialLinear
      monotone' := fun f g hfg => by
        change (1 / 2 : ℂ) * f (OnePoint.some 0) + (1 / 2 : ℂ) * f OnePoint.infty ≤
          (1 / 2 : ℂ) * g (OnePoint.some 0) + (1 / 2 : ℂ) * g OnePoint.infty
        have h0 : f (OnePoint.some 0) ≤ g (OnePoint.some 0) := hfg _
        have hinf : f OnePoint.infty ≤ g OnePoint.infty := hfg _
        exact add_le_add
          (mul_le_mul_of_nonneg_left h0 oneHalf_nonneg_complex)
          (mul_le_mul_of_nonneg_left hinf oneHalf_nonneg_complex) }
  normalized := by
    change (1 / 2 : ℂ) * (1 : C(OnePoint ℕ, ℂ)) (OnePoint.some 0) +
      (1 / 2 : ℂ) * (1 : C(OnePoint ℕ, ℂ)) OnePoint.infty = 1
    simp only [ContinuousMap.one_apply]
    norm_num

private theorem onePointTracialState_tracial (f g : C(OnePoint ℕ, ℂ)) :
    onePointTracialState.functional (f * g) = onePointTracialState.functional (g * f) := by
  change (1 / 2 : ℂ) * (f (OnePoint.some 0) * g (OnePoint.some 0)) +
      (1 / 2 : ℂ) * (f OnePoint.infty * g OnePoint.infty) =
    (1 / 2 : ℂ) * (g (OnePoint.some 0) * f (OnePoint.some 0)) +
      (1 / 2 : ℂ) * (g OnePoint.infty * f OnePoint.infty)
  ring

private def onePointInvSeqFun : OnePoint ℕ → ℂ
  | OnePoint.infty => 0
  | OnePoint.some k => ((k + 1 : ℂ)⁻¹)

private theorem onePointInvSeqFun_continuous : Continuous onePointInvSeqFun := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, continuous_of_discreteTopology⟩
  rw [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun k hk => ?_⟩
  change dist ((k + 1 : ℂ)⁻¹) 0 < ε
  rw [dist_zero_right, norm_inv]
  have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnorm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    have hk1 : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hk1, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [hnorm, ← one_div]
  have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.succ_le_succ hk
  exact lt_of_le_of_lt hle hN

private def onePointInvSeq : C(OnePoint ℕ, ℂ) :=
  ⟨onePointInvSeqFun, onePointInvSeqFun_continuous⟩

private theorem onePointCocone_dense :
    InfoGeometry.Canonical.GNSColimitRepresentation.DenseAlgebraCoconeData
      (fun n => C(Fin (n + 1), ℂ)) finSys onePointCocone := by
  rw [InfoGeometry.Canonical.GNSColimitRepresentation.DenseAlgebraCoconeData, Metric.dense_iff]
  intro f ε hε
  have hcont : Tendsto (fun k : ℕ => f (OnePoint.some k)) atTop (𝓝 (f OnePoint.infty)) := by
    have hinf := OnePoint.continuousAt_infty'.mp (f.continuous.continuousAt (x := OnePoint.infty))
    rw [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at hinf
    exact hinf
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcont (ε / 2) (half_pos hε)
  let u : C(Fin (N + 1), ℂ) :=
    ContinuousMap.mk (fun j => if j.1 = N then f OnePoint.infty else f (OnePoint.some j.1))
      continuous_of_discreteTopology
  refine ⟨onePointCocone.ι N u, ?_, Set.mem_iUnion.mpr ⟨N, Set.mem_range.mpr ⟨u, rfl⟩⟩⟩
  rw [Metric.mem_ball]
  have hdist_le : dist (onePointCocone.ι N u) f ≤ ε / 2 := by
    rw [ContinuousMap.dist_le (half_pos hε).le]
    intro x
    cases x using OnePoint.rec with
    | infty =>
      have hu : onePointCocone.ι N u OnePoint.infty = f OnePoint.infty := by
        simp [onePointCocone, clampInf, u]
      rw [hu, dist_self]
      exact (half_pos hε).le
    | coe k =>
      by_cases hkn : k ≤ N
      · by_cases hkeq : k = N
        · subst hkeq
          have hu : onePointCocone.ι k u (OnePoint.some k) = f OnePoint.infty := by
            simp [onePointCocone, clampInf, u]
          rw [hu, dist_comm]
          exact (hN k (le_refl k)).le
        · have hu : onePointCocone.ι N u (OnePoint.some k) = f (OnePoint.some k) := by
            simp [onePointCocone, clampInf, hkn, hkeq, u]
          rw [hu, dist_self]
          exact (half_pos hε).le
      · have hNk : N ≤ k := le_of_not_ge hkn
        have hu : onePointCocone.ι N u (OnePoint.some k) = f OnePoint.infty := by
          simp [onePointCocone, clampInf, hkn, u]
        rw [hu, dist_comm]
        exact (hN k hNk).le
  exact lt_of_le_of_lt hdist_le (half_lt_self hε)

private theorem onePointCocone_strictly_dense :
    (⋃ n : ℕ, Set.range (onePointCocone.ι n)) ≠ Set.univ := by
  intro huniv
  have hmem : onePointInvSeq ∈ ⋃ n : ℕ, Set.range (onePointCocone.ι n) := by
    rw [huniv]
    exact Set.mem_univ _
  rcases Set.mem_iUnion.mp hmem with ⟨n, u, hu⟩
  have h1 := congrArg (fun f : C(OnePoint ℕ, ℂ) => f (OnePoint.some (n + 1))) hu
  have h2 := congrArg (fun f : C(OnePoint ℕ, ℂ) => f (OnePoint.some (n + 2))) hu
  have hcl1 : clampInf n (OnePoint.some (n + 1)) = Fin.last n := by
    simp [clampInf, show ¬ (n + 1 ≤ n) by omega]
  have hcl2 : clampInf n (OnePoint.some (n + 2)) = Fin.last n := by
    simp [clampInf, show ¬ (n + 2 ≤ n) by omega]
  change u (clampInf n (OnePoint.some (n + 1))) = ((n + 1 : ℕ) + 1 : ℂ)⁻¹ at h1
  change u (clampInf n (OnePoint.some (n + 2))) = ((n + 2 : ℕ) + 1 : ℂ)⁻¹ at h2
  rw [hcl1] at h1
  rw [hcl2] at h2
  have heq : (((n + 1 : ℕ) + 1 : ℂ)⁻¹) = (((n + 2 : ℕ) + 1 : ℂ)⁻¹) := h1.symm.trans h2
  have hinv := inv_inj.mp heq
  simp only [Nat.cast_add, Nat.cast_one] at hinv
  have h1' : (1 : ℂ) = 2 := by linear_combination hinv
  norm_num at h1'

private theorem onePointCocone_state_recovery (a : C(OnePoint ℕ, ℂ)) (n : ℕ) :
    ⟪CStarStateColimit.Native.FilteredGNSHilbertNontrivial.globalGNSVacuum
          (fun k => C(Fin (k + 1), ℂ)) finSys
          (CStarStateColimit.Native.FilteredGNSColimit.restrictedStateFamily
            (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState) n,
        InfoGeometry.Canonical.GNSColimitRepresentation.coconeLimitGNSRepresentation
          (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState
          (InfoGeometry.Canonical.GNSColimitRepresentation.denseCoconeGNSData_of_denseAlgebraCocone
            (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState
            onePointCocone_dense) a
          (CStarStateColimit.Native.FilteredGNSHilbertNontrivial.globalGNSVacuum
            (fun k => C(Fin (k + 1), ℂ)) finSys
            (CStarStateColimit.Native.FilteredGNSColimit.restrictedStateFamily
              (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState) n)⟫_ℂ =
      onePointTracialState.functional a :=
  InfoGeometry.Canonical.GNSColimitRepresentation.coconeLimitGNSRepresentation_state_recovery
    (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState
    (InfoGeometry.Canonical.GNSColimitRepresentation.denseCoconeGNSData_of_denseAlgebraCocone
      (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState
      onePointCocone_dense) n a

private theorem onePointCocone_limit_state_restrict (n : ℕ) :
    (InfoGeometry.Canonical.GNSColimitRepresentation.denseCoconeLimitState
        (fun k => C(Fin (k + 1), ℂ)) finSys
        (CStarStateColimit.Native.FilteredGNSColimit.restrictedStateFamily
          (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState)
        onePointCocone onePointCocone_dense onePointCocone_injective).restrict
        (onePointCocone.ι n) =
      (CStarStateColimit.Native.FilteredGNSColimit.restrictedStateFamily
        (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState).state n :=
  InfoGeometry.Canonical.GNSColimitRepresentation.denseCoconeLimitState_restrict
    (fun k => C(Fin (k + 1), ℂ)) finSys _ onePointCocone onePointCocone_dense
    onePointCocone_injective n

end M4StrictCoconeHelpers

/-! ## Tier 1: Isolated Feature Coverage (`t1_*`) -/

section Tier1_R2

open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Cocycle

-- G1: Unitary Star-Projection Action Groupoid & Idempotent Grassmannian (6 checks)

theorem t1_g1_01_idempotent_arrow_label (B : Type*) [Ring B]
    (u : Bˣ) (p : IdempotentGrassmannianActionGroupoid.Point B) :
    (IdempotentGrassmannianActionGroupoid.arrow B u p).hom = u :=
  IdempotentGrassmannianActionGroupoid.arrow_label B u p

theorem t1_g1_02_idempotent_nonempty_hom (B : Type*) [Ring B]
    (p q : IdempotentGrassmannianActionGroupoid.Point B) :
    Nonempty (IdempotentGrassmannianActionGroupoid.object B p ⟶
      IdempotentGrassmannianActionGroupoid.object B q) ↔ ∃ u : Bˣ, u • p = q :=
  IdempotentGrassmannianActionGroupoid.nonempty_hom_iff_unit_conjugate B p q

theorem t1_g1_03_unitary_arrow_label (B : Type*) [Ring B] [StarRing B]
    (u : unitary B) (p : StarProjectionUnitaryActionGroupoid.Point B) :
    (StarProjectionUnitaryActionGroupoid.arrow B u p).hom = u :=
  StarProjectionUnitaryActionGroupoid.arrow_label B u p

theorem t1_g1_04_unitary_conjugate_val (B : Type*) [Ring B] [StarRing B]
    (u : unitary B) (p : StarProjectionUnitaryActionGroupoid.Point B) :
    ((StarProjectionUnitaryActionGroupoid.conjugate B u p :
        StarProjectionUnitaryActionGroupoid.Point B) : B) =
      (u : B) * (p : B) * star (u : B) :=
  rfl

theorem t1_g1_05_unitary_stabilizer_commutes (B : Type*) [Ring B] [StarRing B]
    (u : unitary B) (p : StarProjectionUnitaryActionGroupoid.Point B) :
    StarProjectionUnitaryActionGroupoid.conjugate B u p = p ↔
      (u : B) * (p : B) = (p : B) * (u : B) :=
  StarProjectionUnitaryActionGroupoid.unitary_stabilizer_iff_commutes B u p

theorem t1_g1_06_projection_to_idempotent_faithful (B : Type*) [Ring B] [StarRing B] :
    Functor.Faithful (StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor B) :=
  StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctorFaithful B

-- G2: Partial-Isometry Groupoid, Bridge & Murray–von Neumann Equivalence (6 checks)

theorem t1_g2_01_partial_isometry_groupoid_laws (A : Type*) [Ring A] [StarRing A]
    {p q r : PartialIsometryGroupoid.Projection A} (f : p ⟶ q) (g : q ⟶ r) :
    (𝟙 p : p ⟶ p).val = (p : A) ∧
      (f ≫ g).val = g.val * f.val ∧
      (Groupoid.inv f).val = star f.val :=
  ⟨PartialIsometryGroupoid.id_val p,
    PartialIsometryGroupoid.comp_val f g,
    PartialIsometryGroupoid.inv_val f⟩

theorem t1_g2_02_partial_isometry_supports (A : Type*) [Ring A] [StarRing A]
    {p q : PartialIsometryGroupoid.Projection A} (f : p ⟶ q) :
    f.val * (p : A) = f.val ∧ (q : A) * f.val = f.val :=
  ⟨f.source_support, f.range_support⟩

theorem t1_g2_03_unitary_to_partial_isometry_obj (B : Type*) [Ring B] [StarRing B]
    (p : StarProjectionUnitaryActionGroupoid.Point B) :
    (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry (B := B)).obj
      (StarProjectionUnitaryActionGroupoid.object B p) = ⟨p.1, p.2⟩ :=
  rfl

theorem t1_g2_04_unitary_to_partial_isometry_arrow (B : Type*) [Ring B] [StarRing B]
    (u : unitary B) (p : StarProjectionUnitaryActionGroupoid.Point B) :
    (StarProjectionPartialIsometryBridge.arrowOfUnitary
      (StarProjectionUnitaryActionGroupoid.arrow B u p)).val = (u : B) * (p : B) :=
  rfl

theorem t1_g2_05_partial_isometry_implies_mvn (A : Type*) [Ring A] [StarRing A]
    {p q : PartialIsometryGroupoid.Projection A} (f : p ⟶ q) :
    MurrayVonNeumannEquivalent (p : A) (q : A) :=
  ⟨f.val, f.source_eq, f.range_eq⟩

theorem t1_g2_06_mvn_equivalence_relation (A : Type*) [Ring A] [StarRing A]
    {p q r : PartialIsometryGroupoid.Projection A}
    (hpq : MurrayVonNeumannEquivalent (p : A) (q : A))
    (hqr : MurrayVonNeumannEquivalent (q : A) (r : A)) :
    MurrayVonNeumannEquivalent (p : A) (p : A) ∧
      MurrayVonNeumannEquivalent (q : A) (p : A) ∧
      MurrayVonNeumannEquivalent (p : A) (r : A) :=
  ⟨mvn_refl ⟨p.2.isIdempotentElem, p.2.isSelfAdjoint⟩,
    mvn_symm hpq,
    mvn_trans ⟨p.2.isIdempotentElem, p.2.isSelfAdjoint⟩
      ⟨r.2.isIdempotentElem, r.2.isSelfAdjoint⟩ hpq hqr⟩

-- P1: Projection Order, Orthogonality & Complement Baseline (6 checks)
-- Phase B M2 plug-in: `ProjectionLatticeAndDye` orthomodular laws & Dye's Jordan theorem.

theorem t1_p1_01_zero_one_star_projections (A : Type*) [Ring A] [StarRing A] :
    IsStarProjection (0 : A) ∧ IsStarProjection (1 : A) :=
  ⟨IsStarProjection.zero A, IsStarProjection.one A⟩

theorem t1_p1_02_orthocomplement_laws (A : Type*) [Ring A] [StarRing A]
    {p : A} (hp : IsStarProjection p) :
    IsStarProjection (1 - p) ∧ p * (1 - p) = 0 ∧ (1 - p) * p = 0 :=
  ⟨hp.one_sub, hp.mul_one_sub_self, hp.one_sub_mul_self⟩

theorem t1_p1_03_orthogonal_sum_projection (A : Type*) [Ring A] [StarRing A]
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    IsStarProjection (p + q) :=
  hp.add hq hpq

theorem t1_p1_04_commuting_product_projection (A : Type*) [Ring A] [StarRing A]
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : Commute p q) :
    IsStarProjection (p * q) :=
  hp.mul hq hpq

theorem t1_p1_05_sub_of_order_projection (A : Type*) [Ring A] [StarRing A]
    {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = p) :
    IsStarProjection (q - p) :=
  hp.sub_of_mul_eq_left hq hpq

theorem t1_p1_06_star_alg_hom_preserves_projection (A B : Type*)
    [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆ₐ[ℤ] B) {p : A} (hp : IsStarProjection p) :
    IsStarProjection (φ p) :=
  hp.map φ

-- G3a: Groupoid Cocycles & Finite Pair-Groupoid Convolution (6 checks)
-- Phase B M3 plug-in: `MeasuredGroupoidCocycle` twisted regular rep & weak closure.

theorem t1_g3a_01_coeff_system_transport {Γ : Type*} [Category Γ]
    (C : GroupoidMultiplicativeCoefficientSystem Γ) {X Y Z : Γ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (u : C.coeff Z) :
    C.transport (𝟙 X) (C.transport (f ≫ g) u) = C.transport f (C.transport g u) := by
  rw [C.transport_id_apply, C.transport_comp_apply]

theorem t1_g3a_02_cocycle_chain_rule {Γ : Type*} [Category Γ]
    (C : GroupoidMultiplicativeCoefficientSystem Γ)
    (c : GroupoidMultiplicativeCocycle C) {X Y Z : Γ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    c.toFun (𝟙 X) = 1 ∧ c.toFun (f ≫ g) = c.toFun f * C.transport f (c.toFun g) :=
  ⟨c.map_id_apply X, c.chain_rule f g⟩

theorem t1_g3a_03_coboundary_identity {Γ : Type*} [Category Γ]
    (C : GroupoidMultiplicativeCoefficientSystem Γ)
    (b : ∀ X : Γ, C.coeff X) {X Y : Γ} (f : X ⟶ Y) :
    (GroupoidMultiplicativeCocycle.coboundary (C := C) b).toFun f =
      b X * (C.transport f (b Y))⁻¹ :=
  GroupoidMultiplicativeCocycle.coboundary_apply (C := C) b f

theorem t1_g3a_04_groupoid_cocycle_inverse {Γ U : Type*} [Groupoid Γ] [Group U]
    (C : CategoryMultiplicativeCocycle Γ U) {X Y : Γ} (γ : X ⟶ Y) :
    C.map (CategoryTheory.inv γ) * C.map γ = 1 ∧ C.map γ * C.map (CategoryTheory.inv γ) = 1 :=
  ⟨groupoidMultiplicativeCocycle_inv_mul C γ, groupoidMultiplicativeCocycle_mul_inv C γ⟩

theorem t1_g3a_05_pair_groupoid_convolution_matrix {α : Type*} [Fintype α]
    {R : Type*} [Semiring R]
    (f g h : FinitePairGroupoidConvolution.Kernel (α := α) R) :
    FinitePairGroupoidConvolution.toMatrix f * FinitePairGroupoidConvolution.toMatrix g =
        FinitePairGroupoidConvolution.toMatrix (FinitePairGroupoidConvolution.convolution f g) ∧
      FinitePairGroupoidConvolution.convolution
        (FinitePairGroupoidConvolution.convolution f g) h =
        FinitePairGroupoidConvolution.convolution f
          (FinitePairGroupoidConvolution.convolution g h) :=
  ⟨FinitePairGroupoidConvolution.convolution_eq_matrix_mul f g,
    FinitePairGroupoidConvolution.convolution_assoc f g h⟩

theorem t1_g3a_06_pair_groupoid_identity_kernel {α : Type*} [Fintype α] [DecidableEq α]
    {R : Type*} [Semiring R] (f : FinitePairGroupoidConvolution.Kernel (α := α) R) :
    FinitePairGroupoidConvolution.convolution
        (FinitePairGroupoidConvolution.identityKernel (α := α) (R := R)) f = f ∧
      FinitePairGroupoidConvolution.convolution
        f (FinitePairGroupoidConvolution.identityKernel (α := α) (R := R)) = f :=
  ⟨FinitePairGroupoidConvolution.identityKernel_convolution f,
    FinitePairGroupoidConvolution.convolution_identityKernel f⟩

-- G3b: Twisted Crossed Products, Covariance & Conditional Expectation (6 checks)
-- Phase B M3 plug-in: `CartanWeylGroupoid` Cartan pairs & Weyl twist reconstruction.

theorem t1_g3b_01_embed_star {A G : Type*} [Ring A] [StarRing A] [Group G]
    (α : TwistedCrossedProduct.StarAction G A) (a : A) :
    (TwistedCrossedProduct.embed (α := α) (star a)) =
      star (TwistedCrossedProduct.embed (α := α) a) :=
  TwistedCrossedProduct.embed_star a

theorem t1_g3b_02_unitary_rep_laws {A G : Type*} [Ring A] [StarRing A] [Group G]
    (α : TwistedCrossedProduct.StarAction G A) (g : G) :
    (TwistedCrossedProduct.unitaryRep (α := α) g) *
        star (TwistedCrossedProduct.unitaryRep (α := α) g) = 1 ∧
      star (TwistedCrossedProduct.unitaryRep (α := α) g) *
        (TwistedCrossedProduct.unitaryRep (α := α) g) = 1 :=
  ⟨TwistedCrossedProduct.unitaryRep_mul_star g, TwistedCrossedProduct.star_unitaryRep_mul g⟩

theorem t1_g3b_03_unitary_covariance {A G : Type*} [Ring A] [StarRing A] [Group G]
    (α : TwistedCrossedProduct.StarAction G A) (g : G) (a : A) :
    (TwistedCrossedProduct.unitaryRep (α := α) g) *
        TwistedCrossedProduct.embed (α := α) a *
        star (TwistedCrossedProduct.unitaryRep (α := α) g) =
      TwistedCrossedProduct.embed (α := α) (α.act g a) :=
  TwistedCrossedProduct.unitaryRep_covariance g a

theorem t1_g3b_04_condExp_embed_and_star {A G : Type*} [Ring A] [StarRing A] [Group G]
    (α : TwistedCrossedProduct.StarAction G A) (a : A)
    (f : TwistedCrossedProduct.TwistedCrossedProduct A G α) :
    TwistedCrossedProduct.condExp (TwistedCrossedProduct.embed (α := α) a) = a ∧
      TwistedCrossedProduct.condExp (star f) = star (TwistedCrossedProduct.condExp f) :=
  ⟨TwistedCrossedProduct.condExp_embed a, TwistedCrossedProduct.condExp_star f⟩

theorem t1_g3b_05_condExp_bimodule {A G : Type*} [Ring A] [StarRing A] [Group G]
    (α : TwistedCrossedProduct.StarAction G A) (a b : A)
    (f : TwistedCrossedProduct.TwistedCrossedProduct A G α) :
    TwistedCrossedProduct.condExp
        (TwistedCrossedProduct.embed (α := α) a * f *
          TwistedCrossedProduct.embed (α := α) b) =
      a * TwistedCrossedProduct.condExp f * b :=
  TwistedCrossedProduct.condExp_bimodule a b f

theorem t1_g3b_06_condExp_second_moment {A G : Type*} [Ring A] [StarRing A] [Group G]
    (α : TwistedCrossedProduct.StarAction G A)
    (f : TwistedCrossedProduct.TwistedCrossedProduct A G α) :
    TwistedCrossedProduct.condExp (f * star f) =
      f.toFinsupp.sum fun _ a => a * star a :=
  TwistedCrossedProduct.condExp_mul_star_self f

end Tier1_R2

section Tier1_R3

open CStarStateColimit.Native
open InfoGeometry.OperatorAlgebra.GNSMathlibBridge
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11GradedMorita
open InfoGeometry.Clifford.Cl11GradedTensorMorita
open InfoGeometry.Algebra.FiniteSuperTensorKoszul
open InfoGeometry.Canonical.Cl11MoritaNeutralStabilization
open InfoGeometry.Modular.TomitaCommutantDuality
open InfoGeometry.Modular.ComplexMatrixTomitaDuality
open InfoGeometry.Canonical.StandardFormCore

-- E1: GNS Spaces & Directed-System Hilbert Colimits (6 checks)
-- Phase B M4 plug-in: `GNSColimitRepresentation` global π_∞ & cyclic vector Ω_∞.

theorem t1_e1_01_state_apply_one_and_restrict {A B C : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (f : A →⋆ₐ[ℂ] B) (g : B →⋆ₐ[ℂ] C) (ω : State C) (a : A) :
    ω.functional 1 = 1 ∧
      ((ω.restrict g).restrict f).functional a = ω.functional (g (f a)) :=
  ⟨ω.apply_one, congrArg (fun ν : State A => ν.functional a) (State.restrict_comp f g ω)⟩

theorem t1_e1_02_compatible_state_family_trans {I : Type} [Preorder I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)
    {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (a : Stage i) :
    (ω.state j).functional (sys.map hij a) = (ω.state i).functional a ∧
      (ω.state k).functional (sys.map (le_trans hij hjk) a) = (ω.state i).functional a :=
  ⟨ContinuousStarInductiveSystem.CompatibleStateFamily.eval_transition Stage sys ω hij a,
    ContinuousStarInductiveSystem.CompatibleStateFamily.eval_transition Stage sys ω
      (le_trans hij hjk) a⟩

theorem t1_e1_03_gns_cyclic_vector_recovery {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) (a : A) :
    f.gnsStarAlgHom a (cyclicVector f) = (f.toPreGNS a : f.GNS) ∧
      ⟪cyclicVector f, f.gnsStarAlgHom a (cyclicVector f)⟫_ℂ = f a :=
  ⟨gnsStarAlgHom_apply_cyclicVector f a, cyclicVector_inner_gnsStarAlgHom f a⟩

theorem t1_e1_04_gns_colimit_transition_isometry {I : Type}
    [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)
    {i j : I} (hij : i ≤ j) (x : (ω.state i).functional.GNS) :
    FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys ω j
        (FilteredGNS.filteredGNSMap Stage sys ω hij x) =
      FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys ω i x :=
  FilteredGNSHilbertColimit.gnsStageToHilbertColimit_transition Stage sys ω hij x

theorem t1_e1_05_gns_colimit_dense_and_complete {I : Type}
    [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys) :
    Dense (⋃ i : I, Set.range (FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys ω i)) ∧
      CompleteSpace (FilteredGNSHilbertColimit.GNSHilbertColimit Stage sys ω) :=
  ⟨FilteredGNSHilbertColimit.dense_iUnion_range_gnsStageToHilbertColimit Stage sys ω,
    FilteredGNSHilbertColimit.gnsHilbertColimit_complete Stage sys ω⟩

theorem t1_e1_06_gns_tail_intertwining {I : Type}
    [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)
    {i₀ : I} (a : Stage i₀)
    {j k : FilteredGNSTailRepresentation.UpperIndex i₀} (hjk : j ≤ k)
    (x : FilteredGNSTailRepresentation.TailGNSStage Stage sys ω i₀ j) :
    (FilteredGNSTailRepresentation.tailGNSIsometricDirectSystem Stage sys ω i₀).map hjk
        (FilteredGNSTailRepresentation.tailGNSOperator Stage sys ω a j x) =
      FilteredGNSTailRepresentation.tailGNSOperator Stage sys ω a k
        ((FilteredGNSTailRepresentation.tailGNSIsometricDirectSystem Stage sys ω i₀).map hjk x) :=
  FilteredGNSTailRepresentation.tailGNSOperator_intertwines Stage sys ω a hjk x

-- E2: Z2-Graded Koszul Tensor Towers & Cl(1,1) Actions (8 checks)
-- Phase B M5 plug-in: `Z2GradedKoszulTensor` general `A ⊠[R] B` Koszul product.

theorem t1_e2_01_cl11_matrix_generators :
    cl11EquivMat (CliffordAlgebra.ι q11 (1, 0)) = Eplus ∧
      cl11EquivMat (CliffordAlgebra.ι q11 (0, 1)) = Eminus ∧
      Module.finrank ℝ (CliffordAlgebra q11) = 4 :=
  ⟨cl11EquivMat_iota_pos, cl11EquivMat_iota_neg, finrank_cl11⟩

theorem t1_e2_02_cl11_matrix_anticomm :
    cl11EquivMat (CliffordAlgebra.ι q11 (1, 0)) *
        cl11EquivMat (CliffordAlgebra.ι q11 (1, 0)) = 1 ∧
      cl11EquivMat (CliffordAlgebra.ι q11 (0, 1)) *
        cl11EquivMat (CliffordAlgebra.ι q11 (0, 1)) = -1 ∧
      cl11EquivMat (CliffordAlgebra.ι q11 (1, 0)) *
          cl11EquivMat (CliffordAlgebra.ι q11 (0, 1)) +
        cl11EquivMat (CliffordAlgebra.ι q11 (0, 1)) *
          cl11EquivMat (CliffordAlgebra.ι q11 (1, 0)) = 0 :=
  ⟨cl11EquivMat_iota_pos_sq, cl11EquivMat_iota_neg_sq, cl11EquivMat_iota_pos_neg_anticomm⟩

theorem t1_e2_03_cl11_fermions_car :
    Cl11Fermions.e₀ * Cl11Fermions.e₀ = 1 ∧
      Cl11Fermions.e₁ * Cl11Fermions.e₁ = -1 ∧
      Cl11Fermions.b * Cl11Fermions.bdag + Cl11Fermions.bdag * Cl11Fermions.b = 1 ∧
      Cl11Fermions.K * Cl11Fermions.K = 1 :=
  ⟨Cl11Fermions.e₀_sq, Cl11Fermions.e₁_sq, Cl11Fermions.anticomm_bbdag, Cl11Fermions.K_sq⟩

theorem t1_e2_04_cl11_standard_equiv_grading {x : CliffordAlgebra q11}
    (hx : x ∈ CliffordAlgebra.evenOdd q11 0) :
    cl11StandardEquiv (CliffordAlgebra.involute x) =
      InfoGeometry.OperatorAlgebra.GradedMatrixMorita.matrixGrade (RingEquiv.refl ℝ)
        (cl11StandardEquiv x) ∧
      cl11StandardEquiv x 0 1 = 0 ∧ cl11StandardEquiv x 1 0 = 0 :=
  ⟨cl11StandardEquiv_grade x,
    (cl11StandardEquiv_even_offDiagonal hx).1,
    (cl11StandardEquiv_even_offDiagonal hx).2⟩

theorem t1_e2_05_cl11_graded_module_action
    (X : Action (ModuleCat (CliffordAlgebra q11))
      InfoGeometry.OperatorAlgebra.PeirceSpine.InnerGradedMorita.C2)
    (a : CliffordAlgebra q11) (x : X.V) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.InnerGradedMorita.grading J1_cl X (a • x) =
      CliffordAlgebra.involute a •
        InfoGeometry.OperatorAlgebra.PeirceSpine.InnerGradedMorita.grading J1_cl X x :=
  cl11Module_grading_action X a x

theorem t1_e2_06_head_tail_supercommute {A : Type*} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a)
    (x : CliffordAlgebra.evenOdd q11 1) (a : 𝒜 1) :
    head (A := A) x * tail θ a =
      (-1 : ℤˣ) ^ ((1 : ZMod 2) * 1) • (tail θ a * head (A := A) x) :=
  head_tail_supercommute 𝒜 θ hEven hOdd x a

theorem t1_e2_07_tensor_matrix_equiv_parity_and_pPlus {A : Type*} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a)
    (a : A) (z : CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜) :
    tensorMatrixEquiv 𝒜 θ hEven hOdd (pPlus ᵍ⊗ₜ a) = !![a, 0; 0, 0] ∧
      tensorParity 𝒜 θ hEven hOdd (tensorParity 𝒜 θ hEven hOdd z) = z :=
  ⟨tensorMatrixEquiv_pPlus_tmul 𝒜 θ hEven hOdd a, tensorParity_involutive 𝒜 θ hEven hOdd z⟩

theorem t1_e2_08_finite_super_tensor_koszul {R : Type*} [CommRing R] (a b c d : R) :
    tensorParityMatrix * oddOddKoszulTensorMatrix a b c d * tensorParityMatrix =
        oddOddKoszulTensorMatrix a b c d ∧
      Matrix.det !![(0 : R), -a * c; b * d, 0] = a * b * c * d ∧
      Matrix.det !![(0 : R), -a * d; b * c, 0] = a * b * c * d :=
  ⟨tensorParity_conj_oddOddKoszulTensorMatrix a b c d,
    oddOddKoszul_evenBlock_det a b c d,
    oddOddKoszul_oddBlock_det a b c d⟩

-- E3a: Morita Equivalences & Matrix Stabilization (5 checks)
-- Phase B M6 plug-in: `BimoduleCorrespondence` general A-B correspondences & H ⊗_B K.

theorem t1_e3a_01_stage_three_matrix_algebra (A B : StageThree) :
    Fintype.card (InfoGeometry.Clifford.TowerMatrix.Idx 3) = 8 ∧
      stageThreeMatrix8 (A * B) = stageThreeMatrix8 A * stageThreeMatrix8 B ∧
      stageThreeMatrix8 (1 : StageThree) = 1 :=
  ⟨stageThree_index_card, stageThreeMatrix8_mul A B, stageThreeMatrix8_one⟩

theorem t1_e3a_02_stage_embed_compatibility (n : ℕ)
    (A : InfoGeometry.Clifford.TowerMatrix.Mat n) :
    standardMatrixStageEmbed n (InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo n A) =
      InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo (n + 1)
        (InfoGeometry.Clifford.Cl11TensorTower.stageEmbed n A) :=
  standardMatrixStageEmbed_compatibility n A

theorem t1_e3a_03_stage_morita_equivalences (n : ℕ) :
    Nonempty (MoritaEquivalence ℝ (CliffordAlgebra q11) ℝ) ∧
      Nonempty (MoritaEquivalence ℝ (InfoGeometry.Clifford.TowerMatrix.Mat n) ℝ) :=
  ⟨⟨cl11MoritaEquivalence⟩, ⟨stageMoritaEquivalence n⟩⟩

theorem t1_e3a_04_arbitrary_ring_matrix_morita (A : Type) [Ring A] [Algebra ℤ A]
    {n : ℕ} (hn : 0 < n) :
    Nonempty (ModuleCat.{0, 0} A ≌ ModuleCat.{0, 0} (Matrix (Fin n) (Fin n) A)) ∧
      Nonempty (MoritaEquivalence ℤ A (Matrix (Fin n) (Fin n) A)) :=
  ⟨⟨arbitraryMatrixModuleEquivalence A hn⟩, ⟨arbitraryMatrixMoritaEquivalence A hn⟩⟩

theorem t1_e3a_05_clifford_head_cancellation {A : Type*} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a) :
    Nonempty (InfoGeometry.OperatorAlgebra.GradedMatrixMorita.GradedModuleCat
        (tensorParity 𝒜 θ hEven hOdd).toRingEquiv ≌
      InfoGeometry.OperatorAlgebra.GradedMatrixMorita.GradedModuleCat θ.toRingEquiv) :=
  ⟨cliffordHeadCancellation 𝒜 θ hEven hOdd⟩

-- E3b: Right Actions via Trace & Standard Form J M J = M' (7 checks)
-- Phase B M6 plug-in: `BimoduleCorrespondence` general standard-form right-action constructor.

theorem t1_e3b_01_tracial_preGNS_star_and_right_norm {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ a b : A, f (a * b) = f (b * a)) (a b : A) :
    ‖f.toPreGNS (star a)‖ = ‖f.toPreGNS a‖ ∧
      ‖f.toPreGNS (a * b)‖ ≤ ‖b‖ * ‖f.toPreGNS a‖ :=
  ⟨f.tracial_preGNS_star_norm htr a, f.tracial_preGNS_right_mul_norm_le htr a b⟩

theorem t1_e3b_02_tracial_gns_right_mul_bound {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (a b : A) :
    f.rightMulMapGNS htr b (f.toPreGNS a : f.GNS) = (f.toPreGNS (a * b) : f.GNS) ∧
      ‖f.rightMulMapGNS htr b‖ ≤ ‖b‖ :=
  ⟨f.rightMulMapGNS_toPreGNS htr b a, f.rightMulMapGNS_norm_le htr b⟩

theorem t1_e3b_03_abstract_tomita_commutant_duality {H : Type*}
    [AddCommGroup H] [Module ℂ H]
    (J : AntiLinearInvolution H) (M : Set (H → H))
    (hD : TomitaDualityData J M)
    (hD' : TomitaDualityData J (commutant M)) :
    commutant M = JConjugateSet J M ∧
      JConjugateSet J (commutant M) = M ∧
      commutant (commutant M) = M :=
  ⟨tomita_takesaki_commutant_duality hD,
    tomita_reciprocal_duality hD,
    von_neumann_bicommutant_from_tomita hD hD'⟩

theorem t1_e3b_04_complex_matrix_tomita_commutant (n : ℕ)
    (A B X : Matrix (Fin n) (Fin n) ℂ) :
    rightMul n B (leftMul n A X) = leftMul n A (rightMul n B X) ∧
      commutant (leftRegSet n) = rightRegSet n ∧
      commutant (leftRegSet n) = JConjugateSet (matrixJ n) (leftRegSet n) ∧
      commutant (commutant (leftRegSet n)) = leftRegSet n :=
  ⟨rightMul_comm_leftMul n A B X,
    leftReg_commutant_eq_rightReg n,
    complexMatrix_commutant_eq_JConjugate n,
    complexMatrix_bicommutant_eq_self n⟩

theorem t1_e3b_05_complex_matrix_modular_polar {n : ℕ}
    (F : PositiveComplexDensityFactor n) (X : Matrix (Fin n) (Fin n) ℂ) :
    state F X = hsInner n F.r (X * F.r) ∧
      tomitaOp F X = matrixJ n (modularSqrt F X) ∧
      matrixJ n (modularOp F (matrixJ n X)) = modularInvOp F X :=
  ⟨state_eq_hsInner_cyclic F X,
    tomita_polar_decomposition F X,
    matrixJ_modularOp_conj F X⟩

theorem t1_e3b_06_complex_matrix_kms_identity {n : ℕ}
    (F : PositiveComplexDensityFactor n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    state F (A * modularOp F B) = state F (B * A) ∧
      InfoGeometry.Modular.TomitaChiralJ.modularJ (complexMatrixTomitaModularData F) A =
        matrixJ n A :=
  ⟨modularOp_kms_identity F A B, modularJ_complexMatrix_eq F A⟩

theorem t1_e3b_07_standard_form_seed_expectations {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ω : VectorState H) (u : InfoGeometry.Krein.DoubledSpace H) :
    ω.expectation ((tomitaAtomSeed (H := H)).phaseAxis.comp (tomitaAtomSeed (H := H)).phaseAxis) =
        -⟪ω.vector, ω.vector⟫_ℝ ∧
      StandardFormSeed.plusProjector (tomitaAtomSeed (H := H)) u ∈
        InfoGeometry.Krein.SplitQuadraticSheets.plusSheet (E := H) :=
  ⟨tomitaAtomSeed_phaseAxis_sq_expectation ω,
    tomitaAtomSeed_plusProjector_mem_plusSheet u⟩

end Tier1_R3

/-! ## Tier 2: Boundary, Corner & Counterexample Tests (`t2_*`) -/

section Tier2_Boundaries

open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Cocycle
open CStarStateColimit.Native
open InfoGeometry.OperatorAlgebra.GNSMathlibBridge
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11GradedMorita
open InfoGeometry.Clifford.Cl11GradedTensorMorita
open InfoGeometry.Algebra.FiniteSuperTensorKoszul
open InfoGeometry.Canonical.Cl11MoritaNeutralStabilization
open InfoGeometry.Modular.TomitaCommutantDuality
open InfoGeometry.Modular.ComplexMatrixTomitaDuality
open InfoGeometry.Canonical.StandardFormCore

-- G1 boundaries (5 checks)

theorem t2_g1_01_nonunitary_stabilizer_breaks_fullness :
    ¬ Functor.Full
      (StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor
        (Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor_not_full_of_nonunitary_stabilizer
    (Matrix (Fin 2) (Fin 2) ℝ) ⟨mat2E00, mat2E00_isStarProj⟩ mat2DiagTwoOne_unit ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat2DiagTwoOne_unit, mat2DiagTwoOne, mat2E00, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [mat2DiagTwoOne_unit, mat2DiagTwoOne, Matrix.star_apply, Matrix.mul_apply,
      Fin.sum_univ_two] at h00

theorem t2_g1_02_nonsymmetric_idempotent_outside_star_projections :
    IsIdempotentElem mat2NonSymIdemp ∧ ¬ IsStarProjection mat2NonSymIdemp := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat2NonSymIdemp, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h.isSelfAdjoint.star_eq
    norm_num [mat2NonSymIdemp, Matrix.star_apply] at h01

theorem t2_g1_03_unitary_swap_moves_e00_to_e11 :
    (StarProjectionUnitaryActionGroupoid.conjugate (Matrix (Fin 2) (Fin 2) ℝ)
      mat2Swap_unitary ⟨mat2E00, mat2E00_isStarProj⟩ :
        StarProjectionUnitaryActionGroupoid.Point (Matrix (Fin 2) (Fin 2) ℝ)).1 = mat2E11 ∧
      mat2E00 ≠ mat2E11 := by
  refine ⟨?_, ?_⟩
  · ext i j
    dsimp [StarProjectionUnitaryActionGroupoid.conjugate, mat2Swap_unitary, mat2Swap,
      mat2E00, mat2E11]
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; norm_num)
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [mat2E00, mat2E11] at h00

theorem t2_g1_04_zero_and_one_fixed_by_all_unitaries (B : Type*) [Ring B] [StarRing B]
    (u : unitary B) :
    ((StarProjectionUnitaryActionGroupoid.conjugate B u ⟨0, IsStarProjection.zero B⟩ :
        StarProjectionUnitaryActionGroupoid.Point B) : B) = 0 ∧
      ((StarProjectionUnitaryActionGroupoid.conjugate B u ⟨1, IsStarProjection.one B⟩ :
        StarProjectionUnitaryActionGroupoid.Point B) : B) = 1 := by
  refine ⟨?_, ?_⟩
  · change (u : B) * 0 * star (u : B) = 0
    simp
  · change (u : B) * 1 * star (u : B) = 1
    rw [mul_one]
    exact Unitary.coe_mul_star_self u

theorem t2_g1_05_noncommuting_unitary_not_in_stabilizer :
    StarProjectionUnitaryActionGroupoid.conjugate (Matrix (Fin 2) (Fin 2) ℝ)
        mat2Swap_unitary ⟨mat2E00, mat2E00_isStarProj⟩ ≠
      ⟨mat2E00, mat2E00_isStarProj⟩ := by
  intro h
  have h1 := congrArg (fun p : StarProjectionUnitaryActionGroupoid.Point (Matrix (Fin 2) (Fin 2) ℝ) => p.1) h
  rw [t2_g1_03_unitary_swap_moves_e00_to_e11.1] at h1
  exact t2_g1_03_unitary_swap_moves_e00_to_e11.2 h1.symm

-- G2 boundaries (5 checks)

theorem t2_g2_01_zero_and_unit_projection_boundaries (A : Type*) [Ring A] [StarRing A]
    [Nontrivial A] :
    (𝟙 (PartialIsometryGroupoid.zeroProjection (A := A)) :
        PartialIsometryGroupoid.zeroProjection (A := A) ⟶
          PartialIsometryGroupoid.zeroProjection (A := A)).val = 0 ∧
      (𝟙 (PartialIsometryGroupoid.unitProjection (A := A)) :
        PartialIsometryGroupoid.unitProjection (A := A) ⟶
          PartialIsometryGroupoid.unitProjection (A := A)).val ≠ 0 :=
  ⟨PartialIsometryGroupoid.zeroProjection_id_val,
    PartialIsometryGroupoid.unitProjection_id_ne_zero⟩

theorem t2_g2_02_nonunitary_rank_one_partial_isometry :
    Nonempty (PartialIsometryGroupoid.Arrow
      (⟨mat2E11, mat2E11_isStarProj⟩ :
        PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℝ))
      ⟨mat2E00, mat2E00_isStarProj⟩) ∧
      mat2E01 * star mat2E01 ≠ 1 := by
  refine ⟨⟨⟨mat2E01, ?_, ?_, ?_⟩⟩, ?_⟩
  · ext i j
    dsimp [mat2E01]
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; norm_num)
  · ext i j
    dsimp [InfoGeometry.Algebra.NonCommutativity.sourceProjection, mat2E01, mat2E11]
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; norm_num)
  · ext i j
    dsimp [InfoGeometry.Algebra.NonCommutativity.rangeProjection, mat2E01, mat2E00]
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
        star_trivial]; norm_num)
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) h
    norm_num [mat2E01, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two] at h11

theorem t2_g2_03_scaled_identity_not_partial_isometry :
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        star ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply] at h00
  norm_num at h00

theorem t2_g2_04_arrow_composition_noncommutative :
    let p0 : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨mat2E00, mat2E00_isStarProj⟩
    let p1 : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨mat2E11, mat2E11_isStarProj⟩
    let f : p1 ⟶ p0 := ⟨mat2E01, by
        ext i j; dsimp [mat2E01]; fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; norm_num),
      by
        ext i j; dsimp [InfoGeometry.Algebra.NonCommutativity.sourceProjection, mat2E01, mat2E11, p1]
        fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; norm_num),
      by
        ext i j; dsimp [InfoGeometry.Algebra.NonCommutativity.rangeProjection, mat2E01, mat2E00, p0]
        fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
            star_trivial]; norm_num)⟩
    let g : p0 ⟶ p1 := ⟨mat2E10, by
        ext i j; dsimp [mat2E10]; fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]; norm_num),
      by
        ext i j; dsimp [InfoGeometry.Algebra.NonCommutativity.sourceProjection, mat2E10, mat2E00, p0]
        fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
            star_trivial]; norm_num),
      by
        ext i j; dsimp [InfoGeometry.Algebra.NonCommutativity.rangeProjection, mat2E10, mat2E11, p1]
        fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.of_apply,
            star_trivial]; norm_num)⟩
    (f ≫ g).val ≠ (g ≫ f).val := by
  intro p0 p1 f g h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [PartialIsometryGroupoid.comp_val, f, g, mat2E01, mat2E10,
    Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem t2_g2_05_nonzero_source_forces_nonzero_arrow :
    ∀ f : PartialIsometryGroupoid.Arrow
      (⟨mat2E00, mat2E00_isStarProj⟩ :
        PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℝ))
      ⟨mat2E11, mat2E11_isStarProj⟩, f.val ≠ 0 := by
  intro f
  apply PartialIsometryGroupoid.arrow_ne_zero_of_source_ne_zero
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [mat2E00] at h00

-- P1 boundaries (5 checks): I_2 transpose Jordan-vs-associative & orthogonality boundaries

theorem t2_p1_01_m2_transpose_jordan_not_associative :
    (∀ p : Matrix (Fin 2) (Fin 2) ℝ, IsStarProjection p → IsStarProjection pᵀ) ∧
      (∀ p q : Matrix (Fin 2) (Fin 2) ℝ, p * q = 0 → qᵀ * pᵀ = 0) ∧
      (∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, (X * Y + Y * X)ᵀ = Xᵀ * Yᵀ + Yᵀ * Xᵀ) ∧
      (mat2NonSymIdemp * mat2E10)ᵀ ≠ mat2NonSymIdempᵀ * mat2E10ᵀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    refine ⟨?_, ?_⟩
    · show pᵀ * pᵀ = pᵀ
      rw [← Matrix.transpose_mul, hp.isIdempotentElem.eq]
    · show star pᵀ = pᵀ
      ext i j
      have hji := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M j i) hp.isSelfAdjoint.star_eq
      simpa [Matrix.star_apply] using hji
  · intro p q hpq
    rw [← Matrix.transpose_mul, hpq, Matrix.transpose_zero]
  · intro X Y
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, add_comm]
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [mat2NonSymIdemp, mat2E10, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem t2_p1_02_orthogonal_sum_e00_e11 :
    mat2E00 * mat2E11 = 0 ∧ mat2E00 + mat2E11 = 1 ∧ IsStarProjection (mat2E00 + mat2E11) := by
  have horth : mat2E00 * mat2E11 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2E00, mat2E11, Matrix.mul_apply, Fin.sum_univ_two]
  have hsum : mat2E00 + mat2E11 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat2E00, mat2E11]
  exact ⟨horth, hsum, mat2E00_isStarProj.add mat2E11_isStarProj horth⟩

theorem t2_p1_03_nonorthogonal_sum_not_projection :
    mat2E00 * mat2HalfDiag ≠ 0 ∧ ¬ IsStarProjection (mat2E00 + mat2HalfDiag) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [mat2E00, mat2HalfDiag, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h.isIdempotentElem.eq
    norm_num [mat2E00, mat2HalfDiag, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem t2_p1_04_noncommuting_product_not_projection :
    mat2E00 * mat2HalfDiag ≠ mat2HalfDiag * mat2E00 ∧
      ¬ IsStarProjection (mat2E00 * mat2HalfDiag) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [mat2E00, mat2HalfDiag, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h.isSelfAdjoint.star_eq
    norm_num [mat2E00, mat2HalfDiag, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem t2_p1_05_complement_bounds (A : Type*) [Ring A] [StarRing A] :
    (1 - (0 : A)) = 1 ∧ (1 - (1 : A)) = 0 :=
  ⟨sub_zero 1, sub_self 1⟩

-- G3a boundaries (5 checks)

theorem t2_g3a_01_pair_groupoid_convolution_noncomm :
    FinitePairGroupoidConvolution.convolution (mat2E01 : Fin 2 → Fin 2 → ℝ) mat2E10 ≠
      FinitePairGroupoidConvolution.convolution mat2E10 mat2E01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [FinitePairGroupoidConvolution.convolution, mat2E01, mat2E10, Fin.sum_univ_two] at h00

theorem t2_g3a_02_one_point_pair_groupoid_scalar {R : Type*} [Semiring R]
    (f g : FinitePairGroupoidConvolution.Kernel (α := PUnit) R) :
    FinitePairGroupoidConvolution.convolution f g PUnit.unit PUnit.unit =
      f PUnit.unit PUnit.unit * g PUnit.unit PUnit.unit := by
  simp [FinitePairGroupoidConvolution.convolution]

theorem t2_g3a_03_coboundary_nontrivial_off_constant :
    let Γ := FinitePairGroupoidConvolution.PairGroupoid (Fin 2)
    let C : GroupoidMultiplicativeCoefficientSystem Γ :=
      { coeff := fun _ => ℝˣ
        instGroup := fun _ => inferInstance
        transport := fun _ => MonoidHom.id ℝˣ
        transport_id := fun _ => rfl
        transport_comp := fun _ _ => rfl }
    let b : ∀ X : Γ, C.coeff X := fun x => if x.point = 0 then 1 else ⟨2, 1 / 2, by norm_num, by norm_num⟩
    (GroupoidMultiplicativeCocycle.coboundary (C := C) b).toFun
        (𝟙 (⟨0⟩ : Γ)) = (1 : C.coeff ⟨0⟩) ∧
      @GroupoidMultiplicativeCocycle.toFun Γ _ C
          (GroupoidMultiplicativeCocycle.coboundary (C := C) b) ⟨0⟩ ⟨1⟩ PUnit.unit ≠
        (1 : C.coeff ⟨0⟩) := by
  intro Γ C b
  refine ⟨GroupoidMultiplicativeCocycle.map_id _ _, ?_⟩
  intro h
  dsimp [C, b] at h
  have hv := congrArg (fun u : ℝˣ => (u : ℝ)) h
  norm_num at hv

theorem t2_g3a_04_zero_kernel_annihilates_convolution {α : Type*} [Fintype α]
    {R : Type*} [Semiring R] (f : FinitePairGroupoidConvolution.Kernel (α := α) R) :
    FinitePairGroupoidConvolution.convolution (0 : FinitePairGroupoidConvolution.Kernel R) f = 0 := by
  funext x z
  simp [FinitePairGroupoidConvolution.convolution]

theorem t2_g3a_05_category_cocycle_id_trivial {Γ U : Type*} [Category Γ] [Monoid U]
    (C : CategoryMultiplicativeCocycle Γ U) (X : Γ) :
    C.map (𝟙 X) = 1 :=
  categoryMultiplicativeCocycle_id C X

-- G3b boundaries (5 checks)

theorem t2_g3b_01_condExp_vanishes_off_identity {A G : Type*} [Ring A] [StarRing A] [Group G]
    (α : TwistedCrossedProduct.StarAction G A) {g : G} (hg : g ≠ 1) (a : A) :
    TwistedCrossedProduct.condExp (TwistedCrossedProduct.single (α := α) g a) = 0 := by
  simp [TwistedCrossedProduct.condExp, TwistedCrossedProduct.single, hg.symm]

theorem t2_g3b_02_nontrivial_action_covariance_distinct :
    let conjStar : ℂ ≃⋆+* ℂ :=
      { toRingEquiv := Complex.conjAe.toRingEquiv
        map_star' := fun z => by simp }
    let α : TwistedCrossedProduct.StarAction (Multiplicative (ZMod 2)) ℂ :=
      { act := fun g => if g.toAdd = 0 then StarRingEquiv.refl else conjStar
        act_one := fun _ => by simp [toAdd_one]
        act_mul := by
          intro g h z
          rw [toAdd_mul]
          have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          rcases hz g.toAdd with hg | hg <;>
          rcases hz h.toAdd with hh | hh <;>
          simp [hg, hh, conjStar, show (1 : ZMod 2) + 1 = 0 by decide] }
    TwistedCrossedProduct.unitaryRep (α := α) (Multiplicative.ofAdd (1 : ZMod 2)) *
        TwistedCrossedProduct.embed (α := α) Complex.I *
        star (TwistedCrossedProduct.unitaryRep (α := α) (Multiplicative.ofAdd (1 : ZMod 2))) =
      TwistedCrossedProduct.embed (α := α) (-Complex.I) ∧
      TwistedCrossedProduct.embed (α := α) (-Complex.I) ≠
        TwistedCrossedProduct.embed (α := α) Complex.I := by
  intro conjStar α
  refine ⟨?_, ?_⟩
  · rw [TwistedCrossedProduct.unitaryRep_covariance]
    congr 1
    simp [α, conjStar, toAdd_ofAdd]
  · intro h
    have hce := congrArg TwistedCrossedProduct.condExp h
    rw [TwistedCrossedProduct.condExp_embed, TwistedCrossedProduct.condExp_embed] at hce
    have him := congrArg Complex.im hce
    norm_num at him

theorem t2_g3b_03_embed_preserves_noncommutativity {G : Type*} [Group G]
    (α : TwistedCrossedProduct.StarAction G (Matrix (Fin 2) (Fin 2) ℂ)) :
    TwistedCrossedProduct.embed (α := α) cmat2E01 *
        TwistedCrossedProduct.embed (α := α) cmat2E10 ≠
      TwistedCrossedProduct.embed (α := α) cmat2E10 *
        TwistedCrossedProduct.embed (α := α) cmat2E01 := by
  intro h
  have hce := congrArg TwistedCrossedProduct.condExp h
  rw [← map_mul, ← map_mul, TwistedCrossedProduct.condExp_embed,
    TwistedCrossedProduct.condExp_embed] at hce
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hce
  norm_num [cmat2E01, cmat2E10, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem t2_g3b_04_charScale_trivial_character {A G : Type*} [Ring A] [StarRing A] [Group G]
    [Algebra ℂ A] (α : TwistedCrossedProduct.StarAction G A)
    (g : G) (a : A) :
    TwistedCrossedProduct.charScale (α := α) (1 : G →* ℂ)
        (TwistedCrossedProduct.single (α := α) g a) =
      TwistedCrossedProduct.single (α := α) g a := by
  rw [TwistedCrossedProduct.charScale_single]
  simp

theorem t2_g3b_05_condExp_single_one_boundary {A G : Type*} [Ring A] [StarRing A] [Group G]
    (α : TwistedCrossedProduct.StarAction G A) (a : A) :
    TwistedCrossedProduct.condExp (TwistedCrossedProduct.single (α := α) 1 a) = a :=
  TwistedCrossedProduct.condExp_single_one a

-- E1 boundaries (5 checks)

theorem t2_e1_01_gns_null_element_zero_norm {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) {a : A} (hnull : f (star a * a) = 0) :
    (f.toPreGNS a : f.GNS) = 0 := by
  rw [← norm_eq_zero, UniformSpace.Completion.norm_coe, PositiveLinearMap.preGNS_norm_def]
  simp [hnull]

theorem t2_e1_02_positive_state_self_star_real {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : CStarStateColimit.PositiveState A) (a : A) :
    (f (star a * a)).im = 0 ∧ 0 ≤ (f (star a * a)).re :=
  ⟨CStarStateColimit.PositiveState.gns_state_self_star_real f a,
    CStarStateColimit.PositiveState.gns_state_pos f a⟩

theorem t2_e1_03_cyclic_vector_norm_sq_and_adjoint {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) (a : A) :
    ⟪cyclicVector f, cyclicVector f⟫_ℂ = f 1 ∧
      ⟪f.gnsStarAlgHom a (cyclicVector f), cyclicVector f⟫_ℂ = f (star a) := by
  refine ⟨?_, gnsStarAlgHom_cyclicVector_inner f a⟩
  simpa using cyclicVector_inner_gnsStarAlgHom f 1

theorem t2_e1_04_state_restrict_id_boundary {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (ω : State A) :
    ω.restrict (StarAlgHom.id ℂ A) = ω :=
  State.restrict_id ω

theorem t2_e1_05_colimit_operators_equal_on_stages {I : Type}
    [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)
    {T U : FilteredGNSHilbertColimit.GNSHilbertColimit Stage sys ω →L[ℂ]
      FilteredGNSHilbertColimit.GNSHilbertColimit Stage sys ω}
    (h : ∀ (j : I) (x : FilteredGNSHilbertColimit.GNSStage Stage sys ω j),
      T (FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys ω j x) =
        U (FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys ω j x)) :
    T = U :=
  FilteredGNSHilbertColimit.continuousLinearMap_eq_of_gnsStage_eq Stage sys ω h

-- E2 boundaries (6 checks): Koszul sign flip, anticommutation, nilpotent CAR, noncomm tensor units

theorem t2_e2_01_odd_odd_koszul_sign_flip :
    oddOddKoszulTensorMatrix (1 : ℝ) 1 2 3 0 1 = -2 ∧
      oddOddKoszulTensorMatrix (1 : ℝ) 1 2 3 1 0 = 3 ∧
      Matrix.det !![(0 : ℝ), -(1 : ℝ) * 2; 1 * 3, 0] /
        Matrix.det !![(0 : ℝ), -(1 : ℝ) * 3; 1 * 2, 0] = 1 :=
  ⟨by norm_num [oddOddKoszulTensorMatrix],
    by norm_num [oddOddKoszulTensorMatrix],
    oddOddKoszul_blockDet_ratio_eq_one (R := ℝ) (a := 1) (b := 1) (c := 2) (d := 3) (by norm_num)⟩

theorem t2_e2_02_cl11_matrix_noncommutative :
    J1 * Eminus ≠ Eminus * J1 :=
  J1_mul_Eminus_ne

theorem t2_e2_03_car_operators_nilpotent :
    Cl11Fermions.b * Cl11Fermions.b = 0 ∧
      Cl11Fermions.bdag * Cl11Fermions.bdag = 0 ∧
      Cl11Fermions.occupation * Cl11Fermions.holeOccupation = 0 ∧
      Cl11Fermions.holeOccupation * Cl11Fermions.occupation = 0 :=
  ⟨Cl11Fermions.b_sq, Cl11Fermions.bdag_sq,
    Cl11Fermions.occupation_mul_holeOccupation,
    Cl11Fermions.holeOccupation_mul_occupation⟩

theorem t2_e2_04_cl11_generators_strictly_anticommute :
    Cl11Fermions.e₀ * Cl11Fermions.e₁ = -(Cl11Fermions.e₁ * Cl11Fermions.e₀) :=
  eq_neg_iff_add_eq_zero.mpr Cl11Fermions.anticomm

theorem t2_e2_05_tensor_matrix_units_noncomm_boundary {A : Type*} [Ring A] [Algebra ℝ A]
    [Nontrivial A] (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a) :
    (tensorMatrixEquiv 𝒜 θ hEven hOdd).symm (Matrix.single (0 : Fin 2) 1 (1 : A)) *
        (tensorMatrixEquiv 𝒜 θ hEven hOdd).symm (Matrix.single 1 0 1) ≠
      (tensorMatrixEquiv 𝒜 θ hEven hOdd).symm (Matrix.single (1 : Fin 2) 0 (1 : A)) *
        (tensorMatrixEquiv 𝒜 θ hEven hOdd).symm (Matrix.single 0 1 1) :=
  tensor_matrix_units_noncomm 𝒜 θ hEven hOdd

theorem t2_e2_06_odd_sector_vanishing_diagonal {x : CliffordAlgebra q11}
    (hx : x ∈ CliffordAlgebra.evenOdd q11 1) :
    cl11StandardEquiv x 0 0 = 0 ∧ cl11StandardEquiv x 1 1 = 0 :=
  cl11StandardEquiv_odd_diagonal hx

-- E3a boundaries (5 checks)

theorem t2_e3a_01_stabilized_matrix_units_noncomm :
    InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo 2 (1 : InfoGeometry.Clifford.TowerMatrix.Mat 2) = 1 ∧
      (∃ u v : Matrix (Fin 4) (Fin 4) ℝ, u * v ≠ v * u) ∧
      (∃ u v : Matrix (Fin 8) (Fin 8) ℝ, u * v ≠ v * u) := by
  refine ⟨map_one _, ?_, ?_⟩
  · refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
    simp [Matrix.mul_apply, Fin.sum_univ_four] at h00
  · refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_⟩
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M 0 0) h
    simp [Matrix.mul_apply, Fin.sum_univ_eight] at h00

theorem t2_e3a_02_pPlus_even_idempotent :
    pPlus ∈ CliffordAlgebra.evenOdd q11 0 ∧ pPlus * pPlus = pPlus :=
  ⟨pPlus_mem_even, pPlus_sq⟩

theorem t2_e3a_03_morita_not_algebra_isomorphism :
    Module.finrank ℝ (CliffordAlgebra q11) = 4 ∧ Module.finrank ℝ ℝ = 1 ∧
      Module.finrank ℝ (CliffordAlgebra q11) ≠ Module.finrank ℝ ℝ :=
  ⟨finrank_cl11, Module.finrank_self ℝ, by rw [finrank_cl11, Module.finrank_self]; decide⟩

theorem t2_e3a_04_matrix_morita_over_noncommutative_ring :
    Nonempty (ModuleCat.{0, 0} Mat2 ≌ ModuleCat.{0, 0} (Matrix (Fin 2) (Fin 2) Mat2)) :=
  ⟨arbitraryMatrixModuleEquivalence Mat2 (by decide : 0 < 2)⟩

theorem t2_e3a_05_stage_two_to_three_compatibility (A : InfoGeometry.Clifford.TowerMatrix.Mat 2) :
    standardMatrixStageEmbed 2 (InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo 2 A) =
      stageThreeMatrix8 (InfoGeometry.Clifford.Cl11TensorTower.stageEmbed 2 A) :=
  stageTwo_to_stageThree_matrix_compatibility A

-- E3b boundaries (6 checks): noncommutativity, non-tracial Δ ≠ I, antilinearity, Tomita J

theorem t2_e3b_01_mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2_complex_noncomm_witness

theorem t2_e3b_02_nontracial_modular_operator_nontrivial :
    modularOp nonTracialDensityFactor2 cmat2E01 = (4 : ℂ) • cmat2E01 ∧
      modularOp nonTracialDensityFactor2 cmat2E01 ≠ cmat2E01 ∧
      state nonTracialDensityFactor2 (cmat2E01 * modularOp nonTracialDensityFactor2 cmat2E10) =
        state nonTracialDensityFactor2 (cmat2E10 * cmat2E01) := by
  refine ⟨?_, ?_, modularOp_kms_identity nonTracialDensityFactor2 cmat2E01 cmat2E10⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [modularOp, PositiveComplexDensityFactor.rho, PositiveComplexDensityFactor.rhoInv,
        nonTracialDensityFactor2, cmat2E01, Matrix.mul_apply, Fin.sum_univ_two]; try norm_num)
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    norm_num [modularOp, PositiveComplexDensityFactor.rho, PositiveComplexDensityFactor.rhoInv,
      nonTracialDensityFactor2, cmat2E01, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem t2_e3b_03_antilinear_involution_conjugates_I (X : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixJ 2 (Complex.I • X) = (-Complex.I) • matrixJ 2 X ∧
      matrixJ 2 (matrixJ 2 X) = X := by
  refine ⟨?_, J_involutive (matrixJ 2) X⟩
  simp [Complex.conj_I]

theorem t2_e3b_04_AdJ_swaps_left_to_right_adjoint (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    AdJ (matrixJ n) (leftMul n A) = rightMul n Aᴴ ∧
      AdJ (matrixJ n) (rightMul n A) = leftMul n Aᴴ :=
  ⟨AdJ_leftMul_eq_rightMul_conjTranspose n A, AdJ_rightMul_eq_leftMul_conjTranspose n A⟩

theorem t2_e3b_05_modular_op_hs_self_adjoint {n : ℕ}
    (F : PositiveComplexDensityFactor n) (X Y : Matrix (Fin n) (Fin n) ℂ) :
    hsInner n X (modularOp F Y) = hsInner n (modularOp F X) Y :=
  modularOp_hsSelfAdjoint F X Y

theorem t2_e3b_06_standard_form_seed_anticommutation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    (tomitaAtomSeed (H := H)).J.comp (tomitaAtomSeed (H := H)).phaseAxis =
        (tomitaAtomSeed (H := H)).ε ∧
      (tomitaAtomSeed (H := H)).phaseAxis.comp (tomitaAtomSeed (H := H)).J =
        -((tomitaAtomSeed (H := H)).ε) :=
  ⟨tomitaAtomSeed_J_comp_phaseAxis_eq_eps, tomitaAtomSeed_phaseAxis_comp_J_eq_neg_eps⟩

end Tier2_Boundaries

/-! ## Tier 3: Cross-Feature Integration Bridges (`t3_*`) -/

section Tier3_CrossFeature

open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Cocycle
open CStarStateColimit.Native
open InfoGeometry.OperatorAlgebra.GNSMathlibBridge
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11GradedMorita
open InfoGeometry.Clifford.Cl11GradedTensorMorita
open InfoGeometry.Algebra.FiniteSuperTensorKoszul
open InfoGeometry.Canonical.Cl11MoritaNeutralStabilization
open InfoGeometry.Modular.TomitaCommutantDuality
open InfoGeometry.Modular.ComplexMatrixTomitaDuality
open InfoGeometry.Canonical.StandardFormCore

theorem t3_c1_g1_g2_action_to_partial_isometry_and_mvn
    (B : Type*) [Ring B] [StarRing B]
    (u : unitary B) (p : StarProjectionUnitaryActionGroupoid.Point B) :
    Functor.Faithful (StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor B) ∧
      Nonempty (PartialIsometryGroupoid.Arrow
        ((StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry (B := B)).obj
          (StarProjectionUnitaryActionGroupoid.object B p))
        ((StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry (B := B)).obj
          (StarProjectionUnitaryActionGroupoid.object B
            (StarProjectionUnitaryActionGroupoid.conjugate B u p)))) ∧
      MurrayVonNeumannEquivalent (p : B)
        ((StarProjectionUnitaryActionGroupoid.conjugate B u p :
          StarProjectionUnitaryActionGroupoid.Point B) : B) := by
  let f := StarProjectionUnitaryActionGroupoid.arrow B u p
  let g := StarProjectionPartialIsometryBridge.arrowOfUnitary f
  exact ⟨StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctorFaithful B,
    ⟨g⟩, ⟨g.val, g.source_eq, g.range_eq⟩⟩

theorem t3_c2_g2_p1_partial_isometry_complements (A : Type*) [Ring A] [StarRing A]
    {p q : PartialIsometryGroupoid.Projection A} (f : p ⟶ q) :
    MurrayVonNeumannEquivalent (p : A) (q : A) ∧
      IsStarProjection (1 - (p : A)) ∧ IsStarProjection (1 - (q : A)) :=
  ⟨⟨f.val, f.source_eq, f.range_eq⟩, p.2.one_sub, q.2.one_sub⟩

theorem t3_c3_g1_p1_unitary_conjugation_orthocomplement (B : Type*) [Ring B] [StarRing B]
    (u : unitary B) (p : StarProjectionUnitaryActionGroupoid.Point B) :
    IsStarProjection (1 - ((StarProjectionUnitaryActionGroupoid.conjugate B u p :
        StarProjectionUnitaryActionGroupoid.Point B) : B)) ∧
      StarProjectionUnitaryActionGroupoid.forgetProjection B
        (StarProjectionUnitaryActionGroupoid.conjugate B u p) =
      Unitary.toUnits u • StarProjectionUnitaryActionGroupoid.forgetProjection B p :=
  ⟨(StarProjectionUnitaryActionGroupoid.conjugate B u p).2.one_sub,
    StarProjectionUnitaryActionGroupoid.forgetProjection_equivariant B u p⟩

theorem t3_c4_g3a_g3b_cocycle_and_crossed_product {Γ U : Type*} [Groupoid Γ] [Group U]
    {A G : Type*} [Ring A] [StarRing A] [Group G]
    (C : CategoryMultiplicativeCocycle Γ U) {X Y : Γ} (γ : X ⟶ Y)
    (α : TwistedCrossedProduct.StarAction G A) (g : G) (a b : A)
    (f : TwistedCrossedProduct.TwistedCrossedProduct A G α) :
    C.map (CategoryTheory.inv γ) * C.map γ = 1 ∧
      TwistedCrossedProduct.condExp
          (TwistedCrossedProduct.embed (α := α) a * f *
            TwistedCrossedProduct.embed (α := α) b) =
        a * TwistedCrossedProduct.condExp f * b ∧
      (TwistedCrossedProduct.unitaryRep (α := α) g) *
          TwistedCrossedProduct.embed (α := α) a *
          star (TwistedCrossedProduct.unitaryRep (α := α) g) =
        TwistedCrossedProduct.embed (α := α) (α.act g a) :=
  ⟨groupoidMultiplicativeCocycle_inv_mul C γ,
    TwistedCrossedProduct.condExp_bimodule a b f,
    TwistedCrossedProduct.unitaryRep_covariance g a⟩

theorem t3_c5_g3b_e3b_crossed_product_trace_and_right_mul {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {G : Type*} [Group G]
    (α : TwistedCrossedProduct.StarAction G A)
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (a b : A) :
    TwistedCrossedProduct.condExp (TwistedCrossedProduct.embed (α := α) a) = a ∧
      ‖f.rightMulMapGNS htr b‖ ≤ ‖b‖ :=
  ⟨TwistedCrossedProduct.condExp_embed a, f.rightMulMapGNS_norm_le htr b⟩

theorem t3_c6_e1_e3b_gns_colimit_and_right_mul {I : Type}
    [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)
    (i : I) (htr : ∀ x y : Stage i, (ω.state i).functional (x * y) = (ω.state i).functional (y * x))
    (a b : Stage i) :
    ⟪cyclicVector (ω.state i).functional,
        (ω.state i).functional.gnsStarAlgHom a (cyclicVector (ω.state i).functional)⟫_ℂ =
        (ω.state i).functional a ∧
      ‖(ω.state i).functional.rightMulMapGNS htr b‖ ≤ ‖b‖ ∧
      CompleteSpace (FilteredGNSHilbertColimit.GNSHilbertColimit Stage sys ω) :=
  ⟨cyclicVector_inner_gnsStarAlgHom (ω.state i).functional a,
    (ω.state i).functional.rightMulMapGNS_norm_le htr b,
    FilteredGNSHilbertColimit.gnsHilbertColimit_complete Stage sys ω⟩

theorem t3_c7_e2_e3a_koszul_graded_morita {A : Type*} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a)
    (a : A) (n : ℕ) :
    tensorMatrixEquiv 𝒜 θ hEven hOdd (pPlus ᵍ⊗ₜ a) = !![a, 0; 0, 0] ∧
      Nonempty (InfoGeometry.OperatorAlgebra.GradedMatrixMorita.GradedModuleCat
          (tensorParity 𝒜 θ hEven hOdd).toRingEquiv ≌
        InfoGeometry.OperatorAlgebra.GradedMatrixMorita.GradedModuleCat θ.toRingEquiv) ∧
      Nonempty (MoritaEquivalence ℝ (InfoGeometry.Clifford.TowerMatrix.Mat n) ℝ) :=
  ⟨tensorMatrixEquiv_pPlus_tmul 𝒜 θ hEven hOdd a,
    ⟨cliffordHeadCancellation 𝒜 θ hEven hOdd⟩,
    ⟨stageMoritaEquivalence n⟩⟩

theorem t3_c8_e1_e2_tower_embed_and_state_transition {I : Type} [Preorder I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)
    {i j : I} (hij : i ≤ j) (a : Stage i)
    (n : ℕ) (M : InfoGeometry.Clifford.TowerMatrix.Mat n) :
    (ω.state j).functional (sys.map hij a) = (ω.state i).functional a ∧
      standardMatrixStageEmbed n (InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo n M) =
        InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo (n + 1)
          (InfoGeometry.Clifford.Cl11TensorTower.stageEmbed n M) :=
  ⟨ContinuousStarInductiveSystem.CompatibleStateFamily.eval_transition Stage sys ω hij a,
    standardMatrixStageEmbed_compatibility n M⟩

theorem t3_c9_e3a_e3b_tomita_duality_and_matrix_morita (n : ℕ) (hn : 0 < n)
    (A B X : Matrix (Fin n) (Fin n) ℂ) :
    rightMul n B (leftMul n A X) = leftMul n A (rightMul n B X) ∧
      commutant (leftRegSet n) = JConjugateSet (matrixJ n) (leftRegSet n) ∧
      Nonempty (MoritaEquivalence ℤ ℂ (Matrix (Fin n) (Fin n) ℂ)) :=
  ⟨rightMul_comm_leftMul n A B X,
    complexMatrix_commutant_eq_JConjugate n,
    ⟨arbitraryMatrixMoritaEquivalence ℂ hn⟩⟩

theorem t3_c10_g2_e3a_pPlus_projection_and_cl11_morita :
    pPlus * pPlus = pPlus ∧
      Nonempty (MoritaEquivalence ℝ (CliffordAlgebra q11) ℝ) ∧
      (∀ p q : PartialIsometryGroupoid.Projection (CStarMatrix (Fin 2) (Fin 2) ℂ),
        Nonempty (PartialIsometryGroupoid.Arrow p q) ↔
          MurrayVonNeumannEquivalent (p : CStarMatrix (Fin 2) (Fin 2) ℂ)
            (q : CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
      IsMoritaEquivalent ℂ (Matrix (Fin 2) (Fin 2) ℂ) ℂ ∧
      Nonempty (BimoduleCorrespondence.CorrespondenceMoritaEquivalence (Matrix (Fin 2) (Fin 2) ℂ) ℂ) :=
  ⟨pPlus_sq, ⟨cl11MoritaEquivalence⟩,
    GroupoidLayerSeparation.nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent_of_cstar,
    (BimoduleCorrespondence.matrixMoritaCorrespondence_bridge 2).1,
    ⟨BimoduleCorrespondence.matrixMoritaCorrespondence 2⟩⟩

theorem t3_c11_p1_e3b_standard_form_orthogonal_projections :
    cmat2E00 * cmat2E11 = 0 ∧
      AdJ (matrixJ 2) (leftMul 2 cmat2E00) = rightMul 2 cmat2E00ᴴ ∧
      commutant (leftRegSet 2) = JConjugateSet (matrixJ 2) (leftRegSet 2) ∧
      (∀ (M : VonNeumannAlgebra (BimoduleCorrespondence.MatrixHS 2))
          {p q : ProjectionLatticeAndDye.vNProjection M}, p ≤ q →
        p ⊔ (ProjectionLatticeAndDye.vNProjectionCompl p ⊓ q) = q) ∧
      Set.range (BimoduleCorrespondence.standardForm_rightRep
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)) =
        ((BimoduleCorrespondence.matLeftVNa 2).commutant :
          Set (BimoduleCorrespondence.MatrixHS 2 →L[ℂ] BimoduleCorrespondence.MatrixHS 2)) ∧
      (BimoduleCorrespondence.standardForm_vnaCorrespondence
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).leftRep =
        (BimoduleCorrespondence.matLeftVNa 2).toStarSubalgebra.subtype :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [cmat2E00, cmat2E11, Matrix.mul_apply, Fin.sum_univ_two],
    AdJ_leftMul_eq_rightMul_conjTranspose 2 cmat2E00,
    complexMatrix_commutant_eq_JConjugate 2,
    fun M {_ _} hpq => (ProjectionLatticeAndDye.vNProjection_orthomodular_law M hpq).1,
    BimoduleCorrespondence.standardForm_rightRep_range_eq_commutant _,
    rfl⟩

end Tier3_CrossFeature

/-! ## Phase B M2–M6 Integrated Tier 1 & Tier 2 Tests -/

section PhaseB_M2_M6_T1

open scoped Matrix.Norms.L2Operator InfoGeometry.Canonical.GNSColimitRepresentation
open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Algebra
open InfoGeometry.Canonical
open CStarStateColimit.Native
open CStarStateColimit.Native.FilteredGNSHilbertNontrivial

theorem t1_g1_07_projection_to_idempotent_faithful_not_full :
    Functor.Faithful (StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor
        (Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ¬ Functor.Full (StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor
        (Matrix (Fin 2) (Fin 2) ℂ)) :=
  GroupoidLayerSeparation.projectionToIdempotentFunctor_faithful_not_full_witness

theorem t1_g2_07_partial_isometry_iff_mvn_cstar {A : Type*}
    [NormedRing A] [StarRing A] [CStarRing A]
    (p q : PartialIsometryGroupoid.Projection A) :
    Nonempty (PartialIsometryGroupoid.Arrow p q) ↔
      MurrayVonNeumannEquivalent (p : A) (q : A) :=
  GroupoidLayerSeparation.nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent_of_cstar p q

theorem t1_p1_07_orthomodular_star_and_vn_projection {A : Type*} [Ring A] [StarRing A]
    (p q : PartialIsometryGroupoid.Projection A) (hpq : p ≤ q)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) {vp vq : ProjectionLatticeAndDye.vNProjection M} (hvpq : vp ≤ vq) :
    (q : A) = (p : A) + (ProjectionLatticeAndDye.diff p q hpq : A) ∧
      ProjectionLatticeAndDye.ortho p (ProjectionLatticeAndDye.diff p q hpq) ∧
      IsLUB {p, ProjectionLatticeAndDye.diff p q hpq} q ∧
      vp ⊔ (ProjectionLatticeAndDye.vNProjectionCompl vp ⊓ vq) = vq :=
  ⟨(ProjectionLatticeAndDye.starProjection_orthomodular_law p q hpq).1,
    (ProjectionLatticeAndDye.starProjection_orthomodular_law p q hpq).2.1,
    (ProjectionLatticeAndDye.starProjection_orthomodular_law p q hpq).2.2,
    (ProjectionLatticeAndDye.vNProjection_orthomodular_law M hvpq).1⟩

theorem t1_p1_08_dye_transpose_ge_3_and_unique_complex (n : ℕ) (hn : 3 ≤ n)
    {N : Type*} [Ring N] [StarRing N] [Algebra ℂ N]
    (θ : ProjectionLatticeAndDye.OrthoIso (Matrix (Fin n) (Fin n) ℂ) N)
    (Φ Ψ : ProjectionLatticeAndDye.JordanStarHom ℂ (Matrix (Fin n) (Fin n) ℂ) N)
    (hΦ : ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin n) (Fin n) ℂ),
      Φ (p : Matrix (Fin n) (Fin n) ℂ) = (θ p : N))
    (hΨ : ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin n) (Fin n) ℂ),
      Ψ (p : Matrix (Fin n) (Fin n) ℂ) = (θ p : N)) :
    (ProjectionLatticeAndDye.transposeJordanStarIso (Fin n))
          (Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ 1) =
        Matrix.single (⟨0, by omega⟩ : Fin n) ⟨0, by omega⟩ 1 ∧
      ProjectionLatticeAndDye.NoTypeI2Summand (Matrix (Fin n) (Fin n) ℂ) ∧
      Nonempty (ProjectionLatticeAndDye.DyeReconstructionPackage
        (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)) ∧
      Φ = Ψ :=
  ⟨by
      ext i j
      simp [ProjectionLatticeAndDye.transposeJordanStarIso,
        ProjectionLatticeAndDye.JordanStarIso.toLinearEquiv, Matrix.single_apply, and_comm],
    ProjectionLatticeAndDye.noTypeI2Summand_matrix_ge_3 n hn,
    ⟨ProjectionLatticeAndDye.DyeReconstructionPackage.transposeOnMatrixGe3 n hn⟩,
    ProjectionLatticeAndDye.dye_reconstruction_unique_complex n θ Φ Ψ hΦ hΨ⟩

theorem t1_g3a_07_measured_groupoid_twisted_conv_and_regular_comm
    {R : MeasuredGroupoidCocycle.CountableMeasuredEquivRelation.{0}}
    [Countable R.X] [MeasurableSingletonClass R.X]
    (x0 : R.X)
    (D : MeasuredGroupoidCocycle.RadonNikodymOneCocycle R)
    (σ : MeasuredGroupoidCocycle.NormalizedGroupoidTwoCocycle R)
    (a b c : MeasuredGroupoidCocycle.TwistedRelationKernel R)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hDbound : ∀ p : MeasuredGroupoidCocycle.RelPair R.rel,
      b.toFun ⟨(p.1.2, p.1.1), R.equiv.symm p.2⟩ ≠ 0 → D.toFun p ≤ C) :
    (MeasuredGroupoidCocycle.radonNikodym_bridges_to_groupoidMultiplicativeCocycle D).toFun
        (𝟙 (MeasuredGroupoidCocycle.PairRelObj.mk x0)) = 1 ∧
      MeasuredGroupoidCocycle.TwistedRelationKernel.twistedConvolution σ
          (MeasuredGroupoidCocycle.TwistedRelationKernel.twistedConvolution σ a b) c =
        MeasuredGroupoidCocycle.TwistedRelationKernel.twistedConvolution σ a
          (MeasuredGroupoidCocycle.TwistedRelationKernel.twistedConvolution σ b c) ∧
      MeasuredGroupoidCocycle.leftRegularOp R σ a *
          MeasuredGroupoidCocycle.rightRegularOp R σ D b hC0 hDbound =
        MeasuredGroupoidCocycle.rightRegularOp R σ D b hC0 hDbound *
          MeasuredGroupoidCocycle.leftRegularOp R σ a :=
  ⟨(MeasuredGroupoidCocycle.radonNikodym_bridges_to_groupoidMultiplicativeCocycle D).map_id
      (MeasuredGroupoidCocycle.PairRelObj.mk x0),
    MeasuredGroupoidCocycle.TwistedRelationKernel.twistedConvolution_assoc σ a b c,
    MeasuredGroupoidCocycle.leftRegularOp_comm_rightRegularOp (R := R) σ D a b hC0 hDbound⟩

theorem t1_g3a_08_diagonal_cartan_masa_factor_and_faithful_condExp
    {R : MeasuredGroupoidCocycle.CountableMeasuredEquivRelation.{0}}
    [Countable R.X] [MeasurableSingletonClass R.X]
    (hμ_pos : ∀ y : R.X, 0 < R.μ {y})
    (σ : MeasuredGroupoidCocycle.NormalizedGroupoidTwoCocycle R)
    (T : MeasuredGroupoidCocycle.L2R R →L[ℂ] MeasuredGroupoidCocycle.L2R R)
    (hTM : T ∈ MeasuredGroupoidCocycle.feldmanMooreVonNeumannAlgebra R σ)
    (hTA : T ∈ (MeasuredGroupoidCocycle.diagonalCartanSubalgebra R).commutant)
    (U : MeasuredGroupoidCocycle.L2R R →L[ℂ] MeasuredGroupoidCocycle.L2R R)
    (hUM : U ∈ MeasuredGroupoidCocycle.feldmanMooreVonNeumannAlgebra R σ)
    (hUpos : U.IsPositive)
    (hUE0 : MeasuredGroupoidCocycle.diagCondExpOp R hμ_pos U = 0) :
    T ∈ MeasuredGroupoidCocycle.diagonalCartanSubalgebra R ∧
      MeasuredGroupoidCocycle.IsFactorVNA
        (@MeasuredGroupoidCocycle.feldmanMooreVonNeumannAlgebra
          MeasuredGroupoidCocycle.twoPointNonUnimodularRelation
          (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
          (MeasuredGroupoidCocycle.trivialTwoCocycle
            MeasuredGroupoidCocycle.twoPointNonUnimodularRelation)) ∧
      U = 0 :=
  ⟨MeasuredGroupoidCocycle.diagonalCartanSubalgebra_masa R hμ_pos σ T hTM hTA,
    MeasuredGroupoidCocycle.twoPointNonUnimodular_isFactor,
    MeasuredGroupoidCocycle.diagCondExpOp_faithful R hμ_pos σ hUM hUpos hUE0⟩

theorem t1_g3b_07_cartan_pairs_weyl_swap_and_reconstruction :
    CartanWeylGroupoid.diagCStarCartanPairM2.A = CartanWeylGroupoid.diagSubalgebra ∧
      CartanWeylGroupoid.diagWStarCartanPairM2.M = CartanWeylGroupoid.fullVNAH2 ∧
      (∃ n : CartanWeylGroupoid.CartanNormalizer CartanWeylGroupoid.M2C CartanWeylGroupoid.diagSubalgebra,
        n.val = CartanWeylGroupoid.E01 ∧
        CartanWeylGroupoid.diagM2WeylPseudogroupData.action n CartanWeylGroupoid.diagChar1 =
          CartanWeylGroupoid.diagChar0) ∧
      Nonempty.{2} (CartanWeylGroupoid.WStarCartanReconstructionContract.{0, 0}
        CartanWeylGroupoid.twoPointNonUnimodular_wStarCartanPair) :=
  ⟨rfl, rfl,
    ⟨_, rfl, CartanWeylGroupoid.diagM2WeylPseudogroupData_E01_swaps.2.1⟩,
    ⟨CartanWeylGroupoid.twoPointNonUnimodular_wStarReconstructionContract⟩⟩

theorem t1_e1_07_colimit_gns_completion_and_stage_isometry {A B : Type}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (s : State A) (f : A →⋆ₐ[ℂ] B) (ωA : State A) (ωB : State B)
    (hcompat : ∀ a : A, ωB.functional (f a) = ωA.functional a) (a : A) :
    Nonempty (UniformSpace.Completion
        (InfoGeometry.Modular.ColimitGNS.GNSCarrier
          (GNSColimitRepresentation.stateToColimitGNSState s)) ≃ₗᵢ[ℂ]
        s.functional.GNS) ∧
      ⟪GNSColimitRepresentation.stageGNSIsometry f ωA ωB hcompat
          (GNSMathlibBridge.cyclicVector ωA.functional),
        ωB.functional.gnsStarAlgHom (f a)
          (GNSColimitRepresentation.stageGNSIsometry f ωA ωB hcompat
            (GNSMathlibBridge.cyclicVector ωA.functional))⟫_ℂ =
        ωA.functional a :=
  ⟨⟨GNSColimitRepresentation.colimitGNSCompletionEquivGNS s⟩,
    GNSColimitRepresentation.stageGNSIsometry_state_recovery f ωA ωB hcompat a⟩

theorem t1_e1_08_dense_cocone_limit_rep_and_state_restrict {I : Type}
    [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    {Ainf : Type} [CStarAlgebra Ainf] [PartialOrder Ainf] [StarOrderedRing Ainf]
    (cocone : ContinuousStarInductiveSystem.StarInductiveCocone (Ainf := Ainf) Stage sys)
    (Ω : State Ainf)
    (hdense : GNSColimitRepresentation.DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i))
    (i : I) (a : Ainf) :
    GNSColimitRepresentation.DenseCoconeGNSData Stage sys cocone Ω ∧
      Nonempty (FilteredGNSHilbertColimit.GNSHilbertColimit Stage sys
          (ContinuousStarInductiveSystem.StarInductiveCocone.restrictStateFamily Stage sys cocone Ω) ≃ₗᵢ[ℂ]
        Ω.functional.GNS) ∧
      ⟪globalGNSVacuum Stage sys
            (ContinuousStarInductiveSystem.StarInductiveCocone.restrictStateFamily Stage sys cocone Ω) i,
          GNSColimitRepresentation.coconeLimitGNSRepresentation Stage sys cocone Ω
            (GNSColimitRepresentation.denseCoconeGNSData_of_denseAlgebraCocone Stage sys cocone Ω hdense) a
            (globalGNSVacuum Stage sys
              (ContinuousStarInductiveSystem.StarInductiveCocone.restrictStateFamily Stage sys cocone Ω) i)⟫_ℂ =
        Ω.functional a ∧
      (GNSColimitRepresentation.denseCoconeLimitState Stage sys
          (ContinuousStarInductiveSystem.StarInductiveCocone.restrictStateFamily Stage sys cocone Ω)
          cocone hdense hinj).restrict (cocone.ι i) =
        (ContinuousStarInductiveSystem.StarInductiveCocone.restrictStateFamily Stage sys cocone Ω).state i :=
  let hdg := GNSColimitRepresentation.denseCoconeGNSData_of_denseAlgebraCocone Stage sys cocone Ω hdense
  ⟨hdg,
    ⟨GNSColimitRepresentation.gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdg⟩,
    GNSColimitRepresentation.coconeLimitGNSRepresentation_state_recovery Stage sys cocone Ω hdg i a,
    GNSColimitRepresentation.denseCoconeLimitState_restrict Stage sys _ cocone hdense hinj i⟩

theorem t1_e2_09_koszul_total_grading_star_and_cl11_car
    {A : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a)
    (hStar : ∀ a : A, θ (star a) = star (θ a))
    (z : Z2GradedKoszulTensor.Cl11TransposeStar.grading ᵍ⊗[ℝ] 𝒜)
    (x y : Z2GradedKoszulTensor.Cl11TransposeStar.grading ᵍ⊗[ℝ]
      Z2GradedKoszulTensor.Cl11TransposeStar.grading) :
    letI : StarRing (Z2GradedKoszulTensor.Cl11TransposeStar.grading ᵍ⊗[ℝ]
        Z2GradedKoszulTensor.Cl11TransposeStar.grading) :=
      Z2GradedKoszulTensor.koszulStarRing
        Z2GradedKoszulTensor.cl11TransposeStar_isZ2GradedStarAlgebra
        Z2GradedKoszulTensor.cl11TransposeStar_isZ2GradedStarAlgebra
    (1 : Z2GradedKoszulTensor.Cl11TransposeStar.grading ᵍ⊗[ℝ]
        Z2GradedKoszulTensor.Cl11TransposeStar.grading) ∈
      Z2GradedKoszulTensor.totalGrading
        Z2GradedKoszulTensor.Cl11TransposeStar.grading
        Z2GradedKoszulTensor.Cl11TransposeStar.grading 0 ∧
      star (x * y) = star y * star x ∧
      Z2GradedKoszulTensor.cl11TransposeTensorEquiv 𝒜 (star z) =
        InfoGeometry.Clifford.Cl11GradedAdjoint.tensorAdjoint 𝒜 θ hEven hOdd
          (Z2GradedKoszulTensor.cl11TransposeTensorEquiv 𝒜 z) ∧
      Z2GradedKoszulTensor.cl11B * Z2GradedKoszulTensor.cl11BDag +
        Z2GradedKoszulTensor.cl11BDag * Z2GradedKoszulTensor.cl11B = 1 :=
  letI : StarRing (Z2GradedKoszulTensor.Cl11TransposeStar.grading ᵍ⊗[ℝ]
      Z2GradedKoszulTensor.Cl11TransposeStar.grading) :=
    Z2GradedKoszulTensor.koszulStarRing
      Z2GradedKoszulTensor.cl11TransposeStar_isZ2GradedStarAlgebra
      Z2GradedKoszulTensor.cl11TransposeStar_isZ2GradedStarAlgebra
  ⟨SetLike.GradedOne.one_mem,
    Z2GradedKoszulTensor.koszulStar_mul
      Z2GradedKoszulTensor.cl11TransposeStar_isZ2GradedStarAlgebra
      Z2GradedKoszulTensor.cl11TransposeStar_isZ2GradedStarAlgebra x y,
    Z2GradedKoszulTensor.cl11_tensorAdjoint_eq_koszulStar 𝒜 θ hEven hOdd hStar z,
    Z2GradedKoszulTensor.cl11B_bdag_anticomm⟩

theorem t1_e2_10_cl11_koszul_bimodule_tower_and_block_action
    {A : Type*} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (z : CliffordAlgebra.evenOdd InfoGeometry.Clifford.Cl11Matrix.q11 ᵍ⊗[ℝ] 𝒜)
    (a : Aᵐᵒᵖ) (v : Fin 2 → A)
    (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    (p q r s : ℝ) :
    Z2GradedKoszulTensor.cl11KoszulLeftAct 𝒜 z (Z2GradedKoszulTensor.cl11KoszulRightAct A a v) =
        Z2GradedKoszulTensor.cl11KoszulRightAct A a (Z2GradedKoszulTensor.cl11KoszulLeftAct 𝒜 z v) ∧
      Z2GradedKoszulTensor.towerFermionB n i * Z2GradedKoszulTensor.towerFermionBDag n j +
        Z2GradedKoszulTensor.towerFermionBDag n j * Z2GradedKoszulTensor.towerFermionB n i = 0 ∧
      (Z2GradedKoszulTensor.Cl11KoszulTower 0).Carrier = ℝ ∧
      Z2GradedKoszulTensor.matrixKoszul4x4Rep ℝ
          ((InfoGeometry.Algebra.SupermatrixKoszul.oddBlock p q ᵍ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ᵍ⊗ₜ[ℝ]
              InfoGeometry.Algebra.SupermatrixKoszul.oddBlock r s)) =
        InfoGeometry.Algebra.FiniteSuperTensorKoszul.oddOddKoszulTensorMatrix p q r s :=
  ⟨Z2GradedKoszulTensor.cl11KoszulBimodule_left_right_comm 𝒜 z a v,
    Z2GradedKoszulTensor.towerFermion_distinct_anticomm n hij,
    rfl,
    Z2GradedKoszulTensor.oddOddKoszulTensorMatrix_eq_graded_block_action ℝ p q r s⟩

theorem t1_e3a_06_correspondence_bicategory_and_connes_fusion
    (A : Type) [Ring A] [Algebra ℂ A] [StarRing A]
    {H_M : Type} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    (M : VonNeumannAlgebra H_M)
    (sf : BimoduleCorrespondence.HaagerupStandardForm M)
    (x y : BimoduleCorrespondence.MatrixHS 2)
    (b : (BimoduleCorrespondence.matLeftVNa 2).toStarSubalgebra) :
    (BimoduleCorrespondence.StarAlgCorrespondence.identity A).lAct 1 1 = 1 ∧
      Nonempty.{2} (BimoduleCorrespondence.VNaCorrespondence.{0, 0, 0} M M) ∧
      Nonempty.{3} (CategoryTheory.Bicategory.{0, 1} BimoduleCorrespondence.StarAlgObj.{0}) ∧
      BimoduleCorrespondence.connesTensor (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2)
          ((BimoduleCorrespondence.standardForm_identityCorrespondence
            (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).rAct x b) y =
        BimoduleCorrespondence.connesTensor (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2)
          x ((BimoduleCorrespondence.standardForm_identityCorrespondence
            (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).lAct b y) :=
  ⟨one_mul 1,
    ⟨BimoduleCorrespondence.standardForm_vnaCorrespondence sf⟩,
    ⟨BimoduleCorrespondence.instBicategoryStarAlgObj.{0}⟩,
    BimoduleCorrespondence.connesFusion_balanced
      (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2) x b y⟩

theorem t1_e3a_07_morita_correspondence_and_commutant_iso
    {A B : Type} [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B]
    (E : BimoduleCorrespondence.CorrespondenceMoritaEquivalence A B)
    (n : ℕ) [NeZero n] :
    Nonempty (MoritaEquivalence ℂ A B) ∧
      IsMoritaEquivalent ℂ (Matrix (Fin n) (Fin n) ℂ) ℂ ∧
      Nonempty (Bᵐᵒᵖ ≃ₐ[ℂ] BimoduleCorrespondence.LeftEnd E.forward) :=
  ⟨⟨E.toMathlibMoritaEquivalence⟩,
    (BimoduleCorrespondence.matrixMoritaCorrespondence_bridge n).1,
    ⟨BimoduleCorrespondence.invertible_correspondence_implies_commutant_iso E⟩⟩

theorem t1_e3b_08_tracial_gns_correspondence_and_standard_form
    {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x))
    (a b : A) (x : BimoduleCorrespondence.TracialGNSCarrier f htr)
    (v : BimoduleCorrespondence.MatrixHS 2) :
    ⟪BimoduleCorrespondence.tracialGNS_cyclicVector f,
        (BimoduleCorrespondence.tracialGNS_identityCorrespondence f htr).leftRep a
          ((BimoduleCorrespondence.tracialGNS_identityCorrespondence f htr).rightRep
            (MulOpposite.op b) (BimoduleCorrespondence.tracialGNS_cyclicVector f))⟫_ℂ =
        f (a * b) ∧
      (a • (MulOpposite.op b • x) = MulOpposite.op b • (a • x)) ∧
      Set.range (BimoduleCorrespondence.standardForm_rightRep
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)) =
        ((BimoduleCorrespondence.matLeftVNa 2).commutant :
          Set (BimoduleCorrespondence.MatrixHS 2 →L[ℂ] BimoduleCorrespondence.MatrixHS 2)) ∧
      BimoduleCorrespondence.matOfHS (BimoduleCorrespondence.matHSJ 2 v) =
        InfoGeometry.Modular.ComplexMatrixTomitaDuality.matrixJ 2
          (BimoduleCorrespondence.matOfHS v) :=
  ⟨BimoduleCorrespondence.tracialGNS_cyclic_expectation f htr a b,
    smul_comm a (MulOpposite.op b) x,
    BimoduleCorrespondence.standardForm_rightRep_range_eq_commutant _,
    (BimoduleCorrespondence.complexMatrixHaagerupStandardForm_bridge 2 1 v).1⟩

end PhaseB_M2_M6_T1

section PhaseB_M2_M6_T2

open scoped Matrix.Norms.L2Operator
open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Algebra
open InfoGeometry.Canonical
open CStarStateColimit.Native
open CStarStateColimit.Native.FilteredGNSHilbertNontrivial

theorem t2_g1_06_unitary_to_partial_isometry_not_faithful :
    ¬ Functor.Faithful
      (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry (B := ℂ)) :=
  GroupoidLayerSeparation.unitaryActionToPartialIsometry_not_faithful_witness

theorem t2_g2_06_mvn_vs_unitary_and_cartan_groupoid_separation :
    (∃ p q : PartialIsometryGroupoid.Projection
        (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
      MurrayVonNeumannEquivalent (p : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
        (q : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) ∧
      Nonempty (PartialIsometryGroupoid.Arrow p q) ∧
      IsEmpty
        (StarProjectionUnitaryActionGroupoid.object
            (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) p ⟶
          StarProjectionUnitaryActionGroupoid.object
            (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) q) ∧
      ¬ ∃ u : unitary (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
        (u : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) *
          (p : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) *
          star (u : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) =
          (q : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) ∧
      IsEmpty.{1} (StarProjectionUnitaryActionGroupoid.ActionGroupoid (Matrix (Fin 2) (Fin 2) ℂ) ≌
        FinitePairGroupoidConvolution.PairGroupoid.{0} (Fin 2)) ∧
      IsEmpty.{1} (PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ) ≌
        FinitePairGroupoidConvolution.PairGroupoid.{0} (Fin 2)) :=
  ⟨GroupoidLayerSeparation.exists_mvnEquivalent_not_unitaryConjugate,
    GroupoidLayerSeparation.projectionGroupoid_vs_cartanGroupoid_separation.{0, 0}.2.2.2.2.1,
    GroupoidLayerSeparation.projectionGroupoid_vs_cartanGroupoid_separation.{0, 0}.2.2.2.2.2.1⟩

theorem t2_p1_06_m2_nondistributive_transpose_and_nonjordan_counterexample :
    (IsGLB {ProjectionLatticeAndDye.m2RPlus, ⊤} ProjectionLatticeAndDye.m2RPlus ∧
      IsGLB {ProjectionLatticeAndDye.m2RPlus, ProjectionLatticeAndDye.m2E00} ⊥ ∧
      ProjectionLatticeAndDye.m2RPlus ≠ ⊥) ∧
      (¬ ∃ ψ : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
        ∀ A, ψ A = (ProjectionLatticeAndDye.transposeJordanStarIso (Fin 2)) A) ∧
      ¬ ProjectionLatticeAndDye.NoTypeI2Summand (Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∃ θ : ProjectionLatticeAndDye.OrthoIso
          (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
        ∀ Φ : ProjectionLatticeAndDye.JordanStarHom ℂ
            (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
          ¬ ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ),
            Φ (p : Matrix (Fin 2) (Fin 2) ℂ) = (θ p : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rcases ProjectionLatticeAndDye.m2_orthoisomorphism_nonJordan_counterexample with
    ⟨θ, _, _, hC⟩
  exact ⟨⟨ProjectionLatticeAndDye.m2_non_distributive_witness.2.1,
      ProjectionLatticeAndDye.m2_non_distributive_witness.2.2.1,
      ProjectionLatticeAndDye.m2_non_distributive_witness.2.2.2.2⟩,
    ProjectionLatticeAndDye.jordanStarHom_transpose_not_algHom_on_M2.2,
    ProjectionLatticeAndDye.not_noTypeI2Summand_M2,
    ⟨θ, hC⟩⟩

theorem t2_p1_07_m2_typeI2_and_orthoisomorphism_failure :
    ¬ ProjectionLatticeAndDye.NoTypeI2Summand (Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∃ θ : ProjectionLatticeAndDye.OrthoIso
          (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
        (∀ Φ : Matrix (Fin 2) (Fin 2) ℂ →+ Matrix (Fin 2) (Fin 2) ℂ,
          ¬ ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ),
            Φ (p : Matrix (Fin 2) (Fin 2) ℂ) = (θ p : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        (∀ Φ : ProjectionLatticeAndDye.JordanStarHom ℂ
            (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
          ¬ ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ),
            Φ (p : Matrix (Fin 2) (Fin 2) ℂ) = (θ p : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rcases ProjectionLatticeAndDye.m2_orthoisomorphism_nonJordan_counterexample with
    ⟨θ, hAdd, _, hC⟩
  exact ⟨ProjectionLatticeAndDye.not_noTypeI2Summand_M2, ⟨θ, hAdd, hC⟩⟩

theorem t2_g3a_06_nonunimodular_rn_and_klein_four_cocycle_nontrivial :
    MeasuredGroupoidCocycle.twoPointNonUnimodularRNDeriv.toFun
        ⟨(MeasuredGroupoidCocycle.twoPointPt 0, MeasuredGroupoidCocycle.twoPointPt 1), trivial⟩ =
        (1 : ℝ) / 2 ∧
      MeasuredGroupoidCocycle.kleinFourTwoCocycle.toFun
        ⟨(MeasuredGroupoidCocycle.kleinFourPt (0, 0),
          MeasuredGroupoidCocycle.kleinFourPt (1, 1),
          MeasuredGroupoidCocycle.kleinFourPt (1, 0)), trivial, trivial⟩ ≠ 1 :=
  ⟨MeasuredGroupoidCocycle.twoPointNonUnimodular_rnDeriv_ne_one,
    MeasuredGroupoidCocycle.kleinFourTwoCocycle_nontrivial⟩

theorem t2_g3b_06_cartan_subalgebra_dependence_non_masa_and_twist_obstruction :
    CartanWeylGroupoid.diagCStarCartanPairM2.A ≠ CartanWeylGroupoid.flipCStarCartanPairM2.A ∧
      (CartanWeylGroupoid.IsAbelianStarSubalgebra
          (⊥ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ∧
        ¬ CartanWeylGroupoid.IsCStarMASA
          (⊥ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))) ∧
      ¬ CartanWeylGroupoid.IsNormalizer CartanWeylGroupoid.diagSubalgebra CartanWeylGroupoid.u345 ∧
      (letI : CategoryTheory.Groupoid
          (CartanWeylGroupoid.TwistObj (CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2)))) :=
        CartanWeylGroupoid.kleinFourCentralCircleTwist.instTwistGroupoid
      ∀ (s : ∀ {x y : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))},
          (x ⟶ y) → (CartanWeylGroupoid.TwistObj.mk x ⟶ CartanWeylGroupoid.TwistObj.mk y)),
        (∀ {x y} (f : x ⟶ y),
          CartanWeylGroupoid.kleinFourCentralCircleTwist.proj.map (s f) =
            CategoryTheory.eqToHom (CartanWeylGroupoid.kleinFourCentralCircleTwist.proj_obj ⟨x⟩) ≫ f ≫
              CategoryTheory.eqToHom ((CartanWeylGroupoid.kleinFourCentralCircleTwist.proj_obj ⟨y⟩).symm)) →
        (∀ x, s (𝟙 x) = CartanWeylGroupoid.kleinFourCentralCircleTwist.incl x 1) →
        ∃ c : ∀ {x y z : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))},
            (x ⟶ y) → (y ⟶ z) → Circle,
          (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z),
            CartanWeylGroupoid.kleinFourCentralCircleTwist.incl x (c f g) =
              s f ≫ s g ≫ CategoryTheory.Groupoid.inv (s (f ≫ g))) ∧
          (@c (CategoryTheory.SingleObj.star _) (CategoryTheory.SingleObj.star _)
              (CategoryTheory.SingleObj.star _)
              (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) ≠ 1 ∨
           @c (CategoryTheory.SingleObj.star _) (CategoryTheory.SingleObj.star _)
              (CategoryTheory.SingleObj.star _)
              (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) ≠ 1)) :=
  ⟨CartanWeylGroupoid.cartanPair_depends_on_subalgebra_witness,
    ⟨CartanWeylGroupoid.scalarSubalgebra_not_masa_m2.1,
      CartanWeylGroupoid.scalarSubalgebra_not_masa_m2.2.2⟩,
    CartanWeylGroupoid.u345_not_normalizer_diag.2.2,
    CartanWeylGroupoid.kleinFourCentralCircleTwist_every_section_nontrivial⟩

theorem t2_e1_06_strictly_dense_onePoint_cocone_boundary (a : C(OnePoint ℕ, ℂ)) (n : ℕ) :
    GNSColimitRepresentation.DenseAlgebraCoconeData (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone ∧
      (⋃ k : ℕ, Set.range (onePointCocone.ι k)) ≠ Set.univ ∧
      ⟪globalGNSVacuum (fun k => C(Fin (k + 1), ℂ)) finSys
            (FilteredGNSColimit.restrictedStateFamily
              (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState) n,
          GNSColimitRepresentation.coconeLimitGNSRepresentation (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone
            onePointTracialState
            (GNSColimitRepresentation.denseCoconeGNSData_of_denseAlgebraCocone
              (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState onePointCocone_dense) a
            (globalGNSVacuum (fun k => C(Fin (k + 1), ℂ)) finSys
              (FilteredGNSColimit.restrictedStateFamily
                (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState) n)⟫_ℂ =
        onePointTracialState.functional a ∧
      (GNSColimitRepresentation.denseCoconeLimitState (fun k => C(Fin (k + 1), ℂ)) finSys
          (FilteredGNSColimit.restrictedStateFamily
            (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState)
          onePointCocone onePointCocone_dense onePointCocone_injective).restrict
          (onePointCocone.ι n) =
        (FilteredGNSColimit.restrictedStateFamily
          (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState).state n :=
  ⟨onePointCocone_dense,
    onePointCocone_strictly_dense,
    onePointCocone_state_recovery a n,
    onePointCocone_limit_state_restrict n⟩

theorem t2_e2_07_koszul_naive_star_untwisted_cl11_obstructions
    {A B : Type*} [Ring A] [Algebra ℝ A] [StarRing A] [StarModule ℝ A]
    [Ring B] [Algebra ℝ B] [StarRing B] [StarModule ℝ B]
    {𝒜 : ZMod 2 → Submodule ℝ A} [GradedAlgebra 𝒜]
    {ℬ : ZMod 2 → Submodule ℝ B} [GradedAlgebra ℬ]
    (h𝒜 : Z2GradedKoszulTensor.IsZ2GradedStarAlgebra 𝒜)
    (hℬ : Z2GradedKoszulTensor.IsZ2GradedStarAlgebra ℬ)
    {a : A} (ha : a ∈ 𝒜 1) {b : B} (hb : b ∈ ℬ 1)
    (hne : (star a ᵍ⊗ₜ[ℝ] star b : 𝒜 ᵍ⊗[ℝ] ℬ) ≠ -(star a ᵍ⊗ₜ[ℝ] star b)) :
    Z2GradedKoszulTensor.naiveStar 𝒜 ℬ ((a ᵍ⊗ₜ[ℝ] (1 : B)) * ((1 : A) ᵍ⊗ₜ[ℝ] b)) ≠
        Z2GradedKoszulTensor.naiveStar 𝒜 ℬ ((1 : A) ᵍ⊗ₜ[ℝ] b) *
          Z2GradedKoszulTensor.naiveStar 𝒜 ℬ (a ᵍ⊗ₜ[ℝ] (1 : B)) ∧
      GradedTensorProduct.includeLeft 𝒜 ℬ a * GradedTensorProduct.includeRight 𝒜 ℬ b +
        GradedTensorProduct.includeRight 𝒜 ℬ b * GradedTensorProduct.includeLeft 𝒜 ℬ a = 0 ∧
      IsEmpty ((CliffordAlgebra (QuadraticMap.sq (R := ℝ)) ⊗[ℝ]
          CliffordAlgebra (QuadraticMap.sq (R := ℝ))) ≃+*
        (CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℝ)) ᵍ⊗[ℝ]
          CliffordAlgebra.evenOdd (QuadraticMap.sq (R := ℝ)))) ∧
      ((Z2GradedKoszulTensor.cl11B ᵍ⊗ₜ[ℝ] (1 : CliffordAlgebra InfoGeometry.Clifford.Cl11Matrix.q11) :
          CliffordAlgebra.evenOdd InfoGeometry.Clifford.Cl11Matrix.q11 ᵍ⊗[ℝ]
            CliffordAlgebra.evenOdd InfoGeometry.Clifford.Cl11Matrix.q11) *
          ((1 : CliffordAlgebra InfoGeometry.Clifford.Cl11Matrix.q11) ᵍ⊗ₜ[ℝ] Z2GradedKoszulTensor.cl11BDag) =
        -(((1 : CliffordAlgebra InfoGeometry.Clifford.Cl11Matrix.q11) ᵍ⊗ₜ[ℝ] Z2GradedKoszulTensor.cl11BDag :
            CliffordAlgebra.evenOdd InfoGeometry.Clifford.Cl11Matrix.q11 ᵍ⊗[ℝ]
              CliffordAlgebra.evenOdd InfoGeometry.Clifford.Cl11Matrix.q11) *
          (Z2GradedKoszulTensor.cl11B ᵍ⊗ₜ[ℝ] (1 : CliffordAlgebra InfoGeometry.Clifford.Cl11Matrix.q11)))) :=
  ⟨Z2GradedKoszulTensor.naiveStar_oddOdd_antiMul_ne h𝒜 hℬ ha hb hne,
    Z2GradedKoszulTensor.includeLeft_mul_includeRight_anticommute ha hb,
    Z2GradedKoszulTensor.cl1_untwisted_not_ringEquiv_koszul,
    Z2GradedKoszulTensor.cl11_koszul_oddOdd_sign_flip⟩

theorem t2_e3a_06_non_morita_correspondence_counterexamples :
    (∀ E : BimoduleCorrespondence.CorrespondenceMoritaEquivalence ℂ ℂ,
      E.forward ≠ BimoduleCorrespondence.nonInvertibleFaithfulCorr.toStarAlgCorrespondence) ∧
      (∀ E : BimoduleCorrespondence.CorrespondenceMoritaEquivalence (ℂ × ℂ) ℂ,
        E.forward ≠ BimoduleCorrespondence.nonFaithfulProjectionCorr.toStarAlgCorrespondence) :=
  ⟨BimoduleCorrespondence.nonInvertibleFaithfulCorr_not_morita,
    BimoduleCorrespondence.nonFaithfulProjectionCorr_not_morita⟩

theorem t2_e3b_07_nontracial_right_mul_unbounded_witness :
    ∃ e01 e10 : CStarMatrix (Fin 2) (Fin 2) ℂ,
      BimoduleCorrespondence.nonTracialE00State (e01 * e10) ≠
        BimoduleCorrespondence.nonTracialE00State (e10 * e01) ∧
      ((BimoduleCorrespondence.nonTracialE00State.toPreGNS e01 :
          BimoduleCorrespondence.nonTracialE00State.PreGNS) :
        BimoduleCorrespondence.nonTracialE00State.GNS) = 0 ∧
      ((BimoduleCorrespondence.nonTracialE00State.toPreGNS (e01 * e10) :
          BimoduleCorrespondence.nonTracialE00State.PreGNS) :
        BimoduleCorrespondence.nonTracialE00State.GNS) ≠ 0 ∧
      ¬ ∃ R : BimoduleCorrespondence.nonTracialE00State.GNS →ₗ[ℂ]
          BimoduleCorrespondence.nonTracialE00State.GNS,
        ∀ a : CStarMatrix (Fin 2) (Fin 2) ℂ,
          R ((BimoduleCorrespondence.nonTracialE00State.toPreGNS a :
              BimoduleCorrespondence.nonTracialE00State.PreGNS) :
            BimoduleCorrespondence.nonTracialE00State.GNS) =
            ((BimoduleCorrespondence.nonTracialE00State.toPreGNS (a * e10) :
              BimoduleCorrespondence.nonTracialE00State.PreGNS) :
            BimoduleCorrespondence.nonTracialE00State.GNS) :=
  ⟨CStarMatrix.ofMatrix (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0),
    CStarMatrix.ofMatrix (Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0),
    BimoduleCorrespondence.nonTracial_rightMul_unbounded_witness⟩

end PhaseB_M2_M6_T2

/-! ## Tier 4: Real-World End-to-End Application Scenarios (`t4_*`) -/

section Tier4_Applications

open scoped Matrix.Norms.L2Operator
open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Algebra
open InfoGeometry.Canonical
open InfoGeometry.Cocycle
open CStarStateColimit.Native
open CStarStateColimit.Native.FilteredGNSHilbertNontrivial
open InfoGeometry.OperatorAlgebra.GNSMathlibBridge
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11GradedMorita
open InfoGeometry.Clifford.Cl11GradedTensorMorita
open InfoGeometry.Algebra.FiniteSuperTensorKoszul
open InfoGeometry.Canonical.Cl11MoritaNeutralStabilization
open InfoGeometry.Modular.TomitaCommutantDuality
open InfoGeometry.Modular.ComplexMatrixTomitaDuality
open InfoGeometry.Canonical.StandardFormCore

/-- Scenario S3: End-to-end projection symmetry chain connecting unitary conjugation,
idempotent Grassmannian non-fullness, partial-isometry MvN equivalence, `B(ℓ²(ℕ))`
layer separation, Dye's `n ≥ 3` reconstruction, and the `M₂(ℂ)` / `M₂(ℝ)` counterexamples. -/
theorem t4_s3_projection_symmetry_chain :
    Functor.Faithful (StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor
        (Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ¬ Functor.Full (StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctor
        (Matrix (Fin 2) (Fin 2) ℝ)) ∧
      Nonempty (PartialIsometryGroupoid.Arrow
        (⟨mat2E11, mat2E11_isStarProj⟩ :
          PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℝ))
        ⟨mat2E00, mat2E00_isStarProj⟩) ∧
      MurrayVonNeumannEquivalent mat2E11 mat2E00 ∧
      (mat2NonSymIdemp * mat2E10)ᵀ ≠ mat2NonSymIdempᵀ * mat2E10ᵀ ∧
      (∃ p q : PartialIsometryGroupoid.Projection
          (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
        MurrayVonNeumannEquivalent (p : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
          (q : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) ∧
        Nonempty (PartialIsometryGroupoid.Arrow p q) ∧
        IsEmpty
          (StarProjectionUnitaryActionGroupoid.object
              (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) p ⟶
            StarProjectionUnitaryActionGroupoid.object
              (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) q) ∧
        ¬ ∃ u : unitary (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2),
          (u : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) *
            (p : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) *
            star (u : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) =
            (q : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) ∧
      Nonempty (ProjectionLatticeAndDye.DyeReconstructionPackage
        (Matrix (Fin 3) (Fin 3) ℂ) (Matrix (Fin 3) (Fin 3) ℂ)) ∧
      ¬ ProjectionLatticeAndDye.NoTypeI2Summand (Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases t2_g2_02_nonunitary_rank_one_partial_isometry with ⟨⟨f⟩, _⟩
  exact ⟨StarProjectionUnitaryActionGroupoid.projectionToIdempotentFunctorFaithful _,
    t2_g1_01_nonunitary_stabilizer_breaks_fullness,
    ⟨f⟩,
    ⟨f.val, f.source_eq, f.range_eq⟩,
    t2_p1_01_m2_transpose_jordan_not_associative.2.2.2,
    GroupoidLayerSeparation.exists_mvnEquivalent_not_unitaryConjugate,
    ⟨ProjectionLatticeAndDye.DyeReconstructionPackage.transposeOnMatrixGe3 3 (by decide)⟩,
    ProjectionLatticeAndDye.not_noTypeI2Summand_M2⟩

/-- Scenario S4: Feldman–Moore measured equivalence relation, nontrivial 2-cocycle,
Cartan MASA & factor property, Renault normalizer/Weyl twist, and twisted crossed-product
conditional expectation workflow. -/
theorem t4_s4_cocycle_crossed_product_chain {Γ U : Type*} [Groupoid Γ] [Group U]
    {A G : Type*} [Ring A] [StarRing A] [Group G]
    (C : CategoryMultiplicativeCocycle Γ U) {X Y : Γ} (γ : X ⟶ Y)
    (α : TwistedCrossedProduct.StarAction G A) (g : G) (a b : A)
    (f : TwistedCrossedProduct.TwistedCrossedProduct A G α)
    (k₁ k₂ k₃ : FinitePairGroupoidConvolution.Kernel (α := Fin 2) ℝ) :
    C.map (CategoryTheory.inv γ) * C.map γ = 1 ∧
      FinitePairGroupoidConvolution.convolution
        (FinitePairGroupoidConvolution.convolution k₁ k₂) k₃ =
        FinitePairGroupoidConvolution.convolution k₁
          (FinitePairGroupoidConvolution.convolution k₂ k₃) ∧
      (TwistedCrossedProduct.unitaryRep (α := α) g) *
          TwistedCrossedProduct.embed (α := α) a *
          star (TwistedCrossedProduct.unitaryRep (α := α) g) =
        TwistedCrossedProduct.embed (α := α) (α.act g a) ∧
      TwistedCrossedProduct.condExp
          (TwistedCrossedProduct.embed (α := α) a * f *
            TwistedCrossedProduct.embed (α := α) b) =
        a * TwistedCrossedProduct.condExp f * b ∧
      MeasuredGroupoidCocycle.twoPointNonUnimodularRNDeriv.toFun
          ⟨(MeasuredGroupoidCocycle.twoPointPt 0, MeasuredGroupoidCocycle.twoPointPt 1), trivial⟩ =
          (1 : ℝ) / 2 ∧
      MeasuredGroupoidCocycle.kleinFourTwoCocycle.toFun
          ⟨(MeasuredGroupoidCocycle.kleinFourPt (0, 0),
            MeasuredGroupoidCocycle.kleinFourPt (1, 1),
            MeasuredGroupoidCocycle.kleinFourPt (1, 0)), trivial, trivial⟩ ≠ 1 ∧
      MeasuredGroupoidCocycle.IsFactorVNA
          (@MeasuredGroupoidCocycle.feldmanMooreVonNeumannAlgebra
            MeasuredGroupoidCocycle.twoPointNonUnimodularRelation
            (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
            (MeasuredGroupoidCocycle.trivialTwoCocycle
              MeasuredGroupoidCocycle.twoPointNonUnimodularRelation)) ∧
      CartanWeylGroupoid.diagCStarCartanPairM2.A ≠ CartanWeylGroupoid.flipCStarCartanPairM2.A ∧
      Nonempty.{2} (CartanWeylGroupoid.WStarCartanReconstructionContract.{0, 0}
        CartanWeylGroupoid.twoPointNonUnimodular_wStarCartanPair) :=
  ⟨groupoidMultiplicativeCocycle_inv_mul C γ,
    FinitePairGroupoidConvolution.convolution_assoc k₁ k₂ k₃,
    TwistedCrossedProduct.unitaryRep_covariance g a,
    TwistedCrossedProduct.condExp_bimodule a b f,
    MeasuredGroupoidCocycle.twoPointNonUnimodular_rnDeriv_ne_one,
    MeasuredGroupoidCocycle.kleinFourTwoCocycle_nontrivial,
    MeasuredGroupoidCocycle.twoPointNonUnimodular_isFactor,
    CartanWeylGroupoid.cartanPair_depends_on_subalgebra_witness,
    ⟨CartanWeylGroupoid.twoPointNonUnimodular_wStarReconstructionContract⟩⟩

/-- Scenario S5: Directed-system GNS Hilbert colimit, strictly dense `C(Fin (n+1), ℂ) →
C(OnePoint ℕ, ℂ)` global limit representation `π_∞`, state recovery, and tracial GNS
correspondence right action workflow. -/
theorem t4_s5_gns_colimit_tracial_chain {I : Type}
    [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)
    {i j : I} (hij : i ≤ j)
    (htr : ∀ x y : Stage i, (ω.state i).functional (x * y) = (ω.state i).functional (y * x))
    (a b : Stage i) (x : (ω.state i).functional.GNS)
    (f : C(OnePoint ℕ, ℂ)) (n : ℕ) :
    FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys ω j
        (FilteredGNS.filteredGNSMap Stage sys ω hij x) =
      FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys ω i x ∧
      Dense (⋃ k : I, Set.range (FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys ω k)) ∧
      CompleteSpace (FilteredGNSHilbertColimit.GNSHilbertColimit Stage sys ω) ∧
      ⟪cyclicVector (ω.state i).functional,
        (ω.state i).functional.gnsStarAlgHom a (cyclicVector (ω.state i).functional)⟫_ℂ =
        (ω.state i).functional a ∧
      ‖(ω.state i).functional.rightMulMapGNS htr b‖ ≤ ‖b‖ ∧
      GNSColimitRepresentation.DenseAlgebraCoconeData (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone ∧
      (⋃ k : ℕ, Set.range (onePointCocone.ι k)) ≠ Set.univ ∧
      ⟪globalGNSVacuum (fun k => C(Fin (k + 1), ℂ)) finSys
            (FilteredGNSColimit.restrictedStateFamily
              (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState) n,
          GNSColimitRepresentation.coconeLimitGNSRepresentation (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone
            onePointTracialState
            (GNSColimitRepresentation.denseCoconeGNSData_of_denseAlgebraCocone
              (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState onePointCocone_dense) f
            (globalGNSVacuum (fun k => C(Fin (k + 1), ℂ)) finSys
              (FilteredGNSColimit.restrictedStateFamily
                (fun k => C(Fin (k + 1), ℂ)) finSys onePointCocone onePointTracialState) n)⟫_ℂ =
        onePointTracialState.functional f ∧
      ⟪BimoduleCorrespondence.tracialGNS_cyclicVector onePointTracialState.functional,
        (BimoduleCorrespondence.tracialGNS_identityCorrespondence
            onePointTracialState.functional onePointTracialState_tracial).leftRep f
          ((BimoduleCorrespondence.tracialGNS_identityCorrespondence
            onePointTracialState.functional onePointTracialState_tracial).rightRep
            (MulOpposite.op f)
            (BimoduleCorrespondence.tracialGNS_cyclicVector onePointTracialState.functional))⟫_ℂ =
        onePointTracialState.functional (f * f) :=
  ⟨FilteredGNSHilbertColimit.gnsStageToHilbertColimit_transition Stage sys ω hij x,
    FilteredGNSHilbertColimit.dense_iUnion_range_gnsStageToHilbertColimit Stage sys ω,
    FilteredGNSHilbertColimit.gnsHilbertColimit_complete Stage sys ω,
    cyclicVector_inner_gnsStarAlgHom (ω.state i).functional a,
    (ω.state i).functional.rightMulMapGNS_norm_le htr b,
    onePointCocone_dense,
    onePointCocone_strictly_dense,
    onePointCocone_state_recovery f n,
    BimoduleCorrespondence.tracialGNS_cyclic_expectation
      onePointTracialState.functional onePointTracialState_tracial f f⟩

/-- Scenario S6: `Cl(1,1)` Koszul-graded tensor tower, `ZMod 2` Koszul product, CAR
relations, `4 × 4` graded block action, and correspondence-level Morita stabilization. -/
theorem t4_s6_cl11_koszul_morita_chain {A : Type*} [Ring A] [Algebra ℝ A] [Nontrivial A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (θ : A ≃ₐ[ℝ] A)
    (hEven : ∀ {a : A}, a ∈ 𝒜 0 → θ a = a)
    (hOdd : ∀ {a : A}, a ∈ 𝒜 1 → θ a = -a)
    (a : A) :
    Cl11Fermions.b * Cl11Fermions.bdag + Cl11Fermions.bdag * Cl11Fermions.b = 1 ∧
      tensorParityMatrix * oddOddKoszulTensorMatrix (1 : ℝ) 2 3 4 * tensorParityMatrix =
        oddOddKoszulTensorMatrix 1 2 3 4 ∧
      tensorMatrixEquiv 𝒜 θ hEven hOdd (pPlus ᵍ⊗ₜ a) = !![a, 0; 0, 0] ∧
      ((tensorMatrixEquiv 𝒜 θ hEven hOdd).symm (Matrix.single (0 : Fin 2) 1 (1 : A)) *
          (tensorMatrixEquiv 𝒜 θ hEven hOdd).symm (Matrix.single 1 0 1) ≠
        (tensorMatrixEquiv 𝒜 θ hEven hOdd).symm (Matrix.single (1 : Fin 2) 0 (1 : A)) *
          (tensorMatrixEquiv 𝒜 θ hEven hOdd).symm (Matrix.single 0 1 1)) ∧
      Nonempty (MoritaEquivalence ℝ (InfoGeometry.Clifford.TowerMatrix.Mat 3) ℝ) ∧
      Z2GradedKoszulTensor.matrixKoszul4x4Rep ℝ
          ((InfoGeometry.Algebra.SupermatrixKoszul.oddBlock (1 : ℝ) 2 ᵍ⊗ₜ[ℝ]
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) ᵍ⊗ₜ[ℝ]
              InfoGeometry.Algebra.SupermatrixKoszul.oddBlock 3 4)) =
        oddOddKoszulTensorMatrix 1 2 3 4 ∧
      (Z2GradedKoszulTensor.towerFermionB 2 0 * Z2GradedKoszulTensor.towerFermionBDag 2 1 +
        Z2GradedKoszulTensor.towerFermionBDag 2 1 * Z2GradedKoszulTensor.towerFermionB 2 0 = 0) ∧
      IsMoritaEquivalent ℂ (Matrix (Fin 2) (Fin 2) ℂ) ℂ :=
  ⟨Cl11Fermions.anticomm_bbdag,
    tensorParity_conj_oddOddKoszulTensorMatrix 1 2 3 4,
    tensorMatrixEquiv_pPlus_tmul 𝒜 θ hEven hOdd a,
    tensor_matrix_units_noncomm 𝒜 θ hEven hOdd,
    ⟨stageMoritaEquivalence 3⟩,
    Z2GradedKoszulTensor.oddOddKoszulTensorMatrix_eq_graded_block_action ℝ 1 2 3 4,
    Z2GradedKoszulTensor.towerFermion_distinct_anticomm 2 (by decide),
    (BimoduleCorrespondence.matrixMoritaCorrespondence_bridge 2).1⟩

/-- Scenario S7: Haagerup standard form `(M, H, J, P)`, Connes fusion balancing,
Tomita commutant duality `J M J = M'`, non-tracial `M_2(ℂ)` KMS identity, and
`StandardFormCore` workflow. -/
theorem t4_s7_tomita_standard_form_chain {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ω : VectorState H)
    (x y : BimoduleCorrespondence.MatrixHS 2)
    (b : (BimoduleCorrespondence.matLeftVNa 2).toStarSubalgebra) :
    commutant (leftRegSet 2) = JConjugateSet (matrixJ 2) (leftRegSet 2) ∧
      commutant (commutant (leftRegSet 2)) = leftRegSet 2 ∧
      modularOp nonTracialDensityFactor2 cmat2E01 ≠ cmat2E01 ∧
      state nonTracialDensityFactor2 (cmat2E01 * modularOp nonTracialDensityFactor2 cmat2E10) =
        state nonTracialDensityFactor2 (cmat2E10 * cmat2E01) ∧
      ω.expectation ((tomitaAtomSeed (H := H)).phaseAxis.comp (tomitaAtomSeed (H := H)).phaseAxis) =
        -⟪ω.vector, ω.vector⟫_ℝ ∧
      Set.range (BimoduleCorrespondence.standardForm_rightRep
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)) =
        ((BimoduleCorrespondence.matLeftVNa 2).commutant :
          Set (BimoduleCorrespondence.MatrixHS 2 →L[ℂ] BimoduleCorrespondence.MatrixHS 2)) ∧
      BimoduleCorrespondence.connesTensor (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2)
          ((BimoduleCorrespondence.standardForm_identityCorrespondence
            (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).rAct x b) y =
        BimoduleCorrespondence.connesTensor (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2)
          x ((BimoduleCorrespondence.standardForm_identityCorrespondence
            (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).lAct b y) ∧
      BimoduleCorrespondence.matOfHS (BimoduleCorrespondence.matHSJ 2 x) =
        matrixJ 2 (BimoduleCorrespondence.matOfHS x) :=
  ⟨complexMatrix_commutant_eq_JConjugate 2,
    complexMatrix_bicommutant_eq_self 2,
    t2_e3b_02_nontracial_modular_operator_nontrivial.2.1,
    modularOp_kms_identity nonTracialDensityFactor2 cmat2E01 cmat2E10,
    tomitaAtomSeed_phaseAxis_sq_expectation ω,
    BimoduleCorrespondence.standardForm_rightRep_range_eq_commutant _,
    BimoduleCorrespondence.connesFusion_balanced
      (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2) x b y,
    (BimoduleCorrespondence.complexMatrixHaagerupStandardForm_bridge 2 1 x).1⟩

end Tier4_Applications

/-! ## Tier 5: Adversarial Hardening (`t5_*`) -/

section Tier5Hardening

open scoped Matrix.Norms.L2Operator TensorProduct ComplexOrder InnerProductSpace
open CategoryTheory Matrix Complex
open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Algebra
open InfoGeometry.Canonical
open CStarStateColimit.Native
open CStarStateColimit.Native.FilteredGNSHilbertNontrivial
open InfoGeometry.OperatorAlgebra.GNSMathlibBridge
open InfoGeometry.Clifford.Cl11Matrix
open InfoGeometry.Clifford.Cl11GradedMorita
open InfoGeometry.Clifford.Cl11GradedTensorMorita
open InfoGeometry.Algebra.FiniteSuperTensorKoszul
open InfoGeometry.Canonical.Cl11MoritaNeutralStabilization
open InfoGeometry.Modular.TomitaCommutantDuality
open InfoGeometry.Modular.ComplexMatrixTomitaDuality

/-- `T5-3`: `hpos` (`star x * x = 0 → x = 0`) is sharp for `partialIsometry_of_mvn_of_positivity`
on the raw intertwiner `v` (witnessed by `DualNumber.eps` with `star := id`), whereas
`Nonempty (PartialIsometryGroupoid.Arrow p q) ↔ MurrayVonNeumannEquivalent (p : A) (q : A)`
holds unconditionally over any `[Ring A] [StarRing A]` via `w := (q : A) * v * (p : A)`. -/
theorem t5_g2_hpos_sharpness_and_arrow_iff_without_hpos
    {A : Type*} [Ring A] [StarRing A]
    (p q : PartialIsometryGroupoid.Projection A) :
    (letI : StarRing (DualNumber ℝ) :=
      { star := id
        star_involutive := fun _ => rfl
        star_mul := fun x y => mul_comm x y
        star_add := fun _ _ => rfl }
    let ε : DualNumber ℝ := DualNumber.eps
    star ε * ε = 0 ∧ ε * star ε = 0 ∧ ε * star ε * ε ≠ ε) ∧
    (Nonempty (PartialIsometryGroupoid.Arrow p q) ↔
      MurrayVonNeumannEquivalent (p : A) (q : A)) := by
  refine ⟨?_, GroupoidLayerSeparation.nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent_unconditional p q⟩
  let _starDual : StarRing (DualNumber ℝ) :=
    { star := id
      star_involutive := fun _ => rfl
      star_mul := fun x y => mul_comm x y
      star_add := fun _ _ => rfl }
  let ε : DualNumber ℝ := DualNumber.eps
  have hsq : ε * ε = 0 := DualNumber.eps_mul_eps
  refine ⟨hsq, hsq, ?_⟩
  intro hpi
  have hzero : ε * star ε * ε = 0 := by
    change ε * ε * ε = 0
    rw [hsq, zero_mul]
  rw [hzero] at hpi
  have hsnd := congrArg TrivSqZeroExt.snd hpi
  simp at hsnd

/-- `T5-4 #1` (`ProjectionLatticeAndDye`): concrete non-abelian `vNProjection_orthomodular_law`
instantiation on `fullVNAH2` with `E00`, `¬ NoTypeI2Summand (M₂(ℂ) × ℂ)` Type `I₂` summand
obstruction, `n ≥ 3` Dye transpose reconstruction, `map_jordanMul`, `ofStarAlgEquiv`, and
self-adjoint uniqueness from projections. -/
theorem t5_p1_nonabelian_orthomodular_and_typeI2_summand :
    (∃ a b : CartanWeylGroupoid.fullVNAH2,
        (a : CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C) * b ≠
          (b : CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C) * a) ∧
      (let pE00 : ProjectionLatticeAndDye.vNProjection CartanWeylGroupoid.fullVNAH2 :=
        ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00, trivial,
          by
            constructor
            · change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00) *
                  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00) =
                Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00
              rw [← map_mul]
              congr 1
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [CartanWeylGroupoid.E00, Matrix.mul_apply, Fin.sum_univ_two]
            · change star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00) =
                Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00
              rw [← map_star]
              congr 1
              ext i j; fin_cases i <;> fin_cases j <;> simp [CartanWeylGroupoid.E00]⟩
      pE00 ⊔ (ProjectionLatticeAndDye.vNProjectionCompl pE00 ⊓ ⊤) = ⊤) ∧
      ¬ ProjectionLatticeAndDye.NoTypeI2Summand (Matrix (Fin 2) (Fin 2) ℂ × ℂ) ∧
      ProjectionLatticeAndDye.NoTypeI2Summand (Matrix (Fin 3) (Fin 3) ℂ) ∧
      ((ProjectionLatticeAndDye.DyeReconstructionPackage.transposeOnMatrixGe3 3
          (by decide)).jordanExtension.toJordanStarHom
          (ProjectionLatticeAndDye.jordanMul ℝ
            (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ))
            (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℂ))) =
        ProjectionLatticeAndDye.jordanMul ℝ
          ((ProjectionLatticeAndDye.DyeReconstructionPackage.transposeOnMatrixGe3 3
            (by decide)).jordanExtension (Matrix.single (0 : Fin 3) (1 : Fin 3) (1 : ℂ)))
          ((ProjectionLatticeAndDye.DyeReconstructionPackage.transposeOnMatrixGe3 3
            (by decide)).jordanExtension (Matrix.single (1 : Fin 3) (2 : Fin 3) (1 : ℂ)))) ∧
      (∀ (Φ Ψ : ProjectionLatticeAndDye.JordanStarHom ℝ
          (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)),
        (∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin 3) (Fin 3) ℝ),
          Φ (p : Matrix (Fin 3) (Fin 3) ℝ) = Ψ (p : Matrix (Fin 3) (Fin 3) ℝ)) →
        (∀ x ∈ selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ),
          x ∈ Submodule.span ℝ {P : Matrix (Fin 3) (Fin 3) ℝ | IsStarProjection P}) →
        ∀ x ∈ selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ), Φ x = Ψ x) ∧
      Nonempty (ProjectionLatticeAndDye.DyeReconstructionPackage
        (Matrix (Fin 3) (Fin 3) ℂ) (Matrix (Fin 3) (Fin 3) ℂ)) := by
  let a01 : CartanWeylGroupoid.fullVNAH2 :=
    ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E01, trivial⟩
  let b10 : CartanWeylGroupoid.fullVNAH2 :=
    ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E10, trivial⟩
  have hnonab : (a01 : CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C) * b10 ≠
      (b10 : CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C) * a01 := by
    intro h
    have hmat := congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm
      (congrArg id h)
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) (by
      simpa [a01, b10, ← map_mul] using hmat)
    simp [CartanWeylGroupoid.E01, CartanWeylGroupoid.E10, Matrix.mul_apply,
      Fin.sum_univ_two] at h00
  let pE00 : ProjectionLatticeAndDye.vNProjection CartanWeylGroupoid.fullVNAH2 :=
    ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00, trivial,
      by
        constructor
        · change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00) *
              (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00) =
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00
          rw [← map_mul]
          congr 1
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [CartanWeylGroupoid.E00, Matrix.mul_apply, Fin.sum_univ_two]
        · change star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00) =
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00
          rw [← map_star]
          congr 1
          ext i j; fin_cases i <;> fin_cases j <;> simp [CartanWeylGroupoid.E00]⟩
  have horth : pE00 ⊔ (ProjectionLatticeAndDye.vNProjectionCompl pE00 ⊓ ⊤) = ⊤ :=
    (ProjectionLatticeAndDye.vNProjection_orthomodular_law CartanWeylGroupoid.fullVNAH2
      (le_top : pE00 ≤ ⊤)).1
  have hnotI2 : ¬ ProjectionLatticeAndDye.NoTypeI2Summand (Matrix (Fin 2) (Fin 2) ℂ × ℂ) := by
    intro hno
    apply hno ((1 : Matrix (Fin 2) (Fin 2) ℂ), (0 : ℂ))
    let e1 : Matrix (Fin 2) (Fin 2) ℂ × ℂ := (Matrix.single 0 0 1, 0)
    let e2 : Matrix (Fin 2) (Fin 2) ℂ × ℂ := (Matrix.single 1 1 1, 0)
    refine ⟨by intro h; have := congrArg Prod.fst h; exact one_ne_zero this,
      ⟨⟨Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by simp),
        Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp) (by simp)⟩,
       fun ⟨x, y⟩ => Prod.ext (by simp) (by simp)⟩,
      e1, e2, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, fun x y => ?_⟩
      · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [e1]) (by simp [e1])
      · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [e1]) (by simp [e1])
      · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [e1, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]) (by simp [e1])
    · refine ⟨⟨?_, ?_⟩, fun x y => ?_⟩
      · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [e2]) (by simp [e2])
      · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [e2]) (by simp [e2])
      · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [e2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]) (by simp [e2])
    · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2]) (by simp [e1, e2])
    · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [e1, e2]) (by simp [e1, e2])
    · refine ⟨(cmat2E10, 0), ?_, ?_⟩
      · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [cmat2E10, e1, Matrix.mul_apply, Fin.sum_univ_two]) (by simp [e1])
      · exact Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [cmat2E10, e2, Matrix.mul_apply, Fin.sum_univ_two]) (by simp [e2])
  have hge3 := ProjectionLatticeAndDye.noTypeI2Summand_matrix_ge_3 3 (by decide)
  exact ⟨⟨a01, b10, hnonab⟩, horth, hnotI2, hge3,
    ProjectionLatticeAndDye.JordanStarHom.map_jordanMul _ _ _,
    fun Φ Ψ heq hspan x hx =>
      ProjectionLatticeAndDye.jordanStarHom_eqOn_selfAdjoint_of_eqOn_projections hspan Φ Ψ heq hx,
    ⟨ProjectionLatticeAndDye.DyeReconstructionPackage.ofStarAlgEquiv hge3 hge3
      (StarAlgEquiv.refl ℝ (Matrix (Fin 3) (Fin 3) ℂ))⟩⟩

/-- `T5-4 #2` (`GroupoidLayerSeparation`): non-fullness of `unitaryActionToPartialIsometry`
on `B(ℓ²(ℕ; ℂ))`, rank-1 vs identity trace obstruction `rankOneProj_zero_not_iso_unit_M2C`, and
unitary vs partial-isometry vs Cartan pair groupoid separation. -/
theorem t5_g2_untested_nonfull_and_rankOne_obstruction :
    ¬ Functor.Full
        (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry
          (B := lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)) ∧
      IsEmpty
        (GroupoidLayerSeparation.rankOneM2CProjection 0 ⟶
          PartialIsometryGroupoid.unitProjection (A := Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ (p q : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)),
        Nonempty (PartialIsometryGroupoid.Arrow p q) ↔
          MurrayVonNeumannEquivalent (p : Matrix (Fin 2) (Fin 2) ℂ) (q : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      Infinite (PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ)) :=
  ⟨GroupoidLayerSeparation.unitaryActionToPartialIsometry_not_full_witness,
    GroupoidLayerSeparation.rankOneProj_zero_not_iso_unit_M2C,
    fun p q => GroupoidLayerSeparation.nonempty_partialIsometryArrow_iff_murrayVonNeumannEquivalent_of_cstar p q,
    GroupoidLayerSeparation.infinite_projection_M2C⟩

/-- `T5-4 #3` (`MeasuredGroupoidCocycle`): general `relShift_measurePreserving` on
`twoPointNonUnimodularRelation`, `feldmanMooreVonNeumannAlgebraOfShifts`, non-principal
`zmod2SingleObjGroupoid_not_principal`, `modularFlip_involutive`, and non-unimodular
`modularUnitary_add`. -/
theorem t5_g3a_relShift_and_modular_nontrivial
    (ξ : MeasuredGroupoidCocycle.L2R MeasuredGroupoidCocycle.twoPointNonUnimodularRelation)
    (s t : ℝ) :
    (letI : Countable MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X :=
      inferInstanceAs (Countable (Fin 2))
    letI : DecidableEq MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X :=
      inferInstanceAs (DecidableEq (Fin 2))
    letI : MeasurableSingletonClass MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X :=
      ⟨fun _ => trivial⟩
    let γ : MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X ≃ᵐ
        MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X :=
      ⟨Equiv.swap (MeasuredGroupoidCocycle.twoPointPt 0) (MeasuredGroupoidCocycle.twoPointPt 1),
        measurable_of_countable _, measurable_of_countable _⟩
    MeasureTheory.MeasurePreserving
      (MeasuredGroupoidCocycle.relShiftMeasurableEquiv
        MeasuredGroupoidCocycle.twoPointNonUnimodularRelation γ (fun _ => trivial))
      MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.νR
      MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.νR) ∧
      (∃ M : VonNeumannAlgebra
          (MeasuredGroupoidCocycle.L2R MeasuredGroupoidCocycle.twoPointNonUnimodularRelation),
        M = MeasuredGroupoidCocycle.feldmanMooreVonNeumannAlgebraOfShifts
          MeasuredGroupoidCocycle.twoPointNonUnimodularRelation) ∧
      ¬ (∀ x : MeasuredGroupoidCocycle.zmod2SingleObjGroupoid.Obj, Subsingleton (x ⟶ x)) ∧
      (@MeasuredGroupoidCocycle.modularFlipSemilinear
        MeasuredGroupoidCocycle.twoPointNonUnimodularRelation
        (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
        MeasuredGroupoidCocycle.twoPointNonUnimodularRNDeriv
        (@MeasuredGroupoidCocycle.modularFlipSemilinear
          MeasuredGroupoidCocycle.twoPointNonUnimodularRelation
          (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
          MeasuredGroupoidCocycle.twoPointNonUnimodularRNDeriv ξ) = ξ) ∧
      MeasuredGroupoidCocycle.twoPointNonUnimodular_classificationPackage.modularUnitary (s + t) ξ =
        MeasuredGroupoidCocycle.twoPointNonUnimodular_classificationPackage.modularUnitary s
          (MeasuredGroupoidCocycle.twoPointNonUnimodular_classificationPackage.modularUnitary t ξ) := by
  have : Countable MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X :=
    inferInstanceAs (Countable (Fin 2))
  let : DecidableEq MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X :=
    inferInstanceAs (DecidableEq (Fin 2))
  have : MeasurableSingletonClass MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X :=
    ⟨fun _ => trivial⟩
  let γ : MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X ≃ᵐ
      MeasuredGroupoidCocycle.twoPointNonUnimodularRelation.X :=
    ⟨Equiv.swap (MeasuredGroupoidCocycle.twoPointPt 0) (MeasuredGroupoidCocycle.twoPointPt 1),
      measurable_of_countable _, measurable_of_countable _⟩
  refine ⟨MeasuredGroupoidCocycle.relShift_measurePreserving
      MeasuredGroupoidCocycle.twoPointNonUnimodularRelation γ (fun _ => trivial),
    ⟨_, rfl⟩,
    MeasuredGroupoidCocycle.zmod2SingleObjGroupoid_not_principal,
    @MeasuredGroupoidCocycle.modularFlip_involutive
      MeasuredGroupoidCocycle.twoPointNonUnimodularRelation
      (inferInstanceAs (Countable (Fin 2))) ⟨fun _ => trivial⟩
      MeasuredGroupoidCocycle.twoPointNonUnimodularRNDeriv ξ,
    MeasuredGroupoidCocycle.twoPointNonUnimodular_classificationPackage.modularUnitary_add s t ξ⟩

/-- `T5-4 #4` (`CartanWeylGroupoid`): WOT sequential normality (`normal_wot_seq`),
non-unital Cartan conditional expectation (`diagNonUnitalCartanPairM2`), non-diagonal
`NormalizerInverseSemigroup` partial-isometry flip element, `u345_not_normalizer_diag`,
`v345_arrow_not_pin_diag`, and `singular_masa_not_regular`. -/
theorem t5_g3b_wot_normality_nonunital_pin_and_singular_masa
    (xSeq : ℕ → CartanWeylGroupoid.fullVNAH2.toStarSubalgebra)
    (uLim : CartanWeylGroupoid.fullVNAH2.toStarSubalgebra)
    (hWOT : ∀ ξ η : CartanWeylGroupoid.H2C,
      Filter.Tendsto (fun i => ⟪ξ, (xSeq i : CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C) η⟫_ℂ)
        Filter.atTop (nhds ⟪ξ, (uLim : CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C) η⟫_ℂ))
    (aNU : CartanWeylGroupoid.diagNonUnitalCartanPairM2.A)
    (xNU : CartanWeylGroupoid.M2C) :
    (∀ ξ η : CartanWeylGroupoid.H2C,
      Filter.Tendsto
        (fun i => ⟪ξ, (CartanWeylGroupoid.diagWStarCondExpM2.toLinearMap (xSeq i) :
          CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C) η⟫_ℂ)
        Filter.atTop
        (nhds ⟪ξ, (CartanWeylGroupoid.diagWStarCondExpM2.toLinearMap uLim :
          CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C) η⟫_ℂ)) ∧
      (CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp (aNU : CartanWeylGroupoid.M2C) = aNU ∧
       CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp ((aNU : CartanWeylGroupoid.M2C) * xNU) =
         aNU * CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp xNU ∧
       CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp (xNU * (aNU : CartanWeylGroupoid.M2C)) =
         CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp xNU * aNU ∧
       (CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp (star xNU * xNU) = 0 → xNU = 0)) ∧
      (∃ v : CartanWeylGroupoid.NormalizerInverseSemigroup CartanWeylGroupoid.M2C
          CartanWeylGroupoid.diagCStarCartanPairM2.A CartanWeylGroupoid.diagCStarCartanPairM2.abelian,
        v.val ∉ CartanWeylGroupoid.diagCStarCartanPairM2.A ∧ v * star v * v = v) ∧
      ¬ CartanWeylGroupoid.IsNormalizer CartanWeylGroupoid.diagSubalgebra CartanWeylGroupoid.u345 ∧
      ¬ CartanWeylGroupoid.IsPartialIsometryNormalizer
          CartanWeylGroupoid.diagSubalgebra CartanWeylGroupoid.v345 ∧
      (∀ {B : Type} [CStarAlgebra B] (A : StarSubalgebra ℂ B),
        IsClosed (A : Set B) → (∃ y : B, y ∉ A) →
        (∀ n : B, CartanWeylGroupoid.IsNormalizer A n → n ∈ A) →
        ¬ Dense (Submodule.span ℂ {n : B | CartanWeylGroupoid.IsNormalizer A n} : Set B)) := by
  have hflip_pin : CartanWeylGroupoid.IsPartialIsometryNormalizer
      CartanWeylGroupoid.diagCStarCartanPairM2.A CartanWeylGroupoid.E01 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [CartanWeylGroupoid.E01, Matrix.mul_apply, Matrix.star_apply,
          Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · exact ⟨by norm_num [CartanWeylGroupoid.E01, Matrix.mul_apply, Matrix.star_apply,
          Fin.sum_univ_two, Matrix.vecMul, dotProduct],
        by norm_num [CartanWeylGroupoid.E01, Matrix.mul_apply, Matrix.star_apply,
          Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · exact ⟨by norm_num [CartanWeylGroupoid.E01, Matrix.mul_apply, Matrix.star_apply,
          Fin.sum_univ_two, Matrix.vecMul, dotProduct],
        by norm_num [CartanWeylGroupoid.E01, Matrix.mul_apply, Matrix.star_apply,
          Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · refine ⟨fun a ⟨ha01, ha10⟩ => ⟨?_, ?_⟩, fun a ⟨ha01, ha10⟩ => ⟨?_, ?_⟩⟩ <;>
        norm_num [CartanWeylGroupoid.E01, Matrix.mul_apply, Matrix.star_apply,
          Fin.sum_univ_two, Matrix.vecMul, dotProduct, ha01, ha10]
  let vFlip : CartanWeylGroupoid.NormalizerInverseSemigroup CartanWeylGroupoid.M2C
      CartanWeylGroupoid.diagCStarCartanPairM2.A CartanWeylGroupoid.diagCStarCartanPairM2.abelian :=
    ⟨CartanWeylGroupoid.E01, hflip_pin⟩
  have hnotdiag : vFlip.val ∉ CartanWeylGroupoid.diagCStarCartanPairM2.A := by
    rintro ⟨h01, _⟩
    norm_num [vFlip, CartanWeylGroupoid.NormalizerInverseSemigroup.val, CartanWeylGroupoid.E01] at h01
  exact ⟨CartanWeylGroupoid.diagWStarCondExpM2.normal_wot_seq xSeq uLim hWOT,
    ⟨CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp_subalgebra aNU,
     CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp_bimodule_left aNU xNU,
     CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp_bimodule_right xNU aNU,
     CartanWeylGroupoid.diagNonUnitalCartanPairM2.condExp_faithful xNU⟩,
    ⟨vFlip, hnotdiag, CartanWeylGroupoid.NormalizerInverseSemigroup.mul_star_mul vFlip⟩,
    CartanWeylGroupoid.u345_not_normalizer_diag.2.2,
    CartanWeylGroupoid.v345_arrow_not_pin_diag.2,
    fun A hCl hPr hSg => CartanWeylGroupoid.singular_masa_not_regular A hCl hPr hSg⟩

/-- `T5-4 #5` (`GNSColimitRepresentation`): exercises `denseCoconeAlgebraicExtension_stage`,
`gnsHilbertColimitEquivCoconeGNS_unique`, `gnsHilbertColimitEquivCoconeGNS_intertwines_rep`,
`colimitGNS_equiv_preGNS`, `colimitGNS_equiv_separationQuotient`, and
`filteredStageGNSIsometry_eq_stageGNSIsometry`. -/
theorem t5_e1_dense_cocone_extension_and_uniqueness {I : Type}
    [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
    (Stage : I → Type) [∀ i, CStarAlgebra (Stage i)]
    [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
    (sys : ContinuousStarInductiveSystem Stage)
    {Ainf : Type} [CStarAlgebra Ainf] [PartialOrder Ainf] [StarOrderedRing Ainf]
    (cocone : ContinuousStarInductiveSystem.StarInductiveCocone (Ainf := Ainf) Stage sys)
    (Ω : State Ainf)
    (hdenseGNS : GNSColimitRepresentation.DenseCoconeGNSData Stage sys cocone Ω)
    (hdenseAlg : GNSColimitRepresentation.DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i))
    {i j : I} (hij : i ≤ j) (a : Stage i)
    (ξ : FilteredGNSHilbertColimit.GNSHilbertColimit Stage sys
      (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω))
    (U : FilteredGNSHilbertColimit.GNSHilbertColimit Stage sys
        (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω) ≃ₗᵢ[ℂ] Ω.functional.GNS)
    (hU : ∀ k x,
      U (FilteredGNSHilbertColimit.gnsStageToHilbertColimit Stage sys
          (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω) k x) =
        FilteredGNSColimit.stageTargetGNSMap Stage sys cocone Ω k x) :
    GNSColimitRepresentation.denseCoconeAlgebraicExtension Stage sys
        (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω)
        cocone hdenseAlg hinj (cocone.ι i a) =
      FilteredGNSGlobalStageRepresentation.globalStageRepresentationStarAlgHom Stage sys
        (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω) i a ∧
      U = GNSColimitRepresentation.gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdenseGNS ∧
      GNSColimitRepresentation.gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdenseGNS
          (FilteredGNSGlobalStageRepresentation.globalStageRepresentationStarAlgHom Stage sys
            (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω) i a ξ) =
        Ω.functional.gnsStarAlgHom (cocone.ι i a)
          (GNSColimitRepresentation.gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω
            hdenseGNS ξ) ∧
      Nonempty (InfoGeometry.Modular.ColimitGNS.GNSCarrier
          (GNSColimitRepresentation.stateToColimitGNSState Ω) ≃ₗ[ℂ]
        LinearMap.range (PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional)) ∧
      Nonempty (InfoGeometry.Modular.ColimitGNS.GNSCarrier
          (GNSColimitRepresentation.stateToColimitGNSState Ω) ≃ₗ[ℂ]
        SeparationQuotient Ω.functional.PreGNS) ∧
      GNSColimitRepresentation.filteredStageGNSIsometry Stage sys
          (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω) hij =
        GNSColimitRepresentation.stageGNSIsometry (sys.map hij)
          ((FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω).state i)
          ((FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω).state j)
          (fun x => (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω).eval_transition
            Stage sys hij x) := by
  let := GNSColimitRepresentation.colimitGNSSeminormedAddCommGroup Ω
  exact ⟨GNSColimitRepresentation.denseCoconeAlgebraicExtension_stage Stage sys
      (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω)
      cocone hdenseAlg hinj i a,
    GNSColimitRepresentation.gnsHilbertColimitEquivCoconeGNS_unique Stage sys cocone Ω hdenseGNS U hU,
    GNSColimitRepresentation.gnsHilbertColimitEquivCoconeGNS_intertwines_rep Stage sys cocone Ω
      hdenseGNS i a ξ,
    ⟨GNSColimitRepresentation.colimitGNS_equiv_preGNS Ω⟩,
    ⟨(GNSColimitRepresentation.colimitGNS_equiv_separationQuotient Ω).toLinearEquiv⟩,
    GNSColimitRepresentation.filteredStageGNSIsometry_eq_stageGNSIsometry Stage sys
      (FilteredGNSColimit.restrictedStateFamily Stage sys cocone Ω) hij⟩

/-- `T5-4 #6` (`Z2GradedKoszulTensor`): exercises `gradedTensorCommStarAlgEquiv`,
`gradedTensorAssocStarAlgEquiv`, `cl11KoszulBimodule_left_right_comm`,
`cl11_graded_bimodule_supercommute`, `towerEquivClsplit`, `cl11_ungraded_tensor_commutes`, and
`naiveStar_not_antiMul_cl11`. -/
theorem t5_e2_koszul_assoc_comm_tower_and_naiveStar_failure
    {A : Type} [Ring A] [Algebra ℝ A]
    (𝒜 : ZMod 2 → Submodule ℝ A) [GradedAlgebra 𝒜]
    (z : CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] 𝒜)
    (a : Aᵐᵒᵖ) (v : Fin 2 → A)
    {i j : ZMod 2} (x : CliffordAlgebra.evenOdd q11 i) (y : 𝒜 j) :
    (letI : StarModule ℝ (CliffordAlgebra q11) := ⟨fun r c => by simp⟩
    let eComm := Z2GradedKoszulTensor.gradedTensorCommStarAlgEquiv
        (CliffordAlgebra.evenOdd q11) (CliffordAlgebra.evenOdd q11)
        Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra
        Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra;
      eComm 1 = 1) ∧
      (letI : StarModule ℝ (CliffordAlgebra q11) := ⟨fun r c => by simp⟩
      let eAssoc := Z2GradedKoszulTensor.gradedTensorAssocStarAlgEquiv
          (CliffordAlgebra.evenOdd q11) (CliffordAlgebra.evenOdd q11)
          (CliffordAlgebra.evenOdd q11)
          Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra
          Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra
          Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra;
        eAssoc 1 = 1) ∧
      Z2GradedKoszulTensor.cl11KoszulLeftAct 𝒜 z (Z2GradedKoszulTensor.cl11KoszulRightAct A a v) =
        Z2GradedKoszulTensor.cl11KoszulRightAct A a (Z2GradedKoszulTensor.cl11KoszulLeftAct 𝒜 z v) ∧
      (head (A := A) x).mulVec ((tail (Z2GradedKoszulTensor.parityAut 𝒜) y).mulVec v) =
        (-1 : ℤˣ) ^ (j * i) •
          ((tail (Z2GradedKoszulTensor.parityAut 𝒜) y).mulVec ((head (A := A) x).mulVec v)) ∧
      Nonempty (InfoGeometry.CliffordTower.Clsplit 2 ≃ₐ[ℝ]
        (Z2GradedKoszulTensor.Cl11KoszulTower 2).Carrier) ∧
      ((Z2GradedKoszulTensor.cl11B ⊗ₜ[ℝ] (1 : CliffordAlgebra q11)) *
          ((1 : CliffordAlgebra q11) ⊗ₜ[ℝ] Z2GradedKoszulTensor.cl11BDag) =
        ((1 : CliffordAlgebra q11) ⊗ₜ[ℝ] Z2GradedKoszulTensor.cl11BDag) *
          (Z2GradedKoszulTensor.cl11B ⊗ₜ[ℝ] (1 : CliffordAlgebra q11))) ∧
      ¬ (∀ u w : CliffordAlgebra.evenOdd q11 ᵍ⊗[ℝ] CliffordAlgebra.evenOdd q11,
          letI : StarModule ℝ (CliffordAlgebra q11) := ⟨fun r c => by simp⟩
          Z2GradedKoszulTensor.naiveStar (CliffordAlgebra.evenOdd q11)
            (CliffordAlgebra.evenOdd q11) (u * w) =
          Z2GradedKoszulTensor.naiveStar (CliffordAlgebra.evenOdd q11)
            (CliffordAlgebra.evenOdd q11) w *
          Z2GradedKoszulTensor.naiveStar (CliffordAlgebra.evenOdd q11)
            (CliffordAlgebra.evenOdd q11) u) := by
  let _sm : StarModule ℝ (CliffordAlgebra q11) := ⟨fun r c => by simp⟩
  exact ⟨map_one (Z2GradedKoszulTensor.gradedTensorCommStarAlgEquiv
      (CliffordAlgebra.evenOdd q11) (CliffordAlgebra.evenOdd q11)
      Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra
      Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra),
    map_one (Z2GradedKoszulTensor.gradedTensorAssocStarAlgEquiv
      (CliffordAlgebra.evenOdd q11) (CliffordAlgebra.evenOdd q11)
      (CliffordAlgebra.evenOdd q11)
      Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra
      Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra
      Z2GradedKoszulTensor.cl11_isZ2GradedStarAlgebra),
    Z2GradedKoszulTensor.cl11KoszulBimodule_left_right_comm 𝒜 z a v,
    Z2GradedKoszulTensor.cl11_graded_bimodule_supercommute 𝒜 x y v,
    ⟨Z2GradedKoszulTensor.towerEquivClsplit 2⟩,
    Z2GradedKoszulTensor.cl11_ungraded_tensor_commutes,
    Z2GradedKoszulTensor.naiveStar_not_antiMul_cl11⟩

private def mat2HSMulMap :
    (BimoduleCorrespondence.MatrixHS 2 ⊗[ℂ] BimoduleCorrespondence.MatrixHS 2) →ₗ[ℂ]
      BimoduleCorrespondence.MatrixHS 2 :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ
      (fun X Y : BimoduleCorrespondence.MatrixHS 2 =>
        BimoduleCorrespondence.hsOfMat
          (BimoduleCorrespondence.matOfHS X * BimoduleCorrespondence.matOfHS Y))
      (fun X₁ X₂ Y => by
        refine PiLp.ext fun p => ?_
        change ((BimoduleCorrespondence.matOfHS X₁ + BimoduleCorrespondence.matOfHS X₂) *
          BimoduleCorrespondence.matOfHS Y) p.1 p.2 = _
        rw [Matrix.add_mul]; rfl)
      (fun c X Y => by
        refine PiLp.ext fun p => ?_
        change ((c • BimoduleCorrespondence.matOfHS X) *
          BimoduleCorrespondence.matOfHS Y) p.1 p.2 = _
        rw [Matrix.smul_mul]; rfl)
      (fun X Y₁ Y₂ => by
        refine PiLp.ext fun p => ?_
        change (BimoduleCorrespondence.matOfHS X *
          (BimoduleCorrespondence.matOfHS Y₁ + BimoduleCorrespondence.matOfHS Y₂)) p.1 p.2 = _
        rw [Matrix.mul_add]; rfl)
      (fun c X Y => by
        refine PiLp.ext fun p => ?_
        change (BimoduleCorrespondence.matOfHS X *
          (c • BimoduleCorrespondence.matOfHS Y)) p.1 p.2 = _
        rw [Matrix.mul_smul]; rfl))

private lemma mat2HSMulMap_tmul (x y : BimoduleCorrespondence.MatrixHS 2) :
    mat2HSMulMap (x ⊗ₜ[ℂ] y) =
      BimoduleCorrespondence.hsOfMat
        (BimoduleCorrespondence.matOfHS x * BimoduleCorrespondence.matOfHS y) := rfl

private lemma mat2_standardForm_rAct_eq
    (b : (BimoduleCorrespondence.matLeftVNa 2).toStarSubalgebra)
    (B : Matrix (Fin 2) (Fin 2) ℂ) (hb : (b : BimoduleCorrespondence.MatrixHS 2 →L[ℂ]
      BimoduleCorrespondence.MatrixHS 2) = BimoduleCorrespondence.matLeftCLM 2 B)
    (y : BimoduleCorrespondence.MatrixHS 2) :
    (BimoduleCorrespondence.standardForm_identityCorrespondence
        (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).rAct y b =
      BimoduleCorrespondence.matRightCLM 2 B y := by
  have hb_eq : b = ⟨BimoduleCorrespondence.matLeftCLM 2 B, B, rfl⟩ := Subtype.ext hb
  rw [hb_eq]
  change BimoduleCorrespondence.AntiUnitaryInvolution.AdJCLM (BimoduleCorrespondence.matHSJ 2)
      (star (BimoduleCorrespondence.matLeftCLM 2 B)) y =
    BimoduleCorrespondence.matRightCLM 2 B y
  rw [BimoduleCorrespondence.matLeftCLM_star]
  suffices h : BimoduleCorrespondence.matOfHS
      (BimoduleCorrespondence.matHSJ 2
        (BimoduleCorrespondence.matLeftCLM 2 B.conjTranspose
          (BimoduleCorrespondence.matHSJ 2 y))) =
    BimoduleCorrespondence.matOfHS (BimoduleCorrespondence.matRightCLM 2 B y) by
    have h' := congrArg BimoduleCorrespondence.hsOfMat h
    simpa [BimoduleCorrespondence.hsOfMat_matOfHS] using h'
  have hbr := BimoduleCorrespondence.complexMatrixHaagerupStandardForm_bridge 2 B.conjTranspose
    (BimoduleCorrespondence.matHSJ 2 y)
  have hbr0 := BimoduleCorrespondence.complexMatrixHaagerupStandardForm_bridge 2 B y
  rw [(BimoduleCorrespondence.complexMatrixHaagerupStandardForm_bridge 2 B
        (BimoduleCorrespondence.matLeftCLM 2 B.conjTranspose
          (BimoduleCorrespondence.matHSJ 2 y))).1,
    hbr.2.1, hbr0.1, hbr0.2.2]
  have hadj := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ =>
      T (BimoduleCorrespondence.matOfHS y))
    (AdJ_leftMul_eq_rightMul_conjTranspose 2 B.conjTranspose)
  rw [Matrix.conjTranspose_conjTranspose] at hadj
  exact hadj

/-- `T5-4 #7` (`BimoduleCorrespondence`): concrete instantiation of `connesFusion_leftUnitor` and
`connesFusion_rightUnitor` on `complexMatrixConnesFusionPackage 2` via
`complexMatrixConnesFusionPackage_sesq_eq`, parametric `connesFusion_assoc`,
`invertible_correspondence_implies_commutant_iso (matrixMoritaCorrespondence 2)`,
`vna_invertible_correspondence_commutant_iso`, and `HaagerupStandardForm.toTomitaDualityData`
on non-scalar `complexMatrixHaagerupStandardForm 2` (`matLeftVNa 2`). -/
theorem t5_e3a_e3b_connesFusion_unitor_morita_commutant_and_tomita_mat2
    {A B C D : Type}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    [Ring C] [Algebra ℂ C] [StarRing C]
    [Ring D] [Algebra ℂ D] [StarRing D]
    {C₁ : BimoduleCorrespondence.HilbertCorrespondence A B}
    {C₂ : BimoduleCorrespondence.HilbertCorrespondence B C}
    {C₃ : BimoduleCorrespondence.HilbertCorrespondence C D}
    (P₁₂ : BimoduleCorrespondence.ConnesFusionPackage C₁ C₂)
    (P₁₂_₃ : BimoduleCorrespondence.ConnesFusionPackage
      (BimoduleCorrespondence.connesFusion P₁₂) C₃)
    (P₂₃ : BimoduleCorrespondence.ConnesFusionPackage C₂ C₃)
    (P₁_₂₃ : BimoduleCorrespondence.ConnesFusionPackage C₁
      (BimoduleCorrespondence.connesFusion P₂₃))
    (hinner : ∀ (x₁ x₂ : C₁.H) (y₁ y₂ : C₂.H) (z₁ z₂ : C₃.H),
      ⟪BimoduleCorrespondence.connesTensor P₁₂_₃
          (BimoduleCorrespondence.connesTensor P₁₂ x₁ y₁) z₁,
        BimoduleCorrespondence.connesTensor P₁₂_₃
          (BimoduleCorrespondence.connesTensor P₁₂ x₂ y₂) z₂⟫_ℂ =
      ⟪BimoduleCorrespondence.connesTensor P₁_₂₃ x₁
          (BimoduleCorrespondence.connesTensor P₂₃ y₁ z₁),
        BimoduleCorrespondence.connesTensor P₁_₂₃ x₂
          (BimoduleCorrespondence.connesTensor P₂₃ y₂ z₂)⟫_ℂ)
    (hcontL : ∀ z : C₃.H, Continuous (fun u => BimoduleCorrespondence.connesTensor P₁₂_₃ u z))
    (hcontR : ∀ x : C₁.H, Continuous (fun v => BimoduleCorrespondence.connesTensor P₁_₂₃ x v))
    {H₁ H₂ : Type}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (V : BimoduleCorrespondence.VNaCorrespondence M N)
    (E : BimoduleCorrespondence.CorrespondenceMoritaEquivalence M.toStarSubalgebra N.toStarSubalgebra)
    (hE : E.forward = V.toHilbertCorrespondence.toStarAlgCorrespondence) :
    Nonempty (BimoduleCorrespondence.HilbertCorrespondenceUnitary
        (BimoduleCorrespondence.connesFusion
          (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2))
        (BimoduleCorrespondence.standardForm_identityCorrespondence
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2))) ∧
      Nonempty (BimoduleCorrespondence.HilbertCorrespondenceUnitary
        (BimoduleCorrespondence.connesFusion
          (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2))
        (BimoduleCorrespondence.standardForm_identityCorrespondence
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2))) ∧
      Nonempty (BimoduleCorrespondence.HilbertCorrespondenceUnitary
        (BimoduleCorrespondence.connesFusion P₁₂_₃)
        (BimoduleCorrespondence.connesFusion P₁_₂₃)) ∧
      Nonempty (ℂᵐᵒᵖ ≃ₐ[ℂ]
        BimoduleCorrespondence.LeftEnd
          (BimoduleCorrespondence.matrixMoritaCorrespondence 2).forward) ∧
      Nonempty (N.toStarSubalgebraᵐᵒᵖ ≃⋆ₐ[ℂ]
        ↥(BimoduleCorrespondence.HilbertLeftCommutant V.toHilbertCorrespondence)) ∧
      Nonempty (TomitaDualityData
        (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2).J.toAntiLinear
        (BimoduleCorrespondence.vnaOpSet (BimoduleCorrespondence.matLeftVNa 2))) := by
  have hdense : DenseRange mat2HSMulMap := by
    refine Function.Surjective.denseRange fun z => ?_
    refine ⟨BimoduleCorrespondence.hsOfMat (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] z, ?_⟩
    rw [mat2HSMulMap_tmul, BimoduleCorrespondence.matOfHS_hsOfMat, Matrix.one_mul,
      BimoduleCorrespondence.hsOfMat_matOfHS]
  have hlact : ∀ (a : (BimoduleCorrespondence.matLeftVNa 2).toStarSubalgebra)
      (u : BimoduleCorrespondence.MatrixHS 2 ⊗[ℂ] BimoduleCorrespondence.MatrixHS 2),
      mat2HSMulMap (TensorProduct.map
        ((BimoduleCorrespondence.standardForm_identityCorrespondence
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).leftRep a).toLinearMap
        LinearMap.id u) =
      (BimoduleCorrespondence.standardForm_identityCorrespondence
        (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).lAct a (mat2HSMulMap u) := by
    intro a u
    let L₁ : (BimoduleCorrespondence.MatrixHS 2 ⊗[ℂ] BimoduleCorrespondence.MatrixHS 2) →ₗ[ℂ]
        BimoduleCorrespondence.MatrixHS 2 :=
      mat2HSMulMap.comp (TensorProduct.map
        ((BimoduleCorrespondence.standardForm_identityCorrespondence
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).leftRep a).toLinearMap
        LinearMap.id)
    let L₂ : (BimoduleCorrespondence.MatrixHS 2 ⊗[ℂ] BimoduleCorrespondence.MatrixHS 2) →ₗ[ℂ]
        BimoduleCorrespondence.MatrixHS 2 :=
      ((BimoduleCorrespondence.standardForm_identityCorrespondence
        (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).leftRep a).toLinearMap.comp
        mat2HSMulMap
    have hL : L₁ = L₂ := TensorProduct.ext' fun x y => by
      obtain ⟨A, hA⟩ := a.2
      change mat2HSMulMap (((a : BimoduleCorrespondence.MatrixHS 2 →L[ℂ]
          BimoduleCorrespondence.MatrixHS 2) x) ⊗ₜ[ℂ] y) =
        (a : BimoduleCorrespondence.MatrixHS 2 →L[ℂ] BimoduleCorrespondence.MatrixHS 2)
          (mat2HSMulMap (x ⊗ₜ[ℂ] y))
      rw [← hA, mat2HSMulMap_tmul, mat2HSMulMap_tmul,
        BimoduleCorrespondence.matLeftCLM_apply, BimoduleCorrespondence.matLeftCLM_apply,
        BimoduleCorrespondence.matOfHS_hsOfMat, BimoduleCorrespondence.matOfHS_hsOfMat,
        Matrix.mul_assoc]
    exact LinearMap.congr_fun hL u
  have hract : ∀ (b : (BimoduleCorrespondence.matLeftVNa 2).toStarSubalgebra)
      (u : BimoduleCorrespondence.MatrixHS 2 ⊗[ℂ] BimoduleCorrespondence.MatrixHS 2),
      mat2HSMulMap (TensorProduct.map LinearMap.id
        ((BimoduleCorrespondence.standardForm_identityCorrespondence
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).rightRep
          (MulOpposite.op b)).toLinearMap u) =
      (BimoduleCorrespondence.standardForm_identityCorrespondence
        (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).rAct (mat2HSMulMap u) b := by
    intro b u
    let R₁ : (BimoduleCorrespondence.MatrixHS 2 ⊗[ℂ] BimoduleCorrespondence.MatrixHS 2) →ₗ[ℂ]
        BimoduleCorrespondence.MatrixHS 2 :=
      mat2HSMulMap.comp (TensorProduct.map LinearMap.id
        ((BimoduleCorrespondence.standardForm_identityCorrespondence
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).rightRep
          (MulOpposite.op b)).toLinearMap)
    let R₂ : (BimoduleCorrespondence.MatrixHS 2 ⊗[ℂ] BimoduleCorrespondence.MatrixHS 2) →ₗ[ℂ]
        BimoduleCorrespondence.MatrixHS 2 :=
      ((BimoduleCorrespondence.standardForm_identityCorrespondence
        (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).rightRep
        (MulOpposite.op b)).toLinearMap.comp mat2HSMulMap
    have hR : R₁ = R₂ := TensorProduct.ext' fun x y => by
      obtain ⟨B, hB⟩ := b.2
      have hr1 := mat2_standardForm_rAct_eq b B hB.symm y
      have hr2 := mat2_standardForm_rAct_eq b B hB.symm (mat2HSMulMap (x ⊗ₜ[ℂ] y))
      change mat2HSMulMap (x ⊗ₜ[ℂ]
          (BimoduleCorrespondence.standardForm_identityCorrespondence
            (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).rAct y b) =
        (BimoduleCorrespondence.standardForm_identityCorrespondence
          (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2)).rAct
          (mat2HSMulMap (x ⊗ₜ[ℂ] y)) b
      rw [hr1, hr2, mat2HSMulMap_tmul, mat2HSMulMap_tmul,
        BimoduleCorrespondence.matRightCLM_apply, BimoduleCorrespondence.matRightCLM_apply,
        BimoduleCorrespondence.matOfHS_hsOfMat, BimoduleCorrespondence.matOfHS_hsOfMat,
        Matrix.mul_assoc]
    exact LinearMap.congr_fun hR u
  have hleftU := BimoduleCorrespondence.connesFusion_leftUnitor
    (BimoduleCorrespondence.standardForm_identityCorrespondence
      (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2))
    (BimoduleCorrespondence.standardForm_identityCorrespondence
      (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2))
    (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2)
    mat2HSMulMap
    (fun u v => (BimoduleCorrespondence.complexMatrixConnesFusionPackage_sesq_eq 2
      mat2HSMulMap mat2HSMulMap_tmul u v).symm)
    hdense hlact hract
  have hrightU := BimoduleCorrespondence.connesFusion_rightUnitor
    (BimoduleCorrespondence.standardForm_identityCorrespondence
      (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2))
    (BimoduleCorrespondence.standardForm_identityCorrespondence
      (BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2))
    (BimoduleCorrespondence.complexMatrixConnesFusionPackage 2)
    mat2HSMulMap
    (fun u v => (BimoduleCorrespondence.complexMatrixConnesFusionPackage_sesq_eq 2
      mat2HSMulMap mat2HSMulMap_tmul u v).symm)
    hdense hlact hract
  have hbounded : ∀ f ∈ commutant (BimoduleCorrespondence.vnaOpSet
      (BimoduleCorrespondence.matLeftVNa 2)),
      ∃ T : BimoduleCorrespondence.MatrixHS 2 →L[ℂ] BimoduleCorrespondence.MatrixHS 2,
        (T : BimoduleCorrespondence.MatrixHS 2 → BimoduleCorrespondence.MatrixHS 2) = f := by
    intro f hf
    let idMat : BimoduleCorrespondence.MatrixHS 2 :=
      BimoduleCorrespondence.hsOfMat (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let M : Matrix (Fin 2) (Fin 2) ℂ := BimoduleCorrespondence.matOfHS (f idMat)
    refine ⟨BimoduleCorrespondence.matRightCLM 2 M, funext fun x => ?_⟩
    have hcomm := hf (BimoduleCorrespondence.matLeftCLM 2 (BimoduleCorrespondence.matOfHS x) :
        BimoduleCorrespondence.MatrixHS 2 → BimoduleCorrespondence.MatrixHS 2)
      ⟨BimoduleCorrespondence.matLeftCLM 2 (BimoduleCorrespondence.matOfHS x), ⟨_, rfl⟩, rfl⟩ idMat
    have hid : (BimoduleCorrespondence.matLeftCLM 2 (BimoduleCorrespondence.matOfHS x)) idMat = x := by
      rw [BimoduleCorrespondence.matLeftCLM_apply]
      simp [idMat, BimoduleCorrespondence.matOfHS_hsOfMat, BimoduleCorrespondence.hsOfMat_matOfHS]
    have hRHS : (BimoduleCorrespondence.matLeftCLM 2 (BimoduleCorrespondence.matOfHS x)) (f idMat) =
        BimoduleCorrespondence.matRightCLM 2 M x := by
      rw [BimoduleCorrespondence.matLeftCLM_apply, BimoduleCorrespondence.matRightCLM_apply]
    rw [hid, hRHS] at hcomm
    exact hcomm.symm
  exact ⟨⟨hleftU⟩,
    ⟨hrightU⟩,
    ⟨BimoduleCorrespondence.connesFusion_assoc P₁₂ P₁₂_₃ P₂₃ P₁_₂₃ hinner hcontL hcontR⟩,
    ⟨BimoduleCorrespondence.invertible_correspondence_implies_commutant_iso
      (BimoduleCorrespondence.matrixMoritaCorrespondence 2)⟩,
    ⟨BimoduleCorrespondence.vna_invertible_correspondence_commutant_iso V E hE⟩,
    ⟨(BimoduleCorrespondence.complexMatrixHaagerupStandardForm 2).toTomitaDualityData hbounded⟩⟩

/-- `T5-4` Adversarial Boundary #9: proves that the `hbounded` raw-function commutant
hypothesis in `HaagerupStandardForm.toTomitaDualityData` is non-vacuous and genuinely fails
for the non-cyclic scalar algebra `fullVNAH2.commutant` (`ℂ • 1`) on `ℂ²` (`EuclideanSpace ℂ (Fin 2)`),
where a homogeneous nonlinear map commutes with every scalar yet is not linear. -/
theorem t5_e3b_toTomitaDualityData_noncyclic_counterexample :
    ¬ ∀ f ∈ commutant (BimoduleCorrespondence.vnaOpSet CartanWeylGroupoid.fullVNAH2.commutant),
      ∃ T : CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C,
        (T : CartanWeylGroupoid.H2C → CartanWeylGroupoid.H2C) = f := by
  intro hall
  let e0 : CartanWeylGroupoid.H2C := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e1 : CartanWeylGroupoid.H2C := EuclideanSpace.basisFun (Fin 2) ℂ 1
  let f : CartanWeylGroupoid.H2C → CartanWeylGroupoid.H2C := fun x =>
    if x 1 = 0 then 0 else (x 0) • e0
  have he0_0 : e0 0 = 1 := by simp [e0]
  have he0_1 : e0 1 = 0 := by simp [e0]
  have he1_0 : e1 0 = 0 := by simp [e1]
  have he1_1 : e1 1 = 1 := by simp [e1]
  have hscalar : ∀ T ∈ CartanWeylGroupoid.fullVNAH2.commutant,
      ∃ c : ℂ, ∀ x : CartanWeylGroupoid.H2C, T x = c • x := by
    intro T hT
    rw [VonNeumannAlgebra.mem_commutant_iff] at hT
    let c : ℂ := (T e0) 0
    refine ⟨c, fun x => ?_⟩
    have hcomm00 : T (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00 e0) =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00 (T e0) :=
      congrArg (fun S : CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C => S e0)
        (hT _ trivial).symm
    have hcomm10 : T (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E10 e0) =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E10 (T e0) :=
      congrArg (fun S : CartanWeylGroupoid.H2C →L[ℂ] CartanWeylGroupoid.H2C => S e0)
        (hT _ trivial).symm
    have hE00_e0 : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E00 e0 = e0 := by
      ext i
      rw [Matrix.ofLp_toEuclideanCLM]
      fin_cases i <;> simp [e0, CartanWeylGroupoid.E00]
    have hE10_e0 : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) CartanWeylGroupoid.E10 e0 = e1 := by
      ext i
      rw [Matrix.ofLp_toEuclideanCLM]
      fin_cases i <;> simp [e0, e1, CartanWeylGroupoid.E10]
    have hTe0_1 : (T e0) 1 = 0 := by
      have h1 := congrArg (fun z : CartanWeylGroupoid.H2C => z 1) hcomm00
      rw [hE00_e0, Matrix.ofLp_toEuclideanCLM] at h1
      simpa [CartanWeylGroupoid.E00, Matrix.mulVec, dotProduct] using h1
    have hTe0 : T e0 = c • e0 := by
      ext i; fin_cases i
      · simp [c, he0_0]
      · simp [hTe0_1, he0_1]
    have hTe1 : T e1 = c • e1 := by
      rw [← hE10_e0, hcomm10, hTe0, map_smul, hE10_e0]
    have hx_decomp : x = x 0 • e0 + x 1 • e1 := by
      ext i; fin_cases i <;> simp [he0_0, he0_1, he1_0, he1_1]
    rw [hx_decomp, map_add, map_smul, map_smul, hTe0, hTe1, smul_add, smul_comm c (x 0) e0,
      smul_comm c (x 1) e1]
  have hf_comm : f ∈ commutant
      (BimoduleCorrespondence.vnaOpSet CartanWeylGroupoid.fullVNAH2.commutant) := by
    rintro _ ⟨T, hT, rfl⟩ x
    obtain ⟨c, hc⟩ := hscalar T hT
    rw [hc (f x), hc x]
    by_cases hc0 : c = 0
    · subst hc0; simp [f]
    · by_cases hx1 : x 1 = 0
      · have hcx1 : (c • x) 1 = 0 := by simp [hx1]
        simp [f, hx1, hcx1]
      · have hcx1 : (c • x) 1 ≠ 0 := by simp [mul_ne_zero hc0 hx1]
        dsimp only [f]
        rw [ite_eq_right_iff.mpr fun h => absurd h hcx1,
          ite_eq_right_iff.mpr fun h => absurd h hx1,
          PiLp.smul_apply, smul_eq_mul, smul_smul]
  obtain ⟨T, hT⟩ := hall f hf_comm
  have hfe0 : f e0 = 0 := by simp [f, he0_1]
  have hfe1 : f e1 = 0 := by simp [f, he1_0, he1_1]
  have hfe01 : f (e0 + e1) = e0 := by
    have h1 : e0 1 + e1 1 ≠ 0 := by simp [he0_1, he1_1]
    have h0 : e0 0 + e1 0 = 1 := by simp [he0_0, he1_0]
    change (if e0 1 + e1 1 = 0 then 0 else (e0 0 + e1 0) • e0) = e0
    rw [ite_eq_right_iff.mpr fun h => absurd h h1, h0, one_smul]
  have hTadd : T (e0 + e1) = T e0 + T e1 := T.map_add e0 e1
  have hTe0 : T e0 = 0 := by
    have := congrFun hT e0
    simpa [hfe0] using this
  have hTe1 : T e1 = 0 := by
    have := congrFun hT e1
    simpa [hfe1] using this
  have hTe01 : T (e0 + e1) = e0 := by
    have := congrFun hT (e0 + e1)
    simpa [hfe01] using this
  rw [hTe01, hTe0, hTe1, add_zero] at hTadd
  have h00 := congrArg (fun x : CartanWeylGroupoid.H2C => x 0) hTadd
  simp [he0_0] at h00

/-- `T5-4` Adversarial Boundary #10: Cartan subalgebra pair-dependence (`diag` vs `flip` on
`M₂(ℂ)`), scalar subalgebra MASA failure (`⊥ = ℂ • 1 ⊆ M₂(ℂ)`), full
`FeldmanMooreClassificationPackage` invariant checks, and `WStarCartanReconstructionContract`. -/
theorem t5_g3b_cstar_cartan_non_masa_and_weyl_reconstruction :
    CartanWeylGroupoid.diagCStarCartanPairM2.A ≠ CartanWeylGroupoid.flipCStarCartanPairM2.A ∧
      (CartanWeylGroupoid.IsAbelianStarSubalgebra (⊥ : StarSubalgebra ℂ CartanWeylGroupoid.M2C) ∧
       Nonempty (CartanWeylGroupoid.FaithfulConditionalExpectation
         CartanWeylGroupoid.M2C (⊥ : StarSubalgebra ℂ CartanWeylGroupoid.M2C)) ∧
       ¬ CartanWeylGroupoid.IsCStarMASA (⊥ : StarSubalgebra ℂ CartanWeylGroupoid.M2C)) ∧
      (MeasuredGroupoidCocycle.twoPointNonUnimodular_classificationPackage.A ≤
        MeasuredGroupoidCocycle.twoPointNonUnimodular_classificationPackage.M) ∧
      Nonempty.{2} (CartanWeylGroupoid.WStarCartanReconstructionContract.{0, 0}
        CartanWeylGroupoid.twoPointNonUnimodular_wStarCartanPair) :=
  ⟨CartanWeylGroupoid.cartanPair_depends_on_subalgebra_witness,
    CartanWeylGroupoid.scalarSubalgebra_not_masa_m2,
    MeasuredGroupoidCocycle.twoPointNonUnimodular_classificationPackage.le,
    ⟨CartanWeylGroupoid.twoPointNonUnimodular_wStarReconstructionContract⟩⟩

end Tier5Hardening

end InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E

/-! ## Axiom Spot-Checks & Inline Kernel Axiom Audit (`E2EAxiomAudit`) -/

section E2EAxiomAudit

#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t1_p1_08_dye_transpose_ge_3_and_unique_complex
#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t1_g3a_08_diagonal_cartan_masa_factor_and_faithful_condExp
#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t2_e1_06_strictly_dense_onePoint_cocone_boundary
#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t3_c10_g2_e3a_pPlus_projection_and_cl11_morita
#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t3_c11_p1_e3b_standard_form_orthogonal_projections
#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t4_s3_projection_symmetry_chain
#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t4_s4_cocycle_crossed_product_chain
#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t4_s5_gns_colimit_tracial_chain
#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t4_s6_cl11_koszul_morita_chain
#print axioms InfoGeometry.Tests.OperatorAlgebraGroupoidsE2E.t4_s7_tomita_standard_form_chain

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let m2m6Mods : Array Name := #[
    `InfoGeometry.Categorical.ProjectionLatticeAndDye,
    `InfoGeometry.Categorical.GroupoidLayerSeparation,
    `InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle,
    `InfoGeometry.OperatorAlgebra.CartanWeylGroupoid,
    `InfoGeometry.Canonical.GNSColimitRepresentation,
    `InfoGeometry.Algebra.Z2GradedKoszulTensor,
    `InfoGeometry.OperatorAlgebra.BimoduleCorrespondence
  ]
  let rec isLiteralTrue : Expr → Bool
    | .forallE _ _ b _ => isLiteralTrue b
    | .const ``True [] => true
    | _ => false
  let mut localAudited : Nat := 0
  let mut modAudited : Nat := 0
  for (name, info) in env.constants do
    let isLocal := (env.getModuleIdxFor? name).isNone
    let isTargetMod := match env.getModuleIdxFor? name with
      | some idx =>
        !name.isInternal && m2m6Mods.contains (env.header.moduleNames[idx.toNat]!)
      | none => false
    if isLocal || isTargetMod then
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial declaration in audited module: {name}"
      match info with
      | .axiomInfo _ =>
        throwError "Custom axiom declaration forbidden in audited module: {name}"
      | .opaqueInfo _ =>
        throwError "Opaque declaration forbidden in audited module: {name}"
      | .thmInfo val =>
        if isLiteralTrue val.type then
          throwError "Literal True theorem conclusion forbidden in audited module: {name}"
      | _ => pure ()
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "Disallowed axiom {ax} in audited declaration {name}"
      if isLocal then
        localAudited := localAudited + 1
      if isTargetMod then
        modAudited := modAudited + 1
  if localAudited == 0 then
    throwError "No local declarations audited in OperatorAlgebraGroupoidsE2ETests"
  if modAudited == 0 then
    throwError "No M2-M6 module constants audited in OperatorAlgebraGroupoidsE2ETests"
  logInfo m!"E2E_AXIOM_AUDIT_PASS: {localAudited} local declarations and {modAudited} M2-M6 constants verified"

end E2EAxiomAudit
