/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.WittHalfDensitySea
import InfoGeometry.Canonical.ProjectorFiniteRankCocycle
set_option autoImplicit false

/-!
# The universal finite-rank projector cocycle is the computed Virasoro cocycle

This module pairs the actual half-density sea with the tensor-contraction
trace and the universal projector-compression cocycle. The restrictedness
hypothesis is proved from finite column expansions of the real operators.
The trace of a finite-column operator is derived from its tensor expression,
and the universal cocycle is identified with the independently computed
finite crossing sum. Thus the Virasoro class belongs to the actual universal
construction, not merely to a separately named copy of its coefficients.

All scalar arithmetic in this owner is over `ℚ`. No Hilbert completion,
analytic regularization, or ambient infinite-dimensional `LinearMap.trace`
is used.
-/

noncomputable section

open scoped BigOperators
open Module LinearMap TensorProduct VirasoroProject
open InfoGeometry.Algebra
open InfoGeometry.Algebra.FiniteRankTrace
open InfoGeometry.OperatorAlgebra.WittHalfDensitySea
open InfoGeometry.Canonical.ProjectorCompressionCurvature
open InfoGeometry.Canonical.ProjectorFiniteRankCocycle

namespace InfoGeometry.Canonical.WittFiniteRankCocycleBridge

local notation "Sea" => (ℤ →₀ ℚ)

/-- The explicit tensor determined by a finite set of input columns. -/
def columnTensor (T : Module.End ℚ Sea) (s : Finset ℤ) :
    Module.Dual ℚ Sea ⊗[ℚ] Sea :=
  ∑ k ∈ s, (Finsupp.lapply k : Sea →ₗ[ℚ] ℚ) ⊗ₜ[ℚ] T (seaBasis k)

/-- A finite-column expansion is the actual tensor-to-endomorphism image. -/
theorem dualTensorHom_columnTensor (T : Module.End ℚ Sea) (s : Finset ℤ)
    (hT : ∀ k ∉ s, T (seaBasis k) = 0) :
    dualTensorHom ℚ Sea Sea (columnTensor T s) = T := by
  calc
    dualTensorHom ℚ Sea Sea (columnTensor T s) =
        ∑ k ∈ s, (Finsupp.lapply k : Sea →ₗ[ℚ] ℚ).smulRight (T (seaBasis k)) := by
      simp only [columnTensor, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      ext v
      rfl
    _ = T := (operator_eq_sum_of_basis_vanish T s hT).symm

/-- Membership in the actual finite-rank image, with an explicit tensor witness. -/
theorem finiteRank_mem_of_finiteColumns (T : Module.End ℚ Sea) (s : Finset ℤ)
    (hT : ∀ k ∉ s, T (seaBasis k) = 0) : T ∈ finiteRankEnd ℚ Sea :=
  ⟨columnTensor T s, dualTensorHom_columnTensor T s hT⟩

/-- Tensor contraction of a finite-column endomorphism is the sum of its
matrix diagonal entries. The trace identity is proved, not assumed. -/
theorem finiteRankTrace_eq_diagonal_sum (T : finiteRankEnd ℚ Sea) (s : Finset ℤ)
    (hT : ∀ k ∉ s, (T : Module.End ℚ Sea) (seaBasis k) = 0) :
    FiniteRankTrace.trace ℚ Sea T =
      ∑ k ∈ s, (T : Module.End ℚ Sea) (seaBasis k) k := by
  have hTensor : T = tensorEquiv ℚ Sea (columnTensor T s) := by
    apply Subtype.ext
    rw [tensorEquiv_coe, dualTensorHom_columnTensor T s hT]
  calc
    FiniteRankTrace.trace ℚ Sea T =
        FiniteRankTrace.trace ℚ Sea (tensorEquiv ℚ Sea (columnTensor T s)) :=
      congrArg (FiniteRankTrace.trace ℚ Sea) hTensor
    _ = contractLeft ℚ Sea (columnTensor T s) := trace_tensorEquiv ℚ Sea _
    _ = ∑ k ∈ s, (T : Module.End ℚ Sea) (seaBasis k) k := by
      simp only [columnTensor, map_sum, contractLeft_apply, Finsupp.lapply_apply]

/-- All Witt elements satisfy the universal construction's genuine
finite-rank commutator hypothesis. -/
theorem representation_restricted (X : WittAlgebra ℚ) :
    ⁅positiveProjection, representation X⁆ ∈ finiteRankEnd ℚ Sea :=
  finiteRank_mem_of_finiteColumns _ (representationCrossingInputs X)
    (projection_representation_bracket_basis_of_not_mem X)

/-- The actual universal projector cocycle for the explicit sea representation. -/
def seaCompressionCocycle : LieTwoCocycle ℚ (WittAlgebra ℚ) ℚ :=
  compressionCocycle positiveProjection positiveProjection_idempotent
    representation representation_restricted

/-- The universal finite-rank curvature evaluated on two real mode operators. -/
def finiteModeCurvature (m n : ℤ) : finiteRankEnd ℚ Sea :=
  finiteCurvatureBilin positiveProjection positiveProjection_idempotent
    representation representation_restricted
    (WittAlgebra.lgen ℚ m) (WittAlgebra.lgen ℚ n)

@[simp] theorem finiteModeCurvature_coe (m n : ℤ) :
    (finiteModeCurvature m n : Module.End ℚ Sea) = modeCurvature m n := by
  rw [finiteModeCurvature, finiteCurvatureBilin_coe,
    representation_lgen, representation_lgen]
  simpa only [curvature, compress] using
    (modeCurvature_eq_compression_defect m n).symm

/-- A finite input window outside which the curvature itself vanishes.
It also controls off-diagonal matrix entries, unlike a diagonal-only bound. -/
def curvatureColumnWindow (m n : ℤ) : Finset ℤ :=
  Finset.Icc 1 (max 0 (max m (max n (m + n))))

theorem modeCurvature_basis_of_not_mem_window (m n k : ℤ)
    (hk : k ∉ curvatureColumnWindow m n) : modeCurvature m n (seaBasis k) = 0 := by
  have hcoeff : curvatureCoefficient m n k = 0 := by
    by_cases hpos : 0 < k
    · have hbound : max 0 (max m (max n (m + n))) < k := by
        simp only [curvatureColumnWindow, Finset.mem_Icc] at hk
        omega
      have hkm : 0 < k - m := by omega
      have hkn : 0 < k - n := by omega
      have hkmn : 0 < k - m - n := by omega
      have hknm : 0 < k - n - m := by omega
      have hksum : 0 < k - (m + n) := by omega
      simp only [curvatureCoefficient, compressedCoefficient, cut,
        if_pos hpos, if_pos hkm, if_pos hkn, if_pos hkmn, if_pos hknm,
        if_pos hksum, one_mul, modeCoefficient_bracket, sub_self]
    · simp [curvatureCoefficient, compressedCoefficient, cut, hpos]
  rw [modeCurvature_basis, hcoeff, zero_smul]

/-- Opposite-mode curvature is diagonal, so its established finite diagonal
support is also a finite input-column support. -/
theorem modeCurvature_opposite_basis_of_not_mem (m k : ℤ)
    (hk : k ∉ diagonalWindow m) : modeCurvature m (-m) (seaBasis k) = 0 := by
  have hs : k - m - -m = k := by omega
  have hdiag := modeCurvature_diagonal_of_not_mem m (-m) k hk
  have hcoeff : curvatureCoefficient m (-m) k = 0 := by
    rw [modeCurvature_basis, hs] at hdiag
    simpa [Finsupp.smul_apply, seaBasis_apply] using hdiag
  rw [modeCurvature_basis, hcoeff, zero_smul]

/-- The universal finite-rank trace agrees with the independently computed
finite crossing trace on every ordered pair of Witt modes. -/
theorem trace_finiteModeCurvature (m n : ℤ) :
    FiniteRankTrace.trace ℚ Sea (finiteModeCurvature m n) = modeTrace m n := by
  by_cases hmn : m + n = 0
  · have hn : n = -m := by omega
    have hcolumns : ∀ k ∉ diagonalWindow m,
        (finiteModeCurvature m n : Module.End ℚ Sea) (seaBasis k) = 0 := by
      intro k hk
      rw [finiteModeCurvature_coe, hn]
      exact modeCurvature_opposite_basis_of_not_mem m k hk
    rw [finiteRankTrace_eq_diagonal_sum (finiteModeCurvature m n)
      (diagonalWindow m) hcolumns]
    simp only [modeTrace, finiteModeCurvature_coe]
  · have hcolumns : ∀ k ∉ curvatureColumnWindow m n,
        (finiteModeCurvature m n : Module.End ℚ Sea) (seaBasis k) = 0 := by
      intro k hk
      rw [finiteModeCurvature_coe]
      exact modeCurvature_basis_of_not_mem_window m n k hk
    rw [finiteRankTrace_eq_diagonal_sum (finiteModeCurvature m n)
      (curvatureColumnWindow m n) hcolumns, modeTrace_eq_zero m n hmn]
    apply Finset.sum_eq_zero
    intro k _
    rw [finiteModeCurvature_coe]
    exact modeCurvature_diagonal_eq_zero m n k hmn

theorem seaCompressionCocycle_eq_computed : seaCompressionCocycle = boundaryCocycle := by
  apply LieTwoCocycle.ext
  apply LinearMap.ext_basis (WittAlgebra.lgen ℚ) (WittAlgebra.lgen ℚ)
  intro m n
  change FiniteRankTrace.trace ℚ Sea (finiteModeCurvature m n) =
    boundaryCocycleBilin (WittAlgebra.lgen ℚ m) (WittAlgebra.lgen ℚ n)
  rw [boundaryCocycleBilin_lgen]
  exact trace_finiteModeCurvature m n

/-- The actual universal compression cocycle equals the existing Virasoro owner. -/
theorem seaCompressionCocycle_eq_virasoro :
    seaCompressionCocycle = WittAlgebra.virasoroCocycle ℚ := by
  rw [seaCompressionCocycle_eq_computed, boundaryCocycle_eq_virasoro]

/-- The positive cubic coefficient belongs to the actual universal cocycle. -/
theorem seaCompressionCocycle_lgen (m n : ℤ) :
    seaCompressionCocycle (WittAlgebra.lgen ℚ m) (WittAlgebra.lgen ℚ n) =
      if m + n = 0 then ((m : ℚ) ^ 3 - (m : ℚ)) / 12 else 0 := by
  rw [seaCompressionCocycle_eq_virasoro,
    WittAlgebra.virasoroCocycle_apply_lgen_lgen]

/-- Nontriviality of the projector-to-cohomology construction in this explicit sea. -/
theorem seaCompressionCocycle_class_ne_zero :
    seaCompressionCocycle.cohomologyClass ≠ 0 := by
  rw [seaCompressionCocycle_eq_virasoro]
  exact WittAlgebra.cohomologyClass_virasoroCocycle_ne_zero ℚ

end InfoGeometry.Canonical.WittFiniteRankCocycleBridge

#print axioms InfoGeometry.Canonical.WittFiniteRankCocycleBridge.seaCompressionCocycle_eq_virasoro
#print axioms InfoGeometry.Canonical.WittFiniteRankCocycleBridge.seaCompressionCocycle_class_ne_zero
