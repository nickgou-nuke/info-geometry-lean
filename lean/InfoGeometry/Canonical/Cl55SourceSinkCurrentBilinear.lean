/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Cl55InfinitySourceSinkGrading
import InfoGeometry.Clifford.Cl55FourierGradeReadout
import InfoGeometry.OperatorAlgebra.ChiralRetainedWordFiveGradeClosure
import InfoGeometry.Clifford.Cl55MixedGeneratorSpinBivector
set_option autoImplicit false

/-!
# Cl(5,5) n+ source / n- sink sectors and particle current bilinear

This module connects the source/sink grading (`sourcePair55`, `sinkPair55`)
with the spinorial bilinear (`mixedGenerator55`) and the particle current.

The source sector (n+) consists of `sourcePair55 i` (number-grade +2) for `i : Fin 5`,
`i ≠ 4`. The sink sector (n-) consists of `sinkPair55 j` (number-grade -2).
The particle current between them is the centered mixed generator
`mixedGenerator55 i j` (number-grade 0) pairing creation mode `i` (rank +1) with
annihilation mode `j` (rank -1).

-/

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped BigOperators
namespace InfoGeometry.Canonical.Cl55SourceSinkCurrentBilinear

open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55SpinBivectorImage
open InfoGeometry.Canonical.Cl55InfinitySourceSinkGrading
open InfoGeometry.OperatorAlgebra

/-- The n+ source sector: five source pairs of number-grade +2.
`sourcePair55 i = creation55 4 * creation55 i`.
Mode 4 is the infinity mode; `sourcePair55 4 = 0`. -/
def sourceSector (i : Fin 5) : Cl55 := sourcePair55 i

/-- The n- sink sector: five sink pairs of number-grade -2.
`sinkPair55 j = annihilation55 4 * annihilation55 j`.
Mode 4 is the origin mode; `sinkPair55 4 = 0`. -/
def sinkSector (j : Fin 5) : Cl55 := sinkPair55 j

/-- The spinorial bilinear of different ranks: creation (rank +1) paired
with annihilation (rank -1) centered by the CAR anticommutator.
`mixedGenerator55 i j = creation55 i * annihilation55 j - (1/2)δᵢⱼ`.
This is the fundamental particle current element between mode `i` and mode `j`. -/
def spinorialBilinear (i j : Fin 5) : Cl55 := mixedGenerator55 i j

/-- The particle current associated to a real 5×5 coefficient matrix.
`particleCurrent M = ∑ i j, M i j • mixedGenerator55 i j`.
This is a grade-0 element built from spinorial bilinears. -/
def particleCurrent (M : Fin 5 → Fin 5 → ℝ) : Cl55 :=
  ∑ i : Fin 5, ∑ j : Fin 5, (M i j) • mixedGenerator55 i j

/-- The source-sink product current: the Clifford product of a source and a sink.
This is a concrete grade-0 element built from the source and sink sectors. -/
def sourceSinkCurrent (i j : Fin 5) : Cl55 := sourceSector i * sinkSector j

/-- The spinorial bilinear has number-grade zero.
It pairs a creation mode (grade +1) with an annihilation mode (grade -1). -/
theorem spinorialBilinear_mem_grade_zero (i j : Fin 5) :
    spinorialBilinear i j ∈ cl55GradeSubmodule 0 := by
  have h : spinorialBilinear i j = mixedGenerator55 i j := rfl
  rw [h]
  exact mixedGenerator55_mem_grade_zero i j

/-- The particle current has number-grade zero.
It is a linear combination of grade-0 spinorial bilinears. -/
theorem particleCurrent_mem_grade_zero (M : Fin 5 → Fin 5 → ℝ) :
    particleCurrent M ∈ cl55GradeSubmodule 0 := by
  unfold particleCurrent
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact (cl55GradeSubmodule 0).smul_mem (M i j)
    (mixedGenerator55_mem_grade_zero i j)

/-- The n+ source has number-grade +2. -/
theorem sourceSector_mem_grade_two (i : Fin 5) :
    sourceSector i ∈ cl55GradeSubmodule 2 := by
  have h : sourceSector i = sourcePair55 i := rfl
  rw [h]
  exact sourcePair55_mem_grade_two i

/-- The n- sink has number-grade -2. -/
theorem sinkSector_mem_grade_neg_two (j : Fin 5) :
    sinkSector j ∈ cl55GradeSubmodule (-2 : ℤ) := by
  have h : sinkSector j = sinkPair55 j := rfl
  rw [h]
  exact sinkPair55_mem_grade_neg_two j

/-- The source-sink product current has number-grade 0.
This is the rank-additivity (+2) + (-2) = 0. -/
theorem sourceSinkCurrent_mem_grade_zero (i j : Fin 5) :
    sourceSinkCurrent i j ∈ cl55GradeSubmodule 0 := by
  have h₁ : sourceSector i ∈ cl55GradeSubmodule 2 := sourceSector_mem_grade_two i
  have h₂ : sinkSector j ∈ cl55GradeSubmodule (-2 : ℤ) := sinkSector_mem_grade_neg_two j
  have h₃ : sourceSector i * sinkSector j ∈ cl55GradeSubmodule (2 + (-2 : ℤ)) := by
    apply grade_mul h₁ h₂
  have h₄ : sourceSinkCurrent i j = sourceSector i * sinkSector j := rfl
  rw [h₄]
  simpa using h₃

/-- The particle current commutes with the n+ source sector preserving grade +2.
`[particleCurrent M, sourceSector i]` has grade +2. -/
theorem particleCurrent_commutator_sourceSector_mem_grade_two
    (M : Fin 5 → Fin 5 → ℝ) (i : Fin 5) :
    particleCurrent M * sourceSector i - sourceSector i * particleCurrent M ∈
    cl55GradeSubmodule 2 := by
  have h₁ : particleCurrent M ∈ cl55GradeSubmodule 0 := particleCurrent_mem_grade_zero M
  have h₂ : sourceSector i ∈ cl55GradeSubmodule 2 := sourceSector_mem_grade_two i
  have h₃ : particleCurrent M * sourceSector i - sourceSector i * particleCurrent M ∈
      cl55GradeSubmodule (0 + 2) := by
    apply grade_commutator h₁ h₂
  simpa using h₃

/-- The particle current commutes with the n- sink sector preserving grade -2.
`[particleCurrent M, sinkSector j]` has grade -2. -/
theorem particleCurrent_commutator_sinkSector_mem_grade_neg_two
    (M : Fin 5 → Fin 5 → ℝ) (j : Fin 5) :
    particleCurrent M * sinkSector j - sinkSector j * particleCurrent M ∈
    cl55GradeSubmodule (-2 : ℤ) := by
  have h₁ : particleCurrent M ∈ cl55GradeSubmodule 0 := particleCurrent_mem_grade_zero M
  have h₂ : sinkSector j ∈ cl55GradeSubmodule (-2 : ℤ) := sinkSector_mem_grade_neg_two j
  have h₃ : particleCurrent M * sinkSector j - sinkSector j * particleCurrent M ∈
      cl55GradeSubmodule (0 + (-2 : ℤ)) := by
    apply grade_commutator h₁ h₂
  simpa using h₃

/-- The spinorial bilinear commutes with any grade-k element preserving its grade.
This is the fundamental grade-preservation property of the mixed generator. -/
theorem spinorialBilinear_commutator_preserves_grade
    (i j : Fin 5) (k : ℤ) {X : Cl55}
    (hX : X ∈ cl55GradeSubmodule k) :
    spinorialBilinear i j * X - X * spinorialBilinear i j ∈ cl55GradeSubmodule k := by
  have h₁ : spinorialBilinear i j ∈ cl55GradeSubmodule 0 := spinorialBilinear_mem_grade_zero i j
  have h₂ : spinorialBilinear i j * X - X * spinorialBilinear i j ∈
      cl55GradeSubmodule (0 + k) := by
    apply grade_commutator h₁ hX
  simpa using h₂

/-- The source sector is nonzero for i ≠ 4. -/
theorem sourceSector_ne_zero (i : Fin 5) (hi : i ≠ 4) :
    sourceSector i ≠ 0 := by
  have h : sourceSector i = sourcePair55 i := rfl
  rw [h]
  exact sourcePair55_ne_zero i hi

/-- The sink sector is nonzero for j ≠ 4. -/
theorem sinkSector_ne_zero (j : Fin 5) (hj : j ≠ 4) :
    sinkSector j ≠ 0 := by
  have h : sinkSector j = sinkPair55 j := rfl
  rw [h]
  exact sinkPair55_ne_zero j hj

/-- The source sector at mode 4 is zero. -/
@[simp] theorem sourceSector_four_zero : sourceSector 4 = 0 := by
  have h : sourceSector 4 = sourcePair55 4 := rfl
  rw [h]
  exact sourcePair55_same_mode_zero

/-- The sink sector at mode 4 is zero. -/
@[simp] theorem sinkSector_four_zero : sinkSector 4 = 0 := by
  have h : sinkSector 4 = sinkPair55 4 := rfl
  rw [h]
  exact sinkPair55_same_mode_zero

/-- The spinorial bilinear decomposes as creation × annihilation minus CAR correction.
This exhibits the "different ranks" (+1 and -1) structure explicitly. -/
theorem spinorialBilinear_decomposition (i j : Fin 5) :
    spinorialBilinear i j = creation55 i * annihilation55 j -
      (if i = j then (1 / 2 : ℝ) • (1 : Cl55) else 0) := by
  rfl

/-- The particle current is a linear combination of spinorial bilinears.
This makes the "particle current between n+ sources and n- sinks" explicit. -/
theorem particleCurrent_decomposition (M : Fin 5 → Fin 5 → ℝ) :
    particleCurrent M = ∑ i : Fin 5, ∑ j : Fin 5, (M i j) • spinorialBilinear i j := by
  rfl

/-- The source-sink product current is a grade-0 element formed by
the Clifford product of the source (grade +2) and sink (grade -2).
This is the concrete realization of the bilinear pairing of different ranks. -/
theorem sourceSinkCurrent_bilinear_pairing (i j : Fin 5) :
    sourceSinkCurrent i j = sourceSector i * sinkSector j := rfl

/-- The source sector at mode `i` uses the infinity mode: `sourceSector i = creation55 4 * creation55 i`. -/
theorem sourceSector_decomposition (i : Fin 5) :
    sourceSector i = creation55 4 * creation55 i := by
  have h : sourceSector i = sourcePair55 i := rfl
  rw [h]
  simp [sourcePair55, infinityClifford55_eq_creation55]

/-- The sink sector at mode `j` uses the origin mode: `sinkSector j = annihilation55 4 * annihilation55 j`. -/
theorem sinkSector_decomposition (j : Fin 5) :
    sinkSector j = annihilation55 4 * annihilation55 j := by
  have h : sinkSector j = sinkPair55 j := rfl
  rw [h]
  simp [sinkPair55, originClifford55_eq_annihilation55]

/-- The source-sink current decomposes as the Clifford product of creation pairs
and annihilation pairs. -/
theorem sourceSinkCurrent_decomposition (i j : Fin 5) :
    sourceSinkCurrent i j = (creation55 4 * creation55 i) * (annihilation55 4 * annihilation55 j) := by
  calc
    sourceSinkCurrent i j = sourceSector i * sinkSector j := rfl
    _ = (creation55 4 * creation55 i) * (annihilation55 4 * annihilation55 j) := by
      rw [sourceSector_decomposition i, sinkSector_decomposition j]
      <;> rfl

/-- The particle current is linear in its matrix coefficient. -/
theorem particleCurrent_linear (M N : Fin 5 → Fin 5 → ℝ) (c : ℝ) :
    particleCurrent (fun i j => M i j + c * N i j) =
      particleCurrent M + c • particleCurrent N := by
  calc
    particleCurrent (fun i j => M i j + c * N i j)
      = ∑ i : Fin 5, ∑ j : Fin 5, (M i j + c * N i j) • mixedGenerator55 i j := by
        simp [particleCurrent]
      _ = ∑ i : Fin 5, ∑ j : Fin 5, ((M i j) • mixedGenerator55 i j + (c * N i j) • mixedGenerator55 i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp [add_smul]
      _ = ∑ i : Fin 5, ∑ j : Fin 5, (M i j) • mixedGenerator55 i j + ∑ i : Fin 5, ∑ j : Fin 5, (c * N i j) • mixedGenerator55 i j := by
        simp [Finset.sum_add_distrib]
      _ = particleCurrent M + ∑ i : Fin 5, ∑ j : Fin 5, (c * N i j) • mixedGenerator55 i j := by
        simp [particleCurrent]
      _ = particleCurrent M + c • particleCurrent N := by
        have h₁ : ∑ i : Fin 5, ∑ j : Fin 5, (c * N i j) • mixedGenerator55 i j = c • ∑ i : Fin 5, ∑ j : Fin 5, (N i j) • mixedGenerator55 i j := by
          calc
            ∑ i : Fin 5, ∑ j : Fin 5, (c * N i j) • mixedGenerator55 i j
              = ∑ i : Fin 5, ∑ j : Fin 5, c • (N i j • mixedGenerator55 i j) := by
                apply Finset.sum_congr rfl
                intro i _
                apply Finset.sum_congr rfl
                intro j _
                simp [smul_smul, mul_comm]
                <;> ring_nf
                <;> simp_all [mul_assoc]
                <;> ring_nf
              _ = c • ∑ i : Fin 5, ∑ j : Fin 5, (N i j) • mixedGenerator55 i j := by
                simp [Finset.smul_sum, Finset.smul_sum]
                <;>
                simp_all [smul_smul]
                <;>
                ring_nf
                <;>
                simp_all [mul_assoc]
        rw [h₁]
        <;> simp [particleCurrent]
        <;> ring_nf
        <;> simp_all [smul_smul]

/-- The spinorial bilinear is a spin bivector (Lie algebra element).
It generates the so(5,5) rotation between modes `i` and `j`. -/
theorem spinorialBilinear_mem_spinBivector55 (i j : Fin 5) :
    spinorialBilinear i j ∈ (SpinBivector55 : LieSubalgebra ℝ Cl55) := by
  have h : spinorialBilinear i j = mixedGenerator55 i j := rfl
  rw [h]
  exact mixedGenerator55_mem_spinBivector55 i j

/-- The n+ source sector is a spin bivector for `i ≠ 4`,
and trivially zero (hence a bivector) for `i = 4`. -/
theorem sourceSector_mem_spinBivector55 (i : Fin 5) :
    sourceSector i ∈ (SpinBivector55 : LieSubalgebra ℝ Cl55) := by
  have h : sourceSector i = sourcePair55 i := rfl
  rw [h]
  exact InfoGeometry.Clifford.Clifford55.sourcePair55_mem_spinBivector55 i

/-- The n- sink sector is a spin bivector for `j ≠ 4`,
and trivially zero (hence a bivector) for `j = 4`. -/
theorem sinkSector_mem_spinBivector55 (j : Fin 5) :
    sinkSector j ∈ (SpinBivector55 : LieSubalgebra ℝ Cl55) := by
  have h : sinkSector j = sinkPair55 j := rfl
  rw [h]
  exact InfoGeometry.Clifford.Clifford55.sinkPair55_mem_spinBivector55 j

end InfoGeometry.Canonical.Cl55SourceSinkCurrentBilinear