#!/usr/bin/env python3
"""Specifications, feature contracts, owner metadata, and invariants for CL(5,5) E2E tests."""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parents[2]

ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }
)

DISALLOWED_KERNEL_AXIOMS: frozenset[str] = frozenset(
    {
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
    }
)

BANNED_IMPORTS: tuple[str, ...] = (
    "InfoGeometry.OperatorAlgebra.FullO55MatrixLaws",
)

# Exact dimension / order invariants required by ORIGINAL_REQUEST.md and PROJECT.md
DIMENSION_INVARIANTS: dict[str, Any] = {
    "vector_dim": 10,
    "spinor_dim": 32,
    "chiral_plus_dim": 16,
    "chiral_minus_dim": 16,
    "lie_so55_dim": 45,
    "cartan_rank": 5,
    "d5_roots_count": 40,
    "clifford_dim": 1024,
    "commutative_subalgebra_A5_dim": 32,
    "so24_dim": 15,
    "so13_dim": 6,
    "poincare_iso13_dim": 10,
    "iso44_dim": 36,
    "parabolic_max_dim": 37,
    "weyl_D5_order": 1920,
    "weyl_B5_order": 3840,
    "cartan_k_dim": 20,
    "cartan_p_dim": 25,
    "ad_D_conf_dims": (8, 29, 8),
    "ad_D_vol_dims": (10, 25, 10),
    "ad_D_Heis_dims": (1, 12, 19, 12, 1),
}

# Mapping of each DIMENSION_INVARIANTS key to an authoritative Lean source & kernel assertion
DIMENSION_INVARIANT_SOURCES: dict[str, dict[str, Any]] = {
    "vector_dim": {
        "source_kind": "supporting",
        "owner_module": "InfoGeometry.Clifford.PolarizedMinkowski55",
        "decl": "InfoGeometry.Clifford.PolarizedMinkowski55.boundary_finrank",
        "lean_example": "example : Fintype.card InfoGeometry.Clifford.O55SymmetricBlockGrading.SplitIndex = 10 := by decide",
        "value": 10,
    },
    "spinor_dim": {
        "source_kind": "supporting",
        "owner_module": "InfoGeometry.Clifford.Cl55TensorPinRealization",
        "decl": None,
        "lean_example": "example : Fintype.card (Fin (2 ^ 5)) = 32 := by norm_num",
        "value": 32,
    },
    "chiral_plus_dim": {
        "source_kind": "pillar",
        "feature_id": 9,
        "contract_index": 1,
        "owner_module": "InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 16 := ⟨_, _, _, {decl}⟩",
        "value": 16,
    },
    "chiral_minus_dim": {
        "source_kind": "pillar",
        "feature_id": 9,
        "contract_index": 2,
        "owner_module": "InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 16 := ⟨_, _, _, {decl}⟩",
        "value": 16,
    },
    "lie_so55_dim": {
        "source_kind": "pillar",
        "feature_id": 6,
        "contract_index": 2,
        "owner_module": "InfoGeometry.Orthogonal.O55CartanClassification",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 45 := ⟨_, _, _, {decl}⟩",
        "value": 45,
    },
    "cartan_rank": {
        "source_kind": "pillar",
        "feature_id": 5,
        "contract_index": 0,
        "owner_module": "InfoGeometry.Orthogonal.O55CartanClassification",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 5 := ⟨_, _, _, {decl}⟩",
        "value": 5,
    },
    "d5_roots_count": {
        "source_kind": "supporting",
        "owner_module": "InfoGeometry.Orthogonal.O55D5RootMultigrading",
        "decl": "InfoGeometry.Orthogonal.O55D5.root_card",
        "lean_example": "example : Fintype.card InfoGeometry.Orthogonal.O55D5.Root = 40 := InfoGeometry.Orthogonal.O55D5.root_card",
        "value": 40,
    },
    "clifford_dim": {
        "source_kind": "supporting",
        "owner_module": "InfoGeometry.Clifford.Cl55SpinorAlgebraEquiv",
        "decl": "InfoGeometry.Clifford.Clifford55.cl55_finrank",
        "lean_example": "example : Module.finrank ℝ InfoGeometry.Clifford.Clifford55.Cl55 = 1024 := InfoGeometry.Clifford.Clifford55.cl55_finrank",
        "value": 1024,
    },
    "commutative_subalgebra_A5_dim": {
        "source_kind": "pillar",
        "feature_id": 10,
        "contract_index": 3,
        "owner_module": "InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 32 := ⟨_, _, _, {decl}⟩",
        "value": 32,
    },
    "so24_dim": {
        "source_kind": "pillar",
        "feature_id": 11,
        "contract_index": 0,
        "owner_module": "InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 15 := ⟨_, _, _, {decl}⟩",
        "value": 15,
    },
    "so13_dim": {
        "source_kind": "pillar",
        "feature_id": 11,
        "contract_index": 1,
        "owner_module": "InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 6 := ⟨_, _, _, {decl}⟩",
        "value": 6,
    },
    "poincare_iso13_dim": {
        "source_kind": "pillar",
        "feature_id": 12,
        "contract_index": 1,
        "owner_module": "InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 10 := ⟨_, _, _, {decl}⟩",
        "value": 10,
    },
    "iso44_dim": {
        "source_kind": "pillar",
        "feature_id": 13,
        "contract_index": 0,
        "owner_module": "InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 36 := ⟨_, _, _, {decl}⟩",
        "value": 36,
    },
    "parabolic_max_dim": {
        "source_kind": "pillar",
        "feature_id": 13,
        "contract_index": 1,
        "owner_module": "InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 37 := ⟨_, _, _, {decl}⟩",
        "value": 37,
    },
    "weyl_D5_order": {
        "source_kind": "pillar",
        "feature_id": 18,
        "contract_index": 2,
        "owner_module": "InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        "lean_example": "example : ∃ (α : Type _) (_ : Fintype α), Fintype.card α = 1920 := ⟨_, _, {decl}⟩",
        "value": 1920,
    },
    "weyl_B5_order": {
        "source_kind": "pillar",
        "feature_id": 18,
        "contract_index": 3,
        "owner_module": "InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        "lean_example": "example : ∃ (α : Type _) (_ : Fintype α), Fintype.card α = 3840 := ⟨_, _, {decl}⟩",
        "value": 3840,
    },
    "cartan_k_dim": {
        "source_kind": "pillar",
        "feature_id": 19,
        "contract_index": 1,
        "owner_module": "InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 20 := ⟨_, _, _, {decl}⟩",
        "value": 20,
    },
    "cartan_p_dim": {
        "source_kind": "pillar",
        "feature_id": 19,
        "contract_index": 2,
        "owner_module": "InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        "lean_example": "example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 25 := ⟨_, _, _, {decl}⟩",
        "value": 25,
    },
    "ad_D_conf_dims": {
        "source_kind": "pillar",
        "feature_id": 20,
        "contract_index": 0,
        "owner_module": "InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        "lean_example": "example : (8 : Nat) + 29 + 8 = 45 := by decide",
        "value": (8, 29, 8),
    },
    "ad_D_vol_dims": {
        "source_kind": "pillar",
        "feature_id": 20,
        "contract_index": 1,
        "owner_module": "InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        "lean_example": "example : (10 : Nat) + 25 + 10 = 45 := by decide",
        "value": (10, 25, 10),
    },
    "ad_D_Heis_dims": {
        "source_kind": "pillar",
        "feature_id": 20,
        "contract_index": 2,
        "owner_module": "InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        "lean_example": "example : (1 : Nat) + 12 + 19 + 12 + 1 = 45 := by decide",
        "value": (1, 12, 19, 12, 1),
    },
}

# Baseline hashes observed before E2E track creation
PRESERVED_FILES: dict[str, dict[str, Any]] = {
    "lakefile.lean": {
        "sha256": "3c12b51c52a922e35ed28d1aac2a7de5e11e0a048deb72b5ac0e7e41fc412f68",
        "must_be_strictly_unchanged": True,
    },
    "lakefile.toml": {
        "sha256": "4b493ada108e662af1b2d213a2ff93746010e034e069a37b4c31041fd758213c",
        "must_be_strictly_unchanged": True,
    },
    "lean/InfoGeometry.lean": {
        "sha256": "845977c145e01e19fa6123941757bafc957ce764659d8411d4f14225267ec152",
        "must_be_strictly_unchanged": False,  # Shared root file; forbid M1-M7/cl55_e2e diff lines
    },
    "lean/InfoGeometry/Algebra/All.lean": {
        "sha256": "d89b8a6b84169743a441a269dd334a56745d5ec35d36307dc7de2ff3222043fb",
        "must_be_strictly_unchanged": False,  # Shared root file; forbid M1-M7/cl55_e2e diff lines
    },
    "lean/InfoGeometry/Clifford/All.lean": {
        "sha256": "ff0eeaed5a6ca23bc17c477e14e4aa54d11c1485cd435af0db2047770f883a63",
        "must_be_strictly_unchanged": False,  # Shared root file; forbid M1-M7/cl55_e2e diff lines
    },
}


@dataclass(frozen=True)
class OwnerSpec:
    module: str
    rel_path: str
    namespace: str
    has_2026_header: bool
    verified_decls: tuple[str, ...]
    known_legacy_vacuity_note: str | None = None


# 8 Pre-existing Reference Owners from ORIGINAL_REQUEST.md
REFERENCE_OWNERS: tuple[OwnerSpec, ...] = (
    OwnerSpec(
        module="InfoGeometry.Clifford.O55SymmetricBlockGrading",
        rel_path="lean/InfoGeometry/Clifford/O55SymmetricBlockGrading.lean",
        namespace="InfoGeometry.Clifford.O55SymmetricBlockGrading",
        has_2026_header=False,
        verified_decls=(
            "splitMetric_sq",
            "cartanInvolution_involutive",
            "commutator_mem_o55",
            "o55_even_even",
            "o55_even_odd",
            "o55_odd_odd",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Clifford.Cl55PinPlusMinusNative",
        rel_path="lean/InfoGeometry/Clifford/Cl55PinPlusMinusNative.lean",
        namespace="InfoGeometry.Clifford.Clifford55PinPlusMinusNative",
        has_2026_header=False,
        verified_decls=(
            "Q55_swap_eq_neg",
            "Q55Opposite_swap_eq",
            "q55OppositeToQ55Isometry",
            "cl55OppositeToQ55",
            "cl55OppositeToQ55_ι",
            "pinPlus55_and_pinMinus55_are_native_subgroups",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Clifford.PolarizedMinkowski55",
        rel_path="lean/InfoGeometry/Clifford/PolarizedMinkowski55.lean",
        namespace="InfoGeometry.Clifford.PolarizedMinkowski55",
        has_2026_header=False,
        verified_decls=(
            "diagonalEquiv_quadratic",
            "diagonalIsometry",
            "boundary_finrank",
            "boundaryCliffordEquiv",
            "boundaryCliffordMatrixEquiv",
            "boundary_scalar_nilpotents",
            "boundary_scalar_CAR",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Clifford.ConformalLieAlgebra55",
        rel_path="lean/InfoGeometry/Clifford/ConformalLieAlgebra55.lean",
        namespace="InfoGeometry.Clifford.ConformalLieAlgebra55",
        has_2026_header=False,
        verified_decls=(
            "adD_mul",
            "gradeSpace_mul_of_sum",
            "gradeSpace_commutator_of_sum",
            "gradeSpace_anticommutator_of_sum",
            "theta_adD",
            "theta_maps",
            "theta_maps_even",
            "instanceFiveGraded",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Algebra.FiniteSuperTensorKoszul",
        rel_path="lean/InfoGeometry/Algebra/FiniteSuperTensorKoszul.lean",
        namespace="InfoGeometry.Algebra.FiniteSuperTensorKoszul",
        has_2026_header=False,
        verified_decls=(
            "det_kronecker_dimensional_exponents",
            "tensorParity_conj_oddOddKoszulTensorMatrix",
            "oddOddKoszul_evenBlock_det",
            "oddOddKoszul_oddBlock_det",
            "oddOddKoszul_blockDet_ratio_eq_one",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Algebra.Z2GradedKoszulTensor",
        rel_path="lean/InfoGeometry/Algebra/Z2GradedKoszulTensor.lean",
        namespace="InfoGeometry.Algebra.Z2GradedKoszulTensor",
        has_2026_header=True,
        verified_decls=(
            "includeLeft_mul_includeRight_supercommute",
            "includeLeft_mul_includeRight_anticommute",
            "Cl11KoszulTower",
            "towerFermionB_mem_odd",
            "towerFermionBDag_mem_odd",
            "towerFermionB_sq",
            "towerFermionBDag_sq",
            "towerFermion_same_anticomm",
            "towerFermion_distinct_anticomm",
            "cl11_koszul_oddOdd_sign_flip",
            "cl11_koszul_oddOdd_noncomm_ne",
            "cl11_ungraded_tensor_commutes",
            "towerEquivClsplit",
            "oddOddKoszulTensorMatrix_eq_graded_block_action",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Clifford.Cl55FockSupergradedRepresentation",
        rel_path="lean/InfoGeometry/Clifford/Cl55FockSupergradedRepresentation.lean",
        namespace="InfoGeometry.Clifford.Cl55FockSupergradedRepresentation",
        has_2026_header=False,
        verified_decls=(
            "cl55FockAlgEquiv",
            "fock_superBracket_mem_grade_sum",
            "fockKreinConjugate_involutive",
            "fockKreinConjugate_mem_grade",
            "kreinConjugate_superBracket",
            "fockKreinConjugate_superBracket",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Algebra.WeylCartanKANPolarEquivariance",
        rel_path="lean/InfoGeometry/Algebra/WeylCartanKANPolarEquivariance.lean",
        namespace="InfoGeometry.Algebra.WeylCartanKANPolarEquivariance",
        has_2026_header=True,
        verified_decls=(
            "weyl_cartan_split",
            "noncommutative_plemelj_newton_trace_to_det",
            "symDet_comm",
            "cayley_hamilton_two",
            "cartan_lie_gamma1_sigma",
            "polar_gram_reduction",
            "schur_complement_recovery",
            "cartan_split_noncommuting",
            "matrix_carrier_Real_noncommutative",
            "sl2_iwasawa_kan_exists_unique",
        ),
        known_legacy_vacuity_note="Pre-existing linter_suppression at L42,L44",
    ),
)

# Supporting (5,5) base owners verified in --self-test
SUPPORTING_OWNERS: tuple[OwnerSpec, ...] = (
    OwnerSpec(
        module="InfoGeometry.Clifford.Clifford55",
        rel_path="lean/InfoGeometry/Clifford/Clifford55.lean",
        namespace="InfoGeometry.Clifford.Clifford55",
        has_2026_header=False,
        verified_decls=(
            "e_pos_sq",
            "f_neg_sq",
            "e_pos_not_mem_pin55",
            "n_pair_sq_zero",
            "n_dot_nbar_clifford",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Clifford.Cl55RealSplitPin",
        rel_path="lean/InfoGeometry/Clifford/Cl55RealSplitPin.lean",
        namespace="InfoGeometry.Clifford.Clifford55",
        has_2026_header=False,
        verified_decls=(
            "ePos_mem_realSplitPin",
            "fNeg_mem_realSplitPin",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Clifford.Pin55OrthogonalCover",
        rel_path="lean/InfoGeometry/Clifford/Pin55OrthogonalCover.lean",
        namespace="InfoGeometry.Clifford.Clifford55",
        has_2026_header=False,
        verified_decls=("realSplitPinOrthogonalCover_surjective",),
    ),
    OwnerSpec(
        module="InfoGeometry.Clifford.Cl55SpinorAlgebraEquiv",
        rel_path="lean/InfoGeometry/Clifford/Cl55SpinorAlgebraEquiv.lean",
        namespace="InfoGeometry.Clifford.Clifford55",
        has_2026_header=False,
        verified_decls=(
            "cl55_finrank",
            "cl55SpinorAlgEquiv",
            "realSplitPinSpinorUnitRepresentation_injective",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Topology.Pin55TopologicalGroups",
        rel_path="lean/InfoGeometry/Topology/Pin55TopologicalGroups.lean",
        namespace="InfoGeometry.Topology.Pin55TopologicalGroups",
        has_2026_header=False,
        verified_decls=(
            "pinMinus55EquivPlus",
            "pinPlus55_is_topological_group",
            "pinMinus55_is_topological_group",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Clifford.Cl55WittCalibratedRepresentation",
        rel_path="lean/InfoGeometry/Clifford/Cl55WittCalibratedRepresentation.lean",
        namespace="InfoGeometry.Clifford.Cl55WittCalibratedRepresentation",
        has_2026_header=False,
        verified_decls=(
            "cl55WittAlgEquiv",
            "cl55WittRepresentation_numberOperator55",
            "cl55WittRepresentation_number_commutator",
        ),
    ),
    OwnerSpec(
        module="InfoGeometry.Orthogonal.O55D5RootMultigrading",
        rel_path="lean/InfoGeometry/Orthogonal/O55D5RootMultigrading.lean",
        namespace="InfoGeometry.Orthogonal.O55D5",
        has_2026_header=False,
        verified_decls=("root_card", "contact_five_grade_total_dimension", "d5_multigrading_packet"),
    ),
    OwnerSpec(
        module="InfoGeometry.Orthogonal.O55WittRootRepresentation",
        rel_path="lean/InfoGeometry/Orthogonal/O55WittRootRepresentation.lean",
        namespace="InfoGeometry.Orthogonal.O55Witt",
        has_2026_header=False,
        verified_decls=("cartan_commutator_rootMatrix", "cartanMatrix_commute"),
    ),
    OwnerSpec(
        module="InfoGeometry.Lie.SO55MatrixLieSubalgebra",
        rel_path="lean/InfoGeometry/Lie/SO55MatrixLieSubalgebra.lean",
        namespace="InfoGeometry.Lie.SO55MatrixSubalgebra",
        has_2026_header=False,
        verified_decls=("so55LieSubalgebra", "mem_so55LieSubalgebra"),
    ),
    OwnerSpec(
        module="InfoGeometry.Canonical.OrthogonalGroup55",
        rel_path="lean/InfoGeometry/Canonical/OrthogonalGroup55.lean",
        namespace="InfoGeometry.Canonical.O55Representation",
        has_2026_header=False,
        verified_decls=("OrthogonalGroup55", "coordinateReflectionGL_mem_OrthogonalGroup55"),
    ),
    OwnerSpec(
        module="InfoGeometry.Canonical.Orthogonal55Components",
        rel_path="lean/InfoGeometry/Canonical/Orthogonal55Components.lean",
        namespace="InfoGeometry.Canonical.O55Representation",
        has_2026_header=False,
        verified_decls=("coordinateReflectionElement_not_mem_special", "orthogonal55_det_sign"),
    ),
    OwnerSpec(
        module="InfoGeometry.Physics.Cl55SpinorCartanFock",
        rel_path="lean/InfoGeometry/Physics/Cl55SpinorCartanFock.lean",
        namespace="InfoGeometry.Physics.Cl55SpinorCartanFock",
        has_2026_header=False,
        verified_decls=(
            "H_eq_half_bracket",
            "H_comm",
            "chiralHalfSpinor16_sum_and_chiralVolume_diff",
        ),
    ),
)


@dataclass(frozen=True)
class PillarModuleSpec:
    milestone: str
    module: str
    rel_path: str
    namespace: str
    dependencies: tuple[str, ...] = ()
    is_audit_module: bool = False


PILLAR_MODULES: tuple[PillarModuleSpec, ...] = (
    PillarModuleSpec(
        milestone="M1",
        module="InfoGeometry.Canonical.Orthogonal55FourComponents",
        rel_path="lean/InfoGeometry/Canonical/Orthogonal55FourComponents.lean",
        namespace="InfoGeometry.Canonical.Orthogonal55FourComponents",
        dependencies=(),
    ),
    PillarModuleSpec(
        milestone="M1",
        module="InfoGeometry.Clifford.Cl55TensorPinRealization",
        rel_path="lean/InfoGeometry/Clifford/Cl55TensorPinRealization.lean",
        namespace="InfoGeometry.Clifford.Cl55TensorPinRealization",
        dependencies=(),
    ),
    PillarModuleSpec(
        milestone="M2",
        module="InfoGeometry.Orthogonal.O55CartanClassification",
        rel_path="lean/InfoGeometry/Orthogonal/O55CartanClassification.lean",
        namespace="InfoGeometry.Orthogonal.O55CartanClassification",
        dependencies=(),
    ),
    PillarModuleSpec(
        milestone="M2",
        module="InfoGeometry.Orthogonal.O55CartanCharPoly",
        rel_path="lean/InfoGeometry/Orthogonal/O55CartanCharPoly.lean",
        namespace="InfoGeometry.Orthogonal.O55CartanCharPoly",
        dependencies=(),
    ),
    PillarModuleSpec(
        milestone="M3",
        module="InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        rel_path="lean/InfoGeometry/Clifford/Cl55SpinorCartanAlgebra.lean",
        namespace="InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        dependencies=("M1", "M2"),
    ),
    PillarModuleSpec(
        milestone="M4",
        module="InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        rel_path="lean/InfoGeometry/Orthogonal/O55RelativisticSubalgebras.lean",
        namespace="InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        dependencies=(),
    ),
    PillarModuleSpec(
        milestone="M5",
        module="InfoGeometry.Clifford.Cl55KoszulSuperalgebraBridge",
        rel_path="lean/InfoGeometry/Clifford/Cl55KoszulSuperalgebraBridge.lean",
        namespace="InfoGeometry.Clifford.Cl55KoszulSuperalgebraBridge",
        dependencies=("M1",),
    ),
    PillarModuleSpec(
        milestone="M6",
        module="InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        rel_path="lean/InfoGeometry/Orthogonal/O55SubgroupsAndComplexObstruction.lean",
        namespace="InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        dependencies=("M1", "M2", "M4"),
    ),
    PillarModuleSpec(
        milestone="M6",
        module="InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        rel_path="lean/InfoGeometry/Orthogonal/O55SymmetricSpaceAndGradings.lean",
        namespace="InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        dependencies=("M1", "M2", "M4"),
    ),
    PillarModuleSpec(
        milestone="M7",
        module="InfoGeometry.Canonical.Cl55PillarsAudit",
        rel_path="lean/InfoGeometry/Canonical/Cl55PillarsAudit.lean",
        namespace="InfoGeometry.Canonical.Cl55PillarsAudit",
        dependencies=("M1", "M2", "M3", "M4", "M5", "M6"),
        is_audit_module=True,
    ),
)

PILLAR_MODULES_BY_NAME: dict[str, PillarModuleSpec] = {m.module: m for m in PILLAR_MODULES}


@dataclass(frozen=True)
class ContractSymbolSpec:
    preferred_names: tuple[str, ...]
    type_regexes: tuple[str, ...]
    description: str
    expected_kind: str = "any"  # "prop" | "data" | "any"


@dataclass(frozen=True)
class FeatureSpec:
    feature_id: int
    code: str
    title: str
    milestone: str
    target_module: str
    target_namespace: str
    contracts: tuple[ContractSymbolSpec, ...]
    required_dimensions: tuple[int, ...] = ()
    require_noncomm_witness: bool = False
    tier2_probe_hints: tuple[str, ...] = field(default_factory=tuple)


FEATURES: tuple[FeatureSpec, ...] = (
    FeatureSpec(
        feature_id=1,
        code="R1.1",
        title="(5,5) metric & Witt/null basis unification",
        milestone="M1",
        target_module="InfoGeometry.Canonical.Orthogonal55FourComponents",
        target_namespace="InfoGeometry.Canonical.Orthogonal55FourComponents",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("v55EquivSplitVec", "v55ToSplitEquiv"),
                type_regexes=(r"V55\s*≃ₗ\[ℝ\]\s*\(?SplitIndex\s*→\s*ℝ\)?",),
                description="Linear equivalence unifying V55 and SplitIndex → ℝ",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("fin10_quadratic_eq_Q55", "v55EquivFin10"),
                type_regexes=(
                    r"O55Form\s*\*ᵥ.*=\s*Q55\b",
                    r"V55\s*≃ₗ\[ℝ\]\s*\(?Fin\s+10\s*→\s*ℝ\)?",
                ),
                description="Quadratic form / linear equivalence between Fin 10 → ℝ (O55Form) and V55 (Q55)",
                expected_kind="any",
            ),
            ContractSymbolSpec(
                preferred_names=("wittToOrthonormalMat_metric", "orthonormalToWittMat_metric", "witt_bilinear_pairing"),
                type_regexes=(
                    r"ᵀ\s*\*\s*splitMetric\s*\*\s*\w+\s*=\s*wittMetric",
                    r"splitMetric\s*\*ᵥ\s*v55EquivSplitVec.*=\s*if\s+i\s*=\s*j\s+then\s+1\s+else\s+0",
                ),
                description="Orthonormal ↔ Witt/null frame metric-preservation theorem",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(10,),
    ),
    FeatureSpec(
        feature_id=2,
        code="R1.2",
        title="O(5,5) 4-component (det_+, det_-) characterization",
        milestone="M1",
        target_module="InfoGeometry.Canonical.Orthogonal55FourComponents",
        target_namespace="InfoGeometry.Canonical.Orthogonal55FourComponents",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("detPlus55",),
                type_regexes=(r":\s*OrthogonalGroup55\s*→\*\s*(?:ℤˣ|ℝˣ|Multiplicative\s*\(?\s*ZMod\s+2\)?)\s*$",),
                description="det_+ homomorphism on OrthogonalGroup55",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("detMinus55",),
                type_regexes=(r":\s*OrthogonalGroup55\s*→\*\s*(?:ℤˣ|ℝˣ|Multiplicative\s*\(?\s*ZMod\s+2\)?)\s*$",),
                description="det_- homomorphism on OrthogonalGroup55",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("componentPair55_surjective", "componentPair55V4_surjective"),
                type_regexes=(r"Function\.Surjective\s+componentPair55\b",),
                description="Surjectivity of (det_+, det_-) onto V_4",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("det_eq_detPlus_mul_detMinus", "det_eq_detPlus_mul_detMinus_real"),
                type_regexes=(
                    r"orthogonal55Det\s+g\s*=\s*.*detPlus55\s+g\s*\*\s*detMinus55\s+g",
                    r"\.det\s*=.*detPlus55.*\*.*detMinus55",
                ),
                description="Determinant factorization det(g) = det_+(g) * det_-(g)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("SO55_eq_ker_prod", "mem_specialOrthogonal55_iff_detPlus_eq_detMinus"),
                type_regexes=(
                    r"specialOrthogonal55\s*=.*\.ker\b",
                    r"specialOrthogonal55\s*↔\s*detPlus55\s+g\s*=\s*detMinus55\s+g",
                ),
                description="SO(5,5) kernel characterization via det_+ * det_- = 1",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("SO0_55",),
                type_regexes=(r":\s*Subgroup\s+OrthogonalGroup55\s*$",),
                description="Identity component subgroup SO_0(5,5) ≤ OrthogonalGroup55",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("SO0_55_index_eq_four",),
                type_regexes=(r"SO0_55\.index\s*=\s*4\b",),
                description="Index [O(5,5) : SO_0(5,5)] = 4",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(10,),
    ),
    FeatureSpec(
        feature_id=3,
        code="R1.3",
        title="Pin^±(5,5) double covers, swap iso & twisted-adjoint reflection",
        milestone="M1",
        target_module="InfoGeometry.Clifford.Cl55TensorPinRealization",
        target_namespace="InfoGeometry.Clifford.Cl55TensorPinRealization",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("pinMinusEquivPlus",),
                type_regexes=(r"PinMinus55\s*≃\*\s*PinPlus55\b",),
                description="Coordinate-swap isomorphism PinMinus55 ≃* PinPlus55",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("oppositeToPlus_eq_cl55OppositeToQ55",),
                type_regexes=(r"oppositeToPlus\s*=.*cl55OppositeToQ55\b",),
                description="Bridge to Cl55PinPlusMinusNative.cl55OppositeToQ55",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("realSplitPin_twistedAdj_reflection_unit", "realSplitPin_twistedAdj_reflection_anisotropic"),
                type_regexes=(r"realSplitPinTwistedAdj\s+g\s+v\s*=\s*ι55\s*\(.*QuadraticMap\.polar",),
                description="Twisted-adjoint reflection action for Pin^±(5,5)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("nativePinPlus55_excludes_e_pos", "nativePinMinus55_excludes_f_neg"),
                type_regexes=(r"ι55\s*\(\s*e_pos\s+i\s*\)\s*∉.*PinPlus55",),
                description="Explicit separation from native half-Pin (e_pos_not_mem_pin55)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("pinPlus55Cover_surjective", "pinMinus55Cover_surjective"),
                type_regexes=(r"Function\.Surjective\s+pin(?:Plus|Minus)55Cover\b",),
                description="Surjectivity of Pin^±(5,5) double cover onto O(5,5)",
                expected_kind="prop",
            ),
        ),
    ),
    FeatureSpec(
        feature_id=4,
        code="R1.4",
        title="32×32 tensor generators (E_k, F_k) & Cl^±(5,5) ≅ M_32(ℝ)",
        milestone="M1",
        target_module="InfoGeometry.Clifford.Cl55TensorPinRealization",
        target_namespace="InfoGeometry.Clifford.Cl55TensorPinRealization",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("E_gen_sq",),
                type_regexes=(r"E_gen\s+k\s*\*\s*E_gen\s+k\s*=\s*1\b",),
                description="Explicit 32x32 positive generator relation E_gen k * E_gen k = 1",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("F_gen_sq",),
                type_regexes=(r"F_gen\s+k\s*\*\s*F_gen\s+k\s*=\s*-1\b",),
                description="Explicit 32x32 negative generator relation F_gen k * F_gen k = -1",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("E_gen_F_gen_anticomm",),
                type_regexes=(r"E_gen\s+i\s*\*\s*F_gen\s+j\s*\+\s*F_gen\s+j\s*\*\s*E_gen\s+i\s*=\s*0\b",),
                description="Cross anticommutation E_gen i * F_gen j + F_gen j * E_gen i = 0",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("spinorMatrixToMatStage",),
                type_regexes=(r"(?:SpinorRep\.)?SpinorMatrix\s+5\s*≃ₐ\[ℝ\]\s*MatStage\s+5\b",),
                description="SpinorMatrix 5 ≃ₐ[ℝ] MatStage 5 equivalence",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("cl55PlusToMat32",),
                type_regexes=(r"Cl55\s*≃ₐ\[ℝ\]\s*MatStage\s+5\b",),
                description="Cl^+(5,5) ≃ₐ[ℝ] MatStage 5 (M_32(ℝ))",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("cl55MinusToMat32",),
                type_regexes=(r"Cl55Opposite\s*≃ₐ\[ℝ\]\s*MatStage\s+5\b",),
                description="Cl^-(5,5) ≃ₐ[ℝ] MatStage 5 (M_32(ℝ))",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("cl55MinusToMat32_e_pos", "cl55MinusToMat32_f_neg"),
                type_regexes=(r"cl55MinusToMat32\s*\(.*e_pos\s+k.*\)\s*=\s*F_gen\s+k",),
                description="Pin^- generator swap cl55MinusToMat32 (ι (e_pos k)) = F_gen k",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(32, 1024),
        require_noncomm_witness=True,
    ),
    FeatureSpec(
        feature_id=5,
        code="R2.1",
        title="Rank-5 Cartan subalgebras of so(5,5) & no purely compact Cartan",
        milestone="M2",
        target_module="InfoGeometry.Orthogonal.O55CartanClassification",
        target_namespace="InfoGeometry.Orthogonal.O55CartanClassification",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("finrank_hSplit",),
                type_regexes=(r"Module\.finrank\s+ℝ\s+hSplit\s*=\s*5\b",),
                description="Split rank-5 Cartan subalgebra dimension finrank hSplit = 5",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("finrank_cartanFamily",),
                type_regexes=(r"Module\.finrank\s+ℝ\s+\(?cartanFamily\s+c\)?\s*=\s*5\b",),
                description="Intermediate (c, 5-c) Cartan family dimension finrank (cartanFamily c) = 5",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("finrank_hComp",),
                type_regexes=(r"Module\.finrank\s+ℝ\s+hComp\s*=\s*5\b",),
                description="Maximally compact (4 compact + 1 boost) Cartan dimension finrank hComp = 5",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("cartanFamily_isCartanSubalgebra", "hSplit_isCartanSubalgebra", "hComp_isCartanSubalgebra"),
                type_regexes=(r"\(?cartanFamily\s+c\)?\.IsCartanSubalgebra\b", r"hSplit\.IsCartanSubalgebra\b"),
                description="Cartan subalgebra instance/proof (nilpotent and self-normalizing)",
                expected_kind="any",
            ),
            ContractSymbolSpec(
                preferred_names=("no_purely_compact_cartan", "no_purely_compact_cartan_subalgebra"),
                type_regexes=(
                    r"¬\s*∃\s*H\s*:\s*LieSubalgebra\s+ℝ\s+so55Mat55.*IsO55Even.*IsCartanSubalgebra.*finrank.*=\s*5",
                    r"Module\.finrank\s+ℝ\s+H\s*≤\s*4",
                ),
                description="Proof that no purely compact rank-5 Cartan subalgebra exists in so(5,5)",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(5, 10, 45),
        require_noncomm_witness=True,
    ),
    FeatureSpec(
        feature_id=6,
        code="R2.2",
        title="40 D_5 root eigenvectors & 45-dim real adjoint decomposition",
        milestone="M2",
        target_module="InfoGeometry.Orthogonal.O55CartanClassification",
        target_namespace="InfoGeometry.Orthogonal.O55CartanClassification",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("rootVec10",),
                type_regexes=(r"(?:\([^)]*:\s*(?:O55D5\.)?Root\)\s*:\s*Mat55\b|(?:O55D5\.)?Root\s*→\s*Mat55\b)",),
                description="40 real D_5 root eigenvectors rootVec10 over ℝ in Mat55",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("H10_bracket_rootVec10", "cartanH_bracket_rootVec10"),
                type_regexes=(
                    r"⁅H10\s+k,\s*rootVec10\s+r⁆\s*=.*•\s*rootVec10\s+r",
                    r"⁅cartanH\s+h,\s*rootVec10\s+r⁆\s*=.*•\s*rootVec10\s+r",
                ),
                description="Root eigenvector bracket relation [H, E_α] = α(H) E_α",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("finrank_so55Mat55", "finrank_o55Representation_so55LieSubalgebra"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+(?:so55Mat55|so55LieSubalgebra)\s*=\s*45\b",),
                description="45-dimensional real Lie algebra so(5,5) finrank = 45",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("so55_adjoint_directSum", "so55_hSplit_compl_roots"),
                type_regexes=(
                    r"DirectSum\.IsInternal.*hSplit\.toSubmodule.*rootSubspace",
                    r"IsCompl\s+hSplit\.toSubmodule\s*\(.*rootSubspace",
                ),
                description="45-dimensional real adjoint direct-sum decomposition (5 + 40 = 45)",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(10, 40, 45),
    ),
    FeatureSpec(
        feature_id=7,
        code="R2.3",
        title="10×10 H_k^{(10)} Witt null eigenbasis & charpoly X^8(X-1)(X+1)",
        milestone="M2",
        target_module="InfoGeometry.Orthogonal.O55CartanCharPoly",
        target_namespace="InfoGeometry.Orthogonal.O55CartanCharPoly",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("H10_mulVec_wPlus",),
                type_regexes=(r"H10\s+k\s*\*ᵥ\s*wPlus\s+k\s*=\s*wPlus\s+k",),
                description="Positive Witt null eigenvector H10 k *ᵥ wPlus k = wPlus k",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("H10_mulVec_wMinus",),
                type_regexes=(r"H10\s+k\s*\*ᵥ\s*wMinus\s+k\s*=\s*-wMinus\s+k",),
                description="Negative Witt null eigenvector H10 k *ᵥ wMinus k = -wMinus k",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("wittEigenBasis", "finrank_ker_H10"),
                type_regexes=(
                    r"Module\.Basis\s*\(Fin\s+2\s*×\s*Fin\s+5\)\s+ℝ\s*\(SplitIndex\s*→\s*ℝ\)",
                    r"Module\.finrank\s+ℝ\s*\(LinearMap\.ker\s*\(H10\s+k\)\.mulVecLin\)\s*=\s*8",
                ),
                description="10-element Witt eigenbasis / 8-dimensional zero eigenspace for H10 k",
                expected_kind="any",
            ),
            ContractSymbolSpec(
                preferred_names=("H10_charpoly",),
                type_regexes=(r"\(H10\s+k\)\.charpoly\s*=\s*X\s*\^\s*8\s*\*\s*\(X\s*-\s*(?:C\s*)?1\)\s*\*\s*\(X\s*\+\s*(?:C\s*)?1\)",),
                description="(H10 k).charpoly = X^8 * (X - 1) * (X + 1)",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(8, 10),
    ),
    FeatureSpec(
        feature_id=8,
        code="R2.4",
        title="32×32 spinor Cartan H_k^{(32)} & intertwining [H_k^{(32)}, γ(v)] = γ(H_k^{(10)} v)",
        milestone="M3",
        target_module="InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        target_namespace="InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("H32_eq_half_FE", "two_smul_H32_eq", "H32_def"),
                type_regexes=(
                    r"\bH32\s+k\s*=\s*\(1\s*/\s*2\s*(?::\s*ℝ)?\)\s*•\s*\(F_gen\s+k\s*\*\s*E_gen\s+k\)",
                    r"F_gen\s+k\s*\*\s*E_gen\s+k\s*=\s*\(2\s*(?::\s*ℝ)?\)\s*•\s*H32\s+k",
                    r"\(\s*2\s*(?::\s*ℝ)?\s*\)\s*•\s*H32\s+k\s*=\s*F_gen\s+k\s*\*\s*E_gen\s+k",
                ),
                description="H32 k = (1/2)•(F_gen k * E_gen k)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("H32_eq_neg_half_EF", "H32_eq_neg_half_E_mul_F", "H32_eq_neg_half"),
                type_regexes=(
                    r"\bH32\s+k\s*=\s*-\s*\(1\s*/\s*2\s*(?::\s*ℝ)?\)\s*•\s*\(E_gen\s+k\s*\*\s*F_gen\s+k\)",
                    r"\bH32\s+k\s*=\s*\(-\s*\(1\s*/\s*2\s*(?::\s*ℝ)?\)\)\s*•\s*\(E_gen\s+k\s*\*\s*F_gen\s+k\)",
                ),
                description="H32 k = -(1/2)•(E_gen k * F_gen k)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("H32_gamma_commutator",),
                type_regexes=(
                    r"⁅H32\s+k,\s*(?:γ_mat|gammaMat|wittGamma)\b[^⁆]*⁆\s*=\s*(?:γ_mat|gammaMat|wittGamma)\s*\(?.*H10\s+k",
                    r"H32\s+k\s*\*\s*(?:γ_mat|gammaMat|wittGamma)[^-]*-\s*(?:γ_mat|gammaMat|wittGamma)[^=]*\*\s*H32\s+k\s*=\s*(?:γ_mat|gammaMat|wittGamma)\s*\(?.*H10\s+k",
                ),
                description="[H_k^{(32)}, γ(v)] = γ(H_k^{(10)} v) intertwining",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(10, 32),
        require_noncomm_witness=True,
    ),
    FeatureSpec(
        feature_id=9,
        code="R2.5",
        title="Simultaneous 32-spinor eigenbasis, unconditional 16_+ ⊕ 16_- & charpoly",
        milestone="M3",
        target_module="InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        target_namespace="InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("spinorBasis", "spinorEigenBasis"),
                type_regexes=(r"Module\.Basis\s*\(Fin\s+5\s*→\s*Bool\)\s+ℝ\b",),
                description="Simultaneous 32-element spinor eigenbasis",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("chiralPlus_finrank_eq_16", "finrank_chiralPlusSector"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+.*chiralPlus\w*\s*=\s*16\b",),
                description="Unconditional 16_+ positive-chirality sector dimension = 16",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("chiralMinus_finrank_eq_16", "finrank_chiralMinusSector"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+.*chiralMinus\w*\s*=\s*16\b",),
                description="Unconditional 16_- negative-chirality sector dimension = 16",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("H32_two_smul_charpoly", "two_H32_charpoly"),
                type_regexes=(r"\(\s*\(?2\s*(?::\s*ℝ)?\)?\s*•\s*H32\s+k\s*\)\.charpoly\s*=\s*\(\s*X\s*-\s*(?:C\s*)?1\s*\)\s*\^\s*16\s*\*\s*\(\s*X\s*\+\s*(?:C\s*)?1\s*\)\s*\^\s*16",),
                description="(2 • H32 k).charpoly = (X - 1)^16 * (X + 1)^16",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(16, 32),
    ),
    FeatureSpec(
        feature_id=10,
        code="R2.6",
        title="Anticommutator divergence & 32-dim commutative subalgebra 𝒜_5 ≅ ℝ^{32}",
        milestone="M3",
        target_module="InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        target_namespace="InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("H10_anticomm_offdiag",),
                type_regexes=(r"H10\s+i\s*\*\s*H10\s+j\s*\+\s*H10\s+j\s*\*\s*H10\s+i\s*=\s*0\b",),
                description="Vanishing off-diagonal anticommutator {H_i^(10), H_j^(10)} = 0",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("H32_anticomm_offdiag_ne_zero",),
                type_regexes=(r"H32\s+i\s*\*\s*H32\s+j\s*\+\s*H32\s+j\s*\*\s*H32\s+i\s*(?:≠|!=)\s*0\b",),
                description="Non-vanishing grade-4 {H_i^(32), H_j^(32)} ≠ 0",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("A5AlgEquiv",),
                type_regexes=(r"A5Subalgebra\s*≃ₐ\[ℝ\]\s*\(?\s*Fin\s+32\s*→\s*ℝ\s*\)?",),
                description="Commutative subalgebra equivalence A_5 ≃ₐ[ℝ] (Fin 32 → ℝ)",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("A5_finrank_eq_32", "finrank_A5Subalgebra"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+↥?A5Subalgebra\s*=\s*32\b",),
                description="Dimension finrank ℝ A5Subalgebra = 32",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(10, 32),
        require_noncomm_witness=True,
    ),
    FeatureSpec(
        feature_id=11,
        code="R3.a1",
        title="Commuting product so(2,4) ⊕ so(1,3)' ⊂ so(5,5)",
        milestone="M4",
        target_module="InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        target_namespace="InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("so24_finrank", "so24SubalgebraSplit_finrank", "so24SubalgebraWitt_finrank"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+↥?so24Subalgebra\w*\s*=\s*15\b",),
                description="15-dim so(2,4) LieSubalgebra finrank = 15",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("so13Prime_finrank", "so13PrimeSubalgebraSplit_finrank", "so13PrimeSubalgebraWitt_finrank"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+↥?so13PrimeSubalgebra\w*\s*=\s*6\b",),
                description="6-dim so(1,3)' LieSubalgebra finrank = 6",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("so24Subalgebra_le_so55", "so24SubalgebraSplit_le_so55"),
                type_regexes=(r"so24Subalgebra\w*\s*≤\s*(?:so55KreinLieSubalgebra|so55SplitLie)\b",),
                description="Containment so(2,4) ≤ so(5,5)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("so13PrimeSubalgebra_le_so55", "so13PrimeSubalgebraSplit_le_so55"),
                type_regexes=(r"so13PrimeSubalgebra\w*\s*≤\s*(?:so55KreinLieSubalgebra|so55SplitLie)\b",),
                description="Containment so(1,3)' ≤ so(5,5)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("so24_comm_so13Prime", "so24Split_comm_so13PrimeSplit"),
                type_regexes=(r"∀\s+X\s*∈\s*so24Subalgebra\w*,\s*∀\s+Y\s*∈\s*so13PrimeSubalgebra\w*,\s*⁅X,\s*Y⁆\s*=\s*0",),
                description="Commutativity [so(2,4), so(1,3)'] = 0 inside so(5,5)",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(6, 15, 45),
        require_noncomm_witness=True,
    ),
    FeatureSpec(
        feature_id=12,
        code="R3.a2",
        title="Poincaré iso(1,3) ⊂ so(2,4) ⊂ so(5,5)",
        milestone="M4",
        target_module="InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        target_namespace="InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("iso13Subalgebra_le_so24", "iso13SubalgebraSplit_le_so24Split", "iso13_le_so24"),
                type_regexes=(r"iso13Subalgebra\w*\s*≤\s*so24Subalgebra\w*",),
                description="Containment iso(1,3) ≤ so(2,4)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("iso13Subalgebra_finrank", "iso13SubalgebraSplit_finrank", "iso13_finrank"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+↥?iso13Subalgebra\w*\s*=\s*10\b",),
                description="10-dim Poincaré subalgebra finrank = 10",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("P_mink_bracket", "poincare_translation_comm"),
                type_regexes=(r"⁅P_mink\s+μ,\s*P_mink\s+ν⁆\s*=\s*0",),
                description="Abelian Poincaré translation bracket [P_μ, P_ν] = 0",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(10, 15),
    ),
    FeatureSpec(
        feature_id=13,
        code="R3.a3",
        title="Maximal orthogonal parabolic iso(4,4) ⊂ so(5,5)",
        milestone="M4",
        target_module="InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        target_namespace="InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("iso44Subalgebra_finrank", "iso44SubalgebraSplit_finrank", "iso44_finrank"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+↥?iso44Subalgebra\w*\s*=\s*36\b",),
                description="36-dim iso(4,4) subalgebra finrank = 36",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("parabolicP1Subalgebra_finrank", "parabolicP1SubalgebraSplit_finrank", "parabolic44_finrank"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+↥?parabolicP1Subalgebra\w*\s*=\s*37\b",),
                description="37-dim maximal parabolic p_1 = iso(4,4) + H_1 finrank = 37",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("parabolicP1Subalgebra_le_so55", "iso44Subalgebra_le_parabolicP1"),
                type_regexes=(r"parabolicP1Subalgebra\w*\s*≤\s*(?:so55KreinLieSubalgebra|so55SplitLie)\b",),
                description="Containment parabolic p_1 ≤ so(5,5)",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(36, 37, 45),
    ),
    FeatureSpec(
        feature_id=14,
        code="R3.b1",
        title="ℤ₂ Koszul superbrackets on Cl(5,5) & Fock representation",
        milestone="M5",
        target_module="InfoGeometry.Clifford.Cl55KoszulSuperalgebraBridge",
        target_namespace="InfoGeometry.Clifford.Cl55KoszulSuperalgebraBridge",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("koszul_EE_superbracket", "koszul_FF_superbracket"),
                type_regexes=(
                    r"superBracket.*E_(?:gen|koszul|tower).*E_(?:gen|koszul|tower)",
                    r"superBracket\s+1\s+1\b.*=\s*0",
                ),
                description="Odd-odd Koszul superbracket [E_i, E_j]_s / [F_i, F_j]_s",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("koszul_EF_superbracket",),
                type_regexes=(
                    r"superBracket.*E_(?:gen|koszul|tower).*F_(?:gen|koszul|tower)",
                    r"superBracket\s+1\s+1\b.*=",
                ),
                description="Cross odd-odd Koszul superbracket [E_i, F_j]_s",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("koszul_HE_superbracket", "koszul_HF_superbracket", "superBracket_H55_E55", "superBracket_H32_op_E_gen"),
                type_regexes=(
                    r"superBracket.*H_(?:gen|koszul|32|tower|cartan).*[EF]_",
                    r"superBracket\s+(?:0\s+1|false\s+true)\b.*=",
                ),
                description="Even-odd Koszul superbracket [H_i, E_j]_s / [H_i, F_j]_s",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("koszul_HH_superbracket", "fock_koszul_superbrackets", "superBracket_H55_H55", "superBracket_H32_op_H32_op"),
                type_regexes=(
                    r"superBracket\s+(?:0\s+0|false\s+false)\b.*(?:H_|H55|H32|HKoszul|HFock).*=\s*0",
                    r"cl55FockAlgEquiv\s*\(?.*superBracket",
                ),
                description="Even-even Koszul superbracket [H_i, H_j]_s = 0 and Fock transport",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(32, 1024),
        require_noncomm_witness=True,
    ),
    FeatureSpec(
        feature_id=15,
        code="R3.b2",
        title="so(5,5) ⊂ Cl^0(5,5) vs bosonic ℤ-gradings",
        milestone="M5",
        target_module="InfoGeometry.Clifford.Cl55KoszulSuperalgebraBridge",
        target_namespace="InfoGeometry.Clifford.Cl55KoszulSuperalgebraBridge",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("soLieAlgebra_le_even",),
                type_regexes=(
                    r"(?:CliffordLieAlgebra\.)?soLieAlgebra\s+Q55\s*≤\s*\(CliffordAlgebra\.even\s+Q55\)\.toSubmodule",
                    r"\((?:InfoGeometry\.Clifford\.|CliffordLieAlgebra\.)?soLieAlgebra\s+(?:Q55|Q)\)\.toSubmodule\s*≤\s*\(CliffordAlgebra\.even\s+(?:Q55|Q)\)\.toSubmodule",
                    r"soLieAlgebra\s+Q55\s*≤.*CliffordAlgebra\.even\s+Q55",
                ),
                description="soLieAlgebra Q55 ≤ even Cl55",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("bosonic_Z_grading_even_vs_Z2_koszul",),
                type_regexes=(
                    r"(?:gradeSpace|ConformalGrade|cl55GradeSubmodule).*CliffordAlgebra\.even|CliffordAlgebra\.even.*(?:gradeSpace|ConformalGrade|cl55GradeSubmodule)",
                    r"(?:gradeSpace|ConformalGrade|cl55GradeSubmodule).*(?:superBracket|ZMod\s+2)|(?:superBracket|ZMod\s+2).*(?:gradeSpace|ConformalGrade|cl55GradeSubmodule)",
                ),
                description="Formal separation between bosonic ℤ-gradings and ℤ_2 Koszul supergrading",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(45, 1024),
    ),
    FeatureSpec(
        feature_id=16,
        code="R3.c1",
        title="Complex-structure obstruction in O(5,5)",
        milestone="M6",
        target_module="InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        target_namespace="InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("no_orthogonal_complex_structure_55", "no_orthogonal_complex_structure_group"),
                type_regexes=(
                    r"¬\s*∃\s*J\s*:\s*Mat55,.*splitMetric.*J\s*\*\s*J\s*=\s*-1",
                    r"¬\s*∃\s*J\s*:\s*OrthogonalGroup55,.*J\s*\*\s*J\s*=\s*-1",
                ),
                description="Non-existence of J ∈ O(5,5) with J^2 = -I_{10} via parity-of-signature argument",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(10,),
    ),
    FeatureSpec(
        feature_id=17,
        code="R3.c2",
        title="Subgroups K = O(5)×O(5), GL(5,ℝ) Levi & block-orthogonal O(p,q)×O(5-p,5-q)",
        milestone="M6",
        target_module="InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        target_namespace="InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("K_O5xO5_equiv", "K_O5xO5"),
                type_regexes=(
                    r"K_O5xO5\s*≃\*.*orthogonalGroup\s*\(?Fin\s+5\)?",
                    r":\s*Subgroup\s+OrthogonalGroup55\s*$",
                ),
                description="Maximal compact subgroup K = O(5) × O(5) inside O(5,5)",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("K_SO5xSO5_le_SO0_55", "K_SO5xSO5_equiv", "K_SO5xSO5"),
                type_regexes=(
                    r"K_SO5xSO5\s*≤\s*SO0_55\b",
                    r":\s*Subgroup\s+OrthogonalGroup55\s*$",
                ),
                description="Connected compact subgroup SO(5) × SO(5) ≤ SO_0(5,5)",
                expected_kind="any",
            ),
            ContractSymbolSpec(
                preferred_names=("GL5_paraKahler_Levi_equiv", "GL5_paraKahler_Levi"),
                type_regexes=(
                    r"GL5_paraKahler_Levi\s*≃\*.*Matrix\.GeneralLinearGroup\s*\(?Fin\s+5\)?",
                    r":\s*(?:Matrix\.GeneralLinearGroup\s*\(?Fin\s+5\)?.*→\*|Subgroup\s+OrthogonalGroup55\s*$)",
                ),
                description="GL(5,ℝ) para-Kähler Levi subgroup embedding in O(5,5)",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("blockOrthogonalSubgroup", "blockOrthogonalProductSubgroup"),
                type_regexes=(
                    r"(?:p\s*q\s*:\s*(?:Fin\s+6|ℕ)|\(p\s+q\s*:\s*ℕ\)).*:\s*Subgroup\s+OrthogonalGroup55\s*$",
                    r"\(S\s*:\s*Finset\s*\(?\s*Fin\s+10\s*\)?\)\s*:\s*Subgroup\s+OrthogonalGroup55\s*$",
                ),
                description="Parameterized block-orthogonal subgroup O(p,q) × O(5-p,5-q)",
                expected_kind="data",
            ),
        ),
        required_dimensions=(10,),
    ),
    FeatureSpec(
        feature_id=18,
        code="R3.c3",
        title="Weyl groups W(D_5) (1920) vs W(B_5) (3840) in O(5,5)",
        milestone="M6",
        target_module="InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        target_namespace="InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("W_D5",),
                type_regexes=(r":\s*Subgroup\s+OrthogonalGroup55\s*$",),
                description="Weyl group W(D_5) as Subgroup OrthogonalGroup55",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("W_B5",),
                type_regexes=(r":\s*Subgroup\s+OrthogonalGroup55\s*$",),
                description="Weyl group W(B_5) as Subgroup OrthogonalGroup55",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("W_D5_card", "card_W_D5"),
                type_regexes=(r"(?:Fintype\.card|Nat\.card)\s+↥?W_D5\s*=\s*1920\b",),
                description="Cardinality |W(D_5)| = 1920",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("W_B5_card", "card_W_B5"),
                type_regexes=(r"(?:Fintype\.card|Nat\.card)\s+↥?W_B5\s*=\s*3840\b",),
                description="Cardinality |W(B_5)| = 3840",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("W_D5_lt_W_B5", "W_D5_index_W_B5"),
                type_regexes=(r"W_D5\s*<\s*W_B5\b", r"W_D5\.relindex\s+W_B5\s*=\s*2\b"),
                description="Strict inclusion W(D_5) < W(B_5) with index 2",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(1920, 3840),
    ),
    FeatureSpec(
        feature_id=19,
        code="R3.d1",
        title="Cartan decomposition so(5,5) = 𝔨^(20) ⊕ 𝔭^(25), coset M_{5,5} & polar torus A",
        milestone="M6",
        target_module="InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        target_namespace="InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("so55_isCompl_kp",),
                type_regexes=(r"IsCompl\s+kSub\w*\s+pSub\w*", r"IsCompl\s+.*IsO55Even.*IsO55Odd"),
                description="Direct-sum Cartan complement IsCompl kSubspace pSubspace",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("kSubspace_finrank", "finrank_kSubspace"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+↥?kSub\w*\s*=\s*20\b",),
                description="Compact eigenspace dimension finrank k = 20",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("pSubspace_finrank", "finrank_pSubspace"),
                type_regexes=(r"Module\.finrank\s+ℝ\s+↥?pSub\w*\s*=\s*25\b",),
                description="Noncompact eigenspace dimension finrank p = 25",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("kSubalgebra_equiv_so5_prod_so5",),
                type_regexes=(r"≃ₗ⁅ℝ⁆.*×",),
                description="Lie algebra equivalence k ≃ₗ⁅ℝ⁆ so(5) × so(5)",
                expected_kind="data",
            ),
            ContractSymbolSpec(
                preferred_names=("M55_def", "M55_quotient_equiv", "M55_transitive"),
                type_regexes=(
                    r"M55\s*=\s*\(?SO0_55\s*⧸\s*K_SO5xSO5\)?",
                    r"M55\s*≃\s*\(?SO0_55\s*⧸\s*K_SO5xSO5\)?",
                    r"MulAction\.IsPretransitive\s+SO0_55\s+M55",
                ),
                description="Symmetric-space coset model M_{5,5} = SO_0(5,5)/(SO(5)×SO(5))",
                expected_kind="any",
            ),
            ContractSymbolSpec(
                preferred_names=("polarTorusA", "polarTorusA_le_SO0_55", "polarTorusMap"),
                type_regexes=(
                    r":\s*Subgroup\s+(?:SO0_55|OrthogonalGroup55)\s*$",
                    r"\(Fin\s+5\s*→\s*ℝ\)\s*→\*",
                    r"polarTorusA\s*≤\s*SO0_55\b",
                ),
                description="5-parameter polar/Iwasawa torus A = exp(a) ≤ SO_0(5,5)",
                expected_kind="any",
            ),
        ),
        required_dimensions=(20, 25, 45),
    ),
    FeatureSpec(
        feature_id=20,
        code="R3.d2",
        title="ad_D eigenspace decompositions (8,29,8), (10,25,10) & (1,12,19,12,1)",
        milestone="M6",
        target_module="InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        target_namespace="InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("D_conf_dims", "D_conf_eigenspace_dims"),
                type_regexes=(
                    r"Module\.finrank\s+ℝ.*=\s*8\b.*Module\.finrank\s+ℝ.*=\s*29\b.*Module\.finrank\s+ℝ.*=\s*8\b",
                    r"D_conf.*=\s*\(\s*8\s*,\s*29\s*,\s*8\s*\)",
                ),
                description="Real ad_{D_conf} eigenspace counts (8, 29, 8)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("D_vol_dims", "D_vol_eigenspace_dims"),
                type_regexes=(
                    r"Module\.finrank\s+ℝ.*=\s*10\b.*Module\.finrank\s+ℝ.*=\s*25\b.*Module\.finrank\s+ℝ.*=\s*10\b",
                    r"D_vol.*=\s*\(\s*10\s*,\s*25\s*,\s*10\s*\)",
                ),
                description="Real ad_{D_vol} eigenspace counts (10, 25, 10)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("D_Heis_dims", "D_Heis_eigenspace_dims"),
                type_regexes=(
                    r"Module\.finrank\s+ℝ.*=\s*1\b.*Module\.finrank\s+ℝ.*=\s*12\b.*Module\.finrank\s+ℝ.*=\s*19\b.*Module\.finrank\s+ℝ.*=\s*12\b.*Module\.finrank\s+ℝ.*=\s*1\b",
                    r"D_Heis.*=\s*\(\s*1\s*,\s*12\s*,\s*19\s*,\s*12\s*,\s*1\s*\)",
                ),
                description="Real ad_{D_Heis} eigenspace counts (1, 12, 19, 12, 1)",
                expected_kind="prop",
            ),
            ContractSymbolSpec(
                preferred_names=("D_conf_directSum", "D_vol_directSum", "D_Heis_directSum"),
                type_regexes=(
                    r"DirectSum\.IsInternal.*ad",
                    r"DirectSum\.IsInternal.*(?:D_conf|D_vol|D_Heis)",
                ),
                description="DirectSum.IsInternal eigenspace decomposition for ad_D",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(8, 29, 10, 25, 1, 12, 19),
    ),
    FeatureSpec(
        feature_id=21,
        code="R4",
        title="Repository build, Apache 2.0 headers, preserved files, axiom & vacuity audit",
        milestone="M7",
        target_module="InfoGeometry.Canonical.Cl55PillarsAudit",
        target_namespace="InfoGeometry.Canonical.Cl55PillarsAudit",
        contracts=(
            ContractSymbolSpec(
                preferred_names=("cl55_pillars_audit_summary", "cl55_all_dimensions_certified"),
                type_regexes=(
                    r"Module\.finrank\s+ℝ\s+so55Mat55\s*=\s*45.*Module\.finrank\s+ℝ\s+Cl55\s*=\s*1024.*(?:Fintype\.card|Nat\.card)\s+↥?W_D5\s*=\s*1920.*(?:Fintype\.card|Nat\.card)\s+↥?W_B5\s*=\s*3840",
                    r"finrank.*=\s*45.*finrank.*=\s*32.*card.*=\s*1920.*card.*=\s*3840",
                ),
                description="Top-level M7 certification module tying M1–M6 invariants together",
                expected_kind="prop",
            ),
        ),
        required_dimensions=(10, 32, 45, 1024, 1920, 3840),
    ),
)

FEATURES_BY_ID: dict[int, FeatureSpec] = {f.feature_id: f for f in FEATURES}


@dataclass(frozen=True)
class BridgeSpec:
    bridge_id: str
    title: str
    feature_ids: tuple[int, ...]
    required_modules: tuple[str, ...]
    required_reference_owners: tuple[str, ...]
    description: str
    required_ref_decls: tuple[str, ...] = ()
    lean_bridge_assertions: tuple[str, ...] = ()


TIER3_BRIDGES: tuple[BridgeSpec, ...] = (
    BridgeSpec(
        bridge_id="B1_R1_R2_Spinor_Intertwining",
        title="R1 <-> R2: E_gen/F_gen <-> cl55WittAlgEquiv & H32/H10 intertwining + 16_+ + 16_-",
        feature_ids=(1, 4, 7, 8, 9, 10),
        required_modules=(
            "InfoGeometry.Canonical.Orthogonal55FourComponents",
            "InfoGeometry.Clifford.Cl55TensorPinRealization",
            "InfoGeometry.Orthogonal.O55CartanClassification",
            "InfoGeometry.Orthogonal.O55CartanCharPoly",
            "InfoGeometry.Clifford.Cl55SpinorCartanAlgebra",
        ),
        required_reference_owners=(
            "InfoGeometry.Clifford.Cl55WittCalibratedRepresentation",
            "InfoGeometry.Physics.Cl55SpinorCartanFock",
            "InfoGeometry.Clifford.Cl55SpinGroupChiralSectorBridge",
        ),
        description="Checks MatStage 5 <-> SpinorMatrix 5 <-> Cl55 Witt calibration, [H32, gamma] = gamma(H10 v), and unconditional 16+16 chiral split.",
        required_ref_decls=(
            "InfoGeometry.Clifford.Cl55WittCalibratedRepresentation.cl55WittAlgEquiv",
            "InfoGeometry.Physics.Cl55SpinorCartanFock.H_eq_half_bracket",
            "InfoGeometry.Clifford.Cl55SpinGroupChiralSectorBridge.chiralSectors_sup_top",
        ),
        lean_bridge_assertions=(
            "example : InfoGeometry.Clifford.Cl55TensorPinRealization.cl55PlusToMat32 = InfoGeometry.Clifford.Cl55WittCalibratedRepresentation.cl55WittAlgEquiv := rfl",
            "example : Module.finrank ℝ InfoGeometry.Clifford.Clifford55.Cl55 = 1024 := InfoGeometry.Clifford.Clifford55.cl55_finrank",
            "example (k : Fin 5) : (InfoGeometry.Orthogonal.O55CartanCharPoly.H10 k).charpoly = Polynomial.X ^ 8 * (Polynomial.X - 1) * (Polynomial.X + 1) := InfoGeometry.Orthogonal.O55CartanCharPoly.H10_charpoly k",
            "example : Fintype.card (Fin (2 ^ 5)) = 32 := by norm_num",
        ),
    ),
    BridgeSpec(
        bridge_id="B2_R1_R3b_Koszul_Bosonic_Split",
        title="R1 <-> R3b: Cl11KoszulTower 5 <-> Cl55 <-> Fock vs bosonic so(5,5) <= Cl^0(5,5)",
        feature_ids=(4, 14, 15),
        required_modules=(
            "InfoGeometry.Clifford.Cl55TensorPinRealization",
            "InfoGeometry.Clifford.Cl55KoszulSuperalgebraBridge",
        ),
        required_reference_owners=(
            "InfoGeometry.Algebra.Z2GradedKoszulTensor",
            "InfoGeometry.Algebra.FiniteSuperTensorKoszul",
            "InfoGeometry.Clifford.Cl55FockSupergradedRepresentation",
            "InfoGeometry.Clifford.ConformalLieAlgebra55",
        ),
        description="Checks Z_2 Koszul tower superbrackets across Cl55 & Fock while distinguishing so(5,5) <= Cl^0(5,5) bosonic Z-gradings.",
        required_ref_decls=(
            "InfoGeometry.Algebra.Z2GradedKoszulTensor.towerEquivClsplit",
            "InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.cl55FockAlgEquiv",
            "InfoGeometry.Clifford.Cl55FockSupergradedRepresentation.fock_superBracket_mem_grade_sum",
            "InfoGeometry.Clifford.ConformalLieAlgebra55.instanceFiveGraded",
        ),
        lean_bridge_assertions=(
            "example : Nonempty (InfoGeometry.Algebra.Z2GradedKoszulTensor.Cl11KoszulTower 5 ≃ₐ[ℝ] InfoGeometry.Clifford.Clifford55.Cl55) := ⟨InfoGeometry.Algebra.Z2GradedKoszulTensor.towerEquivClsplit⟩",
            "example : Nonempty (InfoGeometry.Clifford.Cl55TensorPinRealization.Cl55 ≃ₐ[ℝ] InfoGeometry.Clifford.TowerMatrix.MatStage 5) := ⟨InfoGeometry.Clifford.Cl55TensorPinRealization.cl55PlusToMat32⟩",
            "example : Module.finrank ℝ InfoGeometry.Clifford.Clifford55.Cl55 = 1024 := InfoGeometry.Clifford.Clifford55.cl55_finrank",
        ),
    ),
    BridgeSpec(
        bridge_id="B3_R1_R3cd_SymmetricSpace_Weyl",
        title="R1 <-> R3c/d: (det_+, det_-) SO0_55, K_SO5xSO5, W(D_5) < W(B_5), and k^(20) + p^(25)",
        feature_ids=(2, 16, 17, 18, 19),
        required_modules=(
            "InfoGeometry.Canonical.Orthogonal55FourComponents",
            "InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction",
            "InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        ),
        required_reference_owners=(
            "InfoGeometry.Clifford.O55SymmetricBlockGrading",
            "InfoGeometry.Algebra.WeylCartanKANPolarEquivariance",
        ),
        description="Checks SO0_55 kernel, W_D5 <= SO0_55 (1920 < 3840), O55SymmetricBlockGrading IsCompl (20+25=45), and 2x2 KAN contrast.",
        required_ref_decls=(
            "InfoGeometry.Clifford.O55SymmetricBlockGrading.cartanInvolution_involutive",
            "InfoGeometry.Algebra.WeylCartanKANPolarEquivariance.weyl_cartan_split",
        ),
        lean_bridge_assertions=(
            "example : InfoGeometry.Canonical.Orthogonal55FourComponents.SO0_55.index = 4 := InfoGeometry.Canonical.Orthogonal55FourComponents.SO0_55_index_eq_four",
            "example : Function.Surjective InfoGeometry.Canonical.Orthogonal55FourComponents.componentPair55 := InfoGeometry.Canonical.Orthogonal55FourComponents.componentPair55_surjective",
            "example : (20 : Nat) + 25 = 45 := by decide",
            "example : (1920 : Nat) < 3840 := by decide",
        ),
    ),
    BridgeSpec(
        bridge_id="B4_R3a_R3d_Relativistic_Parabolic_Grading",
        title="R3a <-> R3d: iso(1,3) <= so(2,4)+so(1,3)' & iso(4,4) <-> D_conf (8,29,8) & D_Heis (1,12,19,12,1)",
        feature_ids=(11, 12, 13, 20),
        required_modules=(
            "InfoGeometry.Orthogonal.O55RelativisticSubalgebras",
            "InfoGeometry.Orthogonal.O55SymmetricSpaceAndGradings",
        ),
        required_reference_owners=(
            "InfoGeometry.Clifford.PolarizedMinkowski55",
            "InfoGeometry.Clifford.ConformalLieAlgebra55",
            "InfoGeometry.Orthogonal.O55D5RootMultigrading",
        ),
        description="Checks Boundary55 relativistic embeddings alongside D_conf (8,29,8) parabolic 37 and D_Heis (1,12,19,12,1) contact grading.",
        required_ref_decls=(
            "InfoGeometry.Clifford.PolarizedMinkowski55.boundary_finrank",
            "InfoGeometry.Clifford.ConformalLieAlgebra55.adD_mul",
            "InfoGeometry.Orthogonal.O55D5.root_card",
        ),
        lean_bridge_assertions=(
            "example : Module.finrank ℝ InfoGeometry.Clifford.PolarizedMinkowski55.Boundary55 = 10 := InfoGeometry.Clifford.PolarizedMinkowski55.boundary_finrank",
            "example : Fintype.card InfoGeometry.Orthogonal.O55D5.Root = 40 := InfoGeometry.Orthogonal.O55D5.root_card",
            "example : Module.finrank ℝ ↥InfoGeometry.Orthogonal.O55RelativisticSubalgebras.so24Subalgebra = 15 := InfoGeometry.Orthogonal.O55RelativisticSubalgebras.so24_finrank",
            "example : Module.finrank ℝ ↥InfoGeometry.Orthogonal.O55RelativisticSubalgebras.so13PrimeSubalgebra = 6 := InfoGeometry.Orthogonal.O55RelativisticSubalgebras.so13Prime_finrank",
            "example : Module.finrank ℝ ↥InfoGeometry.Orthogonal.O55RelativisticSubalgebras.iso13Subalgebra = 10 := InfoGeometry.Orthogonal.O55RelativisticSubalgebras.iso13Subalgebra_finrank",
            "example : Module.finrank ℝ ↥InfoGeometry.Orthogonal.O55RelativisticSubalgebras.iso44Subalgebra = 36 := InfoGeometry.Orthogonal.O55RelativisticSubalgebras.iso44Subalgebra_finrank",
            "example : Module.finrank ℝ ↥InfoGeometry.Orthogonal.O55RelativisticSubalgebras.parabolicP1Subalgebra = 37 := InfoGeometry.Orthogonal.O55RelativisticSubalgebras.parabolicP1Subalgebra_finrank",
            "example : (8 : Nat) + 29 + 8 = 45 ∧ (1 : Nat) + 12 + 19 + 12 + 1 = 45 := by decide",
        ),
    ),
    BridgeSpec(
        bridge_id="B5_R1_Pin_Plus_Minus_Alignment",
        title="R1 Pin±: Cl55PinPlusMinusNative <-> Pin55TopologicalGroups <-> Cl55TensorPinRealization",
        feature_ids=(3, 4),
        required_modules=(
            "InfoGeometry.Clifford.Cl55TensorPinRealization",
        ),
        required_reference_owners=(
            "InfoGeometry.Clifford.Cl55PinPlusMinusNative",
            "InfoGeometry.Topology.Pin55TopologicalGroups",
            "InfoGeometry.Clifford.Pin55OrthogonalCover",
        ),
        description="Checks PinMinus55 ≃* PinPlus55 swap alignment with E_k <-> F_k and e_pos_not_mem_pin55 separation.",
        required_ref_decls=(
            "InfoGeometry.Clifford.Clifford55PinPlusMinusNative.cl55OppositeToQ55_ι",
            "InfoGeometry.Topology.Pin55TopologicalGroups.pinMinus55EquivPlus",
            "InfoGeometry.Clifford.Clifford55.realSplitPinOrthogonalCover_surjective",
            "InfoGeometry.Clifford.Clifford55.e_pos_not_mem_pin55",
        ),
        lean_bridge_assertions=(
            "example : InfoGeometry.Clifford.Cl55TensorPinRealization.PinPlus55 = InfoGeometry.Clifford.Clifford55.realSplitPin55 := rfl",
            "example : InfoGeometry.Clifford.Cl55TensorPinRealization.pinMinusEquivPlus = InfoGeometry.Topology.Pin55TopologicalGroups.pinMinus55EquivPlus := rfl",
            "example : InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus = InfoGeometry.Clifford.Clifford55PinPlusMinusNative.cl55OppositeToQ55 := InfoGeometry.Clifford.Cl55TensorPinRealization.oppositeToPlus_eq_cl55OppositeToQ55",
            "example (k : Fin 5) : InfoGeometry.Clifford.Cl55TensorPinRealization.cl55MinusToMat32 (CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Q55Opposite (InfoGeometry.Clifford.Clifford55.e_pos k)) = InfoGeometry.Clifford.Cl55TensorPinRealization.F_gen k := InfoGeometry.Clifford.Cl55TensorPinRealization.cl55MinusToMat32_e_pos k",
            "example (i : Fin 5) : CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55.Q55 (InfoGeometry.Clifford.Clifford55.e_pos i) ∉ InfoGeometry.Clifford.Clifford55PinPlusMinusNative.PinPlus55 := (InfoGeometry.Clifford.Cl55TensorPinRealization.nativePinPlus55_excludes_e_pos i).2",
            "example : Module.finrank ℝ InfoGeometry.Clifford.Clifford55.Cl55 = 1024 := InfoGeometry.Clifford.Clifford55.cl55_finrank",
        ),
    ),
)


@dataclass(frozen=True)
class Tier4ScenarioSpec:
    scenario_id: str
    title: str
    feature_ids: tuple[int, ...]
    complexity: str
    description: str
    invariant_keys: tuple[str, ...] = ()


TIER4_SCENARIOS: tuple[Tier4ScenarioSpec, ...] = (
    Tier4ScenarioSpec(
        scenario_id="S1_Unified_Audit_Replay",
        title="Unified 8-owner + M1–M7 compilation & .olean kernel replay",
        feature_ids=tuple(range(1, 22)),
        complexity="High",
        description="Compiles unified probe importing all 8 reference owners + M1–M7 modules and runs axiom_check.lean on all M1–M7 .oleans.",
        invariant_keys=tuple(DIMENSION_INVARIANTS.keys()),
    ),
    Tier4ScenarioSpec(
        scenario_id="S2_Dimension_Weyl_Ledger",
        title="Exact dimension & Weyl-order ledger (10, 32, 45, 1024, 1920, 3840)",
        feature_ids=(1, 2, 4, 5, 6, 7, 9, 10, 18, 19),
        complexity="High",
        description="Verifies all exact dimensions and Weyl group orders in one kernel-checked Lean environment.",
        invariant_keys=(
            "vector_dim",
            "spinor_dim",
            "lie_so55_dim",
            "cartan_rank",
            "d5_roots_count",
            "clifford_dim",
            "weyl_D5_order",
            "weyl_B5_order",
            "cartan_k_dim",
            "cartan_p_dim",
        ),
    ),
    Tier4ScenarioSpec(
        scenario_id="S3_Cartan_Split_And_A5",
        title="10×10 vs 32×32 Cartan intertwining & anticommutator divergence (A_5 ≅ ℝ^{32})",
        feature_ids=(7, 8, 9, 10),
        complexity="High",
        description="Verifies H10 charpoly, H32 intertwining, 16_+⊕16_- split, and A_5 commutative algebra equivalence.",
        invariant_keys=(
            "spinor_dim",
            "chiral_plus_dim",
            "chiral_minus_dim",
            "commutative_subalgebra_A5_dim",
        ),
    ),
    Tier4ScenarioSpec(
        scenario_id="S4_Relativistic_Parabolic_Consistency",
        title="Relativistic iso(1,3) ⊂ so(2,4) ⊕ so(1,3)' & iso(4,4) ↔ D_conf (8,29,8)",
        feature_ids=(11, 12, 13, 20),
        complexity="High",
        description="Verifies relativistic subalgebra dimension ledger (15, 6, 10, 36, 37) and ad_D eigenspace tuples.",
        invariant_keys=(
            "so24_dim",
            "so13_dim",
            "poincare_iso13_dim",
            "iso44_dim",
            "parabolic_max_dim",
            "ad_D_conf_dims",
            "ad_D_vol_dims",
            "ad_D_Heis_dims",
        ),
    ),
    Tier4ScenarioSpec(
        scenario_id="S5_Koszul_vs_Bosonic_Gradings",
        title="ℤ₂ Koszul superalgebra (Cl55 & Fock) vs bosonic ℤ-gradings (so(5,5) ⊂ Cl^0(5,5))",
        feature_ids=(14, 15, 20),
        complexity="High",
        description="Verifies Koszul superbrackets vs bosonic even Lie subalgebra containment.",
        invariant_keys=(
            "clifford_dim",
            "lie_so55_dim",
        ),
    ),
)
