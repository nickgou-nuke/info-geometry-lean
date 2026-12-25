from tools.quality.proof_proxy_diff_gate import (
    aliases_to_proxy_types,
    documented_socket_structures,
    has_constructive_supersession,
    is_proxy_field,
)


def test_only_explicitly_documented_socket_structures_are_classified_as_sockets():
    source = '''
/-! A nearby module comment mentioning a socket does not classify declarations. -/
/-- A transport socket whose law is supplied as a field. -/
@[rep_depth operator]
structure ExampleTransport where
  transform : Nat → Nat
  law : ∀ n, transform n = n

/-- A concrete transport with a specified action. -/
structure ConcreteTransport where
  transform : Nat → Nat
'''
    assert documented_socket_structures(source) == {"ExampleTransport"}


def test_documented_socket_attribute_can_precede_the_structure():
    source = '''
/-- A readout socket for a model-specific relation. -/
@[rep_depth operator]
structure ReadoutSocket (A : Type) where
  value : A
'''
    assert documented_socket_structures(source) == {"ReadoutSocket"}


def test_only_aliases_to_named_proxy_types_inherit_proxy_classification():
    source = '''
abbrev OldCertificateSurface := Example.Certificate
abbrev MultilineCertificateSurface :=
  Example.Certificate
abbrev ConcreteReadout := Example.Readout
'''
    assert aliases_to_proxy_types(source) == {
        "OldCertificateSurface",
        "MultilineCertificateSurface",
    }


def test_socket_readout_and_socket_law_declarations_are_proxy_surfaces():
    assert is_proxy_field("socket_boundary_readout", "BoundaryEquality")
    assert is_proxy_field("socket_plucker_exact", "PluckerEquality")


def test_only_reviewed_optics_retirements_with_live_replacements_are_allowed():
    assert has_constructive_supersession(
        "lean/InfoGeometry/Thermo/SusceptibilityHessian.lean",
        "response_mul_s_projector",
    )
    assert has_constructive_supersession(
        "src/InfoGeometry/Thermo/SusceptibilityHessian.lean",
        "SPEigenResponseCalibration",
    )
    assert has_constructive_supersession(
        "lean/InfoGeometry/Thermo/SusceptibilityHessian.lean",
        "ConstructiveDielectricResponseCalibration",
    )
    assert has_constructive_supersession(
        "lean/InfoGeometry/OperatorAlgebra/SusceptibilityHessian/MaterialBridge.lean",
        "susceptibility_eq_linearResponseOperator",
    )
    assert has_constructive_supersession(
        "lean/InfoGeometry/OperatorAlgebra/SusceptibilityHessian/MaterialBridge.lean",
        "retardedSupport",
    )
    assert has_constructive_supersession(
        "lean/InfoGeometry/OperatorAlgebra/SusceptibilityHessian/MaterialBridge.lean",
        "eq_zero_of_not_mem_retardedSupport",
    )
    assert not has_constructive_supersession(
        "lean/InfoGeometry/Thermo/SusceptibilityHessian.lean",
        "arbitrary_public_declaration",
    )


def test_drazin_annihilation_aliases_require_the_constructive_split_theorems():
    assert has_constructive_supersession(
        "lean/InfoGeometry/Canonical/KreinDrazinBoundarySupport.lean",
        "defect_regular_left_annihilation",
    )
    assert has_constructive_supersession(
        "src/InfoGeometry/Canonical/KreinDrazinBoundarySupport.lean",
        "regular_defect_right_annihilation",
    )
