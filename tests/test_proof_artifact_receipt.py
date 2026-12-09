import hashlib
import json
import math
from pathlib import Path
from types import SimpleNamespace

import tools.infra.proof_artifact_receipt as receipt_module
from tools.infra.proof_artifact_receipt import (
    build_candidate_receipt,
    mint_module_receipt,
    verify_candidate_receipt,
)


BASE_RECORD = {
    "lean_file": "tmp/candidate.lean",
    "candidate_sha256": "a" * 64,
    "source_path": "lean/Example.lean",
    "source_snapshot_sha256": "b" * 64,
    "source_snapshot_current_sha256": "b" * 64,
    "source_context_changed": False,
    "toolchain": "leanprover/lean4:v4.34.1",
    "lakefile_sha256": "c" * 64,
    "lake_manifest_sha256": "d" * 64,
    "git_head": "e" * 40,
    "lean_check_returncode": 0,
    "lean_output_sha256": "f" * 64,
    "semantic_vacuity_returncode": 0,
    "semantic_vacuity_output_sha256": "1" * 64,
}


def test_receipt_is_deterministic_and_hash_verifies():
    first = build_candidate_receipt(BASE_RECORD)
    second = build_candidate_receipt(dict(BASE_RECORD))
    assert first == second
    assert verify_candidate_receipt(first)
    assert first["checks"]["axiomAudit"]["status"] == "not_requested"
    assert first["review"]["promotionAllowed"] is False


def test_receipt_digest_detects_mutation():
    receipt = build_candidate_receipt(BASE_RECORD)
    receipt["artifact"]["sha256"] = "0" * 64
    assert not verify_candidate_receipt(receipt)


def test_score_requires_explicit_finite_defect_and_policy():
    missing = build_candidate_receipt({**BASE_RECORD, "audit_defect": 0.5})
    assert missing["score"]["status"] == "unconfigured"
    valid = build_candidate_receipt({
        **BASE_RECORD,
        "audit_defect": 0.5,
        "audit_policy_version": "test-policy-v1",
    })
    assert valid["score"]["status"] == "policy_estimate"
    assert math.isclose(valid["score"]["value"], math.exp(-0.5))
    assert verify_candidate_receipt(valid)


def test_nonfinite_or_negative_defect_is_not_scored():
    for defect in (-1, float("nan"), float("inf"), True):
        receipt = build_candidate_receipt({
            **BASE_RECORD,
            "audit_defect": defect,
            "audit_policy_version": "test-policy-v1",
        })
        assert receipt["score"]["status"] == "unconfigured"


def test_axiom_audit_observation_is_carried_with_hash_and_target_names():
    output = "'Example.result' depends on axioms: [propext, Quot.sound]"
    receipt = build_candidate_receipt({
        **BASE_RECORD,
        "axiom_audit_status": "collected",
        "axiom_audit_declarations": ["Example.result"],
        "axiom_audit_returncode": 0,
        "axiom_audit_output": output,
        "axiom_audit_output_sha256": hashlib.sha256(output.encode()).hexdigest(),
    })
    audit = receipt["checks"]["axiomAudit"]
    assert audit["status"] == "collected"
    assert audit["declarations"] == ["Example.result"]
    assert audit["output"] == output
    assert verify_candidate_receipt(receipt)


def test_axiom_audit_cannot_be_marked_collected_without_lean_output():
    receipt = build_candidate_receipt({
        **BASE_RECORD,
        "axiom_audit_status": "collected",
        "axiom_audit_declarations": ["Example.result"],
        "axiom_audit_returncode": 0,
        "axiom_audit_output": "",
        "axiom_audit_output_sha256": "",
    })
    assert receipt["checks"]["axiomAudit"]["status"] == "failed"
    assert verify_candidate_receipt(receipt)


def test_module_receipt_uses_qms_observations_instead_of_synthesizing_passes(
    tmp_path: Path, monkeypatch
):
    module = tmp_path / "Example.lean"
    module.write_text("theorem result : True := True.intro\n", encoding="utf-8")
    spec = tmp_path / "contract.json"
    spec.write_text("{}\n", encoding="utf-8")
    out = tmp_path / "result.receipt.json"
    audit_output = "'Example.result' depends on axioms: [propext]"
    expected_receipt = build_candidate_receipt({
        **BASE_RECORD,
        "axiom_audit_declarations": ["Example.result"],
        "axiom_audit_returncode": 0,
        "axiom_audit_output": audit_output,
        "axiom_audit_output_sha256": hashlib.sha256(audit_output.encode()).hexdigest(),
    })
    observed = {}

    class FakePipeline:
        def __init__(self, *, lock_file, strict):
            observed["init"] = (lock_file, strict)

        def run_pipeline(self, *, spec_path, lean_file, out_receipt):
            observed["run"] = (spec_path, lean_file, out_receipt)
            return SimpleNamespace(
                status="EVIDENCE_RECORDED_PENDING_OWNER_REVIEW",
                halted_at_gate=None,
                receipt=expected_receipt,
            )

    monkeypatch.setattr(receipt_module, "_module_to_lean_path", lambda _root, _name: module)
    monkeypatch.setattr(
        "tools.infra.qms_evidence_pipeline.QMSEvidencePipeline", FakePipeline
    )

    result = mint_module_receipt(
        "Example.result",
        spec_path=str(spec),
        out_path=str(out),
        lock_file="/tmp/test-info-geometry.lock",
    )

    assert result == expected_receipt
    assert observed["init"] == ("/tmp/test-info-geometry.lock", True)
    assert observed["run"][0:2] == (spec, module)
    assert observed["run"][2] != out
    assert json.loads(out.read_text(encoding="utf-8")) == expected_receipt


def test_module_receipt_rejects_qms_failure_without_minting_success(tmp_path: Path, monkeypatch):
    module = tmp_path / "Example.lean"
    module.write_text("theorem result : True := True.intro\n", encoding="utf-8")
    spec = tmp_path / "contract.json"
    spec.write_text("{}\n", encoding="utf-8")

    class FailedPipeline:
        def __init__(self, **_kwargs):
            pass

        def run_pipeline(self, **_kwargs):
            return SimpleNamespace(
                status="REJECTED_AT_GATE_5_KERNEL_SOURCE_CHECK",
                halted_at_gate=5,
                receipt=None,
            )

    monkeypatch.setattr(receipt_module, "_module_to_lean_path", lambda _root, _name: module)
    monkeypatch.setattr(
        "tools.infra.qms_evidence_pipeline.QMSEvidencePipeline", FailedPipeline
    )
    out = tmp_path / "must-not-exist.receipt.json"

    try:
        mint_module_receipt(
            "Example.result", spec_path=str(spec), out_path=str(out)
        )
    except RuntimeError as exc:
        assert "REJECTED_AT_GATE_5_KERNEL_SOURCE_CHECK" in str(exc)
    else:
        raise AssertionError("failed QMS run must not produce a candidate receipt")
    assert not out.exists()


def test_module_receipt_rejects_success_status_when_required_check_was_not_collected(
    tmp_path: Path, monkeypatch
):
    module = tmp_path / "Example.lean"
    module.write_text("theorem result : True := True.intro\n", encoding="utf-8")
    spec = tmp_path / "contract.json"
    spec.write_text("{}\n", encoding="utf-8")
    receipt = build_candidate_receipt({
        **BASE_RECORD,
        "axiom_audit_declarations": ["Example.result"],
        "axiom_audit_returncode": 0,
        "axiom_audit_output": "'Example.result' depends on axioms: [propext]",
        "axiom_audit_output_sha256": hashlib.sha256(
            b"'Example.result' depends on axioms: [propext]"
        ).hexdigest(),
        "semantic_vacuity_returncode": None,
        "semantic_vacuity_output_sha256": "",
    })

    class IncompletePipeline:
        def __init__(self, **_kwargs):
            pass

        def run_pipeline(self, **_kwargs):
            return SimpleNamespace(
                status="EVIDENCE_RECORDED_PENDING_OWNER_REVIEW",
                halted_at_gate=None,
                receipt=receipt,
            )

    monkeypatch.setattr(receipt_module, "_module_to_lean_path", lambda _root, _name: module)
    monkeypatch.setattr(
        "tools.infra.qms_evidence_pipeline.QMSEvidencePipeline", IncompletePipeline
    )
    out = tmp_path / "incomplete.receipt.json"
    try:
        mint_module_receipt("Example.result", spec_path=str(spec), out_path=str(out))
    except RuntimeError as exc:
        assert "semantic vacuity" in str(exc)
    else:
        raise AssertionError("a missing required QMS check must prevent receipt return")
    assert not out.exists()
