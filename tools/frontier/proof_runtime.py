#!/usr/bin/env python3
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Literal


BRIDGE_METHOD_CHOICES = (
    "getGoalTargets",
    "getProofState",
    "checkSnippet",
    "getDeclValue",
    "validateDecl",
    "getEnvFingerprint",
)

SESSION_METHOD_CHOICES = BRIDGE_METHOD_CHOICES + (
    "didChange",
    "reloadFromDisk",
)

PROOF_PRINT_MODE_CHOICES = (
    "goal-target",
    "proof-state",
    "decl-value",
)

ProofPrintMode = Literal["goal-target", "proof-state", "decl-value"]

APPROVED_PROOF_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})


def validate_decl_trust(response: dict[str, Any]) -> dict[str, Any] | None:
    """Fail-closed trust decision for a compiler ``validateDecl`` response.

    This is a consumer-side consistency check, not a second proof checker: the
    Lean RPC computes the transitive axiom footprint and remains authoritative.
    Missing fields are reported as incomplete instead of inheriting protocol
    defaults, so an older or malformed response cannot be mistaken for a
    validated declaration.
    """
    method = response.get("method")
    if not isinstance(method, str) or not method.endswith("validateDecl"):
        return None

    result = response.get("result")
    required = (
        "declFound",
        "hasSorry",
        "axiomDependencies",
        "hasUnapprovedAxioms",
        "isUnsafe",
        "isPartial",
    )
    if not isinstance(result, dict) or any(key not in result for key in required):
        return {"status": "incomplete", "reasons": ["missingValidationEvidence"]}

    reasons: list[str] = []
    if response.get("ok") is not True:
        reasons.append("compilerRejected")
    if result["declFound"] is not True:
        reasons.append("declarationNotFound")
    if result["hasSorry"] is not False:
        reasons.append("proofHolePresentOrUnknown")
    if result["hasUnapprovedAxioms"] is not False:
        reasons.append("unapprovedAxiomPresentOrUnknown")
    if result["isUnsafe"] is not False:
        reasons.append("unsafeDeclarationOrUnknown")
    if result["isPartial"] is not False:
        reasons.append("partialDeclarationOrUnknown")

    dependencies = result["axiomDependencies"]
    if not isinstance(dependencies, list) or not all(
        isinstance(name, str) for name in dependencies
    ):
        reasons.append("invalidAxiomFootprint")
    else:
        unapproved = sorted(set(dependencies) - APPROVED_PROOF_AXIOMS)
        if unapproved:
            reasons.append("unapprovedAxiomDependencies")

    return {
        "status": "accepted" if not reasons else "rejected",
        "reasons": reasons,
    }


@dataclass(frozen=True)
class BridgeCallSpec:
    method: str
    decl_name: str | None = None
    pretty_print_type: bool = False
    pretty_print_value: bool = False


def call_spec_for_print_mode(mode: ProofPrintMode, decl_name: str | None) -> BridgeCallSpec:
    if mode == "decl-value":
        if not decl_name:
            raise ValueError("--decl-name is required for --mode decl-value")
        return BridgeCallSpec(
            method="getDeclValue",
            decl_name=decl_name,
        )
    if mode == "proof-state":
        return BridgeCallSpec(method="getProofState")
    return BridgeCallSpec(method="getGoalTargets")


def extract_print_text(result: dict[str, Any], mode: ProofPrintMode) -> str:
    if mode == "decl-value":
        text = result.get("declarationValue", "")
    else:
        goals = result.get("goals", [])
        if mode == "proof-state":
            text = goals[0]["pretty"] if goals else ""
        else:
            text = goals[0]["target"] if goals else ""
    return text if isinstance(text, str) else ""


def build_prewarm_request(
    *,
    method: str | None,
    decl_name: str | None,
    line: int | None,
    character: int,
    pretty_print_type: bool,
    pretty_print_value: bool,
) -> dict[str, Any] | None:
    if method is None and decl_name is None and line is None:
        return None
    resolved_method = method
    if resolved_method is None:
        if decl_name and pretty_print_value and not pretty_print_type:
            resolved_method = "getDeclValue"
        else:
            resolved_method = "validateDecl" if decl_name else "getProofState"
    return {
        "id": "prewarm",
        "method": resolved_method,
        "declName": decl_name,
        "line": line,
        "character": character,
        "prettyPrintType": pretty_print_type,
        "prettyPrintValue": pretty_print_value,
    }


def summarize_bridge_response(response: dict[str, Any]) -> dict[str, Any]:
    summary = {
        "id": response.get("id"),
        "ok": response.get("ok"),
        "method": response.get("method"),
        "line": response.get("line"),
        "character": response.get("character"),
        "version": response.get("version"),
        "timingsMs": response.get("timingsMs"),
    }
    trust_verdict = validate_decl_trust(response)
    if trust_verdict is not None:
        summary["trustVerdict"] = trust_verdict
    if response.get("ok") is False:
        summary["error"] = response.get("error")
        return summary
    result = response.get("result")
    if not isinstance(result, dict):
        return summary
    if "declFound" in result:
        summary["declFound"] = result.get("declFound")
    if "hasSorry" in result:
        summary["hasSorry"] = result.get("hasSorry")
    if "axiomDependencies" in result:
        summary["axiomDependencies"] = result.get("axiomDependencies")
    if "hasUnapprovedAxioms" in result:
        summary["hasUnapprovedAxioms"] = result.get("hasUnapprovedAxioms")
    if "isUnsafe" in result:
        summary["isUnsafe"] = result.get("isUnsafe")
    if "isPartial" in result:
        summary["isPartial"] = result.get("isPartial")
    declaration_value = result.get("declarationValue")
    if isinstance(declaration_value, str):
        summary["declarationValueLength"] = len(declaration_value)
    goals = result.get("goals")
    if isinstance(goals, list):
        summary["goalCount"] = len(goals)
        if goals and isinstance(goals[0], dict):
            first_target = goals[0].get("target")
            if isinstance(first_target, str):
                summary["firstGoalTarget"] = first_target
    return summary
