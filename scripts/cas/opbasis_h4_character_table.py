#!/usr/bin/env sage -python
"""Export exact H(4) group/character data in opbasis' generator convention.

Run from the repository root with the Python interpreter in the Sage environment:
    $(dirname "$(command -v sage)")/python scripts/cas/opbasis_h4_character_table.py

The JSON is candidate CAS data, not a proof. Lean must independently check
any theorem transported from it. Matrices act on column vectors; entries are
serialized row-major, and multiplication is ordinary left matrix product.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from importlib.metadata import version
from pathlib import Path

from sage.all import ZZ, identity_matrix, matrix
from sage.groups.matrix_gps.finitely_generated import MatrixGroup

from opbasis.calculus import Matrix as OpMatrix
from opbasis.reps import H4map, _reverseMap, reconstructH4GroupElems


EXPECTED_VERSION = "1.1.2"
EXPECTED_LABELS = [
    "H4_P0", "H4_P1", "H4_P2", "H4_P3",
    "H4_R0", "H4_R1", "H4_R2", "H4_R3", "H4_R4", "H4_R5",
]
DEFAULT_OUTPUT = Path(__file__).with_name("opbasis_h4_character_table.json")
LEAN_OWNER_PATH = (
    Path(__file__).resolve().parents[2]
    / "lean/InfoGeometry/Algebra/HyperoctahedralH4.lean"
)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def opbasis_matrix_to_sage(a):
    """Convert opbasis' exact complex-rational matrix to an integer Sage matrix."""
    rows = []
    for i in range(4):
        row = []
        for j in range(4):
            value = a[i, j]
            if value.imag != 0 or value.real.denominator != 1:
                raise AssertionError(f"non-integral H4 generator entry: {value}")
            row.append(ZZ(value.real.numerator))
        rows.append(row)
    return matrix(ZZ, rows)


def sage_matrix_to_opbasis(a):
    return OpMatrix([[int(a[i, j]) for j in range(4)] for i in range(4)])


def matrix_rows(a):
    return [[int(a[i, j]) for j in range(4)] for i in range(4)]


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    args = parser.parse_args()

    opbasis_version = version("opbasis")
    if opbasis_version != EXPECTED_VERSION:
        raise SystemExit(
            f"expected opbasis {EXPECTED_VERSION}, found {opbasis_version}; "
            "review generator/API changes before regenerating"
        )
    labels = list(_reverseMap)
    if labels != EXPECTED_LABELS:
        raise SystemExit(f"unexpected opbasis H4 generator labels/order: {labels}")
    if set(H4map) != set(EXPECTED_LABELS):
        raise SystemExit("opbasis H4 transformation map does not match generator labels")

    generators = {label: opbasis_matrix_to_sage(_reverseMap[label]) for label in labels}
    identity = identity_matrix(ZZ, 4)
    planes = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    reflections = {f"H4_P{i}": generators[f"H4_P{i}"] for i in range(4)}
    rotations = {
        f"H4_R{n}": (plane, generators[f"H4_R{n}"])
        for n, plane in enumerate(planes)
    }

    # Verify the explicit identities that define the generator convention.
    checked_relations: list[dict[str, object]] = []

    def record(name: str, lhs, rhs) -> None:
        if lhs != rhs:
            raise AssertionError(f"H(4) generator relation failed: {name}")
        checked_relations.append({"name": name, "checked": True})

    for i, (name, p) in enumerate(reflections.items()):
        record(f"{name}^2 = 1", p * p, identity)
        for other_name, other in list(reflections.items())[i + 1 :]:
            record(f"{name} {other_name} = {other_name} {name}", p * other, other * p)

    for name, ((i, j), r) in rotations.items():
        record(f"{name}^4 = 1", r**4, identity)
        record(f"{name}^2 = {EXPECTED_LABELS[i]} {EXPECTED_LABELS[j]}",
               r**2, reflections[f"H4_P{i}"] * reflections[f"H4_P{j}"])
        record(f"{name} P{i} {name}^-1 = P{j}",
               r * reflections[f"H4_P{i}"] * r**-1, reflections[f"H4_P{j}"])
        record(f"{name} P{j} {name}^-1 = P{i}",
               r * reflections[f"H4_P{j}"] * r**-1, reflections[f"H4_P{i}"])
        for k in range(4):
            if k not in (i, j):
                record(f"{name} P{k} = P{k} {name}",
                       r * reflections[f"H4_P{k}"], reflections[f"H4_P{k}"] * r)

    group = MatrixGroup([generators[label] for label in labels])
    group_order = int(group.order())
    if group_order != 384:
        raise AssertionError(f"expected |H(4)| = 384, got {group_order}")

    classes = group.conjugacy_classes()
    representatives = group.conjugacy_classes_representatives()
    class_sizes = [int(len(c)) for c in classes]
    if len(classes) != 20 or sum(class_sizes) != group_order:
        raise AssertionError("unexpected H(4) conjugacy-class partition")

    character_table = group.character_table()
    if (character_table.nrows(), character_table.ncols()) != (20, 20):
        raise AssertionError("unexpected H(4) character-table dimensions")
    values = [[character_table[i, j] for j in range(20)] for i in range(20)]
    if not all(value in ZZ for row in values for value in row):
        raise AssertionError("H(4) character table unexpectedly has nonintegral entries")

    # Row and column orthogonality check the table against this exact class order.
    row_orthogonality = all(
        sum(class_sizes[c] * values[i][c] * values[j][c].conjugate()
            for c in range(20)) == (group_order if i == j else 0)
        for i in range(20) for j in range(20)
    )
    column_orthogonality = all(
        sum(values[r][i] * values[r][j].conjugate() for r in range(20))
        == (group_order // class_sizes[i] if i == j else 0)
        for i in range(20) for j in range(20)
    )
    if not row_orthogonality or not column_orthogonality:
        raise AssertionError("character-table orthogonality check failed")
    degrees = [int(values[r][0]) for r in range(20)]
    if sum(d * d for d in degrees) != group_order:
        raise AssertionError("irreducible degree-square sum does not equal |H(4)|")

    # Check opbasis' matrix-to-generator-word reconstruction on every class rep.
    opbasis_reps = [sage_matrix_to_opbasis(rep.matrix()) for rep in representatives]
    words = reconstructH4GroupElems(opbasis_reps)
    if len(words) != len(representatives):
        raise AssertionError("opbasis reconstruction returned the wrong number of words")
    round_trips = []
    for rep, word in zip(representatives, words):
        reconstructed = identity
        for label in word:
            if label not in generators:
                raise AssertionError(f"opbasis returned unknown generator {label}")
            reconstructed = generators[label] * reconstructed
        if reconstructed != rep.matrix():
            raise AssertionError(f"generator-word round trip failed for {word}")
        round_trips.append({"word": list(word), "checked": True})

    script_bytes = Path(__file__).read_bytes()
    payload = {
        "schema": "info-geometry-lean/opbasis-h4-character-data/v1",
        "source": {
            "paper_doi": "10.1140/epjc/s10052-026-15323-w",
            "opbasis_version": opbasis_version,
            "opbasis_module": "opbasis.reps._reverseMap",
            "opbasis_module_sha256": sha256(Path(__import__("opbasis.reps", fromlist=["__file__"]).__file__).read_bytes()),
        },
        "lean_alignment": {
            "owner": "InfoGeometry.Algebra.HyperoctahedralH4",
            "owner_source_sha256": sha256(LEAN_OWNER_PATH.read_bytes()),
            "carrier": "H4 = SignVector ⋊[signPermAction] Equiv.Perm (Fin 4)",
            "integer_matrix_hom": "h4GeneralLinearHom",
            "faithfulness_theorem": "h4GeneralLinearHom_injective",
            "entry_formula_theorem": "h4Matrix_apply",
            "reflection_matrix_theorem": "coordinateReflection_matrix",
            "quarter_turn_matrix_theorem": "coordinateQuarterTurn_matrix",
            "ordered_generator_list": "opbasisH4Generators",
            "ordered_rotation_planes": [[i, j] for i, j in planes],
            "matrix_entry_convention": "row i, column j; column vectors; left action",
            "alignment_scope": (
                "Lean proves the matrix realization, faithfulness, and indexed generator formulas. "
                "Character values and conjugacy-class enumeration remain CAS data; generation of H4 "
                "by this ten-element list is not yet a Lean theorem."
            ),
        },
        "group": {
            "name": "H(4), the four-dimensional hypercubic group with reflections",
            "carrier": "subgroup of GL_4(Z) generated by the listed signed permutation matrices",
            "order": group_order,
            "matrix_action": "column vectors; left action; ordinary matrix product",
            "matrix_serialization": "4x4 row-major integer arrays",
            "generator_order": labels,
            "generators": {label: matrix_rows(generators[label]) for label in labels},
            "checked_relations": checked_relations,
        },
        "conjugacy_classes": [
            {
                "index": i,
                "size": class_sizes[i],
                "representative": matrix_rows(representatives[i].matrix()),
                "opbasis_generator_word": round_trips[i]["word"],
                "generator_word_round_trip_checked": round_trips[i]["checked"],
            }
            for i in range(20)
        ],
        "irreducible_characters": {
            "row_order": list(range(20)),
            "degrees": degrees,
            "values": [[int(values[i][j]) for j in range(20)] for i in range(20)],
            "row_orthogonality_checked": row_orthogonality,
            "column_orthogonality_checked": column_orthogonality,
            "degree_square_sum_checked": True,
        },
        "cas_checks": {
            "generator_relations_checked": len(checked_relations),
            "group_order_checked": True,
            "class_partition_checked": True,
            "character_table_orthogonality_checked": True,
            "opbasis_class_representative_round_trips_checked": len(round_trips),
            "sage_version": str(__import__("sage.env", fromlist=["SAGE_VERSION"]).SAGE_VERSION),
        },
        "authority": "CAS candidate data only; Lean kernel proofs are required for theorem claims",
        "generator_script_sha256": sha256(script_bytes),
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    payload["artifact_sha256"] = sha256(canonical)
    output = args.output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
    print(f"H(4) order: {group_order}; conjugacy classes: {len(classes)}")
    print(f"Checked generator relations: {len(checked_relations)}")
    print(f"Character table: 20 irreducibles; row/column orthogonality PASS")
    print(f"opbasis class-representative round trips: {len(round_trips)}/20 PASS")
    print(f"Artifact: {output}")
    print(f"Artifact SHA-256: {payload['artifact_sha256']}")


if __name__ == "__main__":
    main()
