from __future__ import annotations

from pathlib import Path

from tools.infra.darwin_current_lineage import (
    DIGEST_VERSION,
    _signature_key,
    parse_blame_line_map,
    verified_declaration_lines,
)


def test_parse_blame_porcelain_maps_origin_and_uncommitted_lines() -> None:
    sha = "a" * 40
    output = (
        f"{sha} 1 1 1\nfilename file.lean\n"
        f"{'0' * 40} 2 2 1\nfilename file.lean\n"
    )
    assert parse_blame_line_map(output) == {1: sha, 2: None}


def test_verified_range_requires_selected_name_and_keeps_zero_based_columns() -> None:
    decl = {
        "name": "Demo.foo",
        "range": {
            "line": 1, "endLine": 2, "endColumn": 0,
            "selectionLine": 1, "selectionColumn": 8,
            "selectionEndLine": 1, "selectionEndColumn": 11,
        },
    }
    lines = ["theorem foo : True :=", "  trivial"]
    assert verified_declaration_lines(decl, lines) == (1, 1)
    decl["name"] = "Demo.bar"
    assert verified_declaration_lines(decl, lines) is None


def test_signature_key_uses_only_versioned_content_digests() -> None:
    type_hex = "1" * 64
    value_hex = "2" * 64
    row = {
        "relFile": "lean/A.lean",
        "range": {"line": 1},
        "typeDigest": {"algorithmVersion": DIGEST_VERSION, "digest": type_hex},
        "valueDigest": {"algorithmVersion": DIGEST_VERSION, "digest": value_hex},
    }
    expected = f"{DIGEST_VERSION}:{type_hex}:{value_hex}"
    assert _signature_key(row) == expected
    row["relFile"] = "lean/Elsewhere.lean"
    row["range"] = {"line": 900}
    assert _signature_key(row) == expected

