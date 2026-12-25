"""Exact generation-bound declaration edges; no inferred name matches."""

from tools.infra import materialize_raw_infotree_decl_join as join


def test_pair_identity_is_stable_and_generation_sensitive():
    raw = "a" * 24
    decl = "b" * 24
    assert join.pair_key(raw, decl) == join.pair_key(raw, decl)
    assert join.pair_key(raw, decl) != join.pair_key("c" * 24, decl)
    assert join.edge_collection_name(raw, decl).endswith(join.pair_key(raw, decl))


def test_insert_query_uses_only_exact_key_name_matches(monkeypatch):
    captured = {}

    def request(method, url, **kwargs):
        captured.update(kwargs["payload"])
        return {}

    monkeypatch.setattr(join, "request_json", request)
    monkeypatch.setattr(join, "collection_count", lambda *args: 3)
    target = join.ArangoTarget("http://example", "db", "user", "")
    count = join._insert_exact_edges(
        target,
        raw_links="raw_links_g_a",
        declarations="decls_g_b",
        edges="joined_edges",
        raw_generation_id="a" * 24,
        declaration_generation_id="b" * 24,
    )
    query = captured["query"]
    assert count == 3
    assert 'REGEX_TEST(link.declKey, "^d_[0-9a-f]{40}$")' in query
    assert "declaration.name == link.declName" in query
    assert "COLLECT WITH COUNT" not in query
    assert "@rawGenerationId" in query
    assert "@declarationGenerationId" in query


def test_validation_binds_both_generation_endpoints(monkeypatch):
    captured = {}

    def request(method, url, **kwargs):
        captured.update(kwargs["payload"])
        return {"result": []}

    monkeypatch.setattr(join, "request_json", request)
    monkeypatch.setattr(join, "collection_count", lambda *args: 2)
    target = join.ArangoTarget("http://example", "db", "user", "")
    join._validate_exact_edges(
        target, "joined", "raw_links", "decls", 2, "a" * 24, "b" * 24,
    )
    query = captured["query"]
    assert "PARSE_IDENTIFIER(edge._from).collection != @rawLinks" in query
    assert "PARSE_IDENTIFIER(edge._to).collection != @declCollection" in query
    assert "edge._key != link._key" in query
    assert captured["bindVars"]["rawGenerationId"] == "a" * 24
    assert captured["bindVars"]["declarationGenerationId"] == "b" * 24


def test_invalid_join_categories_fail_before_any_write(monkeypatch):
    target = join.ArangoTarget("http://example", "db", "user", "")
    monkeypatch.setattr(join, "audit_compiled_declaration_join", lambda *args: {
        "categories": {"invalid_or_missing_key": 1},
        "exact_match_count": 0,
    })
    writes = []
    monkeypatch.setattr(join, "request_json", lambda *args, **kwargs: writes.append(args[0]))
    try:
        join.materialize(target, "a" * 24, "b" * 24)
    except ValueError as exc:
        assert "invalid or missing keys" in str(exc)
    else:
        raise AssertionError("invalid raw declaration key was accepted")
    assert writes == []
