"""Generation-scoped descent verification never falls back to legacy rows."""
import pytest
from tools.infra import verify_raw_infotree_arango_descent as descent
from tools.infra.arango_raw_infotree_graph import generation_graph_spec
from tools.infra.arango_raw_infotree_ingest import ROW_FILES, context_edge_collections


def receipt(layout):
    ident = 'b' * 24
    rows = set(ROW_FILES)
    if layout == 'shared':
        rows |= {'raw_infotree_mctx_contexts', 'raw_infotree_lctx_contexts'}
    edges = set(context_edge_collections(layout))
    return {'_key': ident, 'status': 'complete',
            'schema': 'info_geometry.raw_infotree_generation.v2', 'contextLayout': layout,
            'collections': {n: f'{n}_g_{ident}' for n in rows | edges},
            'rowCounts': dict.fromkeys(rows, 0), 'edgeCounts': dict.fromkeys(edges, 0)}


@pytest.mark.parametrize('layout', ['expanded', 'shared'])
def test_queries_are_generation_bound(layout):
    r = receipt(layout)
    _, definitions = generation_graph_spec(r, r['_key'])
    checks = descent.generation_checks(layout, r['collections'], definitions)
    text = '\n'.join(c.query for c in checks)
    assert 'decls/' not in text
    assert f'raw_infotree_decl_dag_edges_g_{r["_key"]}' not in text
    assert '"raw_infotree_nodes/"' not in text
    assert f'raw_infotree_nodes_g_{r["_key"]}/' in text
    if layout == 'shared':
        assert 'raw_infotree_lctx_ref_decl_edges' not in text
        assert 'lctx_shared_sizes_match' in {c.name for c in checks}
        assert 'mctx_refs_exact_context_membership' in {c.name for c in checks}
    assert sum(c.name.endswith('_closed_endpoints') for c in checks) == len(definitions)


@pytest.mark.parametrize('mode', ['valid', 'missing', 'bad_count', 'bad_edge'])
def test_generation_verification_fails_closed(monkeypatch, mode):
    r = receipt('shared')
    monkeypatch.setattr(descent, 'request_json', lambda *a, **k: r)
    existing = set(r['collections'].values())
    if mode == 'missing':
        existing.remove(r['collections']['raw_infotree_nodes'])
    monkeypatch.setattr(descent, 'list_collections', lambda target: existing)
    monkeypatch.setattr(descent, 'collection_count', lambda *a: 1 if mode == 'bad_count' else 0)
    queries = []
    def query(target, text):
        queries.append(text)
        return [{'bad': True}] if mode == 'bad_edge' else []
    monkeypatch.setattr(descent, 'run_aql', query)
    target = descent.ArangoTarget('http://example', 'db', 'root', '')
    result = descent.verify_generation(target, r['_key'])
    assert result['ok'] == (mode == 'valid')
    assert result['compiled_declaration_join']['status'] == 'not_attempted'
    if mode == 'missing':
        assert queries == []


def test_missing_expected_counts_rejected(monkeypatch):
    r = receipt('shared')
    r['rowCounts'].pop('raw_infotree_nodes')
    monkeypatch.setattr(descent, 'request_json', lambda *a, **k: r)
    with pytest.raises(ValueError, match='expected counts'):
        descent.verify_generation(descent.ArangoTarget('', '', '', ''), r['_key'])


def test_compiled_declaration_join_audits_exact_generation_membership(monkeypatch):
    raw = receipt('expanded')
    raw['buildFingerprint'] = 'a' * 64
    raw['rowCounts']['raw_infotree_decl_links'] = 8
    raw['sourceProvenance'] = [{'sourcePath': 'lean/InfoGeometry/Example.lean',
                                'sourceSha256': 'c' * 64}]
    decl_id = 'decl_gen_1'
    decl = {
        '_key': decl_id, 'schema': 'info_geometry.decl_graph_generation.v1',
        'status': 'complete', 'buildFingerprint': 'a' * 64,
        'importRoot': 'InfoGeometry.All', 'namespace': 'InfoGeometry',
        'declCollection': f'decls_g_{decl_id}', 'edgeCollection': f'edges_g_{decl_id}',
        'declarationCount': 2, 'emittedEdgeCount': 1, 'validEdgeCount': 1,
        'removedOrphanCount': 0,
    }
    def fetch(method, url, **kwargs):
        return raw if 'raw_infotree_generations' in url else decl
    monkeypatch.setattr(descent, 'request_json', fetch)
    monkeypatch.setattr(descent, 'list_collections', lambda target: {
        decl['declCollection'], decl['edgeCollection'],
        raw['collections']['raw_infotree_decl_links'],
    })
    monkeypatch.setattr(descent, 'collection_count', lambda target, name:
                        2 if name == decl['declCollection'] else
                        8 if name == raw['collections']['raw_infotree_decl_links'] else 1)
    seen = []
    def query(target, text, bindings):
        seen.append((text, bindings))
        if 'COLLECT sourcePath' in text:
            return [{'sourcePath': 'lean/InfoGeometry/Example.lean', 'declarationCount': 7}]
        return [
            {'category': 'exact_match', 'count': 3},
            {'category': 'target_absent_from_selected_generation', 'count': 5},
        ]
    monkeypatch.setattr(descent, 'run_aql', query)
    result = descent.audit_compiled_declaration_join(
        descent.ArangoTarget('http://example', 'db', 'root', ''), raw['_key'], decl_id,
    )
    assert result['exact_match_count'] == 3
    assert result['audit_ok'] is True
    assert result['join_status'] == 'exact_matches_found'
    assert result['categories']['target_absent_from_selected_generation'] == 5
    assert result['source_coverage_status'] == 'audited'
    assert result['source_coverage'] == [{
        'source_path': 'lean/InfoGeometry/Example.lean',
        'declaration_count': 7,
        'status': 'source_file_present',
    }]
    assert result['edge_materialized'] is False
    join_query = next((text, bindings) for text, bindings in seen
                      if 'target.name != link.declName' in text)
    assert join_query[1]['declCollection'] == decl['declCollection']


def test_compiled_declaration_join_reports_source_omission_separately(monkeypatch):
    raw = receipt('expanded')
    raw['buildFingerprint'] = 'a' * 64
    raw['rowCounts']['raw_infotree_decl_links'] = 1
    raw['sourceProvenance'] = [{'sourcePath': 'lean/LegacyNamespace/Owner.lean'}]
    decl_id = 'decl_gen_2'
    decl = {
        '_key': decl_id, 'schema': 'info_geometry.decl_graph_generation.v1',
        'status': 'complete', 'buildFingerprint': 'a' * 64,
        'importRoot': 'InfoGeometry.All', 'namespace': 'InfoGeometry',
        'declCollection': f'decls_g_{decl_id}', 'edgeCollection': f'edges_g_{decl_id}',
        'declarationCount': 1, 'emittedEdgeCount': 0, 'validEdgeCount': 0,
        'removedOrphanCount': 0,
    }
    monkeypatch.setattr(descent, 'request_json', lambda method, url, **kwargs:
                        raw if 'raw_infotree_generations' in url else decl)
    monkeypatch.setattr(descent, 'list_collections', lambda target: {
        decl['declCollection'], decl['edgeCollection'],
        raw['collections']['raw_infotree_decl_links'],
    })
    monkeypatch.setattr(descent, 'collection_count', lambda target, name:
                        1 if name in {decl['declCollection'],
                                      raw['collections']['raw_infotree_decl_links']} else 0)
    def query(target, text, bindings):
        if 'COLLECT sourcePath' in text:
            return []
        return [{'category': 'target_absent_from_selected_generation', 'count': 1}]
    monkeypatch.setattr(descent, 'run_aql', query)
    result = descent.audit_compiled_declaration_join(
        descent.ArangoTarget('', '', '', ''), raw['_key'], decl_id,
    )
    assert result['exact_match_count'] == 0
    assert result['source_coverage'] == [{
        'source_path': 'lean/LegacyNamespace/Owner.lean',
        'declaration_count': 0,
        'status': 'no_declarations_for_source_file',
    }]


def test_compiled_declaration_join_rejects_different_builds(monkeypatch):
    raw = receipt('expanded')
    raw['buildFingerprint'] = '1' * 64
    decl_id = 'decl_gen_1'
    decl = {
        '_key': decl_id, 'schema': 'info_geometry.decl_graph_generation.v1',
        'status': 'complete', 'buildFingerprint': '2' * 64,
        'importRoot': 'InfoGeometry.All', 'namespace': 'InfoGeometry',
        'declCollection': f'decls_g_{decl_id}', 'edgeCollection': f'edges_g_{decl_id}',
        'declarationCount': 1, 'emittedEdgeCount': 0, 'validEdgeCount': 0,
        'removedOrphanCount': 0,
    }
    monkeypatch.setattr(descent, 'request_json', lambda method, url, **kwargs:
                        raw if 'raw_infotree_generations' in url else decl)
    monkeypatch.setattr(descent, 'list_collections', lambda target: {
        decl['declCollection'], decl['edgeCollection'],
        raw['collections']['raw_infotree_decl_links'],
    })
    monkeypatch.setattr(descent, 'collection_count', lambda target, name: 1 if name == decl['declCollection'] else 0)
    with pytest.raises(ValueError, match='different build fingerprints'):
        descent.audit_compiled_declaration_join(
            descent.ArangoTarget('', '', '', ''), raw['_key'], decl_id,
        )

@pytest.mark.parametrize('fault', [None, 'provenance', 'row', 'membership'])
def test_context_layout_comparison(monkeypatch, fault):
    old, new = receipt('expanded'), receipt('shared')
    old['_key'] = 'a' * 24
    old['collections'] = {k: v.replace('b' * 24, old['_key']) for k, v in old['collections'].items()}
    for r in (old, new):
        r.update(buildFingerprint='environment', sourceProvenance=[{'sourceSha256': 'source'}])
    if fault == 'provenance':
        new['buildFingerprint'] = 'different'
    monkeypatch.setattr(descent, 'request_json', lambda method, url, **kw:
                        old if url.endswith(old['_key']) else new)
    seen = []
    def query(target, text, bindings):
        seen.append((text, bindings))
        assert 'LIMIT 20' in text
        if fault == 'row' and '@left' in bindings:
            return ['changed']
        if fault == 'membership' and '@expanded' in bindings:
            return [{'reference': 'mismatch'}]
        return []
    monkeypatch.setattr(descent, 'run_aql', query)
    target = descent.ArangoTarget('http://example', 'db', 'root', '')
    if fault == 'provenance':
        with pytest.raises(ValueError, match='provenance mismatch'):
            descent.compare_context_layouts(target, old['_key'], new['_key'])
        assert not seen
    else:
        result = descent.compare_context_layouts(target, old['_key'], new['_key'])
        assert result['ok'] == (fault is None)
        assert len(seen) == 2 * len(ROW_FILES) + 2
