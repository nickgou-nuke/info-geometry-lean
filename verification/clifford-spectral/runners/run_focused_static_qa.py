#!/usr/bin/env python3
"""Task-specific serial static checks; native evidence is supplied separately."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', required=True, type=Path)
parser.add_argument('--qa', required=True, type=Path)
args = parser.parse_args()
root, qa = args.repo.resolve(), args.qa.resolve()
out = qa / 'static-gates'
sys.path.insert(0, str(root))
from tools.build_lock import acquire_build_lock
from tools.infra.opengauss_screener import _strip_lean_comments_and_strings

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def require(test, message):
    if not test:
        raise RuntimeError(message)

native_path = qa / 'native-reuse-result.json'
native = json.loads(native_path.read_text())
require(native['status'] == 'PASS' and native['record'] == 'independent_native_qa_repair',
        'Focused native QA must pass first')
baseline_static = Path(native['baseline_path']) / 'static-gates/result.json'
require(sha(baseline_static) == '594a48616ad77516160514698520af7d98e0af9a8f25bd72985a4bcaf1019603',
        'Baseline static evidence changed')
previous_static = json.loads(baseline_static.read_text())
require(previous_static['lexical_scan']['module_count'] == 94
        and not previous_static['lexical_scan']['findings'], 'Baseline lexical scan was not clean')
require(not out.exists(), 'Static output directory must be new')
out.mkdir()
owners = [str(Path('lean', *m.split('.')).with_suffix('.lean'))
          for m in native['fresh_owner_order'] if m.startswith('InfoGeometry.')]
require(owners == ['lean/InfoGeometry/Spectral/ConformalCutPrice.lean'],
        'Static repair scope must be the changed consumer')
audit = 'verification/clifford-spectral/DeclarationAudit.lean'
commands = [
    ('placeholder', [sys.executable, 'tools/quality/placeholder_audit.py', *owners,
                     '--strict', '--json-out', str(out / 'placeholder.json')]),
    ('screener', [sys.executable, 'tools/infra/opengauss_screener.py', *owners, '--strict', '--json']),
    ('refutation', [sys.executable, 'tools/infra/opengauss_cli.py', 'refute', *owners, '--strict', '--json']),
    ('source-review', [sys.executable, 'tools/infra/opengauss_cli.py', 'review', *owners,
                       '--gate', 'GATE_4', '--json']),
    ('semantic-vacuity', [sys.executable, 'tools/quality/semantic_vacuity_gate.py', *owners,
                          '--fail-on', 'error', '--json-out', str(out / 'semantic-vacuity.json')]),
    ('staged-proof-proxy', [sys.executable, 'tools/quality/proof_proxy_staged_gate.py', '--strict',
                           *owners, audit]),
    ('diff-check', ['git', 'diff', '--check']),
    ('staged-diff-check', ['git', 'diff', '--cached', '--check']),
]
tool_paths = {root / command[1] for _, command in commands if command[0] == sys.executable}
tool_paths |= {root / 'tools/build_lock.py', root / 'tools/quality/semantic_vacuity_patterns.json',
               Path(__file__).resolve(), native_path, baseline_static}
controls = {str(p): sha(p) for p in tool_paths}
receipt = {'status': 'RUNNING', 'scope': 'changed consumer, staged audit and global staged preflight; unchanged owner checks retained from baseline',
           'native_result_sha256': sha(native_path), 'controls_sha256': controls,
           'commands': [], 'kernel_verification_in_opengauss_review': False,
           'baseline_static_receipt_sha256': sha(baseline_static),
           'unchanged_dependency_sources': len(native['sources']) - len(native['fresh_owner_order'])}
result = out / 'result.json'

def save():
    result.write_text(json.dumps(receipt, indent=2) + '\n')

def verify_inputs():
    for path, digest in previous_static['controls_sha256'].items():
        require(sha(Path(path)) == digest, 'Baseline static policy/control changed: ' + path)
    for path, digest in native['controls_sha256'].items():
        require(sha(Path(path)) == digest, 'Native controlled input changed: ' + path)
    for module, expected in native['sources'].items():
        relative = Path(*module.split('.')).with_suffix('.lean')
        path = (root / 'external_refs/openai-math/lean' / relative
                if module.startswith('OAI.') else
                root / 'lib/InfoGeometryCore' / relative
                if module.startswith('InfoGeometryCore.') else root / 'lean' / relative)
        require(sha(path) == expected, 'Native-checked source changed: ' + module)
    for relative in [*owners, audit]:
        data = subprocess.check_output(['git', 'show', ':' + relative], cwd=root)
        require(hashlib.sha256(data).hexdigest() == sha(root / relative),
                'Staged source differs from checked source: ' + relative)
    for path, digest in controls.items():
        require(sha(Path(path)) == digest, 'Static controlled input changed: ' + path)

save()
lock = acquire_build_lock(None, 'clifford-spectral-static-qa', block=True)
try:
    verify_inputs()
    findings = []
    for module in native['fresh_owner_order']:
        snapshot = qa / 'lean' / Path(*module.split('.')).with_suffix('.lean')
        require(sha(snapshot) == native['sources'][module], 'Native snapshot changed')
        clean = _strip_lean_comments_and_strings(snapshot.read_text())
        for match in re.finditer(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by)\b', clean):
            findings.append({'module': module, 'token': match.group(),
                             'line': clean.count('\n', 0, match.start()) + 1})
    receipt['lexical_scan'] = {'module_count': len(native['fresh_owner_order']), 'findings': findings,
                               'scope': 'changed consumer source tokens only; 93 unchanged sources retain the baseline clean lexical result; distinct from native axiom audit'}
    for name, command in commands:
        print('CHECK ' + name, flush=True)
        log = out / (name + '.log')
        with log.open('w') as stream:
            completed = subprocess.run(command, cwd=root, stdout=stream, stderr=subprocess.STDOUT)
        receipt['commands'].append({'name': name, 'argv': command, 'exit_code': completed.returncode,
                                    'log': str(log), 'log_sha256': sha(log)})
        save()
    verify_inputs()
    receipt['status'] = 'PASS' if not findings and all(c['exit_code'] == 0 for c in receipt['commands']) else 'FAIL'
    save()
    print(receipt['status'], flush=True)
except BaseException as error:
    receipt['status'] = 'FAIL'
    receipt['error'] = str(error)
    save()
    raise
finally:
    lock.release()
sys.exit(0 if receipt['status'] == 'PASS' else 1)
