#!/usr/bin/env python3
"""Fresh changed-consumer compilation and complete audit after hash-bound native PASS."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

CONSUMER = 'InfoGeometry.Spectral.ConformalCutPrice'
BASELINE_SHA = '278e69222fdbe9dc3c9fd7a667f89c0aa7d6cf487a1619dcdfcb98cdfbdc4426'
BASELINE_AUDIT_SHA = '56289937e426bee037ab675fdbc43652beca53eca4f8f96367553ce148c30ed6'


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path: Path):
    return json.loads(path.read_text())


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(['git', *args], cwd=root, text=True).strip()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ['repo', 'mathlib', 'lean', 'baseline', 'source-review', 'work-dir']:
        parser.add_argument('--' + name, required=True, type=Path)
    args = parser.parse_args()
    root, mathlib, lean, baseline, review_path, work = map(Path.resolve,
        (args.repo, args.mathlib, args.lean, args.baseline, args.source_review, args.work_dir))
    require(not work.exists(), 'Repair output must be new')
    require(not os.environ.get('LEAN_PATH') and not os.environ.get('LEAN_SRC_PATH'),
            'Unset external Lean paths')
    sys.path.insert(0, str(root))
    from tools.build_lock import acquire_build_lock
    from tools.quality.check_operator_geometry import validate_audit_output
    from tools.infra.opengauss_screener import _strip_lean_comments_and_strings

    baseline_result = baseline / 'native-reuse-result.json'
    baseline_audit = baseline / 'declaration-audit.jsonl'
    require(sha(baseline_result) == BASELINE_SHA and sha(baseline_audit) == BASELINE_AUDIT_SHA,
            'The reviewed baseline evidence changed')
    previous = load(baseline_result)
    require(previous['status'] == 'PASS', 'Native baseline did not pass')
    owners = load(root / 'verification/clifford-spectral/owners.json')
    require(owners == previous['owners'] and len(owners) == 10, 'Owner inventory changed')
    review = load(review_path)
    require(review['status'] == 'PASS', 'Updated source review has not passed')
    reviewed = {**review['owner_sha256'], **review['verification_and_integration_sha256']}
    for relative, digest in reviewed.items():
        require(sha(root / relative) == digest, 'Current source differs from A-A review: ' + relative)
    controlled = [root / p for p in reviewed]
    controlled += [root / 'lean-toolchain', root / 'lake-manifest.json', root / '.gitmodules',
                   root / 'tools/build_lock.py', Path(__file__).resolve(), review_path, lean,
                   baseline_result, baseline_audit, baseline / 'baseline-controls/manifest.json']
    controls = {str(p): sha(p) for p in controlled}
    work.mkdir(parents=True)
    receipt = {'record': 'independent_native_qa_repair', 'status': 'RUNNING',
        'mode': 'fresh_changed_consumer_reusing_hash_bound_native_pass_artifacts',
        'unified_check_py_executed': False, 'qa_agent': '/root/spectral_source_audit',
        'owners': owners, 'fresh_owner_order': [CONSUMER], 'controls_sha256': controls,
        'repository_head': previous['repository_head'], 'baseline_result_sha256': BASELINE_SHA,
        'baseline_path': str(baseline),
        'baseline_audit_sha256': BASELINE_AUDIT_SHA,
        'scope': 'one fresh consumer and complete native audit; retained evidence for nine unchanged owners; not root gate',
        'commands': []}
    result = work / 'native-reuse-result.json'

    def save():
        result.write_text(json.dumps(receipt, indent=2) + '\n')

    save()
    lock = acquire_build_lock(None, 'clifford-spectral-focused-repair:' + str(os.getpid()), block=True)
    process = None
    try:
        pin = next(p['rev'] for p in load(root / 'lake-manifest.json')['packages'] if p['name'] == 'mathlib')
        toolchain = (root / 'lean-toolchain').read_text().strip()
        require(pin == review['mathlib_pin'] == previous['mathlib']
                and toolchain == review['lean_toolchain'] == previous['toolchain'], 'Reviewed pins changed')
        upstream = root / 'external_refs/openai-math'

        def verify_pins():
            require(git(root, 'rev-parse', 'HEAD') == previous['repository_head'], 'Root HEAD changed')
            require(git(mathlib, 'rev-parse', 'HEAD') == pin
                    and not git(mathlib, 'status', '--porcelain', '--untracked-files=no'), 'Mathlib source/pin changed')
            packages = {}
            for package in load(mathlib / 'lake-manifest.json')['packages']:
                directory = mathlib / '.lake/packages' / package['name']
                require(package.get('type') == 'git', 'Unpinned package')
                require(git(directory, 'rev-parse', 'HEAD') == package['rev']
                        and not git(directory, 'status', '--porcelain', '--untracked-files=no'), 'Package source/pin changed')
                packages[package['name']] = package['rev']
            require(packages == previous['package_pins'], 'Dependency package pins changed')
            entry = git(root, 'ls-files', '--stage', '--', 'external_refs/openai-math').split()
            require(len(entry) == 4 and entry[0] == '160000' and entry[2] == '0', 'Invalid OAI gitlink')
            require(git(upstream, 'rev-parse', 'HEAD') == entry[1] == review['upstream_pin'] == previous['upstream_revision'],
                    'OAI revision changed')
            require(not git(upstream, 'diff', '--name-only', 'HEAD', '--'), 'OAI tracked source changed')
            require((upstream / 'lean/lean-toolchain').read_text().strip() == toolchain, 'OAI toolchain changed')
            require(next(p['rev'] for p in load(upstream / 'lean/lake-manifest.json')['packages']
                         if p['name'] == 'mathlib') == pin, 'OAI Mathlib pin changed')
            return packages

        packages = verify_pins()
        version = subprocess.check_output([str(lean), '--version'], text=True).strip()
        require(version == previous['compiler'] and sha(lean) == previous['compiler_executable_sha256'],
                'Compiler differs from native baseline')
        receipt.update({'compiler': version, 'compiler_executable_sha256': sha(lean),
                        'toolchain': toolchain, 'mathlib': pin, 'package_pins': packages,
                        'upstream_revision': review['upstream_pin']})
        paths, hashes, imports, order, active, blobs = {}, {}, {}, [], set(), {}

        def source(module):
            relative = Path(*module.split('.')).with_suffix('.lean')
            if module.startswith('OAI.'):
                return upstream / 'lean' / relative
            if module.startswith('InfoGeometryCore.'):
                return root / 'lib/InfoGeometryCore' / relative
            return root / 'lean' / relative

        def visit(module):
            require(module not in active, 'Import cycle')
            if module in paths:
                return
            path = source(module)
            require(path.is_file() and not path.is_symlink(), 'Missing or symlinked source: ' + module)
            data = path.read_bytes()
            paths[module], hashes[module] = path, hashlib.sha256(data).hexdigest()
            if module.startswith('OAI.'):
                relative = path.relative_to(upstream).as_posix()
                entry = git(upstream, 'ls-tree', 'HEAD', '--', relative).split()
                blob = subprocess.check_output(['git', 'hash-object', '--stdin'], cwd=upstream, input=data).decode().strip()
                require(len(entry) == 4 and entry[0] in {'100644', '100755'} and entry[1] == 'blob'
                        and entry[2] == blob == previous['external_source_blobs'][module], 'OAI blob mismatch')
                blobs[module] = blob
            deps = []
            clean = _strip_lean_comments_and_strings(data.decode())
            for line in re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)', clean, re.MULTILINE):
                for dep in line.split():
                    namespace = dep.split('.')[0]
                    require(namespace in {'InfoGeometry', 'InfoGeometryCore', 'DAG', 'OAI', 'Mathlib',
                                          'Lean', 'Std', 'Init', 'Batteries', 'Aesop', 'Qq'}, 'Unsupported import')
                    if namespace in {'InfoGeometry', 'InfoGeometryCore', 'DAG', 'OAI'}:
                        deps.append(dep)
            imports[module] = deps
            active.add(module)
            for dep in deps:
                visit(dep)
            active.remove(module)
            order.append(module)

        for owner in owners:
            visit(owner)
        require(set(paths) == set(previous['sources']), 'Closure changed; focused one-owner scope is insufficient')
        require({m for m in paths if hashes[m] != previous['sources'][m]} == {CONSUMER},
                'Exactly the reviewed consumer source must change')
        require(imports == previous['imports'], 'Import graph changed; request explicit wider repair scope')
        output, snapshot = work / 'oleans', work / 'lean'
        reused = {}
        for module in order:
            relative = Path(*module.split('.'))
            old_source = baseline / 'lean' / relative.with_suffix('.lean')
            require(sha(old_source) == previous['sources'][module], 'Baseline source snapshot changed')
            copied = snapshot / relative.with_suffix('.lean')
            copied.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(paths[module], copied)
            if module != CONSUMER:
                original = baseline / 'oleans' / relative.with_suffix('.olean')
                expected = previous['output_artifacts_sha256'][module]
                require(original.is_file() and not original.is_symlink() and sha(original) == expected,
                        'Baseline compiled artifact changed')
                destination = output / relative.with_suffix('.olean')
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(original, destination)
                require(sha(destination) == expected, 'Artifact copy mismatch')
                reused[module] = {'source_sha256': hashes[module], 'artifact_sha256': expected,
                                  'role': 'unchanged_selected_owner' if module in owners else 'dependency'}
        audit = root / 'verification/clifford-spectral/DeclarationAudit.lean'
        audit_copy = snapshot / 'CliffordSpectralDeclarationAudit.lean'
        shutil.copyfile(audit, audit_copy)
        receipt.update({'sources': hashes, 'imports': imports, 'compile_order': order,
                        'external_source_blobs': blobs, 'reused_artifacts': reused,
                        'artifact_provenance': 'Reused bytes match output hashes recorded by the prior native PASS receipt. Its initial dependency-checkpoint trust boundary remains documented in that receipt.'})
        save()
        package_dirs = [mathlib / '.lake/build/lib/lean']
        package_dirs += sorted((mathlib / '.lake/packages').glob('*/.lake/build/lib/lean'))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [output, *package_dirs])))

        def execute(command, log):
            nonlocal process
            print('CHECK ' + log.stem, flush=True)
            with log.open('w') as stream:
                process = subprocess.Popen(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                           start_new_session=True, pass_fds=(lock.fileno(),))
                while True:
                    try:
                        code = process.wait()
                        break
                    except KeyboardInterrupt:
                        print('Waiting for active compiler; no process terminated', flush=True)
            receipt['commands'].append({'argv': command, 'exit_code': code, 'log': log.name, 'log_sha256': sha(log)})
            save()
            require(code == 0, 'Native repair QA failed: ' + str(log))

        relative = Path(*CONSUMER.split('.'))
        destination = output / relative.with_suffix('.olean')
        destination.parent.mkdir(parents=True, exist_ok=True)
        execute([str(lean), '-j1', '-DwarningAsError=true', '--root=' + str(snapshot), '-o',
                 str(destination), str(snapshot / relative.with_suffix('.lean'))], work / (CONSUMER + '.log'))
        execute([str(lean), '-j1', '-DwarningAsError=true', '--root=' + str(snapshot), str(audit_copy)],
                work / 'declaration-audit.jsonl')
        audit_text = (work / 'declaration-audit.jsonl').read_text()
        receipt['audit_summary'] = validate_audit_output(audit_text, owners)

        def records(text):
            return {r['name']: r for line in text.splitlines() if line.strip()
                    for r in [json.loads(line)] if r.get('record') == 'declaration'}

        old_records, new_records = records(baseline_audit.read_text()), records(audit_text)
        require(all(name in new_records and new_records[name] == row for name, row in old_records.items()),
                'A baseline declaration audit record changed or disappeared')
        added = sorted(set(new_records) - set(old_records))
        require(added and all(new_records[name]['module'] == CONSUMER for name in added),
                'Only new consumer declarations may be added')
        receipt['audit_comparison'] = {'unchanged_baseline_records': len(old_records),
                                       'added_consumer_declarations': added, 'removed_or_changed': []}
        receipt['output_artifacts_sha256'] = {
            m: sha(output / Path(*m.split('.')).with_suffix('.olean')) for m in order}
        require(verify_pins() == packages, 'Dependency pins changed during QA')
        for module, path in paths.items():
            require(sha(path) == hashes[module]
                    and sha(snapshot / Path(*module.split('.')).with_suffix('.lean')) == hashes[module],
                    'Current or snapshot source changed during QA')
            if module in reused:
                require(receipt['output_artifacts_sha256'][module] == reused[module]['artifact_sha256'],
                        'Reused artifact changed during QA')
        for path, digest in controls.items():
            require(sha(Path(path)) == digest, 'Controlled input changed during QA: ' + path)
        require(sha(audit_copy) == sha(audit), 'Audit snapshot changed')
        receipt['status'] = 'PASS'
        save()
        print('PASS: changed consumer, full audit, unchanged baseline records and final provenance', flush=True)
    except BaseException as error:
        receipt['status'], receipt['error'] = 'FAIL', str(error)
        save()
        raise
    finally:
        if process is not None:
            while process.poll() is None:
                try:
                    process.wait()
                except KeyboardInterrupt:
                    continue
        lock.release()


if __name__ == '__main__':
    main()
