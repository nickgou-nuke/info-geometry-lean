#!/usr/bin/env python3
"""Verify the exact Souto Möbius source closure; this is NOT the root Lake gate.

Install under tools/quality/. Select the pinned lean/lake through PATH.
cache.json schema: {"schema": 1, "context": <report.cache_context>, "modules":
{module: {"fingerprint": str, "olean": relative_path, "artifacts": {path: sha256},
"command": [str], "returncode": 0, "log": relative_path, "log_sha256": str}}}.
All paths are relative to --output. A seed must describe genuine successful
exact-source compiler outputs and their full logs, never merely matching files.
Selected owners and the final import module always compile afresh.
The source-closure/provenance checker and native legacy-owner enumeration are
reused from the reviewed null-cone checker in commit f3b655029e444bd5a6435c94d1e1c23ec695795f.
This uses direct Lean commands, not Lake target options; warnings remain in
logs and do not independently fail compilation. Root gates remain separate.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.build_lock import BuildLock, DEFAULT_BUILD_LOCK_PATH
from tools.infra.ci_bootstrap import verify_version
from tools.quality.check_reviewed_prs import closure, repository_source_fingerprint
from tools.quality.check_hyperbolic_kms import audit_source
from tools.quality.check_hestenes_uncertainty import artifacts_for, digest

TARGETS = ['InfoGeometry.' + name for name in (
    'Topology.ComplexPeriodCylinder', 'Analysis.ConjugateReflectionLogDeriv',
    'Arithmetic.SymmetricStripPolynomialCounterexample',
    'Analysis.PairedPoleCircleIntegral', 'Arithmetic.RiemannZetaConjugation')]
IMPORT_TARGET = 'InfoGeometry.Arithmetic.SoutoMobiusAudit'
HELPERS = ('tools/build_lock.py', 'tools/infra/ci_bootstrap.py',
           'tools/quality/check_reviewed_prs.py', 'tools/quality/check_hyperbolic_kms.py',
           'tools/quality/check_hestenes_uncertainty.py', 'tools/quality/reviewed_audit_source.py')


def audit_source_with_legacy_owner_enumeration(targets):
    """Keep native checks while enumerating complete legacy-owner name tables."""
    source = audit_source(targets)
    old_loop = """  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
"""
    end = '  if count == 0 then throwError "No declarations audited"\n'
    if source.count(old_loop) != 1 or source.count(end) != 1:
        raise RuntimeError('Maintained axiom-audit template changed; review owner enumeration adapter')
    prefix, tail = source.split(old_loop, 1)
    body, suffix = tail.split(end, 1)
    if (not body.startswith('    if info.isUnsafe || info.isPartial then\n')
            or any(line.strip() and not line.startswith('    ') for line in body.splitlines())):
        raise RuntimeError('Maintained axiom-audit validation body changed shape')
    owner_loop = """  let constants := env.constants
  let mut seenOwners : NameSet := {}
  let mut seenDecls : NameSet := {}
  for owner in targets do
    if seenOwners.contains owner then
      throwError "Duplicate audit target module: {owner}"
    seenOwners := seenOwners.insert owner
    let some idx := env.getModuleIdx? owner |
      throwError "Audit target module is not imported: {owner}"
    let some imported := env.header.modules[idx.toNat]? |
      throwError "Missing import metadata for audit target: {owner}"
    if !imported.hasData || imported.module != owner then
      throwError "Missing or mismatched kernel data for audit target: {owner}"
    let some data := env.header.moduleData[idx.toNat]? |
      throwError "Missing module data for audit target: {owner}"
    if data.isModule then
      throwError "This scoped enumeration requires legacy module data: {owner}"
    for name in data.constNames ++ data.extraConstNames do
      if env.getModuleIdxFor? name != some idx then continue
      let some info := constants.find? name | continue
      if seenDecls.contains name then continue
      seenDecls := seenDecls.insert name
"""
    return prefix + owner_loop + ''.join('  ' + line for line in body.splitlines(keepends=True)) + end + suffix


def context_identity(inputs, banner, paths):
    """Shared with a provenance-checked initial cache seeder."""
    return hashlib.sha256(json.dumps([inputs, banner, paths], sort_keys=True).encode()).hexdigest()


def native_dependencies(mathlib, command, phase):
    """Verify the manifest-selected Git roots and effective package sources."""
    def beneath(root, value):
        relative = Path(value)
        path = root / relative
        if relative.is_absolute() or '..' in relative.parts or path != path.resolve():
            raise RuntimeError('Escaping or linked native package path: ' + str(path))
        return path

    manifest = json.loads((mathlib / 'lake-manifest.json').read_text())
    packages = beneath(mathlib, manifest['packagesDir'])
    records = {}
    for package in manifest['packages']:
        name, pin = package['name'], package['rev']
        if (package['type'] != 'git' or Path(name).name != name or name in {'', '.', '..'}
                or name in records or not re.fullmatch('[0-9a-f]{40}', pin)):
            raise RuntimeError('Invalid native manifest package: ' + str(name))
        checkout = beneath(packages, name)
        source = beneath(checkout, package.get('subDir') or '')
        config = beneath(source, package['configFile'])
        label = 'native-' + phase + '-' + name
        actual = command(label + '-root', ['git', 'rev-parse', '--show-toplevel'], checkout)[0].strip()
        if Path(actual).resolve() != checkout or (checkout / '.git').is_file() or not config.is_file():
            raise RuntimeError('Native Git root or subDir/config mismatch: ' + name)
        command(label + '-config', ['git', 'ls-files', '--error-unmatch', '--',
                                  str(config.relative_to(checkout))], checkout)
        if command(label + '-head', ['git', 'rev-parse', 'HEAD'], checkout)[0].strip() != pin:
            raise RuntimeError('Native dependency revision mismatch: ' + name)
        if command(label + '-clean', ['git', 'status', '--porcelain', '--untracked-files=normal'], checkout)[0].strip():
            raise RuntimeError('Dirty native dependency: ' + name)
        records[name] = {'revision': pin, 'checkout': str(checkout), 'source': str(source),
                         'config': str(config), 'config_sha256': digest(config)}
    return records


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument('--mathlib-root', type=Path, default=ROOT / '.lake/packages/mathlib')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--hydrate-cache', action='store_true', help='Fetch only actual Mathlib imports')
    parser.add_argument('--target', action='append', help='Select owners for a development check')
    args = parser.parse_args()
    mathlib, out = args.mathlib_root.resolve(), args.output.resolve()
    protected = [ROOT / p for p in ('lean', 'src', 'tools', 'lib', 'proofs')] + [mathlib]
    if out == ROOT or out in ROOT.parents or any(out == p or out in p.parents or p in out.parents for p in protected):
        raise RuntimeError('Output must not overlap source or dependency directories')
    if (ROOT / '.git').is_file() or any(p.is_symlink() for p in (
            ROOT / '.lake', ROOT / '.lake/packages', args.mathlib_root, out / 'src')):
        raise RuntimeError('Linked worktree, Lake root, dependency, or source output is unsupported')
    out.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix='run-', dir=out))
    src, lib = out / 'src', run / 'lib'
    src.mkdir(exist_ok=True)
    lib.mkdir()
    report = {'status': 'pending', 'modules': [], 'commands': [],
              'scope': 'Exact repository source closure; selected-owner axiom enumeration; NOT root Lake gate',
              'limitations': ['No exhaustive aggregator or root-package acceptance',
                              'Direct Lean compilation does not apply root Lake target options',
                              'Warnings are logged; compilation fails on the native exit status',
                              'Unused declarations of dependency owners are not separately audited'],
              'run': str(run.relative_to(out)), 'argv': sys.argv, 'axiom_audit_passed': False}
    cache_path, cache = out / 'cache.json', {'schema': 1, 'modules': {}}
    env, descriptors = {**os.environ, 'LEAN_NUM_THREADS': '1'}, ()
    lock = BuildLock(DEFAULT_BUILD_LOCK_PATH, 'Souto Möbius-verification', block=True)
    locked = cache_loaded = False

    def command(label, argv, cwd, *, check=True):
        result = subprocess.run(argv, cwd=cwd, env=env, pass_fds=descriptors, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        log = run / (label + '.log')
        log.write_text(result.stdout + result.stderr)
        record = {'command': argv, 'cwd': str(cwd), 'returncode': result.returncode,
                  'log': str(log.relative_to(out)), 'log_sha256': digest(log)}
        report['commands'].append(record)
        if check and result.returncode:
            raise RuntimeError(f'{label}: exit {result.returncode}; see {log}')
        return result.stdout, record

    try:
        lock.acquire()
        locked = True
        descriptors = (lock.fileno(),)
        if cache_path.exists():
            cache = json.loads(cache_path.read_text())
        cache_loaded = True
        active, _ = command('processes', ['ps', '-eo', 'comm='], ROOT)
        if any(p.strip() in {'lean', 'lake', 'leanc'} for p in active.splitlines()):
            raise RuntimeError('Concurrent Lean/Lake compiler detected')
        report['revision'] = command('revision', ['git', 'rev-parse', 'HEAD'], ROOT)[0].strip()
        toolchain = (ROOT / 'lean-toolchain').read_text()
        manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
        pin = next(p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib')
        if not re.fullmatch('[0-9a-f]{40}', pin):
            raise RuntimeError('Mathlib requires an exact commit pin')
        if Path(command('mathlib-root', ['git', 'rev-parse', '--show-toplevel'], mathlib)[0].strip()).resolve() != mathlib:
            raise RuntimeError('Mathlib is not its own Git source root')
        if command('mathlib-head', ['git', 'rev-parse', 'HEAD'], mathlib)[0].strip() != pin:
            raise RuntimeError('Mathlib HEAD differs from the repository pin')
        if command('mathlib-clean', ['git', 'status', '--porcelain'], mathlib)[0].strip():
            raise RuntimeError('Mathlib source checkout is dirty')
        if (mathlib / 'lean-toolchain').read_text().strip() != toolchain.strip():
            raise RuntimeError('Mathlib toolchain differs from the repository pin')
        (src / 'lean-toolchain').write_text(toolchain)
        banner = command('lean-version', ['lean', '--version'], src)[0].strip()
        verify_version(toolchain, banner)
        targets = args.target or [*TARGETS, IMPORT_TARGET]
        ordered, dependencies, native = closure(ROOT, targets)
        inputs = {str(p): digest(p) for p in [Path(__file__), ROOT / 'lean-toolchain',
                  ROOT / 'lake-manifest.json', mathlib / 'lake-manifest.json', *[ROOT / p for p in HELPERS]]}
        packages = native_dependencies(mathlib, command, 'start')
        inputs.update({p['config']: p['config_sha256'] for p in packages.values()})
        report['native_dependencies'] = packages
        if args.hydrate_cache and native:
            command('cache-hydration', ['lake', 'exe', 'cache', 'get', *sorted(native)], mathlib)
        path = command('native-path', ['lake', 'env', 'printenv', 'LEAN_PATH'], mathlib)[0].strip()
        paths = [str((mathlib / p).resolve()) for p in path.split(os.pathsep) if p]
        prefix = Path(command('lean-prefix', ['lean', '--print-prefix'], src)[0].strip()).resolve()
        expected_paths = {str(mathlib / '.lake/build/lib/lean'), str(prefix / 'lib/lean'),
                          *[str(Path(p['source']) / '.lake/build/lib/lean') for p in packages.values()]}
        if len(paths) != len(set(paths)) or set(paths) != expected_paths:
            raise RuntimeError('Native LEAN_PATH does not match verified package source roots')
        if any((Path(p) / 'InfoGeometry').exists() for p in paths):
            raise RuntimeError('Native search path contains shadowing repository outputs')
        env['LEAN_PATH'] = os.pathsep.join([str(lib), *paths])
        context = context_identity(inputs, banner, [str(mathlib), *paths])
        hashes, fingerprints = {}, {}
        for module in ordered:
            relative = module.replace('.', '/') + '.lean'
            data = (ROOT / 'lean' / relative).read_bytes()
            destination = src / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            hashes[module] = hashlib.sha256(data).hexdigest()
            fingerprints[module] = repository_source_fingerprint(module, 'lean/' + relative,
                hashes[module], toolchain, pin, [context, *[fingerprints[d] for d in dependencies[module]]])
        report.update(targets=targets, toolchain=toolchain.strip(), mathlib=pin, lean_version=banner,
            source_sha256=hashes, fingerprints=fingerprints, dependencies=dependencies,
            native_imports=sorted(native), cache_context=context, input_sha256=inputs, lean_path=env['LEAN_PATH'])
        if cache.get('schema') != 1 or cache.get('context') != context:
            cache = {'schema': 1, 'modules': {}}
        cache['context'] = context
        for module in ordered:
            destination = lib / (module.replace('.', '/') + '.olean')
            destination.parent.mkdir(parents=True, exist_ok=True)
            old = cache['modules'].get(module, {})
            old_destination, old_log = out / old.get('olean', 'missing'), out / old.get('log', 'missing')
            reusable = (module not in targets and old.get('fingerprint') == fingerprints[module]
                and old.get('returncode') == 0 and old_destination.resolve().is_relative_to(out)
                and old_log.resolve().is_relative_to(out) and old_log.is_file()
                and digest(old_log) == old.get('log_sha256') and old.get('olean') in old.get('artifacts', {})
                and artifacts_for(old_destination, out) == old['artifacts'])
            if reusable:
                for name in old['artifacts']:
                    copied = destination.parent / Path(name).name
                    shutil.copy2(out / name, copied)
                    if digest(copied) != old['artifacts'][name]:
                        raise RuntimeError('Cached artifact changed during copying: ' + name)
                record = {**old, 'reused': True}
            else:
                _, record = command(module, ['lean', '-o', str(destination),
                    str(src / (module.replace('.', '/') + '.lean'))], src, check=False)
                record['reused'] = False
            record.update(module=module, fingerprint=fingerprints[module],
                olean=str(destination.relative_to(out)), artifacts=artifacts_for(destination, out))
            report['modules'].append(record)
            print('REUSE' if reusable else 'CHECK', module, record['returncode'], flush=True)
            if record['returncode'] or record['olean'] not in record['artifacts']:
                raise RuntimeError('Source compilation failed: ' + module)
            cache['modules'][module] = record
        audit = src / 'SoutoMobiusRunnerAudit.lean'
        audit.write_text(audit_source_with_legacy_owner_enumeration(targets))
        evidence, audit_record = command('axioms', ['lean', str(audit)], src)
        declarations = re.findall(r'^AUDIT_DECL: (\S+): (\S+): (.*)$', evidence, re.MULTILINE)
        counts = Counter(owner for owner, _, _ in declarations)
        totals = re.findall(r'^AUDIT_COUNT: (\d+)$', evidence, re.MULTILINE)
        axioms = re.findall(r'^AUDIT_AXIOMS: (.*)$', evidence, re.MULTILINE)
        if (len(totals) != 1 or int(totals[0]) != len(declarations) or len(axioms) != 1
                or any(counts[m] == 0 for m in targets if m != IMPORT_TARGET) or not set(counts) <= set(targets)
                or len({name for _, name, _ in declarations}) != len(declarations)):
            raise RuntimeError('Incomplete or inconsistent native declaration audit')
        for module, expected in hashes.items():
            relative = module.replace('.', '/') + '.lean'
            if digest(ROOT / 'lean' / relative) != expected or digest(src / relative) != expected:
                raise RuntimeError('Source changed during verification: ' + module)
        if any(digest(Path(p)) != value for p, value in inputs.items()):
            raise RuntimeError('Runner, helper, or pinned configuration changed during verification')
        if command('mathlib-head-final', ['git', 'rev-parse', 'HEAD'], mathlib)[0].strip() != pin:
            raise RuntimeError('Mathlib revision changed during verification')
        if command('mathlib-clean-final', ['git', 'status', '--porcelain'], mathlib)[0].strip():
            raise RuntimeError('Mathlib source changed during verification')
        if native_dependencies(mathlib, command, 'end') != packages:
            raise RuntimeError('Native dependency provenance changed during verification')
        report.update(status='passed', axiom_audit_passed=True, axiom_audit=audit_record, audit_source_sha256=digest(audit),
                      declaration_counts=dict(counts), declarations=declarations, axioms=axioms[0])
    except BaseException as error:
        report.update(status='failed', error=str(error))
        raise
    finally:
        try:
            payload = json.dumps(report, indent=2) + '\n'
            (run / 'status.json').write_text(payload)
            if locked:
                (out / 'status.json').write_text(payload)
                if cache_loaded:
                    cache_path.write_text(json.dumps(cache, indent=2) + '\n')
        finally:
            lock.release()


if __name__ == '__main__':
    main()
