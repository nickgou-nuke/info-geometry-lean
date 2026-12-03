#!/usr/bin/env python3
# Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: InfoGeometry Engine Contributors
"""Independent, source-allowlisted native acceptance for the real Dirac/Gaussian owners.

This runner has no successful check-only or skip-audit mode. A successful exit
requires frozen reviewed sources, verified compiled artifacts, independent static
reruns, and an independent owned-declaration Lean audit under BuildLock. Its
scope is the selected five owners and their 21 repository imports, not a complete
repository Lake build. Native execution belongs to the CI/QA handoff only.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import asdict
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tarfile

OWNERS = (
    'InfoGeometry.Analysis.RealGaussianPairIntegrals',
    'InfoGeometry.Analysis.RealGaussianProductDerivatives',
    'InfoGeometry.Physics.RealDiracHamiltonian',
    'InfoGeometry.Physics.AxialGaussianWidth',
    'InfoGeometry.Physics.RealDiracGaussianMatrixElements',
)
DEPENDENCIES = (
    'InfoGeometry.Algebra.FiniteSpinAlgebra',
    'InfoGeometry.Canonical.KreinMajoranaBlockInvariance',
    'InfoGeometry.Clifford.DaviauRealDirac8x8',
    'InfoGeometry.OperatorAlgebra.ChiralPolarization',
    'InfoGeometry.Geometry.KreinIsotropicCone',
    'InfoGeometry.Meta.OwnerTarget',
    'InfoGeometry.OperatorAlgebra.DrazinRepresentedSplit',
    'InfoGeometry.OperatorAlgebra.KreinIsotropicCone',
    'InfoGeometry.OperatorAlgebra.TomitaCartanSplit',
    'InfoGeometry.OperatorAlgebra.ChiralProjectorFromInvolution',
    'InfoGeometry.Core.IdempotencyDefect',
    'InfoGeometry.Core.PeirceDecomposition',
    'InfoGeometry.QuantumContext.MassAsCommutantCoupling',
    'InfoGeometry.Algebra.IdempotentCornerCommutant',
    'InfoGeometry.CliffordWeyl.ChiralIdeals',
    'InfoGeometry.OperatorAlgebra.EnergySignInvolution',
)
NATIVE_HELPERS = (
    'tools/quality/check_clifford_dirac.py',
    'tools/quality/check_reviewed_prs.py',
    'tools/quality/reviewed_audit_source.py',
    'tools/build_lock.py',
)
STATIC_HELPERS = (
    'tools/quality/placeholder_audit.py',
    'tools/quality/audit_constructivity.py',
    'tools/quality/semantic_vacuity_gate.py',
    'tools/quality/semantic_vacuity_patterns.json',
    'tools/quality/common.py',
    'tools/pathing.py',
    'tools/__init__.py',
    'tools/quality/__init__.py',
)
SCOPE_PATH = 'docs/verification/RELATIVISTIC_FMD_QA_SCOPE.json'
RUNNER_PATH = 'tools/quality/check_relativistic_fmd_acceptance.py'
TOOLCHAIN = 'leanprover/lean4:v4.34.1'
MATHLIB_PIN = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
ARCHIVE_SHA256 = '47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4'
ARCHIVE_ROOT = 'lean-4.34.1-linux'
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
HEADER = ('/-\nCopyright (c) 2026 InfoGeometry Authors. All rights reserved.\n'
          'Released under Apache 2.0 license as described in the file LICENSE.\n'
          'Authors: InfoGeometry Engine Contributors\n-/\n')
SHA256 = re.compile(r'[0-9a-f]{64}')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest_stream(stream):
    value = hashlib.sha256()
    for block in iter(lambda: stream.read(1024 * 1024), b''):
        value.update(block)
    return value.hexdigest()


def digest(path):
    with Path(path).open('rb') as stream:
        return digest_stream(stream)


def json_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f'Duplicate JSON key: {key}')
        result[key] = value
    return result


def read_json(path):
    return json.loads(Path(path).read_text(), object_pairs_hook=json_pairs)


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')


def child(base, relative):
    base, relative = Path(base).resolve(), Path(relative)
    require(not relative.is_absolute() and '..' not in relative.parts,
            f'Invalid relative evidence path: {relative}')
    result = (base / relative).resolve()
    require(result.is_relative_to(base), f'Path escapes evidence root: {relative}')
    return result


def regular_tree(base):
    """Return every file, rejecting symlink-based or special-file shadow paths."""
    base = Path(base)
    require(base.is_dir() and not base.is_symlink(), f'Missing/nonregular tree: {base}')
    result = {}
    for entry in base.rglob('*'):
        require(not entry.is_symlink(), f'Symlink in proof evidence tree: {entry}')
        if entry.is_dir():
            continue
        require(entry.is_file(), f'Special file in proof evidence tree: {entry}')
        result[entry.relative_to(base).as_posix()] = digest(entry)
    return result


def command(argv, cwd, *, env=None, pass_fds=(), record=None, log=None):
    if record is not None:
        record.setdefault('commands', []).append({'argv': list(map(str, argv)), 'cwd': str(cwd)})
    result = subprocess.run(list(map(str, argv)), cwd=cwd, env=env, pass_fds=pass_fds,
                            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if log is not None:
        Path(log).write_text(result.stdout)
    if record is not None:
        record['commands'][-1]['returncode'] = result.returncode
        if log is not None:
            record['commands'][-1]['log_sha256'] = digest(log)
    require(result.returncode == 0, f'Command exited {result.returncode}: {argv!r}\n{result.stdout[-3000:]}')
    return result.stdout.strip()


def require_passed_report(report):
    require(report.get('status') == 'passed',
            f"Native report has not passed: {report.get('status')!r}; {report.get('error', '')}")
    require(report.get('audit_required') is True, 'Development or skip-audit report cannot be accepted')
    require(not report.get('error'), 'Passed report also contains an error')


def validate_scope(scope):
    require(scope.get('schema_version') == 1, 'Unknown QA scope schema')
    require(scope.get('binding_state') == 'independently_reviewed',
            'Final source allowlist remains unbound; independent source review is required')
    require(scope.get('owners') == list(OWNERS), 'Selected owner scope changed')
    expected = set(OWNERS) | set(DEPENDENCIES)
    require(len(scope.get('closure_modules', [])) == 21
            and set(scope['closure_modules']) == expected, 'Expected 21-module scope changed')
    require(set(scope.get('source_sha256', {})) == expected, 'Incomplete source allowlist')
    require(set(scope.get('source_paths', {})) == expected, 'Incomplete source-origin allowlist')
    for module, value in scope['source_sha256'].items():
        require(isinstance(value, str) and SHA256.fullmatch(value), f'Unbound source digest: {module}')
        require(scope['source_paths'][module] == 'lean/' + module.replace('.', '/') + '.lean',
                f'Unexpected source origin: {module}')
    helpers = set(NATIVE_HELPERS) | set(STATIC_HELPERS)
    require(set(scope.get('helper_sha256', {})) == helpers, 'Incomplete verification-helper allowlist')
    for relative, value in scope['helper_sha256'].items():
        require(isinstance(value, str) and SHA256.fullmatch(value), f'Unbound helper digest: {relative}')
    require(isinstance(scope.get('qa_runner_sha256'), str)
            and SHA256.fullmatch(scope['qa_runner_sha256']), 'QA runner digest remains unbound')
    require(scope.get('toolchain') == TOOLCHAIN and scope.get('mathlib_revision') == MATHLIB_PIN,
            'Dependency pins differ from the independently reviewed scope')
    require(scope.get('lean_archive_sha256') == ARCHIVE_SHA256, 'Lean release digest changed')
    require(scope.get('fingerprint_version') == 2, 'Source fingerprint scheme changed')
    require(scope.get('allowed_axioms') == sorted(ALLOWED_AXIOMS), 'Axiom policy changed')
    require(scope.get('require_fresh_compilation') is True, 'Fresh-closure policy changed')


def audit_inventory(text, targets, parse_audit_output):
    require(not re.search(r'\b(?:warning|error):', text), 'Native audit contains compiler diagnostics')
    counts = parse_audit_output(text, targets)
    pairs = re.findall(r'^AUDIT_DECL: (\S+): (\S+)$', text, re.MULTILINE)
    require(len(pairs) == len({name for _, name in pairs}), 'Duplicate audited declaration')
    require(dict(Counter(owner for owner, _ in pairs)) == counts,
            'Individual declarations do not reconcile with module counts')
    markers = re.findall(r'^AUDIT_AXIOMS: (.*)$', text, re.MULTILINE)
    require(len(markers) == 1, 'Missing or duplicate completed axiom marker')
    match = re.fullmatch(r'\[([^\[\]]*)\]', markers[0])
    require(match is not None, 'Unrecognized completed axiom marker')
    axioms = [part.strip() for part in match.group(1).split(',') if part.strip()]
    require(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
            'Duplicate or nonstandard axioms')
    return {'counts': counts, 'declarations': sorted(pairs), 'total': len(pairs),
            'axioms': sorted(axioms), 'raw_axiom_markers': markers}


def runtime_tree(runtime):
    """Hash regular files and record literal links without following link directories."""
    runtime = Path(runtime).resolve()
    result = {}
    for directory, dirs, files in os.walk(runtime, followlinks=False):
        for name in dirs + files:
            path = Path(directory) / name
            relative = path.relative_to(runtime).as_posix()
            if path.is_symlink():
                require(path.resolve().is_relative_to(runtime), f'Runtime link escapes prefix: {path}')
                result[relative] = 'symlink:' + os.readlink(path)
            elif path.is_file():
                result[relative] = 'sha256:' + digest(path)
            else:
                require(path.is_dir(), f'Special runtime file: {path}')
    return result


def archive_relative(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and '..' not in path.parts and path.parts
            and path.parts[0] == ARCHIVE_ROOT, f'Unexpected release archive path: {name}')
    return PurePosixPath(*path.parts[1:]).as_posix()


def verify_runtime_archive(archive, lean):
    """Bind the actual executable and complete extracted runtime to the pinned archive."""
    require(digest(archive) == ARCHIVE_SHA256, 'Lean archive checksum mismatch')
    require(lean.name == 'lean' and lean.parent.name == 'bin' and lean.is_file()
            and os.access(lean, os.X_OK), '--lean must name the extracted release bin/lean')
    runtime = lean.parent.parent.resolve()
    expected, hardlinks = {}, {}
    process = subprocess.Popen(['zstd', '-q', '-d', '-c', '--', str(archive)],
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    try:
        require(process.stdout is not None, 'Cannot read verified archive stream')
        with tarfile.open(fileobj=process.stdout, mode='r|') as stream:
            for member in stream:
                relative = archive_relative(member.name)
                if member.isdir():
                    require((runtime / relative).is_dir(), f'Missing runtime directory: {relative}')
                    continue
                require(relative not in expected and relative not in hardlinks,
                        f'Duplicate runtime archive entry: {relative}')
                if member.isfile():
                    contents = stream.extractfile(member)
                    require(contents is not None, f'Missing archive file contents: {relative}')
                    with contents:
                        expected[relative] = 'sha256:' + digest_stream(contents)
                elif member.issym():
                    expected[relative] = 'symlink:' + member.linkname
                elif member.islnk():
                    hardlinks[relative] = archive_relative(member.linkname)
                else:
                    raise ValueError(f'Unsupported special file in pinned runtime archive: {relative}')
        process.stdout.close()
        error = process.stderr.read().decode(errors='replace') if process.stderr else ''
        require(process.wait() == 0, 'Unable to decompress pinned runtime archive: ' + error)
    finally:
        if process.stdout:
            process.stdout.close()
        if process.poll() is None:
            process.terminate()
            process.wait()
        if process.stderr:
            process.stderr.close()
    while hardlinks:
        resolved = [name for name, target in hardlinks.items() if target in expected]
        require(resolved, 'Unresolved or cyclic runtime archive hardlinks')
        for name in resolved:
            expected[name] = expected[hardlinks.pop(name)]
    actual = runtime_tree(runtime)
    require(actual == expected, 'Extracted Lean runtime differs from the verified release archive')
    require('bin/lean' in actual, 'Archive does not contain the selected Lean executable')
    return runtime, actual


def checked_packages(mathlib):
    """Only manifest-declared, revision-matched package checkouts may supply imports."""
    manifest_file = mathlib / 'lake-manifest.json'
    manifest = read_json(manifest_file)
    declared = {}
    for entry in manifest['packages']:
        name, revision = entry.get('name'), entry.get('rev')
        require(isinstance(name, str) and re.fullmatch(r"[A-Za-z0-9_'-]+", name)
                and name not in declared, 'Malformed or duplicate pinned package name')
        require(entry.get('type') == 'git' and isinstance(revision, str)
                and re.fullmatch(r'[0-9a-f]{40}', revision), f'Unpinned package: {name}')
        declared[name] = revision
    package_root = mathlib / '.lake/packages'
    require(package_root.is_dir() and not package_root.is_symlink(), 'Missing or symlinked package root')
    present = {path.name: path for path in package_root.iterdir() if path.is_dir() or path.is_symlink()}
    require(set(present) <= set(declared), 'Unmanifested package directory in dependency cache')
    checked, libraries = {}, []
    for name, checkout in sorted(present.items()):
        require(not checkout.is_symlink(), f'Symlinked dependency checkout: {name}')
        require(Path(command(['git', 'rev-parse', '--show-toplevel'], checkout)).resolve() == checkout.resolve(),
                f'Package is not its own checkout: {name}')
        revision = command(['git', 'rev-parse', 'HEAD'], checkout)
        require(revision == declared[name], f'Pinned dependency revision mismatch: {name}')
        command(['git', 'diff', '--exit-code', 'HEAD', '--'], checkout)
        library = checkout / '.lake/build/lib/lean'
        has_library = library.is_dir()
        if has_library:
            require(not library.is_symlink() and library.resolve().is_relative_to(checkout.resolve()),
                    f'Package import library escapes its checkout: {name}')
            libraries.append(library)
        checked[name] = {'revision': revision, 'has_library': has_library}
    return {'manifest_sha256': digest(manifest_file), 'packages': checked}, sorted(libraries)


def verify_snapshot(repo, report_dir, mathlib, scope, scope_file):
    """Reconcile source, artifact and audit evidence without invoking Lean or Lake."""
    report = read_json(report_dir / 'report.json')
    require_passed_report(report)
    targets = report.get('targets')
    require(isinstance(targets, list) and len(targets) == 5
            and len(set(targets)) == 5 and set(targets) == set(OWNERS), 'Wrong selected owner set')
    helpers = {path: digest(child(repo, path)) for path in scope['helper_sha256']}
    require(helpers == scope['helper_sha256'], 'A reviewed verification helper changed')
    require(digest(__file__) == scope['qa_runner_sha256'], 'Independent QA runner changed')
    require(digest(child(repo, RUNNER_PATH)) == scope['qa_runner_sha256'], 'Tracked QA runner differs')
    require(report.get('verification_source_sha256') == {p: helpers[p] for p in NATIVE_HELPERS},
            'Native checker helper fingerprints differ')
    require(report.get('mathlib') == MATHLIB_PIN and report.get('toolchain') == TOOLCHAIN,
            'Reported dependency pins differ')
    require(report.get('fingerprint_version') == 2, 'Unexpected reported fingerprint scheme')
    head = command(['git', 'rev-parse', 'HEAD'], repo)
    require(report.get('local_revision') == head, 'Native report is not bound to repository HEAD')
    if os.environ.get('SOURCE_REV'):
        require(os.environ['SOURCE_REV'] == head, 'SOURCE_REV differs from the checked source HEAD')
    protected = [*scope['source_paths'].values(), *helpers, SCOPE_PATH, RUNNER_PATH,
                 'lean-toolchain', 'lake-manifest.json']
    command(['git', 'ls-files', '--error-unmatch', '--', *protected], repo)
    command(['git', 'diff', '--exit-code', 'HEAD', '--', *protected], repo)
    manifest = read_json(repo / 'lake-manifest.json')
    require([p['rev'] for p in manifest['packages'] if p['name'] == 'mathlib'] == [MATHLIB_PIN],
            'Repository Mathlib pin changed')
    require(command(['git', 'rev-parse', 'HEAD'], mathlib) == MATHLIB_PIN, 'Mathlib checkout revision changed')
    command(['git', 'diff', '--exit-code', 'HEAD', '--'], mathlib)
    package_info, package_libraries = checked_packages(mathlib)
    for path in [repo / 'lean-toolchain', mathlib / 'lean-toolchain', report_dir / 'src/lean-toolchain']:
        require(path.read_text().strip() == TOOLCHAIN, f'Toolchain file mismatch: {path}')
    version = re.search(r'\bversion ([^, ]+)', report.get('lean_version', ''))
    require(version is not None and version.group(1) == TOOLCHAIN.rsplit(':v', 1)[-1],
            'Native report Lean version differs')

    sys.path.insert(0, str(repo))
    from tools.quality.check_reviewed_prs import closure
    from tools.quality.reviewed_audit_source import audit_source, parse_audit_output
    ordered, dependencies, native = closure(repo, targets, allow_root_proofs=True)
    expected = set(scope['closure_modules'])
    require(len(ordered) == 21 and set(ordered) == expected, 'Live repository closure changed')
    require(dependencies == scope['repository_import_dependencies'], 'Reviewed import graph changed')
    require(report.get('repository_import_dependencies') == dependencies, 'Reported import graph differs')
    for key in ['source_paths', 'source_sha256', 'fingerprints']:
        require(set(report.get(key, {})) == expected, f'Incomplete {key} coverage')
    require(report['source_paths'] == scope['source_paths'], 'Source origins differ from allowlist')
    require(report['source_sha256'] == scope['source_sha256'], 'Reported source bytes are not independently reviewed')
    records = report.get('modules')
    require(isinstance(records, list) and len(records) == 21, 'Incomplete compilation coverage')
    by_module = {entry['module']: entry for entry in records}
    require(len(by_module) == 21 and set(by_module) == expected, 'Duplicate or unexpected compilation module')
    sources, fingerprints, artifacts, warnings, logs = {}, {}, {}, {}, {}
    expected_source_files = {'lean-toolchain', 'CliffordDiracAudit.lean'}
    required_evidence = {'report.json', 'axioms.log', 'src/CliffordDiracAudit.lean'}
    for module in ordered:
        copied_relative = module.replace('.', '/') + '.lean'
        expected_source_files.add(copied_relative)
        original = child(repo, scope['source_paths'][module])
        copied = child(report_dir / 'src', copied_relative)
        source_hash = digest(original)
        require(source_hash == digest(copied) == scope['source_sha256'][module],
                f'Live/copied/reviewed source mismatch: {module}')
        sources[module] = source_hash
        payload = [2, module, scope['source_paths'][module], source_hash, TOOLCHAIN,
                   MATHLIB_PIN, [fingerprints[d] for d in dependencies[module]]]
        fingerprint = hashlib.sha256(json.dumps(payload).encode()).hexdigest()
        require(report['fingerprints'][module] == fingerprint, f'Dependency fingerprint mismatch: {module}')
        fingerprints[module] = fingerprint
        entry = by_module[module]
        require(type(entry.get('returncode')) is int and entry['returncode'] == 0
                and not entry.get('blocked_by'), f'Module did not compile: {module}')
        require(entry.get('reused') is False, f'Fresh native closure contains reused module: {module}')
        require(type(entry.get('warnings')) is int and entry['warnings'] >= 0,
                f'Missing compiler warning count: {module}')
        log_name = module + '.log'
        log_text = child(report_dir, log_name).read_text()
        warnings[module] = len(re.findall(r'\bwarning:', log_text))
        require(warnings[module] == entry['warnings'], f'Compiler log warning mismatch: {module}')
        if module in OWNERS:
            require(warnings[module] == 0, f'Selected owner has compiler warnings: {module}')
        logs[log_name] = digest(report_dir / log_name)
        required_evidence.add(log_name)
        files = entry.get('artifacts')
        main = 'lib/' + module.replace('.', '/') + '.olean'
        require(isinstance(files, dict) and main in files, f'No primary compiled artifact: {module}')
        for relative, value in files.items():
            require(relative.startswith(main) and isinstance(value, str) and SHA256.fullmatch(value),
                    f'Invalid module artifact record: {relative}')
            require(relative not in artifacts, f'Duplicate compiled artifact: {relative}')
            require(digest(child(report_dir, relative)) == value, f'Compiled artifact hash mismatch: {relative}')
            artifacts[relative] = value
    actual_artifacts = {'lib/' + path: value for path, value in regular_tree(report_dir / 'lib').items()}
    require(artifacts == actual_artifacts, 'Unmanifested or missing files in native import library')
    source_tree = regular_tree(report_dir / 'src')
    require(set(source_tree) == expected_source_files, 'Unexpected or missing source-copy files')
    audit_file = report_dir / 'src/CliffordDiracAudit.lean'
    require(audit_file.read_text() == HEADER + audit_source(targets), 'Generated audit differs from reviewed generator')
    inventory = audit_inventory((report_dir / 'axioms.log').read_text(), targets, parse_audit_output)
    require(report.get('declaration_counts') == inventory['counts'], 'Native declaration counts disagree')
    require(report.get('axioms') == inventory['raw_axiom_markers'], 'Native axiom markers disagree')
    evidence = read_json(report_dir / 'evidence-sha256.json')
    required_evidence.update('repository/' + path for path in NATIVE_HELPERS)
    require(required_evidence <= set(evidence), 'Evidence manifest omits required receipts')
    for relative, value in evidence.items():
        if relative.startswith('repository/'):
            path = relative[len('repository/'):]
            require(path in NATIVE_HELPERS, f'Unexpected helper evidence: {path}')
            actual = child(repo, path)
        else:
            actual = child(report_dir, relative)
        require(digest(actual) == value, f'Evidence-manifest mismatch: {relative}')
    environment = read_json(report_dir / 'environment.json')
    require(set(environment) == {'LEAN_PATH'} and isinstance(environment['LEAN_PATH'], str),
            'Malformed native environment provenance')
    require(all(environment['LEAN_PATH'].split(os.pathsep)), 'Recorded native import path contains an empty entry')
    return {'head': head, 'targets': targets, 'closure': ordered, 'source_sha256': sources,
            'fingerprints': fingerprints, 'artifacts': artifacts, 'compile_warnings': warnings,
            'inventory': inventory, 'helper_sha256': helpers, 'lean_version': report['lean_version'],
            'report_sha256': digest(report_dir / 'report.json'), 'compile_log_sha256': logs,
            'source_tree_sha256': source_tree, 'axioms_log_sha256': digest(report_dir / 'axioms.log'),
            'evidence_manifest_sha256': digest(report_dir / 'evidence-sha256.json'),
            'scope_sha256': digest(scope_file), 'qa_runner_sha256': digest(__file__),
            'environment_sha256': digest(report_dir / 'environment.json'),
            'recorded_LEAN_PATH': environment['LEAN_PATH'], 'native_imports': sorted(native),
            'package_dependencies': package_info, 'package_libraries': list(map(str, package_libraries))}


def static_checks(repo, output, scope, record, pass_fds):
    from tools.quality.audit_constructivity import scan_file, strip_comments
    paths = [scope['source_paths'][owner] for owner in OWNERS]
    placeholder_file = output / 'placeholder.json'
    command([sys.executable, '-B', str(repo / 'tools/quality/placeholder_audit.py'),
             *paths, '--strict', '--format', 'json', '--json-out', str(placeholder_file)],
            repo, pass_fds=pass_fds, record=record, log=output / 'placeholder.log')
    placeholder = read_json(placeholder_file)
    require(placeholder['summary']['scanned_count'] == 5
            and placeholder['summary']['hard_count'] == 0, 'Placeholder coverage or hard-finding failure')
    constructivity = []
    for path in paths:
        constructivity.extend(asdict(finding) for finding in scan_file(repo / path, include_review=True))
    constructivity_report = {'method': 'maintained scan_file(include_review=True)',
                             'selected_paths': paths, 'files_read': len(paths),
                             'authority': 'Lexical candidates; native proof is checked separately.',
                             'findings': constructivity}
    write_json(output / 'constructivity.json', constructivity_report)
    require(not constructivity, 'Constructivity scanner requires independent resolution of findings')
    semantic_file = output / 'semantic.json'
    command([sys.executable, '-B', str(repo / 'tools/quality/semantic_vacuity_gate.py'),
             *paths, '--patterns', str(repo / 'tools/quality/semantic_vacuity_patterns.json'),
             '--fail-on', 'error', '--json-out', str(semantic_file)],
            repo, pass_fds=pass_fds, record=record, log=output / 'semantic.log')
    semantic = read_json(semantic_file)
    require(semantic.get('files_selected') == semantic.get('files_scanned') == 5
            and semantic.get('coverage_complete') is True
            and set(semantic.get('successfully_read_paths', [])) == set(paths)
            and semantic.get('severity_counts', {}).get('error', 0) == 0,
            'Semantic scanner coverage or blocking-finding failure')
    forbidden = re.compile(r'\b(?:sorry|admit|sorryAx|admitAx|axiom|postulate|native_decide|unsafe|ofReduceBool|ofReduceNat|trustCompiler)\b')
    tokens = []
    for path in paths:
        text = strip_comments((repo / path).read_text(), strip_strings=True, strip_quoted_identifiers=True)
        for match in forbidden.finditer(text):
            tokens.append({'file': path, 'line': text.count('\n', 0, match.start()) + 1,
                           'token': match.group()})
    write_json(output / 'proof-bypass-token-scan.json', {'regex': forbidden.pattern, 'findings': tokens})
    require(not tokens, 'Proof-bypass tokens present in selected owners')
    return {'placeholder_summary': placeholder['summary'],
            'constructivity_findings': len(constructivity),
            'semantic_counts': semantic['counts'], 'semantic_severity_counts': semantic['severity_counts'],
            'proof_bypass_tokens': len(tokens),
            'report_sha256': {path.name: digest(path) for path in
                             [placeholder_file, semantic_file, output / 'constructivity.json',
                              output / 'proof-bypass-token-scan.json']}}


def main():
    parser = argparse.ArgumentParser(__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True, help='Native report directory or its report.json')
    parser.add_argument('--mathlib-root', type=Path, required=True)
    parser.add_argument('--lean', type=Path, required=True, help='Extracted pinned distribution bin/lean')
    parser.add_argument('--lean-archive', type=Path, required=True, help='Checksum-pinned release tar.zst')
    parser.add_argument('--output', type=Path, required=True, help='Separate QA evidence directory')
    args = parser.parse_args()
    repo, mathlib = args.repo.resolve(), args.mathlib_root.resolve()
    report_dir = args.report.resolve()
    if report_dir.is_file():
        require(report_dir.name == 'report.json', '--report file must be report.json')
        report_dir = report_dir.parent
    output, lean, archive = args.output.resolve(), args.lean.resolve(), args.lean_archive.resolve()
    require(not output.is_relative_to(report_dir) and not report_dir.is_relative_to(output),
            'QA output and native report must be separate, nonnested directories')
    require(not output.is_relative_to(mathlib), 'QA output must not modify the Mathlib checkout')
    for protected in [repo / 'lean', repo / 'tools', repo / 'docs', lean.parent.parent]:
        require(not output.is_relative_to(protected), f'QA output would modify protected input tree: {protected}')
    output.mkdir(parents=True, exist_ok=True)
    record = {'status': 'pending', 'started_utc': datetime.now(timezone.utc).isoformat(),
              'scope': 'Independent acceptance of five owners and their 21 repository imports; whole repository build excluded.',
              'command': sys.argv, 'native_audit_invoked': False, 'native_audit_passed': False,
              'qa_runner_sha256': digest(__file__), 'commands': []}
    exit_code = 2
    try:
        # Fail before touching a compiler or archive when the author check failed.
        require_passed_report(read_json(report_dir / 'report.json'))
        scope_file = repo / SCOPE_PATH
        scope = read_json(scope_file)
        validate_scope(scope)
        before = verify_snapshot(repo, report_dir, mathlib, scope, scope_file)
        record['reconciled_native_evidence'] = before
        runtime, runtime_files = verify_runtime_archive(archive, lean)
        record['runtime'] = {'archive_sha256': ARCHIVE_SHA256, 'files_verified': len(runtime_files),
                             'manifest_sha256': hashlib.sha256(json.dumps(runtime_files, sort_keys=True).encode()).hexdigest(),
                             'lean_executable_sha256': digest(lean)}
        from tools.build_lock import BuildLock, DEFAULT_BUILD_LOCK_PATH
        from tools.quality.reviewed_audit_source import parse_audit_output
        # Busy is a failed attempt, never a skipped or successful acceptance.
        with BuildLock(DEFAULT_BUILD_LOCK_PATH, 'independent-real-dirac-gaussian-qa', block=False) as lock:
            pass_fds = (lock.fileno(),)
            processes = command(['ps', '-eo', 'comm='], repo, pass_fds=pass_fds, record=record).splitlines()
            require(not any(name.strip() in {'lean', 'lake', 'leanc'} for name in processes),
                    'Concurrent compiler detected after acquiring shared lock')
            require(verify_snapshot(repo, report_dir, mathlib, scope, scope_file) == before,
                    'Reviewed evidence changed before the independent rerun')
            record['static_checks'] = static_checks(repo, output, scope, record, pass_fds)
            require(verify_snapshot(repo, report_dir, mathlib, scope, scope_file) == before,
                    'Reviewed evidence changed during static reruns')
            # Reconstruct the search path from validated current roots. Original
            # environment.json is provenance, not an executable path allowlist.
            packages = [Path(path) for path in before['package_libraries']]
            search = [report_dir / 'lib', *packages, mathlib / '.lake/build/lib/lean', runtime / 'lib/lean']
            require(all(path.is_dir() for path in search), 'A validated native import directory is missing')
            env = {key: value for key, value in os.environ.items()
                   if key not in {'LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'LD_PRELOAD', 'LD_LIBRARY_PATH'}}
            env['LEAN_PATH'] = os.pathsep.join(map(str, search))
            write_json(output / 'environment.json', {'LEAN_PATH': env['LEAN_PATH']})
            version = command([lean, '--version'], report_dir / 'src', env=env,
                              pass_fds=pass_fds, record=record, log=output / 'lean-version.log')
            require(version == before['lean_version'], 'Independent Lean version differs from root native checker')
            prefix = Path(command([lean, '--print-prefix'], report_dir / 'src', env=env,
                                  pass_fds=pass_fds, record=record, log=output / 'lean-prefix.log')).resolve()
            require(prefix == runtime, 'Lean runtime prefix differs from verified release extraction')
            record['native_audit_invoked'] = True
            audit_log = output / 'native-axioms.log'
            text = command([lean, report_dir / 'src/CliffordDiracAudit.lean'], report_dir / 'src',
                           env=env, pass_fds=pass_fds, record=record, log=audit_log)
            inventory = audit_inventory(text, before['targets'], parse_audit_output)
            require(inventory == before['inventory'], 'Independent declaration/axiom inventory differs from root audit')
            require(verify_snapshot(repo, report_dir, mathlib, scope, scope_file) == before,
                    'Source, compiled artifact, helper, pin, scope, or evidence changed during independent audit')
            require(digest(archive) == ARCHIVE_SHA256 and runtime_tree(runtime) == runtime_files,
                    'Pinned archive or verified runtime changed during independent audit')
            record['independent_native_inventory'] = inventory
            record['native_audit_log_sha256'] = digest(audit_log)
            record['native_audit_passed'] = True
            record['status'] = 'passed'
        exit_code = 0
    except Exception as error:
        record['status'] = 'failed'
        record['error'] = str(error)
        if error.__class__.__name__ == 'BuildLockBusyError':
            exit_code = 75
    finally:
        record['exit_code'] = exit_code
        record['finished_utc'] = datetime.now(timezone.utc).isoformat()
        write_json(output / 'qa-result.json', record)
        files = {path.name: digest(path) for path in output.iterdir() if path.is_file()
                 and path.name != 'qa-evidence-sha256.json'}
        write_json(output / 'qa-evidence-sha256.json', files)
        print(json.dumps({key: record[key] for key in ['status', 'native_audit_invoked', 'native_audit_passed',
                                                     'exit_code', 'error'] if key in record}, indent=2))
    return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
