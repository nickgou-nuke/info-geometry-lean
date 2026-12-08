#!/usr/bin/env python3
"""Run the ordinary pre-push hook on the exact committed task tree, without pushing."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

root = Path('/workspace/scratch/02ef46b52a97/info-geometry-lean')
out = Path('/workspace/scratch/02ef46b52a97/verification/publication-gate')
out.mkdir(exist_ok=False)
def git(*args):
    return subprocess.check_output(['git', *args], cwd=root, text=True).strip()
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
head = git('rev-parse', 'HEAD')
tree = git('rev-parse', 'HEAD^{tree}')
remote_head = '8efca318a52af81630d62a9ec28fca414d0eb223'
line = f'refs/heads/codex/clifford-spectral-bridge-20261208 {head} refs/heads/feat/real-conformal-clifford-contract {remote_head}\n'
command = ['bash', '.githooks/pre-push']
pins = {name: (root / name).read_bytes() for name in ['lean-toolchain', 'lake-manifest.json']}
for name, data in pins.items():
    (out / name).write_bytes(data)
receipt = {'record': 'ordinary_pre_push_hook_execution', 'status': 'RUNNING',
    'repository_commit': head, 'repository_tree': tree, 'remote_base': remote_head,
    'argv': command, 'stdin': line, 'network_ref_update_performed': False,
    'hook_sha256': sha(root / '.githooks/pre-push'),
    'quality_script_sha256': sha(root / 'scripts/quality/post_build_gate.sh'),
    'git_status_before': git('status', '--porcelain'),
    'pin_sha256_before': {name: hashlib.sha256(data).hexdigest() for name, data in pins.items()}}
result = out / 'result.json'
result.write_text(json.dumps(receipt, indent=2) + '\n')
env = dict(os.environ)
env['PATH'] = '/workspace/scratch/25004e91611b/lean-runtime/lean-4.34.1-linux/bin:' + env.get('PATH', '')
log = out / 'pre-push.log'
print('Running ordinary pre-push hook at ' + head, flush=True)
with log.open('w') as stream:
    p = subprocess.Popen(command, cwd=root, env=env, stdin=subprocess.PIPE,
                         stdout=stream, stderr=subprocess.STDOUT, text=True,
                         start_new_session=True)
    p.communicate(line)
receipt.update({'exit_code': p.returncode, 'status': 'PASS' if p.returncode == 0 else 'FAIL',
    'log': str(log), 'log_sha256': sha(log), 'git_status_after': git('status', '--porcelain'),
    'pins_unchanged': all((root / name).read_bytes() == data for name, data in pins.items())})
result.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({key: receipt[key] for key in ['status', 'exit_code', 'log', 'pins_unchanged']}), flush=True)
