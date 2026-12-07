# Focused real conformal Clifford validation

This package builds the canonical sources directly from `../../lean`, using
the root repository's unchanged Lean and Mathlib pins. It includes the four
real conformal owners and their actual dependencies. It does not import the
root workspace's unrelated optional external packages.

With the pinned `lake` executable in `PATH` and the root's Mathlib dependency
checkouts available, run from the repository root:

```bash
python3 verification/real-conformal/check.py
```

The runner checks every selected package revision and tracked source state,
acquires `tools.build_lock`'s normal shared compiler lock exclusively, invokes
Lake on the canonical sources, then uses `#print axioms` for every declaration
in the new owners. It rejects any axiom outside `propext`, `Classical.choice`,
and `Quot.sound`. Build products are local to this focused workspace; the
root toolchain and dependency manifests are not modified.

Useful bounded invocations:

```bash
python3 verification/real-conformal/check.py --sources-only
python3 verification/real-conformal/check.py InfoGeometry.Clifford.RealConformalGeometry
python3 verification/real-conformal/check.py --lean lean/InfoGeometry/Clifford/RealConformalIncidence.lean
```

The `--lean` mode needs the selected file's imported artifacts to have already
been built. `--sources-only` checks configuration and hashes, not proofs.

The root workspace remains a separate check:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Clifford.RealConformalGeometry \
  InfoGeometry.Clifford.RealConformalIncidence \
  InfoGeometry.Clifford.RealConformalChirality \
  InfoGeometry.Clifford.RealConformalWitt
```

A focused build is not a full default-target build. The theorem statements
and outstanding physical/spectral claims are recorded in
`docs/REAL_CONFORMAL_CLIFFORD_EPISTEMIC_CONTRACT.md`.
