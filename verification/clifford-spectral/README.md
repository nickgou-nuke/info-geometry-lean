# Clifford, Plücker, and tensor spectral verification

This check validates the concrete bridges in
[`CLIFFORD_SPECTRAL_PLUCKER_CONTRACT.md`](../../docs/CLIFFORD_SPECTRAL_PLUCKER_CONTRACT.md).
It uses the actual Clifford quotient, its full represented operator, the
existing Lorentzian Plücker real form, and OAI's constructed tensor cut spectrum.
Observed validation outcomes and their scope are recorded in [RECEIPT.md](RECEIPT.md).

## Mathematical surface

The seven repository owners and three upstream owners are listed in
`owners.json`. They establish the following chain:

1. A normalized conformal point is null for every spacetime event.
2. Its action on the doubled regular module `Cl14 × Cl14` is square zero,
   has image equal to kernel, and has real rank 16 on a 32-dimensional carrier.
3. Transport through a native finite basis retains the entire operator matrix.
4. The matrix becomes the coefficient array of an actual two-site OAI tensor.
   The constructed cut spectral point equals its matrix rank.
5. The conformal tensor therefore has spectral value 16 and scaled logarithmic
   price `4 * c`. Natural tensor powers have value `16 ^ N` and price
   `N * (4 * c)`; dividing by the copy count requires `0 < N`.
6. Separately, an explicit coordinate equivalence maps the conformal quadratic
   form to the existing Lorentzian Plücker real slice. Normalized points become
   actual Pauli graph minors and recover the spacetime interval.
7. Binary identity sharing has price equal to the distance between its two
   sites, which equals the upstream normalized Gaussian width of their segment.

The incidence carrier is a regular module. Its dimension must not be presented
as the dimension of a minimal twistor ideal. The Clifford square law and
operator composition are also distinct from multiplication in the tensor
semiring: a square-zero operator can have positive cut spectral value.

## Pinned sources

| Component | Revision |
| --- | --- |
| Lean | `leanprover/lean4:v4.34.1` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| OAI submodule | `3344da59991ed94f9ba711217b29c1d760badfa6` |
| Repository implementation base | `8efca318a52af81630d62a9ec28fca414d0eb223` |

The root `lean-toolchain` and `lake-manifest.json` are unchanged. The OAI
checkout must be at the indexed gitlink and have matching Lean/Mathlib pins.
The checker verifies every selected upstream source against its tracked Git
blob and compiles it with `autoImplicit=false`.

## Reproduce the selected check

From an independent checkout of this repository, initialize the pinned OAI
submodule and supply an existing clean Mathlib checkout and Lean executable
at the revisions above. Their ordinary compiled Mathlib dependency artifacts
must be available; this command neither downloads nor updates dependencies.

```bash
python3 verification/clifford-spectral/check.py \
  --mathlib /absolute/path/to/pinned/mathlib \
  --lean /absolute/path/to/lean-4.34.1/bin/lean \
  --work-dir /absolute/path/to/clifford-spectral-check
```

`check.py` delegates to the maintained
`tools/quality/check_operator_geometry.py`. It serializes compilation with
the repository build lock and one Lean worker thread. Every selected owner
is compiled with warnings treated as errors. Unmodified dependencies retain
their ordinary warning policy, and their diagnostics remain in the logs.

The default is a fresh compilation of the selected repository/OAI source
closure using existing pinned Mathlib artifacts. `--incremental` explicitly
allows reuse of dependency artifacts whose source and compilation-policy
hashes still match; selected owners are still freshly checked. A successful
run produces `result.json`, `source-manifest.json`, per-module logs,
`declaration-audit.jsonl`, and a launcher receipt.

## Native declaration audit

`DeclarationAudit.lean` reuses the maintained native audit mechanism. Ownership
comes from the Lean environment's source-module inventory, not from a guessed
namespace prefix. It includes generated and private declarations, collects
axioms transitively, and rejects unsafe declarations, partial definitions,
and local axioms. The only permitted foundational axioms are `propext`,
`Classical.choice`, and `Quot.sound`.

The checker reconciles the exact ordered ten-owner inventory and requires each
owner to contribute declarations. It also checks declaration dependencies,
source snapshots, source hashes, audit/tool hashes, external Git blobs and
pins again before reporting success. The root quality script routes this
audit source through its existing locked native audit-tool check.

## Interpretation and coverage limits

This is selected-source verification. It is not a successful build of
`InfoGeometry.All`, the entire OAI development, or the ordinary publication
gate. The receipt states those outcomes separately.

The logarithmic price inherits OAI's total-real-log convention at zero:
`log 0 = 0`. Its restriction-monotonicity theorem requires nonnegative scale;
its tensor-product addition theorem requires nonzero factors. Those are part
of the formal statements.

The price uses an ordinary metric on its sites. No Lorentzian spectral
metric, signed spectral point, Krein-to-spectrum construction, scattering
amplitude, helicity law, or universal arbitrary-tensor mean-width formula is
claimed. The contract records the missing implications explicitly.
