# Bounded residue matrix reconstruction: verification record

Task: `20261203-dgx-spark-ozaki`. Scope: exact finite integer algebra and
source/literature audit. Process status: `[accepted_limited_scope]`.

## Formal contract and result

Owner: [`ResidueMatrixExactness.lean`](../../lean/InfoGeometry/Canonical/ResidueMatrixExactness.lean).
The carrier is Mathlib's native rectangular `Matrix` over `Int`. The inner
index set and residue-channel index set are finite. The decoder uses native
`ZMod.prodEquivPi` and `ZMod.valMinAbs`; it does not take a reconstruction
correctness witness as an input.

For integer matrices `A : Matrix M K Int` and `B : Matrix K N Int`, magnitude
bounds `a,b : Nat`, pairwise-coprime moduli `p`, and
`2 * (Fintype.card K * a * b) < product p`, CRT reconstruction of the modular
matrix products followed by centered decoding equals `A * B`. Multiplication
order is preserved. No commuting or diagonal-matrix hypothesis is introduced.

| Declaration | Established statement |
|---|---|
| `abs_sum_mul_le` | Every finite subset of a dot product has absolute sum at most `s.card * a * b`. |
| `abs_mul_apply_le` | Every integer matrix-product entry has absolute value at most `card K * a * b`. |
| `centered_residue_abs_le_119` | Every centered residue of a positive modulus at most 239 has magnitude at most 119. |
| `abs_sum_mul_le_232013824` | At most 16384 products of integers of magnitude at most 119 have sum of magnitude at most 232013824. |
| `signed_int32_sum_bounds` | Every such subset sum lies in the signed INT32 interval. |
| `centered_decode_mul` | A sufficiently wide modulus permits exact centered decoding of the ordered integer matrix product. |
| `crt_decode_residue_products` | The actual native CRT inverse reconstructs that product from pairwise-coprime residue channels. |

All names are in `InfoGeometry.Canonical.ResidueMatrixExactness`.

**Native result: PASS.** Seven handwritten theorem declarations and three
generated declarations were checked. Owner compilation treated warnings as
errors. The audit selected declarations by their owning module and included
transitive axiom dependencies. Every declaration used only `propext`,
`Classical.choice`, and `Quot.sound`; there were no custom axioms, unsafe or
partial declarations, or proof holes. These standard axioms come from the
native classical finite/algebraic infrastructure, not an assumed numerical
correctness oracle. The CRT equivalence is noncomputable infrastructure, not
an optimized executable reconstruction kernel.

## Reproduction and source identification

The fresh selected-source check completed on 2026-12-03 at 14:03:00 UTC, with
exit code 0. It compiled the new owner and its repository-source closure, which
contains one repository module plus pinned Mathlib dependencies.

- Lean: `leanprover/lean4:v4.34.1`, compiler commit
  `5045d0056413266e57c625dcd7c365b10e377c52`.
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Owner SHA256:
  `99bd4bb708e212d7116c17dcd5d3f5a5566364888be3af65b0b6aab9879440ce`.
- Auditor SHA256:
  `b5cd08cb193635fcb3233854d222fee371abaf7a9025a4dbbabdf56ff1d06254`.

At check time, Git HEAD was the base revision
`e2aa23c786c63c8992e8936346ed5f7782e4e164` and the new sources were working-tree
changes. The hashes identify the checked payload; the base commit alone does
not contain these theorems. The evidence records preserve this distinction.
No signed or immutable ledger is claimed.

From a checkout with the recorded toolchain and Mathlib source available:

```bash
python3 tools/quality/check_operator_geometry.py \
  --repo "$PWD" \
  --work-dir /tmp/residue-matrix-exactness-check \
  --owner InfoGeometry.Canonical.ResidueMatrixExactness \
  --mathlib /absolute/path/to/pinned/mathlib \
  --lean /absolute/path/to/lean-4.34.1/bin/lean \
  --owner-warnings-as-errors \
  --audit \
  --audit-source "$PWD/tools/quality/ResidueMatrixDeclarationAudit.lean"
```

The checker uses the repository's shared build lock. Use a fresh work directory
for a fresh run. The actual command and environment paths, all eight dependency
pins, source manifest, compiler output, and complete declaration audit are
preserved under [`evidence/`](evidence/). The evidence checksums identify these
records and do not replace Lean checking.

Additional scoped checks passed: placeholder/debt scan, semantic-content gate,
authoritative-source-scope scan, Python syntax, shell syntax, and staged
whitespace. The root path preflight failed because the recorded external
Stacks, HomotopyHypothesis, Atlas and GIFT package configurations were absent.
This check does not certify `InfoGeometry.All` or the whole repository.

## Independent roles and corrective actions

- Generation: `residue_matrix_proofs` authored an isolated candidate and
  repaired compiler feedback. It did not run the acceptance build.
- Semantic audit: `gb10_hardware_audit` independently inspected the complete
  final theorem statements, proof changes, native Mathlib APIs, declaration
  auditor, and exact gate routing. Verdict: PASS, no weakened hypotheses,
  surrogate carrier, or supplied correctness witness.
- QA and integration: the parent reviewed and integrated the candidate,
  executed the fresh warning-free build and axiom audit, and checked source
  hashes. The final accepted payload is identified above.
- Repository inventory: `ozaki_repo_inventory` inspected the actual CMake
  target, CUDA source and nearby Lean owners without editing or compiling.

Compiler feedback led to removal of an unused simplification argument, explicit
normalization of numeric bounds, a local instance spelling correction, and
explicit CRT inverse cancellation. All seven statements remained unchanged.
An earlier audit run ran out of scratch disk after owner compilation; that
incomplete run is not used as acceptance evidence. The fresh run recorded here
completed both compilation and auditing.

The existing checker had an unterminated `subprocess.check_output` call. Its
one-line syntax repair preserves the subsequent source-hash comparison. The
post-build gate adds only the exact new auditor basename to its existing
auditor route and unrouted-file allowlist; no previous gate is removed.

## Open obligations and applicability

The [source and literature report](../../docs/DGX_SPARK_OZAKI_AUDIT.md) and
[original intake](../../docs/intake/20261203-dgx-spark-ozaki.md) record the
hardware claims, source corrections, and repository connections.

The theorem does not prove a binary64 conversion/error bound, exceptional-value
handling, correctly rounded FP64 GEMM, PTX instruction refinement, actual INT32
execution, a nonzero accumulator/epilogue, cache residency, or throughput.
Every-subset bounds discharge the integer range obligation for a zero-started
sum of these products; a real instruction schedule still needs a refinement.

No CUDA code was changed, compiled, or executed. The documented layout
counterexample is a host model of source indexing, not a GPU benchmark. The
current diagonal `(4,N,4)` complex-GEMM workload and a future balanced dense
residue GEMM must be evaluated separately. External dependency restoration and
the required repository-wide gates remain necessary before release acceptance.
