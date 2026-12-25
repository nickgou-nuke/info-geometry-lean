# Finite spectral-band gluing

## Source and scope

Jean-Michel Bismut and Daniel S. Freed, *The Analysis of Elliptic Families. I.
Metrics and Connections on Determinant Bundles*, Commun. Math. Phys. 106
(1986), 159–176. The supplied PDF has SHA-256
`0d3446dda06b1e098cc37fd1dc5940a744a635f211528ab1450ad6b88247f820`.

The finite-mode construction below is a model of the algebra in §§f–j,
especially (1.35), (1.39)–(1.41), and the determinant derivative in (0.3).
It does not establish the analytic Theorems 1.5, 1.6, 1.11 or 1.18 for
elliptic families. The source’s analytic arguments require additional
geometric and spectral results.

The supplied archive contains a focused Lean owner, an axiom audit, and this
scope note. Its original validation report refers to a v4.34.1 checkout based
on `73513a3e99bd421f234506da4eb17d75121ac39b`; that report is historical
provenance and does not validate the current v4.36.0 checkout.

## Dependencies and claim ledger

| Source | Lean statement | Scope |
|---|---|---|
| (1.39) | `spectralZeta_cutoff_split` | Finite sums over nested subsets, using the existing `Modular.Zeta.spectralZeta`. |
| (1.40) | `hasDerivAt_tailZeta_zero` | The derivative at zero is minus twice `logTail`. Reuses the existing finite zeta derivative. |
| (1.35), (1.40) | `gram_det_eq_norm_sq`, `exists_band_map_of_spectrum`, `bandWeight_eq_norm_det` | Complex matrix Gram determinant, explicit diagonal realization, and comparison to the band modulus when the spectral product matches. |
| (1.41) | `logTail_split`, `tailWeight_split`, `corrected_norm_glues` | Corrected norms agree when the raw norms obey the band transition law. |
| Triple overlaps | `bandWeight_cocycle`, `determinantPhase_mul` | Multiplicative correction and complex determinant phase laws. |
| (0.3), (1.53) | `hasDerivAt_log_abs_band_det`, `band_connection_change` | Real logarithmic modulus derivative and scalar frame change, via the existing real Jacobi derivative. |
| Remark 3 | `tailZeta_zero`, `logTail_scale`, `logTail_operator_scale` | Finite mode count and scale law for the logarithmic correction. |

The order follows the code dependencies. Finite zeta splitting and its
derivative identify the correction. A band map gives its modulus. The
tail split and modulus law imply equality of corrected norms. The
Jacobi derivative gives the real logarithmic frame-change term.

For a positive squared spectrum `eigen`, the finite correction at cutoff
`s` is `exp (sum_{i ∉ s} log eigen_i / 2)`. If `s ⊆ t` and the band map
`A` satisfies `‖det A‖² = ∏_{i ∈ t\\s} eigen_i`, the correction for `s`
is `‖det A‖` times the correction for `t`. Thus raw norms related by
that same factor give equal corrected norms. The finite theorem
`exists_band_map_of_spectrum` constructs a diagonal realization of a
nonnegative spectrum. It does not construct the paper’s spectral
subbundles or prove that a given family supplies such a map.

The complex phase is retained separately as `det A / ‖det A‖`. The
connection derivative theorem covers the real modulus part only. It
does not identify a unitary connection on a determinant line bundle.

## Remaining analytic work

The paper uses smooth elliptic families on compact fibres, spectral
projections and smooth band bundles, a meromorphic continuation of the
infinite zeta function with regularity at zero, and uniform heat-kernel
asymptotics. A proof of the Bismut–Freed connection and curvature requires
the superconnection transgression and finite-part identities, including
the local connection patching law. These analytic constructions and the
holomorphic statement in §k remain open in this addition.

## Verification

The source and audit are intended to be checked against this checkout's
`lean-toolchain` and `lake-manifest.json` with the repository's lock-aware
commands. A successful focused owner build establishes compilation for this
module and its imported dependencies; it is not a whole-repository build or
an analytic Bismut–Freed result. The audit file prints the axiom dependencies
for each listed declaration.

In a full checkout, use the repository build lock:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.BismutFreedBandGluing
python3 tools/infra/run_locked_lean.py tests/BismutFreedBandGluingAudit.lean
```

The included audit output lists only `propext`, `Classical.choice` and
`Quot.sound`.
