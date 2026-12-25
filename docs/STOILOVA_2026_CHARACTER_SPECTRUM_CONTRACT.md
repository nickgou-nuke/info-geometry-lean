# Stoilova–Van der Jeugt 2026 character-spectrum contract

## Source and authority

- Source: N. I. Stoilova and J. Van der Jeugt, “Spectrum of the parity operator
  for parafermions and parabosons from character formulas,” arXiv:2611.23957v1
  (18 Nov 2026), 13 pages.
- Local PDF: `/home/goutev/Downloads/collection_for_formalization/2611.23957v1.pdf`.
- SHA-256: `753431ed4dfb217291c6047b6333ac885bacecdba7ef9c2616380bed5ae6c75f`.
- Alexandria batch: one PDF, 13 pages, 15 sections, 31 chunks, 87 entities.
  Alexandria is retrieval context only. The PDF and its rendered pages are the
  authority for equation text and diagrams; Lean owner source is the authority
  for proved scope.
- Finite-vector extension and diagram/matrix encodings:
  `lean/InfoGeometry/Superalgebra/Stoilova2026ParityCharacterSpectrumBridge.lean`.
  It is imported by the currently dirty `lean/InfoGeometry/All.lean`.
- Reused related owners:
  `lean/InfoGeometry/Superalgebra/StoilovaParityCharacterParity2026.lean`
  already proves List-based versions of (2.5), (2.6), paired-strip identities,
  and parity eigenvalue bounds/congruences. The separate
  `StoilovaParityParaStats.lean` owner proves abstract parity consequences and
  a concrete `osp(2|2)` realization. The bridge adds finite-vector identities,
  typed Young-diagram, root-graph, GZ-pattern, and general block-matrix data;
  it does not replace those existing results.

## Mathematical conventions

The Lean bridge uses zero-based finite vectors. Thus paper part `λ_i` at
one-based index `i` is Lean coordinate `λ (i - 1)`. A partition of length at
most `n` is represented by an antitone `Fin n → ℕ`, with trailing zero parts
allowed. The alternating sum is `∑ i, (-1)^i * λ_i`, matching the paper's
`λ₁ - λ₂ + λ₃ - …`. Matrix products keep the paper's displayed order.

## Atomic claim and formula ledger

| Source | Formal object / owner | Status and boundary |
|---|---|---|
| §2, (2.1)–(2.2), pp. 2–3 | `paperYoungDiagram221`, its row lengths/cardinality, and transpose involution | One finite example is encoded with Mathlib `YoungDiagram`; a general equivalence between row-vector and YoungDiagram carriers is not yet provided. |
| §2, (2.3) | `partAltSum` | Definition-backed. |
| §2, (2.4) | Odd-column count equals the alternating row sum | Still open as a general theorem on the finite-vector conjugate-partition map; the source proof uses partition ordering and a width bound. |
| §2, (2.5)–(2.6) | `conjPartAltSum_eq_oddPartsCount`, `two_mul_oddPartsCount_eq`, `two_mul_conjPartAltSum_eq_sign_sum` | Eq. (2.5) and Eq. (2.6) are proved for finite vectors. Eq. (2.5)'s truncated conjugate sum assumes a width bound. |
| §2, horizontal-strip criterion | `IsHorizontalStrip` | Definition-backed interlacing predicate. The partition hypotheses are kept explicit. |
| §2, (2.7) | `schurAlternantNumerator`, `schurAlternantDenominator`, `schurAlternant` | The determinant quotient is defined and its cancellation identity is conditional on a nonzero denominator. No representation-character theorem follows from the definition alone. |
| §3, (3.1), (3.4)–(3.7) and §5, (5.1), (5.4)–(5.7) | Commutator/anticommutator relation predicates over a noncommutative ring | Conditional operator relations only. They do not construct a Fock representation or prove irreducibility. |
| §3, (3.2)–(3.4), §5, (5.2)–(5.4) | Occupation sums, parity powers, CAR/CCR and parity relation predicates | Scalar formulas and conditional relations are encoded; no Fock space or operator action is constructed. |
| §3, (3.8)–(3.12), §5, (5.8)–(5.10) | `soBilinearForm`, `soLieEquation`, `SoMatrixBlocks.toMatrix`, `OspMatrixBlocks.toMatrix`, Cartan/generator matrices | Coordinate layouts are encoded. General matrix-equation and triple-relation verifications remain open; the related `StoilovaParityParaStats` owner verifies a concrete `osp(2|2)` instance. |
| §4, (4.1)–(4.3), §6, (6.1) | Vacuum equations and triangular Gelfand–Zetlin patterns | GZ interlacing and top-row restrictions are encoded as data/predicates. Vacuum relations, completeness, and basis theorems remain open. |
| §4, example below (4.6) | `paper_even_paired_strip_example` | The printed finite data `(7,7,4,4)`, `(7,5,4,1)` are checked: paired rows, horizontal-strip interlacing, five removed boxes, and alternating sum five. |
| §4, diagrams on pp. 6–7 | `typeDEdges`, `typeBEdges`, and highest-weight label functions | Finite graph relations and labels are encoded. The representation branching decomposition is not proved. |
| §4, (4.4)–(4.9) | `SchurAlternantBranchingLaw`, `evenPaired_strip_weight_diff_padded`, `oddPaired_strip_weight_diff_padded` | The Schur alternant branching equality is stated explicitly with nonzero-denominator hypotheses, but remains unproved. The paired-strip weight identities are proved, including source-sized forms using an actual trailing-zero padding map. Their representation-theoretic provenance remains external/open. |
| §4, (4.10)–(4.11) | `parafermionParityEig` and sheet-reflection theorem | Exact scalar eigenvalue formula and sign reversal are proved from the definition and alternating-sum bounds. Identifying it with the operator on a GZ basis uses the paper's representation input. |
| §5, (5.8)–(5.10) | `osp(2|2n)` block layout, simple-root data, and displayed generators | Matrix-data encoding is not by itself the assertion that this is the Lie superalgebra. A superbracket, grading, and general verification are separate obligations. |
| §6, (6.2) | `parabosonParityEig` | Exact scalar formula from the paper; Eq. (6.5)'s parity exponent identity is proved. The representation action is external input. |
| §6, (6.3)–(6.4) | `osp(2|2n)` character expressions | Formal character identities are not yet encoded as equalities in a character/series carrier. |
| §6, (6.5)–(6.6) | `parabosonParityEig_eq_alt_pow`; Weyl dimension product and weighted series | The per-partition exponent identity is proved. The Weyl product and full weighted generating series are not yet encoded; equality requires a formal-series/character carrier and proof. |
| §6, p. 11 | `n = 3` parity-spectrum examples | Existing finite witnesses cover selected occupation vectors, not the printed generating-series expansions in full. |

## Corrected strip theorem contract

For even `n = 2m`, the source's Eq. (4.9) has `λ` of length `n + 1 = 2m + 1`,
with `λ₀ = p` and paired coordinates `λ₁ = λ₂`, `λ₃ = λ₄`, …; `μ` has length
`n` and is padded by a final zero. The owner defines `padZeroLast` and proves
that it preserves total weight and alternating sum. The source-sized strip
identity is `oddPaired_strip_weight_diff_padded`:

```text
sum λ - sum (μ padded by 0) = p - partAltSum (μ padded by 0).
```

The equal-length helper `oddPaired_strip_weight_diff_oddLen` uses all
coordinates of its length-`2*m+1` vector `μ`. The source-sized theorem pads
the original length-`2*m` partition with zero and follows by the proved
padding lemmas.

For odd `n = 2m + 1`, Eq. (4.7) has `λ` of length `n + 1 = 2m + 2` and `μ` of
length `n`, padded by a final zero. The source-sized theorem
`evenPaired_strip_weight_diff_padded` performs that padding and uses its proved
compatibility with sums and alternating sums.

## Dependency order

```text
finite partition coordinates
  → alternating sums and conjugate-column counts
  → interlacing / horizontal strips
  → paired-strip weight identities
  → parity exponent formula

Schur alternant definition + denominator hypotheses
  → Schur branching identity (open)
  → representation character formulas (open)
  → weighted generating-function expansions (open)

operator relation predicates + explicit block matrices
  → matrix relation verification (separate proof)
  → representation/branching interpretation (external or open)
```

## Verification contract

Target module: `InfoGeometry.Superalgebra.Stoilova2026ParityCharacterSpectrumBridge`.
Use the repository's locked Lean wrapper and serialize it with all active build
work. A successful file check would cover only this imported module and its
dependencies. Alexandria extraction, this ledger, and matrix/diagram definitions
are not proof evidence. The final report must distinguish compiled statements,
assumed relation predicates, and open character/representation claims.
