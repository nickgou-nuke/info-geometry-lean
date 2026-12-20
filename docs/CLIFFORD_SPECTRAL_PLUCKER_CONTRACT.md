# Clifford, Plücker, and tensor spectral integration

> **Consolidation note (`mathlib-v4.36.0`):** `lean/InfoGeometry/Spectral/MatrixCutPrice.lean`, `lean/InfoGeometry/Spectral/ConformalCutPrice.lean`, and `verification/clifford-spectral/RECEIPT.md` (along with the Lean 4.34.1 `verification/{clifford-spectral,real-conformal}/*` suites) are omitted on `mathlib-v4.36.0` because the external `OAI.LinearAlgebra.SpectralBooks` dependency was removed from `.gitmodules` and `lakefile.lean`. All non-OAI conformal incidence theorems—including `pointAction_comp_self` and `pointAction_range_eq_ker` from `upstream/feat/real-conformal-clifford-contract`—are folded into `lean/InfoGeometry/Clifford/RealConformalIncidence.lean`, alongside `lean/InfoGeometry/Twistor/RealConformalPlucker.lean`.

## Provenance and state

Continuation of the user's 2026-12-08 mathematical stream and earlier request to compile on the current codebase, reuse the OAI development, and publish. The complete raw intake remains in this conversation. The earlier treatment is preserved in `docs/REAL_CONFORMAL_CLIFFORD_EPISTEMIC_CONTRACT.md`, published in PR #513. This continuation does not replace that historical record.

Base: `8efca318a52af81630d62a9ec28fca414d0eb223`, PR #513. Upstream: `openai/math@3344da59991ed94f9ba711217b29c1d760badfa6`, preserved as a submodule. Lean 4.34.1 and root Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` remain unchanged.

The unpublished spectral working files from the preceding workspace were unavailable when this continuation began. This implementation was reconstructed from current owners and the pinned upstream, not recovered from a successful historical build. Prior staged-file hashes are not verification of the new files.

Validation outcomes are recorded separately in [`RECEIPT.md`](../verification/clifford-spectral/RECEIPT.md). Source review is not kernel acceptance.

## Exact retained input atoms and corrections

| Input atom or narrative | Disposition and actual mathematical scope |
| --- | --- |
| `Cl(2,4) ≅ Mat(4,C)` or `Mat(8,R)` | Incorrect for the stated +/− convention. The full algebra is quaternionic; existing native `quaternionMatrixEquiv` realizes two-by-two matrices over the two-by-two quaternionic spacetime algebra. Full dimension64, not32. |
| Full ideal dimension8, corner C | Those dimensions belong to the even-algebra spinor carrier. Full minimal ideal dimension16 and quaternionic corner require their own native construction; the implemented regular incidence module has dimension32. |
| `I6²=+1` and `(1±I6)/2` are projectors | Corrected to `I6²=-1`; both half-elements have defect−1/2. Existing real left/right action `I6*ψ*J` is the actual involution. No helicity interpretation follows. |
| `E=e_o∧e_inf` with `E=e_+e_-` | Sign correction: `e_o∧e_inf=-E` for the supplied null basis. Existing Witt owner fixes its own explicit convention. |
| `e_o f=0` for `f=(1+E)(1+B3)/4` | This is valid with the supplied convention. In particular, proposed infinity-based basis vectors are not rejected as zero. Correct products are `e_o e_inf f=-2f`, `e_inf e_o f=0`. |
| `F(x)=e_o+x+Q(x)e_inf/2` | Valid for every spacetime event, including Q(x)≠0; the conformal representative is null. |
| Incidence derivation omits the quadratic row | Corrected by the actual point matrix and Clifford square law. No invertibility or nullity assumption on the event is needed. |
| A Clifford-null element has zero spectral cost | False for the represented operator used here: square-zero point action, rank16, cut value16, price4c. Positive price for distinct sites of an ordinary metric space. |
| Plain real Λ²R⁴ has signature(2,4) | It has split signature(3,3). The repository already has an explicit Lorentzian real slice of complex Plücker coordinates. The new adapter connects V24 to that existing slice. |
| Six conformal components are automatically Plücker coordinates | Requires the map supplied here: ((p,m),x)↦(x0,x1,x2,x3,m,−p), then the existing `lorentzPlucker`. Its Klein polynomial is −Q24. |
| Koszul signs change Euclidean geometry to Lorentzian geometry | Unsupported. The graded orthogonal-sum theorem preserves the quadratic forms specified as inputs; grading does not choose their signatures. |
| Clifford associativity equals a Plücker/Schouten crossing identity | Unsupported without an explicit alternating representation and compatibility theorem. Existing owners for these operations remain distinct. |
| All tensor prices equal mean width | Overstrong. The paper's universal mean-width law concerns common-label diagonals. The checked adapter relates binary identity sharing to the Gaussian width of a segment. |
| CAT(0) implies every spectral space embeds in Hilbert space | False in general. Norm rigidity, Euclidean flat laws, and global CAT(0) geometry are separate results in the paper. |
| All congruent general tensor placements have the same price | Requires the paper's separately constructed invariant system. It is not inferred solely from the diagonal formula. |
| Signed spectral points / causal mean width / Krein-to-spectrum map | Open research obligations, not constructions supplied by a fundamental symmetry or by tensor grading. |
| Ideal projections enforce on-shell states, BCFW rotors, amplitudes, helicity or Pauli–Lubanski laws | Not established by these algebraic modules. Actual state constraints, intertwiners, invariant forms and representation hypotheses are required. Existing Witten owners only prove their stated algebraic shift and rational-expression laws. |
| Tensor copies are a gauge-theory large-N or thermodynamic limit | Interpretation only. The new copy-count formula is a theorem for natural powers in the actual tensor semiring. |
| arXiv:2611.38525v1 is the named OAI manuscript | It is a distinct paper by Huanyi Zhou. The OAI theorem sources are taken from the named pinned preprint directory. |

## Native owners and new bridges

### Existing conformal owners, repaired at unchanged statements

`RealConformalGeometry` supplies V24, Q24, the actual native Clifford quotient, its quaternionic matrix realization, the normalized null point, and the recovered interval. Compiler-directed proof repairs expose scalar coordinates before polynomial normalization and expose the existing product equivalence before rewriting. They do not replace Clifford multiplication with commutative multiplication.

`RealConformalIncidence` acts on `Cl14 × Cl14`, real dimension32. The new exactness theorem proves range(pointAction x)=kernel(pointAction x); the explicit preimage of a kernel element z is (−z.2,0). The endomorphism squares to zero and has rank16. Existing primal source statements retain their hypotheses.

`RealConformalChirality` and `RealConformalWitt` are reused for the actual pseudoscalar, internal involution, null signs and translations. Their kernel status is checked in this continuation; earlier prose is not proof evidence.

### New Plücker adapter

`InfoGeometry.Twistor.RealConformalPlucker` provides an actual `Equiv` with explicit inverse between V24 and the existing plain `ConformalSix` structure. No new module instances are invented. It preserves the quadratic polynomial and composes with the existing Lorentzian slice. Normalized conformal points become actual Pauli graph minors; the owner's normalized projective interval is Q14(x−y).

### New matrix spectral adapter

`InfoGeometry.Spectral.MatrixCutPrice` uses every coefficient of a rectangular matrix. The row/column index types share a universe; each is finite. Under Field K the actual OAI cut spectrum evaluates the corresponding raw tensor to Matrix.rank. Zero uses the upstream total-log convention log0=0. Restriction monotonicity requires c≥0; tensor logarithmic additivity requires both factors nonzero. Site scaling uses an ordinary pseudometric. The segment mean-width theorem additionally requires the upstream finite-dimensional real inner-product, measurable and Borel structures.

No local L*A*R coefficient expansion is asserted in this first adapter; the monotonicity theorem uses the actual upstream local-map restriction relation, not a supplied inequality between prices.

### Concrete conformal consumer

`InfoGeometry.Spectral.ConformalCutPrice` transports the actual point endomorphism through a native finite basis. The rank16 statement is first proved for any finite real basis, then used with a Fin32 basis. The complete matrix is square zero but nonzero. An explicit noncommutation witness uses the point actions at the origin and a unit timelike event, transported through the same full matrix representation. The encoded raw tensor has cut value16, scaled log price4c, two-copy value256 and price8c. For N natural copies, the value is16^N and cost4cN; for N>0 the cost per copy is4c. This is a finite tensor-semiring power theorem, not a theorem about arbitrary tensor asymptotic rank or physical amplitudes.

## Actual dependency order

1. Native quadratic form and Clifford product equivalence → point square and operator action.
2. Operator action and square law → incidence kernel, explicit exactness, rank16.
3. Native finite basis → full matrix → genuine two-site Raw coefficients → constructed cut spectrum → price/copy laws.
4. Independent coordinate equivalence → existing Lorentzian Plücker slice → actual graph minors → normalized interval.
5. Binary identity matrix → spectral price=distance → upstream Gaussian segment width.

There is no asserted proof edge from a Krein involution, Plücker relation or Koszul sign to a Lorentzian asymptotic spectral metric.

## Verification design

The maintained selected-source checker is used with the same pinned Mathlib and Lean runtime. A pre-existing unclosed Python call is repaired; --threads makes the serial Lean worker count explicit. The new external-source option accepts only an indexed stage-zero gitlink, matching clean checkout and Lean/Mathlib pins, and verifies each selected upstream file against its tracked HEAD blob. Upstream modules compile with autoImplicit=false. Incremental reuse is bound to the compiler/pin/source-option policy. Native declaration auditing retains unsafe/partial rejection and only propext, Classical.choice and Quot.sound as permitted foundations.

The selected proof closure is separate from the root publication gate, whose optional external packages must still be resolved for any whole-repository claim. The final receipt records actual commands, errors and repairs, module counts, hashes, independent review and observed axioms.

## Primary sources

- https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026
- https://www.physics.rutgers.edu/~gmoore/618Spring2018/GTLect10-CliffordAlgebras-2018.pdf
- https://www-users.cse.umn.edu/~garrett/m/v/sporadic_isogenies.pdf
- https://people.maths.ox.ac.uk/lmason/Tws/Huggett.pdf
