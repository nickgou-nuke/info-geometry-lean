# From determinant-line geometry to finite Mathlib proofs

## Intake and interpretation

Source: Daniel S. Freed, *On determinant line bundles*, dated March 10, 1987,
provided as detsur.pdf, 38 pages. Page references below follow the printed
numbering. The input is a mathematical survey. “Archetypes” here denotes
recurring mathematical patterns in the text, not claims about its author's
psychology or an unconscious state.

## Extracted stream

A family of operators can have jumping kernels. Choose a spectral threshold
away from the spectrum and retain the low eigenspaces. Increasing the threshold
adds an invertible window. Its determinant supplies a transition map. A
multiplicative correction compensates for the change in the local metric.
Logarithms turn multiplication into addition. The finite zeta derivative
recovers the product of positive eigenvalues. On a closed path, an exact
change of edge data cancels. In the geometric theory, connection holonomy
also depends on global information. A Pfaffian square root requires additional
structure, and a positive metric square root alone does not determine it.

## Claim ledger

| Pattern | Source | Formal realization | Status |
|---|---|---|---|
| Spectral filtration | §1, (1.13)–(1.16), pp. 6–7 | Nested finite index sets and transition products | Finite model proved |
| Multiplicative patching | §1, (1.15)–(1.18), pp. 7–8 | mass_split, transition_comp, determinant_extension | Proved for stated carriers |
| Regularization | §1, (1.19)–(1.21), pp. 8–9 | tailMass_split, correctedMetric_agrees, finiteZeta_det | Finite products proved |
| Logarithmic coordinates | §1, (1.20)–(1.24), pp. 8–9 | log_mass, log_transition_comp, finiteZeta_deriv_zero | Proved |
| Closed transport | §1, Theorem 1.31, pp. 10–11 | sum_path_change, closed_path_gauge | Discrete additive analogue proved |
| Square roots | §3, Theorem 3.1 and (3.4)–(3.7), pp. 20–21 | squareRoot_transition, finiteZeta_half, gram_determinant_sqrt | Positive metric factors proved |
| Holomorphic compatibility | §2, Theorem 2.1, pp. 12–13 | Requires holomorphic families and geometric hypotheses | Open here |
| Characteristic classes and anomaly | §5, pp. 33–35 | Requires index theory, characteristic classes and spin structures | Open here |

## Dependency order

    Positive weights → window products → transition composition
                                      → complement factorization → metric agreement
                                      → logarithmic and square root laws
    Positive weights → finite zeta derivative → determinant → positive square root
    Path sums → closed path gauge invariance

The arrows summarize dependencies in the new module. The path-sum branch is
independent of the spectral-product branch. The diagram does not assert an
analytic identification with the paper's holonomy theorem.

## Contracts and boundaries

* The carrier of mass is a Finset of labels. Labels may represent repeated
  eigenvalues through distinct indices. Positivity is an explicit hypothesis
  wherever logarithmic or square-root composition needs it.
* correctedMetric_agrees is conditional on the supplied transition law for
  local coefficients. It proves equality of corrected scalar coefficients,
  without constructing a line bundle or proving smooth gluing.
* finiteZeta is a finite real exponential sum. Its derivative at zero is
  computed directly. Infinite spectral sums, meromorphic continuation and
  regularized determinants of elliptic operators are outside this model.
* determinant_extension uses Mathlib's determinant on actual block matrices
  over a commutative ring. gram_determinant_sqrt gives the absolute value of
  a real determinant, so it cannot recover its sign.
* closed_path_gauge works in an additive commutative group. It establishes
  invariance under exact changes of discrete edge data. It supplies no eta
  invariant, adiabatic limit, or nontrivial analytic holonomy.
* The canonical Pfaffian section in Freed's theorem requires the specified
  spin dimension and reality hypotheses. Positive square roots here do not
  construct that section. The finite scalar model does not prove a
  families index theorem, Quillen curvature, or the global anomaly formula.

## Repository fit

Target path: lean/InfoGeometry/Volume/DeterminantWindow.lean.

The GitHub main-branch owner Volume/DeterminantBundle.lean models volume
scaling by real scalars. Volume/PfaffianGeneral.lean proves a square identity
for block skew matrices. Canonical/FiniteZetaHolonomyAnalyticBridge.lean
handles analyticity of a finite prime exponential. These are related
constructions with different carriers. The new module uses Mathlib directly
and does not identify any of them with the determinant line of a Dirac family.
No existing owner is replaced. The source review is bounded to the named
owners and the repository's filename index.

## Validation

Lean 4.34.1 and Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612.
The module was compiled with the matching Mathlib toolchain. All 16 theorem
axiom reports contain only propext, Classical.choice and Quot.sound.
See audit.log and DeterminantWindowAudit.lean.

In a matching checkout, after building the module with Lake, run

    lake env lean DeterminantWindowAudit.lean

The audit file belongs at the checkout root. The patch adds the module and
this document plus the audit source. The repository-wide build and PR
checks have not been run. No remote branch or PR was created.
