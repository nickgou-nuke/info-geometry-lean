# Real Zorn spin factors and the Peirce neutral form

## Provenance and intent

This task compiles the mathematical claims in the user's 2026-12-10 upload
`Pasted text(20261210-065117).txt`. The complete intake is preserved unchanged in
[`intake/ZORN_SPIN_FACTOR_PARA_HERMITIAN_20261210.txt`](intake/ZORN_SPIN_FACTOR_PARA_HERMITIAN_20261210.txt).
Its SHA-256 is
`76114e89a81803de2342057b914fed45e8d00d4c4d50b18994c3949f9c3ee108`.

The source baseline is `e2aa23c786c63c8992e8936346ed5f7782e4e164` of
`nickgou-nuke/info-geometry-lean`. The environment remains Lean `v4.34.1` with
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. No dependency revision or
toolchain change is part of this task.

The intent is a real, finite algebraic extension of existing owners. Risk class
R4 applies because the product is nonassociative and the intake proposes global
geometric and cohomological consequences. Root authors and integrates the spin
and Peirce code; a separate generation agent proposes the Cartan involution;
independent A-A and QA-A agents review semantics and acceptance respectively.

## Carrier and operation contract

The carrier is `InfoGeometry.Algebra.ZornVectorMatrix ℝ`, with the existing
product

\[
(a,v,w,b)(A,V,W,B)=
(aA+v\cdot W,\;aV+Bv-w\times W,\;
 Aw+bW+v\times V,\;w\cdot V+bB).
\]

Both cross-product terms and their order are retained. The existing norm is
`a*b - dot v w`. `jordanProduct` is the actual symmetrization of this product.
The unrelated operator-valued Zorn convention in `AlbertCayleyDickson` is not
silently substituted. No associative algebra or Lie-algebra instance is
installed for the full Zorn product or its element commutator.

New bundles use native `LinearEquiv`, `LinearMap`, `Submodule`, and
`LinearMap.BilinForm`. Concrete proofs discharge the hypotheses of the existing
`ParaComplexStructure` and `ParaComplexNeutralForm.Datum` interfaces. Desired
identities are not added as assumption fields.

## Existing owners and smallest missing implications

| Existing owner | Reused content | Missing bridge addressed here |
| --- | --- | --- |
| `Algebra/ZornVectorMatrix` | Actual nonassociative product, trace, norm, scalar multiplication, dot/cross operations, `E11`, `E22` | Explicit scalar plus traceless coordinate equivalence |
| `Canonical/SplitOctonionSpinFactorJordan` | `jordanProduct`, commutativity, unit, Jordan identity | Product transport into seven spatial coordinates and positive real slice |
| `Algebra/ZornAlternativeLaws` | `zornTracelessFlowGen`, `zornTracelessCasimir`, `zornTracelessPairing`, square and anticommutator theorems | Normalize the existing pairing as a native bilinear form; transport the actual Jordan product |
| Same owner | `zornModularSwap`, `zornModularSwap_and_tomitaConj_laws` | Bundle the existing automorphism as a linear equivalence; identify definite eigenspaces and the positive twisted form |
| Same owner | `zornGamma`, `zornVelocityQ`, `zornWheelJ`, `zornEmergentMetric`, `zornEmergentCurvature`, `zornSupertrace`, supertrace-curvature theorem | Concrete six-plane linear involution and nondegenerate neutral form |
| `Canonical/ParaComplexConnectionBridge` | Generic linear involution, Peirce projectors and eigenspaces | Instantiate on the actual off-diagonal Zorn submodule |
| `OperatorAlgebra/PeirceCompressionCurvature` | `compressedGram P X Y = P * X * (1 - P) * Y * P` | Specialize to real two-by-two matrices and test horizontality against explicit skew and symmetric directions |
| `Canonical/ParaComplexNeutralForm` | Isotropy, annihilators, maximal isotropy and equal dimensions from proved nondegeneracy | Supply the concrete metric and its proofs |

`Canonical/SplitOctonionJordanCore.SpinCarrier` is nine-dimensional, with an
eight-dimensional spatial part. It is not the eight-dimensional full Zorn
spin factor. `SpinFactorEmbedding` assumes an isometry rather than constructing
the required Zorn map. Neither can replace the explicit bridge above.

`Canonical/SplitOctonionJordanPairTKKInput` already supplies a native
`JordanTripleSystem` on the sum of the two three-coordinate chiral sheets.
Its source explicitly limits this to input for the TKK interface; it does not
construct a TKK Lie carrier or a classical Lie-algebra identification. The
classification claims therefore remain outside this finite extension.

`ParaComplexConnectionBridge` removes unused finite spin-matrix dependencies
and broad tactic imports. It adds the two-copy involution `splitProduct`, its
two coordinate projection formulas, and the flat derivative on constant
sections with zero bracket. The latter is a family of linear maps, not a
manifold connection. In the concrete Zorn submodule, `coordinates_tau`
intertwines the existing wheel with this product involution; injectivity then
transports the involution law. Existing connection laws retain their statements.

`SplitOctonionSpinFactorJordan` now imports the existing alternative-law owner
and replaces the coordinate-expanded proof of `jordan_identity` with structural
transport of its already proved unscaled Jordan identity. Commutativity fixes
the orientation, and bilinearity extracts the three factors of `2⁻¹`. The
product definition, theorem statement, and `[Field R] [CharZero R]` hypotheses
are unchanged. This proof repair follows repeated process termination of the
original coordinate expansion. Each theorem retains its characteristic-zero
parameter explicitly, and the new proof needs no raised heartbeat limit.

## Claim ledger

The ledger separates the mathematical targets from validation results.
The source checks and reproducible native scope appear below. The pull
request records the native outcomes for its specific head.

| Intake claim | Disposition and exact scope |
| --- | --- |
| Full Zorn symmetrization is a spin factor | Finite target: explicit real `1+7` linear equivalence, normalized spatial form, product transport and norm formula |
| Traceless square and polarized anticommutator | Already owned; reuse existing theorems rather than introduce another raw API |
| Positive slice `(s,x,x,-s)` | Finite target: positive quadratic form, Jordan closure, Lorentz norm formula |
| Trace-one idempotents are `(1+Y)/2` with `Y²=1` | Finite target: construct inverse maps on the actual real slice; give an explicit equivalence with the native Euclidean unit sphere |
| Dropping the scalar traceless direction gives the three-spatial-coordinate slice | Finite specialization of the same product and norm formulas; no complex carrier is needed |
| `sigma(a,v,w,b)=(b,-w,-v,a)` | Finite target on the stated product: linear involution, multiplication compatibility, fixed/anti-fixed equations and norm signs |
| Six-plane `J=(1/2)ad_Gamma` and `g(JX,JY)=-g(X,Y)` | Finite target with actual native linear/bilinear bundles, not merely a tuple of assumed laws |
| `g(JX,Y)=-(1/4)str([X,Y])` | Finite target using the existing supertrace-curvature readout |
| All maximal Euclidean spin slices are quaternion complements | Countermodel found: an explicit positive four-plane has a complement not closed under the Zorn product; the proposed moduli equivalence is false |
| Canonical split-quadric structure is para-Kähler | Rejected: the canonical Cayley structure is nonintegrable; a nonzero exterior derivative also rules out a Kähler fundamental form |
| `G2(split)/SL3(R)` is a real three-symmetric space | Rejected as stated: a real cyclic grading does not by itself give a real automorphism of order three with that fixed algebra |
| Idempotent sphere is precisely the carrier of a claimed nonzero chiral `H³` class | Open debt: requires an actual map, cohomology theory, representative and nontriviality/compatibility proof |
| `H2(Z)` and split Albert classifications | Open debt for this integration: finite Zorn identities do not construct those Hermitian Jordan identifications |
| Cartan quotients, TKK algebras, cone/tube spaces and Shilov boundaries | External mathematical context; no quotient, Lie-algebra classification, global symmetric-space or analytic tube construction is promoted here |
| Finite compression automatically gives a nonzero relative class | Countermodel found: the stated real symplectic polarization need not even produce a horizontal cochain |
| Infinite rank forces absolute nontriviality | Rejected: infinite rank alone is insufficient; the specified Witt representation and cocycle calculation are essential |
| The Shilov product circle supplies WZW transgression | Open/incorrect shortcut: actual loop transgression uses the evaluation map on `S¹ × LG`, not an unrelated product factor |

## Finite normalizations

Write `X = (t+s,v,w,t-s)`. In the coordinates `u=(s,v,w)`, the form is
`B(u,U)=s*S+(v·W+V·w)/2`. The scalar and spatial parts of the Jordan product
are `t*T+B(u,U)` and `t•U+T•u`. Putting `p=(v+w)/2`, `q=(v-w)/2` gives
`B(u,u)=s²+p·p-q·q` and `N(X)=t²-B(u,u)`. These are explicit changes of
coordinates, not a general classification of real quadratic forms.

On the slice `v=w`, the normalized idempotent attached to `(s,x)∈S³` has
coordinates `((1+s)/2,x/2,x/2,(1-s)/2)`. The inverse reads `(a-b,2v)` from
the actual matrix. The north pole gives `E11`; the antipode gives `1-P`.
The equivalence is a bijection of sets. No continuity or primitivity theorem
is inferred from it.

On the off-diagonal plane, `τ(v,w)=(v,-w)` and
`g(X,Y)=-(v·W+w·V)/2`. Therefore the alternating form reads
`g(τX,Y)=-(v·W-w·V)/2`. Its value on the first upper and lower basis vectors
is `-1/2`, fixing the sign in the supertrace formula.

## Causal dependencies

The implemented direction is actual Zorn product and linear coordinates to
spin-product transport, then restriction to the positive slice, then the
trace-one idempotent correspondence. Independently, the off-diagonal submodule
and existing metric/curvature readouts supply the concrete Peirce involution and
neutral form, which yield the fundamental-form identity and isotropic leaves.
The algebra involution identifies the positive and negative norm slices.

No edge from these finite results to a homogeneous-space identification,
manifold cohomology class, tube domain or infinite-dimensional central extension
is asserted. Similar notation does not supply such a map.

## Corrections that must remain visible

For `P=diag(1,0)`, `J=[[0,1],[-1,0]]` and `S=[[0,1],[1,0]]`, the proposed real
block compression form has `c_P(J,S)=-2`, although `J` lies in `so(2)` and
`Tr(PJ)=0`. In fact `JS = diag(1,-1)` and `SJ = diag(-1,1)`; the new witness
`J_mul_S_ne_S_mul_J` distinguishes the products at entry `(0,0)`. A relative
cochain must vanish when one argument belongs to the subalgebra. Failure of a chosen primitive to descend is also insufficient by
itself to prove nontriviality of a relative class.

The sign of a primitive depends on the declared cochain differential. For the
standard trivial-coefficient convention `d beta(X,Y)=-beta([X,Y])`, the formula
`c_P=-Tr(P[X,Y])` has primitive `beta=+Tr(PX)`. PR #500 uses its own explicitly
declared convention and must be read at that convention, not silently changed.

The positive four-plane counterexample can be written with
`K=(1,0,0,-1)`, `T_i=(0,e_i,e_i,0)`, `H_i=(0,e_i,-e_i,0)`. The span of
`(5K+3H_1)/4,T_1,T_2,T_3` is positive. Its imaginary orthogonal complement is
spanned by `(3K+5H_1)/4,H_2,H_3`, but `H_2 H_3=-H_1` does not belong to it after
adjoining the unit. The added `orthogonal_iff_tiltedComplement` characterizes
the entire orthogonal locus, and `tilted_orthogonal_locus_not_mul_closed`
refutes its multiplicative closure. The exact product pairing is `-3/4`.
Maximality of the positive four-plane is a finite-dimensional mathematical
inference from the signature; no separate native maximality/classification
theorem is claimed. Thus symmetrization forgets structure needed for the
quaternion-subalgebra interpretation.

## External context and source-status boundaries

- N. K. Smolentsev, [On almost (para)complex Cayley structures on spheres](https://www.mathnet.ru/eng/vtgu647), 2018: nonintegrability of the canonical Cayley structures.
- A. Elduque, [Order 3 elements in G2 and idempotents in symmetric composition algebras](https://arxiv.org/abs/1705.01293), 2017/2018: order-three elements and their centralizers. The correction about real versus complex cyclic gradings is an inference from the real representation decomposition, not a Lean theorem in this change.
- J. Hilgert, T. Kobayashi and J. Möllers, [Jordan-algebra conformal Lie algebra tables](https://pure.au.dk/ws/portalfiles/portal/48397728/minrep_jordan.pdf), Table 4: external context for the spin-factor and split-Albert classifications; these identifications are not constructed by the new modules.
- [PR #500](https://github.com/nickgou-nuke/info-geometry-lean/pull/500), head `fc3d5df5ad914f2189618dfa2c119946b2149019`: open draft, explicitly source-reviewed but not successfully compiled. Its finite-rank and Witt constructions are not baseline proof evidence.
- [PR #517](https://github.com/nickgou-nuke/info-geometry-lean/pull/517), head `50dbf7609307f5450f69de17c4aecc4d16237d2e`: separate Cayley–Dickson equivariance change. This task starts from `main`; it does not presume that draft has been merged.

## Validation and independent disposition

### Source checks

The seven changed Lean paths (four new modules, two existing mathematical
owners, and `InfoGeometry.All`) were read from the active Git index. The
independent semantic review checked the two conventions for normalization,
the concrete instances, coordinate inverses and both counterexamples. Review
of the subsequent proof edits checked that multiplication order and theorem
statements were preserved.

| Command, with the seven explicit Lean files where applicable | Result |
| --- | --- |
| `python3 tools/infra/opengauss_screener.py --strict --json` | Exit 0, no findings |
| `python3 tools/infra/opengauss_cli.py refute --strict --json` | Exit 0 |
| `python3 tools/infra/opengauss_cli.py review --gate GATE_4 --json` | Exit 0; all seven `STATIC_REVIEW_PASSED_KERNEL_UNVERIFIED` |
| `python3 tools/quality/semantic_content_audit.py --gate` with exact file prefixes | Exit 0, seven read, zero findings |
| `python3 tools/quality/proof_proxy_staged_gate.py --strict` | Exit 0, including the umbrella import consistency check |
| `python3 tools/quality/semantic_vacuity_gate.py --fail-on error` | Exit 0, no errors |
| Same vacuity check with `--fail-on warning` | Exit 1; 13 lexical warnings, reviewed below |
| `git diff --check` and `git diff --cached --check` | Both exit 0 |

The 13 warning-level findings comprise the generic involution law, three
existing decomposition evaluations, the inherited `chiral_charge_sum`, seven
Cartan calculations or owner-law reuses, and `coordinates_tau`. The latter
is a definitional equality of independently constructed maps and is used
twice to transport the involution law. The inherited charge equality restates
its definition; it is **not** evidence for conservation or a result of this
change. The warning-threshold failure is retained as such.

### Native scope

The root manifest expects local Stacks, HomotopyHypothesis, Atlas and GIFT
paths. Their configurations are unavailable in the development checkout;
Atlas has no tracked Gitlink here. The focused build therefore uses a separate
Lake package with the exact same 19 repository source files in the relevant
closure, the pinned Lean compiler and Mathlib revision, and eight pinned
transitive dependencies. The private package uses `weakLeanArgs := #["-j1"]`
and `LEAN_NUM_THREADS=1` for memory control. No root Lake configuration or
pin was changed.

The selected native targets are `InfoGeometry.Canonical.` followed by each of
`SplitOctonionSpinFactorJordan`, `ParaComplexConnectionBridge`,
`ZornSpinFactorCoordinates`, `ZornPeirceParaHermitian`, `ZornCartanInvolution`
and `CompressionRelativeCohomologyObstruction`. Run
`python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock MODULE`
for each target. For serial compound builds the same maintained
`run_locked_lake_build` backend accepts an existing shared build lock.
The focused file check uses `python3 tools/infra/run_locked_lean.py
--exclusive-lock --check-files FILES -- -j1 -DwarningAsError=true`.
The maintained `tools/infra/axiom_index.lean --fast-modules` interface
inspects declaration dependencies in the resulting object files; only
`propext`, `Classical.choice` and `Quot.sound` are admitted. This inspection
does not independently replay the kernel.

This is not evidence for a native build of the entire `InfoGeometry.All`
umbrella or for a successful full repository gate. The pull request records
the actual root pre-push outcome separately.
