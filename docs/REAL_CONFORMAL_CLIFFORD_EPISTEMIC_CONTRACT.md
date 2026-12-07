# Real conformal Clifford geometry: theorem contract

## Intake, provenance, and acceptance boundary

Source: the user's 2026-12-07 GitHub task beginning “epistemic translate and
compile in current codebase”, containing the Clifford/spectral comparison,
twistor/Plücker discussion, real STA/Krein formulation, conformal blades,
minimal ideals, helicity, amplitude networks, and graded periodicity proposal.
The original conversation is the complete intake; the exact disputed equations
below preserve the mathematical passages on which this implementation acts.
This document records the disposition of the entire proposed chain rather than
silently promoting its physical interpretations.

Implementation base: `e2aa23c786c63c8992e8936346ed5f7782e4e164` of
`nickgou-nuke/info-geometry-lean`. Toolchain: the unchanged Lean `v4.34.1` and
Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` pins.

Primary sources:

- [OpenAI preprint source](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026),
  especially `build/intro.tex`, `build/curvature.tex`, `build/ew.tex`, and the README.
- [Meinrenken, Clifford algebras](https://www.math.toronto.edu/mein/teaching/LieClifford/cl2.pdf),
  universal properties, graded products, and real classification. Its bilinear
  normalization is converted to the convention `ι(v)^2 = Q(v)` here.
- [da Rocha and Vaz, conformal Clifford and twistor constructions](https://arxiv.org/abs/math-ph/0412074).
- The supplied [arXiv:2611.38525](https://arxiv.org/html/2611.38525v1) is the
  distinct paper *Asymptotic Spectral Geometry and the Complexity of Tensors*.

## Atomic claim ledger

| Intake statement | Disposition and exact boundary |
| --- | --- |
| Clifford algebras are quadratic quotients of tensor algebras | Reuse native Mathlib `CliffordAlgebra`; no replacement presentation. |
| `Cl(1,3) graded-tensor Cl(1,1) = Cl(2,4)` | Reuse native `CliffordAlgebra.prodEquiv` and the existing parity-sensitive untwisting equivalence, with factor order `(1,1)` then `(1,3)`. |
| Grading itself changes Euclidean geometry to Lorentzian geometry | Rejected: the quadratic form selects signature; the Koszul rule supplies cross-factor anticommutation. |
| `Cl(2,4) = Mat(4,C)` or `Mat(8,R)` | Rejected for the stated positive-generator convention. Construct an equivalence to `Mat₂(Mat₂(H))`, and prove real dimension 64. `Mat₄(C)` pertains to the even algebra. |
| A full minimal ideal is eight-dimensional over the reals | Rejected for this signature: the full module is quaternionic of real dimension 16. The eight-real-dimensional twistor belongs to an even-algebra module; that ideal identification is separate debt. |
| `I6^2 = +1` | Correct to `I6^2 = -1` for the six specified generators. Prove inside the actual Clifford quotient. |
| `(1 +/- I6)/2` are chiral projectors | Refute by the exact defect `p*p-p = (-1/2) • 1`. |
| Chirality without an external imaginary scalar | Construct the real endomorphism `C ψ = I6 * ψ * J`, `J = gamma1*gamma2`, with `C²=id`. Reuse native involution projector owners. No helicity interpretation is inferred. |
| `e_o=(e_- - e_+)/2`, `e_inf=e_-+e_+` | Retain these coordinates. They imply `e_o wedge e_inf = -e_+e_-`; the intake sign is reversed. |
| The displayed translation has a plus sign | With these Witt coordinates, use `T(x)=1-x e_inf/2`. Prove both inverse laws and package them as a native `Cl24ˣ`; then prove `T(x) e_o T(-x)=F(x)` and annihilator transport. |
| `F(x)=e_o+x+Q(x)e_inf/2` is null | Prove its actual native quadratic and Clifford identities for every spacetime vector. |
| `F(x) dot F(y) = -Q(x-y)/2` | Prove the unhalved polarization and Clifford anticommutator equal `-Q(x-y)`. |
| Projective recovery away from infinity | Prove normalization, nonzero lift, injectivity, and converse on normalized null representatives. A full compactification/manifold theorem is not inferred. |
| Two null-separated points span a null line | Prove the exact affine interpolation defect and its vanishing when `Q(x-y)=0`. |
| Null incidence requires null or invertible spacetime `x` | Rejected. Retain the quadratic block in `F(x)` and prove its kernel is the incidence graph for arbitrary `x`. |
| `X Psi=0` is the spinor incidence relation | Connect the native Clifford block action on the doubled regular module to the existing real incidence graph. State its real dimensions explicitly; do not rename it a minimal twistor ideal. |
| A common nonzero incident vector detects null separation | Prove on that explicit regular-module carrier using the Clifford square law and the existing intersection theorem. |
| Geometric nullity means zero tensor complexity | Distinguish the invariants: prove the point action has real range dimension 16 and its two-factor native tensor product has range dimension 256, reusing `Quantum/MatrixTensorRank`. No asymptotic spectral point is inferred. |
| `Lambda²(R⁴)` carries signature `(2,4)` | Rejected: the existing real Klein owner has split signature `(3,3)`. A Lorentzian reality structure on `Lambda²(C⁴)` remains separate debt. |
| Decomposable bivector implies zero Clifford square | Rejected: exterior decomposability and Clifford nullity are distinct conditions. Existing Plücker owners retain their actual exterior carriers. |
| A three-plane spanned by null conformal vectors can be negative definite `(0,3)` | Rejected: a negative definite subspace has no nonzero null vector. Classification of rounds requires the actual induced signature and nondegeneracy. |
| `gamma0*e_+` is a Krein fundamental involution | Rejected: its square is `-1`. Existing observer positivity is reused conceptually only at its proven real spacetime carrier. |
| `<reverse(Psi)*gamma0*e_-*Psi>_0/2` is helicity | Rejected as stated: reversion makes the bivector insertion alternating, hence this real diagonal scalar vanishes. No helicity theorem is added. |
| The displayed Pauli–Lubanski extraction produces a vector | Rejected: the displayed successive contractions have the wrong grades. A physical observable construction requires separate representation data. |
| Minimal-ideal projection automatically enforces on-shellness | Rejected: an ideal is a linear module, not a null-shell constraint. |
| Plücker/Schouten equals the shifted crossing identity | Unsupported identification. Existing Schouten/BCFW owners remain distinct from tensor spectral crossing; an explicit connecting map would be required. |
| Clifford multiplication and projector insertions reproduce all plabic amplitudes | Open debt: no measure, propagator, vertex tensor, or amplitude equality is supplied. Existing Witten amplitude modules are not relabeled. |
| Exterior/Clifford arguments contribute to spectral nonpositive curvature | Supported by the preprint source; not a new local theorem in this change. |
| Every spectral space is a Euclidean Hilbert space | Overstrong. CAT(0), existence of Euclidean flats, and a compatible Hilbert placement theorem are distinct steps. |
| Spectral evaluation itself equals distance or mean width | Correct the normalization: geometric price is logarithmic, `H = W(S) log₂(F_S)`. |
| Krein positivity supplies a monotone tensor semiring spectrum | Open debt: positivity alone supplies neither additivity nor multiplicativity nor restriction monotonicity. |
| Super tensor asymptotics yields Lorentzian mean width | Open research claim, not a consequence of the implemented graded Clifford equivalence. |
| Infinite tensor powers are a thermodynamic or large-N gauge limit | Interpretation only unless a physical model and a precise limit map are constructed. |

## Existing owners and smallest missing implications

`Canonical/HestenesClPlus14` supplies `Q14`, `ι14`, and generator relations.
`Canonical/HestenesCliffordDimension` proves full dimension 16 and even
dimension 8. `Clifford/RealSpacetimeQuaternion` constructs the quaternionic
algebra equivalence. `Clifford/Cl11GradedTensorUntwist` constructs the native
graded tensor untwisting for an arbitrary real quadratic module.

The new geometry owner specializes these existing maps to the actual
`(1,1) + (1,3)` quadratic carrier and proves the null chart and interval
compatibility. The new incidence owner connects its noncommutative block
action to `Twistor/RealTwistorIncidence`, including the graph-kernel and
intersection criteria. The new chirality owner uses the actual six generators,
`RealSpacetimeMassSigns.volume_sq`, and `Algebra/LinearInvolutionProjectors`.
The fourth owner proves the native Witt products and uses certified units for
translation; its Witt projector is not claimed to be primitive. Negative-square
averaging defects reuse `Algebra/AntilinearSquare`.

The existing `ConformalProjectiveEmbedding55` has a `(5,5)` Clifford carrier;
`Twistor/SplitSignatureConformalChart` has `(2,2)` spacetime and `(3,3)` ambient
signature. Neither is silently converted into the Lorentzian theorem.

## Dependency order

1. Native quadratic forms and existing Clifford quotient owners.
2. Graded untwisting and quaternionic equivalences.
3. Null affine chart and generator block matrix.
4. Incidence action, graph kernel, and null-separation criterion.
5. Six-generator volume square and real left/right phase involution.
6. Complementary real projectors from the existing involution API.
7. Witt normalization, finite translation units, and transported annihilators.

Spectral prices, Lorentzian real forms of complex Plücker space, spinor-ideal
identification, helicity, and amplitude equalities are outside this dependency
chain. Their names create no theorem edges.

## Validation record

Status at the source-review checkpoint: **compilation pending**. The four new
modules have passed independent source-level mathematical and owner/API review;
that is not a Lean acceptance claim.

| Check | Observed result |
| --- | --- |
| Unchanged Lean and Mathlib pins; cached dependency revisions | Passed focused workspace source preflight. |
| `semantic_content_audit.py` on all four `RealConformal` files | Exit 0; four selected files; zero findings and zero blocking findings. |
| `proof_proxy_staged_gate.py` | Exit 0. |
| `git diff --cached --check` | Exit 0. |
| Independent mathematical scope review | Accepted the regular-module incidence, finite tensor rank, and real chirality boundaries. |
| Lean compilation | Queued behind the repository's shared compiler lock; no compiler success recorded. |
| Declaration axiom audit | Pending compilation; the focused checker audits every new named declaration. |
| Whole-repository default build | Not claimed. |

Reproduce the focused check, preserving the root dependency pins and compiling
the actual canonical source files:

```bash
python3 verification/real-conformal/check.py
```

The focused package excludes unrelated optional root integrations. It retains
the maintained shared compiler lock and checks source hashes and dependency
revisions before and after compilation. A successful focused result would cover
the four named owners and their import closure, not every repository target.
Source generation and static review alone do not satisfy the compile request.
