# Relativistic FMD intake: corrected finite theorem contract

## Provenance

Input: the user's attached `Pasted text(20261203-143651).txt`, received
3 December 2026 after the Neff/UCOM channel development. The frozen intake
path is `intake/relativistic-fmd-20261203/source.txt`.
Its recorded SHA-256 is
`d2d61e3e28d549df4f4551b768e5cd9997021359d798cb520d67f483c86cb0c5`.

The initial local development baseline was
`87e5362ab18b1ef228d9750405542e1558b2f66e`. That local checkpoint survives
in the conversation history; it is not claimed to be a published commit.
The current publication baseline is
`e2aa23c786c63c8992e8936346ed5f7782e4e164`.
The validation record distinguishes recovered source fingerprints, fresh
compiler evidence, and any historical checks that were not recovered.

The requested continuation extracts valid mathematical statements into the
native real/Mathlib owner layer. The narrative labels and the proposed
causal graph are input data; they are not physical assumptions promoted into
axioms.

## Atomic claim ledger

| Intake claim | Correct statement and disposition |
|---|---|
| `(slash p - mc)^2 = (p^2 - m^2 c^2) I` | False. The opposite-mass product factors the quadratic. The same-sign square has a mass cross-term. Prove the exact noncommutative defect. |
| The displayed Levy-Leblond block square is scalar | Conditional on commuting energy/momentum and central mass. Without those hypotheses the off-diagonal commutator and two ordered mass terms remain. |
| Nilpotent gamma-plus/minus distinguishes Galilean from Lorentzian algebra | False: null generators with these relations already occur inside real Cl(1,1). The differential equation and symmetry action carry the distinction. |
| Width A itself belongs to the Siegel upper half-space | The Gaussian convention uses positive real inverse width. A real pair of phase and positive damping precision supplies the Siegel coordinates; A=I is already a counterexample to identifying A itself with an upper-half-space point. |
| Boosted covariance defect is `-a beta^2 gamma^2 E11` | The covariance defect is `-a beta^2 E11`; the extra gamma-squared factor occurs in the precision defect. Construct and certify the full rank-one matrix inverse. |
| Every massive relativistic Gaussian closes under Lorentz boosts | False in general. Equal-time massive wavepacket boosts involve nonlinear dispersion. A worldtube quadratic slice and an actual boosted quantum state are distinct constructions. |
| Kinetic balance guarantees stable spectra | Overstrong. Kinetic balance can still exhibit spectral pollution; precise operator and potential hypotheses are required. |
| `(P+R)(P+R*R)^(-1/2)` is the full Okubo unitary | It is a graph isometry on the selected domain. Construct its normalization and image projector, then construct the missing complementary column and prove membership in the native real orthogonal group. |
| Positive-sector compression alone proves no-pair lower boundedness | False without interaction hypotheses. Prove only transport of an already certified quadratic-form lower bound through the constructed isometry. |
| `sqrt(<H^2>)` and `<H>` are interchangeable variational functionals | False on trial states with nonzero energy variance. They coincide on positive-energy eigenstates, not in general. |
| A single off-diagonal `P^J_KK'` gives a positive Rayleigh denominator | False. Use the actual projected state and its norm, or the full Gram matrix. |
| Rest-frame projection eliminates Thomas precession | False for internal constituent motion. Total momentum zero does not force each acceleration cross velocity to vanish. |
| UCOM radial flow, squeezing and every Lorentz boost are the same Gaussian-preserving metaplectic action | False. Generic nonlinear radial pullback does not preserve Gaussian form. |
| Exact unitary decoupling automatically fixes saturation and spin-orbit data | Not implied. Unitary equivalence preserves spectral predictions; interaction/model changes and controlled approximations require separate validation. |
| The 12-node graph proves the physical synthesis | The exact graph is already owned by `ReductiveShearCausalPoset`. Its valid finite combinatorics do not prove the physical interpretations of its labels. |

## Owner search and reuse

- `Canonical/ReductiveShearCausalPoset`: exactly the supplied twelve nodes,
  nineteen covers, principal ideals and height. Native order, edge/cover and
  reachability equivalences, failed joins and absence of grading already exist.
- `Geometry/RealSiegelSpace`: real phase/damping pair with symmetric matrices
  and native `Matrix.PosDef`. Reuse this carrier; no complex scalar is added.
- `Clifford/Cl11Matrix`: explicit real Clifford generators and their full
  matrix algebra. Square-zero null combinations are compatible with this atom.
- `Clifford/SplitQ11PhaseFlip`: the actual native real Clifford null pair,
  with each square zero and anticommutator equal to one. Rescaling one member
  by two gives the intake's anticommutator-two normalization. This owner is
  selected for recompilation and declaration audit. Its deprecated
  `LinearEquiv.ofLinear` call is updated to the definitionally identical
  `LinearEquiv.ofLinearMap`, and the repository-required license header is
  added; its mathematical statements are unchanged.
- `Physics/FourVectorDiracReadout.diracSlash_mass_factorization`: existing
  opposite-mass factorization on a complex carrier; its carrier is not silently
  replaced by a real representation with different signature.
- `Analysis/RealMatrixDikinScaling`: certified CFC inverse square roots.
  Native Mathlib matrix positivity and square-root APIs supply the smallest
  constructive graph-normalization dependency surface.
- `OperatorAlgebra/IsometricCompression` and
  `Physics/NuclearEffectiveObservables`: existing compression/positivity and
  inner-product transport. They do not prove arbitrary no-pair stability.
- `Canonical/PhaseObservableUncertainty`: the real self-adjoint operator
  variance identity already exists as
  `centered_norm_sq_eq_second_moment_sub_mean_sq`. It was source-inspected;
  no duplicate variance owner is introduced and no new build claim is made
  for its larger dependency closure.
- `OperatorAlgebra/PeirceSpine/TwoSheetFunctionalCalculus`: projector scaling
  `I+(t-1)P` is already `twoSheet P t 1`; `twoSheet_mul` proves its product law.

The search used current owner source, related statement/filename searches,
native Mathlib APIs and imports. It is not a claim that every possible
equivalent theorem throughout the repository has been enumerated.

## Implementation contracts

### Noncommutative first-order factorization

Carrier: matrices of size two over an arbitrary associative ring R; R itself
may be an operator or matrix ring. Construct `[[S,-mu],[E,-S]]` and prove its
full square with the commutator in the lower-left block. Extract the exact
commutation criterion for equal diagonal blocks under central-mass
hypotheses. Preserve every multiplication order. No differential-operator
domain or Lorentz/Galilei representation is supplied by this finite identity.

### Real worldtube precision

For a real finite vector b with b dot b < 1, use the outer product B=b b^T.
Construct covariance C=I-B and precision G=I+(1-b dot b)^(-1)B, prove both
inverse identities and positive definiteness, and derive longitudinal and
transverse actions. These statements certify the equal-time quadratic form.
They do not construct a Lorentz action on an FMD ansatz. Real Siegel
congruence must preserve both phase and damping matrices with an explicit
invertibility certificate.

### Constructed graph normalization

For an arbitrary real rectangular R, form M=I+R^T R and G=[I;R]. Prove M
positive definite, construct its inverse square root through native CFC, and
set W=G M^(-1/2). Prove W^T W=I and that WW^T is an orthogonal projector.
Show that this image projector need not be the ambient identity. Apply the
same normalizer construction to R^T to obtain T=(I+RR^T)^(-1/2), and construct
the complementary column V=[-R^T T;T]. Prove W^T V=0 and V^T V=I, then prove
that the full square U=[W,V] has transpose as a two-sided inverse. Package
this actual construction in native `Matrix.orthogonalGroup`.
Transport an explicitly assumed quadratic-form lower bound through W.
These are finite real normalization and orthogonality theorems; no Riccati
equation, Hamiltonian decoupling or nuclear stability is asserted.

### Stipulated graph certificates

Reuse the existing node/order owner. Add the unique size-four antichain,
minimal upper-bound and maximal lower-bound classifications, missing meet,
height-jump counts, and explicit nine disjoint-interior paths for a K3,3
subdivision. The paths use native list adjacency and simplicity predicates;
no new uninterpreted planarity predicate is introduced.

## Explicit correction formulas

For arbitrary ordered ring elements, the first-order block square is

```text
[[S,-mu],[E,-S]]^2
  = [[S*S-mu*E, mu*S-S*mu], [E*S-S*E, S*S-E*mu]].
```

The same-mass square defect is `2*mu*mu-D*mu-mu*D`, becoming
`2*mu*(mu-D)` only under `Commute D mu`. The corrected opposite-mass
factorization is reused from native `Commute.sq_sub_sq`.

For Gaussian covariance `A=a*C` with a positive real scale a, the inverse is
`a^(-1)*G`, where C and G are the constructed worldtube matrices. Thus the
physical covariance defect is `-a*b*b^T`, while the precision defect is
`a^(-1)*(1-b dot b)^(-1)*b*b^T`. The parameter in the source theorem
`scaled_precision_defect` is a precision scale; instantiate it with a^(-1)
when comparing the inverse of `a*C`.

For example, b=(3/5,0,0) gives C=diag(16/25,1,1) and
G=diag(25/16,1,1). The covariance change is -9/25 in its first diagonal
entry; the precision change is +9/16. They are different quantities.

The real Siegel convention is a pair `(X,Y)` representing quadratic phase X
and positive damping precision Y. If the inverse Gaussian width is written
as `G+i*C` in the source's conventional notation, the associated Siegel pair
is `(-C,G)` (with an hbar scale when that convention includes hbar).
The new source uses the real pair and introduces no complex scalar.

For an actual graph R, the constructed rectangular W obeys W^T W=I.
Its image projection W W^T need not be I; at R=0 it is diag(I,0).
Writing S=(I+R^T R)^(-1/2) and T=(I+RR^T)^(-1/2), the full completion is

```text
U = [[S, -R^T*T], [R*S, T]],    U^T*U = I = U*U^T.
```

Both square roots and both inverse identities are constructed. No assumed
square-root intertwining law is needed: the off-diagonal Gram blocks cancel
directly. The full completion is I at R=0, whereas its first-column image
projector remains diag(I,0).
An ambient lower bound H >= b*I implies W^T H W >= b*I. No statement in
the source supplies a lower bound for an otherwise unspecified H.

For a normalized state, the already owned variance identity is

```text
<H^2> - <H>^2 = ||H psi - <H> psi||^2.
```

Consequently, H=diag(1,3) and psi=(1,1)/sqrt(2) give <H>=2 and
sqrt(<H^2>)=sqrt(5). The two proposed variational objectives differ even
for a positive finite Hamiltonian. This example is explanatory; no new
variance theorem or full relativistic variational principle is claimed.

Even their minimizers can differ on a restricted trial family. Take
H=diag(1,21/10,3), psi=(e1+e3)/sqrt(2), and phi=e2. Over these two trial
states, mean energy selects psi since 2<21/10, whereas root-mean-square
energy selects phi since (21/10)^2=441/100<5. This is a finite countermodel
to treating the two variational objectives as universally interchangeable;
it is not a new Lean declaration or an assertion about a particular fitted
FMD trial manifold.

## Additional analytic and physical debt

1. Construct the actual operator domains, self-adjointness, interaction bounds
   and spectral projections needed by a no-pair model. Kinetic balance is
   not a substitute for these results.
2. Solve the invariant-graph/Riccati equation for the chosen Hamiltonian.
   For a finite real block Hamiltonian `H=[[A,B^T],[B,D]]`, graph invariance
   requires `B+D*R=R*A+R*B^T*R`. A normalized graph for arbitrary R is not
   a solution of this equation or a diagonalization certificate.
3. Construct compatible interacting Poincare generators and check cluster
   separability. A rest-frame variational ansatz alone does not provide them.
4. Quantify a Gaussian approximation under physical boosts and nonlinear
   radial correlations. Linear coordinate congruence is a narrower exact law.
5. Build actual projected states and Gram matrices. An off-diagonal angular
   momentum transfer operator is not by itself a positive norm projector;
   exact momentum zero also needs a specified finite-volume or spectral-fiber
   interpretation.
6. Track induced many-body interactions, truncation/model error and empirical
   calibration. Exact unitary transformations alone preserve spectra.
7. Distinguish an energy-squared mass Casimir from the choice of positive
   energy branch. Rest-frame total momentum does not eliminate internal
   Thomas/Wigner rotation effects.

## Primary references for the claim ledger

- Levy-Leblond, *Nonrelativistic particles and wave equations* (1967):
  <https://link.springer.com/article/10.1007/BF01646020>.
- Ohsawa, *The Siegel Upper Half Space is a Marsden-Weinstein Quotient*:
  <https://arxiv.org/abs/1504.03963>, Sections 1--2, for the width/precision
  convention and Gaussian/symplectic geometry.
- Edery, *Wave packets in QFT*, equation (16), for a physical Lorentz boost
  of a Gaussian that is not Gaussian: <https://arxiv.org/abs/2106.13768>.
- Lewin and Sere, *Spectral Pollution and How to Avoid It*, Theorem 3.3:
  <https://arxiv.org/abs/0812.2153>.
- Tix, *Strict Positivity of a Relativistic Hamiltonian Due to Brown and
  Ravenhall* (1998), for conditional no-pair positivity:
  <https://academic.oup.com/blms/article-abstract/30/3/283/275809>.
- Krebs, Epelbaum and Meissner, equation (3) and the decoupling equation (4),
  for the full two-column Okubo unitary: <https://arxiv.org/abs/2001.03904>.
- Roth, Neff, Hergert and Feldmeier, equation (6), for the nonlinear radial
  UCOM pullback: <https://arxiv.org/abs/nucl-th/0406021>.
- Alberto et al., *General spin and pseudospin symmetries of the Dirac
  equation*, for scalar/vector conditions suppressing spin-orbit terms:
  <https://arxiv.org/abs/1512.02552>.
- Polyzou and Keister, for separate covariance/cluster constraints:
  <https://arxiv.org/abs/1110.1367>.
- Mashhoon and Obukhov, Appendix C, equation (C1), for constituent Thomas
  precession: <https://arxiv.org/abs/1307.5470>.

The references support specific physical qualifications. The native Lean
statements, their proof dependencies and the final compiler/audit output
determine the formal scope of this patch.

## Validation boundary

Preserve Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. All compiler work is serialized
under the maintained shared build lock. Use the existing exact-source-closure
checker with new owners selected, warnings as errors, and a complete owned
declaration axiom audit. Perform independent semantic review and the staged
proof gate. Report the root Lake dependency failure separately if the missing
external Stacks package remains unresolved. Final commands, results and
source hashes belong in `RELATIVISTIC_FMD_VALIDATION.md`.
