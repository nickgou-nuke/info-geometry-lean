> Ported from upstream PR #538. This contract records the PR's original
> reconstruction history and Lean 4.34.1 validation context. The current
> checkout uses Lean 4.36.0; this historical record does not certify the
> current build. The fetched PR source is now available in the local refs.

# Mixed Peirce projector theorem contract

## Provenance and scope

This is a fresh reconstruction on base
`73513a3e99bd421f234506da4eb17d75121ac39b`, using the surviving mixed-projector
report and declaration inventory as specifications. Original bytes are
unavailable; historical verification is not acceptance of these new proofs.

Owners are `Algebraic/MixedPeirceProjectors.lean` and
`Algebraic/MixedPeirceProjectorsExamples.lean` under `lean/InfoGeometry/`.
The ownership harness is `tools/quality/MixedPeirceProjectorsDeclarationAudit.lean`.
The environment remains Lean `v4.34.1` with mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

The recovered report connects the construction to ordinary mixed projections
in Dereziński–Gaß, DOI `10.1007/s00023-025-01647-y`, Appendix A. The formal
scope is the exact associative-ring algebra and native endomorphism
specialization below. A Klein–Gordon propagator, function space, Krein
completion, differential equation, or scattering construction is not supplied
by the static witnesses.

## 1. Ordered inverse construction

In `[Ring A]`, assume `P*P=P` and `Q*Q=Q`. Put

\[
D=1-(P-Q)^2=1-P-Q+PQ+QP.
\]

Supply an ordinary inverse H with both certificates `H*D=1` and `D*H=1`.
This is not a Drazin, Moore–Penrose, or regularized inverse. Define

\[
L=PHQ,\qquad C=(1-Q)H(1-P).
\]

The factor order is part of the theorem. No commutation of P and Q is assumed.
Idempotence implies `PD=DP=PQP` and `QD=DQ=QPQ`. Multiplication by the
certified inverse transfers these commutation identities to H. Thus

\[
PL=L,\quad LP=P,\quad LQ=L,\quad QL=Q.
\]

For example `LP=HPQP=HDP=P`. The absorptions imply `L²=L`. The complement
identity follows by factoring H on the left:

\[
L+C=H\bigl(PQ+(1-Q)(1-P)\bigr)=HD=1.
\]

Consequently `C=1-L`, `C²=C`, and `LC=CL=0`. These are conclusions derived
from the inverse equations, not desired conclusions supplied as structure
fields. Swapping P and Q leaves D unchanged.

## 2. Native range, kernel, and canonical projection

Specialize to `Module.End R V`, with `[Ring R] [AddCommGroup V] [Module R V]`.
The native multiplication is composition. `PL=L` puts the image of L in
the image of P; `LP=P` shows that L fixes that image. This constructs
`LinearMap.IsProj (LinearMap.range P) L`, and hence

\[
\operatorname{range}L=\operatorname{range}P.
\]

`QL=Q` implies `Lx=0 → Qx=0`; `LQ=L` implies the converse. Therefore

\[
\ker L=\ker Q=\operatorname{range}(1-Q).
\]

The proof uses native `LinearMap.IsProj.range`, `LinearMap.IsProj.isCompl`,
`LinearMap.IsIdempotentElem.ker_eq_range_one_sub`, and
`LinearMap.IsIdempotentElem.eq_projection`. It supplies actual complementarity
proofs and identifies L with Mathlib's canonical projection

```lean
(LinearMap.range P).projection (LinearMap.ker Q) hcompl
```

The result is an equality with the constructed native projection, rather
than a record that assumes the desired range and kernel equations.

## 3. Star reversal and homogeneous bridge

For `[StarRing A]`, self-adjoint P and Q give self-adjoint D. Applying star
to `HD=1` gives `D H*=1`. Uniqueness between this right inverse and the
original left inverse gives `H*=H`. Thus

\[
L(P,Q,H)^*=L(Q,P,H),\qquad C(P,Q,H)^*=C(Q,P,H).
\]

The conclusion is adjoint reversal, not general self-adjointness of L.
With an R-algebra structure, `mixedProjector_quasiIdempotent` constructs
the homogeneous owner's `QuasiIdempotent L 1`; `mixedProjector_grading_sq`
reuses `grading_sq` to prove `(2L-1)²=1`.

## 4. Noncommutative and weighted-charge witnesses

In `Matrix (Fin 2) (Fin 2) ℝ`, use

\[
P=\begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
Q=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix},\quad
D=\tfrac12 I,\quad H=2I.
\]

Both inputs are self-adjoint idempotents and `PQ≠QP`. Finite entry proofs
certify both inverse equations and the results

\[
L=\begin{pmatrix}1&1\\0&0\end{pmatrix},\qquad
C=\begin{pmatrix}0&-1\\0&1\end{pmatrix}.
\]

Reversed L is its transpose, while L itself is not self-adjoint. Thus the
construction has an actual noncommutative model and a genuinely oblique
mixed projection.

The separate static normalization witness uses

\[
G=\operatorname{diag}(2,\tfrac12),\quad
Q_c=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
S=\begin{pmatrix}0&\tfrac12\\2&0\end{pmatrix}.
\]

The exact equations are `G*S=Qc`, `S*S=1`, `Qc*S=G`, and `G*Qc≠Qc`.
The represented charge form Qc and its symmetry S relative to the weighted
metric G are distinct. These are static two-dimensional identities; they
do not construct an infinite-dimensional Klein–Gordon theory.

## 5. Verification and integration

Compile the complete six-module reconstruction in dependency order, then run
both owner audits. Each audit imports the homogeneous umbrella and
the mixed examples, so both environments exercise all six owners together.
Ownership comes from Lean module metadata, including private/generated
declarations. Reject unsafe/partial declarations, local axioms, `sorryAx`,
and axioms outside `propext`, `Classical.choice`, `Quot.sound`.

The two audits are explicitly routed into the existing shared-lock post-build
gate. `InfoGeometry.All` imports the homogeneous umbrella and mixed examples.
Read the fresh report for actual counts, hashes, compiler commands, and
outcomes; historical counts are not targets to imitate.

Targeted native closure and the repository-wide Lake gate are separate scopes.
Missing unrelated root path dependencies must be reported without changing
the pinned manifest or converting a narrow check into a full-build claim.
