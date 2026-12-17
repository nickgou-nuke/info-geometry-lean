# Certified PG charts, analytic complementary families, and modular impedance

## Scope and provenance

This development implements the Potapov–Ginzburg portion of the user specification received on 2026-12-15 and connects the repository's existing Friedrichs form resolvent to its actual partial Tomita adjoint square. The publication branch is based directly on upstream commit `73513a3e99bd421f234506da4eb17d75121ac39b` in `nickgou-nuke/info-geometry-lean`. Original theorem QA ran on the earlier local commit `127b17b2f9279d9e0156470d5c33ff7bdb10b529`; its receipts retain that historical base.

The environment remains Lean `v4.34.1` with Mathlib pinned to `d13f23b723b8a846827a245b89c10fc7d3f11612`. Neither dependency pin is changed. The six mathematical owners are available through individual imports and the focused entry module `InfoGeometry.OperatorAlgebra.PotapovGinzburgAudit`, which imports and audits all six. This draft leaves `InfoGeometry.All` unchanged: importing the repository umbrella alone does not expose the new owners. See [publication.md](publication.md) for the integration change and its fresh validation record.

| Owner | Carrier and contribution |
|---|---|
| `Algebra/PotapovGinzburg.lean` | Arbitrary associative unital ring; certified right-fraction chart, involution, exact inverse domains, shear factorization, corner inverse and ordered Schur readout |
| `Algebra/PotapovGinzburgCounterexamples.lean` | Explicit real 2-by-2 matrices; native unit certificates, singular denominators, square-zero chart value, and positive-semidefinite expansion defects |
| `OperatorAlgebra/PotapovGinzburgCStar.lean` | Arbitrary unital complex C-star algebra with its native star order; automatic denominator unit, exact right defect and norm contraction |
| `OperatorAlgebra/PotapovGinzburgCorner.lean` | Actual compressed corner inverse, both triangular inverse formulas, and the correctly ordered left defect sandwich |
| `Analysis/PotapovGinzburgAnalytic.lean` | Complex Banach-algebra analyticity of the unit-domain fraction; analytic contractive complementary family from bi-expansivity |
| `Canonical/TomitaResolventImpedance.lean` | Original GNS Hilbert space; exact domain bridge between the form resolvent and the existing partial modular operator, followed by bounded complex-linear impedance |

## 1. The chart and its exact domain

For `q = 1 - p`, define

\[
N=pw+q,\qquad D=qw+p,\qquad S=\operatorname{PG}_p(w)=ND^{-1}.
\]

`transform` requires `hD : IsUnit (denominator p w)` and uses the inverse of `hD.unit`. This is a genuine two-sided native unit certificate. The arbitrary ring need not be commutative or directly finite.

The elementary ordered equation is `S * D = N`. For an idempotent `p`, row routing gives

\[
N_p(S)D=w,\qquad D_p(S)D=1.
\]

Consequently, `D_p(S) = D⁻¹` is also a unit and

\[
\operatorname{PG}_p(\operatorname{PG}_p(w))=w.
\]

`chartEquiv` realizes this involution as a native equivalence of the subtype of elements whose denominators are units. Invertibility of the input is unnecessary.

### The corrected inverse specification

The proposed inverse chain contains two different domain requirements:

| Statement | Sufficient unit hypotheses encoded in Lean |
|---|---|
| `PG_p(w⁻¹) = PG_q(w)` | `w` and `N` are units |
| `PG_q(w) = PG_p(w)⁻¹` | `N` and `D` are units |
| Full three-term equality | `w`, `N`, and `D` are units |

The second statement does not need `w` to be a unit. The first statement does not imply that the original chart `PG_p(w)` is defined. Complementation exchanges numerator and denominator; within the chart domain, the chart value is a unit exactly when its numerator is a unit.

### Native counterexamples

Let

\[
p=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
w_1=\begin{pmatrix}1&1\\1&0\end{pmatrix}.
\]

The explicit theorem `P_mul_W_ne_W_mul_P` proves that these two matrices do not commute: the upper-right entries of `p * w₁` and `w₁ * p` are respectively one and zero.

The input and numerator have explicitly proved two-sided inverses, while

\[
D=\begin{pmatrix}1&0\\1&0\end{pmatrix}
\]

has no left inverse. Both valid charts are

\[
\operatorname{PG}_q(w_1)
=\operatorname{PG}_p(w_1^{-1})
=\begin{pmatrix}1&-1\\1&-1\end{pmatrix}.
\]

The last matrix is proved nonzero, square-zero and noninvertible. This directly detects the invalid extra term in the proposed chain.

The stronger example

\[
w_2=\begin{pmatrix}2&1\\1&0\end{pmatrix}
\]

has the same singular denominator and has unit input and numerator. Writing `J = p - q`, both expansion defects are

\[
w_2^*Jw_2-J=w_2Jw_2^*-J
=\begin{pmatrix}2&2\\2&2\end{pmatrix}=G^*G,
\quad G=\begin{pmatrix}1&1\\1&1\end{pmatrix}.
\]

Their positivity is proved with native `Matrix.PosSemidef`, rather than the entrywise order on matrices. Thus bi-expansivity does not supply the missing original denominator condition.

Finally, the singular input `w = p` has both expansion defects equal to the positive-semidefinite projection `q`, and its complementary chart equals `p`. This is an explicit nonunit input at which the complementary chart is defined.

## 2. Automatic units in a C-star algebra

Assume `p` is a native `IsStarProjection`, and set `J = p - q` using the existing `PeirceSpine.invS`. Bi-contractivity is the pair

\[
w^*Jw\le J,\qquad wJw^*\le J.
\]

Define the Peirce blocks

\[
b=pwq,\quad c=qwp,\quad d=qwq.
\]

The exact compressed defects are

\[
q(J-w^*Jw)q=d^*d-q-b^*b,
\]

\[
q(J-wJw^*)q=dd^*-q-cc^*.
\]

Star-order conjugation preserves positivity. Therefore

\[
d^*d\ge q+b^*b\ge q,\qquad
dd^*\ge q+cc^*\ge q.
\]

The proof pads the corner by `p`: for `t = p + d`, orthogonality of complementary Peirce blocks gives

\[
t^*t=p+d^*d\ge1,\qquad tt^*=p+dd^*\ge1.
\]

Native `CStarAlgebra.isUnit_of_le` makes each Gram element a unit. These two units supply a right inverse and a left inverse of `t`, respectively:

\[
t^*(tt^*)^{-1},\qquad (t^*t)^{-1}t^*.
\]

The native monoid criterion `isUnit_iff_exists_and_exists` then establishes `IsUnit t`. This proof does not cancel a unit factor under a hidden direct-finiteness assumption. Both inequalities are retained, which is essential in infinite-dimensional C-star algebras.

Since `c² = 0`, `1 + c` is a unit with inverse `1 - c`, and

\[
D=(1+c)(p+d).
\]

This constructs `IsUnit D` without requiring `IsUnit w`.

### Actual corner inverse and Schur expression

Let `u` be the native unit with value `p + d`. Define

\[
e=q\,u^{-1}q.
\]

The existing `PeirceMoebiusCocycle.inverse_of_padded_unit`, specialized at affine coordinate zero, proves

\[
qe=eq=e,\qquad ed=de=q.
\]

The identity in the corner is `q`. No inverse of the corner element is taken in the ambient algebra as if its identity were `1`.

The resulting ambient inverse is

\[
D^{-1}=p-ec+e.
\]

Writing `a = pwp`, the chart has the ordered Peirce expression

\[
S=(a-bec)+be-ec+e.
\]

All products retain their noncommutative order.

## 3. Right and left defects

The right Gram identity is

\[
D^*D-N^*N=J-w^*Jw,
\]

so on the actual denominator-unit domain,

\[
1-S^*S=D^{-*}(J-w^*Jw)D^{-1}.
\]

The first bi-contractivity inequality makes the right side positive. Native C-star norm identities then give `‖S‖ ≤ 1` and `SS* ≤ 1`. Once `D` is known to be a unit, only the first signed inequality is needed for those ordinary contraction conclusions.

The exact left sandwich uses different factors. Set

\[
E=p-wq,\qquad F=wp-q.
\]

The proved identities are

\[
E=(p-d)(1-b)=J(p+d)(1-b),\qquad
E^{-1}=p-be-e,
\]

\[
EN=FD,\qquad ES=F,\qquad
EE^*-FF^*=J-wJw^*.
\]

They give

\[
1-SS^*=E^{-1}(J-wJw^*)(E^{-1})^*.
\]

The two defect formulas agree with the PG identities in §3, Theorem 3.11(1)–(2) of Garg–Sarkar, *J-contractive operator valued functions, vector valued de Branges spaces and functional models*, [arXiv:2411.01921v1](https://arxiv.org/html/2411.01921v1). The automatic unit proof here uses both signed inequalities and does not import the paper's separate compact-perturbation hypotheses for its one-sided setting.

## 4. Analytic complementary families

The complementary fundamental symmetry satisfies `J_q = -J_p`. Therefore bi-`J_p` expansion is bi-`J_q` contraction. The C-star theorem consequently constructs a unit for `N_p(w)`, the denominator of the complementary chart.

For a family `Θ : ℂ → A`, define the total expression

\[
K(z)=D_p(\Theta(z))\,\operatorname{Ring.inverse}(N_p(\Theta(z))).
\]

At every point where the numerator is a unit, Lean proves that this expression equals the certified `PG_q` transform. The totalization outside that unit domain is not assigned an analytic or contractive interpretation.

In a complex Banach algebra, native analytic inversion proves analyticity of this fraction on any set where the input is `AnalyticOnNhd` and every numerator is a unit. A separate theorem handles `DifferentiableOn` with its corresponding hypothesis.

In the C-star specialization, bi-expansivity constructs the unit hypotheses. The main family theorem proves

\[
\operatorname{AnalyticOnNhd}_{\mathbb C}(K,U)
\quad\text{and}\quad
\forall z\in U,\ \|K(z)\|\le1.
\]

It assumes `AnalyticOnNhd ℂ Θ U` and pointwise bi-expansivity on `U`. It does not assume that `U` is open or that `Θ(z)` is invertible. This is the precise analytic complementary-chart result; no characteristic-function realization is constructed.

## 5. The actual modular resolvent and impedance

The modular extension reuses two existing owners on the original Hilbert space `ω.functional.GNS`:

- `FilteredGNSTomitaFriedrichsResolvent` constructs the bounded complex-linear form resolvent `R` and its domain-valued lift.
- `ClosedTomitaAdjointSquare` constructs the actual real partial operator `Δ = S† S`, with its composition domain, positivity and self-adjointness.

The state `ω` and `IsClosableTomitaCore ω` are explicit hypotheses. No new carrier replaces the GNS Hilbert space.

Taking real parts of the existing variational identity proves

\[
\langle z-Rz,y\rangle_{\mathbb R}
=\langle S(Rz),Sy\rangle_{\mathbb R},
\qquad y\in D(S).
\]

Native adjoint-domain and adjoint-evaluation lemmas then construct the domain witness and establish

\[
Rz\in D(\Delta),\qquad \Delta(Rz)=z-Rz.
\]

Positivity of the existing modular operator makes `I + Δ` injective on its domain. Together with the constructed right-resolvent identity, this yields

\[
R(x+\Delta x)=x\quad(x\in D(\Delta)),\qquad
\operatorname{ran}R=D(\Delta).
\]

Thus the interpretation of `R` as `(I + Δ)⁻¹` is supported by both exact domain-aware inverse identities. It does not assert that `R` has a bounded inverse on the whole Hilbert space.

The new bounded complex-linear map is

\[
A=2R-I.
\]

Its actual-domain expression is

\[
Az=Rz-\Delta(Rz).
\]

The existing resolvent energy identity gives the exact impedance defect

\[
\|Az\|^2+4\|SRz\|^2=\|z\|^2.
\]

Consequently, `A` is self-adjoint and has operator norm at most one. These statements keep the bounded complex-linear impedance separate from the real partial modular operator and from an antilinear Tomita conjugation. No claim that the impedance is an involution is made.

## 6. Validation record

**Final independent QA: ACCEPTED for the six mathematical owners and their exact 37-module project import closure.** All six new owners have successful native compilation records at the final source hashes. The toolchain remains Lean `4.34.1`, native commit `5045d0056413266e57c625dcd7c365b10e377c52`, with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

| Mathematical owner | Theorems | Native declarations audited |
|---|---:|---:|
| Ring PG chart | 30 | 59 |
| Finite counterexamples | 32 | 59 |
| C-star automatic domain and contraction | 18 | 29 |
| Corner inverses and left defect | 17 | 37 |
| Analytic complementary families | 7 | 8 |
| Actual modular resolvent and impedance | 14 | 38 |
| **Total** | **118** | **230** |

Independent reconciliation matched all 118 theorems, 24 definitions, two abbreviations and one named local instance to their actual native owning modules. The 230-declaration audit also covers 85 generated declarations. It checks every selected declaration for unsafe/partial status and collects its transitive axiom dependencies. The only observed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The recorded project closure contains 36 successful current-task native compilations and one explicitly identified unchanged dependency reuse: `InfoGeometry.Algebra.FiniteSpinAlgebra`. Its source hash, prior successful native record and independently copied artifact hash were checked. It is not counted as freshly recompiled. The final aggregate import check freshly loaded the exact 37 expected project modules, checked all 14 contract-level type probes and exited 0.

Validation used the user-authorized isolated native environment with private pinned dependency inputs, private project outputs and one compiler at a time under a shared file lock. The decisive final command was:

```bash
python3 /workspace/scratch/516c14fac7b1/native-validation/pg/isolated_compile.py \
  --log /workspace/scratch/516c14fac7b1/candidates/pg-qa-final/run-02/native-check.log \
  --check /workspace/scratch/516c14fac7b1/info-geometry-lean/verification/pg-livsic/QAAudit.lean
```

The native invocation uses `-j1 -M4096`. The exact per-module compiler commands, source and artifact hashes, and the sole reused dependency are recorded in [native-validation.json](native-validation.json). [qa-acceptance.json](qa-acceptance.json) and [qa-report.md](qa-report.md) preserve the independent acceptance record, exact commands and their outcomes.

The strict staged proof gate passed with exit 0 and `proof_proxy_staged_gate: ok`; staged whitespace checking also passed. All six mathematical owners pass the required header, forbidden-code and style checks. The command-only audit has two documented long-name readability exceptions.

The heuristic warnings remain visible in the evidence. The semantic-vacuity scanner returned **exit 1** for three legitimate complement/coercion compatibility lemmas. The lexical scanner returned exit 0 while flagging two complete multiline proof terms as empty. A separate mathematical auditor reviewed and revalidated all five findings at the final source hashes. These outcomes are reported as reviewed nonblocking findings, not as clean scanner runs.

The first final-QA attempt was rejected by the staged matrix-witness rule. The explicit `P_mul_W_ne_W_mul_P` theorem resolved that requirement; its source was independently reviewed and compiled, and the final aggregate audit and staged gate were rerun successfully. Both the rejected attempt and the accepted final attempt are retained in the portable evidence bundle.

The independent preflight and final checks agree on source bytes, staged blobs, compiler configuration, runtime, pins and compiled artifacts. The original accepted snapshot included an `InfoGeometry.All` import-registry update; the large umbrella and the full repository were not compiled as part of that acceptance. The publication branch instead supplies a focused entry module, as recorded below.

### Historical checkpoint and publication integration

At the original checkpoint, the verified extension and its acceptance records were staged on local branch `feat/pg-livsic-20261215`, based on `127b17b2f9279d9e0156470d5c33ff7bdb10b529`. No new task commit had been created. Three normal commit attempts ended when the installed pre-commit hook's Python process was killed before it returned a gate verdict. The last attempt retained resource measurements; the termination cause was not reported by the hook.

The independent strict staged gate had already passed for all changed Lean files, including the original import registry. That successful check and the later unsuccessful normal-hook executions are separate records. The original portable delivery contains the exact staged patch, final sources, accepted QA records, and all three hook-attempt logs; it remains a historical snapshot.

For publication, branch `feat/pg-livsic-pr-20261215` starts directly from upstream `main`, without the independent Souriau commit. All six mathematical sources and their 31 existing project dependencies retain their accepted source hashes. The command-only auditor moved unchanged from `verification/pg-livsic/QAAudit.lean` to the canonical Lean module path. Its fresh native module compilation passed. The hooks and gate implementations remain enabled and unchanged. Current publication evidence is recorded separately in [publication.md](publication.md); the original QA receipts have not been rewritten.

## 7. Boundaries

The delivered theorem scope consists of the ring chart, C-star automatic-unit and defect results, the analytic complementary family, the explicit finite counterexamples, and the actual modular resolvent/impedance bridge. It does not construct a Livšic realization, prove a spectral classification, construct a Tomita polar decomposition or the named graph projections, or identify these operators with a four-quadrant grading. Those require their own precise owner definitions and compatibility theorems.

The other blueprint names mentioned in the source message are outside this extension. Compilation of the task dependency closure is separate from compilation of the entire repository or of the large `InfoGeometry.All` umbrella.
