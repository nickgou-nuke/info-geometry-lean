# PG and modular resolvent: independent source audit

## Disposition and scope

**A-A semantic review: PASS for the exact source snapshots below.** This is a source-only mathematical audit, not kernel verification or release acceptance. The auditor authored no theorem code and ran no Lean, Lake, tests, or axiom collector. Compilation, transitive axiom inspection, and final acceptance remain separate checks.

Repository base: 127b17b2f9279d9e0156470d5c33ff7bdb10b529. The working tree contained the new owners and other parent-owned task edits; no unrelated files were changed by this auditor. The only file authored by this auditor is this report.

The six files were read in full. Subsequent implementation-only changes in the finite counterexamples were compared against the previously reviewed candidate. The repaired C-star owner was reread in full: explicit vanishing cross terms and separate unit-cancellation witnesses preserve its contracts. The final corner owner was also reread in full after its three noncommutative normalization repairs. The final Tomita owner was reread in full after its explicit adjoint-domain and bounded-operator carrier repairs. The later finite-source addition P_mul_W_ne_W_mul_P was reviewed as the exact noncommuting witness described below. At each follow-up review, the other five installed hashes matched their preceding audited snapshots.

## Audited snapshots

All paths below are relative to the repository root.

| Source | SHA256 |
|---|---|
| lean/InfoGeometry/Algebra/PotapovGinzburg.lean | 56a7bf056094c007a5214c91b45460ca5ab1c06e560bd512c4afceae9f43931d |
| lean/InfoGeometry/Algebra/PotapovGinzburgCounterexamples.lean | aeddbb572b5034a48ac6434d662649586b50c4649401eee32e818196b839a796 |
| lean/InfoGeometry/OperatorAlgebra/PotapovGinzburgCStar.lean | fe9a7837c9cb86aed68af91983103b2f4621b37f615dcf0228ecd89244836d6f |
| lean/InfoGeometry/OperatorAlgebra/PotapovGinzburgCorner.lean | 2be268e944a9557c5a30283016c6ffe85fb8878174af6513996cdd4a2c73d117 |
| lean/InfoGeometry/Analysis/PotapovGinzburgAnalytic.lean | 1ebbd93990b62eac7e4c2d4904d2b8b57d899b1e6bf288f78dabd29155531c7a |
| lean/InfoGeometry/Canonical/TomitaResolventImpedance.lean | 83f2cf41ec7a8a3e012813c943954d2ad6e3cd0c6d713449247301bec793c66f |

Later source revisions require comparison against these hashes. This report does not certify unseen edits.

## Mathematical contract findings

Write Q=1-P, J=P-Q, N=PW+Q, and D=QW+P.

### 1. Ring chart and inverse domains

The carrier is an arbitrary associative unital ring, not a scalar or commuting substitute. The transform is N times a certified inverse of D on the right. The domain is explicit in the definition.

The domain involution is correct without assuming W is a unit. The identities for the transformed numerator and denominator prove PG(PG(W))=W. Complementation and input inversion have distinct minimal domains:

| Identity | Required units |
|---|---|
| PG_Q(W)=PG_P(W inverse) | W and N |
| PG_Q(W)=inverse(PG_P(W)) | N and D |
| Full three-way identity | W, N, and D |

Evidence: PotapovGinzburg.lean:149, :190, :222, :236. The explicit two-sided corner inverse and Schur readout retain the order b e c.

### 2. Automatic C-star denominator

The C-star owner assumes a native self-adjoint projection and both signed inequalities. With b=PWQ, c=QWP, and d=QWQ, the compressed defects give

    Q + b* b <= d* d,
    Q + c c* <= d d*.

For t=P+d this gives both t* t >= 1 and t t* >= 1. Native CStarAlgebra.isUnit_of_le constructs units for these two Gram elements. Separate right and left inverses then establish IsUnit t through isUnit_iff_exists_and_exists. No direct-finiteness assumption is introduced.

The exact factorization D=(1+c)t, with c squared equal to zero, transfers the unit to D. The right defect is

    1 - S* S = (D inverse)* (J - W* J W) (D inverse).

Once D is a unit, the first signed inequality alone yields S* S <= 1, norm S <= 1, and S S* <= 1 by the native C-star norm identities. The second signed inequality remains essential in the automatic domain proof.

Evidence: PotapovGinzburgCStar.lean:41, :53, :98, :131, :140, :180, :194, :200, :210.

### 3. Actual corner inverse and left defect

The corner inverse is constructed as e=Q t inverse Q, using PeirceMoebiusCocycle.inverse_of_padded_unit at graph coordinate zero. Its theorem proves Qe=eQ=e and ed=de=Q. These laws are conclusions from the constructed padded unit, not input certificates for the final C-star result.

The ordered inverses are correct:

    D inverse = P - e c + e,
    E inverse = P - b e - e, where E=P-WQ.

The essential factor order is E=(P-d)(1-b). With F=WP-Q, the algebraic identity EN=FD gives ES=F. Consequently the exact left defect uses E, not D:

    1 - S S* = (E inverse) (J - W J W*) (E inverse)*.

Both one-sided inverse helper proofs use only their stated support and inverse laws. The full unit constructor supplies both directions. Evidence: PotapovGinzburgCorner.lean:39, :94, :128, :162, :219, :241, :293, :303, :311.

Final repair review: the proofs of leftDenominator_eq_signed_corner_mul_shear, leftDenominator_eq_fundamental_mul_padded_mul_shear, and leftDenominator_mul_numerator now supply idempotent_mul_nested p hp to noncomm_ring. The referenced owner lemma is exactly P(Px)=Px, derived from associativity and P squared equal to P. This preserves the arbitrary noncommutative ring contracts and the ordered identities E=(P-d)(1-b)=J(P+d)(1-b) and EN=FD. The repair introduces no additional assumption or inverse certificate.

### 4. Complementary analytic families

Bi-J-expansivity is exactly bi-(-J)-contractivity at the complementary projection. This constructs a unit for N without assuming a unit for W.

For a complex analytic family Theta, the total expression

    K(z)=D(Theta(z)) Ring.inverse(N(Theta(z)))

is identified with the certified complementary chart at every numerator-unit point. Native analytic inversion then proves AnalyticOnNhd on U; U need not be open for this formulation. The C-star result derives the units from pointwise bi-expansivity and proves norm K(z) <= 1 on U. The separate DifferentiableOn theorem does not conflate relative differentiability with neighborhood analyticity.

Evidence: PotapovGinzburgCStar.lean:126, :220, :228; PotapovGinzburgAnalytic.lean:132. No characteristic-function realization, normalization, or spectral-zero claim is asserted.

### 5. Genuine modular domain bridge

The bounded R is the existing complex-linear Friedrichs form resolvent on the original GNS Hilbert space. Delta is the existing real partial adjoint square S dagger S on that same realified space. Closability remains explicit.

The real part of the existing variational identity constructs the adjoint-domain witness z-Rz. Native adjoint-domain membership and uniqueness then prove Rz is in dom Delta and Delta(Rz)=z-Rz. Positivity proves injectivity of I+Delta on its actual domain, yielding

    R(x+Delta x)=x for x in dom Delta,
    range R = dom Delta.

The bounded complex-linear A=2R-I has the literal domain-aware expression Rz-Delta(Rz). Its exact energy identity is

    norm(Az)^2 + 4 norm(SRz)^2 = norm(z)^2.

This derives self-adjointness and contraction. The proof does not identify A or the PG fundamental symmetry with an antilinear Tomita conjugation, assert A squared equals I, or construct a bounded inverse of R.

Final repair review: modularOperator_tomitaFormResolvent explicitly exposes the existing closedTomitaRealPMap adjoint applied to S(Rz), with the adjoint-domain witness already constructed by the variational pairing. Its named T argument to LinearPMap.adjoint_apply_eq selects exactly that real partial operator and the existing dense domain. The self-adjointness proof supplies the actual complex GNS continuous-linear endomorphism carrier to IsSelfAdjoint.one. Both changes only make existing types explicit; they preserve the exact domain, closability hypothesis, and conclusions.

Evidence: TomitaResolventImpedance.lean:90, :145, :166, :204, :212.

## Countermodels and corrected claims

The finite file states its actual carrier: 2 by 2 real matrices. Positivity is native Matrix.PosSemidef, not entrywise matrix order.

The added theorem P_mul_W_ne_W_mul_P proves noncommutativity of the actual projection P=diag(1,0) and the existing input W=[[1,1],[1,0]]. Their ordered products are PW=[[1,1],[0,0]] and WP=[[1,0],[1,0]]. If the products were equal, applying matrix-entry evaluation at (0,1) would give 1=0 in the real numbers. The proof uses congrArg for that entry followed by explicit finite matrix multiplication and norm_num. It has no hypotheses, introduces no imports, and does not replace the matrices or their multiplication with a commuting surrogate. This is the only mathematical owner change in the final finite-source follow-up; the existing counterexample theorems are unchanged.

- W=[[1,1],[1,0]] has W and N units and singular D. Its complementary and inverse-input charts are the same nonzero square-zero matrix.
- W=P is singular while both expansion defects are Q, and its complementary chart equals P.
- W=[[2,1],[1,0]] is a unit with N a unit, both expansion defects equal G transpose G for the all-ones matrix G, and D remains singular. Thus even both expansion inequalities and invertibility of W do not repair the missing original denominator condition.

Evidence: PotapovGinzburgCounterexamples.lean:45, :292 and its preceding explicit matrix identities.

The overstrong inverse chain has therefore been corrected rather than silently assumed. The possible left-factor-order error has also been corrected. No unresolved mathematical nonconformance was found in the audited statements.

## Verification performed and remaining gates

Performed: repository policy and owner-source review; read-only inspection of relevant pinned Mathlib declarations; full reads of the six new owners; independent algebraic and finite-matrix checks; candidate-to-installed diffs; SHA256 snapshots; bounded textual proof-hole/bypass scan.

The raw scan found only ordinary prose uses of “partial operator” in the Tomita documentation. No executable proof-hole or bypass declaration was found in these six sources. This text check does not inspect transitive axioms or establish elaboration.

Relevant native APIs inspected include CStarAlgebra.isUnit_of_le, isUnit_iff_exists_and_exists, CStarRing.norm_star_mul_self, CStarRing.norm_self_mul_star, analyticOnNhd_inverse, DifferentiableOn.inverse, LinearPMap.mem_adjoint_domain_of_exists, and LinearPMap.adjoint_apply_eq. Their hypotheses match the uses above.

The dependency branches remain distinct: ring to C-star to analytic families; ring to finite counterexamples; existing form resolvent plus actual adjoint square to the modular domain bridge. No additional cross-branch physical or spectral identification is certified.

**Remaining acceptance gates:** successful pinned compilation/build at the final source hashes, declaration-level axiom inspection, and independent final QA. No repository-wide build status is claimed here.
