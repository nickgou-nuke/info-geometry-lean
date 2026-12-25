# Palev–Stoilova (1995): QYBE Formalization Contract

## Source and provenance

- Source: T. D. Palev and N. I. Stoilova, “New Solutions of the Yang–Baxter
  Equation Based on Root of 1 Representations of the Para-Bose Superalgebra
  `U_q[osp(1/2)]`,” arXiv:q-alg/9507027v1, 25 July 1995.
- Authoritative source: [arXiv v1 PDF](https://arxiv.org/pdf/q-alg/9507027).
- Local source observed in this workspace:
  `/home/goutev/Downloads/collection_for_formalization/9507027v1.pdf`, SHA-256
  `e653300cc80741a0c6e811c365a884e9a9e1b8308c8a94efbd4871e8f9f38b05`.
- Alexandria was run offline on this PDF. The observed digest contained 7
  sections, 17 chunks, 79 entities, 68 dependency edges, one equation record,
  13 prose records, and two remark records. These retrieval products guided
  navigation; the paper PDF controls the formulas and claims.

## Lean owner

- Canonical source: `lean/InfoGeometry/Superalgebra/PalevStoilovaOsp12QYBE.lean`.
- Compatibility import retained for the aggregate module:
  `lean/InfoGeometry/Superalgebra/PalevStoilovaOsp12QYBEBridge.lean`.
- The canonical owner works over explicit finite matrices for its QYBE result.
  It does not define a representation of the Hopf superalgebra.
- Related existing owners: `PalevQDeformedGreenOSpBridge.lean` proves scalar
  q-integer identities (including a root-of-unity zero under explicit
  hypotheses), while `InfoGeometry.Algebra.PalevStoilovaGreenPreoscillator`
  proves a conditional undeformed para-Bose triple relation from CCR data.
  Neither owner constructs the root-of-unity Fock modules or the universal
  R-matrix used in this paper.

## Claim ledger

| Paper claim | Lean declaration or status | Exact scope |
|---|---|---|
| Eq. (2.4), signed q-number | `qSignedNum`, `qSignedNum_zero`, `qSignedNum_one`, `qSignedNum_zero_eq_qNat` | The signed formula and parity-zero/one cases are encoded over a field. Its even case at nonnegative integer arguments is linked to the existing finite-sum `qNat` under nonzero denominator assumptions. Division is Lean's totalized field division. |
| Eqs. (2.1)–(2.3), deformed algebra and Hopf structure | Open, with related conditional result `PalevStoilovaGreenPreoscillator.ccr_implies_paraBose_triple` | The deformed presentation, grading, comultiplication, and Hopf identities are not formalized. The cited existing theorem derives an undeformed para-Bose triple relation from assumed CCR identities; it is not the paper's `U_q` algebra. |
| Related scalar q-integer identity (Palev 1996, Eq. 35) | `PalevQDeformedGreenOSpBridge.qNat`, `qDiff_mul_qNat`, `qNat_root_of_unity_zero` | The existing owner proves a symmetric scalar q-integer quotient and conditional root-of-unity vanishing. These scalar facts do not construct a Fock module or its truncation. |
| Eqs. (2.5)–(2.9), Fock actions and root-of-unity modules | Open | No Fock module or Class I/Class II representation is defined. |
| Eq. (3.5), scalar condition forced by an intertwiner | `cyclicCentralCharacterCondition`, `cyclic_condition_not_universal`, `cyclic_contradiction_witness`, `intertwiner_forces_eq_3_5` | In a faithful scalar action, a left-invertible matrix satisfying the stated scalar intertwining equation forces the displayed equality. The separate witness only shows that this equality is not an identity for arbitrary scalar quadruples. Neither result realizes the counterexample by a cyclic representation or proves nonexistence of the paper's universal R-matrix. |
| Eq. (3.8), Fock-space R action and Eq. (3.10), its QYBE | Open | The general finite Fock-space R formula and its representation-dependent QYBE proof are not formalized. |
| Four-state fermionic QYBE and checked braid relation | `fermR_qybe`, `fermR_braid_relation` | For a commutative ring and parameters satisfying `b² = a(a-c)`, the stated 8×8 three-factor matrix identity and 8×8 checked braid identity hold. This is a finite matrix theorem, not a general Hopf-algebra result. |
| Eq. (3.15), Example 1 | `R_ex1`, `ex1_constraint`, `ex1_qybe_and_braid` | The parameterized four-state matrix family is proved to satisfy the algebraic constraint and QYBE. The theorem does not substitute the paper’s specific complex root `α = exp(iπ/8)` as a numerical constant. |
| Example 1 Hopf-intertwining matrices | `ex1_hopf_intertwine`, `ex1_braid_intertwines_hopf` | Under `α⁸ = -1`, three explicit finite matrix intertwining equations are checked; the superpermuted product’s additional theorem covers only `deltaQH`. This is not a proof of the full Hopf representation or all generator intertwiners for the checked matrix. |
| Eq. (3.16), Class II Example 2 root matrix | `classIIExample2RootMatrix` | The 9×9 complex matrix entries are transcribed in the paper's lexical basis order, with the displayed exponential, sine, and cosine coefficients. No QYBE theorem for this analytic matrix is claimed. |
| Eqs. (3.17)–(3.18), submatrix branch | `classIIKeepSixIndex`, `classIIKeepFourIndex`, `classIIExample2MiddleMatrix`, `classIIExample2TerminalMatrix`, `classIIExample2_branch_diagram` | The analytic definitions encode deletion of 1-based rows/columns 3, 6, 9, then deletion of the last two rows/columns. The coefficients are inherited by restriction; equality with separately printed simplified entries is not proved. The algebraic `R22`/`R21`/`R11_eq318` family has its own restriction theorems under `ζ ^ 8 - ζ ^ 4 + 1 = 0`, but no theorem identifies that family with the analytic root, middle, or terminal matrix. |
| Algebraic Class II branch and reduced fermionic case | `cyclo24_implies_pow12_neg_one`, `R22_p2_eq_2_c2_zero`, `R22_p2_eq_2_invariant_subspace`, `R22_branch_to_R21`, `R21_branch_to_R11`, `R11_eq318_eq_fermR`, `R11_eq318_qybe_and_braid` | Over a commutative ring, the specified sparse `R22` family has zero entries on the stated row/column set and restricts to the `R21` and `R11_eq318` definitions under the stated root polynomial. The `R11_eq318` matrix is identified with `fermR`; its three-factor QYBE and braid identity then follow from the generic fermionic theorem. The auxiliary `v₂` is unconstrained; at the branch value `v₂ = ζ ^ 10` no inverse relation is assumed. |
| One scalar specialization identity in the algebraic family | `R22_p1_1_p2_1_scalar_identity_011_to_200` | Checks the scalar expression in its conclusion for one specialization. The owner does not establish that this expression is a particular matrix coefficient of the QYBE. |
| Eq. (3.14), graded placement of `R₁₃` | `P23`, `P23_sq`, `R13`, `R13_explicit` | A parity-signed swap on the three-bit basis and its conjugation formula are checked over a commutative ring. |
| Eqs. (3.19)–(3.21), braid group action for all tensor powers | Partly represented by `fermR_braid_relation`; full action open | The adjacent two-generator braid identity is checked in the four-state model. No arbitrary-`N` tensor representation or distant-generator commutation theorem is present. |

## Mathematical conventions and caveats

1. `State3 = Fin 2 × Fin 2 × Fin 2`; the parity sign in `P23` is negative only
   when both exchanged bits are odd. Matrix products use the usual row/column
   convention in Mathlib.
2. `fermR_qybe` assumes only commutativity of the coefficient ring and the
   scalar constraint `b ^ 2 = a * (a - c)`. It does not assume a nonzero
   parameter or invertibility of the R-matrix.
3. The Eq. (3.5) intertwiner theorem assumes a faithful scalar action and a
   left inverse for the matrix. It proves only the scalar equality from the
   displayed intertwining equation. The paper's obstruction further requires
   cyclic irreducibles with the relevant central-character values; those
   representations and their connection to this scalar witness are open.
4. The analytic Class II root/middle/terminal matrices and the algebraic
   `R22`/`R21`/`R11_eq318` family remain separate definitions. The 27×27 QYBE
   for three Class II factors, an entrywise identification of these matrix
   families, and the representation-theoretic derivation from Eq. (3.8) remain
   open. The scalar specialization identity above does not discharge the
   matrix QYBE.

## Validation record

Validation must name the exact Lean owner and use the repository’s locked
wrapper. A successful file check establishes elaboration of that file only;
it does not establish the open targets above or validate the physical/source
interpretation beyond the recorded formula correspondence.
