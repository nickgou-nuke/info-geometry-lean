# Relativistic FMD: source, claim ledger, and theorem contract

## Provenance and intent

Task date: 2026-12-03. Upstream baseline:
`nickgou-nuke/info-geometry-lean@e2aa23c786c63c8992e8936346ed5f7782e4e164`.
The user supplied a proposal headed “Yes—this Fermionic Molecular Dynamics
(FMD) and UCOM model can be upgraded to a relativistic Dirac-like formulation”
and requested epistemic compilation into native Lean 4/Mathlib and publication
as an upstream pull request. The source is the user message in this session;
its claims were preserved individually below before theorem generation. A
separate source transcription is retained in `RELATIVISTIC_FMD_INTAKE.md`.

The referenced baseline is Thomas Neff, *Microscopic Description of Few-Body
Systems in the Fermionic Molecular Dynamics Approach*, Critical Stability,
Erice, 16 October 2008 (conference slides):
<https://lpsc-indico.in2p3.fr/event/29/contributions/2931/attachments/2007/2586/Neff.pdf>.
Slides 15–19 describe Gaussian orbitals, nonrelativistic kinetic matrix
elements, and the UCOM interaction. They are not a derivation of the proposed
relativistic extension. The local supplied PDFs were located read-only in
the existing Neff workspaces; their provenance does not confer theorem status.

Risk: R4 mathematics/physics bridge; R5 publication. Intended disposition:
`accepted_limited_scope` only after independent semantic and native-kernel
acceptance. This file records a contract, not evidence that it is proved.

## Atomic intake ledger

| ID | Source claim | Formal disposition and precise boundary |
| --- | --- | --- |
| D1 | Replace `p²/(2m)` by `H = c α·p + β m c²`. | Construct the actual real 8×8 momentum-fiber Hamiltonian from the existing Daviau gamma matrices. Prove its square and transpose symmetry. Four complex components are represented by eight real coordinates. |
| D2 | Taking the Dirac square root preserves analytical Gaussian kinetic integrals. | Prove Gaussian overlap/first-derivative integrals for a precisely specified real Gaussian family, then derive its real-spinor matrix elements. No universal elementary-closure claim for every width or exact positive-energy projection. |
| D3 | The Salpeter square root destroys closed forms. | Overstrong as written: distinguish elementary Gaussian closure from other analytical representations. No impossibility theorem is claimed. |
| D4 | A Gaussian envelope times a fixed centroid-boosted spinor is positive energy. | Prove the obstruction: at opposite nonzero momenta no nonzero fixed spinor is a positive-energy eigenvector of both fibers. Exact restriction must use a momentum-dependent projector or frame. |
| D5 | The lower two spinor components automatically generate nuclear spin-orbit interaction. | Open physical-model debt. Free Dirac matrix algebra does not establish an interacting nuclear spin-orbit potential. |
| D6 | `A = a⊥(I−nnᵀ) + (a⊥/γ²)nnᵀ` implements longitudinal width contraction. | Under `nᵀn=1`, `a⊥>0`, `γ>0`, prove actual matrix inverse and quadratic-form identities. This is a specified amplitude-width ansatz, not a derivation of the equal-time Lorentz transform of an evolving packet. |
| D7 | For complex widths the probability width is `sqrt(Re A)`. | Requires correction: the modulus-squared exponent uses `Re(A⁻¹)`; probability covariance is half its inverse when the amplitude exponent is `−(x−r)ᵀA⁻¹(x−r)/2`. Complex centers require their own completion of the square. |
| D8 | Substituting individual proper times simply divides all phases and width evolution by `γ`. | Open physical-model debt. A reparametrization chain rule alone is not a covariant interacting many-body TDVP. |
| D9 | Replace CM subtraction by `sqrt(E²−c²P²)/c²`. | A timelike four-momentum defines invariant mass, but this alone does not construct a center-of-mass projection or interacting Poincaré dynamics. |
| D10 | Gaussian scalar/vector meson channels replace UCOM-transformed Argonne V18. | New model assumptions, not an equivalence theorem. No UCOM unitary or refitted interaction is silently supplied. |
| D11 | No-sea or X2C/FW prevents variational collapse. | Construct orthogonal free-fiber energy projectors and prove their energy action. Their finite-dimensional positivity is not an interacting continuum no-pair stability theorem or an X2C implementation. |

## Owner search and reuse

Both `lean/InfoGeometry` and `src/InfoGeometry` were searched. Actual owners,
their definitions, hypotheses, imports, and consumers take priority over names.

- `Clifford/DaviauRealDirac8x8.lean`: explicit integer matrices cast into
  `Matrix (Fin 8) (Fin 8) ℝ`, Clifford anticommutation, Krein adjoint,
  quaternionic commutant. Reuse this concrete noncommutative carrier.
- `OperatorAlgebra/EnergySignInvolution.lean`: constructs `H/E` from a proved
  square identity and certifies the two-sided inverse `H/E²`.
- `CliffordWeyl/ChiralIdeals.lean` and its involution owner: complementary
  idempotents and Peirce laws, to be instantiated rather than redefined as
  assumed laws.
- `Physics/NuclearEffectiveObservables.lean`: actual adjoint sandwiches and
  induced Gram metrics for bounded real or complex Hilbert operators.
- `OperatorAlgebra/SlaterDeterminantPairing.lean` and related compression
  owners: actual exterior pairing; not a Gaussian integral implementation.
- Recent separate Neff channel work at commit
  `87e5362ab18b1ef228d9750405542e1558b2f66e` and the uncommitted projected-GCM
  workspace were inspected read-only. Their spin/isospin coefficient transform
  is not construction of a UCOM correlator, and neither supplies the present
  relativistic Gaussian proof. Do not copy their unrelated changes.
- The src-only Krein FW/Eriksen model has dispersion `dw²−g²`; the real4
  mass-extension owner uses square-minus-one skew mass matrices. Neither is
  substituted for the symmetric massive Hamiltonian in this contract.

## Exact intended algebraic construction

Carrier: `Mat8R = Matrix (Fin 8) (Fin 8) ℝ`, acting by `Matrix.mulVec` on
`Fin 8 → ℝ`, with Euclidean dot product and transpose. Momentum is
`Fin 3 → ℝ`; `m,c : ℝ`. Define

```text
β       = gammaR 0
α_i     = gammaR 0 * gammaR (i+1)
K(c,p)  = Σ_i (c*p_i) • α_i
H(m,c,p)= K(c,p) + (m*c²) • β
D(m,c,p)= c² Σ_i p_i² + m²*c⁴
E(m,c,p)= Real.sqrt D(m,c,p)
```

Required native conclusions:

1. `α_iᵀ=α_i`, `βᵀ=β`, the actual Clifford anticommutators, and
   `Hᵀ=H`.
2. `K*K = (c² Σ_i p_i²) • 1` and `H*H = D • 1`.
3. Under `0 < D`, instantiate `energySignInvolution H E` and construct its
   complementary projectors. Prove symmetry, idempotency, mutual annihilation,
   sum `1`, and `H*P± = ±E • P±`.
4. Prove both products for the inverse `H/D`; no unchecked totalized inverse.
5. At `c≠0`, `p≠0`, any `u` satisfying both positive-energy eigenactions at
   `p` and `−p` is zero. This supplies a non-vacuous pointwise obstruction to
   D4. An `L²` exclusion additionally needs Fourier and continuity/almost-
   everywhere reasoning; isolated momentum points have measure zero.
6. On the positive range, the Euclidean quadratic energy is `E * (u·u)`;
   positive `m,c` yield the rest-energy lower bound when implemented. Prove
   `trace H=0`, `trace P±=4`, and existence of a nonzero vector in the positive
   range; traces are not relabeled as a separate rank theorem.
7. For an actual rectangular frame `W` with `P+*W=W`, derive
   `Wᵀ*H*W=E•(Wᵀ*W)`, and under orthonormal columns obtain `E•I`. Thus exact
   positive-energy reduction restores the square-root dispersion. The matrix
   equation is derived with ordered multiplication; it is not assumed as a
   frame field.

## Gaussian and width construction contract

Keep the analytic and matrix constructions separate until both are proved.
Use actual Lebesgue integrals and derivatives, never an assumed overlap table.
The initial analytic family has positive real precision, real centers, and
real Gaussian envelopes; tensor products give axis-aligned anisotropic
envelopes. Its spinor extension fixes `J=quatPR 0`, reuses the native proofs
`J²=−1`, `Jᵀ=−J`, and commutation with the gamma matrices, and derives
commutation with every alpha and beta. This represents differential momentum
`−ℏJ∂`, with the ordered kinetic coefficient
`−ℏ*c*(∫gL*∂gR) * (u · (α*J*v))`. Include a mixed-spinor nonzero witness;
the same-spinor real kinetic quadratic term vanishes. Any subsequently added oscillatory
phase or general complex width must have its own explicit proved integral
contract. Neither is silently included in a theorem about real envelopes.

For `g(a,r,x)=exp(−a*(x−r)²/2)`, `a,b>0`, write
`s=a+b`, `μ=(a*r+b*t)/s`. Prove the completion-of-square identity and

```text
∫ g(a,r,x) g(b,t,x) dx
  = sqrt(2π/s) exp(−a*b*(r−t)²/(2*s))
∫ g(a,r,x) (d/dx g(b,t,x)) dx
  = (a*b*(t−r)/s) * overlap.
```

The derivative formula must be tied to Mathlib `HasDerivAt`/`deriv`, and all
integral linearity must carry actual integrability proofs. A real shared-axis
3D extension may use products/Fubini with explicit measure conventions. A
contract refinement must be recorded before theorem generation if a stronger
general covariance or oscillatory family is adopted.

For a unit direction `n`, construct `P=nnᵀ`, `Q=1−P`, and
`A=a*Q+(a/γ²)*P`. Prove `P²=P`, orthogonal complementary components, the
two-sided inverse `A⁻¹=(1/a)*Q+(γ²/a)*P`, and the corresponding quadratic
form. Positivity needs `w>0,γ>0`; a contraction comparison needs `γ≥1` (strict
for `γ>1,w>0`). The width parameters here belong to the amplitude exponent; distinguish
them from probability covariance by the factor of two.

## Proof dependencies and acceptance

Concrete gamma tables → real Hamiltonian Clifford laws → square/adjoint →
normalized energy involution → orthogonal projectors/eigenaction → fixed-spinor
obstruction. Gaussian integrability and completion of squares → overlap and
first derivative → real-spinor differential matrix element. Unit-direction
outer product → complementary projections → certified axial covariance inverse.
These are proof dependencies, not narrative causal claims about nuclear physics.

Generation: root and the assigned Dirac construction agent. The repository
audit agent supplied an initial independent semantic review, then contributed
a width proof repair after the first native diagnostics. Final independent
semantic and native acceptance therefore belongs to the paper audit agent,
which authored none of the five Lean owners. Its separate acceptance runner
binds reviewed source hashes, checks the compiled evidence, and reruns the
owned-declaration audit; a successful author run alone is not acceptance.
All Lean compilation is serialized under `/tmp/info-geometry-build.lock`.
Use pinned Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`, with exact source copies,
source/artifact hashes, owned-declaration axiom audit, zero new-owner warnings,
staged proof gates and actual commit/push hooks. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted foundational axioms.

No `sorry`, `admit`, custom axiom, `native_decide`, unsafe proof, witness-only
desired-law packet, hidden commuting surrogate, or whole-repository build
claim. Full covariant interacting FMD, a fitted relativistic UCOM equivalent,
continuum no-pair stability, and the proposed universal proper-time spreading
rule remain unproved physical/model obligations.
