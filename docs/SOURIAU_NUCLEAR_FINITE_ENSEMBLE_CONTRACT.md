# Souriau nuclear finite-ensemble contract

## Intent and scope

Formalize and compute the Souriau Massieu map and its first two derivatives for
a finite catalogue of converged configurations returned by the repository's
triaxial NL3+TMR RHB solver. The catalogue is an explicitly supplied finite
variational model. It is not the solver's full many-body trace, a
self-consistent finite-temperature RHB solution, or a continuum nuclear
thermodynamic limit.

The charge order is fixed as
`(E, Jx, Jy, Jz, Z, N)`. For controls
`(β, ωx, ωy, ωz, μp, μn)`, the natural coordinates are
`η = (β, -βωx, -βωy, -βωz, -βμp, -βμn)`, so
`η·q = β(E - ω·J - μp Z - μn N)`.

For a finite nonempty configuration type `ι`, charge map `q : ι → ℝ⁶`, and
log-multiplicity `ℓ : ι → ℝ`, define

```text
Z(η)       = Σᵢ exp(ℓᵢ - η·qᵢ)
Φ(η)       = log Z(η)
pᵢ(η)     = exp(ℓᵢ - η·qᵢ) / Z(η)
Q(η)       = Σᵢ pᵢ qᵢ
Cov(η)     = Σᵢ pᵢ (qᵢ - Q)(qᵢ - Q)ᵀ.
```

## Theorem contract

The Lean owner is `InfoGeometry.Nuclear.SouriauNuclearFiniteEnsemble`.
Its carrier is a finite type with `[Fintype ι] [Nonempty ι]`; its entries are
real-valued six-charge records and real log-multiplicities. It reuses the
repository's finite `logSumExp` derivative and variance theorems.

The owner is intended to establish, with no extra physical assumptions:

1. positivity and normalization of the finite Gibbs weights;
2. the natural-coordinate pairing identity above;
3. directional `DΦ(v) = -Eₚ[v·q]`;
4. directional `D²Φ(v,v) = Varₚ(v·q) ≥ 0`;
5. coordinate diagonal Hessian entries equal charge variances;
6. `H(p) = Φ + Eₚ[η·q] - Eₚ[ℓ]`.

Any added covariance-matrix theorem must state the actual finite sums and prove
the full quadratic-form identity. The noncommutative operator BKM metric is a
separate claim and is not supplied by these scalar finite-catalogue results.

## Lie and orbit boundary

The physical symmetry used here is the direct product of time translations,
`SO(3)`, and proton/neutron number phases. The angular-momentum sector carries
the `so(3)` cross-product bracket; energy and particle-number generators are
central in this algebra. The algebraic KKS pairing on the rotational sector is
`J · (A × B)`. KKS skewness and the Chevalley--Eilenberg Jacobi identity do not
by themselves prove that a thermal mean map is equivariant or that an RHB
catalogue is rotation-invariant. Those require separate hypotheses and proofs.

No non-equivariant Souriau cocycle is claimed. A numerical vector shift is not
a cocycle unless a group action and the cocycle identity are defined and
verified. No coadjoint-orbit manifold, nondegeneracy of the orbit 2-form, or
global orbit classification is claimed by the finite algebraic owner.

## Julia solver correspondence

The Julia adapter reads the actual result records from
`TriaxialNL3RHB.solve_triaxial_3d_nl3_tmr` and
`solve_cranked_triaxial_3d_nl3_tmr`. It must reject unconverged results, check
the integrated integer proton/neutron numbers within a supplied finite
tolerance, and check the solver's identity
`E_routhian = E_crank - ω·J` within tolerance.

The computed Massieu function, means, covariance, and response are exact
formulas for the supplied finite list of configurations. Control derivatives
hold those configurations fixed. They do not include derivatives of the
self-consistent RHB solutions with respect to temperature, cranking, or
chemical potentials. The source cranking used to prepare a configuration is
metadata; the finite catalogue may be reweighted at other controls only under
this explicit frozen-catalogue interpretation.

## Evidence and unresolved items

Theorems are not promoted until the current pinned Lean toolchain compiles the
owner and its axiom audit has been inspected. Julia tests are not evidence
until they call the actual solver path and report the exact test command and
result. Previously circulated benchmark numbers and test counts are not
accepted as evidence without current reproducible output.

The Lean owner includes a proved full `Fin 6` covariance Hessian identity and
the finite algebraic `so(3) ⊕ ℝ³` action that rotates angular momentum while
fixing energy and particle numbers. Remaining work is a current pinned-toolchain
build and axiom audit, a Julia solver-backed integration run, and a sourced
derivation before adding any non-equivariant cocycle or self-consistent thermal
response.
