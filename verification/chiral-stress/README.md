# Chiral potential, stress balance, and covariant Pauli–Dirac square

This focused verification package checks three canonical Lean owners against
the repository's unchanged Lean and Mathlib pins:

- `InfoGeometry.OperatorAlgebra.NoncommutativeStressBalance`
- `InfoGeometry.OperatorAlgebra.CovariantPauliDiracBridge`
- `InfoGeometry.OperatorAlgebra.ClockPotentialConnection`

The precise carrier, source provenance, reused declarations, and physical
scope are recorded in [THEOREM_CONTRACT.md](THEOREM_CONTRACT.md).

## The mathematical result

Two explicit connection models relate a potential to curvature. Choosing
`Γ = dμ` gives `F(x,y) = [D_x μ,D_y μ]`. Alternatively, a chosen scalar
clock covector `t` gives the native connection `Γ_x = t(x) • μ` with

```
F(x,y) = t(y) D_x μ - t(x) D_y μ - t([x,y]) μ.
```

For `t(x)=0`, `t(u)=1`, and `t([x,u])=0`, the spatial/temporal component is
`F(x,u)=D_x μ`. These are explicit choices relative to the supplied derivative
action and trivialization, not unique or gauge-natural reconstructions.
The scalar clock values are constant under the `R`-linear derivations;
varying coefficient functions would require additional derivative terms.

Let `A` be an associative algebra over a commutative ring `R`. Neither `A`
nor its coefficient fields are assumed commutative. Let `D_i` be a finite
family of linear Leibniz derivations. With the unnormalized Jordan product
`{a,b} = ab + ba`, define

```
T_ij = {u_i,u_j} - δ_ij Σk u_k²
ρ = Σi D_i u_i
C_ij = D_i u_j - D_j u_i.
```

The first owner proves the ordered identity

```
Σi D_i T_ij = {ρ,u_j} + Σi {u_i,C_ij}.
```

For `u_i = ∇ad_(e_i) μ`, the existing CE connection calculus gives

```
C_ij = ∇ad_[e_i,e_j] μ + [F_ij,μ].
```

The result therefore separates source, direction-bracket, and curvature
forces. A flat connection, commuting directions, and zero source suffice
for conservation. The owner also proves unit-conjugation covariance of the
stress and its Maurer–Cartan-transported component divergence.

A cyclic scalar functional satisfies

```
τ({u,[F,μ]}) = τ([μ,u]F) + τ([μ,u]F).
```

Consequently, a traced weighted curvature force need not vanish. The audit
file gives real `2 × 2` matrices for which it is `8`.

The second owner substitutes actual fundamental covariant derivatives into
the existing split `(+,+,-)` Pauli representation. It proves

```
[∇fund_x,∇fund_y] = L_(F(x,y)) + ∇fund_[x,y]
[L_m,∇fund_x] = -L_(∇ad_x m)
```

inside the Pauli and doubled Dirac square identities. Thus the resulting
square contains kinetic terms, actual curvature left actions, all direction
brackets, and covariant mass-gradient blocks. Central curvature remains
visible in the fundamental representation.

## Reproduce the checks

From the repository root, with the pinned `lean` and `lake` on `PATH`:

```bash
python3 verification/chiral-stress/check.py --cache
python3 verification/chiral-stress/check.py
python3 verification/chiral-stress/check.py --lean verification/chiral-stress/Audit.lean
```

`check.py` validates the dependency revisions and toolchain against the root
files and acquires the maintained shared build lock before invoking Lake.
It compiles `../../lean` directly; it does not copy, simplify, or replace
the canonical source. Build outputs live in this package's own `.lake` tree,
and the nine root-pinned Mathlib dependencies use the normal root package
directory. There are no symlinked Lake roots or changed root pins.

## Observed verification — 2026-12-07

The focused build, fresh source elaboration of each of the three owners, and
the final audit all passed. The audit produced 41 distinct reports with no
dependencies outside `propext`, `Classical.choice`, and `Quot.sound`.
The new source files and audit had no Lean warnings in their direct checks.
Strict screening and refutation reported zero traps. The semantic gate had
zero errors and five elementary API/symmetry warnings, individually reviewed.

The independent disposition is **accepted with limited scope**. The root
OpenGauss Gate 4 remains **REJECTED / build_failed** because the root workspace
cannot find `external_refs/Stacks`; its static preflight passed. The focused
checks do not change that separate integration result. Full command results,
source hashes, warning classifications, and axiom counts are in [QA.md](QA.md).
The separate mathematical review is in [MATHEMATICAL_REVIEW.md](MATHEMATICAL_REVIEW.md).

`Audit.lean` checks explicit matrix witnesses for noncommutation and traced
force `8`. It prints the axiom dependencies of all 39 public declarations in
the three owners plus both witnesses, giving 41 reports.
Source review, compilation, axiom inspection, static checks, and
root integration are distinct checks; the independent acceptance record
records their observed results separately.

## Interpretation limits

The stress uses a finite Euclidean index contraction and differentiates its
algebra-valued entries. It does not include connection terms acting on tensor
indices, and is not by itself a spacetime Hilbert stress tensor. A physical
space-charge interpretation still requires charge/current identifications
and a constitutive or field equation.

The Dirac carrier is an algebra of endomorphisms of the regular module,
with nested finite matrices. It is not a constructed four-dimensional
Lorentz spinor bundle or an analytic common domain for unbounded operators.
The potential `μ` and mass coefficient `m` are separate inputs; a physical
chemical potential is not automatically a scalar mass.

An ordinary commutator or its weighted trace is an algebraic defect or
force term. A quantum anomaly requires additional regularization and Ward
identity data. No ABJ, gravitational, or conformal anomaly is asserted here.

## Integration boundary

The maintained root build was attempted and stopped at the absent unrelated
`external_refs/Stacks` package. This focused package provides a reproducible
check of the actual source and its imports with unchanged pins. Its success
does not certify the full root workspace or satisfy publication gates that
require that workspace. Consult the independent acceptance record for exact
commands, hashes, warnings, and verdicts.
