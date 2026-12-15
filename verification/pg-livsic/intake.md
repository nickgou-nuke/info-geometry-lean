# PG, Livšic chart, and modular impedance theorem contract

Source: user specification received 2026-12-15. Repository base: `127b17b2f9279d9e0156470d5c33ff7bdb10b529`.

## Exact domains and operations

- Arbitrary associative unital ring, projection p, q=1-p, N=p*w+q, D=q*w+p. PG=N*D^{-1} uses a native IsUnit certificate. Preserve factor order.
- Input inversion identity requires units w and N. Complement-to-inverse identity requires units N and D. The user's full chain needs all three. A real 2x2 counterexample refutes omission of D, even under bi-J expansion.
- Unital complex CStarAlgebra, native StarOrderedRing order, self-adjoint idempotent p, J=p-q. Both W* J W<=J and W J W*<=J derive the denominator unit. Neither inequality alone is promoted to a two-sided inverse in infinite dimension.
- Pad d=q*w*q by p. Derive t*t>=1 and tt*>=1, use native CStarAlgebra.isUnit_of_le on both Gram elements and the native monoid left-and-right inverse criterion. Use the existing Peirce shear factorization to obtain D.
- Norm contraction uses the exact right defect D*D-N*N=J-W*JW and a certified inverse sandwich. Left defect uses E=p-w*q, not D.
- Bi-J expansion gives bi-(-J) contraction and hence complementary PG defined and contractive, including nonunit inputs. Analytic family theorem, if promoted, has an explicit holomorphy hypothesis and uses native Banach-algebra inverse analysis. No characteristic-function realization is supplied.
- Actual modular bridge: existing Friedrichs resolvent R and existing partial real modular operator Delta=S-adjoint*S on the original GNS carrier. Prove Rz in dom Delta and Delta(Rz)=z-Rz before identifying impedance 2R-I. Distinguish complex-linear bounded impedance from anti-linear Tomita conjugation and from an involutive Krein symmetry.

## Reuse and scope

Reuse Core.PeirceDecomposition, OperatorAlgebra.PeirceSpine.Basic, PeirceMoebiusCocycle.inverse_of_padded_unit, native Mathlib CStar order, units, analytic inverse, Matrix.PosSemidef, and Canonical.FilteredGNSTomitaFriedrichsResolvent/ClosedTomitaAdjointSquare. Source map records the bounded search; the exact proposed owner name TomitaGraphPolarDecomposition was not found in that search.

## Acceptance

Native pinned Lean4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612. Continue authorized isolated validation with private project outputs, pinned dependency inputs, one compiler at a time. Independently review mathematical statements, compile exact dependency closure, audit all declarations owned by promoted modules for foundational axioms, run installed staged proof gate. Source review and compile success are separate evidence. No upstream publication requested in this task.

## Explicit debt

No implementation of a general Livšic realization, spectral-zero theorem, Tomita polar decomposition, PG relation outside its denominator-unit chart, or a full repository build is claimed. Other blueprint names in the user message remain outside this task.
