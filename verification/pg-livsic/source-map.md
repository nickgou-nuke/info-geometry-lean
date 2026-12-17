# PG / Livšic / modular-impedance source map

## Scope and provenance

- Repository: `/workspace/scratch/516c14fac7b1/info-geometry-lean`.
- Inspected revision: `127b17b2f9279d9e0156470d5c33ff7bdb10b529`; working tree was clean at the source-map checks.
- Pinned Mathlib source inspected read-only at `/workspace/scratch/bff785b7f243/info-geometry-lean/.lake/packages/mathlib`, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Read repository policy, canonical pipeline, deep-search protocol, categorical map, Hive checklist, and native-team protocol. Searched definitions, alternate names, imports, and consumers. This is source navigation and semantic review, not fresh kernel validation.
- No theorem source, proof candidate, dependency, compiler output, or repository file was changed. No compiler, Lake, or tests were run. The author of this map remains available for independent final QA.

All repository paths below are relative to the repository root above. Mathlib paths are relative to the inspected Mathlib root.

## 1. Corner inverses and graph charts

| Actual owner | Reusable declarations and precise scope |
|---|---|
| `Mathlib/RingTheory/Idempotents.lean` | `IsIdempotentElem.Corner` is the native unital corner ring. `Subsemigroup.mem_corner_iff` identifies its carrier by `e*x=x ∧ x*e=x`; its identity coerces to `e`. The inspected native corner section supplies algebraic ring instances, not a C-star corner instance. |
| `lean/InfoGeometry/OperatorAlgebra/PeirceMoebiusCocycle.lean` | `inverse_of_padded_unit` takes an ambient unit `u=P+denominator P M Z` and constructs the supported inverse `U=Q*↑u⁻¹*Q`, proving `QU=UQ=U` and both `UD=DU=Q`. `denominator_unit_inv` and `fraction_unit_inv` prove reverse-chart formulas for an ambient unit acting on a Grassmann graph chart. `fraction_mul` and `composite_inverse` retain noncommutative factor order. This chart is not identified with a PG transform in the inspected source. |
| `lean/InfoGeometry/OperatorAlgebra/IsometryCornerLocalization.lean` | `isometryCornerEquiv` explicitly identifies the ambient ring with the native range corner when `star v*v=1`. This is a working native-corner packaging example; it is not a general PG invertibility theorem. |
| `lean/InfoGeometry/OperatorAlgebra/PeirceSpine/IdempotentChartResolvent.lean` | `isUnit_one_sub_genV_iff_corner_units` derives two padded ambient denominator units from the commuting factorization of `1-genV`. `ringInverse_one_sub_genV_factorization` and the upper/lower `ringInverse_one_sub_qgt...` lemmas retain ordered inverses. These are ambient units of `1-qgtPlus` and `1-qgtMinus`, not units of the unpadded Peirce blocks. |
| `lean/InfoGeometry/OperatorAlgebra/ResolventTransform.lean` | `isUnit_one_sub_mul_iff`, `push_pull`, and `inverse_one_sub_mul_reverse` provide the native Jacobson/resolvent identities on an arbitrary associative ring, with an explicit unit domain. |

The smallest remaining algebraic implications are the PG-specific identification of the denominator with the relevant padded/triangular corner, the exact corner-unit equivalence, and the requested complement/inverse chart identities. These are not supplied merely by the existing Grassmann chart name or by a matrix Schur factorization.

## 2. Schur owners and coefficient restrictions

- `lean/InfoGeometry/Algebra/BlockSchurFactorization.lean`, `fromBlocks_eq_ordered_schur`: arbitrary rectangular off-diagonal blocks over `[Ring R]`, with both inverse laws for the bottom-right block supplied explicitly. Its determinant specialization requires `[CommRing R]`.
- `lean/InfoGeometry/OperatorAlgebra/OperatorDiracSchur.lean`, `operator_block_LDU`: `2×2` matrices over arbitrary `[Ring A]`, with ordered Schur term `d-c*u*b` and both inverse laws. `lower_unipotent_inverse` and `upper_unipotent_inverse` are explicit two-sided identities.
- `lean/InfoGeometry/OperatorAlgebra/KreinSchurAndHalmosDilation.lean`, `blockCLM_ordered_schur_factorization`: bounded complex operators on `WithLp 2 (H×H)`, with a supplied two-sided inverse of the top-left block. `krein_block_schur_complement_selfAdjoint` derives self-adjointness under its `J`-self-adjointness hypothesis.
- `Mathlib/LinearAlgebra/Matrix/SchurComplement.lean`: native `isUnit_fromBlocks_zero₁₂`, `isUnit_fromBlocks_zero₂₁`, and `isUnit_fromBlocks_iff_of_invertible₁₁/₂₂` are in the `[CommRing α]` section. Their matrices are noncommutative, but their coefficient ring is commutative. Do not silently specialize these APIs to arbitrary operator rings as coefficients.

## 3. Existing Cayley / impedance algebra

| Actual owner | Reuse and conventions |
|---|---|
| `lean/InfoGeometry/Canonical/TomitaMobiusCayleyBridge.lean` | `cayleySquash x d := (1-x)*↑d⁻¹` over `[Ring R]`. `ringHom_cayleySquash`, `ringHom_cayley_denominator`, and `operatorMobiusSquash` preserve factor order and transport explicit denominator units. Its matrix specialization concerns finite density conjugation. |
| `lean/InfoGeometry/OperatorAlgebra/NoncommutativeCayleyPair.lean` | `cayley_pole_identities` proves `1+C=2•rPlus` and `1-C=2•(x*rPlus)` from `(1+x)*rPlus=1`. `cayley_reflection_is_inverse` uses both inverse laws for each sign. These are generic ring identities. |
| `lean/InfoGeometry/OperatorAlgebra/MatrixCayleyGeometry.lean` | `cayley_eq_two_smul_inv_sub_one` already proves `(1-X)(1+X)⁻¹ = (2:ℂ)•⅟(1+X)-1` for full finite complex matrices under `[Invertible (1+X)]`. `one_add_cayley`, `one_sub_cayley`, and `cayley_units_inv` expose nearby identities. |
| `lean/InfoGeometry/OperatorAlgebra/TomitaModularMobiusCayleySquashingBridge.lean` | `ringCayleySquash` uses the opposite sign, `(Δ-1)*⅟(Δ+1)`. It owns ring-equivalence naturality, `ringCayleySquash_inv_eq_neg`, and the two squash/unsquash inverse laws with their denominator hypotheses. Preserve this sign distinction when reusing it. |

## 4. Actual GNS form resolvent and the missing domain identification

`lean/InfoGeometry/Canonical/FilteredGNSTomitaFriedrichsResolvent.lean`, namespace `CStarStateColimit.Native.FilteredGNSTomitaFriedrichsResolvent`, is the strongest nearby bounded owner. For `[CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]`, a state `ω`, and `hclos : IsClosableTomitaCore ω`, it constructs:

- `TomitaGraphDom`, `graphDomInclCLM`, and `tomitaFormResolventDomCLM`, with `tomitaFormResolventDomCLM_eq_adjoint`.
- `tomitaFormResolventCLM = ι ∘ ι*` on the original complex GNS space.
- `tomitaFormResolvent_variational`, `tomitaFormResolvent_energy`, `tomitaFormResolvent_isSelfAdjoint`, `tomitaFormResolvent_pos_le_one`, `tomitaFormResolvent_injective`, and `tomitaFormResolvent_denseRange`.
- Real-linear `tomitaSCompResolventRLM` representing `S R`, with norm bound.
- `tomitaFormComplementaryResolventCLM := id-R`, with self-adjointness and norm bound.

The related `FilteredGNSTomitaFormResolvent.lean` uses a separate `TomitaGraphSpace` wrapper and defines `tomitaFormResolvent := ι ∘ ι*`; it has a weak resolvent identity and bounded polar companion. Reuse one graph-space owner consistently.

`lean/InfoGeometry/Canonical/ClosedTomitaAdjointSquare.lean` independently owns the exact real partial operator `modularOperator := adjointSquare (closedTomitaRealPMap ω hclos)` on the same realified GNS carrier. Its domain is precisely where `Sx` belongs to the actual adjoint domain. `modularOperator_form`, `_nonneg`, `_dense_domain`, and `_isSelfAdjoint` are derived there.

`lean/InfoGeometry/OperatorAlgebra/RealAdjointSquare.lean` supplies the exact adjoint-square construction and `exists_add_adjointSquare_eq`, proved by orthogonal projection to the closed graph. Its proof demonstrates the native Mathlib APIs `LinearPMap.mem_adjoint_domain_of_exists` and `LinearPMap.adjoint_apply_eq`.

**Smallest missing analytic implication in the inspected owners:** identify the existing form resolvent with the actual partial modular operator by proving `Rz ∈ dom Δ` and `Δ(Rz)=z-Rz`. The real part of `tomitaFormResolvent_variational`, with real-inner symmetry, supplies the adjoint-domain witness consumed by the two native `LinearPMap` APIs above. This would give the literal domain-aware expression `Rz-Δ(Rz)=2Rz-z`. The inspected `(1+Δ)⁻¹` prose alone does not establish that cross-owner identification. No theorem candidate for this implication was authored here.

## 5. Native positivity certificates

- `Mathlib/Algebra/Algebra/StrictPositivity.lean`: `IsStrictlyPositive.isUnit` extracts a unit already included in the native strict-positivity predicate. Using that projection alone does not newly derive invertibility from an order inequality.
- `Mathlib/Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Order.lean`: `CStarAlgebra.isUnit_of_le a hab` derives a unit for `b` from `a≤b` and `IsStrictlyPositive a`; `isStrictlyPositive_one.add_nonneg h` proves strict positivity of `1+x` from `0≤x`.
- Repo example: `PeirceSpine/ChiralSchwarzResolvent.plus_denominator_strictlyPositive` derives the plus-domain certificate using a positive Gram sum.
- `Mathlib/Analysis/InnerProductSpace/Positive.lean`: `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` gives an alternative Hilbert-operator coercivity certificate with a strictly positive uniform lower bound.

## 6. Excluded name matches and search limits

- `Canonical/UnitSchurTransport` packages a supplied Schur equivalence; it does not construct its inverse.
- `Canonical/CayleyDualityUnitsBridge` owns a Hodge/Klein-four unit packet, unrelated to the requested fractional transform.
- `Canonical/ModularTomitaGeometry` is a compatibility import of `HestenesKreinModularGeometry`.
- `Synthesis/ImpedanceMatchingDuality` compares scalar quadratic extrema; it is not the operator impedance owner.
- `Modular/RieffelVanDaeleBoundedTomita` has actual projection operators `rvdR=P_K+P_iK` and `rvdT=P_K-P_iK`, with a different normalization from the form resolvent. No identification of these two resolvent tracks was found in the bounded inspection.
- Bounded lexical searches for Potapov, Redheffer, Livšic/Livsic, and `TomitaGraphPolarDecomposition` did not identify a PG owner under those names. Ginzburg matches were unrelated Landau–Ginzburg references. Definitions and adjacent formulas were then inspected under the owners above; this is not a global absence certificate.
- `src/`, `extensions/`, and `external_refs/` are absent in this checkout. Graph/navigation entrypoints were inspected in `tools/infra` and `lakefile.lean`; no graph service was invoked or freshness claimed. Generated/runtime artifacts were not used as proof authority.

## Final-QA boundary

Await source freeze and the parent’s recorded validation evidence. Independent QA should check the exact new carriers, chart domains, complement/inverse order, native corner identity, sign conventions, and the real-versus-complex GNS bridge. Fresh compilation, axiom checks, and acceptance gates remain the parent’s serialized validation lane.
