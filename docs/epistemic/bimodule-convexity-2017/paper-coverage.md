# Coverage of all 17 numbered paper items

This table reconstructs the source coverage review. A source implementation is
not a completed native verification. See the archive verification record for
the observed compiler status and recovery provenance.

Names are relative to `InfoGeometry.OperatorAlgebra`; `I` means the
`IsBimoduleConvex` namespace, `N` the `CStarBimoduleConvexity` namespace and `P`
the `PeirceBimoduleConvexity` namespace.

| Paper item | Present source | Remaining scope |
| --- | --- | --- |
| 1. Definition | `IsBimoduleConvex`, native module actions, independent normalizations, `Fin n`. | Predicate is meaningful for two actions; genuine bimodules additionally commute. Empty-index convention is explicit. |
| 2. Subnormalized coefficients | `I.zero_mem`; `N.norm_sum_mul_mul_le_of_sums_le`; `P.sum_mul_mul_mem_peirce10_and_norm_le_of_sums_le`. | General positive-square-root padding for arbitrary convex sets is not constructed. |
| 3. Standard column module | Coordinatewise bounds follow from the regular-algebra theorem; native finite products are used. | Infinite column carrier, series convergence, and the example-specific set are not constructed. The stronger printed bimodule claim is generally false. |
| 4. Rectangular operator ball | Generic norm theorem supplies the estimate after a suitable rectangular instance; Peirce-corner analogue is explicit. | No standalone `K →L[ℂ] H` right C*-module instance is added. |
| 5. Ordinary convexity | `I.convex`, with explicit real-algebra scalar towers. | No separate absolute-convexity theorem. |
| 6. C*-convex specialization | `IsCStarConvex`, `I.isCStarConvex`. | The independent operation is not asserted to preserve positivity. |
| 7. Strictness and positivity | `isCStarConvex_singleton_one`, `not_isBimoduleConvex_singleton_one`, `I.singleton_iff`, `I.not_singleton`, `I.singleton_zero`. | The paper's rotation matrices, arbitrary scalar-central singleton specialization, and positivity/self-adjoint counterexamples are reviewed, not separately encoded. |
| 8. Existential radius | `I.univ`; corrected fixed-radius conclusion in `isBimoduleConvex_closedBall`. | No theorem identifying the literal existential-radius set with the whole module. |
| 9. Commutative theorem | Consequence of `isBimoduleConvex_closedBall` at radius one. | No separate theorem name; the false printed sum/supremum argument is unused. |
| 10. General norm balls | `cstarModule_row_defect_identity`, `cstarModule_row_inner_le`, `cstarModule_inner_self_le_of_norm_le`, `cstarModule_bimodule_norm_le`, `isBimoduleConvex_closedBall`, representation adapter; regular-algebra equality/subunital variants. | Native right-module norm and an adjointable unital left action. No bundled pair of paper inner products, separate left-norm identification, or general matrix amplification. |
| 11. Rectangular norm corollary | Consequence after supplying the same concrete instance as item 4. | No named rectangular specialization. |
| 12. Norm choice and positive blocks | Chosen norm is fixed by native C*-module/C*-algebra laws. | Trace-norm witness and the positive-block-set characterization are reviewed but unimplemented. |
| 13. Topological closure | `I.closure`, using continuous finite sums of fixed coefficient actions. | No separate two-norm aliases or norm-equality construction. |
| 14. Nonconvex two-term segment | Mathematical counterexample reviewed. | Segment definition and determinant/rank witness are not implemented. |
| 15. Finite convex segment | `I.inter` and `I.iInter` supply closure-system ingredients. | Flattening finite normalized combinations and the explicit finite hull are not constructed. |
| 16. Two-term regrouping | Correct constructive specification recorded. | Certified inverse-square-root regrouping retaining the first input is not implemented. |
| 17. Unitary/polar reduction | `I.smul_op_smul_mem`, `I.unitary_smul_mem`, `I.op_unitary_smul_mem`, `I.zero_mem`. | Polar transport requires actual factors in the coefficient algebras and remains unimplemented. |

## Existing owners

- Native `CStarModule.norm_sq_eq`, `norm_inner_le`, `WithCStarModule.pi_inner`
  and `pi_norm` supply the analytic foundations.
- `Core.PeirceDecomposition` supplies `peirce10`,
  `peirce11_mul_peirce10`, `peirce10_mul_peirce00`, and the corner complement.
- `CStarModuleKSGNS` supplies an actual completed right module,
  `ksgnsLeftRep` and `ksgnsLeftRep_adjoint`. The new representation adapter
  matches that interface without importing or rechecking its construction.
- `NoncommutativeKrausChannel.krausDual` supplies the adjoint-paired formula.
  Complete positivity belongs to the corresponding order/amplification owners,
  not to unrestricted independent coefficient pairs.

The positive-defect argument supersedes the earlier source-map suggestion that
the abstract norm estimate needed a linking-algebra construction or a second
compatible inner product. Neither is used in the implemented core. A translation
of all structures and all 17 numbered items remains a larger development.
