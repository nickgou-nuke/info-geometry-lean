# Souriau–Bost–Connes Transition Status

Owner modules:

- `lean/InfoGeometry/Canonical/SouriauBostConnesTransition.lean`
- `lean/InfoGeometry/Canonical/SouriauBostConnesKMSAndTraceIdeal.lean`
- `lean/InfoGeometry/Canonical/ConcreteHilbertCommutation.lean`
- `lean/InfoGeometry/Canonical/ConcreteHilbertCuntzO2.lean`
- `lean/InfoGeometry/Canonical/ConcreteHilbertSewnAnomaly.lean`
- `lean/InfoGeometry/Categorical/FibonacciMonoidalBraidedInstance.lean`

## Direct theorem imports

The transition owner exposes the results as Lean theorems. Consumers import and apply these declarations directly.

| Result | Lean theorem |
|---|---|
| Dirichlet series sum | `dirichletSeriesBC_hasSum` |
| Finite Euler product convergence | `dirichletSeriesBC_finset_euler_product` |
| Zero-temperature partition limit | `tendsto_zero_temperature_full_partition` |
| Excited-tail limit | `tendsto_zero_temperature_excited_tail` |
| Zeta non-vanishing and differentiability | `riemannZeta_ne_zero_of_one_lt_re`, `differentiableAt_riemannZeta` |
| Reciprocal zeta identity | `bostConnes_witten_index_eq_reciprocal_zeta` |
| Liouville/modular commutation | `bostConnes_liouville_commutes_modular_flow` |
| Thermal Cayley boundary limit | `thermal_cayley_tendsto_boundary_one` |
| Finite Weyl denominator identity | `finite_weyl_denominator_eq_alternatingSum` |
| Finite transition matrix theorem | `verifiedTransitionMatrix`, `souriau_bost_connes_transition_verified` |
| Souriau–Fisher limits | `tendsto_souriau_fisher_blowup`, `tendsto_souriau_fisher_collapse` |
| Completed Cuntz decomposition | `S_right_lp_clm_isometry`, `S_left_right_lp_clm_disjoint`, `cuntz_o2_lp_decomposition` |
| Fibonacci braided structure | `fibonacci_braided_category_package` and the direct category instances in `FibonacciMonoidalBraidedInstance` |
| Sewn anomaly results | `J_lp_clm_isometry`, `epsilon_lp_clm_isometry`, `canonicalCantorSewnState_ne_zero`, `canonicalCantorSewnState_fixed`, `infinite_hilbert_sewn_chiral_expectation_zero`, `infinite_hilbert_tsum_chiral_index_zero` |

The companion KMS owner proves profinite phase separation, finite-primon Fisher Hessian identities, and sewn operator-subalgebra properties in its own theorem declarations.

## Scope

The finite/local transition theorem is `souriau_bost_connes_transition_verified`. The analytic Dirichlet and Fisher limits above are separate results with their own statements and proofs. The infinite-dimensional sewn anomaly theorem applies to the explicitly stated fixed-vector and paired-summable-family conditions in `ConcreteHilbertSewnAnomaly`.

## Validation

Run the maintained serialized commands from the repository root:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Canonical.SouriauBostConnesTransition \
  InfoGeometry.Canonical.SouriauBostConnesKMSAndTraceIdeal
python3 tools/infra/axiom_check.py \
  InfoGeometry.Canonical.SouriauBostConnesTransition \
  InfoGeometry.Canonical.SouriauBostConnesKMSAndTraceIdeal
```
