# Souriau–Bost–Connes Theorem Index

## Lean owners

- `lean/InfoGeometry/Canonical/SouriauBostConnesTransition.lean`
- `lean/InfoGeometry/Canonical/SouriauBostConnesKMSAndTraceIdeal.lean`
- `lean/InfoGeometry/Canonical/ConcreteHilbertCommutation.lean`
- `lean/InfoGeometry/Canonical/ConcreteHilbertCuntzO2.lean`
- `lean/InfoGeometry/Canonical/ConcreteHilbertSewnAnomaly.lean`
- `lean/InfoGeometry/Categorical/FibonacciMonoidalBraidedInstance.lean`

## Direct Lean theorems

| Mathematical result | Lean declaration | Exact scope |
|---|---|---|
| Dirichlet series convergence | `dirichletSeriesBC_hasSum` | For real `β > 1`, the series `∑ n, (n : ℝ)^(-β)` has sum `dirichletSeriesBC β`. |
| Prime Euler product | `dirichletSeriesBC_finset_euler_product` | The directed net over finite prime subsets converges to `dirichletSeriesBC β` for `β > 1`. |
| Zeta analytic properties | `riemannZeta_ne_zero_of_one_lt_re`, `differentiableAt_riemannZeta` | Non-vanishing on `Re(s) > 1` and differentiability at `s ≠ 1`. |
| Möbius reciprocal identity | `bostConnes_witten_index_eq_reciprocal_zeta` | The stated Möbius Dirichlet series equals the reciprocal zeta value for real `β > 1`. |
| Zero-temperature partition limit | `tendsto_zero_temperature_full_partition` | The Dirichlet partition function tends to `1` as `β → +∞`. |
| Excited-tail limit | `tendsto_zero_temperature_excited_tail` | The sum over terms indexed from `n + 2` tends to `0` as `β → +∞`. |
| Souriau–Fisher limits | `tendsto_souriau_fisher_blowup`, `tendsto_souriau_fisher_collapse` | The log-energy variance sum diverges as `β → 1⁺` and tends to `0` as `β → +∞`. |
| Liouville/modular commutation | `bostConnes_liouville_commutes_modular_flow` | The specified parity and modular phases commute for every natural index and real time. |
| Thermal Cayley limit | `thermal_cayley_tendsto_boundary_one` | The thermal Cayley transform tends to `1` at positive infinity. |
| Finite Weyl denominator | `finite_weyl_denominator_eq_alternatingSum` | The finite prime product equals its alternating sum for each `BulkState`. |
| Finite transition theorem | `verifiedTransitionMatrix`, `souriau_bost_connes_transition_verified` | The finite/local transition matrix has the declared `VerifiedTransitionMatrix` property. |
| Completed Cuntz decomposition | `S_right_lp_clm_isometry`, `S_left_right_lp_clm_disjoint`, `cuntz_o2_lp_decomposition` | The two isometries on `H_lp ℝ` have disjoint ranges and decompose each vector. |
| Fibonacci braided structure | `fibonacci_braided_category_package` | The declared category, monoidal, and braided structures satisfy the theorem’s fusion and braiding properties. |
| Sewn Hilbert-space results | `canonicalCantorSewnState_ne_zero`, `canonicalCantorSewnState_fixed`, `infinite_hilbert_sewn_chiral_expectation_zero`, `infinite_hilbert_tsum_chiral_index_zero` | The specified state is nonzero and fixed; the stated fixed-vector expectation and paired summable-family index vanish. |

The full theorem inventory and current validation commands are in
[`SOURIAU_BOST_CONNES_TRANSITION_STATUS.md`](SOURIAU_BOST_CONNES_TRANSITION_STATUS.md).
