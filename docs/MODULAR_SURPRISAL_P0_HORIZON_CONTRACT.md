# Contract: modular surprisal operator of a KMS state and the `P₀` horizon

Owner: `InfoGeometry.Canonical.ModularSurprisalP0Horizon` (+ `...Audit`).
Reused owners: `InfoGeometry.Thermo.RealMatrixGibbs` (`density`, `partition`, `massieu`,
`log_density`, real CFC logarithm), `InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow`
(`K3`, `J3`, `K1`, `P0`).

Design decision (user correction 2026-12-05): the generator is not chosen (`H = 0` is
rejected); it is the modular Hamiltonian read off the state, the modular surprisal operator
`𝒮(ρ) = -log ρ`.

Carrier: real matrices `Matrix n n ℝ` (general part) and the real `4 × 4` stage (horizon part).

## Proved (BUCKET 1)
| Claim | Declaration |
|---|---|
| `exp(-𝒮(ρ)) = ρ` for faithful `ρ`; `𝒮(ρ)` is the unique self-adjoint generator | `exp_neg_modularSurprisal`, `modularSurprisal_unique` |
| `𝒮(density(-H)) = H + log Z • 1` | `modularSurprisal_gibbs` |
| KMS at `β = 1` for the (imaginary-time) modular flow; the flow fixes `ρ` | `modular_kms`, `modularFlow_fixes_state` |
| Boost KMS state at `β = 2π`: `𝒮 = 2πK₃ + log Z • 1` | `bw_modularSurprisal` |
| `P₀` = eigenspace of `𝒮` at the free energy `log Z` | `bw_modularSurprisal_mul_P0`, `bw_horizon_iff` |
| Horizon compression maximally mixed, `P₀ρP₀ = Z⁻¹P₀`; `ω(P₀) = 2/Z` | `bwState_horizon_compression`, `bwState_horizon_readout` |
| Real Majorana pair on the horizon: `J₃ᵀ = -J₃`, `J₃² = -P₀`, `[J₃, 𝒮] = 0`, `ρJ₃ = J₃ρ = Z⁻¹J₃`, `ω(J₃) = 0` | `J3_antisymmetric`, `J3_sq`, `bw_J3_commute`, `bwState_mul_J3`, `J3_mul_bwState`, `bwState_J3_readout` |

## Open (BUCKET 3, `ModularHorizonBoundaries`)
- Bisognano–Wichmann theorem for a Poincaré-covariant net (here `β = 2π` is an input).
- Quasi-free CAR/Fock realization of the horizon Majorana pair.
- Type III₁ local modular theory (no density matrix).
