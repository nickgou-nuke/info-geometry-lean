# Souriau–loxodromic epistemic compile complement

## Grounded owner statements

`InfoGeometry.Clifford.SouriauLoxodromicCelestial` defines a real four-coordinate
state `SouriauState ℝ`, the quadratic form

```text
Q(t,x,y,z) = t² - x² - y² - z²,
```

and the explicitly parameterized boost/rotation action. Under
`ch² - sh² = 1` and `ce² + se² = 1`,
`casimir_loxodromic_invariant` proves `Q(Λp) = Q(p)`. The state structure is
not a constructed coadjoint orbit.

The existing theorem `souriau_celestial_isoentropic` has the precise type

```text
entropy (Λ s).casimir = entropy s.casimir
```

for `entropy : ℝ → ℝ`. This proves invariance for an observable that factors
through `Q`; it does not prove invariance for every state observable, nor a
differential statement `dS = 0` for an independently defined entropy field.

## Counterexample and corrected implication

The new owner
`InfoGeometry.Clifford.SouriauLoxodromicEntropyCounterexample` uses the existing
state and action carriers. The boost parameters `ch = 5/3`, `sh = 4/3`,
`ce = 1`, `se = 0` satisfy both normalization hypotheses. The null state
`s = (1,1,0,0)` is sent to `(3,3,0,0)`. Thus `Q(s) = Q(Λs) = 0`, while the
time-coordinate readout changes from `1` to `3`.

Consequently, the valid implication is

```text
Q(Λs) = Q(s)  ⇒  (f ∘ Q)(Λs) = (f ∘ Q)(s),
```

and the stronger implication `Q(Λs)=Q(s) ⇒ E(Λs)=E(s)` for arbitrary
`E : SouriauState ℝ → ℝ` is false. The Lean counterexample theorem records this
failure on the repository's actual finite-dimensional Minkowski state space.

## Causal dependency order

```text
hyperbolic and elliptic normalization
  └─> loxodromic Casimir invariance
       ├─> null-cone preservation
       └─> invariance of f ∘ Casimir

explicit null state + normalized nontrivial boost
  └─> same Casimir, changed time-coordinate observable
       └─> refutes arbitrary-observable invariance
```

The logarithmic winding result is separately owned by
`InfoGeometry.Projective.KleinQuadric.DeRhamMotive` in
`lean/InfoGeometry/Projective/KleinQuadricGrothendieckDeRham.lean`; its
circular `d log` period is `2πi` under the stated positive-radius hypothesis.
`InfoGeometry.Canonical.RedLineCausalConeMonodromy` separately identifies its
`poleWinding` with `logarithmicPhase`. Neither result identifies that winding
class with time evolution of the real four-vector boost above. The additive
log-radius theorem is `SouriauRadialLogScale.logRadius_mul`; the null-ray boost
scaling is in `SouriauLoxodromicCelestialBridge`. Their composition only gives
the logarithmic shift under positivity of the boost scale.

## Breathing-cone supplement and scope

The current worktree contains `InfoGeometry.Canonical.ArchetypeCausalPoset`.
It defines `breathingCausalCone s := loxodromicFlow s (2 * Real.pi) 0` on
`Matrix (Fin 4) (Fin 4) ℝ`. Its `breathingCone_zero`, `breathingCone_add`,
`breathingCone_derivative_at_zero`, and `breathingCone_fixed_iff_screen`
statements give the identity, one-parameter law, entrywise infinitesimal
`2π K₃`, and the common fixed-vector subspace `ran P₀`, respectively. The
last theorem uses fixedness for every real parameter `s`; at `s = 0` alone the
fixed space is the whole carrier.

The same module proves a finite-basis conjugacy from `finiteProjector` to
`P₀` and equality of their normalized matrix traces. Those statements do not
prove that `ran P₀` is a Souriau Casimir leaf, a metriplectic equilibrium set,
or a state-space entropy level set. `GenericMetriplecticFlow.System` supplies
skew/degeneracy/symmetry/positivity laws as fields; its rate conclusions are
conditional on those fields. The operator-algebra `C = S + K`/Gramian module
is another carrier and has no proved map here to `B(s)` or to that differential
system.

`RepositoryGroundedBreathingCausalPoset` is a selected theorem-evidence
partial order, not the proposed eight-node stitch-to-breath chain. It marks
breathing-flow, apex-time, projected-wave, count-renormalization, and
bit-retention claims as open nodes rather than deriving them from neighboring
vocabulary. The scalar Poisson/Fisher owner proves reciprocal temperature,
metric/covariance scaling, and uncertainty results; it does not define the
proposed `Πₖ` or prove MSB retention/intertwining. The RT owner is a finite
combinatorial model with its specified entropy/area definitions; it does not
establish a geometric minimal-surface theorem.

The proposed apex equation has an arithmetic correction: for
`wₙ = 2π i n`, `wₙ / i = 2πn` is real, so `Im(wₙ / i) = 0`; instead
`Im(wₙ) = 2πn`. The repository's complex winding declarations do not, without
an additional map, make this a lightcone winding-time theorem.

Other type/meaning corrections required before formalization:

- The bit formula takes a scalar `x : ℝ`, while `B(s)` is a `4 × 4` matrix;
  the claimed intertwining is ill-typed until a vector-valued observation
  carrier and action are specified.
- `ran P₀` is a subspace of the finite four-vector carrier, whereas the
  displayed entropy `𝒮(ν)` is scalar in `ν`; the stated superset relation has
  no common carrier or supplied inclusion map.
- `N/N = 1` for `N ≠ 0` is an algebraic identity, not by itself a
  renormalization flow, a limit from `0` to `∞`, or a theorem identifying a
  fixed point with `B(0)`.
- A projective celestial sphere should be built from nonzero future-null
  vectors modulo positive scaling. The notation `ℝ_{>0}/ℝ_{>0}` instead
  describes a one-class quotient under the scaling action and does not encode
  the sphere of null directions.

### Atomic status ledger for the added positioning claims

| Claim | Status | Exact scope / boundary |
|---|---|---|
| `B(s) = L(s; 2π, 0)`, one-parameter law, entrywise derivative, common fixed space `ran P₀` | `[kernel_verified]` | `ArchetypeCausalPoset.lean`: `breathingCone_add`, `breathingCone_derivative_at_zero`, `breathingCone_fixed_iff_screen`; finite `4 × 4` real matrices and vectors. |
| Majorana-basis conjugacy and normalized trace equality | `[accepted_limited_scope]` | Same owner; finite projectors only. No entropy functional, coadjoint orbit, or modular-state identification. |
| Positive radial dilation shifts `logRadius` by `log scale` | `[kernel_verified]` | `SouriauRadialLogScale.logRadius_mul`, with all three radii/scale positive; compatible with the null-ray identity only under its positive boost-scale hypothesis. |
| Casimir conservation implies invariance of any state observable | `[countermodel_found]` | `casimir_invariance_does_not_force_observable_invariance`: a null state and normalized real boost change the time-coordinate observable. Invariance is proved for observables factoring through the Casimir. |
| Klein/RedLine winding equals four-dimensional apex time or quantizes `B` | `[bucket_3_open_debt]` | Complex period / winding declarations exist; no checked map identifies them with the real boost parameter. Also, `Im((2π i n)/i)=0`, not `2πn`. |
| Count-to-unity renormalization, MSB-preserving `Πₖ`, its intertwining with `B`, and the eight-archetype total chain | `[bucket_3_open_debt]` | No theorem-backed connecting edges or carriers established in the owners inspected. The selected evidence poset is not that chain. |
| Historical attribution, novelty, and “no classical source packages this” | `documentation-only / external` | Not kernel claims. The cited repository documents do not verify this particular literature survey or a universal negative priority claim. |

The narrow checks passed on the worktree versions of both breathing/selected-
poset files. At this edit, `ArchetypeCausalPoset.lean` is staged while
`RepositoryGroundedBreathingCausalPoset.lean` remains untracked. These checks
are not a whole-build result or a repository-wide axiom audit. The axiom output
recorded below applies only to the two counterexample theorems; no axiom audit
was run here for every breathing or poset declaration.

Historical lineages and priority claims in the submitted narrative are
external-literature claims. The repository source-alignment documents do not
verify this specific bibliography or establish the negative claim that no
classical work packages the same structure. This complement records the
formalized repository scope only; it makes no novelty or priority claim. The
proposed relation `C_{>0}/ℝ_{>0}` also needs its carrier clarified: quotienting
all positive reals by positive rescaling collapses to one class, whereas a
projectivized future null cone requires the nonzero null-cone carrier and its
scaling action.

## Validation record

The following checks passed:

```text
python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Clifford/SouriauLoxodromicEntropyCounterexample.lean
python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Clifford/SouriauLoxodromicEntropyCounterexampleAudit.lean
python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Clifford/SouriauRadialLogScale.lean
python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Canonical/ArchetypeCausalPoset.lean
python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Synthesis/RepositoryGroundedBreathingCausalPoset.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Clifford.SouriauLoxodromicEntropyCounterexample
```

The axiom audit reports `{propext, Classical.choice, Quot.sound}` for each
counterexample theorem. The targeted Lake build completed successfully, with
pre-existing duplicate-namespace warnings replayed from
`CockleCoquaternionPlanarTriad`; this is not a warning-free or repository-wide
build certificate.
