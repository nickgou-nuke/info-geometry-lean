# Celestial punctures and Ward-source quotient transport

## Frozen inputs and composition

The new intake is the supplied status report
`Pasted text(20261203-131612).txt`, SHA-256
`a14c3a83115b329b67cfd8759ea8508fd35d7676287b8719d94509435c13a8e7`.
Its source claims were checked against the actual independent local branch,
not accepted from its prose alone.

* Kummitus source reduction: commit
  `3af75649cab0b14c960cc3309ebf8fa8a8f6ffeb`.
* Celestial-cone final source: commit
  `7f82a9fdab365bab88ca94f3620857f323186f08`.
* Celestial-cone independently checked proof source: commit
  `debc9d7bf34b3f1ce2a0b774d4f8b7653caf7af2`.
* Common upstream base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
* Unchanged pins: Lean 4.34.1 and Mathlib
  `d13f23b723b8a846827a245b89c10fc7d3f11612`.

The celestial final commit changes only documentation/evidence after its proof
commit. All 18 recorded source hashes match those commits and the retained
native-check copies. Its 15 reused repository sources are byte-identical to
the Kummitus base. The three new owners are copied exactly:

| Owner | SHA-256 |
| --- | --- |
| `Canonical.RealCelestialPunctureLorentz` | `a4572bf56fc45b9504b846acfb55d899a5aad6a5c61109d59779ca6a2385a4b8` |
| `Geometry.RealMinkowskiCausalOrder` | `a3f7145760fa10783d1adc903c74a4f9639714cca7d2c2982fd2cc0187394a26` |
| `Twistor.RealPuncturedCelestialCone` | `45aa9659550f4814b69c2a73478931b3195f71a7fef1568f3ce52875ea25c36c` |

Their mathematical composition with the four Kummitus owners has a 24-module
repository closure before adding the bridge. The earlier cone checker repair
and gate routing are independent tooling changes; they are not mathematical
dependencies. This composition uses the existing maintained source-closure
checker and leaves publication rules unchanged.

## Integrated mathematical owners

The four Kummitus owners retain the contracts in
[`KUMMITUS_CONTRACT.md`](KUMMITUS_CONTRACT.md): complete source parametrization,
noncommutative gauge saturation with its exact inverse hypotheses, regular
residue congruence, and the constructed Maxwell source quotient. The three
reconciled celestial owners contribute the following finite real results.

| Owner | Carrier, hypotheses, and established content | Consumer and limit |
| --- | --- | --- |
| `Canonical.RealCelestialPunctureLorentz` | Native real four-vectors and four-by-four matrices. The chart has positive time and zero signed interval. The actual matrices preserve the interval, are involutions, obey the cubic relation, and do not commute. Their Pauli congruences retain multiplication order. Inversion chart covariance assumes its explicit denominator is nonzero. | Supplies the exact momentum representatives and ambient operators for the new Ward bridge. Finite puncture relations do not construct loop monodromy or a bundled spin representation. |
| `Geometry.RealMinkowskiCausalOrder` | Native real four-vectors with spatial part in `EuclideanSpace ℝ (Fin 3)`. Nonnegative time and interval are equivalent to the spatial-norm bound, which constructs a `PartialOrder` value. The puncture operators preserve it. Radial results assume a unit Euclidean direction. | Supplies the causal interpretation of the cone chart. Future-ray comparison is the order of radial parameters; past-ray comparison reverses it. These are null-ray statements, with no wave PDE or global radius/time identification. |
| `Twistor.RealPuncturedCelestialCone` | The existing real celestial-sphere subtype. Explicit normalization and inverse give an equivalence of the twice-punctured real plane with the three-punctured sphere. Future-null homogeneous reconstruction assumes positive time and exclusion of the infinity ray; denominator positivity and uniqueness are proved. | Connects the chart to the existing native projective-null map and proves positive radial injectivity. The sphere equivalence is not asserted to be a bundled homeomorphism, and radial reconstruction is not a global polarization frame. |

The new `Physics.CelestialWardSourceTransport` owner uses the canonical
operators and the existing Maxwell and quotient-form owners. The causal and
sphere owners provide compatible surrounding geometry; their propositions
are not substituted for the source-space or analytic hypotheses.

## Owner search and exact common carrier

Searches in both `lean/InfoGeometry` and `src/InfoGeometry` located the existing
Maxwell Ward source owner and no additional matching Lorentz/Ward transport
owner. Nearby native owners were read, including `PositiveRadicalQuotient`,
the signed Pauli/Pfaffian owner, and all three celestial owners.

Both constructions use `Fin 4 → ℝ` in coordinate order `(t,x,y,z)`.
The metric is the existing
`Physics.SolderingSpinConnectionBogoliubov.eta4`, with bilinear form
`eta4.toBilin'`. Its self-pairing must be proved equal to
`Canonical.RealPauliPfaffianKernel.intervalSq` and the existing signed
Pfaffian of `phasePauli`. The Pauli determinant is the square of this quantity;
its vanishing detects nullness, but its square cannot retain the causal sign.

The homogeneous puncture vectors are:

```text
infinityRay       = (1, 0, 0, 1)
celestialLift 0 0 = (1, 0, 0,-1)
celestialLift 1 0 = (2, 2, 0, 0)
```

The last vector has time coordinate two. Normalizing it to `(1,1,0,0)`
requires a nonzero-scaling argument, not silent equality of representatives.

## Native theorem contract

For momentum `q`, use the actual native submodule
`W(q) = LinearMap.ker (eta4.toBilin' q)` and restrict the same metric to it.
The radical is the native kernel of that restricted bilinear form, and the
reduced source carrier is the native quotient by that kernel.

Construct native bilinear isometries from the actual real Lorentz matrices
`inversionLorentz` and `exchangeLorentz`, using their proved involutivity
and a proved preservation of the bilinear pairing. From a native ambient
isometry, construct the isometry of `W(q)` with `W(Lq)`, derive radical
transport using surjectivity, and construct the induced quotient equivalence.
No positivity premise is needed for isometric radical transport.

Reuse `PositiveRadicalQuotient.quotientForm` if an explicit descended pairing
is needed; do not define a duplicate quotient-form construction. Prove the
quotient transport preserves this actual descended pairing.

Identify `W(infinityRay)` with the already constructed Maxwell source space.
Transport its proven two-dimensional quotient to the zero and one puncture
vectors through the actual Lorentz maps. Their order is fixed:

```text
inversionLorentz : infinityRay -> celestialLift 0 0
exchangeLorentz  : celestialLift 0 0 -> celestialLift 1 0
```

Thus infinity-to-one transport uses exchange after inversion. These maps do
not commute. Nonzero rescaling preserves `W(q)`: the scale factor must be
nonzero, and the kernel equality holds for every momentum, including zero
momentum. The two-dimensional quotient results concern the three specified
nonzero null momenta.

## Scope boundaries

This is finite real bilinear geometry of constrained source fibers. The
longitudinal radical at a specified null momentum is not automatically the
complete persistent kernel of an off-shell kinetic family. Applying the
Kummitus gauge-saturation theorem still requires its exact completeness,
self-adjointness, and closed-range hypotheses.

In particular, the on-shell quotient of `q`-orthogonal sources is not asserted
to extend to a constant-rank two-dimensional quotient at non-null momenta.
A pole calculation needs an actual regular parametrization of the full
conserved-source space before taking the residue limit; this construction
does not identify that space with its on-shell radical quotient.

The radial curve `r * celestialLift u v` is null for every `r`. Radius is
therefore not a virtuality variable approaching an off-shell pole. The
regular residue-congruence theorem continues to require a separately defined
operator/source family, an actual scaled limit, and a source change with
invertible limit. This bridge does not supply those analytic data.

The finite puncture permutations and their spinor central sign do not prove
loop monodromy. No wave PDE, quantum state count, Lorentz-covariant QFT
construction, or global polarization-frame trivialization is asserted.

## Native verification

The maintained `tools/quality/check_clifford_dirac.py` checker accepted the
combined 26-module repository source closure and all eight selected owners
under Lean 4.34.1 and the unchanged Mathlib pin. Every selected owner compiled
with zero warnings. The native ownership-based audit accepted 362 declarations,
including generated declarations, with no unsafe or partial declarations and
only `propext`, `Classical.choice`, and `Quot.sound` as transitive axioms.

| Selected owner | Audited declarations |
| --- | ---: |
| `Singular.GaugeSaturatedPropagator` | 16 |
| `Analysis.RegularResidueCongruence` | 13 |
| `Physics.MaxwellSourceReduction` | 59 |
| `LinearAlgebra.CompleteSourceParametrization` | 18 |
| `Canonical.RealCelestialPunctureLorentz` | 45 |
| `Geometry.RealMinkowskiCausalOrder` | 64 |
| `Twistor.RealPuncturedCelestialCone` | 84 |
| `Physics.CelestialWardSourceTransport` | 63 |
| **Total** | **362** |

The initial invocation rebuilt all 25 prerequisites successfully. Compilation
then exposed native symmetry-predicate and coercion mismatches in the bridge,
followed by two dependent quotient-index simplification failures. The repairs
made the symmetry type, equality composition, and momentum-index transport
explicit; they added no mathematical assumptions. The staged proof gate additionally requested a more explicit scalar proof
of symmetry. Replacing `ring` there with coordinate-wise real `mul_comm`
resolved its operator-tactic finding, without commuting operator products or
changing any theorem. The final invocation used
the checker's fingerprint- and artifact-hash-validated incremental reuse for
those 25 unchanged prerequisites, recompiled the bridge, and ran the complete
native declaration audit without `--skip-audit`. The final report records
this reuse explicitly; it is not represented as a second fresh 26-module run.

The accepted bridge source SHA-256 is
`f1c79b857558fea91c77f930c4b990498bb2f3c0f5fa310a4b612bfac015dccc`.
Independent source-semantic review accepted that exact final source, including
the two explicit dependent transports and the order of the concrete maps.

Independent native acceptance reconciled all 26 live sources, 26 isolated
source copies, 26 compiled artifact hashes, dependency fingerprints, four
verification-helper hashes, and all 33 native evidence-manifest entries. It
also regenerated the audit source from the maintained helper, independently
counted all 362 unique declaration records, and checked the pinned Mathlib
checkout and its eight dependency revisions. The report's `local_revision`
names the pre-integration commit `3af75649`; its explicit source hashes bind
the checked worktree, and the final commit must retain those exact source
bytes.

There are 24 inherited warnings in six unchanged imported owners: 14 in
`Singular.MoorePenrose`, two in `Physics.SolderingSpinConnectionBogoliubov`,
two in `Clifford.Cl3ComplexMatrixProduct`, three in
`Canonical.OrientedPfaffianMatching`, two in `Clifford.Clifford55`, and one in
`Krein.KreinSpace`. The eight selected owners have none.

The committed native receipts are
[`CELESTIAL_WARD_KERNEL_REPORT.json`](CELESTIAL_WARD_KERNEL_REPORT.json) and
[`CELESTIAL_WARD_AXIOMS.txt`](CELESTIAL_WARD_AXIOMS.txt). Their SHA-256 values
are, respectively:

```text
94f58a9593987fd6c141c6692e1066c80bc96a10409a1a1436f18fd406964b43
4aa7b9f83bf29e8d0359ec13bac53af5e1eff480d2f0d4712966897dfcdbdb38
```

The expanded CI selects the same eight owners, covers every source path in
their 26-module closure, rejects warnings in those owners, and requires a
fresh native compilation and axiom audit. On pull requests its default
checkout is GitHub's merge revision, so it checks integration rather than
claiming to be a run of the exact PR-head revision.

### Source-scanner review

The strict placeholder scan covered all eight selected files and found zero
hard findings and 13 soft automation-only findings. The semantic-vacuity
scanner reported zero errors and 13 lexical `trivial_surface` warnings; seven
are in the new bridge and six in the previously reviewed Kummitus owners.
The semantic-content gate reported zero findings across the same eight files.

The bridge's flagged short proofs are native representative/coercion readouts,
the actual coordinate pairing calculation for inversion, and finrank
consequences of constructed equivalences. The map readouts expose how the
native constructions act; they are not substitutes for the separate proofs
of kernel transport, radical transport, or descended-form preservation.
The copied celestial flags concern polynomial coordinate calculations and
reflexivity of the constructed causal order. These source-scanner findings
are retained as lexical evidence, distinct from the native zero-warning
compilation and independent semantic acceptance.

## Publication state

The scoped native result is not a full root or umbrella build. The maintained
publication gate still requires the root Lake environment; the existing
Stacks configuration failure and missing Atlas provenance remain unresolved.
The recorded HomotopyHypothesis and GIFT gitlinks also remain uninitialized.
No source stubs, dependency-pin changes, or gate bypasses are introduced by
this contribution. Publication requires the normal gate to pass or an
explicit exception from the repository owner.
