# Structural extraction and theorem contracts

## Intake and ordering

The preserved intake is in `intake.txt`. “Archetype” here denotes a recurring
mathematical pattern in the supplied text. The interpretation is editorial and
does not assert a psychological origin.

| Pattern | Canonical object | Status |
| --- | --- | --- |
| Grading and parity | Boolean exterior basis, degree, parity involution | Proved on the 16-coordinate carrier |
| Duality and balance | Euclidean Hodge star on bivectors, self-dual splitting | Proved |
| Decomposability test | Plücker–Klein quadratic and wedge square | Proved as a coordinate identity |
| Twist and return | Signed cyclic shift with ε² = 1 | Proved for the specified shift |
| Local exchange | Positive rational mutation and square-face move | Proved under positivity |
| Reflection and translation | Affine glide and split quadratic norm | Proved for the given maps |
| Spectral splitting | Tripotent Peirce projectors and adjoint grades | Proved for finite complex matrices with J³ = J |
| Positivity | Q Q† + Q† Q and its kernel | Proved for finite complex matrices |
| A single physical origin | Identification of parity, twist, glide and supercharge | Open, no such identification is supplied |

## Proved dependencies

1. The Boolean basis defines the Hodge star and wedge/contraction operators.
   The Hodge square, bivector balance and CAR identities support the chiral
   splitting and the Euclidean Dirac square.
2. Matrix minors give the Plücker relation. A coordinate identification sends
   the same quadratic to the Hodge norm difference. The signed shift
   multiplies it by ε, so its zero locus agrees with Hodge balance.
3. The positive rational mutation and local face transformations are separate
   results. The latter preserves the specified product and has the displayed
   inverse under positivity.
4. The tripotent relation gives eigenprojector identities. Left and right
   multiplication then give the five adjoint grades. Independently, the
   quadratic supercharge expression gives positivity and its kernel.
5. The glide-square identity is independent of the matrix and exterior
   results. No theorem identifies its translation with the Plücker twist.

## Contracts and boundaries

* `ChiralDiracHodge` uses real functions on four Boolean occupations.
  Its `ext4_binomial_grade_counts` gives 1,4,6,4,1. The Hodge metric is
  Euclidean. `bivector_wignerSU4_hodge_klein` proves grade, splitting,
  orthogonality and the Klein norm identity. Its name is inherited from the
  intake. No SU(4) action or spin–isospin representation is constructed.
* `chiralDirac_splitting_and_laplacian` proves parity anticommutation,
  chiral blocks and D(k)² = ‖k‖² I. This is the finite exterior model,
  with real k. The parity involution is distinct from the Hodge star.
* `TwistedPlabic` uses six coordinates over a commutative ring for the
  signed shift. Its half-turn squares to the identity when ε² = 1.
  The positive cluster mutation and the five-variable face maps are
  explicit rational formulas. No global plabic graph, sewing theorem,
  or topological holonomy representation is constructed.
* `ChiralPlabicBridge` identifies the real coordinate Klein quadratic
  with the Hodge norm difference. The twist preserves its zero set when
  ε² = 1. This is the formal link between the two modules.
* `GlideFiveGrade` proves invariance of the split norm under the pure
  right-mover flip. The affine glide squared translates the left coordinate
  by 2δL. In general the affine glide does not preserve the displayed norm.
  No quotient Klein bottle or lattice is constructed.
* `tripotent_fiveGraded_peirce_decomposition` assumes J³ = J for a
  complex matrix. The five grades are ad(J) eigenvalues −2 to 2 on
  endomorphisms. No identification with a split (5,5) geometry is proved.
* `superPoincare_lightcone_positivity` proves the Hermitian quadratic
  identity, nonnegativity and the common kernel of Q and Q†. The final
  implication assumes Q² = 0. No spacetime super-Poincaré representation,
  lightcone construction or physical BPS spectrum is established.

## Repository context

The proposed files use Mathlib's linear maps and matrices. Related owners
include `Canonical/Gr24UnitPluckerPositroidChart`,
`Canonical/PluckerGrassmannKleinUnifiedSynthesis`,
`Canonical/ChiralDiracHomologyBridge`,
`Geometry/KleinBottleGlideEquivalence`,
`Canonical/TripotentPeirceProjectors`, and
`Holography/PlabicKreinTwistedClusterMutation`.
The existing chart, glide and tripotent owners use different carriers or
additional structures. The candidate keeps the intake's coordinate model
in a separate namespace. A repository maintainer should decide whether to
replace the coordinate definitions with equivalences to those owners before
promoting this as a canonical integration.

## Verification

Lean 4.34.1, Mathlib commit
`d13f23b723b8a846827a245b89c10fc7d3f11612`.
The intake names 4.36.0, but the repository toolchain is 4.34.1.
All four modules were compiled with Lean, and 17 theorem declarations
were checked with `#print axioms`. The allowed foundations are propext,
Classical.choice and Quot.sound. See `axiom-audit.log`.
A fresh repository-wide Lake build was not run. The supplied proofs were
repaired and several tactics were replaced. The Hodge module uses a
3,000,000 heartbeat limit and emits unused-tactic warnings.
