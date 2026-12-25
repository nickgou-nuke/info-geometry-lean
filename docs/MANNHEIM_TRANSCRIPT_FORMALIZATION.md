# Mannheim lecture formalization

## Source and scope

The supplied text is a time-stamped lecture transcript. It contains spoken
descriptions of equations and references to slides that are not included.
The modules formalize three selected algebraic claims. They use standard
Mathlib constructions and explicit hypotheses where the transcript leaves
a geometric or physical step unstated.

| Transcript location | Mathematical statement | Lean owner |
|---|---|---|
| 00:02:19–00:08:33 | In four dimensions the metric density scales by s⁴. A lowered rank-four tensor of weight +2 contracted with four inverse metrics has squared weight −4. Their product is invariant for nonzero s. | WeylDensityScaling |
| 00:12:57–00:14:56 | The Clifford relation factors Q(p) − m² into two Dirac factors. The (+---) quadratic form is instantiated on four coordinates. | DiracMassShellFactorization |
| 01:43:58–01:44:42 and 02:07:03 | A real 2×2 Jordan block is self-adjoint for an indefinite null metric. No positive-definite real metric intertwines it with its transpose. | JordanPositiveMetricObstruction |

The timestamps locate discussion in the transcript. The formulas use
explicit standard conventions. They are not a transcription of the slides.

## Proof dependencies

1. Scale the determinant of a 4×4 matrix and take the square root of its
   absolute value.
2. Scale the explicit contraction and combine the weights. The inverse
   relation is preserved under reciprocal scaling.
3. Apply the Clifford generator square relation and commute the scalar
   mass through the generator. Evaluate the Minkowski quadratic form.
4. For the Jordan block, read the (0,1) entry of the intertwining equation.
   It forces the first diagonal entry of the metric to vanish.
   Positive definiteness forbids that. The null metric supplies a concrete
   indefinite example.

## Repository context

The existing MannheimWeylKazanasCosmology owner treats conformal weights,
algebraic Weyl curvature and spherical Bach expressions. The existing
BenderMannheimPTPaisUhlenbeckResonance owner treats PT phases, symplectic
similarity and equal-frequency resonance. MannheimCriticalScalingAndHiggsWidth
and MannheimOpenDebtConstructiveClosure cover specific effective-potential,
threshold and gap-equation models. The new files supply the stated matrix
density, Clifford factorization and positive-metric obstruction directly.
They do not replace those owners.

## Interpretation boundaries

The tensor's weight +2 is an input. No differential-geometric proof of
the Weyl curvature transformation is included. The density result alone
does not derive field equations or account for quantum conformal anomalies.

The Clifford identity is pointwise. It does not construct a curved-space
spin connection or prove a quantum field theory. The Jordan theorem concerns
a real 2×2 block and positive-definite matrices. It does not settle
unitarity of a particular infinite-dimensional quantization.

The lecture's claims about cosmological data, the absence of dark matter,
ghost freedom of full quantum gravity and the dynamical nature of the
observed Higgs boson require independent theoretical and empirical work.
They are not consequences of these theorems.

Related primary work includes Mannheim's fourth-order analysis at
https://arxiv.org/abs/hep-th/0608154 and his dynamical Higgs proposal at
https://arxiv.org/abs/1506.01399 .

## Verification

The local check used Lean 4.34.1 and Mathlib revision
d13f23b723b8a846827a245b89c10fc7d3f11612. All 12 theorem declarations
compiled and their axiom reports contain only propext, Classical.choice
and Quot.sound. The audit log is included in the archive.

After applying the patch in a matching checkout, run

    lake env bash scripts/verify_mannheim.sh

The script compiles into a temporary directory and prints the axiom
dependencies. A repository-wide build and remote CI were not run.
