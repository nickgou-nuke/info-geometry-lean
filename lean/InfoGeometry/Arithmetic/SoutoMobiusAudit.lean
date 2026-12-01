/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Topology.ComplexPeriodCylinder
import InfoGeometry.Analysis.ConjugateReflectionLogDeriv
import InfoGeometry.Arithmetic.SymmetricStripPolynomialCounterexample
import InfoGeometry.Analysis.PairedPoleCircleIntegral
import InfoGeometry.Arithmetic.RiemannZetaConjugation

/-!
# Source-grounded regression imports for the Souto Möbius audit

This module collects reusable owners rather than restating them as a bundled
certificate. The companion report is `docs/SOUTO_MOBIUS_AUDIT.md`.

* `ComplexPeriodCylinder` constructs the actual `ℂ/2ℤ` cylinder maps, proves
  the glide is a continuous free involution, and exhibits two disjoint fixed
  families for the incorrect critical-reflection map.
* `ConjugateReflectionLogDeriv` separates the all-points total-inverse
  identity from the actual logarithmic derivative, pole limits, and
  nonremovability at distinct roots.
* `SymmetricStripPolynomialCounterexample` constructs a nonzero native
  entire quartic with both symmetries, critical-line reality, and a simple
  nonreal off-line zero strictly inside the strip.
* `PairedPoleCircleIntegral` computes a genuine circle integral and its
  exponential, including integer multiples of the period.
* `RiemannZetaConjugation` proves actual native zeta Schwarz symmetry and a
  real reflected zeta product at `1/4`, away from both analytic poles.

The topology of a Möbius orbit quotient, its ordinary cohomology and
characteristic classes, bundle patching, nonholomorphic Euler factors, and
the paper's proposed Dirac operator are not formalized by these imports.
No off-line zero of the actual Riemann zeta or xi function is asserted.
-/
