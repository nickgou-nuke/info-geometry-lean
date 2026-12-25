# Quantum clocks and counting statistics

## Source and method

Source is the user-supplied interview transcript, Pasted text(20261225-102901). Times below refer to its timestamps. The recurring patterns are interpretive summaries of the dialogue. They make no claim about the speakers' unconscious psychology. The order below is a dependency order for mathematical statements, with the interview timestamps retained for provenance.

## Claim ledger

| Pattern | Transcript | Mathematical form | Status |
|---|---|---|---|
| Different histories of one clock | 00:03:54–00:07:37 | Proper times τ₀, τ₁ enter internal evolution | Model parameters |
| Interference of histories | 00:09:18–00:11:47 | Balanced two-level clock gives squared visibility cos²((ω₁−ω₀)(τ₁−τ₀)/2) | Existing finite-state owner |
| Information lost by observation | 00:10:22–00:10:51 | Partial trace gives path purity (1 + V²)/2 | Existing owner and new consequence |
| Recurrence | 00:11:47–00:12:16 | A phase gap 2π can give unit visibility | Existing owner and new consequence |
| Selective coupling | 00:42:32–00:45:25 | Transverse traceless perturbations have zero contraction with an isotropic matrix | Existing linearized quadrupole owner |
| Reframing a three-part obstacle | 00:38:20–00:39:12; 00:46:30–00:47:53 | Coupling, source flux and background enter separate parts of a response model | Experimental interpretation |
| Analogy across scales | 00:44:24–00:45:57; 00:50:44–00:51:35 | A collective mechanical mode can serve as a discrete-energy probe | Model analogy, not a proof of feasibility |
| Discrete response | 00:45:25–00:46:30; 00:57:04–00:58:01 | Number-state factorial moment n(n−1) | Existing finite counting and oscillator owners |
| Coincidence with a reference | 00:58:22–01:00:07 | Correlation with an independently measured wave | Experimental design, not proved |
| Sampling a large source | 01:08:16–01:10:27 | Independent loss scales factorial moments by η and η² | Existing polynomial owner |
| Contamination and inference | 01:20:40–01:23:23 | Independent background adds second factorial cumulants | New algebraic bridge |
| Limits of a conclusion | 01:20:08–01:25:19 | A detector click or g² alone does not establish field quantization | Interpretation and open experimental question |

## Dependency order

1. Supply proper times and the balanced clock evolution. The existing owner constructs the finite state and its reduced matrix.
2. Compute coherence and purity in that owner. The new clock module derives the linear entropy–visibility identity and the equivalence of equal purity and equal squared coherence for this family.
3. Separately, use the existing finite counting polynomial. Normalize at z = 1. Its derivatives at 1 give factorial moments.
4. Compose with 1−η+ηz for independent loss. Multiply by a normalized background polynomial for independent superposition.
5. The product derivative laws give additivity of the second factorial cumulant. Loss multiplies the signal cumulant by η². A zero-cumulant background preserves its sign for η > 0.
6. Only after specifying a measurement model, calibration, background and statistical uncertainty can an observed statistic support a physical inference.

```mermaid
flowchart TD
  A[Clock evolution] --> B[Partial trace]
  B --> C[Purity and visibility]
  D[Count polynomial] --> E[Loss substitution]
  E --> F[Independent background product]
  F --> G[Factorial cumulant]
```

Arrows denote mathematical prerequisites in the chosen models. The two branches share an interpretive theme and have no proved physical implication between them.

The clock and counting branches have no asserted causal implication between them. The quadrupole owner supplies a separate model of coupling. No theorem here derives a graviton absorption rate or proves that a measured click came from a quantized gravitational field.

## Owner contracts

* `InfoGeometry.Quantum.QuantumProperTimeHamiltonian` uses `Fin 2 × Fin 2 → ℂ`, diagonal evolution, and a partial trace. The new module reuses its exact purity and coherence equations. It does not derive a metric.
* `InfoGeometry.Probability.CountingStatistics` uses `Polynomial ℝ`, derivative evaluation at 1, and affine substitution. The new module proves product and cumulant identities. Positivity of coefficients and physical efficiency bounds are needed for a probability interpretation.
* `InfoGeometry.Physics.LinearizedGravitonPhononQuadrupole` contains TT matrices and a zero monopole overlap result. Its physical interpretation assumes linearized gravity. Its cross-section scaling does not by itself establish experimental feasibility.

## Limitations

The supplied interview uses informal claims about source statistics and detector feasibility. A finite polynomial cannot represent arbitrary infinite count distributions. Loss invariance requires independent thinning, and normalized g² requires a nonzero mean. Background with a nonzero second factorial cumulant can change the sign of the observed cumulant. A semiclassical drive can produce discrete transitions in a quantum detector. A click alone therefore cannot discriminate all classical-field models.

## Research context

* Tobar and collaborators, “Detecting single gravitons with quantum sensing,” Nature Communications 15, 7229 (2024). DOI 10.1038/s41467-024-51420-8.
* Carney, Domcke and Rodd, “Graviton detection and the quantization of gravity,” Physical Review D 109, 044009 (2024). DOI 10.1103/PhysRevD.109.044009.
* Toccacelo and collaborators, “Quantum State Characterization of Gravitational Waves via Graviton Counting Statistics,” arXiv:2602.09125 (2026). The finite-polynomial bridge here does not formalize Gaussian tomography.
