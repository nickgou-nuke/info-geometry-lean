# Formalization contract: “The Riemann Hypothesis for humans”

## Provenance and scope

- Source: Olga Holtz, arXiv:2612.03144v1, *The Riemann Hypothesis for humans*.
- Source LaTeX: `artifacts/alexandria/math_papers/source_work/2612.03144v1/src/RH_humans.tex`.
- Source archive SHA-256: `7a79f9b3e6276353f99affc687644e40e3b163dbbfe3818305e62bd1fa2fa091`.
- Alexandria extraction: `artifacts/alexandria/math_papers/2612_03144v1/`; 1 document, 9 sections, 56 chunks, 314 entities. The graph is retrieval context, not proof authority.
- Intake class: theorem-bearing with explicit open arithmetic debt.
- Risk: R4 (analytic number theory and conditional RH implication).

## Mathematical contract

Set `Q = 18480`. For a prime `d` with `d ≡ 9239 (mod Q)`, the paper uses the quadratic character `χ_d` and

```text
R_d(y) = Σ_{a ≤ y, a ≡ 1 [Q]} Λ(a) (1 - χ_d(a)) (1/a - 1/y)
         - log(y)/φ(Q) - c_d.
```

The fourth-power criterion assumes, for every `ε > 0` and every admissible `d`, a constant `C(d, ε)` such that

```text
∀ T ≥ 2,  Σ_{1 ≤ j ≤ T} 4 j^3 R_d(j^4) ≤ C(d, ε) T^(2+ε).
```

The paper proves that this criterion implies RH, using a fourth-power Mellin quadrature continuation, a quadratic-large-sieve twist choice, and Landau's theorem for a nonnegative transform. Its final finite-place estimate (A) would imply the criterion after the stated height and error estimates, but the paper explicitly leaves the arithmetic estimate (A) unproved. No unconditional RH claim is an acceptable target of this intake.

## Existing owner alignment

The current worktree's `InfoGeometry.Arithmetic.PrimeErrorNonvanishing.PrimeError` defines `lambdaClass`, `lambdaSum`, and `primeError` over `ℝ`; `primeError_eq_sum` gives an exact finite truncation with the same weighted kernel. At modulus `Q`, the kernel agrees algebraically with the paper's summand. The centering in the Lean owner is `Re (logDerivMean d Q 1)`. It has not yet been proved equal to the paper's PNT-defined `c_d`, nor has the owner remainder's limit at infinity been identified with the paper's normalization.

During this task, the worktree owner gained a fourth-power specialization named `primeError_fourth_sample_eq_weighted_kernel` (currently around lines 475–510), and a separate candidate file for the same statement also appeared. Both owner files are untracked in this checkout; the focused build currently fails inside the imported `PrimeError.lean`, including at the call to `primeError_eq_sum` because the Lean expression `(j ^ 4 : ℝ)` is inferred where the owner expects `(j : ℝ) ^ 4`. Do not add a duplicate theorem or treat either untracked copy as a compiled API until the owner is reconciled and kernel-checked.

`OneSidedCriterionBridge.entireL_ne_zero_of_primeError_le` and `grh_and_rh_of_primeError_rpow` consume eventual **pointwise** bounds on `primeError`. They do not consume the paper's signed cumulative fourth-power bound. No theorem may infer the pointwise premise from that signed average without a new proof.

Related inspected owners include `PrimeErrorNonvanishing/PolarLandau.lean`, `ZeroFreeTwist.lean`, `MertensMellinRiemannHypothesis.lean`, `FiniteSmoothedMangoldtMellin.lean`, and `ActualRiemannZetaVonMangoldtBridge.lean`. Their analytic results are reusable only with their stated carriers and hypotheses; none of the inspected theorem statements is the fourth-power criterion.

## Theorem-status buckets

- **Already available, conditional:** pointwise prime-error hypotheses imply right-half-plane nonvanishing and RH/GRH conclusions through the existing bridge.
- **Small finite theorem candidate:** expand the repository's `primeError` at `y = j^4` into the literal finite weighted sum, retaining the existing normalization constant. This identifies the finite kernel, not the paper's `c_d`.
- **Open formalization debt:** identify the centering constant with the paper's PNT constant; formalize the fourth-power sampling continuation and the twist/Landau argument; connect the finite-place signed estimate (A) to the sampled criterion using the actual height construction.
- **Explicitly unsupported:** unconditional RH, the validity of (A), and any inference from the signed fourth-power average directly to the existing pointwise prime-error hypothesis.

## Intended implementation boundary

The finite `j^4` expansion is present in the current worktree but has not compiled. Reconcile and check that owner theorem before any public integration; do not retain parallel copies. Any subsequent analytic module must state the paper's average criterion as a hypothesis and prove the conditional implication from genuine analytic lemmas; it must not package the desired conclusion as a field or assume the paper's proof as a structure property.

The first candidate is not an RH theorem and should not be imported by the public umbrella until its exact statement and dependencies are reviewed. Validation must use the repository's pinned Lean/Mathlib and locked wrappers after the shared build queue is clear.
