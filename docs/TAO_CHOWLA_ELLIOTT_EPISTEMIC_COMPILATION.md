# Tao–Chowla–Elliott: epistemic compilation record

## Source and Alexandria digest

Source: Terence Tao, [*The logarithmically averaged Chowla and Elliott
conjectures for two-point correlations*](https://arxiv.org/abs/1509.05422),
version 4 (2016).

Alexandria's PDF pipeline ingested the paper from a local PDF copy with SHA-256
`467329ae414b669808555fddf131be3bc07025777ae3af8ccdea6e98db6722e9`. The
offline digest emitted one document, 7 sections, 64 chunks, 202 entities, and
94 DAG edges, with no cycle-pruning. The artifacts are in
`/tmp/alexandria_tao_1509_05422`; the pipeline marked them
`retrieval_context_only`. The live Alexandria ArangoDB was not queried because
Docker access was unavailable.

The paper's main result (Theorem 1.2) fixes positive natural numbers
`a₁,a₂`, integers `b₁,b₂` with `a₁b₂-a₂b₁ ≠ 0`, and any `ω(x)` with
`1 ≤ ω(x) ≤ x` and `ω(x) → ∞`. It proves

```text
Σ_{x/ω(x) < n ≤ x} λ(a₁n+b₁) λ(a₂n+b₂) / n = o(log ω(x)).
```

The key proof archetypes are:

1. **Multiplicative sign transport:** `λ(pn) = -λ(n)` at small primes.
2. **Logarithmic window stability:** the `1/n` weight permits controlled
   shifts while keeping the truncated interval essentially fixed.
3. **Entropy decrement:** Shannon inequalities select a scale where a
   Liouville block and its prime-divisibility random graph have small mutual
   information.
4. **Decorrelation and harmonic analysis:** concentration estimates reduce a
   graph sum to a bilinear expression controlled by short-interval
   multiplicative estimates and the Hardy–Littlewood circle method.

The entropy decrement is a scale-selection argument inside this proof. It is
not itself the Chowla conclusion, and a generic entropy inequality does not
imply the needed arithmetic cancellation.

The current Lean work constructs the reduced common-dilation block laws on
the actual logarithmic window and proves a finite dyadic entropy-rate step for
those laws. Its residue-entropy cost and the conditional-translation error
are explicit; a finite telescope and tail selector then give a fixed-`ε`
asymptotic information envelope with limit `ε² log 4 / 2`. The appended
split-law, conditional-error, and diagonal-scale declarations in
`TaoEntropyFinite.lean`, and the finite-state inverse-limit and observable
colimit declarations in `TaoChowlaColimits.lean`, are awaiting their
serialized Lean checks. Gate 4 axiom audits are also pending. These results
are stronger than a telescope with the per-scale inequality supplied as a
hypothesis, but they do not yet establish Tao's full entropy estimate (3.12):
the current model uses sign-valued common-dilation arrays rather than the
paper's complex-valued discretizations, and the fixed-`ε` envelope still has
positive residue cost. A diagonal `ε→0` result and the link from small
information to the required correlation estimate remain open, along with the
general affine reduction, graph concentration, and analytic decorrelation.

A repository-wide bounded search found Fannes/Audenaert terminology in other
lanes, but no reusable kernel theorem that supplies continuity of finite
Shannon entropy with the alphabet-size dependence needed here. A similarly
named penalty wrapper in `Omega/Zeta/XiGodelRegisterMutualInformationBound.lean`
assumes the averaged-defect inequality and monotonicity as fields; it is not a
constructive derivation of the missing estimate and is not used by this owner.
The fixed-alphabet continuity arguments are already used for the current
fixed-`ε` envelope; they provide no modulus uniform in block size. The next
entropy target is to diagonalize `ε→0` while retaining a selected block length
tending to infinity, then prove the graph-concentration and analytic steps
that turn that information estimate into the normalized correlation limit.

## Existing owners and native Lean translation

- [`BostConnesSystem.lean`](../lean/InfoGeometry/Arithmetic/BostConnesSystem.lean)
  defines `λ : ℕ → ℤ` and proves its square-one and complete multiplicativity
  laws (for nonzero inputs), along with prime sign flip.
- [`LiouvilleParity.lean`](../lean/InfoGeometry/Arithmetic/LiouvilleParity.lean)
  proves the parity consequences for `Ω(n)`.
- [`LiouvilleFiniteCorrelation.lean`](../lean/InfoGeometry/Arithmetic/LiouvilleFiniteCorrelation.lean)
  proves finite unweighted sign-correlation identities and bounds.
- [`TaoChowlaFiniteCorrelation.lean`](../lean/InfoGeometry/Arithmetic/TaoChowlaFiniteCorrelation.lean)
  adds a finite weighted sign-correlation bound and specializes it to
  `λ(n)λ(n+shift)`. This is a finite boundedness lemma; it proves no
  cancellation.
- [`TaoChowlaFiniteStage.lean`](../lean/InfoGeometry/Arithmetic/TaoChowlaFiniteStage.lean)
  defines the real-parameter finite window and affine correlation, proves the
  extended Liouville function is bounded by one, and proves the finite
  correlation is bounded by its harmonic weight sum, itself at most
  `1 + log x`. These are boundedness estimates, not cancellation. The integer
  Liouville extension assigns zero to nonpositive inputs. Its comparison
  with the paper's initial terms is not yet a Lean theorem. It now also proves
  that, when `1≤ω(x)≤x`, the window's harmonic mass lies between
  `log ω(x)-1` and `log ω(x)+1`, and that its ratio to `log ω(x)` tends to one
  whenever `ω(x)→∞` under those endpoint conditions.
- [`TaoEntropyFinite.lean`](../lean/InfoGeometry/Arithmetic/TaoEntropyFinite.lean)
  now proves constructive finite entropy facts, including independent-product
  additivity, the chain rule `H(X,Y)=H(X)+H(Y|X)`, nonnegativity of conditional
  entropy, and nonnegativity of mutual information for normalized joint laws,
  with `I(X;Y)=H(Y)-H(Y|X)`. Joint entropy subadditivity allows zero masses;
  its proof identifies the entropy gap with divergence to the product of
  marginals and proves the needed weak Gibbs inequality from `log t ≤ t - 1`.
  The file defines an auxiliary finite Boolean block
  `X_H(n)=(λ(n+1),…,λ(n+H))`, encodes signs as bits, and constructs its law
  under normalized logarithmic weights `1/(n H_N)` for `1≤n≤N`; its mass is
  proved normalized and its entropy is bounded by `H log 2`. This `[1,N]`
  model is not Tao's sampling window. More generally,
  it proves the alphabet-size bound `H(X) ≤ log |X|`. Finite decrement-budget
  selection shows that if the initial potential is at most `B` and its final
  value is nonnegative, one of `n` decrements is at most `ε` whenever
  `B < n ε`. It now also telescopes a per-step entropy-rate inequality into a
  total information budget and selects a scale once the accumulated translation
  error is bounded; this is conditional on Tao's actual scale estimate, which
  remains open. The file also defines an auxiliary `Y_H^all(n)` as the residue
  of `n` modulo the product of primes at most `H`, forms its joint logarithmic
  law with `X_H`, proves the law is normalized, bounds joint entropy by
  `H log 2 + log P_H`, and proves nonnegative mutual information. It also
  proves that the ambient residue `Y_H^all` determines every predicate
  `p ∣ n+j` for prime `p≤H`, matching the edge condition in Tao's random graph.
  Tao's medium-prime variable `Y_H^band` is a projection of that ambient residue
  and only records the prime band used in the paper. A pushforward identity
  rewrites every observable of `(X_H,Y_H)` as its exact logarithmically
  weighted sample average. A fixed-`ε` dyadic envelope for normalized mutual
  information is proved in the source but still awaits its locked Lean check;
  an `ε→0` diagonal, the general affine reduction, and arithmetic
  decorrelation remain open. For `H≤K`, explicit Boolean-coordinate
  restriction and primorial
  residue reduction maps take the `K`-state to the `H`-state; they recover the
  directly observed variables, compose across three cutoffs, and restrict to
  the identity at equal cutoffs. For the sign-encoded λ/λ reduced model,
  it also defines the actual window `x/ω(x)<n≤x`, normalized `1/n` weights,
  the two arrays `j ↦ (λ(a*n+j), λ(a*n+j))` for Tao's reduced model case
  `g₁=g₂=λ` with common dilation `a`, and Tao's medium-prime band
  `ε²H/2≤p≤ε²H`, denoted `Y_H^band`. Tao's actual `X_H` uses ε²-grid
  discretizations of complex-valued functions; the current sign arrays do not
  encode those rounded values. It proves normalization, support bounds, sign decoding,
  within-block shift-correlation expectation, and finite entropy/MI bounds
  for that finite law. This does not prove the reduction from the general
  distinct affine forms in Theorem 1.2, or any of the paper's analytic
  estimates.
  `TaoChowlaColimits.lean` places these arrays together with the auxiliary
  residue `Y_H^all` modulo all primes `p≤H` in a nested inverse system, reusing the repository's
  compatible-thread projective-limit owner. For `ε²≤1`, a proved projection
  sends this ambient residue to `Y_H^band`, and the reduced-model
  finite joint law is exactly the pushforward of the ambient law. The band
  itself varies with `H` and is not asserted to be a nested system.

  On the dual side, real-valued functions on each finite state form modules;
  pullback along restriction maps gives a sequential filtered diagram in
  `ModuleCat ℝ`. Its native Mathlib colimit is the algebraic space of finite
  cylinder observables, with the colimit injection relation and cocone descent
  proved in Lean. Compatible inverse-limit threads give a canonical evaluation
  map from this colimit to real-valued functions on the inverse-limit carrier;
  each finite-stage observable evaluates through its corresponding projection.
  This is not a probability-measure completion or the paper's analytic limit,
  and neither construction proves `o(log ω(x))`.

The finite windows form an explicit family indexed by real `x`; they are not
being identified with an algebraic colimit. The normalized analytic target is
recorded as open debt here, rather than as an unproved Lean proposition. Stage
inclusions or a direct-limit universal property alone would not prove it.

## Epistemic status

| Claim | Status | Scope |
|---|---|---|
| `λ(n)^2 = 1`, multiplicativity, prime sign flip | Existing kernel-checked owner theorems | Natural-number arithmetic; multiplicativity assumes nonzero inputs |
| Finite weighted sign-correlation absolute bound | `[kernel_verified]` | Finite support, nonnegative real weights, sign-valued functions |
| Affine logarithmic window and harmonic bound `≤ 1 + log x` | `[kernel_verified]` | Real `x`, finite natural support, integer affine intercepts |
| Auxiliary prime-residue variable and block law on `[1,N]` | `[kernel_verified]` | Residue modulo `∏_{p≤H, p prime}p`; not Tao's log-window law |
| Reduced-model finite law `(X_H,Y_H)` for `g₁=g₂=λ` with a common dilation, expectation/within-block shift-correlation identity, medium-band entropy and MI bounds | `[kernel_verified]` | Actual log window and medium-prime product modulus; no link to the general affine target and no smallness bound |
| Ambient reduced-model states form an inverse system; integer samples give compatible threads; the reduced-model joint law is a pushforward of ambient law | `[kernel_verified]` | Common-dilation λ model; medium-band projection requires `ε²≤1`; no probability-law limit |
| Medium-prime residue translation equivalence under `n ↦ n+h` | `[pending kernel check]` | Proves the conditioning labels are related by a finite permutation; does not prove logarithmic-window law invariance or conditional-entropy invariance |
| Finite-stage real observable modules, their `ModuleCat ℝ` filtered colimit, and evaluation on compatible inverse-limit threads | `[earlier declarations present; current owner check pending]` | The current owner adds canonical coherent extensions of finite states, surjectivity of every inverse-limit projection, injectivity of stage pullbacks and filtered-colimit injections, and a proof that the cylinder-colimit evaluation map is injective. These additions await kernel checking. This remains an algebraic cylinder-function result, with no probability-measure completion or convergence claim |
| Independent-product entropy additivity, finite Shannon chain rule, conditional-entropy and mutual-information identities/nonnegativity, general finite-law entropy subadditivity, conditional chain rule and conditional subadditivity via a conditional-product Gibbs comparison, exact common-dilation block entropy subadditivity, entropy bounds by log alphabet size, telescoping entropy-rate budget, and mutual-information scale selection | `[base verified; appended lemmas pending check]` | The new conditional subadditivity proof assumes a normalized finite triple law. Block subadditivity compares the prefix law and shifted tail law on the same logarithmic window; translation-to-the-same-block continuity is still required. Scale selection remains conditional on a supplied entropy-rate decrement inequality and error budget |
| Sign-block marginal law on the Tao logarithmic window and normalized entropy-rate bounds `0 ≤ H(X_H)/H ≤ log 4` | `[pending kernel check]` | Specializes the finite potential budget to the actual common-dilation λ/λ block marginal. It does not prove the per-scale entropy-decrement inequality |
| Normalized dyadic block entropy subadditivity with the shifted-tail term retained | `[pending kernel check]` | From exact finite block splitting, gives the entropy-rate at length `2H` bounded by the mean of the unshifted prefix rate and the translated-tail rate when `H` is divisible by the common dilation. It still needs translation control and does not yield Tao's mutual-information decrement |
| Fixed-block translated tail entropy converges to the unshifted block entropy | `[pending kernel check]` | Marginalizes the translated joint-law `ℓ¹` convergence and applies fixed-alphabet Shannon entropy continuity. It supplies translation control for each fixed block and shift, with no modulus uniform in growing block size |
| Fixed-shift conditional entropy of the block given the medium-prime residue converges to its unshifted value | `[pending kernel check]` | Combines fixed-block entropy continuity and mutual-information continuity through the exact finite identity `I(X;Y)=H(X)-H(X\mid Y)`. It is still pointwise in block length and shift |
| Fixed aligned block dyadic entropy-rate excess has vanishing positive part | `[pending kernel check]` | Combines normalized dyadic subadditivity with fixed-shift tail entropy convergence. The block length and aligned shift are fixed; this gives no uniform control on a scale growing with `x` and no mutual-information decrement |
| Medium-prime residue entropy budget `H(Y_H) ≤ H log 4` | `[pending kernel check]` | Bounds the medium-prime product by the full primorial up to its endpoint and uses Mathlib's primorial `≤ 4^n` theorem. This supplies the linear residue-entropy budget in the finite conditional decrement step |
| Finite conditional block splitting and the first-coordinate mutual-information identity | `[pending kernel check]` | Gives the exact finite entropy inequality before translation errors. The scale-dependent entropy estimate still needs a translated conditional-entropy comparison for the actual joint law |
| One-split conditional entropy-decrement inequality | `[pending kernel check]` | For a normalized finite triple law, bounds concatenated-block entropy by conditioning entropy, prefix entropy minus its mutual information, and the explicit tail conditional entropy. The Tao-scale estimate still needs to compare that tail term to the prefix uniformly across the selected scales |
| Actual aligned Tao-window split law | `[pending kernel check]` | Instantiates the one-split inequality on the logarithmically weighted common-dilation sign-pair law, uses `H = a*q` to re-encode prefix plus translated tail as the length-`2H` block, and rewrites it with an explicit absolute mismatch between prefix and tail conditional entropies. The fixed-scale mismatch tends to zero; uniformity in growing scales remains open |
| Fixed-scale tail versus prefix conditional entropy in the actual split law | `[pending kernel check]` | Contracts the three-variable weighted law by finite sums, then transports the translated residue label by Tao's cyclic residue equivalence. This reduces the fixed-`H,q` limit to the existing joint-law continuity theorem; it gives no uniform modulus for growing `H` or `q` |
| Diagonal aligned scales with vanishing cumulative conditional translation error | `[pending kernel check]` | A constructive `Nat.findGreatest` schedule grows while remaining below `⌊log ω(x)⌋`; it makes the sum of fixed-scale translation errors over all preceding scales tend to zero. This supplies diagonal control for a finite telescoping range but does not provide the per-scale mutual-information decrement or the correlation estimate |
| Conditional entropy invariance under a finite bijective recoding of the conditioning coordinate | `[pending kernel check]` | Pure finite reindexing lemma; does not provide approximate translation invariance of the sampled joint law |
| Logarithmic-window mass divided by `log ω(x)` tends to one | `[Lean compiled; axiom audit pending]` | `1≤ω(x)≤x` eventually and `ω(x)→∞`; normalization only |
| Reindexing identity for a translated finite logarithmic interval | `[Lean compiled; axiom audit pending]` | Exact change of variable; does not yet bound endpoint or denominator errors |
| Total harmonic mass is unchanged by translating both interval endpoints and the sample indices | `[Lean compiled; axiom audit pending]` | Exact reindexing identity; does not imply approximate invariance on the fixed Tao window |
| Disjoint finite-interval decomposition at an interior cutoff | `[Lean compiled; axiom audit pending]` | Algebraic split into lower strip, common overlap, and upper strip; no bound assembled yet |
| Fixed-window translation bound for all observables bounded by one | `[Lean compiled; axiom audit pending]` | The three contributions (overlap drift and two endpoint strips) give total error `≤ 3h/m` under overlap hypotheses |
| Normalized fixed-window logarithmic-average shift bound | `[Lean compiled; axiom audit pending]` | Gives error `≤ 3h/(m·harmonicMass)` for every bounded scalar observable; by choosing the sign observable it also controls the joint-law `ℓ¹` distance without an alphabet-size factor |
| Floor-window specialization of the normalized shift bound | `[Lean compiled; axiom audit pending]` | Applies the estimate to `x/ω(x)<n≤x` under an explicit floor-gap condition for the shift; it does not yet bound the change in the joint-state law |
| Fixed-shift floor-gap eventuality | `[Lean compiled; axiom audit pending]` | From `ω(x)→∞` and `ω(x)≤x` eventually, each fixed natural shift eventually fits within the window; does not establish uniformity for a scale `h=h(x)` growing with `x` |
| Eventual bounded-observable shift estimate on Tao's window | `[Lean compiled; axiom audit pending]` | For each fixed positive `h` and one fixed observable, gives error `≤ 3h/(m·harmonicMass)` eventually; no threshold uniform in a growing `h` is supplied |
| Uniform eventual scalar shift estimate, universally quantified over fitting shifts and every observable bounded by one | `[Lean compiled; axiom audit pending]` | The threshold depends only on endpoint assumptions; each shift must satisfy the explicit floor-fit conditions |
| Harmonic window mass diverges and fixed bounded-observable averages become translation invariant | `[Lean compiled; axiom audit pending]` | Uses the normalizer estimate and `ω(x)→∞`; proves scalar shift-error tends to zero for each fixed `h` and `f`, not continuity of joint entropy or a uniform estimate over all observables |
| Shifted reduced-model joint laws converge atomwise to their unshifted laws | `[pending kernel check]` | Applies scalar shift invariance to each fixed finite-state indicator; does not yet prove uniform total-variation convergence or entropy continuity |
| Shifted reduced-model joint laws converge in finite-state `ℓ¹` distance | `[pending kernel check]` | The atomwise proof is for each fixed alphabet; the sign-duality bound covers fitting growing shifts when `shift(x)/harmonicMass(x)→0`, still for a fixed block size |
| Quantitative `ℓ¹`/total-variation bound for the shifted reduced joint law | `[pending kernel check]` | Sign duality converts the uniform scalar estimate into `≤ 3h/(m·harmonicMass)` independent of alphabet size, for every shift satisfying the endpoint fit conditions |
| Growing-shift total-variation convergence for a fixed block | `[pending kernel check]` | Conditional on fit and `h(x)/harmonicMass(x)→0`; this does not establish Tao's scale-dependent block entropy estimate |
| Growing-shift mutual-information stability for a fixed block | `[pending kernel check]` | Follows from total-variation convergence when the shift fits and is `o` of harmonic mass; no modulus uniform in the block size is proved |
| Shannon entropy as a finite sum of `Real.negMulLog`, and continuity on the finite real mass-function space | `[pending kernel check]` | Uses Mathlib's continuous extension at zero; a continuity theorem alone does not establish convergence of shifted entropies without applying it to the paired laws |
| Entropy difference of the shifted and unshifted reduced joint laws tends to zero for each fixed block and shift | `[pending kernel check]` | Combines fixed-alphabet `ℓ¹` convergence with uniform continuity on the probability interval; it has no bound uniform in block size or growing shift |
| Entropy difference for a fitting growing shift and fixed block | `[pending kernel check]` | Conditional on `shift(x)/harmonicMass(x)→0`; no modulus uniform in the block size is proved |
| Marginalization contracts finite `ℓ¹` distance in either coordinate; joint `ℓ¹` convergence implies marginal `ℓ¹` convergence | `[pending kernel check]` | Finite sums and the triangle inequality; fixed finite alphabets only |
| Mutual information of shifted and unshifted reduced joint laws has difference tending to zero for each fixed block and shift | `[pending kernel check]` | Uses joint and marginal entropy continuity; no rate uniform in block size or growing shifts is supplied |
| Pointwise reciprocal-weight error on the overlap of a window and its translate | `[Lean compiled; axiom audit pending]` | Controls the denominator change by `h/m` times the original weight; endpoint contributions remain open |
| Lower and shifted upper endpoint-strip harmonic bounds | `[Lean compiled; axiom audit pending]` | Each strip contributes at most `h/m` when `m>0` and the intervals overlap; not yet assembled into a total-variation estimate |
| Normalized correlation convergence `correlation / log ω(x) → 0` | `[bucket_3_open_debt]` | General distinct affine forms, nonzero determinant, `ω` eventually between 1 and x and tending to infinity |
| Fixed-`ε` dyadic mutual-information envelope in the reduced common-dilation model | `[pending kernel check]` | Finite entropy decrement and cumulative conditional-error telescope are proved in source; the residue cost remains `ε² log 4 / 2` |
| Tao Theorem 1.2 and full entropy-decrement argument | `[bucket_3_open_debt]` | Still needs an `ε→0` diagonal with selected block length tending to infinity, reduction from distinct affine forms, graph concentration, circle-method restriction estimate, and assembly |

The normalized asymptotic target is recorded here as open debt, not as a Lean
theorem. The finite bounds above do not establish it. Tao's asymptotic theorem
remains open in this Lean development until its proof is supplied and
independently audited.
