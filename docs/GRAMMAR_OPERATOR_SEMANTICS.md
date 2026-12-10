# Grammar, attention and real operator semantics

What probability should a model assign to a selected word, sense or parse
event? The same finite distribution can be read as a measured vector, a
projection in a cyclic representation, or the trace of a reduced feature
operator. The theorem `GrammarOperatorBridge.event_agreement` identifies the
number returned by these measurements. Their states need not be equal.

## A sentence with two parses

The example in `LLM.FiniteParseForest` uses one nonterminal and two rules with probability
one half each. One rule emits a token and the other splits into two children.
The string of three identical tokens has the bracketings `((x x) x)` and
`(x (x x))`. Both use three emissions and two splits. Each tree has prior
weight $1/32$. Conditioning on these two alternatives with zero scores gives
$1/2$ per tree. Keeping the same two-dimensional feature space, assign either

* two orthogonal basis vectors, giving the mixed feature operator $I/2$, or
* the same first basis vector twice, giving the projection onto that vector.

The parse probabilities are identical in both models. Semantic ambiguity
depends on how the model maps parses to features.

## Theorem contract

All modules below live under `lean/InfoGeometry/`. The code uses real
coefficients and transpose. The finite Hilbert spaces carry Mathlib's actual
inner products. The examples use real relative signs.

| Module | Mathematical statement | Restrictions |
| --- | --- | --- |
| [LLM.FiniteParseForest](../lean/InfoGeometry/LLM/FiniteParseForest.lean) | Typed trees have nonnegative product weights. The depth recursion is nondecreasing and bounded by one. | Binary and terminal rules only. A selected forest has distinct parses, a common sentence and positive evidence. |
| [QuantumContext.GrammarAttention](../lean/InfoGeometry/QuantumContext/GrammarAttention.lean) | Exponential reweighting preserves zeros. A basis measurement of the square-root vector recovers the reweighted law. The equal-prior readout agrees with projective softmax. | Finite alternatives, real scores. The raw inner products need not be amplitudes. |
| [QuantumContext.CorpusGNS](../lean/InfoGeometry/QuantumContext/CorpusGNS.lean) | The kernel of the weighted column map is the GNS null ideal. Its complete image realizes the quotient. Left multiplication is cyclic and transpose is adjoint. | Nonnegative weights on the full real matrix algebra, possibly with zeros. The vacuum has unit norm only for total mass one. |
| [Quantum.ContextReduction](../lean/InfoGeometry/Quantum/ContextReduction.lean) | Partial trace has a Kraus sum, preserves trace and remains positive on reference blocks. Forgetting two labels successively agrees with forgetting the pair. | The ordinary trace convention, with no division by the number of contexts. |
| [LLM.SemanticDensity](../lean/InfoGeometry/LLM/SemanticDensity.lean) | A reduced event operator is positive. Nested event selections give a positive difference and reversed kernel inclusion. | The same nonnegative weights and columns at both levels. Unit columns identify trace with event mass. Positive trace is required for normalization. |
| [LLM.GrammarOperatorBridge](../lean/InfoGeometry/LLM/GrammarOperatorBridge.lean) | Scores condition a parse forest, ordered noun vectors contract a verb tensor, and three event readouts agree. | The score, lexical features and observable are supplied. The conclusion is an equality of scalar measurements. |
| [LLM.AmbiguousSentence](../lean/InfoGeometry/LLM/AmbiguousSentence.lean) | An explicit forest gives two equally likely parses and two possible reduced operators. | A finite example, with no empirical claim about an idiom or language. |

### The common law

Let $D$ be the chosen parse labels, $w_d$ the product of rule probabilities
and $s_d$ a score such as $\beta\langle k_d,q\rangle$. Positive total
evidence makes the partition function positive. Put

$$
p_d=\frac{w_d\exp(s_d)}{\sum_e w_e\exp(s_e)},\qquad
\psi_d=\sqrt{p_d}.
$$

The basis measurement on alternatives gives $|\langle e_d,\psi\rangle|^2=p_d$.
The basis vector $e_d$ and the original feature key $k_d$ have different
roles. With a zero query all raw overlaps vanish, while ordinary unmasked
softmax gives strictly positive weights. This counterexample is
`rawScore_sq_ne_attention_of_zero_query`.

For the corpus functional $\omega(A)=\sum_d p_d A_{dd}$, send $A$ to the
coordinates $\sqrt{p_d}A_{jd}$ indexed by $(d,j)$. Their Euclidean inner
product equals $\operatorname{tr}(\operatorname{diag}(p) A^\top B)$.
The zero-weight columns disappear. Every vector in the image is obtained
by acting on the class of the identity. The representation acts on all
matrix observables, including those that fail to commute.

For the event $E=\{d\mid o(d)=a\}$ let $P_E$ be the corresponding diagonal
projection and let $u_d$ be unit feature columns. The amplitude matrix has
columns $1_E(d)\sqrt{p_d}u_d$. Tracing its joint outer product over the parse
label gives

$$
\widetilde\rho_E=\sum_{d\in E}p_d u_d u_d^\top,\qquad
\operatorname{tr}(\widetilde\rho_E)=\|[P_E]\|^2
=\sum_{d\in E}p_d.
$$

A word's mass is relative to the chosen sample space. A posterior conditioned
on a single sentence measures ambiguity within that sentence. For corpus
frequencies supply a distribution over corpus occurrences. At zero mass the
unnormalized operator is meaningful and no conditional state is asserted.

### What the frequencies leave undetermined

The two joint amplitudes in `Quantum.ContextReduction` are

$$
F_+=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix},\qquad
F_-=\tfrac12\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$

Each cell has probability $1/4$ in both tables. Both joint outer products
are positive and idempotent with trace one. The first amplitude factors.
The second violates the cross-product identity for a product tensor, and
its marginal $F_-F_-^\top=I/2$ has purity $1/2$. Real signs already suffice
to demonstrate the missing information. The interference identity for
signed sums of kets concerns unnormalized intensities.

A classical mixture on one feature space needs no bipartite split.
Separability is a property relative to a specified tensor factorization.
The examples do not classify PPT entanglement, calculate von Neumann entropy,
or infer entanglement from idioms, irony or statistical dependence.
For hierarchical inclusion the relevant theorem is
$\widetilde\rho_T-\widetilde\rho_S=\widetilde\rho_{T\setminus S}$
when $S\subseteq T$. A generic quantum channel can move the support.
We have not identified the depth recursion with a sum over all depth-bounded
trees. Almost-sure termination needs additional hypotheses. The theorem
`splitOnly_mass` gives a normalized one-category grammar with zero emission
and unit split weight whose depth recursion stays at zero for every budget.
The ordered bilinear contraction is a finite coordinate
model, with no claim of a general categorical language functor.

## Provenance and checks

This formalizes the finite mathematical claims of the December 2026
grammar and operator semantics proposal. The language motivation includes
[Eisinger et al., Quantum Methods for Managing Ambiguity in Natural Language Processing](https://arxiv.org/abs/2504.00040).
The proofs depend on the checked-in Lean sources. In particular they use
`MatrixGNS.gnsLeftIdeal_diagonal_iff`, `MatrixGNS.gnsLeftIdeal_mul_left`,
`MatrixGNS.gns_expectation_reproduction` and
`ProjectiveExponentialAffineBridge.softmax`. The existing finite square
transition lift in `Algebra.StochasticGrammarCuntzKriegerBridge` and the
complex dyadic normalized trace in `QuantumContext.MatrixStagePartialTrace`
use different carriers or normalizations.

The existing `QuantumContext.MatrixGNSAudit` imports the application audit
and checks the GNS quotient, adjoint, cyclicity and event agreement. Both
`InfoGeometry` and `InfoGeometry.All` reach the application through this audit.
Run the maintained wrappers from an independent native checkout.

```sh
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.LLM.GrammarOperatorAudit
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.QuantumContext.MatrixGNSAudit
python3 tools/infra/run_locked_lean.py --wait-for-build-lock lean/InfoGeometry/LLM/GrammarOperatorAudit.lean
```

[GrammarOperatorAudit.lean](../lean/InfoGeometry/LLM/GrammarOperatorAudit.lean)
requires named theorems and nonempty coverage from each of the seven modules.
It inspects their constant tables and collects transitive foundational
dependencies. The permitted set is `propext`, `Classical.choice` and
`Quot.sound`. The audit is scoped to these modules and their dependencies
as reached from their declarations.
