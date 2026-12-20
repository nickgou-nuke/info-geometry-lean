# Balanced attention and quantum transport

The proposed entry point is `InfoGeometry.LLM.TransportAlignment`. It combines the six balanced-attention modules in the supplied December 10 review with the rectangular transport work on revision `e2aa23c786c63c8992e8936346ed5f7782e4e164`. The repository toolchain is Lean 4.34.1 and Mathlib is pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The review bundle's validation record separates kernel results and pending scripts.

## Which grammar restrictions can a binary mask express?

Let $A$ be a set of allowed permutations. Give the mask precisely the edges that occur somewhere in $A$. Call the resulting relation $E_A$. Any mask accepting every member of $A$ contains $E_A$. Therefore a mask accepts exactly $A$ if and only if

$$
\forall\sigma\in S_n,\quad
\left[\forall i,\ \exists\tau\in A,\ \tau(i)=\sigma(i)\right]\ \Longrightarrow\ \sigma\in A.
$$

The witness $\tau$ can depend on the row. This quantifier order is what allows forbidden recombinations. The argument works for any set of candidate readouts. In Lean it is `EdgeMask.exists_exact_iff`.

For a bistochastic matrix supported inside a fixed edge set $E$, take a Birkhoff decomposition. A positive coefficient on a permutation using a forbidden edge would give a strictly positive entry at that edge. Thus after omitting zero weights, only matchings contained in $E$ remain. Conversely their convex combinations respect the zeros. This proves the masked-hull identity mathematically. `MaskedBirkhoff.lean` proposes the Lean derivation, using the hard criterion and the equivalence between membership of a permutation matrix and membership of its permutation in the allowed set. This is a feasible-set statement. It gives no convergence guarantee for a particular sparse scaling algorithm.

On three positions the translations $i\mapsto i+k$ cover all edges. Every mixture is circulant, with $P_{ij}=w_{j-i}$ for a probability vector $w$ and indices modulo three. In particular the diagonal is constant. Yet

$$
T=\frac1{12}\begin{pmatrix}1&10&1\\10&1&1\\1&1&10\end{pmatrix}
$$

is positive and bistochastic with a nonconstant diagonal. A single edge mask allowing all the translations cannot rule it out.

## Two optimizers for the same costs

For each $\varepsilon>0$ use $C=-\varepsilon\log T$ entrywise. The Gibbs kernel is $T$. The unrestricted optimum is $T$ and one ordinary row-column sweep already preserves it. Each shift selects one large entry and two small entries, so the cost is constant on the cyclic hull. Its unique entropic optimum is $U=J/3$. At any fixed positive temperature the two exact objective gaps satisfy

$$
F_\varepsilon(P)-F_\varepsilon(T)=\varepsilon D(P\Vert T)\quad(P\in\mathcal B_3),
$$

$$
F_\varepsilon(P)-F_\varepsilon(U)=\varepsilon D(P\Vert U)\quad(P\text{ in the cyclic hull}).
$$

The extra cost of enforcing the grammar is $\varepsilon D(U\Vert T)=\varepsilon\log(32/5)$. These formulas vary the cost with temperature. They are separate from the fixed-cost annealing result.

More generally, if distinct allowed permutations have pairwise disjoint supports, every mixture coefficient $w_s$ occurs in exactly $n$ entries. For unit row and column marginals its entry entropy is $nH(w)$. For costs $c_s=\sum_i C_{i,s(i)}$ the unique optimum on this hull has

$$
w_s=\frac{\exp[-c_s/(n\varepsilon)]}{\sum_t\exp[-c_t/(n\varepsilon)]}.
$$

The executable `disjoint_optimum` evaluates this formula with a minimum-cost shift. It rejects overlapping distinct permutations. Duplicated derivations with identical readouts represent the same matrix vertex and are deduplicated. Entropy of a distribution over derivations can depend on this multiplicity. The two objectives must be distinguished.

## From a joint posterior to two readouts

Let a derivation $d$ carry an ordered binary tree $F_d$ and a permutation $r_d$. A posterior $w$ gives chart marginals $x=\sum_d w_d\,\mathbf1_{\mathrm{spans}(F_d)}$ and an alignment $P=\sum_d w_d\Pi_{r_d}$. If every derivation containing span $p$ also sends $i$ to $j$, then $x_p\le P_{ij}$. The proof sums the pointwise indicator inequality. One derivation realizing the span and a second missing the edge yield individually admissible point marginals that violate this bound when combined. `JointParseAlignment.lean` supplies that conditional obstruction. A particular grammar must supply its readouts and the implication. This makes no automatic identification of a monolingual CFG with a permutation family.

## Matching the two transport conventions

| Quantity | Rectangular routing | Balanced attention |
| --- | --- | --- |
| Objective | maximize $\langle S,P\rangle+\varepsilon H(P)$ | minimize $F_\varepsilon$ with $C=-S$ |
| Log kernel | $S/\varepsilon$ | $-C/\varepsilon$ |
| Index of first completed sweep | 1 | 0 |
| Conditional denominator | $a_i$ for keys given a query | $b_j$ for queries given a key |

The two row- and column-conditioned expectations obey

$$
\sum_i a_i f_i\sum_j\frac{P_{ij}}{a_i}g_j
=\sum_{ij}P_{ij}f_i g_j
=\sum_j b_j g_j\sum_i\frac{P_{ij}}{b_j}f_i.
$$

Both marginals must be positive for this unconditional use of division. Feasible couplings can still have zeros. `AttentionTransportBridge` connects the two sequences and the two-stage limit. The minimization proof in `EntropySelection` now uses the maximization theorem in `Optimization.ZeroTemperature` by reversing signs.

## What measurement preserves

For real rectangular Kraus matrices $A_r$, the measured table has entries $T_{ij}=\sum_r (A_r)_{ij}^2$. Its row sums and column sums are precisely the diagonals of the forward and adjoint identity images. This constrains only their diagonals. Every nonnegative feasible table has a matrix-unit realization $A_{ij}=\sqrt{T_{ij}}E_{ij}$ with both identity images diagonal. Combining this realization with majorization gives the proposed `majorized_iff_exists_kraus_diagonal` for square real systems.

For $U=\tfrac15\begin{pmatrix}3&-4\\4&3\end{pmatrix}$ the measured channel on any diagonal input equals the measured identity/swap mixture of weights $9/25$ and $16/25$. On the first basis state, $U X U^T$ has off-diagonal entry $12/25$, whereas every weighted sum of the two permutation conjugations has zero there. This is a two-coordinate obstruction to recovering coherences from a classical decomposition. The qutrit Werner–Holevo problem excludes arbitrary finite unitary mixtures and requires a separate proof.

## Integration choices

The six modules from the supplied archive retain their names. The optional changes to the two repository-wide imports and two existing physics files were left out. Import the focused entry point to use the combined statements. The earlier Hilbert-rate, Schur–Horn and qutrit files also ship as individual module targets. None of these changes modifies the pins.
