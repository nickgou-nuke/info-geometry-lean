# Rectangular quantum attention and transport

## Contract

The source is the 10 December 2026 discussion of quantum correlations, entropic routing and grammar. The reference checkout is `e2aa23c786c63c8992e8936346ed5f7782e4e164`. Its toolchain is Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

* For finite nonempty index types and strictly positive equal-mass targets, realize the logarithmic recurrence at temperature ε > 0 as the rectangular updates in `Physics.AmariSinkhornAlternatingProjections`. Apply `Physics.SinkhornPositiveConvergence` for the KL projection. The existing `Routing.FiniteLogSinkhornConvergence` treats unit square marginals. Target a quantitative contraction of scaling vectors modulo scalar multiples.
* For real rectangular Kraus matrices, prove the ordered congruence and trace pairing laws. Identify both marginals of scaled matrix-unit families. For complex qutrits, test the full matrix algebra to separate Werner–Holevo from every finite unitary mixture. Track the independent classical obstruction on the diagonal.
* Compare partial sums over subsets of equal cardinality with Mathlib's doubly stochastic matrix action. Compare the zero-temperature objective with the maximum entropy point on the optimal face.
* Use trace-normalized factors to test a finite differentiable implementation. Distinguish model choices about scores, masks, parsing and value states from theorems.

## Reading order

| Lean module below `lean/InfoGeometry/` | Statement to inspect |
| --- | --- |
| `Quantum/KrausSinkhorn` | `trace_pairing`, `push_reweight`, `pull_reweight`, `row_update_iff`, `col_update_iff` |
| `Routing/RectangularLogSinkhorn` | `mass_eq`, `conditional_laws`, `traceLaw_spec`, `iteratePlan_eq`, `converges_to_KL_projection` |
| `Routing/SinkhornContraction` | `radius_step_le`, `sweep_geometric`, `relativeLog_geometric_limit` |
| `Routing/QuantumSinkhornRates` | `kraus_log_sweep`, `right_factors_eq_sweeps`, `right_geometric` |
| `Optimization/ZeroTemperature` | `regularizer_le_of_optimal`, `selection_of_mapClusterPt`, `tendsto_of_unique` |
| `Routing/TransportSelection` | `transportPolytope_nonempty_iff`, `matrixKL_gibbs`, `existsUnique_entropy_optimum`, `sinkhorn_then_zero_temperature` |
| `Optimization/Majorization` | `majorized_iff_exists_doublyStochastic` for signed real vectors on any finite type |
| `Quantum/SchurHornForward` | `modSquared_mem_doublyStochastic`, `diag_congruence`, `diagonal_majorized` |
| `Quantum/WernerHolevo` | `channel_eq_kraus`, `not_mixed_unitary`, `shadow_doubly_stochastic`, `shadow_not_unistochastic` |
| `Quantum/WernerHolevoCP` | `amplified_channel_positive` using the repository's existing finite amplification theorem |
| `LLM/ParseMarginals` | `noncrossing`, `marginal_mem`, `crossing_bound`, `first_row_gt_one` |

## From positive masses to attention

A query or key factor supplies a positive operator $Q_i=L_i L_i^*$ or $K_j=R_jR_j^*$. Traces are unnormalized weights. Normalizing the two families separately yields probability marginals $a_i=\operatorname{tr}(Q_i)/\sum_k\operatorname{tr}(Q_k)$ and $b_j=\operatorname{tr}(K_j)/\sum_k\operatorname{tr}(K_k)$. This is a modeling choice when the input comes from a finite GNS construction. It requires a finite trace representation and positive token mass.

For positive overlap, set $S_{ij}=\log\|L_i^*R_j\|_F^2$ and $G_{ij}=\exp(S_{ij}/\varepsilon)$. For fixed marginals, separately normalizing the states adds row and column constants to the scores. This changes the objective by a constant on feasible plans. The layer retains the original log traces in its scores.

The transport variables are joint masses. For $P_{ij}=\exp((S_{ij}+f_i+g_j)/\varepsilon)$ one sweep is

$$
f_i'=\varepsilon\bigg(\log a_i-\log\sum_j e^{(S_{ij}+g_j)/\varepsilon}\bigg),\qquad
g_j'=\varepsilon\bigg(\log b_j-\log\sum_i e^{(S_{ij}+f'_i)/\varepsilon}\bigg).
$$

Exponentiation gives $u'=a/(Gv)$ and $v'=b/(G^Tu')$ pointwise. Dropping both log targets gives incompatible total masses whenever the two cardinalities differ. Even for square probability weights $1/n$, the corresponding Birkhoff matrix is $nP$.

The last update fixes columns. Rows can still have a residual. For unit-trace values $V_j$, a conditional state is $\sum_j P_{ij}V_j/\sum_jP_{ij}$. The denominator becomes $a_i$ at the solution. The unconditioned state has trace equal to the row mass. The implementation computes conditionals in log coordinates to avoid dividing by an underflowed row.

## Which convergence statements are at issue

* The positive diagonal orbit preserves all four-entry cross ratios. Its log coordinates are affine. Marginal constraints are affine in mass coordinates. Each half-step minimizes generalized KL in the same orientation over one constraint family. The repository supplies the three-point identity, uniqueness and convergence. The polytope also includes boundary points where log coordinates are unavailable.
* For positive vectors use $d(x,y)=\log\max_{j,k} x_j y_k/(y_j x_k)$. Write $c(G)=\min_{i,l,j,k}G_{ij}G_{lk}/(G_{lj}G_{ik})$. Subtracting $c(G)$ times the swapped product leaves nonnegative coefficients. Summing the cross-ratio inequalities bounds the next radius by $(r+c)/(1+cr)$ for $r=\exp d(x,y)$. The full sweep bound uses $q=[(1+c(G))(1+c(G^T))]^{-1}<1$. It is generally nonsharp and can approach one at low temperature. It controls a projective distance. Adding a constant to one potential and subtracting it from the other leaves the plan unchanged.
* On the feasible set, $\varepsilon D(P\Vert G)=\varepsilon(\sum G-\sum a)-\langle S,P\rangle-\varepsilon H(P)$ with $H(P)=-\sum P\log P$, including the continuous zero convention. For exact regularized optimizers, comparison with any optimal unregularized plan forces at least its entropy. Compactness gives cluster points and continuity gives score optimality. Strict concavity selects a single point of the maximizing face. The iteration limit is taken before cooling. This argument gives no schedule for cooling during a finite run.
* For a square assignment with unit marginals, a unique linear optimum is an extreme point and hence a permutation. With tied permutations their mixture has higher entropy than either permutation. In rectangular transport an extreme point need not be a bijection. The general selection argument does not count parse trees.

## Operator scaling and two distinct obstructions

For $T(X)=\sum_r A_rXA_r^*$ the reweighted matrices are $LA_r B$. The forward action is $L T(BXB^*) L^*$ and the dual action is $B^* T^*(L^*YL) B$. If $T^*(I_m)=I_n$ and $T(I_n)=cI_m$, the trace pairing forces $c=n/m$. Only the square case is literally unital and trace preserving.

The real matrix-unit family $A_{ij}=\sqrt{G_{ij}}E_{ij}$ sends every input to $\operatorname{diag}(G\,\operatorname{diag}X)$. Diagonal square-root congruences induce the two classical quotients above. A generic Kraus map need not preserve the diagonal algebra. For noncommuting positive definite Gram matrix $M$ and target $A$, the product $M^{-1}A$ need not even be Hermitian. The equation to solve is $LML^*=A$. For $M=CC^*$ and $A=DD^*$ one may take $L=DC^{-1}$ via triangular solves. This certifies the updated side only.

For example, the three matrix units $E_{11},E_{12},E_{22}$ give a square rank-nondecreasing map on positive semidefinite matrices. A positive definite input has positive definite output and any nonzero positive input has nonzero output. For any invertible two-sided scaling, its Kraus matrices still have the form $u_1v_1^*,u_1v_2^*,u_2v_2^*$ with each pair of vectors independent. Unitality would require
$$(\|v_1\|^2+\|v_2\|^2)u_1u_1^*+\|v_2\|^2u_2u_2^*=I.$$
The two weighted columns must therefore be orthonormal. Trace preservation likewise requires $\|u_1\|^2\|v_1\|^2=1$. This contradicts $\|u_1\|^2(\|v_1\|^2+\|v_2\|^2)=1$. Shrinking the off-diagonal matrix unit to arbitrarily small amplitude by diagonal scaling gives approximate balance. This example is a mathematical scope check outside the Lean declarations.

On complex qutrits, $W(X)=(\operatorname{tr}(X)I-X^T)/2$. Its three Kraus operators are $(E_{ij}-E_{ji})/\sqrt2$ for $i<j$. A purported unitary mixture would have zero weighted mean of $|U_{ij}+U_{ji}|^2$ for every pair. Every positive-weight unitary would be skew under ordinary transpose, impossible in odd dimension. Independently the diagonal shadow is zero on the diagonal and one half elsewhere. Two rows overlap in exactly one nonzero coordinate, excluding a single unitary realization. The shadow is the equal mixture of the two directed three-cycles. Their permutation conjugations do not implement $W$ on coherences.

## Syntax and geometry

For an ordered binary parse with one token per leaf, half-open spans are nested or disjoint. A probability distribution on an allowed finite forest gives a convex combination of chart incidence vectors. For crossing spans, the sum of the two marginals is at most one. The first leaf and root both occur with probability one and share the same left boundary when there are at least two tokens. A single row-stochastic chart is therefore already impossible in this convention. A stack of positive rectangular kernels needs additional support and consistency conditions to encode trees.

This finite chart does not implement a PCFG inside–outside algorithm or the characterization of synchronous ITG reorderings. The Kim–McCann metric requires a smooth cost on a product and a nondegenerate mixed Hessian. A finite score grid alone supplies neither. Identifying an induced divergence geometry needs further structure. No para-Kähler, MERA or general noncommutative convergence assertion is inferred from the finite KL theorem.

## References and integration boundaries

* [Mathlib at the pinned Birkhoff revision](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Convex/Birkhoff.lean) supplies the convex decomposition and extreme points. The subset-sum formulation compares the sums of the largest k entries without choosing a sorting permutation.
* [Garg, Gurvits, Oliveira and Wigderson](https://arxiv.org/abs/1511.03730) and [Franks](https://arxiv.org/abs/1801.01412) discuss approximate operator scaling and prescribed marginals.
* [Girard et al.](https://arxiv.org/abs/2003.14405) discuss mixed-unitary rank and the Werner–Holevo families. [Wong and Yang](https://arxiv.org/abs/1906.00030) describe the differential geometry of transport costs.
* Potential destinations include Mathlib for majorization, a quantum information library for finite channels, and a formal language library for parse charts. These are local developments in InfoGeometry.
