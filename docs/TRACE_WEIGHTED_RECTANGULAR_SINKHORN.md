# Trace-weighted rectangular Sinkhorn attention

## A two-query example

Two orthogonal query directions look up three keys. The third key is their
sum, so it has twice the trace of either individual key.

```python
import torch
from tools.python.density_sinkhorn import DensitySinkhorn

q = torch.eye(2, dtype=torch.float64).unsqueeze(-1)
k = q.new_tensor([[1., 0.], [0., 1.], [1., 1.]]).unsqueeze(-1)
out = DensitySinkhorn(epsilon=0.7, tol=1e-11)(q, k)
print(out.a, out.b, out.plan, out.weights, out.states)
```

The marginal vectors are (1/2, 1/2) and (1/4, 1/4, 1/2). The zeros in the
first two columns are exact consequences of orthogonality. The plan, its
conditional weights and the first conditional state are

$$
P=\begin{pmatrix}1/4&0&1/4\\0&1/4&1/4\end{pmatrix},\qquad
W=\begin{pmatrix}1/2&0&1/2\\0&1/2&1/2\end{pmatrix},\qquad
\rho_1=\begin{pmatrix}3/4&1/4\\1/4&1/4\end{pmatrix}.
$$

## Input, kernel and iteration

The input factors have shapes `(..., m, d, rq)` and `(..., n, d, rk)`.
The ranks and token counts can differ. The batch dimensions, device, dtype and
ambient space agree. Real factors use float32 or float64. Complex factors use
complex64 or complex128. A nonzero rectangular factor need not be triangular.

Write $Q_i=L_iL_i^*$ and $R_j=M_jM_j^*$. The marginals are a modeling choice
based on independently normalized traces,

$$
a_i=\frac{\operatorname{Tr}Q_i}{\sum_h\operatorname{Tr}Q_h},
\qquad b_j=\frac{\operatorname{Tr}R_j}{\sum_k\operatorname{Tr}R_k}.
$$

The Gibbs kernel for scores $S_{ij}=\log\operatorname{Tr}(Q_iR_j)$ is
$K_{ij}=\|L_i^*M_j\|_F^{2/\varepsilon}$ for $\varepsilon>0$.
The implementation evaluates these smaller cross products after normalizing
each factor. Removing log traces subtracts a row and a column term. It also
subtracts row and column maxima before dividing by temperature. For fixed
marginals, such score shifts change the linear objective by a constant. On
positive kernels, `feasible_score_shift` records the corresponding equality
of generalized KL differences. Column preconditioning can change the finite
iterates even when it preserves the optimizer.

For dimensionless scores $s=S/\varepsilon$, start at $f=g=0$ and repeat

$$
 f_i\gets \log a_i-\log\sum_j\exp(s_{ij}+g_j),\qquad
 g_j\gets \log b_j-\log\sum_i\exp(s_{ij}+f_i).
$$

The energy potentials are $\varepsilon f$ and $\varepsilon g$. Each column
update uses the new row potential. A scalar gauge shift adds a constant to
one potential and subtracts it from the other. The plan is
$P_{ij}=\exp(s_{ij}+f_i+g_j)$.

The solver returns a plan only if the largest relative error across both
marginals is at most `tol` in every batch item. A positive target with no
incident edge is rejected. Orthogonal factors and an optional boolean mask
exclude edges, encoded as negative infinity in the log scores. Nonempty
individual rows and columns do not guarantee global feasibility. Exhausting
the iteration budget raises an error and does not certify infeasibility.
Floating point arithmetic can underflow very small positive masses. The
solver rejects a target that rounds to zero. Use double precision for large
dynamic ranges. Gradients follow the executed branch at fixed support.

## Values, units and conservation

The optional per-key maps `isometries` have shape `(..., n, d_out, d)` and
satisfy $V_j^*V_j=I$. Each trace-one value is
$D_j=V_jR_jV_j^*/\operatorname{Tr}(R_j)$, using the identity by default.
The result exposes the following quantities.

| Field | Meaning |
| --- | --- |
| `a`, `b` | Target marginal distributions |
| `plan` | Coupling P with the prescribed masses up to the residual |
| `weights` | Conditional probabilities $W_{ij}=P_{ij}/\sum_k P_{ik}$ |
| `states` | Trace-one mixtures $\sum_j W_{ij}D_j$ |
| `mass_states` | Mixtures weighted by the achieved row mass |
| `residual`, `iterations` | Relative marginal error per batch item and shared sweep count |

For exact feasible plans, summing mass states gives $\sum_j b_jD_j$.
Conditioning on achieved mass avoids trace bias before full convergence.
Forming the conditional state first keeps its trace independent of rounding
in the much smaller mass-weighted output.

## Lean theorem contract

This change follows the 2026-12-10 rectangular transport and GNS attention
proposal. It targets `nickgou-nuke/info-geometry-lean` at
`e2aa23c786c63c8992e8936346ed5f7782e4e164`, Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The namespace is
`InfoGeometry.Physics.AmariSinkhornAlternatingProjections`.

| File in `lean/InfoGeometry/Physics` | Statement and dependencies |
| --- | --- |
| [TransportPolytope](../lean/InfoGeometry/Physics/TransportPolytope.lean) | Defines the feasible set on the existing real rectangular `TransportPlan`. Uses `rowMass`, `colMass` and their continuity for equal total mass, convexity and compactness. Recovers weighted column conservation from conditional probabilities. Proves trace normalization and aggregate value identities for real matrices. |
| [ElementaryKraus](../lean/InfoGeometry/Physics/ElementaryKraus.lean) | Constructs actual real rectangular operators $\sqrt{K_{ij}}E_{ij}$ and their trace adjoint. Arbitrary real matrix inputs give diagonal outputs for nonnegative K. Left and right square-root scaling acts on the Kraus operators, and the two diagonal equations recover both marginals. |
| [SinkhornPythagorean](../lean/InfoGeometry/Physics/SinkhornPythagorean.lean) | Extends the square unit-marginal pattern in `Routing.FiniteLogSinkhornConvergence` to independent finite index types. Identifies log iterates at every sweep with the existing multiplicative recursion. Reuses `SinkhornPositiveConvergence.exists_unique_sinkhorn_KL_projection` in the existing namespace for the limit, KL identity and uniqueness. `log_limit_operator_scaling` connects the same limit to both operator equations. |
| [TransportBirkhoff](../lean/InfoGeometry/Physics/TransportBirkhoff.lean) | Identifies unit square marginals with Mathlib's `doublyStochastic`. For uniform probability marginals, the conditional limit has a convex permutation expansion by `exists_eq_sum_perm_of_mem_doublyStochastic`. |

The positive-kernel theorem uses finite nonempty index sets, real scores,
positive marginals and equal totals. Competitors may be on the boundary.
The objective is the existing generalized KL with summand
$x\log(x/y)-x+y$. Given the limiting Q, the identity reads
$D(P\Vert K)=D(P\Vert Q)+D(Q\Vert K)$ for all feasible P.

The sparse case has its own existing theorem in
[SinkhornSupportConvergence](../lean/InfoGeometry/Physics/SinkhornSupportConvergence.lean).
It requires a feasible witness with exactly the kernel support and restricts
competitors to that support. A masked numerical result alone does not
establish those hypotheses.

## Scope and references

- Finite row and column constraints are affine in mass coordinates. Their
  KL projections are [iterative Bregman projections](https://arxiv.org/abs/1412.5154).
  The full nonnegative polytope includes a boundary. A discrete score matrix
  supplies no smooth mixed Hessian for the [Kim–McCann metric](https://arxiv.org/abs/0712.3077).
- Trace-normalized marginals fix total probability one. In operator units,
  trace preservation and a scalar forward image of the identity require
  $\mathcal E(I_n)=(n/m)I_m$. A general [operator scaling problem](https://arxiv.org/abs/1801.01412)
  requires feasibility hypotheses. The real elementary Kraus reduction
  uses diagonal scaling and provides no general noncommutative inverse rule.
- The Birkhoff expansion is classical. The antisymmetric Werner–Holevo
  channel in dimension three [fails to be mixed unitary](https://arxiv.org/abs/2003.14405).
  No quantum Birkhoff converse is assumed.
- [Balanced attention and restricted alignments](theorem-contracts/balanced_attention.md)
  connects the free-energy gap, diagonal measurement and maximum-entropy
  selection among tied optimizers. The projective contraction rate for
  these updates, majorization, Schur–Horn and a formal complex counterexample
  remain open here.

## Reproduction

For PyTorch, from the checkout root with PyTorch installed, run
`python3 -m unittest -v tools.python.test_density_sinkhorn`. The CPU suite
compares against dense matrix traces and multiplicative scaling and includes
gradient checks, exact zeros, ties, masks, unequal traces, tiny masses and
isometries. The numerical tests and the Lean theorems have distinct scopes.

For the focused Lean dependency closure in a fully provisioned checkout run
`python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Physics.TransportBirkhoff`.
The umbrella import requires a separate workspace build.
