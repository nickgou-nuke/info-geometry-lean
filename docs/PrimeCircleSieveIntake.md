# Prime Circle Sieve: preserved intake

Source: user message in the ongoing repository implementation task, 2026-12-07.
The user attributes the visualization to an `oddcord` short. No video URL was
supplied; that attribution has not been independently verified. The mathematical
proposal below is the implementation input, not a certificate of its claims.

## User proposal

> That's the **Prime Circle Sieve** (from the `oddcord` visual-math short)—a clean
> geometric rendering of the **Sieve of Eratosthenes** using periodic chains of
> circles on the number line.
>
> ### 1. The Exact Geometry Behind the Video
>
> For each integer step $d \ge 2$, draw a chain of tangent circles of **diameter
> $d$** centered at $\bigl((k + \tfrac{1}{2})d,\, 0\bigr)$ for
> $k = 0, 1, 2, \dots$:
>
> - The $d$-chain touches the real axis at every multiple $0, d, 2d, 3d, \dots$
>   (the exact same zeros as the periodic wave $\sin(\pi x / d) = 0$).
> - At any integer $n \ge 2$, the total number of chains $1 \le d \le n$ that
>   meet at $n$ is literally the **divisor count $\tau(n)$** (so $12, 24, 36$
>   form dense knots with $\tau = 6, 8, 9$).
> - **Primes** ($2, 3, 5, 7, 11, 13, \dots$) are precisely the integers
>   $n \ge 2$ touched by **zero strictly smaller chains** ($2 \le d < n$)—
>   equivalently, untouched by any proper-multiple chain
>   $\{2d, 3d, 4d, \dots\}$ for $2 \le d \le \sqrt{n}$.
>
> *(Small precision check on the short's phrasing: a prime $p$ is still touched
> by its own chain $d = p$ starting at $p$, and by $d = 1$ if drawn—what vanishes
> at $p$ is the count of **smaller** chains $2 \le d < p$, which is why $p$ is
> the first landing point of a brand-new rhythm.)*
>
> ### 2. Why It Connects Right Back to Your Kernel Projector $P_0$
>
> In your operator-projector language from a moment ago, the Prime Circle Sieve
> is literally a **kernel-projector construction**:
>
> - On $\ell^2(\mathbb N_{\ge 2})$, for each $d \ge 2$, let $Q_d$ be the
>   orthogonal projector onto **proper multiples** of $d$
>   ($\{2d, 3d, 4d, \dots\}$).
> - Form the positive-semidefinite "circle-collision count" operator:
>   $$K := \sum_{d \ge 2} Q_d \qquad
>   \bigl(K e_n = (\tau(n) - 2)\,e_n\bigr).$$
> - Notice:
>   - $K e_n = 0 \iff \tau(n) = 2 \iff n \text{ is prime}$!
>   - So the **kernel projector $P_0 = P_{\ker(K)}$** is **literally the
>     projection onto the prime subspace**
>     $\overline{\operatorname{span}}\{e_p : p \text{ prime}\}$, while
>     $1 - P_0$ is the composite subspace (weighted by how many smaller circle
>     chains collide at $n$)!
> - And in harmonic analysis, turning these periodic rhythms $d\mathbb Z$ into
>   multiplicative frequencies is the exact origin of the **Euler product**
>   $\zeta(s) = \prod_p (1 - p^{-s})^{-1}$ and the Riemann explicit formula—
>   where the seemingly "random" gaps left by all periodic rhythms missing at
>   once are governed spectrally by the zeros of $\zeta(s)$.
>
> Were you thinking of formalizing a sieve/projector version of this in Lean 4,
> or connecting the periodic circle/wave picture to the spectral/kernel framework?

## Normalization decisions

The companion [theorem contract](PrimeCircleSieve.md) records the exact carriers,
proof status, and implementation evidence. The following distinctions are
preserved throughout the implementation:

1. The real axis passes through each center and cuts a diameter. Neighboring
   positive-diameter circles are tangent to one another; the axis is not their
   tangent line.
2. Count distinct chains, not individual circles. Two adjacent circles in one
   chain meet at each positive multiple.
3. The zero set has spacing $d$. The sine function has antiperiod $d$ and
   period $2d$; its natural-number zero criterion requires $d>0$.
4. The finite window has `N` coordinates, representing integers $2,\ldots,N+1$.
   Infinite coordinate `i : ℕ` represents $i+2$, over the real scalar field.
5. The infinite count multiplier is defined on its explicit square-summability
   domain. An operator-norm infinite sum is not assumed.
6. The complementary projector has coefficients zero or one. Collision counts
   are the eigenvalues of $K$, not the coefficients of $1-P_0$.
7. Euler products require multiplicativity, factorization, and convergence.
   No zeta-zero spectral correspondence follows just from circle incidence.
