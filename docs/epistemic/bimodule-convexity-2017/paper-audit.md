# Audit of A noncommutative convexity in C*-bimodules

This report reconstructs the complete 17-item mathematical review recorded in
the session. It is not a recovered compiler log. Printed journal page numbers
are used; subtract six for the PDF page number. The original review inspected
the rendered formulas on pages 10, 13–15 and 17–19, in addition to extracted text.

Source: M. Kian and M. Dehghani, *Surveys in Mathematics and its Applications*
12 (2017), 7–21, <https://utgjiu.ro/math/sma/v12/a12_02.html>.

## Central finding

The natural norm-ball theorem has a sound fully noncommutative proof on a native
right C*-module with an adjointable unital left action. A second compatible
left-valued inner product is unnecessary for that estimate. Several printed
intermediate arguments and example scopes nevertheless require correction.

The introduction assumes the stronger compatibility
`{}_A⟨x,y⟩ z = x ⟨y,z⟩_B`, without requiring fullness. This must not be silently
identified with an arbitrary C*-correspondence or scalar Hilbert correspondence.

## 1. Definition, page 9

The independent coefficient normalizations are
`∑ a_i a_i* = 1_A` and `∑ b_i* b_i = 1_B`. Keep their distinct order. The
algebraic closure predicate can be defined over star rings and native module
actions. Hilbert-module analysis is needed for the norm-ball examples, not for
the predicate itself. Replacing the two independent families by adjoint pairs
would formalize only the C*-convex specialization.

## 2. Remark: subnormalized coefficients, page 9

For a set containing zero, append positive square-root defect coefficients
`c=(1-∑ a_i a_i*)^(1/2)` and `d=(1-∑ b_i* b_i)^(1/2)` and the zero input.
This normalizes subunital families. Positive CFC square roots suffice; no
inverse is required.

Every nonempty bimodule-convex set already contains zero: with a fixed input x,
use two copies of x and coefficient vectors `(0,1_A)` and `(1_B,0)`. The sums
are normalized and the output is zero. This argument has no characteristic
restriction.

## 3. Example: standard column module, pages 9–10

The usual sequence space is a right Hilbert B(H)-module with an adjointable
coordinatewise left action. It is generally not a compatible two-inner-product
B(H)–B(H) bimodule as defined in the introduction.

Take H=ℂ and a two-point index set. With x=y=e₁ and z=e₂, compatibility would
require `{}_ℂ⟨e₁,e₁⟩ e₂ = e₁ ⟨e₁,e₂⟩_ℂ = 0`, contradicting positive definiteness
of the supposed scalar left inner product. For m finite coordinates, the
natural compatible left algebra is M_m(B(H)); for the general standard module
the compact-operator algebra supplies the corresponding imprimitivity algebra.

The coordinatewise ball estimate remains valid in the weaker operator-bimodule
setting. Its positive 2×2 block argument is sound. A condition `X*X ≤ r·1`
gives radius √r, not r. Norm convergence of the column series and stability of
the infinite carrier under the actions are separate obligations.

## 4. Proposition: rectangular operator balls, page 11

The statement is correct for bounded operators K→H with their natural operator
norm and coefficient algebras B(H), B(K). The assumption r>0 can be weakened
to r≥0. The associated positive block operator acts on K⊕H. The introduction's
description of B(K,H) as a Banach algebra is generally inaccurate: it is a
Banach space/operator bimodule; composition closes on it when source and target
agree.

## 5. Remark: ordinary convexity, page 11

Choose `a_i=√λ_i·1_A` and `b_i=√λ_i·1_B`, with nonnegative scalar weights
summing to one. The algebra actions must agree with scalar multiplication.
Two-point closure gives Lean's `Convex ℝ` predicate. With complex phase
invariance, a nonempty such set is also absolutely convex in the ordinary
complex-vector-space sense; that stronger conclusion is not separately encoded
in the current module.

## 6. Remark: C*-convex specialization, page 11

On the regular bimodule take `a_i=c_i*`, `b_i=c_i`. Both equations become
`∑ c_i* c_i=1`, and the operation is `∑ c_i* x_i c_i`. This is the exact
Kraus/compression specialization. Independent left/right families do not in
general preserve positivity or self-adjointness.

## 7. Example: strictness and positivity, pages 11–12

The scalar singleton counterexample needs a nonzero scalar; `{0}` is closed.
For a nonzero scalar α, `{α·1}` is C*-convex but not bimodule-convex. The source
proves the exact general singleton obstruction using zero membership.

In a nonzero complex unital C*-algebra, `a=i·1,b=1,x=1` leaves the self-adjoint
set, and `a=-1,b=1,x=1` leaves [0,1]. These are actual witnesses; arbitrary
normalized coefficient pairs need not produce a non-Hermitian element. The
zero algebra is a degenerate exception.

## 8. Example: existential radius, page 12

The printed set is the whole module: an enlarged radius such as `‖x‖+2`
satisfies the stated existential condition and avoids radius one. Choosing
different radii for different inputs does not prove a fixed-radius theorem.
Also, r≠1 and s≠1 do not imply r+s≠1. The useful formal target fixes a common
nonnegative radius, as in the repaired central theorem.

## 9. Theorem: commutative coefficients, page 13

The conclusion follows from the more general norm theorem, but the printed
proof uses the false inequality

\[
\sum_i\|f_i\|_\infty^2\leq\sup_t\sum_i|f_i(t)|^2.
\]

For the characteristic functions of the two points in a two-point space, the
left side is 2 and the right side is 1. The generally valid inequality is in
the opposite direction. The formal proof keeps operator-valued sums intact.

## 10. Theorem: arbitrary norm balls, pages 14–15

The substantive norm-ball conclusion is correct, and M>0 can be weakened to
M≥0. Three printed steps need repair:

1. The correct amplified inner-product entries are
   `{}_M_n(A)⟨X,Y⟩_ij = ∑k {}_A⟨x_ik,y_jk⟩` and
   `⟨X,Y⟩_M_n(B),ij = ∑k ⟨x_ki,y_kj⟩_B`.
   Using `x_ik,y_kj` for both sends the scalar matrix E₁₂'s self-pairing to zero.
2. The diagonal norm calculation needs the C*-norm theorem that the norm of a
   diagonal matrix is the maximum entry norm. Algebra-valued entries cannot be
   equated directly with their scalar norms.
3. The last displayed estimate loses M and square roots. The corrected factor
   is `M ‖∑ a_i a_i*‖^(1/2) ‖∑ b_i* b_i‖^(1/2)=M`.

The new source avoids those amplification steps with the exact positive defect:

\[
\sum_i\langle y_i-a_i^*z,y_i-a_i^*z\rangle_B
=\sum_i\langle y_i,y_i\rangle_B-\langle z,z\rangle_B,
\qquad z=\sum_i a_i y_i.
\]

Each cross-term sum equals ⟨z,z⟩; the final sum uses `∑ a_i a_i*=1`. Positivity
and `⟨x_i,x_i⟩≤M²1` then give the result. No second inner product or fullness
is required. The implementation uses the native right-module norm, rather than
constructing both paper norms and proving their equality.

## 11. Corollary: rectangular norm, page 15

Correct after giving the natural rectangular operator-module instance, or by
the row–diagonal–column estimate directly. It corresponds to Proposition 4 with
r=M². The current source does not add a standalone rectangular carrier instance.

## 12. Remark: norm choice and positive blocks, pages 15–16

The trace-norm counterexample works in dimension at least two: set
P=E₁₁, Q=E₂₂, use inputs P,Q and both coefficient families `(P,Q)`. Each input
has trace norm one; the output I₂ has trace norm two. Dimension one is an
exception. In larger dimensions add the complementary projection with zero
input to obtain normalized sums.

The positive-block set on page 16 equals the operator-norm unit ball. From
`[[S,X],[X*,T]]≥0` with `0≤S,T≤I`, add the positive block
`diag(I-S,I-T)` to get `[[I,X],[X*,I]]≥0`. Conversely take S=T=I for a
contraction X. The displayed congruence-and-sum closure argument is valid.

## 13. Proposition: topological closure, pages 16–17

The statement is correct. The printed estimate mixes scalar norms with
algebra-valued terms; use
`‖a_i (x_i^(k)-x_i) b_i‖ ≤ ‖a_i‖ ‖x_i^(k)-x_i‖ ‖b_i‖` instead.
Continuity of finite sums of fixed coefficient actions proves closure directly,
without choosing sequences. Under the paper's compatibility, the two natural
norms coincide; that separate identification is not formalized here.

## 14. Example: a two-term segment, page 17

The nonconvexity example is sound after replacing rank one by rank at most one,
because zero belongs to the segment. For X=E₁₁,Y=0 every term A E₁₁ B has
rank≤1; an interior convex combination of E₁₁ and E₂₂ has rank two. A 2×2
determinant witness can formalize this without further rank machinery.
Endpoint witnesses use the identity and swap unitary.

## 15. Proposition: finite convex segment, pages 17–18

Flatten nested combinations using left coefficients `p_k a_ik` and right
coefficients `b_ik q_k`, in that order. Summing over the inner index first
proves both normalizations. This also characterizes the smallest bimodule-convex
set containing the two endpoints. It is a finite operator convex hull, not the
ordinary line segment. The finite hull construction is remaining work.

## 16. Proposition: two-term regrouping, pages 18–19

The statement has a valid constructive proof, but `u=½a₁a₁*` and `v=½b₁*b₁`
need not be invertible. Their complements `1-u` and `1-v` are bounded below
by `½·1`, and are the elements whose certified inverse square roots are used.
The useful construction retains x₁ and constructs a new point y of the set.
It is not a claim that two original inputs suffice. A degenerate existential
witness using the already-known output would not formalize that construction.

## 17. Remark: polar factors, page 19

Unitary invariance follows from one-term normalized combinations and is
implemented. Polar reduction needs factors in the original coefficient
algebras. Arbitrary C*-algebras do not contain polar factors of all elements:
for `f(t)=t` in C([-1,1]), the required sign function off zero is discontinuous.
Passing to the bidual does not automatically preserve the original module or set.

If actual in-algebra polar factors are partial isometries, zero membership and
subnormalized closure justify the transported inputs. Finite square matrices
admit unitary polar extensions; invertible elements have CFC unitary polar
factors. The meaningful theorem must preserve the specified moduli, rather than
choosing a trivial representation of the output and zero.

## Additional introductory boundary

An interval [0,A] for a scalar positive multiple of the identity is C*-convex.
The introduction's unqualified claim that every positive A gives a non-C*-convex
interval is too broad. A noncentral upper bound is the intended obstruction:
unitary invariance of the interval would force invariance of its upper bound.

## Dependency order

Native actions and finite sums precede coefficient convexity. Positive
algebra-valued inner products and the adjoint law supply the defect identity,
then the norm bound. Peirce routing and representation adapters consume these
results. Concrete infinite/rectangular carriers, general defect padding,
amplification, finite hulls, inverse-square-root regrouping and conditional polar
transport require their own constructions. No smooth manifold, trace,
supertrace, modular operator, or full Morita-equivalence theorem is needed for
the implemented core.
