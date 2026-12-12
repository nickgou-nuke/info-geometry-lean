# Track A / Track B Feshbach bridge: theorem contract

Status: source-grounded partial formalization; categorical/nuclear identifications
remain open.

## Proved carriers

The current nuclear Feshbach owner uses `Module.End K V`, an idempotent
`P : Module.End K V`, and a complementary response `R` satisfying
`(1 - P) * R = R`. With

```lean
waveOperator P H R := P + R * H * P
```

the owner proves `waveOperator_idempotent`: this reconstruction is an oblique
idempotent. It does not assert self-adjointness, orthogonality, a polar
decomposition, or an Okubo unitary. The spectral parameter and complementary
resolvent hypotheses for the Feshbach eigen-equation remain explicit in
`residual_identity` and `eigen_equation_iff`.

For `B : M →L[ℝ] H`, the JUN45 overlap form is
`(x,y) ↦ ⟪B x, B y⟫`. Its radical equals `ker B`; the new
`NuclearOverlapQuotientRangeBridge` proves that its quotient is linearly
equivalent to `LinearMap.range B.toLinearMap` and preserves the induced inner
product. This is a physical overlap quotient, not yet an algebraic GNS
quotient.

For any idempotent `P` and endomorphisms `A`, `B`, the Feshbach owner proves

```lean
P * A * B * P - (P * A * P) * (P * B * P)
  = P * A * (1 - P) * B * P
```

and the equivalent criterion that the compression is multiplicative exactly
when this leakage term vanishes. The JUN45 owner separately proves the
microscopic antisymmetric-pair CAR commutator including its Pauli-blocking
operator and proves the overlap-kernel identity.

## Boson–fermion grading scope

The finite block-matrix owner `NuclearBosonFermionSupermatrix` reuses
`NCG.BlockSupermatrixGradedTrace.SuperMatrix`, proves homogeneous superbracket
closure and the even/odd block product table, and records the dimensions of
the corresponding parameter spaces of `gl(m|n)`. In
particular, the block dimensions for `gl(6|Ω)` are `36 + Ω²` even and `12Ω`
odd; its `gl(6|4)` and `gl(6|20)` specializations are proved there. These are
dimensions of explicit matrix carriers. They do not prove a representation of
that algebra on the JUN45 Fock space, a nuclear supersymmetry multiplet, or a
Casimir energy formula.

Keep the two gradings distinct: a five-step `ℤ`-grading of an algebra is not a
`ℤ₂`-graded vector space of superdimension `(5|5)`. In the interacting boson
model, the one-boson space has one scalar `s` mode and five quadrupole `d`
modes, so its standard single-particle carrier has dimension six. The five
`d` modes alone do not form the full `U(6)` boson space. Consequently, a
`gl(5|5)` matrix count cannot by itself encode the IBM boson–fermion
supersymmetry, and neither matrix dimension nor a branching-chain sketch
determines Casimir eigenvalues without a specified representation and its
highest-weight data.

The super-Poincaré statements already have separate owners under `Quantum`,
`Physics`, and `Canonical`. No map is established from those super-Poincaré
carriers to the nuclear `gl(6|Ω)` matrix carrier. The current five-level bridge
therefore has no such arrow; it must not be inferred from shared parity
notation.

## Open interfaces (not inferred)

1. Identifying the JUN45 overlap quotient with `GNSColimitRepresentation`
   requires a specified pair *-algebra, a map from pair coordinates into it,
   and a theorem identifying the physical overlap functional with the GNS
   state form. The present configuration map alone supplies none of these.
2. The formula `P + ω†ω` is a positive operator on the model corner only after
   `P` is an orthogonal projection on an inner-product space and `ω` has the
   appropriate domain and codomain. A proof of its positive inverse square
   root and the resulting partial-isometry/unitary normalization is not
   supplied by the algebraic oblique-idempotent theorem. The existing
   `KaplanskyKatoGrassmannianBridge` does prove a C*-algebra retraction from an
   idempotent to a star projection with the same principal range and proves
   Kato's unitary between nearby star projections. Applying those results to
   the present `Module.End` owner still requires a carrier transport theorem.
   A separate `NuclearFeshbachKaplanskyBridge` now handles data already in a
   unital C*-algebra: it proves that the canonical Kaplansky star projection
   has the same principal right ideal as the oblique reconstruction. This
   range retraction is distinct from Okubo's isometric normalization. A Kato
   unitary additionally requires its norm-distance hypothesis. The Feshbach
   bridge proves the corresponding conditional orbit result from
   `‖P - q‖ < 1`, where `q` is the Kaplansky projection of the reconstruction;
   it does not prove that hypothesis or the Okubo formula.
3. Multiplicativity of effective observables requires the leakage term to
   vanish, or a separately constructed dressed observable/map. It does not
   follow from Feshbach reconstruction alone.
4. `Z2GradedKoszulTensor` has a distinct graded tensor carrier and proves the
   Koszul sign laws. It must remain isolated from the ungraded Mathlib tensor
   product instances. No proton-neutron adapter for the JUN45 representation
   is claimed here.
5. A `UnifiedFiveLevelBridge` needs concrete functions between the selected
   level carriers and proved preservation laws for each arrow. The proposed
   labels `Contract12` through `Contract45` are not evidence of such maps;
   they should not be introduced as witness-only structures. Until the actual
   carriers and arrows are fixed, the five-level composition is an open
   development frontier.

## Verification scope

The corresponding audit modules print the axiom dependencies of the named
Feshbach and overlap-quotient theorems. A targeted module build checks those
owners and imports; it does not certify the full repository or establish the
open interfaces above.
