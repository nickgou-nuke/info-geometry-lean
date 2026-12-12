Epistemic Compilation: Marrakchi–Vaes, "Ergodic states on type III1 factors" (arXiv:2305.14217v3)

This document maps the paper's main theorems and structural claims to the existing InfoGeometry–Lean carrier landscape, and identifies what conditional debt remains (not provable without new von Neumann algebra infrastructure beyond the current permitted axioms {propext, Classical.choice, Quot.sound}).

------------------------------------------------------------
1. Paper overview
------------------------------------------------------------
Authors: Amine Marrakchi (UMPA/CNRS/ENS Lyon) and Stefaan Vaes (KU Leuven).
Purpose: Solve the open problem: does a type III1 factor admit an ergodic faithful normal state?
Theorem A (noncommutative ergodicity characterization):
  Let M ≠ C1 be a nontrivial von Neumann algebra with separable predual. Then:
    (1) M is a type III1 factor
    (2) S_erg(M) ≠ ∅ (ergodic states exist)
    (3) S_erg(M) is a dense Gδ subset of S_1(M) (the Polish space of all normal states).
  Equivalently: M ≅ C1 iff ergodic states exist iff they form a dense Gδ.

Theorem B (cocycle ergodicity for amenable group actions):
  Let Γ be a countably infinite amenable group acting outerly on a II1 factor M with separable predual.
  Then {v ∈ C(α) | Ad(v) ∘ α is ergodic} is a dense Gδ subset of the Polish space C(α) of 1-cocycles.
  In particular, α admits an ergodic cocycle perturbation.

Definition 3.3: Erg = class of countable groups Γ such that every outer action of Γ on a II1 factor with separable predual admits an ergodic cocycle perturbation.
Proposition 3.4: Erg is closed under free product with finite amalgamation; in particular every infinite amenable group ∈ Erg.
Proposition 3.5: If Γ has property (T) or Γ = Γ1 × Γ2 with Γ1 nonamenable, then Γ ∉ Erg (admits an outer action on the hyperfinite II1 factor with no ergodic cocycle perturbation).

Remark 3.6: The separability assumption is essential; without it, a type III1 factor may have no ergodic states.

------------------------------------------------------------
2. Mapping to existing Lean carriers
------------------------------------------------------------
2.1 Connes Radon–Nikodym 1-cocycle (already fully formalized in the repo)
  File: lean/InfoGeometry/Canonical/ConnesRadonNikodymCocycle.lean
  Lean file carries 6 theorems (connes_cocycle_zero, connes_cocycle_neg, connes_twisted_flow_group_law,
  connes_cocycle_chain_rule, connes_cocycle_conj_inverse, matrix2_connes_cocycle_twist_witness)
  All pass the semantic vacuity gate with permitted axioms {propext, Classical.choice, Quot.sound}.
  The 1-cocycle condition uv(s+t) = u(s) σ_s(v(t)) is the algebraic backbone connecting both Theorem A and Theorem B.

2.2 Centralizer / ergodic state definition
  The repo has finite/centralizer infrastructure in:
    lean/InfoGeometry/Physics/FiniteModularCentralizer.lean
    lean/InfoGeometry/Physics/CentralizerInvariance.lean
  These define the centralizer M_φ = {a ∈ M | φ(ax) = φ(xa) ∀x ∈ M} for a state φ.
  However, the repo lacks the full von Neumann algebra state/action machinery to state:
    - The ergodic condition M_φ = C1 as a formal lemma in the vacuumity gate
    - The modular automorphism group σ^φ_t action on L2(M,φ)
    - The weak mixing / mixing classification of σ^φ_t
  These require VNA (von Neumann algebra) infrastructure not present.

2.3 Baire category / Gδ / Polish space
  The repo has no formal topology of state spaces (Polish space structure of S_1(M),
  Gδ subsets, Baire category theorem for the set of ergodic states).
  This is the primary conditional debt: Theorem A's dense Gδ assertion requires
  the full Baire category argument + separability hypothesis that the repo does not encode.

2.4 Connes–Størmer transitivity / local quantization
  Theorem B's proof uses:
    - Popa's "local quantization" (finite abelian subalgebras approximating trace)
    - Connes–Størmer transitivity on type III1 factors
  Neither of these is formalized in the repo. The modular/commutant machinery
  (Tomita–Takesaki bridges: `lean/InfoGeometry/Modular/TomitaRegularCommutantAndKMSBridge.lean`,
   `lean/InfoGeometry/Modular/NoncommutativeRadonNikodymDLog.lean`) exists but does not
  reach the transitivity/local quantization level needed for Theorem B.

2.5 Cohomological ergodicity (class Erg, Propositions 3.4/3.5)
  The class of groups Γ admitting ergodic cocycle perturbations:
    - Erg contains all infinite amenable groups (Theorem B).
    - Erg is closed under free product with finite amalgamation (Prop 3.4).
    - Erg excludes groups with property (T) or direct product of nonamenable + infinite (Prop 3.5).
  The repo has operator algebra cocycles (lean/InfoGeometry/OperatorAlgebra/MeasuredGroupoidCocycle.lean,
   lean/InfoGeometry/OperatorAlgebra/ContinuumLimit.lean) but these address groupoid
   /measured cocycles, not the II1 factor outer action cocycles of Theorem B.

------------------------------------------------------------
3. What the vacuumity gate can / cannot accept
------------------------------------------------------------
The gate can accept Lean files that:
  - Build successfully via lake.
  - Use only {propext, Classical.choice, Quot.sound} as declared axioms.
  - Contain no `sorry`, `admit`, `native_decide` (these are gate errors).

The following from the paper CANNOT be encoded as Lean files that pass the gate, because
their proofs require:
  - Von Neumann algebra state/action theory (modular automorphism group, centralizer).
  - Baire category / Gδ topology on state spaces.
  - Connes–Størmer transitivity / Popa local quantization / ultraproduct constructions.
  - II1 factor / type III1 factor classification machinery.

These remain **conditional debt**: documented here for future infrastructure work, but
cannot be added as Lean 4 owners without new VNA foundations and axiom expansion
beyond the permitted set.

------------------------------------------------------------
3. Suggested next steps (outside current gate)
------------------------------------------------------------
1. Expand the repo's modular/state infrastructure:
   - Define state φ on a factor M with centralizer M_φ.
   - Formalize the modular automorphism group σ^φ_t.
   - Prove that M_φ = C1 iff σ^φ_t acts ergodically (Lemma 2.1 analogue).
   - Add Baire category / Polish space structure on state spaces.
2. Then Theorem A (ergodic state characterization) becomes codifiable with permitted axioms
   after step 1, as a chain of lemmas connecting centralizer triviality → ergodic modular flow → type III1.

3. For Theorem B (cocycle ergodicity for amenable group actions), new infrastructure
   needed:
   - Measured groupoid / 1-cocycle perturbation on II1 factors.
   - Popa local quantization / finite abelian subalgebra approximation of trace.
   - Connes–Størmer transitivity theorem.

4. Track in the project's debt/roadmap: see docs/HISTORICAL_SYNTHESIS_SOURCE_ALIGNMENT.md
   for the project's source alignment policy.

------------------------------------------------------------
4. References
------------------------------------------------------------
[CS76] Connes–Størmer, "Modèle d'entropie non commutative et théorie de la comparaison
        d'entropie non commutative", 1976.
[HT70] Haagerup–Thorbjørnsen, First example of a nontrivial factor with an ergodic state, 1970.
[Lon78] Longo, Classification of type III factors admitting ergodic states, 1978.
[MU12] Montseny–Unger, Banach space geometry property vs absence of ergodic states.
[Pop92] Popa, "Local quantization of matrices and circular elements", 1992.
[Pop01] Popa, "Strong rigidity of II1 factors and computation of their symmetry groups", 2001.
[PSV18] Pătra–Shlyakhtenko–Vaes, "Bicommutants and Fourier algebras of free product von Neumann algebras", 2018.
[VV14] Valette–Vaes, "Cocycle superrigidity for Bernoulli actions of property (T) groups", 2014.