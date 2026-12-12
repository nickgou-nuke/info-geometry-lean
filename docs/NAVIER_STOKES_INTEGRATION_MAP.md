# Navier–Stokes and Euler Upstream Integration Map

> **Status:** Limited finite-dimensional and measure-theoretic fragments; no Euler blowup theorem is proved by these modules.
> **Upstream Repository:** `external_refs/NavierStokesAndEuler`  
> **Upstream URL:** `https://github.com/openai/NavierStokesAndEuler`  
> **Upstream Commit:** `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`  
> **Native Bridge Modules:**  
> - `InfoGeometry/Canonical/ZornNavierStokesHydrodynamicBridge.lean` (Zorn-vector identities, concrete stress matrix, and `J_g`)
> - `InfoGeometry/Canonical/NavierStokesConePiolaBridge.lean` (Tier 1: Piola Curl Law, Lemma 3.5 & Eq 11 Cone)  
> - `InfoGeometry/Canonical/NavierStokesConePiolaAudit.lean`  
> - `InfoGeometry/Canonical/NavierStokesTorusErgodicBridge.lean` (Tier 2: Torus Dynamics, Haar Invariance, Harmonic Averaging)
> - `InfoGeometry/Canonical/NavierStokesTorusErgodicAudit.lean`  
> - `InfoGeometry/Canonical/NavierStokesWavePacketBridge.lean` (Tier 3: Transverse Cross-Product Inversion, Reynolds Dyadic Stress)
> - `InfoGeometry/Canonical/NavierStokesWavePacketAudit.lean`  
> - `InfoGeometry/Canonical/NavierStokesBiotSavartEnergyBridge.lean` (Tier 4: Conditional Profile Divergence & Extension Obstructions)
> - `InfoGeometry/Canonical/NavierStokesBiotSavartEnergyAudit.lean`  
> - `InfoGeometry/Canonical/NavierStokesSingularityClosure.lean` (Tier 5: Millennium Breakdown Statements, BKM Limsups & Singularity Closures)  
> - `InfoGeometry/Canonical/NavierStokesSingularityClosureAudit.lean`  
> - `InfoGeometry/Canonical/ChiralApollonianCylinderBridge.lean` (Tier 6: Chiral Apollonian Cylinder, Cuntz-Markov Dynamics & Dilaton Renormalization)  
> - `InfoGeometry/Canonical/ChiralApollonianCylinderAudit.lean`  
> **Current validation scope:** Tier 1, Tier 2, and Tier 3 owners/audits plus the torus downstream consumer were built in both source lanes on 2026-11-30. Earlier Tier 4/5 checks are recorded below from their own targeted builds. Audited declarations in this selected scope depend only on Mathlib's `propext`, `Classical.choice`, and `Quot.sound`; this is not a whole-suite certification.

---

## 1. Executive Summary

This document is a source map for selected repository modules and finite claims. It is not an integration or re-formalization of the upstream PDE proof.

The Tier 2 and Tier 3 owners prove torus Haar and integral identities, a nontrivial kernel for the induced torus endomorphism, angular harmonic averaging, three-dimensional vector identities, the real cross-product inverse on the transverse plane under explicit transversality and nonzero-norm hypotheses, and rank-one stress operator and variational identities. Tier 4 proves conditional scalar-profile and norm-divergence consequences and a continuous-extension obstruction. None of these owners constructs an Euler or Navier–Stokes solution, proves wave-packet gluing, or implies finite-time blowup without an independently established PDE profile bound.

The Zorn, Reynolds-stress, modular-flow, and BKM entries elsewhere in this map must be read at their individual Lean types. Shared terminology does not establish equivalences between those carriers.

The following historical analogies are not established by the modules cited here. They remain conjectural interpretation claims until each has a specified carrier, map, hypotheses, and theorem contract:
- Relating vector potentials to split-octonionic Zorn matrix potentials $Z(A, \phi)$.
- Identifying incompressibility with a Zorn curl/divergence identity.
- Relating Reynolds-stress momentum fluxes to a Jordan product and a Peirce block in the Albert algebra $J_3(\mathbb{O}_s)$.
- Relating phase mixing of the auxiliary torus map to Tomita–Takesaki modular flow.
- Relating the Beale–Kato–Majda criterion to a classical limit of a Madelung operator expression or Fisher–Rao boundary density.

---

## 2. Upstream Provenance & Toolchain Boundary

### Upstream Specifications
- **Location:** `external_refs/NavierStokesAndEuler/`
- **Scope:** 2,486 Lean 4 files, 72,536 lines of code.
- **Upstream Toolchain:** Pinned to `leanprover/lean4:v4.34.0-rc2`.
- **Upstream Verifiers:** Verified with Mario Carneiro's `nanoda_checker` and DeepMind's `Comparator` (0 `sorryAx`, 0 custom axioms).
- **Core Results:**
  - `ComparatorChallenges/Euler.lean`: Theorem 1.1 — Some admissible initial velocity has no global smooth unforced Euler solution on $\mathbb{R}^3$.
  - `NavierStokes/PeriodicBlowup.lean`: Corollary 10.6 — Finite-time blowup of smooth solutions to the periodic Navier–Stokes equations on $\mathbb{T}^3$.

### Structural Dependency Lockdown Discipline
Per repository law (`AGENTS.md`), `.lake/packages/` remains strictly read-only and `info-geometry-lean` is pinned to `leanprover/lean4:v4.34.1`. 
- `external_refs/NavierStokesAndEuler` is integrated as an upstream evidence submodule (`.gitmodules`) with `ignore = dirty`.
- All operational proofs in `info-geometry-lean` live natively in `lean/InfoGeometry/Canonical/ZornNavierStokesHydrodynamicBridge.lean` and compile against the repository's pinned Mathlib `v4.34.1` baseline.

---

## 3. Structural Correspondence Matrix

| Physical / PDE Concept | OpenAI Formalization (`external_refs/`) | `info-geometry-lean` Native Owner |
|---|---|---|
| **Vector potential carrier** | `Euler/TransversePacketProvider.lean` (external source context) | `Canonical/ZornFiniteVectorCalculus.lean` (`spatialPotential`); no PDE map is asserted |
| **Solenoidal velocity definition** | `Euler/TransversePacketJoin.lean` (external source context) | `Canonical/ZornNavierStokesHydrodynamicBridge.lean` (`solenoidalVelocity`) |
| **Divergence of curl** | `Euler/PacketPiolaAlgebra.lean` (external source context) | `Canonical/ZornFiniteVectorCalculus.lean` (`divergence_curl`) |
| **Zorn-vector square** | `NavierStokes/ConeAlgebra.lean` (related source context) | `Canonical/ZornNavierStokesHydrodynamicBridge.lean` (`zorn_pure_vector_square`); not identified with Reynolds stress |
| **Scalar stress polynomial** | `NavierStokes/ConeAlgebra.lean` (related source context) | `Canonical/ZornNavierStokesHydrodynamicBridge.lean` (`stressBoundaryPoly`) |
| **Concrete real $2 \times 2$ stress matrix** | `NavierStokes/OutgoingEntranceCone.lean` (external source context) | `Canonical/ZornNavierStokesHydrodynamicBridge.lean` (`stressConeMatrix2`); no Albert or Peirce carrier is constructed |
| **Auxiliary matrix $J_g$** | `NavierStokes/TorusAverages.lean` (external source context) | `Canonical/ZornNavierStokesHydrodynamicBridge.lean` (`J_g`) |
| **Torus covering and Haar invariance** | `NavierStokes/TorusAverages.lean` (external source context) | `Canonical/NavierStokesTorusErgodicBridge.lean` (`torusCovering_measurePreserving`) |
| **Vorticity readout** | Not an Euler/Navier–Stokes PDE result | `Canonical/NavierStokesBridge.lean` (`vorticity`); inspect its finite matrix carrier and hypotheses |
| **Madelung/Bohm/Fisher and BKM interpretations** | Separate neighboring source domains | No equivalence or PDE-to-operator map is established by the modules in this integration slice |

---

## 4. Key Mathematical Theorems Formalized

### 4.1. Solenoidal Flow from Zorn Potentials
For any differential carrier $D$ and vector potential $A$:
```lean
theorem solenoidalVelocity_is_divergence_free (D : DifferentialCarrier) (A : ZornVec3 ℝ) :
    divergence D (solenoidalVelocity D A) = 0
```
The Zorn potential layout ensures that the magnetic readout $\operatorname{magneticReadout}(P) = \operatorname{curl}_D A$ is unconditionally solenoidal.

### 4.2. Zorn-vector Matrix Identities
The finite Zorn-vector matrix carrier satisfies:
```lean
theorem zorn_pure_vector_square (w : ZornVec3 R) :
    ZornVectorMatrix.mul (symmetricField 0 w) (symmetricField 0 w) =
      ZornVectorMatrix.diagonal (-dot w w) (-dot w w)
```
The commutative-ring specialization gives the following symmetrized product identity:
```lean
theorem zorn_symmetrized_vector_product (u v : ZornVec3 R) :
    ZornVectorMatrix.add
      (ZornVectorMatrix.mul (symmetricField 0 u) (symmetricField 0 v))
      (ZornVectorMatrix.mul (symmetricField 0 v) (symmetricField 0 u)) =
      ZornVectorMatrix.diagonal (-2 * dot u v) (-2 * dot u v)
```

### 4.3. Stress Polynomial as a Concrete Matrix Determinant
OpenAI's Admissible Stress Cone (Lemma 3.5 / Lemma 4.5):
$$(v_s - 2) J_c^2 < 2 (P_c - v_s)^2 \quad (v_s > 2, v_s < P_c)$$
is proved to be the determinant of the explicitly defined real matrix `stressConeMatrix2`:
```lean
theorem stressConeMatrix2_det (P J v : ℝ) :
    (stressConeMatrix2 P J v).det = stressBoundaryPoly P J v
```
The matrix is generally nonsymmetric; its name does not assert a Jordan-algebra or Peirce-block construction. Here
$\operatorname{stressBoundaryPoly}(P, J, v) = 2(P - v)^2 - (v - 2)J^2$.

The limiting wave-packet Reynolds factorization (OpenAI equation 11) is certified:
```lean
theorem normalized_factorization (a b w : ℝ) (ha : a ≠ 0) :
    (a * (1 + (b / a) ^ 2) - 2) * (w + b / a) ^ 2 -
        2 * (1 - b * w / a) ^ 2 =
      (1 + (b / a) ^ 2) * ((a - 2) * w ^ 2 + 2 * b * w + b ^ 2 / a - 2)
```

### 4.4. Hyperbolic Plane Map and Induced Torus Covering
The hyperbolic covering matrix $J_g = egin{pmatrix} 3 & 1 \ 1 & 5 \end{pmatrix}$ satisfies:
```lean
theorem J_g_det : J_g.det = 14
theorem J_g_trace : Matrix.trace J_g = 8
theorem J_g_mul_inv : J_g * J_g_inv = 1
theorem J_g_inv_mul : J_g_inv * J_g = 1
theorem J_g_charpoly_eq (t : ℝ) : J_g_charpoly t = t ^ 2 - 8 * t + 14
theorem eigenvalue_product_eq_det (r : ℝ) (hr : r ^ 2 = 2) : (4 + r) * (4 - r) = 14
theorem eigenvalue_root_pos (r : ℝ) (hr : r ^ 2 = 2) : J_g_charpoly (4 + r) = 0
theorem eigenvalue_root_neg (r : ℝ) (hr : r ^ 2 = 2) : J_g_charpoly (4 - r) = 0
```
Its real linear map is a bijection on $\mathbb{R}^2$ with explicit inverses. Since
$\det J_g=14$, the induced endomorphism of $\mathbb{T}^2$ is a non-injective
covering, not a torus automorphism. Haar preservation is proved below; ergodicity
and mixing are not established by these declarations.
```lean
theorem planeCovering_left_inv (z : ℝ × ℝ) : planeCoveringInv (planeCovering z) = z
theorem planeCovering_right_inv (w : ℝ × ℝ) : planeCovering (planeCoveringInv w) = w
```

### 4.5. Madelung, BKM, and horizon interpretations

This section’s earlier draft identified the Beale–Kato–Majda criterion, a
Madelung vorticity residual, Bohm-potential/Fisher-density formulas, and a
quantum-horizon interpretation as one mechanism. That synthesis is not a
consequence of the Tier 2 or Tier 3 owners described here. In particular, the
finite-dimensional vector/stress identities and torus integral statements do
not prove a PDE blowup criterion, a quantum-to-classical limit, or divergence
of either density at a boundary. Treat the proposed identifications as open
interpretations until their exact owners, carriers, hypotheses, and connecting
maps are checked and formalized.

### 4.6. Piola Curl Adjugate Transformation & Admissible Stress Cone Equivalence

In `InfoGeometry/Canonical/NavierStokesConePiolaBridge.lean`, we backported the core algebraic engines:

1. **Piola Curl Congruence Identity**:
   ```lean
   theorem matrixAntisym_congruence (F A : Mat3 ℝ) :
       matrixAntisym (F.transpose * A * F) = F.adjugate.mulVec (matrixAntisym A)
   ```
   This is an algebraic identity for concrete $3\times3$ real matrices. It does not by itself define a spatially varying coordinate map or a PDE transformation. When $\det F = 1$:
   ```lean
   theorem adjugate_mul_eq_one_of_det_one (F : Mat3 ℝ) (hdet : F.det = 1) : F.adjugate * F = 1
   ```
   which identifies the adjugate with $F^{-1}$.

2. **Stress Cone Equivalence (Lemma 3.5)**:
   The square-root criterion $v < \operatorname{coneBound}(P, J)$ is equivalent to the displayed real inequality under the explicit hypothesis $2<v$:
   ```lean
   theorem true_cone_iff {P J v : ℝ} (hv : 2 < v) :
       (2 < P ∧ v < coneBound P J) ↔
         (v < P ∧ (v - 2) * J ^ 2 < 2 * (P - v) ^ 2)
   ```
   Separately, `stressConeMatrix2_det` identifies the determinant of a concrete
   real matrix with `stressBoundaryPoly`. These two results can be composed by
   rewriting; the owner does not add a packaged cone-to-determinant wrapper.
   ```lean
   theorem stressConeMatrix2_det (P J v : ℝ) :
       (stressConeMatrix2 P J v).det = stressBoundaryPoly P J v
   ```

3. **Conditional Algebraic Limiting Criterion (Equation 11)**:
   ```lean
   theorem equation_eleven_sufficient {a b w : ℝ} (ha : 0 < a)
       (hfirst : 0 < a - b * w)
       (hsecond : 2 * b * w + b ^ 2 / a + (a - 2) * w ^ 2 < 2) :
       ∃ p₀ : ℝ, ∀ p : ℝ, p₀ < p →
         2 < p * (1 - b * w / a) ∧ a * (1 + (b / a) ^ 2) <
           coneBound (p * (1 - b * w / a)) (p * (w + b / a))
   ```
   This is an asymptotic scalar inequality, not a Reynolds-stress estimate for a
   solution of the Navier–Stokes equations. `stressConeMatrix2` is a $2\times2$
   real matrix; no $\mathcal J_3(\mathbb O_s)$ or Peirce block is constructed here.

### 4.7. Torus Covering Dynamics, Haar Measure Invariance & Harmonic Averaging

In `InfoGeometry/Canonical/NavierStokesTorusErgodicBridge.lean`, Tier 2 formalizes:

1. **2-Torus Endomorphism from $J_g$**:
   ```lean
   theorem covering_eq_J_g_mulVec (z : Plane) :
       let v : Fin 2 → ℝ := ![z.1, z.2]
       covering z = ((J_g.mulVec v) 0, (J_g.mulVec v) 1)
   ```
   Commutes with the quotient projection to $\mathbb{T}^2 = \operatorname{UnitAddCircle}^2$:
   ```lean
   theorem quotient_covering (z : Plane) :
       quotientPoint (covering z) = torusCovering (quotientPoint z)
   ```
   The induced endomorphism is surjective but not injective: the diagonal
   half-period class is a nonzero kernel element. Every kernel coordinate is
   14-torsion, and the later explicit classification identifies the full
   kernel and its exact cardinality. Thus the map is not a torus automorphism.
   ```lean
   theorem unitAddCircle_half_ne_zero : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0
   theorem torusCovering_not_injective : ¬ Function.Injective torusCovering
   theorem torusCovering_kernel_coordinates_14_torsion (z : Torus)
       (hz : torusCovering z = 0) :
       (14 : ℕ) • z.1 = 0 ∧ (14 : ℕ) • z.2 = 0
   theorem torusCovering_kernel_eq_integer_lattice_image (z : Torus) :
       torusCovering z = 0 ↔
         ∃ m n : ℤ, z = torusKernelLatticePoint m n
   noncomputable def torusCoveringKernelEquivZMod :
       ZMod 14 ≃+ torusCovering.ker
   theorem torusCovering_kernel_card : Fintype.card torusCovering.ker = 14
   ```
   Here `torusKernelLatticePoint m n` is the adjugate of `[[3,1],[1,5]]`
   applied to `(m,n)`, divided by its determinant 14, and reduced modulo
   `ℤ²`. The additive equivalence identifies the kernel with `ZMod 14`: the
   lattice parameters reduce to `m - 3*n` modulo 14, and this proves the exact
   cardinality 14. The lattice parameterization alone does not assert
   injectivity.
2. **Haar Probability Measure Preservation & Integral Invariance**:
   ```lean
   theorem torusCovering_measurePreserving :
       MeasurePreserving torusCovering torusMeasure torusMeasure
   
   theorem integral_torusCovering_iterate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
       (f : Torus → V) (hf : Continuous f) (n : ℕ) :
       (∫ z, f (torusCovering^[n] z) ∂torusMeasure) = ∫ z, f z ∂torusMeasure
   ```
3. **Harmonic Angular Averaging (Reynolds Prefactor $1/2$)**:
   ```lean
   theorem angularMean_cos_sq_harmonic (j : ℤ) (hj : j ≠ 0) (phase : ℝ) :
       angularMean (fun θ => Real.cos ((j : ℝ) * θ + phase) ^ 2) = 1 / 2
   ```
   This is the exact mean over one angular period. It does not assert torus ergodicity,
   mixing, or a limiting statement about PDE solutions.

### 4.8. Transverse Wave Packets, Cross-Product Inversion & Reynolds Dyadic Stress

In `InfoGeometry/Canonical/NavierStokesWavePacketBridge.lean`, we formalized Tier 3:

1. **Reuse of the canonical vector carrier and transverse specialization**:
   The module now uses `Physics.ZornMatrixSU3.Vector3`'s existing `Fin 3 → ℝ`
   cross and dot products and its BAC–CAB theorem. It adds only the transverse
   consequence needed for inversion of the real cross-product map:
   ```lean
   theorem transverse_double_cross {k w : Fin 3 → ℝ}
       (htrans : dotProduct k w = 0) :
       crossProduct k (crossProduct k w) = (- dotProduct k k) • w
   ```
2. **Exact Transverse Cross-Product Inverse**:
   Under the explicit hypotheses `dotProduct k k ≠ 0` and `dotProduct k w = 0`, the vector $\vec{A} = -\|\vec{k}\|^{-2} (\vec{k} \times \vec{w})$ satisfies `k × A = w`. The real identity is not the complex Fourier-curl multiplier, which carries an additional factor of `i`:
   ```lean
   theorem transverse_cross_right_inverse {k w : Fin 3 → ℝ}
       (hk : dotProduct k k ≠ 0) (htrans : dotProduct k w = 0) :
       crossProduct k (- (dotProduct k k)⁻¹ • crossProduct k w) = w
   ```
   The owner also proves uniqueness of this inverse on the transverse plane.
3. **Rank-One Stress Operator and Variational Bound**:
   The dyadic stress acts by inner-product contraction with its generating
   velocity, annihilates
   orthogonal directions, and has the velocity as an eigenvector. Its quadratic
   form is bounded by the product of squared norms via Mathlib's finite-sum
   Cauchy–Schwarz theorem:
   ```lean
   theorem dyadicStress_mulVec (u x : Fin 3 → ℝ) :
       (dyadicStress u u).mulVec x = (dotProduct u x) • u

   theorem dyadicStress_mulVec_eq_zero_of_orthogonal (u x : Fin 3 → ℝ)
       (h : dotProduct u x = 0) : (dyadicStress u u).mulVec x = 0

   theorem dyadicStress_mulVec_eq_zero_iff_orthogonal {u x : Fin 3 → ℝ}
       (hu : u ≠ 0) :
       (dyadicStress u u).mulVec x = 0 ↔ dotProduct u x = 0

   theorem dyadicStress_mulVec_self (u : Fin 3 → ℝ) :
       (dyadicStress u u).mulVec u = dotProduct u u • u

   theorem dyadicStress_quadraticForm_le_norm_product (u x : Fin 3 → ℝ) :
       (∑ i : Fin 3, ∑ j : Fin 3,
         x i * dyadicStress u u i j * x j) ≤ dotProduct u u * dotProduct x x
   ```
   For each nonzero direction, the owner also defines the Rayleigh quotient
   on `{x : Fin 3 → ℝ // x ≠ 0}`, making the squared-norm denominator
   positive by construction. The quotient is bounded above by `dotProduct u u`
   and attains that value at `x = u` when `u ≠ 0`; therefore this value is the
   greatest element of its range. These finite-dimensional rank-one operator
   results are not PDE energy estimates.

4. **Reynolds Dyadic Stress & Trace Energy Identity**:
   ```lean
   theorem dyadicStress_trace (u : Fin 3 → ℝ) :
       Matrix.trace (dyadicStress u u) = dotProduct u u
   
   theorem harmonic_reynolds_stress (w : Fin 3 → ℝ) (j : ℤ) (hj : j ≠ 0) (phase : ℝ) :
       (fun i j_idx => angularMean
         (fun θ => dyadicStress (fun m => w m * Real.cos ((j : ℝ) * θ + phase))
                                (fun m => w m * Real.cos ((j : ℝ) * θ + phase)) i j_idx)) =
         (1 / 2 : ℝ) • dyadicStress w w
   ```

### 4.9. Conditional Profile Divergence & Extension Obstructions

In `InfoGeometry/Canonical/NavierStokesBiotSavartEnergyBridge.lean`, we formalized Tier 4:

1. **Scalar Scale & Divergent Negative Power**:
   For an abstract scale $q$ tending to zero through positive values, any negative power diverges:
   ```lean
   theorem negative_power_tendsto_atTop {ι : Type*} {l : Filter ι}
       {q : ι → ℝ} {A : ℝ} (hA : 0 < A) (hq : Tendsto q l (𝓝[>] (0 : ℝ))) :
       Tendsto (fun t => q t ^ (-A)) l atTop
   ```
2. **Conditional Profile Lower Bound & Norm Divergence**:
   Given leading profile $E > 0$ and perturbation $\operatorname{error}(t) \to 0$, any
   normed-space-valued function satisfying the displayed eventual lower bound has divergent norm.
   Applying this consequence to a PDE requires deriving that lower bound independently.
   ```lean
   theorem norm_tendsto_atTop_of_profile_lower_bound {ι V : Type*}
       [NormedAddCommGroup V] {l : Filter ι} {q error : ι → ℝ}
       {v : ι → V} {A E : ℝ} (hA : 0 < A) (hE : 0 < E)
       (hq : Tendsto q l (𝓝[>] (0 : ℝ))) (herror : Tendsto error l (𝓝 0))
       (hlower : ∀ᶠ t in l, q t ^ (-A) * (E + error t) ≤ ‖v t‖) :
       Tendsto (fun t => ‖v t‖) l atTop
   ```
3. **Conditional obstruction to boundedness and continuous extension**:
   ```lean
   theorem no_eventual_bound_of_profile {ι V : Type*}
       [NormedAddCommGroup V] {l : Filter ι} [NeBot l]
       {q error : ι → ℝ} {v : ι → V} {A E : ℝ}
       (hA : 0 < A) (hE : 0 < E)
       (hq : Tendsto q l (𝓝[>] (0 : ℝ))) (herror : Tendsto error l (𝓝 0))
       (hlower : ∀ᶠ t in l, q t ^ (-A) * (E + error t) ≤ ‖v t‖) :
       ¬ ∃ M : ℝ, ∀ᶠ t in l, ‖v t‖ ≤ M

   theorem no_continuous_extension_of_profile {ι X V : Type*}
       [TopologicalSpace X] [NormedAddCommGroup V]
       {l : Filter ι} [NeBot l] {q error : ι → ℝ} {v : ι → V}
       {path : ι → X} {endpoint : X} {A E : ℝ}
       (hA : 0 < A) (hE : 0 < E) (hq : Tendsto q l (𝓝[>] (0 : ℝ))) (herror : Tendsto error l (𝓝 0))
       (hlower : ∀ᶠ t in l, q t ^ (-A) * (E + error t) ≤ ‖v t‖)
       (hpath : Tendsto path l (𝓝 endpoint)) :
       ¬ ∃ extension : X → V, ContinuousAt extension endpoint ∧
         ∀ᶠ t in l, extension (path t) = v t
   ```
4. **Discontinuity under a stated profile bound along a convergent curve**:
   Along the formal curve $(t, \sqrt{2X(T-t)})$, the following conditional result holds.
   Its interpretation as a real parabolic radius requires a nonnegative parameter $X$:
   ```lean
   theorem not_continuousAt_concentrating_profile {V : Type*}
       [NormedAddCommGroup V] {T X A E : ℝ} {error : ℝ → ℝ}
       {field : ℝ × ℝ → V} (hA : 0 < A) (hE : 0 < E)
       (herror : Tendsto error (𝓝[<] T) (𝓝 0))
       (hlower : ∀ᶠ t in 𝓝[<] T,
         (T - t) ^ (-A) * (E + error t) ≤
           ‖field (t, Real.sqrt (2 * X * (T - t)))‖) :
       ¬ ContinuousAt field (T, (0 : ℝ))
   ```

### 4.10. Conditional Smoothness Obstructions

`NavierStokesSingularityClosure.lean` proves the following limited results:

1. A pointwise velocity norm tending to infinity forces the spatial extended-real
   `velocityC1Norm` to tend to `⊤`, and hence its limsup is `⊤`.
2. A velocity field smooth on `ℝ³ ×ˢ Ici 0` cannot have pointwise norm tending
   to infinity from below at a positive finite time.
3. The Tier 4 profile lower bound is one sufficient hypothesis for that
   smoothness obstruction.

The owner does not formalize Euler or Navier–Stokes solution predicates, prove a
BKM criterion, derive a profile lower bound from a PDE, or establish a
Millennium breakdown result. Earlier local PDE predicate structures had no
repo-owned Lean consumers; the former breakdown theorems assumed the profile
implication they purported to deliver. Those wrappers and unused models were
removed while retaining the reusable norm and continuity theorems. The PDE to
profile implication remains open debt.

### 4.7. Descartes Reflections, Cuntz-Family Compression, and Weyl Scaling
The following algebraic and analytic sectors have separate carriers. No map
connecting them to Navier–Stokes ergodicity is formalized here.

1. **Descartes Quadratic Form & Coordinate Replacement Maps**:
   - Curvatures $k \in \mathbb{R}^4$ satisfy the Descartes quadratic form:
     $$Q_D(k) = 2(k_1^2 + k_2^2 + k_3^2 + k_4^2) - (k_1 + k_2 + k_3 + k_4)^2$$
   - Four coordinate replacement maps are involutions and preserve $Q_D$; a matrix-group presentation is not part of this owner:
     ```lean
     theorem descartesForm_soddyReflect4 (q : CurvatureQuadruple R) :
         descartesForm (soddyReflect4 q) = descartesForm q
     ```
   - Dual kissing curvature sum rule: $k_4 + (S_4 k)_4 = 2(k_1 + k_2 + k_3)$.
   - Exact Descartes discriminant identity:
     $$(k_4 - (k_1 + k_2 + k_3))^2 = 4(k_1 k_2 + k_2 k_3 + k_3 k_1) + Q_D(k)$$

2. **Algebraic Cuntz-Family Compression**:
   - Ring elements and designated partners satisfy $S_i^* S_j = \delta_{ij}$ and $\sum_i S_i S_i^* = 1$; the partner notation is not induced by a `StarRing` involution.
   - The normalized weighted compression $\Phi_w(x) = \sum_i w_i \cdot (S_i^* x S_i)$ is additive and unital. The weights have no order or nonnegativity assumptions:
     ```lean
     theorem cuntzMarkovStep_one (C : CuntzGenerators d A) (w : MarkovWeights d R) :
         cuntzMarkovStep C w 1 = 1
     ```
   - Cylinder compression identity:
     ```lean
     theorem cuntzMarkovStep_cylinder (C : CuntzGenerators d A) (w : MarkovWeights d R) (j : Fin d) (y : A) :
         cuntzMarkovStep C w (C.S j * y * C.S_star j) = w.p j • y
     ```

3. **Scalar Weyl Scaling & Logarithmic Limit**:
   - Weyl scale factor $\mathcal{W}_\alpha(\sigma) = e^{\alpha \sigma}$ with abelian group law $\mathcal{W}_\alpha(\sigma_1 + \sigma_2) = \mathcal{W}_\alpha(\sigma_1) \mathcal{W}_\alpha(\sigma_2)$.
   - Self-similar horizon field $\sigma(t) = -\ln(T^* - t) \to \infty$ as $t \to T^{*-}$.
   - Exact scaling recovery along horizon: $\mathcal{W}_\alpha(\sigma(t)) = (T^* - t)^{-\alpha} \to \infty$:
     ```lean
     theorem weylScale_horizon_tendsto_atTop (T α : ℝ) (hα : 0 < α) :
         Tendsto (fun t => weylScale α (dilatonHorizonField T t)) (𝓝[<] T) atTop
     ```

4. **Square-Zero Algebra Elements**:
   - Elements `Q,K` in an associative ring satisfy `Q² = K² = 0`.
   - With `H = QK + KQ`, the direct commutation consequences are proved separately:
     `[Q,H] = 0` from `Q² = 0` and `[K,H] = 0` from `K² = 0`.
   - The carrier has no parity grading, so these are square-zero algebra identities rather than a formal supersymmetry representation.

The Cuntz-Markov compression has an additional additivity law in its operator
argument. Its weights are normalized algebraically; no nonnegativity or
positivity-preservation conclusion follows from the current hypotheses.

---

## 5. Owner-level theorem audit

`NavierStokesWavePacketBridge.lean` exposes its individual finite-dimensional
results directly. The former conjunction called
`certified_navier_stokes_wave_packet_bridge` only restated those results and has
been removed; the axiom audit now prints the underlying identities, exact
harmonic mean, stress operator action, eigenvector and kernel results, and the
variational quadratic-form bound. The module proves no Euler existence or
blowup theorem.

The Tier 2 torus bundle summary has likewise been removed in favor of auditing
its individual covering, noninjectivity, Haar-preservation, integral-invariance,
and harmonic-mean theorems. These are not ergodicity or mixing results. The
Tier 4 certificate bundle has also been removed; its individual conditional
limit and extension-obstruction theorems remain, and the axiom audit names them
directly. Tier 6’s synthesis bundle was removed and its individual owners are audited directly. Its algebraic scope is limited as described above; no bridge from these results to Navier–Stokes ergodicity is established. Tier 1 and the whole-repository surface remain outside this work; no whole-repository build or axiom audit is implied here.


