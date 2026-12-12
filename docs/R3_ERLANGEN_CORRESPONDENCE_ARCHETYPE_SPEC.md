# R3 Specification: Erlangen Correspondence Stack — GNS Colimits, $\mathbb{Z}_2$-Graded Koszul Tensors, Bimodule Fusion, and Standard Form Right Actions

Status: `[qms_document_draft]` (M1 pure-math archetype specification; Lean modules scheduled in Milestones M4–M6)  
Document ID: `SPEC-R3-ERLANGEN-CORRESPONDENCES`  
QMS Governing SOP: `docs/ALCHEMICAL_QMS_SOP.md` (`QMS-SOP-ALC-001` v4.1)  
Baseline Commit: `7b9fd02f0956bf547112409fd73c5d30a04e8b64`  
Toolchain Fingerprint: `Lean v4.34.1`, `Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612`  
Literature Provenance Ledger: `docs/OPERATOR_ALGEBRA_LITERATURE_PROVENANCE.md`  
Upstream Spec Siblings: `docs/R3_CLIFFORD_TOWERS_AND_INVARIANCE_SPEC.md`, `docs/black_books_refactor/22_the_erlangen_commutant.md`, `docs/TOMITA_TAKESAKI_MULTI_RUN_ROADMAP.md`

---

## 1. Scope, Feature Mapping (`E1`, `E2`, `E3a`, `E3b`), and QMS §3.5 Language Control

### 1.1 Purpose

This specification translates the inductive-limit GNS, $\mathbb{Z}_2$-graded tensor product, von Neumann correspondence / Connes fusion, and Tomita–Takesaki standard-form literature into formal pure-mathematics archetypes and Lean 4 target contracts for **Requirement R3**. In accordance with Erlangen symmetry-commutant hierarchy (`22_the_erlangen_commutant.md`) and QMS §3.5, it keeps three distinct mathematical layers strictly separated:

1. **`E1` — GNS Representations & Directed-System Hilbert Colimits**: Single-algebra GNS on completions of $A / N_\varphi$ (`ColimitGNS` ↔ `PositiveLinearMap.PreGNS` / `GNS`), vs. directed systems of $*$/$C^*$-algebras $(A_i, \iota_{ij})$ equipped with **explicit state-preserving compatibility embeddings** $\varphi_j \circ \iota_{ij} = \varphi_i$, induced stage isometries $V_{ij} : H_{\varphi_i} \to H_{\varphi_j}$, completed Hilbert colimit `GNSHilbertColimit`, and **explicit density & completion hypotheses** yielding the unitary equivalence `GNSHilbertColimit ≃ₗᵢ[ℂ] H_{φ_∞}` and limit representation $\pi_\infty$.
2. **`E2` — $\mathbb{Z}_2$-Graded Koszul Tensor Products & $Cl(1,1)$**: General `ZMod 2`-graded algebra and $*$-algebra tensor product $A \mathbin{\widehat{\otimes}}_R B$ (building natively on Mathlib's `GradedTensorProduct R 𝒜 ℬ`, `𝒜 ᵍ⊗[R] ℬ`), enforcing the Koszul sign $(a \mathbin{\widehat{\otimes}} b)(a' \mathbin{\widehat{\otimes}} b') = (-1)^{|b||a'|}(a a' \mathbin{\widehat{\otimes}} b b')$ and Koszul-signed involution $(a \mathbin{\widehat{\otimes}} b)^* = (-1)^{|a||b|}(a^* \mathbin{\widehat{\otimes}} b^*)$, warning on graded $C^*$-norms, and equipping graded stages such as $Cl(1,1)$ (`Cl(1,1) ⊠ A ≃ M_2(A)`) with explicit representations and bimodule actions.
3. **`E3a` — $A$-$B$ Bimodules / Correspondences, Connes Fusion & Morita Equivalence**: Correspondences ${}_A \mathcal{H}_B$ (commuting normal left $A$- and right $B$-actions) oriented as **arrows $B \to A$**, composition via relative tensor product $\mathcal{H} \boxtimes_B \mathcal{K}$ (weight/bounded-vector data + weight independence), the bicategory `[W*]` of correspondences vs. **invertible** correspondences (Morita equivalences).
4. **`E3b` — Explicit Right-Action Supply (Tracial Multiplication vs. Standard Form $J M J = M'$)**: Constructing commuting right actions via either (i) tracial right multiplication (`rightMulMapGNS`, strictly requiring traciality for boundedness without modular rescaling) or (ii) Haagerup's Tomita–Takesaki standard form $(M, H, J, P)$ with self-dual cone $P$ and modular conjugation $J M J = M'$ yielding $\xi \cdot b := J b^* J \xi$.

### 1.2 Feature-to-Owner Mapping Table

Existing repository anchors marked `[READ-ONLY MODIFIED]` (`M` in the current worktree) MUST NOT be modified by M4–M6 workers; new modules import and extend them.

| Feature | Pure-Math Role | Milestone | Existing Lean 4 Anchor(s) | New Lean 4 Target(s) |
|---|---|---|---|---|
| **E1** | GNS quotient $A / N_\varphi$, directed systems with $\varphi_j \circ \iota_{ij} = \varphi_i$, Hilbert colimit `GNSHilbertColimit`, dense-cocone unitary equivalence `≃ₗᵢ[ℂ] Ω.functional.GNS` | M4 | `InfoGeometry/Canonical/CStarAlgebraStateColimit.lean` (`M`, read-only); `InfoGeometry/OperatorAlgebra/GNSMathlibBridge.lean` (`M`, read-only); `InfoGeometry/Canonical/FilteredGNSHilbertColimit.lean` (`M`, read-only); `FilteredGNSTailRepresentation.lean`; `FilteredGNSAlgebraicColimitRepresentation.lean`; `FilteredGNSColimitRepresentation.lean`; `FilteredGNSRepresentedRangeCompletion.lean`; `FilteredGNSVacuumState.lean`; `InfoGeometry/Modular/ColimitGNS.lean` | `InfoGeometry/Canonical/GNSColimitRepresentation.lean` |
| **E2** | General `ZMod 2`-graded Koszul tensor product `A ⊠[R] B`, total `GradedAlgebra` & Koszul `StarRing`, graded $C^*$-norm caveats, explicit `Cl(1,1)` / tower representations & bimodule actions | M5 | Mathlib `GradedTensorProduct` (`Mathlib.LinearAlgebra.TensorProduct.Graded.Internal`); `InfoGeometry/Clifford/Cl11Matrix.lean`; `InfoGeometry/Algebra/Cl11Fermions.lean`; `InfoGeometry/Clifford/Cl11GradedMorita.lean`; `InfoGeometry/Clifford/Cl11GradedTensorMorita.lean`; `InfoGeometry/Algebra/FiniteSuperTensorKoszul.lean` | `InfoGeometry/Algebra/Z2GradedKoszulTensor.lean` |
| **E3a** | $A$-$B$ correspondences (${}_A \mathcal{H}_B : B \to A$), relative tensor product / Connes fusion $\mathcal{H} \boxtimes_B \mathcal{K}$, bicategory laws vs. invertible Morita equivalences | M6 | `InfoGeometry/Canonical/Cl11MoritaNeutralStabilization.lean` (algebraic ring `MoritaEquivalence`); Mathlib `MoritaEquivalence` (`Mathlib.RingTheory.Morita.Basic`) & `VonNeumannAlgebra` | `InfoGeometry/OperatorAlgebra/BimoduleCorrespondence.lean` |
| **E3b** | Right-action constructors via (i) tracial `rightMulMapGNS` (+ commutation & anti-multiplicativity) and (ii) Tomita–Takesaki standard form $(M, H, J, P)$ with $J M J = M'$ and $\xi \cdot b = J b^* J \xi$ | M6 | `InfoGeometry/OperatorAlgebra/TracialGNSRightMultiplication.lean`; `InfoGeometry/Modular/TomitaCommutantDuality.lean`; `InfoGeometry/Modular/ComplexMatrixTomitaDuality.lean`; `InfoGeometry/Canonical/ComplexMatrixTomitaCommutantDuality.lean` (`M`, read-only); `InfoGeometry/Canonical/StandardFormCore.lean` (real doubled-space seed only) | `InfoGeometry/OperatorAlgebra/BimoduleCorrespondence.lean` |

### 1.3 QMS §3.5 Colimit & Completion Language Control

| Scope Tag | Mathematical Meaning in R3 | Lean 4 Domain |
|---|---|---|
| `finite stage` | Single algebra $(A, \varphi)$, single $M_n(\mathbb{C})$ matrix Tomita duality, single $Cl(1,1)$ stage or $4 \times 4$ `1|1 ⊗ 1|1` tensor | `ColimitGNS`, `GNSMathlibBridge`, `ComplexMatrixTomitaDuality`, `Cl11Matrix`, `FiniteSuperTensorKoszul` |
| `algebraic direct limit` | Uncompleted algebraic `DirectLimit` / `AlgebraicStarDirectLimit` / `GNSModuleColimit` / algebraic balanced tensor $H \otimes_B^{\mathrm{alg}} K$ / algebraic Koszul `𝒜 ᵍ⊗[R] ℬ` | `FilteredStarAlgebraDirectLimit`, `FilteredGNSColimitRepresentation`, `Z2GradedKoszulTensor` |
| `analytic or topological completion` | Explicit `UniformSpace.Completion` / `HilbertSpace` completion (`GNSHilbertColimit`, `f.GNS`, `representedCStarClosure`, Connes fusion completion $\mathcal{H} \boxtimes_B \mathcal{K}$) **under stated density & boundedness hypotheses** | `FilteredGNSHilbertColimit`, `GNSColimitRepresentation`, `BimoduleCorrespondence` |
| `open debt (BUCKET 3)` | General infinite-dimensional Tomita polar decomposition $\overline{S_0} = J \Delta^{1/2}$ from scratch (`sorce_2309_16762`), or general $C^*$-norm lattice on `𝒜 ᵍ⊗[ℂ] ℬ` beyond spatial/maximal norms (`crismale_rossi_zurlo_2112_03988`) | Explicitly isolated in §8 Ledger |

---

## 2. Formal Intent Envelopes (`ALCHEMICAL_QMS_SOP.md` §3.6)

### 2.1 `r3-e1-gns-colimit-representation` (`E1`, M4)

```json
{
  "concept_id": "r3-e1-gns-colimit-representation",
  "source_text": "Bridge ColimitGNS (A/N_phi) to Mathlib PositiveLinearMap.GNS, formalize directed systems with explicit state-preserving transition maps phi_j o iota_ij = phi_i, and prove GNSHilbertColimit unitary equivalence with Omega.functional.GNS under explicit density and completion hypotheses.",
  "intake_classification": "theorem-bearing",
  "classification": "GNS quotient bridge and directed-system Hilbert colimit representation",
  "mathematical_domain": ["GNS construction", "inductive limits of C*-algebras", "Hilbert space colimits"],
  "target_status": "theorem-backed",
  "risk_level": "R3",
  "allowed_imports": [
    "InfoGeometry.Canonical.CStarAlgebraStateColimit",
    "InfoGeometry.OperatorAlgebra.GNSMathlibBridge",
    "InfoGeometry.Canonical.FilteredGNSHilbertColimit",
    "InfoGeometry.Canonical.FilteredGNSAlgebraicColimitRepresentation",
    "InfoGeometry.Canonical.FilteredGNSColimitRepresentation",
    "InfoGeometry.Canonical.FilteredGNSVacuumReadback",
    "InfoGeometry.Canonical.FilteredGNSVacuumState",
    "InfoGeometry.Modular.ColimitGNS"
  ],
  "non_theorem_claims": [
    "Directed-system maps that fail phi_j o iota_ij = phi_i do NOT induce isometric embeddings V_ij : H_{phi_i} -> H_{phi_j}",
    "An arbitrary StarInductiveCocone (Ainf, cocone, Omega) does NOT yield GNSHilbertColimit =_li H_{phi_inf} without explicit density of the stage union in Ainf (or in Omega.functional.GNS) and completeness",
    "Aiello-Guido-Isola (2102.05392) concerns spectral triples on irreversible C*-dynamical systems, NOT inductive-limit GNS"
  ],
  "formal_objects": [
    "colimitGNS_equiv_preGNS",
    "stageGNSIsometry",
    "DenseCoconeGNSData",
    "gnsHilbertColimitEquivCoconeGNS",
    "gnsHilbertColimitEquivCoconeGNS_intertwines_rep",
    "gnsHilbertColimitEquivCoconeGNS_cyclicVector"
  ],
  "acceptance_theorems": [
    "colimitGNS_inner_eq_preGNS",
    "gnsStageIsometry_norm_eq",
    "gnsHilbertColimitEquivCoconeGNS_apply_stage",
    "gnsHilbertColimitEquivCoconeGNS_intertwines_algebraicColimit",
    "gnsHilbertColimitEquivCoconeGNS_state_recovery"
  ]
}
```

### 2.2 `r3-e2-z2-graded-koszul-tensor` (`E2`, M5)

```json
{
  "concept_id": "r3-e2-z2-graded-koszul-tensor",
  "source_text": "Equip Mathlib GradedTensorProduct (ZMod 2) with total ZMod 2 GradedAlgebra structure, Koszul-signed StarRing/StarAlgebra satisfying (a x_hat b)* = (-1)^(|a||b|)(a* x_hat b*), graded C*-norm compatibility notes, and explicit Cl(1,1) and graded-tower representations/bimodule actions.",
  "intake_classification": "theorem-bearing",
  "classification": "Z_2-graded Koszul tensor product star-algebra and Cl(1,1) graded representations",
  "mathematical_domain": ["Z_2-graded algebras", "Koszul sign rule", "Cl(1,1)", "Fermi tensor products"],
  "target_status": "theorem-backed",
  "risk_level": "R3",
  "allowed_imports": [
    "Mathlib.LinearAlgebra.TensorProduct.Graded.Internal",
    "InfoGeometry.Clifford.Cl11Matrix",
    "InfoGeometry.Algebra.Cl11Fermions",
    "InfoGeometry.Clifford.Cl11GradedMorita",
    "InfoGeometry.Clifford.Cl11GradedTensorMorita",
    "InfoGeometry.Algebra.FiniteSuperTensorKoszul"
  ],
  "non_theorem_claims": [
    "Untwisted tensor product A otimes B is NOT isomorphic as an algebra to the Koszul-signed product A x_hat B in general",
    "Naive star (a x_hat b)* = a* x_hat b* without the (-1)^(|a||b|) sign FAILS (xy)* = y* x* on odd-odd elements",
    "Algebraic Koszul tensor product does NOT automatically carry a unique C*-norm without grading-compatibility / nuclearity hypotheses (Crismale-Rossi-Zurlo 2112.03988)"
  ],
  "formal_objects": [
    "Z2GradedStarAlgebra",
    "KoszulTensorProduct",
    "koszulMul_homogeneous",
    "koszulStar_homogeneous",
    "instGradedAlgebraKoszulTensor",
    "instStarRingKoszulTensor",
    "cl11KoszulBimoduleAction",
    "gradedTensorTowerStageAction"
  ],
  "acceptance_theorems": [
    "koszulTensor_mul_tmul_homogeneous",
    "koszulTensor_star_mul",
    "koszulTensor_star_involutive",
    "cl11_koszulTensor_equiv_matrix2",
    "cl11_graded_bimodule_supercommute"
  ]
}
```

### 2.3 `r3-e3-bimodule-correspondence-standard-form` (`E3a`, `E3b`, M6)

```json
{
  "concept_id": "r3-e3-bimodule-correspondence-standard-form",
  "source_text": "Formalize A-B correspondences (arrows B -> A) with commuting left A- and right B-actions, relative tensor composition H x_B K, bicategory laws vs invertible Morita equivalences, and explicit right-action constructors via tracial right multiplication and Tomita-Takesaki standard form (M, H, J, P) with J M J = M'.",
  "intake_classification": "theorem-bearing",
  "classification": "operator-algebra correspondences, Connes fusion, Morita equivalence, and standard-form right actions",
  "mathematical_domain": ["von Neumann correspondences", "Connes fusion", "Morita equivalence", "Tomita-Takesaki standard form"],
  "target_status": "theorem-backed",
  "risk_level": "R4",
  "allowed_imports": [
    "Mathlib.Analysis.VonNeumannAlgebra.Basic",
    "Mathlib.RingTheory.Morita.Basic",
    "InfoGeometry.OperatorAlgebra.TracialGNSRightMultiplication",
    "InfoGeometry.Canonical.Cl11MoritaNeutralStabilization",
    "InfoGeometry.Modular.TomitaCommutantDuality",
    "InfoGeometry.Modular.ComplexMatrixTomitaDuality",
    "InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality",
    "InfoGeometry.Canonical.StandardFormCore"
  ],
  "non_theorem_claims": [
    "Without traciality (or modular rescaling), right multiplication x -> x b on A/N_phi is NOT guaranteed well-defined or bounded on L^2(A, phi)",
    "General A-B correspondences (including UCP/Paschke dilations) are NOT invertible Morita equivalences",
    "StandardFormCore (real doubled-space H oplus H Cl(1,1) seed) and ComplexMatrixTomitaCommutantDuality (finite M_n(C)) do NOT prove Haagerup's infinite-dimensional standard form existence theorem from scratch"
  ],
  "formal_objects": [
    "StarAlgCorrespondence",
    "VNaCorrespondence",
    "RelativeTensorAlgebraic",
    "ConnesFusionPackage",
    "CorrespondenceMoritaEquivalence",
    "tracialGNS_identityCorrespondence",
    "HaagerupStandardForm",
    "standardForm_rightAction",
    "standardForm_identityCorrespondence"
  ],
  "acceptance_theorems": [
    "tracial_left_right_commute",
    "tracial_right_anti_mul",
    "standardForm_rightAction_anti_mul",
    "standardForm_rightAction_commutes_left",
    "standardForm_rightAction_star_adjoint",
    "invertible_correspondence_implies_commutant_iso"
  ]
}
```

---

## 3. Archetype `E1`: GNS Spaces and Directed-System Hilbert Colimits

*Primary-source grounding*: `takeda_1955` (§1 `Thm. 1`, `Thm. 2`; §4 `Lem. 1`, `Lem. 2`, `Thm. 7`), `parzygnat_1609_08975` (§1–§3), `singh_peperko_2601_00717` (§1–§3 `Thm. STT`), `westerbaan_1603_04353` (§1–§3). Note that `aiello_guido_isola_2102_05392` is **excluded** from `E1` mathematical grounding as it treats spectral triples for irreversible $C^*$-dynamical systems.

### 3.1 Single-Algebra GNS on $A / N_\varphi$ and Mathlib Bridge

- **Data**: Unital $*$-algebra / $C^*$-algebra $A$ over $\mathbb{C}$ and a **state** $\varphi : A \to \mathbb{C}$ (linear, $\varphi(a^* a) \ge 0$ for all $a \in A$, $\varphi(1) = 1$).
- **Gelfand Ideal (`N_φ`)**: $N_\varphi := \{a \in A \mid \varphi(a^* a) = 0\}$. By Cauchy–Schwarz $|\varphi(b^* a)|^2 \le \varphi(b^* b)\varphi(a^* a)$, $N_\varphi$ is a left ideal of $A$ (`ColimitGNS.gnsNullSubmodule`).
- **Pre-Hilbert Quotient & Completion**:
  - $A / N_\varphi$ carries the well-defined positive-definite inner product $\langle [a], [b] \rangle := \varphi(a^* b)$ (with Mathlib's linearity convention in the second slot: $\langle [a], [b] \rangle = \varphi(a^* b)$, vs. `ColimitGNS`'s convention — `M4` must align inner-product slot orientation explicitly!).
  - Completion $H_\varphi := \overline{A / N_\varphi}$ (`PositiveLinearMap.GNS`), cyclic vector $\Omega_\varphi := [1] \in H_\varphi$, and $*$-representation $\pi_\varphi : A \to B(H_\varphi)$ extending $\pi_\varphi(a)[b] := [ab]$ (bounded when $A$ is a $C^*$-algebra since $\varphi(b^* a^* a b) \le \|a\|^2 \varphi(b^* b)$).
  - **State Recovery**: $\langle \Omega_\varphi, \pi_\varphi(a)\Omega_\varphi \rangle = \varphi(a)$ (`GNSMathlibBridge.cyclicVector_inner_gnsStarAlgHom`).

### 3.2 Directed Systems with Explicit State-Preserving Compatibility Maps

- **Directed System (`CStarAlgebraStateColimit.ContinuousStarInductiveSystem`)**:
  - Directed preorder $(I, \le)$ (`[Preorder I] [Nonempty I] [IsDirectedOrder I]`).
  - $C^*$-algebras $(A_i)_{i \in I}$ and unital $*$-homomorphisms $\iota_{ij} : A_i \to^\star A_j$ ($i \le j$) with $\iota_{ii} = \mathrm{id}$ and $\iota_{jk} \circ \iota_{ij} = \iota_{ik}$.
- **Mandatory State-Preserving Compatibility (`CompatibleStateFamily`)**:
  $$\varphi_j \circ \iota_{ij} = \varphi_i \qquad (\forall i \le j).$$
  - *Why mandatory*: Without $\varphi_j \circ \iota_{ij} = \varphi_i$, $\iota_{ij}$ does not preserve $N_{\varphi_i}$ into $N_{\varphi_j}$ or preserve norms $\|[a]_i\|_{\varphi_i}^2 = \varphi_i(a^* a)$.
- **Induced Stage Isometries (`FilteredGNSHilbertColimit`)**:
  - Each compatible pair $(i \le j)$ induces a unique linear isometry $V_{ij} : H_{\varphi_i} \to_{\mathrm{iso}} H_{\varphi_j}$ extending $[a]_i \mapsto [\iota_{ij}(a)]_j$, preserving cyclic vectors ($V_{ij}\Omega_i = \Omega_j$) and intertwining representations:
    $$\pi_j(\iota_{ij}(a))\, V_{ij} = V_{ij}\, \pi_i(a) \qquad (\forall a \in A_i).$$
  - *Parzygnat (`1609.08975` §3) formulation*: State-preserving $*$-homomorphisms $(A_i, \varphi_i) \to (A_j, \varphi_j)$ map functorially to pointed isometric intertwiners $(H_i, \pi_i, \Omega_i) \to (H_j, \pi_j, \Omega_j)$.

### 3.3 Hilbert-Space Colimit vs. Limit-Algebra GNS Under Explicit Density & Completion Hypotheses

- **Existing Anchors**: `FilteredGNSHilbertColimit` constructs the completed Hilbert-space colimit `GNSHilbertColimit Stage sys ω` (`CompleteSpace`, `gnsStageToHilbertColimit : GNSStage i →ₗᵢ[ℂ] GNSHilbertColimit`, `dense_iUnion_range_gnsStageToHilbertColimit`), and `FilteredGNSAlgebraicColimitRepresentation` constructs `algebraicColimitGNSRepresentation : AlgebraicStarDirectLimit →⋆ₐ[ℂ] (GNSHilbertColimit →L[ℂ] GNSHilbertColimit)`.
- **Theorem (`M4` Target — Dense-Cocone Unitary Equivalence, Takeda 1955 §1 Thms. 1–2 & §4 Lem. 1)**:
  Let $(A_\infty, \{\iota_{i\infty}\}_{i \in I}, \varphi_\infty)$ be a `StarInductiveCocone` (so $\varphi_\infty \circ \iota_{i\infty} = \varphi_i$ for all $i \in I$). Under the **explicit density and completion hypotheses**:
  1. *(Algebraic/vector density)* Either $\bigcup_{i \in I} \iota_{i\infty}(A_i)$ is norm-dense in the $C^*$-algebra $A_\infty$ (Takeda's $C^*$-inductive limit), OR the image of $\bigcup_{i \in I} V_{i\infty}(H_{\varphi_i})$ is dense in $H_{\varphi_\infty}$ (`Dense (⋃ i, Set.range (coconeGNSIsometry i))`);
  2. *(Completeness)* $H_{\varphi_\infty}$ and `GNSHilbertColimit` are complete Hilbert spaces (`CompleteSpace`);
  3. *(Boundedness — automatic for $C^*$-algebras)* $\|\pi_\infty(x)\| \le \|x\|$ so stage operators extend continuously;

  there exists a **unique unitary equivalence (linear isometric equivalence)**
  $$U : \mathrm{GNSHilbertColimit}\ \simeq_{\mathrm{li}}[\mathbb{C}]\ H_{\varphi_\infty}$$
  such that:
  - $U \circ V_{i,\mathrm{colim}} = V_{i\infty}$ for all $i \in I$,
  - $U(\Omega_{\mathrm{colim}}) = \Omega_{\varphi_\infty}$,
  - $U\, \pi_{\mathrm{colim}}(x)\, U^* = \pi_{\varphi_\infty}(\mathrm{cocone}(x))$ for all $x \in \varinjlim_{\mathrm{alg}} A_i$ (and on $A_\infty$ by continuous extension when $\bigcup_i \iota_{i\infty}(A_i)$ is dense in $A_\infty$).

---

## 4. Archetype `E2`: $\mathbb{Z}_2$-Graded Koszul Tensor Products and $Cl(1,1)$ Actions

*Primary-source grounding*: `crismale_rossi_zurlo_2112_03988` (§2 eq. `\label{prstc}`, `Lem. extension`, `Prop. affine`; §3–§4 `Thm. minimal`), `crismale_duvenhage_fidaleo_2010_07296` (§1–§2), `mosna_miralles_vaz_0212020` (§1–§3), plus Mathlib `Mathlib.LinearAlgebra.TensorProduct.Graded.Internal` and `Clifford/Cl11GradedTensorMorita.lean`.

### 4.1 General $\mathbb{Z}_2$-Graded $*$-Algebras and the Koszul Sign Rule

- **Carriers**: $\mathbb{Z}_2$-graded $R$-algebras $A = A_0 \oplus A_1$, $B = B_0 \oplus B_1$ (equivalently when `Invertible (2 : R)` an involutive grading automorphism $\theta_A$ with $\theta_A|_{A_0} = \mathrm{id}$, $\theta_A|_{A_1} = -\mathrm{id}$, `Crismale–Rossi–Zurlo` §2). In the $*$-algebra setting over $\mathbb{C}$ or $\mathbb{R}$, $\theta_A(a^*) = \theta_A(a)^*$, i.e., $(A_k)^* = A_k$ for $k \in \mathbb{Z}_2$.
- **Koszul-Signed Multiplication (`Mathlib.LinearAlgebra.TensorProduct.Graded.Internal`, `crismale_rossi_zurlo_2112_03988` eq. `\label{prstc}`)**:
  On the underlying $R$-module $A \otimes_R B$ (`𝒜 ᵍ⊗[R] ℬ`), for homogeneous elements $a, a' \in A$ and $b, b' \in B$ of degrees $|a|, |a'|, |b|, |b'| \in \{0, 1\} = \mathbb{Z}_2$:
  $$(a \mathbin{\widehat{\otimes}} b)(a' \mathbin{\widehat{\otimes}} b') := (-1)^{|b||a'|}\, (a a' \mathbin{\widehat{\otimes}} b b').$$
  - Total $\mathbb{Z}_2$-grading: $(A \mathbin{\widehat{\otimes}} B)_0 = (A_0 \otimes B_0) \oplus (A_1 \otimes B_1)$, $(A \mathbin{\widehat{\otimes}} B)_1 = (A_0 \otimes B_1) \oplus (A_1 \otimes B_0)$, with $\theta_{A \mathbin{\widehat{\otimes}} B} = \theta_A \otimes \theta_B$.
- **Koszul-Signed Involution (`crismale_rossi_zurlo_2112_03988` eq. `\label{prstc}`)**:
  $$(a \mathbin{\widehat{\otimes}} b)^* := (-1)^{|a||b|}\, (a^* \mathbin{\widehat{\otimes}} b^*).$$
  - *Verification of anti-multiplicativity*: For homogeneous $x = a \mathbin{\widehat{\otimes}} b$ and $y = a' \mathbin{\widehat{\otimes}} b'$, $(xy)^* = (-1)^{|b||a'| + (|a|+|a'|)(|b|+|b'|)} ((a')^* a^* \mathbin{\widehat{\otimes}} (b')^* b^*) = y^* x^*$, because $|b||a'| + (|a|+|a'|)(|b|+|b'|) \equiv |a||b| + |a'||b'| + |b'||a| \pmod 2$.
  - *Warning*: Dropping $(-1)^{|a||b|}$ in $(a \mathbin{\widehat{\otimes}} b)^*$ breaks $(xy)^* = y^* x^*$ on odd-odd terms (`non_theorem_claims`).
- **Graded $C^*$-Norms Warning (`crismale_rossi_zurlo_2112_03988` §1, §4 `Thm. minimal`)**:
  - A $C^*$-norm $\|\cdot\|$ on the algebraic Fermi product $A \mathbin{\widehat{\otimes}} B$ is *compatible* if the product grading $\theta_A \mathbin{\widehat{\otimes}} \theta_B$ extends continuously to the completion.
  - Product states $\psi_{\varphi_1, \varphi_2}(a \mathbin{\widehat{\otimes}} b) = \varphi_1(a)\varphi_2(b)$ are states on $A \mathbin{\widehat{\otimes}} B$ when at least one of $\varphi_1, \varphi_2$ is **even** ($\varphi_i \circ \theta_i = \varphi_i$, `CDF 2010.07296` §2). Under compatible norms, the spatial norm is minimal (`2112.03988` Thm. `minimal`).

### 4.2 Explicit $Cl(1,1)$ Representations and Graded Bimodule Actions

1. **Concrete $Cl(1,1)$ Grading & Matrix Representation (`Cl11Matrix`, `Cl11GradedMorita`, `Cl11Fermions`)**:
   - $Cl(1,1) \cong M_2(\mathbb{R})$ (`cl11EquivMat`, `cl11StandardEquiv`), with CAR fermion generators $b, b^\dagger$ (`Cl11Fermions`: $b^2 = (b^\dagger)^2 = 0$, $b b^\dagger + b^\dagger b = 1$) and diagonal parity grading $\theta_{\mathrm{diag}}(X) = \sigma_3 X \sigma_3$ (`involutionGrading`).
2. **Graded Stabilization $Cl(1,1) \mathbin{\widehat{\otimes}} A \cong M_2(A)$ (`Cl11GradedTensorMorita`)**:
   - Via `head(m) = m ⊗ 1` and Koszul-twisted `tail(a) = diag(a, θ_A(a))` (`head_tail_supercommute`), `tensorMatrixEquiv` gives an algebra isomorphism
     $$Cl(1,1) \mathbin{\widehat{\otimes}}_{\mathbb{R}} A \xrightarrow{\sim} M_2(A),$$
     carrying the Koszul tensor product into explicit $2 \times 2$ block bimodule actions on $A^{\oplus 2}$ (where odd generators of $Cl(1,1)$ flip parity blocks and multiply by $\theta_A$ on the lower block).
3. **Graded Tensor Towers (`M5` target `Z2GradedKoszulTensor.lean`)**:
   - Iterated Koszul products $A^{\mathbin{\widehat{\otimes}} n}$ carry explicit graded $Cl(1,1)$-module / $Cl(1,1)^{\mathbin{\widehat{\otimes}} n}$-bimodule actions respecting parity-twisted embeddings (`BondCoherence` warning from `SplitCliffordMatrixLimitSoldering`: naive untwisted recursive embedding `gradedTensorSuccessor_not_algHom` fails multiplicativity unless parity-twisted!).

---

## 5. Archetype `E3a` & `E3b`: Bimodule Correspondences, Connes Fusion, Morita Equivalence, and Right-Action Constructors

*Primary-source grounding*: `sherman_math_0301061` (§1–§4 `Prop. T:corresp`, `Thm. T:precten`), `brouwer_math_0301353` (§2–§3 `Prop.` bicategory `[W*]`, invertible Morita equivalences), `bartels_douglas_henriques_1110_5671` (§1–§2), `haagerup_1975_standard_form` (Intro. axioms (1)–(4), §1 `Thm. 1.1`, `Rem. 1.2`), `sorce_2309_16762` (§1–§3 `Thm. thm:tomita`, `Cor. cor:tomitas-theorem`).

### 5.1 `E3a` — $A$-$B$ Bimodules / Correspondences, Connes Fusion, and Morita Equivalence

1. **Definition (`A`-`B` Correspondence as an Arrow $B \to A$, `brouwer_math_0301353` §3, `bdh_1110_5671` §1)**:
   - Let $A, B$ be $*$-algebras / von Neumann algebras. An **$A$-$B$ correspondence** ${}_A \mathcal{H}_B$ (viewed as a 1-morphism $B \to A$) consists of a Hilbert space (or module) $\mathcal{H}$ equipped with:
     - a unital normal $*$-representation $\pi_L : A \to B(\mathcal{H})$ (`a ⋅ ξ`),
     - a unital normal $*$-anti-representation $\pi_R : B \to B(\mathcal{H})$ (`ξ ⋅ b`, equivalently a unital normal $*$-homomorphism $B^{\mathrm{op}} \to B(\mathcal{H})$),
     - satisfying **left-right commutation**:
       $$(a \cdot \xi) \cdot b = a \cdot (\xi \cdot b) \qquad (\forall a \in A, b \in B, \xi \in \mathcal{H}),$$
       i.e., $\pi_R(B) \subseteq \pi_L(A)'$ (`SMulCommClass`).
   - **2-Morphisms**: Bounded $A$-$B$-bilinear intertwiners $T \in B(\mathcal{H}_1, \mathcal{H}_2)$ with $T(a \cdot \xi \cdot b) = a \cdot T(\xi) \cdot b$.
2. **Relative Tensor Product / Connes Fusion $\mathcal{H} \boxtimes_B \mathcal{K}$ (`sherman_math_0301061` §3–§4, `brouwer_math_0301353` §3, `bdh_1110_5671` §2)**:
   - Given ${}_A \mathcal{H}_B : B \to A$ and ${}_B \mathcal{K}_C : C \to B$:
     - **Algebraic balanced tensor**: $\mathcal{H} \otimes_B^{\mathrm{alg}} \mathcal{K}$ enforces $(\xi \cdot b) \otimes \eta = \xi \otimes (b \cdot \eta)$, with commuting left $A$- and right $C$-actions.
     - **Hilbert / Connes fusion** (for von Neumann algebras): Fix a faithful normal semifinite weight (or faithful normal state) $\nu$ on $B$, and let $\mathcal{D}(\mathcal{H}, \nu) \subseteq \mathcal{H}$ be the dense subspace of right $\nu$-bounded vectors ($b \mapsto \xi \cdot b$ extends to $L^2(B, \nu) \to \mathcal{H}$ via $R_\nu(\xi)$). The $B$-valued inner product $\langle \xi_1, \xi_2 \rangle_B := R_\nu(\xi_1)^* R_\nu(\xi_2) \in B$ (equivalently via modular operator $\Delta_\nu$) defines a positive semidefinite inner product on $\mathcal{D}(\mathcal{H}, \nu) \otimes_{\mathrm{alg}} \mathcal{K}$:
       $$\langle \xi_1 \otimes \eta_1,\ \xi_2 \otimes \eta_2 \rangle_{\boxtimes_B} := \langle \eta_1,\ \langle \xi_1, \xi_2 \rangle_B \cdot \eta_2 \rangle_{\mathcal{K}}.$$
       Dividing by the null space and completing yields ${}_A (\mathcal{H} \boxtimes_B \mathcal{K})_C$, which is **independent of the choice of $\nu$** up to canonical unitary $A$-$C$-bimodule isomorphism (`sherman_math_0301061` §3–§4; `brouwer_math_0301353` §3 Lemma).
3. **Bicategory `[W*]` vs. Invertible Morita Equivalences (`brouwer_math_0301353` §3 Prop.; `sherman_math_0301061` §3 Cor.)**:
   - **Bicategory structure**: Identity 1-morphism on $M$ is the standard-form correspondence ${}_M L^2(M)_M$; composition is $\mathcal{H} \boxtimes_B \mathcal{K}$, satisfying canonical unitary associator $(\mathcal{H} \boxtimes_B \mathcal{K}) \boxtimes_C \mathcal{L} \cong \mathcal{H} \boxtimes_B (\mathcal{K} \boxtimes_C \mathcal{L})$ and unitors $L^2(A) \boxtimes_A \mathcal{H} \cong \mathcal{H} \cong \mathcal{H} \boxtimes_B L^2(B)$.
   - **Morita Equivalence = Invertible Correspondence**: ${}_A \mathcal{H}_B$ is a **von Neumann Morita equivalence** iff it is invertible in `[W*]` with inverse given by the contragredient $\overline{\mathcal{H}}$ (${}_B \overline{\mathcal{H}}_A$):
     $$\mathcal{H} \boxtimes_B \overline{\mathcal{H}} \cong {}_A L^2(A)_A, \qquad \overline{\mathcal{H}} \boxtimes_A \mathcal{H} \cong {}_B L^2(B)_B,$$
     equivalently $\pi_L(A)' = \pi_R(B)$ (with faithful normal actions).
   - **Strict Distinction**: General correspondences (such as Stinespring/Paschke GNS correspondences for non-homomorphic UCP maps, `westerbaan_1603_04353`) are **not** invertible and must never be conflated with Morita equivalences. Algebraic ring-Morita equivalences (`Cl11MoritaNeutralStabilization`, `Mathlib.RingTheory.Morita.Basic`) are likewise kept distinct from Hilbert/von Neumann Morita equivalences.

### 5.2 `E3b` — Right-Action Constructors: Tracial Multiplication vs. Standard Form $J M J = M'$

To turn a left GNS/standard representation of $A$ into an $A$-$A$ identity correspondence ${}_A L^2(A)_A$, one must construct a **commuting bounded right $A$-action**. There are two distinct routes:

1. **Route (i) — Tracial Right Multiplication (`TracialGNSRightMultiplication.lean`)**:
   - **Hypothesis**: $\tau : A \to_{\mathrm{pos}} \mathbb{C}$ is a **tracial** positive linear functional ($\tau(a b) = \tau(b a)$ for all $a, b \in A$).
   - **Construction**: Because $\tau(b^* a^* a b) = \tau(a b b^* a^*) \le \|b\|^2 \tau(a^* a)$ (`tracial_preGNS_star_norm`, `tracial_preGNS_right_mul_norm_le`), right multiplication $x \cdot b := x b$ preserves $N_\tau$ and extends continuously to `rightMulMapGNS b : f.GNS →L[ℂ] f.GNS`.
   - **M6 Target Additions**: Prove explicitly on `f.GNS` that:
     - `rightMulMapGNS (b₁ * b₂) = (rightMulMapGNS b₂).comp (rightMulMapGNS b₁)` (anti-multiplicativity),
     - `(leftMulMapGNS a).comp (rightMulMapGNS b) = (rightMulMapGNS b).comp (leftMulMapGNS a)` (commutation),
     - `⟨rightMulMapGNS b x, y⟩ = ⟨x, rightMulMapGNS (star b) y⟩` (star-adjointness),
     thereby packaging `(f.GNS, leftMulMapGNS, rightMulMapGNS)` as a genuine $A$-$A$ correspondence.
   - **Failure Without Trace**: If $\varphi(ab) \neq \varphi(ba)$, right multiplication $a \mapsto a b$ need not preserve $N_\varphi$ (consider a pure non-faithful state on $M_2(\mathbb{C})$: $a \in N_\varphi$ does not imply $a b \in N_\varphi$!) and need not be bounded in $\|\cdot\|_\varphi$ without modular rescaling $\Delta^{1/2}$.

2. **Route (ii) — Tomita–Takesaki Standard Form $(M, H, J, P)$ (`haagerup_1975_standard_form` Intro. axioms (1)–(4); `sorce_2309_16762` §1–§3; `TomitaCommutantDuality.lean`)**:
   - **Standard Form Axioms (`haagerup_1975_standard_form` p. 271)**: A quadruple $(M, H, J, P)$ where $M \subseteq B(H)$ is a von Neumann algebra (`VonNeumannAlgebra H`), $J : H \to H$ is an anti-linear isometric involution ($J^2 = \mathrm{id}$, $\langle J\xi, J\eta \rangle = \langle \eta, \xi \rangle$), and $P \subseteq H$ is a self-dual cone ($P^\circ := \{\xi \in H \mid \langle \xi, \eta \rangle \ge 0\ \forall \eta \in P\} = P$) satisfying:
     1. $J M J = M'$ (`TomitaCommutantDuality.tomita_takesaki_commutant_duality` at set level; upgraded in M6 to `VonNeumannAlgebra H`),
     2. $J c J = c^*$ for all $c \in Z(M) = M \cap M'$,
     3. $J \xi = \xi$ for all $\xi \in P$,
     4. $a J a J (P) \subseteq P$ for all $a \in M$.
   - **Haagerup Uniqueness**: Standard forms of isomorphic von Neumann algebras are unique up to a unique unitary intertwining $M, J, P$ (`haagerup_1975_standard_form` p. 271).
   - **Cyclic-Separating ($\sigma$-finite) Realization (`haagerup_1975_standard_form` Rem. 1.2, `sorce_2309_16762` Thm. `thm:tomita`, Cor. `cor:tomitas-theorem`)**: For a faithful normal state $\varphi$ with cyclic separating vector $\Omega \in H$, the Tomita operator $S_0(a\Omega) := a^*\Omega$ is closable with polar decomposition $\overline{S_0} = J \Delta^{1/2}$, and $P = \overline{\{a J a J \Omega \mid a \in M\}}$ realizes $(M, H, J, P)$.
   - **Canonical Standard-Form Right Action (`M6` Target)**:
     For **any** $(M, H, J, P)$ satisfying $J M J = M'$ (even without trace!), define the right $M$-action on $H$ by:
     $$\xi \cdot b := (J b^* J)\,\xi \qquad (b \in M,\ \xi \in H).$$
     Then:
     1. **Anti-multiplicativity**: $\xi \cdot (b_1 b_2) = J (b_1 b_2)^* J \xi = J b_2^* b_1^* J \xi = (J b_2^* J)(J b_1^* J)\xi = (\xi \cdot b_1) \cdot b_2$.
     2. **Commutation with left $M$-action**: Since $b^* \in M$ and $J M J = M'$, $J b^* J \in M'$, hence $a(\xi \cdot b) = (a\xi) \cdot b$ for all $a, b \in M$.
     3. **Star-adjointness**: Because $J$ is an anti-unitary involution ($\langle J u, v \rangle = \langle J v, u \rangle$), $\langle J b^* J \xi, \eta \rangle = \langle J \eta, b^* J \xi \rangle = \langle b J \eta, J \xi \rangle = \langle \xi, J b J \eta \rangle = \langle \xi, \eta \cdot b^* \rangle$.
     4. **Compatibility with Existing Anchors**: Instantiate on finite $M_n(\mathbb{C})$ via `ComplexMatrixTomitaDuality` / `ComplexMatrixTomitaCommutantDuality` (noting these are finite $M_n(\mathbb{C})$ instances, and `StandardFormCore` is a real doubled-space $H \oplus H$ seed — neither is an infinite-dimensional construction of $J, \Delta^{1/2}, P$ from scratch).

---

## 6. `BUCKET 1 / 2 / 3` Scope & Hypotheses Ledger

| Item / Target | Classification | Exact Scope, Hypotheses & Non-Claims |
|---|---|---|
| `E1` (`GNSColimitRepresentation.lean`) | **BUCKET 1 / BUCKET 2** | `ColimitGNS` ↔ `PreGNS` quotient bridge and `GNSStage` isometries under $\varphi_j \circ \iota_{ij} = \varphi_i$ are unconditional (`BUCKET 1/2` over `[CStarAlgebra (Stage i)]`); `GNSHilbertColimit ≃ₗᵢ[ℂ] Ω.functional.GNS` holds **strictly under explicit density** (`Dense (⋃ i, Set.range ...)` or norm-dense union in $A_\infty$) and `CompleteSpace` hypotheses (`BUCKET 2`). |
| `E2` (`Z2GradedKoszulTensor.lean`) | **BUCKET 1 / BUCKET 2** | Koszul multiplication & `ZMod 2` `GradedAlgebra` + Koszul-signed `StarRing` on Mathlib's `GradedTensorProduct R 𝒜 ℬ` are unconditional (`BUCKET 1`); $Cl(1,1) \mathbin{\widehat{\otimes}} A \simeq M_2(A)$ and graded tower bimodule actions require explicit grading automorphism $\theta$ / `Invertible (2 : R)` (`BUCKET 2`); general graded $C^*$-norm lattice (`crismale_rossi_zurlo_2112_03988`) is `BUCKET 3` unless instantiated on concrete Hilbert reps. |
| `E3a` (`BimoduleCorrespondence.lean`) | **BUCKET 1 / BUCKET 2 / BUCKET 3** | Algebraic $A$-$B$ correspondences, balanced tensor $H \otimes_B^{\mathrm{alg}} K$, bicategory laws on algebraic/Hilbert bimodules with explicit `ConnesFusionPackage` (weight/bounded-vector inner-product data), and invertible correspondence $\implies$ commutant isomorphism are `BUCKET 1/2`; constructing $\mathcal{D}(\mathcal{H}, \nu)$ modular bounded vectors for arbitrary semifinite weights on non-separable vNas is `BUCKET 3`. |
| `E3b` (`BimoduleCorrespondence.lean`) | **BUCKET 1 / BUCKET 2 / BUCKET 3** | Tracial right multiplication `rightMulMapGNS` bimodule packaging (requiring tracial $\tau$) and standard-form right action $\xi \cdot b := J b^* J \xi$ given `(M, H, J, P)` (`HaagerupStandardForm` / `TomitaDualityData`) are `BUCKET 1/2`, with `M_n(ℂ)` instantiations via `ComplexMatrixTomitaDuality` / `ComplexMatrixTomitaCommutantDuality`. Infinite-dimensional Tomita polar decomposition $\overline{S_0} = J \Delta^{1/2}$ from scratch (`sorce_2309_16762`) is `BUCKET 3`. |

---

## 7. Verification Matrix (M1 Spec Gate & M4–M6 Targets)

1. **M1 Literature & Spec Checks**:
   - All `E1`–`E3b` hypotheses and formulas match the primary files indexed in `docs/OPERATOR_ALGEBRA_LITERATURE_PROVENANCE.md` (notably `crismale_rossi_zurlo_2112_03988` eq. `\label{prstc}`, `haagerup_1975_standard_form` p. 271 axioms (1)–(4), `takeda_1955` §1/§4, `sherman_math_0301061` §3–§4, `brouwer_math_0301353` §3, and `aiello_guido_isola_2102_05392` scope correction).
2. **M4–M6 Lean 4 Gate (when implemented)**:
   - `python3 tools/infra/run_locked_lean.py <module>` and `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock <Module>` return exit `0`.
   - `python3 tools/quality/proof_proxy_staged_gate.py --strict` reports zero `sorry`, `admit`, `native_decide`, or custom `axiom` declarations.
   - `#print axioms` on all exported theorems lies strictly within `{propext, Classical.choice, Quot.sound}`.
