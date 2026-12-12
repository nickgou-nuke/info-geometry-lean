# What a symmetry can protect

A known reversible step preserves a state. Averaging over unknown steps can erase a component. An error-correcting code can recover from a particular set of unknown steps if the checks distinguish the necessary branches while leaving the logical amplitudes intact. This note follows one finite example from a pair of child cylinders to an exactly solvable nuclear pairing model.

## 1. Two children of one cylinder

At a finite stage a word splits into its prefix and its newest bit. On real functions of the words let X exchange the two children and let Z change the sign on the second child. On one sibling pair,

$$
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
P_\pm=\tfrac12(I\pm X).
$$

Keeping both components recovers the input by addition. A fair random choice between staying and crossing acts on probabilities by the symmetric matrix P₊. Both point masses map to (1/2, 1/2). Repeated observations of this averaged output cannot reconstruct the original child. This example uses a classical transition matrix. A random unitary channel on density matrices would instead send ρ to (ρ + XρX)/2.

The anticommutation XZ = −ZX implies P₊ Z P₊ = 0. Nevertheless,

$$
P_+ Z (I-P_+) Z P_+ = P_+.
$$

The whole two-step return passes through the complementary sector. Projecting after each step destroys it. This is the multiplication defect of compression, proved here for the sibling walk using the repository's Peirce identity. For a grading involution Γ, operator parity means the sign under A ↦ ΓAΓ. Transpose symmetry A ↦ Aᵀ is a different operation. The split into half-sums takes place over the reals. Binary check exponents live in characteristic two.

## 2. Two different Golay uses

| Object | Stored information | Exact statement |
|---|---|---|
| Systematic G24 reference frame | One of 4096 labels or a real amplitude on each label | All translations through weight three have disjoint syndrome sectors. A phase on the first data bit survives the classical checks. |
| Both X and Z checks from all of G24 | One stabilizer state in the usual CSS interpretation | The binary symplectic centralizer equals the check space. There is no nontrivial logical Pauli class. |
| Even shortened code on both axes at length 23 | One logical qubit, represented here by two real coefficients | The logical labels are the two parity bits. The minimum logical support is seven. Each signed Pauli branch through three sites can be recovered from its check signs. |

For the length-24 basis embedding V and translations T, the restriction identity is

$$
V^\mathsf{T} T_f^\mathsf{T} T_e V=\mathbf{1}_{e=f}I,
\qquad |e|,|f|\leq 3.
$$

This is the orthogonal case of the Knill–Laflamme criterion. It fails for the enlarged family containing both identity and the first data-site Z. The compressed Z acts by a logical sign that depends on the stored label.

For the length-23 example write C for the punctured code and K for its even subcode. The binary dual of K is C. This gives the following representation.

$$
K^\perp=C,\qquad
\Psi(w)=\mathbf1_{w\in C}\,\psi(\operatorname{parity}(w)),\qquad
(E_{x,z}\Psi)(w)=(-1)^{z\cdot w}\Psi(w+x).
$$

The two real coefficients are repeated across their cosets. This formula is unnormalized. Divide by √2048 for a normalized logical input. The joint XZ label represents Y up to a global phase. Weight counts the union of the two supports. For every check q in K × K, an errored state is an eigenvector, when nonzero, with sign

$$
(-1)^{q_X\cdot z+q_Z\cdot x}.
$$

Each check squares to identity. Its positive and negative Cartan projectors retain the state in precisely the indicated branch. The signs are independent of the two coefficients. One cannot infer that an arbitrary lattice symmetry has this property.

Lean specifies the record on all stabilizers and a choice-based partial inverse. The CPU implementation uses two banks of eleven basis checks. For the systematic puncture [I | P] the rows of [Pᵀ | I] are independent by their identity block and span the dual check space. The finite implementation uses one 2048-entry syndrome table twice and rejects a combined support above three. Its matrix convention and decoder are tested independently of the Lean specification. No compiler equivalence theorem, general channel proof, noisy measurement model or fault-tolerant circuit is claimed.

## 3. Nuclear pair transfer

Consider four identical fermions in twelve degenerate, time-reversed doublets. Every doublet is empty or doubly occupied. Adjacent modes in the ordering form a doublet. Define

$$
P_i^\dagger=a_{2i}^\dagger a_{2i+1}^\dagger,\qquad
P_i=a_{2i+1}a_{2i},\qquad H=-G\sum_{i,j}P_i^\dagger P_j,\quad G>0.
$$

A disjoint odd generator crosses two odd factors with sign (−1)². Distinct pair creators commute. The +2 and −2 grades cancel in a transfer. The specific contraction in [NuclearPairing](../lean/InfoGeometry/Physics/NuclearPairing.lean) has both creation and annihilation at the same two indices. The new theorem `contracted_sum` proves in an associative ring with the displayed CAR assumptions that

$$
\sum_{ij} a_i^\dagger a_j^\dagger a_j a_i = N^2-N,
\qquad N=\sum_i a_i^\dagger a_i.
$$

At fixed particle number this is a scalar. The existing definition is unchanged. The new model is an extension in a reduced basis. It has 66 configurations. From each one there are 2 × 10 = 20 allowed transfers. In units of G the diagonal is −2 and every allowed off-diagonal element is −1. This gives the Johnson graph J(12,2). The uniform ground state has seniority zero. The full paired occupation basis also spans states of smaller total quasispin.

For n pairs the row sum is −Gn(12−n+1) for 0 ≤ n ≤ 12. The Lean proof bounds each real sector eigenvalue from below by taking a coefficient of maximal absolute value. For two pairs the ground energy is −22G. For the rest of the spectrum, let B be the 12 × 66 slot incidence matrix. The CPU benchmark checks every entry of H/G = −BᵀB and BBᵀ = 10I + J, with J the all-ones matrix. The latter has eigenvalues 22 and 10 with multiplicities 1 and 11. The remaining 54 modes of the former are null.

| Energy divided by G | Multiplicity |
|---|---:|
| −22 | 1 |
| −10 | 11 |
| 0 | 54 |

A configuration u has three distinct representations. Its pair mask has 12 bits. Its physical occupation has 24 bits and fixes the Jordan–Wigner signs. Its systematic 24-bit Golay address protects the label. For slots {0,1} these are 0x003, 0x00000f and 0x8ea003. The three flipped low bits in 0x8ea004 correct back to mask 3.

Transport the physical interaction by V H Vᵀ, with restriction to the encoded sector when reading energies. Matrix elements are preserved. A single physical address-bit flip always leaves this sector. The correct address update is the encoded mask difference. For the canonical lifts 2c/√8 the squared distance is half the Hamming distance. Among 2145 unordered pairs of configurations, exactly 600 of 660 physical edges have squared distance four, 60 have squared distance six and 765 additional pairs have squared distance four with zero transfer. These numbers depend on the chosen basis labeling. They rule out identification of minimal lattice steps with this interaction.

The state (|{0,1}⟩ + |{1,2}⟩)/√2 has energy expectation −3G. Z on address bit zero changes its relative sign, giving −G with both labels intact. This is a failure of phase protection with an observable consequence. The 23-site quantum example protects one logical qubit separately. Simulating the full set of 66 states as arbitrary quantum data requires at least seven logical qubits.

### Two species with a restricted paired basis

The [two-species example](../tools/infra/engram_ge64.py) takes the N = Z = 32
particle count for germanium-64 and assumes a nickel-56 core. With 22 magnetic
substates per species, retain exactly two complete time-reversed pairs in
eleven slots for each species. The resulting 55 × 55 configurations use
3,025 of the 4,096 systematic labels. An application must reject reserved
labels after decoding. Only the basis indices receive that coding protection.

The example forms the sum of independent, equal-strength proton and neutron
pairing Hamiltonians. Each column contains a diagonal of −4G and 36 entries
of −G. The uniform ground state has energy −40G. This finite model omits
orbital splittings, broken pairs and the proton–neutron interaction. The
Python program checks the matrix and computes level multiplicities from
the incidence matrices. These values are model benchmarks, with no claim
of experimental agreement or of a Lean proof for this two-species spectrum.

## 4. Source map

All paths below are relative to `lean/InfoGeometry`. The first table records new owners.

| Owner | Declarations to inspect |
|---|---|
| [Canonical/CartanCylinderWalk](../lean/InfoGeometry/Canonical/CartanCylinderWalk.lean) | `branchEquiv`, `walk`, `channels_injective`, `mean_collision`, `second_order` |
| [Canonical/GolayProtectedWalk](../lean/InfoGeometry/Canonical/GolayProtectedWalk.lean) | `orthogonal_branches`, `phase_not_correctable`, `return_defect`, `lifted_product` |
| [Quantum/GolayLogical](../lean/InfoGeometry/Quantum/GolayLogical.lean) | `extended_centralizer`, `check_dual`, `logical_eq_iff`, `logical_distance`, `syndrome_injective` |
| [Quantum/GolayPauli](../lean/InfoGeometry/Quantum/GolayPauli.lean) | `fixed_iff_css`, `row_anticommute`, `error_eigenvalue`, `correct_three`, `recover_checked` |
| [Quantum/GolayCartan](../lean/InfoGeometry/Quantum/GolayCartan.lean) | `check_involution`, `split_branch`, `separate_branches` |
| [Nuclear/GolayPairTransfer](../lean/InfoGeometry/Nuclear/GolayPairTransfer.lean) | `disjoint_pairs`, `transfer_grade_zero`, `contracted_sum`, `conserve`, `update_address`, `lattice_separation`, `energy_lower`, `two_pair_ground` |
| [Nuclear/GolayPairTransferAudit](../lean/InfoGeometry/Nuclear/GolayPairTransferAudit.lean) | `protected_ground_step`, `phase_splits_sector` and declaration axiom checks |

The proofs reuse `Canonical/UHFInductiveColimitBoundary`, `Cartan/Involution`, `Core/PeirceCompressionDefect`, `Canonical/GolayLeechStabilizerCode`, the Golay and puncture owners, and `Canonical/GolayLeechDecoder`. The following are comparisons with related owners, separate from the import claims.

| Existing owner | Scope of the correspondence |
|---|---|
| [CantorCylinderHomeomorph](../lean/InfoGeometry/Canonical/CantorCylinderHomeomorph.lean) | Prefix deletion has an inverse on a specified cylinder. The finite theorem keeps the deleted bit. |
| [PeirceHistoryRecoveryError](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/PeirceHistoryRecoveryError.lean) | `exists_density_pair_with_uniform_history_error` gives distinct density matrices with identical histories under the specified even readout and dynamics. |
| [KnillLaflammeQEC](../lean/InfoGeometry/Canonical/KnillLaflammeQEC.lean) | Recovery for orthogonal errors is conditional on an operator identity. The new length-24 calculation proves its translation analogue directly on functions. |
| [FiniteSuperTensorKoszul](../lean/InfoGeometry/Algebra/FiniteSuperTensorKoszul.lean) and [MajoranaUHFJordanWignerInduction](../lean/InfoGeometry/Canonical/MajoranaUHFJordanWignerInduction.lean) | Two odd factors give even parity. The real doubled blocks propagate the signs between modes. |
| [NuclearTwoModeCARFiveGrade](../lean/InfoGeometry/Physics/NuclearTwoModeCARFiveGrade.lean) | `pairCreation_apply` and `pairAnnihilation_apply` exchange the vacuum and double occupation in opposite directions. The CPU example checks their many-mode signs. |
| [GolayPermutationSubgroup](../lean/InfoGeometry/Canonical/GolayPermutationSubgroup.lean) and [CPTGradingCompass](../lean/InfoGeometry/Canonical/CPTGradingCompass.lean) | Preservation of lattice length and a bivector squaring to one are distinct from commutation with a nuclear interaction or a physical CPT theorem. |

An isotope calculation would additionally require a reference core, proton and neutron valence spaces, single-particle splittings, interaction matrix elements and symmetry assignments. Transition strengths also need transition operators. No physical spatial discretization, isotope fit, noise advantage, general anomaly cancellation or Engram model inference is implied here.

## 5. Reproduce

Run the following from a full checkout with pinned dependencies. The three Python examples use only the standard library. Follow the shared-lock policy for every build or test.

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Nuclear.GolayPairTransferAudit
python3 tools/infra/engram_css.py
python3 tools/infra/engram_pair_walk.py
python3 tools/infra/engram_ge64.py
python3 -m unittest discover -s tests/infra -p 'test_engram*.py' -v
```

With ideal signs the executable decoder checks 1 + 69 + 2277 + 47817 = 50164 labels on zero through three sites. It also demonstrates a rejected four-site candidate and a four-X error with the same syndrome as a three-X error. The pairing example checks all 66 × 2325 correctable label and mask combinations. These are finite tests. The Python and Lean implementations have separate verification scopes.

Background reading includes [Knill and Laflamme, Theorem 3.2](https://arxiv.org/abs/quant-ph/9604034), [Quantum Golay code](https://errorcorrectionzoo.org/c/qubit_golay) and [Pairing, quasi-spin and seniority](https://arxiv.org/abs/2006.03909).
