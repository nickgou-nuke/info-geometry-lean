# Rieffel–van Daele–Longo cutting bridge — theorem contract

## Intake and status

Source: user-selected `Pasted text(20261216-131038).txt`, SHA-256
`a3d243da4840b8376672f0dfb4de169917d278a041da510d5c8b3dda9259664f`, §2 and §8–10. This is the second stage of the existing two-idempotent compilation, stacked on draft PR #536 at `d6f89cf73e040512b82d8e034f2bf1a580833340` (original main base `73513a3e99bd421f234506da4eb17d75121ac39b`). The source owner above is a dependency, not an already accepted theorem receipt.

**Status: source candidate, independent semantic/source review performed; Lean kernel acceptance, axiom inspection, repository staged/push gates and full analytic modular theorem pending.** Local independent checkout could not be established: the available partial Git checkout lacked a promisor object, and the direct Git endpoint did not validate its certificate. No changed dependency pin, insecure certificate override, shared-lock bypass, or other task's cache modification was performed. No local Lean process was launched or queued without an independent usable checkout. Upstream CI/maintainer validation is the pending acceptance route.

## Literature and normalization

- A. Van Daele, *A new approach to the Tomita–Takesaki theory of generalized Hilbert algebras*, JFA 15 (1974), 378–393.
- M. A. Rieffel and A. Van Daele, *A bounded operator approach to Tomita–Takesaki theory*, Pacific J. Math. 69 (1977), 187–221, [doi:10.2140/pjm.1977.69.187](https://doi.org/10.2140/pjm.1977.69.187). Proposition 2.2: uncentered sum R and polar decomposition of P−Q; their T is the positive modulus, whereas the repository's `rvdT` is the difference itself.
- R. Longo, *Modular Structure of the Weyl Algebra*, CMP 392 (2022), 145–183, [doi:10.1007/s00220-022-04344-7](https://doi.org/10.1007/s00220-022-04344-7): cutting projection and polarizer.
- *Inclusions of Standard Subspaces*, CMP (2025), [doi:10.1007/s00220-025-05458-4](https://doi.org/10.1007/s00220-025-05458-4), §2.2, equations (2.4)–(2.7): orthogonal projection, cutting projection, polarizer and spectral gap condition.
- Dereziński–Gaß, source referenced by the previous intake, Proposition A.5: mixed projection; the formula P(B²)⁻¹Q is recovered without assuming commuting projections.

Let E be a real Hilbert space, with internal orthogonal linear isometry I satisfying I² = −1, L a closed real subspace, N = I L, P = E_L and Q = E_N. Write M = N⊥ for the symplectic complement, R = P+Q, D = P−Q, B = R−1. Standardness (L∩N=0 and dense L+N) is separate from the factor condition L∩M=0. In particular a Lagrangian real subspace can be standard with B=0; standardness alone never licenses a bounded inverse of B.

RVD's bounded coordinate identifies R/2 with (1+Δ)⁻¹ in the standard-subspace theory. Thus B = (1−Δ)/(1+Δ) and K = −log Δ = 2 artanh B on the appropriate spectral domain. C = R/2 is a positive contraction, not a normalized density matrix. Only rational identities are formalized here; the resolvent identification and functional calculus on the general analytic carrier are not inferred from the ring algebra.

## Causal dependency ledger

1. `Core.UniversalTwoIdempotentClifford`: `overlap`, `difference`, `p_mul_overlap`, `overlap_mul_p`, `q_mul_overlap`, `overlap_mul_q`, existing square and Cayley identities. This draft consumes those owners, rather than redefining B and D.
2. Certified two-sided inverse X of B, with XB=BX=1. `boundedCut P X = PX = XQ`; `(PX)P=P`, `P(PX)=PX`, `(PX)Q=PX`, `Q(PX)=Q`, `(PX)^2=PX`, `(PX)(1−Q)=0`, `PX=P X² Q`, and both inverse equations for X² on B². This gives the mixed projector on a genuine inverse chart.
3. Native `Submodule` graph G={(x,y): y∈L, x−y∈M}. Disjointness proves single-valuedness; `Submodule.toLinearPMapAux` constructs the partial map, with domain exactly L+M and graph exactly G. Hence no inverse of B or implicit extension to all E is needed. The graph is closed when both subspaces are closed.
4. Real Hilbert carrier: (Bx,Px)∈G, and therefore Π B=P on every ambient x, even where B has no bounded inverse. If BX=1 is certified, Π is defined on every x and equals PX. **Do not identify ran B with L+M**: only the inclusion and equation are used here.
5. The internal real phase swaps the projection pair, commutes with B, and pairs the two exceptional kernel sectors. Under L∩M=0, B is injective and has dense range, so the partial cut has dense domain. Dense range is not surjectivity. The sign of the Longo polarizer is derived as `−P I` = `−I B` on L, with the partial inverse-domain equation Π I (−P I)x = x for x∈L.
6. For standardness's disjointness L∩N=0, the actual Tomita involution on L+N is 2Π_{L,N}−1 and sends (P+Q)x to (P−Q)x. The bounded ring chart separately accepts a supplied s with s(1+B)=D and a separate certified inverse Y of 1+B. It then derives Π(1−δ)=1+s for δ=(1−B)Y. A further inverse of 1−δ, and the relevant spectral/domain theorem, are needed to turn this into Longo's fraction in the general unbounded setting.
7. Optional `RieffelVanDaeleLongoExistingOwnerBridge`: exact compatibility with `Modular.RieffelVanDaeleBoundedTomita` (`projK`, `projIK`, `rvdR`, `rvdT`, `symplCompSubmodule`). The legacy carrier uses complex Hilbert space and local realification; the new core has only a real Hilbert-space carrier and internal orthogonal phase. All adapter conclusions concern real-linear maps. No scalar complex phase or density normalization appears in the new core.

## Important spectral distinctions

| Condition | Consequence in standard-subspace literature; not all Lean-verified here |
|---|---|
| ±1 in spectrum of B | Possible endpoint obstruction to bounded logit Hamiltonian |
| 0 an eigenvalue of B | Central or nonfactor sector; one-to-one cutting graph fails there |
| 0 in continuous spectrum of B | Dense inverse domain, but no bounded global inverse |
| spectrum of B stays inside (−1,1) with uniform gap | Bounded modular Hamiltonian |
| 0 outside spectrum of B | Bounded cutting projection |

The first and last gap conditions are independent. In particular, bounded modular time does not imply a bounded cut. The graph construction keeps the true domain instead of replacing B⁻¹ with a Drazin or Moore–Penrose inverse. The spectral logarithm, polar decomposition constructing J, identification with the GNS modular operator, closed functional-calculus expression, full polarizer inverse (including its domain characterization), and Hessian are separate closure obligations. No full Tomita–Takesaki theorem or type III construction is claimed.

## Reproduction and acceptance

Pinned Lean v4.34.1; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. After an independent checkout and pinned dependency setup, use the repository's serialized lane, sequentially:

```sh
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Modular.RieffelVanDaeleLongoCuttingBridge InfoGeometry.Modular.RieffelVanDaeleLongoExistingOwnerBridge
python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Modular/RieffelVanDaeleLongoCuttingBridgeAudit.lean
```

The audit enumerates all authored theorems, definitions and the instance; accept only the existing allowed foundational axiom footprint. Run the staged proof gate and actual repository CI/build integration before promoting or merging. The modules are opt-in: no edits to `All.lean`, toolchain, manifest, historical owners, or verification artifacts. The independent source reviewer checked the signs, Mathlib API signatures, cut-graph direction, inverse chart and factor argument; reviewed the compatibility adapter and recommended proof-script hardening. This review is not native elaboration.
