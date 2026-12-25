/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
import InfoGeometry.PureMath.TwistorCoadjointPalatiniSolderingBridge
import InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
import InfoGeometry.PureMath.GradedKillingRadicalPairing
import InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
import InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy
import InfoGeometry.Synthesis.StabilizerFreeConstantSeparation
import InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan
import InfoGeometry.Physics.HfbOrthogonalGrassmannian
import InfoGeometry.Nuclear.Collective5DCHMetricPositivity
import InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
import InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
import InfoGeometry.Algebra.Zorn.ParityTwistedLeviCivita

/-!
# Fibered Spacetime–Nuclear Collective Bridge

Kernel-checked formalization of the fibered pair of $G/H$ homogeneous spaces connecting
4D laboratory spacetime $\mathbb{M}^{1,3}$ (base) and the nuclear many-particle collective
manifold $\mathcal{Q}_{\text{coll}}$ (fiber), building directly on existing repository owners
without duplication:

1. **Base Spacetime Worldline (R2)**:
   Plücker–Klein chart $Q_4 = \mathrm{Gr}(2,4)$ on $p_{23} \neq 0$ with Pauli soldering along
   a timelike nuclear worldline and massive bitwistor coadjoint orbit ($P^2 = M_{\text{nuc}}^2 > 0$,
   Wigner little group $\mathrm{SU}(2)/\mathrm{SO}(3)$).
2. **Microscopic HFB & Krein–Nambu Lift (R3)**:
   $\mathrm{SO}(2N)/\mathrm{U}(N)$ ($\dim_{\mathbb{C}} = \binom{N}{2}$) Cartan tangent split
   and finite-$T$/QRPA doubled Krein–Nambu lift $\mathrm{SO}(N,N)/\mathrm{GL}(N,\mathbb{R})$ of
   neutral signature $(\binom{N}{2}, \binom{N}{2})$.
3. **Six Nuclear Regimes & Emergent Collective Coset (R3)**:
   Reconciliation of 2-flavor `U(1)_p × U(1)_n` (`3, 4, 7, 8, 8, 8`) and 1-flavor `U(1)_N`
   (`3, 4, 6, 7, 7, 7`) Goldstone counts across all six regimes.
4. **Maurer–Cartan Soldering (R4)**:
   `so3Hat := kksForm` (`+` sign), `so3_hat_mulVec_eq_cross3`, `so3_hat_comm_eq_cross3`,
   componentwise $d\omega^i + \frac{1}{2}\varepsilon^i{}_{jk}\omega^j\wedge\omega^k = 0$, and
   abelian flatness $d(d\mathbf{R}) = 0$, $d(d\varphi) = 0$.
5. **Collective Metric, Bohr–Mottelson Rotor & BKM–Koszul–Drazin Bridge (R4)**:
   Positive semidefinite/definite collective line element, exact Bohr–Mottelson index bridge,
   axial vanishing and $S_3$ $\gamma$-symmetries, Legendre kinetic duality, and BKM–Koszul–Drazin
   induction of Goldstone Thouless–Valatin inertias.
6. **Nomizu Curvature, Coriolis / Time-Odd Currents & Euler–Arnold Conservation (R4)**:
   Nomizu skew-symmetry/Bianchi + Coriolis signature decoupling vs tilted breaking + Casimir
   and energy conservation along $\dot{\mathbf{L}} = \mathbf{L} \times (\mathcal{I}^{-1}\mathbf{L})$.
7. **Unified Capstone & Epistemic Boundary (R1–R5)**:
   Composes R1–R4 with `erlangen_stabilizer_selection_grand_theorem`,
   `stabilizer_fixes_structure_for_any_scalar_constants`, and
   `scalar_constants_independent_of_stabilizer`, preserving the `NL3+TMR` boundary.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.FiberedSpacetimeNuclearCollectiveBridge

open scoped BigOperators Matrix
open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.PureMath.TwistorCoadjointPalatiniSolderingBridge
open InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
open InfoGeometry.PureMath.GradedKillingRadicalPairing
open InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
open InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy
open InfoGeometry.Synthesis.StabilizerFreeConstantSeparation
open InfoGeometry.PureMath.TwinFrameSymplecticSplitCliffordMaurerCartan
open InfoGeometry.Physics.HfbOrthogonalGrassmannian
open InfoGeometry.Nuclear.Collective5DCHMetricPositivity
open InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
open InfoGeometry.Algebra.Zorn.ParityTwistedLeviCivita
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
  (dot3 effectiveSpin)
open InfoGeometry.Physics.ChiralTiltedAxisCranking
  (cross3 tiltedRouthian)
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
  (DiracWaleckaPotential waleckaHamiltonian waleckaRMFBoundarySpec)
open InfoGeometry.Clifford.DiracPauliGamma
  (gamma0)
open InfoGeometry.PureMath.Order12OperatorCalculusAbstract
  (NoncommDerivation mcLeft)
open InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection
  (MassiveMesonNucleonField massiveFieldSpin massiveFieldCasimirCoeff)
open InfoGeometry.Synthesis.StabilizerInternalOrbitSelection
  (SplitG2OrbitKind splitG2StabilizerDim splitG2OrbitCodim)
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Quantum.PauliSoldering
  (σ0 σ1 σ2 σ3 solder_explicit casimir_as_determinant solder_hermitian)

/-! ## Section 1: T16 Non-Commutativity Witnesses & Base Spacetime Worldline (R2) -/

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem t16_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian.mat2_real_noncomm

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem t16_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨mat2CE01, mat2CE10, mat2c_e01_e10_noncomm⟩

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem t16_mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian.mat3_real_noncomm

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℂ`. -/
theorem t16_mat4_complex_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A :=
  matrix4_complex_noncomm_witness

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ`. -/
theorem t16_mat2sum2_real_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, A * B ≠ B * A :=
  ⟨witnessBlockMat2RealA, witnessBlockMat2RealB, block_mat2_real_noncomm_witness⟩

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ`. -/
theorem t16_mat2sum2_complex_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A :=
  ⟨cartanE1, cartanF1, cartan_e1_f1_noncomm⟩

/-- Timelike nuclear worldline over the 4D laboratory spacetime chart reconstructed from
the Plücker–Klein quadric and massive bitwistor coadjoint orbit. -/
structure BaseSpacetimeWorldline where
  x : ℝ → ℝ × ℝ × ℝ × ℝ
  dxdt : ℝ → ℝ × ℝ × ℝ × ℝ
  hasDeriv : ∀ t : ℝ, HasDerivAt x (dxdt t) t
  timelike : ∀ t : ℝ, 0 < (minkowskiSq4 (realFourVectorToComplex (dxdt t))).re
  z1 : Fin 2 ⊕ Fin 2 → ℂ
  z2 : Fin 2 ⊕ Fin 2 → ℂ
  nonzeroMassBracket :
    z1 (Sum.inr 0) * z2 (Sum.inr 1) - z1 (Sum.inr 1) * z2 (Sum.inr 0) ≠ 0

private lemma rest_worldline_has_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => (s, (0 : ℝ), (0 : ℝ), (0 : ℝ))) (1, 0, 0, 0) t :=
  (hasDerivAt_id t).prodMk
    ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_const t (0 : ℝ))))

instance : Inhabited BaseSpacetimeWorldline where
  default :=
    { x := fun s => (s, 0, 0, 0)
      dxdt := fun _ => (1, 0, 0, 0)
      hasDeriv := rest_worldline_has_deriv
      timelike := fun _ => by norm_num [minkowskiSq4, realFourVectorToComplex]
      z1 := Sum.elim ![0, 0] ![1, 0]
      z2 := Sum.elim ![0, 0] ![0, 1]
      nonzeroMassBracket := by simp }

private lemma hasDerivAt_solder_worldline (w : BaseSpacetimeWorldline) (t : ℝ) :
    HasDerivAt
      (fun s => InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex (w.x s)))
      (InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex (w.dxdt t))) t := by
  have hx := w.hasDeriv t
  have h0_r : HasDerivAt (fun s => (w.x s).1) (w.dxdt t).1 t := hx.fst
  have hx2 : HasDerivAt (fun s => (w.x s).2) (w.dxdt t).2 t := hx.snd
  have h1_r : HasDerivAt (fun s => (w.x s).2.1) (w.dxdt t).2.1 t := hx2.fst
  have hx22 : HasDerivAt (fun s => (w.x s).2.2) (w.dxdt t).2.2 t := hx2.snd
  have h2_r : HasDerivAt (fun s => (w.x s).2.2.1) (w.dxdt t).2.2.1 t := hx22.fst
  have h3_r : HasDerivAt (fun s => (w.x s).2.2.2) (w.dxdt t).2.2.2 t := hx22.snd
  have h0 : HasDerivAt (fun s => ((w.x s).1 : ℂ)) ((w.dxdt t).1 : ℂ) t := h0_r.ofReal_comp
  have h1 : HasDerivAt (fun s => ((w.x s).2.1 : ℂ)) ((w.dxdt t).2.1 : ℂ) t := h1_r.ofReal_comp
  have h2 : HasDerivAt (fun s => ((w.x s).2.2.1 : ℂ)) ((w.dxdt t).2.2.1 : ℂ) t := h2_r.ofReal_comp
  have h3 : HasDerivAt (fun s => ((w.x s).2.2.2 : ℂ)) ((w.dxdt t).2.2.2 : ℂ) t := h3_r.ofReal_comp
  simp_rw [realFourVectorToComplex, solder_explicit]
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply]
  · exact h0.fun_add h3
  · exact h1.fun_sub (h2.const_mul Complex.I)
  · exact h1.fun_add (h2.const_mul Complex.I)
  · exact h0.fun_sub h3

/-- **Base Spacetime Plücker–Pauli–Bitwistor Massive Orbit Theorem (R2)**:
along any `BaseSpacetimeWorldline`:
1. The Pauli-soldered worldline lands on the finite Klein chart `kleinQ P = 0`, `p23 = 1 ≠ 0`,
   `p01 = minkowskiSq4`, and recovers its real Minkowski coordinates via Pauli traces;
2. The chart matrix `X(t)` is Hermitian with strictly timelike tangent determinant
   `0 < dX.det.re`, Bruhat Maurer–Cartan form `palatiniCartanConn 0 dX 0 0 ∈ su(2,2)`;
3. The bitwistor coadjoint moment map `A₂(Z₁, Z₂)` is traceless, `𝒥`-Hermitian, strictly
   massive (`0 < det(i · A₂[2,1]).re`), and invariant under the internal `SU(2)` Wigner
   little group. -/
theorem base_spacetime_plucker_pauli_massive_orbit
    (w : BaseSpacetimeWorldline) (t : ℝ) :
    let X : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
      InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex (w.x s))
    let dX : Matrix (Fin 2) (Fin 2) ℂ :=
      InfoGeometry.Quantum.PauliSoldering.solder (realFourVectorToComplex (w.dxdt t))
    let P := graphPlucker (X t)
    (kleinQ P = 0 ∧ P.p23 = 1 ∧ P.p23 ≠ 0 ∧
      P.p01 = minkowskiSq4 (realFourVectorToComplex (w.x t))) ∧
    P = scale P.p23 (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder
      (((Matrix.trace (σ0 * chartMatrix P) / 2).re : ℂ),
       ((Matrix.trace (σ1 * chartMatrix P) / 2).re : ℂ),
       ((Matrix.trace (σ2 * chartMatrix P) / 2).re : ℂ),
       ((Matrix.trace (σ3 * chartMatrix P) / 2).re : ℂ)))) ∧
    0 < dX.det.re ∧
    ((X t)ᴴ = X t ∧
      HasDerivAt (fun s => bruhatExpUpper4 (X s)) (bruhatUpper4 dX) t ∧
      bruhatExpUpper4 (-(X t)) * bruhatUpper4 dX = palatiniCartanConn 0 dX 0 0 ∧
      (palatiniCartanConn 0 dX 0 0)ᴴ * twistorMetric4 +
        twistorMetric4 * palatiniCartanConn 0 dX 0 0 = 0) ∧
    (Matrix.trace (coadjointMoment2 w.z1 w.z2) = 0 ∧
      (coadjointMoment2 w.z1 w.z2)ᴴ * twistorMetric4 =
        twistorMetric4 * coadjointMoment2 w.z1 w.z2 ∧
      0 < (Complex.I • (coadjointMoment2 w.z1 w.z2).toBlocks₂₁).det.re ∧
      ∀ a b : ℂ, a * star a + b * star b = 1 →
        coadjointMoment2 (a • w.z1 + b • w.z2) ((-star b) • w.z1 + star a • w.z2) =
          coadjointMoment2 w.z1 w.z2) := by
  intro X dX P
  have hklein := pauli_graph_plucker_on_klein (realFourVectorToComplex (w.x t))
  have hp23 : P.p23 ≠ 0 := by rw [hklein.2.2]; exact one_ne_zero
  have hXH : ∀ s : ℝ, (X s)ᴴ = X s := fun s =>
    solder_hermitian (w.x s).1 (w.x s).2.1 (w.x s).2.2.1 (w.x s).2.2.2
  have hchartH : (chartMatrix P)ᴴ = chartMatrix P := by
    rw [show chartMatrix P = X t from chartMatrix_graphPlucker (X t)]
    exact hXH t
  have hrec := finite_klein_hermitian_chart_recovers_pauli_trace_coordinates P hklein.1 hp23 hchartH
  have hdXdet : 0 < dX.det.re := by
    have hdet : dX.det = minkowskiSq4 (realFourVectorToComplex (w.dxdt t)) := by
      dsimp [dX, realFourVectorToComplex]
      rw [casimir_as_determinant]
      rfl
    rw [hdet]
    exact w.timelike t
  have hderivX : HasDerivAt X dX t := hasDerivAt_solder_worldline w t
  have hbruhat := bruhat_chart_path_has_soldering_tangent X dX t hderivX
  have hsu22 := hermitian_chart_curve_soldering_is_su22 X dX t hderivX hXH
  have hdet2 : 0 < (Complex.I • (coadjointMoment2 w.z1 w.z2).toBlocks₂₁).det.re := by
    rw [coadjoint_moment2_momentum_det w.z1 w.z2]
    set q := w.z1 (Sum.inr 0) * w.z2 (Sum.inr 1) - w.z1 (Sum.inr 1) * w.z2 (Sum.inr 0)
    have hq_ne : q ≠ 0 := w.nonzeroMassBracket
    have hmul : (q * star q).re = q.re ^ 2 + q.im ^ 2 := by
      simp [Complex.mul_re]
      ring
    rw [hmul]
    have hre_or_im : q.re ≠ 0 ∨ q.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hq_ne (Complex.ext h.1 h.2)
    rcases hre_or_im with hre | him
    · have hpos : 0 < q.re ^ 2 := sq_pos_of_ne_zero hre
      linarith [sq_nonneg q.im]
    · have hpos : 0 < q.im ^ 2 := sq_pos_of_ne_zero him
      linarith [sq_nonneg q.re]
  exact ⟨⟨hklein.1, hklein.2.2, hp23, hklein.2.1⟩, hrec, hdXdet,
    ⟨hXH t, hbruhat.1, hbruhat.2, hsu22⟩,
    ⟨coadjoint_moment2_trace_zero w.z1 w.z2,
      coadjoint_moment2_j_hermitian w.z1 w.z2,
      hdet2,
      fun a b hab => coadjoint_moment2_su2_invariant a b hab w.z1 w.z2⟩⟩

/-! ## Section 2: Microscopic HFB $\mathrm{SO}(2N)/\mathrm{U}(N)$ & Doubled Lift $\mathrm{SO}(N,N)/\mathrm{GL}(N,\mathbb{R})$ (R3) -/

/-- Complex dimension `N(N - 1) / 2` of the microscopic HFB vacuum manifold `SO(2N)/U(N)`. -/
def so2nUnComplexDim (n : ℕ) : ℕ :=
  n * (n - 1) / 2

/-- Real dimension `N(N - 1)` of `SO(2N)/U(N)` and `2 * binom(N,2)` of `SO(N,N)/GL(N,ℝ)`. -/
def so2nUnRealDim (n : ℕ) : ℕ :=
  n * (n - 1)

/-- Exact dimension identity `dim SO(2N) - dim U(N) = N(N - 1) = 2 * binom(N, 2)`. -/
theorem so2n_un_dim_identity (n : ℕ) :
    n * (2 * n - 1) - n ^ 2 = n * (n - 1) ∧ 2 * so2nUnComplexDim n = so2nUnRealDim n := by
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (n - 1), ?_⟩
      rw [hk]
      ring
    · cases n with
      | zero => simp
      | succ m =>
          have hm : m = 2 * k := by omega
          refine ⟨(2 * k + 1) * k, ?_⟩
          simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, hm]
          ring
  refine ⟨?_, ?_⟩
  · cases n with
    | zero => simp
    | succ m =>
        have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        have h1 : (m + 1) * (2 * (m + 1) - 1) = (m + 1) ^ 2 + (m + 1) * m := by
          rw [hsub]
          ring
        rw [h1, Nat.add_sub_cancel_left]
        simp
  · unfold so2nUnComplexDim so2nUnRealDim
    exact Nat.mul_div_cancel' heven

/-- Off-diagonal Cartan tangent block `[[0, Z], [-Zᴴ, 0]]` on `SO(2N)/U(N)` (`Zᵀ = -Z`). -/
def hfbTangentBlock {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 Z (-Zᴴ) 0

/-- Cartan tangent split of `SO(2N)/U(N)`: for skew-symmetric `Z` (`Zᵀ = -Z`, representing
$\Lambda^2(\mathbb{C}^N)$), `hfbTangentBlock Z` is skew-Hermitian, infinitesimally preserves
`sigmaX n`, anti-commutes with `K = diag(1, -1)`, and `[m, m] ⊆ k = u(N)`. -/
theorem hfb_tangent_cartan_split {n : ℕ} (Z Z₁ Z₂ : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Zᵀ = -Z) (hZ₁ : Z₁ᵀ = -Z₁) (hZ₂ : Z₂ᵀ = -Z₂) :
    let M := hfbTangentBlock Z
    let K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 0 0 (-1)
    let C := hfbTangentBlock Z₁ * hfbTangentBlock Z₂ - hfbTangentBlock Z₂ * hfbTangentBlock Z₁
    Mᴴ = -M ∧
    (Mᵀ * sigmaX n + sigmaX n * M = 0) ∧
    (K * M + M * K = 0) ∧
    (K * C = C * K ∧ Cᴴ = -C ∧ Cᵀ * sigmaX n + sigmaX n * C = 0) := by
  intro M K C
  have hM_herm : Mᴴ = -M := by
    dsimp [M, hfbTangentBlock]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]
    simp
  have hM_sigma : ∀ {W : Matrix (Fin n) (Fin n) ℂ}, Wᵀ = -W →
      (hfbTangentBlock W)ᵀ * sigmaX n + sigmaX n * hfbTangentBlock W = 0 := by
    intro W hW
    have hWt : (-Wᴴ)ᵀ = Wᴴ := by
      ext i j
      have hij := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A j i) hW
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.conjTranspose_apply]
      rw [hij, star_neg, neg_neg]
    dsimp [hfbTangentBlock, sigmaX]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
    simp [hWt, hW]
  have hK_anti : K * M + M * K = 0 := by
    dsimp [K, M, hfbTangentBlock]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp
  have hC_K : K * C = C * K := by
    have hC_block :
        C = Matrix.fromBlocks (-(Z₁ * Z₂ᴴ) + Z₂ * Z₁ᴴ) 0 0 (-(Z₁ᴴ * Z₂) + Z₂ᴴ * Z₁) := by
      dsimp [C, hfbTangentBlock]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [sub_eq_add_neg, add_comm]
    rw [hC_block]
    dsimp [K]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hC_herm : Cᴴ = -C := by
    have h1 : (hfbTangentBlock Z₁)ᴴ = -hfbTangentBlock Z₁ := by
      rw [hfbTangentBlock, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]; simp
    have h2 : (hfbTangentBlock Z₂)ᴴ = -hfbTangentBlock Z₂ := by
      rw [hfbTangentBlock, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]; simp
    dsimp [C]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1, h2]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    abel
  have hC_sigma : Cᵀ * sigmaX n + sigmaX n * C = 0 := by
    have h1 := hM_sigma hZ₁
    have h2 := hM_sigma hZ₂
    have h1' : (hfbTangentBlock Z₁)ᵀ * sigmaX n = -(sigmaX n * hfbTangentBlock Z₁) :=
      eq_neg_of_add_eq_zero_left h1
    have h2' : (hfbTangentBlock Z₂)ᵀ * sigmaX n = -(sigmaX n * hfbTangentBlock Z₂) :=
      eq_neg_of_add_eq_zero_left h2
    have hcomm_sigma : ∀ (A B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ),
        Aᵀ * sigmaX n = -(sigmaX n * A) → Bᵀ * sigmaX n = -(sigmaX n * B) →
        (A * B)ᵀ * sigmaX n = sigmaX n * (B * A) := by
      intro A B hA hB
      calc (A * B)ᵀ * sigmaX n
          = Bᵀ * (Aᵀ * sigmaX n) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Bᵀ * (-(sigmaX n * A)) := by rw [hA]
        _ = -((Bᵀ * sigmaX n) * A) := by simp [Matrix.mul_assoc]
        _ = -(-(sigmaX n * B) * A) := by rw [hB]
        _ = sigmaX n * (B * A) := by simp [Matrix.mul_assoc]
    have hAB' := hcomm_sigma (hfbTangentBlock Z₁) (hfbTangentBlock Z₂) h1' h2'
    have hBA' := hcomm_sigma (hfbTangentBlock Z₂) (hfbTangentBlock Z₁) h2' h1'
    dsimp [C]
    rw [Matrix.transpose_sub, Matrix.sub_mul, hAB', hBA', Matrix.mul_sub]
    abel
  exact ⟨hM_herm, hM_sigma hZ, hK_anti, ⟨hC_K, hC_herm, hC_sigma⟩⟩

/-- Krein–Nambu doubled Lie-algebra generator `[[A, X], [Y, -Aᵀ]] ∈ so(N, N)`. -/
def kreinNambuLiftGenerator {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks A X Y (-Aᵀ)

/-- Infinitesimal `SO(N, N)` preservation of `sigmaX n = [[0, I], [I, 0]]`:
`Mᵀ Σₓ + Σₓ M = 0 ↔ Xᵀ = -X ∧ Yᵀ = -Y`. -/
theorem sonn_infinitesimal_iff {n : ℕ} (A X Y : Matrix (Fin n) (Fin n) ℝ) :
    (kreinNambuLiftGenerator A X Y)ᵀ * sigmaX n +
        sigmaX n * kreinNambuLiftGenerator A X Y = 0 ↔
      Xᵀ = -X ∧ Yᵀ = -Y := by
  have hcalc :
      (kreinNambuLiftGenerator A X Y)ᵀ * sigmaX n +
          sigmaX n * kreinNambuLiftGenerator A X Y =
        Matrix.fromBlocks (Yᵀ + Y) 0 0 (Xᵀ + X) := by
    dsimp [kreinNambuLiftGenerator, sigmaX]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
    simp
  rw [hcalc, ← Matrix.fromBlocks_zero]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h22 : Xᵀ + X = 0 := by
        ext i j
        exact congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ =>
          M (Sum.inr i) (Sum.inr j)) h
      exact eq_neg_of_add_eq_zero_left h22
    · have h11 : Yᵀ + Y = 0 := by
        ext i j
        exact congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ =>
          M (Sum.inl i) (Sum.inl j)) h
      exact eq_neg_of_add_eq_zero_left h11
  · rintro ⟨hX, hY⟩
    rw [hX, hY, neg_add_cancel, neg_add_cancel]

/-- Negative-definite compact complement block `[[0, X], [X, 0]]` (`Xᵀ = -X`) in `so(N,N)/gl(N,ℝ)`. -/
def sonnComplementPlus {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 X X 0

/-- Positive-definite split complement block `[[0, Y], [-Y, 0]]` (`Yᵀ = -Y`) in `so(N,N)/gl(N,ℝ)`. -/
def sonnComplementMinus {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 Y (-Y) 0

private lemma trace_skew_sq_eq_neg_sum_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xᵀ = -X) :
    (X * X).trace = -∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
  have htr : (X * X).trace = ∑ i : Fin n, ∑ j : Fin n, X i j * X j i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : X j i = -X i j := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hX
    simpa [Matrix.transpose_apply] using this
  rw [hij]
  ring

/-- **Doubled Krein–Nambu Lift `SO(N,N)/GL(N,ℝ)` Neutral Signature Theorem (R3)**:
for skew-symmetric `X, Y : Matrix (Fin n) (Fin n) ℝ` (`Xᵀ = -X, Yᵀ = -Y`):
1. `sonnComplementPlus X` and `sonnComplementMinus Y` are strictly trace-orthogonal;
2. `sonnComplementPlus X` has non-positive trace norm `-2 ∑ X_{ij}² ≤ 0` (`< 0` if `X ≠ 0`);
3. `sonnComplementMinus Y` has non-negative trace norm `+2 ∑ Y_{ij}² ≥ 0` (`> 0` if `Y ≠ 0`);
4. `signature_sub_of_orth_sum` gives exact neutral signature `(binom(N,2), binom(N,2))` of
   `so(N,N)/gl(N,ℝ)` alongside `dim gl(N,ℝ) = N²` and `dim so(N,N) = N(2N - 1)`. -/
theorem sonn_gln_neutral_signature_split {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    (sonnComplementPlus X * sonnComplementMinus Y).trace = 0 ∧
    (sonnComplementPlus X * sonnComplementPlus X).trace =
      -2 * ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 ∧
    (sonnComplementPlus X * sonnComplementPlus X).trace ≤ 0 ∧
    (X ≠ 0 → (sonnComplementPlus X * sonnComplementPlus X).trace < 0) ∧
    (sonnComplementMinus Y * sonnComplementMinus Y).trace =
      2 * ∑ i : Fin n, ∑ j : Fin n, (Y i j) ^ 2 ∧
    0 ≤ (sonnComplementMinus Y * sonnComplementMinus Y).trace ∧
    (Y ≠ 0 → 0 < (sonnComplementMinus Y * sonnComplementMinus Y).trace) ∧
    (let ph := n * (n + 1) / 2
     let nh := so2nUnComplexDim n
     let pm := so2nUnComplexDim n
     let nm := so2nUnComplexDim n
     let pg := ph + pm
     let ng := nh + nm
     pm = pg - ph ∧ nm = ng - nh ∧ pm + nm = so2nUnRealDim n ∧
       ph + nh = n ^ 2 ∧ pg + ng = n * (2 * n - 1)) := by
  have horth : (sonnComplementPlus X * sonnComplementMinus Y).trace = 0 := by
    dsimp [sonnComplementPlus, sonnComplementMinus]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg]
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hplus_eq :
      (sonnComplementPlus X * sonnComplementPlus X).trace =
        -2 * ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
    have htr : (sonnComplementPlus X * sonnComplementPlus X).trace = 2 * (X * X).trace := by
      dsimp [sonnComplementPlus]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
      ring
    rw [htr, trace_skew_sq_eq_neg_sum_sq X hX]
    ring
  have hminus_eq :
      (sonnComplementMinus Y * sonnComplementMinus Y).trace =
        2 * ∑ i : Fin n, ∑ j : Fin n, (Y i j) ^ 2 := by
    have htr : (sonnComplementMinus Y * sonnComplementMinus Y).trace = -2 * (Y * Y).trace := by
      dsimp [sonnComplementMinus]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg,
        Matrix.neg_mul]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
        Finset.sum_neg_distrib]
      ring
    rw [htr, trace_skew_sq_eq_neg_sum_sq Y hY]
    ring
  have hsum_nonneg : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := fun A =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsum_pos : ∀ A : Matrix (Fin n) (Fin n) ℝ, A ≠ 0 →
      0 < ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    intro A hAne
    have hex : ∃ i j : Fin n, A i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hAne (Matrix.ext h)
    rcases hex with ⟨i₀, j₀, hij⟩
    have hterm : 0 < (A i₀ j₀) ^ 2 := sq_pos_of_ne_zero hij
    have hle1 : (A i₀ j₀) ^ 2 ≤ ∑ j : Fin n, (A i₀ j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (A i₀ j)) (Finset.mem_univ j₀)
    have hle2 : ∑ j : Fin n, (A i₀ j) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))
        (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hterm (le_trans hle1 hle2)
  have hplus_le : (sonnComplementPlus X * sonnComplementPlus X).trace ≤ 0 := by
    rw [hplus_eq]
    linarith [hsum_nonneg X]
  have hplus_lt : X ≠ 0 → (sonnComplementPlus X * sonnComplementPlus X).trace < 0 := by
    intro hXne
    rw [hplus_eq]
    linarith [hsum_pos X hXne]
  have hminus_ge : 0 ≤ (sonnComplementMinus Y * sonnComplementMinus Y).trace := by
    rw [hminus_eq]
    linarith [hsum_nonneg Y]
  have hminus_gt : Y ≠ 0 → 0 < (sonnComplementMinus Y * sonnComplementMinus Y).trace := by
    intro hYne
    rw [hminus_eq]
    linarith [hsum_pos Y hYne]
  have hsig :
      let ph := n * (n + 1) / 2
      let nh := so2nUnComplexDim n
      let pm := so2nUnComplexDim n
      let nm := so2nUnComplexDim n
      let pg := ph + pm
      let ng := nh + nm
      pm = pg - ph ∧ nm = ng - nh ∧ pm + nm = so2nUnRealDim n ∧
        ph + nh = n ^ 2 ∧ pg + ng = n * (2 * n - 1) := by
    intro ph nh pm nm pg ng
    have hsub := signature_sub_of_orth_sum pg ng ph nh pm nm rfl rfl
    have hpm_nm : pm + nm = so2nUnRealDim n := by
      dsimp [pm, nm]
      rw [← two_mul]
      exact (so2n_un_dim_identity n).2
    have hgl : ph + nh = n ^ 2 := by
      dsimp [ph, nh, so2nUnComplexDim]
      cases n with
      | zero => simp
      | succ m =>
          rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hm : m = 2 * k := by omega
            rw [hm]
            have h1 : (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1) := by
              rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, ← mul_assoc, mul_comm (2 * k + 1) 2,
                mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
            have h2 : (2 * k + 1) * (2 * k) / 2 = (2 * k + 1) * k := by
              rw [← mul_assoc, mul_comm (2 * k + 1) 2, mul_assoc,
                Nat.mul_div_cancel_left _ (by norm_num)]
            simp only [Nat.add_sub_cancel]
            rw [h1, h2]
            ring
          · have hm : m = 2 * k + 1 := by omega
            rw [hm]
            have h1 : (2 * k + 1 + 1) * (2 * k + 1 + 1 + 1) / 2 =
                (k + 1) * (2 * k + 3) := by
              rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
                show 2 * (k + 1) + 1 = 2 * k + 3 by ring, mul_assoc,
                Nat.mul_div_cancel_left _ (by norm_num)]
            have h2 : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
              rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, mul_assoc,
                Nat.mul_div_cancel_left _ (by norm_num)]
            simp only [Nat.add_sub_cancel]
            rw [h1, h2]
            ring
    have hsonn : pg + ng = n * (2 * n - 1) := by
      dsimp [pg, ng]
      have hrearr : (ph + pm) + (nh + nm) = (ph + nh) + (pm + nm) := by ring
      rw [hrearr, hgl, hpm_nm]
      cases n with
      | zero => simp [so2nUnRealDim]
      | succ m =>
          have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          simp only [so2nUnRealDim, Nat.succ_sub_succ_eq_sub, tsub_zero, hsub]
          ring
    exact ⟨hsub.1, hsub.2.1, hpm_nm, hgl, hsonn⟩
  exact ⟨horth, hplus_eq, hplus_le, hplus_lt, hminus_eq, hminus_ge, hminus_gt, hsig⟩

/-! ## Section 3: Six Nuclear Regimes & Emergent Collective Coset $G_{\text{sym}}/H_{\text{vac}}$ (R3) -/

/-- Emergent collective coset summary for each of the six nuclear symmetry regimes,
reconciling 2-flavor `U(1)_p × U(1)_n` (`3, 4, 7, 8, 8, 8` in `NuclearRegimeStabilizerHierarchy`)
with 1-flavor effective `U(1)_N` (`3, 4, 6, 7, 7, 7` in `NuclearRegimeStabilizer.jl`). -/
structure CollectiveCosetSummary where
  regime : NuclearRegimeId
  cmDim : ℕ
  rotGoldstoneDim : ℕ
  pairGoldstoneDimTwoFlavor : ℕ
  pairGoldstoneDimOneFlavor : ℕ
  bohrDim : ℕ
  totalGoldstoneDimTwoFlavor : ℕ
  totalGoldstoneDimOneFlavor : ℕ
  hasTimeOdd : Bool
  hasChirality : Bool
  deriving DecidableEq, Repr

/-- Emergent collective coset specification for each `NuclearRegimeId`. -/
def collectiveCosetOfRegime : NuclearRegimeId → CollectiveCosetSummary
  | .doublyMagicSpherical =>
      { regime := .doublyMagicSpherical
        cmDim := 3
        rotGoldstoneDim := 0
        pairGoldstoneDimTwoFlavor := 0
        pairGoldstoneDimOneFlavor := 0
        bohrDim := 0
        totalGoldstoneDimTwoFlavor := 3
        totalGoldstoneDimOneFlavor := 3
        hasTimeOdd := false
        hasChirality := false }
  | .semiMagicSuperfluid =>
      { regime := .semiMagicSuperfluid
        cmDim := 3
        rotGoldstoneDim := 0
        pairGoldstoneDimTwoFlavor := 1
        pairGoldstoneDimOneFlavor := 1
        bohrDim := 0
        totalGoldstoneDimTwoFlavor := 4
        totalGoldstoneDimOneFlavor := 4
        hasTimeOdd := false
        hasChirality := false }
  | .axialDeformed =>
      { regime := .axialDeformed
        cmDim := 3
        rotGoldstoneDim := 2
        pairGoldstoneDimTwoFlavor := 2
        pairGoldstoneDimOneFlavor := 1
        bohrDim := 2
        totalGoldstoneDimTwoFlavor := 7
        totalGoldstoneDimOneFlavor := 6
        hasTimeOdd := false
        hasChirality := false }
  | .triaxialStatic =>
      { regime := .triaxialStatic
        cmDim := 3
        rotGoldstoneDim := 3
        pairGoldstoneDimTwoFlavor := 2
        pairGoldstoneDimOneFlavor := 1
        bohrDim := 2
        totalGoldstoneDimTwoFlavor := 8
        totalGoldstoneDimOneFlavor := 7
        hasTimeOdd := false
        hasChirality := false }
  | .zAxisCranked =>
      { regime := .zAxisCranked
        cmDim := 3
        rotGoldstoneDim := 3
        pairGoldstoneDimTwoFlavor := 2
        pairGoldstoneDimOneFlavor := 1
        bohrDim := 2
        totalGoldstoneDimTwoFlavor := 8
        totalGoldstoneDimOneFlavor := 7
        hasTimeOdd := true
        hasChirality := false }
  | .tiltedChiralCranked =>
      { regime := .tiltedChiralCranked
        cmDim := 3
        rotGoldstoneDim := 3
        pairGoldstoneDimTwoFlavor := 2
        pairGoldstoneDimOneFlavor := 1
        bohrDim := 2
        totalGoldstoneDimTwoFlavor := 8
        totalGoldstoneDimOneFlavor := 7
        hasTimeOdd := true
        hasChirality := true }

instance : Inhabited CollectiveCosetSummary :=
  ⟨collectiveCosetOfRegime .doublyMagicSpherical⟩

/-- **Six-Regime Collective Coset Bridge (R3)**:
connects `collectiveCosetOfRegime` across all six nuclear regimes to
`brokenContinuousCount`, `brokenRotationalCount`, `brokenPairingCount`,
`regime_stabilizer_strict_chain`, and `six_nuclear_regimes_verified`, reconciling
the 2-flavor `U(1)_p × U(1)_n` counts `(3, 4, 7, 8, 8, 8)` with the 1-flavor `U(1)_N`
counts `(3, 4, 6, 7, 7, 7)`. -/
theorem six_regimes_collective_coset_bridge :
    (∀ r : NuclearRegimeId,
      let s := collectiveCosetOfRegime r
      s.totalGoldstoneDimTwoFlavor = brokenContinuousCount r ∧
      s.rotGoldstoneDim = brokenRotationalCount r ∧
      s.pairGoldstoneDimTwoFlavor = brokenPairingCount r ∧
      s.totalGoldstoneDimTwoFlavor = s.cmDim + s.rotGoldstoneDim + s.pairGoldstoneDimTwoFlavor ∧
      s.totalGoldstoneDimOneFlavor = s.cmDim + s.rotGoldstoneDim + s.pairGoldstoneDimOneFlavor) ∧
    (collectiveCosetOfRegime .doublyMagicSpherical).totalGoldstoneDimTwoFlavor = 3 ∧
    (collectiveCosetOfRegime .semiMagicSuperfluid).totalGoldstoneDimTwoFlavor = 4 ∧
    (collectiveCosetOfRegime .axialDeformed).totalGoldstoneDimTwoFlavor = 7 ∧
    (collectiveCosetOfRegime .triaxialStatic).totalGoldstoneDimTwoFlavor = 8 ∧
    (collectiveCosetOfRegime .zAxisCranked).totalGoldstoneDimTwoFlavor = 8 ∧
    (collectiveCosetOfRegime .tiltedChiralCranked).totalGoldstoneDimTwoFlavor = 8 ∧
    (collectiveCosetOfRegime .doublyMagicSpherical).totalGoldstoneDimOneFlavor = 3 ∧
    (collectiveCosetOfRegime .semiMagicSuperfluid).totalGoldstoneDimOneFlavor = 4 ∧
    (collectiveCosetOfRegime .axialDeformed).totalGoldstoneDimOneFlavor = 6 ∧
    (collectiveCosetOfRegime .triaxialStatic).totalGoldstoneDimOneFlavor = 7 ∧
    (collectiveCosetOfRegime .zAxisCranked).totalGoldstoneDimOneFlavor = 7 ∧
    (collectiveCosetOfRegime .tiltedChiralCranked).totalGoldstoneDimOneFlavor = 7 ∧
    ((∀ g, survivingGenerators .tiltedChiralCranked g = true →
        survivingGenerators .zAxisCranked g = true) ∧
      (∀ g, survivingGenerators .zAxisCranked g = true →
        survivingGenerators .triaxialStatic g = true) ∧
      (∀ g, survivingGenerators .triaxialStatic g = true →
        survivingGenerators .axialDeformed g = true) ∧
      (∀ g, survivingGenerators .axialDeformed g = true →
        survivingGenerators .semiMagicSuperfluid g = true) ∧
      (∀ g, survivingGenerators .semiMagicSuperfluid g = true →
        survivingGenerators .doublyMagicSpherical g = true)) ∧
    (0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 0 ∧
      0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 1 ∧
      0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 2) := by
  have hall : ∀ r : NuclearRegimeId,
      let s := collectiveCosetOfRegime r
      s.totalGoldstoneDimTwoFlavor = brokenContinuousCount r ∧
      s.rotGoldstoneDim = brokenRotationalCount r ∧
      s.pairGoldstoneDimTwoFlavor = brokenPairingCount r ∧
      s.totalGoldstoneDimTwoFlavor = s.cmDim + s.rotGoldstoneDim + s.pairGoldstoneDimTwoFlavor ∧
      s.totalGoldstoneDimOneFlavor = s.cmDim + s.rotGoldstoneDim + s.pairGoldstoneDimOneFlavor := by
    intro r
    cases r <;> decide
  have hchain := regime_stabilizer_strict_chain
  have hsix := six_nuclear_regimes_verified
  exact ⟨hall, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨hchain.1, hchain.2.2.2.1, hchain.2.2.2.2.2.2.1,
      hchain.2.2.2.2.2.2.2.2.2.1, hchain.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hsix.2.2.2.1.2.2.2.1, hsix.2.2.2.1.2.2.2.2.1, hsix.2.2.2.1.2.2.2.2.2⟩⟩

/-! ## Section 4: Soldering — Maurer–Cartan 1-Forms on $G_{\text{sym}}/H_{\text{vac}}$ (R4) -/

/-- Canonical `so(3)` hat map using the exact `+` sign of `kksForm`. -/
def so3Hat (ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  kksForm ω

/-- Matrix-vector action of `so3Hat ω` equals the 3D cross product `ω × v`. -/
theorem so3_hat_mulVec_eq_cross3 (ω v : Fin 3 → ℝ) :
    so3Hat ω *ᵥ v = cross3 ω v := by
  ext i
  fin_cases i <;>
    simp [so3Hat, kksForm, cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- Lie bracket `[so3Hat ω₁, so3Hat ω₂] = so3Hat (ω₁ × ω₂)`. -/
theorem so3_hat_comm_eq_cross3 (ω₁ ω₂ : Fin 3 → ℝ) :
    so3Hat ω₁ * so3Hat ω₂ - so3Hat ω₂ * so3Hat ω₁ = so3Hat (cross3 ω₁ ω₂) :=
  kks_form_comm_eq_cross3 ω₁ ω₂

/-- Component `i` of the `SO(3)` Maurer–Cartan 2-form residual
`(dω)^i(X₁, X₂) + (1/2) ε^i_{jk} (ω^j ∧ ω^k)(X₁, X₂)`. -/
def maurerCartanResidual3 (d₁ω₂ d₂ω₁ ω₁ ω₂ : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (d₁ω₂ i - d₂ω₁ i) +
    (1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3,
      (leviCivita3 i j k : ℝ) * (ω₁ j * ω₂ k - ω₂ j * ω₁ k)

private lemma half_levi_civita_antisym_eq_cross3 (ω₁ ω₂ : Fin 3 → ℝ) (i : Fin 3) :
    (1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3,
        (leviCivita3 i j k : ℝ) * (ω₁ j * ω₂ k - ω₂ j * ω₁ k) =
      cross3 ω₁ ω₂ i := by
  fin_cases i <;>
    simp [leviCivita3, cross3, Fin.sum_univ_three] <;>
    ring

private lemma maurer_cartan_residual3_eq_sub_add_cross3
    (d₁ω₂ d₂ω₁ ω₁ ω₂ : Fin 3 → ℝ) (i : Fin 3) :
    maurerCartanResidual3 d₁ω₂ d₂ω₁ ω₁ ω₂ i = (d₁ω₂ i - d₂ω₁ i) + cross3 ω₁ ω₂ i := by
  unfold maurerCartanResidual3
  rw [half_levi_civita_antisym_eq_cross3]

/-- **Maurer–Cartan Structure Equations on $G_{\text{sym}}/H_{\text{vac}}$ (R4)**:
1. Matrix Maurer–Cartan equation `so3Hat d₁ω₂ - so3Hat d₂ω₁ + [so3Hat ω₁, so3Hat ω₂] = 0`
   is equivalent to componentwise $d\omega^i + \frac{1}{2}\varepsilon^i{}_{jk}\omega^j \wedge \omega^k = 0$;
2. Left Maurer–Cartan form `mcLeft D g = g⁻¹ (D g)` for commuting derivations satisfies
   `D₁ Ω₂ - D₂ Ω₁ + [Ω₁, Ω₂] = 0`;
3. Abelian translational `dR` and pairing `dφ` 1-forms have vanishing exterior derivative
   (`d(dR) = 0`, `d(dφ) = 0`) when mixed partial derivatives commute. -/
theorem so3_maurer_cartan_structure_eq
    (d₁ω₂ d₂ω₁ ω₁ ω₂ : Fin 3 → ℝ)
    {A : Type*} [Ring A] (D₁ D₂ : NoncommDerivation A) (g : Aˣ)
    (hcomm : ∀ x : A, NoncommDerivation.commutator D₁ D₂ x = 0)
    (d₁d₂R d₂d₁R : Fin 3 → ℝ) (hR : d₁d₂R = d₂d₁R)
    (d₁d₂φ d₂d₁φ : ℝ) (hφ : d₁d₂φ = d₂d₁φ) :
    (so3Hat d₁ω₂ - so3Hat d₂ω₁ +
        (so3Hat ω₁ * so3Hat ω₂ - so3Hat ω₂ * so3Hat ω₁) = 0 ↔
      ∀ i : Fin 3, maurerCartanResidual3 d₁ω₂ d₂ω₁ ω₁ ω₂ i = 0) ∧
    (D₁ (mcLeft D₂ g) - D₂ (mcLeft D₁ g) +
      (mcLeft D₁ g * mcLeft D₂ g - mcLeft D₂ g * mcLeft D₁ g) = 0) ∧
    (d₁d₂R - d₂d₁R = 0 ∧ d₁d₂φ - d₂d₁φ = 0) := by
  have hmc :
      so3Hat d₁ω₂ - so3Hat d₂ω₁ +
          (so3Hat ω₁ * so3Hat ω₂ - so3Hat ω₂ * so3Hat ω₁) = 0 ↔
        ∀ i : Fin 3, maurerCartanResidual3 d₁ω₂ d₂ω₁ ω₁ ω₂ i = 0 := by
    have hhat :
        so3Hat d₁ω₂ - so3Hat d₂ω₁ +
            (so3Hat ω₁ * so3Hat ω₂ - so3Hat ω₂ * so3Hat ω₁) =
          so3Hat (fun i => maurerCartanResidual3 d₁ω₂ d₂ω₁ ω₁ ω₂ i) := by
      rw [so3_hat_comm_eq_cross3 ω₁ ω₂]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [so3Hat, kksForm, maurer_cartan_residual3_eq_sub_add_cross3] <;>
        ring
    rw [hhat]
    constructor
    · intro h i
      fin_cases i
      · have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) h
        simpa [so3Hat, kksForm] using h21
      · have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
        simpa [so3Hat, kksForm] using h02
      · have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) h
        simpa [so3Hat, kksForm] using h10
    · intro hi
      ext a b
      fin_cases a <;> fin_cases b <;> simp [so3Hat, kksForm, hi]
  exact ⟨hmc, mc_left_commuting_derivs_eq D₁ D₂ g hcomm, ⟨sub_eq_zero.mpr hR, sub_eq_zero.mpr hφ⟩⟩

/-! ## Section 5: Collective Metric, Bohr–Mottelson Rotor & BKM–Koszul–Drazin Bridge (R4) -/

/-- Collective metric data `(M_tot, ℐ_rot, ℐ_pair, B_vib)` on `G_sym / H_vac × (β, γ)`. -/
structure CollectiveMetricData where
  mTot : ℝ
  inertia3 : Matrix (Fin 3) (Fin 3) ℝ
  iPair : ℝ
  bVib : Matrix (Fin 2) (Fin 2) ℝ
  hMTotPos : 0 < mTot
  hInertiaSymm : inertia3ᵀ = inertia3
  hInertiaPsd : ∀ v : Fin 3 → ℝ, 0 ≤ dot3 v (inertia3 *ᵥ v)
  hIPairNonneg : 0 ≤ iPair
  hBVibSymm : bVibᵀ = bVib
  hBVibPsd : ∀ q : Fin 2 → ℝ, 0 ≤ q ⬝ᵥ (bVib *ᵥ q)

instance : Inhabited CollectiveMetricData where
  default :=
    { mTot := 1
      inertia3 := 1
      iPair := 1
      bVib := 1
      hMTotPos := by norm_num
      hInertiaSymm := by simp
      hInertiaPsd := fun v => by
        simp only [dot3, Matrix.one_mulVec]
        nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
      hIPairNonneg := by norm_num
      hBVibSymm := by simp
      hBVibPsd := fun q => by
        simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]
        nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1)] }

/-- Collective Riemannian line element
`ds²_coll = M_tot dR² + ωᵀ ℐ ω + ℐ_pair dφ² + dqᵀ B_vib dq`. -/
def collectiveLineElement (M : CollectiveMetricData)
    (dR : Fin 3 → ℝ) (ω : Fin 3 → ℝ) (dφ : ℝ) (dq : Fin 2 → ℝ) : ℝ :=
  M.mTot * dot3 dR dR + dot3 ω (M.inertia3 *ᵥ ω) + M.iPair * dφ ^ 2 + dq ⬝ᵥ (M.bVib *ᵥ dq)

/-- The collective line element is everywhere non-negative and strictly positive whenever
translational velocity `dR ≠ 0`. -/
theorem collective_line_element_nonneg (M : CollectiveMetricData)
    (dR : Fin 3 → ℝ) (ω : Fin 3 → ℝ) (dφ : ℝ) (dq : Fin 2 → ℝ) :
    0 ≤ collectiveLineElement M dR ω dφ dq ∧
    (dR ≠ 0 → 0 < collectiveLineElement M dR ω dφ dq) := by
  have hdot_nonneg : 0 ≤ dot3 dR dR := by
    unfold dot3
    nlinarith [mul_self_nonneg (dR 0), mul_self_nonneg (dR 1), mul_self_nonneg (dR 2)]
  have hcm : 0 ≤ M.mTot * dot3 dR dR := mul_nonneg (le_of_lt M.hMTotPos) hdot_nonneg
  have hrot : 0 ≤ dot3 ω (M.inertia3 *ᵥ ω) := M.hInertiaPsd ω
  have hpair : 0 ≤ M.iPair * dφ ^ 2 := mul_nonneg M.hIPairNonneg (sq_nonneg dφ)
  have hvib : 0 ≤ dq ⬝ᵥ (M.bVib *ᵥ dq) := M.hBVibPsd dq
  refine ⟨by unfold collectiveLineElement; linarith, fun hdR => ?_⟩
  have hdot_pos : 0 < dot3 dR dR := by
    have hex : dR 0 ≠ 0 ∨ dR 1 ≠ 0 ∨ dR 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hdR
      ext i; fin_cases i <;> simp [h]
    unfold dot3
    rcases hex with h0 | h1 | h2
    · have := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (dR 1), sq_nonneg (dR 2)]
    · have := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (dR 0), sq_nonneg (dR 2)]
    · have := sq_pos_of_ne_zero h2
      nlinarith [sq_nonneg (dR 0), sq_nonneg (dR 1)]
  have hcm_pos : 0 < M.mTot * dot3 dR dR := mul_pos M.hMTotPos hdot_pos
  unfold collectiveLineElement
  linarith

/-- Canonical 0-indexed Bohr–Mottelson principal moments of inertia
`ℐ_k(β, γ) = 4 B β² sin²(γ - 2π k / 3)` built directly on `bohrInertia`. -/
def bohrPrincipalInertia (B beta gamma : ℝ) (k : Fin 3) : ℝ :=
  bohrInertia beta B (gamma - 2 * Real.pi * (k.val : ℝ) / 3)

/-- Triality cyclic shift `γ ↦ γ + 2π/3` permutes the three principal moments of inertia. -/
theorem bohr_principal_inertia_cycle (B beta gamma : ℝ) :
    bohrPrincipalInertia B beta (gamma + 2 * Real.pi / 3) 1 =
        bohrPrincipalInertia B beta gamma 0 ∧
      bohrPrincipalInertia B beta (gamma + 2 * Real.pi / 3) 2 =
        bohrPrincipalInertia B beta gamma 1 ∧
      bohrPrincipalInertia B beta (gamma + 2 * Real.pi / 3) 0 =
        bohrPrincipalInertia B beta gamma 2 := by
  unfold bohrPrincipalInertia bohrInertia
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_two,
    mul_zero, zero_div, sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · have h : gamma + 2 * Real.pi / 3 - 2 * Real.pi * 1 / 3 = gamma := by ring
    rw [h]
  · have h : gamma + 2 * Real.pi / 3 - 2 * Real.pi * 2 / 3 = gamma - 2 * Real.pi * 1 / 3 := by
      ring
    rw [h]
  · have h : gamma + 2 * Real.pi / 3 = (gamma - 2 * Real.pi * 2 / 3) + 2 * Real.pi := by ring
    rw [h, Real.sin_add_two_pi]

/-- **Bohr–Mottelson Index Reconciliation Theorem**:
aligns canonical 0-indexed `bohrPrincipalInertia` (`k=0 ↦ sin²γ`),
1-indexed `TriaxialPRMRealD2Bridge.triaxialInertia` (`k=2 ↦ sin²γ`), and
`Collective5DCHMetricPositivity.bohrInertia`. -/
theorem bohr_mottelson_index_bridge (B beta gamma : ℝ) :
    (bohrPrincipalInertia B beta gamma 0 =
        bohrInertia beta B gamma ∧
      bohrPrincipalInertia B beta gamma 0 =
        InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge.triaxialInertia B beta gamma 2) ∧
    (bohrPrincipalInertia B beta gamma 1 =
        bohrInertia beta B (gamma - 2 * Real.pi / 3) ∧
      bohrPrincipalInertia B beta gamma 1 =
        InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge.triaxialInertia B beta gamma 0) ∧
    (bohrPrincipalInertia B beta gamma 2 =
        bohrInertia beta B (gamma - 4 * Real.pi / 3) ∧
      bohrPrincipalInertia B beta gamma 2 =
        InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge.triaxialInertia B beta gamma 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · unfold bohrPrincipalInertia bohrInertia
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero]
  · unfold bohrPrincipalInertia bohrInertia
      InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge.triaxialInertia
      InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge.axisSineSq
    simp only [Fin.val_zero, Fin.val_two, Nat.cast_zero, mul_zero, zero_div, sub_zero]
    have h2pi : gamma - 2 * Real.pi * ↑(2 + 1 : ℕ) / 3 = gamma - 2 * Real.pi := by
      norm_num
    rw [h2pi, Real.sin_sub_two_pi]
    ring
  · unfold bohrPrincipalInertia bohrInertia
    simp only [Fin.val_one, Nat.cast_one]
    have h1 : gamma - 2 * Real.pi * 1 / 3 = gamma - 2 * Real.pi / 3 := by ring
    rw [h1]
  · unfold bohrPrincipalInertia bohrInertia
      InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge.triaxialInertia
      InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge.axisSineSq
    simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, zero_add]
    have h1 : gamma - 2 * Real.pi * 1 / 3 = gamma - 2 * Real.pi * ↑(1 : ℕ) / 3 := by
      norm_num
    rw [h1]
    ring
  · unfold bohrPrincipalInertia bohrInertia
    simp only [Fin.val_two, Nat.cast_two]
    have h2 : gamma - 2 * Real.pi * 2 / 3 = gamma - 4 * Real.pi / 3 := by ring
    rw [h2]
  · unfold bohrPrincipalInertia bohrInertia
      InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge.triaxialInertia
      InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge.axisSineSq
    simp only [Fin.val_two, Fin.val_one, Nat.cast_two]
    have h2 : gamma - 2 * Real.pi * 2 / 3 = gamma - 2 * Real.pi * ↑(1 + 1 : ℕ) / 3 := by
      norm_num
    rw [h2]
    ring

/-- **Bohr–Mottelson Axial Vanishing, $D_2$/$S_3$ $\gamma$-Symmetry, and Sum Rule (R4)**:
1. Axial limit `γ = 0`: `ℐ₀(β, 0) = 0`, `bohrInertia β B (0 - 2π·3/3) = 0`, `ℐ₁ = ℐ₂ = 3 B β²`;
2. $S_3$ cyclic order-3 shift `γ ↦ γ + 2π/3` (`bohr_principal_inertia_cycle`);
3. $S_3$ reflection `γ ↦ -γ` (fixes axis `0`, swaps `1 ↔ 2`);
4. Sextant duality `γ ↦ π/3 - γ` (swaps `0 ↔ 2`, fixes `1`);
5. Sum rule `ℐ₀ + ℐ₁ + ℐ₂ = 6 B β²`. -/
theorem bohr_mottelson_axial_vanishing_and_s3_symm (B beta gamma : ℝ) :
    (bohrPrincipalInertia B beta 0 0 = 0 ∧
      bohrInertia beta B (0 - 2 * Real.pi * 3 / 3) = 0 ∧
      bohrPrincipalInertia B beta 0 1 = 3 * B * beta ^ 2 ∧
      bohrPrincipalInertia B beta 0 2 = 3 * B * beta ^ 2) ∧
    (bohrPrincipalInertia B beta (gamma + 2 * Real.pi / 3) 1 =
        bohrPrincipalInertia B beta gamma 0 ∧
      bohrPrincipalInertia B beta (gamma + 2 * Real.pi / 3) 2 =
        bohrPrincipalInertia B beta gamma 1 ∧
      bohrPrincipalInertia B beta (gamma + 2 * Real.pi / 3) 0 =
        bohrPrincipalInertia B beta gamma 2) ∧
    (bohrPrincipalInertia B beta (-gamma) 0 =
        bohrPrincipalInertia B beta gamma 0 ∧
      bohrPrincipalInertia B beta (-gamma) 1 =
        bohrPrincipalInertia B beta gamma 2 ∧
      bohrPrincipalInertia B beta (-gamma) 2 =
        bohrPrincipalInertia B beta gamma 1) ∧
    (bohrPrincipalInertia B beta (Real.pi / 3 - gamma) 0 =
        bohrPrincipalInertia B beta gamma 2 ∧
      bohrPrincipalInertia B beta (Real.pi / 3 - gamma) 1 =
        bohrPrincipalInertia B beta gamma 1 ∧
      bohrPrincipalInertia B beta (Real.pi / 3 - gamma) 2 =
        bohrPrincipalInertia B beta gamma 0) ∧
    (∑ k : Fin 3, bohrPrincipalInertia B beta gamma k =
      6 * B * beta ^ 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have haxial :
      bohrPrincipalInertia B beta 0 0 = 0 ∧
      bohrInertia beta B (0 - 2 * Real.pi * 3 / 3) = 0 ∧
      bohrPrincipalInertia B beta 0 1 = 3 * B * beta ^ 2 ∧
      bohrPrincipalInertia B beta 0 2 = 3 * B * beta ^ 2 := by
    have hs1 : Real.sin (0 - 2 * Real.pi * 1 / 3) ^ 2 = 3 / 4 := by
      have harg : (0 : ℝ) - 2 * Real.pi * 1 / 3 = -(Real.pi - Real.pi / 3) := by ring
      rw [harg, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three, neg_sq, div_pow, hsq3]
      norm_num
    have hs2 : Real.sin (0 - 2 * Real.pi * 2 / 3) ^ 2 = 3 / 4 := by
      have harg : (0 : ℝ) - 2 * Real.pi * 2 / 3 = (Real.pi - Real.pi / 3) - 2 * Real.pi := by ring
      rw [harg, Real.sin_sub_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three, div_pow, hsq3]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [bohrPrincipalInertia, bohrInertia]
    · have h2pi : (0 : ℝ) - 2 * Real.pi * 3 / 3 = -2 * Real.pi := by ring
      rw [h2pi]
      simp [bohrInertia]
    · unfold bohrPrincipalInertia bohrInertia
      simp only [Fin.val_one, Nat.cast_one]
      rw [hs1]; ring
    · unfold bohrPrincipalInertia bohrInertia
      simp only [Fin.val_two, Nat.cast_two]
      rw [hs2]; ring
  have hneg :
      bohrPrincipalInertia B beta (-gamma) 0 =
        bohrPrincipalInertia B beta gamma 0 ∧
      bohrPrincipalInertia B beta (-gamma) 1 =
        bohrPrincipalInertia B beta gamma 2 ∧
      bohrPrincipalInertia B beta (-gamma) 2 =
        bohrPrincipalInertia B beta gamma 1 := by
    unfold bohrPrincipalInertia bohrInertia
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_two,
      mul_zero, zero_div, sub_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.sin_neg, neg_sq]
    · have h1 : -gamma - 2 * Real.pi * 1 / 3 = -(gamma - 2 * Real.pi * 2 / 3) - 2 * Real.pi := by
        ring
      rw [h1, Real.sin_sub_two_pi, Real.sin_neg, neg_sq]
    · have h2 : -gamma - 2 * Real.pi * 2 / 3 = -(gamma - 2 * Real.pi * 1 / 3) - 2 * Real.pi := by
        ring
      rw [h2, Real.sin_sub_two_pi, Real.sin_neg, neg_sq]
  have hsext :
      bohrPrincipalInertia B beta (Real.pi / 3 - gamma) 0 =
        bohrPrincipalInertia B beta gamma 2 ∧
      bohrPrincipalInertia B beta (Real.pi / 3 - gamma) 1 =
        bohrPrincipalInertia B beta gamma 1 ∧
      bohrPrincipalInertia B beta (Real.pi / 3 - gamma) 2 =
        bohrPrincipalInertia B beta gamma 0 := by
    unfold bohrPrincipalInertia bohrInertia
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_two,
      mul_zero, zero_div, sub_zero]
    refine ⟨?_, ?_, ?_⟩
    · have h0 : Real.pi / 3 - gamma = -(gamma - 2 * Real.pi * 2 / 3) - Real.pi := by ring
      rw [h0, Real.sin_sub_pi, Real.sin_neg, neg_sq, neg_sq]
    · have h1 : Real.pi / 3 - gamma - 2 * Real.pi * 1 / 3 =
          -(gamma - 2 * Real.pi * 1 / 3) - Real.pi := by ring
      rw [h1, Real.sin_sub_pi, Real.sin_neg, neg_sq, neg_sq]
    · have h2 : Real.pi / 3 - gamma - 2 * Real.pi * 2 / 3 = -gamma - Real.pi := by ring
      rw [h2, Real.sin_sub_pi, Real.sin_neg, neg_sq, neg_sq]
  have hsum :
      ∑ k : Fin 3, bohrPrincipalInertia B beta gamma k =
        6 * B * beta ^ 2 := by
    rw [Fin.sum_univ_three]
    unfold bohrPrincipalInertia bohrInertia
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_two,
      mul_zero, zero_div, sub_zero]
    have h1 : Real.sin (gamma - 2 * Real.pi * 1 / 3) =
        -(1 / 2) * Real.sin gamma - (Real.sqrt 3 / 2) * Real.cos gamma := by
      have harg : gamma - 2 * Real.pi * 1 / 3 = (gamma + Real.pi / 3) - Real.pi := by ring
      rw [harg, Real.sin_sub_pi, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    have h2 : Real.sin (gamma - 2 * Real.pi * 2 / 3) =
        -(1 / 2) * Real.sin gamma + (Real.sqrt 3 / 2) * Real.cos gamma := by
      have harg : gamma - 2 * Real.pi * 2 / 3 = (gamma - Real.pi / 3) - Real.pi := by ring
      rw [harg, Real.sin_sub_pi, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      ring
    rw [h1, h2]
    have hcs : Real.sin gamma ^ 2 + Real.cos gamma ^ 2 = 1 := Real.sin_sq_add_cos_sq gamma
    have htrig :
        Real.sin gamma ^ 2 +
          (-(1 / 2) * Real.sin gamma - Real.sqrt 3 / 2 * Real.cos gamma) ^ 2 +
          (-(1 / 2) * Real.sin gamma + Real.sqrt 3 / 2 * Real.cos gamma) ^ 2 = 3 / 2 := by
      nlinarith [hsq3, hcs]
    calc
      4 * beta ^ 2 * B * Real.sin gamma ^ 2 +
          4 * beta ^ 2 * B * (-(1 / 2) * Real.sin gamma - Real.sqrt 3 / 2 * Real.cos gamma) ^ 2 +
          4 * beta ^ 2 * B * (-(1 / 2) * Real.sin gamma + Real.sqrt 3 / 2 * Real.cos gamma) ^ 2
          = 4 * beta ^ 2 * B *
              (Real.sin gamma ^ 2 +
                (-(1 / 2) * Real.sin gamma - Real.sqrt 3 / 2 * Real.cos gamma) ^ 2 +
                (-(1 / 2) * Real.sin gamma + Real.sqrt 3 / 2 * Real.cos gamma) ^ 2) := by ring
      _ = 4 * beta ^ 2 * B * (3 / 2) := by rw [htrig]
      _ = 6 * B * beta ^ 2 := by ring
  exact ⟨haxial, bohr_principal_inertia_cycle B beta gamma, hneg, hsext, hsum⟩

private lemma dot3_comm_scalar (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  unfold dot3
  ring

/-- **Rotational Kinetic Energy Legendre Duality (R4)**:
`T = (1/2) ωᵀ ℐ ω = (1/2) Lᵀ ℐ⁻¹ L` for `L = ℐ ω` (`ℐ⁻¹ ℐ = 1`, `ℐ⁻¹ᵀ = ℐ⁻¹`). -/
theorem rotational_kinetic_energy_legendre_dual
    (I_mat I_inv : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ)
    (hSymm : I_invᵀ = I_inv) (hInv : I_inv * I_mat = 1) :
    let L := I_mat *ᵥ ω
    (1 / 2 : ℝ) * dot3 ω (I_mat *ᵥ ω) = (1 / 2 : ℝ) * dot3 L (I_inv *ᵥ L) ∧
    (∀ u v : Fin 3 → ℝ, dot3 (I_inv *ᵥ u) v = dot3 u (I_inv *ᵥ v)) := by
  intro L
  have hIL : I_inv *ᵥ L = ω := by
    dsimp [L]
    rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  have hsymm_dot : ∀ u v : Fin 3 → ℝ, dot3 (I_inv *ᵥ u) v = dot3 u (I_inv *ᵥ v) := by
    intro u v
    have hsymm_entry : ∀ i j : Fin 3, I_inv j i = I_inv i j := fun i j => by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hSymm
      simpa [Matrix.transpose_apply] using this
    simp only [dot3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    simp only [hsymm_entry 0 1, hsymm_entry 0 2, hsymm_entry 1 2]
    ring
  refine ⟨?_, hsymm_dot⟩
  rw [hIL, dot3_comm_scalar ω (I_mat *ᵥ ω)]

/-- **BKM–Koszul–Drazin Collective Metric Induction Theorem (R4)**:
the Souriau–Fisher BKM covariance metric `bkmMetric W O` (`W ≥ 0`), positive-root Koszul
cone metric `koszulConeMetric α β`, and Drazin Goldstone–Thouless–Valatin radical pairing
(`mkBlockSymplecticDrazin`, `symplectic_radical_conjugate_pairing`) constructively inhabit
`CollectiveMetricData` with non-negative collective line element and positive rotational
Thouless–Valatin inertia `ω(q_k, u_k) = (b k)⁻¹ > 0`. -/
theorem bkm_koszul_drazin_induces_collective_metric
    {d m : ℕ} (W : Fin d → Fin d → ℝ) (hW : ∀ i j, 0 ≤ W i j)
    (O : Fin 3 → Fin d → Fin d → ℝ)
    (α : Fin 2 → Fin 2 → ℝ) (β : Fin 2 → ℝ)
    (mTot iPair : ℝ) (hmTot : 0 < mTot) (hiPair : 0 ≤ iPair)
    (a b : Fin m → ℝ) (hb_pos : ∀ j, 0 < b j) (k : Fin m) (ha : a k = 0) :
    ∃ M : CollectiveMetricData,
      M.mTot = mTot ∧
      M.iPair = iPair ∧
      M.inertia3 = Matrix.of (bkmMetric W O) ∧
      M.bVib = Matrix.of (koszulConeMetric α β) ∧
      (∀ dR ω dφ dq, 0 ≤ collectiveLineElement M dR ω dφ dq) ∧
      (let S := mkBlockSymplecticDrazin a b (fun j => ne_of_gt (hb_pos j))
       let q := goldstoneBasisVec k
       let u := crankingPartnerVec b k
       S.M q = 0 ∧ S.M u = q ∧ S.Qrad q = q ∧ S.Pcore q = 0 ∧
         S.ω q u = (b k)⁻¹ ∧ 0 < (b k)⁻¹) := by
  have hb_ne : ∀ j, b j ≠ 0 := fun j => ne_of_gt (hb_pos j)
  let M : CollectiveMetricData :=
    { mTot := mTot
      inertia3 := Matrix.of (bkmMetric W O)
      iPair := iPair
      bVib := Matrix.of (koszulConeMetric α β)
      hMTotPos := hmTot
      hInertiaSymm := by
        ext i j
        exact bkmMetric_symm W O j i
      hInertiaPsd := fun v => by
        have hpsd := bkmMetric_psd W O hW v
        have hrewrite :
            dot3 v (Matrix.of (bkmMetric W O) *ᵥ v) =
              ∑ i : Fin 3, ∑ j : Fin 3, v i * bkmMetric W O i j * v j := by
          simp only [dot3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
            mul_add, mul_assoc, add_assoc]
        rw [hrewrite]
        exact hpsd
      hIPairNonneg := hiPair
      hBVibSymm := by
        ext i j
        exact koszul_cone_metric_symm α β j i
      hBVibPsd := fun q => by
        have hpsd := koszul_cone_metric_psd α β q
        have hrewrite :
            q ⬝ᵥ (Matrix.of (koszulConeMetric α β) *ᵥ q) =
              ∑ i : Fin 2, ∑ j : Fin 2, q i * koszulConeMetric α β i j * q j := by
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
          ring
        rw [hrewrite]
        exact hpsd }
  have hgtv := block_symplectic_drazin_goldstone_partner a b hb_ne k ha
  refine ⟨M, rfl, rfl, rfl, rfl,
    fun dR ω dφ dq => (collective_line_element_nonneg M dR ω dφ dq).1, ?_⟩
  exact ⟨hgtv.1, hgtv.2.1, hgtv.2.2.1, hgtv.2.2.2.1, hgtv.2.2.2.2.2.2.2.2,
    inv_pos.mpr (hb_pos k)⟩

/-! ## Section 6: Nomizu Curvature, Coriolis / Time-Odd Currents & Euler–Arnold (R4) -/

/-- **Nomizu Curvature, Coriolis Cranking & Time-Odd Vector Current Bridge (R4)**:
connects the reductive Nomizu curvature identities (`nomizu_curvature_skew`,
`nomizu_curvature_bianchi` on `so(3)`) with the Coriolis cranked Routhian signature laws
(`[H_z, R_z] = 0` vs `[H_tilt, R_z] ≠ 0`) and time-odd Walecka spatial vector currents `V_vec`. -/
theorem nomizu_coriolis_time_odd_bridge
    (X Y Z : Matrix (Fin 3) (Fin 3) ℝ)
    (epsP epsM delP delM ωz : ℝ) (ω : Fin 3 → ℝ) (hTilt : ω 0 ≠ 0 ∨ ω 1 ≠ 0)
    (pStatic pZ pTilt : DiracWaleckaPotential)
    (hpStatic : pStatic.vectorSpace = 0)
    (hpZ : pZ.vectorSpace 0 = 0 ∧ pZ.vectorSpace 1 = 0)
    (hpTilt : pTilt.vectorSpace 0 ≠ 0 ∨ pTilt.vectorSpace 1 ≠ 0) :
    let br : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ →
        Matrix (Fin 3) (Fin 3) ℝ := fun A B => A * B - B * A
    (-br (br X Y) Z = -(-br (br Y X) Z)) ∧
    ((-br (br X Y) Z) + (-br (br Y Z) X) + (-br (br Z X) Y) = 0) ∧
    (tiltedRouthian (baseSignatureHfb epsP epsM delP delM) pauliSpin2 ![0, 0, ωz] *
        sigRzNambu4 =
      sigRzNambu4 * tiltedRouthian (baseSignatureHfb epsP epsM delP delM) pauliSpin2 ![0, 0, ωz] ∧
      tiltedRouthian (baseSignatureHfb epsP epsM delP delM) pauliSpin2 ω * sigRzNambu4 ≠
        sigRzNambu4 * tiltedRouthian (baseSignatureHfb epsP epsM delP delM) pauliSpin2 ω) ∧
    (waleckaHamiltonian pStatic 0 * gamma0 = gamma0 * waleckaHamiltonian pStatic 0 ∧
      waleckaHamiltonian pZ 0 * diracSigRz = diracSigRz * waleckaHamiltonian pZ 0 ∧
      waleckaHamiltonian pTilt 0 * diracSigRz ≠ diracSigRz * waleckaHamiltonian pTilt 0) := by
  intro br
  have hskew : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, br A B = -br B A := fun A B => by
    dsimp [br]; abel
  have hnegL : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, br (-A) B = -br A B := fun A B => by
    dsimp [br]; simp only [Matrix.neg_mul, Matrix.mul_neg]; abel
  have hjac : ∀ A B C : Matrix (Fin 3) (Fin 3) ℝ,
      br (br A B) C + br (br B C) A + br (br C A) B = 0 := fun A B C => by
    dsimp [br]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hZ := z_cranked_routhian_decouples_signature epsP epsM delP delM ωz
  have hT := tilted_cranked_routhian_breaks_signature epsP epsM delP delM ω hTilt
  refine ⟨nomizu_curvature_skew br hskew hnegL X Y Z,
    nomizu_curvature_bianchi br hjac X Y Z,
    ⟨hZ.2.1, hT.2.1⟩,
    ⟨(walecka_regime_commutation_law pStatic).1 hpStatic,
      (walecka_regime_commutation_law pZ).2.1 hpZ,
      (walecka_regime_commutation_law pTilt).2.2 hpTilt⟩⟩

private lemma cross3_perp_left_scalar (u v : Fin 3 → ℝ) :
    (1 / 2 : ℝ) *
        ((cross3 u v 0 * u 0 + u 0 * cross3 u v 0) +
          (cross3 u v 1 * u 1 + u 1 * cross3 u v 1) +
          (cross3 u v 2 * u 2 + u 2 * cross3 u v 2)) = 0 := by
  dsimp [cross3]
  ring

private lemma cross3_perp_right_scalar (u v : Fin 3 → ℝ) :
    ∑ i : Fin 3, cross3 u v i * v i = 0 := by
  rw [Fin.sum_univ_three]
  dsimp [cross3]
  ring

/-- **Euler–Arnold Casimir & Energy Conservation on `so(3)^*` (R4)**:
along any differentiable trajectory `L : ℝ → (Fin 3 → ℝ)` satisfying
`dL/dt = L × (ℐ⁻¹ L)` for a symmetric inertia inverse `I_invᵀ = I_inv`:
1. Casimir `C₂ = (1/2) ‖L‖²` has zero time derivative;
2. Rotational energy `E = (1/2) Lᵀ ℐ⁻¹ L` has zero time derivative;
3. The Euler–Arnold vector field matches the `+` KKS coadjoint operator
   `cross3 (L t) (I_inv *ᵥ L t) = kksForm (L t) *ᵥ (I_inv *ᵥ L t)`. -/
theorem euler_arnold_casimir_and_energy_conserved
    (I_inv : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : I_invᵀ = I_inv)
    (L : ℝ → (Fin 3 → ℝ)) (t : ℝ)
    (hL : HasDerivAt L (cross3 (L t) (I_inv *ᵥ L t)) t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * dot3 (L s) (L s)) 0 t ∧
    HasDerivAt (fun s => (1 / 2 : ℝ) * dot3 (L s) (I_inv *ᵥ L s)) 0 t ∧
    cross3 (L t) (I_inv *ᵥ L t) = kksForm (L t) *ᵥ (I_inv *ᵥ L t) := by
  let dL := cross3 (L t) (I_inv *ᵥ L t)
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun s => L s i) (dL i) t :=
    fun i => hasDerivAt_pi.mp hL i
  have hcasimir_raw :
      HasDerivAt (fun s => (1 / 2 : ℝ) * dot3 (L s) (L s))
        ((1 / 2 : ℝ) *
          ((dL 0 * L t 0 + L t 0 * dL 0) +
            (dL 1 * L t 1 + L t 1 * dL 1) +
            (dL 2 * L t 2 + L t 2 * dL 2))) t := by
    have h0 := (hcomp 0).mul (hcomp 0)
    have h1 := (hcomp 1).mul (hcomp 1)
    have h2 := (hcomp 2).mul (hcomp 2)
    simpa [dot3, add_assoc] using ((h0.add h1).add h2).const_mul (1 / 2 : ℝ)
  have hcasimir_val :
      (1 / 2 : ℝ) *
          ((dL 0 * L t 0 + L t 0 * dL 0) +
            (dL 1 * L t 1 + L t 1 * dL 1) +
            (dL 2 * L t 2 + L t 2 * dL 2)) = 0 :=
    cross3_perp_left_scalar (L t) (I_inv *ᵥ L t)
  have hcasimir : HasDerivAt (fun s => (1 / 2 : ℝ) * dot3 (L s) (L s)) 0 t := by
    rw [hcasimir_val] at hcasimir_raw
    exact hcasimir_raw
  have henergy_fun :
      (fun s => (1 / 2 : ℝ) * dot3 (L s) (I_inv *ᵥ L s)) =
        (fun s => (1 / 2 : ℝ) *
          ∑ i : Fin 3, ∑ j : Fin 3, L s i * I_inv i j * L s j) := by
    ext s
    congr 1
    simp only [dot3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_add, mul_assoc, add_assoc]
  have henergy_sum :
      HasDerivAt
        (fun s => (1 / 2 : ℝ) *
          ∑ i : Fin 3, ∑ j : Fin 3, L s i * I_inv i j * L s j)
        ((1 / 2 : ℝ) *
          ∑ i : Fin 3, ∑ j : Fin 3,
            (dL i * I_inv i j * L t j + L t i * I_inv i j * dL j)) t := by
    have hterm : ∀ i j : Fin 3,
        HasDerivAt (fun s => L s i * I_inv i j * L s j)
          (dL i * I_inv i j * L t j + L t i * I_inv i j * dL j) t := by
      intro i j
      have hleft : HasDerivAt (fun s => L s i * I_inv i j) (dL i * I_inv i j) t :=
        (hcomp i).mul_const (I_inv i j)
      exact hleft.mul (hcomp j)
    have hsum :
        HasDerivAt
          (fun s => ∑ i : Fin 3, ∑ j : Fin 3, L s i * I_inv i j * L s j)
          (∑ i : Fin 3, ∑ j : Fin 3, (dL i * I_inv i j * L t j + L t i * I_inv i j * dL j)) t :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
    exact hsum.const_mul (1 / 2 : ℝ)
  have henergy_val :
      (1 / 2 : ℝ) *
          ∑ i : Fin 3, ∑ j : Fin 3,
            (dL i * I_inv i j * L t j + L t i * I_inv i j * dL j) = 0 := by
    have hsymm_entry : ∀ i j : Fin 3, I_inv j i = I_inv i j := fun i j => by
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hSymm
      simpa [Matrix.transpose_apply] using this
    have hsplit :
        ∑ i : Fin 3, ∑ j : Fin 3,
            (dL i * I_inv i j * L t j + L t i * I_inv i j * dL j) =
          2 * ∑ i : Fin 3, dL i * (I_inv *ᵥ L t) i := by
      have h1 :
          ∑ i : Fin 3, ∑ j : Fin 3, dL i * I_inv i j * L t j =
            ∑ i : Fin 3, dL i * (I_inv *ᵥ L t) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      have h2 :
          ∑ i : Fin 3, ∑ j : Fin 3, L t i * I_inv i j * dL j =
            ∑ j : Fin 3, dL j * (I_inv *ᵥ L t) j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsymm_entry j i, mul_comm (L t i * I_inv j i) (dL j),
          mul_comm (L t i) (I_inv j i)]
      have htot :
          ∑ i : Fin 3, ∑ j : Fin 3,
              (dL i * I_inv i j * L t j + L t i * I_inv i j * dL j) =
            2 * ∑ i : Fin 3, dL i * (I_inv *ᵥ L t) i := by
        simp_rw [Finset.sum_add_distrib]
        rw [h1, h2, ← two_mul]
      exact htot
    rw [hsplit]
    have hperp : ∑ i : Fin 3, dL i * (I_inv *ᵥ L t) i = 0 :=
      cross3_perp_right_scalar (L t) (I_inv *ᵥ L t)
    rw [hperp, mul_zero, mul_zero]
  have henergy : HasDerivAt (fun s => (1 / 2 : ℝ) * dot3 (L s) (I_inv *ᵥ L s)) 0 t := by
    rw [henergy_fun]
    rw [henergy_val] at henergy_sum
    exact henergy_sum
  have hkks : cross3 (L t) (I_inv *ᵥ L t) = kksForm (L t) *ᵥ (I_inv *ᵥ L t) := by
    change cross3 (L t) (I_inv *ᵥ L t) = so3Hat (L t) *ᵥ (I_inv *ᵥ L t)
    exact (so3_hat_mulVec_eq_cross3 (L t) (I_inv *ᵥ L t)).symm
  exact ⟨hcasimir, henergy, hkks⟩

/-! ## Section 7: Unified Fibered Spacetime–Nuclear Collective Capstone (R1–R5) -/

/-- **Unified Fibered Spacetime–Nuclear Collective Capstone (R1–R5)**:
composes the 4D base spacetime worldline (`BaseSpacetimeWorldline`), the microscopic
$\mathrm{SO}(2N)/\mathrm{U}(N)$ & $\mathrm{SO}(N,N)/\mathrm{GL}(N,\mathbb{R})$ manifolds,
all six nuclear collective regimes (`3,4,7,8,8,8` vs `3,4,6,7,7,7`), Maurer–Cartan soldering,
Bohr–Mottelson metric & Legendre duality, Euler–Arnold Casimir/energy conservation, and
the Erlangen stabilizer–constant epistemic separation (`nl3TmrConstants ≠ altPositiveConstants`)
into one kernel-checked bridge theorem. -/
theorem fibered_spacetime_nuclear_collective_capstone
    (w : BaseSpacetimeWorldline) (t : ℝ)
    (n : ℕ) (B beta gamma : ℝ)
    (I_mat I_inv : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ)
    (hSymm : I_invᵀ = I_inv) (hInv : I_inv * I_mat = 1)
    (L : ℝ → (Fin 3 → ℝ)) (hL : HasDerivAt L (cross3 (L t) (I_inv *ᵥ L t)) t)
    (d : StabilizerSelectionDatum) (c₁ c₂ : RMFScalarConstants) :
    -- (R2) Base 4D spacetime Plücker–Klein chart + Pauli soldering + massive bitwistor orbit
    ((kleinQ (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder
        (realFourVectorToComplex (w.x t)))) = 0) ∧
      0 < (InfoGeometry.Quantum.PauliSoldering.solder
        (realFourVectorToComplex (w.dxdt t))).det.re ∧
      0 < (Complex.I • (coadjointMoment2 w.z1 w.z2).toBlocks₂₁).det.re) ∧
    -- (R3) Microscopic HFB SO(2N)/U(N) & Krein–Nambu SO(N,N)/GL(N,ℝ) dimensions + 6 regimes
    ((n * (2 * n - 1) - n ^ 2 = n * (n - 1) ∧
        2 * so2nUnComplexDim n = so2nUnRealDim n) ∧
      (collectiveCosetOfRegime .triaxialStatic).totalGoldstoneDimTwoFlavor = 8 ∧
      (collectiveCosetOfRegime .triaxialStatic).totalGoldstoneDimOneFlavor = 7) ∧
    -- (R4) Maurer–Cartan soldering, Bohr–Mottelson symmetries, Legendre duality & Euler–Arnold
    ((∀ u v : Fin 3 → ℝ, so3Hat u *ᵥ v = cross3 u v) ∧
      bohrPrincipalInertia B beta 0 0 = 0 ∧
      ∑ k : Fin 3, bohrPrincipalInertia B beta gamma k =
        6 * B * beta ^ 2 ∧
      (1 / 2 : ℝ) * dot3 ω (I_mat *ᵥ ω) =
        (1 / 2 : ℝ) * dot3 (I_mat *ᵥ ω) (I_inv *ᵥ (I_mat *ᵥ ω)) ∧
      HasDerivAt (fun s => (1 / 2 : ℝ) * dot3 (L s) (L s)) 0 t ∧
      HasDerivAt (fun s => (1 / 2 : ℝ) * dot3 (L s) (I_inv *ᵥ L s)) 0 t) ∧
    -- (R1, R5) Epistemic boundary: Erlangen grand selection + stabilizer vs NL3+TMR constants
    ((∀ f : MassiveMesonNucleonField,
        effectiveSpin (massiveFieldCasimirCoeff f) = massiveFieldSpin f) ∧
      (∀ k : SplitG2OrbitKind, splitG2StabilizerDim k + splitG2OrbitCodim k = 14) ∧
      extractStabilizerStructure (buildMeanFieldSystem d c₁) =
        extractStabilizerStructure (buildMeanFieldSystem d c₂) ∧
      nl3TmrConstants ≠ altPositiveConstants ∧
      ¬ waleckaRMFBoundarySpec.claimsG2DerivationOfNL3Couplings ∧
      ¬ waleckaRMFBoundarySpec.identifiesMassiveMesonsWithG2Gauge ∧
      ∀ r : NuclearRegimeId,
        let dr := canonicalSelectionDatum r
        (buildMeanFieldSystem dr nl3TmrConstants).potential ≠
          (buildMeanFieldSystem dr altPositiveConstants).potential ∧
        extractStabilizerStructure (buildMeanFieldSystem dr nl3TmrConstants) =
          extractStabilizerStructure (buildMeanFieldSystem dr altPositiveConstants)) := by
  have hbase := base_spacetime_plucker_pauli_massive_orbit w t
  have hdim := so2n_un_dim_identity n
  have hbohr := bohr_mottelson_axial_vanishing_and_s3_symm B beta gamma
  have hleg := rotational_kinetic_energy_legendre_dual I_mat I_inv ω hSymm hInv
  have hea := euler_arnold_casimir_and_energy_conserved I_inv hSymm L t hL
  rcases erlangen_stabilizer_selection_grand_theorem.{0} 1 0 0 0 1 0 0 0 one_ne_zero
    0 0 0 0 (Submodule.zero_mem _) (Submodule.zero_mem _)
    0 0 0 0 0 0 0 1 1 0 (by simp) (by simp) (by simp) (by simp) (by norm_num) d c₁ c₂ with
    ⟨⟨_, hspin⟩, _, _, ⟨_, hg2⟩, _, _, _⟩
  have hsep := stabilizer_fixes_structure_for_any_scalar_constants d c₁ c₂
  have hind := scalar_constants_independent_of_stabilizer
  refine ⟨⟨hbase.1.1, hbase.2.2.1, hbase.2.2.2.2.2.2.1⟩,
    ⟨hdim, rfl, rfl⟩,
    ⟨so3_hat_mulVec_eq_cross3, hbohr.1.1, hbohr.2.2.2.2, hleg.1, hea.1, hea.2.1⟩,
    ⟨hspin, hg2, hsep.1, hind.1, hind.2.1, hind.2.2.1, fun r =>
      ⟨(hind.2.2.2 r).1, (hind.2.2.2 r).2.2⟩⟩⟩

end InfoGeometry.Synthesis.FiberedSpacetimeNuclearCollectiveBridge

end
