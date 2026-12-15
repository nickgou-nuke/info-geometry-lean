/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.VonNeumannBicommutant
import InfoGeometry.Analysis.TomitaGraphPolarDecomposition
import InfoGeometry.Analysis.CStarModularRefinementGroup
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

/-!
# Rieffel–van Daele Two-Projection Backbone & Tomita–Takesaki Modular Bridge

Synthesizes `VonNeumannBicommutant`, `TomitaGraphPolarDecomposition`, and
`CStarModularRefinementGroup` along the bounded Rieffel–van Daele (1977) architecture:

1. **Rieffel–van Daele Two Real-Subspace Projection Backbone (`InnerProductSpace.complexToReal`):**
   For any closed real subspace `K ≤ H` and its `i`-rotation `iK = I • K`, defines their real
   orthogonal projections `P_K` and `P_{iK}`, proves `P_{iK} ∘ I = I ∘ P_K` and `P_K ∘ I = I ∘ P_{iK}`,
   deduces `ℂ`-linearity of `P_K + P_{iK}` and `ℂ`-antilinearity of `P_K - P_{iK}`, and proves the
   exact Rieffel–van Daele two-projection operator identities:
   - `(P_K + P_{iK} - 1)` and `(P_K - P_{iK})` anticommute with square sum `1`,
   - `R_{vd} = ½(P_K + P_{iK})` and `B_{vd} = ½(P_K - P_{iK})` satisfy `B_{vd}^2 = R_{vd}(1 - R_{vd})`
     and `B_{vd} R_{vd} = (1 - R_{vd}) B_{vd}`.
   For any `M : VonNeumannAlgebra H` and vector `Ω : H`, proves the foundational real orthogonality
   law `closedSAOrbit M.commutant Ω ≤ ((closedSAOrbit M Ω).map (mulI.toLinearMap))ᗮ`.

2. **Exact Bridge from Graph Resolvent `R = (1 + Δ)⁻¹` to Unitary Modular Flow `Uₜ(Δ) = Δ^{-it}`:**
   For any involutive closed densely defined antilinear operator `S` whose bounded resolvent
   `R = S.modularResolvent` satisfies the spectral gap `spectrum ℝ R ⊆ Set.Ioo 0 1`:
   - Constructs `modularDelta S := cfc (fun r : ℝ => (1 - r) / r) R`, proves `IsStrictlyPositive`,
     and verifies `R * (1 + modularDelta S) = 1`.
   - Constructs the continuous real `⋆`-algebra homomorphism
     `modularConjHom S hInv : (H →L[ℂ] H) →⋆ₐ[ℝ] (H →L[ℂ] H)` (`X ↦ J X J`), proving
     `modularConjHom (I • X) = -(I • modularConjHom X)`, `modularConjHom R = 1 - R`, and
     `modularConjHom (modularDelta S) * modularDelta S = 1` (`J Δ J = Δ⁻¹`).
   - Decomposes `CStarModularRefinement.boundedModularUnitary (modularDelta S) t` into real
     `cos`/`sin` CFC terms in `R` and proves `J Δ^{-it} J = Δ^{-it}`
     (`modularConjugation_comm_boundedModularUnitary`).
-/

namespace InfoGeometry.Analysis.RieffelVanDaeleModular

open scoped Topology InnerProductSpace ComplexOrder CStarAlgebra
open InfoGeometry.Analysis.TomitaGraphPolar
open InfoGeometry.Analysis.CStarModularRefinement
open InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit
open InfoGeometry.Analysis.DivisibilityExpLogCFCColimitBridge

universe u

/-! ### 1. Rieffel–van Daele Two Real-Subspace Projections -/

section RealSubspaceProjections

section BasicRealOps

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable local instance complexBaseRealInner : InnerProductSpace ℝ H :=
  InnerProductSpace.complexToReal

/-- Multiplication by `i` as a continuous `ℝ`-linear operator on `H`. -/
noncomputable def mulI (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →L[ℝ] H where
  toLinearMap :=
    { toFun := fun x => Complex.I • x
      map_add' := fun x y => smul_add Complex.I x y
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        rw [smul_comm] }
  cont := continuous_const.smul continuous_id

@[simp]
theorem mulI_apply (x : H) : mulI H x = Complex.I • x :=
  rfl

theorem mulI_comp_mulI : (mulI H).comp (mulI H) = -1 := by
  ext x
  simp [smul_smul, Complex.I_mul_I]

theorem inner_mulI_mulI (x y : H) : ⟪mulI H x, mulI H y⟫_ℝ = ⟪x, y⟫_ℝ := by
  change RCLike.re ⟪Complex.I • x, Complex.I • y⟫_ℂ = RCLike.re ⟪x, y⟫_ℂ
  simp [inner_smul_left, inner_smul_right]

/-- The `i`-rotated real submodule `i K := mulI '' K`. -/
noncomputable def mulISubmodule (K : Submodule ℝ H) : Submodule ℝ H :=
  K.map (mulI H).toLinearMap

theorem mem_mulISubmodule_iff (K : Submodule ℝ H) (y : H) :
    y ∈ mulISubmodule K ↔ -(Complex.I • y) ∈ K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    change -(Complex.I • (Complex.I • x)) ∈ K
    simpa [smul_smul, Complex.I_mul_I] using hx
  · intro hy
    refine ⟨-(Complex.I • y), hy, ?_⟩
    change Complex.I • (-(Complex.I • y)) = y
    simp [smul_neg, smul_smul, Complex.I_mul_I]

theorem isClosed_mulISubmodule (K : Submodule ℝ H) (hK : IsClosed (K : Set H)) :
    IsClosed (mulISubmodule K : Set H) := by
  have hPre : (mulISubmodule K : Set H) = (fun y : H => -(Complex.I • y)) ⁻¹' (K : Set H) := by
    ext y
    exact mem_mulISubmodule_iff K y
  rw [hPre]
  exact hK.preimage (continuous_const.smul continuous_id).neg

theorem isClosed_coe_complete {K : Submodule ℝ H} [CompleteSpace K] :
    IsClosed (K : Set H) :=
  IsComplete.isClosed (completeSpace_coe_iff_isComplete.mp inferInstance)

end BasicRealOps

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable local instance complexBaseRealInnerComplete : InnerProductSpace ℝ H :=
  InnerProductSpace.complexToReal

theorem adjoint_mulI : ContinuousLinearMap.adjoint (mulI H) = -mulI H := by
  ext x
  refine ext_inner_left ℝ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change RCLike.re ⟪Complex.I • y, x⟫_ℂ = RCLike.re ⟪y, -(Complex.I • x)⟫_ℂ
  simp [inner_smul_left, inner_smul_right]

omit [CompleteSpace H] in
/-- Orthogonality conjugation: `P_{iK} ∘ mulI = mulI ∘ P_K`. -/
theorem starProjection_mulISubmodule_comp_mulI (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] :
    (mulISubmodule K).starProjection.comp (mulI H) = (mulI H).comp K.starProjection := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨K.starProjection x, Submodule.starProjection_apply_mem K x, rfl⟩ fun w hw => ?_
  rcases hw with ⟨u, hu, rfl⟩
  have hSub : mulI H x - mulI H (K.starProjection x) = mulI H (x - K.starProjection x) :=
    (map_sub (mulI H) x (K.starProjection x)).symm
  change ⟪mulI H x - mulI H (K.starProjection x), mulI H u⟫_ℝ = 0
  rw [hSub, inner_mulI_mulI]
  exact Submodule.starProjection_inner_eq_zero x u hu

/-- Orthogonality conjugation: `P_K ∘ mulI = mulI ∘ P_{iK}`. -/
theorem starProjection_comp_mulI_eq_mulI_comp_mulISubmodule (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] :
    K.starProjection.comp (mulI H) = (mulI H).comp (mulISubmodule K).starProjection := by
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun u hu => ?_
  · have hMem : (mulISubmodule K).starProjection x ∈ mulISubmodule K :=
      Submodule.starProjection_apply_mem _ x
    have hNeg := (mem_mulISubmodule_iff K _).mp hMem
    simpa [mulI_apply] using K.neg_mem hNeg
  · have hSub : mulI H x - mulI H ((mulISubmodule K).starProjection x) =
        mulI H (x - (mulISubmodule K).starProjection x) :=
      (map_sub (mulI H) x ((mulISubmodule K).starProjection x)).symm
    rw [hSub]
    have hOrth := Submodule.starProjection_inner_eq_zero (K := mulISubmodule K) x (mulI H u)
      ⟨u, hu, rfl⟩
    have hEq : ⟪mulI H (x - (mulISubmodule K).starProjection x), u⟫_ℝ =
        -⟪x - (mulISubmodule K).starProjection x, mulI H u⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_right (mulI H), adjoint_mulI]
      simp [inner_neg_right]
    change ⟪mulI H (x - (mulISubmodule K).starProjection x), u⟫_ℝ = 0
    rw [hEq, hOrth, neg_zero]

/-- `P_K + P_{iK}` commutes with `mulI` (`ℂ`-linear). -/
theorem sum_starProjection_comm_mulI (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] :
    (K.starProjection + (mulISubmodule K).starProjection).comp (mulI H) =
      (mulI H).comp (K.starProjection + (mulISubmodule K).starProjection) := by
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    starProjection_comp_mulI_eq_mulI_comp_mulISubmodule K,
    starProjection_mulISubmodule_comp_mulI K, add_comm]

/-- `P_K - P_{iK}` anticommutes with `mulI` (`ℂ`-antilinear). -/
theorem sub_starProjection_anticomm_mulI (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] :
    (K.starProjection - (mulISubmodule K).starProjection).comp (mulI H) =
      -((mulI H).comp (K.starProjection - (mulISubmodule K).starProjection)) := by
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    starProjection_comp_mulI_eq_mulI_comp_mulISubmodule K,
    starProjection_mulISubmodule_comp_mulI K]
  abel

section TwoIdempotentAlgebra

variable {R : Type*} [Ring R]

/-- Abstract two-idempotent anticommutation identity:
`(p + q - 1)` and `(p - q)` anticommute for any two idempotents `p, q`. -/
theorem two_idem_anticomm {p q : R} (hp : p * p = p) (hq : q * q = q) :
    (p + q - 1) * (p - q) + (p - q) * (p + q - 1) = 0 := by
  calc
    (p + q - 1) * (p - q) + (p - q) * (p + q - 1)
        = 2 * (p * p - q * q) - 2 * (p - q) := by noncomm_ring
    _ = 2 * (p - q) - 2 * (p - q) := by rw [hp, hq]
    _ = 0 := sub_self _

/-- Abstract two-idempotent Pythagorean identity:
`(p + q - 1)^2 + (p - q)^2 = 1` for any two idempotents `p, q`. -/
theorem two_idem_sq_sum {p q : R} (hp : p * p = p) (hq : q * q = q) :
    (p + q - 1) * (p + q - 1) + (p - q) * (p - q) = 1 := by
  calc
    (p + q - 1) * (p + q - 1) + (p - q) * (p - q)
        = 2 * (p * p + q * q) - 2 * (p + q) + 1 := by noncomm_ring
    _ = 2 * (p + q) - 2 * (p + q) + 1 := by rw [hp, hq]
    _ = 1 := by noncomm_ring

end TwoIdempotentAlgebra

omit [CompleteSpace H] in
/-- Rieffel–van Daele anticommutation relation on `P_K` and `P_{iK}`:
`(P_K + P_{iK} - 1)(P_K - P_{iK}) + (P_K - P_{iK})(P_K + P_{iK} - 1) = 0`. -/
theorem rvd_projections_anticomm (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] :
    let P := K.starProjection
    let Q := (mulISubmodule K).starProjection
    (P + Q - 1) * (P - Q) + (P - Q) * (P + Q - 1) = 0 :=
  two_idem_anticomm
    (K.isIdempotentElem_starProjection.eq)
    ((mulISubmodule K).isIdempotentElem_starProjection.eq)

omit [CompleteSpace H] in
/-- Rieffel–van Daele Pythagorean identity on `P_K` and `P_{iK}`:
`(P_K + P_{iK} - 1)^2 + (P_K - P_{iK})^2 = 1`. -/
theorem rvd_projections_sq_sum (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] :
    let P := K.starProjection
    let Q := (mulISubmodule K).starProjection
    (P + Q - 1) * (P + Q - 1) + (P - Q) * (P - Q) = 1 :=
  two_idem_sq_sum
    (K.isIdempotentElem_starProjection.eq)
    ((mulISubmodule K).isIdempotentElem_starProjection.eq)

/-- Rieffel–van Daele bounded resolvent `R_{vd} := ½ (P_K + P_{iK})`. -/
noncomputable def rvdResolvent (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] : H →L[ℝ] H :=
  (2⁻¹ : ℝ) • (K.starProjection + (mulISubmodule K).starProjection)

/-- Rieffel–van Daele bounded antilinear factor `B_{vd} := ½ (P_K - P_{iK})`. -/
noncomputable def rvdAnti (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] : H →L[ℝ] H :=
  (2⁻¹ : ℝ) • (K.starProjection - (mulISubmodule K).starProjection)

omit [CompleteSpace H] in
/-- `B_{vd}^2 = R_{vd} (1 - R_{vd})`. -/
theorem rvdAnti_sq (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] :
    rvdAnti K * rvdAnti K = rvdResolvent K * (1 - rvdResolvent K) := by
  let P := K.starProjection
  let Q := (mulISubmodule K).starProjection
  have hSq : (P + Q - 1) * (P + Q - 1) + (P - Q) * (P - Q) = 1 :=
    rvd_projections_sq_sum K
  have hPQ : (P - Q) * (P - Q) = 2 * (P + Q) - (P + Q) * (P + Q) := by
    have h1 : (P - Q) * (P - Q) = 1 - (P + Q - 1) * (P + Q - 1) := eq_sub_of_add_eq' hSq
    rw [h1]
    noncomm_ring
  unfold rvdAnti rvdResolvent
  change ((2⁻¹ : ℝ) • (P - Q)) * ((2⁻¹ : ℝ) • (P - Q)) =
    ((2⁻¹ : ℝ) • (P + Q)) * (1 - (2⁻¹ : ℝ) • (P + Q))
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hPQ,
    smul_sub, show (2 : H →L[ℝ] H) * (P + Q) = (2 : ℝ) • (P + Q) from by rw [two_smul, two_mul],
    smul_smul,
    Algebra.smul_mul_assoc, mul_sub, mul_one, Algebra.mul_smul_comm, smul_sub, smul_smul]
  norm_num

omit [CompleteSpace H] in
/-- `B_{vd} R_{vd} = (1 - R_{vd}) B_{vd}`. -/
theorem rvdAnti_mul_rvdResolvent (K : Submodule ℝ H) [CompleteSpace K]
    [CompleteSpace (mulISubmodule K)] :
    rvdAnti K * rvdResolvent K = (1 - rvdResolvent K) * rvdAnti K := by
  let P := K.starProjection
  let Q := (mulISubmodule K).starProjection
  have hAnti := rvd_projections_anticomm K
  have h1 : (P - Q) * (P + Q - 1) = -((P + Q - 1) * (P - Q)) := eq_neg_of_add_eq_zero_right hAnti
  have hMul : (P - Q) * (P + Q) = 2 * (P - Q) - (P + Q) * (P - Q) := by
    calc
      (P - Q) * (P + Q) = (P - Q) * (P + Q - 1) + (P - Q) := by noncomm_ring
      _ = -((P + Q - 1) * (P - Q)) + (P - Q) := by rw [h1]
      _ = 2 * (P - Q) - (P + Q) * (P - Q) := by noncomm_ring
  unfold rvdAnti rvdResolvent
  change ((2⁻¹ : ℝ) • (P - Q)) * ((2⁻¹ : ℝ) • (P + Q)) =
    (1 - (2⁻¹ : ℝ) • (P + Q)) * ((2⁻¹ : ℝ) • (P - Q))
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hMul,
    sub_mul, one_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, smul_sub,
    show (2 : H →L[ℝ] H) * (P - Q) = (2 : ℝ) • (P - Q) from by rw [two_smul, two_mul],
    smul_smul]
  norm_num

/-- Real subspace generated by self-adjoint operators in `M : VonNeumannAlgebra H` acting on `Ω`. -/
noncomputable def saOrbit (M : VonNeumannAlgebra H) (Ω : H) : Submodule ℝ H where
  carrier := {y : H | ∃ a ∈ M, IsSelfAdjoint a ∧ a Ω = y}
  add_mem' := by
    rintro _ _ ⟨a, haM, haSA, rfl⟩ ⟨b, hbM, hbSA, rfl⟩
    exact ⟨a + b, M.add_mem haM hbM, haSA.add hbSA, rfl⟩
  zero_mem' := ⟨0, M.zero_mem, IsSelfAdjoint.zero _, rfl⟩
  smul_mem' := by
    rintro r _ ⟨a, haM, haSA, rfl⟩
    refine ⟨(r : ℂ) • a, M.smul_mem haM (r : ℂ), ?_, rfl⟩
    have hrSA : IsSelfAdjoint (r : ℂ) := by simp [IsSelfAdjoint]
    exact hrSA.smul haSA

/-- Closed real subspace `K_M := closure (M_sa Ω)`. -/
noncomputable def closedSAOrbit (M : VonNeumannAlgebra H) (Ω : H) : Submodule ℝ H :=
  (saOrbit M Ω).topologicalClosure

/-- For `a ∈ M_sa` and `b ∈ (M')_sa`, `⟪i a Ω, b Ω⟫_ℝ = 0`. -/
theorem inner_mulI_sa_commutant_eq_zero (M : VonNeumannAlgebra H) (Ω : H)
    {a b : H →L[ℂ] H} (haM : a ∈ M) (haSA : IsSelfAdjoint a)
    (hbC : b ∈ M.commutant) (hbSA : IsSelfAdjoint b) :
    ⟪mulI H (a Ω), b Ω⟫_ℝ = 0 := by
  have hComm : a * b = b * a := VonNeumannAlgebra.mem_commutant_iff.mp hbC a haM
  have hAdjA : ContinuousLinearMap.adjoint a = a := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact haSA.star_eq
  have hAdjB : ContinuousLinearMap.adjoint b = b := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hbSA.star_eq
  have hReal : star ⟪a Ω, b Ω⟫_ℂ = ⟪a Ω, b Ω⟫_ℂ := by
    calc
      star ⟪a Ω, b Ω⟫_ℂ = ⟪b Ω, a Ω⟫_ℂ := inner_conj_symm _ _
      _ = ⟪Ω, (ContinuousLinearMap.adjoint b) (a Ω)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right b Ω (a Ω)).symm
      _ = ⟪Ω, (b * a) Ω⟫_ℂ := by rw [hAdjB]; rfl
      _ = ⟪Ω, (a * b) Ω⟫_ℂ := by rw [← hComm]
      _ = ⟪Ω, (ContinuousLinearMap.adjoint a) (b Ω)⟫_ℂ := by rw [hAdjA]; rfl
      _ = ⟪a Ω, b Ω⟫_ℂ := ContinuousLinearMap.adjoint_inner_right a Ω (b Ω)
  have hIm : (⟪a Ω, b Ω⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hReal
  change RCLike.re ⟪Complex.I • (a Ω), b Ω⟫_ℂ = 0
  rw [inner_smul_left, Complex.conj_I, neg_mul]
  simp [hIm]

/-- **Foundational Rieffel–van Daele Orthogonality Theorem:**
For any von Neumann algebra `M` and vector `Ω`, `K_{M'} ≤ (i K_M)ᗮ` in `(H, ⟪·,·⟫_ℝ)`. -/
theorem closedSAOrbit_commutant_le_ortho_mulI (M : VonNeumannAlgebra H) (Ω : H) :
    closedSAOrbit M.commutant Ω ≤ (mulISubmodule (closedSAOrbit M Ω))ᗮ := by
  intro y hy u hu
  rcases hu with ⟨v, hv, rfl⟩
  have hK : ∀ w ∈ closedSAOrbit M Ω, ∀ z ∈ closedSAOrbit M.commutant Ω, ⟪mulI H w, z⟫_ℝ = 0 := by
    intro w hw z hz
    have hOrbitLeft :
        ∀ w' ∈ (saOrbit M Ω : Set H), ∀ {b : H →L[ℂ] H},
          b ∈ M.commutant → IsSelfAdjoint b → ⟪mulI H w', b Ω⟫_ℝ = 0 := by
      rintro _ ⟨a, haM, haSA, rfl⟩ b hbC hbSA
      exact inner_mulI_sa_commutant_eq_zero M Ω haM haSA hbC hbSA
    have hClosedLeft :
        ∀ {b : H →L[ℂ] H}, b ∈ M.commutant → IsSelfAdjoint b →
          ⟪mulI H w, b Ω⟫_ℝ = 0 := by
      intro b hbC hbSA
      refine closure_minimal (s := (saOrbit M Ω : Set H))
        (fun w' hw' => hOrbitLeft w' hw' hbC hbSA)
        (isClosed_eq ((continuous_id.inner continuous_const).comp (mulI H).continuous)
          continuous_const)
        hw
    refine closure_minimal (s := (saOrbit M.commutant Ω : Set H))
      (fun z' hz' => by
        rcases hz' with ⟨b, hbC, hbSA, rfl⟩
        exact hClosedLeft hbC hbSA)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      hz
  exact hK v hv y hy

/-- Dual Rieffel–van Daele orthogonality: `K_M ≤ (i K_{M'})ᗮ` in `(H, ⟪·,·⟫_ℝ)`. -/
theorem closedSAOrbit_le_ortho_mulI_commutant (M : VonNeumannAlgebra H) (Ω : H) :
    closedSAOrbit M Ω ≤ (mulISubmodule (closedSAOrbit M.commutant Ω))ᗮ := by
  simpa [VonNeumannAlgebra.commutant_commutant] using
    closedSAOrbit_commutant_le_ortho_mulI M.commutant Ω

end RealSubspaceProjections

/-! ### 2. Bridge from Graph Resolvent `R = (1 + Δ)⁻¹` to Unitary Modular Flow `Δ^{-it}` -/

section ModularDeltaBridge

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded modular operator `Δ := R⁻¹ - 1 = cfc (fun r : ℝ => (1 - r) / r) R`
when `spectrum ℝ R ⊆ Set.Ioo 0 1`. -/
noncomputable def modularDelta (S : ClosedDenselyDefinedAntilinearOp H) : H →L[ℂ] H :=
  cfc (fun r : ℝ => (1 - r) / r) S.modularResolvent

theorem modularDelta_isSelfAdjoint (S : ClosedDenselyDefinedAntilinearOp H) :
    IsSelfAdjoint (modularDelta S) :=
  cfc_predicate (fun r : ℝ => (1 - r) / r) S.modularResolvent

theorem continuousOn_one_sub_div (S : ClosedDenselyDefinedAntilinearOp H)
    (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1) :
    ContinuousOn (fun r : ℝ => (1 - r) / r) (spectrum ℝ S.modularResolvent) := by
  intro r hr
  have hrPos : r ≠ 0 := (hSpec hr).1.ne'
  exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id hrPos).continuousWithinAt

theorem modularDelta_isStrictlyPositive (S : ClosedDenselyDefinedAntilinearOp H)
    (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1) :
    IsStrictlyPositive (modularDelta S) := by
  have hSAR : IsSelfAdjoint S.modularResolvent := S.modularResolvent_isSelfAdjoint
  have hCont := continuousOn_one_sub_div S hSpec
  have hCInv : ContinuousOn (fun r : ℝ => r / (1 - r)) (spectrum ℝ S.modularResolvent) := by
    intro r hr
    exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr (hSpec hr).2.ne')).continuousWithinAt
  have hNonneg : 0 ≤ modularDelta S := by
    unfold modularDelta
    refine cfc_nonneg fun r hr => ?_
    rcases hSpec hr with ⟨hr0, hr1⟩
    exact div_nonneg (sub_nonneg.mpr hr1.le) hr0.le
  have hMul1 : modularDelta S * cfc (fun r : ℝ => r / (1 - r)) S.modularResolvent = 1 := by
    unfold modularDelta
    rw [← cfc_mul _ _ S.modularResolvent hCont hCInv]
    have h1 :
        cfc (fun r : ℝ => ((1 - r) / r) * (r / (1 - r))) S.modularResolvent =
          cfc (fun _ : ℝ => (1 : ℝ)) S.modularResolvent := by
      refine cfc_congr fun r hr => ?_
      rcases hSpec hr with ⟨hr0, hr1⟩
      field_simp [hr0.ne', (sub_pos.mpr hr1).ne']
    rw [h1, cfc_const_one ℝ S.modularResolvent hSAR]
  have hMul2 : cfc (fun r : ℝ => r / (1 - r)) S.modularResolvent * modularDelta S = 1 := by
    unfold modularDelta
    rw [← cfc_mul _ _ S.modularResolvent hCInv hCont]
    have h1 :
        cfc (fun r : ℝ => (r / (1 - r)) * ((1 - r) / r)) S.modularResolvent =
          cfc (fun _ : ℝ => (1 : ℝ)) S.modularResolvent := by
      refine cfc_congr fun r hr => ?_
      rcases hSpec hr with ⟨hr0, hr1⟩
      field_simp [hr0.ne', (sub_pos.mpr hr1).ne']
    rw [h1, cfc_const_one ℝ S.modularResolvent hSAR]
  refine ⟨hNonneg, ⟨⟨modularDelta S, cfc (fun r : ℝ => r / (1 - r)) S.modularResolvent, hMul1, hMul2⟩, rfl⟩⟩

/-- Exact resolvent identity `R * (1 + Δ) = 1`. -/
theorem modularResolvent_mul_one_add_modularDelta (S : ClosedDenselyDefinedAntilinearOp H)
    (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1) :
    S.modularResolvent * (1 + modularDelta S) = 1 := by
  have hSA : IsSelfAdjoint S.modularResolvent := S.modularResolvent_isSelfAdjoint
  have hCont := continuousOn_one_sub_div S hSpec
  have h1 : (1 : H →L[ℂ] H) + modularDelta S = cfc (fun r : ℝ => 1 / r) S.modularResolvent := by
    unfold modularDelta
    rw [← cfc_const_one ℝ S.modularResolvent,
      ← cfc_add (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => (1 - r) / r) (a := S.modularResolvent)
        continuousOn_const hCont]
    refine cfc_congr fun r hr => ?_
    have hr0 : r ≠ 0 := (hSpec hr).1.ne'
    field_simp [hr0]
    ring
  rw [h1]
  have hCInv : ContinuousOn (fun r : ℝ => 1 / r) (spectrum ℝ S.modularResolvent) := by
    intro r hr
    exact (continuousAt_const.div continuousAt_id (hSpec hr).1.ne').continuousWithinAt
  have hIdR : cfc (fun r : ℝ => r) S.modularResolvent = S.modularResolvent :=
    cfc_id' ℝ S.modularResolvent
  have hEq :
      S.modularResolvent * cfc (fun r : ℝ => 1 / r) S.modularResolvent =
        cfc (fun r : ℝ => r * (1 / r)) S.modularResolvent := by
    nth_rw 1 [← hIdR]
    exact (cfc_mul (fun r : ℝ => r) (fun r : ℝ => 1 / r) S.modularResolvent
      continuous_id.continuousOn hCInv).symm
  rw [hEq]
  have hOne :
      cfc (fun r : ℝ => r * (1 / r)) S.modularResolvent = cfc (fun _ : ℝ => (1 : ℝ)) S.modularResolvent := by
    refine cfc_congr fun r hr => ?_
    exact mul_one_div_cancel (hSpec hr).1.ne'
  rw [hOne, cfc_const_one ℝ S.modularResolvent]

private noncomputable def modularConjOp (S : ClosedDenselyDefinedAntilinearOp H)
    (X : H →L[ℂ] H) : H →L[ℂ] H where
  toLinearMap :=
    { toFun := fun x => S.modularConjugation (X (S.modularConjugation x))
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        rw [map_smulₛₗ S.modularConjugation c x, map_smul X,
          map_smulₛₗ S.modularConjugation ((starRingEnd ℂ) c)]
        simp }
  cont := S.modularConjugation.continuous.comp (X.continuous.comp S.modularConjugation.continuous)

/-- Conjugation by the modular involution `J` as an `ℝ`-linear `⋆`-algebra homomorphism
`Φ_J(X) := J X J` on `H →L[ℂ] H`. -/
noncomputable def modularConjHom (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) :
    (H →L[ℂ] H) →⋆ₐ[ℝ] (H →L[ℂ] H) where
  toFun := modularConjOp S
  map_one' := by
    ext x
    exact S.modularConjugation_involutive hInv x
  map_mul' X Y := by
    ext x
    change S.modularConjugation (X (Y (S.modularConjugation x))) =
      S.modularConjugation (X (S.modularConjugation (S.modularConjugation (Y (S.modularConjugation x)))))
    rw [S.modularConjugation_involutive hInv]
  map_zero' := by
    ext x
    simp [modularConjOp]
  map_add' X Y := by
    ext x
    simp [modularConjOp, map_add]
  commutes' r := by
    ext x
    change S.modularConjugation ((r : ℂ) • S.modularConjugation x) = (r : ℂ) • x
    rw [map_smulₛₗ S.modularConjugation (r : ℂ), Complex.conj_ofReal,
      S.modularConjugation_involutive hInv]
  map_star' X := by
    ext x
    refine ext_inner_left ℂ fun y => ?_
    change ⟪y, S.modularConjugation ((star X) (S.modularConjugation x))⟫_ℂ =
      ⟪y, (star (modularConjOp S X)) x⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint (modularConjOp S X),
      ContinuousLinearMap.adjoint_inner_right]
    have h1 :
        ⟪y, S.modularConjugation ((star X) (S.modularConjugation x))⟫_ℂ =
          ⟪(star X) (S.modularConjugation x), S.modularConjugation y⟫_ℂ := by
      nth_rw 1 [← S.modularConjugation_involutive hInv y]
      exact S.modularConjugation_antiunitary_all hInv (S.modularConjugation y)
        ((star X) (S.modularConjugation x))
    rw [h1, ContinuousLinearMap.star_eq_adjoint X, ContinuousLinearMap.adjoint_inner_left]
    change ⟪S.modularConjugation x, X (S.modularConjugation y)⟫_ℂ =
      ⟪S.modularConjugation (X (S.modularConjugation y)), x⟫_ℂ
    nth_rw 2 [← S.modularConjugation_involutive hInv x]
    exact (S.modularConjugation_antiunitary_all hInv (X (S.modularConjugation y))
      (S.modularConjugation x)).symm

@[simp]
theorem modularConjHom_apply (S : ClosedDenselyDefinedAntilinearOp H) (hInv : S.IsInvolutive)
    (X : H →L[ℂ] H) (x : H) :
    modularConjHom S hInv X x = S.modularConjugation (X (S.modularConjugation x)) :=
  rfl

theorem continuous_modularConjHom (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) :
    Continuous (modularConjHom S hInv) := by
  have hBound : ∀ X : H →L[ℂ] H, ‖modularConjHom S hInv X‖ ≤ ‖X‖ := by
    intro X
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun x => ?_
    have hNormJ : ∀ z : H, ‖S.modularConjugation z‖ = ‖z‖ := by
      intro z
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← inner_self_eq_norm_sq (𝕜 := ℂ), S.modularConjugation_antiunitary_all hInv z z]
    calc
      ‖S.modularConjugation (X (S.modularConjugation x))‖
          = ‖X (S.modularConjugation x)‖ := hNormJ _
      _ ≤ ‖X‖ * ‖S.modularConjugation x‖ := X.le_opNorm _
      _ = ‖X‖ * ‖x‖ := by rw [hNormJ x]
  exact AddMonoidHomClass.continuous_of_bound (modularConjHom S hInv) 1
    fun X => by simpa using hBound X

theorem modularConjHom_smul_I (S : ClosedDenselyDefinedAntilinearOp H) (hInv : S.IsInvolutive)
    (X : H →L[ℂ] H) :
    modularConjHom S hInv (Complex.I • X) = -(Complex.I • modularConjHom S hInv X) := by
  ext x
  change S.modularConjugation (Complex.I • X (S.modularConjugation x)) =
    -(Complex.I • S.modularConjugation (X (S.modularConjugation x)))
  rw [map_smulₛₗ S.modularConjugation Complex.I, Complex.conj_I, neg_smul]

theorem modularConjHom_resolvent (S : ClosedDenselyDefinedAntilinearOp H) (hInv : S.IsInvolutive) :
    modularConjHom S hInv S.modularResolvent = 1 - S.modularResolvent := by
  ext x
  change S.modularConjugation (S.modularResolvent (S.modularConjugation x)) =
    (1 - S.modularResolvent) x
  rw [S.modularConjugation_modularResolvent hInv, sub_apply, one_apply_eq_self, sub_apply,
    one_apply_eq_self, S.modularConjugation_involutive hInv]

private theorem isSelfAdjoint_modularConjHom (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) {X : H →L[ℂ] H} (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (modularConjHom S hInv X) := by
  rw [IsSelfAdjoint, ← map_star, hX.star_eq]

/-- **Exact Tomita–Takesaki Modular Operator Inversion Law:** `J Δ J · Δ = 1`. -/
theorem modularConjHom_modularDelta_mul (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1) :
    modularConjHom S hInv (modularDelta S) * modularDelta S = 1 := by
  have hSA : IsSelfAdjoint S.modularResolvent := S.modularResolvent_isSelfAdjoint
  have hCont := continuousOn_one_sub_div S hSpec
  have hPhiCont := continuous_modularConjHom S hInv
  have hMap :
      modularConjHom S hInv (modularDelta S) =
        cfc (fun r : ℝ => (1 - r) / r) (modularConjHom S hInv S.modularResolvent) := by
    unfold modularDelta
    exact (modularConjHom S hInv).map_cfc (fun r : ℝ => (1 - r) / r) S.modularResolvent
      hCont hPhiCont hSA (isSelfAdjoint_modularConjHom S hInv hSA)
  rw [hMap, modularConjHom_resolvent S hInv]
  have hOneSub :
      cfc (fun r : ℝ => (1 - r) / r) (1 - S.modularResolvent) =
        cfc (fun r : ℝ => r / (1 - r)) S.modularResolvent := by
    have hId : 1 - S.modularResolvent = cfc (fun r : ℝ => 1 - r) S.modularResolvent := by
      rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) S.modularResolvent
          continuousOn_const continuous_id.continuousOn,
        cfc_const_one ℝ S.modularResolvent, cfc_id' ℝ S.modularResolvent]
    rw [hId]
    have hC1 : ContinuousOn (fun r : ℝ => (1 - r) / r) ((fun r : ℝ => 1 - r) '' spectrum ℝ S.modularResolvent) := by
      rintro u ⟨r, hr, rfl⟩
      exact (continuousAt_const.sub continuousAt_id |>.div continuousAt_id (sub_ne_zero.mpr (hSpec hr).2.ne')).continuousWithinAt
    rw [← cfc_comp' (fun r : ℝ => (1 - r) / r) (fun r : ℝ => 1 - r) S.modularResolvent hC1]
    refine cfc_congr fun r _ => ?_
    simp [sub_sub_cancel]
  rw [hOneSub]
  unfold modularDelta
  have hCInv : ContinuousOn (fun r : ℝ => r / (1 - r)) (spectrum ℝ S.modularResolvent) := by
    intro r hr
    exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr (hSpec hr).2.ne')).continuousWithinAt
  rw [← cfc_mul _ _ S.modularResolvent hCInv hCont]
  have hOne :
      cfc (fun r : ℝ => (r / (1 - r)) * ((1 - r) / r)) S.modularResolvent =
        cfc (fun _ : ℝ => (1 : ℝ)) S.modularResolvent := by
    refine cfc_congr fun r hr => ?_
    rcases hSpec hr with ⟨hr0, hr1⟩
    field_simp [hr0.ne', (sub_pos.mpr hr1).ne']
  rw [hOne, cfc_const_one ℝ S.modularResolvent]

/-- **Real-CFC Trigonometric Decomposition of `Uₜ(Δ) = Δ^{-it}` in terms of `R = (1 + Δ)⁻¹`.** -/
theorem boundedModularUnitary_modularDelta_eq_real_cfc (S : ClosedDenselyDefinedAntilinearOp H)
    (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1) (t : ℝ) :
    boundedModularUnitary (modularDelta S) t =
      cfc (fun r : ℝ => Real.cos (t * Real.log ((1 - r) / r))) S.modularResolvent -
        Complex.I • cfc (fun r : ℝ => Real.sin (t * Real.log ((1 - r) / r))) S.modularResolvent := by
  have hSA : IsSelfAdjoint (modularDelta S) := modularDelta_isSelfAdjoint S
  have hNorm : IsStarNormal (modularDelta S) := hSA.isStarNormal
  have hSAR : IsSelfAdjoint S.modularResolvent := S.modularResolvent_isSelfAdjoint
  have hStrict : IsStrictlyPositive (modularDelta S) := modularDelta_isStrictlyPositive S hSpec
  have hSpecImg : spectrum ℂ (modularDelta S) = algebraMap ℝ ℂ '' spectrum ℝ (modularDelta S) :=
    hSA.spectrumRestricts.algebraMap_image.symm
  have hCLog : ContinuousOn (fun x : ℝ => t * Real.log x) (spectrum ℝ (modularDelta S)) := by
    refine continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => ?_)
    exact (hStrict.spectrum_pos hx).ne'
  have hCCos : ContinuousOn (fun x : ℝ => Real.cos (t * Real.log x)) (spectrum ℝ (modularDelta S)) :=
    Real.continuous_cos.comp_continuousOn hCLog
  have hCSin : ContinuousOn (fun x : ℝ => Real.sin (t * Real.log x)) (spectrum ℝ (modularDelta S)) :=
    Real.continuous_sin.comp_continuousOn hCLog
  have hCLogC : ContinuousOn (fun z : ℂ => t * Real.log z.re) (spectrum ℂ (modularDelta S)) := by
    refine continuousOn_const.mul (Real.continuousOn_log.comp Complex.continuous_re.continuousOn ?_)
    intro z hz
    rw [hSpecImg] at hz
    rcases hz with ⟨x, hx, rfl⟩
    simpa using (hStrict.spectrum_pos hx).ne'
  have hCCosC : ContinuousOn (fun z : ℂ => (Real.cos (t * Real.log z.re) : ℂ)) (spectrum ℂ (modularDelta S)) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_cos.comp_continuousOn hCLogC)
  have hCSinRealC : ContinuousOn (fun z : ℂ => (Real.sin (t * Real.log z.re) : ℂ)) (spectrum ℂ (modularDelta S)) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sin.comp_continuousOn hCLogC)
  have hCSinC : ContinuousOn (fun z : ℂ => Complex.I * (Real.sin (t * Real.log z.re) : ℂ)) (spectrum ℂ (modularDelta S)) :=
    continuousOn_const.mul hCSinRealC
  have hUnit :
      boundedModularUnitary (modularDelta S) t =
        cfc (fun x : ℝ => Real.cos (t * Real.log x)) (modularDelta S) -
          Complex.I • cfc (fun x : ℝ => Real.sin (t * Real.log x)) (modularDelta S) := by
    unfold boundedModularUnitary
    have hExpEq :
        (spectrum ℂ (modularDelta S)).EqOn
          (fun z : ℂ => Complex.exp (-(Complex.I * (t : ℂ) * (Real.log z.re : ℂ))))
          (fun z : ℂ => (Real.cos (t * Real.log z.re) : ℂ) -
            Complex.I * (Real.sin (t * Real.log z.re) : ℂ)) := by
      intro z _
      dsimp only
      have hArg : -(Complex.I * (t : ℂ) * (Real.log z.re : ℂ)) =
          ((-(t * Real.log z.re) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hArg, Complex.exp_mul_I]
      simp
      ring
    rw [cfc_congr hExpEq,
      cfc_sub (fun z : ℂ => (Real.cos (t * Real.log z.re) : ℂ))
        (fun z : ℂ => Complex.I * (Real.sin (t * Real.log z.re) : ℂ))
        (modularDelta S) hCCosC hCSinC,
      cfc_const_mul Complex.I (fun z : ℂ => (Real.sin (t * Real.log z.re) : ℂ))
        (modularDelta S) hCSinRealC,
      cfc_real_eq_complex (fun x : ℝ => Real.cos (t * Real.log x)) hSA,
      cfc_real_eq_complex (fun x : ℝ => Real.sin (t * Real.log x)) hSA]
  rw [hUnit]
  have hCFrac := continuousOn_one_sub_div S hSpec
  have hSpecDelta :
      (fun r : ℝ => (1 - r) / r) '' spectrum ℝ S.modularResolvent = spectrum ℝ (modularDelta S) :=
    (cfc_map_spectrum (fun r : ℝ => (1 - r) / r) S.modularResolvent hSAR hCFrac).symm
  have hCompCos :
      cfc (fun x : ℝ => Real.cos (t * Real.log x)) (modularDelta S) =
        cfc (fun r : ℝ => Real.cos (t * Real.log ((1 - r) / r))) S.modularResolvent := by
    unfold modularDelta
    rw [← cfc_comp' (fun x : ℝ => Real.cos (t * Real.log x)) (fun r : ℝ => (1 - r) / r)
      S.modularResolvent (hSpecDelta ▸ hCCos)]
  have hCompSin :
      cfc (fun x : ℝ => Real.sin (t * Real.log x)) (modularDelta S) =
        cfc (fun r : ℝ => Real.sin (t * Real.log ((1 - r) / r))) S.modularResolvent := by
    unfold modularDelta
    rw [← cfc_comp' (fun x : ℝ => Real.sin (t * Real.log x)) (fun r : ℝ => (1 - r) / r)
      S.modularResolvent (hSpecDelta ▸ hCSin)]
  rw [hCompCos, hCompSin]

/-- **Tomita–Takesaki Modular Flow Conjugation Law:** `J Δ^{-it} J = Δ^{-it}` (`J` commutes with
the unitary modular group `Uₜ(Δ)`). -/
theorem modularConjHom_boundedModularUnitary (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1) (t : ℝ) :
    modularConjHom S hInv (boundedModularUnitary (modularDelta S) t) =
      boundedModularUnitary (modularDelta S) t := by
  rw [boundedModularUnitary_modularDelta_eq_real_cfc S hSpec t]
  have hSAR : IsSelfAdjoint S.modularResolvent := S.modularResolvent_isSelfAdjoint
  have hPhiCont := continuous_modularConjHom S hInv
  have hCLog :
      ContinuousOn (fun r : ℝ => t * Real.log ((1 - r) / r)) (spectrum ℝ S.modularResolvent) := by
    refine continuousOn_const.mul (Real.continuousOn_log.comp (continuousOn_one_sub_div S hSpec) ?_)
    intro r hr
    exact (div_pos (sub_pos.mpr (hSpec hr).2) (hSpec hr).1).ne'
  have hCCos : ContinuousOn (fun r : ℝ => Real.cos (t * Real.log ((1 - r) / r)))
      (spectrum ℝ S.modularResolvent) :=
    Real.continuous_cos.comp_continuousOn hCLog
  have hCSin : ContinuousOn (fun r : ℝ => Real.sin (t * Real.log ((1 - r) / r)))
      (spectrum ℝ S.modularResolvent) :=
    Real.continuous_sin.comp_continuousOn hCLog
  rw [map_sub, modularConjHom_smul_I,
    (modularConjHom S hInv).map_cfc _ S.modularResolvent hCCos hPhiCont hSAR
      (isSelfAdjoint_modularConjHom S hInv hSAR),
    (modularConjHom S hInv).map_cfc _ S.modularResolvent hCSin hPhiCont hSAR
      (isSelfAdjoint_modularConjHom S hInv hSAR),
    modularConjHom_resolvent S hInv]
  have hId : 1 - S.modularResolvent = cfc (fun r : ℝ => 1 - r) S.modularResolvent := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) S.modularResolvent
        continuousOn_const continuous_id.continuousOn,
      cfc_const_one ℝ S.modularResolvent, cfc_id' ℝ S.modularResolvent]
  have hImg : (fun r : ℝ => 1 - r) '' spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨sub_pos.mpr (hSpec hr).2, sub_lt_self 1 (hSpec hr).1⟩
  have hCLogImg :
      ContinuousOn (fun u : ℝ => t * Real.log ((1 - u) / u))
        ((fun r : ℝ => 1 - r) '' spectrum ℝ S.modularResolvent) := by
    refine continuousOn_const.mul (Real.continuousOn_log.comp ?_ ?_)
    · intro u hu
      exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id (hImg hu).1.ne').continuousWithinAt
    · intro u hu
      exact (div_pos (sub_pos.mpr (hImg hu).2) (hImg hu).1).ne'
  have hCosOneSub :
      cfc (fun r : ℝ => Real.cos (t * Real.log ((1 - r) / r))) (1 - S.modularResolvent) =
        cfc (fun r : ℝ => Real.cos (t * Real.log ((1 - r) / r))) S.modularResolvent := by
    rw [hId, ← cfc_comp' (fun r : ℝ => Real.cos (t * Real.log ((1 - r) / r)))
      (fun r : ℝ => 1 - r) S.modularResolvent (Real.continuous_cos.comp_continuousOn hCLogImg)]
    refine cfc_congr fun r hr => ?_
    rcases hSpec hr with ⟨hr0, hr1⟩
    have hLog : Real.log ((1 - (1 - r)) / (1 - r)) = -Real.log ((1 - r) / r) := by
      have hInvFrac : (1 - (1 - r)) / (1 - r) = ((1 - r) / r)⁻¹ := by
        field_simp [hr0.ne', (sub_pos.mpr hr1).ne']
        ring
      rw [hInvFrac, Real.log_inv]
    rw [hLog, mul_neg, Real.cos_neg]
  have hSinOneSub :
      cfc (fun r : ℝ => Real.sin (t * Real.log ((1 - r) / r))) (1 - S.modularResolvent) =
        -cfc (fun r : ℝ => Real.sin (t * Real.log ((1 - r) / r))) S.modularResolvent := by
    rw [hId, ← cfc_comp' (fun r : ℝ => Real.sin (t * Real.log ((1 - r) / r)))
      (fun r : ℝ => 1 - r) S.modularResolvent (Real.continuous_sin.comp_continuousOn hCLogImg)]
    have hNeg := cfc_congr (a := S.modularResolvent)
      (f := fun r : ℝ => Real.sin (t * Real.log ((1 - (1 - r)) / (1 - r))))
      (g := fun r : ℝ => -Real.sin (t * Real.log ((1 - r) / r))) fun r hr => ?_
    · rw [hNeg, cfc_neg _ S.modularResolvent]
    · rcases hSpec hr with ⟨hr0, hr1⟩
      have hInvFrac : (1 - (1 - r)) / (1 - r) = ((1 - r) / r)⁻¹ := by
        field_simp [hr0.ne', (sub_pos.mpr hr1).ne']
        ring
      dsimp only
      rw [hInvFrac, Real.log_inv, mul_neg, Real.sin_neg]
  rw [hCosOneSub, hSinOneSub, smul_neg, neg_neg]

/-- Pointwise form: `J (Uₜ(Δ) x) = Uₜ(Δ) (J x)` for all `t : ℝ`, `x : H`. -/
theorem modularConjugation_comm_boundedModularUnitary (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1)
    (t : ℝ) (x : H) :
    S.modularConjugation (boundedModularUnitary (modularDelta S) t x) =
      boundedModularUnitary (modularDelta S) t (S.modularConjugation x) := by
  have h := congrArg (fun F => F (S.modularConjugation x))
    (modularConjHom_boundedModularUnitary S hInv hSpec t)
  change S.modularConjugation (boundedModularUnitary (modularDelta S) t
    (S.modularConjugation (S.modularConjugation x))) = _ at h
  rw [S.modularConjugation_involutive hInv x] at h
  exact h

theorem modularConjHom_involutive (S : ClosedDenselyDefinedAntilinearOp H) (hInv : S.IsInvolutive)
    (X : H →L[ℂ] H) :
    modularConjHom S hInv (modularConjHom S hInv X) = X := by
  ext x
  change S.modularConjugation (S.modularConjugation (X (S.modularConjugation (S.modularConjugation x)))) = X x
  rw [S.modularConjugation_involutive hInv, S.modularConjugation_involutive hInv]

theorem modularConjHom_commute_iff (S : ClosedDenselyDefinedAntilinearOp H) (hInv : S.IsInvolutive)
    (X Y : H →L[ℂ] H) :
    X * Y = Y * X ↔
      modularConjHom S hInv X * modularConjHom S hInv Y =
        modularConjHom S hInv Y * modularConjHom S hInv X := by
  constructor
  · intro h
    rw [← map_mul, ← map_mul, h]
  · intro h
    have h2 := congrArg (modularConjHom S hInv) h
    simpa only [map_mul, modularConjHom_involutive S hInv] using h2

/-- `J Δ J = Δ⁻¹` expressed directly via continuous functional calculus on `Δ`. -/
theorem modularConjHom_modularDelta_eq_cfc_inv (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1) :
    modularConjHom S hInv (modularDelta S) = cfc (fun x : ℝ => x⁻¹) (modularDelta S) := by
  have hSAR : IsSelfAdjoint S.modularResolvent := S.modularResolvent_isSelfAdjoint
  have hCont := continuousOn_one_sub_div S hSpec
  have hPhiCont := continuous_modularConjHom S hInv
  have hMap :
      modularConjHom S hInv (modularDelta S) =
        cfc (fun r : ℝ => (1 - r) / r) (modularConjHom S hInv S.modularResolvent) := by
    unfold modularDelta
    exact (modularConjHom S hInv).map_cfc (fun r : ℝ => (1 - r) / r) S.modularResolvent
      hCont hPhiCont hSAR (isSelfAdjoint_modularConjHom S hInv hSAR)
  rw [hMap, modularConjHom_resolvent S hInv]
  have hId : 1 - S.modularResolvent = cfc (fun r : ℝ => 1 - r) S.modularResolvent := by
    rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) S.modularResolvent
        continuousOn_const continuous_id.continuousOn,
      cfc_const_one ℝ S.modularResolvent, cfc_id' ℝ S.modularResolvent]
  have hC1 :
      ContinuousOn (fun r : ℝ => (1 - r) / r) ((fun r : ℝ => 1 - r) '' spectrum ℝ S.modularResolvent) := by
    rintro u ⟨r, hr, rfl⟩
    exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id
      (sub_ne_zero.mpr (hSpec hr).2.ne')).continuousWithinAt
  have hOneSub :
      cfc (fun r : ℝ => (1 - r) / r) (1 - S.modularResolvent) =
        cfc (fun r : ℝ => r / (1 - r)) S.modularResolvent := by
    rw [hId, ← cfc_comp' (fun r : ℝ => (1 - r) / r) (fun r : ℝ => 1 - r) S.modularResolvent hC1]
    refine cfc_congr fun r _ => ?_
    simp [sub_sub_cancel]
  have hStrict : IsStrictlyPositive (modularDelta S) := modularDelta_isStrictlyPositive S hSpec
  have hCInvDelta : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ (modularDelta S)) := by
    refine continuousOn_inv₀.mono fun x hx => ?_
    exact (hStrict.spectrum_pos hx).ne'
  have hSpecDelta :
      (fun r : ℝ => (1 - r) / r) '' spectrum ℝ S.modularResolvent = spectrum ℝ (modularDelta S) :=
    (cfc_map_spectrum (fun r : ℝ => (1 - r) / r) S.modularResolvent hSAR hCont).symm
  have hInvEq :
      cfc (fun x : ℝ => x⁻¹) (modularDelta S) =
        cfc (fun r : ℝ => r / (1 - r)) S.modularResolvent := by
    unfold modularDelta
    rw [← cfc_comp' (fun x : ℝ => x⁻¹) (fun r : ℝ => (1 - r) / r) S.modularResolvent
      (hSpecDelta ▸ hCInvDelta)]
    refine cfc_congr fun r _ => ?_
    simp [inv_div]
  rw [hOneSub, hInvEq]

/-- **Log-Modular Conjugation Law:** `J (CFC.log Δ) J = -CFC.log Δ`. -/
theorem modularConjHom_cfc_log (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1) :
    modularConjHom S hInv (CFC.log (modularDelta S)) = -CFC.log (modularDelta S) := by
  have hSA : IsSelfAdjoint (modularDelta S) := modularDelta_isSelfAdjoint S
  have hStrict : IsStrictlyPositive (modularDelta S) := modularDelta_isStrictlyPositive S hSpec
  have hPhiCont := continuous_modularConjHom S hInv
  have hCLog : ContinuousOn Real.log (spectrum ℝ (modularDelta S)) :=
    Real.continuousOn_log.mono fun x hx => (hStrict.spectrum_pos hx).ne'
  have hInvSA : IsSelfAdjoint (modularConjHom S hInv (modularDelta S)) :=
    isSelfAdjoint_modularConjHom S hInv hSA
  have hCInv : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ (modularDelta S)) :=
    continuousOn_inv₀.mono fun x hx => (hStrict.spectrum_pos hx).ne'
  have hCLogInv : ContinuousOn Real.log ((fun x : ℝ => x⁻¹) '' spectrum ℝ (modularDelta S)) := by
    refine Real.continuousOn_log.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (inv_pos.mpr (hStrict.spectrum_pos hx)).ne'
  unfold CFC.log
  rw [(modularConjHom S hInv).map_cfc Real.log (modularDelta S) hCLog hPhiCont hSA hInvSA,
    modularConjHom_modularDelta_eq_cfc_inv S hInv hSpec,
    ← cfc_comp' Real.log (fun x : ℝ => x⁻¹) (modularDelta S) hCLogInv]
  have hNeg :
      cfc (fun x : ℝ => Real.log (x⁻¹)) (modularDelta S) =
        cfc (fun x : ℝ => -Real.log x) (modularDelta S) :=
    cfc_congr fun x _ => Real.log_inv x
  rw [hNeg, cfc_neg Real.log (modularDelta S)]

/-- Pointwise log-modular conjugation law: `J (CFC.log Δ x) = -CFC.log Δ (J x)`. -/
theorem modularConjugation_comm_cfc_log (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1) (x : H) :
    S.modularConjugation (CFC.log (modularDelta S) x) =
      -(CFC.log (modularDelta S) (S.modularConjugation x)) := by
  have h := congrArg (fun F => F (S.modularConjugation x))
    (modularConjHom_cfc_log S hInv hSpec)
  change S.modularConjugation (CFC.log (modularDelta S)
    (S.modularConjugation (S.modularConjugation x))) = _ at h
  rw [S.modularConjugation_involutive hInv x] at h
  exact h

/-- Finite-stage modular root inversion law: `J Δ^{1/n} J · Δ^{1/n} = 1`. -/
theorem modularConjHom_opNthRoot_mul (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (hSpec : spectrum ℝ S.modularResolvent ⊆ Set.Ioo 0 1)
    (n : PNatDiv) :
    modularConjHom S hInv (opNthRoot n (modularDelta S)) * opNthRoot n (modularDelta S) = 1 := by
  have hSA : IsSelfAdjoint (modularDelta S) := modularDelta_isSelfAdjoint S
  have hStrict : IsStrictlyPositive (modularDelta S) := modularDelta_isStrictlyPositive S hSpec
  have hPhiCont := continuous_modularConjHom S hInv
  have hInvSA : IsSelfAdjoint (modularConjHom S hInv (modularDelta S)) :=
    isSelfAdjoint_modularConjHom S hInv hSA
  have hCRpow :
      ContinuousOn (fun x : ℝ => x ^ ((n.val : ℝ)⁻¹)) (spectrum ℝ (modularDelta S)) :=
    ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hStrict.spectrum_pos hx).ne'
  have hCInv : ContinuousOn (fun x : ℝ => x⁻¹) (spectrum ℝ (modularDelta S)) :=
    continuousOn_inv₀.mono fun x hx => (hStrict.spectrum_pos hx).ne'
  have hSpecInv :
      (fun x : ℝ => x⁻¹) '' spectrum ℝ (modularDelta S) =
        spectrum ℝ (modularConjHom S hInv (modularDelta S)) := by
    rw [modularConjHom_modularDelta_eq_cfc_inv S hInv hSpec]
    exact (cfc_map_spectrum (fun x : ℝ => x⁻¹) (modularDelta S) hSA hCInv).symm
  have hCRpowInv :
      ContinuousOn (fun x : ℝ => x ^ ((n.val : ℝ)⁻¹))
        ((fun x : ℝ => x⁻¹) '' spectrum ℝ (modularDelta S)) := by
    rintro u ⟨x, hx, rfl⟩
    exact (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (inv_pos.mpr (hStrict.spectrum_pos hx)).ne')).continuousWithinAt
  have hCRpowComp :
      ContinuousOn (fun x : ℝ => (x⁻¹) ^ ((n.val : ℝ)⁻¹)) (spectrum ℝ (modularDelta S)) :=
    ContinuousOn.rpow_const hCInv fun x hx =>
      Or.inl (inv_pos.mpr (hStrict.spectrum_pos hx)).ne'
  unfold opNthRoot
  rw [CFC.rpow_eq_cfc_real hStrict.nonneg,
    (modularConjHom S hInv).map_cfc (fun x : ℝ => x ^ ((n.val : ℝ)⁻¹)) (modularDelta S)
      hCRpow hPhiCont hSA hInvSA,
    modularConjHom_modularDelta_eq_cfc_inv S hInv hSpec,
    ← cfc_comp' (fun x : ℝ => x ^ ((n.val : ℝ)⁻¹)) (fun x : ℝ => x⁻¹) (modularDelta S)
      hCRpowInv,
    ← cfc_mul (fun x : ℝ => (x⁻¹) ^ ((n.val : ℝ)⁻¹)) (fun x : ℝ => x ^ ((n.val : ℝ)⁻¹))
      (modularDelta S) hCRpowComp hCRpow]
  have hOne :
      cfc (fun x : ℝ => (x⁻¹) ^ ((n.val : ℝ)⁻¹) * x ^ ((n.val : ℝ)⁻¹)) (modularDelta S) =
        cfc (fun _ : ℝ => (1 : ℝ)) (modularDelta S) := by
    refine cfc_congr fun x hx => ?_
    have hxPos : 0 < x := hStrict.spectrum_pos hx
    rw [← Real.mul_rpow (inv_pos.mpr hxPos).le hxPos.le, inv_mul_cancel₀ hxPos.ne',
      Real.one_rpow]
  rw [hOne, cfc_const_one ℝ (modularDelta S)]

end ModularDeltaBridge

end InfoGeometry.Analysis.RieffelVanDaeleModular
