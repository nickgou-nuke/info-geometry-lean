/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.TripotentCliffordKrein
import InfoGeometry.PureMath.SymmetricConeCayleyLegendre
import InfoGeometry.PureMath.SelfConcordantConeContraction
import InfoGeometry.PureMath.SingularSymplecticDrazin
import InfoGeometry.PureMath.SymplecticCocycleDoubleBracket
import InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
import InfoGeometry.PureMath.ExactModularNoncommIdentities
import InfoGeometry.PureMath.BinaryFormsMomentMaps
import InfoGeometry.PureMath.PolygonModuliPentagon
import InfoGeometry.PureMath.ConfluentKZGaudinPotential
import InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge

/-!
# Cross-Archetype Unification Bridges Across [1]–[8]

Proves 7 non-vacuous cross-archetype bridge theorems connecting all eight pure-mathematics
archetype modules under `InfoGeometry.PureMath.*`:
1. `[1] ↔ [2]` (`tripotent_unified_cayley_bridge`, `involution_peirce_null_split_bridge`):
   links `krein_adjoint_cayley` at `γ = 1` to `unified_cayley_defect_identity` (`ε = ±1`)
   and shows involutions `W^2 = 1` with `W^* = ±W` induce the Peirce null-split and
   collapsed 3-grading via `adProjP2, adProj0, adProjM2`.
2. `[2] ↔ [3]` (`symmetric_cone_dikin_hilbert_bound`):
   links `cone_hessian_metric_eq_two_mul_fisher_rao` (`ν * hessianPhi = 2 * ν * fisherRaoMetric`)
   and `cone_hessian_metric_dual_isometry` to Dikin ball containment `A + H ∈ SPD_n`,
   Birkhoff–Hilbert, Hilbert, and Thompson metric bounds, and Koufany's spectral formula.
3. `[3] ↔ [4]` (`dikin_radical_flatness_and_core_coercivity`):
   proves the parabolic symplectic flow `Φ(t) = I + t N_rad` preserves the core quadratic
   form and Dikin ellipsoid invariance (`inDikinEllipsoid`), while core directions admit
   positive-definite norm coercivity and radical directions lie flat in the Dikin seminorm.
4. `[4] ↔ [5]` (`symplectic_parabolic_sp2_and_double_bracket`):
   embeds index-2 nilpotent parabolic shears `Φ(t) = I + t N` into `Sp2 A` via
   `parabolicShearHom`, and proves `unitaryToSp2Hom` preserves the Cartan-orthogonal
   double-bracket trace structure (`double_bracket_cartan_orthogonal` and equivariance).
5. `[5] ↔ [6]` (`sp2_anharmonic_moduli_and_weil_braid_bridge`):
   proves `Sp2 ℤ = SL₂(ℤ)` realizes `A₃ = ⟨cycle3⟩` on `Punctured` (fixing `jInvariant`)
   while `GL₂(ℤ)` / cross-ratio `S₄ → S₃` permutations generate full `S₃` with `exchange`
   and `inversion`; and proves `tensor3 U U U` for any `2 × 2` unitary matrix `U`
   (including `weilSMat2` and `weilTMat2`) conjugates `sl2CasimirPair` covariantly and
   commutes with `gaudinOperatorFamily`.
6. `[1] ↔ [7]` (`involution_twisted_commutant_descent_and_split_form`):
   connects `TripotentFrame` involution collapse (`g_{-2} ⊕ g_0 ⊕ g_{+2}`) with
   `twistedCommutant` square descent (`odd_operator_sq_descends_uniquely`), and constructs
   the explicit `ℝ`-linear isometry (with factor `1 / 2`) between `Qsplit d` and
   `standardHyperbolicGram d`.
7. `[4] ↔ [8]` (`crt_exact_projected_newton_schulz_drazin`):
   connects `Index2Drazin` core/radical projectors `(P_core, Q_rad)` with
   `projectedNsIter`, `LinearMap.toMatrix'`, `zmod_matrix_pi_crt_preserves_noncomm_polynomials`,
   and `ozaki_ii_matrix_gemm_exact_recovery`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.ArchetypeUnificationBridges

open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ## Bridge 1 (`[1] ↔ [2]`): Tripotent Krein–Cayley & Unified `ε = ±1` Peirce Null-Split -/

section Bridge1

open InfoGeometry.PureMath.TripotentCliffordKrein
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.Tripotent5FrameDynamics
open InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge

/-- **Bridge 1a (`[1] ↔ [2]` — `tripotent_unified_cayley_bridge`)**:
At `γ = 1`, the Krein–Cayley defect identity `krein_adjoint_cayley` (`[1]`) matches
`unified_cayley_defect_identity` (`[2]`) for `ε ∈ {-1, +1}` via the transformation
`B = ε • (ι * (X + ι * β))`, `V' = ι * V`:
`S = (1 - B) * V' = -W`, `1 - star S * 1 * S = (-4 * ε) • (star V * β * V)`, and
when `β = 0`, `S` is Krein-unitary (`kreinAdjoint 1 S * S = 1`) and `star W * W = 1`. -/
theorem tripotent_unified_cayley_bridge
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (ι X β V : A) (ε : ℝ) (hε : ε * ε = 1)
    (hι_sq : ι * ι = ε • (1 : A))
    (hι_star : star ι = -ι)
    (hι_comm : ∀ a : A, ι * a = a * ι)
    (hX : star X = X) (hβ : star β = β)
    (hV_R : ((X + ι * β) + ι) * V = 1)
    (hV_L : V * ((X + ι * β) + ι) = 1) :
    let Z := X + ι * β
    let W := (Z - ι) * V
    let B := ε • (ι * Z)
    let V' := ι * V
    let S := (1 - B) * V'
    (1 + B) * V' = 1 ∧
    V' * (1 + B) = 1 ∧
    S = -W ∧
    (1 : A) - star S * (1 : A) * S = (2 : ℝ) • (star V' * (star B * 1 + 1 * B) * V') ∧
    (1 : A) - star W * W = (1 : A) - star S * (1 : A) * S ∧
    (1 : A) - star W * W = (-4 * ε) • (star V * β * V) ∧
    (β = 0 → star B * (1 : A) + 1 * B = 0 ∧ kreinAdjoint (1 : A) S * S = 1 ∧ star W * W = 1) := by
  intro Z W B V' S
  have hι_mul_ι_Z : ι * (ι * Z) = ε • Z := by
    rw [← mul_assoc, hι_sq, Algebra.smul_mul_assoc, one_mul]
  have hι_Z_mul_ι : (ι * Z) * ι = ε • Z := by
    calc (ι * Z) * ι = ι * (Z * ι) := mul_assoc _ _ _
      _ = ι * (ι * Z) := by rw [← hι_comm Z]
      _ = ε • Z := hι_mul_ι_Z
  have h1B_V' : (1 + B) * V' = 1 := by
    dsimp [B, V']
    rw [add_mul, one_mul, Algebra.smul_mul_assoc, ← mul_assoc (ι * Z) ι V, hι_Z_mul_ι,
      Algebra.smul_mul_assoc, smul_smul, hε, one_smul, ← add_mul, add_comm ι Z]
    exact hV_R
  have hV'_1B : V' * (1 + B) = 1 := by
    dsimp [B, V']
    calc (ι * V) * (1 + ε • (ι * Z))
        = (V * ι) * (1 + ε • (ι * Z)) := by rw [← hι_comm V]
      _ = V * ι + ε • (V * (ι * (ι * Z))) := by
          rw [mul_add, mul_one, Algebra.mul_smul_comm, mul_assoc V ι (ι * Z)]
      _ = V * (Z + ι) := by
          rw [hι_mul_ι_Z, Algebra.mul_smul_comm, smul_smul, hε, one_smul, ← mul_add, add_comm ι Z]
      _ = 1 := hV_L
  have hS_eq : S = -W := by
    dsimp [S, W, B, V']
    rw [sub_mul, one_mul, Algebra.smul_mul_assoc, ← mul_assoc (ι * Z) ι V, hι_Z_mul_ι,
      Algebra.smul_mul_assoc, smul_smul, hε, one_smul]
    noncomm_ring
  have hkc := krein_adjoint_cayley (γ := (1 : A)) (B := B) (V := V') (mul_one 1) h1B_V' hV'_1B
  have hSW : (1 : A) - star W * W = (1 : A) - star S * (1 : A) * S := by
    simp [hS_eq]
  have hunif := unified_cayley_defect_identity ι X β V ε hι_sq hι_star hι_comm hX hβ hV_R
  refine ⟨h1B_V', hV'_1B, hS_eq, hkc.1, hSW, hunif, ?_⟩
  intro hβ0
  have hBskew : star B * (1 : A) + 1 * B = 0 := by
    dsimp [B, Z]
    rw [hβ0, mul_zero, add_zero, mul_one, one_mul, star_smul, star_trivial ε, star_mul, hX,
      hι_star, mul_neg, hι_comm X, smul_neg, neg_add_cancel]
  have hunit := hkc.2 hBskew
  have hWW : star W * W = 1 := by
    have h0 := hunif
    have hrhs : (-4 * ε) • (star V * β * V) = 0 := by
      rw [hβ0, mul_zero, zero_mul, smul_zero]
    rw [hrhs, sub_eq_zero] at h0
    exact h0.symm
  exact ⟨hBskew, hunit, hWW⟩

/-- **Bridge 1b (`[1] ↔ [2]` — `involution_peirce_null_split_bridge`)**:
Any involution `W^2 = 1` in `[Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]` collapses
the 5-graded polynomial projectors `adProjP1 W = 0`, `adProjM1 W = 0` (`ad_proj_*`) to
`X = adProjM2 W X + adProj0 W X + adProjP2 W X`, and its Peirce idempotents `e₊ = ½(1 + W)`,
`e₋ = ½(1 - W)` induce the `ε = +1` null-coordinate split `X + β * W = (X + β) * e₊ + (X - β) * e₋`,
with `(e₊)^* = e₋` when `W^* = -W` (giving a `StarAlgHom` from `SplitComplex`) and
`(e₊)^* = e₊, (e₋)^* = e₋` when `W^* = W` (giving a Krein involution `kreinAdjoint W`). -/
theorem involution_peirce_null_split_bridge
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (W : A) (hW : W * W = 1) :
    let ePlus := peircePlus W
    let eMinus := peirceMinus W
    (∀ X : A, adProjP1 W X = 0 ∧ adProjM1 W X = 0 ∧
      X = adProjM2 W X + adProj0 W X + adProjP2 W X) ∧
    (ePlus * ePlus = ePlus ∧ eMinus * eMinus = eMinus ∧ ePlus * eMinus = 0 ∧
      ePlus + eMinus = 1 ∧ ePlus - eMinus = W) ∧
    (∀ X β : A, X + β * W = (X + β) * ePlus + (X - β) * eMinus) ∧
    (star W = -W → star ePlus = eMinus ∧ star eMinus = ePlus) ∧
    (star W = W → star ePlus = ePlus ∧ star eMinus = eMinus ∧
      ∀ X : A, kreinAdjoint W (kreinAdjoint W X) = X) := by
  intro ePlus eMinus
  have hT := involution_is_tripotent hW
  have hspec : ∀ X : A, adProjP1 W X = 0 ∧ adProjM1 W X = 0 ∧
      X = adProjM2 W X + adProj0 W X + adProjP2 W X := by
    intro X
    rw [ad_proj_p1_eq_grade_p1 hT, ad_proj_m1_eq_grade_m1 hT,
      ad_proj_m2_eq_grade_m2 hT, ad_proj_zero_eq_grade_zero hT, ad_proj_p2_eq_grade_p2 hT]
    have hodd := involution_odd_grades_zero hW X
    exact ⟨hodd.1, hodd.2, involution_three_grade_resolution hW X⟩
  have hpeirce : ePlus * ePlus = ePlus ∧ eMinus * eMinus = eMinus ∧ ePlus * eMinus = 0 ∧
      ePlus + eMinus = 1 ∧ ePlus - eMinus = W := by
    have hsum : ePlus + eMinus = 1 := (involution_peirceZero_eq_zero hW).2
    have hdiff : ePlus - eMinus = W := by
      dsimp [ePlus, eMinus, peircePlus, peirceMinus]
      rw [hW, ← smul_sub, show (1 + W) - (1 - W) = (2 : ℝ) • W by rw [two_smul]; noncomm_ring,
        smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    have hep2 : ePlus * ePlus = ePlus := by
      dsimp [ePlus, peircePlus]
      rw [hW, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      have hsq : (1 + W) * (1 + W) = (2 : ℝ) • (1 + W) := by
        rw [two_smul]
        calc (1 + W) * (1 + W) = 1 + W + W + W * W := by noncomm_ring
          _ = 1 + W + W + 1 := by rw [hW]
          _ = (1 + W) + (1 + W) := by abel
      rw [hsq, smul_smul]
      norm_num
    have hem2 : eMinus * eMinus = eMinus := by
      dsimp [eMinus, peirceMinus]
      rw [hW, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      have hsq : (1 - W) * (1 - W) = (2 : ℝ) • (1 - W) := by
        rw [two_smul]
        calc (1 - W) * (1 - W) = 1 - W - W + W * W := by noncomm_ring
          _ = 1 - W - W + 1 := by rw [hW]
          _ = (1 - W) + (1 - W) := by abel
      rw [hsq, smul_smul]
      norm_num
    have hepm : ePlus * eMinus = 0 := by
      dsimp [ePlus, eMinus, peircePlus, peirceMinus]
      rw [hW, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      have h0 : (1 + W) * (1 - W) = 0 := by
        calc (1 + W) * (1 - W) = 1 - W * W := by noncomm_ring
          _ = 0 := by rw [hW, sub_self]
      rw [h0, smul_zero, smul_zero]
    exact ⟨hep2, hem2, hepm, hsum, hdiff⟩
  have hnull : ∀ X β : A, X + β * W = (X + β) * ePlus + (X - β) * eMinus := by
    intro X β
    have hsum : ePlus + eMinus = 1 := hpeirce.2.2.2.1
    have hdiff : ePlus - eMinus = W := hpeirce.2.2.2.2
    calc X + β * W = X * 1 + β * W := by rw [mul_one]
      _ = X * (ePlus + eMinus) + β * (ePlus - eMinus) := by rw [hsum, hdiff]
      _ = (X + β) * ePlus + (X - β) * eMinus := by noncomm_ring
  refine ⟨hspec, hpeirce, hnull, ?_, ?_⟩
  · intro hstar
    dsimp [ePlus, eMinus, peircePlus, peirceMinus]
    rw [hW]
    refine ⟨?_, ?_⟩
    · rw [star_smul, star_trivial, star_add, star_one, hstar, ← sub_eq_add_neg]
    · rw [star_smul, star_trivial, star_sub, star_one, hstar, sub_neg_eq_add]
  · intro hstar
    dsimp [ePlus, eMinus, peircePlus, peirceMinus]
    rw [hW]
    refine ⟨?_, ?_, fun X => krein_adjoint_involutive hW hstar X⟩
    · rw [star_smul, star_trivial, star_add, star_one, hstar]
    · rw [star_smul, star_trivial, star_sub, star_one, hstar]

/-- Concrete `SplitComplex →⋆ₐ[ℝ] A` homomorphism induced by any involution `W^2 = 1` with
`star W = -W`. -/
def splitComplexStarAlgHomOfInvolution
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (W : A) (hW : W * W = 1) (hWstar : star W = -W) :
    SplitComplex →⋆ₐ[ℝ] A where
  toFun z := z.re • (1 : A) + z.im • W
  map_one' := by simp
  map_mul' z w := by
    simp only [SplitComplex.mul_re, SplitComplex.mul_im]
    calc (z.re * w.re + z.im * w.im) • (1 : A) + (z.re * w.im + z.im * w.re) • W
        = (z.re * w.re) • (1 : A) + (z.im * w.im) • (W * W) +
          (z.re * w.im) • W + (z.im * w.re) • W := by
            rw [hW, add_smul, add_smul]; abel
      _ = (z.re • (1 : A) + z.im • W) * (w.re • (1 : A) + w.im • W) := by
            simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
              smul_smul, one_mul, mul_one, hW, smul_add]
            rw [mul_comm w.re z.re, mul_comm w.im z.im, mul_comm w.re z.im, mul_comm w.im z.re]
            abel
  map_zero' := by simp
  map_add' z w := by
    simp only [SplitComplex.add_re, SplitComplex.add_im, add_smul]
    abel
  commutes' r := by
    change r • (1 : A) + (0 : ℝ) • W = algebraMap ℝ A r
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one]
  map_star' z := by
    change z.re • (1 : A) + (-z.im) • W = star (z.re • (1 : A) + z.im • W)
    rw [star_add, star_smul, star_smul, star_trivial z.re, star_trivial z.im,
      star_one, hWstar, smul_neg, neg_smul]

end Bridge1

/-! ## Bridge 2 (`[2] ↔ [3]`): Symmetric-Cone Hessian, Fisher–Rao, Dikin, & Hilbert–Thompson Bounds -/

section Bridge2

open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.SelfConcordantConeContraction
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.Jordan

/-- **Bridge 2 (`[2] ↔ [3]` — `symmetric_cone_dikin_hilbert_bound`)**:
On the symmetric cone `SPD n`, connects `coneHessianMetric`, `hessianPhi`, `fisherRaoMetric`,
and `cone_hessian_metric_dual_isometry` (`[2]`) with Dikin ball containment (`[3]`):
1. `ν * hessianPhi A⁻¹ H₁ H₂ = coneHessianMetric ν A H₁ H₂ = (2 * ν) * fisherRaoMetric A⁻¹ H₁ H₂`,
   isometric under `dualConeMap ν hν A = ν A⁻¹`.
2. For any symmetric `H` in the operator-norm Dikin ball `‖normalizedSymmMat A.mat H‖ ≤ r < 1`:
   - `A.mat + H ∈ SPD_n`,
   - `birkhoffHilbertMetric (symmPSDCone n) A (A + H) ≤ (1/2) * log ((1 + r)/(1 - r))`,
   - `hilbertOrderDistance (symmPSDCone n) A (A + H) ≤ log ((1 + r)/(1 - r))`,
   - `thompsonMetric (symmPSDCone n) A (A + H) ≤ max (log (1 + r)) (-log (1 - r))`. -/
theorem symmetric_cone_dikin_hilbert_bound {n : ℕ}
    (ν : ℝ) (hν : 0 < ν) (A : SPD n) (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {r : ℝ} (hr_nn : 0 ≤ r) (hr_lt1 : r < 1)
    (hdikin : ‖normalizedSymmMat A.mat H‖ ≤ r) :
    (ν * hessianPhi A.mat⁻¹ H₁ H₂ = coneHessianMetric ν A H₁ H₂ ∧
      coneHessianMetric ν A H₁ H₂ = (2 * ν) * fisherRaoMetric A.mat⁻¹ H₁ H₂ ∧
      coneHessianMetric ν (dualConeMap ν hν A)
        ((-ν) • (A.mat⁻¹ * H₁ * A.mat⁻¹)) ((-ν) • (A.mat⁻¹ * H₂ * A.mat⁻¹)) =
        (2 * ν) * fisherRaoMetric A.mat⁻¹ H₁ H₂) ∧
    (A.mat + H).PosDef ∧
    birkhoffHilbertMetric (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩ ≤
      (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) ∧
    hilbertOrderDistance (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩ ≤
      Real.log ((1 + r) / (1 - r)) ∧
    thompsonMetric (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩ ≤
      max (Real.log (1 + r)) (-Real.log (1 - r)) := by
  have hhess_eq : ν * hessianPhi A.mat⁻¹ H₁ H₂ = coneHessianMetric ν A H₁ H₂ := rfl
  have hfr_eq : coneHessianMetric ν A H₁ H₂ = (2 * ν) * fisherRaoMetric A.mat⁻¹ H₁ H₂ :=
    cone_hessian_metric_eq_two_mul_fisher_rao ν A H₁ H₂
  have hdual :
      coneHessianMetric ν (dualConeMap ν hν A)
        ((-ν) • (A.mat⁻¹ * H₁ * A.mat⁻¹)) ((-ν) • (A.mat⁻¹ * H₂ * A.mat⁻¹)) =
        (2 * ν) * fisherRaoMetric A.mat⁻¹ H₁ H₂ := by
    rw [cone_hessian_metric_dual_isometry ν hν A H₁ H₂, hfr_eq]
  have hdikin' : ‖normalizedSymmMat A.mat ((A.mat + H) - A.mat)‖ ≤ r := by
    simpa [add_sub_cancel_left] using hdikin
  obtain ⟨hAH_pd, hcone_lb, hcone_ub, hbirk⟩ :=
    symm_psd_cone_dikin_birkhoff_bound (A.symm.add hH) A.pos A.symm hr_nn hr_lt1 hdikin'
  have hbirk_symm :
      birkhoffHilbertMetric (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩ ≤
        (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
    rw [birkhoffHilbertMetric_symm]
    exact hbirk
  have hhilb :
      hilbertOrderDistance (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩ ≤
        Real.log ((1 + r) / (1 - r)) := by
    have hhalf := birkhoffHilbertMetric_eq_half_hilbertOrderDistance
      (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩
    calc hilbertOrderDistance (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩
        = 2 * birkhoffHilbertMetric (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩ := by
          rw [hhalf, ← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]
      _ ≤ 2 * ((1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r))) :=
          mul_le_mul_of_nonneg_left hbirk_symm zero_le_two
      _ = Real.log ((1 + r) / (1 - r)) := by
          rw [← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have h1r_ge0 : 0 ≤ 1 + r := add_nonneg zero_le_one hr_nn
  have hM1 : upperGauge (symmPSDCone n) ⟨A.mat + H, A.symm.add hH⟩ ⟨A.mat, A.symm⟩ ≤ 1 + r :=
    upperGauge_le_of_feasible (symmPSDCone n) ⟨A.mat + H, A.symm.add hH⟩ ⟨A.mat, A.symm⟩
      ⟨h1r_ge0, hcone_ub⟩
  have hM2 : upperGauge (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩ ≤
      (1 - r)⁻¹ := by
    apply upperGauge_le_of_feasible (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩
    refine ⟨(inv_pos.mpr h1r_pos).le, ?_⟩
    change (1 - r)⁻¹ • (⟨A.mat + H, A.symm.add hH⟩ : SymmMatrix n) -
      ⟨A.mat, A.symm⟩ ∈ symmPSDCone n
    have hsc := (symmPSDCone n).smul_mem hcone_lb (inv_pos.mpr h1r_pos).le
    have hrew :
        (1 - r)⁻¹ • ((⟨A.mat + H, A.symm.add hH⟩ : SymmMatrix n) -
            (1 - r) • ⟨A.mat, A.symm⟩) =
          (1 - r)⁻¹ • (⟨A.mat + H, A.symm.add hH⟩ : SymmMatrix n) - ⟨A.mat, A.symm⟩ := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ h1r_pos.ne', one_smul]
    rwa [hrew] at hsc
  have hthomp :
      thompsonMetric (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩ ≤
        max (Real.log (1 + r)) (-Real.log (1 - r)) := by
    rw [thompsonMetric_symm, thompsonMetric]
    rcases eq_or_ne n 0 with rfl | hn_ne
    · have hEq : (⟨A.mat + H, A.symm.add hH⟩ : SymmMatrix 0) = ⟨A.mat, A.symm⟩ := by
        apply Subtype.ext; ext i; exact Fin.elim0 i
      have h0 : upperGauge (symmPSDCone 0) ⟨A.mat, A.symm⟩ ⟨A.mat, A.symm⟩ = 0 := by
        apply le_antisymm
        · exact upperGauge_le_of_feasible _ _ _ ⟨le_rfl, by
            have hz : (-(⟨A.mat, A.symm⟩ : SymmMatrix 0)) = 0 := by
              apply Subtype.ext; ext i; exact Fin.elim0 i
            change (0 : ℝ) • (⟨A.mat, A.symm⟩ : SymmMatrix 0) - ⟨A.mat, A.symm⟩ ∈ symmPSDCone 0
            rw [zero_smul, zero_sub, hz]
            exact (symmPSDCone 0).zero_mem⟩
        · exact upperGauge_nonneg_of_mem_interior _
            ((posDef_iff_mem_interior_symmPSDCone A.symm).mp A.pos)
      rw [hEq, h0, Real.log_zero, max_self]
      exact le_max_of_le_left (Real.log_nonneg (by linarith))
    · have hn : 0 < n := Nat.pos_of_ne_zero hn_ne
      have _ : Nontrivial (SymmMatrix n) := symmMatrix_nontrivial hn
      have hA_int := (posDef_iff_mem_interior_symmPSDCone A.symm).mp A.pos
      have hAH_int := (posDef_iff_mem_interior_symmPSDCone (A.symm.add hH)).mp hAH_pd
      have hM1_pos := upperGauge_pos_of_mem_interior _ (symmPSDCone_salient n) hAH_int hA_int
      have hM2_pos := upperGauge_pos_of_mem_interior _ (symmPSDCone_salient n) hA_int hAH_int
      refine max_le ?_ ?_
      · exact le_max_of_le_left (Real.log_le_log hM1_pos hM1)
      · have hlog2 := Real.log_le_log hM2_pos hM2
        rw [Real.log_inv] at hlog2
        exact le_max_of_le_right hlog2
  exact ⟨⟨hhess_eq, hfr_eq, hdual⟩, hAH_pd, hbirk_symm, hhilb, hthomp⟩

/-- Spectral Koufany refinement of `symmetric_cone_dikin_hilbert_bound` for `0 < n`:
on the Dikin ball, `λ_max(A⁻¹/² (A + H) A⁻¹/²) ≤ 1 + r` and `1 - r ≤ λ_min(...)`,
matching `koufany_symmetric_cone_metrics`. -/
theorem symmetric_cone_dikin_koufany_spectral_bounds {n : ℕ} (hn : 0 < n)
    (A : SPD n) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    {r : ℝ} (hr_nn : 0 ≤ r) (hr_lt1 : r < 1)
    (hdikin : ‖normalizedSymmMat A.mat H‖ ≤ r) :
    let hAH_pd : (A.mat + H).PosDef :=
      (symm_psd_cone_dikin_birkhoff_bound (A.symm.add hH) A.pos A.symm hr_nn hr_lt1
        (by simpa [add_sub_cancel_left] using hdikin)).1
    let hZ := normalizedSymmMat_isHermitian (B := A.mat) hAH_pd.isHermitian
    maxEigenvalue hn hZ ≤ 1 + r ∧ 1 - r ≤ minEigenvalue hn hZ := by
  intro hAH_pd hZ
  have hdikin' : ‖normalizedSymmMat A.mat ((A.mat + H) - A.mat)‖ ≤ r := by
    simpa [add_sub_cancel_left] using hdikin
  obtain ⟨_, hcone_lb, hcone_ub, _⟩ :=
    symm_psd_cone_dikin_birkhoff_bound (A.symm.add hH) A.pos A.symm hr_nn hr_lt1 hdikin'
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have h1r_ge0 : 0 ≤ 1 + r := add_nonneg zero_le_one hr_nn
  have hM1 : upperGauge (symmPSDCone n) ⟨A.mat + H, A.symm.add hH⟩ ⟨A.mat, A.symm⟩ ≤ 1 + r :=
    upperGauge_le_of_feasible _ _ _ ⟨h1r_ge0, hcone_ub⟩
  have hM2 : upperGauge (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩ ≤
      (1 - r)⁻¹ := by
    apply upperGauge_le_of_feasible
    refine ⟨(inv_pos.mpr h1r_pos).le, ?_⟩
    have hsc := (symmPSDCone n).smul_mem hcone_lb (inv_pos.mpr h1r_pos).le
    have hrew :
        (1 - r)⁻¹ • ((⟨A.mat + H, A.symm.add hH⟩ : SymmMatrix n) -
            (1 - r) • ⟨A.mat, A.symm⟩) =
          (1 - r)⁻¹ • (⟨A.mat + H, A.symm.add hH⟩ : SymmMatrix n) - ⟨A.mat, A.symm⟩ := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ h1r_pos.ne', one_smul]
    rwa [hrew] at hsc
  have hM_eq :
      upperGauge (symmPSDCone n) ⟨A.mat + H, A.symm.add hH⟩ ⟨A.mat, A.symm⟩ =
        maxEigenvalue hn hZ :=
    upperGauge_symmPSDCone_eq_maxEigenvalue hn hAH_pd.posSemidef A.pos
  have hm_eq :
      lowerGauge (symmPSDCone n) ⟨A.mat + H, A.symm.add hH⟩ ⟨A.mat, A.symm⟩ =
        minEigenvalue hn hZ :=
    lowerGauge_symmPSDCone_eq_minEigenvalue hn hAH_pd A.pos
  have hlmax : maxEigenvalue hn hZ ≤ 1 + r := by
    rw [← hM_eq]
    exact hM1
  have hlmin : 1 - r ≤ minEigenvalue hn hZ := by
    rw [← hm_eq]
    change 1 - r ≤ (upperGauge (symmPSDCone n) ⟨A.mat, A.symm⟩ ⟨A.mat + H, A.symm.add hH⟩)⁻¹
    have _ : Nontrivial (SymmMatrix n) := symmMatrix_nontrivial hn
    have hA_int := (posDef_iff_mem_interior_symmPSDCone A.symm).mp A.pos
    have hAH_int := (posDef_iff_mem_interior_symmPSDCone (A.symm.add hH)).mp hAH_pd
    have hpos := upperGauge_pos_of_mem_interior _ (symmPSDCone_salient n) hA_int hAH_int
    exact (le_inv_comm₀ hpos h1r_pos).mp hM2
  exact ⟨hlmax, hlmin⟩

end Bridge2

/-! ## Bridge 3 (`[3] ↔ [4]`): Dikin Radical Flatness & Core Coercivity -/

section Bridge3

open InfoGeometry.PureMath.SingularSymplecticDrazin
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge

/-- **Bridge 3 (`[3] ↔ [4]` — `dikin_radical_flatness_and_core_coercivity`)**:
On a finite-dimensional real normed space `V` with `S : SymplecticIndexTwoSplit ℝ V`,
connects `parabolic_symplectic_group` and `dikin_flat_along_radical` (`[4]`) with
`inDikinEllipsoid` (`[3]`):
1. `Φ(t) = parabolicSymplecticGroupHom S.toSymp (Multiplicative.ofAdd t)` preserves the
   core projection `Pcore (Φ(t) x) = Pcore x`, leaves the core quadratic form and `S.toSymp.stab`
   invariant, and satisfies `inDikinEllipsoid (pushHessian (Φ t) stab) (Φ t x) (Φ t y) ↔ inDikinEllipsoid stab x y`.
2. Radical directions `S.toSymp.M q = 0` lie flat in the Dikin seminorm (`stab q q = 0`,
   `inDikinEllipsoid stab x₀ (y + c • q) ↔ inDikinEllipsoid stab x₀ y`).
3. If `stab` is strictly positive on nonzero core vectors (`range Pcore`), then core
   directions admit a uniform positive-definite coercivity constant `c > 0` with
   `c * ‖v‖^2 ≤ stab v v`, bounding every core point in `inDikinEllipsoid stab x₀ (x₀ + v)`
   by `‖v‖ ≤ √(1 / c)`. -/
theorem dikin_radical_flatness_and_core_coercivity
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (S : SymplecticIndexTwoSplit ℝ V)
    (hcore : ∀ v ∈ LinearMap.range S.toSymp.Pcore, v ≠ 0 → 0 < S.toSymp.stab v v) :
    let Φ := fun t : ℝ => parabolicSymplecticGroupHom S.toSymp (Multiplicative.ofAdd t)
    let stabBilin : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := S.toSymp.ω.comp S.toSymp.M
    (∀ (t : ℝ) (x : V), S.toSymp.Pcore (Φ t x) = S.toSymp.Pcore x) ∧
    (∀ (t : ℝ) (x : V), S.toSymp.stab (S.toSymp.Pcore (Φ t x)) (S.toSymp.Pcore (Φ t x)) =
      S.toSymp.stab (S.toSymp.Pcore x) (S.toSymp.Pcore x)) ∧
    (∀ (t : ℝ) (x y : V),
      inDikinEllipsoid (pushHessian (Φ t) stabBilin) (Φ t x) (Φ t y) ↔
        inDikinEllipsoid stabBilin x y) ∧
    (∀ (x₀ y q : V) (c : ℝ), S.toSymp.M q = 0 →
      S.toSymp.stab q q = 0 ∧
      (inDikinEllipsoid stabBilin x₀ (y + c • q) ↔ inDikinEllipsoid stabBilin x₀ y)) ∧
    (∃ c : ℝ, 0 < c ∧
      (∀ v ∈ LinearMap.range S.toSymp.Pcore, c * ‖v‖ ^ 2 ≤ S.toSymp.stab v v) ∧
      (∀ x₀ v : V, v ∈ LinearMap.range S.toSymp.Pcore →
        inDikinEllipsoid stabBilin x₀ (x₀ + v) → ‖v‖ ≤ Real.sqrt (1 / c))) := by
  intro Φ stabBilin
  have hPcore_Phi : ∀ (t : ℝ) (x : V), S.toSymp.Pcore (Φ t x) = S.toSymp.Pcore x := by
    intro t x
    have hPN : S.toSymp.Pcore (S.toSymp.Nrad x) = 0 := by
      change (S.toSymp.Pcore.comp S.toSymp.Nrad) x = 0
      rw [show S.toSymp.Pcore.comp S.toSymp.Nrad =
          S.toSymp.Pcore.comp (S.toSymp.M.comp S.toSymp.Qrad) from rfl,
        ← LinearMap.comp_assoc, S.toSymp.Pcore_comp_M, LinearMap.comp_assoc,
        S.toSymp.Pcore_comp_Qrad, LinearMap.comp_zero, LinearMap.zero_apply]
    change S.toSymp.Pcore (x + t • S.toSymp.Nrad x) = S.toSymp.Pcore x
    rw [map_add, map_smul, hPN, smul_zero, add_zero]
  have hcore_quad : ∀ (t : ℝ) (x : V),
      S.toSymp.stab (S.toSymp.Pcore (Φ t x)) (S.toSymp.Pcore (Φ t x)) =
        S.toSymp.stab (S.toSymp.Pcore x) (S.toSymp.Pcore x) := by
    intro t x; rw [hPcore_Phi t x]
  have hdikin_inv : ∀ (t : ℝ) (x y : V),
      inDikinEllipsoid (pushHessian (Φ t) stabBilin) (Φ t x) (Φ t y) ↔
        inDikinEllipsoid stabBilin x y :=
    fun t x y => inDikinEllipsoid_affine_invariant (Φ t) stabBilin x y
  have hrad_flat : ∀ (x₀ y q : V) (c : ℝ), S.toSymp.M q = 0 →
      S.toSymp.stab q q = 0 ∧
      (inDikinEllipsoid stabBilin x₀ (y + c • q) ↔ inDikinEllipsoid stabBilin x₀ y) := by
    intro x₀ y q c hq
    have hqq : S.toSymp.stab q q = 0 := by
      change S.toSymp.ω (S.toSymp.M q) q = 0
      rw [hq, map_zero, LinearMap.zero_apply]
    have hshift : ∀ z : V, S.toSymp.stab (z + c • q) (z + c • q) = S.toSymp.stab z z :=
      fun z => (SymplecticIndex2Drazin.dikin_flat_along_radical S.toSymp 0 z q c 0 hq).1
    refine ⟨hqq, ?_⟩
    change S.toSymp.stab (y + c • q - x₀) (y + c • q - x₀) ≤ 1 ↔
      S.toSymp.stab (y - x₀) (y - x₀) ≤ 1
    rw [add_sub_right_comm, hshift (y - x₀)]
  have hcoerc : ∃ c : ℝ, 0 < c ∧
      (∀ v ∈ LinearMap.range S.toSymp.Pcore, c * ‖v‖ ^ 2 ≤ S.toSymp.stab v v) ∧
      (∀ x₀ v : V, v ∈ LinearMap.range S.toSymp.Pcore →
        inDikinEllipsoid stabBilin x₀ (x₀ + v) → ‖v‖ ≤ Real.sqrt (1 / c)) := by
    let Q : V → ℝ := fun v => stabBilin v v
    have hQ_cont : Continuous Q := by
      let B : V →ₗ[ℝ] (V →L[ℝ] ℝ) :=
        { toFun := fun u => (stabBilin u).toContinuousLinearMap
          map_add' := fun u₁ u₂ => by ext v; simp
          map_smul' := fun r u => by ext v; simp }
      exact B.toContinuousLinearMap.isBoundedBilinearMap.continuous.comp
        (continuous_id.prodMk continuous_id)
    by_cases hbot : ∃ u : V, u ∈ LinearMap.range S.toSymp.Pcore ∧ u ≠ 0
    · obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := hbot
      let sphereCore : Set V := (LinearMap.range S.toSymp.Pcore : Set V) ∩ Metric.sphere 0 1
      have hsphere_comp : IsCompact sphereCore :=
        (isCompact_sphere (0 : V) 1).inter_left
          (LinearMap.range S.toSymp.Pcore).isClosed_of_finiteDimensional
      have hsphere_ne : sphereCore.Nonempty := by
        refine ⟨‖u₀‖⁻¹ • u₀, ?_, ?_⟩
        · exact (LinearMap.range S.toSymp.Pcore).smul_mem _ hu₀_mem
        · have hn : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
          simp [norm_smul, inv_mul_cancel₀ hn.ne']
      obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hsphere_comp.exists_isMinOn hsphere_ne hQ_cont.continuousOn
      have hw₀_ne : w₀ ≠ 0 := by
        intro hw0
        have h1 : ‖w₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw₀_mem.2
        rw [hw0, norm_zero] at h1
        norm_num at h1
      have hc_pos : 0 < Q w₀ := hcore w₀ hw₀_mem.1 hw₀_ne
      have hbound : ∀ v ∈ LinearMap.range S.toSymp.Pcore, Q w₀ * ‖v‖ ^ 2 ≤ S.toSymp.stab v v := by
        intro v hv
        by_cases hv0 : v = 0
        · subst hv0
          change Q w₀ * ‖(0 : V)‖ ^ 2 ≤ stabBilin 0 0
          simp
        · have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
          let u : V := ‖v‖⁻¹ • v
          have hu_mem : u ∈ sphereCore := by
            refine ⟨(LinearMap.range S.toSymp.Pcore).smul_mem _ hv, ?_⟩
            simp [u, norm_smul, inv_mul_cancel₀ hv_norm.ne']
          have hmin : Q w₀ ≤ Q u := hw₀_min hu_mem
          have hQu : Q u = (‖v‖ ^ 2)⁻¹ * Q v := by
            dsimp [Q, u]
            simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
            ring
          rw [hQu] at hmin
          have hsq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_norm
          have hmul := mul_le_mul_of_nonneg_left hmin hsq_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul] at hmul
          change Q w₀ * ‖v‖ ^ 2 ≤ stabBilin v v
          simpa [mul_comm] using hmul
      refine ⟨Q w₀, hc_pos, hbound, fun x₀ v hv hd => ?_⟩
      have hle := hbound v hv
      have hd' : stabBilin v v ≤ 1 := by
        simpa [inDikinEllipsoid, add_sub_cancel_left] using hd
      change S.toSymp.stab v v ≤ 1 at hd'
      have hsq : ‖v‖ ^ 2 ≤ 1 / Q w₀ := (le_div_iff₀ hc_pos).mpr (by linarith)
      exact Real.le_sqrt_of_sq_le hsq
    · push Not at hbot
      refine ⟨1, zero_lt_one, fun v hv => ?_, fun x₀ v hv _ => ?_⟩
      · have hv0 : v = 0 := hbot v hv
        subst hv0
        change 1 * ‖(0 : V)‖ ^ 2 ≤ stabBilin 0 0
        simp
      · have hv0 : v = 0 := hbot v hv
        subst hv0
        simp
  exact ⟨hPcore_Phi, hcore_quad, hdikin_inv, hrad_flat, hcoerc⟩

end Bridge3

/-! ## Bridge 4 (`[4] ↔ [5]`): Symplectic Parabolic `Sp2` Embedding & Double-Bracket Unitary Invariance -/

section Bridge4

open InfoGeometry.PureMath.SingularSymplecticDrazin
open InfoGeometry.PureMath.SymplecticCocycleDoubleBracket
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Algebraic.OperatorModularForms

private def shearEnd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Module.End ℝ ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun p := (B *ᵥ p.2, 0)
  map_add' p q := Prod.ext (Matrix.mulVec_add B p.2 q.2) (add_zero 0).symm
  map_smul' r p := Prod.ext (Matrix.mulVec_smul B r p.2) (smul_zero r).symm

/-- Construct a `SymplecticIndex2Drazin ℝ ((Fin n → ℝ) × (Fin n → ℝ))` from any symmetric
real matrix `B` via the index-2 nilpotent block shear `M (x, y) = (B *ᵥ y, 0)` and the
canonical symplectic form `ω((x₁, y₁), (x₂, y₂)) = x₁ ⬝ᵥ y₂ - y₁ ⬝ᵥ x₂`. -/
def symmetricMatrixShearDrazin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ = B) :
    SymplecticIndex2Drazin ℝ ((Fin n → ℝ) × (Fin n → ℝ)) where
  M := shearEnd B
  MD := 0
  drazin :=
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk
      (LinearMap.ext fun p => by simp)
      (LinearMap.ext fun p => by simp)
      (LinearMap.ext fun p => by
        rw [mul_zero, LinearMap.zero_apply, pow_two]
        change (0 : (Fin n → ℝ) × (Fin n → ℝ)) = shearEnd B (shearEnd B p)
        simp [shearEnd]
        rfl)
  ω :=
    { toFun := fun p =>
        { toFun := fun q => p.1 ⬝ᵥ q.2 - p.2 ⬝ᵥ q.1
          map_add' := fun q₁ q₂ => by simp [dotProduct_add]; ring
          map_smul' := fun r q => by simp [dotProduct_smul]; ring }
      map_add' := fun p₁ p₂ => LinearMap.ext fun q => by
        change (p₁.1 + p₂.1) ⬝ᵥ q.2 - (p₁.2 + p₂.2) ⬝ᵥ q.1 =
          (p₁.1 ⬝ᵥ q.2 - p₁.2 ⬝ᵥ q.1) + (p₂.1 ⬝ᵥ q.2 - p₂.2 ⬝ᵥ q.1)
        simp only [add_dotProduct]; ring
      map_smul' := fun r p => LinearMap.ext fun q => by
        change (r • p.1) ⬝ᵥ q.2 - (r • p.2) ⬝ᵥ q.1 = r • (p.1 ⬝ᵥ q.2 - p.2 ⬝ᵥ q.1)
        simp only [smul_dotProduct, smul_eq_mul]; ring }
  ω_alt := fun p => by
    change p.1 ⬝ᵥ p.2 - p.2 ⬝ᵥ p.1 = 0
    rw [dotProduct_comm p.1 p.2, sub_self]
  ω_nondegenerate := fun p hp => by
    have hp1 : p.1 ⬝ᵥ p.1 = 0 := by
      have h := hp (0, p.1)
      change p.1 ⬝ᵥ p.1 - p.2 ⬝ᵥ 0 = 0 at h
      simpa using h
    have hp2 : p.2 ⬝ᵥ p.2 = 0 := by
      have h := hp (-p.2, 0)
      change p.1 ⬝ᵥ 0 - p.2 ⬝ᵥ (-p.2) = 0 at h
      simpa using h
    ext i
    · exact congrFun (dotProduct_self_eq_zero.mp hp1) i
    · exact congrFun (dotProduct_self_eq_zero.mp hp2) i
  ham := fun p q => by
    change ((B *ᵥ p.2) ⬝ᵥ q.2 - 0 ⬝ᵥ q.1) + (p.1 ⬝ᵥ 0 - p.2 ⬝ᵥ (B *ᵥ q.2)) = 0
    simp only [zero_dotProduct, dotProduct_zero, sub_zero]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB]
    ring

/-- **Bridge 4 (`[4] ↔ [5]` — `symplectic_parabolic_sp2_and_double_bracket`)**:
1. For any symmetric matrix `B : Matrix (Fin n) (Fin n) ℝ` (`star B = B`), the index-2
   parabolic symplectic group `parabolicSymplecticGroupHom (symmetricMatrixShearDrazin B hB)`
   acts on `(Fin n → ℝ) × (Fin n → ℝ)` identically to the `Sp2` parabolic shear
   homomorphism `parabolicShearHom B hB : Multiplicative ℝ →* Sp2 (Matrix (Fin n) (Fin n) ℝ)`
   with `(t ↦ [[1, t • B], [0, 1]])`.
2. For any unitary `U : unitary (Matrix (Fin n) (Fin n) ℂ)`, the diagonal embedding
   `unitaryToSp2Hom _ U : Sp2 (Matrix (Fin n) (Fin n) ℂ)` induces conjugation `Z ↦ U.1 * Z * U.1ᴴ`
   in `Sp2.mobius`, preserving the Cartan-orthogonal double-bracket trace structure
   (`double_bracket_cartan_orthogonal`, `double_bracket_field_unitary_equivariant`,
   and quadratic Casimir conservation). -/
theorem symplectic_parabolic_sp2_and_double_bracket {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : star B = B) (t : ℝ)
    (x y : Fin n → ℝ) (Z H ρ : Matrix (Fin n) (Fin n) ℂ)
    (U : unitary (Matrix (Fin n) (Fin n) ℂ)) (γ : ℝ) :
    let S := symmetricMatrixShearDrazin B hB
    let Φ := parabolicSymplecticGroupHom S (Multiplicative.ofAdd t)
    let gPar := parabolicShearHom B hB (Multiplicative.ofAdd t)
    let gU := unitaryToSp2Hom (Matrix (Fin n) (Fin n) ℂ) U
    (Φ (x, y) = (gPar.a *ᵥ x + gPar.b *ᵥ y, gPar.c *ᵥ x + gPar.d *ᵥ y)) ∧
    (Sp2.mobius gU Z (unitaryToUnit U) = U.1 * Z * U.1ᴴ) ∧
    (doubleBracketField (U.1 * H * U.1ᴴ) γ (U.1 * ρ * U.1ᴴ) =
      U.1 * doubleBracketField H γ ρ * U.1ᴴ) ∧
    (H.IsHermitian → ρ.IsHermitian →
      Matrix.trace ((doubleBracketSkewPart (U.1 * H * U.1ᴴ) (U.1 * ρ * U.1ᴴ))ᴴ *
        doubleBracketGradPart (U.1 * H * U.1ᴴ) γ (U.1 * ρ * U.1ᴴ)) = 0 ∧
      Matrix.trace (doubleBracketField (U.1 * H * U.1ᴴ) γ (U.1 * ρ * U.1ᴴ)) = 0 ∧
      Matrix.trace ((U.1 * ρ * U.1ᴴ) *
        doubleBracketField (U.1 * H * U.1ᴴ) γ (U.1 * ρ * U.1ᴴ)) = 0) := by
  intro S gPar_elem
  have _ := gPar_elem
  have hPhi :
      parabolicSymplecticGroupHom S (Multiplicative.ofAdd t) (x, y) =
        ((parabolicShearHom B hB (Multiplicative.ofAdd t)).a *ᵥ x +
            (parabolicShearHom B hB (Multiplicative.ofAdd t)).b *ᵥ y,
         (parabolicShearHom B hB (Multiplicative.ofAdd t)).c *ᵥ x +
            (parabolicShearHom B hB (Multiplicative.ofAdd t)).d *ᵥ y) := by
    have hQ : S.Qrad (x, y) = (x, y) := by
      change (x, y) - S.M (S.MD (x, y)) = (x, y)
      change (x, y) - S.M (0 : (Fin n → ℝ) × (Fin n → ℝ)) = (x, y)
      rw [map_zero, sub_zero]
    have hN : S.Nrad (x, y) = (B *ᵥ y, 0) := by
      change S.M (S.Qrad (x, y)) = (B *ᵥ y, 0)
      rw [hQ]
      rfl
    change (x, y) + t • S.Nrad (x, y) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + (t • B) *ᵥ y,
       (0 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y)
    rw [hN]
    ext i <;> simp [Matrix.smul_mulVec]
  have hU1 : U.1ᴴ * U.1 = 1 := (Unitary.mem_iff.mp U.2).1
  have hmob : Sp2.mobius (unitaryToSp2Hom (Matrix (Fin n) (Fin n) ℂ) U) Z (unitaryToUnit U) =
      U.1 * Z * U.1ᴴ :=
    (unitary_diag_sp2_mobius_and_im U Z).2.1
  have heqiv : doubleBracketField (U.1 * H * U.1ᴴ) γ (U.1 * ρ * U.1ᴴ) =
      U.1 * doubleBracketField H γ ρ * U.1ᴴ :=
    double_bracket_field_unitary_equivariant H ρ U.1 γ hU1
  refine ⟨hPhi, hmob, heqiv, fun hH hρ => ?_⟩
  have hHU : (U.1 * H * U.1ᴴ).IsHermitian := by
    change (U.1 * H * U.1ᴴ)ᴴ = U.1 * H * U.1ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hH.eq, Matrix.mul_assoc]
  have hρU : (U.1 * ρ * U.1ᴴ).IsHermitian := by
    change (U.1 * ρ * U.1ᴴ)ᴴ = U.1 * ρ * U.1ᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.eq, Matrix.mul_assoc]
  exact ⟨double_bracket_cartan_orthogonal γ hHU hρU,
    trace_double_bracket_field_eq_zero _ γ _,
    trace_mul_double_bracket_field_eq_zero _ γ _⟩

end Bridge4

/-! ## Bridge 5 (`[5] ↔ [6]`): `Sp2(ℤ)` Anharmonic `A₃ / S₃` Moduli & Weil–Braid Gaudin Covariance -/

section Bridge5

open InfoGeometry.PureMath.SymplecticCocycleDoubleBracket
open InfoGeometry.PureMath.PolygonModuliPentagon
open InfoGeometry.PureMath.ConfluentKZGaudinPotential
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Geometry.AnharmonicPunctures
open InfoGeometry.Geometry.ModuliM04BranchedCover

/-- Group isomorphism `Sp2 ℤ ≃* SL(2, ℤ)` (`Matrix.SpecialLinearGroup (Fin 2) ℤ`). -/
def sp2IntEquivSL2Int : Sp2 ℤ ≃* Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun g :=
    ⟨!![g.a, g.b; g.c, g.d], by
      rw [Matrix.det_fin_two]
      exact g.h_ad_bc⟩
  invFun g :=
    { a := g.1 0 0
      b := g.1 0 1
      c := g.1 1 0
      d := g.1 1 1
      h_ac := by simp [mul_comm]
      h_bd := by simp [mul_comm]
      h_ad_cb := by
        have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
          rw [← Matrix.det_fin_two]; exact g.det_coe
        simpa [mul_comm] using hd
      h_ab := by simp [mul_comm]
      h_cd := by simp [mul_comm]
      h_ad_bc := by
        have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
          rw [← Matrix.det_fin_two]; exact g.det_coe
        exact hd }
  left_inv g := by ext <;> rfl
  right_inv g := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' g h := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (change _ = (!![g.a, g.b; g.c, g.d] * !![h.a, h.b; h.c, h.d]) _ _
       simp [Matrix.mul_apply, Fin.sum_univ_two]
       rfl)

/-- `Sp2 ℤ` element realizing `modularT * modularS = !![1, -1; 1, 0]` (`cycle3` generator). -/
def sp2Cycle3 : Sp2 ℤ where
  a := 1
  b := -1
  c := 1
  d := 0
  h_ac := by norm_num
  h_bd := by norm_num
  h_ad_cb := by norm_num
  h_ab := by norm_num
  h_cd := by norm_num
  h_ad_bc := by norm_num

/-- `GL₂(ℤ)` matrix realizing `exchange` (`z ↦ 1 - z`). -/
def gl2Exchange : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := !![(-1 : ℤ), 1; 0, 1]
  inv := !![(-1 : ℤ), 1; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- `GL₂(ℤ)` matrix realizing `inversion` (`z ↦ z⁻¹`). -/
def gl2Inversion : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := !![(0 : ℤ), 1; 1, 0]
  inv := !![(0 : ℤ), 1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Cast a `GL₂(ℤ)` element to `GL₂(ℂ)` to apply `mobiusGL2`. -/
def gl2IntToComplex (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Units.map (RingHom.mapMatrix (Int.castRingHom ℂ)).toMonoidHom g

/-- **Bridge 5a (`[5] ↔ [6]` — `sp2_anharmonic_moduli_bridge`)**:
1. `sp2Cycle3 ∈ Sp2 ℤ` (corresponding to `modularT * modularS ∈ SL₂(ℤ)`) has order 3 projectively
   (`(sp2Cycle3 ^ 3) = -1` in `SL₂(ℤ)`), acts on `Punctured` via `mobiusGL2` as `cycle3`,
   and leaves `jInvariant` invariant.
2. `gl2Exchange, gl2Inversion ∈ GL₂(ℤ)` have determinant `-1`, satisfy the Coxeter relations
   `gl2Exchange^2 = 1`, `gl2Inversion^2 = 1`, `gl2Exchange * gl2Inversion = modularT * modularS`,
   act on `Punctured` via `mobiusGL2` as `exchange` and `inversion`, and
   `cross_ratio_pgl2_invariant` realizes the `S₄ → S₃` permutations (`z₁ ↔ z₂` gives `inversion`,
   `z₂ ↔ z₃` gives `exchange`, `(z₁, z₂, z₃)` gives `cycle3`). -/
theorem sp2_anharmonic_moduli_bridge (z : Punctured)
    (z₁ z₂ z₃ z₄ : ℂ) (h13 : z₁ ≠ z₃) (h14 : z₁ ≠ z₄)
    (h23 : z₂ ≠ z₃) (h24 : z₂ ≠ z₄) :
    (sp2IntEquivSL2Int sp2Cycle3 = modularT * modularS) ∧
    ((sp2IntEquivSL2Int sp2Cycle3 : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = -1) ∧
    (mobiusGL2 (gl2IntToComplex (sp2IntEquivSL2Int sp2Cycle3 : Matrix.SpecialLinearGroup (Fin 2) ℤ)) z.1 =
      (cycle3 z).1) ∧
    (jInvariant (cycle3 z) = jInvariant z) ∧
    (gl2Exchange.1.det = -1 ∧ gl2Inversion.1.det = -1) ∧
    (gl2Exchange * gl2Exchange = 1 ∧ gl2Inversion * gl2Inversion = 1 ∧
      (gl2Exchange.1 * gl2Inversion.1 =
        ((modularT * modularS : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ))) ∧
    (mobiusGL2 (gl2IntToComplex gl2Exchange) z.1 = (exchange z).1 ∧
      mobiusGL2 (gl2IntToComplex gl2Inversion) z.1 = (inversion z).1 ∧
      jInvariant (exchange z) = jInvariant z ∧
      jInvariant (inversion z) = jInvariant z) ∧
    (crossRatio z₂ z₁ z₃ z₄ = (crossRatio z₁ z₂ z₃ z₄)⁻¹ ∧
      crossRatio z₁ z₃ z₂ z₄ = 1 - crossRatio z₁ z₂ z₃ z₄ ∧
      crossRatio z₂ z₃ z₁ z₄ = 1 - (crossRatio z₁ z₂ z₃ z₄)⁻¹) := by
  have hcyc_eq : sp2IntEquivSL2Int sp2Cycle3 = modularT * modularS := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hcyc_mat :
      (sp2IntEquivSL2Int sp2Cycle3 : Matrix (Fin 2) (Fin 2) ℤ) = !![(1 : ℤ), -1; 1, 0] := rfl
  have hcyc_cube : (sp2IntEquivSL2Int sp2Cycle3 : Matrix (Fin 2) (Fin 2) ℤ) ^ 3 = -1 := by
    rw [hcyc_mat, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hcyc_mob :
      mobiusGL2 (gl2IntToComplex (sp2IntEquivSL2Int sp2Cycle3 : Matrix.SpecialLinearGroup (Fin 2) ℤ)) z.1 =
        (cycle3 z).1 := by
    have h0 : z.1 ≠ 0 := z.2.1
    change (((sp2IntEquivSL2Int sp2Cycle3 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ) * z.1 +
        ((sp2IntEquivSL2Int sp2Cycle3 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)) /
      (((sp2IntEquivSL2Int sp2Cycle3 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * z.1 +
        ((sp2IntEquivSL2Int sp2Cycle3 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) = 1 - z.1⁻¹
    rw [hcyc_mat]
    norm_num
    field_simp [h0]
    ring
  have hdet_ex : gl2Exchange.1.det = -1 := by
    norm_num [gl2Exchange, Matrix.det_fin_two]
  have hdet_inv : gl2Inversion.1.det = -1 := by
    norm_num [gl2Inversion, Matrix.det_fin_two]
  have hex_sq : gl2Exchange * gl2Exchange = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hinv_sq : gl2Inversion * gl2Inversion = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hprod_cyc :
      gl2Exchange.1 * gl2Inversion.1 =
        ((modularT * modularS : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [← hcyc_eq, hcyc_mat]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hex_mob : mobiusGL2 (gl2IntToComplex gl2Exchange) z.1 = (exchange z).1 := by
    change ((((-1 : ℤ) : ℂ) * z.1 + ((1 : ℤ) : ℂ)) / (((0 : ℤ) : ℂ) * z.1 + ((1 : ℤ) : ℂ))) =
      1 - z.1
    norm_num
    ring
  have hinv_mob : mobiusGL2 (gl2IntToComplex gl2Inversion) z.1 = (inversion z).1 := by
    change ((((0 : ℤ) : ℂ) * z.1 + ((1 : ℤ) : ℂ)) / (((1 : ℤ) : ℂ) * z.1 + ((0 : ℤ) : ℂ))) =
      z.1⁻¹
    norm_num
  have hcr1 : crossRatio z₂ z₁ z₃ z₄ = (crossRatio z₁ z₂ z₃ z₄)⁻¹ := by
    have h13' : z₁ - z₃ ≠ 0 := sub_ne_zero.mpr h13
    have h24' : z₂ - z₄ ≠ 0 := sub_ne_zero.mpr h24
    have h14' : z₁ - z₄ ≠ 0 := sub_ne_zero.mpr h14
    have h23' : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
    unfold crossRatio
    field_simp [h13', h24', h14', h23']
  have hcr2 : crossRatio z₁ z₃ z₂ z₄ = 1 - crossRatio z₁ z₂ z₃ z₄ := by
    have h14' : z₁ - z₄ ≠ 0 := sub_ne_zero.mpr h14
    have h23' : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
    have h32' : z₃ - z₂ ≠ 0 := sub_ne_zero.mpr h23.symm
    unfold crossRatio
    field_simp [h14', h23', h32']
    ring
  have hcr3 : crossRatio z₂ z₃ z₁ z₄ = 1 - (crossRatio z₁ z₂ z₃ z₄)⁻¹ := by
    have h13' : z₁ - z₃ ≠ 0 := sub_ne_zero.mpr h13
    have h24' : z₂ - z₄ ≠ 0 := sub_ne_zero.mpr h24
    have h31' : z₃ - z₁ ≠ 0 := sub_ne_zero.mpr h13.symm
    unfold crossRatio
    field_simp [h13', h24', h31']
    ring
  exact ⟨hcyc_eq, hcyc_cube, hcyc_mob, jInvariant_cycle3 z, ⟨hdet_ex, hdet_inv⟩,
    ⟨hex_sq, hinv_sq, hprod_cyc⟩,
    ⟨hex_mob, hinv_mob, jInvariant_exchange z, jInvariant_inversion z⟩,
    ⟨hcr1, hcr2, hcr3⟩⟩

/-- Swap permutation on `Fin 2 × Fin 2 × Fin 2` exchanging tensor sites `a` and `b`. -/
def permCube (a b : Fin 3) : Equiv.Perm (Fin 2 × Fin 2 × Fin 2) :=
  match a, b with
  | 0, 1 => ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
  | 1, 0 => ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
  | 0, 2 => ⟨fun p => (p.2.2, p.2.1, p.1), fun p => (p.2.2, p.2.1, p.1), fun _ => rfl, fun _ => rfl⟩
  | 2, 0 => ⟨fun p => (p.2.2, p.2.1, p.1), fun p => (p.2.2, p.2.1, p.1), fun _ => rfl, fun _ => rfl⟩
  | 1, 2 => ⟨fun p => (p.1, p.2.2, p.2.1), fun p => (p.1, p.2.2, p.2.1), fun _ => rfl, fun _ => rfl⟩
  | 2, 1 => ⟨fun p => (p.1, p.2.2, p.2.1), fun p => (p.1, p.2.2, p.2.1), fun _ => rfl, fun _ => rfl⟩
  | _, _ => Equiv.refl _

/-- Permutation matrix on `Matrix (Fin 8) (Fin 8) ℂ` swapping tensor factors `a` and `b`. -/
def swapMat3 (a b : Fin 3) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun r c =>
    if fin8EquivFin2Cube.symm r = permCube a b (fin8EquivFin2Cube.symm c) then 1 else 0

private lemma site0_mul_site1 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp 0 A * siteOp 1 B = tensor3 A B 1 := by
  simp [siteOp, tensor3_mul]

private lemma site0_mul_site2 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp 0 A * siteOp 2 B = tensor3 A 1 B := by
  simp [siteOp, tensor3_mul]

private lemma site1_mul_site0 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp 1 A * siteOp 0 B = tensor3 B A 1 := by
  simp [siteOp, tensor3_mul]

private lemma site1_mul_site2 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp 1 A * siteOp 2 B = tensor3 1 A B := by
  simp [siteOp, tensor3_mul]

private lemma site2_mul_site0 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp 2 A * siteOp 0 B = tensor3 B 1 A := by
  simp [siteOp, tensor3_mul]

private lemma site2_mul_site1 (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp 2 A * siteOp 1 B = tensor3 1 B A := by
  simp [siteOp, tensor3_mul]

private lemma sl2_swap2 (r0 r1 c0 c1 : Fin 2) :
    sl2H r0 c0 * sl2H r1 c1 + (1 / 2 : ℂ) * (sl2E r0 c0 * sl2F r1 c1 +
        sl2F r0 c0 * sl2E r1 c1) =
      (1 / 2 : ℂ) * (if r0 = c1 ∧ r1 = c0 then 1 else 0) -
        (1 / 4 : ℂ) * (if r0 = c0 ∧ r1 = c1 then 1 else 0) := by
  fin_cases r0 <;> fin_cases r1 <;> fin_cases c0 <;> fin_cases c1 <;>
    norm_num [sl2H, sl2E, sl2F]

private lemma sl2_swap2_comm (r0 r1 c0 c1 : Fin 2) :
    sl2H r0 c0 * sl2H r1 c1 + (1 / 2 : ℂ) * (sl2F r0 c0 * sl2E r1 c1 +
        sl2E r0 c0 * sl2F r1 c1) =
      (1 / 2 : ℂ) * (if r0 = c1 ∧ r1 = c0 then 1 else 0) -
        (1 / 4 : ℂ) * (if r0 = c0 ∧ r1 = c1 then 1 else 0) := by
  simpa [add_comm] using sl2_swap2 r0 r1 c0 c1

lemma sl2_casimir_pair_eq_swap (a b : Fin 3) (hab : a ≠ b) :
    sl2CasimirPair a b =
      (1 / 2 : ℂ) • swapMat3 a b - (1 / 4 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  ext r c
  rcases hr : fin8EquivFin2Cube.symm r with ⟨r0, r1, r2⟩
  rcases hc : fin8EquivFin2Cube.symm c with ⟨c0, c1, c2⟩
  have hr' : r = fin8EquivFin2Cube (r0, r1, r2) := by rw [← hr, Equiv.apply_symm_apply]
  have hc' : c = fin8EquivFin2Cube (c0, c1, c2) := by rw [← hc, Equiv.apply_symm_apply]
  subst hr' hc'
  have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a
  have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) b
  rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl
  · exact (hab rfl).elim
  · simp only [sl2CasimirPair, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      site0_mul_site1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, tensor3_apply, swapMat3, permCube]
    by_cases h2 : r2 = c2
    · subst h2
      simpa [mul_ite, mul_one, mul_zero, ite_and, Prod.mk.injEq, and_assoc] using
        sl2_swap2 r0 r1 c0 c1
    · have hfin : fin8EquivFin2Cube (r0, r1, r2) ≠ fin8EquivFin2Cube (c0, c1, c2) := fun h =>
        h2 (congrArg (fun x => x.2.2) (fin8EquivFin2Cube.injective h))
      simp [h2, hfin]
  · simp only [sl2CasimirPair, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
      site0_mul_site2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, tensor3_apply, swapMat3, permCube]
    by_cases h1 : r1 = c1
    · subst h1
      simpa [mul_ite, mul_one, mul_zero, ite_and, Prod.mk.injEq, and_assoc] using
        sl2_swap2 r0 r2 c0 c2
    · have hfin : fin8EquivFin2Cube (r0, r1, r2) ≠ fin8EquivFin2Cube (c0, c1, c2) := fun h =>
        h1 (congrArg (fun x => x.2.1) (fin8EquivFin2Cube.injective h))
      simp [h1, hfin]
  · simp only [sl2CasimirPair, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      site1_mul_site0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, tensor3_apply, swapMat3, permCube]
    by_cases h2 : r2 = c2
    · subst h2
      simpa [mul_ite, mul_one, mul_zero, ite_and, Prod.mk.injEq, and_assoc] using
        sl2_swap2_comm r0 r1 c0 c1
    · have hfin : fin8EquivFin2Cube (r0, r1, r2) ≠ fin8EquivFin2Cube (c0, c1, c2) := fun h =>
        h2 (congrArg (fun x => x.2.2) (fin8EquivFin2Cube.injective h))
      simp [h2, hfin]
  · exact (hab rfl).elim
  · simp only [sl2CasimirPair, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte,
      site1_mul_site2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, tensor3_apply, swapMat3, permCube]
    by_cases h0 : r0 = c0
    · subst h0
      simpa [mul_ite, mul_one, mul_zero, ite_and, Prod.mk.injEq, and_assoc] using
        sl2_swap2 r1 r2 c1 c2
    · have hfin : fin8EquivFin2Cube (r0, r1, r2) ≠ fin8EquivFin2Cube (c0, c1, c2) := fun h =>
        h0 (congrArg (fun x => x.1) (fin8EquivFin2Cube.injective h))
      simp [h0, hfin]
  · simp only [sl2CasimirPair, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      site2_mul_site0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, tensor3_apply, swapMat3, permCube]
    by_cases h1 : r1 = c1
    · subst h1
      simpa [mul_ite, mul_one, mul_zero, ite_and, Prod.mk.injEq, and_assoc] using
        sl2_swap2_comm r0 r2 c0 c2
    · have hfin : fin8EquivFin2Cube (r0, r1, r2) ≠ fin8EquivFin2Cube (c0, c1, c2) := fun h =>
        h1 (congrArg (fun x => x.2.1) (fin8EquivFin2Cube.injective h))
      simp [h1, hfin]
  · simp only [sl2CasimirPair, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
      site2_mul_site1, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, tensor3_apply, swapMat3, permCube]
    by_cases h0 : r0 = c0
    · subst h0
      simpa [mul_ite, mul_one, mul_zero, ite_and, Prod.mk.injEq, and_assoc] using
        sl2_swap2_comm r1 r2 c1 c2
    · have hfin : fin8EquivFin2Cube (r0, r1, r2) ≠ fin8EquivFin2Cube (c0, c1, c2) := fun h =>
        h0 (congrArg (fun x => x.1) (fin8EquivFin2Cube.injective h))
      simp [h0, hfin]
  · exact (hab rfl).elim

private lemma tensor3_conjTranspose (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (tensor3 A B C)ᴴ = tensor3 Aᴴ Bᴴ Cᴴ := by
  ext r c
  rcases hr : fin8EquivFin2Cube.symm r with ⟨r0, r1, r2⟩
  rcases hc : fin8EquivFin2Cube.symm c with ⟨c0, c1, c2⟩
  have hr' : r = fin8EquivFin2Cube (r0, r1, r2) := by rw [← hr, Equiv.apply_symm_apply]
  have hc' : c = fin8EquivFin2Cube (c0, c1, c2) := by rw [← hc, Equiv.apply_symm_apply]
  subst hr' hc'
  simp only [Matrix.conjTranspose_apply, tensor3_apply, star_mul]
  ring

private lemma tensor3_diag_permCube (U : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 3)
    (p q : Fin 2 × Fin 2 × Fin 2) :
    tensor3 U U U (fin8EquivFin2Cube p) (fin8EquivFin2Cube (permCube a b q)) =
      tensor3 U U U (fin8EquivFin2Cube (permCube a b p)) (fin8EquivFin2Cube q) := by
  rcases p with ⟨p0, p1, p2⟩
  rcases q with ⟨q0, q1, q2⟩
  have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a
  have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) b
  rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl
  · simp only [permCube, Equiv.refl_apply, tensor3_apply]
  · simp only [permCube, Equiv.coe_fn_mk, tensor3_apply]
    rw [mul_comm (U p0 q1) (U p1 q0)]
  · simp only [permCube, Equiv.coe_fn_mk, tensor3_apply]
    rw [mul_comm (U p0 q2 * U p1 q1) (U p2 q0), mul_comm (U p0 q2) (U p1 q1), ← mul_assoc]
  · simp only [permCube, Equiv.coe_fn_mk, tensor3_apply]
    rw [mul_comm (U p0 q1) (U p1 q0)]
  · simp only [permCube, Equiv.refl_apply, tensor3_apply]
  · simp only [permCube, Equiv.coe_fn_mk, tensor3_apply]
    rw [mul_assoc, mul_comm (U p1 q2) (U p2 q1), ← mul_assoc]
  · simp only [permCube, Equiv.coe_fn_mk, tensor3_apply]
    rw [mul_comm (U p0 q2 * U p1 q1) (U p2 q0), mul_comm (U p0 q2) (U p1 q1), ← mul_assoc]
  · simp only [permCube, Equiv.coe_fn_mk, tensor3_apply]
    rw [mul_assoc, mul_comm (U p1 q2) (U p2 q1), ← mul_assoc]
  · simp only [permCube, Equiv.refl_apply, tensor3_apply]

private lemma permCube_symm_eq (a b : Fin 3) (p q : Fin 2 × Fin 2 × Fin 2) :
    (permCube a b p = q) ↔ (p = permCube a b q) := by
  rcases p with ⟨p1, p2, p3⟩
  rcases q with ⟨q1, q2, q3⟩
  fin_cases a <;> fin_cases b <;> simp [permCube, Prod.mk.injEq] <;> tauto

private lemma tensor3_comm_swapMat3 (U : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 3) :
    tensor3 U U U * swapMat3 a b = swapMat3 a b * tensor3 U U U := by
  ext r c
  rcases hr : fin8EquivFin2Cube.symm r with ⟨r0, r1, r2⟩
  rcases hc : fin8EquivFin2Cube.symm c with ⟨c0, c1, c2⟩
  have hr' : r = fin8EquivFin2Cube (r0, r1, r2) := by rw [← hr, Equiv.apply_symm_apply]
  have hc' : c = fin8EquivFin2Cube (c0, c1, c2) := by rw [← hc, Equiv.apply_symm_apply]
  subst hr' hc'
  simp only [Matrix.mul_apply, ← Equiv.sum_comp fin8EquivFin2Cube, swapMat3, Matrix.of_apply,
    Equiv.symm_apply_apply]
  have hl : (∑ x : Fin 2 × Fin 2 × Fin 2,
      tensor3 U U U (fin8EquivFin2Cube (r0, r1, r2)) (fin8EquivFin2Cube x) *
        (if x = permCube a b (c0, c1, c2) then (1 : ℂ) else 0)) =
      tensor3 U U U (fin8EquivFin2Cube (r0, r1, r2))
        (fin8EquivFin2Cube (permCube a b (c0, c1, c2))) := by
    calc (∑ x : Fin 2 × Fin 2 × Fin 2,
          tensor3 U U U (fin8EquivFin2Cube (r0, r1, r2)) (fin8EquivFin2Cube x) *
            (if x = permCube a b (c0, c1, c2) then (1 : ℂ) else 0))
        = ∑ x : Fin 2 × Fin 2 × Fin 2,
            (if x = permCube a b (c0, c1, c2) then
              tensor3 U U U (fin8EquivFin2Cube (r0, r1, r2)) (fin8EquivFin2Cube x) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> simp
      _ = tensor3 U U U (fin8EquivFin2Cube (r0, r1, r2))
            (fin8EquivFin2Cube (permCube a b (c0, c1, c2))) := by
          simp
  have hrsum : (∑ x : Fin 2 × Fin 2 × Fin 2,
      (if (r0, r1, r2) = permCube a b x then (1 : ℂ) else 0) *
        tensor3 U U U (fin8EquivFin2Cube x) (fin8EquivFin2Cube (c0, c1, c2))) =
      tensor3 U U U (fin8EquivFin2Cube (permCube a b (r0, r1, r2)))
        (fin8EquivFin2Cube (c0, c1, c2)) := by
    have hrewrite : ∀ x : Fin 2 × Fin 2 × Fin 2,
        ((if (r0, r1, r2) = permCube a b x then (1 : ℂ) else 0) *
          tensor3 U U U (fin8EquivFin2Cube x) (fin8EquivFin2Cube (c0, c1, c2))) =
        (if x = permCube a b (r0, r1, r2) then
          tensor3 U U U (fin8EquivFin2Cube x) (fin8EquivFin2Cube (c0, c1, c2)) else 0) := by
      intro x
      by_cases hx : (r0, r1, r2) = permCube a b x
      · have hx' : x = permCube a b (r0, r1, r2) := by
          rw [eq_comm, permCube_symm_eq] at hx; exact hx
        split_ifs
        exact one_mul _
      · have hx' : x ≠ permCube a b (r0, r1, r2) := by
          intro h; apply hx; rw [h, ← permCube_symm_eq]
        split_ifs
        exact zero_mul _
    calc (∑ x : Fin 2 × Fin 2 × Fin 2,
          (if (r0, r1, r2) = permCube a b x then (1 : ℂ) else 0) *
            tensor3 U U U (fin8EquivFin2Cube x) (fin8EquivFin2Cube (c0, c1, c2)))
        = ∑ x : Fin 2 × Fin 2 × Fin 2,
            (if x = permCube a b (r0, r1, r2) then
              tensor3 U U U (fin8EquivFin2Cube x) (fin8EquivFin2Cube (c0, c1, c2)) else 0) :=
          Finset.sum_congr rfl fun x _ => hrewrite x
      _ = tensor3 U U U (fin8EquivFin2Cube (permCube a b (r0, r1, r2)))
            (fin8EquivFin2Cube (c0, c1, c2)) := by
          simp
  rw [hl, hrsum]
  exact tensor3_diag_permCube U a b (r0, r1, r2) (c0, c1, c2)

/-- **Bridge 5b (`[5] ↔ [6]` — `unitary_tensor3_gaudin_covariance`)**:
For ANY `2 × 2` unitary matrix `U : Matrix (Fin 2) (Fin 2) ℂ` (`U * Uᴴ = 1`), the diagonal
tensor product `tensor3 U U U` conjugates every `sl₂(ℂ)⊗³` Casimir pair `sl2CasimirPair a b`
covariantly (`(tensor3 U U U) * R_{ab} * (tensor3 U U U)ᴴ = R_{ab}`) and hence commutes
with `gaudinOperatorFamily z a` for all punctures `z : Fin 3 → ℂ`.
In particular, both finite Weil/Fourier generators `weilSMat2 (1 / Real.sqrt 2)` and
`weilTMat2` (whose `unitaryToSp2Hom` images lie in `Sp2 (Matrix (Fin 2) (Fin 2) ℂ)`)
commute with `gaudinOperatorFamily z a`! -/
theorem unitary_tensor3_gaudin_covariance
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * Uᴴ = 1)
    (z : Fin 3 → ℂ) (a b : Fin 3) :
    let U3 := tensor3 U U U
    (U3 * U3ᴴ = 1) ∧
    (U3 * sl2CasimirPair a b * U3ᴴ = sl2CasimirPair a b) ∧
    (U3 * sl2BraidResidues.residue a b = sl2BraidResidues.residue a b * U3) ∧
    (U3 * gaudinOperatorFamily z a = gaudinOperatorFamily z a * U3) := by
  intro U3
  have hU3_unit : U3 * U3ᴴ = 1 := by
    dsimp [U3]
    rw [tensor3_conjTranspose, tensor3_mul, hU, tensor3_one]
  have hcas_conj : U3 * sl2CasimirPair a b * U3ᴴ = sl2CasimirPair a b := by
    by_cases hab : a = b
    · subst hab
      simp [sl2CasimirPair]
    · rw [sl2_casimir_pair_eq_swap a b hab, mul_sub, sub_mul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hU3_unit,
        tensor3_comm_swapMat3 U a b, mul_assoc, hU3_unit, mul_one]
  have hcas_comm : U3 * sl2BraidResidues.residue a b = sl2BraidResidues.residue a b * U3 := by
    change U3 * sl2CasimirPair a b = sl2CasimirPair a b * U3
    calc U3 * sl2CasimirPair a b
        = (U3 * sl2CasimirPair a b) * (U3ᴴ * U3) := by
          have hU' : Uᴴ * U = 1 := _root_.mul_eq_one_comm.mp hU
          have hU3' : U3ᴴ * U3 = 1 := by
            dsimp [U3]
            rw [tensor3_conjTranspose, tensor3_mul, hU', tensor3_one]
          rw [hU3', mul_one]
      _ = (U3 * sl2CasimirPair a b * U3ᴴ) * U3 := by simp only [mul_assoc]
      _ = sl2CasimirPair a b * U3 := by rw [hcas_conj]
  have hgaud_comm : U3 * gaudinOperatorFamily z a = gaudinOperatorFamily z a * U3 := by
    have hres : ∀ c : Fin 3, U3 * sl2CasimirPair a c = sl2CasimirPair a c * U3 := by
      intro c
      by_cases hac : a = c
      · subst hac; simp [sl2CasimirPair]
      · have hconj : U3 * sl2CasimirPair a c * U3ᴴ = sl2CasimirPair a c := by
          rw [sl2_casimir_pair_eq_swap a c hac, mul_sub, sub_mul,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hU3_unit,
            tensor3_comm_swapMat3 U a c, mul_assoc, hU3_unit, mul_one]
        calc U3 * sl2CasimirPair a c
            = (U3 * sl2CasimirPair a c) * (U3ᴴ * U3) := by
              have hU' : Uᴴ * U = 1 := _root_.mul_eq_one_comm.mp hU
              have hU3' : U3ᴴ * U3 = 1 := by
                dsimp [U3]
                rw [tensor3_conjTranspose, tensor3_mul, hU', tensor3_one]
              rw [hU3', mul_one]
          _ = (U3 * sl2CasimirPair a c * U3ᴴ) * U3 := by simp only [mul_assoc]
          _ = sl2CasimirPair a c * U3 := by rw [hconj]
    unfold gaudinOperatorFamily
      InfoGeometry.Canonical.MajoranaGaudinArnoldBridge.gaudinHamiltonian
    simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    exact hres c
  exact ⟨hU3_unit, hcas_conj, hcas_comm, hgaud_comm⟩

/-- Specialization of `unitary_tensor3_gaudin_covariance` to the concrete finite Weil/Fourier
unitary generators `weilSMat2 ((1 / Real.sqrt 2 : ℝ) : ℂ)` and `weilTMat2`. -/
theorem weil_generators_commute_with_gaudin (z : Fin 3 → ℂ) (a b : Fin 3) :
    let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let U_S := tensor3 (weilSMat2 c) (weilSMat2 c) (weilSMat2 c)
    let U_T := tensor3 weilTMat2 weilTMat2 weilTMat2
    (U_S * sl2CasimirPair a b * U_Sᴴ = sl2CasimirPair a b) ∧
    (U_S * gaudinOperatorFamily z a = gaudinOperatorFamily z a * U_S) ∧
    (U_T * sl2CasimirPair a b * U_Tᴴ = sl2CasimirPair a b) ∧
    (U_T * gaudinOperatorFamily z a = gaudinOperatorFamily z a * U_T) := by
  intro c U_S U_T
  have hc_unit : star c * c * 2 = 1 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) * 2 = 1 := by
      calc (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) * 2
          = 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 2 / 2 := by rw [hsq]
        _ = 1 := div_self (by norm_num)
    have hcast : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by
      exact_mod_cast hr
    simpa [c, Complex.star_def, Complex.conj_ofReal] using hcast
  have hS_unit : weilSMat2 c * (weilSMat2 c)ᴴ = 1 :=
    _root_.mul_eq_one_comm.mp (weil_s_mat2_unitary c hc_unit)
  have hT_unit : weilTMat2 * weilTMat2ᴴ = 1 :=
    _root_.mul_eq_one_comm.mp weil_t_mat2_unitary
  have hS := unitary_tensor3_gaudin_covariance (weilSMat2 c) hS_unit z a b
  have hT := unitary_tensor3_gaudin_covariance weilTMat2 hT_unit z a b
  exact ⟨hS.2.1, hS.2.2.2, hT.2.1, hT.2.2.2⟩

end Bridge5

/-! ## Bridge 6 (`[1] ↔ [7]`): Involution Twisted-Commutant Descent & `Qsplit d` ↔ `standardHyperbolicGram d` Isometry -/

section Bridge6

open InfoGeometry.PureMath.TripotentCliffordKrein
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.Tripotent5FrameDynamics
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.KleinBottleTwistedCommutantBridge
open InfoGeometry.Topology.KleinRealOperatorDescent
open KleinBrillouinBase KleinBottleOrbitQuotient
open InfoGeometry.Algebraic.GeneralizedNarainLattice
open InfoGeometry.CliffordTower

private noncomputable def splitSpaceToFinProd (d : ℕ) :
    SplitSpace d ≃ₗ[ℝ] (Fin d → ℝ × ℝ) :=
  Nat.rec
    (motive := fun n => SplitSpace n ≃ₗ[ℝ] (Fin n → ℝ × ℝ))
    (LinearEquiv.ofSubsingleton _ _)
    (fun n prev =>
      { toFun := fun v => Fin.cons v.1 (prev v.2)
        invFun := fun f => (f 0, prev.symm (Fin.tail f))
        left_inv := fun v => by
          rcases v with ⟨a, xs⟩
          simp only [Fin.cons_zero, Fin.tail_cons, LinearEquiv.symm_apply_apply]
        right_inv := fun f => by
          ext i
          · refine Fin.cases rfl (fun j => ?_) i
            simp only [Fin.cons_succ]
            have hp := prev.apply_symm_apply (Fin.tail f)
            exact congrArg Prod.fst (congrFun hp j)
          · refine Fin.cases rfl (fun j => ?_) i
            simp only [Fin.cons_succ]
            have hp := prev.apply_symm_apply (Fin.tail f)
            exact congrArg Prod.snd (congrFun hp j)
        map_add' := fun u v => by
          ext i
          · refine Fin.cases rfl (fun j => ?_) i
            change (prev (u.2 + v.2) j).1 = (prev u.2 j).1 + (prev v.2 j).1
            rw [prev.map_add]; rfl
          · refine Fin.cases rfl (fun j => ?_) i
            change (prev (u.2 + v.2) j).2 = (prev u.2 j).2 + (prev v.2 j).2
            rw [prev.map_add]; rfl
        map_smul' := fun r v => by
          ext i
          · refine Fin.cases rfl (fun j => ?_) i
            change (prev (r • v.2) j).1 = r * (prev v.2 j).1
            rw [prev.map_smul]; rfl
          · refine Fin.cases rfl (fun j => ?_) i
            change (prev (r • v.2) j).2 = r * (prev v.2 j).2
            rw [prev.map_smul]; rfl })
    d

private lemma qsplit_eq_sum_fin_prod (d : ℕ) (w : SplitSpace d) :
    Qsplit d w = ∑ k : Fin d, CliffordTower.Q11 (splitSpaceToFinProd d w k) := by
  induction d with
  | zero => simp [Qsplit]
  | succ n ih =>
      rcases w with ⟨a, xs⟩
      rw [Qsplit_succ_apply, ih xs, Fin.sum_univ_succ]
      rfl

/-- Explicit `ℝ`-linear equivalence `SplitSpace d ≃ₗ[ℝ] (Fin (d * 2) → ℝ)` sending each
signature-`(1,1)` pair `(u_k, v_k)` to hyperbolic coordinates `(u_k + v_k, u_k - v_k)`. -/
def splitSpaceToHyperbolicEquiv (d : ℕ) :
    SplitSpace d ≃ₗ[ℝ] (Fin (d * 2) → ℝ) :=
  (splitSpaceToFinProd d).trans
    { toFun := fun f i =>
        let p := (blockFinEquiv d 2).symm i
        if p.1 = 0 then (f p.2).1 + (f p.2).2 else (f p.2).1 - (f p.2).2
      invFun := fun x k =>
        let x0 := x (blockFinEquiv d 2 (0, k))
        let x1 := x (blockFinEquiv d 2 (1, k))
        ((1 / 2 : ℝ) * (x0 + x1), (1 / 2 : ℝ) * (x0 - x1))
      left_inv := fun f => by
        ext k
        · simp [Equiv.symm_apply_apply]
          ring
        · simp [Equiv.symm_apply_apply]
          ring
      right_inv := fun x => by
        ext i
        rcases hp : (blockFinEquiv d 2).symm i with ⟨a, k⟩
        have hi : i = blockFinEquiv d 2 (a, k) := by rw [← hp, Equiv.apply_symm_apply]
        fin_cases a
        · rw [hi]
          simp [Equiv.symm_apply_apply]
          ring
        · rw [hi]
          simp [Equiv.symm_apply_apply]
          ring
      map_add' := fun f g => by
        ext i
        rcases hp : (blockFinEquiv d 2).symm i with ⟨a, k⟩
        fin_cases a <;> simp [hp] <;> ring
      map_smul' := fun r f => by
        ext i
        rcases hp : (blockFinEquiv d 2).symm i with ⟨a, k⟩
        fin_cases a <;> simp [hp] <;> ring }

private lemma hyperbolic_gram_quad_eq_sum (d : ℕ) (x : Fin (d * 2) → ℝ) :
    x ⬝ᵥ ((standardHyperbolicGram d).map (Int.cast : ℤ → ℝ) *ᵥ x) =
      ∑ k : Fin d, 2 * x (blockFinEquiv d 2 (0, k)) * x (blockFinEquiv d 2 (1, k)) := by
  have hdot :
      x ⬝ᵥ ((standardHyperbolicGram d).map (Int.cast : ℤ → ℝ) *ᵥ x) =
        ∑ i : Fin (d * 2), ∑ j : Fin (d * 2),
          x i * ((standardHyperbolicGram d i j : ℤ) : ℝ) * x j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdot, ← Equiv.sum_comp (blockFinEquiv d 2), Fintype.sum_prod_type]
  have hinner : ∀ a : Fin 2, ∀ k : Fin d,
      (∑ j : Fin (d * 2), x (blockFinEquiv d 2 (a, k)) *
        ((standardHyperbolicGram d (blockFinEquiv d 2 (a, k)) j : ℤ) : ℝ) * x j) =
      ∑ b : Fin 2, ∑ l : Fin d,
        x (blockFinEquiv d 2 (a, k)) *
          ((standardHyperbolicGram d (blockFinEquiv d 2 (a, k)) (blockFinEquiv d 2 (b, l)) : ℤ) : ℝ) *
          x (blockFinEquiv d 2 (b, l)) := by
    intro a k
    rw [← Equiv.sum_comp (blockFinEquiv d 2), Fintype.sum_prod_type]
  simp_rw [hinner]
  have hblock : ∀ a b : Fin 2, ∀ k l : Fin d,
      standardHyperbolicGram d (blockFinEquiv d 2 (a, k)) (blockFinEquiv d 2 (b, l)) =
        if k = l then if a = b then 0 else 1 else 0 := by
    intro a b k l
    unfold standardHyperbolicGram rank2rSuperGram assembleBlockDiag
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [Matrix.blockDiagonal_apply_eq]
      fin_cases a <;> fin_cases b <;>
        simp [InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
          InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2]
    · simp [Matrix.blockDiagonal_apply_ne _ _ _ hkl, hkl]
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs0 : (∑ b : Fin 2, ∑ l : Fin d,
      x (blockFinEquiv d 2 (0, k)) *
        ((standardHyperbolicGram d (blockFinEquiv d 2 (0, k)) (blockFinEquiv d 2 (b, l)) : ℤ) : ℝ) *
        x (blockFinEquiv d 2 (b, l))) =
      x (blockFinEquiv d 2 (0, k)) * x (blockFinEquiv d 2 (1, k)) := by
    rw [Fin.sum_univ_two]
    have hl0 : (∑ l : Fin d, x (blockFinEquiv d 2 (0, k)) *
        ((standardHyperbolicGram d (blockFinEquiv d 2 (0, k)) (blockFinEquiv d 2 (0, l)) : ℤ) : ℝ) *
        x (blockFinEquiv d 2 (0, l))) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hblock 0 0 k l]
      by_cases hkl : k = l <;> simp [hkl]
    have hl1 : (∑ l : Fin d, x (blockFinEquiv d 2 (0, k)) *
        ((standardHyperbolicGram d (blockFinEquiv d 2 (0, k)) (blockFinEquiv d 2 (1, l)) : ℤ) : ℝ) *
        x (blockFinEquiv d 2 (1, l))) =
        x (blockFinEquiv d 2 (0, k)) * x (blockFinEquiv d 2 (1, k)) := by
      have hterm : ∀ l : Fin d,
          x (blockFinEquiv d 2 (0, k)) *
            ((standardHyperbolicGram d (blockFinEquiv d 2 (0, k)) (blockFinEquiv d 2 (1, l)) : ℤ) : ℝ) *
            x (blockFinEquiv d 2 (1, l)) =
          if l = k then x (blockFinEquiv d 2 (0, k)) * x (blockFinEquiv d 2 (1, k)) else 0 := by
        intro l
        rw [hblock 0 1 k l]
        by_cases hlk : l = k
        · subst hlk; simp
        · have hkl : k ≠ l := Ne.symm hlk
          simp [hlk, hkl]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hl0, hl1, zero_add]
  have hs1 : (∑ b : Fin 2, ∑ l : Fin d,
      x (blockFinEquiv d 2 (1, k)) *
        ((standardHyperbolicGram d (blockFinEquiv d 2 (1, k)) (blockFinEquiv d 2 (b, l)) : ℤ) : ℝ) *
        x (blockFinEquiv d 2 (b, l))) =
      x (blockFinEquiv d 2 (1, k)) * x (blockFinEquiv d 2 (0, k)) := by
    rw [Fin.sum_univ_two]
    have hl0 : (∑ l : Fin d, x (blockFinEquiv d 2 (1, k)) *
        ((standardHyperbolicGram d (blockFinEquiv d 2 (1, k)) (blockFinEquiv d 2 (0, l)) : ℤ) : ℝ) *
        x (blockFinEquiv d 2 (0, l))) =
        x (blockFinEquiv d 2 (1, k)) * x (blockFinEquiv d 2 (0, k)) := by
      have hterm : ∀ l : Fin d,
          x (blockFinEquiv d 2 (1, k)) *
            ((standardHyperbolicGram d (blockFinEquiv d 2 (1, k)) (blockFinEquiv d 2 (0, l)) : ℤ) : ℝ) *
            x (blockFinEquiv d 2 (0, l)) =
          if l = k then x (blockFinEquiv d 2 (1, k)) * x (blockFinEquiv d 2 (0, k)) else 0 := by
        intro l
        rw [hblock 1 0 k l]
        by_cases hlk : l = k
        · subst hlk; simp
        · have hkl : k ≠ l := Ne.symm hlk
          simp [hlk, hkl]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hl1 : (∑ l : Fin d, x (blockFinEquiv d 2 (1, k)) *
        ((standardHyperbolicGram d (blockFinEquiv d 2 (1, k)) (blockFinEquiv d 2 (1, l)) : ℤ) : ℝ) *
        x (blockFinEquiv d 2 (1, l))) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hblock 1 1 k l]
      by_cases hkl : k = l <;> simp [hkl]
    rw [hl0, hl1, add_zero]
  rw [hs0, hs1]
  ring

/-- **Bridge 6 (`[1] ↔ [7]` — `involution_twisted_commutant_descent_and_split_form`)**:
1. Connects `TripotentFrame` involution collapse (`W^2 = 1`, `g_{-2} ⊕ g_0 ⊕ g_{+2}`) with
   `ordinaryCommutant` / `twistedCommutant` (`[7]`): `D ∈ ordinaryCommutant {W}` iff
   `F.grade0 D = D`; and `D * W = -(W * D)` (or `D ∈ twistedCommutant {W} α` for `α W = -W`)
   iff `F.grade0 D = 0` (`D = F.gradeP2 D + F.gradeM2 D`), forcing `D * D ∈ ordinaryCommutant {W}`.
2. Specializes to `W = glidePullback` on `BrillouinTorus → V`: every collapsed off-diagonal
   operator `D = F.gradeP2 D + F.gradeM2 D` swaps `invariantFields` and `antiInvariantFields`
   and has a square `D * D` descending uniquely to `KleinBrillouinQuotient → V` via
   `odd_operator_sq_descends_uniquely`.
3. Establishes the explicit `ℝ`-linear isometry (with factor `1 / 2`) between `Qsplit d`
   (`∑ (u_i^2 - v_i^2)`) and `standardHyperbolicGram d` (`∑ 2 x_{2i} x_{2i+1}`) via
   `splitSpaceToHyperbolicEquiv d`. -/
theorem involution_twisted_commutant_descent_and_split_form
    {A : Type*} [Ring A] [Algebra ℝ A]
    (W : A) (hW : W * W = 1) (α : A ≃+* A) (hα : α W = -W)
    (V : Type*) [AddCommGroup V] [Module ℝ V]
    (d : ℕ) (w : SplitSpace d) :
    let F := tripotentFrameOfTripotent (involution_is_tripotent hW)
    let Fglide := tripotentFrameOfTripotent (involution_is_tripotent (glide_pullback_sq (V := V)))
    (∀ D : A, (D ∈ ordinaryCommutant ({W} : Set A) ↔ F.grade0 D = D) ∧
      (D ∈ twistedCommutant ({W} : Set A) α ↔ F.grade0 D = 0) ∧
      (D ∈ twistedCommutant ({W} : Set A) α → D * D ∈ ordinaryCommutant ({W} : Set A))) ∧
    (∀ D : Module.End ℝ (BrillouinTorus → V),
      D = Fglide.gradeP2 D + Fglide.gradeM2 D →
        D * D ∈ ordinaryCommutant ({glidePullback} : Set (Module.End ℝ (BrillouinTorus → V))) ∧
        (∃! Q : Module.End ℝ (KleinBrillouinQuotient → V),
          ∀ field point, Q field (quotientMap point) =
            (D * D) (fun representative => field (quotientMap representative)) point)) ∧
    (Qsplit d w = (1 / 2 : ℝ) *
      ((splitSpaceToHyperbolicEquiv d w) ⬝ᵥ
        ((standardHyperbolicGram d).map (Int.cast : ℤ → ℝ) *ᵥ
          (splitSpaceToHyperbolicEquiv d w)))) := by
  intro F Fglide
  have hT := involution_is_tripotent hW
  have hP0_zero : F.P0 = 0 := by
    rw [show F = tripotentFrameOfTripotent hT from rfl, tripotentFrameOfTripotent_P0]
    exact (involution_peirceZero_eq_zero hW).1
  have hgrade0_eq : ∀ D : A,
      F.grade0 D = peircePlus W * D * peircePlus W + peirceMinus W * D * peirceMinus W := by
    intro D
    have hP0_apply : F.P0 * D * F.P0 = 0 := by rw [hP0_zero, zero_mul, zero_mul]
    change F.Pp * D * F.Pp + F.P0 * D * F.P0 + F.Pm * D * F.Pm = _
    rw [hP0_apply, add_zero]
    rfl
  have hPp_W : peircePlus W * W = peircePlus W ∧ W * peircePlus W = peircePlus W := by
    dsimp [peircePlus]
    rw [hW]
    refine ⟨?_, ?_⟩
    · rw [Algebra.smul_mul_assoc, add_mul, one_mul, hW, add_comm]
    · rw [Algebra.mul_smul_comm, mul_add, mul_one, hW, add_comm]
  have hPm_W : peirceMinus W * W = -peirceMinus W ∧ W * peirceMinus W = -peirceMinus W := by
    dsimp [peirceMinus]
    refine ⟨?_, ?_⟩
    · rw [hW, Algebra.smul_mul_assoc, sub_mul, one_mul, hW, ← smul_neg, neg_sub]
    · rw [hW, Algebra.mul_smul_comm, mul_sub, mul_one, hW, ← smul_neg, neg_sub]
  have hPp_Pm_sum : peircePlus W + peirceMinus W = 1 := (involution_peirceZero_eq_zero hW).2
  have hPp_Pm_diff : peircePlus W - peirceMinus W = W := by
    dsimp [peircePlus, peirceMinus]
    rw [hW, ← smul_sub, show (1 + W) - (1 - W) = (2 : ℝ) • W by rw [two_smul]; noncomm_ring,
      smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have halg : ∀ D : A, (D ∈ ordinaryCommutant ({W} : Set A) ↔ F.grade0 D = D) ∧
      (D ∈ twistedCommutant ({W} : Set A) α ↔ F.grade0 D = 0) ∧
      (D ∈ twistedCommutant ({W} : Set A) α → D * D ∈ ordinaryCommutant ({W} : Set A)) := by
    intro D
    have hD_split := involution_three_grade_resolution hW D
    have hP2_eq : F.gradeP2 D = peircePlus W * D * peirceMinus W := by rfl
    have hM2_eq : F.gradeM2 D = peirceMinus W * D * peircePlus W := by rfl
    have h0_comm : F.grade0 D * W = W * F.grade0 D := by
      rw [hgrade0_eq]
      calc (peircePlus W * D * peircePlus W + peirceMinus W * D * peirceMinus W) * W
          = peircePlus W * D * (peircePlus W * W) + peirceMinus W * D * (peirceMinus W * W) := by
            noncomm_ring
        _ = peircePlus W * D * peircePlus W + peirceMinus W * D * (-peirceMinus W) := by
            rw [hPp_W.1, hPm_W.1]
        _ = (W * peircePlus W) * D * peircePlus W + (W * peirceMinus W) * D * peirceMinus W := by
            rw [hPp_W.2, hPm_W.2]; noncomm_ring
        _ = W * (peircePlus W * D * peircePlus W + peirceMinus W * D * peirceMinus W) := by
            noncomm_ring
    have hoff_anti : (F.gradeP2 D + F.gradeM2 D) * W = -(W * (F.gradeP2 D + F.gradeM2 D)) := by
      rw [hP2_eq, hM2_eq]
      calc (peircePlus W * D * peirceMinus W + peirceMinus W * D * peircePlus W) * W
          = peircePlus W * D * (peirceMinus W * W) + peirceMinus W * D * (peircePlus W * W) := by
            noncomm_ring
        _ = peircePlus W * D * (-peirceMinus W) + peirceMinus W * D * peircePlus W := by
            rw [hPm_W.1, hPp_W.1]
        _ = -((W * peircePlus W) * D * peirceMinus W + (W * peirceMinus W) * D * peircePlus W) := by
            rw [hPp_W.2, hPm_W.2]; noncomm_ring
        _ = -(W * (peircePlus W * D * peirceMinus W + peirceMinus W * D * peircePlus W)) := by
            noncomm_ring
    have hcomm_iff : D ∈ ordinaryCommutant ({W} : Set A) ↔ F.grade0 D = D := by
      constructor
      · intro hD
        have hDW : D * W = W * D := hD W (Set.mem_singleton W)
        have h1' : peircePlus W * D * peirceMinus W = -(peircePlus W * D * peirceMinus W) := by
          calc peircePlus W * D * peirceMinus W
              = peircePlus W * D * (-(W * peirceMinus W)) := by rw [hPm_W.2, neg_neg]
            _ = -(peircePlus W * (D * W) * peirceMinus W) := by noncomm_ring
            _ = -(peircePlus W * (W * D) * peirceMinus W) := by rw [hDW]
            _ = -((peircePlus W * W) * D * peirceMinus W) := by noncomm_ring
            _ = -(peircePlus W * D * peirceMinus W) := by rw [hPp_W.1]
        have hP2z : F.gradeP2 D = 0 := by
          have hz2 : (2 : ℝ) • (peircePlus W * D * peirceMinus W) = 0 := by
            rw [two_smul]; conv_rhs => rw [← add_neg_cancel (peircePlus W * D * peirceMinus W), ← h1']
          have hz := congrArg ((1 / 2 : ℝ) • ·) hz2
          rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_zero] at hz
          exact hz
        have h2' : peirceMinus W * D * peircePlus W = -(peirceMinus W * D * peircePlus W) := by
          calc peirceMinus W * D * peircePlus W
              = peirceMinus W * D * (W * peircePlus W) := by rw [hPp_W.2]
            _ = peirceMinus W * (D * W) * peircePlus W := by noncomm_ring
            _ = peirceMinus W * (W * D) * peircePlus W := by rw [hDW]
            _ = (peirceMinus W * W) * D * peircePlus W := by noncomm_ring
            _ = -(peirceMinus W * D * peircePlus W) := by rw [hPm_W.1]; noncomm_ring
        have hM2z : F.gradeM2 D = 0 := by
          have hz2 : (2 : ℝ) • (peirceMinus W * D * peircePlus W) = 0 := by
            rw [two_smul]; conv_rhs => rw [← add_neg_cancel (peirceMinus W * D * peircePlus W), ← h2']
          have hz := congrArg ((1 / 2 : ℝ) • ·) hz2
          rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_zero] at hz
          exact hz
        calc F.grade0 D = 0 + F.grade0 D + 0 := by abel
          _ = F.gradeM2 D + F.grade0 D + F.gradeP2 D := by rw [hM2z, hP2z]
          _ = D := hD_split.symm
      · intro h0 a ha
        rw [Set.mem_singleton_iff.mp ha, ← h0]
        exact h0_comm
    have htw_iff : D ∈ twistedCommutant ({W} : Set A) α ↔ F.grade0 D = 0 := by
      constructor
      · intro hD
        have hDW : D * W = -(W * D) := by
          have h := hD W (Set.mem_singleton W)
          rwa [hα, neg_mul] at h
        have h0_neg : F.grade0 D = -(F.grade0 D) := by
          have hA : peircePlus W * D * peircePlus W = -(peircePlus W * D * peircePlus W) := by
            calc peircePlus W * D * peircePlus W
                = peircePlus W * D * (W * peircePlus W) := by rw [hPp_W.2]
              _ = peircePlus W * (D * W) * peircePlus W := by noncomm_ring
              _ = peircePlus W * (-(W * D)) * peircePlus W := by rw [hDW]
              _ = -((peircePlus W * W) * D * peircePlus W) := by noncomm_ring
              _ = -(peircePlus W * D * peircePlus W) := by rw [hPp_W.1]
          have hB : peirceMinus W * D * peirceMinus W = -(peirceMinus W * D * peirceMinus W) := by
            calc peirceMinus W * D * peirceMinus W
                = -(peirceMinus W * D * (-peirceMinus W)) := by noncomm_ring
              _ = -(peirceMinus W * D * (W * peirceMinus W)) := by rw [hPm_W.2]
              _ = -(peirceMinus W * (D * W) * peirceMinus W) := by noncomm_ring
              _ = -(peirceMinus W * (-(W * D)) * peirceMinus W) := by rw [hDW]
              _ = (peirceMinus W * W) * D * peirceMinus W := by noncomm_ring
              _ = -(peirceMinus W * D * peirceMinus W) := by rw [hPm_W.1]; noncomm_ring
          rw [hgrade0_eq D]
          conv_lhs => rw [hA, hB]
          noncomm_ring
        have hz2 : (2 : ℝ) • F.grade0 D = 0 := by
          rw [two_smul]
          conv_rhs => rw [← add_neg_cancel (F.grade0 D), ← h0_neg]
        have hz := congrArg ((1 / 2 : ℝ) • ·) hz2
        rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_zero] at hz
        exact hz
      · intro h0 a ha
        rw [Set.mem_singleton_iff.mp ha, hα, neg_mul]
        have hD_off : D = F.gradeP2 D + F.gradeM2 D := by
          calc D = F.gradeM2 D + F.grade0 D + F.gradeP2 D := hD_split
            _ = F.gradeP2 D + F.gradeM2 D := by rw [h0, add_zero, add_comm]
        rw [hD_off]
        exact hoff_anti
    refine ⟨hcomm_iff, htw_iff, fun hD =>
      (twisted_commutant_sign_flip_sq_mem_ordinary α W hα hD).2⟩
  have hglide : ∀ D : Module.End ℝ (BrillouinTorus → V),
      D = Fglide.gradeP2 D + Fglide.gradeM2 D →
        D * D ∈ ordinaryCommutant ({glidePullback} : Set (Module.End ℝ (BrillouinTorus → V))) ∧
        (∃! Q : Module.End ℝ (KleinBrillouinQuotient → V),
          ∀ field point, Q field (quotientMap point) =
            (D * D) (fun representative => field (quotientMap representative)) point) := by
    intro D hD
    have hT_g := involution_is_tripotent (glide_pullback_sq (V := V))
    have hP0_g : Fglide.P0 = 0 := by
      rw [show Fglide = tripotentFrameOfTripotent hT_g from rfl, tripotentFrameOfTripotent_P0]
      exact (involution_peirceZero_eq_zero (glide_pullback_sq (V := V))).1
    have hAnti : D * glidePullback = -(glidePullback * D) := by
      let Wg : Module.End ℝ (BrillouinTorus → V) := glidePullback
      have hWg : Wg * Wg = 1 := glide_pullback_sq (V := V)
      have hPp_W : peircePlus Wg * Wg = peircePlus Wg ∧ Wg * peircePlus Wg = peircePlus Wg := by
        dsimp [peircePlus]
        rw [hWg]
        refine ⟨?_, ?_⟩
        · rw [Algebra.smul_mul_assoc, add_mul, one_mul, hWg, add_comm]
        · rw [Algebra.mul_smul_comm, mul_add, mul_one, hWg, add_comm]
      have hPm_W : peirceMinus Wg * Wg = -peirceMinus Wg ∧ Wg * peirceMinus Wg = -peirceMinus Wg := by
        dsimp [peirceMinus]
        refine ⟨?_, ?_⟩
        · rw [hWg, Algebra.smul_mul_assoc, sub_mul, one_mul, hWg, ← smul_neg, neg_sub]
        · rw [hWg, Algebra.mul_smul_comm, mul_sub, mul_one, hWg, ← smul_neg, neg_sub]
      rw [hD]
      change (peircePlus Wg * D * peirceMinus Wg + peirceMinus Wg * D * peircePlus Wg) * Wg =
        -(Wg * (peircePlus Wg * D * peirceMinus Wg + peirceMinus Wg * D * peircePlus Wg))
      calc (peircePlus Wg * D * peirceMinus Wg + peirceMinus Wg * D * peircePlus Wg) * Wg
          = peircePlus Wg * D * (peirceMinus Wg * Wg) +
            peirceMinus Wg * D * (peircePlus Wg * Wg) := by
              simp only [add_mul, mul_assoc]
        _ = peircePlus Wg * D * (-peirceMinus Wg) + peirceMinus Wg * D * peircePlus Wg := by
            rw [hPm_W.1, hPp_W.1]
        _ = -(Wg * (peircePlus Wg * D * peirceMinus Wg + peirceMinus Wg * D * peircePlus Wg)) := by
            have hmulneg : ∀ P Q : Module.End ℝ (BrillouinTorus → V), P * (-Q) = -(P * Q) :=
              fun P Q => LinearMap.ext fun f => map_neg P (Q f)
            have hnegmul : ∀ P Q : Module.End ℝ (BrillouinTorus → V), (-P) * Q = -(P * Q) :=
              fun P Q => LinearMap.ext fun f => LinearMap.neg_apply P (Q f)
            rw [hmulneg (peircePlus Wg * D) (peirceMinus Wg),
              mul_add, ← mul_assoc Wg (peircePlus Wg * D), ← mul_assoc Wg (peircePlus Wg),
              hPp_W.2, ← mul_assoc Wg (peirceMinus Wg * D), ← mul_assoc Wg (peirceMinus Wg),
              hPm_W.2, hnegmul (peirceMinus Wg) D, hnegmul (peirceMinus Wg * D) (peircePlus Wg),
              neg_add, neg_neg]
    obtain ⟨hOrd, _, hUniq⟩ := odd_operator_sq_descends_uniquely D hAnti
    exact ⟨hOrd, hUniq⟩
  have hisom : Qsplit d w = (1 / 2 : ℝ) *
      ((splitSpaceToHyperbolicEquiv d w) ⬝ᵥ
        ((standardHyperbolicGram d).map (Int.cast : ℤ → ℝ) *ᵥ
          (splitSpaceToHyperbolicEquiv d w))) := by
    rw [hyperbolic_gram_quad_eq_sum, qsplit_eq_sum_fin_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [splitSpaceToHyperbolicEquiv]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, CliffordTower.Q11_apply]
    ring
  exact ⟨halg, hglide, hisom⟩

end Bridge6

/-! ## Bridge 7 (`[4] ↔ [8]`): CRT-Exact Projected Newton–Schulz Drazin Convergence -/

section Bridge7

open InfoGeometry.PureMath.SingularSymplecticDrazin
open InfoGeometry.PureMath.ExactModularNoncommIdentities
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
open InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Algebra.ZModMatrixCRT
open scoped Function

private lemma id_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
      calc k + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left (Nat.one_le_two_pow) _
        _ = 2 ^ (k + 1) := by rw [pow_succ, mul_two]

/-- **Bridge 7 (`[4] ↔ [8]` — `crt_exact_projected_newton_schulz_drazin`)**:
For any `D : Index2Drazin ℝ (Fin n → ℝ)` (`[4]`) and initial operator `X₀` supported on the
core (`X₀ * D.Qrad = 0` and `D.Pcore * X₀ = X₀`):
1. Every iterate `X_k := projectedNsIter D.M X₀ D.Pcore k` (`[8]`) preserves
   `X_k * D.Qrad = 0` and `D.Pcore * X_k = X_k`.
2. Each step squares the core residual:
   `D.Pcore - D.M * X_{k+1} = (D.Pcore - D.M * X_k)^2` and
   `D.Pcore - D.M * X_k = (D.Pcore - D.M * X₀)^(2^k)`.
3. Whenever the initial core residual is nilpotent `(D.Pcore - D.M * X₀)^m = 0` (`m ≥ 1`),
   the iterate `X_k` equals the exact Drazin inverse `D.MD` for all `k ≥ m` (in particular
   at `k = m`), and under `LinearMap.toMatrix'`, the matrix representation of every
   iterate satisfies the same projected Newton–Schulz recursion and commutes channelwise
   with `zmodMatrixPiCRT` (`zmod_matrix_pi_crt_preserves_noncomm_polynomials`) and exact
   integer/dyadic CRT matrix GEMM (`ozaki_ii_matrix_gemm_exact_recovery`). -/
theorem crt_exact_projected_newton_schulz_drazin {n : ℕ}
    (D : Index2Drazin ℝ (Fin n → ℝ))
    (X₀ : Module.End ℝ (Fin n → ℝ))
    (hXQ : X₀ * D.Qrad = 0) (hPX : D.Pcore * X₀ = X₀) :
    (∀ k : ℕ,
      let Xk := projectedNsIter D.M X₀ D.Pcore k
      Xk * D.Qrad = 0 ∧
      D.Pcore * Xk = Xk ∧
      D.Pcore - D.M * projectedNewtonSchulz D.M Xk D.Pcore = (D.Pcore - D.M * Xk) ^ 2 ∧
      D.Pcore - D.M * Xk = (D.Pcore - D.M * X₀) ^ (2 ^ k)) ∧
    (∀ m : ℕ, 1 ≤ m → (D.Pcore - D.M * X₀) ^ m = 0 →
      ∀ k : ℕ, m ≤ k → projectedNsIter D.M X₀ D.Pcore k = D.MD) ∧
    (∀ k : ℕ,
      LinearMap.toMatrixAlgEquiv' (projectedNsIter D.M X₀ D.Pcore k) =
        projectedNsIter (LinearMap.toMatrixAlgEquiv' D.M) (LinearMap.toMatrixAlgEquiv' X₀)
          (LinearMap.toMatrixAlgEquiv' D.Pcore) k) := by
  have hPidem : D.Pcore * D.Pcore = D.Pcore := D.Pcore_idem
  have hPQ : D.Pcore * D.Qrad = 0 := D.Pcore_comp_Qrad
  have hQP_sub : LinearMap.id - D.Pcore = D.Qrad := rfl
  have hXP0 : X₀ * D.Pcore = X₀ := by
    calc X₀ * D.Pcore = X₀ * LinearMap.id - X₀ * (LinearMap.id - D.Pcore) := by
          ext v; simp
      _ = X₀ - X₀ * D.Qrad := by rw [hQP_sub]; rfl
      _ = X₀ := by rw [hXQ, sub_zero]
  have hPM : D.Pcore * D.M = D.M * D.Pcore := D.Pcore_comp_M
  have hleft0 : D.Pcore * (D.M * X₀) = D.M * X₀ := by
    rw [← mul_assoc, hPM, mul_assoc, hPX]
  have hright0 : (D.M * X₀) * D.Pcore = D.M * X₀ := by
    rw [mul_assoc, hXP0]
  have hsupp : ∀ k : ℕ,
      projectedNsIter D.M X₀ D.Pcore k * D.Qrad = 0 ∧
      D.Pcore * projectedNsIter D.M X₀ D.Pcore k = projectedNsIter D.M X₀ D.Pcore k := by
    intro k
    induction k with
    | zero => exact ⟨hXQ, hPX⟩
    | succ k ih =>
        set Xk := projectedNsIter D.M X₀ D.Pcore k
        have hstep : projectedNsIter D.M X₀ D.Pcore (k + 1) =
            Xk * (2 * D.Pcore - D.M * Xk) := rfl
        rw [hstep]
        refine ⟨?_, ?_⟩
        · calc Xk * (2 * D.Pcore - D.M * Xk) * D.Qrad
              = Xk * (2 * (D.Pcore * D.Qrad) - D.M * (Xk * D.Qrad)) := by
                rw [mul_assoc, sub_mul, mul_assoc 2 D.Pcore D.Qrad, mul_assoc D.M Xk D.Qrad]
            _ = 0 := by rw [hPQ, ih.1, mul_zero, mul_zero, sub_self, mul_zero]
        · calc D.Pcore * (Xk * (2 * D.Pcore - D.M * Xk))
              = (D.Pcore * Xk) * (2 * D.Pcore - D.M * Xk) := by rw [mul_assoc]
            _ = Xk * (2 * D.Pcore - D.M * Xk) := by rw [ih.2]
  have hres := projected_ns_iter_residual D.M X₀ D.Pcore hPidem hleft0 hright0
  refine ⟨fun k => ?_, ?_, ?_⟩
  · obtain ⟨hXkQ, hPXk⟩ := hsupp k
    obtain ⟨hL_k, hR_k, hRes_k⟩ := hres k
    exact ⟨hXkQ, hPXk, projectedNewtonSchulz_residual D.M _ D.Pcore hPidem hL_k hR_k, hRes_k⟩
  · intro m _hm hnil k hk
    have hpow : m ≤ 2 ^ k := hk.trans (id_le_two_pow k)
    have hres_zero : D.Pcore - D.M * projectedNsIter D.M X₀ D.Pcore k = 0 := by
      rw [(hres k).2.2]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hpow
      rw [hr, pow_add, hnil, zero_mul]
    have hMXk : D.M * projectedNsIter D.M X₀ D.Pcore k = D.Pcore :=
      (sub_eq_zero.mp hres_zero).symm
    have hMD_M : D.MD * D.M = D.Pcore := by
      change D.MD.comp D.M = D.M.comp D.MD
      exact D.comm.symm
    have hMD_P : D.MD * D.Pcore = D.MD := D.MD_comp_Pcore
    calc projectedNsIter D.M X₀ D.Pcore k
        = D.Pcore * projectedNsIter D.M X₀ D.Pcore k := (hsupp k).2.symm
      _ = (D.MD * D.M) * projectedNsIter D.M X₀ D.Pcore k := by rw [hMD_M]
      _ = D.MD * (D.M * projectedNsIter D.M X₀ D.Pcore k) := by rw [mul_assoc]
      _ = D.MD * D.Pcore := by rw [hMXk]
      _ = D.MD := hMD_P
  · intro k
    let φ : Module.End ℝ (Fin n → ℝ) →+* Matrix (Fin n) (Fin n) ℝ :=
      (LinearMap.toMatrixAlgEquiv' : Module.End ℝ (Fin n → ℝ) ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ).toRingHom
    change φ (projectedNsIter D.M X₀ D.Pcore k) =
      projectedNsIter (φ D.M) (φ X₀) (φ D.Pcore) k
    induction k with
    | zero => rfl
    | succ k ih =>
        change φ (projectedNewtonSchulz D.M (projectedNsIter D.M X₀ D.Pcore k) D.Pcore) =
          projectedNewtonSchulz (φ D.M) (projectedNsIter (φ D.M) (φ X₀) (φ D.Pcore) k) (φ D.Pcore)
        rw [map_projected_newton_schulz φ, ih]

/-- CRT-exact integer/dyadic GEMM compatibility for projected Newton–Schulz matrix steps:
any integer-scaled matrix product `(A * B)` appearing in `projectedNewtonSchulz` is preserved
by `zmodMatrixPiCRT` and recovered entrywise identically by `ozaki_ii_matrix_gemm_exact_recovery`. -/
theorem crt_exact_matrix_gemm_step_bridge {n : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (h : Pairwise (Nat.Coprime on a))
    (A X P : Matrix (Fin n) (Fin n) (ZMod (∏ i, a i))) (i : ι)
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (M_int X_int : Matrix (Fin n) (Fin n) ℤ)
    (M_res X_res : ℕ → Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ m ∈ ms, ∀ r c, M_res m r c ≡ M_int r c [ZMOD (m : ℤ)])
    (hX : ∀ m ∈ ms, ∀ r c, X_res m r c ≡ X_int r c [ZMOD (m : ℤ)])
    (h_bound : ∀ r c, 2 * |(M_int * X_int) r c| < (ms.prod : ℤ))
    (r c : Fin n) :
    (zmodMatrixPiCRT a h (projectedNewtonSchulz A X P) i =
      projectedNewtonSchulz (zmodMatrixPiCRT a h A i) (zmodMatrixPiCRT a h X i)
        (zmodMatrixPiCRT a h P i)) ∧
    (symmetricCenter ms.prod
        (garnerReconstruct ms
          (ms.map fun m => ((M_res m * X_res m) r c) % (m : ℤ))) =
      (M_int * X_int) r c) :=
  ⟨(zmod_matrix_pi_crt_preserves_noncomm_polynomials a h A X P 2 0 i).2.2,
   ozaki_ii_matrix_gemm_exact_recovery ms hpos hpair M_int X_int M_res X_res hM hX h_bound r c⟩

end Bridge7

/-! ## Mandatory Trap T16 Non-Commutativity Witnesses -/

section NoncommutativityWitnesses

theorem bridge_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.SingularSymplecticDrazin.mat2_real_noncomm_witness

theorem bridge_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.PureMath.SymplecticCocycleDoubleBracket.mat2_complex_noncomm

theorem bridge_mat8_complex_noncomm :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℂ, A * B ≠ B * A :=
  ⟨InfoGeometry.PureMath.ConfluentKZGaudinPotential.sl2Casimir01,
   InfoGeometry.PureMath.ConfluentKZGaudinPotential.sl2Casimir12,
   InfoGeometry.PureMath.ConfluentKZGaudinPotential.sl2_mat8_casimir_noncomm⟩

theorem bridge_mat2_int_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice.mat2_int_noncomm

theorem bridge_mat2_split_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge.SplitComplex,
      A * B ≠ B * A := by
  refine ⟨!![1, 1; 0, 1], !![1, 0; 1, 1], ?_⟩
  intro h
  have h00 := congrArg (fun M :
      Matrix (Fin 2) (Fin 2) InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge.SplitComplex =>
      (M 0 0).re) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero,
    InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge.SplitComplex.add_re,
    InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge.SplitComplex.one_re] at h00
  norm_num at h00

theorem bridge_mat2_zmod_noncomm (m : ℕ) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod m), A * B ≠ B * A :=
  InfoGeometry.PureMath.ExactModularNoncommIdentities.mat2_zmod_noncomm m

end NoncommutativityWitnesses

end InfoGeometry.PureMath.ArchetypeUnificationBridges

end noncomputable section
