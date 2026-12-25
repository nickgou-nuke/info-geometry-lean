/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Singular.MoorePenrose
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge
import InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Singular Symmetric Systems, Index-2 Drazin Splitting, and Symplectic Jordan Chains

This module consolidates the pure-mathematical theory of singular symmetric linear systems,
rank-drop perturbation blowup in arbitrary finite dimension, and index-2 symplectic Drazin
decompositions:

1. **Singular Symmetric Systems & General `n`-Dimensional Rank-Drop Obstruction**:
   - Packages `SingularSymmetricResponse n` with compatibility, shift invariance,
     quadratic-energy optimality, and `ℓ²` a posteriori error bounds.
   - Proves the general finite-dimensional rank-drop obstruction `rank_drop_response_blowup`:
     for any symmetric `S₀ : Matrix n n ℝ`, kernel vector `v ∈ ker S₀`, non-orthogonal
     right-hand side `b ⬝ᵥ v ≠ 0`, and matrix family `S : ℝ → Matrix n n ℝ` with
     `‖S ε - S₀‖ ≤ C * |ε|`, `S₀ *ᵥ y = b` has no solution while any exact solution
     family `S ε *ᵥ x ε = b` satisfies `|b ⬝ᵥ v| ≤ C * |ε| * ‖v‖₂ * ‖x ε‖₂` and
     diverges in `ℓ²`-norm (`‖x ε‖₂ → ∞` as `ε → 0`).
2. **Symplectic Index-2 Drazin Splitting & Parabolic Symplectic Group**:
   - Consolidates `SymplecticIndexTwoSplit` over `SymplecticIndex2Drazin` and
     `CoreRadicalPartition`, proving Fitting direct-sum splitting, symplectic orthogonality
     `ω (Pcore x) (Qrad y) = 0`, general index-1 skew-adjoint obstruction, minimal Drazin
     index `2 ≤ k` on length-2 Jordan chains, and the genuine `Multiplicative 𝕜 →* (V ≃ₗ[𝕜] V)`
     parabolic symplectic group homomorphism `Φ(t) = I + t • Nrad`.
3. **Static-to-Jordan Bridge & Matrix-Jordan vs. Moore–Penrose Contrast**:
   - Connects compatible singular symmetric equations to length-2 symplectic Jordan chains,
     linear independence of the chain basis, and parabolic shear action.
   - Certifies the `2 × 2` nilpotent Jordan block Drazin vs. Moore–Penrose projector contrast.

No `sorry`, `admit`, or custom axioms are used.
-/

set_option autoImplicit false

noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.PartitionBridge
open InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode

namespace InfoGeometry.PureMath.SingularSymplecticDrazin

/-! ## Section 1: Singular Symmetric Systems & General-Dimension Rank-Drop Blowup -/

section SingularSymmetricSystems

/-- Bundled compatible singular symmetric linear system `op *ᵥ sol = source` on `n → ℝ`. -/
structure SingularSymmetricResponse (n : Type*) [Fintype n] where
  op : Matrix n n ℝ
  symm : op.IsSymm
  source : n → ℝ
  sol : n → ℝ
  solves : op *ᵥ sol = source

/-- Constructive parameter-free witness for `SingularSymmetricResponse (Fin 2)` using a
genuinely singular `2 × 2` symmetric matrix `!![1, 0; 0, 0]`. -/
def canonicalSingularSymmetricResponse : SingularSymmetricResponse (Fin 2) where
  op := !![1, 0; 0, 0]
  symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  source := ![1, 0]
  sol := ![1, 0]
  solves := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

instance : Inhabited (SingularSymmetricResponse (Fin 2)) :=
  ⟨canonicalSingularSymmetricResponse⟩

namespace SingularSymmetricResponse

variable {n : Type*} [Fintype n]

/-- Compatibility, nullspace shift invariance, solution uniqueness, and quadratic-energy
optimality for a `SingularSymmetricResponse`. -/
theorem compat_shift_and_energy (R : SingularSymmetricResponse n)
    {z y : n → ℝ} (hz : R.op *ᵥ z = 0) (hy : R.op *ᵥ y = R.source)
    (hpsd : R.op.PosSemidef) (ω : ℝ) :
    R.source ⬝ᵥ z = 0 ∧
      responseValue R.source (R.sol + z) = responseValue R.source R.sol ∧
      responseValue R.source R.sol = responseValue R.source y ∧
      quadraticEnergy R.op R.source ω (ω • R.sol) ≤ quadraticEnergy R.op R.source ω y :=
  ⟨source_orthogonal_kernel R.symm R.solves hz,
   response_gauge_invariant R.symm R.solves hz,
   response_unique R.symm R.solves hy,
   quadraticEnergy_minimal R.symm hpsd R.solves ω y⟩

/-- A posteriori `ℓ²` Cauchy–Schwarz error bound for any approximate solution `y : n → ℝ`. -/
theorem aposteriori_l2_bound [DecidableEq n] (R : SingularSymmetricResponse n) (y : n → ℝ) :
    |responseValue R.source R.sol - responseValue R.source y| ≤
      ‖WithLp.toLp 2 R.sol‖ * ‖WithLp.toLp 2 (residual R.op R.source y)‖ := by
  rw [response_error_identity R.symm R.solves]
  have hinner :
      R.sol ⬝ᵥ residual R.op R.source y =
        @inner ℝ (EuclideanSpace ℝ n) _ (WithLp.toLp 2 R.sol)
          (WithLp.toLp 2 (residual R.op R.source y)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner]
  exact abs_real_inner_le_norm _ _

end SingularSymmetricResponse

section RankDropBlowup

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- If `S₀` is symmetric and `v ∈ ker S₀` is non-orthogonal to `b`, then `S₀ *ᵥ x = b`
admits no solution. -/
theorem no_solution_of_kernel_nonorthogonal
    {S₀ : Matrix n n ℝ} (hS₀ : S₀.IsSymm) {v b : n → ℝ}
    (hv : S₀ *ᵥ v = 0) (hbv : b ⬝ᵥ v ≠ 0) (x : n → ℝ) :
    S₀ *ᵥ x ≠ b := by
  intro hx
  exact hbv (source_orthogonal_kernel hS₀ hx hv)

omit [DecidableEq n] in
/-- Perturbation pairing identity: if `S₀` is symmetric, `v ∈ ker S₀`, and `S *ᵥ x = b`,
then `v ⬝ᵥ ((S - S₀) *ᵥ x) = b ⬝ᵥ v`. -/
theorem singular_perturbation_pairing_identity
    {S₀ S : Matrix n n ℝ} (hS₀ : S₀.IsSymm) {v b x : n → ℝ}
    (hv : S₀ *ᵥ v = 0) (hx : S *ᵥ x = b) :
    v ⬝ᵥ ((S - S₀) *ᵥ x) = b ⬝ᵥ v := by
  have hS₀vx : v ⬝ᵥ (S₀ *ᵥ x) = 0 := by
    have hcomm := hS₀.dotProduct_mulVec_comm (x := v) (y := x)
    rw [hv, dotProduct_zero] at hcomm
    exact hcomm
  rw [Matrix.sub_mulVec, dotProduct_sub, hx, hS₀vx, sub_zero, dotProduct_comm]

/-- Quantitative `ℓ²` lower bound on any perturbed solution `S *ᵥ x = b`:
`|b ⬝ᵥ v| ≤ ‖S - S₀‖ * ‖v‖₂ * ‖x‖₂`. -/
theorem singular_perturbation_norm_lower_bound
    {S₀ S : Matrix n n ℝ} (hS₀ : S₀.IsSymm) {v b x : n → ℝ}
    (hv : S₀ *ᵥ v = 0) (hx : S *ᵥ x = b) :
    |b ⬝ᵥ v| ≤ ‖S - S₀‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 x‖ := by
  rw [← singular_perturbation_pairing_identity hS₀ hv hx]
  let vx : EuclideanSpace ℝ n := WithLp.toLp 2 v
  let xx : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hinner : v ⬝ᵥ ((S - S₀) *ᵥ x) =
      @inner ℝ (EuclideanSpace ℝ n) _ vx (Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S₀) xx) := by
    simpa [vx, xx] using (Matrix.inner_toEuclideanCLM (S - S₀) vx xx).symm
  have hcs :
      |@inner ℝ (EuclideanSpace ℝ n) _ vx (Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S₀) xx)| ≤
        ‖vx‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S₀) xx‖ :=
    abs_real_inner_le_norm vx (Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S₀) xx)
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S₀) xx‖ ≤ ‖S - S₀‖ * ‖xx‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (S - S₀)]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S₀)).le_opNorm xx
  rw [hinner]
  calc
    |@inner ℝ (EuclideanSpace ℝ n) _ vx (Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S₀) xx)|
        ≤ ‖vx‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S - S₀) xx‖ := hcs
    _ ≤ ‖vx‖ * (‖S - S₀‖ * ‖xx‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg vx)
    _ = ‖S - S₀‖ * ‖vx‖ * ‖xx‖ := by rw [← mul_assoc, mul_comm ‖vx‖ ‖S - S₀‖]

/-- **General-Dimension Rank-Drop Blowup Theorem**:
For any symmetric matrix `S₀ : Matrix n n ℝ`, kernel vector `v ∈ ker S₀`, incompatible
source `b ⬝ᵥ v ≠ 0`, and perturbed family `S : ℝ → Matrix n n ℝ` satisfying
`‖S ε - S₀‖ ≤ C * |ε|`:
1. `S₀ *ᵥ y = b` has no solution;
2. Every exact solution family `S ε *ᵥ x ε = b` (`ε ≠ 0`) satisfies
   `|b ⬝ᵥ v| ≤ C * |ε| * ‖v‖₂ * ‖x ε‖₂`;
3. `‖x ε‖₂ → ∞` as `ε → 0` along `𝓝[≠] 0`. -/
theorem rank_drop_response_blowup
    (S : ℝ → Matrix n n ℝ) (S₀ : Matrix n n ℝ) (hS₀ : S₀.IsSymm)
    {v b : n → ℝ} (hv : S₀ *ᵥ v = 0) (hbv : b ⬝ᵥ v ≠ 0)
    {C : ℝ} (hLip : ∀ ε : ℝ, ‖S ε - S₀‖ ≤ C * |ε|)
    (x : ℝ → n → ℝ) (hx : ∀ ε : ℝ, ε ≠ 0 → S ε *ᵥ x ε = b) :
    (∀ y : n → ℝ, S₀ *ᵥ y ≠ b) ∧
      (∀ ε : ℝ, ε ≠ 0 →
        |b ⬝ᵥ v| ≤ C * |ε| * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (x ε)‖) ∧
      Tendsto (fun ε => ‖WithLp.toLp 2 (x ε)‖) (𝓝[≠] 0) atTop := by
  have hno : ∀ y : n → ℝ, S₀ *ᵥ y ≠ b := no_solution_of_kernel_nonorthogonal hS₀ hv hbv
  have hbound : ∀ ε : ℝ, ε ≠ 0 →
      |b ⬝ᵥ v| ≤ C * |ε| * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (x ε)‖ := by
    intro ε hε
    have hlb := singular_perturbation_norm_lower_bound hS₀ hv (hx ε hε)
    have h1 := hLip ε
    have hv_nn : 0 ≤ ‖WithLp.toLp 2 v‖ := norm_nonneg _
    have hx_nn : 0 ≤ ‖WithLp.toLp 2 (x ε)‖ := norm_nonneg _
    calc
      |b ⬝ᵥ v| ≤ ‖S ε - S₀‖ * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (x ε)‖ := hlb
      _ ≤ (C * |ε|) * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (x ε)‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hv_nn) hx_nn
  have hpos_bv : 0 < |b ⬝ᵥ v| := abs_pos.mpr hbv
  have hC_pos : 0 < C := by
    by_contra hCle
    rw [not_lt] at hCle
    have h1 := hbound 1 one_ne_zero
    have hnonpos : C * |(1 : ℝ)| * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (x 1)‖ ≤ 0 := by
      have h0 : C * |(1 : ℝ)| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hCle (abs_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg _)) (norm_nonneg _)
    linarith
  have hv_pos : 0 < ‖WithLp.toLp 2 v‖ := by
    by_contra hvle
    have hv0 : ‖WithLp.toLp 2 v‖ = 0 := le_antisymm (not_lt.mp hvle) (norm_nonneg _)
    have h1 := hbound 1 one_ne_zero
    rw [hv0, mul_zero, zero_mul] at h1
    linarith
  have htend : Tendsto (fun ε => ‖WithLp.toLp 2 (x ε)‖) (𝓝[≠] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let δ : ℝ := |b ⬝ᵥ v| / (C * ‖WithLp.toLp 2 v‖ * (max M 1))
    have hδ_pos : 0 < δ := by
      have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      exact div_pos hpos_bv (mul_pos (mul_pos hC_pos hv_pos) hM1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun ε hdist hne => ?_⟩
    have hε_abs_pos : 0 < |ε| := abs_pos.mpr hne
    have hε_lt : |ε| < δ := by simpa [Real.dist_eq] using hdist
    have hlb := hbound ε hne
    have hden_pos : 0 < C * |ε| * ‖WithLp.toLp 2 v‖ := mul_pos (mul_pos hC_pos hε_abs_pos) hv_pos
    have hM_le : M ≤ max M 1 := le_max_left M 1
    have hM1_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hfrac : max M 1 ≤ |b ⬝ᵥ v| / (C * |ε| * ‖WithLp.toLp 2 v‖) := by
      rw [le_div_iff₀ hden_pos]
      have hmul : |ε| * (C * ‖WithLp.toLp 2 v‖ * max M 1) <
          δ * (C * ‖WithLp.toLp 2 v‖ * max M 1) :=
        mul_lt_mul_of_pos_right hε_lt (mul_pos (mul_pos hC_pos hv_pos) hM1_pos)
      have hδ_cancel : δ * (C * ‖WithLp.toLp 2 v‖ * max M 1) = |b ⬝ᵥ v| := by
        dsimp [δ]
        field_simp [hC_pos.ne', hv_pos.ne', hM1_pos.ne']
      linarith
    have hx_ge : |b ⬝ᵥ v| / (C * |ε| * ‖WithLp.toLp 2 v‖) ≤ ‖WithLp.toLp 2 (x ε)‖ :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    exact hM_le.trans (hfrac.trans hx_ge)
  exact ⟨hno, hbound, htend⟩

/-- Specialization of `rank_drop_response_blowup` to affine pencils `S ε = S₀ + ε • S₁`. -/
theorem linear_rank_drop_response_blowup
    (S₀ S₁ : Matrix n n ℝ) (hS₀ : S₀.IsSymm)
    {v b : n → ℝ} (hv : S₀ *ᵥ v = 0) (hbv : b ⬝ᵥ v ≠ 0)
    (x : ℝ → n → ℝ) (hx : ∀ ε : ℝ, ε ≠ 0 → (S₀ + ε • S₁) *ᵥ x ε = b) :
    (∀ y : n → ℝ, S₀ *ᵥ y ≠ b) ∧
      (∀ ε : ℝ, ε ≠ 0 →
        |b ⬝ᵥ v| ≤ ‖S₁‖ * |ε| * ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (x ε)‖) ∧
      Tendsto (fun ε => ‖WithLp.toLp 2 (x ε)‖) (𝓝[≠] 0) atTop := by
  refine rank_drop_response_blowup (fun ε => S₀ + ε • S₁) S₀ hS₀ hv hbv (C := ‖S₁‖)
    (fun ε => ?_) x hx
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm]

end RankDropBlowup

end SingularSymmetricSystems

/-! ## Section 2: Symplectic Index-2 Drazin Splitting & Parabolic Symplectic Group -/

section SymplecticSplitting

variable {𝕜 : Type*} [CommRing 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Pure-mathematical consolidation of an infinitesimally symplectic endomorphism with an
index-at-most-2 Drazin splitting (`SymplecticIndex2Drazin`). -/
structure SymplecticIndexTwoSplit (𝕜 : Type*) [CommRing 𝕜] (V : Type*)
    [AddCommGroup V] [Module 𝕜 V] where
  toSymp : SymplecticIndex2Drazin 𝕜 V

/-- Constructive parameter-free witness for `SymplecticIndexTwoSplit ℝ (Fin 2 → ℝ)`. -/
def canonicalSymplecticIndexTwoSplit : SymplecticIndexTwoSplit ℝ (Fin 2 → ℝ) where
  toSymp := SymplecticIndex2Drazin.trivialReal

instance : Inhabited (SymplecticIndexTwoSplit ℝ (Fin 2 → ℝ)) :=
  ⟨canonicalSymplecticIndexTwoSplit⟩

namespace SymplecticIndexTwoSplit

/-- Induced complementary commuting core/radical partition. -/
def toCoreRadicalPartition (S : SymplecticIndexTwoSplit 𝕜 V) : CoreRadicalPartition 𝕜 V :=
  CoreRadicalPartition.ofIndex2Drazin S.toSymp.toIndex2Drazin

/-- Combined Fitting direct-sum decomposition, symplectic orthogonality, bilinear stability
decoupling, and square-zero nilpotency of the radical operator. -/
theorem fitting_and_symplectic_orthogonality (S : SymplecticIndexTwoSplit 𝕜 V) :
    IsCompl (LinearMap.range S.toSymp.Pcore) (LinearMap.range S.toSymp.Qrad) ∧
      IsSymplecticallyOrthogonal S.toSymp.ω S.toCoreRadicalPartition ∧
      (∀ x y : V, S.toSymp.stab x y =
        S.toSymp.ω (S.toSymp.Mcore x) (S.toSymp.Pcore y) +
          S.toSymp.ω (S.toSymp.Nrad x) (S.toSymp.Qrad y)) ∧
      S.toSymp.Nrad.comp S.toSymp.Nrad = 0 :=
  ⟨S.toSymp.isCompl_range_Pcore_range_Qrad,
   symplectic_orthogonality_bridge S.toSymp,
   S.toSymp.stab_decouple,
   S.toSymp.Nrad_sq_eq_zero⟩

end SymplecticIndexTwoSplit

/-- **General Index-1 Symplectic Kernel Obstruction**:
For any `ω`-skew-adjoint linear endomorphism `M` (`∀ x y, ω (M x) y + ω x (M y) = 0`),
two kernel vectors `q₁, q₂` with `ω q₁ q₂ ≠ 0` prevent `q₁` from lying in `range M`. -/
theorem index_one_symplectic_obstruction
    (ω : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜) (M : Module.End 𝕜 V)
    (hham : ∀ x y : V, ω (M x) y + ω x (M y) = 0)
    {q₁ q₂ : V} (hq₂ : M q₂ = 0) (hω : ω q₁ q₂ ≠ 0) :
    ¬ ∃ u : V, M u = q₁ := by
  rintro ⟨u, hu⟩
  apply hω
  have h1 : ω (M u) q₂ = -ω u (M q₂) := eq_neg_of_add_eq_zero_left (hham u q₂)
  rw [hu, hq₂, map_zero, neg_zero] at h1
  exact h1

/-- **Minimal Drazin Index on Length-2 Jordan Chains**:
If `D : Index2Drazin 𝕜 V` has a nonzero Jordan chain `D.M q = 0`, `D.M u = q`, `q ≠ 0`,
then every canonical Drazin inverse `D'` of `D.M` has index `k ≥ 2`, and both `q` and `u`
lie strictly in the Drazin radical (`Qrad q = q`, `Qrad u = u`, `Nrad u = q`). -/
theorem jordan_chain_min_drazin_index (D : Index2Drazin 𝕜 V)
    {q u : V} (hq : D.M q = 0) (hu : D.M u = q) (hq_ne : q ≠ 0) :
    (∀ k : ℕ, ∀ D' : Module.End 𝕜 V, IsDrazinInverse D.M D' k → 2 ≤ k) ∧
      D.Qrad q = q ∧ D.Qrad u = u ∧ D.Nrad u = q ∧ D.Pcore q = 0 ∧ D.Pcore u = 0 := by
  have hq2 : D.M (D.M q) = 0 := by rw [hq, map_zero]
  have hu2 : D.M (D.M u) = 0 := by rw [hu, hq]
  have hQq : D.Qrad q = q := D.Qrad_apply_eq_self_of_M_sq_eq_zero hq2
  have hQu : D.Qrad u = u := D.Qrad_apply_eq_self_of_M_sq_eq_zero hu2
  have hPq : D.Pcore q = 0 := D.Pcore_apply_eq_zero_of_M_sq_eq_zero hq2
  have hPu : D.Pcore u = 0 := D.Pcore_apply_eq_zero_of_M_sq_eq_zero hu2
  have hNu : D.Nrad u = q := by
    change D.M (D.Qrad u) = q
    rw [hQu, hu]
  refine ⟨fun k D' hD' => ?_, hQq, hQu, hNu, hPq, hPu⟩
  cases k with
  | zero =>
    exfalso
    have hpow : D.M (D' q) = q := by
      have h := congrArg (fun f : Module.End 𝕜 V => f q) hD'.power
      simpa [pow_succ, Module.End.one_eq_id, Module.End.mul_eq_comp,
        LinearMap.comp_apply] using h
    have hcomm : D.M (D' q) = D' (D.M q) := by
      have h := congrArg (fun f : Module.End 𝕜 V => f q) hD'.comm
      simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply] using h
    rw [hcomm, hq, map_zero] at hpow
    exact hq_ne hpow.symm
  | succ k =>
    cases k with
    | zero =>
      exfalso
      have hcommu : D.M (D' u) = D' q := by
        have h := congrArg (fun f : Module.End 𝕜 V => f u) hD'.comm
        simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply, hu] using h
      have hpoweru : D.M (D.M (D' u)) = q := by
        have h := congrArg (fun f : Module.End 𝕜 V => f u) hD'.power
        simpa [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply, hu] using h
      have hcommq : D.M (D' q) = 0 := by
        have h := congrArg (fun f : Module.End 𝕜 V => f q) hD'.comm
        have h' : D.M (D' q) = D' (D.M q) := by
          simpa only [Module.End.mul_eq_comp, LinearMap.comp_apply] using h
        rw [h', hq, map_zero]
      rw [hcommu, hcommq] at hpoweru
      exact hq_ne hpoweru.symm
    | succ k => exact Nat.le_add_left 2 k

/-- Parabolic linear automorphism `Φ(t) = I + t • S.Nrad` on `V` as a `LinearEquiv`. -/
def parabolicLinearEquiv (S : SymplecticIndex2Drazin 𝕜 V) (t : 𝕜) : V ≃ₗ[𝕜] V where
  toLinearMap := S.parabolicFlow t
  invFun := S.parabolicFlow (-t)
  left_inv x := by
    change ((S.parabolicFlow (-t)).comp (S.parabolicFlow t)) x = x
    rw [S.parabolicFlow_add (-t) t, neg_add_cancel, S.parabolicFlow_zero]
    rfl
  right_inv x := by
    change ((S.parabolicFlow t).comp (S.parabolicFlow (-t))) x = x
    rw [S.parabolicFlow_comp_neg]
    rfl

/-- Genuine one-parameter parabolic symplectic group homomorphism
`Multiplicative 𝕜 →* (V ≃ₗ[𝕜] V)` generated by `Nrad` (`Nrad² = 0`). -/
def parabolicSymplecticGroupHom (S : SymplecticIndex2Drazin 𝕜 V) :
    Multiplicative 𝕜 →* (V ≃ₗ[𝕜] V) where
  toFun t := parabolicLinearEquiv S (Multiplicative.toAdd t)
  map_one' := by
    ext x
    simp [parabolicLinearEquiv, S.parabolicFlow_zero]
  map_mul' t₁ t₂ := by
    ext x
    change S.parabolicFlow (Multiplicative.toAdd t₁ + Multiplicative.toAdd t₂) x =
      S.parabolicFlow (Multiplicative.toAdd t₁) (S.parabolicFlow (Multiplicative.toAdd t₂) x)
    rw [← S.parabolicFlow_add]
    rfl

/-- **Parabolic Symplectic Group Theorem**:
`parabolicSymplecticGroupHom S` forms a 1-parameter symplectic automorphism group preserving
`S.ω`, `S.Nrad`, `S.stab`, and acting as the coordinate shear `(a, b) ↦ (a + t * b, b)` on
any length-2 Jordan chain. -/
theorem parabolic_symplectic_group (S : SymplecticIndex2Drazin 𝕜 V) (t : 𝕜) :
    let Φ := parabolicSymplecticGroupHom S
    (Φ (Multiplicative.ofAdd (0 : 𝕜)) = 1) ∧
    (∀ t₁ t₂ : 𝕜,
      Φ (Multiplicative.ofAdd (t₁ + t₂)) =
        Φ (Multiplicative.ofAdd t₁) * Φ (Multiplicative.ofAdd t₂)) ∧
    ((Φ (Multiplicative.ofAdd t))⁻¹ = Φ (Multiplicative.ofAdd (-t))) ∧
    (∀ x y : V, S.ω (Φ (Multiplicative.ofAdd t) x) (Φ (Multiplicative.ofAdd t) y) = S.ω x y) ∧
    (∀ x : V, S.Nrad (Φ (Multiplicative.ofAdd t) x) = S.Nrad x) ∧
    (∀ x y : V, S.stab (Φ (Multiplicative.ofAdd t) x) (Φ (Multiplicative.ofAdd t) y) =
      S.stab x y) ∧
    (∀ q u : V, S.M q = 0 → S.M u = q → ∀ a b : 𝕜,
      Φ (Multiplicative.ofAdd t) (a • q + b • u) = (a + t * b) • q + b • u) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (parabolicSymplecticGroupHom S).map_one
  · intro t₁ t₂
    exact (parabolicSymplecticGroupHom S).map_mul (Multiplicative.ofAdd t₁) (Multiplicative.ofAdd t₂)
  · apply mul_eq_one_iff_inv_eq.mp
    rw [← (parabolicSymplecticGroupHom S).map_mul, ← ofAdd_add, add_neg_cancel,
      ofAdd_zero, (parabolicSymplecticGroupHom S).map_one]
  · intro x y
    exact S.parabolicFlow_preserves_symp t x y
  · intro x
    exact S.parabolicFlow_Nrad_invariant t x
  · intro x y
    exact S.parabolicFlow_preserves_stab t x y
  · intro q u hq hu a b
    have hNq : S.Nrad q = 0 := (S.kernel_mode_is_radical q hq).2.2
    have hQu : S.Qrad u = u := S.Qrad_apply_eq_self_of_M_sq_eq_zero (by rw [hu, hq])
    have hNu : S.Nrad u = q := by
      change S.M (S.Qrad u) = q
      rw [hQu, hu]
    change squareZeroLinearFlow S.Nrad t (a • q + b • u) = (a + t * b) • q + b • u
    exact squareZeroLinearFlow_chain S.Nrad q u hNq hNu a b t

end SymplecticSplitting

/-! ## Section 3: Static-to-Jordan Bridge & Matrix-Jordan Invariants -/

section StaticJordanAndMatrixInvariants

/-- **Static-to-Jordan Symplectic Chain Bridge**:
Any nonzero kernel mode `H *ᵥ v = 0` and compatible shifted equation
`H *ᵥ z = -(J *ᵥ v)` (`J² = -1`, `Jᵀ = -J`) embed into `SymplecticIndex2Drazin`
for `M = J * H` with linearly independent radical chain `{v, z}`, bilinear pairing
`responseValue (-(J *ᵥ v)) z = D.ω v z`, and parabolic shear action. -/
theorem static_to_symplectic_jordan_bridge
    {n : Type*} [Fintype n] [DecidableEq n]
    (D : SymplecticIndex2Drazin ℝ (n → ℝ))
    (J H : Matrix n n ℝ) (v z : n → ℝ)
    (hv : v ≠ 0) (hJ : J * J = -1) (hJt : J.transpose = -J)
    (hHv : H *ᵥ v = 0) (hHz : H *ᵥ z = -(J *ᵥ v))
    (hM : D.M = Matrix.mulVecLin (J * H))
    (hω : ∀ x y, D.ω x y = x ⬝ᵥ (J *ᵥ y)) :
    D.M v = 0 ∧ D.M z = v ∧ D.M (D.M z) = 0 ∧ D.M z ≠ 0 ∧
      D.Qrad v = v ∧ D.Qrad z = z ∧ D.Nrad z = v ∧
      responseValue (-(J *ᵥ v)) z = D.ω v z ∧
      (∀ a b : ℝ, a • v + b • z = 0 → a = 0 ∧ b = 0) ∧
      (∀ t a b : ℝ,
        (parabolicSymplecticGroupHom D (Multiplicative.ofAdd t)) (a • v + b • z) =
          (a + t * b) • v + b • z) := by
  obtain ⟨hMv, hMz, hMz_ne, hQv, _, hQz, _, hNz, hpair⟩ :=
    static_solution_to_drazin_chain D J H v z hv hJ hJt hHv hHz hM hω
  have hM2z : D.M (D.M z) = 0 := by rw [hMz, hMv]
  have hlin : ∀ a b : ℝ, a • v + b • z = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have hMab := congrArg D.M hab
    rw [map_add, map_smul, map_smul, hMv, hMz, smul_zero, zero_add, map_zero] at hMab
    have hb : b = 0 := (smul_eq_zero.mp hMab).resolve_right hv
    rw [hb, zero_smul, add_zero] at hab
    have ha : a = 0 := (smul_eq_zero.mp hab).resolve_right hv
    exact ⟨ha, hb⟩
  have hshear : ∀ t a b : ℝ,
      (parabolicSymplecticGroupHom D (Multiplicative.ofAdd t)) (a • v + b • z) =
        (a + t * b) • v + b • z := by
    intro t a b
    have hNv : D.Nrad v = 0 := (D.kernel_mode_is_radical v hMv).2.2
    change squareZeroLinearFlow D.Nrad t (a • v + b • z) = (a + t * b) • v + b • z
    exact squareZeroLinearFlow_chain D.Nrad v z hNv hNz a b t
  exact ⟨hMv, hMz, hM2z, hMz_ne, hQv, hQz, hNz, hpair, hlin, hshear⟩

/-- **Matrix-Jordan Drazin vs. Moore–Penrose Contrast**:
On `jordan2 μ = !![0, μ; 0, 0]` (`μ ≠ 0`), `0` is the canonical index-2 Drazin inverse
(so the Drazin radical projector `Qrad = I` preserves the entire 2-dimensional block),
whereas the Moore–Penrose projection `J * J⁺` is Hermitian and idempotent yet fails to
commute with `J`, cutting across the Jordan block. -/
theorem matrix_jordan_drazin_vs_moore_penrose (μ : ℝ) (hμ : μ ≠ 0) :
    let J := jordan2 μ
    let P_mp := jordan2 μ * jordan2MP μ
    J * J = 0 ∧
      IsDrazinInverse J 0 2 ∧
      IsMoorePenroseInverse J (jordan2MP μ) ∧
      P_mp * P_mp = P_mp ∧
      P_mpᴴ = P_mp ∧
      J * P_mp ≠ P_mp * J := by
  intro J P_mp
  have hmp := moorePenrose_partition_failure μ hμ
  have hvs := jordan2_moorePenrose_vs_drazin μ hμ
  exact ⟨hvs.1, hvs.2.1, hvs.2.2.1, hmp.1, hmp.2.1, hmp.2.2⟩

/-- Mandatory Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end StaticJordanAndMatrixInvariants

end InfoGeometry.PureMath.SingularSymplecticDrazin

end noncomputable section
