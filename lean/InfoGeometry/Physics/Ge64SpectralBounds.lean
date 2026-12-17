/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OzakiFiniteArithmeticBounds
import InfoGeometry.Physics.NuclearVMICoriolisOctupole
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Spectral Enclosure & Ozaki Accumulation Bounds for ⁶⁴Ge Hamiltonians

This module bridges `OzakiFiniteArithmeticBounds` (INT8 → INT32 CRT tile bounds) and
`NuclearVMICoriolisOctupole` (variational VMI + 2x2 Coriolis mixing) with rigorous finite-matrix
spectral enclosure bounds:

1. **Extended Signed INT8 → INT32 Accumulation Bounds**:
   - `signed_int8_dot_abs_le_mul`: general `K`-term signed INT8 dot-product bound `|∑ aᵢ cᵢ| ≤ K * 16384`.
   - `signed_int8_dot_abs_le_int32_max`: guarantees no signed INT32 overflow for any inner dimension
     `K ≤ 131071` (covering `K = 2048` and `K = 16384` in a single accumulation pass).

2. **Gershgorin Circle Theorem (`Matrix (Fin n) (Fin n) ℝ`)**:
   - `gershgorin_eigenvalue_bound` & `gershgorin_abs_eigenvalue_le`: every real eigenvalue `μ`
     of a real `n × n` matrix lies in at least one Gershgorin disc `|μ - Hᵢᵢ| ≤ ∑_{j ≠ i} |Hᵢⱼ|`.

3. **Krylov / Ritz Residual Spectral Enclosure (`Matrix.IsHermitian`)**:
   - `krylov_ritz_eigenvalue_distance_le_residual`: for any unit Ritz vector `u` and Ritz value `θ`
     of a real symmetric matrix `H`, at least one exact eigenvalue `λᵢ` satisfies `|λᵢ - θ| ≤ ‖H u - θ u‖`.
   - `perturbed_krylov_eigenvalue_bound`: propagates a quantized/CRT matvec approximation error
     `‖w_q - H u‖ ≤ ε` directly into the eigenvalue enclosure `|λᵢ - θ| ≤ ‖w_q - θ u‖ + ε`.

4. **⁶⁴Ge Coupled Coriolis Doublet Specialization**:
   - `ge64_coriolis_gershgorin_bound`: specializes Gershgorin's disc bound to `coriolisMatrix E0 E1 V`,
     showing every eigenvalue lies within `|V|` of `E0` or `E1`.
-/

namespace InfoGeometry.Physics.Ge64SpectralBounds

open scoped BigOperators InnerProductSpace Matrix
open InfoGeometry.Canonical.OzakiFiniteArithmeticBounds
open InfoGeometry.Physics.NuclearVMICoriolisOctupole

/-! ## 1. Extended Signed INT8 → INT32 Accumulation Bounds -/

/-- Each pairwise product of signed INT8 entries satisfies `|a * c| ≤ 16384`. -/
lemma signed_int8_mul_abs_le (a c : ℤ)
    (ha : -128 ≤ a ∧ a ≤ 127) (hc : -128 ≤ c ∧ c ≤ 127) :
    |a * c| ≤ 16384 := by
  rw [abs_mul]
  have hia : |a| ≤ 128 := abs_le.mpr ⟨ha.1, by linarith [ha.2]⟩
  have hic : |c| ≤ 128 := abs_le.mpr ⟨hc.1, by linarith [hc.2]⟩
  calc
    |a| * |c| ≤ 128 * 128 := mul_le_mul hia hic (abs_nonneg _) (by norm_num)
    _ = 16384 := by norm_num

/-- General `K`-term signed INT8 dot-product bound: `|∑ i, a i * c i| ≤ K * 16384`. -/
theorem signed_int8_dot_abs_le_mul
    {K : ℕ} (a c : Fin K → ℤ)
    (ha : ∀ i, -128 ≤ a i ∧ a i ≤ 127)
    (hc : ∀ i, -128 ≤ c i ∧ c i ≤ 127) :
    |∑ i : Fin K, a i * c i| ≤ (K : ℤ) * 16384 := by
  calc
    |∑ i : Fin K, a i * c i| ≤ ∑ i : Fin K, |a i * c i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin K, (16384 : ℤ) :=
      Finset.sum_le_sum fun i _ => signed_int8_mul_abs_le (a i) (c i) (ha i) (hc i)
    _ = (K : ℤ) * 16384 := by simp

/-- For any inner dimension `K ≤ 131071` (`2^17 - 1`, covering `K = 2048` and `K = 16384`),
the signed INT8 dot product fits strictly within signed INT32 (`[-2^31, 2^31 - 1]`). -/
theorem signed_int8_dot_abs_le_int32_max
    {K : ℕ} (hK : K ≤ 131071) (a c : Fin K → ℤ)
    (ha : ∀ i, -128 ≤ a i ∧ a i ≤ 127)
    (hc : ∀ i, -128 ≤ c i ∧ c i ≤ 127) :
    |∑ i : Fin K, a i * c i| ≤ 2 ^ 31 - 1 := by
  calc
    |∑ i : Fin K, a i * c i| ≤ (K : ℤ) * 16384 :=
      signed_int8_dot_abs_le_mul a c ha hc
    _ ≤ (131071 : ℤ) * 16384 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by norm_num)
    _ ≤ 2 ^ 31 - 1 := by norm_num

/-! ## 2. Gershgorin Circle Theorem for Real Matrices -/

/-- Row Gershgorin disc radius `∑_{j ≠ i} |H i j|` for a real square matrix. -/
noncomputable def gershgorinRadius {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, |H i j|

theorem gershgorinRadius_nonneg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ gershgorinRadius H i :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- **Gershgorin Circle Theorem (Real Matrices)**: Every eigenvalue `μ` with eigenvector `v ≠ 0`
of `H` lies inside at least one row Gershgorin disc `|μ - H i i| ≤ gershgorinRadius H i`. -/
theorem gershgorin_eigenvalue_bound {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : v ≠ 0) {μ : ℝ} (hμ : H *ᵥ v = μ • v) :
    ∃ i : Fin n, |μ - H i i| ≤ gershgorinRadius H i := by
  have hne : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨i, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun k => |v k|) hnonempty
  have hvi_pos : 0 < |v i| := lt_of_lt_of_le (abs_pos.mpr hi₀) (hmax i₀ (Finset.mem_univ i₀))
  have hrow : (H *ᵥ v) i = μ * v i := by
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hμ i
  have hsplit : H i i * v i + ∑ j ∈ Finset.univ.erase i, H i j * v j = μ * v i := by
    rw [Finset.add_sum_erase Finset.univ (fun j => H i j * v j) (Finset.mem_univ i)]
    simpa [Matrix.mulVec, dotProduct] using hrow
  have hdiff : (μ - H i i) * v i = ∑ j ∈ Finset.univ.erase i, H i j * v j := by linarith
  have hbound : |μ - H i i| * |v i| ≤ gershgorinRadius H i * |v i| := by
    calc
      |μ - H i i| * |v i| = |(μ - H i i) * v i| := (abs_mul _ _).symm
      _ = |∑ j ∈ Finset.univ.erase i, H i j * v j| := by rw [hdiff]
      _ ≤ ∑ j ∈ Finset.univ.erase i, |H i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i, |H i j| * |v j| := by simp_rw [abs_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase i, |H i j| * |v i| := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (abs_nonneg _)
      _ = gershgorinRadius H i * |v i| := by
        rw [gershgorinRadius, Finset.sum_mul]
  exact ⟨i, le_of_mul_le_mul_right hbound hvi_pos⟩

/-- Spectral-radius corollary of Gershgorin's theorem: `∃ i, |μ| ≤ |H i i| + gershgorinRadius H i`. -/
theorem gershgorin_abs_eigenvalue_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    {v : Fin n → ℝ} (hv : v ≠ 0) {μ : ℝ} (hμ : H *ᵥ v = μ • v) :
    ∃ i : Fin n, |μ| ≤ |H i i| + gershgorinRadius H i := by
  obtain ⟨i, hi⟩ := gershgorin_eigenvalue_bound H hv hμ
  refine ⟨i, ?_⟩
  calc
    |μ| = |(μ - H i i) + H i i| := by ring_nf
    _ ≤ |μ - H i i| + |H i i| := abs_add_le _ _
    _ ≤ gershgorinRadius H i + |H i i| := by linarith
    _ = |H i i| + gershgorinRadius H i := add_comm _ _

/-- Entrywise bounded perturbation between an exact Hamiltonian `H` and its CRT/quantized
surrogate `H_tilde`. -/
def isBoundedPerturbation {n : ℕ} (H H_tilde : Matrix (Fin n) (Fin n) ℝ) (ε_crt : ℝ) : Prop :=
  ∀ i j : Fin n, |H_tilde i j - H i j| ≤ ε_crt

/-- Perturbed Gershgorin radius bound under entrywise bounded CRT quantization residual `ε_crt`. -/
theorem perturbed_gershgorin_radius_bound {n : ℕ}
    (H H_tilde : Matrix (Fin n) (Fin n) ℝ) (ε_crt : ℝ)
    (hpert : isBoundedPerturbation H H_tilde ε_crt) (i : Fin n) :
    gershgorinRadius H_tilde i ≤ gershgorinRadius H i + ((n - 1 : ℕ) : ℝ) * ε_crt := by
  unfold gershgorinRadius
  have hterm : ∀ j ∈ Finset.univ.erase i, |H_tilde i j| ≤ |H i j| + ε_crt := by
    intro j _
    calc
      |H_tilde i j| = |(H_tilde i j - H i j) + H i j| := by ring_nf
      _ ≤ |H_tilde i j - H i j| + |H i j| := abs_add_le _ _
      _ ≤ ε_crt + |H i j| := by linarith [hpert i j]
      _ = |H i j| + ε_crt := add_comm _ _
  calc
    ∑ j ∈ Finset.univ.erase i, |H_tilde i j|
      ≤ ∑ j ∈ Finset.univ.erase i, (|H i j| + ε_crt) := Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.univ.erase i, |H i j|) + ∑ _j ∈ Finset.univ.erase i, ε_crt :=
        Finset.sum_add_distrib
    _ = (∑ j ∈ Finset.univ.erase i, |H i j|) + ((Finset.univ.erase i).card : ℝ) * ε_crt := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∑ j ∈ Finset.univ.erase i, |H i j|) + ((n - 1 : ℕ) : ℝ) * ε_crt := by
        have hcard : (Finset.univ.erase i).card = n - 1 := by simp
        rw [hcard]

/-! ## 3. Krylov / Ritz Residual Spectral Enclosure (Symmetric Matrices) -/

private lemma exists_abs_le_of_weighted_sum_sq {n : ℕ}
    (d w : Fin n → ℝ) (r_norm : ℝ) (hr_nonneg : 0 ≤ r_norm)
    (hsum_w : ∑ i : Fin n, (w i) ^ 2 = 1)
    (hsum_dw : r_norm ^ 2 = ∑ i : Fin n, (d i) ^ 2 * (w i) ^ 2) :
    ∃ i : Fin n, |d i| ≤ r_norm := by
  by_contra hlt
  push Not at hlt
  have hex : ∃ i₀ : Fin n, 0 < (w i₀) ^ 2 := by
    by_contra h0
    push Not at h0
    have hzero : ∑ i : Fin n, (w i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (sq_nonneg _)
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      r_norm ^ 2 * (w i) ^ 2 ≤ (d i) ^ 2 * (w i) ^ 2 := by
    intro i _
    have hsq : r_norm ^ 2 ≤ (d i) ^ 2 := by
      nlinarith [hlt i, sq_abs (d i), hr_nonneg]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hterm_lt : ∃ i ∈ (Finset.univ : Finset (Fin n)),
      r_norm ^ 2 * (w i) ^ 2 < (d i) ^ 2 * (w i) ^ 2 := by
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hsq : r_norm ^ 2 < (d i₀) ^ 2 := by
      nlinarith [hlt i₀, sq_abs (d i₀), hr_nonneg]
    exact mul_lt_mul_of_pos_right hsq hi₀
  have hsum_lt := Finset.sum_lt_sum hterm_le hterm_lt
  rw [← Finset.mul_sum, hsum_w, mul_one, ← hsum_dw] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma ritz_bound_of_orthonormalBasis {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : LinearMap.IsSymmetric T)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (ev : Fin n → ℝ) (hBi : ∀ i : Fin n, T (b i) = ev i • b i)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (θ : ℝ) :
    ∃ i : Fin n, |ev i - θ| ≤ ‖T u - θ • u‖ := by
  let r : EuclideanSpace ℝ (Fin n) := T u - θ • u
  have hcoord : ∀ i : Fin n, b.repr r i = (ev i - θ) * b.repr u i := fun i => by
    rw [b.repr_apply_apply]
    dsimp only [r]
    rw [inner_sub_right, inner_smul_right]
    have h1 : ⟪b i, T u⟫_ℝ = ev i * ⟪b i, u⟫_ℝ := by
      rw [← hT (b i) u, hBi i, real_inner_smul_left]
    rw [h1, ← b.repr_apply_apply, ← sub_mul]
  have hr_sq : ‖r‖ ^ 2 = ∑ i : Fin n, (ev i - θ) ^ 2 * (b.repr u i) ^ 2 := by
    rw [← b.repr.norm_map r, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord i, Real.norm_eq_abs, sq_abs]
    ring
  have hu_sq : ∑ i : Fin n, (b.repr u i) ^ 2 = 1 := by
    have hu_eq : ‖b.repr u‖ ^ 2 = ∑ i : Fin n, (b.repr u i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    rw [← hu_eq, b.repr.norm_map u, hu, one_pow]
  exact exists_abs_le_of_weighted_sum_sq
    (fun i => ev i - θ) (fun i => b.repr u i) ‖r‖ (norm_nonneg r) hu_sq hr_sq

set_option maxHeartbeats 400000 in
/-- **Krylov / Ritz Residual Theorem**: For any real symmetric (`IsHermitian`) `n × n` matrix `H`,
any unit vector `u` (`‖u‖ = 1`), and any scalar shift `θ`, there exists an exact eigenvalue
`hH.eigenvalues i` within `‖H u - θ u‖` of `θ`. -/
theorem krylov_ritz_eigenvalue_distance_le_residual {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (θ : ℝ) :
    ∃ i : Fin n,
      |hH.eigenvalues i - θ| ≤ ‖(WithLp.toLp 2 (H *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin n)) - θ • u‖ := by
  have hSymm : LinearMap.IsSymmetric (Matrix.toEuclideanLin H) :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hBi (i : Fin n) :
      Matrix.toEuclideanLin H (hH.eigenvectorBasis i) =
        hH.eigenvalues i • hH.eigenvectorBasis i := by
    ext k
    exact congr_fun (hH.mulVec_eigenvectorBasis i) k
  obtain ⟨i, hi⟩ := ritz_bound_of_orthonormalBasis (Matrix.toEuclideanLin H) hSymm
    hH.eigenvectorBasis hH.eigenvalues hBi u hu θ
  have hTu : Matrix.toEuclideanLin H u =
      (WithLp.toLp 2 (H *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin n)) := by
    ext k
    rfl
  exact ⟨i, by rw [← hTu]; exact hi⟩

/-- **Quantized / Ozaki CRT Perturbed Krylov Enclosure**: If a quantized or CRT matrix-vector product
`w_q` approximates `H u` within `‖w_q - H u‖ ≤ ε`, any exact eigenvalue distance from `θ` is
bounded by the observed residual `‖w_q - θ u‖` plus `ε`. -/
theorem perturbed_krylov_eigenvalue_bound {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (u w_q : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (θ ε : ℝ)
    (hpert : ‖w_q - (WithLp.toLp 2 (H *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ ε) :
    ∃ i : Fin n, |hH.eigenvalues i - θ| ≤ ‖w_q - θ • u‖ + ε := by
  obtain ⟨i, hi⟩ := krylov_ritz_eigenvalue_distance_le_residual hH u hu θ
  have htri :
      ‖(WithLp.toLp 2 (H *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin n)) - θ • u‖ ≤
        ‖w_q - θ • u‖ + ‖w_q - (WithLp.toLp 2 (H *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin n))‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub
      (WithLp.toLp 2 (H *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin n)) w_q (θ • u)
    rw [norm_sub_rev (WithLp.toLp 2 (H *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin n)) w_q, add_comm] at h
    exact h
  refine ⟨i, ?_⟩
  linarith [hi, htri, hpert]

/-! ## 4. ⁶⁴Ge Coupled Coriolis Doublet Specialization -/

/-- For the `2 × 2` Coriolis mixing matrix `coriolisMatrix E0 E1 V`, every eigenvalue `μ` satisfies
either `|μ - E0| ≤ |V|` or `|μ - E1| ≤ |V|`. -/
theorem ge64_coriolis_gershgorin_bound (E0 E1 V : ℝ)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) {μ : ℝ}
    (hμ : coriolisMatrix E0 E1 V *ᵥ v = μ • v) :
    |μ - E0| ≤ |V| ∨ |μ - E1| ≤ |V| := by
  obtain ⟨i, hi⟩ := gershgorin_eigenvalue_bound (coriolisMatrix E0 E1 V) hv hμ
  fin_cases i
  · left
    dsimp only at hi
    simpa [gershgorinRadius, coriolisMatrix, Fin.sum_univ_two] using hi
  · right
    dsimp only at hi
    simpa [gershgorinRadius, coriolisMatrix, Fin.sum_univ_two] using hi

end InfoGeometry.Physics.Ge64SpectralBounds
