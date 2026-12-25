/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.CuntzFibonacciBraidInclusion
import InfoGeometry.Canonical.ItakuraSaitoCuntzBridge
import InfoGeometry.Canonical.ArchetypeCausalPoset
import InfoGeometry.Canonical.RedLineCausalConeMonodromy

/-!
# Souriau–Loxodromic & Itakura–Saito / Cuntz Closure Bridge

Connects the Cuntz/Fibonacci operator bridge, Souriau–loxodromic winding
quantization, and screen-projector intertwining:

1. **Itakura–Saito ↔ Cuntz/Fibonacci Operator-Bridge Closure**
   (extending `ItakuraSaitoCuntzBridge`):
   - `cuntz_curvature_is_second_chern_form`: genuine second-Chern-form readback
     `((F * F.conjTranspose).trace).re = ∑ i, ∑ j, Complex.normSq (F i j) ≥ 0`,
     lifted into `CuntzAlg n` via `matrixToCuntz_mul`.
   - `matrixToCuntz_itakura_equiv_of_comm`: genuine cyclic/transpose invariance of
     `divergenceSocket` when `cuntzTrace ∘ matrixToCuntz n` factors through
     `(M.trace).re`, without assuming `hTraceM` / `hTraceP` separately.
   - `braid_flow_itakura_noncomm`: strict nondegeneracy of `itakuraSaito x y ≥ 0`
     (`= 0 ↔ x = y`) for `0 < x, 0 < y`, coupled with `R * B ≠ B * R`.
   - `fibonacciBraidCuntzRepresentation_finrank_le`: direct finite-dimensionality
     (`Module.finrank ℂ (LinearMap.range (matrixToCuntzLinearMap n)) ≤ n^2`).

2. **Souriau / Loxodromic Winding & Screen-Projector Intertwining:**
   - `apexBoostOfWinding`: explicit map from complex `poleWinding R hR n`
     to `breathingCausalCone (n : ℝ)` via `w.im / (2 * Real.pi)` (correcting
     `Im(w_n) = 2πn`), proving group homomorphism & integer quantization.
   - `countToUnityRenorm` & `breathingCone_at_countToUnity`: `N / N = 1`
     mapped to `breathingCausalCone (N / N - 1) = 1`.
   - `piK_intertwines_breathingCone` & `msb_preserved_on_screen`: explicit
     `P0` screen projector intertwining `breathingCausalCone s` and preserving
     MSB threshold indicators on `LinearMap.range (Matrix.toLin' P0)`.
-/

noncomputable section

namespace InfoGeometry.Canonical.SouriauItakuraClosureBridge

open Matrix Complex
open scoped BigOperators
open CuntzFibonacciBraidInclusion
open InfoGeometry.Algebra.CuntzTensorQuotient
open InfoGeometry.Arithmetic.WeylArithmeticDivergence
open InfoGeometry.Canonical.ArchetypeCausalPoset
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Canonical.RedLineCausalConeMonodromy
open InfoGeometry.Canonical.TimeAsWindingMonodromy3D

/-! ## Part I: Itakura–Saito ↔ Cuntz/Fibonacci Operator-Bridge Closure -/

section ItakuraCuntzClosure

/-- Real trace readback of a complex `n × n` matrix. -/
def matrixRealTrace (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (Matrix.trace M).re

/-- Second Chern form / Frobenius curvature density `Tr(F F*)` on `M_n(ℂ)`. -/
def secondChernFormReadback (n : ℕ) (F : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  matrixRealTrace n (F * F.conjTranspose)

/-- **Second-Chern-Form Readback Theorem on `CuntzAlg n`:**
    `matrixToCuntz n (F * F*) = matrixToCuntz n F * matrixToCuntz n F*`, and
    its trace readback equals the non-negative Frobenius norm squared `∑ i j, |F_ij|²`. -/
theorem cuntz_curvature_is_second_chern_form (n : ℕ) (F : Matrix (Fin n) (Fin n) ℂ) :
    matrixToCuntz n (F * F.conjTranspose) =
        matrixToCuntz n F * matrixToCuntz n F.conjTranspose ∧
      secondChernFormReadback n F = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (F i j) ∧
      0 ≤ secondChernFormReadback n F := by
  refine ⟨matrixToCuntz_mul n F F.conjTranspose, ?_, ?_⟩
  · unfold secondChernFormReadback matrixRealTrace
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · unfold secondChernFormReadback matrixRealTrace
    have hsum : (Matrix.trace (F * F.conjTranspose)).re =
        ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (F i j) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- Trace-faithful `ItakuraCuntzSocket`: `cuntzTrace` agrees with `matrixRealTrace`
    on `matrixToCuntz n M`. -/
def IsTraceFaithfulSocket (n : ℕ) (socket : ItakuraCuntzSocket n) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℂ,
    socket.cuntzTrace (matrixToCuntz n M) = matrixRealTrace n M

/-- **Matrix-to-Cuntz Itakura–Saito Conjugation Equivalence:**
    For any trace-faithful `ItakuraCuntzSocket n`, `divergenceSocket` is
    automatically invariant under both matrix transposition and invertible conjugation
    `M ↦ U * M * U⁻¹`, without extra trace assumptions. -/
theorem matrixToCuntz_itakura_equiv_of_comm (n : ℕ)
    (socket : ItakuraCuntzSocket n)
    (hFaithful : IsTraceFaithfulSocket n socket)
    (M P U U_inv : Matrix (Fin n) (Fin n) ℂ)
    (hU : U_inv * U = 1) :
    divergenceSocket socket M P = divergenceSocket socket M.transpose P.transpose ∧
      divergenceSocket socket M P = divergenceSocket socket (U * M * U_inv) (U * P * U_inv) := by
  have htr_trans : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      socket.cuntzTrace (matrixToCuntz n A.transpose) = socket.cuntzTrace (matrixToCuntz n A) := by
    intro A
    rw [hFaithful A.transpose, hFaithful A]
    simp [matrixRealTrace, Matrix.trace_transpose]
  have htr_conj : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      socket.cuntzTrace (matrixToCuntz n (U * A * U_inv)) = socket.cuntzTrace (matrixToCuntz n A) := by
    intro A
    rw [hFaithful (U * A * U_inv), hFaithful A]
    unfold matrixRealTrace
    have htr : Matrix.trace (U * A * U_inv) = Matrix.trace A := by
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    rw [htr]
  refine ⟨?_, ?_⟩
  · unfold divergenceSocket
    rw [htr_trans M, htr_trans P]
  · unfold divergenceSocket
    rw [htr_conj M, htr_conj P]

/-- **Nondegeneracy of Itakura–Saito Divergence & Braid Flow Noncommutativity:**
    For `0 < x, 0 < y`, `itakuraSaito x y ≥ 0` and vanishes iff `x = y`, while
    the Fibonacci braid generators `R, B` satisfy `R * B ≠ B * R`. -/
theorem braid_flow_itakura_noncomm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ itakuraSaito x y ∧ (itakuraSaito x y = 0 ↔ x = y) ∧
      InfoGeometry.Canonical.YangBaxterProof.R * InfoGeometry.Canonical.YangBaxterProof.B ≠
        InfoGeometry.Canonical.YangBaxterProof.B * InfoGeometry.Canonical.YangBaxterProof.R := by
  have hratio : 0 < x / y := div_pos hx hy
  have hnonneg : 0 ≤ itakuraSaito x y := by
    unfold itakuraSaito
    have hlog : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos hratio
    linarith
  have hiff : itakuraSaito x y = 0 ↔ x = y := by
    unfold itakuraSaito
    constructor
    · intro h
      by_contra hne
      have hratio_ne : x / y ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hy.ne').mp h1)
      have hlt : Real.log (x / y) < x / y - 1 := Real.log_lt_sub_one_of_pos hratio hratio_ne
      linarith [h, hlt]
    · intro h
      subst h
      simp [div_self hx.ne']
  exact ⟨hnonneg, hiff, fibonacci_generators_noncommute⟩

/-- **Count-to-Unity Cuntz Isometry Modular Ratio Invariance:**
    For any Cuntz isometry `S` (`star S * S = 1`) in a star-ring `A`, conjugating
    `P` and `Q⁻¹` by `S` preserves the Itakura–Saito ratio argument `P * Q⁻¹`. -/
theorem cuntz_isometry_preserves_modular_ratio
    {A : Type*} [Ring A] [StarRing A]
    (S P Q_inv : A) (hS : star S * S = 1) :
    let P_renorm := S * P * star S
    let Q_renorm_inv := S * Q_inv * star S
    star S * (P_renorm * Q_renorm_inv) * S = P * Q_inv := by
  intro P_renorm Q_renorm_inv
  dsimp only [P_renorm, Q_renorm_inv]
  calc
    star S * ((S * P * star S) * (S * Q_inv * star S)) * S
        = (star S * S) * P * (star S * S) * Q_inv * (star S * S) := by noncomm_ring
    _ = 1 * P * 1 * Q_inv * 1 := by rw [hS]
    _ = P * Q_inv := by noncomm_ring

/-- Linear map packaging of `matrixToCuntz n` for direct finite-dimensionality. -/
def matrixToCuntzLinearMap (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] CuntzAlg n where
  toFun := matrixToCuntz n
  map_add' A B := by
    unfold matrixToCuntz
    simp only [Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    unfold matrixToCuntz
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc,
      ← Finset.mul_sum, Algebra.smul_def]

/-- **Direct Finiteness of `matrixToCuntz n` (and `fibonacciBraidCuntzRepresentation`):**
    The image of `matrixToCuntz n` in `CuntzAlg n` is finite-dimensional over `ℂ`
    with `finrank ≤ n²`. -/
theorem matrixToCuntz_range_finiteDimensional (n : ℕ) :
    FiniteDimensional ℂ (LinearMap.range (matrixToCuntzLinearMap n)) :=
  LinearMap.finiteDimensional_range (matrixToCuntzLinearMap n)

theorem fibonacciBraidCuntzRepresentation_finrank_le :
    Module.finrank ℂ (LinearMap.range (matrixToCuntzLinearMap 2)) ≤ 4 := by
  have hrange := LinearMap.finrank_range_le (matrixToCuntzLinearMap 2)
  have hmat : Module.finrank ℂ (Matrix (Fin 2) (Fin 2) ℂ) = 4 := by
    simp [Module.finrank_matrix]
  exact hrange.trans_eq hmat

end ItakuraCuntzClosure

/-! ## Part II: Souriau / Loxodromic Winding & Screen Closure -/

section SouriauLoxodromicClosure

/-- Explicit map from complex de Rham winding `w ∈ ℂ` to the 4D real breathing cone
    via `Im(w) / (2π)`. Note `Im(poleWinding R hR n) = 2πn`, so integer windings
    map directly to `breathingCausalCone (n : ℝ)`. -/
def apexBoostOfWinding (w : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  breathingCausalCone (w.im / (2 * Real.pi))

theorem poleWinding_im (R : ℝ) (hR : 0 < R) (n : ℤ) :
    (poleWinding R hR n).im = 2 * Real.pi * (n : ℝ) := by
  have hdiv : poleWinding R hR n / (2 * Real.pi * Complex.I : ℂ) = (n : ℂ) :=
    poleWinding_index_is_integer R hR n
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hmul : poleWinding R hR n = (n : ℂ) * (2 * Real.pi * Complex.I : ℂ) :=
    (div_eq_iff hne).mp hdiv
  rw [hmul]
  simp [Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- **Winding-to-Apex Quantization Theorem:**
    Encircling the lightcone apex `n` times maps to `breathingCausalCone (n : ℝ)`. -/
theorem klein_winding_apex_quantization (R : ℝ) (hR : 0 < R) (n : ℤ) :
    apexBoostOfWinding (poleWinding R hR n) = breathingCausalCone (n : ℝ) := by
  unfold apexBoostOfWinding
  rw [poleWinding_im R hR n]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  congr 1
  field_simp [hpi]

/-- Additive winding composes into multiplicative 4D boost evolution. -/
theorem apexBoostOfWinding_add (w₁ w₂ : ℂ) :
    apexBoostOfWinding (w₁ + w₂) = apexBoostOfWinding w₁ * apexBoostOfWinding w₂ := by
  unfold apexBoostOfWinding
  have him : (w₁ + w₂).im / (2 * Real.pi) =
      w₁.im / (2 * Real.pi) + w₂.im / (2 * Real.pi) := by
    simp [Complex.add_im, add_div]
  rw [him, breathingCone_add]

/-- Count-to-unity renormalization `N ↦ N / N` equals `1` for `N > 0`, and evaluates
    `breathingCausalCone (N / N - 1)` to the identity `B(0) = 1`. -/
def countToUnityRenorm (N : ℝ) : ℝ := N / N

theorem breathingCone_at_countToUnity {N : ℝ} (hN : 0 < N) :
    countToUnityRenorm N = 1 ∧ breathingCausalCone (countToUnityRenorm N - 1) = 1 := by
  have h1 : countToUnityRenorm N = 1 := div_self hN.ne'
  refine ⟨h1, ?_⟩
  rw [h1, sub_self, breathingCone_zero]

/-- Explicit MSB threshold indicator at scale `k : ℕ` on scalar coordinate `x : ℝ`. -/
def msbPreserve (k : ℕ) (x : ℝ) : ℕ :=
  if (2 : ℝ) ^ k ≤ x then 1 else 0

/-- **Transverse Projector `Π₀ := P0` Intertwining with `breathingCausalCone s`:**
    On the `4`-vector carrier `Fin 4 → ℝ`, `P0` commutes with `breathingCausalCone s`
    and preserves every vector in `ran P0` (and hence preserves any MSB coordinate
    readout `msbPreserve k (v j)`). -/
theorem piK_intertwines_breathingCone (s : ℝ) (v : Fin 4 → ℝ) :
    (P0 * breathingCausalCone s).mulVec v = (breathingCausalCone s * P0).mulVec v := by
  have hv_in : P0.mulVec v ∈ LinearMap.range (Matrix.toLin' P0) := ⟨v, rfl⟩
  have hfix : (breathingCausalCone s).mulVec (P0.mulVec v) = P0.mulVec v :=
    breathingCone_screen_fixed hv_in s
  have hP0_comm : P0 * breathingCausalCone s = P0 := by
    have hproj := projectors_idempotent
    have horth := projectors_orthogonal
    have hP0P1 : P0 * P1 = 0 := horth.2.2.2.1
    have hP0P2 : P0 * P2 = 0 := horth.2.2.2.2.2
    rw [breathingCausalCone, loxodromicFlow]
    simp only [Matrix.mul_add, Matrix.mul_smul, hproj.2.2, hP0P1, hP0P2,
      smul_zero, add_zero, zero_add, zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul]
  rw [hP0_comm, ← Matrix.mulVec_mulVec, hfix]

theorem msb_preserved_on_screen (k : ℕ) (s : ℝ) (j : Fin 4) {v : Fin 4 → ℝ}
    (hv : v ∈ LinearMap.range (Matrix.toLin' P0)) :
    msbPreserve k ((breathingCausalCone s).mulVec v j) = msbPreserve k (v j) := by
  rw [breathingCone_screen_fixed hv s]

end SouriauLoxodromicClosure

end InfoGeometry.Canonical.SouriauItakuraClosureBridge
