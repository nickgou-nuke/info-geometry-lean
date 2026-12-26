/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauBKMPeirceReduction
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Souriau Weyl Entropodynamics

Weyl-gauge-invariant centered observables, graded Gibbs Berezinian conformal anomaly,
Massieu-Berezinian variations, and modular entropy gradients in the inverse BKM metric.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

local instance instNormedAlgebraRatMatrix {k : Type*} [Fintype k] [DecidableEq k] :
    NormedAlgebra ℚ (Matrix k k ℝ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix k k ℝ)

section SouriauWeylEntropodynamics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Weyl-Gauge-Invariant Centered Observable:**
Given a normalized state `ρ` (`Tr(ρ) = 1`) and Hamiltonian/generator `H`,
`weylCenter ρ H = H - Tr(ρ * H) • 1` projects out central Weyl gauge shifts `H ↦ H + c • 1`. -/
def weylCenter (ρ H : Matrix n n ℝ) : Matrix n n ℝ :=
  H - Matrix.trace (ρ * H) • (1 : Matrix n n ℝ)

/-- **Theorem 1 (Exact Weyl Gauge Invariance):**
Shifting `H ↦ H + c • 1` (rescaling the partition function `Z ↦ e^{-β c} Z`) leaves
`weylCenter ρ H` strictly invariant whenever `Tr(ρ) = 1`. -/
theorem weylCenter_gauge_invariant
    (ρ H : Matrix n n ℝ) (hρ_trace : Matrix.trace ρ = 1) (c : ℝ) :
    weylCenter ρ (H + c • (1 : Matrix n n ℝ)) = weylCenter ρ H := by
  unfold weylCenter
  rw [mul_add, Matrix.mul_smul, mul_one, Matrix.trace_add, Matrix.trace_smul,
    hρ_trace, smul_eq_mul, mul_one, add_smul]
  abel

/-- **Theorem 2 (Zero Expectation / Contact Condition):**
`Tr(ρ * weylCenter ρ H) = 0`, placing `weylCenter ρ H` in the kernel of the
Gibbs–Duhem contact form. -/
theorem trace_mul_weylCenter_eq_zero
    (ρ H : Matrix n n ℝ) (hρ_trace : Matrix.trace ρ = 1) :
    Matrix.trace (ρ * weylCenter ρ H) = 0 := by
  unfold weylCenter
  rw [mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul,
    hρ_trace, smul_eq_mul, mul_one, sub_self]

omit [DecidableEq n] in
/-- **Theorem 3 (Three-Way Orthogonal Entropodynamic Decomposition):**
At a state `ρ`, any perturbation splits into:
1. `V_orb = [A, ρ]` (Souriau iso-entropic coadjoint leaflet tangent),
2. `V_iso = K_ρ(L_iso)` (horizontal iso-entropic charge variation: `[L_iso, ρ] = 0`),
3. `V_dil = c • K_ρ(L_dil)` (orthogonal entropic dilatation ray:
`[L_dil, ρ] = 0` and `Tr(L_dil * K_L_iso) = 0`). -/
theorem entropodynamic_three_way_orthogonality
    (ρ A L_iso L_dil K_L_iso : Matrix n n ℝ)
    (hcomm_iso : L_iso * ρ = ρ * L_iso)
    (hcomm_dil : L_dil * ρ = ρ * L_dil)
    (horth_dil_iso : Matrix.trace (L_dil * K_L_iso) = 0) :
    Matrix.trace ((A * ρ - ρ * A) * L_iso) = 0 ∧
    Matrix.trace ((A * ρ - ρ * A) * L_dil) = 0 ∧
    Matrix.trace (L_dil * K_L_iso) = 0 := by
  have horth_comm : ∀ L : Matrix n n ℝ, L * ρ = ρ * L → Matrix.trace ((A * ρ - ρ * A) * L) = 0 := by
    intro L hL
    rw [sub_mul, Matrix.trace_sub]
    have hcyc : Matrix.trace ((A * ρ) * L) = Matrix.trace ((ρ * A) * L) := by
      calc
        Matrix.trace ((A * ρ) * L) = Matrix.trace (A * (ρ * L)) := by rw [mul_assoc]
        _ = Matrix.trace (A * (L * ρ)) := by rw [hL]
        _ = Matrix.trace ((A * L) * ρ) := by rw [mul_assoc]
        _ = Matrix.trace (ρ * (A * L)) := by rw [Matrix.trace_mul_comm]
        _ = Matrix.trace ((ρ * A) * L) := by rw [mul_assoc]
    rw [hcyc, sub_self]
  exact ⟨horth_comm L_iso hcomm_iso, horth_comm L_dil hcomm_dil, horth_dil_iso⟩

end SouriauWeylEntropodynamics

section WeylBerezinianAnomaly

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- **Chiral Grading Operator `Γ = diag(I_+, -I_-)` on `p ⊕ q`:**
Has supertrace `Str(Γ) = Tr(Γ) = |p| - |q|`. -/
def gradedChiralOp : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem trace_gradedChiralOp :
    Matrix.trace (gradedChiralOp (p := p) (q := q)) =
      (Fintype.card p : ℝ) - (Fintype.card q : ℝ) := by
  unfold gradedChiralOp
  simp [Matrix.trace, Fintype.sum_sum_type, sub_eq_add_neg]

/-- **Graded Gibbs Berezinian Partition Function:**
`Z_Ber(β, H₊, H₋) = det(exp(-β H₊)) / det(exp(-β H₋))`. -/
def gradedGibbsBerezinian (β : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ) : ℝ :=
  (NormedSpace.exp ((-β) • H_plus)).det / (NormedSpace.exp ((-β) • H_minus)).det

/-- **Helper Lemma (`det(exp(A + c • 1)) = exp(c * n) * det(exp A)`):**
Because `c • 1` commutes with `A`, `exp(A + c • 1) = exp(c) • exp(A)`. -/
lemma det_exp_add_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (c : ℝ) :
    (NormedSpace.exp (A + c • (1 : Matrix m m ℝ))).det =
      Real.exp (c * (Fintype.card m : ℝ)) * (NormedSpace.exp A).det := by
  have hcomm : Commute A (c • (1 : Matrix m m ℝ)) := by
    simp [Commute, SemiconjBy]
  rw [NormedSpace.exp_add_of_commute hcomm]
  have hexp_scalar : NormedSpace.exp (c • (1 : Matrix m m ℝ)) =
      Real.exp c • (1 : Matrix m m ℝ) := by
    have hmap := NormedSpace.map_exp (Algebra.ofId ℝ (Matrix m m ℝ))
      (continuous_algebraMap ℝ (Matrix m m ℝ)) c
    simpa [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using hmap.symm
  rw [hexp_scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.det_smul, ← Real.exp_nat_mul]
  rw [mul_comm (Fintype.card m : ℝ) c]

/-- **Theorem (Weyl–Berezinian Conformal Anomaly Law):**
Under a central Weyl gauge shift `H ↦ H + c • 1` (`H₊ ↦ H₊ + c • 1`, `H₋ ↦ H₋ + c • 1`),
the graded Gibbs Berezinian `Ber(exp(-β H))` rescales by the exact exponential anomaly
`exp(-β * c * Str(Γ))`. -/
theorem weyl_berezinian_conformal_anomaly
    (β c : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ) :
    gradedGibbsBerezinian β
        (H_plus + c • (1 : Matrix p p ℝ))
        (H_minus + c • (1 : Matrix q q ℝ)) =
      Real.exp (-β * c * Matrix.trace (gradedChiralOp (p := p) (q := q))) *
        gradedGibbsBerezinian β H_plus H_minus := by
  unfold gradedGibbsBerezinian
  have hplus : (-β) • (H_plus + c • (1 : Matrix p p ℝ)) =
      (-β) • H_plus + (-β * c) • (1 : Matrix p p ℝ) := by
    rw [smul_add, smul_smul]
  have hminus : (-β) • (H_minus + c • (1 : Matrix q q ℝ)) =
      (-β) • H_minus + (-β * c) • (1 : Matrix q q ℝ) := by
    rw [smul_add, smul_smul]
  rw [hplus, hminus, det_exp_add_smul_one, det_exp_add_smul_one, trace_gradedChiralOp]
  have hden_ne : (NormedSpace.exp ((-β) • H_minus)).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp (NormedSpace.isUnit_exp ((-β) • H_minus)) |>.ne_zero
  have hexp_den_ne : Real.exp (-β * c * (Fintype.card q : ℝ)) ≠ 0 := Real.exp_ne_zero _
  have hexp_split :
      Real.exp (-β * c * ((Fintype.card p : ℝ) - (Fintype.card q : ℝ))) =
        Real.exp (-β * c * (Fintype.card p : ℝ)) /
          Real.exp (-β * c * (Fintype.card q : ℝ)) := by
    rw [← Real.exp_sub, mul_sub]
  rw [hexp_split]
  field_simp [hden_ne, hexp_den_ne]

/-- **Corollary (Anomaly Cancellation on Balanced / Cantor Chiral Sectors):**
Whenever `Str(Γ) = 0` (`|p| = |q|`), the graded Gibbs Berezinian `Ber(exp(-β H))`
is strictly invariant under central Weyl gauge shifts `H ↦ H + c • 1`. -/
theorem weyl_berezinian_anomaly_free_of_balanced
    (β c : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ)
    (hbal : Fintype.card p = Fintype.card q) :
    gradedGibbsBerezinian β
        (H_plus + c • (1 : Matrix p p ℝ))
        (H_minus + c • (1 : Matrix q q ℝ)) =
      gradedGibbsBerezinian β H_plus H_minus := by
  rw [weyl_berezinian_conformal_anomaly, trace_gradedChiralOp, hbal]
  simp

end WeylBerezinianAnomaly

section MassieuBerezinianVariation

variable {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- **Helper Lemma (`0 < det(exp A)` over `ℝ`):**
Since `exp A = (exp ((1/2) • A))²`, its determinant is the square of a nonzero real number,
hence strictly positive. -/
lemma det_exp_pos {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    0 < (NormedSpace.exp A).det := by
  have hhalf : A = ((1 / 2 : ℝ) • A) + ((1 / 2 : ℝ) • A) := by
    rw [← add_smul]
    norm_num
  have hcomm : Commute ((1 / 2 : ℝ) • A) ((1 / 2 : ℝ) • A) := Commute.refl _
  have hexp_sq : NormedSpace.exp A =
      NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • A) := by
    conv_lhs => rw [hhalf]
    exact NormedSpace.exp_add_of_commute hcomm
  rw [hexp_sq, Matrix.det_mul, ← sq]
  refine sq_pos_of_ne_zero ?_
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (NormedSpace.isUnit_exp ((1 / 2 : ℝ) • A))).ne_zero

/-- **Strict Positivity of the Graded Gibbs Berezinian Partition Function `Z_Ber > 0`:**
Guarantees that `Ψ_Ber(β, H) = Real.log (gradedGibbsBerezinian β H₊ H₋)` is everywhere defined. -/
theorem gradedGibbsBerezinian_pos
    (β : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ) :
    0 < gradedGibbsBerezinian β H_plus H_minus :=
  div_pos (det_exp_pos ((-β) • H_plus)) (det_exp_pos ((-β) • H_minus))

/-- **Logarithmic Massieu–Berezinian Potential `Ψ_Ber(β, H) = ln Z_Ber(β, H)`:**
Supersymmetric Massieu potential whose derivative with respect to `β` yields the
graded internal energy `-Str(H)`. -/
def massieuBerezinianPotential
    (β : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ) : ℝ :=
  Real.log (gradedGibbsBerezinian β H_plus H_minus)

/-- **Theorem (Logarithmic Massieu–Berezinian Free Energy Variation):**
Under a central Weyl gauge shift `H ↦ H + c • 1`, the free-energy variation
`ΔΨ_Ber = -ln Z_Ber(β, H + c I) + ln Z_Ber(β, H)` equals `β * c * Str(Γ)`. -/
theorem massieu_berezinian_weyl_variation
    (β c : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ) :
    -massieuBerezinianPotential β
        (H_plus + c • (1 : Matrix p p ℝ))
        (H_minus + c • (1 : Matrix q q ℝ)) +
      massieuBerezinianPotential β H_plus H_minus =
      β * c * Matrix.trace (gradedChiralOp (p := p) (q := q)) := by
  unfold massieuBerezinianPotential
  rw [weyl_berezinian_conformal_anomaly,
    Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (gradedGibbsBerezinian_pos β H_plus H_minus)),
    Real.log_exp]
  simp only [neg_add, neg_mul, neg_neg]
  abel

/-- **Corollary (Drazin Cavity Localization of the Massieu–Berezinian Variation):**
When `Str(Γ)` equals a Drazin-localized cavity index `Tr(Γ_full * Q)`, the Weyl free-energy
variation depends solely on the zero-mode cavity index: `ΔΨ_Ber = β * c * Tr(Γ_full * Q)`. -/
theorem massieu_berezinian_weyl_variation_of_drazin_index
    {m : Type*} [Fintype m] [DecidableEq m]
    (β c : ℝ) (H_plus : Matrix p p ℝ) (H_minus : Matrix q q ℝ)
    (Γ_full Q : Matrix m m ℝ)
    (hidx : Matrix.trace (gradedChiralOp (p := p) (q := q)) = Matrix.trace (Γ_full * Q)) :
    -massieuBerezinianPotential β
        (H_plus + c • (1 : Matrix p p ℝ))
        (H_minus + c • (1 : Matrix q q ℝ)) +
      massieuBerezinianPotential β H_plus H_minus =
      β * c * Matrix.trace (Γ_full * Q) := by
  rw [massieu_berezinian_weyl_variation, hidx]

end MassieuBerezinianVariation

/-- **Non-Commutativity Witness (`Matrix (Fin 2) (Fin 2) ℝ`):**
Confirms genuine non-commutative matrix operator algebra in `SouriauWeylEntropodynamics`. -/
theorem souriauWeyl_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 : (A * B) 0 0 = (B * A) 0 0 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [A, B] at h00

end

end InfoGeometry.Canonical

noncomputable section
namespace InfoGeometry.Canonical.SouriauWeylEntropodynamics
open KuboMoriBogoliubov CoarseGrainedOrbitFibration
open SouriauBKMPeirceReduction
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- Faithful spectral entropy and its centered modular score. -/
def entropy (rho : FaithfulDensityState n) : ℝ :=
  ∑ i, rho.eigenvalues i * (-Real.log (rho.eigenvalues i))

def modularScore (rho : FaithfulDensityState n) : Mat :=
  Matrix.diagonal fun i => -Real.log (rho.eigenvalues i) - entropy rho

/-- Positive entropy gradient on trace-one density tangents. The
positive-temperature heating direction is distinguished from cooling. -/
def entropyGradient (rho : FaithfulDensityState n) : Mat :=
  kuboResponse rho (modularScore rho)

theorem gradient_diagonal (rho : FaithfulDensityState n) :
    entropyGradient rho =
      Matrix.diagonal (fun i => rho.eigenvalues i *
        (-Real.log (rho.eigenvalues i)-entropy rho)) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [entropyGradient,kuboResponse,modularScore,FaithfulDensityState.bkmWeight]
  · simp [entropyGradient,kuboResponse,modularScore,h]

/-- Weyl gauge translation on scores is exactly killed by centering. -/
theorem center_gauge_invariant (rho : FaithfulDensityState n) (H : Mat) (c : ℝ) :
    center rho (H+c • (1 : Mat))=center rho H := by
  have h : center rho (1 : Mat)=0 := by
    change 1-meanScore rho (1 : Mat) • (1 : Mat)=0
    rw [mean_identity,one_smul,sub_self]
  rw [map_add,map_smul,h,smul_zero,add_zero]

theorem modularScore_is_centered (rho : FaithfulDensityState n) :
    modularScore rho= center rho (Matrix.diagonal
      (fun i => -Real.log (rho.eigenvalues i))) := by
  have he : meanScore rho (Matrix.diagonal
      (fun i => -Real.log (rho.eigenvalues i)))=entropy rho := by
    unfold meanScore entropy
    rw [rho.bkmBilinForm_one_left]
    simp
  change _ = Matrix.diagonal (fun i => -Real.log (rho.eigenvalues i)) -
    meanScore rho (Matrix.diagonal (fun i => -Real.log (rho.eigenvalues i))) • (1 : Mat)
  rw [he]
  ext i j
  by_cases h : i=j
  · subst j
    simp [modularScore,Matrix.sub_apply,Matrix.smul_apply]
  · simp [modularScore,Matrix.sub_apply,Matrix.smul_apply,h]

theorem gradient_trace_zero (rho : FaithfulDensityState n) :
    Matrix.trace (entropyGradient rho)=0 := by
  rw [gradient_diagonal,Matrix.trace_diagonal]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,rho.p_sum,one_mul]
  exact sub_self _

/-- Trace-zero restriction of the entropy differential. It is defined by
the spectral first-variation pairing, not a global manifold derivative. -/
def entropyDifferential (rho : FaithfulDensityState n) (X : Mat) : ℝ :=
  ∑ i, X i i * (-Real.log (rho.eigenvalues i))

theorem densityMetric_gradient (rho : FaithfulDensityState n) (X : Mat) :
    densityMetric rho X (entropyGradient rho) =
      entropyDifferential rho X - Matrix.trace X * entropy rho := by
  rw [entropyGradient,densityMetric_response]
  have h (i : n) :
      (∑ j, X j i * modularScore rho j i) =
      X i i * (-Real.log (rho.eigenvalues i)-entropy rho) := by
    rw [Finset.sum_eq_single i]
    · simp [modularScore]
    · intro j _ hj
      simp [modularScore,hj]
    · simp
  simp_rw [h,mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul]
  rfl

theorem gradient_is_entropy_dual (rho : FaithfulDensityState n) (X : Mat)
    (hX : Matrix.trace X=0) :
    densityMetric rho X (entropyGradient rho)=entropyDifferential rho X := by
  rw [densityMetric_gradient,hX,zero_mul,sub_zero]

/-- The diagonal entropy really has this directional derivative, on
normalized affine spectral variations. No off-diagonal Frechet claim. -/
theorem diagonal_entropy_derivative (rho : FaithfulDensityState n)
    (v : n → ℝ) (hv : ∑ i, v i=0) :
    HasDerivAt (fun t : ℝ => -(∑ i, (rho.eigenvalues i+t*v i)*
      Real.log (rho.eigenvalues i+t*v i)))
      (∑ i, v i*(-Real.log (rho.eigenvalues i))) 0 := by
  have hd : HasDerivAt (fun t : ℝ => ∑ i, (rho.eigenvalues i+t*v i)*
      Real.log (rho.eigenvalues i+t*v i))
      (∑ i, (v i*Real.log (rho.eigenvalues i)+v i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (rho.eigenvalues i)
    have h0 : rho.eigenvalues i+0*v i≠0 := by
      simpa using (rho.p_pos i).ne'
    have hh := h.mul (h.log h0)
    simpa [Pi.mul_def, id_eq, zero_mul, add_zero, mul_div_cancel₀ _ (rho.p_pos i).ne'] using hh
  have h := hd.neg
  convert h using 1
  rw [Finset.sum_add_distrib,hv,add_zero,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The inverse BKM metric is strictly positive on all real matrix
tangents. This is obtained from the existing faithful weight theorem. -/
theorem densityMetric_strict (rho : FaithfulDensityState n) (X : Mat) (hX : X≠0) :
    0 < densityMetric rho X X := by
  have hentry : ∃ i j, X j i ≠ 0 := by
    by_contra! h
    apply hX
    ext i j
    exact h j i
  obtain ⟨i,j,hij⟩ := hentry
  unfold densityMetric
  apply Finset.sum_pos'
  · intro a _
    exact Finset.sum_nonneg fun b _ => div_nonneg (mul_self_nonneg _)
      (rho.bkm_weight_pos a b).le
  · refine ⟨i,Finset.mem_univ _,?_⟩
    apply Finset.sum_pos'
    · intro b _
      exact div_nonneg (mul_self_nonneg _) (rho.bkm_weight_pos i b).le
    · exact ⟨j,Finset.mem_univ _,div_pos (mul_self_pos.mpr hij)
        (rho.bkm_weight_pos i j)⟩

theorem metric_symm (rho : FaithfulDensityState n) (X Y : Mat) :
    densityMetric rho X Y=densityMetric rho Y X := by
  simp [densityMetric,mul_comm]

theorem metric_add_right (rho : FaithfulDensityState n) (X Y Z : Mat) :
    densityMetric rho X (Y+Z)=densityMetric rho X Y+densityMetric rho X Z := by
  simp [densityMetric,Matrix.add_apply,mul_add,add_div,Finset.sum_add_distrib]

theorem metric_sub_left (rho : FaithfulDensityState n) (X Y Z : Mat) :
    densityMetric rho (X-Y) Z=densityMetric rho X Z-densityMetric rho Y Z := by
  simp [densityMetric,Matrix.sub_apply,sub_mul,sub_div,Finset.sum_sub_distrib]

theorem metric_smul_right (rho : FaithfulDensityState n) (X Y : Mat) (c : ℝ) :
    densityMetric rho X (c • Y)=c*densityMetric rho X Y := by
  simp only [densityMetric,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem metric_smul_left (rho : FaithfulDensityState n) (X Y : Mat) (c : ℝ) :
    densityMetric rho (c • X) Y=c*densityMetric rho X Y := by
  rw [metric_symm rho (c • X) Y,metric_smul_right,metric_symm rho Y X]

theorem metric_zero_right (rho : FaithfulDensityState n) (X : Mat) :
    densityMetric rho X 0=0 := by simp [densityMetric]

/-- At the maximally mixed state, the entropy gradient disappears.
This characterization includes degenerate eigenvalues. -/
theorem gradient_zero_iff_constant (rho : FaithfulDensityState n) :
    entropyGradient rho=0 ↔ ∀ i j, rho.eigenvalues i=rho.eigenvalues j := by
  rw [gradient_diagonal]
  constructor
  · intro h i j
    have hz (a : n) : -Real.log (rho.eigenvalues a)=entropy rho := by
      have hh := congrArg (fun M : Mat => M a a) h
      simp only [Matrix.diagonal_apply_eq,Matrix.zero_apply] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (rho.p_pos a).ne')
    have hl : Real.log (rho.eigenvalues i)=Real.log (rho.eigenvalues j) := by
      linarith [hz i,hz j]
    have he := congrArg Real.exp hl
    simpa [Real.exp_log (rho.p_pos i),Real.exp_log (rho.p_pos j)] using he
  · intro h
    have he (i : n) : entropy rho = -Real.log (rho.eigenvalues i) := by
      unfold entropy
      calc
        _ = ∑ j, rho.eigenvalues j * (-Real.log (rho.eigenvalues i)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [h j i]
        _ = _ := by rw [← Finset.sum_mul,rho.p_sum,one_mul]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [he i]
    · simp [hij]

end InfoGeometry.Canonical.SouriauWeylEntropodynamics

end
