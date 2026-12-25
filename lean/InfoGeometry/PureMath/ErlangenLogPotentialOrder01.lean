/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.SymmetricConeCayleyLegendre
import InfoGeometry.Jordan.SPD
import InfoGeometry.Core.HomogeneousSpaces
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import InfoGeometry.Algebra.RealKreinCPTEquivariance
import InfoGeometry.PureMath.TripotentCliffordKrein
import InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
import InfoGeometry.Analysis.QuantumInfoFrechetCalculus
import InfoGeometry.Analysis.BKMResolventIntegral
import InfoGeometry.Thermo.RealMatrixGibbs
import InfoGeometry.Canonical.MatrixDetExpTraceJacobi
import InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Kleinian Erlangen Program from the Operator Logarithm Potential (Orders 0 and 1)

Pure-mathematics formalization of Order 0 and Order 1 of the Kleinian Erlangen Program
emerging from the operator logarithm generating potential `Φ̂(X) = -Log(X)` and scalar
potential `Ψ(X) = Tr Φ̂(X) = -ln det(X)` on the symmetric cone `SPD n` (and thermal
`Φ(β) = ln Tr e^{-β}`):

1. **Order 0 — Quasi-Invariance, 1-Cocycle, Stabilizers, Homogeneous Space:**
   - Congruence action `MulAction (GL (Fin n) ℝ) (SPD n)` (`g • X = g * X * gᵀ`).
   - Operator potential `hatPhi X = -CFC.log X.mat`, scalar potential `negLogDetReal X`,
     `trace_hat_phi_eq_neg_log_det`, `neg_log_det_real_congr`, and 1-cocycle `detCocycle`.
   - Thermal Massieu shift cocycle `massieu_shift_cocycle` under `[NeZero n]`.
   - Cone automorphism group `AutSPD n := (GL (Fin n) ℝ) ⧸ {±I}`, positive-definite stabilizer
     `stabilizer_spd_eq_orthogonal` (`O(n)`), separate indefinite Krein/Dirac–Krein stabilizer
     `stabilizer_krein_eq_indefinite_unitary` (`H_γ`) with concrete `(1, 1)` signature witness,
     constructive transitivity `spd_is_homogeneous_space`, quotient equivalence
     `spd_equiv_quotient_orthogonal`, and abstract `HomogeneousCone` / `SymmetricCone` interfaces.
2. **Order 1 — Koszul 1-Form, Full-Cone Resolvent/BKM Inverse, Maurer–Cartan Soldering, Duals:**
   - Real Koszul 1-form `has_fderiv_at_neg_log_det_real` on ambient `Matrix (Fin n) (Fin n) ℝ`.
   - Full-cone (all `X.PosDef`) improper resolvent integral `resolventInvL` and Kubo–Mori
     operator `kuboMoriL` with two-sided inverse proofs on all `X.PosDef`.
   - Full-cone Fréchet derivative of `-Log` (`has_fderiv_at_neg_rescaled_log_all_pos_def`,
     `has_fderiv_within_at_neg_cfc_log_all_pos_def`, `has_fderiv_at_neg_cfc_log_symm_matrix`)
     via positive scalar rescaling `X = c • (c⁻¹ • X)` and eigenbasis resolvent calculus.
   - Cone Maurer–Cartan soldering 1-form `mcSolderForm` / `mcSolderBKM`, equivariance, trace
     recovery, and exact symmetrized pullback at `X = g * gᵀ`.
   - Sign-exact Souriau / Legendre dual `souriauDualMap X = -X⁻¹` and thermal Gibbs dual
     `gibbsDualMap β = exp(-β) / Tr(exp(-β))`.
-/

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Filter
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology Interval InfoGeometryJordan

open InfoGeometry.Jordan
open InfoGeometry.Core
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.TripotentCliffordKrein
open InfoGeometry.Analysis
open InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
open InfoGeometry.Analysis.QuantumInfoFrechetCalculus
open InfoGeometry.Thermo.RealMatrixGibbs
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric

namespace InfoGeometry.PureMath.ErlangenLogPotentialOrder01

section Order0CongruenceAndCocycle

variable {n : ℕ}

private lemma gl_transpose_is_unit (g : GL (Fin n) ℝ) : IsUnit (g.valᵀ) := by
  refine ⟨⟨g.valᵀ, g.invᵀ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]

/-- Congruence action of `GL (Fin n) ℝ` on `SPD n`: `g • X = g * X * gᵀ`. -/
def spdCongruence (g : GL (Fin n) ℝ) (X : SPD n) : SPD n where
  mat := g.val * X.mat * g.valᵀ
  symm := congruenceAction_transpose g.val X.mat X.transpose_eq_self
  pos := by
    have hmul : g.val * X.mat * g.valᵀ = (g.valᵀ)ᴴ * X.mat * g.valᵀ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hmul]
    exact X.pos.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (gl_transpose_is_unit g))

instance instMulActionGLSPD : MulAction (GL (Fin n) ℝ) (SPD n) where
  smul := spdCongruence
  one_smul X := by
    ext1
    change (1 : Matrix (Fin n) (Fin n) ℝ) * X.mat * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ = X.mat
    rw [Matrix.transpose_one, one_mul, mul_one]
  mul_smul g h X := by
    ext1
    change (g.val * h.val) * X.mat * (g.val * h.val)ᵀ =
      g.val * (h.val * X.mat * h.valᵀ) * g.valᵀ
    rw [Matrix.transpose_mul]
    simp only [mul_assoc]

@[simp]
lemma smul_spd_mat (g : GL (Fin n) ℝ) (X : SPD n) :
    (g • X).mat = g.val * X.mat * g.valᵀ := rfl

@[simp]
lemma smul_spd_identity (g : GL (Fin n) ℝ) :
    (g • SPD.identity n).mat = g.val * g.valᵀ := by
  simp [smul_spd_mat]

/-- Real operator potential `Φ̂(X) = -CFC.log X` on `SPD n`. -/
def hatPhi (X : SPD n) : Matrix (Fin n) (Fin n) ℝ :=
  -CFC.log X.mat

/-- Real scalar potential `Ψ(X) = -Real.log (det X)` on `SPD n`. -/
def negLogDetReal (X : SPD n) : ℝ :=
  -Real.log (Matrix.det X.mat)

lemma neg_log_det_real_eq_log_det_barrier (X : SPD n) :
    negLogDetReal X = logDetBarrier X := rfl

/-- For every positive-definite real matrix `A`, `Tr(CFC.log A) = ln det A`. -/
theorem trace_cfc_log_eq_log_det (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    Matrix.trace (CFC.log A) = Real.log (Matrix.det A) := by
  have hstrict : IsStrictlyPositive A := Matrix.isStrictlyPositive_iff_posDef.mpr hA
  have hexp : NormedSpace.exp (CFC.log A) = A := CFC.exp_log A hstrict
  have hdet : Matrix.det A = Real.exp (Matrix.trace (CFC.log A)) := by
    calc
      Matrix.det A = Matrix.det (NormedSpace.exp (CFC.log A)) := congrArg Matrix.det hexp.symm
      _ = NormedSpace.exp (Matrix.trace (CFC.log A)) :=
            Matrix.det_exp_eq_exp_trace_real (CFC.log A)
      _ = Real.exp (Matrix.trace (CFC.log A)) :=
            (congrFun Real.exp_eq_exp_ℝ (Matrix.trace (CFC.log A))).symm
  rw [hdet, Real.log_exp]

/-- Exact trace-log identity `Tr(Φ̂(X)) = Ψ(X) = -ln det X` on `SPD n`. -/
theorem trace_hat_phi_eq_neg_log_det (X : SPD n) :
    Matrix.trace (hatPhi X) = negLogDetReal X := by
  unfold hatPhi negLogDetReal
  rw [Matrix.trace_neg, trace_cfc_log_eq_log_det X.mat X.pos]

/-- Positive rescaling law for the operator potential `Φ̂(c • X) = Φ̂(X) - (ln c) I`. -/
theorem hat_phi_rescale [NeZero n] (X : SPD n) {c : ℝ} (hc : 0 < c) :
    hatPhi (X.rescale c hc) = hatPhi X - Real.log c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hstrict : IsStrictlyPositive X.mat := Matrix.isStrictlyPositive_iff_posDef.mpr X.pos
  unfold hatPhi
  rw [SPD.rescale_mat, CFC.log_smul' X.mat hc hstrict, neg_add, Algebra.algebraMap_eq_smul_one,
      sub_eq_add_neg, add_comm]

/-- Multiplicative-to-additive 1-cocycle `c(g) = -2 ln |det g|` on `GL (Fin n) ℝ`
(codomain `Multiplicative ℝ`, the multiplicative monoid structure on `(ℝ, +)`). -/
def detCocycle (n : ℕ) : GL (Fin n) ℝ →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (-2 * Real.log |g.val.det|)
  map_one' := by
    change Multiplicative.ofAdd (-2 * Real.log |(1 : Matrix (Fin n) (Fin n) ℝ).det|) =
      Multiplicative.ofAdd 0
    simp
  map_mul' g h := by
    have hg : |g.val.det| ≠ 0 :=
      abs_ne_zero.mpr (Matrix.isUnit_iff_isUnit_det g.val |>.mp g.isUnit).ne_zero
    have hh : |h.val.det| ≠ 0 :=
      abs_ne_zero.mpr (Matrix.isUnit_iff_isUnit_det h.val |>.mp h.isUnit).ne_zero
    change Multiplicative.ofAdd (-2 * Real.log |(g.val * h.val).det|) =
      Multiplicative.ofAdd (-2 * Real.log |g.val.det| + -2 * Real.log |h.val.det|)
    apply congrArg Multiplicative.ofAdd
    rw [Matrix.det_mul, abs_mul, Real.log_mul hg hh]
    ring

@[simp]
lemma det_cocycle_apply (g : GL (Fin n) ℝ) :
    Multiplicative.toAdd (detCocycle n g) = -2 * Real.log |g.val.det| := rfl

lemma det_cocycle_mul_apply (g h : GL (Fin n) ℝ) :
    Multiplicative.toAdd (detCocycle n (g * h)) =
      Multiplicative.toAdd (detCocycle n g) + Multiplicative.toAdd (detCocycle n h) := by
  rw [map_mul, toAdd_mul]

/-- Order 0 quasi-invariance `Ψ(g • X) = Ψ(X) + c(g)` with 1-cocycle `c(g) = -2 ln |det g|`. -/
theorem neg_log_det_real_congr (g : GL (Fin n) ℝ) (X : SPD n) :
    negLogDetReal (g • X) = negLogDetReal X - 2 * Real.log |g.val.det| := by
  have hXpos : 0 < X.mat.det := X.det_pos
  have hgabs : |g.val.det| ≠ 0 :=
    abs_ne_zero.mpr (Matrix.isUnit_iff_isUnit_det g.val |>.mp g.isUnit).ne_zero
  have hdet : (g • X).mat.det = X.mat.det * |g.val.det| ^ 2 := by
    rw [smul_spd_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, sq_abs]
    ring
  unfold negLogDetReal
  rw [hdet, Real.log_mul hXpos.ne' (pow_ne_zero 2 hgabs), Real.log_pow]
  ring

theorem neg_log_det_real_congr_cocycle (g : GL (Fin n) ℝ) (X : SPD n) :
    negLogDetReal (g • X) = negLogDetReal X + Multiplicative.toAdd (detCocycle n g) := by
  rw [neg_log_det_real_congr, det_cocycle_apply, sub_eq_add_neg, neg_mul]

/-- Thermal Massieu potential `Φ(β) = ln Tr(exp(-β))` on real matrices. -/
def thermalMassieu (β : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  massieu (-β)

/-- Thermal Massieu shift cocycle `Φ(β + λ I) = Φ(β) - λ` under `[NeZero n]`. -/
theorem massieu_shift_cocycle [NeZero n] (β : Matrix (Fin n) (Fin n) ℝ) (hβ : β.IsSymm)
    (lam : ℝ) :
    thermalMassieu (β + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) = thermalMassieu β - lam := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)
  have hβ_sa : IsSelfAdjoint (-β) := (Matrix.isHermitian_iff_isSymm.mpr hβ).neg
  have hZ_pos : 0 < partition (-β) :=
    partition_pos (-β) hβ_sa
  have hcomm : Commute (-β) ((-lam) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (Commute.one_right (-β)).smul_right (-lam)
  have hneg : -(β + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      -β + (-lam) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [neg_add, neg_smul]
  have hexp_scalar :
      NormedSpace.exp ((-lam) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        Real.exp (-lam) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Algebra.algebraMap_eq_smul_one (R := ℝ) (A := Matrix (Fin n) (Fin n) ℝ),
      ← NormedSpace.algebraMap_exp_comm (𝔸 := Matrix (Fin n) (Fin n) ℝ) (-lam),
      ← congrFun Real.exp_eq_exp_ℝ (-lam), Algebra.algebraMap_eq_smul_one]
  have hpart :
      partition (-(β + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) =
        Real.exp (-lam) * partition (-β) := by
    unfold partition
    rw [hneg, NormedSpace.exp_add_of_commute hcomm, hexp_scalar, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
  unfold thermalMassieu massieu
  rw [hpart, Real.log_mul (Real.exp_pos (-lam)).ne' hZ_pos.ne', Real.log_exp,
    add_comm, ← sub_eq_add_neg]

end Order0CongruenceAndCocycle

section Order0AutStabilizersAndHomogeneousSpace

variable {n : ℕ}

/-- Normal kernel `{±I}` of the congruence action of `GL (Fin n) ℝ` on `SPD n`. -/
def glSignKernel (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g : GL (Fin n) ℝ | g = 1 ∨ g = -1}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

lemma mem_gl_sign_kernel_iff (g : GL (Fin n) ℝ) :
    g ∈ glSignKernel n ↔ g = 1 ∨ g = -1 := Iff.rfl

instance instNormalGlSignKernel (n : ℕ) : (glSignKernel n).Normal where
  conj_mem g hg h := by
    rcases hg with rfl | rfl
    · left; simp
    · right
      ext i j
      simp [Units.val_neg]

/-- Effective cone automorphism group `Aut(SPD n) = GL (Fin n) ℝ ⧸ {±I}`. -/
abbrev AutSPD (n : ℕ) : Type := GL (Fin n) ℝ ⧸ glSignKernel n

private lemma single_spd_pos_def (i : Fin n) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i i (1 : ℝ)).PosDef := by
  have hsymm : ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i i (1 : ℝ)).IsSymm := by
    change ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i i (1 : ℝ))ᵀ = _
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hsingle : Matrix.single i i (1 : ℝ) *ᵥ x = Pi.single i (x i) := by
    ext a
    rw [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp only [Matrix.single_apply]
    by_cases hai : a = i
    · subst hai
      simp
    · have hia : i ≠ a := Ne.symm hai
      simp [hia, hai]
  have hdot : x ⬝ᵥ Pi.single i (x i) = x i * x i := by
    simp [dotProduct, Pi.single_apply]
  have hxx : 0 < x ⬝ᵥ x := by
    simpa [star_trivial] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  change 0 < x† ⬝ᵥ ((1 + Matrix.single i i 1) *ᵥ x)
  rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, hsingle, dotProduct_add, hdot]
  linarith [mul_self_nonneg (x i)]

private lemma pair_spd_pos_def {i j : Fin n} (hij : i ≠ j) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)).PosDef := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    1 + (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)
  have hsymm : M.IsSymm := by
    change Mᵀ = M
    dsimp [M]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
        add_comm (Matrix.single j i (1 : ℝ)) _]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hquad : x ⬝ᵥ (M *ᵥ x) = (∑ k : Fin n, x k * x k) + x i * x j := by
    have hsi : (Matrix.single i j (1 : ℝ)) *ᵥ x = Pi.single i (x j) := by
      ext a
      rw [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [Matrix.single_apply]
      by_cases hai : a = i
      · subst hai; simp
      · have hia : i ≠ a := Ne.symm hai
        simp [hia, hai]
    have hsj : (Matrix.single j i (1 : ℝ)) *ᵥ x = Pi.single j (x i) := by
      ext a
      rw [Matrix.mulVec, dotProduct, Pi.single_apply]
      simp only [Matrix.single_apply]
      by_cases haj : a = j
      · subst haj; simp
      · have hja : j ≠ a := Ne.symm haj
        simp [hja, haj]
    have hdi : x ⬝ᵥ Pi.single i (x j) = x i * x j := by simp [dotProduct, Pi.single_apply]
    have hdj : x ⬝ᵥ Pi.single j (x i) = x j * x i := by simp [dotProduct, Pi.single_apply]
    dsimp [M]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        hsi, hsj, dotProduct_add, dotProduct_smul, dotProduct_add, hdi, hdj, smul_eq_mul]
    simp only [dotProduct]
    ring
  have hsum_ge : x i * x i + x j * x j ≤ ∑ k : Fin n, x k * x k := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => mul_self_nonneg (x k))
    rwa [Finset.sum_pair hij] at hle
  have hxx : 0 < ∑ k : Fin n, x k * x k := by
    simpa [dotProduct, star_trivial] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ (1 / 2 : ℝ) * (x i + x j) ^ 2 := by positivity
  change 0 < x† ⬝ᵥ (M *ᵥ x)
  rw [star_trivial, hquad]
  nlinarith [hsum_ge, hxx, h2]

/-- The ineffective kernel of `GL (Fin n) ℝ` acting on `SPD n` is `{±I}` when `[NeZero n]`. -/
theorem spd_aut_kernel_eq_sign [NeZero n] (g : GL (Fin n) ℝ) :
    (∀ X : SPD n, g • X = X) ↔ g ∈ glSignKernel n := by
  constructor
  · intro hfix
    have h1 : g.val * g.valᵀ = 1 := by
      have h := congrArg SPD.mat (hfix (SPD.identity n))
      simpa [smul_spd_identity] using h
    have hT_inv : g.valᵀ = g.inv := by
      have h' := congrArg (fun M => g.inv * M) h1
      simpa [← mul_assoc, g.inv_val] using h'
    have hcomm_all : ∀ X : SPD n, g.val * X.mat = X.mat * g.val := by
      intro X
      have h := congrArg SPD.mat (hfix X)
      simp only [smul_spd_mat] at h
      calc
        g.val * X.mat = (g.val * X.mat) * (g.inv * g.val) := by rw [g.inv_val, mul_one]
        _ = (g.val * X.mat * g.valᵀ) * g.val := by rw [hT_inv]; simp only [mul_assoc]
        _ = X.mat * g.val := by rw [h]
    have hcomm_single : ∀ i : Fin n,
        g.val * Matrix.single i i (1 : ℝ) = Matrix.single i i (1 : ℝ) * g.val := by
      intro i
      let Xi : SPD n := ⟨1 + Matrix.single i i 1,
        by
          change ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.single i i 1)ᵀ = _
          rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single],
        single_spd_pos_def i⟩
      have hc := hcomm_all Xi
      simpa [Xi, mul_add, add_mul] using hc
    have hdiag : ∀ i j : Fin n, i ≠ j → g.val i j = 0 := by
      intro i j hij
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) (hcomm_single j)
      simpa [Matrix.mul_apply, Matrix.single_apply, hij, Ne.symm hij] using h
    have hconst_diag : ∀ i j : Fin n, g.val i i = g.val j j := by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · let Xij : SPD n := ⟨1 + (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1),
          by
            change (1 + (1 / 2 : ℝ) • (Matrix.single i j (1 : ℝ) + Matrix.single j i 1))ᵀ = _
            rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
              Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
              add_comm (Matrix.single j i (1 : ℝ)) _],
          pair_spd_pos_def hij⟩
        have hc := hcomm_all Xij
        have hc2 : g.val * (Matrix.single i j (1 : ℝ) + Matrix.single j i 1) =
            (Matrix.single i j (1 : ℝ) + Matrix.single j i 1) * g.val := by
          have hc' : (1 / 2 : ℝ) • (g.val * (Matrix.single i j 1 + Matrix.single j i 1)) =
              (1 / 2 : ℝ) • ((Matrix.single i j 1 + Matrix.single j i 1) * g.val) := by
            have h := hc
            change g.val * (1 + (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)) =
              (1 + (1 / 2 : ℝ) • (Matrix.single i j 1 + Matrix.single j i 1)) * g.val at h
            rw [mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul] at h
            exact add_left_cancel h
          exact smul_right_injective _ (by norm_num) hc'
        have hij_entry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hc2
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.single_apply] at hij_entry
        have hji : j ≠ i := Ne.symm hij
        simpa [hij, hji] using hij_entry
    let c : ℝ := g.val 0 0
    have hg_eq : g.val = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [c, hconst_diag i 0]
      · simp [hdiag i j hij, hij]
    have hcsq : c * c = 1 := by
      have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M 0 0) h1
      rw [hg_eq, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
          one_mul, smul_smul] at h00
      simpa using h00
    have hc1 : c = 1 ∨ c = -1 := mul_self_eq_one_iff.mp hcsq
    rcases hc1 with hc1 | hcm1
    · left; ext i j; simp [hg_eq, hc1]
    · right; ext i j; simp [hg_eq, hcm1, Units.val_neg]
  · intro hg X
    rcases hg with rfl | rfl
    · simp
    · ext i j
      simp [smul_spd_mat, Units.val_neg]

/-- `AutSPD n` acts on `SPD n` via the quotient of `GL (Fin n) ℝ` by `{±I}`. -/
instance instMulActionAutSPD [NeZero n] : MulAction (AutSPD n) (SPD n) where
  smul q X := Quotient.liftOn' q (fun g => g • X) fun a b hab => by
    have hmem : a⁻¹ * b ∈ glSignKernel n := (QuotientGroup.leftRel_apply).mp hab
    have hfix := (spd_aut_kernel_eq_sign (a⁻¹ * b)).mpr hmem X
    calc
      a • X = a • ((a⁻¹ * b) • X) := by rw [hfix]
      _ = b • X := by rw [← mul_smul, mul_inv_cancel_left]
  one_smul X := one_smul (GL (Fin n) ℝ) X
  mul_smul q₁ q₂ X := Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ => mul_smul g₁ g₂ X

theorem aut_spd_faithful [NeZero n] (q : AutSPD n) :
    (∀ X : SPD n, q • X = X) → q = 1 := by
  refine Quotient.inductionOn' q fun g hg => ?_
  have hmem : g ∈ glSignKernel n := (spd_aut_kernel_eq_sign g).mp hg
  exact (QuotientGroup.eq_one_iff g).mpr hmem

/-- Orthogonal subgroup `O(n)` inside `GL (Fin n) ℝ`. -/
def orthogonalSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g : GL (Fin n) ℝ | g.val * g.valᵀ = 1}
  mul_mem' := by
    intro a b ha hb
    change (a.val * b.val) * (a.val * b.val)ᵀ = 1
    rw [Matrix.transpose_mul]
    calc
      a.val * b.val * (b.valᵀ * a.valᵀ) = a.val * (b.val * b.valᵀ) * a.valᵀ := by
        simp only [mul_assoc]
      _ = a.val * 1 * a.valᵀ := by rw [hb]
      _ = 1 := by rw [mul_one, ha]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    have haT : a.valᵀ * a.val = 1 := by
      have h : a.inv * (a.val * a.valᵀ) = a.inv * 1 := congrArg (a.inv * ·) ha
      rw [← mul_assoc, a.inv_val, one_mul, mul_one] at h
      calc
        a.valᵀ * a.val = a.inv * a.val := by rw [h]
        _ = 1 := a.inv_val
    have hinv : a.inv = a.valᵀ := by
      calc
        a.inv = a.inv * (a.val * a.valᵀ) := by rw [ha, mul_one]
        _ = (a.inv * a.val) * a.valᵀ := by rw [mul_assoc]
        _ = a.valᵀ := by rw [a.inv_val, one_mul]
    change a.inv * a.invᵀ = 1
    rw [hinv, Matrix.transpose_transpose, haT]

/-- Positive-definite stabilizer of `SPD.identity n` under `GL (Fin n) ℝ` congruence is `O(n)`. -/
theorem stabilizer_spd_eq_orthogonal :
    MulAction.stabilizer (GL (Fin n) ℝ) (SPD.identity n) = orthogonalSubgroup n := by
  ext g
  simp [MulAction.mem_stabilizer_iff, SPD.ext_iff, SPD.identity_mat, orthogonalSubgroup]

/-- Explicit group isomorphism between `orthogonalSubgroup n` and Mathlib's `orthogonalGroup (Fin n) ℝ`. -/
def orthogonalSubgroupEquiv (n : ℕ) :
    orthogonalSubgroup n ≃* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun g :=
    ⟨g.1.val, by
      rw [Matrix.mem_orthogonalGroup_iff (Fin n) ℝ]
      exact g.2⟩
  invFun k :=
    ⟨⟨k.1, k.1ᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ |>.mp k.2),
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ |>.mp k.2)⟩,
      Matrix.mem_orthogonalGroup_iff (Fin n) ℝ |>.mp k.2⟩
  left_inv g := by ext i j; rfl
  right_inv k := by ext i j; rfl
  map_mul' a b := by ext i j; rfl

/-- Separate indefinite Krein / Dirac–Krein stabilizer `H_γ = {g ∈ GL(n, ℝ) | g γ gᵀ = γ}`
for any matrix `γ` (used with indefinite signature symmetry `γ² = 1, γᵀ = γ`). -/
def kreinStabilizerSubgroup (γ : Matrix (Fin n) (Fin n) ℝ) : Subgroup (GL (Fin n) ℝ) where
  carrier := {g : GL (Fin n) ℝ | g.val * γ * g.valᵀ = γ}
  mul_mem' := by
    intro a b ha hb
    change (a.val * b.val) * γ * (a.val * b.val)ᵀ = γ
    rw [Matrix.transpose_mul]
    calc
      a.val * b.val * γ * (b.valᵀ * a.valᵀ)
          = a.val * (b.val * γ * b.valᵀ) * a.valᵀ := by simp only [mul_assoc]
      _ = a.val * γ * a.valᵀ := by rw [hb]
      _ = γ := ha
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    have hT : a.valᵀ * a.invᵀ = 1 := by
      rw [← Matrix.transpose_mul, a.inv_val, Matrix.transpose_one]
    calc
      a.inv * γ * a.invᵀ
          = a.inv * (a.val * γ * a.valᵀ) * a.invᵀ := by rw [ha]
      _ = (a.inv * a.val) * γ * (a.valᵀ * a.invᵀ) := by simp only [mul_assoc]
      _ = γ := by rw [a.inv_val, hT, one_mul, mul_one]

/-- Indefinite Krein stabilizer equivalence with Krein-unitary condition
`kreinAdjoint γ (g⁻¹) * (g⁻¹) = 1` (and involutivity of `kreinAdjoint γ`),
building on `TripotentCliffordKrein`. -/
theorem stabilizer_krein_eq_indefinite_unitary
    (γ : Matrix (Fin n) (Fin n) ℝ) (hγ_sq : γ * γ = 1) (hγ_symm : γᵀ = γ)
    (g : GL (Fin n) ℝ) :
    (g ∈ kreinStabilizerSubgroup γ ↔ g.val * γ * g.valᵀ = γ) ∧
      (g ∈ kreinStabilizerSubgroup γ ↔
        kreinAdjoint γ g.inv * g.inv = 1) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℝ, kreinAdjoint γ (kreinAdjoint γ X) = X) := by
  have hsa : star γ = γ := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hγ_symm
  refine ⟨Iff.rfl, ?_, fun X => krein_adjoint_involutive hγ_sq hsa X⟩
  rw [krein_adjoint_is_unitary_iff hγ_sq g.inv]
  have hstar : star g.inv = g.invᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar]
  have hT_L : g.invᵀ * g.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
  have hT_R : g.valᵀ * g.invᵀ = 1 := by
    rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
  have hinv_R : (g.val * γ * g.valᵀ) * (g.invᵀ * γ * g.inv) = 1 := by
    calc
      (g.val * γ * g.valᵀ) * (g.invᵀ * γ * g.inv)
          = g.val * γ * (g.valᵀ * g.invᵀ) * γ * g.inv := by
              simp only [mul_assoc]
      _ = g.val * (γ * γ) * g.inv := by rw [hT_R, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hγ_sq, mul_one, g.val_inv]
  have hinv_L : (g.invᵀ * γ * g.inv) * (g.val * γ * g.valᵀ) = 1 := by
    calc
      (g.invᵀ * γ * g.inv) * (g.val * γ * g.valᵀ)
          = g.invᵀ * γ * (g.inv * g.val) * γ * g.valᵀ := by
              simp only [mul_assoc]
      _ = g.invᵀ * (γ * γ) * g.valᵀ := by rw [g.inv_val, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hγ_sq, mul_one, hT_L]
  constructor
  · intro hg
    change g.val * γ * g.valᵀ = γ at hg
    rw [hg] at hinv_R
    calc
      g.invᵀ * γ * g.inv = γ * (γ * (g.invᵀ * γ * g.inv)) := by
            rw [← mul_assoc, hγ_sq, one_mul]
      _ = γ := by rw [hinv_R, mul_one]
  · intro hg
    change g.val * γ * g.valᵀ = γ
    rw [hg] at hinv_L
    calc
      g.val * γ * g.valᵀ = (γ * γ) * (g.val * γ * g.valᵀ) := by rw [hγ_sq, one_mul]
      _ = γ * (γ * (g.val * γ * g.valᵀ)) := by simp only [mul_assoc]
      _ = γ := by rw [hinv_L, mul_one]

/-- Concrete `(1, 1)` indefinite Krein witness: `γ₁₁ = diag(1, -1)` is not positive-definite,
while the hyperbolic boost `B = !![5/3, 4/3; 4/3, 5/3]` lies in `kreinStabilizerSubgroup γ₁₁`
and NOT in `orthogonalSubgroup 2`. -/
theorem krein_signature_11_witness :
    let γ₁₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let Bmat : Matrix (Fin 2) (Fin 2) ℝ := !![(5 / 3 : ℝ), 4 / 3; 4 / 3, 5 / 3]
    let Binv : Matrix (Fin 2) (Fin 2) ℝ := !![(5 / 3 : ℝ), -(4 / 3); -(4 / 3), 5 / 3]
    let B : GL (Fin 2) ℝ := ⟨Bmat, Binv,
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Bmat, Binv, Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Bmat, Binv, Matrix.mul_apply, Fin.sum_univ_two]⟩
    γ₁₁ * γ₁₁ = 1 ∧ γ₁₁ᵀ = γ₁₁ ∧ ¬ γ₁₁.PosDef ∧
      B ∈ kreinStabilizerSubgroup γ₁₁ ∧ B ∉ orthogonalSubgroup 2 := by
  intro γ₁₁ Bmat Binv B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [γ₁₁, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [γ₁₁]
  · intro hpd
    have hq := hpd.dotProduct_mulVec_pos (x := ![0, 1]) (by
      intro h0
      have h1 := congrFun h0 1
      simp at h1)
    simp [γ₁₁, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hq
    linarith
  · change Bmat * γ₁₁ * Bmatᵀ = γ₁₁
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Bmat, γ₁₁, Matrix.mul_apply, Fin.sum_univ_two]
  · intro horth
    change Bmat * Bmatᵀ = 1 at horth
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) horth
    norm_num [Bmat, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Constructive single-orbit transitivity of `GL (Fin n) ℝ` on `SPD n` via `X = X^{1/2} I (X^{1/2})ᵀ`. -/
theorem spd_is_homogeneous_space : IsHomogeneousSpace (GL (Fin n) ℝ) (SPD n) := by
  have reach_from_id : ∀ Z : SPD n, ∃ g : GL (Fin n) ℝ, g • SPD.identity n = Z := by
    intro Z
    obtain ⟨C, hC⟩ := (spd_iff_exists_spd_sq Z.mat).mp Z.pos
    have hCunit : IsUnit C.mat := C.pos.isUnit
    rcases hCunit with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    ext1
    rw [smul_spd_identity, hg, C.transpose_eq_self, ← hC]
  intro X Y
  obtain ⟨gX, hX⟩ := reach_from_id X
  obtain ⟨gY, hY⟩ := reach_from_id Y
  refine ⟨gY * gX⁻¹, ?_⟩
  rw [mul_smul, ← hX, inv_smul_smul, hY]

/-- Explicit `GL (Fin n) ℝ`-equivariant bijection `(GL (Fin n) ℝ) ⧸ O(n) ≃ SPD n`. -/
def spdEquivQuotientOrthogonal (n : ℕ) :
    (GL (Fin n) ℝ) ⧸ orthogonalSubgroup n ≃ SPD n :=
  let hstab : MulAction.stabilizer (GL (Fin n) ℝ) (SPD.identity n) = orthogonalSubgroup n :=
    stabilizer_spd_eq_orthogonal
  let e1 : (GL (Fin n) ℝ) ⧸ orthogonalSubgroup n ≃
      (GL (Fin n) ℝ) ⧸ MulAction.stabilizer (GL (Fin n) ℝ) (SPD.identity n) :=
    Quotient.congrRight fun a b => by
      simp only [QuotientGroup.leftRel_apply, hstab]
  let e2 : (GL (Fin n) ℝ) ⧸ MulAction.stabilizer (GL (Fin n) ℝ) (SPD.identity n) ≃
      MulAction.orbit (GL (Fin n) ℝ) (SPD.identity n) :=
    (MulAction.orbitEquivQuotientStabilizer (GL (Fin n) ℝ) (SPD.identity n)).symm
  let e3 : MulAction.orbit (GL (Fin n) ℝ) (SPD.identity n) ≃ SPD n :=
    { toFun := fun x => x.1
      invFun := fun X => ⟨X, by
        obtain ⟨g, hg⟩ := spd_is_homogeneous_space (SPD.identity n) X
        exact ⟨g, hg⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e1.trans (e2.trans e3)

theorem spd_equiv_quotient_orthogonal_smul (g : GL (Fin n) ℝ)
    (q : (GL (Fin n) ℝ) ⧸ orthogonalSubgroup n) :
    spdEquivQuotientOrthogonal n (g • q) = g • spdEquivQuotientOrthogonal n q := by
  refine Quotient.inductionOn' q fun a => ?_
  change (g * a) • SPD.identity n = g • (a • SPD.identity n)
  rw [mul_smul]

/-- Abstract homogeneous cone keeping single-orbit transitivity `IsHomogeneousSpace G P`
explicit as the defining Vinberg property. -/
structure HomogeneousCone (G : Type*) [Group G] (P : Type*) [MulAction G P] : Prop where
  homogeneous : IsHomogeneousSpace G P

/-- Abstract symmetric cone (Koecher–Vinberg / Euclidean Jordan algebra) keeping
`IsHomogeneousSpace G P` explicit alongside Jordan embedding and self-duality. -/
structure SymmetricCone (G : Type*) [Group G] (V : Type*) [AddCommGroup V] [Module ℝ V]
    [JordanAlgebra V] (P : Type*) [MulAction G P] extends HomogeneousCone G P where
  embed : P → V
  embed_inj : Function.Injective embed
  traceInner : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  traceInner_symm : ∀ x y : V, traceInner x y = traceInner y x
  traceInner_pos : ∀ x : V, x ≠ 0 → 0 < traceInner x x
  traceInner_jordan_assoc : ∀ x y z : V, traceInner (x ⊙ y) z = traceInner x (y ⊙ z)
  dual_cone_eq_squares : ∀ v : V,
    (∀ x : P, 0 ≤ traceInner (embed x) v) ↔ ∃ b : V, v = b ⊙ b

/-- `SPD n` is a Vinberg homogeneous cone under `GL (Fin n) ℝ`. -/
theorem spd_homogeneous_cone (n : ℕ) : HomogeneousCone (GL (Fin n) ℝ) (SPD n) :=
  ⟨spd_is_homogeneous_space⟩

private lemma rank_one_add_eps_pos_def (u : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Matrix.vecMulVec u u + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u + ε • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hsymm : M.IsSymm := by
    ext i j
    simp [M, Matrix.vecMulVec, Matrix.one_apply, mul_comm, eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hrank : x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (x ⬝ᵥ u) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec]
    calc
      ∑ i : Fin n, x i * ∑ j : Fin n, u i * u j * x j
          = ∑ i : Fin n, ∑ j : Fin n, (x i * u i) * (x j * u j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ = (∑ i : Fin n, x i * u i) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  have hxx : 0 < x ⬝ᵥ x := by
    simpa [star_trivial] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  change 0 < x† ⬝ᵥ (M *ᵥ x)
  rw [star_trivial]
  dsimp [M]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      hrank, smul_eq_mul]
  nlinarith [sq_nonneg (x ⬝ᵥ u), hxx, hε]

/-- `SPD n` is a Koecher–Vinberg symmetric cone in `SymmMat n`. -/
def spdSymmetricCone (n : ℕ) : SymmetricCone (GL (Fin n) ℝ) (SymmMat n) (SPD n) where
  homogeneous := spd_is_homogeneous_space
  embed := spdToSymmMat
  embed_inj := by
    intro X Y h
    ext1
    exact congrArg Subtype.val h
  traceInner :=
    { toFun := fun X =>
        { toFun := fun Y => SymmMat.traceInner X Y
          map_add' := fun Y Z => by
            change Matrix.trace (X.1 * (Y.1 + Z.1)) =
              Matrix.trace (X.1 * Y.1) + Matrix.trace (X.1 * Z.1)
            rw [mul_add, Matrix.trace_add]
          map_smul' := fun r Y => by
            change Matrix.trace (X.1 * (r • Y.1)) = r * Matrix.trace (X.1 * Y.1)
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] }
      map_add' := fun X Z => by
        ext Y
        change Matrix.trace ((X.1 + Z.1) * Y.1) =
          Matrix.trace (X.1 * Y.1) + Matrix.trace (Z.1 * Y.1)
        rw [add_mul, Matrix.trace_add]
      map_smul' := fun r X => by
        ext Y
        change Matrix.trace ((r • X.1) * Y.1) = r * Matrix.trace (X.1 * Y.1)
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] }
  traceInner_symm := SymmMat.trace_inner_symm
  traceInner_pos := fun x hx =>
    lt_of_le_of_ne (SymmMat.trace_inner_self_nonneg x)
      (Ne.symm (mt (SymmMat.trace_inner_self_eq_zero_iff x).mp hx))
  traceInner_jordan_assoc := SymmMat.trace_inner_jordan_assoc
  dual_cone_eq_squares := by
    intro v
    change (∀ x : SPD n, 0 ≤ SymmMat.traceInner (spdToSymmMat x) v) ↔ v ∈ coneOfSquares n
    rw [← symm_mat_pos_semidef_iff_mem_cone_of_squares v]
    constructor
    · intro hnonneg
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg v.2 fun u => ?_
      by_contra hlt
      push Not at hlt
      rw [star_trivial] at hlt
      let t : ℝ := -(u ⬝ᵥ (v.1 *ᵥ u))
      have ht : 0 < t := neg_pos.mpr hlt
      let ε : ℝ := if Matrix.trace v.1 = 0 then 1 else t / (2 * (|Matrix.trace v.1| + 1))
      have hε : 0 < ε := by
        dsimp [ε]
        split_ifs <;> positivity
      let Xε : SPD n :=
        { mat := Matrix.vecMulVec u u + ε • 1
          symm := by ext i j; simp [Matrix.vecMulVec, Matrix.one_apply, mul_comm, eq_comm]
          pos := rank_one_add_eps_pos_def u hε }
      have htr_nonneg : 0 ≤ Matrix.trace (Xε.mat * v.1) := hnonneg Xε
      have htr_eq : Matrix.trace (Xε.mat * v.1) =
          u ⬝ᵥ (v.1 *ᵥ u) + ε * Matrix.trace v.1 := by
        have h1 : Matrix.trace (Matrix.vecMulVec u u * v.1) = u ⬝ᵥ (v.1 *ᵥ u) := by
          simp [Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec, dotProduct, Matrix.mulVec]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        change Matrix.trace ((Matrix.vecMulVec u u + ε • 1) * v.1) = _
        rw [add_mul, Matrix.smul_mul, one_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, h1]
      rw [htr_eq] at htr_nonneg
      have hbound : ε * |Matrix.trace v.1| < t := by
        dsimp [ε]
        split_ifs with h0
        · simp [h0, ht]
        · have hden : 0 < 2 * (|Matrix.trace v.1| + 1) := by positivity
          have hden1 : 0 < |Matrix.trace v.1| + 1 := by positivity
          calc
            (t / (2 * (|Matrix.trace v.1| + 1))) * |Matrix.trace v.1|
                = (t / 2) * (|Matrix.trace v.1| / (|Matrix.trace v.1| + 1)) := by
                  field_simp
            _ ≤ (t / 2) * 1 := by
                  gcongr
                  exact (div_le_one hden1).mpr (by linarith)
            _ < t := by linarith
      have hle_abs : ε * Matrix.trace v.1 ≤ ε * |Matrix.trace v.1| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
      have ht_def : u ⬝ᵥ (v.1 *ᵥ u) = -t := by simp [t]
      linarith
    · intro hv X
      change 0 ≤ Matrix.trace (X.mat * v.1)
      let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt X.mat
      have hCsq : C * C = X.mat := CFC.sqrt_mul_sqrt_self X.mat X.pos.posSemidef.nonneg
      have hCsymm : Cᴴ = C := (CFC.sqrt_nonneg X.mat).posSemidef.isHermitian
      have htr : Matrix.trace (X.mat * v.1) = Matrix.trace (Cᴴ * v.1 * C) := by
        rw [hCsymm, Matrix.trace_mul_cycle, hCsq]
      rw [htr]
      exact (hv.conjTranspose_mul_mul_same C).trace_nonneg

end Order0AutStabilizersAndHomogeneousSpace

/-- Concrete `n = 2` Koecher–Vinberg symmetric cone witness (Gate 2.5 model witness). -/
def spdSymmetricConeTwo :
    SymmetricCone (GL (Fin 2) ℝ) (SymmMat 2) (SPD 2) :=
  spdSymmetricCone 2

section Order1KoszulOneForm

variable {n : ℕ}

/-- Scalar negative log-determinant function `A ↦ -Real.log A.det` on ambient `Matrix (Fin n) (Fin n) ℝ`. -/
def negLogDetMat (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -Real.log (Matrix.det A)

/-- Real matrix trace as a continuous linear functional on `Matrix (Fin n) (Fin n) ℝ`. -/
def realMatrixTraceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap

@[simp]
lemma real_matrix_trace_clm_apply (A : Matrix (Fin n) (Fin n) ℝ) :
    realMatrixTraceCLM n A = Matrix.trace A := rfl

/-- Real Koszul 1-form `dΨ_X(V) = -Tr(X⁻¹ V)` as a continuous linear map on `Matrix (Fin n) (Fin n) ℝ`. -/
def koszulOneForm (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  -((realMatrixTraceCLM n).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) X⁻¹))

@[simp]
lemma koszul_one_form_apply (X V : Matrix (Fin n) (Fin n) ℝ) :
    koszulOneForm X V = -Matrix.trace (X⁻¹ * V) := rfl

lemma differentiable_det_real :
    Differentiable ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  classical
  have heval (i j : Fin n) : Differentiable ℝ (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.differentiable
  change Differentiable ℝ (fun A : Matrix (Fin n) (Fin n) ℝ => A.det)
  simp_rw [Matrix.det_apply']
  fun_prop

lemma has_deriv_at_det_one_add_smul_zero (M : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) (Matrix.trace M) 0 := by
  let p : Polynomial ℝ := Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)
  have hpder : p.derivative.eval 0 = Matrix.trace M := by
    simpa [p] using Matrix.derivative_det_one_add_X_smul (R := ℝ) M
  have hp := Polynomial.hasDerivAt (p := p) (x := (0 : ℝ))
  rw [hpder] at hp
  have hfun : (fun t : ℝ => (1 + t • M).det) = fun t : ℝ => p.eval t := by
    funext t
    have hev := (RingHom.map_det (Polynomial.evalRingHom t)
      (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).symm
    change ((Polynomial.evalRingHom t).mapMatrix
      (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C)).det = p.eval t at hev
    rw [← hev]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij] <;> ring
  rw [hfun]
  exact hp

private lemma has_deriv_at_det_add_smul_zero {X : Matrix (Fin n) (Fin n) ℝ} (hXdet : X.det ≠ 0)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => (X + t • V).det) (X.det * Matrix.trace (X⁻¹ * V)) 0 := by
  have hXunit : IsUnit X.det := isUnit_iff_ne_zero.mpr hXdet
  have hfactor (t : ℝ) : X + t • V = X * (1 + t • (X⁻¹ * V)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv X hXunit, Matrix.one_mul]
  have heq : (fun t : ℝ => (X + t • V).det) =
      fun t : ℝ => X.det * (1 + t • (X⁻¹ * V)).det := by
    funext t
    rw [hfactor t, Matrix.det_mul]
  rw [heq]
  exact (has_deriv_at_det_one_add_smul_zero (X⁻¹ * V)).const_mul X.det

/-- **Real Koszul 1-Form Theorem**: at any matrix with positive determinant,
`negLogDetMat` has Fréchet derivative `V ↦ -Tr(X⁻¹ V)`. -/
theorem has_fderiv_at_neg_log_det_pos_det {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : 0 < X.det) :
    HasFDerivAt negLogDetMat (koszulOneForm X) X := by
  have hdiff : DifferentiableAt ℝ negLogDetMat X :=
    ((differentiable_det_real X).log hX.ne').neg
  have hf := hdiff.hasFDerivAt
  refine hf.congr_fderiv ?_
  ext V
  have hline : HasDerivAt (fun t : ℝ => X + t • V) V 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const V).const_add X
  have hf0 : HasFDerivAt negLogDetMat (fderiv ℝ negLogDetMat X) (X + (0 : ℝ) • V) := by
    simpa using hf
  have hchain := hf0.comp_hasDerivAt (0 : ℝ) hline
  have hlog : HasDerivAt (fun t : ℝ => negLogDetMat (X + t • V))
      (-Matrix.trace (X⁻¹ * V)) 0 := by
    have hdet := has_deriv_at_det_add_smul_zero hX.ne' V
    have hdiv := (hdet.log (by simpa using hX.ne')).neg
    have hval : -(X.det * Matrix.trace (X⁻¹ * V) / (X + (0 : ℝ) • V).det) =
        -Matrix.trace (X⁻¹ * V) := by
      have hd : X.det ≠ 0 := hX.ne'
      simp only [zero_smul, add_zero]
      field_simp [hd]
    exact hdiv.congr_deriv hval
  exact hchain.unique hlog

/-- Positive definiteness supplies the positive-determinant hypothesis used by
the ambient log-determinant derivative. -/
theorem has_fderiv_at_neg_log_det_real {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    HasFDerivAt negLogDetMat (koszulOneForm X) X :=
  has_fderiv_at_neg_log_det_pos_det hX.det_pos

theorem fderiv_neg_log_det_real_apply {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ negLogDetMat X V = -Matrix.trace (X⁻¹ * V) := by
  rw [(has_fderiv_at_neg_log_det_real hX).fderiv, koszul_one_form_apply]

end Order1KoszulOneForm

section Order1FullConeResolventAndKuboMori

variable {n : ℕ}

/-- Improper matrix resolvent integral `ℒ_X⁻¹(V) = ∫₀^∞ (X + s I)⁻¹ V (X + s I)⁻¹ ds`
defined on all `Matrix (Fin n) (Fin n) ℝ` (proven convergent for all `X.PosDef`). -/
def resolventInvL (X V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * V *
    (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹

/-- Kubo–Mori forward integral operator `ℒ_X(A) = ∫₀¹ X^u A X^{1-u} du`. -/
def kuboMoriL (X A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ u in (0 : ℝ)..1, CFC.rpow X u * A * CFC.rpow X (1 - u)

private lemma pos_def_add_smul_one {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    (X + s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hsymm : (X + s • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
    hX.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all s))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have h1 : 0 < x† ⬝ᵥ (X *ᵥ x) := hX.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ s * (x† ⬝ᵥ x) := mul_nonneg hs (dotProduct_self_star_nonneg x)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  exact add_pos_of_pos_of_nonneg h1 h2

private lemma conj_star_alg_aut_diagonal_add_smul {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (s : ℝ) :
    Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hX.isHermitian.eigenvectorUnitary
        (Matrix.diagonal (fun i : Fin n => hX.isHermitian.eigenvalues i + s)) =
      X + s • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let U := hX.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
  have hdiag : Matrix.diagonal (fun i : Fin n => hX.isHermitian.eigenvalues i + s) =
      Matrix.diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues) +
        s • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, map_add, map_smul, map_one, ← hX.isHermitian.spectral_theorem]

private lemma resolvent_eq_conj_diagonal {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i : Fin n => (hX.isHermitian.eigenvalues i + s)⁻¹) *
        star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  let U := hX.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => hX.isHermitian.eigenvalues i + s)
  let Dinv : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i + s)⁻¹)
  have hD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : hX.isHermitian.eigenvalues i + s ≠ 0 :=
        (add_pos_of_pos_of_nonneg (hX.eigenvalues_pos i) hs).ne'
      simp [hpos]
    · simp [hij]
  have hR : (X + s • (1 : Matrix (Fin n) (Fin n) ℝ)) * φ Dinv = 1 := by
    rw [← conj_star_alg_aut_diagonal_add_smul hX s, ← map_mul, hD, map_one]
  have hDet : IsUnit (X + s • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
    isUnit_iff_ne_zero.mpr (pos_def_add_smul_one hX hs).det_pos.ne'
  calc
    (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
        = (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
            ((X + s • (1 : Matrix (Fin n) (Fin n) ℝ)) * φ Dinv) := by rw [hR, mul_one]
    _ = ((X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
            (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))) * φ Dinv := by rw [mul_assoc]
    _ = φ Dinv := by rw [Matrix.nonsing_inv_mul _ hDet, one_mul]
    _ = (U : Matrix (Fin n) (Fin n) ℝ) * Dinv * star (U : Matrix (Fin n) (Fin n) ℝ) := rfl

private lemma rpow_eq_conj_diagonal {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) (u : ℝ) :
    CFC.rpow X u =
      (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i : Fin n => hX.isHermitian.eigenvalues i ^ u) *
        star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hX.posSemidef.nonneg,
      hX.isHermitian.cfc_eq (fun x : ℝ => x ^ u)]
  rfl

private lemma matrix_eq_sum_single (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, smul_eq_mul, ite_and]

private lemma resolvent_integrand_eigenbasis {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (V : Matrix (Fin n) (Fin n) ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * V *
        (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hX.isHermitian.eigenvectorUnitary
        (∑ i : Fin n, ∑ j : Fin n,
          ((1 / ((hX.isHermitian.eigenvalues i + s) * (hX.isHermitian.eigenvalues j + s))) *
            (star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * V *
              (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j) •
            Matrix.single i j (1 : ℝ)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hX.isHermitian.eigenvectorUnitary
  let Vt : Matrix (Fin n) (Fin n) ℝ := star U * V * U
  let Dinv : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i + s)⁻¹)
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hV_eq : V = U * Vt * star U := by
    dsimp [Vt]
    calc
      V = (U * star U) * V * (U * star U) := by rw [hUU, one_mul, mul_one]
      _ = U * (star U * V * U) * star U := by simp only [mul_assoc]
  have hDmat : Dinv * Vt * Dinv =
      ∑ i : Fin n, ∑ j : Fin n,
        ((1 / ((hX.isHermitian.eigenvalues i + s) * (hX.isHermitian.eigenvalues j + s))) *
          Vt i j) • Matrix.single i j (1 : ℝ) := by
    have hmat := matrix_eq_sum_single (Dinv * Vt * Dinv)
    conv_lhs => rw [hmat]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have ha : hX.isHermitian.eigenvalues i + s ≠ 0 :=
      (add_pos_of_pos_of_nonneg (hX.eigenvalues_pos i) hs).ne'
    have hb : hX.isHermitian.eigenvalues j + s ≠ 0 :=
      (add_pos_of_pos_of_nonneg (hX.eigenvalues_pos j) hs).ne'
    field_simp [ha, hb]
  conv_lhs => rw [resolvent_eq_conj_diagonal hX hs, hV_eq]
  change (U * Dinv * star U) * (U * Vt * star U) * (U * Dinv * star U) =
    U * (∑ i : Fin n, ∑ j : Fin n, _) * star U
  rw [← hDmat]
  calc
    (U * Dinv * star U) * (U * Vt * star U) * (U * Dinv * star U)
        = U * (Dinv * (star U * U) * Vt * (star U * U) * Dinv) * star U := by
          simp only [mul_assoc]
    _ = U * (Dinv * Vt * Dinv) * star U := by
          simp [hUsU]

/-- Full-cone improper integrability of `(X + s I)⁻¹ V (X + s I)⁻¹` on `(0, ∞)` for all `X.PosDef`. -/
theorem integrable_on_resolvent_inv_integrand {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    IntegrableOn
      (fun s : ℝ =>
        (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * V *
          (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)
      (Set.Ioi 0) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hX.isHermitian.eigenvectorUnitary
  let Vt : Matrix (Fin n) (Fin n) ℝ := star U * V * U
  let conjCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) U (star U)
  have hsum_int : IntegrableOn
      (fun s : ℝ => ∑ i : Fin n, ∑ j : Fin n,
        ((1 / ((hX.isHermitian.eigenvalues i + s) * (hX.isHermitian.eigenvalues j + s))) *
          Vt i j) • Matrix.single i j (1 : ℝ))
      (Set.Ioi 0) := by
    refine MeasureTheory.integrable_finsetSum _ fun i _ =>
      MeasureTheory.integrable_finsetSum _ fun j _ => ?_
    have hk : IntegrableOn
        (fun s : ℝ => 1 / ((hX.isHermitian.eigenvalues i + s) *
          (hX.isHermitian.eigenvalues j + s)))
        (Set.Ioi 0) :=
      integrableOn_Ioi_logResolventKernel (hX.eigenvalues_pos i) (hX.eigenvalues_pos j)
    exact (hk.mul_const (Vt i j)).smul_const (Matrix.single i j (1 : ℝ))
  have hcomp : IntegrableOn
      (fun s : ℝ => conjCLM (∑ i : Fin n, ∑ j : Fin n,
        ((1 / ((hX.isHermitian.eigenvalues i + s) * (hX.isHermitian.eigenvalues j + s))) *
          Vt i j) • Matrix.single i j (1 : ℝ)))
      (Set.Ioi 0) :=
    conjCLM.integrable_comp hsum_int
  refine hcomp.congr_fun (fun s hs => ?_) measurableSet_Ioi
  exact (resolvent_integrand_eigenbasis hX V (le_of_lt hs)).symm

/-- Spectral eigenbasis formula for `resolventInvL X V` valid for **all** `X.PosDef`. -/
theorem resolvent_inv_l_eigenbasis {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        resolventInvL X V *
        (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i : Fin n, ∑ j : Fin n,
        (logDividedDifference (hX.isHermitian.eigenvalues i) (hX.isHermitian.eigenvalues j) *
          (star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * V *
            (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j) •
          Matrix.single i j (1 : ℝ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hX.isHermitian.eigenvectorUnitary
  let Vt : Matrix (Fin n) (Fin n) ℝ := star U * V * U
  let conjSymmCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (star U) U
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hint : IntegrableOn
      (fun s : ℝ =>
        (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * V *
          (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)
      (Set.Ioi 0) :=
    integrable_on_resolvent_inv_integrand hX V
  have hcomm := conjSymmCLM.integral_comp_comm hint
  change conjSymmCLM (∫ s in Set.Ioi (0 : ℝ), _) = _
  rw [← hcomm]
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      conjSymmCLM ((X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * V *
          (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((1 / ((hX.isHermitian.eigenvalues i + s) * (hX.isHermitian.eigenvalues j + s))) *
            Vt i j) • Matrix.single i j (1 : ℝ) := by
    intro s hs
    rw [resolvent_integrand_eigenbasis hX V (le_of_lt hs)]
    simp only [conjSymmCLM, ContinuousLinearMap.mulLeftRight_apply,
      Unitary.conjStarAlgAut_apply]
    rw [mul_assoc (star U) (U * _ * star U) U, mul_assoc (U * _) (star U) U, hUsU, mul_one,
        ← mul_assoc (star U) U _, hUsU, one_mul]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt]
  have hsum_int : ∀ i : Fin n, IntegrableOn
      (fun s : ℝ => ∑ j : Fin n,
        ((1 / ((hX.isHermitian.eigenvalues i + s) * (hX.isHermitian.eigenvalues j + s))) *
          Vt i j) • Matrix.single i j (1 : ℝ))
      (Set.Ioi 0) := fun i =>
    MeasureTheory.integrable_finsetSum _ fun j _ =>
      ((integrableOn_Ioi_logResolventKernel (hX.eigenvalues_pos i)
        (hX.eigenvalues_pos j)).mul_const (Vt i j)).smul_const (Matrix.single i j (1 : ℝ))
  rw [MeasureTheory.integral_finsetSum _ fun i _ => hsum_int i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_finsetSum _ fun j _ =>
    ((integrableOn_Ioi_logResolventKernel (hX.eigenvalues_pos i)
      (hX.eigenvalues_pos j)).mul_const (Vt i j)).smul_const (Matrix.single i j (1 : ℝ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_const,
      MeasureTheory.integral_mul_const,
      integral_Ioi_logResolventKernel (hX.eigenvalues_pos i) (hX.eigenvalues_pos j)]

/-- Continuity and linearity of `V ↦ resolventInvL X V` for any `X.PosDef`. -/
def resolventInvLCLM (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosDef) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := resolventInvL X
      map_add' := fun V W => by
        unfold resolventInvL
        have hV := integrable_on_resolvent_inv_integrand hX V
        have hW := integrable_on_resolvent_inv_integrand hX W
        rw [← MeasureTheory.integral_add hV hW]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        rw [mul_add, add_mul]
      map_smul' := fun c V => by
        unfold resolventInvL
        simp only [RingHom.id_apply, ← MeasureTheory.integral_smul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul] }

@[simp]
lemma resolvent_inv_l_clm_apply (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosDef)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    resolventInvLCLM X hX V = resolventInvL X V := rfl

private lemma integral_rpow_pair {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ u in (0 : ℝ)..1, p ^ u * q ^ (1 - u)) = (logDividedDifference p q)⁻¹ := by
  by_cases hpq : p = q
  · subst hpq
    have hfun : (fun u : ℝ => p ^ u * p ^ (1 - u)) = fun _ => p := by
      funext u
      rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
    rw [hfun, intervalIntegral.integral_const, sub_zero, one_smul, logDividedDifference_self,
        inv_inv]
  · have hd : Real.log p - Real.log q ≠ 0 := by
      intro h0
      exact hpq (Real.log_injOn_pos hp hq (sub_eq_zero.mp h0))
    have hfun : (fun u : ℝ => p ^ u * q ^ (1 - u)) =
        fun u => q * Real.exp (u * (Real.log p - Real.log q)) := by
      funext u
      rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq]
      conv_rhs => rw [← Real.exp_log hq, ← Real.exp_add]
      rw [← Real.exp_add, Real.log_exp]
      congr 1
      ring
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (q / (Real.log p - Real.log q)) *
            Real.exp (t * (Real.log p - Real.log q)))
          (q * Real.exp (u * (Real.log p - Real.log q))) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => t * (Real.log p - Real.log q))
          (Real.log p - Real.log q) u := by
        simpa using (hasDerivAt_id u).mul_const (Real.log p - Real.log q)
      have h2 := h1.exp.const_mul (q / (Real.log p - Real.log q))
      convert h2 using 1
      field_simp [hd]
    have hcont : Continuous (fun u : ℝ => q * Real.exp (u * (Real.log p - Real.log q))) := by
      fun_prop
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hexp_d : Real.exp (Real.log p - Real.log q) = p / q := by
      rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
    simp only [one_mul, zero_mul, Real.exp_zero, hexp_d]
    rw [logDividedDifference, ite_eq_right hpq, inv_div]
    field_simp [hq.ne', hd]

/-- Spectral eigenbasis formula for `kuboMoriL X A` valid for **all** `X.PosDef`. -/
theorem kubo_mori_l_eigenbasis {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        kuboMoriL X A *
        (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((logDividedDifference (hX.isHermitian.eigenvalues i) (hX.isHermitian.eigenvalues j))⁻¹ *
          (star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * A *
            (hX.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i j) •
          Matrix.single i j (1 : ℝ) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hX.isHermitian.eigenvectorUnitary
  let At : Matrix (Fin n) (Fin n) ℝ := star U * A * U
  let conjSymmCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (star U) U
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hA_eq : A = U * At * star U := by
    dsimp [At]
    calc
      A = (U * star U) * A * (U * star U) := by rw [hUU, one_mul, mul_one]
      _ = U * (star U * A * U) * star U := by simp only [mul_assoc]
  have hcont_entry (i j : Fin n) :
      Continuous fun u : ℝ =>
        (hX.isHermitian.eigenvalues i ^ u * hX.isHermitian.eigenvalues j ^ (1 - u)) * At i j := by
    have hp : Continuous fun u : ℝ => hX.isHermitian.eigenvalues i ^ u :=
      Continuous.rpow continuous_const continuous_id fun _ => Or.inl (hX.eigenvalues_pos i).ne'
    have hq : Continuous fun u : ℝ => hX.isHermitian.eigenvalues j ^ (1 - u) :=
      Continuous.rpow continuous_const (continuous_const.sub continuous_id) fun _ =>
        Or.inl (hX.eigenvalues_pos j).ne'
    exact (hp.mul hq).mul continuous_const
  have hconj_cancel (M : Matrix (Fin n) (Fin n) ℝ) : star U * (U * M * star U) * U = M := by
    rw [mul_assoc (star U) (U * M * star U) U, mul_assoc (U * M) (star U) U, hUsU, mul_one,
        ← mul_assoc (star U) U M, hUsU, one_mul]
  have hconj_mul (X1 X2 : Matrix (Fin n) (Fin n) ℝ) :
      (U * X1 * star U) * (U * X2 * star U) = U * (X1 * X2) * star U := by
    rw [mul_assoc (U * X1) (star U) (U * X2 * star U),
        ← mul_assoc (star U) (U * X2) (star U), ← mul_assoc (star U) U X2, hUsU, one_mul,
        ← mul_assoc (U * X1) X2 (star U), mul_assoc U X1 X2]
  have hpt (u : ℝ) :
      conjSymmCLM (CFC.rpow X u * A * CFC.rpow X (1 - u)) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((hX.isHermitian.eigenvalues i ^ u * hX.isHermitian.eigenvalues j ^ (1 - u)) *
            At i j) • Matrix.single i j (1 : ℝ) := by
    rw [rpow_eq_conj_diagonal hX u, rpow_eq_conj_diagonal hX (1 - u), hA_eq]
    have hmul :
        conjSymmCLM ((U * Matrix.diagonal (fun i => hX.isHermitian.eigenvalues i ^ u) * star U) *
            (U * At * star U) *
            (U * Matrix.diagonal (fun i => hX.isHermitian.eigenvalues i ^ (1 - u)) * star U)) =
          Matrix.diagonal (fun i => hX.isHermitian.eigenvalues i ^ u) * At *
            Matrix.diagonal (fun i => hX.isHermitian.eigenvalues i ^ (1 - u)) := by
      simp only [conjSymmCLM, ContinuousLinearMap.mulLeftRight_apply]
      rw [hconj_mul, hconj_mul, hconj_cancel, mul_assoc]
    have hmat := matrix_eq_sum_single
      (Matrix.diagonal (fun i => hX.isHermitian.eigenvalues i ^ u) * At *
        Matrix.diagonal (fun i => hX.isHermitian.eigenvalues i ^ (1 - u)))
    rw [hmul]
    conv_lhs => rw [hmat]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hint_orig : IntervalIntegrable
      (fun u : ℝ => CFC.rpow X u * A * CFC.rpow X (1 - u)) volume 0 1 := by
    let conjCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) U (star U)
    have hfun : (fun u : ℝ => CFC.rpow X u * A * CFC.rpow X (1 - u)) =
        fun u => conjCLM (∑ i : Fin n, ∑ j : Fin n,
          ((hX.isHermitian.eigenvalues i ^ u * hX.isHermitian.eigenvalues j ^ (1 - u)) *
            At i j) • Matrix.single i j (1 : ℝ)) := by
      funext u
      have hu := hpt u
      have hu' := congrArg (fun M => U * M * star U) hu
      simp only [conjSymmCLM, ContinuousLinearMap.mulLeftRight_apply] at hu'
      have hL : U * (star U * (CFC.rpow X u * A * CFC.rpow X (1 - u)) * U) * star U =
          CFC.rpow X u * A * CFC.rpow X (1 - u) := by
        calc
          U * (star U * (CFC.rpow X u * A * CFC.rpow X (1 - u)) * U) * star U
              = (U * star U) * (CFC.rpow X u * A * CFC.rpow X (1 - u)) * (U * star U) := by
                simp only [mul_assoc]
          _ = CFC.rpow X u * A * CFC.rpow X (1 - u) := by rw [hUU, one_mul, mul_one]
      rw [hL] at hu'
      exact hu'
    rw [hfun]
    have hcont : Continuous (fun u : ℝ => conjCLM (∑ i : Fin n, ∑ j : Fin n,
        ((hX.isHermitian.eigenvalues i ^ u * hX.isHermitian.eigenvalues j ^ (1 - u)) *
          At i j) • Matrix.single i j (1 : ℝ))) := by
      refine conjCLM.continuous.comp (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (hcont_entry i j).smul continuous_const)
    exact hcont.intervalIntegrable 0 1
  rw [kuboMoriL]
  change conjSymmCLM (∫ u in (0 : ℝ)..1, _) = _
  rw [← conjSymmCLM.intervalIntegral_comp_comm hint_orig]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const,
          integral_rpow_pair (hX.eigenvalues_pos i) (hX.eigenvalues_pos j)]
    · intro j _
      exact ((hcont_entry i j).smul continuous_const).intervalIntegrable 0 1
  · intro i _
    exact (continuous_finsetSum _ fun j _ => (hcont_entry i j).smul continuous_const).intervalIntegrable 0 1

/-- **Full-Cone Two-Sided Inverse Theorem (1)**: `ℒ_X (ℒ_X⁻¹ (V)) = V` for **all** `X.PosDef`. -/
theorem kubo_mori_l_comp_resolvent_inv_l {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    kuboMoriL X (resolventInvL X V) = V := by
  let U : Matrix (Fin n) (Fin n) ℝ := hX.isHermitian.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hk := kubo_mori_l_eigenbasis hX (resolventInvL X V)
  have hr := resolvent_inv_l_eigenbasis hX V
  have heig : ∀ i j : Fin n,
      (star U * resolventInvL X V * U) i j =
        logDividedDifference (hX.isHermitian.eigenvalues i) (hX.isHermitian.eigenvalues j) *
          (star U * V * U) i j := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hr
    simpa [U, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      ite_and, Finset.sum_ite_eq', Finset.mem_univ] using hij
  have hconj : star U * kuboMoriL X (resolventInvL X V) * U = star U * V * U := by
    rw [hk]
    conv_rhs => rw [matrix_eq_sum_single (star U * V * U)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [heig i j]
    have hpos : logDividedDifference (hX.isHermitian.eigenvalues i)
        (hX.isHermitian.eigenvalues j) ≠ 0 :=
      (logDividedDifference_pos (hX.eigenvalues_pos i) (hX.eigenvalues_pos j)).ne'
    field_simp [hpos]
  calc
    kuboMoriL X (resolventInvL X V)
        = (U * star U) * kuboMoriL X (resolventInvL X V) * (U * star U) := by
          rw [hUU, one_mul, mul_one]
    _ = U * (star U * kuboMoriL X (resolventInvL X V) * U) * star U := by
          simp only [mul_assoc]
    _ = U * (star U * V * U) * star U := by rw [hconj]
    _ = (U * star U) * V * (U * star U) := by simp only [mul_assoc]
    _ = V := by rw [hUU, one_mul, mul_one]

/-- **Full-Cone Two-Sided Inverse Theorem (2)**: `ℒ_X⁻¹ (ℒ_X (A)) = A` for **all** `X.PosDef`. -/
theorem resolvent_inv_l_comp_kubo_mori_l {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    resolventInvL X (kuboMoriL X A) = A := by
  let U : Matrix (Fin n) (Fin n) ℝ := hX.isHermitian.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hr := resolvent_inv_l_eigenbasis hX (kuboMoriL X A)
  have hk := kubo_mori_l_eigenbasis hX A
  have heig : ∀ i j : Fin n,
      (star U * kuboMoriL X A * U) i j =
        (logDividedDifference (hX.isHermitian.eigenvalues i) (hX.isHermitian.eigenvalues j))⁻¹ *
          (star U * A * U) i j := by
    intro i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hk
    simpa [U, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      ite_and, Finset.sum_ite_eq', Finset.mem_univ] using hij
  have hconj : star U * resolventInvL X (kuboMoriL X A) * U = star U * A * U := by
    rw [hr]
    conv_rhs => rw [matrix_eq_sum_single (star U * A * U)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [heig i j]
    have hpos : logDividedDifference (hX.isHermitian.eigenvalues i)
        (hX.isHermitian.eigenvalues j) ≠ 0 :=
      (logDividedDifference_pos (hX.eigenvalues_pos i) (hX.eigenvalues_pos j)).ne'
    field_simp [hpos]
  calc
    resolventInvL X (kuboMoriL X A)
        = (U * star U) * resolventInvL X (kuboMoriL X A) * (U * star U) := by
          rw [hUU, one_mul, mul_one]
    _ = U * (star U * resolventInvL X (kuboMoriL X A) * U) * star U := by
          simp only [mul_assoc]
    _ = U * (star U * A * U) * star U := by rw [hconj]
    _ = (U * star U) * A * (U * star U) := by simp only [mul_assoc]
    _ = A := by rw [hUU, one_mul, mul_one]

/-- Trace recovery on the resolvent inverse: `Tr(ℒ_X⁻¹(V)) = Tr(X⁻¹ V)` for all `X.PosDef`. -/
theorem trace_resolvent_inv_l_eq {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef)
    (V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (resolventInvL X V) = Matrix.trace (X⁻¹ * V) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hX.isHermitian.eigenvectorUnitary
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have htr_res : Matrix.trace (resolventInvL X V) = Matrix.trace (star U * resolventInvL X V * U) := by
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have htr_inv : Matrix.trace (X⁻¹ * V) = Matrix.trace ((star U * X⁻¹ * U) * (star U * V * U)) := by
    have hXinv : X⁻¹ = U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i)⁻¹) * star U := by
      simpa using resolvent_eq_conj_diagonal hX (le_refl 0)
    have h1 : (star U * X⁻¹ * U) * (star U * V * U) = star U * (X⁻¹ * V) * U := by
      calc
        (star U * X⁻¹ * U) * (star U * V * U)
            = star U * X⁻¹ * (U * star U) * V * U := by simp only [mul_assoc]
        _ = star U * (X⁻¹ * V) * U := by rw [hUU, mul_one]; simp only [mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [htr_res, htr_inv, resolvent_inv_l_eigenbasis hX V]
  have hXinv_diag : star U * X⁻¹ * U = Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i)⁻¹) := by
    have hXinv : X⁻¹ = U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i)⁻¹) * star U := by
      simpa using resolvent_eq_conj_diagonal hX (le_refl 0)
    rw [hXinv]
    have h1 : star U * (U * Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i)⁻¹) * star U) * U =
        Matrix.diagonal (fun i => (hX.isHermitian.eigenvalues i)⁻¹) := by
      rw [mul_assoc (star U) (U * _ * star U) U, mul_assoc (U * _) (star U) U, hUsU, mul_one,
          ← mul_assoc (star U) U _, hUsU, one_mul]
    exact h1
  rw [hXinv_diag]
  simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, Matrix.diagonal_mul, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ i) h)]
  rw [Finset.sum_eq_single i (fun x_1 _ hx1 => by simp [hx1])
      (fun h => absurd (Finset.mem_univ i) h)]
  simp only [↓reduceIte, logDividedDifference_self]
  rfl

private lemma integral_ball_log_pair {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ t in (0 : ℝ)..1, (1 + t * (p - 1))⁻¹ * (1 + t * (q - 1))⁻¹) =
      logDividedDifference p q := by
  have hpos_line (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      0 < 1 + t * (r - 1) := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hrewrite : 1 + t * (r - 1) = (1 - t) + t * r := by ring
    rw [hrewrite]
    by_cases ht1 : t = 1
    · subst ht1; simpa using hr
    · have ht_lt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
      have htr : 0 ≤ t * r := mul_nonneg ht.1 hr.le
      linarith
  by_cases hpq : p = q
  · subst hpq
    by_cases hp1 : p = 1
    · subst hp1
      simp [logDividedDifference_self]
    · have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => -(p - 1)⁻¹ * (1 + s * (p - 1))⁻¹)
            ((1 + t * (p - 1))⁻¹ * (1 + t * (p - 1))⁻¹) t := by
        intro t ht
        have hne : 1 + t * (p - 1) ≠ 0 := (hpos_line p hp ht).ne'
        have h1 : HasDerivAt (fun s : ℝ => 1 + s * (p - 1)) (p - 1) t := by
          simpa using ((hasDerivAt_id t).mul_const (p - 1)).const_add 1
        have h2 := (h1.inv hne).const_mul (-(p - 1)⁻¹)
        convert h2 using 1
        field_simp [hp1', hne]
      have hcont : ContinuousOn
          (fun t : ℝ => (1 + t * (p - 1))⁻¹ * (1 + t * (p - 1))⁻¹) (Set.uIcc (0 : ℝ) 1) := by
        intro t ht
        have hne : 1 + t * (p - 1) ≠ 0 := (hpos_line p hp ht).ne'
        exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hne |>.mul
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hne)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
          logDividedDifference_self]
      simp only [one_mul, zero_mul, add_sub_cancel, add_zero, inv_one]
      field_simp [hp.ne', hp1']
      ring
  · have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ =>
            (Real.log (1 + s * (p - 1)) - Real.log (1 + s * (q - 1))) / (p - q))
          ((1 + t * (p - 1))⁻¹ * (1 + t * (q - 1))⁻¹) t := by
      intro t ht
      have hnp : 1 + t * (p - 1) ≠ 0 := (hpos_line p hp ht).ne'
      have hnq : 1 + t * (q - 1) ≠ 0 := (hpos_line q hq ht).ne'
      have hp_d : HasDerivAt (fun s : ℝ => Real.log (1 + s * (p - 1)))
          ((p - 1) / (1 + t * (p - 1))) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + s * (p - 1)) (p - 1) t := by
          simpa using ((hasDerivAt_id t).mul_const (p - 1)).const_add 1
        simpa [div_eq_mul_inv] using h1.log hnp
      have hq_d : HasDerivAt (fun s : ℝ => Real.log (1 + s * (q - 1)))
          ((q - 1) / (1 + t * (q - 1))) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + s * (q - 1)) (q - 1) t := by
          simpa using ((hasDerivAt_id t).mul_const (q - 1)).const_add 1
        simpa [div_eq_mul_inv] using h1.log hnq
      have hd := (hp_d.sub hq_d).div_const (p - q)
      convert hd using 1
      field_simp [hpq', hnp, hnq]
      ring
    have hcont : ContinuousOn
        (fun t : ℝ => (1 + t * (p - 1))⁻¹ * (1 + t * (q - 1))⁻¹) (Set.uIcc (0 : ℝ) 1) := by
      intro t ht
      have hnp : 1 + t * (p - 1) ≠ 0 := (hpos_line p hp ht).ne'
      have hnq : 1 + t * (q - 1) ≠ 0 := (hpos_line q hq ht).ne'
      exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hnp |>.mul
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hnq)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        logDividedDifference, ite_eq_right hpq]
    simp

/-- For any `X.PosDef` with `[NeZero n]`, there exists `c > 0` (`c = ‖X‖`) such that
`‖c⁻¹ • X - 1‖ < 1`, enabling global extension of `NormedSpace.log` via `c • (c⁻¹ • X)`. -/
theorem exists_pos_scale_norm_lt_one [NeZero n] {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ‖c⁻¹ • X - 1‖ < 1 := by
  have hXne : X ≠ 0 := by
    intro h0
    have hx := hX.dotProduct_mulVec_pos (x := Pi.single 0 1) (by
      intro hz
      have h00 := congrFun hz 0
      simp at h00)
    simp [h0] at hx
  let c : ℝ := ‖X‖
  have hc : 0 < c := norm_pos_iff.mpr hXne
  refine ⟨c, hc, ?_⟩
  let U := hX.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
  have hX_norm_ge : ∀ i : Fin n, hX.isHermitian.eigenvalues i ≤ c := by
    intro i
    have hspec : X = φ (Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hX.isHermitian.eigenvalues)) :=
      hX.isHermitian.spectral_theorem
    have hdiag_norm : ‖Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hX.isHermitian.eigenvalues)‖ = c := by
      have h1 : Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hX.isHermitian.eigenvalues) =
          ((star U : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X *
            (U : Matrix (Fin n) (Fin n) ℝ) := by
        conv_rhs => rw [hspec]
        simp only [φ, Unitary.conjStarAlgAut_apply, Unitary.coe_star]
        have hUsU : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
          Unitary.coe_star_mul_self U
        rw [mul_assoc (star (U : Matrix (Fin n) (Fin n) ℝ)),
            mul_assoc ((U : Matrix (Fin n) (Fin n) ℝ) * _), hUsU, mul_one,
            ← mul_assoc (star (U : Matrix (Fin n) (Fin n) ℝ)), hUsU, one_mul]
      rw [h1]
      change ‖((star U : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
        X * (U : Matrix (Fin n) (Fin n) ℝ)‖ = c
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    rw [Matrix.l2_opNorm_diagonal] at hdiag_norm
    have hle := norm_le_pi_norm ((RCLike.ofReal : ℝ → ℝ) ∘ hX.isHermitian.eigenvalues) i
    rw [hdiag_norm] at hle
    simpa [RCLike.ofReal_real_eq_id, abs_of_pos (hX.eigenvalues_pos i)] using hle
  have hsub : c⁻¹ • X - 1 = φ (Matrix.diagonal (fun i => c⁻¹ * hX.isHermitian.eigenvalues i - 1)) := by
    have hspec : X = φ (Matrix.diagonal (RCLike.ofReal ∘ hX.isHermitian.eigenvalues)) :=
      hX.isHermitian.spectral_theorem
    conv_lhs => rw [hspec]
    rw [← map_smul, ← map_one φ, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  simp only [φ, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  rw [pi_norm_lt_iff zero_lt_one]
  intro i
  have hi_pos : 0 < c⁻¹ * hX.isHermitian.eigenvalues i :=
    mul_pos (inv_pos.mpr hc) (hX.eigenvalues_pos i)
  have hi_le : c⁻¹ * hX.isHermitian.eigenvalues i ≤ 1 := by
    rw [inv_mul_le_one₀ hc]
    exact hX_norm_ge i
  rw [Real.norm_eq_abs, abs_sub_lt_iff]
  constructor <;> linarith

private lemma normed_log_eq_cfc_log_of_pos_def_ball [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hball : ‖A - 1‖ < 1) :
    NormedSpace.log A = CFC.log A := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)
  let U := hA.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
  let φCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ)
      (U : Matrix (Fin n) (Fin n) ℝ) (star (U : Matrix (Fin n) (Fin n) ℝ))
  have hφ_apply (M : Matrix (Fin n) (Fin n) ℝ) : φCLM M = φ M := rfl
  have hU_norm : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hUsU : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hA_spec : A = φ (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)) :=
    hA.isHermitian.spectral_theorem
  have hdiag_sub :
      Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) -
          (1 : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.diagonal (fun i : Fin n => hA.isHermitian.eigenvalues i - 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_norm : ‖Matrix.diagonal (fun i : Fin n => hA.isHermitian.eigenvalues i - 1)‖ < 1 := by
    have heq : Matrix.diagonal (fun i : Fin n => hA.isHermitian.eigenvalues i - 1) =
        ((star U : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * (A - 1) *
          (U : Matrix (Fin n) (Fin n) ℝ) := by
      conv_rhs => rw [hA_spec]
      rw [← map_one φ, ← map_sub φ, hdiag_sub]
      simp only [φ, Unitary.conjStarAlgAut_apply]
      rw [Unitary.coe_star,
          mul_assoc (star (U : Matrix (Fin n) (Fin n) ℝ)),
          mul_assoc ((U : Matrix (Fin n) (Fin n) ℝ) * _), hUsU, mul_one,
          ← mul_assoc (star (U : Matrix (Fin n) (Fin n) ℝ)), hUsU, one_mul]
    rw [heq]
    change ‖((star U : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      (A - 1) * (U : Matrix (Fin n) (Fin n) ℝ)‖ < 1
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hball
  have hdiag_summable :
      Summable fun k : ℕ =>
        ((-1) ^ (k + 1) / k : ℝ) •
          (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) -
            (1 : Matrix (Fin n) (Fin n) ℝ)) ^ k := by
    have hpow_le : ∀ k : ℕ,
        ‖((-1) ^ (k + 1) / k : ℝ) •
            (Matrix.diagonal (fun i : Fin n => hA.isHermitian.eigenvalues i - 1)) ^ k‖ ≤
          if k = 0 then 0 else
            ‖Matrix.diagonal (fun i : Fin n => hA.isHermitian.eigenvalues i - 1)‖ ^ (k - 1) := by
      intro k
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos hm]
        calc
          (1 / ((m + 1 : ℕ) : ℝ)) *
              ‖Matrix.diagonal (fun i : Fin n => hA.isHermitian.eigenvalues i - 1) ^ (m + 1)‖
              ≤ 1 * ‖Matrix.diagonal (fun i : Fin n => hA.isHermitian.eigenvalues i - 1)‖ ^ (m + 1) := by
                gcongr
                · exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
                · exact norm_pow_le _ _
          _ ≤ ‖Matrix.diagonal (fun i : Fin n => hA.isHermitian.eigenvalues i - 1)‖ ^ m := by
                rw [one_mul, pow_succ]
                exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hdiag_norm.le
    rw [hdiag_sub]
    have hu : Summable fun k : ℕ =>
        if k = 0 then (0 : ℝ) else
          ‖Matrix.diagonal (fun i : Fin n => hA.isHermitian.eigenvalues i - 1)‖ ^ (k - 1) := by
      rw [← summable_nat_add_iff 1]
      simpa using summable_geometric_of_lt_one (norm_nonneg _) hdiag_norm
    exact Summable.of_norm_bounded hu hpow_le
  have hlog_comm :
      NormedSpace.log A =
        φ (NormedSpace.log (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues))) := by
    conv_lhs => rw [NormedSpace.log_eq_tsum ℝ]; dsimp only; rw [hA_spec, ← map_one φ, ← map_sub φ]
    conv_rhs => rw [NormedSpace.log_eq_tsum ℝ]; dsimp only
    have hmap :
        (fun k : ℕ =>
          ((-1) ^ (k + 1) / k : ℝ) •
            (φ (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) - 1)) ^ k) =
          fun k : ℕ =>
            φCLM (((-1) ^ (k + 1) / k : ℝ) •
              (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) - 1) ^ k) := by
      funext k
      rw [hφ_apply, ← map_pow φ, ← map_smul φ]
    rw [hmap, ← φCLM.map_tsum hdiag_summable, hφ_apply]
  have hlog_diag :
      NormedSpace.log (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)) =
        Matrix.diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ Real.log ∘ hA.isHermitian.eigenvalues) := by
    ext i j
    let series : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k =>
      ((-1) ^ (k + 1) / k : ℝ) •
        (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) - 1) ^ k
    have hseries : Summable series := by simpa [series] using hdiag_summable
    let heval : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have hentry := heval.map_tsum hseries
    have hlog_lhs := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
      (congrFun (NormedSpace.log_eq_tsum ℝ (𝔸 := Matrix (Fin n) (Fin n) ℝ))
        (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)))
    rw [hlog_lhs]
    have hentry' : (∑' k : ℕ, series k) i j = ∑' k : ℕ, series k i j := by
      change heval (∑' k : ℕ, series k) = ∑' k : ℕ, heval (series k)
      exact hentry
    have hpow_entry : ∀ k : ℕ,
        (series k) i j =
          if i = j then
            ((-1) ^ (k + 1) / k : ℝ) * (hA.isHermitian.eigenvalues i - 1) ^ k
          else 0 := by
      intro k
      dsimp only [series]
      rw [hdiag_sub, Matrix.diagonal_pow]
      by_cases hij : i = j
      · subst hij; simp [smul_eq_mul]
      · simp [hij]
    rw [hentry']
    simp_rw [hpow_entry]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id,
        id_eq]
      have hi_norm : ‖hA.isHermitian.eigenvalues i - 1‖ < 1 := by
        rw [Matrix.l2_opNorm_diagonal] at hdiag_norm
        have := lt_of_le_of_lt (norm_le_pi_norm (fun k => hA.isHermitian.eigenvalues k - 1) i)
          hdiag_norm
        simpa using this
      have hexp_real : Real.exp (NormedSpace.log (hA.isHermitian.eigenvalues i)) =
          hA.isHermitian.eigenvalues i := by
        rw [Real.exp_eq_exp_ℝ]
        have h1 := InfoGeometry.Topology.NoncommBanachExpComponent.exp_log_one_add hi_norm
        simpa [add_sub_cancel] using h1
      have hlog_eq : NormedSpace.log (hA.isHermitian.eigenvalues i) =
          Real.log (hA.isHermitian.eigenvalues i) := by
        conv_rhs => rw [← hexp_real, Real.log_exp]
      rw [← hlog_eq, NormedSpace.log_eq_tsum ℝ]
      rfl
    · simp [hij]
  rw [hlog_comm, hlog_diag]
  unfold CFC.log
  exact (hA.isHermitian.cfc_eq Real.log).symm

private lemma log_divided_difference_scale {c p q : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) :
    c⁻¹ * logDividedDifference (c⁻¹ * p) (c⁻¹ * q) = logDividedDifference p q := by
  by_cases hpq : p = q
  · subst hpq
    simp only [logDividedDifference_self]
    field_simp [hc.ne', hp.ne']
  · have hne : c⁻¹ * p ≠ c⁻¹ * q := fun h => hpq (mul_left_cancel₀ (inv_ne_zero hc.ne') h)
    rw [logDividedDifference, ite_eq_right hne, logDividedDifference, ite_eq_right hpq,
        Real.log_mul (inv_pos.mpr hc).ne' hp.ne', Real.log_mul (inv_pos.mpr hc).ne' hq.ne']
    field_simp [hc.ne', sub_ne_zero.mpr hpq]
    ring

private lemma pos_unit_convex_comb {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hr : 0 < r) :
    0 < 1 + t * (r - 1) := by
  have hrewrite : 1 + t * (r - 1) = (1 - t) + t * r := by ring
  rw [hrewrite]
  by_cases h : t = 1
  · subst h; simpa using hr
  · have ht_lt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 h)
    have htr : 0 ≤ t * r := mul_nonneg ht0 hr.le
    linarith

/-- Bridge between rescaled `logFDeriv (c⁻¹ • X)` and full-cone `resolventInvL X` on all `X.PosDef`. -/
theorem smul_inv_log_fderiv_eq_resolvent_inv_l [NeZero n] {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) {c : ℝ} (hc : 0 < c) (hball : ‖c⁻¹ • X - 1‖ < 1) :
    c⁻¹ • logFDeriv (c⁻¹ • X) = resolventInvLCLM X hX := by
  let U : Matrix (Fin n) (Fin n) ℝ := hX.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hX.isHermitian.eigenvectorUnitary
  let conjSymmCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) (star U) U
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  ext1 V
  let Vt : Matrix (Fin n) (Fin n) ℝ := star U * V * U
  have hV_eq : V = U * Vt * star U := by
    dsimp [Vt]
    calc
      V = (U * star U) * V * (U * star U) := by rw [hUU, one_mul, mul_one]
      _ = U * (star U * V * U) * star U := by simp only [mul_assoc]
  have hpos_eig_line (i : Fin n) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      0 < 1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1) := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact pos_unit_convex_comb ht.1 ht.2 (mul_pos (inv_pos.mpr hc) (hX.eigenvalues_pos i))
  have hline_inv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      Ring.inverse (1 + t • (c⁻¹ • X - 1)) =
        φ (Matrix.diagonal (fun i => (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹)) := by
    have hline_diag : 1 + t • (c⁻¹ • X - 1) =
        φ (Matrix.diagonal (fun i => 1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))) := by
      conv_lhs => rw [hX.isHermitian.spectral_theorem]
      rw [← map_smul φ, ← map_one φ, ← map_sub φ, ← map_smul φ, ← map_add φ]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij]
    let D := Matrix.diagonal (fun i => 1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))
    let Dinv := Matrix.diagonal (fun i => (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹)
    have hD_R : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [(hpos_eig_line i ht).ne']
      · simp [hij]
    have hD_L : Dinv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [(hpos_eig_line i ht).ne']
      · simp [hij]
    let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
      ⟨φ D, φ Dinv, by rw [← map_mul, hD_R, map_one], by rw [← map_mul, hD_L, map_one]⟩
    have hu : (u : Matrix (Fin n) (Fin n) ℝ) = 1 + t • (c⁻¹ • X - 1) := hline_diag.symm
    rw [← hu, Ring.inverse_unit]
    rfl
  have hcont_inv : ContinuousOn (fun t : ℝ => Ring.inverse (1 + t • (c⁻¹ • X - 1)))
      (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    have ht_norm : ‖t • (c⁻¹ • X - 1)‖ < 1 := by
      rw [Set.uIcc_of_le zero_le_one] at ht
      calc
        ‖t • (c⁻¹ • X - 1)‖ = |t| * ‖c⁻¹ • X - 1‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖c⁻¹ • X - 1‖ := mul_le_mul_of_nonneg_right
            (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) (norm_nonneg _)
        _ < 1 := by simpa using hball
    have hContInv : ContinuousAt Ring.inverse (1 + t • (c⁻¹ • X - 1)) := by
      simpa [coe_unitOneAdd] using NormedRing.inverse_continuousAt (unitOneAdd ht_norm)
    have hContLine : ContinuousAt (fun s : ℝ => 1 + s • (c⁻¹ • X - 1)) t :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact (ContinuousAt.comp (g := Ring.inverse) (f := fun s : ℝ => 1 + s • (c⁻¹ • X - 1))
      hContInv hContLine).continuousWithinAt
  have hint_seg : IntervalIntegrable
      (fun t : ℝ =>
        ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ)
          (Ring.inverse (1 + t • (c⁻¹ • X - 1))) (Ring.inverse (1 + t • (c⁻¹ • X - 1))))
      volume 0 1 :=
    ((ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ)).continuous.comp_continuousOn
      hcont_inv |>.clm_apply hcont_inv).intervalIntegrable
  have hint_apply : IntervalIntegrable
      (fun t : ℝ =>
        Ring.inverse (1 + t • (c⁻¹ • X - 1)) * V * Ring.inverse (1 + t • (c⁻¹ • X - 1)))
      volume 0 1 :=
    ((hcont_inv.mul continuousOn_const).mul hcont_inv).intervalIntegrable
  have hconj_eq :
      star U * ((c⁻¹ • logFDeriv (c⁻¹ • X)) V) * U =
        star U * (resolventInvL X V) * U := by
    change conjSymmCLM (c⁻¹ • logFDeriv (c⁻¹ • X) V) = star U * resolventInvL X V * U
    rw [map_smul, logFDeriv, ContinuousLinearMap.intervalIntegral_apply hint_seg V]
    simp only [ContinuousLinearMap.mulLeftRight_apply]
    rw [← conjSymmCLM.intervalIntegral_comp_comm hint_apply]
    have hpt : Set.EqOn
        (fun t : ℝ =>
          conjSymmCLM (Ring.inverse (1 + t • (c⁻¹ • X - 1)) * V *
            Ring.inverse (1 + t • (c⁻¹ • X - 1))))
        (fun t : ℝ =>
          ∑ i : Fin n, ∑ j : Fin n,
            (((1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹ *
              (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues j - 1))⁻¹) * Vt i j) •
              Matrix.single i j (1 : ℝ))
        (Set.uIcc (0 : ℝ) 1) := by
      intro t ht
      dsimp only
      rw [hline_inv t ht, hV_eq]
      simp only [conjSymmCLM, ContinuousLinearMap.mulLeftRight_apply, φ, Unitary.conjStarAlgAut_apply]
      have hconj_cancel (M : Matrix (Fin n) (Fin n) ℝ) : star U * (U * M * star U) * U = M := by
        rw [mul_assoc (star U) (U * M * star U) U, mul_assoc (U * M) (star U) U, hUsU, mul_one,
            ← mul_assoc (star U) U M, hUsU, one_mul]
      have hconj_mul (X1 X2 : Matrix (Fin n) (Fin n) ℝ) :
          (U * X1 * star U) * (U * X2 * star U) = U * (X1 * X2) * star U := by
        rw [mul_assoc (U * X1) (star U) (U * X2 * star U),
            ← mul_assoc (star U) (U * X2) (star U), ← mul_assoc (star U) U X2, hUsU, one_mul,
            ← mul_assoc (U * X1) X2 (star U), mul_assoc U X1 X2]
      have hmul :
          star U * ((U * Matrix.diagonal
              (fun i => (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹) * star U) *
              (U * Vt * star U) *
              (U * Matrix.diagonal
              (fun i => (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹) * star U)) * U =
            Matrix.diagonal (fun i => (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹) *
              Vt * Matrix.diagonal (fun i => (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹) := by
        rw [hconj_mul, hconj_mul, hconj_cancel, mul_assoc]
      have hmat := matrix_eq_sum_single
        (Matrix.diagonal (fun i => (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹) *
          Vt * Matrix.diagonal (fun i => (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹))
      rw [hmul]
      conv_lhs => rw [hmat]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    rw [intervalIntegral.integral_congr hpt]
    have hcont_ij (i j : Fin n) : ContinuousOn
        (fun t : ℝ =>
          ((1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1))⁻¹ *
            (1 + t * (c⁻¹ * hX.isHermitian.eigenvalues j - 1))⁻¹) * Vt i j)
        (Set.uIcc (0 : ℝ) 1) := by
      intro t ht
      have hpi : 1 + t * (c⁻¹ * hX.isHermitian.eigenvalues i - 1) ≠ 0 :=
        (hpos_eig_line i ht).ne'
      have hpj : 1 + t * (c⁻¹ * hX.isHermitian.eigenvalues j - 1) ≠ 0 :=
        (hpos_eig_line j ht).ne'
      exact (((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hpi |>.mul
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hpj)).mul
        continuousAt_const).continuousWithinAt
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)]
    · rw [Finset.smul_sum, resolvent_inv_l_eigenbasis hX V]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ)]
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const,
            integral_ball_log_pair (mul_pos (inv_pos.mpr hc) (hX.eigenvalues_pos i))
              (mul_pos (inv_pos.mpr hc) (hX.eigenvalues_pos j)),
            smul_smul]
        congr 1
        rw [← mul_assoc, log_divided_difference_scale hc (hX.eigenvalues_pos i) (hX.eigenvalues_pos j)]
      · intro j _
        exact ((hcont_ij i j).smul continuousOn_const).intervalIntegrable
    · intro i _
      exact (continuousOn_finsetSum _ fun j _ => (hcont_ij i j).smul continuousOn_const).intervalIntegrable
  calc
    (c⁻¹ • logFDeriv (c⁻¹ • X)) V
        = (U * star U) * ((c⁻¹ • logFDeriv (c⁻¹ • X)) V) * (U * star U) := by
          rw [hUU, one_mul, mul_one]
    _ = U * (star U * ((c⁻¹ • logFDeriv (c⁻¹ • X)) V) * U) * star U := by
          simp only [mul_assoc]
    _ = U * (star U * resolventInvL X V * U) * star U := by rw [hconj_eq]
    _ = (U * star U) * resolventInvL X V * (U * star U) := by simp only [mul_assoc]
    _ = resolventInvLCLM X hX V := by rw [hUU, one_mul, mul_one]; rfl

/-- Rescaled operator logarithm `Real.log c • 1 + NormedSpace.log (c⁻¹ • Y)`, which agrees
with `CFC.log Y` on all `Y.PosDef` with `‖c⁻¹ • Y - 1‖ < 1` and is Fréchet differentiable
on the entire ambient `Matrix (Fin n) (Fin n) ℝ`. -/
def rescaledNegLog (c : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(Real.log c • (1 : Matrix (Fin n) (Fin n) ℝ) + NormedSpace.log (c⁻¹ • Y))

/-- Agreement of `-rescaledNegLog` with `-CFC.log` for all `Y.PosDef` with `‖c⁻¹ • Y - 1‖ < 1`. -/
theorem rescaled_neg_log_eq_neg_cfc_log [NeZero n] {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef)
    {c : ℝ} (hc : 0 < c) (hball : ‖c⁻¹ • Y - 1‖ < 1) :
    rescaledNegLog c Y = -CFC.log Y := by
  have hY_strict : IsStrictlyPositive Y := Matrix.isStrictlyPositive_iff_posDef.mpr hY
  have hYc_pd : (c⁻¹ • Y).PosDef := hY.smul (inv_pos.mpr hc)
  have hYc_strict : IsStrictlyPositive (c⁻¹ • Y) :=
    Matrix.isStrictlyPositive_iff_posDef.mpr hYc_pd
  unfold rescaledNegLog
  rw [normed_log_eq_cfc_log_of_pos_def_ball hYc_pd hball]
  have hsmul : Y = c • (c⁻¹ • Y) := by
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  conv_rhs => rw [hsmul]
  rw [CFC.log_smul' (c⁻¹ • Y) hc hYc_strict, Algebra.algebraMap_eq_smul_one]

/-- **Full-Cone Fréchet Derivative of `-Log` (Ambient `Matrix (Fin n) (Fin n) ℝ`)**:
For **every** `X.PosDef` (`[NeZero n]`), choosing any `c > 0` with `‖c⁻¹ • X - 1‖ < 1`
(which always exists by `exists_pos_scale_norm_lt_one`), `rescaledNegLog c` agrees with `-CFC.log`
on an open `PosDef` neighborhood of `X` and has `HasFDerivAt` equal to `-resolventInvLCLM X hX`. -/
theorem has_fderiv_at_neg_rescaled_log_all_pos_def [NeZero n] {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) {c : ℝ} (hc : 0 < c) (hball : ‖c⁻¹ • X - 1‖ < 1) :
    HasFDerivAt (rescaledNegLog c) (-resolventInvLCLM X hX) X := by
  have hscale : HasFDerivAt (fun Y : Matrix (Fin n) (Fin n) ℝ => c⁻¹ • Y)
      (c⁻¹ • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) X :=
    (hasFDerivAt_id X).const_smul c⁻¹
  have hlog : HasFDerivAt (fun Y : Matrix (Fin n) (Fin n) ℝ => NormedSpace.log (c⁻¹ • Y))
      ((logFDeriv (c⁻¹ • X)).comp
        (c⁻¹ • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))) X :=
    (hasFDerivAt_log_ball hball).comp X hscale
  have hadd := (hlog.const_add (Real.log c • (1 : Matrix (Fin n) (Fin n) ℝ))).neg
  have hderiv :
      -((logFDeriv (c⁻¹ • X)).comp
          (c⁻¹ • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ))) =
        -resolventInvLCLM X hX := by
    rw [← smul_inv_log_fderiv_eq_resolvent_inv_l hX hc hball]
    ext1 V
    simp
  rw [hderiv] at hadd
  exact hadd

/-- **Full-Cone Fréchet Derivative of `-CFC.log` Within Symmetric Matrices** for **all** `X.PosDef`. -/
theorem has_fderiv_within_at_neg_cfc_log_all_pos_def [NeZero n]
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    HasFDerivWithinAt (fun Y : Matrix (Fin n) (Fin n) ℝ => -CFC.log Y)
      (-resolventInvLCLM X hX) {Y : Matrix (Fin n) (Fin n) ℝ | Y.IsSymm} X := by
  obtain ⟨c, hc, hball⟩ := exists_pos_scale_norm_lt_one hX
  have hfull := (has_fderiv_at_neg_rescaled_log_all_pos_def hX hc hball).hasFDerivWithinAt
    (s := {Y : Matrix (Fin n) (Fin n) ℝ | Y.IsSymm})
  have hX_symm : (⟨X, hX.isHermitian⟩ : SymmMatrix n) ∈
      interior (symmPSDCone n : Set (SymmMatrix n)) :=
    (posDef_iff_mem_interior_symmPSDCone hX.isHermitian).mp hX
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp isOpen_interior _ hX_symm
  let r₂ : ℝ := c * (1 - ‖c⁻¹ • X - 1‖)
  have hr₂ : 0 < r₂ := mul_pos hc (sub_pos.mpr hball)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine hfull.congr_of_eventuallyEq ?_ (rescaled_neg_log_eq_neg_cfc_log hX hc hball).symm
  change ∀ᶠ Y in 𝓝[{Y : Matrix (Fin n) (Fin n) ℝ | Y.IsSymm}] X,
    -CFC.log Y = rescaledNegLog c Y
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds X hr] with Y hY hY_symm
  have hY_symm' : (⟨Y, hY_symm⟩ : SymmMatrix n) ∈ Metric.ball (⟨X, hX.isHermitian⟩ : SymmMatrix n) r₁ := by
    rw [Metric.mem_ball, dist_eq_norm] at hY ⊢
    exact lt_of_lt_of_le hY (min_le_left _ _)
  have hY_int : (⟨Y, hY_symm⟩ : SymmMatrix n) ∈ interior (symmPSDCone n : Set (SymmMatrix n)) :=
    hball₁ hY_symm'
  have hY_pd : Y.PosDef := (posDef_iff_mem_interior_symmPSDCone hY_symm).mpr hY_int
  have hY_ball : ‖c⁻¹ • Y - 1‖ < 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hY
    have hdist : ‖Y - X‖ < r₂ := lt_of_lt_of_le hY (min_le_right _ _)
    have hdiff : c⁻¹ • Y - 1 = c⁻¹ • (Y - X) + (c⁻¹ • X - 1) := by
      rw [smul_sub, sub_add_sub_cancel]
    rw [hdiff]
    have h1 : ‖c⁻¹ • (Y - X)‖ < 1 - ‖c⁻¹ • X - 1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      calc
        c⁻¹ * ‖Y - X‖ < c⁻¹ * r₂ := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hc)
        _ = 1 - ‖c⁻¹ • X - 1‖ := by
              dsimp [r₂]
              field_simp [hc.ne']
    linarith [norm_add_le (c⁻¹ • (Y - X)) (c⁻¹ • X - 1)]
  exact (rescaled_neg_log_eq_neg_cfc_log hY_pd hc hY_ball).symm

/-- Continuous linear map on `SymmMatrix n` induced by `resolventInvL` at `X.PosDef`. -/
def symmResolventInvLCLM {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) :
    SymmMatrix n →L[ℝ] SymmMatrix n :=
  { toFun := fun V =>
      ⟨resolventInvL X V.1, by
        change (resolventInvL X V.1)ᵀ = resolventInvL X V.1
        have hU := hX.isHermitian.eigenvectorUnitary
        have hint := integrable_on_resolvent_inv_integrand hX V.1
        have htr : (∫ s in Set.Ioi (0 : ℝ),
            (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * V.1 *
              (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)ᵀ =
            ∫ s in Set.Ioi (0 : ℝ),
              ((X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * V.1 *
                (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)ᵀ := by
          let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
            LinearMap.toContinuousLinearMap
              { toFun := Matrix.transpose
                map_add' := Matrix.transpose_add
                map_smul' := fun r A => Matrix.transpose_smul r A }
          exact (trCLM.integral_comp_comm hint).symm
        unfold resolventInvL
        rw [htr]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hsymm_s : ((X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).IsSymm := by
          change ((X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹)ᵀ = _
          rw [Matrix.transpose_nonsing_inv]
          congr 1
          exact (hX.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all s))).eq
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymm_s.eq, V.2.eq, mul_assoc]⟩
    map_add' := fun V W => by
      ext1
      exact (resolventInvLCLM X hX).map_add V.1 W.1
    map_smul' := fun r V => by
      ext1
      exact (resolventInvLCLM X hX).map_smul r V.1
    cont := by
      apply Continuous.subtype_mk
      exact (resolventInvLCLM X hX).continuous.comp continuous_subtype_val }

/-- **Full-Cone Fréchet Derivative on `SymmMatrix n`**: `Y ↦ -CFC.log Y.1` has `HasFDerivAt`
equal to `-symmResolventInvLCLM X.pos` at **every** `X : SPD n`. -/
theorem has_fderiv_at_neg_cfc_log_symm_matrix [NeZero n] (X : SPD n) :
    HasFDerivAt
      (fun Y : SymmMatrix n =>
        -(⟨CFC.log Y.1, IsSelfAdjoint.log⟩ : SymmMatrix n))
      (-symmResolventInvLCLM X.pos) ⟨X.mat, X.symm⟩ := by
  have hwithin := has_fderiv_within_at_neg_cfc_log_all_pos_def X.pos
  rw [hasFDerivWithinAt_iff_tendsto] at hwithin
  rw [hasFDerivAt_iff_tendsto]
  have htend : Tendsto (fun Y : SymmMatrix n => Y.1) (𝓝 ⟨X.mat, X.symm⟩)
      (𝓝[{Y : Matrix (Fin n) (Fin n) ℝ | Y.IsSymm}] X.mat) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun Y => Y.2⟩
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    exact ⟨ε, hε, fun {_} h => h⟩
  simpa [symmResolventInvLCLM, Function.comp_def] using hwithin.comp htend

end Order1FullConeResolventAndKuboMori

section Order1MaurerCartanAndDuals

variable {n : ℕ}

/-- Cone Maurer–Cartan soldering 1-form `Ω_X(V) = X⁻¹ V` on `Matrix (Fin n) (Fin n) ℝ`. -/
def mcSolderForm (X V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X⁻¹ * V

/-- BKM Maurer–Cartan soldering 1-form `Ω_X^{BKM}(V) = ℒ_X⁻¹(V)` on `Matrix (Fin n) (Fin n) ℝ`. -/
def mcSolderBKM (X V : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  resolventInvL X V

/-- `G`-equivariance of `mcSolderForm` under `GL (Fin n) ℝ` congruence. -/
theorem mc_solder_congr_equivariant (g : GL (Fin n) ℝ) (X V : Matrix (Fin n) (Fin n) ℝ)
    (hX : IsUnit X) :
    mcSolderForm (congruenceAction g.val X) (congruenceAction g.val V) =
      g.invᵀ * mcSolderForm X V * g.valᵀ := by
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hinv_congr : (g.val * X * g.valᵀ)⁻¹ = g.invᵀ * X⁻¹ * g.inv := by
    have hT_R : g.valᵀ * g.invᵀ = 1 := by
      rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
    have hT_L : g.invᵀ * g.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
    have hR : (g.val * X * g.valᵀ) * (g.invᵀ * X⁻¹ * g.inv) = 1 := by
      calc
        (g.val * X * g.valᵀ) * (g.invᵀ * X⁻¹ * g.inv)
            = g.val * X * (g.valᵀ * g.invᵀ) * X⁻¹ * g.inv := by simp only [mul_assoc]
        _ = g.val * (X * X⁻¹) * g.inv := by rw [hT_R, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv X hXdet, mul_one, g.val_inv]
    have hDet : IsUnit (g.val * X * g.valᵀ).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hgdet : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
      exact (hgdet.mul hXdet).mul hgdet
    calc
      (g.val * X * g.valᵀ)⁻¹
          = (g.val * X * g.valᵀ)⁻¹ * ((g.val * X * g.valᵀ) * (g.invᵀ * X⁻¹ * g.inv)) := by
            rw [hR, mul_one]
      _ = ((g.val * X * g.valᵀ)⁻¹ * (g.val * X * g.valᵀ)) * (g.invᵀ * X⁻¹ * g.inv) := by
            simp only [mul_assoc]
      _ = g.invᵀ * X⁻¹ * g.inv := by rw [Matrix.nonsing_inv_mul _ hDet, one_mul]
  unfold mcSolderForm congruenceAction
  rw [hinv_congr]
  calc
    (g.invᵀ * X⁻¹ * g.inv) * (g.val * V * g.valᵀ)
        = g.invᵀ * X⁻¹ * (g.inv * g.val) * V * g.valᵀ := by simp only [mul_assoc]
    _ = g.invᵀ * (X⁻¹ * V) * g.valᵀ := by rw [g.inv_val, mul_one]; simp only [mul_assoc]

/-- Orthogonal `O(n)`-equivariance of the BKM Maurer–Cartan soldering form `mcSolderBKM`. -/
theorem mc_solder_bkm_orthog_equivariant (k : Matrix.orthogonalGroup (Fin n) ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosDef) (V : Matrix (Fin n) (Fin n) ℝ) :
    mcSolderBKM (k.1 * X * k.1ᵀ) (k.1 * V * k.1ᵀ) =
      k.1 * mcSolderBKM X V * k.1ᵀ := by
  have hkR : k.1 * k.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp k.2
  have hkL : k.1ᵀ * k.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp k.2
  have hk_unit : IsUnit k.1 := ⟨⟨k.1, k.1ᵀ, hkR, hkL⟩, rfl⟩
  have hkX_pd : (k.1 * X * k.1ᵀ).PosDef := by
    have hmul : k.1 * X * k.1ᵀ = (k.1ᵀ)ᴴ * X * k.1ᵀ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hmul]
    exact hX.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit ⟨⟨k.1ᵀ, k.1, hkL, hkR⟩, rfl⟩)
  let conjK : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) k.1 k.1ᵀ
  have hint := integrable_on_resolvent_inv_integrand hX V
  have hcomm := conjK.integral_comp_comm hint
  unfold mcSolderBKM resolventInvL
  change _ = conjK (∫ s in Set.Ioi (0 : ℝ), _)
  rw [← hcomm]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hsum : k.1 * X * k.1ᵀ + s • (1 : Matrix (Fin n) (Fin n) ℝ) =
      k.1 * (X + s • (1 : Matrix (Fin n) (Fin n) ℝ)) * k.1ᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hkR]
  have hinv_s : (k.1 * X * k.1ᵀ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      k.1 * (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * k.1ᵀ := by
    have hDet1 : IsUnit (k.1 * X * k.1ᵀ + s • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      isUnit_iff_ne_zero.mpr (pos_def_add_smul_one hkX_pd (le_of_lt hs)).det_pos.ne'
    have hDet2 : IsUnit (X + s • (1 : Matrix (Fin n) (Fin n) ℝ)).det :=
      isUnit_iff_ne_zero.mpr (pos_def_add_smul_one hX (le_of_lt hs)).det_pos.ne'
    have hR : (k.1 * X * k.1ᵀ + s • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (k.1 * (X + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * k.1ᵀ) = 1 := by
      rw [hsum]
      calc
        (k.1 * (X + s • 1) * k.1ᵀ) * (k.1 * (X + s • 1)⁻¹ * k.1ᵀ)
            = k.1 * (X + s • 1) * (k.1ᵀ * k.1) * (X + s • 1)⁻¹ * k.1ᵀ := by
              simp only [mul_assoc]
        _ = k.1 * ((X + s • 1) * (X + s • 1)⁻¹) * k.1ᵀ := by
              rw [hkL, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hDet2, mul_one, hkR]
    calc
      (k.1 * X * k.1ᵀ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
          = (k.1 * X * k.1ᵀ + s • 1)⁻¹ * ((k.1 * X * k.1ᵀ + s • 1) *
              (k.1 * (X + s • 1)⁻¹ * k.1ᵀ)) := by rw [hR, mul_one]
      _ = ((k.1 * X * k.1ᵀ + s • 1)⁻¹ * (k.1 * X * k.1ᵀ + s • 1)) *
            (k.1 * (X + s • 1)⁻¹ * k.1ᵀ) := by simp only [mul_assoc]
      _ = k.1 * (X + s • 1)⁻¹ * k.1ᵀ := by rw [Matrix.nonsing_inv_mul _ hDet1, one_mul]
  have hconj_k (X1 X2 : Matrix (Fin n) (Fin n) ℝ) :
      (k.1 * X1 * k.1ᵀ) * (k.1 * X2 * k.1ᵀ) = k.1 * (X1 * X2) * k.1ᵀ := by
    rw [mul_assoc (k.1 * X1) k.1ᵀ (k.1 * X2 * k.1ᵀ), ← mul_assoc k.1ᵀ (k.1 * X2) k.1ᵀ,
        ← mul_assoc k.1ᵀ k.1 X2, hkL, one_mul, ← mul_assoc (k.1 * X1) X2 k.1ᵀ, mul_assoc k.1 X1 X2]
  rw [hinv_s]
  simp only [conjK, ContinuousLinearMap.mulLeftRight_apply]
  rw [hconj_k, hconj_k, mul_assoc]

/-- Trace recovery: `Tr(Ω_X(V)) = -dΨ_X(V)` for `mcSolderForm`. -/
theorem mc_solder_trace_recovery (X : SPD n) (V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (mcSolderForm X.mat V) = -(fderiv ℝ negLogDetMat X.mat V) := by
  rw [fderiv_neg_log_det_real_apply X.pos V, neg_neg]
  rfl

/-- Trace recovery: `Tr(Ω_X^{BKM}(V)) = -dΨ_X(V)` for `mcSolderBKM`. -/
theorem mc_solder_bkm_trace_recovery (X : SPD n) (V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (mcSolderBKM X.mat V) = -(fderiv ℝ negLogDetMat X.mat V) := by
  rw [mcSolderBKM, trace_resolvent_inv_l_eq X.pos V, fderiv_neg_log_det_real_apply X.pos V, neg_neg]

/-- Exact symmetrized pullback of `mcSolderForm` at `X = g * gᵀ` with tangent
`dX = dg * gᵀ + g * dgᵀ`: `X⁻¹ dX = (gᵀ)⁻¹ (g⁻¹ dg + (g⁻¹ dg)ᵀ) gᵀ`. -/
theorem mc_solder_gram_pullback (g : GL (Fin n) ℝ) (dg : Matrix (Fin n) (Fin n) ℝ) :
    mcSolderForm (g.val * g.valᵀ) (dg * g.valᵀ + g.val * dgᵀ) =
      g.invᵀ * (g.inv * dg + (g.inv * dg)ᵀ) * g.valᵀ := by
  have hT_L : g.invᵀ * g.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
  have hT_R : g.valᵀ * g.invᵀ = 1 := by
    rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
  have hG_det : IsUnit (g.val * g.valᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det g.val |>.mp g.isUnit).mul
      (Matrix.isUnit_iff_isUnit_det g.val |>.mp g.isUnit)
  have hG_inv : (g.val * g.valᵀ)⁻¹ = g.invᵀ * g.inv := by
    have hR : (g.val * g.valᵀ) * (g.invᵀ * g.inv) = 1 := by
      calc
        (g.val * g.valᵀ) * (g.invᵀ * g.inv)
            = g.val * (g.valᵀ * g.invᵀ) * g.inv := by simp only [mul_assoc]
        _ = 1 := by rw [hT_R, mul_one, g.val_inv]
    calc
      (g.val * g.valᵀ)⁻¹ = (g.val * g.valᵀ)⁻¹ * ((g.val * g.valᵀ) * (g.invᵀ * g.inv)) := by
            rw [hR, mul_one]
      _ = ((g.val * g.valᵀ)⁻¹ * (g.val * g.valᵀ)) * (g.invᵀ * g.inv) := by simp only [mul_assoc]
      _ = g.invᵀ * g.inv := by rw [Matrix.nonsing_inv_mul _ hG_det, one_mul]
  unfold mcSolderForm
  rw [hG_inv, Matrix.transpose_mul]
  calc
    (g.invᵀ * g.inv) * (dg * g.valᵀ + g.val * dgᵀ)
        = g.invᵀ * (g.inv * dg) * g.valᵀ + g.invᵀ * ((g.inv * g.val) * dgᵀ) := by
          rw [mul_add]; simp only [mul_assoc]
    _ = g.invᵀ * (g.inv * dg) * g.valᵀ + g.invᵀ * (dgᵀ * (g.invᵀ * g.valᵀ)) := by
          rw [g.inv_val, one_mul, hT_L, mul_one]
    _ = g.invᵀ * (g.inv * dg + dgᵀ * g.invᵀ) * g.valᵀ := by
          simp only [mul_add, add_mul, mul_assoc]

/-- Trace of the symmetrized Gram pullback equals `2 Tr(g⁻¹ dg)`. -/
theorem mc_solder_gram_pullback_trace (g : GL (Fin n) ℝ) (dg : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (mcSolderForm (g.val * g.valᵀ) (dg * g.valᵀ + g.val * dgᵀ)) =
      2 * Matrix.trace (g.inv * dg) := by
  have hT_R : g.valᵀ * g.invᵀ = 1 := by
    rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
  rw [mc_solder_gram_pullback, Matrix.trace_mul_cycle, hT_R, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_transpose, two_mul]

/-- Sign-exact Souriau / Legendre momentum map `X ↦ Y_dual := -X⁻¹`. -/
def souriauDualMap (X : SPD n) : Matrix (Fin n) (Fin n) ℝ :=
  -X.mat⁻¹

theorem souriau_dual_map_eq_neg_dual_cone (X : SPD n) :
    souriauDualMap X = -(dualConeMap 1 zero_lt_one X).mat := by
  simp [souriauDualMap, dual_cone_map_mat]

/-- Involution of the Souriau momentum map: `-((-X⁻¹)⁻¹) = X`. -/
theorem souriau_dual_map_involution (X : SPD n) :
    -(souriauDualMap X)⁻¹ = X.mat := by
  have hXdet : IsUnit X.mat.det := isUnit_iff_ne_zero.mpr X.det_ne_zero
  have hDet : IsUnit (-X.mat⁻¹).det := by
    rw [Matrix.det_neg, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact (isUnit_one.neg.pow (Fintype.card (Fin n))).mul hXdet.inv
  have hR : (-X.mat⁻¹) * (-X.mat) = 1 := by
    rw [neg_mul_neg, Matrix.nonsing_inv_mul X.mat hXdet]
  unfold souriauDualMap
  have hinv : (-X.mat⁻¹)⁻¹ = -X.mat := by
    calc
      (-X.mat⁻¹)⁻¹ = (-X.mat⁻¹)⁻¹ * ((-X.mat⁻¹) * (-X.mat)) := by rw [hR, mul_one]
      _ = ((-X.mat⁻¹)⁻¹ * (-X.mat⁻¹)) * (-X.mat) := by simp only [mul_assoc]
      _ = -X.mat := by rw [Matrix.nonsing_inv_mul _ hDet, one_mul]
  rw [hinv, neg_neg]

/-- Coadjoint `GL (Fin n) ℝ`-equivariance of the Souriau momentum map:
`souriauDualMap (g • X) = (gᵀ)⁻¹ * souriauDualMap X * g⁻¹`. -/
theorem souriau_dual_map_coadjoint_equivariant (g : GL (Fin n) ℝ) (X : SPD n) :
    souriauDualMap (g • X) = g.invᵀ * souriauDualMap X * g.inv := by
  have hT_R : g.valᵀ * g.invᵀ = 1 := by
    rw [← Matrix.transpose_mul, g.inv_val, Matrix.transpose_one]
  have hDet : IsUnit (g.val * X.mat * g.valᵀ).det :=
    isUnit_iff_ne_zero.mpr (g • X).det_ne_zero
  have hXdet : IsUnit X.mat.det := isUnit_iff_ne_zero.mpr X.det_ne_zero
  have hR : (g.val * X.mat * g.valᵀ) * (g.invᵀ * X.mat⁻¹ * g.inv) = 1 := by
    calc
      (g.val * X.mat * g.valᵀ) * (g.invᵀ * X.mat⁻¹ * g.inv)
          = g.val * X.mat * (g.valᵀ * g.invᵀ) * X.mat⁻¹ * g.inv := by simp only [mul_assoc]
      _ = g.val * (X.mat * X.mat⁻¹) * g.inv := by rw [hT_R, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv X.mat hXdet, mul_one, g.val_inv]
  have hinv : (g • X).mat⁻¹ = g.invᵀ * X.mat⁻¹ * g.inv := by
    rw [smul_spd_mat]
    calc
      (g.val * X.mat * g.valᵀ)⁻¹
          = (g.val * X.mat * g.valᵀ)⁻¹ * ((g.val * X.mat * g.valᵀ) *
              (g.invᵀ * X.mat⁻¹ * g.inv)) := by rw [hR, mul_one]
      _ = ((g.val * X.mat * g.valᵀ)⁻¹ * (g.val * X.mat * g.valᵀ)) *
            (g.invᵀ * X.mat⁻¹ * g.inv) := by simp only [mul_assoc]
      _ = g.invᵀ * X.mat⁻¹ * g.inv := by rw [Matrix.nonsing_inv_mul _ hDet, one_mul]
  unfold souriauDualMap
  rw [hinv, Matrix.mul_neg, Matrix.neg_mul]

/-- Dual Legendre potential `Ψ*(Y) = -n - ln det(-Y)` for `Y = -X⁻¹`. -/
def souriauDualPotential (Y : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(n : ℝ) - Real.log (Matrix.det (-Y))

/-- Exact Souriau–Legendre contact identity `Ψ(X) + Ψ*(Y_dual) = Tr(X Y_dual)`. -/
theorem souriau_legendre_contact (X : SPD n) :
    negLogDetReal X + souriauDualPotential (souriauDualMap X) =
      Matrix.trace (X.mat * souriauDualMap X) := by
  have hXdet : IsUnit X.mat.det := isUnit_iff_ne_zero.mpr X.det_ne_zero
  have hinv_mul : X.mat * X.mat⁻¹ = 1 := Matrix.mul_nonsing_inv X.mat hXdet
  have htr : Matrix.trace (X.mat * souriauDualMap X) = -(n : ℝ) := by
    rw [souriauDualMap, Matrix.mul_neg, Matrix.trace_neg, hinv_mul, Matrix.trace_one,
        Fintype.card_fin]
  have hdet : Matrix.det (-souriauDualMap X) = (Matrix.det X.mat)⁻¹ := by
    rw [souriauDualMap, neg_neg, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  unfold negLogDetReal souriauDualPotential
  rw [htr, hdet, Real.log_inv]
  ring

/-- Thermal Gibbs dual momentum map `Q(β) = exp(-β) / Tr(exp(-β))`. -/
def gibbsDualMap (β : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  density (-β)

theorem gibbs_dual_map_pos_def_and_trace [NeZero n] (β : Matrix (Fin n) (Fin n) ℝ)
    (hβ : β.IsSymm) :
    (gibbsDualMap β).PosDef ∧ Matrix.trace (gibbsDualMap β) = 1 := by
  have hβ_sa : IsSelfAdjoint (-β) := (Matrix.isHermitian_iff_isSymm.mpr hβ).neg
  have hstrict := density_strictlyPositive (-β) hβ_sa
  have hpd : (gibbsDualMap β).PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hstrict
  have hZ : partition (-β) ≠ 0 := (partition_pos (-β) hβ_sa).ne'
  exact ⟨hpd, trace_density (-β) hZ⟩

/-- Thermal Gibbs dual relation `Q(β) = -∇Φ(β)`:
`fderiv ℝ thermalMassieu β V = -Tr(gibbsDualMap β * V)` under `[NeZero n]`. -/
theorem has_fderiv_at_thermal_massieu [NeZero n] (β : Matrix (Fin n) (Fin n) ℝ)
    (hβ : β.IsSymm) :
    HasFDerivAt thermalMassieu
      (-((realMatrixTraceCLM n).comp (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)
        (gibbsDualMap β))))
      β := by
  have hβ_sa : IsSelfAdjoint (-β) := (Matrix.isHermitian_iff_isSymm.mpr hβ).neg
  have hZ_pos : 0 < partition (-β) := partition_pos (-β) hβ_sa
  have hpart := (hasFDerivAt_partition (-β)).comp β
    ((hasFDerivAt_id β).neg :
      HasFDerivAt (fun K : Matrix (Fin n) (Fin n) ℝ => -K)
        (-ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℝ)) β)
  have hlog := hpart.log hZ_pos.ne'
  refine hlog.congr_fderiv ?_
  ext V
  simp only [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id,
    FunLike.coe_smul, FunLike.coe_neg, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', real_matrix_trace_clm_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul, partitionDifferential_apply]
  unfold gibbsDualMap density
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_neg]
  rfl

theorem fderiv_thermal_massieu_apply [NeZero n] (β : Matrix (Fin n) (Fin n) ℝ)
    (hβ : β.IsSymm) (V : Matrix (Fin n) (Fin n) ℝ) :
    fderiv ℝ thermalMassieu β V = -Matrix.trace (gibbsDualMap β * V) := by
  rw [(has_fderiv_at_thermal_massieu β hβ).fderiv]
  simp

end Order1MaurerCartanAndDuals

section TrapT16NoncommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00⟩

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ`
for every `n : ℕ`. -/
theorem mat_n_plus_two_real_noncomm_witness (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A := by
  let e0 : Fin (n + 2) := ⟨0, by omega⟩
  let e1 : Fin (n + 2) := ⟨1, by omega⟩
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Matrix.single e0 e1 1
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Matrix.single e1 e0 1
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ => M e0 e0) h
  have hne : e0 ≠ e1 := by simp [e0, e1]
  simp only [A, B, Matrix.mul_apply, Matrix.single_apply, ite_and] at h00
  simp [Ne.symm hne] at h00

end TrapT16NoncommutativityWitnesses

end InfoGeometry.PureMath.ErlangenLogPotentialOrder01

end
