/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import InfoGeometry.Krein.KreinSpace
import InfoGeometry.Canonical.FeshbachBoundaryCounterexamples

set_option autoImplicit false

/-!
# Krein-Space Schur Complements (`QRP = R`) and Halmos `2 × 2` Unitary Dilation

1. **Bounded Halmos `2 × 2` Unitary Dilation & Robinson's `CFC.sqrt` Intertwining:**
   On `WithLp 2 (H × H)`, we construct `2 × 2` block operators `blockCLM`, define
   `defectOp T := CFC.sqrt (1 - star T * T)` for `‖T‖ ≤ 1`, prove `D * C = C * D`
   via `Commute.cfcₙ_nnreal` yielding `defectOp (star T) * T = T * defectOp T`, and
   prove unitarity of `juliaOp T` and `halmosDilation T`.
2. **Complex Krein Spaces `(K, J)`, `J`-Selfadjoint Schur Complements, and `QRP = R`:**
   We define complex fundamental symmetries `IsFundamentalSymmetry J`, indefinite
   Krein pairing `kreinInner J`, Krein adjoint `kreinAdjoint J A := J * star A * J`,
   ordered Schur complement factorization preserving self-adjointness, a real-Krein
   bridge to `InfoGeometry.Krein.KreinSpace`, and infinite-dimensional Hilbert/Krein
   generalizations of two-sided `QRP = R` corner support and sesquilinear Gram splitting
   from `InfoGeometry.Canonical.FeshbachBoundaryCounterexamples`.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.KreinSchurAndHalmosDilation

open scoped InnerProductSpace

section BlockCLM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bounded `2 × 2` block operator on `WithLp 2 (H × H)`. -/
def blockCLM (A B C D : H →L[ℂ] H) :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
    ((A ∘L WithLp.fstL 2 ℂ H H + B ∘L WithLp.sndL 2 ℂ H H).prod
      (C ∘L WithLp.fstL 2 ℂ H H + D ∘L WithLp.sndL 2 ℂ H H))

@[simp] lemma blockCLM_apply_fst (A B C D : H →L[ℂ] H) (x : WithLp 2 (H × H)) :
    (blockCLM A B C D x).ofLp.1 = A x.ofLp.1 + B x.ofLp.2 := rfl

@[simp] lemma blockCLM_apply_snd (A B C D : H →L[ℂ] H) (x : WithLp 2 (H × H)) :
    (blockCLM A B C D x).ofLp.2 = C x.ofLp.1 + D x.ofLp.2 := rfl

lemma blockCLM_toLp (A B C D : H →L[ℂ] H) (u v : H) :
    blockCLM A B C D (WithLp.toLp 2 (u, v)) = WithLp.toLp 2 (A u + B v, C u + D v) := rfl

private lemma lp_clm_ext {f g : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (h1 : ∀ x, (f x).ofLp.1 = (g x).ofLp.1) (h2 : ∀ x, (f x).ofLp.2 = (g x).ofLp.2) :
    f = g :=
  ContinuousLinearMap.ext fun x => WithLp.ofLp_injective 2 (Prod.ext (h1 x) (h2 x))

lemma blockCLM_inj {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : H →L[ℂ] H}
    (h : blockCLM A₁ B₁ C₁ D₁ = blockCLM A₂ B₂ C₂ D₂) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x
  · have h' := congrArg (fun f : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) =>
      (f (WithLp.toLp 2 (x, (0 : H)))).ofLp.1) h
    simpa only [blockCLM_toLp, WithLp.ofLp_toLp, map_zero, add_zero] using h'
  · have h' := congrArg (fun f : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) =>
      (f (WithLp.toLp 2 ((0 : H), x))).ofLp.1) h
    simpa only [blockCLM_toLp, WithLp.ofLp_toLp, map_zero, zero_add] using h'
  · have h' := congrArg (fun f : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) =>
      (f (WithLp.toLp 2 (x, (0 : H)))).ofLp.2) h
    simpa only [blockCLM_toLp, WithLp.ofLp_toLp, map_zero, add_zero] using h'
  · have h' := congrArg (fun f : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) =>
      (f (WithLp.toLp 2 ((0 : H), x))).ofLp.2) h
    simpa only [blockCLM_toLp, WithLp.ofLp_toLp, map_zero, zero_add] using h'

@[simp] lemma blockCLM_zero : blockCLM (0 : H →L[ℂ] H) 0 0 0 = 0 := by
  apply lp_clm_ext <;> intro x <;>
    simp only [blockCLM_apply_fst, blockCLM_apply_snd, zero_apply, add_zero,
      WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero]

@[simp] lemma blockCLM_one : blockCLM (1 : H →L[ℂ] H) 0 0 1 = 1 := by
  apply lp_clm_ext <;> intro x <;>
    simp only [blockCLM_apply_fst, blockCLM_apply_snd, zero_apply, add_zero, zero_add] <;> rfl

lemma blockCLM_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : H →L[ℂ] H) :
    blockCLM A₁ B₁ C₁ D₁ + blockCLM A₂ B₂ C₂ D₂ =
      blockCLM (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  apply lp_clm_ext <;> intro x <;>
    simp only [add_apply, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add,
      blockCLM_apply_fst, blockCLM_apply_snd] <;> abel

lemma blockCLM_sub (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : H →L[ℂ] H) :
    blockCLM A₁ B₁ C₁ D₁ - blockCLM A₂ B₂ C₂ D₂ =
      blockCLM (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  apply lp_clm_ext <;> intro x <;>
    simp only [sub_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      blockCLM_apply_fst, blockCLM_apply_snd] <;> abel

lemma blockCLM_neg (A B C D : H →L[ℂ] H) :
    -blockCLM A B C D = blockCLM (-A) (-B) (-C) (-D) := by
  apply lp_clm_ext <;> intro x <;>
    simp only [neg_apply, WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg,
      blockCLM_apply_fst, blockCLM_apply_snd] <;> abel

lemma blockCLM_smul (c : ℂ) (A B C D : H →L[ℂ] H) :
    c • blockCLM A B C D = blockCLM (c • A) (c • B) (c • C) (c • D) := by
  apply lp_clm_ext <;> intro x <;>
    simp only [smul_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
      blockCLM_apply_fst, blockCLM_apply_snd, smul_add]

lemma blockCLM_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : H →L[ℂ] H) :
    blockCLM A₁ B₁ C₁ D₁ * blockCLM A₂ B₂ C₂ D₂ =
      blockCLM (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  apply lp_clm_ext <;> intro x <;>
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      blockCLM_apply_fst, blockCLM_apply_snd, add_apply, map_add] <;>
    abel

lemma blockCLM_star [CompleteSpace H] (A B C D : H →L[ℂ] H) :
    star (blockCLM A B C D) = blockCLM (star A) (star C) (star B) (star D) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪(blockCLM (star A) (star C) (star B) (star D) x).ofLp.1, y.ofLp.1⟫_ℂ +
      ⟪(blockCLM (star A) (star C) (star B) (star D) x).ofLp.2, y.ofLp.2⟫_ℂ =
    ⟪x.ofLp.1, (blockCLM A B C D y).ofLp.1⟫_ℂ + ⟪x.ofLp.2, (blockCLM A B C D y).ofLp.2⟫_ℂ
  simp only [blockCLM_apply_fst, blockCLM_apply_snd, ContinuousLinearMap.star_eq_adjoint,
    inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left]
  abel

lemma blockCLM_diag_nonneg [CompleteSpace H] {A D : H →L[ℂ] H} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    0 ≤ blockCLM A 0 0 D := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  have hApos := (ContinuousLinearMap.isPositive_def').mp (ContinuousLinearMap.nonneg_iff_isPositive.mp hA)
  have hDpos := (ContinuousLinearMap.isPositive_def').mp (ContinuousLinearMap.nonneg_iff_isPositive.mp hD)
  refine ⟨?_, fun x => ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint,
      blockCLM_star, star_zero]
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint] at hApos hDpos
    rw [hApos.1, hDpos.1]
  · change 0 ≤ RCLike.re (⟪(blockCLM A 0 0 D x).ofLp.1, x.ofLp.1⟫_ℂ +
      ⟪(blockCLM A 0 0 D x).ofLp.2, x.ofLp.2⟫_ℂ)
    rw [blockCLM_apply_fst, blockCLM_apply_snd, zero_apply, zero_apply,
      add_zero, zero_add, _root_.map_add]
    exact add_nonneg (hApos.2 x.ofLp.1) (hDpos.2 x.ofLp.2)

/-- Explicit non-commutativity witness for `2 × 2` block operators on `WithLp 2 (H × H)`. -/
theorem blockCLM_noncomm_witness [Nontrivial H] :
    (blockCLM (0 : H →L[ℂ] H) 1 0 0) * (blockCLM 0 0 1 0) ≠
      (blockCLM 0 0 1 0) * (blockCLM (0 : H →L[ℂ] H) 1 0 0) := by
  rw [blockCLM_mul, blockCLM_mul]
  intro h
  obtain ⟨h11, _, _, _⟩ := blockCLM_inj h
  simp only [mul_zero, mul_one, add_zero, zero_add] at h11
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  exact hv (by simpa using congrArg (fun f : H →L[ℂ] H => f v) h11)

end BlockCLM

section HalmosDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Defect operator `D_T := (1 - T^* T)^{1/2}` defined via Mathlib's `CFC.sqrt`. -/
def defectOp (T : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (1 - star T * T)

lemma one_sub_star_mul_self_nonneg {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - star T * T := by
  refine sub_nonneg.mpr ?_
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg (star T * T) (star_mul_self_nonneg T),
    CStarRing.norm_star_mul_self]
  exact (mul_le_mul_of_nonneg_left hT (norm_nonneg T)).trans (by simpa using hT)

lemma one_sub_mul_star_self_nonneg {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - T * star T := by
  simpa using one_sub_star_mul_self_nonneg (T := star T) (by simpa using hT)

lemma defectOp_nonneg (T : H →L[ℂ] H) : 0 ≤ defectOp T := CFC.sqrt_nonneg _
lemma defectOp_selfAdjoint (T : H →L[ℂ] H) : IsSelfAdjoint (defectOp T) := (defectOp_nonneg T).isSelfAdjoint

lemma defectOp_sq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defectOp T * defectOp T = 1 - star T * T :=
  CFC.sqrt_mul_sqrt_self _ (one_sub_star_mul_self_nonneg hT)

lemma defectOp_star_sq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defectOp (star T) * defectOp (star T) = 1 - T * star T := by
  simpa using defectOp_sq (T := star T) (by simpa using hT)

theorem defectOp_eq_cfc_real_sqrt {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defectOp T = cfcₙ Real.sqrt (1 - star T * T) :=
  CFC.sqrt_eq_real_sqrt _ (one_sub_star_mul_self_nonneg hT)

/-- Julia operator `J_T = [[D_{T*}, T], [-T*, D_T]]` on `WithLp 2 (H × H)`. -/
def juliaOp (T : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  blockCLM (defectOp (star T)) T (-star T) (defectOp T)

/-- Unitary coordinate flip `[[0, 1], [1, 0]]` on `WithLp 2 (H × H)`. -/
def flipOp : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockCLM 0 1 1 0

/-- Halmos `2 × 2` unitary dilation `U_T = [[T, D_{T*}], [D_T, -T*]]`. -/
def halmosDilation (T : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  blockCLM T (defectOp (star T)) (defectOp T) (-star T)

private lemma diagDefect_commute_skew {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    Commute (blockCLM (defectOp (star T)) 0 0 (defectOp T)) (blockCLM 0 T (-star T) 0) := by
  let D := blockCLM (defectOp (star T)) 0 0 (defectOp T)
  let C := blockCLM 0 T (-star T) 0
  have hD : 0 ≤ D := blockCLM_diag_nonneg (defectOp_nonneg (star T)) (defectOp_nonneg T)
  have hD2 : D * D = blockCLM (1 - T * star T) 0 0 (1 - star T * T) := by
    simp only [D, blockCLM_mul, mul_zero, add_zero, zero_add, zero_mul]
    rw [defectOp_star_sq hT, defectOp_sq hT]
  have hD2C : Commute (D * D) C := by
    change D * D * C = C * (D * D)
    rw [hD2]
    simp only [C, blockCLM_mul, mul_zero, zero_mul, add_zero, zero_add]
    congr 1 <;> noncomm_ring
  have hsqrt : Commute (CFC.sqrt (D * D)) C := Commute.cfcₙ_nnreal hD2C NNReal.sqrt
  rwa [CFC.sqrt_mul_self D hD] at hsqrt

/-- Robinson's intertwining law: `D_{T*} * T = T * D_T` for contractions `‖T‖ ≤ 1`. -/
theorem defectOp_intertwine {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defectOp (star T) * T = T * defectOp T := by
  have hcomm : blockCLM (defectOp (star T)) 0 0 (defectOp T) * blockCLM 0 T (-star T) 0 =
      blockCLM 0 T (-star T) 0 * blockCLM (defectOp (star T)) 0 0 (defectOp T) :=
    diagDefect_commute_skew hT
  rw [blockCLM_mul, blockCLM_mul] at hcomm
  obtain ⟨_, h12, _, _⟩ := blockCLM_inj hcomm
  simpa using h12

/-- Unitarity of the Julia operator `juliaOp T` for any contraction `‖T‖ ≤ 1`. -/
theorem juliaOp_unitary {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    star (juliaOp T) * juliaOp T = 1 ∧ juliaOp T * star (juliaOp T) = 1 := by
  let D := blockCLM (defectOp (star T)) 0 0 (defectOp T)
  let C := blockCLM 0 T (-star T) 0
  have hJ : juliaOp T = D + C := by simp [D, C, juliaOp, blockCLM_add]
  have hDstar : star D = D := by simp [D, blockCLM_star, (defectOp_selfAdjoint _).star_eq]
  have hCstar : star C = -C := by simp [C, blockCLM_star, blockCLM_neg]
  have hJstar : star (juliaOp T) = D - C := by
    rw [hJ, star_add D C, hDstar, hCstar, sub_eq_add_neg]
  have hcomm : D * C = C * D := diagDefect_commute_skew hT
  have hD2mC2 : D * D - C * C = 1 := by
    simp only [D, C, blockCLM_mul, mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, blockCLM_sub]
    rw [defectOp_star_sq hT, defectOp_sq hT, ← blockCLM_one]
    congr 1 <;> noncomm_ring
  constructor
  · rw [hJstar, hJ, sub_mul, mul_add, mul_add, hcomm]
    calc (D * D + C * D) - (C * D + C * C) = D * D - C * C := by abel
      _ = 1 := hD2mC2
  · rw [hJstar, hJ, mul_sub, add_mul, add_mul, hcomm]
    calc (D * D + C * D) - (C * D + C * C) = D * D - C * C := by abel
      _ = 1 := hD2mC2

lemma flipOp_unitary :
    star (flipOp (H := H)) * flipOp = 1 ∧ flipOp * star (flipOp (H := H)) = 1 := by
  simp [flipOp, blockCLM_star, blockCLM_mul, blockCLM_one]

theorem halmosDilation_eq_juliaOp_mul_flip (T : H →L[ℂ] H) :
    halmosDilation T = juliaOp T * flipOp := by
  simp [halmosDilation, juliaOp, flipOp, blockCLM_mul]

/-- Unitarity of the Halmos `2 × 2` dilation `halmosDilation T` for `‖T‖ ≤ 1`. -/
theorem halmosDilation_unitary {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    star (halmosDilation T) * halmosDilation T = 1 ∧
      halmosDilation T * star (halmosDilation T) = 1 := by
  obtain ⟨hJ1, hJ2⟩ := juliaOp_unitary hT
  obtain ⟨hF1, hF2⟩ := flipOp_unitary (H := H)
  rw [halmosDilation_eq_juliaOp_mul_flip, star_mul]
  constructor
  · calc star (flipOp (H := H)) * star (juliaOp T) * (juliaOp T * flipOp)
        = star (flipOp (H := H)) * (star (juliaOp T) * juliaOp T) * flipOp := by noncomm_ring
      _ = star (flipOp (H := H)) * flipOp := by rw [hJ1, mul_one]
      _ = 1 := hF1
  · calc juliaOp T * flipOp * (star (flipOp (H := H)) * star (juliaOp T))
        = juliaOp T * (flipOp * star (flipOp (H := H))) * star (juliaOp T) := by noncomm_ring
      _ = juliaOp T * star (juliaOp T) := by rw [hF2, mul_one]
      _ = 1 := hJ2

theorem halmosDilation_mem_unitary {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    halmosDilation T ∈ unitary (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :=
  halmosDilation_unitary hT

theorem halmosDilation_compress (T : H →L[ℂ] H) (x : H) :
    (halmosDilation T (WithLp.toLp 2 (x, (0 : H)))).ofLp.1 = T x := by
  simp [halmosDilation, blockCLM_toLp]

end HalmosDilation

section KreinSchurAndQRPR

/-- Complex fundamental symmetry `J : K →L[ℂ] K`: `J^2 = 1` and `J^* = J`. -/
def IsFundamentalSymmetry {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (J : K →L[ℂ] K) : Prop :=
  J * J = 1 ∧ star J = J

/-- Indefinite Krein pairing `[x, y]_J := ⟪J x, y⟫_ℂ`. -/
def kreinInner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : K →L[ℂ] K) (x y : K) : ℂ := ⟪J x, y⟫_ℂ

/-- Krein adjoint `A^{[♯]} := J A^* J`. -/
def kreinAdjoint {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J A : K →L[ℂ] K) : K →L[ℂ] K := J * star A * J

/-- `J`-self-adjointness predicate `A^{[♯]} = A`. -/
def IsJSelfAdjoint {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (J A : K →L[ℂ] K) : Prop := kreinAdjoint J A = A

lemma kreinInner_kreinAdjoint {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {J : K →L[ℂ] K} (hJ : IsFundamentalSymmetry J)
    (A : K →L[ℂ] K) (x y : K) :
    kreinInner J (A x) y = kreinInner J x (kreinAdjoint J A y) := by
  simp only [kreinInner, kreinAdjoint]
  have hJadj : ContinuousLinearMap.adjoint J = J := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hJ.2
  have hJ2 : ∀ z : K, J (J z) = z := fun z => congrArg (fun f : K →L[ℂ] K => f z) hJ.1
  calc ⟪J (A x), y⟫_ℂ = ⟪A x, J y⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hJadj]
    _ = ⟪x, (star A) (J y)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪J (J x), (star A) (J y)⟫_ℂ := by rw [hJ2 x]
    _ = ⟪J x, (J * star A * J) y⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hJadj]; rfl

lemma kreinAdjoint_involutive {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {J : K →L[ℂ] K} (hJ : IsFundamentalSymmetry J) (A : K →L[ℂ] K) :
    kreinAdjoint J (kreinAdjoint J A) = A := by
  simp only [kreinAdjoint, star_mul, hJ.2, star_star, mul_assoc]
  rw [hJ.1, mul_one, ← mul_assoc, hJ.1, one_mul]

lemma kreinAdjoint_mul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {J : K →L[ℂ] K} (hJ : IsFundamentalSymmetry J) (A B : K →L[ℂ] K) :
    kreinAdjoint J (A * B) = kreinAdjoint J B * kreinAdjoint J A := by
  simp only [kreinAdjoint, star_mul]
  calc J * (star B * star A) * J = J * star B * (J * J) * star A * J := by rw [hJ.1, mul_one]; noncomm_ring
    _ = (J * star B * J) * (J * star A * J) := by noncomm_ring

theorem isJSelfAdjoint_iff_mul_isSelfAdjoint {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J : K →L[ℂ] K} (hJ : IsFundamentalSymmetry J) (A : K →L[ℂ] K) :
    IsJSelfAdjoint J A ↔ IsSelfAdjoint (J * A) := by
  dsimp [IsJSelfAdjoint, kreinAdjoint, IsSelfAdjoint]
  rw [star_mul, hJ.2]
  constructor
  · intro h
    calc star A * J = (J * J) * star A * J := by rw [hJ.1, one_mul]
      _ = J * (J * star A * J) := by noncomm_ring
      _ = J * A := by rw [h]
  · intro h
    calc J * star A * J = J * (star A * J) := by noncomm_ring
      _ = (J * J) * A := by rw [h, mul_assoc]
      _ = A := by rw [hJ.1, one_mul]

/-- Signature fundamental symmetry `diag(1, -1)` on `WithLp 2 (H × H)`. -/
def kreinSignJ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockCLM 1 0 0 (-1)

lemma kreinSignJ_isFundamentalSymmetry {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsFundamentalSymmetry (kreinSignJ (H := H)) :=
  ⟨by simp [kreinSignJ, blockCLM_mul, blockCLM_one],
   by simp [kreinSignJ, blockCLM_star]⟩

theorem isJSelfAdjoint_kreinSignJ_block_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B C D : H →L[ℂ] H) :
    IsJSelfAdjoint kreinSignJ (blockCLM A B C D) ↔
      star A = A ∧ star D = D ∧ C = -star B := by
  simp only [IsJSelfAdjoint, kreinAdjoint, kreinSignJ, blockCLM_star, blockCLM_mul,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one, neg_mul, mul_neg, neg_neg]
  constructor
  · intro h; obtain ⟨hA, _, hC, hD⟩ := blockCLM_inj h; exact ⟨hA, hD, hC.symm⟩
  · rintro ⟨hA, hD, rfl⟩; simp [hA, hD]

/-- Ordered `2 × 2` Schur factorization on `WithLp 2 (H × H)` for an invertible `(1,1)`-corner. -/
theorem blockCLM_ordered_schur_factorization {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C D A_inv : H →L[ℂ] H) (hL : A_inv * A = 1) (hR : A * A_inv = 1) :
    blockCLM A B C D =
      blockCLM 1 0 (C * A_inv) 1 *
        blockCLM A 0 0 (D - C * A_inv * B) *
        blockCLM 1 (A_inv * B) 0 1 := by
  simp only [blockCLM_mul, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
  congr 1
  · rw [← mul_assoc A A_inv B, hR, one_mul]
  · rw [mul_assoc C A_inv A, hL, mul_one]
  · calc D = C * (A_inv * A) * (A_inv * B) + (D - C * A_inv * B) := by
          rw [hL, mul_one]; noncomm_ring
      _ = C * A_inv * (A * (A_inv * B)) + (D - C * A_inv * B) := by noncomm_ring

/-- For a `kreinSignJ`-self-adjoint block operator, the Schur complement
`D - C * A_inv * B = D + star B * A_inv * B` is Hilbert self-adjoint. -/
theorem krein_block_schur_complement_selfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B C D A_inv : H →L[ℂ] H}
    (hJ : IsJSelfAdjoint kreinSignJ (blockCLM A B C D))
    (hL : A_inv * A = 1) (hR : A * A_inv = 1) :
    IsSelfAdjoint (D - C * A_inv * B) := by
  obtain ⟨hA, hD, hC⟩ := (isJSelfAdjoint_kreinSignJ_block_iff A B C D).mp hJ
  have hAinv_star : star A_inv = A_inv := by
    have h3 : star A * star A_inv = 1 := by rw [← star_mul, hL, star_one]
    calc star A_inv = star A_inv * (A * A_inv) := by rw [hR, mul_one]
      _ = (star A_inv * star A) * A_inv := by rw [hA, mul_assoc]
      _ = A_inv := by rw [← star_mul, hR, star_one, one_mul]
  rw [IsSelfAdjoint, hC, star_sub, star_mul, star_mul, hD, star_neg, star_star, hAinv_star]
  noncomm_ring

/-- Real-Krein bridge to `InfoGeometry.Krein.KreinSpace`: `jCLM` is a fundamental symmetry
and `KreinSpace.kreinAdjoint` matches `jCLM * star A * jCLM`. -/
theorem realKrein_jCLM_laws {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [InfoGeometry.Krein.KreinSpace E] (A : E →L[ℝ] E) :
    (InfoGeometry.Krein.KreinSpace.jCLM (H := E)) * InfoGeometry.Krein.KreinSpace.jCLM = 1 ∧
      ContinuousLinearMap.adjoint (InfoGeometry.Krein.KreinSpace.jCLM (H := E)) =
        InfoGeometry.Krein.KreinSpace.jCLM ∧
      InfoGeometry.Krein.KreinSpace.kreinAdjoint A =
        InfoGeometry.Krein.KreinSpace.jCLM *
          ContinuousLinearMap.adjoint A *
          InfoGeometry.Krein.KreinSpace.jCLM :=
  ⟨InfoGeometry.Krein.KreinSpace.jCLM_comp_self, InfoGeometry.Krein.KreinSpace.adjoint_jCLM, rfl⟩

/-- Generalizes `FeshbachBoundaryCounterexamples.one_sided_idempotence_defect` to `K →L[ℂ] K`. -/
theorem one_sided_idempotence_defect_clm {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (P R : K →L[ℂ] K) (hP : P * P = P) (hleft : (1 - P) * R = R) :
    (P + R) * (P + R) - (P + R) = R * P - R + R * R :=
  InfoGeometry.Canonical.FeshbachBoundaryCounterexamples.one_sided_idempotence_defect P R hP hleft

/-- Two-sided Feshbach corner support `(1 - P) * R = R` and `R * P = R` yields `R^2 = 0`
and exact idempotence `(P + R)^2 = P + R` on any Hilbert/Krein space. -/
theorem twoSided_corner_idempotent_clm {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (P R : K →L[ℂ] K) (hP : P * P = P) (hleft : (1 - P) * R = R) (hright : R * P = R) :
    R * R = 0 ∧ (P + R) * (P + R) = P + R := by
  have hRP : R * (1 - P) = 0 := by calc R * (1 - P) = R - R * P := by noncomm_ring
    _ = 0 := by rw [hright, sub_self]
  have hRR : R * R = 0 := by calc R * R = R * ((1 - P) * R) := by rw [hleft]
    _ = (R * (1 - P)) * R := by noncomm_ring
    _ = 0 := by rw [hRP, zero_mul]
  refine ⟨hRR, ?_⟩
  have hdef := one_sided_idempotence_defect_clm P R hP hleft
  rw [hright, hRR, sub_self, zero_add] at hdef
  exact sub_eq_zero.mp hdef

/-- Complex Krein stability of effective Hamiltonians `P H P + P H R H P`
when `P, R, H_op` are `J`-self-adjoint. -/
theorem krein_twoSided_effectiveHamiltonian_selfAdjoint {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {J P R H_op : K →L[ℂ] K} (hJ : IsFundamentalSymmetry J)
    (hP : IsJSelfAdjoint J P) (hR : IsJSelfAdjoint J R) (hH : IsJSelfAdjoint J H_op) :
    IsJSelfAdjoint J (P * H_op * P + P * H_op * R * H_op * P) := by
  simp only [IsJSelfAdjoint, kreinAdjoint, star_add, star_mul] at hP hR hH ⊢
  have hJ2 : J * J = 1 := hJ.1
  calc J * (star P * star H_op * star P + star P * star H_op * star R * star H_op * star P) * J
      = (J * star P * J) * (J * star H_op * J) * (J * star P * J) +
          (J * star P * J) * (J * star H_op * J) * (J * star R * J) *
            (J * star H_op * J) * (J * star P * J) := by
        simp only [mul_add, add_mul, ← mul_assoc]
        congr 1
        · iterate 2 (rw [mul_assoc _ J J, hJ2, mul_one])
        · iterate 4 (rw [mul_assoc _ J J, hJ2, mul_one])
    _ = P * H_op * P + P * H_op * R * H_op * P := by rw [hP, hR, hH]

/-- Infinite-dimensional Hilbert Gram splitting generalizing
`FeshbachBoundaryCounterexamples.hermitian_gram_re_ge_model_norm_sq`. -/
theorem hilbert_gram_orthogonal_split {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (P R : K →L[ℂ] K) (hPstar : star P = P) (hleft : (1 - P) * R = R) (x : K) :
    star (P + R) * (P + R) = star P * P + star R * R ∧
      ‖(P + R) x‖ ^ 2 = ‖P x‖ ^ 2 + ‖R x‖ ^ 2 ∧
      ‖P x‖ ^ 2 ≤ ‖(P + R) x‖ ^ 2 := by
  have hPR : P * R = 0 := by calc P * R = R - (1 - P) * R := by noncomm_ring
    _ = 0 := by rw [hleft, sub_self]
  have hRPstar : star R * P = 0 := by simpa [star_mul, hPstar] using congrArg star hPR
  have hgram : star (P + R) * (P + R) = star P * P + star R * R := by
    rw [star_add]
    calc (star P + star R) * (P + R) = star P * P + star P * R + star R * P + star R * R := by
          noncomm_ring
      _ = star P * P + star R * R := by rw [hPstar, hPR, hRPstar]; abel
  have hnorm : ‖(P + R) x‖ ^ 2 = ‖P x‖ ^ 2 + ‖R x‖ ^ 2 := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right P x,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right R x,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint]
    change RCLike.re ⟪x, (star (P + R) * (P + R)) x⟫_ℂ =
      RCLike.re ⟪x, (star P * P) x⟫_ℂ + RCLike.re ⟪x, (star R * R) x⟫_ℂ
    rw [hgram, add_apply, inner_add_right, _root_.map_add]
  exact ⟨hgram, hnorm, by nlinarith [sq_nonneg ‖R x‖]⟩

end KreinSchurAndQRPR

end InfoGeometry.OperatorAlgebra.KreinSchurAndHalmosDilation
