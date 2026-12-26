/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.ModularSynthesisSoldering
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent
import InfoGeometry.Canonical.SynthesisBerezinianWeilBridge
import InfoGeometry.LinearAlgebra.PositiveRadicalQuotient
import InfoGeometry.Physics.ChiralBernoulliToddSuperconnectionBridge
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.SynthesisBerezinianWeilBridge

open InfoGeometry.Canonical
open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinPinProjectiveLift
open InfoGeometry.Canonical.KleinPinSpectralEquivariance
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.LinearAlgebra.PositiveRadicalQuotient
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
open InfoGeometry.Physics.DrazinCyclicModule
open InfoGeometry.Physics.KleinPinPolarizedWeilDescent
open InfoGeometry.Physics.ModularSynthesisSoldering
open InfoGeometry.Physics.OperatorWeightedWeilPositivity
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.SpectralJetScheme
open InfoGeometry.Physics.SynthesisUniversalQuotient
open CategoryTheory groupCohomology Matrix Polynomial
open scoped BigOperators InnerProductSpace

/-! ## 1. Quotient-Scheme Reflection Positivity & Transversality Re-export -/

export InfoGeometry.Canonical
  (weil_positivity_iff_scheme_trivial_involution
    scheme_trivial_involution_implies_eq_id_of_transverse)

/-! ## 2. Conditional Positivity & Local Positive-Metric Obstruction -/

section ConditionalPositivity

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]

/-- Zero-sum test subspace `{v : I → ℝ | ∑ i, v i = 0}` for conditional Weil positivity. -/
def zeroSumSubspace (I : Type*) [Fintype I] : Submodule ℝ (I → ℝ) where
  carrier := {v | ∑ i : I, v i = 0}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    change ∑ i : I, (v i + w i) = 0
    rw [Finset.sum_add_distrib, hv, hw, add_zero]
  smul_mem' c {v} hv := by
    change ∑ i : I, c * v i = 0
    rw [← Finset.mul_sum, hv, mul_zero]

theorem zeroSumSubspace_twist_invariant (σ : I → I) (hσ : Function.Involutive σ)
    {v : I → ℝ} (hv : v ∈ zeroSumSubspace I) :
    twist σ v ∈ zeroSumSubspace I := by
  change ∑ i : I, v (σ i) = 0
  let e : I ≃ I := ⟨σ, σ, hσ, hσ⟩
  change ∑ i : I, v (e i) = 0
  rw [Equiv.sum_comp e v]
  exact hv

/-- Conditional strict BKM positivity on any subspace `C` transverse to `ker S`
(`C ⊓ ker S = ⊥`), even when `S` has a non-trivial global kernel. -/
theorem conditional_bkm_positivity (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (C : Submodule ℝ (I → ℝ))
    (hdisj : Disjoint C (LinearMap.ker (synthesisLinear F)))
    {v : I → ℝ} (hvC : v ∈ C) (hv0 : v ≠ 0) :
    0 < bkmPullbackMetric p F v v := by
  have hS : synthesis F v ≠ 0 := by
    intro hz
    have hvker : v ∈ LinearMap.ker (synthesisLinear F) := hz
    exact hv0 (Submodule.disjoint_def.mp hdisj v hvC hvker)
  exact kubo_pair_positive p hp (synthesis F v) hS

/-- Conditional twisted Weil positivity on any `twist σ`-invariant subspace `C`:
`W_σ(v) ≥ 0` for all `v ∈ C` iff `S(v - σ*v) = 0` for all `v ∈ C`. -/
theorem conditional_twisted_weil_on_subspace (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (σ : I → I) (hσ : Function.Involutive σ)
    (C : Submodule ℝ (I → ℝ))
    (hinv : ∀ v ∈ C, twist σ v ∈ C) :
    (∀ v ∈ C, 0 ≤ operatorWeil p F σ v) ↔
      ∀ v ∈ C, synthesis F (v - twist σ v) = 0 := by
  constructor
  · intro hpos v hv
    let a : I → ℝ := v - twist σ v
    have haC : a ∈ C := C.sub_mem hv (hinv v hv)
    have ha_twist : twist σ a = -a := by
      funext i
      simp only [a, twist, Pi.sub_apply, Pi.neg_apply, hσ i]
      abel
    have hnonneg : 0 ≤ operatorWeil p F σ a := hpos a haC
    unfold operatorWeil gramForm at hnonneg
    rw [ha_twist, synthesis_neg, pair_neg_right] at hnonneg
    by_contra hne
    have hlt := kubo_pair_positive p hp (synthesis F a) hne
    linarith
  · intro hkill v hv
    have hsub : synthesis F v - synthesis F (twist σ v) = 0 := by
      rw [← synthesis_sub]
      exact hkill v hv
    have heq : synthesis F (twist σ v) = synthesis F v := (sub_eq_zero.mp hsub).symm
    unfold operatorWeil gramForm
    rw [heq]
    exact pair_nonneg p hp (synthesis F v)

/-- Conditional twisted Weil positivity specialized to the zero-sum subspace. -/
theorem conditional_twisted_weil_zeroSum (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (σ : I → I) (hσ : Function.Involutive σ) :
    (∀ v ∈ zeroSumSubspace I, 0 ≤ operatorWeil p F σ v) ↔
      ∀ v ∈ zeroSumSubspace I, synthesis F (v - twist σ v) = 0 :=
  conditional_twisted_weil_on_subspace p hp F σ hσ (zeroSumSubspace I)
    fun _ hv => zeroSumSubspace_twist_invariant σ hσ hv

end ConditionalPositivity

section LocalPositiveMetricObstruction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real symmetric positive-definite metric predicate `H > 0`. -/
def IsPosDefMetric (H : Matrix ι ι ℝ) : Prop :=
  Hᵀ = H ∧ ∀ x : ι → ℝ, x ≠ 0 → 0 < dotProduct x (H.mulVec x)

omit [DecidableEq ι] in
theorem ker_sq_eq_ker_of_posMetric (H D : Matrix ι ι ℝ)
    (hH : IsPosDefMetric H) (hsa : Dᵀ * H = H * D) (x : ι → ℝ)
    (hx : (D * D).mulVec x = 0) : D.mulVec x = 0 := by
  have hzero : dotProduct (D.mulVec x) (H.mulVec (D.mulVec x)) = 0 := by
    calc
      dotProduct (D.mulVec x) (H.mulVec (D.mulVec x))
        = dotProduct x (Dᵀ.mulVec (H.mulVec (D.mulVec x))) := by
          rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose]
      _ = dotProduct x ((Dᵀ * H).mulVec (D.mulVec x)) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct x ((H * D).mulVec (D.mulVec x)) := by rw [hsa]
      _ = dotProduct x (H.mulVec ((D * D).mulVec x)) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hx, Matrix.mulVec_zero, dotProduct_zero]
  by_contra hne
  have hpos := hH.2 (D.mulVec x) hne
  exact (ne_of_gt hpos) hzero

theorem ker_pow_eq_ker_of_posMetric (H D : Matrix ι ι ℝ)
    (hH : IsPosDefMetric H) (hsa : Dᵀ * H = H * D) :
    ∀ k : ℕ, 1 ≤ k → ∀ x : ι → ℝ, (D ^ k).mulVec x = 0 → D.mulVec x = 0
  | 0, hk, _, _ => absurd hk (by decide)
  | 1, _, x, hx => by simpa using hx
  | k + 2, _, x, hx => by
    have hstep : (D * D).mulVec ((D ^ k).mulVec x) = 0 := by
      rw [Matrix.mulVec_mulVec, ← pow_two, ← pow_add, show 2 + k = k + 2 by omega]
      exact hx
    have h1 : D.mulVec ((D ^ k).mulVec x) = 0 :=
      ker_sq_eq_ker_of_posMetric H D hH hsa _ hstep
    rw [Matrix.mulVec_mulVec, ← pow_succ'] at h1
    exact ker_pow_eq_ker_of_posMetric H D hH hsa (k + 1) (by omega) x h1

/-- Local positive-metric obstruction on a tracked `ChiralHodgeDrazinTriple`:
any positive-definite metric `H` making `T.D` self-adjoint forces `T.N = 0`. -/
theorem radical_nilpotent_zero_of_posMetric
    (T : InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (H : Matrix ι ι ℝ) (hH : IsPosDefMetric H) (hsa : T.Dᵀ * H = H * T.D) :
    T.N = 0 := by
  have hpow : T.D ^ (T.D_D.index + 1) * T.Q = 0 := by
    rw [pow_succ', mul_assoc]
    have hQ : T.D ^ T.D_D.index * T.Q = 0 := T.D_D.power_radical_zero
    rw [hQ, mul_zero]
  ext i j
  have hcol : (T.D ^ (T.D_D.index + 1)).mulVec (fun r => T.Q r j) = 0 := by
    funext r
    have hval := congrFun (congrFun hpow r) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hval
  have hDcol : T.D.mulVec (fun r => T.Q r j) = 0 :=
    ker_pow_eq_ker_of_posMetric H T.D hH hsa (T.D_D.index + 1) (by omega) _ hcol
  have hi := congrFun hDcol i
  simpa [InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple.N,
    Matrix.mulVec, dotProduct, Matrix.mul_apply] using hi

/-- A nonzero Drazin radical nilpotent `T.N ≠ 0` forbids any positive-definite
metric making `T.D` self-adjoint. -/
theorem no_posMetric_of_radical_ne_zero
    (T : InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (hN : T.N ≠ 0) :
    ¬ ∃ H : Matrix ι ι ℝ, IsPosDefMetric H ∧ T.Dᵀ * H = H * T.D := by
  rintro ⟨H, hH, hsa⟩
  exact hN (radical_nilpotent_zero_of_posMetric T H hH hsa)

/-- Concrete 5×5 Jordan–Dirac witness admits no positive-definite self-adjoint metric. -/
theorem example5_no_posMetric :
    ¬ ∃ H : Matrix (Fin 5) (Fin 5) ℝ,
      IsPosDefMetric H ∧
      ChiralHodgeDrazinBerezinianJetExample.triple.Dᵀ * H =
        H * ChiralHodgeDrazinBerezinianJetExample.triple.D := by
  apply no_posMetric_of_radical_ne_zero
  intro hN
  have h01 := congrFun (congrFun hN 0) 1
  rw [ChiralHodgeDrazinBerezinianJetExample.triple_N] at h01
  norm_num [ChiralHodgeDrazinBerezinianJetExample.N] at h01

end LocalPositiveMetricObstruction

/-! ## 3. Graded Determinant / Berezinian Geometry & Chiral Parity Selection -/

section GradedBerezinian

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Superdeterminant / graded Berezinian `Ber(A, B; C, D) = det(A - B D⁻¹ C) / det D`
computed via a certified right inverse `Dinv` of the odd block `D`. -/
def gradedBerezinian (A : Matrix α α ℝ) (D : Matrix β β ℝ)
    (B : Matrix α β ℝ) (C : Matrix β α ℝ) (Dinv : Matrix β β ℝ) : ℝ :=
  (A - B * Dinv * C).det / D.det

theorem gradedBerezinian_blockDiag (A : Matrix α α ℝ) (D : Matrix β β ℝ)
    (B : Matrix α β ℝ) (C : Matrix β α ℝ) (Dinv : Matrix β β ℝ)
    (hdiag : B = 0 ∨ C = 0) :
    gradedBerezinian A D B C Dinv = A.det / D.det := by
  unfold gradedBerezinian
  rcases hdiag with rfl | rfl
  · simp
  · simp

/-- Exact Schur-complement factorization linking `gradedBerezinian` to `Matrix.fromBlocks`
determinant under explicit invertibility hypotheses `D * Dinv = 1` and `D.det ≠ 0`. -/
theorem gradedBerezinian_schur_eq_fromBlocks_div
    (A : Matrix α α ℝ) (D : Matrix β β ℝ)
    (B : Matrix α β ℝ) (C : Matrix β α ℝ) (Dinv : Matrix β β ℝ)
    (hDinv : D * Dinv = 1) (hD : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det / (D.det ^ 2) =
      gradedBerezinian A D B C Dinv := by
  let _ : Invertible D := _root_.invertibleOfRightInverse D Dinv hDinv
  have hinv_eq : ⅟D = Dinv := by
    rw [Matrix.invOf_eq_nonsing_inv]
    exact Matrix.inv_eq_right_inv hDinv
  rw [Matrix.det_fromBlocks₂₂, hinv_eq]
  unfold gradedBerezinian
  field_simp [hD]

end GradedBerezinian

section ChiralParityBerezinian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem Γ_mul_N_pow
    (T : InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (n : ℕ) :
    T.Γ * T.N ^ n = (-1 : ℝ) ^ n • (T.N ^ n * T.Γ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      T.Γ * T.N ^ (n + 1) = (T.Γ * T.N ^ n) * T.N := by rw [pow_succ, mul_assoc]
      _ = (-1 : ℝ) ^ n • ((T.N ^ n * T.Γ) * T.N) := by rw [ih, Matrix.smul_mul]
      _ = (-1 : ℝ) ^ n • (T.N ^ n * (T.Γ * T.N)) := by rw [mul_assoc]
      _ = (-1 : ℝ) ^ n • (T.N ^ n * -(T.N * T.Γ)) := by rw [radical_odd T]
      _ = (-1 : ℝ) ^ (n + 1) • (T.N ^ (n + 1) * T.Γ) := by
        rw [Matrix.mul_neg, smul_neg, pow_succ (-1 : ℝ), mul_neg, mul_one,
          neg_smul, pow_succ T.N n, mul_assoc]

/-- Chiral parity law for curvature-jet features `Γ X_j Γ = (-1)^j X_j`. -/
theorem feature_conjugation_parity
    (T : InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (hA : Commute T.Γ A) (hB : Commute T.Γ B) (j : ℕ) :
    T.Γ * chiralFeature T A B j * T.Γ = (-1 : ℝ) ^ j • chiralFeature T A B j := by
  have hΩ := curvature_even T A B hA hB
  have hQ := T.Γ_comm_Q
  unfold chiralFeature
  have hc : T.N ^ j * T.Γ = (-1 : ℝ) ^ j • (T.Γ * T.N ^ j) := by
    rw [Γ_mul_N_pow T j, smul_smul, ← mul_pow]
    norm_num
  calc
    T.Γ * (T.Γ * T.peirceCurvature A B * T.N ^ j * T.Q) * T.Γ
      = (T.Γ * T.Γ) * T.peirceCurvature A B * T.N ^ j * T.Q * T.Γ := by
        noncomm_ring
    _ = T.peirceCurvature A B * T.N ^ j * T.Q * T.Γ := by
        rw [T.Γ_sq, one_mul]
    _ = T.peirceCurvature A B * T.N ^ j * (T.Γ * T.Q) := by
        rw [hQ.eq]
        noncomm_ring
    _ = T.peirceCurvature A B * (T.N ^ j * T.Γ) * T.Q := by noncomm_ring
    _ = T.peirceCurvature A B * ((-1 : ℝ) ^ j • (T.Γ * T.N ^ j)) * T.Q := by rw [hc]
    _ = (-1 : ℝ) ^ j • ((T.peirceCurvature A B * T.Γ) * T.N ^ j * T.Q) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        noncomm_ring
    _ = (-1 : ℝ) ^ j • (T.Γ * T.peirceCurvature A B * T.N ^ j * T.Q) := by
        rw [← hΩ.eq]

/-- Opposite chiral parities are BKM-orthogonal whenever `kuboPair p` is `Γ`-invariant. -/
theorem parity_cross_zero
    (T : InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (A B : Matrix ι ι ℝ) (hA : Commute T.Γ A) (hB : Commute T.Γ B)
    (p : ι → ℝ)
    (hisom : ∀ X Y : Matrix ι ι ℝ,
      kuboPair p (T.Γ * X * T.Γ) (T.Γ * Y * T.Γ) = kuboPair p X Y)
    (i j : ℕ) (hpar : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j = -1) :
    kuboPair p (chiralFeature T A B i) (chiralFeature T A B j) = 0 := by
  have h := hisom (chiralFeature T A B i) (chiralFeature T A B j)
  rw [feature_conjugation_parity T A B hA hB i,
    feature_conjugation_parity T A B hA hB j,
    pair_smul_left, pair_smul_right, ← mul_assoc, hpar, neg_one_mul] at h
  exact eq_zero_of_neg_eq h

/-- Block-diagonalization and Berezinian factorization of the chiral BKM Gram matrix
for even/odd feature sectors `(F₊, F₋)` under `Γ`-invariance of `kuboPair p`. -/
theorem chiral_bkm_gram_blockDiag_berezinian
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (T : InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (p : ι → ℝ)
    (hisom : ∀ X Y : Matrix ι ι ℝ,
      kuboPair p (T.Γ * X * T.Γ) (T.Γ * Y * T.Γ) = kuboPair p X Y)
    (Fpos : α → Matrix ι ι ℝ) (Fneg : β → Matrix ι ι ℝ)
    (hpos : ∀ a, T.Γ * Fpos a * T.Γ = Fpos a)
    (hneg : ∀ b, T.Γ * Fneg b * T.Γ = -Fneg b)
    (Dinv : Matrix β β ℝ) :
    gram p (Sum.elim Fpos Fneg) =
      Matrix.fromBlocks (gram p Fpos) 0 0 (gram p Fneg) ∧
    gradedBerezinian (gram p Fpos) (gram p Fneg) 0 0 Dinv =
      (gram p Fpos).det / (gram p Fneg).det := by
  have hcross : ∀ a b, kuboPair p (Fpos a) (Fneg b) = 0 := by
    intro a b
    have h := hisom (Fpos a) (Fneg b)
    rw [hpos a, hneg b, pair_neg_right] at h
    exact eq_zero_of_neg_eq h
  have hgram : gram p (Sum.elim Fpos Fneg) =
      Matrix.fromBlocks (gram p Fpos) 0 0 (gram p Fneg) := by
    ext (a | b) (a' | b')
    · rfl
    · change kuboPair p (Fpos a) (Fneg b') = 0
      exact hcross a b'
    · change kuboPair p (Fneg b) (Fpos a') = 0
      rw [kubo_pair_symm]
      exact hcross a' b
    · rfl
  exact ⟨hgram, gradedBerezinian_blockDiag _ _ 0 0 Dinv (Or.inl rfl)⟩

end ChiralParityBerezinian

section TrackedBerezinianAndPinBridges

export InfoGeometry.Physics.ChiralBernoulliToddSuperconnectionBridge
  (chiral_berezinian_scaling_law)

export InfoGeometry.Physics.KleinPinPolarizedWeilDescent
  (jordan_second_gram_positive)

export InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex
  (local_index_pin_class index_rephase_iff)

export InfoGeometry.Canonical.KleinBerezinianCocycle
  (berAnomaly_cancel_iff)

/-- Bridge combining the supersymmetric Berezinian scaling law, non-vacuous positive
BKM detection of the 5×5 Jordan–Dirac second moment, and the tracked Pin-lift
local index anomaly cancellation criterion. -/
theorem chiral_berezinian_pin_bridge
    {nP nM α β : Type*} [Fintype nP] [DecidableEq nP] [Fintype nM] [DecidableEq nM]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {X : Type*} [MulAction KleinGroup X] [Nonempty X]
    (B : Matrix nP nM ℝ) (C : Matrix nM nP ℝ) {z : ℝ} (hz : z ≠ 0)
    (p5 : Fin 5 → ℝ) (hp5 : ∀ i, 0 < p5 i)
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix α α ℝ) = sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix β β ℝ) = sign t • 1)
    (hdefect : defect E.multiplier = defect O.multiplier) :
    Matrix.det (z • (1 : Matrix nP nP ℝ) - B * C) * z ^ Fintype.card nM =
      Matrix.det (z • (1 : Matrix nM nM ℝ) - C * B) * z ^ Fintype.card nP ∧
    0 < kuboPair p5
      (chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
        ChiralHodgeDrazinBerezinianJetExample.A
        ChiralHodgeDrazinBerezinianJetExample.B 2)
      (chiralFeature ChiralHodgeDrazinBerezinianJetExample.triple
        ChiralHodgeDrazinBerezinianJetExample.A
        ChiralHodgeDrazinBerezinianJetExample.B 2) ∧
    H2π Coeff (nativeCocycle (subtract (dimensionMultiplier (Fintype.card α) E.multiplier)
        (dimensionMultiplier (Fintype.card β) O.multiplier))) =
      kleinClass ((indexParity (α := α) (β := β)) * defect E.multiplier) ∧
    ((∃ f : KleinGroup → F₂, ∀ g h (x : X),
        corrected
            (berFactor
              (determinantFactor (X := X) E hE)
              (determinantFactor (X := X) O hO)) f g (h • x) *
          corrected
            (berFactor
              (determinantFactor (X := X) E hE)
              (determinantFactor (X := X) O hO)) f h x =
        corrected
            (berFactor
              (determinantFactor (X := X) E hE)
              (determinantFactor (X := X) O hO)) f (g * h) x) ↔
      indexParity (α := α) (β := β) * defect E.multiplier = 0) :=
  ⟨chiral_berezinian_scaling_law B C hz,
    jordan_second_gram_positive p5 hp5,
    local_index_pin_class E O hdefect,
    index_rephase_iff (X := X) E O hE hO hdefect⟩

end TrackedBerezinianAndPinBridges

/-! ## 4. Kolmogorov / GNS-Style Hilbert Space Realization -/

section KolmogorovGNS

/-- Kolmogorov susceptibility kernel `K_{ij} = ⟨X_i, K_ρ X_j⟩ = (S* K_ρ S)_{ij}`. -/
def kolmogorovKernel {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (F : I → Matrix ι ι ℝ) (i j : I) : ℝ :=
  gram p F i j

/-- Kolmogorov quadratic norm squared `‖v‖_K² = ⟨S v, K_ρ S v⟩`. -/
def kolmogorovNormSq {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (F : I → Matrix ι ι ℝ) (v : I → ℝ) : ℝ :=
  gramForm p F v v

theorem bkmPullbackMetric_isSymm {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (F : I → Matrix ι ι ℝ) :
    LinearMap.IsSymm (bkmPullbackMetric p F) :=
  ⟨bkmPullbackMetric_symm p F⟩

/-- Exact kernel equality `ker K = ker S` for the bilinear form `bkmPullbackMetric p F`. -/
theorem kolmogorov_ker_eq_synthesis_ker {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    LinearMap.ker (bkmPullbackMetric p F) = LinearMap.ker (synthesisLinear F) := by
  ext v
  rw [← (bkmPullbackMetric p F).apply_apply_same_eq_zero_iff
    (bkmPullbackMetric_nonneg p hp F) (bkmPullbackMetric_isSymm p F)]
  rw [LinearMap.mem_ker, synthesisLinear_apply]
  exact gram_kernel p hp F v

/-- Typeclass-safe pre-Hilbert carrier `V / ker K` carrying `(p, hp, F)` explicitly in its type
so `UniformSpace.Completion (KolmogorovPreHilbert p hp F)` synthesizes `InnerProductSpace ℝ`
without instance diamonds. -/
@[ext]
structure KolmogorovPreHilbert {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) where
  toQuot : (I → ℝ) ⧸ LinearMap.ker (bkmPullbackMetric p F)

def defaultKolmogorovPreHilbert :
    KolmogorovPreHilbert (fun _ : Fin 1 => (1 : ℝ)) (fun _ => zero_lt_one)
      (fun _ : Fin 1 => (0 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  ⟨0⟩

instance {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    Inhabited (KolmogorovPreHilbert p hp F) :=
  ⟨⟨0⟩⟩

instance {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    AddCommGroup (KolmogorovPreHilbert p hp F) where
  zero := ⟨0⟩
  add x y := ⟨x.toQuot + y.toQuot⟩
  neg x := ⟨-x.toQuot⟩
  sub x y := ⟨x.toQuot - y.toQuot⟩
  nsmul n x := ⟨n • x.toQuot⟩
  zsmul z x := ⟨z • x.toQuot⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_smul ℤ _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _

instance {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    Module ℝ (KolmogorovPreHilbert p hp F) where
  smul c x := ⟨c • x.toQuot⟩
  one_smul _ := by ext; exact one_smul ℝ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℝ _

/-- Inner-product core on `KolmogorovPreHilbert p hp F` induced by `PositiveRadicalQuotient.innerProductCore`. -/
@[instance_reducible]
def kolmogorovCore {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    InnerProductSpace.Core ℝ (KolmogorovPreHilbert p hp F) :=
  let coreQ := InfoGeometry.LinearAlgebra.PositiveRadicalQuotient.innerProductCore
    (bkmPullbackMetric p F) (bkmPullbackMetric_isSymm p F) (bkmPullbackMetric_nonneg p hp F)
  { inner x y := coreQ.inner x.toQuot y.toQuot
    conj_inner_symm x y := coreQ.conj_inner_symm x.toQuot y.toQuot
    re_inner_nonneg x := coreQ.re_inner_nonneg x.toQuot
    add_left x y z := coreQ.add_left x.toQuot y.toQuot z.toQuot
    smul_left x y r := coreQ.smul_left x.toQuot y.toQuot r
    definite x hx := by
      ext
      exact coreQ.definite x.toQuot hx }

instance {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    InnerProductSpace.Core ℝ (KolmogorovPreHilbert p hp F) :=
  kolmogorovCore p hp F

instance {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    NormedAddCommGroup (KolmogorovPreHilbert p hp F) :=
  (kolmogorovCore p hp F).toNormedAddCommGroup

instance {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    InnerProductSpace ℝ (KolmogorovPreHilbert p hp F) where
  inner := (kolmogorovCore p hp F).inner
  norm_smul_le r x := by
    change √((kolmogorovCore p hp F).inner (r • x) (r • x)) ≤
      ‖r‖ * √((kolmogorovCore p hp F).inner x x)
    have hsmul : (kolmogorovCore p hp F).inner (r • x) (r • x) =
        r ^ 2 * (kolmogorovCore p hp F).inner x x := by
      rw [(kolmogorovCore p hp F).smul_left,
        ← (kolmogorovCore p hp F).conj_inner_symm x (r • x),
        (kolmogorovCore p hp F).smul_left]
      simp only [conj_trivial, ← mul_assoc]
      rw [sq]
    rw [hsmul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  norm_sq_eq_re_inner x := by
    change √((kolmogorovCore p hp F).inner x x) ^ 2 = (kolmogorovCore p hp F).inner x x
    exact Real.sq_sqrt ((kolmogorovCore p hp F).re_inner_nonneg x)
  conj_inner_symm x y := (kolmogorovCore p hp F).conj_inner_symm x y
  add_left x y z := (kolmogorovCore p hp F).add_left x y z
  smul_left x y r := (kolmogorovCore p hp F).smul_left x y r

/-- Completed GNS/Kolmogorov Hilbert space `H_K = overline(V / ker K)`. -/
abbrev KolmogorovHilbertSpace {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) : Type _ :=
  UniformSpace.Completion (KolmogorovPreHilbert p hp F)

private def kolmogorovPreMap {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    (I → ℝ) →ₗ[ℝ] KolmogorovPreHilbert p hp F where
  toFun v := ⟨Submodule.Quotient.mk v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem kolmogorovPreMap_surjective {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    Function.Surjective (kolmogorovPreMap p hp F) := by
  rintro ⟨q⟩
  induction q using Quotient.inductionOn with
  | _ v => exact ⟨v, rfl⟩

/-- GNS/Kolmogorov Hilbert realization map `V →ₗ[ℝ] H_K`. -/
def kolmogorovGNSMap {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    (I → ℝ) →ₗ[ℝ] KolmogorovHilbertSpace p hp F :=
  (UniformSpace.Completion.toComplL :
    KolmogorovPreHilbert p hp F →L[ℝ] KolmogorovHilbertSpace p hp F).toLinearMap.comp
    (kolmogorovPreMap p hp F)

theorem kolmogorovGNSMap_inner {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ)
    (v w : I → ℝ) :
    ⟪kolmogorovGNSMap p hp F v, kolmogorovGNSMap p hp F w⟫_ℝ =
      kuboPair p (synthesis F v) (synthesis F w) := by
  change ⟪((kolmogorovPreMap p hp F v : KolmogorovPreHilbert p hp F) :
      KolmogorovHilbertSpace p hp F),
    ((kolmogorovPreMap p hp F w : KolmogorovPreHilbert p hp F) :
      KolmogorovHilbertSpace p hp F)⟫_ℝ = _
  rw [UniformSpace.Completion.inner_coe]
  exact InfoGeometry.LinearAlgebra.PositiveRadicalQuotient.innerProductCore_inner_mk
    (bkmPullbackMetric p F) (bkmPullbackMetric_isSymm p F)
    (bkmPullbackMetric_nonneg p hp F) v w

theorem kolmogorovGNSMap_basis_inner {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    [DecidableEq I] (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ)
    (i j : I) :
    ⟪kolmogorovGNSMap p hp F (Pi.single i 1), kolmogorovGNSMap p hp F (Pi.single j 1)⟫_ℝ =
      kolmogorovKernel p F i j := by
  rw [kolmogorovGNSMap_inner, ← synthesisLinear_apply, synthesisLinear_single,
    ← synthesisLinear_apply, synthesisLinear_single]
  rfl

theorem kolmogorovGNSMap_norm_sq {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    ‖kolmogorovGNSMap p hp F v‖ ^ 2 = kuboPair p (synthesis F v) (synthesis F v) := by
  rw [← real_inner_self_eq_norm_sq]
  exact kolmogorovGNSMap_inner p hp F v v

theorem kolmogorovGNSMap_eq_zero_iff {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    kolmogorovGNSMap p hp F v = 0 ↔ v ∈ LinearMap.ker (synthesisLinear F) := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff,
    kolmogorovGNSMap_norm_sq, pair_self_eq_zero_iff p hp, LinearMap.mem_ker,
    synthesisLinear_apply]

theorem kolmogorovGNSMap_ker_eq_synthesis_ker {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    LinearMap.ker (kolmogorovGNSMap p hp F) = LinearMap.ker (synthesisLinear F) := by
  ext v
  exact kolmogorovGNSMap_eq_zero_iff p hp F v

theorem kolmogorovGNSMap_denseRange {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) (F : I → Matrix ι ι ℝ) :
    DenseRange (kolmogorovGNSMap p hp F) := by
  have hcomp : ⇑(kolmogorovGNSMap p hp F) =
      ((↑) : KolmogorovPreHilbert p hp F → KolmogorovHilbertSpace p hp F) ∘
        ⇑(kolmogorovPreMap p hp F) :=
    rfl
  rw [hcomp]
  exact UniformSpace.Completion.denseRange_coe.comp
    (kolmogorovPreMap_surjective p hp F).denseRange
    (UniformSpace.Completion.continuous_coe _)

end KolmogorovGNS

/-! ## 5. Master Correspondence Theorem -/

/-- **Cyclic Spectral Scheme–Synthesis–Grassmannian–Berezinian–GNS Correspondence Theorem:**
Unites strictly via tracked owners (M1–M6):
1. Exact annihilator ideal `Ann(W) = (t^r)` for minimal order `r > 0`.
2. Polynomial quotient isomorphism `ℝ[t] / Ann(W) ≃ₗ[ℝ] im(S)` and
   coefficient quotient isomorphism `ℝ^r / ker S ≃ₗ[ℝ] im(S)`.
3. Faithful BKM susceptibility & GNS kernel equality:
   `ker(gns) = ker S` and `ker(S* K_ρ S) = ker S`.
4. Twisted Weil reflection positivity criterion `W_σ ≥ 0 ↔ ∀ i, F (σ i) = F i`.
5. Local Jordan positive-metric obstruction `(∃ H > 0, Dᵀ H = H D) → N = 0` on
   tracked `ChiralHodgeDrazinTriple`.
6. Pin-lift graded Berezinian local index cohomology class `H²_π(Ber) = kleinClass(χ₂ * defect)`. -/
theorem cyclic_spectral_scheme_synthesis_grassmannian_correspondence
    {ι I α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (W N : Matrix ι ι ℝ) (r : ℕ) (hr : 0 < r)
    (hnil : W * N ^ r = 0) (hmin : ∀ m < r, W * N ^ m ≠ 0)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (σ : I → I) (hσ : Function.Involutive σ)
    (T : InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple ι)
    (E : ProjectiveLift (Matrix α α ℝ)ˣ) (O : ProjectiveLift (Matrix β β ℝ)ˣ)
    (hdefect : defect E.multiplier = defect O.multiplier) :
    relAnnihilator W N = Ideal.span {Polynomial.X ^ r} ∧
    Nonempty ((Polynomial ℝ ⧸ (relAnnihilator W N).restrictScalars ℝ) ≃ₗ[ℝ]
      LinearMap.range (krylovSynthesis W N r)) ∧
    Nonempty (((Fin r → ℝ) ⧸ LinearMap.ker (krylovSynthesis W N r)) ≃ₗ[ℝ]
      LinearMap.range (krylovSynthesis W N r)) ∧
    (LinearMap.ker (kolmogorovGNSMap p hp F) = LinearMap.ker (synthesisLinear F) ∧
      ∀ v : I → ℝ, (gram p F).mulVec v = 0 ↔ v ∈ LinearMap.ker (synthesisLinear F)) ∧
    ((∀ v : I → ℝ, 0 ≤ operatorWeil p F σ v) ↔ ∀ i : I, F (σ i) = F i) ∧
    ((∃ H : Matrix ι ι ℝ, IsPosDefMetric H ∧ T.Dᵀ * H = H * T.D) → T.N = 0) ∧
    H2π Coeff (nativeCocycle (subtract (dimensionMultiplier (Fintype.card α) E.multiplier)
        (dimensionMultiplier (Fintype.card β) O.multiplier))) =
      kleinClass ((indexParity (α := α) (β := β)) * defect E.multiplier) := by
  obtain ⟨hann, _, hiso1, hiso2, _, _⟩ :=
    SynthesisUniversalQuotient.cyclic_scheme_synthesis_grassmannian_correspondence
      W N r hr hnil hmin p hp
  refine ⟨hann, hiso1, hiso2,
    ⟨kolmogorovGNSMap_ker_eq_synthesis_ker p hp F, ker_bkm_gram_eq_ker_synthesis p hp F⟩,
    operator_weil_positivity_iff_features p hp F σ hσ,
    ?_,
    local_index_pin_class E O hdefect⟩
  rintro ⟨H, hH, hsa⟩
  exact radical_nilpotent_zero_of_posMetric T H hH hsa

end InfoGeometry.Physics.SynthesisBerezinianWeilBridge
