/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Module.Synonym
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Star.Prod
import InfoGeometry.OperatorAlgebra.BimoduleCorrespondence
import InfoGeometry.OperatorAlgebra.GNSMathlibBridge

set_option autoImplicit false
open scoped ComplexOrder InnerProductSpace CStarAlgebra TensorProduct
open Complex UniformSpace Completion

section KadisonSchwarzAndStinespring
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
/-- Diagonal entries of a positive `CStarMatrix` over a non-unital C⋆-algebra are nonnegative. -/
theorem _root_.CStarMatrix.nonneg_apply_self {n R : Type*} [Fintype n] [NonUnitalCStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    {M : CStarMatrix n n R} (hM : 0 ≤ M) (i : n) : 0 ≤ M i i := by
  rw [StarOrderedRing.nonneg_iff] at hM
  induction hM using AddSubmonoid.closure_induction with
  | mem _ hM => obtain ⟨N, rfl⟩ := hM; exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg (N j i)
  | zero => exact le_rfl
  | add _ _ _ _ h₁ h₂ => exact add_nonneg h₁ h₂
/-- Kadison–Schwarz inequality for unital CP maps: `star (φ a) * φ a ≤ φ (star a * a)`. -/
theorem _root_.CompletelyPositiveMap.star_apply_mul_apply_le (φ : A →CP B) (hφ : φ 1 = 1) (a : A) : star (φ a) * φ a ≤ φ (star a * a) := by
  have h := CStarMatrix.nonneg_apply_self (star_left_conjugate_nonneg
    (φ.map_cstarMatrix_nonneg _ (star_mul_self_nonneg (CStarMatrix.ofMatrix !![a, 1; 0, 0] : CStarMatrix (Fin 2) (Fin 2) A)))
    (CStarMatrix.ofMatrix !![1, 0; -φ a, 0])) 0
  simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.map_apply, Fin.sum_univ_two, hφ, map_star] using h
/-- A positive linear map attaining Kadison–Schwarz equality everywhere is multiplicative. -/
theorem _root_.PositiveLinearMap.apply_mul_of_apply_star_mul_self (φ : A →ₚ[ℂ] B) (h : ∀ x : A, φ (star x * x) = star (φ x) * φ x) (a b : A) : φ (a * b) = φ a * φ b := by
  have hab := h (star a + b); have hia := h (star a + Complex.I • b); have ha : φ (a * star a) = φ a * star (φ a) := by simpa [map_star] using h (star a)
  simp only [star_add, star_smul, star_star, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, map_star, Complex.star_def, Complex.conj_I, h, ha] at hab hia
  linear_combination (norm := (match_scalars <;> ring_nf <;> simp [Complex.I_sq])) (1 / 2 : ℂ) • hab - (Complex.I / 2) • hia
/-- Stinespring 2-positivity bound: `φ (star b * star a * (a * b)) ≤ ‖a‖ ^ 2 • φ (star b * b)`. -/
theorem ksgns_stinespring_bound (φ : A →CP B) (a b : A) : φ (star b * star a * (a * b)) ≤ ‖a‖ ^ 2 • φ (star b * b) := by
  have hle : star b * (star a * a) * b ≤ ‖a‖ ^ 2 • (star b * b) := by rw [sq, ← CStarRing.norm_star_mul_self (x := a)]; exact CStarAlgebra.star_left_conjugate_le_norm_smul b (star a * a)
  have hmono := OrderHomClass.mono φ (by simpa only [mul_assoc] using hle); rw [← Complex.coe_smul, map_smul, Complex.coe_smul] at hmono; simpa only [mul_assoc] using hmono
private lemma cstarMatrix_diag_norm_le {k : ℕ} (c : A) : ‖(CStarMatrix.ofMatrix (Matrix.of fun i j : Fin (k + 1) => if i = j then c else 0) : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) A)‖ ≤ ‖c‖ := by
  let D : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) A := CStarMatrix.ofMatrix (Matrix.of fun i j => if i = j then c else 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v => ?_
  have hv : ⟪CStarMatrix.toCLM D v, CStarMatrix.toCLM D v⟫_A ≤ ‖c‖ ^ 2 • ⟪v, v⟫_A := by
    simp only [WithCStarModule.pi_inner, WithCStarModule.inner_def, CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply, Finset.smul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [D, hj]) (by simp)]; simp only [D, CStarMatrix.ofMatrix_apply, Matrix.of_apply, ite_true]
    calc (v i * c) * star (v i * c) = v i * (c * star c) * star (v i) := by simp [star_mul, mul_assoc]
      _ ≤ ‖c * star c‖ • (v i * star (v i)) := CStarAlgebra.star_right_conjugate_le_norm_smul (v i) (c * star c)
      _ = ‖c‖ ^ 2 • (v i * star (v i)) := by rw [CStarRing.norm_self_mul_star, sq]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (show 2 ≠ 0 by simp), CStarModule.norm_sq_eq A]
  simpa [norm_smul, Real.norm_of_nonneg (sq_nonneg _), ← CStarModule.norm_sq_eq A, mul_pow] using CStarAlgebra.norm_le_norm_of_le_of_nonneg hv CStarModule.inner_self_nonneg
private lemma cstarMatrix_row0_mul {k : ℕ} {R : Type*} [NonUnitalRing R] [StarRing R] (a : Fin (k + 1) → R) (i j : Fin (k + 1)) :
    (star (CStarMatrix.ofMatrix (Matrix.of fun r c : Fin (k + 1) => if r = 0 then a c else 0)) * CStarMatrix.ofMatrix (Matrix.of fun r c : Fin (k + 1) => if r = 0 then a c else 0)) i j = star (a i) * a j := by
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]; rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]; simp
private lemma cstarMatrix_col0_conj {k : ℕ} {R : Type*} [NonUnitalRing R] [StarRing R] (M : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) R) (b : Fin (k + 1) → R) :
    (star (CStarMatrix.ofMatrix (Matrix.of fun r c : Fin (k + 1) => if c = 0 then b r else 0)) * M * CStarMatrix.ofMatrix (Matrix.of fun r c : Fin (k + 1) => if c = 0 then b r else 0)) 0 0 = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), star (b i) * M i j * b j := by
  simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Finset.sum_mul, mul_assoc, ite_true]; exact Finset.sum_comm
private lemma ksgns_cstarMatrix_sum_nonneg (φ : A →CP B) : ∀ {k : ℕ} (a : Fin k → A) (b : Fin k → B), 0 ≤ ∑ i : Fin k, ∑ j : Fin k, star (b i) * φ (star (a i) * a j) * b j
  | 0, _, _ => by simp
  | k + 1, a, b => by
    have h0 := CStarMatrix.nonneg_apply_self (star_left_conjugate_nonneg (φ.map_cstarMatrix_nonneg _ (star_mul_self_nonneg (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin (k + 1) => if i = 0 then a j else 0)))) (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin (k + 1) => if j = 0 then b i else 0))) 0
    rw [cstarMatrix_col0_conj] at h0; simpa only [CStarMatrix.map_apply, cstarMatrix_row0_mul] using h0
private lemma ksgns_cstarMatrix_left_bound (φ : A →CP B) (c : A) : ∀ {k : ℕ} (a : Fin k → A) (b : Fin k → B), ∑ i : Fin k, ∑ j : Fin k, star (b i) * φ (star (c * a i) * (c * a j)) * b j ≤ ‖c‖ ^ 2 • ∑ i : Fin k, ∑ j : Fin k, star (b i) * φ (star (a i) * a j) * b j
  | 0, _, _ => by simp
  | k + 1, a, b => by
    let X : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) A := CStarMatrix.ofMatrix (Matrix.of fun i j => if i = 0 then a j else 0); let CX : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) A := CStarMatrix.ofMatrix (Matrix.of fun i j => if i = 0 then c * a j else 0); let D : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) A := CStarMatrix.ofMatrix (Matrix.of fun i j => if i = j then c else 0)
    have hCX : D * X = CX := by ext i j; simp only [CStarMatrix.mul_apply, D, X, CX, CStarMatrix.ofMatrix_apply, Matrix.of_apply]; rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm]) (by simp)]; simp
    have hsq : ‖D‖ ^ 2 ≤ ‖c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (cstarMatrix_diag_norm_le c) 2
    have hD : star D * D ≤ ‖c‖ ^ 2 • (1 : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) A) :=
      (CStarAlgebra.star_mul_le_algebraMap_norm_sq D).trans (by rw [Algebra.algebraMap_eq_smul_one, ← sub_nonneg]; have hsub : (‖c‖ ^ 2 - ‖D‖ ^ 2) • (1 : CStarMatrix (Fin (k + 1)) (Fin (k + 1)) A) = ‖c‖ ^ 2 • 1 - ‖D‖ ^ 2 • 1 := sub_smul _ _ _; exact hsub ▸ smul_nonneg (sub_nonneg.mpr hsq) zero_le_one)
    have hsmul : ∀ (r : ℝ) (x : A), φ (r • x) = r • φ x := fun r x => by rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    have h0 := CStarMatrix.nonneg_apply_self (star_left_conjugate_nonneg (φ.map_cstarMatrix_nonneg _ (sub_nonneg.mpr (by rw [← hCX]; simpa [star_mul, mul_assoc, smul_mul_assoc, mul_smul_comm] using star_left_conjugate_le_conjugate hD X : star CX * CX ≤ ‖c‖ ^ 2 • (star X * X)))) (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin (k + 1) => if j = 0 then b i else 0))) 0
    rw [cstarMatrix_col0_conj] at h0
    simpa only [CX, X, CStarMatrix.map_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply, cstarMatrix_row0_mul, map_sub, hsmul, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, sub_nonneg] using h0
end KadisonSchwarzAndStinespring

section PreCStarModuleEngine
private lemma unop_sum {ι R : Type*} [AddCommMonoid R] (s : Finset ι) (g : ι → Rᵐᵒᵖ) : (∑ i ∈ s, g i).unop = ∑ i ∈ s, (g i).unop :=
  map_sum ({ toFun := MulOpposite.unop, map_zero' := rfl, map_add' := fun _ _ => rfl } : Rᵐᵒᵖ →+ R) g s
private def ConjWrap (W : Type*) := W
private instance (W : Type*) [AddCommGroup W] : AddCommGroup (ConjWrap W) := inferInstanceAs (AddCommGroup W)
private instance (W : Type*) [AddCommGroup W] [Module ℂ W] : Module ℂ (ConjWrap W) :=
  { smul := fun c w => (starRingEnd ℂ c) • (show W from w), one_smul := fun w => (congrArg (· • (show W from w)) (map_one (starRingEnd ℂ))).trans (one_smul ℂ (show W from w)), mul_smul := fun c d w => (by rw [map_mul, mul_smul] : (starRingEnd ℂ (c * d)) • (show W from w) = (starRingEnd ℂ c) • ((starRingEnd ℂ d) • (show W from w))), smul_zero := fun c => (smul_zero _ : (starRingEnd ℂ c) • (0 : W) = 0), smul_add := fun c w₁ w₂ => (smul_add _ _ _ : (starRingEnd ℂ c) • ((show W from w₁) + (show W from w₂)) = (starRingEnd ℂ c) • (show W from w₁) + (starRingEnd ℂ c) • (show W from w₂)), add_smul := fun c d w => (by rw [map_add, add_smul] : (starRingEnd ℂ (c + d)) • (show W from w) = (starRingEnd ℂ c) • (show W from w) + (starRingEnd ℂ d) • (show W from w)), zero_smul := fun w => (congrArg (· • (show W from w)) (map_zero (starRingEnd ℂ))).trans (zero_smul ℂ (show W from w)) }
private noncomputable def mkSesqTensor {E₁ E₂ R : Type*} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup R] [Module ℂ R] (f : E₁ → E₂ → E₁ → E₂ → R)
    (ha₁ : ∀ a₁ a₁' b₁ a₂ b₂, f (a₁ + a₁') b₁ a₂ b₂ = f a₁ b₁ a₂ b₂ + f a₁' b₁ a₂ b₂) (hs₁ : ∀ (c : ℂ) a₁ b₁ a₂ b₂, f (c • a₁) b₁ a₂ b₂ = starRingEnd ℂ c • f a₁ b₁ a₂ b₂)
    (ha₂ : ∀ a₁ b₁ b₁' a₂ b₂, f a₁ (b₁ + b₁') a₂ b₂ = f a₁ b₁ a₂ b₂ + f a₁ b₁' a₂ b₂) (hs₂ : ∀ (c : ℂ) a₁ b₁ a₂ b₂, f a₁ (c • b₁) a₂ b₂ = starRingEnd ℂ c • f a₁ b₁ a₂ b₂)
    (ha₃ : ∀ a₁ b₁ a₂ a₂' b₂, f a₁ b₁ (a₂ + a₂') b₂ = f a₁ b₁ a₂ b₂ + f a₁ b₁ a₂' b₂) (hs₃ : ∀ (c : ℂ) a₁ b₁ a₂ b₂, f a₁ b₁ (c • a₂) b₂ = c • f a₁ b₁ a₂ b₂)
    (ha₄ : ∀ a₁ b₁ a₂ b₂ b₂', f a₁ b₁ a₂ (b₂ + b₂') = f a₁ b₁ a₂ b₂ + f a₁ b₁ a₂ b₂') (hs₄ : ∀ (c : ℂ) a₁ b₁ a₂ b₂, f a₁ b₁ a₂ (c • b₂) = c • f a₁ b₁ a₂ b₂) : (E₁ ⊗[ℂ] E₂) →ₗ⋆[ℂ] (E₁ ⊗[ℂ] E₂) →ₗ[ℂ] R :=
  let inner2 : E₁ → E₂ → ((E₁ ⊗[ℂ] E₂) →ₗ[ℂ] R) := fun a₁ b₁ => TensorProduct.lift { toFun := fun a₂ => { toFun := f a₁ b₁ a₂, map_add' := ha₄ a₁ b₁ a₂, map_smul' := fun c b₂ => hs₄ c a₁ b₁ a₂ b₂ }, map_add' := fun a₂ a₂' => by ext b₂; exact ha₃ a₁ b₁ a₂ a₂' b₂, map_smul' := fun c a₂ => by ext b₂; exact hs₃ c a₁ b₁ a₂ b₂ }
  let liftOn := fun (t₁ t₂ : ConjWrap ((E₁ ⊗[ℂ] E₂) →ₗ[ℂ] R)) (h1 : ∀ a₂ b₂, (show (E₁ ⊗[ℂ] E₂) →ₗ[ℂ] R from t₁) (a₂ ⊗ₜ[ℂ] b₂) = (show (E₁ ⊗[ℂ] E₂) →ₗ[ℂ] R from t₂) (a₂ ⊗ₜ[ℂ] b₂)) => TensorProduct.ext' (g := (show (E₁ ⊗[ℂ] E₂) →ₗ[ℂ] R from t₁)) (h := (show (E₁ ⊗[ℂ] E₂) →ₗ[ℂ] R from t₂)) h1
  let aux : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] ConjWrap ((E₁ ⊗[ℂ] E₂) →ₗ[ℂ] R) :=
    { toFun := fun a₁ => { toFun := fun b₁ => inner2 a₁ b₁, map_add' := fun b₁ b₁' => liftOn _ _ fun a₂ b₂ => ha₂ a₁ b₁ b₁' a₂ b₂, map_smul' := fun (c : ℂ) b₁ => liftOn _ _ fun a₂ b₂ => hs₂ c a₁ b₁ a₂ b₂ }
      map_add' := fun a₁ a₁' => LinearMap.ext fun b₁ => liftOn _ _ fun a₂ b₂ => ha₁ a₁ a₁' b₁ a₂ b₂
      map_smul' := fun (c : ℂ) a₁ => LinearMap.ext fun b₁ => liftOn _ _ fun a₂ b₂ => hs₁ c a₁ b₁ a₂ b₂ }
  let lifted := TensorProduct.lift aux; { toFun := fun x => lifted x, map_add' := lifted.map_add', map_smul' := fun c x => lifted.map_smul' c x }
private lemma exists_fin_sum_tmul {E F : Type*} [AddCommMonoid E] [AddCommMonoid F] [Module ℂ E] [Module ℂ F] (t : E ⊗[ℂ] F) : ∃ (k : ℕ) (e : Fin k → E) (f : Fin k → F), t = ∑ i : Fin k, e i ⊗ₜ[ℂ] f i := by
  induction t using TensorProduct.inductionOn with
  | tmul e f => exact ⟨1, fun _ => e, fun _ => f, by simp⟩
  | add _ _ hx hy => rcases hx with ⟨k₁, e₁, f₁, rfl⟩; rcases hy with ⟨k₂, e₂, f₂, rfl⟩; exact ⟨k₁ + k₂, Fin.append e₁ e₂, Fin.append f₁ f₂, by rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]⟩
private noncomputable def preNorm {B M : Type*} [Norm B] (innerPre : M → M → B) (x : M) : ℝ := √‖innerPre x x‖
private lemma preInner_norm_inner_le {B M : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [AddCommGroup M] [Module ℂ M] [SMul B M]
    (innerPre : M →ₗ⋆[ℂ] M →ₗ[ℂ] B) (h_nonneg : ∀ x, 0 ≤ innerPre x x) (h_star : ∀ x y, star (innerPre x y) = innerPre y x) (h_bsmul : ∀ (b : B) (x y : M), innerPre x (b • y) = b * innerPre x y) (x y : M) : ‖innerPre x y‖ ≤ preNorm (fun u v => innerPre u v) x * preNorm (fun u v => innerPre u v) y := by
  have h_bl : ∀ (b : B) (u v : M), innerPre (b • u) v = innerPre u v * star b := fun b u v => by rw [← h_star v (b • u), h_bsmul, star_mul, h_star]
  have h_rl : ∀ (r : ℝ) (u v : M), innerPre ((r : ℂ) • u) v = r • innerPre u v := fun r u v => by rw [map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]
  have h_rr : ∀ (r : ℝ) (u v : M), innerPre u ((r : ℂ) • v) = r • innerPre u v := fun r u v => by rw [map_smul, Complex.coe_smul]
  have h_swap : innerPre x y * innerPre y x ≤ ‖innerPre x x‖ • innerPre y y := by
    by_cases hx : ‖innerPre x x‖ = 0
    · have hxx : innerPre x x = 0 := norm_eq_zero.mp hx; rw [hx, zero_smul]
      have h_eps : ∀ ε : ℝ, 0 < ε → 2 * ‖innerPre x y‖ ^ 2 ≤ ε * ‖innerPre y y‖ := fun ε hε => by
        let z : M := (innerPre x y) • x - (ε : ℂ) • y; have h0 : 0 ≤ innerPre z z := h_nonneg z
        have hexp : innerPre z z = (ε ^ 2) • innerPre y y - (2 * ε) • (innerPre x y * innerPre y x) := by
          rw [show innerPre z z = innerPre (innerPre x y • x) (innerPre x y • x) - innerPre (innerPre x y • x) ((ε : ℂ) • y) - innerPre ((ε : ℂ) • y) (innerPre x y • x) + innerPre ((ε : ℂ) • y) ((ε : ℂ) • y) by simp only [z, map_sub, LinearMap.sub_apply]; abel]
          rw [h_bsmul, h_bl, hxx, zero_mul, mul_zero, h_rr, h_bl, h_bsmul, h_rl, h_rr, h_rl, ← h_star x y, h_star, mul_smul_comm, smul_smul, ← sq, zero_sub, sub_eq_add_neg, sub_eq_add_neg, ← neg_add, ← two_smul ℝ, smul_smul, add_comm, ← sub_eq_add_neg]
        rw [hexp, sub_nonneg] at h0; have h1 : (2 : ℝ) • (innerPre x y * innerPre y x) ≤ ε • innerPre y y := by rwa [← smul_le_smul_iff_of_pos_left hε, smul_smul, smul_smul, mul_comm ε 2, ← sq]
        simpa [norm_smul, Real.norm_of_nonneg hε.le, ← h_star x y, CStarRing.norm_self_mul_star, sq] using CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 (by rw [← h_star x y]; exact smul_nonneg (by positivity) (mul_star_self_nonneg _))
      have hzero : ‖innerPre x y‖ = 0 := by by_contra hnz; have hpos : 0 < ‖innerPre x y‖ ^ 2 := sq_pos_iff.mpr hnz; let d := ‖innerPre y y‖ + 1; have hd : 0 < d := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos; have hε := h_eps (‖innerPre x y‖ ^ 2 / d) (div_pos hpos hd); have hlt2 := mul_lt_mul_of_pos_left ((div_lt_one hd).mpr (lt_add_one _)) hpos; rw [mul_one, ← mul_div_assoc] at hlt2; rw [div_mul_eq_mul_div] at hε; exact (hε.trans_lt hlt2).not_ge (by rw [two_mul]; exact le_add_of_nonneg_left hpos.le)
      rw [norm_eq_zero.mp hzero, ← h_star x y]; simp
    · have hpos : 0 < ‖innerPre x x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx); let a := innerPre x y; let r := ‖innerPre x x‖; let z : M := a • x - (r : ℂ) • y
      have hexp : innerPre z z = (a * innerPre x x * star a - r • (a * star a)) + (r • (r • innerPre y y) - r • (a * star a)) := by
        rw [show innerPre z z = innerPre (a • x) (a • x) - innerPre (a • x) ((r : ℂ) • y) - innerPre ((r : ℂ) • y) (a • x) + innerPre ((r : ℂ) • y) ((r : ℂ) • y) by simp only [z, map_sub, LinearMap.sub_apply]; abel]
        rw [show innerPre (a • x) (a • x) = a * innerPre x x * star a by rw [h_bsmul, h_bl, mul_assoc], show innerPre (a • x) ((r : ℂ) • y) = r • (a * star a) by rw [h_rr, h_bl, h_star], show innerPre ((r : ℂ) • y) (a • x) = r • (a * star a) by rw [h_bsmul, h_rl, ← h_star x y, mul_smul_comm], show innerPre ((r : ℂ) • y) ((r : ℂ) • y) = r • (r • innerPre y y) by rw [h_rr, h_rl]]; abel
      have h2 : r • (a * star a) ≤ r • (r • innerPre y y) := sub_nonneg.mp (((h_nonneg z).trans (by rw [hexp]; exact add_le_add (sub_nonpos.mpr (CStarAlgebra.star_right_conjugate_le_norm_smul a (innerPre x x) (h_star x x))) le_rfl)).trans_eq (zero_add _))
      dsimp only [a] at h2; rw [h_star x y] at h2; exact (smul_le_smul_iff_of_pos_left hpos).mp h2
  have hsq : ‖innerPre x y‖ ^ 2 ≤ (preNorm (fun u v => innerPre u v) x * preNorm (fun u v => innerPre u v) y) ^ 2 := calc ‖innerPre x y‖ ^ 2 = ‖innerPre x y * innerPre y x‖ := by rw [← h_star x y, CStarRing.norm_self_mul_star, sq]
    _ ≤ ‖‖innerPre x x‖ • innerPre y y‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg h_swap (by rw [← h_star x y]; exact mul_star_self_nonneg _)
    _ = (preNorm (fun u v => innerPre u v) x * preNorm (fun u v => innerPre u v) y) ^ 2 := by simp [preNorm, norm_smul, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by simp)).mp hsq
private lemma preSeminormedSpaceCore {B M : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [AddCommGroup M] [Module ℂ M] [SMul B M]
    (innerPre : M →ₗ⋆[ℂ] M →ₗ[ℂ] B) (h_nonneg : ∀ x, 0 ≤ innerPre x x) (h_star : ∀ x y, star (innerPre x y) = innerPre y x) (h_bsmul : ∀ (b : B) (x y : M), innerPre x (b • y) = b * innerPre x y) [Norm M] (h_norm : ∀ x, ‖x‖ = preNorm (fun u v => innerPre u v) x) : SeminormedSpace.Core ℂ M where
  norm_nonneg x := by rw [h_norm]; exact Real.sqrt_nonneg _
  norm_smul c x := by rw [h_norm, h_norm, preNorm, preNorm, LinearMap.map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_smul, norm_smul, norm_mul, Complex.norm_conj, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  norm_triangle x y := by
    have hcs := preInner_norm_inner_le innerPre h_nonneg h_star h_bsmul; have hnn : ∀ u : M, 0 ≤ ‖u‖ := fun u => by rw [h_norm]; exact Real.sqrt_nonneg _
    have hsq : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := calc ‖x + y‖ ^ 2 = ‖(innerPre x x + innerPre y x) + (innerPre x y + innerPre y y)‖ := by simp only [h_norm, preNorm, Real.sq_sqrt (norm_nonneg _), map_add, LinearMap.add_apply, add_assoc]
      _ ≤ (‖innerPre x x‖ + ‖innerPre y x‖) + (‖innerPre x y‖ + ‖innerPre y y‖) := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ (‖x‖ ^ 2 + ‖y‖ * ‖x‖) + (‖x‖ * ‖y‖ + ‖y‖ ^ 2) := by have hxy := hcs x y; have hyx := hcs y x; simp only [← h_norm] at hxy hyx; rw [show ‖innerPre x x‖ = ‖x‖ ^ 2 by rw [h_norm, preNorm, Real.sq_sqrt (norm_nonneg _)], show ‖innerPre y y‖ = ‖y‖ ^ 2 by rw [h_norm, preNorm, Real.sq_sqrt (norm_nonneg _)]]; gcongr
      _ = (‖x‖ + ‖y‖) ^ 2 := by simp only [add_sq, two_mul, add_mul, mul_comm ‖y‖ ‖x‖, add_assoc]
    exact (pow_le_pow_iff_left₀ (hnn _) (add_nonneg (hnn _) (hnn _)) (by simp)).mp hsq
private noncomputable def preBSmulCLM {B M : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeminormedAddCommGroup M] [NormedSpace ℂ M] [SMul B M]
    (innerPre : M →ₗ⋆[ℂ] M →ₗ[ℂ] B) (h_nonneg : ∀ x, 0 ≤ innerPre x x) (h_star : ∀ x y, star (innerPre x y) = innerPre y x) (h_bsmul : ∀ (b : B) (x y : M), innerPre x (b • y) = b * innerPre x y) (h_norm : ∀ x, ‖x‖ = preNorm (fun u v => innerPre u v) x)
    (h_badd : ∀ (b : B) (x y : M), b • (x + y) = b • x + b • y) (h_bc : ∀ (b : B) (c : ℂ) (x : M), b • (c • x) = c • (b • x)) (b : B) : M →L[ℂ] M :=
  LinearMap.mkContinuous { toFun := (b • ·), map_add' := h_badd b, map_smul' := h_bc b } ‖b‖ fun x => by
    have hinner : innerPre (b • x) (b • x) = b * innerPre x x * star b := by rw [h_bsmul, ← h_star x (b • x), h_bsmul, star_mul, h_star, mul_assoc]
    have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg (CStarAlgebra.star_right_conjugate_le_norm_smul b (innerPre x x) (h_star x x)) (by rw [← hinner]; exact h_nonneg _)
    rw [← hinner, norm_smul, Real.norm_of_nonneg (norm_nonneg _), CStarRing.norm_self_mul_star, ← sq] at hnorm
    exact (pow_le_pow_iff_left₀ (n := 2) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by simp)).mp (by simpa [h_norm, preNorm, Real.sq_sqrt (norm_nonneg _), mul_pow, mul_comm] using hnorm)
private noncomputable def complInnerSL₁ {B M : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeminormedAddCommGroup M] [NormedSpace ℂ M] [SMul B M]
    (innerPre : M →ₗ⋆[ℂ] M →ₗ[ℂ] B) (h_nonneg : ∀ x, 0 ≤ innerPre x x) (h_star : ∀ x y, star (innerPre x y) = innerPre y x) (h_bsmul : ∀ (b : B) (x y : M), innerPre x (b • y) = b * innerPre x y) (h_norm : ∀ x, ‖x‖ = preNorm (fun u v => innerPre u v) x) : M →L⋆[ℂ] (Completion M →L[ℂ] B) :=
  let preInnerSL : M →L⋆[ℂ] M →L[ℂ] B := LinearMap.mkContinuous₂ innerPre 1 fun x y => by simpa [← h_norm, one_mul] using preInner_norm_inner_le innerPre h_nonneg h_star h_bsmul x y
  { toFun := fun x => (preInnerSL x).fromCompletion, map_add' := fun _ _ => ContinuousLinearMap.ext fun v => Completion.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun _ => by simp
    map_smul' := fun _ _ => ContinuousLinearMap.ext fun v => Completion.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun _ => by simp
    cont := AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' (fun x => (preInnerSL x).fromCompletion) fun _ _ => ContinuousLinearMap.ext fun v => Completion.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun _ => by simp)
      1 fun x => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg x)) fun v => Completion.induction_on v (isClosed_le (ContinuousLinearMap.continuous _ |>.norm) (continuous_const.mul continuous_norm)) fun z => by simpa [Completion.norm_coe, ← h_norm, preInnerSL] using preInner_norm_inner_le innerPre h_nonneg h_star h_bsmul x z }
@[instance_reducible] private noncomputable def complCStarModule {B M : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeminormedAddCommGroup M] [NormedSpace ℂ M] [SMul B M] [SMul B (Completion M)]
    (innerPre : M →ₗ⋆[ℂ] M →ₗ[ℂ] B) (h_nonneg : ∀ x, 0 ≤ innerPre x x) (h_star : ∀ x y, star (innerPre x y) = innerPre y x) (h_bsmul : ∀ (b : B) (x y : M), innerPre x (b • y) = b * innerPre x y) (h_norm : ∀ x, ‖x‖ = preNorm (fun u v => innerPre u v) x)
    (h_smul_coe : ∀ (b : B) (x : M), b • (x : Completion M) = ((b • x : M) : Completion M)) (h_cont_smul : ∀ (b : B), Continuous (fun u : Completion M => b • u)) : CStarModule B (Completion M) :=
  let cInner := (complInnerSL₁ innerPre h_nonneg h_star h_bsmul h_norm).fromCompletion
  have hc_coe : ∀ x y : M, cInner (x : Completion M) (y : Completion M) = innerPre x y := fun x y => by dsimp [cInner]; rw [ContinuousLinearMap.fromCompletion_apply_coe]; exact ContinuousLinearMap.fromCompletion_apply_coe _ y
  have hc_cont : Continuous (fun p : Completion M × Completion M => cInner p.1 p.2) := (cInner.continuous.comp continuous_fst).clm_apply continuous_snd
  have hnorm_sq : ∀ u : Completion M, ‖u‖ = √‖cInner u u‖ := fun u => Completion.induction_on u (isClosed_eq continuous_norm (by fun_prop)) fun x => by simp [Completion.norm_coe, h_norm, preNorm, hc_coe]
  { inner := fun u v => cInner u v, inner_add_right := fun {u v w} => (cInner u).map_add v w, inner_self_nonneg := fun {u} => Completion.induction_on u (isClosed_le continuous_const (by fun_prop)) fun x => by simpa [hc_coe] using h_nonneg x
    inner_self := fun {u} => ⟨fun h => norm_eq_zero.mp (by rw [hnorm_sq u, h, norm_zero, Real.sqrt_zero]), fun h => by subst h; simp⟩
    inner_op_smul_right := fun {b u v} => Completion.induction_on₂ u v (isClosed_eq (hc_cont.comp (continuous_fst.prodMk ((h_cont_smul b).comp continuous_snd))) (continuous_const.mul hc_cont)) fun x y => by simp [h_smul_coe, hc_coe, h_bsmul]
    inner_smul_right_complex := fun {z u v} => (cInner u).map_smul z v, star_inner := fun u v => Completion.induction_on₂ u v (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => by simp [hc_coe, h_star], norm_eq_sqrt_norm_inner_self := hnorm_sq }
end PreCStarModuleEngine

section KSGNSConstruction
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
/-- Pre-KSGNS carrier `A ⊗[ℂ] B` isolated from `TensorProduct` norm/inner typeclasses. -/
def KSGNSPre (_φ : A →CP B) : Type _ := A ⊗[ℂ] B
noncomputable instance (φ : A →CP B) : AddCommGroup (KSGNSPre φ) := inferInstanceAs (AddCommGroup (A ⊗[ℂ] B))
noncomputable instance (φ : A →CP B) : Module ℂ (KSGNSPre φ) := inferInstanceAs (Module ℂ (A ⊗[ℂ] B))
/-- Canonical linear equivalence `A ⊗[ℂ] B ≃ₗ[ℂ] KSGNSPre φ`. -/
noncomputable def ksgnsPreEquiv (φ : A →CP B) : (A ⊗[ℂ] B) ≃ₗ[ℂ] KSGNSPre φ := LinearEquiv.refl ℂ _
noncomputable instance (φ : A →CP B) : SMul Bᵐᵒᵖ (KSGNSPre φ) where smul b x := ksgnsPreEquiv φ (TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ b.unop) ((ksgnsPreEquiv φ).symm x))
private noncomputable def ksgnsPreInner (φ : A →CP B) : KSGNSPre φ →ₗ⋆[ℂ] KSGNSPre φ →ₗ[ℂ] Bᵐᵒᵖ :=
  let core := mkSesqTensor (fun (a₁ : A) (b₁ : B) (a₂ : A) (b₂ : B) => MulOpposite.op (star b₁ * φ (star a₁ * a₂) * b₂))
    (fun _ _ _ _ _ => by simp [star_add, add_mul, map_add, mul_add]) (fun _ _ _ _ _ => by simp [star_smul]) (fun _ _ _ _ _ => by simp [star_add, add_mul])
    (fun _ _ _ _ _ => by simp [star_smul]) (fun _ _ _ _ _ => by simp [mul_add, map_add, add_mul]) (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp [mul_add]) (fun _ _ _ _ _ => by simp)
  { toFun := fun x => (core ((ksgnsPreEquiv φ).symm x)) ∘ₗ (ksgnsPreEquiv φ).symm.toLinearMap, map_add' := fun x y => by ext z; exact LinearMap.ext_iff.mp (core.map_add _ _) _, map_smul' := fun c x => by ext z; exact LinearMap.ext_iff.mp (core.map_smulₛₗ c _) _ }
@[simp] private lemma ksgnsPreInner_tmul (φ : A →CP B) (a₁ a₂ : A) (b₁ b₂ : B) : ksgnsPreInner φ (ksgnsPreEquiv φ (a₁ ⊗ₜ[ℂ] b₁)) (ksgnsPreEquiv φ (a₂ ⊗ₜ[ℂ] b₂)) = MulOpposite.op (star b₁ * φ (star a₁ * a₂) * b₂) := rfl
private lemma ksgnsPreInner_self_nonneg (φ : A →CP B) (x : KSGNSPre φ) : 0 ≤ ksgnsPreInner φ x x := by
  rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm x) with ⟨k, a, b, hx⟩; rw [show x = ∑ i, ksgnsPreEquiv φ (a i ⊗ₜ[ℂ] b i) by simpa using congrArg (ksgnsPreEquiv φ) hx, ← MulOpposite.unop_nonneg]
  simp only [map_sum, LinearMap.sum_apply, ksgnsPreInner_tmul, unop_sum, MulOpposite.unop_op]; rw [Finset.sum_comm]; exact ksgns_cstarMatrix_sum_nonneg φ a b
private lemma ksgnsPreInner_star (φ : A →CP B) (x y : KSGNSPre φ) : star (ksgnsPreInner φ x y) = ksgnsPreInner φ y x := by
  rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm x) with ⟨k₁, a₁, b₁, hx⟩; rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm y) with ⟨k₂, a₂, b₂, hy⟩
  rw [show x = ∑ i, ksgnsPreEquiv φ (a₁ i ⊗ₜ[ℂ] b₁ i) by simpa using congrArg (ksgnsPreEquiv φ) hx, show y = ∑ j, ksgnsPreEquiv φ (a₂ j ⊗ₜ[ℂ] b₂ j) by simpa using congrArg (ksgnsPreEquiv φ) hy]
  rw [← MulOpposite.unop_inj, MulOpposite.unop_star]; simp only [map_sum, LinearMap.sum_apply, ksgnsPreInner_tmul]
  have hu : ∀ (k : ℕ) (g : Fin k → Bᵐᵒᵖ), (∑ i : Fin k, g i).unop = ∑ i : Fin k, (g i).unop := fun k g => unop_sum Finset.univ g
  rw [hu, hu]; simp_rw [hu, MulOpposite.unop_op]; simp only [star_sum, star_mul]; simp only [← map_star]; simp only [star_mul, star_star, mul_assoc]; exact Finset.sum_comm
private lemma ksgnsPreInner_bsmul (φ : A →CP B) (b : Bᵐᵒᵖ) (x y : KSGNSPre φ) : ksgnsPreInner φ x (b • y) = b * ksgnsPreInner φ x y := by
  rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm x) with ⟨k₁, a₁, b₁, hx⟩; rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm y) with ⟨k₂, a₂, b₂, hy⟩
  have hby : b • y = ∑ j, ksgnsPreEquiv φ (a₂ j ⊗ₜ[ℂ] (b₂ j * b.unop)) := by change ksgnsPreEquiv φ (TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ b.unop) ((ksgnsPreEquiv φ).symm y)) = _; rw [hy, map_sum]; rfl
  rw [hby, show x = ∑ i, ksgnsPreEquiv φ (a₁ i ⊗ₜ[ℂ] b₁ i) by simpa using congrArg (ksgnsPreEquiv φ) hx, show y = ∑ j, ksgnsPreEquiv φ (a₂ j ⊗ₜ[ℂ] b₂ j) by simpa using congrArg (ksgnsPreEquiv φ) hy]; simp [map_sum, LinearMap.sum_apply, mul_assoc, Finset.mul_sum]
noncomputable instance (φ : A →CP B) : Norm (KSGNSPre φ) where norm x := preNorm (fun u v => ksgnsPreInner φ u v) x
noncomputable instance (φ : A →CP B) : SeminormedAddCommGroup (KSGNSPre φ) := SeminormedAddCommGroup.ofCore (preSeminormedSpaceCore (ksgnsPreInner φ) (ksgnsPreInner_self_nonneg φ) (ksgnsPreInner_star φ) (ksgnsPreInner_bsmul φ) fun _ => rfl)
noncomputable instance (φ : A →CP B) : NormedSpace ℂ (KSGNSPre φ) where norm_smul_le c x := ((preSeminormedSpaceCore (ksgnsPreInner φ) (ksgnsPreInner_self_nonneg φ) (ksgnsPreInner_star φ) (ksgnsPreInner_bsmul φ) fun _ => rfl).norm_smul c x).le
private noncomputable def ksgnsPreLeftCLM (φ : A →CP B) (a : A) : KSGNSPre φ →L[ℂ] KSGNSPre φ :=
  LinearMap.mkContinuous ((ksgnsPreEquiv φ).toLinearMap ∘ₗ TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id ∘ₗ (ksgnsPreEquiv φ).symm.toLinearMap) ‖a‖ fun x => by
    rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm x) with ⟨k, xᵢ, yᵢ, hx⟩
    have hax : ksgnsPreEquiv φ (TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id ((ksgnsPreEquiv φ).symm x)) = ∑ i, ksgnsPreEquiv φ ((a * xᵢ i) ⊗ₜ[ℂ] yᵢ i) := by rw [hx, map_sum]; rfl
    have hle : ksgnsPreInner φ (ksgnsPreEquiv φ (TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id ((ksgnsPreEquiv φ).symm x))) (ksgnsPreEquiv φ (TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id ((ksgnsPreEquiv φ).symm x))) ≤ ‖a‖ ^ 2 • ksgnsPreInner φ x x := by
      rw [hax, show x = ∑ i, ksgnsPreEquiv φ (xᵢ i ⊗ₜ[ℂ] yᵢ i) by simpa using congrArg (ksgnsPreEquiv φ) hx, ← MulOpposite.unop_le_unop]
      simp only [map_sum, LinearMap.sum_apply, ksgnsPreInner_tmul, MulOpposite.unop_smul, unop_sum, MulOpposite.unop_op]; conv_lhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      exact ksgns_cstarMatrix_left_bound φ a xᵢ yᵢ
    have hsq : ‖((ksgnsPreEquiv φ).toLinearMap ∘ₗ TensorProduct.map (LinearMap.mul ℂ A a) LinearMap.id ∘ₗ (ksgnsPreEquiv φ).symm.toLinearMap) x‖ ^ 2 ≤ (‖a‖ * ‖x‖) ^ 2 := by
      change (√‖_‖) ^ 2 ≤ (‖a‖ * √‖_‖) ^ 2; rw [Real.sq_sqrt (norm_nonneg _), mul_pow, Real.sq_sqrt (norm_nonneg _)]; simpa [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] using CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (ksgnsPreInner_self_nonneg φ _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by simp)).mp hsq
/-- Completed right Hilbert C⋆-module `KSGNSModule φ` over `Bᵐᵒᵖ` for `φ : A →CP B`. -/
def KSGNSModule (φ : A →CP B) : Type _ := UniformSpace.Completion (KSGNSPre φ)
/-- Canonical embedding of `KSGNSPre φ` into its completion `KSGNSModule φ`. -/
noncomputable def toKSGNS (φ : A →CP B) (x : KSGNSPre φ) : KSGNSModule φ := (x : Completion (KSGNSPre φ))
noncomputable instance (φ : A →CP B) : NormedAddCommGroup (KSGNSModule φ) := inferInstanceAs (NormedAddCommGroup (Completion (KSGNSPre φ)))
@[simp] private lemma ksgns_norm_coe (φ : A →CP B) (x : KSGNSPre φ) : ‖toKSGNS φ x‖ = ‖x‖ := Completion.norm_coe x
noncomputable instance (φ : A →CP B) : NormedSpace ℂ (KSGNSModule φ) := inferInstanceAs (NormedSpace ℂ (Completion (KSGNSPre φ)))
noncomputable instance (φ : A →CP B) : CompleteSpace (KSGNSModule φ) := inferInstanceAs (CompleteSpace (Completion (KSGNSPre φ)))
private noncomputable def liftKSGNSCLM (φ : A →CP B) (T : KSGNSPre φ →L[ℂ] KSGNSPre φ) : KSGNSModule φ →L[ℂ] KSGNSModule φ := T.completion
private lemma ksgns_ind {φ : A →CP B} {p : KSGNSModule φ → Prop} (hp : IsClosed {z | p z}) (h : ∀ x : KSGNSPre φ, p (toKSGNS φ x)) (z : KSGNSModule φ) : p z := Completion.induction_on (α := KSGNSPre φ) z hp h
@[simp] private lemma ksgns_compl_coe (φ : A →CP B) (T : KSGNSPre φ →L[ℂ] KSGNSPre φ) (x : KSGNSPre φ) : liftKSGNSCLM φ T (toKSGNS φ x) = toKSGNS φ (T x) := ContinuousLinearMap.completion_apply_coe T x
private noncomputable def ksgnsPreBSmulCLM (φ : A →CP B) (b : Bᵐᵒᵖ) : KSGNSPre φ →L[ℂ] KSGNSPre φ :=
  preBSmulCLM (ksgnsPreInner φ) (ksgnsPreInner_self_nonneg φ) (ksgnsPreInner_star φ) (ksgnsPreInner_bsmul φ) (fun _ => rfl)
    (fun b' x y => map_add (TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ b'.unop)) x y)
    (fun b' c x => map_smul (TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ b'.unop)) c x) b
noncomputable instance (φ : A →CP B) : SMul Bᵐᵒᵖ (KSGNSModule φ) where smul b u := liftKSGNSCLM φ (ksgnsPreBSmulCLM φ b) u
@[instance_reducible] noncomputable instance (φ : A →CP B) : CStarModule Bᵐᵒᵖ (KSGNSModule φ) := complCStarModule (ksgnsPreInner φ) (ksgnsPreInner_self_nonneg φ) (ksgnsPreInner_star φ) (ksgnsPreInner_bsmul φ) (fun _ => rfl) (fun _ x => ContinuousLinearMap.completion_apply_coe _ x) (fun b => (liftKSGNSCLM φ (ksgnsPreBSmulCLM φ b)).continuous)
@[simp] private lemma ksgns_inner_coe (φ : A →CP B) (x y : KSGNSPre φ) : ⟪toKSGNS φ x, toKSGNS φ y⟫_Bᵐᵒᵖ = ksgnsPreInner φ x y := by
  change (complInnerSL₁ (ksgnsPreInner φ) _ _ _ _).fromCompletion (x : Completion _) (y : Completion _) = _; rw [ContinuousLinearMap.fromCompletion_apply_coe]; exact ContinuousLinearMap.fromCompletion_apply_coe _ y
/-- Left `A`-representation on `KSGNSModule φ`. -/
noncomputable def ksgnsLeftRep (φ : A →CP B) : A →ₐ[ℂ] (KSGNSModule φ →L[ℂ] KSGNSModule φ) where
  toFun a := liftKSGNSCLM φ (ksgnsPreLeftCLM φ a)
  map_one' := ContinuousLinearMap.ext <| ksgns_ind (isClosed_eq (liftKSGNSCLM φ (ksgnsPreLeftCLM φ 1)).continuous continuous_id) fun x => by simp [ksgnsPreLeftCLM, show LinearMap.mul ℂ A 1 = LinearMap.id from LinearMap.ext one_mul]
  map_mul' a₁ a₂ := ContinuousLinearMap.ext <| ksgns_ind (isClosed_eq (liftKSGNSCLM φ (ksgnsPreLeftCLM φ (a₁ * a₂))).continuous ((liftKSGNSCLM φ (ksgnsPreLeftCLM φ a₁)).comp (liftKSGNSCLM φ (ksgnsPreLeftCLM φ a₂))).continuous) fun x => by change liftKSGNSCLM φ (ksgnsPreLeftCLM φ (a₁ * a₂)) (toKSGNS φ x) = liftKSGNSCLM φ (ksgnsPreLeftCLM φ a₁) (liftKSGNSCLM φ (ksgnsPreLeftCLM φ a₂) (toKSGNS φ x)); rw [ksgns_compl_coe, ksgns_compl_coe, ksgns_compl_coe]; dsimp [ksgnsPreLeftCLM]; rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]; congr 3; ext y; simp [mul_assoc]
  map_zero' := ContinuousLinearMap.ext <| ksgns_ind (isClosed_eq (liftKSGNSCLM φ (ksgnsPreLeftCLM φ 0)).continuous continuous_const) fun x => by simp [ksgnsPreLeftCLM]; exact Completion.coe_zero
  map_add' a₁ a₂ := ContinuousLinearMap.ext <| ksgns_ind (isClosed_eq (liftKSGNSCLM φ (ksgnsPreLeftCLM φ (a₁ + a₂))).continuous (liftKSGNSCLM φ (ksgnsPreLeftCLM φ a₁) + liftKSGNSCLM φ (ksgnsPreLeftCLM φ a₂)).continuous) fun x => by change liftKSGNSCLM φ (ksgnsPreLeftCLM φ (a₁ + a₂)) (toKSGNS φ x) = liftKSGNSCLM φ (ksgnsPreLeftCLM φ a₁) (toKSGNS φ x) + liftKSGNSCLM φ (ksgnsPreLeftCLM φ a₂) (toKSGNS φ x); rw [ksgns_compl_coe, ksgns_compl_coe, ksgns_compl_coe, show toKSGNS φ _ + toKSGNS φ _ = toKSGNS φ (_ + _) from (Completion.coe_add _ _).symm]; simp [ksgnsPreLeftCLM, TensorProduct.map_add_left]
  commutes' c := ContinuousLinearMap.ext <| ksgns_ind (isClosed_eq (liftKSGNSCLM φ (ksgnsPreLeftCLM φ (algebraMap ℂ A c))).continuous ((algebraMap ℂ (KSGNSModule φ →L[ℂ] KSGNSModule φ) c).continuous)) fun x => by
    change liftKSGNSCLM φ (ksgnsPreLeftCLM φ (algebraMap ℂ A c)) (toKSGNS φ x) = c • (toKSGNS φ x); rw [Algebra.algebraMap_eq_smul_one, ksgns_compl_coe, show c • toKSGNS φ x = toKSGNS φ (c • x) from (Completion.coe_smul c x).symm]
    congr 1; obtain ⟨u, rfl⟩ := (ksgnsPreEquiv φ).surjective x; dsimp [ksgnsPreLeftCLM]; rw [LinearEquiv.symm_apply_apply, ← map_smul]; congr 1; induction u using TensorProduct.inductionOn with | tmul a b => simp [TensorProduct.smul_tmul] | add u v hu hv => simp only [map_add, hu, hv, smul_add]
/-- Adjointness of `ksgnsLeftRep φ` with respect to the `Bᵐᵒᵖ`-valued inner product. -/
theorem ksgnsLeftRep_adjoint (φ : A →CP B) (a : A) (u v : KSGNSModule φ) : ⟪ksgnsLeftRep φ (star a) u, v⟫_Bᵐᵒᵖ = ⟪u, ksgnsLeftRep φ a v⟫_Bᵐᵒᵖ := by
  refine ksgns_ind (isClosed_eq (CStarModule.continuous_inner.comp ((ksgnsLeftRep φ (star a)).continuous.prodMk continuous_const)) (CStarModule.continuous_inner.comp (continuous_id.prodMk (continuous_const)))) (fun x => ?_) u; refine ksgns_ind (isClosed_eq (CStarModule.continuous_inner.comp (continuous_const.prodMk continuous_id)) (CStarModule.continuous_inner.comp (continuous_const.prodMk (ksgnsLeftRep φ a).continuous))) (fun y => ?_) v
  change ⟪liftKSGNSCLM φ (ksgnsPreLeftCLM φ (star a)) (toKSGNS φ x), toKSGNS φ y⟫_Bᵐᵒᵖ = ⟪toKSGNS φ x, liftKSGNSCLM φ (ksgnsPreLeftCLM φ a) (toKSGNS φ y)⟫_Bᵐᵒᵖ; rw [ksgns_compl_coe, ksgns_compl_coe, ksgns_inner_coe, ksgns_inner_coe]
  rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm x) with ⟨k₁, a₁, b₁, hx⟩; rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm y) with ⟨k₂, a₂, b₂, hy⟩
  rw [show x = ∑ i, ksgnsPreEquiv φ (a₁ i ⊗ₜ[ℂ] b₁ i) by simpa using congrArg (ksgnsPreEquiv φ) hx, show y = ∑ j, ksgnsPreEquiv φ (a₂ j ⊗ₜ[ℂ] b₂ j) by simpa using congrArg (ksgnsPreEquiv φ) hy]; simp [ksgnsPreLeftCLM, map_sum, LinearMap.sum_apply, mul_assoc]
/-- Left `A`-action commutes with right `Bᵐᵒᵖ`-action on `KSGNSModule φ`. -/
theorem ksgnsLeftRep_smul_comm (φ : A →CP B) (a : A) (b : Bᵐᵒᵖ) (u : KSGNSModule φ) : ksgnsLeftRep φ a (b • u) = b • ksgnsLeftRep φ a u := by
  refine ksgns_ind (isClosed_eq ((ksgnsLeftRep φ a).continuous.comp (liftKSGNSCLM φ (ksgnsPreBSmulCLM φ b)).continuous) ((liftKSGNSCLM φ (ksgnsPreBSmulCLM φ b)).continuous.comp (ksgnsLeftRep φ a).continuous)) (fun x => ?_) u
  change liftKSGNSCLM φ (ksgnsPreLeftCLM φ a) (liftKSGNSCLM φ (ksgnsPreBSmulCLM φ b) (toKSGNS φ x)) = liftKSGNSCLM φ (ksgnsPreBSmulCLM φ b) (liftKSGNSCLM φ (ksgnsPreLeftCLM φ a) (toKSGNS φ x))
  rw [ksgns_compl_coe, ksgns_compl_coe, ksgns_compl_coe, ksgns_compl_coe]; congr 1
  rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm x) with ⟨k, a₁, b₁, hx⟩; rw [show x = ∑ i, ksgnsPreEquiv φ (a₁ i ⊗ₜ[ℂ] b₁ i) by simpa using congrArg (ksgnsPreEquiv φ) hx]; simp [ksgnsPreLeftCLM, ksgnsPreBSmulCLM, preBSmulCLM, map_sum]; rfl
/-- Canonical cyclic vector `1 ⊗ 1` in `KSGNSModule φ`. -/
noncomputable def ksgnsCyclicVector (φ : A →CP B) : KSGNSModule φ := toKSGNS φ (ksgnsPreEquiv φ ((1 : A) ⊗ₜ[ℂ] (1 : B)))
/-- KSGNS cyclic expectation recovery: `⟪ξ, π(a) ξ⟫_Bᵐᵒᵖ = op (φ a)`. -/
@[simp] theorem ksgns_cyclic_recovery (φ : A →CP B) (a : A) : ⟪ksgnsCyclicVector φ, ksgnsLeftRep φ a (ksgnsCyclicVector φ)⟫_Bᵐᵒᵖ = MulOpposite.op (φ a) := by
  change ⟪toKSGNS φ (ksgnsPreEquiv φ (1 ⊗ₜ[ℂ] 1)), liftKSGNSCLM φ (ksgnsPreLeftCLM φ a) (toKSGNS φ (ksgnsPreEquiv φ (1 ⊗ₜ[ℂ] 1)))⟫_Bᵐᵒᵖ = _; rw [ksgns_compl_coe, ksgns_inner_coe]; simp [ksgnsPreLeftCLM]
/-- Unopped cyclic expectation recovery `MulOpposite.unop ⟪ξ, π(a) ξ⟫_Bᵐᵒᵖ = φ a`. -/
@[simp] theorem ksgns_cyclic_recovery_unop (φ : A →CP B) (a : A) : MulOpposite.unop ⟪ksgnsCyclicVector φ, ksgnsLeftRep φ a (ksgnsCyclicVector φ)⟫_Bᵐᵒᵖ = φ a := by rw [ksgns_cyclic_recovery, MulOpposite.unop_op]
/-- For unital `φ` into a nontrivial C⋆-algebra, the cyclic vector has norm `1`. -/
theorem ksgns_cyclic_norm (φ : A →CP B) [Nontrivial B] (hφ : φ 1 = 1) : ‖ksgnsCyclicVector φ‖ = 1 := by
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ), show ⟪ksgnsCyclicVector φ, ksgnsCyclicVector φ⟫_Bᵐᵒᵖ = 1 by simpa [map_one, hφ] using ksgns_cyclic_recovery φ 1, norm_one, Real.sqrt_one]
/-- The `ℂ`-span of `(op b) • π(a) ξ` is dense in `KSGNSModule φ`. -/
theorem ksgns_cyclic_span_dense (φ : A →CP B) : Dense (Submodule.span ℂ (Set.range fun p : A × B => MulOpposite.op p.2 • ksgnsLeftRep φ p.1 (ksgnsCyclicVector φ)) : Set (KSGNSModule φ)) := by
  let S := Submodule.span ℂ (Set.range fun p : A × B => MulOpposite.op p.2 • ksgnsLeftRep φ p.1 (ksgnsCyclicVector φ))
  have htmul : ∀ (a : A) (b : B), toKSGNS φ (ksgnsPreEquiv φ (a ⊗ₜ[ℂ] b)) ∈ S := fun a b => by
    have hEq : MulOpposite.op b • ksgnsLeftRep φ a (ksgnsCyclicVector φ) = toKSGNS φ (ksgnsPreEquiv φ (a ⊗ₜ[ℂ] b)) := by
      change liftKSGNSCLM φ (ksgnsPreBSmulCLM φ (MulOpposite.op b)) (liftKSGNSCLM φ (ksgnsPreLeftCLM φ a) (toKSGNS φ _)) = _
      rw [ksgns_compl_coe, ksgns_compl_coe]; dsimp [ksgnsPreLeftCLM, ksgnsPreBSmulCLM, preBSmulCLM]; simp only [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, LinearMap.mul_apply', LinearMap.id_apply, mul_one]; change toKSGNS φ (ksgnsPreEquiv φ (a ⊗ₜ[ℂ] (1 * b))) = _; rw [one_mul]
    rw [← hEq]; exact Submodule.subset_span ⟨(a, b), rfl⟩
  have hsub : Set.range (toKSGNS φ) ⊆ (S : Set (KSGNSModule φ)) := by
    rintro _ ⟨x, rfl⟩; rcases exists_fin_sum_tmul ((ksgnsPreEquiv φ).symm x) with ⟨k, a, b, hx⟩
    rw [show toKSGNS φ x = ∑ i : Fin k, toKSGNS φ (ksgnsPreEquiv φ (a i ⊗ₜ[ℂ] b i)) by rw [show x = ∑ i, ksgnsPreEquiv φ (a i ⊗ₜ[ℂ] b i) by simpa using congrArg (ksgnsPreEquiv φ) hx]; exact map_sum (Completion.toComplL : KSGNSPre φ →L[ℂ] _) _ _]
    exact S.sum_mem fun i _ => htmul (a i) (b i)
  exact dense_iff_closure_eq.mpr <| eq_top_iff.mpr <| (UniformSpace.Completion.denseRange_coe (α := KSGNSPre φ)).closure_range.symm.subset.trans (closure_mono hsub)
noncomputable instance (φ : A →CP ℂ) : Inner ℂ (KSGNSModule φ) := ⟨fun u v => MulOpposite.unop ⟪u, v⟫_ℂᵐᵒᵖ⟩
noncomputable instance (φ : A →CP ℂ) : InnerProductSpace ℂ (KSGNSModule φ) :=
  { norm_sq_eq_re_inner := fun x => by have hnn : 0 ≤ ⟪x, x⟫_ℂ := MulOpposite.unop_nonneg.mpr CStarModule.inner_self_nonneg; have h1 : ⟪x, x⟫_ℂ = (‖⟪x, x⟫_ℂ‖ : ℂ) := Complex.eq_coe_norm_of_nonneg hnn; rw [CStarModule.norm_sq_eq ℂᵐᵒᵖ (x := x), ← MulOpposite.norm_unop ⟪x, x⟫_ℂᵐᵒᵖ]; exact (congrArg Complex.re h1).symm, conj_inner_symm := fun x y => by change starRingEnd ℂ (MulOpposite.unop ⟪y, x⟫_ℂᵐᵒᵖ) = MulOpposite.unop ⟪x, y⟫_ℂᵐᵒᵖ; rw [← Complex.star_def, ← MulOpposite.unop_star, CStarModule.star_inner], add_left := fun x y z => by change MulOpposite.unop ⟪x + y, z⟫_ℂᵐᵒᵖ = _; rw [CStarModule.inner_add_left, MulOpposite.unop_add]; rfl, smul_left := fun x y r => by change MulOpposite.unop ⟪r • x, y⟫_ℂᵐᵒᵖ = _; rw [CStarModule.inner_smul_left_complex, MulOpposite.unop_smul]; rfl }
/-- When `B = ℂ`, `ksgnsLeftRep φ` promotes to a unital `⋆`-representation. -/
noncomputable def ksgnsLeftRepComplex (φ : A →CP ℂ) : A →⋆ₐ[ℂ] (KSGNSModule φ →L[ℂ] KSGNSModule φ) :=
  { toFun := ksgnsLeftRep φ, map_one' := (ksgnsLeftRep φ).map_one, map_mul' := (ksgnsLeftRep φ).map_mul, map_zero' := (ksgnsLeftRep φ).map_zero, map_add' := (ksgnsLeftRep φ).map_add, commutes' := (ksgnsLeftRep φ).commutes, map_star' := fun a => (ContinuousLinearMap.eq_adjoint_iff (ksgnsLeftRep φ (star a)) (ksgnsLeftRep φ a)).mpr fun x y => by change MulOpposite.unop ⟪ksgnsLeftRep φ (star a) x, y⟫_ℂᵐᵒᵖ = MulOpposite.unop ⟪x, ksgnsLeftRep φ a y⟫_ℂᵐᵒᵖ; rw [ksgnsLeftRep_adjoint] }
end KSGNSConstruction
section KSGNSCommutative
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
/-- Commutative `B` wrapper exposing `CStarModule B` from `CStarModule Bᵐᵒᵖ`. -/
def KSGNSCommModule (φ : A →CP B) : Type _ := KSGNSModule φ
noncomputable instance (φ : A →CP B) : NormedAddCommGroup (KSGNSCommModule φ) := inferInstanceAs (NormedAddCommGroup (KSGNSModule φ))
noncomputable instance (φ : A →CP B) : NormedSpace ℂ (KSGNSCommModule φ) := inferInstanceAs (NormedSpace ℂ (KSGNSModule φ))
noncomputable instance (φ : A →CP B) : CompleteSpace (KSGNSCommModule φ) := inferInstanceAs (CompleteSpace (KSGNSModule φ))
noncomputable instance (φ : A →CP B) : SMul B (KSGNSCommModule φ) where smul b u := (MulOpposite.op b • (show KSGNSModule φ from u) : KSGNSModule φ)
@[instance_reducible] noncomputable instance (φ : A →CP B) : CStarModule B (KSGNSCommModule φ) :=
  { inner := fun u v => MulOpposite.unop ⟪(show KSGNSModule φ from u), (show KSGNSModule φ from v)⟫_Bᵐᵒᵖ, inner_add_right := fun {u v w} => by change MulOpposite.unop ⟪(show KSGNSModule φ from u), (show KSGNSModule φ from v) + (show KSGNSModule φ from w)⟫_Bᵐᵒᵖ = _; rw [CStarModule.inner_add_right, MulOpposite.unop_add], inner_self_nonneg := fun {u} => MulOpposite.unop_nonneg.mpr CStarModule.inner_self_nonneg, inner_self := fun {u} => Iff.trans (MulOpposite.unop_eq_zero_iff (a := ⟪(show KSGNSModule φ from u), (show KSGNSModule φ from u)⟫_Bᵐᵒᵖ)) (CStarModule.inner_self (A := Bᵐᵒᵖ) (x := (show KSGNSModule φ from u))), inner_op_smul_right := fun {b u v} => by change MulOpposite.unop ⟪(show KSGNSModule φ from u), MulOpposite.op b • (show KSGNSModule φ from v)⟫_Bᵐᵒᵖ = _; rw [CStarModule.inner_op_smul_right, MulOpposite.unop_mul, MulOpposite.unop_op, mul_comm], inner_smul_right_complex := fun {z u v} => by change MulOpposite.unop ⟪(show KSGNSModule φ from u), z • (show KSGNSModule φ from v)⟫_Bᵐᵒᵖ = _; rw [CStarModule.inner_smul_right_complex, MulOpposite.unop_smul], star_inner := fun u v => by change star (MulOpposite.unop ⟪(show KSGNSModule φ from u), (show KSGNSModule φ from v)⟫_Bᵐᵒᵖ) = _; rw [← MulOpposite.unop_star, CStarModule.star_inner], norm_eq_sqrt_norm_inner_self := fun {u} => by rw [MulOpposite.norm_unop]; exact CStarModule.norm_eq_sqrt_norm_inner_self (A := Bᵐᵒᵖ) (x := (show KSGNSModule φ from u)) }
/-- Left `A`-representation on the commutative-`B` wrapper `KSGNSCommModule φ`. -/
noncomputable def ksgnsCommLeftRep (φ : A →CP B) : A →ₐ[ℂ] (KSGNSCommModule φ →L[ℂ] KSGNSCommModule φ) := ksgnsLeftRep φ
end KSGNSCommutative

section InteriorTensorAndBridges
/-- Gram matrix `(⟪e j, e i⟫_R)_{i,j}` in `CStarMatrix` is nonnegative for any `CStarModule R E`. -/
theorem cstarMatrix_gram_nonneg {R E : Type*} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul R E] [CStarModule R E] {k : ℕ} (e : Fin k → E) : 0 ≤ (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin k => ⟪e j, e i⟫_R)) := by
  let : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) R) IsSelfAdjoint := IsSelfAdjoint.instIsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus; let : NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) R) IsSelfAdjoint := IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus.toNonUnitalContinuousFunctionalCalculus; let : NonnegSpectrumClass ℝ (CStarMatrix (Fin k) (Fin k) R) := CStarAlgebra.instNonnegSpectrumClass
  let G : CStarMatrix (Fin k) (Fin k) R := CStarMatrix.ofMatrix (Matrix.of fun i j => ⟪e j, e i⟫_R); have hG : IsSelfAdjoint G := by ext i j; simp [G, CStarMatrix.star_apply]
  let Gm : CStarMatrix (Fin k) (Fin k) R := G⁻; let u : Fin k → E := fun i => ∑ j : Fin k, (Gm i j) • e j; have hGm_sa : IsSelfAdjoint Gm := IsSelfAdjoint.cfcₙ
  have hsum_eq : ∑ i : Fin k, ⟪u i, u i⟫_R = ∑ i : Fin k, (- (Gm ^ 3)) i i := by
    have h3 : Gm * G * Gm = -(Gm ^ 3) := by rw [show G = G⁺ - Gm from (CFC.posPart_sub_negPart G hG).symm]; simp only [mul_sub, sub_mul]; dsimp only [Gm]; rw [CFC.negPart_mul_posPart G, zero_mul, zero_sub, pow_three, mul_assoc]
    rw [← h3]; calc ∑ i : Fin k, ⟪u i, u i⟫_R = ∑ i, ∑ j, ∑ l, Gm i l * G l j * (star Gm) j i := Finset.sum_congr rfl fun i _ => by simp only [u, CStarModule.inner_sum_left, CStarModule.inner_sum_right, CStarModule.inner_op_smul_right, CStarModule.inner_op_smul_left, CStarMatrix.star_apply, G, CStarMatrix.ofMatrix_apply, Matrix.of_apply, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
      _ = ∑ i, (Gm * G * Gm) i i := Finset.sum_congr rfl fun i _ => by simp [CStarMatrix.mul_apply, hGm_sa.star_eq, Finset.sum_mul, mul_assoc]
  have hP_nonneg : 0 ≤ Gm ^ 3 := by
    have hGm_nn : 0 ≤ Gm := by dsimp [Gm]; rw [CFC.negPart_def]; exact cfcₙ_nonneg fun _ _ => negPart_nonneg _
    let S := cfc Real.sqrt Gm; have hS_sa : IsSelfAdjoint S := IsSelfAdjoint.cfc
    have hS_sq : S * S = Gm := by rw [← cfc_mul Real.sqrt Real.sqrt Gm, cfc_congr (f := fun t => Real.sqrt t * Real.sqrt t) (g := id) fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hGm_nn ht), cfc_id ℝ Gm]
    have hcube : Gm ^ 3 = S ^ 3 * star (S ^ 3) := by rw [star_pow, hS_sa.star_eq, ← pow_add, show 3 + 3 = 2 * 3 by rfl, pow_mul, sq, hS_sq]
    rw [hcube]; exact mul_star_self_nonneg _
  have hP_diag_zero : ∀ i : Fin k, (Gm ^ 3) i i = 0 := fun i => le_antisymm ((Finset.single_le_sum (fun j _ => CStarMatrix.nonneg_apply_self hP_nonneg j) (Finset.mem_univ i)).trans (by rw [← neg_nonneg, ← Finset.sum_neg_distrib]; exact hsum_eq ▸ Finset.sum_nonneg fun i _ => CStarModule.inner_self_nonneg)) (CStarMatrix.nonneg_apply_self hP_nonneg i)
  have hP_zero : Gm ^ 3 = 0 := by
    let S := cfc Real.sqrt (Gm ^ 3); have hS_sa : IsSelfAdjoint S := IsSelfAdjoint.cfc; have hS_sq : S * S = Gm ^ 3 := by rw [← cfc_mul Real.sqrt Real.sqrt (Gm ^ 3), cfc_congr (f := fun t => Real.sqrt t * Real.sqrt t) (g := id) fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hP_nonneg ht), cfc_id ℝ (Gm ^ 3)]
    have hS0 : S = 0 := by ext i j; exact (CStarRing.mul_star_self_eq_zero_iff (S i j)).mp (le_antisymm (calc S i j * star (S i j) ≤ ∑ l, S i l * star (S i l) := Finset.single_le_sum (fun l _ => mul_star_self_nonneg _) (Finset.mem_univ j)
      _ = (S * star S) i i := by simp [CStarMatrix.mul_apply, CStarMatrix.star_apply]
      _ = 0 := by simpa [hS_sa.star_eq, hS_sq] using hP_diag_zero i) (mul_star_self_nonneg _))
    rw [← hS_sq, hS0, zero_mul]
  rw [nonneg_iff_isSelfAdjoint_and_quasispectrumRestricts]; refine ⟨hG, QuasispectrumRestricts.nnreal_iff.mpr fun x hx => ?_⟩
  have hcfc : cfcₙ (fun t : ℝ => t⁻ * (t⁻ * t⁻)) G = cfcₙ (0 : ℝ → ℝ) G := by rw [cfcₙ_mul _ _ G (hf0 := by simp) (hg0 := by simp), cfcₙ_mul _ _ G (hf0 := by simp) (hg0 := by simp), ← CFC.negPart_def, ← pow_three, hP_zero, cfcₙ_zero]
  exact negPart_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := 3) (by simpa [pow_three] using (eqOn_of_cfcₙ_eq_cfcₙ hcfc hG (hf := by fun_prop) (hf0 := by simp) (hg := by fun_prop) (hg0 := by simp) hx).symm)
private lemma adjointable_smul_comm {C F : Type*} [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C] [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul C F] [CStarModule C F] {T T_adj : F →L[ℂ] F} (hadj : ∀ f₁ f₂, ⟪T_adj f₁, f₂⟫_C = ⟪f₁, T f₂⟫_C) (c : C) (v : F) : T (c • v) = c • T v := by
  rw [← sub_eq_zero, ← CStarModule.inner_self (A := C), CStarModule.inner_sub_right, ← hadj, CStarModule.inner_op_smul_right, hadj, ← CStarModule.inner_op_smul_right, sub_self]

section InteriorTensorSection
variable {B C : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
/-- Pre-interior tensor product `E ⊗[ℂ] F` for right-`B`-module `E` and `B`-`C` bimodule `F`. -/
def InteriorTensorPre (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul C F] [CStarModule C F] (_π : B →ₐ[ℂ] (F →L[ℂ] F)) (_hπ : ∀ (b : B) (f₁ f₂ : F), ⟪_π (star b) f₁, f₂⟫_C = ⟪f₁, _π b f₂⟫_C) : Type _ := E ⊗[ℂ] F
section ITInstances
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul C F] [CStarModule C F] (π : B →ₐ[ℂ] (F →L[ℂ] F)) (hπ : ∀ (b : B) (f₁ f₂ : F), ⟪π (star b) f₁, f₂⟫_C = ⟪f₁, π b f₂⟫_C)
noncomputable instance : AddCommGroup (InteriorTensorPre E F π hπ) := inferInstanceAs (AddCommGroup (E ⊗[ℂ] F))
noncomputable instance : Module ℂ (InteriorTensorPre E F π hπ) := inferInstanceAs (Module ℂ (E ⊗[ℂ] F))
/-- Canonical equivalence `E ⊗[ℂ] F ≃ₗ[ℂ] InteriorTensorPre E F π hπ`. -/
noncomputable def interiorTensorPreEquiv : (E ⊗[ℂ] F) ≃ₗ[ℂ] InteriorTensorPre E F π hπ := LinearEquiv.refl ℂ _
private def cstarSmulLM (c : C) : F →ₗ[ℂ] F where
  toFun := (c • ·)
  map_add' f₁ f₂ := by rw [← sub_eq_zero, ← CStarModule.inner_self (A := C)]; simp only [CStarModule.inner_sub_left, CStarModule.inner_sub_right, CStarModule.inner_add_left, CStarModule.inner_add_right, CStarModule.inner_op_smul_left, CStarModule.inner_op_smul_right, mul_add, add_mul, mul_sub]; abel
  map_smul' z f := by rw [← sub_eq_zero, ← CStarModule.inner_self (A := C)]; simp [CStarModule.inner_sub_left, CStarModule.inner_sub_right, CStarModule.inner_op_smul_left, CStarModule.inner_op_smul_right, CStarModule.inner_smul_left_complex, CStarModule.inner_smul_right_complex]
noncomputable instance : SMul C (InteriorTensorPre E F π hπ) where smul c x := interiorTensorPreEquiv π hπ (TensorProduct.map LinearMap.id (cstarSmulLM c) ((interiorTensorPreEquiv π hπ).symm x))
private noncomputable def interiorPreInner : InteriorTensorPre E F π hπ →ₗ⋆[ℂ] InteriorTensorPre E F π hπ →ₗ[ℂ] C :=
  let core := mkSesqTensor (fun (e₁ : E) (f₁ : F) (e₂ : E) (f₂ : F) => ⟪f₁, π (MulOpposite.unop ⟪e₁, e₂⟫_Bᵐᵒᵖ) f₂⟫_C)
    (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp [CStarModule.inner_add_left]) (fun _ _ _ _ _ => by simp [CStarModule.inner_smul_left_complex])
    (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp [map_add, CStarModule.inner_add_right]) (fun _ _ _ _ _ => by simp [map_smul, CStarModule.inner_smul_right_complex])
  { toFun := fun x => (core ((interiorTensorPreEquiv π hπ).symm x)) ∘ₗ (interiorTensorPreEquiv π hπ).symm.toLinearMap, map_add' := fun x y => by ext z; exact LinearMap.ext_iff.mp (core.map_add _ _) _, map_smul' := fun c x => by ext z; exact LinearMap.ext_iff.mp (core.map_smulₛₗ c _) _ }
private lemma interiorPreInner_self_nonneg (x : InteriorTensorPre E F π hπ) : 0 ≤ interiorPreInner π hπ x x := by
  rcases exists_fin_sum_tmul ((interiorTensorPreEquiv π hπ).symm x) with ⟨k, e, f, hx⟩
  let : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin k) (Fin k) Bᵐᵒᵖ) IsSelfAdjoint := IsSelfAdjoint.instIsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus; let : NonnegSpectrumClass ℝ (CStarMatrix (Fin k) (Fin k) Bᵐᵒᵖ) := CStarAlgebra.instNonnegSpectrumClass
  let G : CStarMatrix (Fin k) (Fin k) Bᵐᵒᵖ := CStarMatrix.ofMatrix (Matrix.of fun j i => ⟪e i, e j⟫_Bᵐᵒᵖ); have hG : 0 ≤ G := cstarMatrix_gram_nonneg e; let K := cfc Real.sqrt G; have hK_sa : IsSelfAdjoint K := IsSelfAdjoint.cfc
  have hKK : K * K = G := by rw [← cfc_mul Real.sqrt Real.sqrt G, cfc_congr (f := fun t => Real.sqrt t * Real.sqrt t) (g := id) fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hG ht), cfc_id ℝ G]
  let Q : Fin k → Fin k → B := fun l i => MulOpposite.unop (K i l)
  have hQ : ∀ i j : Fin k, ∑ l : Fin k, star (Q l i) * Q l j = MulOpposite.unop ⟪e i, e j⟫_Bᵐᵒᵖ := fun i j => by simpa [Q, G, CStarMatrix.mul_apply, unop_sum, MulOpposite.unop_mul, ← MulOpposite.unop_star, CStarMatrix.star_apply_of_isSelfAdjoint hK_sa] using congrArg MulOpposite.unop (congrArg (fun M : CStarMatrix _ _ _ => M j i) hKK)
  rw [show interiorPreInner π hπ x x = ∑ l : Fin k, ⟪∑ i : Fin k, π (Q l i) (f i), ∑ j : Fin k, π (Q l j) (f j)⟫_C by
    rw [show x = ∑ i, interiorTensorPreEquiv π hπ (e i ⊗ₜ[ℂ] f i) by simpa using congrArg (interiorTensorPreEquiv π hπ) hx]; simp only [map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm]; change ∑ i, ∑ j, ⟪f i, π (MulOpposite.unop ⟪e i, e j⟫_Bᵐᵒᵖ) (f j)⟫_C = _
    have hπ' : ∀ (b : B) (f₁ f₂ : F), ⟪π b f₁, f₂⟫_C = ⟪f₁, π (star b) f₂⟫_C := fun b f₁ f₂ => by simpa [star_star] using hπ (star b) f₁ f₂
    conv_lhs => simp only [← hQ, map_sum, sum_apply, CStarModule.inner_sum_right]
    conv_rhs => simp only [CStarModule.inner_sum_left, CStarModule.inner_sum_right, hπ', ← ContinuousLinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul]
    exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm)]
  exact Finset.sum_nonneg fun l _ => CStarModule.inner_self_nonneg
omit [StarOrderedRing B] [StarOrderedRing C] in
private lemma interiorPreInner_star (x y : InteriorTensorPre E F π hπ) : star (interiorPreInner π hπ x y) = interiorPreInner π hπ y x := by
  rcases exists_fin_sum_tmul ((interiorTensorPreEquiv π hπ).symm x) with ⟨k₁, e₁, f₁, hx⟩; rcases exists_fin_sum_tmul ((interiorTensorPreEquiv π hπ).symm y) with ⟨k₂, e₂, f₂, hy⟩
  rw [show x = ∑ i, interiorTensorPreEquiv π hπ (e₁ i ⊗ₜ[ℂ] f₁ i) by simpa using congrArg (interiorTensorPreEquiv π hπ) hx, show y = ∑ j, interiorTensorPreEquiv π hπ (e₂ j ⊗ₜ[ℂ] f₂ j) by simpa using congrArg (interiorTensorPreEquiv π hπ) hy]
  simp only [map_sum, LinearMap.sum_apply, star_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change star ⟪f₁ i, π (MulOpposite.unop ⟪e₁ i, e₂ j⟫_Bᵐᵒᵖ) (f₂ j)⟫_C = ⟪f₂ j, π (MulOpposite.unop ⟪e₂ j, e₁ i⟫_Bᵐᵒᵖ) (f₁ i)⟫_C
  rw [CStarModule.star_inner, ← star_star (MulOpposite.unop ⟪e₁ i, e₂ j⟫_Bᵐᵒᵖ), hπ, ← MulOpposite.unop_star, CStarModule.star_inner]
omit [StarOrderedRing B] in
private lemma interiorPreInner_csmul (c : C) (x y : InteriorTensorPre E F π hπ) : interiorPreInner π hπ x (c • y) = c * interiorPreInner π hπ x y := by
  rcases exists_fin_sum_tmul ((interiorTensorPreEquiv π hπ).symm x) with ⟨k₁, e₁, f₁, hx⟩; rcases exists_fin_sum_tmul ((interiorTensorPreEquiv π hπ).symm y) with ⟨k₂, e₂, f₂, hy⟩
  have hcy : c • y = ∑ j, interiorTensorPreEquiv π hπ (e₂ j ⊗ₜ[ℂ] (c • f₂ j)) := by change interiorTensorPreEquiv π hπ (TensorProduct.map LinearMap.id (cstarSmulLM c) ((interiorTensorPreEquiv π hπ).symm y)) = _; rw [hy, map_sum]; rfl
  rw [hcy, show x = ∑ i, interiorTensorPreEquiv π hπ (e₁ i ⊗ₜ[ℂ] f₁ i) by simpa using congrArg (interiorTensorPreEquiv π hπ) hx, show y = ∑ j, interiorTensorPreEquiv π hπ (e₂ j ⊗ₜ[ℂ] f₂ j) by simpa using congrArg (interiorTensorPreEquiv π hπ) hy]
  simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change ⟪f₁ i, π (MulOpposite.unop ⟪e₁ i, e₂ j⟫_Bᵐᵒᵖ) (c • f₂ j)⟫_C = c * ⟪f₁ i, π (MulOpposite.unop ⟪e₁ i, e₂ j⟫_Bᵐᵒᵖ) (f₂ j)⟫_C; rw [adjointable_smul_comm (hπ (MulOpposite.unop ⟪e₁ i, e₂ j⟫_Bᵐᵒᵖ)), CStarModule.inner_op_smul_right]
noncomputable instance : Norm (InteriorTensorPre E F π hπ) where norm x := preNorm (fun u v => interiorPreInner π hπ u v) x
noncomputable instance : SeminormedAddCommGroup (InteriorTensorPre E F π hπ) := SeminormedAddCommGroup.ofCore (preSeminormedSpaceCore (interiorPreInner π hπ) (interiorPreInner_self_nonneg π hπ) (interiorPreInner_star π hπ) (interiorPreInner_csmul π hπ) fun _ => rfl)
noncomputable instance : NormedSpace ℂ (InteriorTensorPre E F π hπ) where norm_smul_le c x := ((preSeminormedSpaceCore (interiorPreInner π hπ) (interiorPreInner_self_nonneg π hπ) (interiorPreInner_star π hπ) (interiorPreInner_csmul π hπ) fun _ => rfl).norm_smul c x).le
end ITInstances
/-- Completed interior tensor product `E ⊗_π F` as a Hilbert C⋆-module over `C`. -/
def InteriorTensor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul C F] [CStarModule C F] (π : B →ₐ[ℂ] (F →L[ℂ] F)) (hπ : ∀ (b : B) (f₁ f₂ : F), ⟪π (star b) f₁, f₂⟫_C = ⟪f₁, π b f₂⟫_C) : Type _ := UniformSpace.Completion (InteriorTensorPre E F π hπ)
section ITCompl
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul C F] [CStarModule C F] (π : B →ₐ[ℂ] (F →L[ℂ] F)) (hπ : ∀ (b : B) (f₁ f₂ : F), ⟪π (star b) f₁, f₂⟫_C = ⟪f₁, π b f₂⟫_C)
/-- Canonical embedding of `InteriorTensorPre` into its completion `InteriorTensor`. -/
noncomputable def toIT (x : InteriorTensorPre E F π hπ) : InteriorTensor E F π hπ := (x : Completion (InteriorTensorPre E F π hπ))
noncomputable instance : NormedAddCommGroup (InteriorTensor E F π hπ) := inferInstanceAs (NormedAddCommGroup (Completion (InteriorTensorPre E F π hπ)))
noncomputable instance : NormedSpace ℂ (InteriorTensor E F π hπ) := inferInstanceAs (NormedSpace ℂ (Completion (InteriorTensorPre E F π hπ)))
noncomputable instance : CompleteSpace (InteriorTensor E F π hπ) := inferInstanceAs (CompleteSpace (Completion (InteriorTensorPre E F π hπ)))
noncomputable instance : SMul C (InteriorTensor E F π hπ) where smul c u := (preBSmulCLM (interiorPreInner π hπ) (interiorPreInner_self_nonneg π hπ) (interiorPreInner_star π hπ) (interiorPreInner_csmul π hπ) (fun _ => rfl) (fun c' x y => map_add (TensorProduct.map LinearMap.id (cstarSmulLM c')) x y) (fun c' z x => map_smul (TensorProduct.map LinearMap.id (cstarSmulLM c')) z x) c).completion u
@[instance_reducible] noncomputable instance : CStarModule C (InteriorTensor E F π hπ) := complCStarModule (interiorPreInner π hπ) (interiorPreInner_self_nonneg π hπ) (interiorPreInner_star π hπ) (interiorPreInner_csmul π hπ) (fun _ => rfl) (fun _ x => ContinuousLinearMap.completion_apply_coe _ x) (fun c => (preBSmulCLM _ _ _ _ _ _ _ c).completion.continuous)
/-- Balancing identity in the completed interior tensor product: `(op b • e) ⊗ₜ f = e ⊗ₜ (π b f)`. -/
theorem interiorTensor_balanced (b : B) (e : E) (f : F) : toIT π hπ (interiorTensorPreEquiv π hπ ((MulOpposite.op b • e) ⊗ₜ[ℂ] f)) = toIT π hπ (interiorTensorPreEquiv π hπ (e ⊗ₜ[ℂ] (π b f))) := by
  rw [← sub_eq_zero, ← CStarModule.inner_self (A := C)]; let x : InteriorTensorPre E F π hπ := interiorTensorPreEquiv π hπ ((MulOpposite.op b • e) ⊗ₜ[ℂ] f); let y : InteriorTensorPre E F π hπ := interiorTensorPreEquiv π hπ (e ⊗ₜ[ℂ] (π b f))
  rw [show toIT π hπ x - toIT π hπ y = toIT π hπ (x - y) from (Completion.coe_sub x y).symm]; change (complInnerSL₁ (interiorPreInner π hπ) _ _ _ _).fromCompletion ((x - y : InteriorTensorPre E F π hπ) : Completion (InteriorTensorPre E F π hπ)) ((x - y : InteriorTensorPre E F π hπ) : Completion (InteriorTensorPre E F π hπ)) = 0
  rw [ContinuousLinearMap.fromCompletion_apply_coe]; change (LinearMap.mkContinuous₂ (interiorPreInner π hπ) 1 _ _).fromCompletion _ = 0; rw [ContinuousLinearMap.fromCompletion_apply_coe]; change interiorPreInner π hπ (x - y) (x - y) = 0
  have hxy : interiorPreInner π hπ x y = interiorPreInner π hπ y y := by change ⟪f, π (MulOpposite.unop ⟪MulOpposite.op b • e, e⟫_Bᵐᵒᵖ) (π b f)⟫_C = ⟪π b f, π (MulOpposite.unop ⟪e, e⟫_Bᵐᵒᵖ) (π b f)⟫_C; rw [CStarModule.inner_op_smul_left, MulOpposite.unop_mul, MulOpposite.unop_star, MulOpposite.unop_op, map_mul, mul_apply_eq_comp, ← hπ, star_star]
  have hyx : interiorPreInner π hπ y x = interiorPreInner π hπ y y := by rw [← interiorPreInner_star π hπ, hxy, interiorPreInner_star π hπ]
  have hxx : interiorPreInner π hπ x x = interiorPreInner π hπ y y := by change ⟪f, π (MulOpposite.unop ⟪MulOpposite.op b • e, MulOpposite.op b • e⟫_Bᵐᵒᵖ) f⟫_C = ⟪π b f, π (MulOpposite.unop ⟪e, e⟫_Bᵐᵒᵖ) (π b f)⟫_C; rw [CStarModule.inner_op_smul_right, CStarModule.inner_op_smul_left, MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_star, MulOpposite.unop_op, mul_assoc, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hπ, star_star]
  simp only [map_sub, LinearMap.sub_apply, hxx, hxy, hyx, sub_self]
end ITCompl
end InteriorTensorSection
/-- Wrapper viewing any `InnerProductSpace ℂ H` as a `CStarModule ℂ` without `SMul ℂᵐᵒᵖ` assumptions. -/
def HilbertCStarCarrier (H : Type*) : Type _ := H
noncomputable instance (H : Type*) [NormedAddCommGroup H] : NormedAddCommGroup (HilbertCStarCarrier H) := inferInstanceAs (NormedAddCommGroup H)
noncomputable instance (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : InnerProductSpace ℂ (HilbertCStarCarrier H) := inferInstanceAs (InnerProductSpace ℂ H)
noncomputable instance (H : Type*) [NormedAddCommGroup H] [CompleteSpace H] : CompleteSpace (HilbertCStarCarrier H) := inferInstanceAs (CompleteSpace H)
noncomputable instance (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : CStarModule ℂ (HilbertCStarCarrier H) :=
  { inner := fun x y => ⟪(show H from x), (show H from y)⟫_ℂ, inner_add_right := fun {x y z} => inner_add_right (show H from x) (show H from y) (show H from z), inner_self_nonneg := fun {x} => by change 0 ≤ ⟪(show H from x), (show H from x)⟫_ℂ; rw [← inner_self_ofReal_re, RCLike.ofReal_nonneg]; exact inner_self_nonneg, inner_self := fun {x} => by have h0 : ⟪(show H from x), (show H from x)⟫_ℂ = 0 ↔ (show H from x) = 0 := inner_self_eq_zero; exact h0, inner_op_smul_right := fun {a x y} => inner_smul_right (show H from x) (show H from y) a, inner_smul_right_complex := fun {z x y} => inner_smul_right (show H from x) (show H from y) z, star_inner := fun x y => inner_conj_symm (show H from y) (show H from x), norm_eq_sqrt_norm_inner_self := fun {x} => by let h0 : ‖(show H from x)‖ ^ 2 = RCLike.re ⟪(show H from x), (show H from x)⟫_ℂ := InnerProductSpace.norm_sq_eq_re_inner (show H from x); change ‖(show H from x)‖ = √‖⟪(show H from x), (show H from x)⟫_ℂ‖; rw [← inner_self_re_eq_norm, ← h0, Real.sqrt_sq (norm_nonneg _)] }
section OfHilbertSpace
variable {B E H : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : B →⋆ₐ[ℂ] (H →L[ℂ] H))
private noncomputable def hilbRep : B →ₐ[ℂ] (HilbertCStarCarrier H →L[ℂ] HilbertCStarCarrier H) := { toFun := fun b => π b, map_one' := π.map_one, map_mul' := π.map_mul, map_zero' := π.map_zero, map_add' := π.map_add, commutes' := π.commutes }
omit [PartialOrder B] [StarOrderedRing B] in private lemma hilbRep_adj (b : B) (f₁ f₂ : HilbertCStarCarrier H) : ⟪hilbRep π (star b) f₁, f₂⟫_ℂ = ⟪f₁, hilbRep π b f₂⟫_ℂ := by let g₁ : H := f₁; let g₂ : H := f₂; have h := ContinuousLinearMap.adjoint_inner_left (π b) g₂ g₁; rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star] at h; exact h
/-- Interior tensor product `E ⊗_π H` specialized to `C = ℂ` and a Hilbert space `H`. -/
def InteriorTensor.ofHilbertSpace : Type _ := InteriorTensor E (HilbertCStarCarrier H) (hilbRep π) (hilbRep_adj π)
noncomputable instance : NormedAddCommGroup (InteriorTensor.ofHilbertSpace (E := E) π) := inferInstanceAs (NormedAddCommGroup (InteriorTensor E (HilbertCStarCarrier H) (hilbRep π) (hilbRep_adj π)))
noncomputable instance : NormedSpace ℂ (InteriorTensor.ofHilbertSpace (E := E) π) := inferInstanceAs (NormedSpace ℂ (InteriorTensor E (HilbertCStarCarrier H) (hilbRep π) (hilbRep_adj π)))
noncomputable instance : CompleteSpace (InteriorTensor.ofHilbertSpace (E := E) π) := inferInstanceAs (CompleteSpace (InteriorTensor E (HilbertCStarCarrier H) (hilbRep π) (hilbRep_adj π)))
noncomputable instance : SMul ℂ (InteriorTensor.ofHilbertSpace (E := E) π) := inferInstanceAs (SMul ℂ (InteriorTensor E (HilbertCStarCarrier H) (hilbRep π) (hilbRep_adj π)))
@[instance_reducible] noncomputable instance : CStarModule ℂ (InteriorTensor.ofHilbertSpace (E := E) π) := inferInstanceAs (CStarModule ℂ (InteriorTensor E (HilbertCStarCarrier H) (hilbRep π) (hilbRep_adj π)))
end OfHilbertSpace
/-- Commutative `B` adapter converting `[CStarModule B E]` into `[CStarModule Bᵐᵒᵖ (OpCStarModule B E)]`. -/
def OpCStarModule (_B E : Type*) : Type _ := E
noncomputable instance (B E : Type*) [NormedAddCommGroup E] : NormedAddCommGroup (OpCStarModule B E) := inferInstanceAs (NormedAddCommGroup E)
noncomputable instance (B E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : NormedSpace ℂ (OpCStarModule B E) := inferInstanceAs (NormedSpace ℂ E)
noncomputable instance (B E : Type*) [SMul B E] : SMul Bᵐᵒᵖ (OpCStarModule B E) where smul b x := (b.unop • (show E from x) : E)
@[instance_reducible] noncomputable instance (B E : Type*) [CommCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E] : CStarModule Bᵐᵒᵖ (OpCStarModule B E) :=
  { inner := fun x y => MulOpposite.op ⟪(show E from x), (show E from y)⟫_B, inner_add_right := fun {x y z} => by change MulOpposite.op ⟪(show E from x), (show E from y) + (show E from z)⟫_B = _; rw [CStarModule.inner_add_right, MulOpposite.op_add], inner_self_nonneg := fun {x} => MulOpposite.op_nonneg.mpr CStarModule.inner_self_nonneg, inner_self := fun {x} => Iff.trans (MulOpposite.op_eq_zero_iff (a := ⟪(show E from x), (show E from x)⟫_B)) (CStarModule.inner_self (A := B) (x := (show E from x))), inner_op_smul_right := fun {b x y} => by change MulOpposite.op ⟪(show E from x), b.unop • (show E from y)⟫_B = _; rw [CStarModule.inner_op_smul_right, MulOpposite.op_mul, mul_comm, MulOpposite.op_unop], inner_smul_right_complex := fun {z x y} => by change MulOpposite.op ⟪(show E from x), z • (show E from y)⟫_B = _; rw [CStarModule.inner_smul_right_complex, MulOpposite.op_smul], star_inner := fun x y => by change star (MulOpposite.op ⟪(show E from x), (show E from y)⟫_B) = _; rw [← MulOpposite.unop_inj, MulOpposite.unop_star, MulOpposite.unop_op, MulOpposite.unop_op, CStarModule.star_inner], norm_eq_sqrt_norm_inner_self := fun {x} => by rw [MulOpposite.norm_op]; exact CStarModule.norm_eq_sqrt_norm_inner_self (A := B) (x := (show E from x)) }

section ComplexGNSAndCorrespondences
open InfoGeometry.OperatorAlgebra.BimoduleCorrespondence
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
private lemma ksgnsPreInner_rid (φ : A →CP ℂ) (u v : A ⊗[ℂ] ℂ) : ⟪(PositiveLinearMap.ofClass φ).toPreGNS (TensorProduct.rid ℂ A u), (PositiveLinearMap.ofClass φ).toPreGNS (TensorProduct.rid ℂ A v)⟫_ℂ = MulOpposite.unop (ksgnsPreInner φ (ksgnsPreEquiv φ u) (ksgnsPreEquiv φ v)) := by
  induction u using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, LinearMap.add_apply, MulOpposite.unop_add, h₁, h₂]
  | tmul a₁ c₁ =>
    induction v using TensorProduct.inductionOn with
    | tmul a₂ c₂ => simp only [TensorProduct.rid_tmul, PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.ofPreGNS_toPreGNS, star_smul, smul_mul_assoc, mul_smul_comm, map_smul, ksgnsPreInner_tmul, MulOpposite.unop_op, smul_eq_mul]; change c₂ * (star c₁ * φ (star a₁ * a₂)) = _; ring
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, MulOpposite.unop_add, h₁, h₂]
/-- Isometric equivalence `KSGNSModule φ ≃ₗᵢ[ℂ] (PositiveLinearMap.ofClass φ).GNS` for `φ : A →CP ℂ`. -/
noncomputable def ksgnsComplexEquivGNS (φ : A →CP ℂ) : KSGNSModule φ ≃ₗᵢ[ℂ] (PositiveLinearMap.ofClass φ).GNS :=
  let f := PositiveLinearMap.ofClass φ
  let preEquiv : KSGNSPre φ ≃ₗᵢ[ℂ] f.PreGNS :=
    { toFun := fun x => f.toPreGNS (TensorProduct.rid ℂ A ((ksgnsPreEquiv φ).symm x)), invFun := fun y => ksgnsPreEquiv φ (f.ofPreGNS y ⊗ₜ[ℂ] (1 : ℂ))
      left_inv := fun x => by obtain ⟨u, rfl⟩ := (ksgnsPreEquiv φ).surjective x; induction u using TensorProduct.inductionOn with | tmul a c => simp [PositiveLinearMap.ofPreGNS_toPreGNS, TensorProduct.smul_tmul, smul_eq_mul] | add u v hu hv => simp only [map_add, TensorProduct.add_tmul] at hu hv ⊢; exact congrArg₂ (· + ·) hu hv
      right_inv := fun _ => by simp, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp
      norm_map' := fun x => by
        have hsq : ‖f.toPreGNS (TensorProduct.rid ℂ A ((ksgnsPreEquiv φ).symm x))‖ ^ 2 = ‖x‖ ^ 2 := by
          have h1 : ((‖f.toPreGNS (TensorProduct.rid ℂ A ((ksgnsPreEquiv φ).symm x))‖ ^ 2 : ℝ) : ℂ) = ⟪f.toPreGNS (TensorProduct.rid ℂ A ((ksgnsPreEquiv φ).symm x)), f.toPreGNS (TensorProduct.rid ℂ A ((ksgnsPreEquiv φ).symm x))⟫_ℂ := by simp [PositiveLinearMap.preGNS_norm_sq]
          rw [ksgnsPreInner_rid] at h1; rw [← show ‖MulOpposite.unop (ksgnsPreInner φ x x)‖ = ‖x‖ ^ 2 by change ‖ksgnsPreInner φ x x‖ = (√‖ksgnsPreInner φ x x‖) ^ 2; rw [Real.sq_sqrt (norm_nonneg _)], ← Complex.ofReal_inj, h1]; exact Complex.eq_coe_norm_of_nonneg (MulOpposite.unop_nonneg.mpr (ksgnsPreInner_self_nonneg φ x))
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by simp)).mp hsq }
  let toCLM : KSGNSModule φ →L[ℂ] f.GNS := preEquiv.toContinuousLinearEquiv.toContinuousLinearMap.completion
  let invCLM : f.GNS →L[ℂ] KSGNSModule φ := preEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.completion
  have hto : ∀ x : KSGNSPre φ, toCLM (toKSGNS φ x) = (preEquiv x : f.GNS) := fun x => ContinuousLinearMap.completion_apply_coe _ x
  have hinv : ∀ y : f.PreGNS, invCLM (y : f.GNS) = toKSGNS φ (preEquiv.symm y) := fun y => ContinuousLinearMap.completion_apply_coe _ y
  { toFun := toCLM, invFun := invCLM, left_inv := ksgns_ind (isClosed_eq (invCLM.continuous.comp toCLM.continuous) continuous_id) fun x => by rw [hto, hinv, LinearIsometryEquiv.symm_apply_apply], right_inv := fun w => Completion.induction_on w (isClosed_eq (toCLM.continuous.comp invCLM.continuous) continuous_id) fun y => by change toCLM (invCLM (y : f.GNS)) = (y : f.GNS); rw [hinv, hto, LinearIsometryEquiv.apply_symm_apply], map_add' := toCLM.map_add, map_smul' := toCLM.map_smul, norm_map' := ksgns_ind (isClosed_eq (continuous_norm.comp toCLM.continuous) continuous_norm) fun x => by change ‖toCLM (toKSGNS φ x)‖ = ‖toKSGNS φ x‖; rw [hto, Completion.norm_coe, preEquiv.norm_map, ksgns_norm_coe] }
private lemma ksgnsComplexEquivGNS_coe (φ : A →CP ℂ) (x : KSGNSPre φ) : ksgnsComplexEquivGNS φ (toKSGNS φ x) = ((PositiveLinearMap.ofClass φ).toPreGNS (TensorProduct.rid ℂ A ((ksgnsPreEquiv φ).symm x)) : (PositiveLinearMap.ofClass φ).GNS) := ContinuousLinearMap.completion_apply_coe _ x
/-- `ksgnsComplexEquivGNS` sends `ksgnsCyclicVector φ` to `GNSMathlibBridge.cyclicVector`. -/
@[simp] theorem ksgnsComplexEquivGNS_cyclicVector (φ : A →CP ℂ) : ksgnsComplexEquivGNS φ (ksgnsCyclicVector φ) = InfoGeometry.OperatorAlgebra.GNSMathlibBridge.cyclicVector (PositiveLinearMap.ofClass φ) := by rw [ksgnsCyclicVector, ksgnsComplexEquivGNS_coe]; simp [InfoGeometry.OperatorAlgebra.GNSMathlibBridge.cyclicVector]
/-- `ksgnsComplexEquivGNS` intertwines `ksgnsLeftRep φ` with Mathlib's `gnsStarAlgHom`. -/
theorem ksgnsComplexEquivGNS_intertwines (φ : A →CP ℂ) (a : A) (z : KSGNSModule φ) : ksgnsComplexEquivGNS φ (ksgnsLeftRep φ a z) = (PositiveLinearMap.ofClass φ).gnsStarAlgHom a (ksgnsComplexEquivGNS φ z) := by
  refine ksgns_ind (isClosed_eq ((ksgnsComplexEquivGNS φ).continuous.comp (ksgnsLeftRep φ a).continuous) (((PositiveLinearMap.ofClass φ).gnsStarAlgHom a).continuous.comp (ksgnsComplexEquivGNS φ).continuous)) (fun x => ?_) z
  obtain ⟨u, rfl⟩ := (ksgnsPreEquiv φ).surjective x; induction u using TensorProduct.inductionOn with
  | tmul a₁ c₁ => dsimp only [Function.comp_apply]; change ksgnsComplexEquivGNS φ (liftKSGNSCLM φ (ksgnsPreLeftCLM φ a) (toKSGNS φ (ksgnsPreEquiv φ (a₁ ⊗ₜ[ℂ] c₁)))) = _; rw [ksgns_compl_coe, ksgnsComplexEquivGNS_coe, ksgnsComplexEquivGNS_coe]; simp [ksgnsPreLeftCLM, PositiveLinearMap.gnsStarAlgHom, PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, PositiveLinearMap.leftMulMapPreGNS]
  | add u v hu hv => dsimp only [Function.comp_apply] at hu hv ⊢; rw [map_add, show toKSGNS φ (ksgnsPreEquiv φ u + ksgnsPreEquiv φ v) = toKSGNS φ (ksgnsPreEquiv φ u) + toKSGNS φ (ksgnsPreEquiv φ v) from Completion.coe_add _ _]; simp only [map_add, hu, hv]
/-- Package `KSGNSModule φ` (`φ : A →CP ℂ`) as a `HilbertCorrespondence A ℂ`. -/
noncomputable def ksgnsHilbertCorrespondence (φ : A →CP ℂ) : HilbertCorrespondence A ℂ :=
  HilbertCorrespondence.mk (KSGNSModule φ) (ksgnsLeftRepComplex φ)
    { toFun := fun c => c.unop • (1 : KSGNSModule φ →L[ℂ] KSGNSModule φ), map_one' := one_smul ℂ _, map_mul' := fun c₁ c₂ => ContinuousLinearMap.ext fun z => by change (c₂.unop * c₁.unop) • z = c₁.unop • (c₂.unop • z); rw [mul_comm, mul_smul], map_zero' := zero_smul ℂ _, map_add' := fun c₁ c₂ => add_smul c₁.unop c₂.unop _, commutes' := fun _ => rfl, map_star' := fun c => by rw [star_smul, star_one, MulOpposite.unop_star] }
    fun a c => ContinuousLinearMap.ext fun z => (ksgnsLeftRepComplex φ a).map_smul c z
/-- Faithful non-homomorphic UCP map `halfSumCP (z₁, z₂) = (z₁ + z₂) / 2 : (ℂ × ℂ) →CP ℂ`. -/
noncomputable def halfSumCP : (ℂ × ℂ) →CP ℂ :=
  let proj1 : (ℂ × ℂ) →⋆ₐ[ℂ] ℂ := { toFun := Prod.fst, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl, map_star' := fun _ => rfl }; let proj2 : (ℂ × ℂ) →⋆ₐ[ℂ] ℂ := { toFun := Prod.snd, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl, map_star' := fun _ => rfl }
  { toFun := fun z => (1 / 2 : ℂ) * (z.1 + z.2), map_add' := fun x y => by simp [mul_add]; ring, map_smul' := fun c x => by simp; ring, map_cstarMatrix_nonneg' := fun k M hM => by have hsum : 0 ≤ (1 / 2 : ℝ) • M.map proj1 + (1 / 2 : ℝ) • M.map proj2 := add_nonneg (smul_nonneg (by positivity) (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' proj1 k M hM)) (smul_nonneg (by positivity) (CompletelyPositiveMapClass.map_cstarMatrix_nonneg' proj2 k M hM)); convert hsum using 1; ext i j; simp only [CStarMatrix.map_apply, CStarMatrix.add_apply, CStarMatrix.smul_apply, Complex.real_smul]; change (1 / 2 : ℂ) * ((M i j).1 + (M i j).2) = ((1 / 2 : ℝ) : ℂ) * (M i j).1 + ((1 / 2 : ℝ) : ℂ) * (M i j).2; push_cast; ring }
/-- `halfSumCP` is unital, faithful, non-homomorphic, and does NOT yield a Morita equivalence. -/
theorem halfSumCP_ksgns_not_morita : halfSumCP 1 = 1 ∧ (∀ z : ℂ × ℂ, 0 ≤ z → halfSumCP z = 0 → z = 0) ∧ (∀ E : CorrespondenceMoritaEquivalence (ℂ × ℂ) ℂ, E.forward ≠ (ksgnsHilbertCorrespondence halfSumCP).toStarAlgCorrespondence) := by
  refine ⟨by change (1 / 2 : ℂ) * ((1 : ℂ) + 1) = 1; norm_num, fun z hz h0 => ?_, fun E hE => ?_⟩
  · have h1 : (0 : ℝ) ≤ z.1.re := (Complex.nonneg_iff.mp hz.1).1; have h2 : (0 : ℝ) ≤ z.2.re := (Complex.nonneg_iff.mp hz.2).1; have hre := congrArg Complex.re h0; change ((1 / 2 : ℂ) * (z.1 + z.2)).re = 0 at hre; rw [show (1 / 2 : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, zero_mul, sub_zero] at hre; have hz1 : z.1.re = 0 := (by linarith); have hz2 : z.2.re = 0 := (by linarith); exact Prod.ext (Complex.ext hz1 (Complex.nonneg_iff.mp hz.1).2.symm) (Complex.ext hz2 (Complex.nonneg_iff.mp hz.2).2.symm)
  · let C := ksgnsHilbertCorrespondence halfSumCP; let P : C.H →L[ℂ] C.H := C.leftRep (1, 0); have hP_mem : P ∈ HilbertLeftCommutant C := fun a => by ext v; change C.leftRep (1, 0) (C.leftRep a v) = C.leftRep a (C.leftRep (1, 0) v); rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_comm]
    obtain ⟨b, hb⟩ := (hilbert_invertible_correspondence_commutant_iso C E hE).surjective ⟨P, hP_mem⟩; let v₀ : C.H := ksgnsCyclicVector halfSumCP; let x : C.H := C.leftRep (1, 0) v₀; let y : C.H := C.leftRep (0, 1) v₀
    have hx_ne : x ≠ 0 := fun hx0 => by have hrec : ⟪v₀, C.leftRep (1, 0) v₀⟫_ℂ = halfSumCP (1, 0) := ksgns_cyclic_recovery_unop halfSumCP (1, 0); rw [show C.leftRep (1, 0) v₀ = 0 from hx0, inner_zero_right] at hrec; change (0 : ℂ) = (1 / 2 : ℂ) * (1 + 0) at hrec; norm_num at hrec
    have hy_ne : y ≠ 0 := fun hy0 => by have hrec : ⟪v₀, C.leftRep (0, 1) v₀⟫_ℂ = halfSumCP (0, 1) := ksgns_cyclic_recovery_unop halfSumCP (0, 1); rw [show C.leftRep (0, 1) v₀ = 0 from hy0, inner_zero_right] at hrec; change (0 : ℂ) = (1 / 2 : ℂ) * (0 + 1) at hrec; norm_num at hrec
    have hx_eq : b.unop • x = x := by have h1 := congrArg (fun T : HilbertLeftCommutant C => T.1 x) hb; change b.unop • x = C.leftRep (1, 0) (C.leftRep (1, 0) v₀) at h1; rwa [← mul_apply_eq_comp, ← map_mul, show ((1, 0) : ℂ × ℂ) * (1, 0) = (1, 0) by ext <;> simp] at h1
    have hy_eq : b.unop • y = 0 := by have h2 := congrArg (fun T : HilbertLeftCommutant C => T.1 y) hb; change b.unop • y = C.leftRep (1, 0) (C.leftRep (0, 1) v₀) at h2; rwa [← mul_apply_eq_comp, ← map_mul, show ((1, 0) : ℂ × ℂ) * (0, 1) = 0 by ext <;> simp, map_zero, zero_apply] at h2
    exact one_ne_zero (((sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, hx_eq, sub_self] : (b.unop - 1) • x = 0)).resolve_right hx_ne))).symm.trans ((smul_eq_zero.mp hy_eq).resolve_right hy_ne))
end ComplexGNSAndCorrespondences
end InteriorTensorAndBridges
section Bucket3Boundaries
/-- Adjointability of a bounded operator between right-`B`-modules (`CStarModule Bᵐᵒᵖ`). -/
def IsAdjointableModuleMap (B : Type*) {E F : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul Bᵐᵒᵖ F] [CStarModule Bᵐᵒᵖ F] (T : E →L[ℂ] F) : Prop := ∃ T_adj : F →L[ℂ] E, ∀ (x : E) (y : F), ⟪T x, y⟫_Bᵐᵒᵖ = ⟪x, T_adj y⟫_Bᵐᵒᵖ
/-- Every operator `ksgnsLeftRep φ a` in the KSGNS representation is adjointable. -/
theorem ksgnsLeftRep_isAdjointable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (φ : A →CP B) (a : A) : IsAdjointableModuleMap B (ksgnsLeftRep φ a) := ⟨ksgnsLeftRep φ (star a), fun x y => by simpa [star_star] using ksgnsLeftRep_adjoint φ (star a) x y⟩
/-- `BUCKET 3` obstruction: bounded `B`-module maps need not admit adjoints (`Mesland 0904.4383` §1.1, e.g. `c₀ ⊂ C(ℕ⁺, ℂ)`). -/
def GeneralAdjointabilityBoundary : Prop := ¬ (∀ {B E : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] (T : E →L[ℂ] E), (∀ (b : Bᵐᵒᵖ) (x : E), T (b • x) = b • T x) → IsAdjointableModuleMap B T)
/-- `BUCKET 3` boundary: Kasparov stabilization `E ⊕ H_B ≅ H_B` as a `Bᵐᵒᵖ`-equivariant unitary (`ℓ²(ℕ, B)` absent in Mathlib; `SeparableSpace E` proxies countable generation when `B` is separable). -/
def KasparovStabilizationBoundary : Prop := ∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], ∃ (H_B : Type) (_ : NormedAddCommGroup H_B) (_ : NormedSpace ℂ H_B) (_ : CompleteSpace H_B) (_ : SMul Bᵐᵒᵖ H_B) (_ : CStarModule Bᵐᵒᵖ H_B), ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E], ∃ e : WithCStarModule Bᵐᵒᵖ (E × H_B) ≃ₗᵢ[ℂ] H_B, (∀ (b : Bᵐᵒᵖ) (x : WithCStarModule Bᵐᵒᵖ (E × H_B)), e (b • x) = b • e x) ∧ (∀ x y : WithCStarModule Bᵐᵒᵖ (E × H_B), ⟪e x, e y⟫_Bᵐᵒᵖ = ⟪x, y⟫_Bᵐᵒᵖ)
/-- `BUCKET 3` boundary: Baaj–Julg bounded transform `b_D = D (1 + D* D)^{-1/2}` for closed densely defined `Bᵐᵒᵖ`-linear regular operators (`Mesland 0904.4383` Def 1.3.1, Thm 1.3.3). -/
def RegularUnboundedModuleOpBoundary : Prop := ∀ {B E : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] (D : E →ₗ.[ℂ] E), Dense (D.domain : Set E) → (∀ (b : Bᵐᵒᵖ) (x : D.domain), ∃ h : b • (x : E) ∈ D.domain, D ⟨b • (x : E), h⟩ = b • D x) → IsClosed { p : E × E | ∃ h : p.1 ∈ D.domain, p.2 = D ⟨p.1, h⟩ } → (∃ D_adj : E →ₗ.[ℂ] E, Dense (D_adj.domain : Set E) ∧ (∀ (x : D.domain) (y : D_adj.domain), ⟪D x, (y : E)⟫_Bᵐᵒᵖ = ⟪(x : E), D_adj y⟫_Bᵐᵒᵖ) ∧ Dense { w : E | ∃ (x : D.domain) (h : D x ∈ D_adj.domain), (x : E) + D_adj ⟨D x, h⟩ = w }) → ∃ (b_D T_adj s : E →L[ℂ] E), (∀ x y, ⟪b_D x, y⟫_Bᵐᵒᵖ = ⟪x, T_adj y⟫_Bᵐᵒᵖ) ∧ ‖b_D‖ ≤ 1 ∧ (∀ x y, ⟪s x, y⟫_Bᵐᵒᵖ = ⟪x, s y⟫_Bᵐᵒᵖ) ∧ s.comp s = 1 - T_adj.comp b_D ∧ DenseRange s ∧ ∀ y : E, ∃ h : s y ∈ D.domain, D ⟨s y, h⟩ = b_D y
end Bucket3Boundaries
