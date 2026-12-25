/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.KillingKostantPart3GeneralAssociative

set_option autoImplicit false

namespace InfoGeometry.Canonical.KillingKostantCayleySiegelBridge

open Matrix
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

section ReductivePairKostant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Spin-embedding term `σ_K(c) := -(2 c_cliff)⁻¹ ∑_{p,q ∈ 𝔭} f_{cpq} γᵖ γ^q` for `c ∈ 𝔨`. -/
def kostantSpinK (κ : ι → ℝ) (c_cliff : ℝ) (γ : ι → A) (f : ι → ι → ι → ℝ)
    (isK : ι → Prop) [DecidablePred isK] (c : ι) : A :=
  if isK c then
    -(2 * c_cliff)⁻¹ • ∑ a : ι, ∑ b : ι,
      if ¬isK a ∧ ¬isK b then f c a b • (kostantGammaDual κ γ a * kostantGammaDual κ γ b) else 0
  else 0

/-- Relative Kostant cubic Dirac operator `D(𝔤, 𝔨) = ∑_{p ∈ 𝔭} e_p γᵖ - (6 c_cliff)⁻¹ ∑_{p,q,r ∈ 𝔭} f_{pqr} γᵖ γ^q γʳ`. -/
def kostantRelDirac (κ : ι → ℝ) (c_cliff : ℝ) (e γ : ι → A) (f : ι → ι → ι → ℝ)
    (isK : ι → Prop) [DecidablePred isK] : A :=
  kostantLinear κ (fun a => if isK a then 0 else e a) γ +
    kostantCubic κ c_cliff γ (fun a b c => if ¬isK a ∧ ¬isK b ∧ ¬isK c then f a b c else 0)

/-- Diagonal Casimir `C_𝔨^Δ = ∑_{c ∈ 𝔨} (κ c)⁻¹ (e_c + σ_K(c))²`. -/
def kostantCasimirKDiag (κ : ι → ℝ) (c_cliff : ℝ) (e γ : ι → A) (f : ι → ι → ι → ℝ)
    (isK : ι → Prop) [DecidablePred isK] : A :=
  ∑ c : ι, if isK c then
    (κ c)⁻¹ • ((e c + kostantSpinK κ c_cliff γ f isK c) * (e c + kostantSpinK κ c_cliff γ f isK c))
  else 0

/-- Symmetric-pair specialization `(𝔤, 𝔨)` (`[𝔨, 𝔨] ⊂ 𝔨`, `[𝔨, 𝔭] ⊂ 𝔭`, `[𝔭, 𝔭] ⊂ 𝔨`):
when `f_{pqr} = 0` on `𝔭³`, the relative Kostant Dirac operator `D(𝔤, 𝔨) = ∑_{p ∈ 𝔭} e_p γᵖ` satisfies
`D(𝔤, 𝔨)² = (c_cliff / 2) • (C_𝔤 - C_𝔨^Δ + C_{σ_K})`. -/
theorem kostant_symmetric_pair_dirac_sq (κ : ι → ℝ) (hκ : ∀ a, κ a ≠ 0) (c_cliff : ℝ) (hc : c_cliff ≠ 0)
    (e γ : ι → A) (f : ι → ι → ι → ℝ)
    (isK : ι → Prop) [DecidablePred isK]
    (h_comm : ∀ a b, e a * γ b = γ b * e a)
    (h_lie : ∀ a b, e a * e b - e b * e a = ∑ c, (κ c)⁻¹ • (f a b c • e c))
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ a) • (1 : A) else 0)
    (h_symm : ∀ a b c, ¬isK a → ¬isK b → ¬isK c → f a b c = 0)
    (h_anti12 : ∀ a b c, f b a c = -f a b c)
    (h_anti23 : ∀ a b c, f a c b = -f a b c) :
    let eP : ι → A := fun a => if isK a then 0 else e a
    let C_spinK : A := ∑ c : ι, if isK c then
      (κ c)⁻¹ • (kostantSpinK κ c_cliff γ f isK c * kostantSpinK κ c_cliff γ f isK c) else 0
    kostantRelDirac κ c_cliff e γ f isK * kostantRelDirac κ c_cliff e γ f isK =
      (c_cliff / 2) • (kostantCasimir κ e - kostantCasimirKDiag κ c_cliff e γ f isK + C_spinK) := by
  intro eP C_spinK
  have hcubic0 : kostantCubic κ c_cliff γ
      (fun a b c => if ¬isK a ∧ ¬isK b ∧ ¬isK c then f a b c else 0) = 0 := by
    unfold kostantCubic
    have hz : (∑ a : ι, ∑ b : ι, ∑ c : ι,
        (if ¬isK a ∧ ¬isK b ∧ ¬isK c then f a b c else 0) •
          (kostantGammaDual κ γ a * kostantGammaDual κ γ b * kostantGammaDual κ γ c)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => ?_
      split_ifs with h
      · rw [h_symm a b c h.1 h.2.1 h.2.2, zero_smul]
      · simp
    rw [hz, smul_zero]
  have hrel : kostantRelDirac κ c_cliff e γ f isK = kostantLinear κ eP γ := by
    unfold kostantRelDirac
    rw [hcubic0, add_zero]
  rw [hrel]
  have heP_comm : ∀ a b, eP a * γ b = γ b * eP a := fun a b => by
    dsimp [eP]; split_ifs
    · simp
    · exact h_comm a b
  have hL2 := kostantLinear_sq κ hκ c_cliff eP γ heP_comm h_cliff
  have hL1 : kostantLinear κ eP γ * kostantLinear κ eP γ =
      (c_cliff / 2) • kostantCasimir κ eP +
        (1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
          (eP a * eP b - eP b * eP a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) := by
    have h := congrArg ((1 / 2 : ℝ) • ·) hL2
    rw [smul_smul, smul_add, smul_smul] at h
    norm_num at h
    have h2 : (1 / 2 : ℝ) * c_cliff = c_cliff / 2 := by ring
    rwa [h2] at h
  have hcomm_K : (1 / 2 : ℝ) • ∑ a : ι, ∑ b : ι,
      (eP a * eP b - eP b * eP a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) =
      -(c_cliff) • ∑ c : ι, if isK c then
        (κ c)⁻¹ • (e c * kostantSpinK κ c_cliff γ f isK c) else 0 := by
    have hterm : ∀ a b : ι,
        (eP a * eP b - eP b * eP a) * (kostantGammaDual κ γ a * kostantGammaDual κ γ b) =
          if ¬isK a ∧ ¬isK b then
            ∑ c : ι, if isK c then
              (κ c)⁻¹ • (f c a b • (e c * (kostantGammaDual κ γ a * kostantGammaDual κ γ b)))
            else 0
          else 0 := by
      intro a b
      by_cases ha : isK a
      · simp [eP, ha]
      · by_cases hb : isK b
        · simp [eP, ha, hb]
        · simp only [eP, ha, hb, ite_false, not_false_eq_true, and_self, ite_true]
          rw [h_lie a b, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with hcK
          · rw [smul_mul_assoc, smul_mul_assoc,
              f_cycle f h_anti12 h_anti23 c a b]
          · rw [h_symm a b c ha hb hcK, zero_smul, smul_zero, zero_mul]
    simp_rw [hterm]
    have hswap : (∑ a : ι, ∑ b : ι,
        if ¬isK a ∧ ¬isK b then
          ∑ c : ι, if isK c then
            (κ c)⁻¹ • (f c a b • (e c * (kostantGammaDual κ γ a * kostantGammaDual κ γ b)))
          else 0
        else 0) =
        ∑ c : ι, if isK c then (κ c)⁻¹ • (e c * ∑ a : ι, ∑ b : ι,
          if ¬isK a ∧ ¬isK b then f c a b • (kostantGammaDual κ γ a * kostantGammaDual κ γ b)
          else 0) else 0 := by
      have hite : ∀ a b : ι,
          (if ¬isK a ∧ ¬isK b then
            ∑ c : ι, if isK c then
              (κ c)⁻¹ • (f c a b • (e c * (kostantGammaDual κ γ a * kostantGammaDual κ γ b)))
            else 0
          else 0) =
            ∑ c : ι, if isK c then (κ c)⁻¹ • (e c *
              (if ¬isK a ∧ ¬isK b then
                f c a b • (kostantGammaDual κ γ a * kostantGammaDual κ γ b) else 0)) else 0 := by
        intro a b
        split_ifs with hab
        · refine Finset.sum_congr rfl fun c _ => ?_
          split_ifs with hcK
          · rw [mul_smul_comm]
          · rfl
        · symm
          refine Finset.sum_eq_zero fun c _ => ?_
          split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs with hcK
      · simp_rw [← Finset.smul_sum]
        congr 1
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      · simp
    rw [hswap, Finset.smul_sum]
    conv_rhs => rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hcK
    · unfold kostantSpinK
      rw [if_pos hcK, mul_smul_comm, smul_smul, smul_smul, smul_smul]
      congr 1
      field_simp [hc]
    · simp
  have hcas_split : kostantCasimir κ e - kostantCasimirKDiag κ c_cliff e γ f isK + C_spinK =
      kostantCasimir κ eP - (2 : ℝ) • ∑ c : ι, if isK c then
        (κ c)⁻¹ • (e c * kostantSpinK κ c_cliff γ f isK c) else 0 := by
    have hK_comm : ∀ c : ι, isK c → e c * kostantSpinK κ c_cliff γ f isK c =
        kostantSpinK κ c_cliff γ f isK c * e c := by
      intro c hcK
      unfold kostantSpinK
      rw [if_pos hcK, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [mul_smul_comm, smul_mul_assoc]
        congr 1
        calc e c * (kostantGammaDual κ γ a * kostantGammaDual κ γ b)
            = (e c * kostantGammaDual κ γ a) * kostantGammaDual κ γ b := by noncomm_ring
          _ = (kostantGammaDual κ γ a * e c) * kostantGammaDual κ γ b := by
                rw [e_comm_gammaDual κ e γ h_comm c a]
          _ = kostantGammaDual κ γ a * (e c * kostantGammaDual κ γ b) := by noncomm_ring
          _ = kostantGammaDual κ γ a * (kostantGammaDual κ γ b * e c) := by
                rw [e_comm_gammaDual κ e γ h_comm c b]
          _ = (kostantGammaDual κ γ a * kostantGammaDual κ γ b) * e c := by noncomm_ring
      · simp
    unfold kostantCasimir kostantCasimirKDiag
    dsimp [C_spinK, eP]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hcK
    · have hc_comm := hK_comm c hcK
      have hexp : (e c + kostantSpinK κ c_cliff γ f isK c) *
            (e c + kostantSpinK κ c_cliff γ f isK c) =
          e c * e c + (2 : ℝ) • (e c * kostantSpinK κ c_cliff γ f isK c) +
            kostantSpinK κ c_cliff γ f isK c * kostantSpinK κ c_cliff γ f isK c := by
        calc (e c + kostantSpinK κ c_cliff γ f isK c) *
              (e c + kostantSpinK κ c_cliff γ f isK c)
            = e c * e c + (e c * kostantSpinK κ c_cliff γ f isK c +
                kostantSpinK κ c_cliff γ f isK c * e c) +
                kostantSpinK κ c_cliff γ f isK c * kostantSpinK κ c_cliff γ f isK c := by
                  noncomm_ring
          _ = e c * e c + (2 : ℝ) • (e c * kostantSpinK κ c_cliff γ f isK c) +
                kostantSpinK κ c_cliff γ f isK c * kostantSpinK κ c_cliff γ f isK c := by
                  rw [← hc_comm, two_smul]
      rw [hexp, smul_add, smul_add, smul_comm (κ c)⁻¹ (2 : ℝ)]
      simp only [zero_mul, smul_zero, zero_sub]
      abel
    · simp
  rw [hL1, hcomm_K, hcas_split, smul_sub, smul_smul, neg_smul]
  have hc2 : (c_cliff / 2) * (2 : ℝ) = c_cliff := by ring
  rw [hc2]
  abel

end ReductivePairKostant

section KostantMatrixWitnesses

/-- Concrete `su(2)` Kostant matrix witness in `M₂(ℂ) ⊗ M₂(ℂ) ≅ M₄(ℂ)` (tensor basis
represented by Kronecker products `e_a ⊗ 1` and `1 ⊗ γ_a`) with `κ = (-2, -2, -2)` and
`c_cliff = 2`: `D_K² = (1/2) • 1` (`C_𝔤 = 3/8`, `‖ρ_𝔤‖² = 1/8`). -/
private def kron2 {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

private lemma kron2_mul {R : Type*} [CommRing R] (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    kron2 A₁ B₁ * kron2 A₂ B₂ = kron2 (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kron2, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ x : Fin 2, ∑ y : Fin 2, (A₁ i₁ x * B₁ i₂ y) * (A₂ x j₁ * B₂ y j₂)
      = (∑ x : Fin 2, A₁ i₁ x * A₂ x j₁) * (∑ y : Fin 2, B₁ i₂ y * B₂ y j₂) := by
          simp [Fin.sum_univ_two]; ring

private def su2T (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | 0 => !![0, -Complex.I / 2; -Complex.I / 2, 0]
  | 1 => !![0, -1 / 2; 1 / 2, 0]
  | 2 => !![-Complex.I / 2, 0; 0, Complex.I / 2]

private def su2Gam2 (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt 2 : ℂ) • match a with
  | 0 => !![0, Complex.I; Complex.I, 0]
  | 1 => !![0, 1; -1, 0]
  | 2 => !![Complex.I, 0; 0, -Complex.I]

private def su2Kappa (_ : Fin 3) : ℝ := -2

private def eps3Int (a b c : Fin 3) : ℤ :=
  if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
  else if (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (2, 1, 0) ∨ (a, b, c) = (0, 2, 1) then -1
  else 0

private theorem eps3Int_jacobi : ∀ x y z w : Fin 3,
    (eps3Int x y 0 * eps3Int 0 z w + eps3Int y z 0 * eps3Int 0 x w + eps3Int z x 0 * eps3Int 0 y w) +
    (eps3Int x y 1 * eps3Int 1 z w + eps3Int y z 1 * eps3Int 1 x w + eps3Int z x 1 * eps3Int 1 y w) +
    (eps3Int x y 2 * eps3Int 2 z w + eps3Int y z 2 * eps3Int 2 x w + eps3Int z x 2 * eps3Int 2 y w) = 0 := by
  decide

private def su2F (a b c : Fin 3) : ℝ :=
  (-2 : ℝ) * (eps3Int a b c : ℝ)

theorem su2_kostant_matrix_witness :
    let e : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun a => kron2 (su2T a) 1
    let γ : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun a => kron2 1 (su2Gam2 a)
    kostantDirac su2Kappa 2 e γ su2F * kostantDirac su2Kappa 2 e γ su2F =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  intro e γ
  have hκ : ∀ a : Fin 3, su2Kappa a ≠ 0 := fun _ => by simp [su2Kappa]
  have hcomm : ∀ a b : Fin 3, e a * γ b = γ b * e a := fun a b => by
    dsimp [e, γ]
    rw [kron2_mul, kron2_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hlie : ∀ a b : Fin 3, e a * e b - e b * e a =
      ∑ c : Fin 3, (su2Kappa c)⁻¹ • (su2F a b c • e c) := by
    intro a b
    have h2 : ∀ a b : Fin 3, su2T a * su2T b - su2T b * su2T a =
        ∑ c : Fin 3, ((su2Kappa c)⁻¹ * su2F a b c) • su2T c := by
      intro x y
      fin_cases x <;> fin_cases y <;>
        ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [su2T, su2Kappa, su2F, eps3Int, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    dsimp [e]
    rw [kron2_mul, kron2_mul, Matrix.mul_one]
    have hsub : kron2 (su2T a * su2T b) 1 - kron2 (su2T b * su2T a) 1 =
        kron2 (su2T a * su2T b - su2T b * su2T a) 1 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [kron2]; ring
    rw [hsub, h2 a b]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [kron2, Fin.sum_univ_three, Matrix.smul_apply, Complex.real_smul]
    ring
  have hcliff : ∀ a b : Fin 3, γ a * γ b + γ b * γ a =
      if a = b then (2 * su2Kappa a) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else 0 := by
    intro a b
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : ∀ x y : Fin 3, su2Gam2 x * su2Gam2 y + su2Gam2 y * su2Gam2 x =
        if x = y then ((2 * su2Kappa x : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
      intro x y
      fin_cases x <;> fin_cases y <;>
        ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [su2Gam2, su2Kappa, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two,
          Matrix.vecHead, Matrix.vecTail] <;>
        ring_nf <;> simp [Complex.I_sq, show (Real.sqrt 2 : ℂ) ^ 2 = 2 by rw [sq, hsq2]] <;>
        norm_num
    dsimp [γ]
    rw [kron2_mul, kron2_mul, Matrix.one_mul]
    have hadd : kron2 1 (su2Gam2 a * su2Gam2 b) + kron2 1 (su2Gam2 b * su2Gam2 a) =
        kron2 1 (su2Gam2 a * su2Gam2 b + su2Gam2 b * su2Gam2 a) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [kron2]; ring
    rw [hadd, h2 a b]
    split_ifs
    · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
        simp [kron2, Matrix.one_apply, Matrix.smul_apply, Complex.real_smul, h1, h2]
    · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [kron2]
  have ha12 : ∀ a b c : Fin 3, su2F b a c = -su2F a b c := by
    have h : ∀ a b c : Fin 3, eps3Int b a c = -eps3Int a b c := by decide
    intro a b c; simp [su2F, h a b c]
  have ha23 : ∀ a b c : Fin 3, su2F a c b = -su2F a b c := by
    have h : ∀ a b c : Fin 3, eps3Int a c b = -eps3Int a b c := by decide
    intro a b c; simp [su2F, h a b c]
  have hjac : ∀ a b c d : Fin 3, ∑ x : Fin 3,
      (su2Kappa x)⁻¹ * (su2F a b x * su2F x c d + su2F b c x * su2F x a d +
        su2F c a x * su2F x b d) = 0 := by
    intro a b c d
    have hsum : ∑ x : Fin 3, (su2Kappa x)⁻¹ *
        (su2F a b x * su2F x c d + su2F b c x * su2F x a d + su2F c a x * su2F x b d) =
        (-2 : ℝ)⁻¹ * 4 *
        (((eps3Int a b 0 * eps3Int 0 c d + eps3Int b c 0 * eps3Int 0 a d + eps3Int c a 0 * eps3Int 0 b d) +
          (eps3Int a b 1 * eps3Int 1 c d + eps3Int b c 1 * eps3Int 1 a d + eps3Int c a 1 * eps3Int 1 b d) +
          (eps3Int a b 2 * eps3Int 2 c d + eps3Int b c 2 * eps3Int 2 a d + eps3Int c a 2 * eps3Int 2 b d) : ℤ) : ℝ) := by
      simp only [Fin.sum_univ_three, su2Kappa, su2F]; push_cast; ring
    rw [hsum, show (((eps3Int a b 0 * eps3Int 0 c d + eps3Int b c 0 * eps3Int 0 a d +
          eps3Int c a 0 * eps3Int 0 b d) +
          (eps3Int a b 1 * eps3Int 1 c d + eps3Int b c 1 * eps3Int 1 a d +
            eps3Int c a 1 * eps3Int 1 b d) +
          (eps3Int a b 2 * eps3Int 2 c d + eps3Int b c 2 * eps3Int 2 a d +
            eps3Int c a 2 * eps3Int 2 b d) : ℤ) : ℝ) = 0 from by exact_mod_cast eps3Int_jacobi a b c d,
      mul_zero]
  have hmain := kostant_dirac_sq_ccliff_two su2Kappa hκ e γ su2F hcomm hlie hcliff ha12 ha23 hjac
  have hcas : kostantCasimir su2Kappa e =
      (3 / 8 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    have h2cas : ∑ a : Fin 3, (su2Kappa a)⁻¹ • (su2T a * su2T a) =
        ((3 / 8 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [su2Kappa, su2T, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.smul_apply, Complex.real_smul] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    unfold kostantCasimir
    dsimp [e]
    have hrew : ∀ a : Fin 3, (su2Kappa a)⁻¹ • (kron2 (su2T a) 1 * kron2 (su2T a) 1) =
        kron2 ((su2Kappa a)⁻¹ • (su2T a * su2T a)) 1 := by
      intro a
      rw [kron2_mul, Matrix.mul_one]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [kron2, Matrix.smul_apply, Complex.real_smul]
      ring
    simp_rw [hrew]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have h2ij := congrFun (congrFun h2cas i₁) j₁
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_three] at h2ij
    simp only [Matrix.sum_apply, kron2, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      Complex.real_smul, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ← Finset.sum_mul,
      Fin.sum_univ_three]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2] at h2ij ⊢
    · exact h2ij
    · exact h2ij
  have hfsq : kostantStructureSqSum su2Kappa su2F = -3 := by
    simp [kostantStructureSqSum, su2Kappa, su2F, eps3Int, Fin.sum_univ_three]
    norm_num
  rw [hmain, hcas, hfsq, ← add_smul]
  congr 1
  norm_num

/-- Concrete real `sl₂(ℝ)` Kostant matrix witness in `M₂(ℝ) ⊗ M₂(ℝ)` using the exact
`κ = (8, 8, -8)` Killing–Krein basis `{sl2H, sl2E, sl2K}` and `c_cliff = 1 / 4`
(rational `M₄(ℝ)` realization): `D_K² = (1/8) • C_𝔤 + (1/64) • 1 = (1/4) • 1`. -/
private def sl2Basis (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  match a with
  | 0 => sl2H
  | 1 => sl2E
  | 2 => sl2K

private def sl2Kappa (a : Fin 3) : ℝ :=
  match a with
  | 0 => 8
  | 1 => 8
  | 2 => -8

private def sl2F (a b c : Fin 3) : ℝ :=
  (-16 : ℝ) *
    (if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
     else if (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (2, 1, 0) ∨ (a, b, c) = (0, 2, 1) then -1
     else 0)

set_option maxHeartbeats 400000 in
theorem sl2_kostant_matrix_witness :
    let e : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun a => kron2 (sl2Basis a) 1
    let γ : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun a => kron2 1 (sl2Basis a)
    kostantDirac sl2Kappa (1 / 4) e γ sl2F * kostantDirac sl2Kappa (1 / 4) e γ sl2F =
      (1 / 8 : ℝ) • kostantCasimir sl2Kappa e +
        (1 / 64 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) ∧
    kostantCasimir sl2Kappa e =
      (3 / 8 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
  intro e γ
  have hκ : ∀ a : Fin 3, sl2Kappa a ≠ 0 := fun a => by fin_cases a <;> norm_num [sl2Kappa]
  have hcomm : ∀ a b : Fin 3, e a * γ b = γ b * e a := fun a b => by
    dsimp [e, γ]
    rw [kron2_mul, kron2_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hlie : ∀ a b : Fin 3, e a * e b - e b * e a =
      ∑ c : Fin 3, (sl2Kappa c)⁻¹ • (sl2F a b c • e c) := by
    intro a b
    have h2 : ∀ x y : Fin 3, sl2Basis x * sl2Basis y - sl2Basis y * sl2Basis x =
        ∑ c : Fin 3, ((sl2Kappa c)⁻¹ * sl2F x y c) • sl2Basis c := by
      intro x y
      fin_cases x <;> fin_cases y <;>
        ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [sl2Basis, sl2H, sl2E, sl2K, sl2Kappa, sl2F, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail] <;> norm_num
    dsimp [e]
    rw [kron2_mul, kron2_mul, Matrix.mul_one]
    have hsub : kron2 (sl2Basis a * sl2Basis b) 1 - kron2 (sl2Basis b * sl2Basis a) 1 =
        kron2 (sl2Basis a * sl2Basis b - sl2Basis b * sl2Basis a) 1 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [kron2]; ring
    rw [hsub, h2 a b]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [kron2, Fin.sum_univ_three, Matrix.smul_apply]
    ring
  have hcliff : ∀ a b : Fin 3, γ a * γ b + γ b * γ a =
      if a = b then ((1 / 4 : ℝ) * sl2Kappa a) •
        (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) else 0 := by
    intro a b
    have h2 : ∀ x y : Fin 3, sl2Basis x * sl2Basis y + sl2Basis y * sl2Basis x =
        if x = y then ((1 / 4 : ℝ) * sl2Kappa x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0 := by
      intro x y
      fin_cases x <;> fin_cases y <;>
        ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [sl2Basis, sl2H, sl2E, sl2K, sl2Kappa, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    dsimp [γ]
    rw [kron2_mul, kron2_mul, Matrix.one_mul]
    have hadd : kron2 1 (sl2Basis a * sl2Basis b) + kron2 1 (sl2Basis b * sl2Basis a) =
        kron2 1 (sl2Basis a * sl2Basis b + sl2Basis b * sl2Basis a) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [kron2]; ring
    rw [hadd, h2 a b]
    split_ifs
    · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
        simp [kron2, Matrix.one_apply, Matrix.smul_apply, h1, h2]
    · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [kron2]
  have ha12 : ∀ a b c : Fin 3, sl2F b a c = -sl2F a b c := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [sl2F] <;> norm_num
  have ha23 : ∀ a b c : Fin 3, sl2F a c b = -sl2F a b c := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [sl2F] <;> norm_num
  have hjac : ∀ a b c d : Fin 3, ∑ x : Fin 3,
      (sl2Kappa x)⁻¹ * (sl2F a b x * sl2F x c d + sl2F b c x * sl2F x a d +
        sl2F c a x * sl2F x b d) = 0 := by
    intro a b c d
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [sl2Kappa, sl2F, Fin.sum_univ_three] <;> norm_num
  have hmain := kostant_dirac_sq sl2Kappa hκ (1 / 4) (by norm_num) e γ sl2F
    hcomm hlie hcliff ha12 ha23 hjac
  have hfsq : kostantStructureSqSum sl2Kappa sl2F = -3 := by
    simp [kostantStructureSqSum, sl2Kappa, sl2F, Fin.sum_univ_three]
    norm_num
  have hcas : kostantCasimir sl2Kappa e =
      (3 / 8 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    have h2cas : ∑ a : Fin 3, (sl2Kappa a)⁻¹ • (sl2Basis a * sl2Basis a) =
        (3 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sl2Kappa, sl2Basis, sl2H, sl2E, sl2K, Fin.sum_univ_three, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
    unfold kostantCasimir
    dsimp [e]
    have hrew : ∀ a : Fin 3, (sl2Kappa a)⁻¹ • (kron2 (sl2Basis a) 1 * kron2 (sl2Basis a) 1) =
        kron2 ((sl2Kappa a)⁻¹ • (sl2Basis a * sl2Basis a)) 1 := by
      intro a
      rw [kron2_mul, Matrix.mul_one]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp [kron2, Matrix.smul_apply, mul_assoc]
    simp_rw [hrew]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have h2ij := congrFun (congrFun h2cas i₁) j₁
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h2ij
    simp only [Matrix.sum_apply, kron2, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_mul]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2] at h2ij ⊢
    · exact h2ij
    · exact h2ij
  rw [hfsq] at hmain
  norm_num at hmain
  exact ⟨hmain, hcas⟩

/-- Cross-lane bridge to `CuntzO2SplitClifford55CARTower`: `Cl(5, 5)` maps faithfully into
`M₃₂(ℝ)` (`cl55EquivMat32`) and carries any Kostant Clifford tower into the Cuntz `O₂`
CAR algebra (`complexStarClifford55Hom`). -/
theorem cuntz_clifford55_kostant_bridge
    (x y : InfoGeometry.Algebra.BrauerWallPeriodicity.ClPQ 5 5) :
    InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower.complexStarClifford55Hom (x * y) =
      InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower.complexStarClifford55Hom x *
        InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower.complexStarClifford55Hom y ∧
    InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower.cl55EquivMat32 (x * y) =
      InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower.cl55EquivMat32 x *
        InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower.cl55EquivMat32 y :=
  ⟨map_mul _ x y, map_mul _ x y⟩

end KostantMatrixWitnesses

section OrthosymplecticSuperKostant

open InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian

variable {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Super-Kostant linear operator `L_super = ∑_{a ∈ 𝔤₀} eₐ γᵃ + ∑_{r ∈ 𝔤₁} qᵣ wʳ`. -/
def superKostantLinear (κ₀ : ι₀ → ℝ) (κ₁inv : ι₁ → ι₁ → ℝ)
    (e γ : ι₀ → A) (q w : ι₁ → A) : A :=
  kostantLinear κ₀ e γ + ∑ r : ι₁, q r * (∑ s : ι₁, κ₁inv r s • w s)

/-- Super-Kostant quadratic Casimir `C₀ - C₁` for a Lie superalgebra `𝔤 = 𝔤₀ ⊕ 𝔤₁`. -/
def superKostantCasimir (κ₀ : ι₀ → ℝ) (κ₁inv : ι₁ → ι₁ → ℝ)
    (e : ι₀ → A) (q : ι₁ → A) : A :=
  kostantCasimir κ₀ e + ∑ r : ι₁, ∑ s : ι₁, κ₁inv r s • (q r * q s)

/-- **Orthosymplectic `osp(2N|2B)` Super-Kostant Linear Square Identity:**
separating the quadratic super-Casimir `C₀ - C₁` from the even (`[eₐ, e_b] γᵃ γᵇ`),
mixed (`[eₐ, qᵣ] γᵃ wʳ`), and odd (`{qᵣ, q_s} wʳ w^s`) torsion brackets cancelled by the
super-cubic operator `-(6 c_cliff)⁻¹ ∑ f₀₀₀ γγγ + (2 c_cliff)⁻¹ ∑ f₀₁₁ γww`. -/
theorem superKostantLinear_sq (κ₀ : ι₀ → ℝ) (hκ₀ : ∀ a, κ₀ a ≠ 0)
    (κ₁inv : ι₁ → ι₁ → ℝ)
    (c_cliff : ℝ) (e γ : ι₀ → A) (q w : ι₁ → A)
    (h_eγ : ∀ a b, e a * γ b = γ b * e a)
    (h_ew : ∀ a r, e a * w r = w r * e a)
    (h_qw : ∀ r s, q r * w s = w s * q r)
    (h_qγ : ∀ r a, q r * γ a = -(γ a * q r))
    (h_γw : ∀ a r, γ a * w r = w r * γ a)
    (h_cliff : ∀ a b, γ a * γ b + γ b * γ a = if a = b then (c_cliff * κ₀ a) • (1 : A) else 0)
    (h_weyl : ∀ r s,
      (∑ u : ι₁, κ₁inv r u • w u) * (∑ v : ι₁, κ₁inv s v • w v) -
      (∑ v : ι₁, κ₁inv s v • w v) * (∑ u : ι₁, κ₁inv r u • w u) =
        (c_cliff * κ₁inv r s) • (1 : A)) :
    let wD : ι₁ → A := fun r => ∑ s : ι₁, κ₁inv r s • w s
    let γD := kostantGammaDual κ₀ γ
    (2 : ℝ) • (superKostantLinear κ₀ κ₁inv e γ q w * superKostantLinear κ₀ κ₁inv e γ q w) =
      c_cliff • superKostantCasimir κ₀ κ₁inv e q +
        ∑ a : ι₀, ∑ b : ι₀, (e a * e b - e b * e a) * (γD a * γD b) -
        (2 : ℝ) • ∑ a : ι₀, ∑ r : ι₁, (e a * q r - q r * e a) * (γD a * wD r) +
        ∑ r : ι₁, ∑ s : ι₁, (q r * q s + q s * q r) * (wD s * wD r) := by
  intro wD γD
  have hL0 := kostantLinear_sq κ₀ hκ₀ c_cliff e γ h_eγ h_cliff
  have h_qwD : ∀ r s, q r * wD s = wD s * q r := fun r s => by
    dsimp [wD]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, h_qw r u]
  have h_ewD : ∀ a r, e a * wD r = wD r * e a := fun a r => by
    dsimp [wD]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, h_ew a u]
  have h_γDwD : ∀ a r, γD a * wD r = wD r * γD a := fun a r => by
    dsimp [γD, kostantGammaDual, wD]
    rw [smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, h_γw a u]
  have h_qγD : ∀ r a, q r * γD a = -(γD a * q r) := fun r a => by
    dsimp [γD, kostantGammaDual]
    rw [mul_smul_comm, smul_mul_assoc, h_qγ r a, smul_neg]
  have hcross : kostantLinear κ₀ e γ * (∑ r : ι₁, q r * wD r) +
      (∑ r : ι₁, q r * wD r) * kostantLinear κ₀ e γ =
      -(∑ a : ι₀, ∑ r : ι₁, (e a * q r - q r * e a) * (γD a * wD r)) := by
    unfold kostantLinear
    change (∑ a : ι₀, e a * γD a) * (∑ r : ι₁, q r * wD r) +
        (∑ r : ι₁, q r * wD r) * (∑ a : ι₀, e a * γD a) = _
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h_γDq : γD a * q r = -(q r * γD a) := by rw [h_qγD r a, neg_neg]
    calc (e a * γD a) * (q r * wD r) + (q r * wD r) * (e a * γD a)
        = e a * (γD a * q r) * wD r + q r * (wD r * e a) * γD a := by noncomm_ring
      _ = -(e a * (q r * γD a) * wD r) + q r * (e a * wD r) * γD a := by
            rw [h_γDq, ← h_ewD a r]; noncomm_ring
      _ = -(e a * q r) * (γD a * wD r) + (q r * e a) * (wD r * γD a) := by noncomm_ring
      _ = -((e a * q r - q r * e a) * (γD a * wD r)) := by
            rw [h_γDwD a r]; noncomm_ring
  have hL1_sq : (2 : ℝ) • ((∑ r : ι₁, q r * wD r) * (∑ r : ι₁, q r * wD r)) =
      c_cliff • (∑ r : ι₁, ∑ s : ι₁, κ₁inv r s • (q r * q s)) +
        ∑ r : ι₁, ∑ s : ι₁, (q r * q s + q s * q r) * (wD s * wD r) := by
    have hL1 : (∑ r : ι₁, q r * wD r) * (∑ r : ι₁, q r * wD r) =
        ∑ r : ι₁, ∑ s : ι₁, (q r * q s) * (wD r * wD s) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      calc (q r * wD r) * (q s * wD s) = q r * (wD r * q s) * wD s := by noncomm_ring
        _ = q r * (q s * wD r) * wD s := by rw [← h_qwD s r]
        _ = (q r * q s) * (wD r * wD s) := by noncomm_ring
    have hswap : (∑ r : ι₁, ∑ s : ι₁, (q r * q s) * (wD r * wD s)) =
        ∑ r : ι₁, ∑ s : ι₁, (q s * q r) * (wD s * wD r) := Finset.sum_comm
    rw [hL1, two_smul]
    conv_lhs =>
      arg 2
      rw [hswap]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]
    have hsplit : ∀ r s : ι₁,
        (q r * q s) * (wD r * wD s) + (q s * q r) * (wD s * wD r) =
          (q r * q s) * (wD r * wD s - wD s * wD r) + (q r * q s + q s * q r) * (wD s * wD r) := by
      intro r s; noncomm_ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    have hweyl_term : ∀ r s : ι₁,
        (q r * q s) * (wD r * wD s - wD s * wD r) = c_cliff • (κ₁inv r s • (q r * q s)) := by
      intro r s
      dsimp [wD]
      rw [h_weyl r s, mul_smul_comm, mul_one, smul_smul]
    simp_rw [hweyl_term, ← Finset.smul_sum]
  have hsq : superKostantLinear κ₀ κ₁inv e γ q w * superKostantLinear κ₀ κ₁inv e γ q w =
      kostantLinear κ₀ e γ * kostantLinear κ₀ e γ +
        (kostantLinear κ₀ e γ * (∑ r : ι₁, q r * wD r) +
          (∑ r : ι₁, q r * wD r) * kostantLinear κ₀ e γ) +
        (∑ r : ι₁, q r * wD r) * (∑ r : ι₁, q r * wD r) := by
    unfold superKostantLinear
    change (kostantLinear κ₀ e γ + ∑ r : ι₁, q r * wD r) *
        (kostantLinear κ₀ e γ + ∑ r : ι₁, q r * wD r) = _
    noncomm_ring
  rw [hsq, smul_add, smul_add, hL0, hcross, hL1_sq]
  unfold superKostantCasimir
  rw [smul_add, smul_neg]
  abel

/-- Concrete `osp(2|2)` (`OSpMat 1 1 ℝ`) supermatrix generators wired directly to
`OrthosymplecticSupermatrixBerezinian`: even `so(2) ⊕ sp(2)` basis and odd `4`-dimensional
fermionic basis satisfying `IsOSpEven`, `IsOSpOdd`, and `superBracket_jacobi`. -/
def osp22EvenGen : OSpMat 1 1 ℝ :=
  Matrix.fromBlocks
    (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm !![1, 0; 0, -1])
    (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)

def osp22OddGen : OSpMat 1 1 ℝ :=
  Matrix.fromBlocks
    (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
    (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm !![1, 0; 0, 0])
    (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm !![0, 0; 0, -1])
    (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)

theorem osp22_witness_superBracket_jacobi :
    IsOSpEven osp22EvenGen ∧
    IsOSpOdd osp22OddGen ∧
    superBracket false (xor true true) osp22EvenGen
        (superBracket true true osp22OddGen osp22OddGen) =
      superBracket (xor false true) true
          (superBracket false true osp22EvenGen osp22OddGen) osp22OddGen +
        superBracket true (xor false true) osp22OddGen
          (superBracket false true osp22EvenGen osp22OddGen) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;>
        simp [osp22EvenGen, ospSymForm, Matrix.mul_apply, Fintype.sum_sum_type,
          finSumFinEquiv]
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;>
        simp [osp22EvenGen, ospSympForm, Matrix.mul_apply, Fintype.sum_sum_type]
  · refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;>
        simp [osp22OddGen, ospSymForm, ospSympForm, Matrix.mul_apply,
          Fintype.sum_sum_type, finSumFinEquiv]
    · ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        fin_cases i <;> fin_cases j <;>
        simp [osp22OddGen, ospSymForm, ospSympForm, Matrix.mul_apply,
          Fintype.sum_sum_type, finSumFinEquiv]
  · simpa using superBracket_jacobi false true true osp22EvenGen osp22OddGen osp22OddGen

end OrthosymplecticSuperKostant

end

end InfoGeometry.Canonical.KillingKostantCayleySiegelBridge

private theorem noncomm_witness_mat_2_R {R : Type*} [Ring R] [Nontrivial R] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) R, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_2_Complex :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_2_Real :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
