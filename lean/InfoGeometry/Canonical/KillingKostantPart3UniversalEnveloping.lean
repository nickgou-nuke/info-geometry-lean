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

section SectionC_KostantCubicDirac

open scoped TensorProduct

section KostantDefinitions

variable {U C : Type*} [Ring U] [Algebra ℝ U] [Ring C] [Algebra ℝ C]

/-- Raised Clifford generator `γ^a := (η a)⁻¹ • γ a`, satisfying `{γ^a, γ^b} = 2 (η a)⁻¹ δ_{ab}`. -/
noncomputable def γUp {d : ℕ} (γ : Fin d → C) (η : Fin d → ℝ) (a : Fin d) : C :=
  (η a)⁻¹ • γ a

/-- Linear Dirac part `∑_a e_a ⊗ γ^a` of Kostant's cubic Dirac operator inside `U ⊗[ℝ] C`. -/
noncomputable def kostantLinearDirac {d : ℕ} (e : Fin d → U) (γ : Fin d → C)
    (η : Fin d → ℝ) : U ⊗[ℝ] C :=
  ∑ a : Fin d, e a ⊗ₜ[ℝ] γUp γ η a

/-- Cubic Clifford torsion term `-(1/12) ∑_{a,b,c} f_{abc} (1 ⊗ γ^a γ^b γ^c)`. -/
noncomputable def kostantCubicTerm {d : ℕ} (γ : Fin d → C) (η : Fin d → ℝ)
    (f : Fin d → Fin d → Fin d → ℝ) : U ⊗[ℝ] C :=
  -(1 / 12 : ℝ) • ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
    f a b c • ((1 : U) ⊗ₜ[ℝ] (γUp γ η a * γUp γ η b * γUp γ η c))

/-- **Kostant's Cubic Dirac Operator** on `𝔤` (`{γ_a, γ_b} = +2 η_a δ_{ab}`, `-1/12` cubic convention):
`D(𝔤) = ∑_a e_a ⊗ γ^a - (1/12) ∑_{a,b,c} f_{abc} (1 ⊗ γ^a γ^b γ^c)`. -/
noncomputable def kostantCubicDirac {d : ℕ} (e : Fin d → U) (γ : Fin d → C)
    (η : Fin d → ℝ) (f : Fin d → Fin d → Fin d → ℝ) : U ⊗[ℝ] C :=
  kostantLinearDirac e γ η + kostantCubicTerm (U := U) γ η f

/-- Quadratic Casimir element `C_𝔤 = ∑_a (η a)⁻¹ (e_a * e_a)`. -/
noncomputable def casimirG {I : Type*} [Fintype I] (e : I → U) (η : I → ℝ) : U :=
  ∑ a : I, (η a)⁻¹ • (e a * e a)

/-- Freudenthal–de Vries / Weyl-vector scalar invariant derived directly from `f` and `η`:
`‖ρ_𝔤‖² = (1/24) ∑_{a,b,c} (η a)⁻¹ (η b)⁻¹ (η c)⁻¹ f_{abc}²`. -/
noncomputable def weylNormSq {I : Type*} [Fintype I]
    (f : I → I → I → ℝ) (η : I → ℝ) : ℝ :=
  (1 / 24 : ℝ) * ∑ a : I, ∑ b : I, ∑ c : I,
    (η a)⁻¹ * (η b)⁻¹ * (η c)⁻¹ * (f a b c) ^ 2

/-- Pure-Clifford cubic element `Q_rel := -(1/12) ∑_{a,b,c ∈ 𝔭} f_{abc} γ^a γ^b γ^c`. -/
noncomputable def kostantRelCubicCl {dk dp : ℕ} (γ : Fin dp → C) (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ) : C :=
  -(1 / 12 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
    f (.inr a) (.inr b) (.inr c) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)

/-- **Relative Kostant Cubic Dirac Operator** `D(𝔤, 𝔨)` for reductive `𝔤 = 𝔨 ⊕ 𝔭`:
`D(𝔤, 𝔨) = ∑_{a ∈ 𝔭} p_a ⊗ γ^a - (1/12) ∑_{a,b,c ∈ 𝔭} f_{abc} (1 ⊗ γ^a γ^b γ^c)`. -/
noncomputable def kostantRelCubicDirac {dk dp : ℕ} (p : Fin dp → U) (γ : Fin dp → C)
    (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ) : U ⊗[ℝ] C :=
  (∑ a : Fin dp, p a ⊗ₜ[ℝ] γUp γ ηp a) + (1 : U) ⊗ₜ[ℝ] kostantRelCubicCl γ ηp f

/-- Infinitesimal spin/Clifford isotropy action `ad_Cl(k_i) := -(1/4) ∑_{a,b ∈ 𝔭} f_{iab} γ^a γ^b`. -/
noncomputable def adCl {dk dp : ℕ} (γ : Fin dp → C) (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ) (i : Fin dk) : C :=
  -(1 / 4 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp,
    f (.inl i) (.inr a) (.inr b) • (γUp γ ηp a * γUp γ ηp b)

/-- Diagonal `𝔨`-embedding `Δ(k_i) := k_i ⊗ 1 + 1 ⊗ ad_Cl(k_i)` inside `U ⊗[ℝ] C`. -/
noncomputable def diagK {dk dp : ℕ} (k : Fin dk → U) (γ : Fin dp → C) (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ) (i : Fin dk) : U ⊗[ℝ] C :=
  k i ⊗ₜ[ℝ] (1 : C) + (1 : U) ⊗ₜ[ℝ] adCl γ ηp f i

/-- Quadratic Casimir `C_𝔨` inside `U`. -/
noncomputable def casimirK {dk : ℕ} (k : Fin dk → U) (ηk : Fin dk → ℝ) : U :=
  ∑ i : Fin dk, (ηk i)⁻¹ • (k i * k i)

/-- Diagonal `𝔨`-Casimir `Δ(C_𝔨) = ∑_i (η_k i)⁻¹ Δ(k_i)²` inside `U ⊗[ℝ] C`. -/
noncomputable def diagCasimirK {dk dp : ℕ} (k : Fin dk → U) (γ : Fin dp → C)
    (ηk : Fin dk → ℝ) (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ) : U ⊗[ℝ] C :=
  ∑ i : Fin dk, (ηk i)⁻¹ • (diagK k γ ηp f i * diagK k γ ηp f i)

end KostantDefinitions

section KostantProofHelpers

variable {U C : Type*} [Ring U] [Algebra ℝ U] [Ring C] [Algebra ℝ C]

private lemma γUp_anticomm {d : ℕ} (γ : Fin d → C) (η : Fin d → ℝ)
    (hη : ∀ a, η a ≠ 0)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then 2 * η a else 0) • (1 : C))
    (a b : Fin d) :
    γUp γ η a * γUp γ η b + γUp γ η b * γUp γ η a =
      (if a = b then 2 * (η a)⁻¹ else 0) • (1 : C) := by
  unfold γUp
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hcm : (η b)⁻¹ • ((η a)⁻¹ • (γ b * γ a)) = (η a)⁻¹ • ((η b)⁻¹ • (γ b * γ a)) := by
    rw [smul_smul, smul_smul, mul_comm]
  rw [hcm, ← smul_add, ← smul_add, hγ a b, smul_smul, smul_smul]
  by_cases hab : a = b
  · subst hab
    have hscalar : (η a)⁻¹ * (η a)⁻¹ * (2 * η a) = 2 * (η a)⁻¹ := by
      field_simp [hη a]
    rw [if_pos (show a = a by rfl), if_pos (show a = a by rfl), hscalar]
  · simp [hab]

private lemma f_cyclic {α : Type*} (f : α → α → α → ℝ)
    (h12 : ∀ a b c, f a b c = -f b a c) (h23 : ∀ a b c, f a b c = -f a c b)
    (a b c : α) : f b c a = f a b c ∧ f c a b = f a b c := by
  have h1 : f b c a = f a b c := by rw [h23 b c a, h12 b a c, neg_neg]
  have h2 : f c a b = f a b c := by rw [h12 c a b, h23 a c b, neg_neg]
  exact ⟨h1, h2⟩

private lemma f_13 {α : Type*} (f : α → α → α → ℝ)
    (h12 : ∀ a b c, f a b c = -f b a c) (h23 : ∀ a b c, f a b c = -f a c b)
    (a b c : α) : f a b c = -f c b a := by
  rw [h12 a b c, h23 b a c, h12 b c a]; ring

private lemma bivector_comm_γUp {dp : ℕ} (γ : Fin dp → C) (ηp : Fin dp → ℝ)
    (hηp : ∀ a, ηp a ≠ 0)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then 2 * ηp a else 0) • (1 : C))
    (g : Fin dp → Fin dp → ℝ) (hg : ∀ a b, g a b = -g b a) (c : Fin dp) :
    (∑ a : Fin dp, ∑ b : Fin dp, g a b • (γUp γ ηp a * γUp γ ηp b)) * γUp γ ηp c -
      γUp γ ηp c * (∑ a : Fin dp, ∑ b : Fin dp, g a b • (γUp γ ηp a * γUp γ ηp b)) =
      -(4 * (ηp c)⁻¹) • ∑ a : Fin dp, g c a • γUp γ ηp a := by
  have hpair : ∀ a b : Fin dp,
      (γUp γ ηp a * γUp γ ηp b) * γUp γ ηp c - γUp γ ηp c * (γUp γ ηp a * γUp γ ηp b) =
        (if b = c then 2 * (ηp c)⁻¹ else 0) • γUp γ ηp a -
          (if a = c then 2 * (ηp c)⁻¹ else 0) • γUp γ ηp b := by
    intro a b
    have hbc := eq_sub_of_add_eq (γUp_anticomm γ ηp hηp hγ b c)
    have hac := eq_sub_of_add_eq' (γUp_anticomm γ ηp hηp hγ a c)
    calc (γUp γ ηp a * γUp γ ηp b) * γUp γ ηp c - γUp γ ηp c * (γUp γ ηp a * γUp γ ηp b)
        = γUp γ ηp a * ((if b = c then 2 * (ηp b)⁻¹ else 0) • 1 - γUp γ ηp c * γUp γ ηp b) -
          ((if a = c then 2 * (ηp a)⁻¹ else 0) • 1 - γUp γ ηp a * γUp γ ηp c) * γUp γ ηp b := by
            rw [← hbc, ← hac]; noncomm_ring
      _ = (if b = c then 2 * (ηp c)⁻¹ else 0) • γUp γ ηp a -
            (if a = c then 2 * (ηp c)⁻¹ else 0) • γUp γ ηp b := by
            simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
              mul_one, one_mul]
            by_cases hbc : b = c
            · subst b
              by_cases hac : a = c
              · subst a
                simp
                noncomm_ring
              · simp [hac]
                noncomm_ring
            · by_cases hac : a = c
              · subst a
                simp [hbc]
                noncomm_ring
              · simp [hbc, hac]
                noncomm_ring
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h1 : (∑ a : Fin dp, ((∑ b : Fin dp, g a b • (γUp γ ηp a * γUp γ ηp b)) * γUp γ ηp c -
      γUp γ ηp c * (∑ b : Fin dp, g a b • (γUp γ ηp a * γUp γ ηp b)))) =
      ∑ a : Fin dp, ∑ b : Fin dp, g a b • ((γUp γ ηp a * γUp γ ηp b) * γUp γ ηp c -
        γUp γ ηp c * (γUp γ ηp a * γUp γ ηp b)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
  rw [h1]
  simp_rw [hpair, smul_sub, Finset.sum_sub_distrib]
  have ha : (∑ a : Fin dp, ∑ b : Fin dp, g a b • ((if b = c then 2 * (ηp c)⁻¹ else 0) • γUp γ ηp a)) =
      -(2 * (ηp c)⁻¹) • ∑ a : Fin dp, g c a • γUp γ ηp a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (fun hc => absurd (Finset.mem_univ c) hc)]
    rw [if_pos rfl, smul_smul, smul_smul, hg a c]
    congr 1; ring
  have hb : (∑ a : Fin dp, ∑ b : Fin dp, g a b • ((if a = c then 2 * (ηp c)⁻¹ else 0) • γUp γ ηp b)) =
      (2 * (ηp c)⁻¹) • ∑ a : Fin dp, g c a • γUp γ ηp a := by
    rw [Finset.sum_eq_single c (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
      (fun hc => absurd (Finset.mem_univ c) hc)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_pos rfl]
    simp only [smul_smul]
    congr 1
    ring
  rw [ha, hb, ← sub_smul]
  congr 1
  ring

private lemma adCl_comm_γUp {dk dp : ℕ} (γ : Fin dp → C) (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ)
    (hηp : ∀ a, ηp a ≠ 0) (h23 : ∀ x y z, f x y z = -f x z y)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then 2 * ηp a else 0) • (1 : C))
    (i : Fin dk) (c : Fin dp) :
    adCl γ ηp f i * γUp γ ηp c - γUp γ ηp c * adCl γ ηp f i =
      ∑ a : Fin dp, ((ηp c)⁻¹ * f (.inl i) (.inr c) (.inr a)) • γUp γ ηp a := by
  unfold adCl
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub,
    bivector_comm_γUp γ ηp hηp hγ (fun a b => f (.inl i) (.inr a) (.inr b))
      (fun a b => h23 (.inl i) (.inr a) (.inr b)) c,
    smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul]
  congr 1; ring

private lemma γUp_anticomm_cubic {dp : ℕ} (γ : Fin dp → C) (ηp : Fin dp → ℝ)
    (f : Fin dp → Fin dp → Fin dp → ℝ)
    (hηp : ∀ a, ηp a ≠ 0)
    (h12 : ∀ a b c, f a b c = -f b a c) (h23 : ∀ a b c, f a b c = -f a c b)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then 2 * ηp a else 0) • (1 : C))
    (u : Fin dp) :
    γUp γ ηp u * (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
        f a b c • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) +
      (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
        f a b c • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) * γUp γ ηp u =
      (6 * (ηp u)⁻¹) • ∑ a : Fin dp, ∑ b : Fin dp, f u a b • (γUp γ ηp a * γUp γ ηp b) := by
  have hid : ∀ a b c : Fin dp,
      γUp γ ηp u * (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c) +
        (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c) * γUp γ ηp u =
        (if u = a then 2 * (ηp u)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp c) -
        (if u = b then 2 * (ηp u)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp c) +
        (if u = c then 2 * (ηp u)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp b) := by
    intro a b c
    have hua := eq_sub_of_add_eq' (γUp_anticomm γ ηp hηp hγ u a)
    have hub := eq_sub_of_add_eq' (γUp_anticomm γ ηp hηp hγ u b)
    have huc := eq_sub_of_add_eq' (γUp_anticomm γ ηp hηp hγ u c)
    calc γUp γ ηp u * (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c) +
          (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c) * γUp γ ηp u
        = (γUp γ ηp u * γUp γ ηp a + γUp γ ηp a * γUp γ ηp u) * γUp γ ηp b * γUp γ ηp c -
          γUp γ ηp a * (γUp γ ηp u * γUp γ ηp b + γUp γ ηp b * γUp γ ηp u) * γUp γ ηp c +
          γUp γ ηp a * γUp γ ηp b * (γUp γ ηp u * γUp γ ηp c + γUp γ ηp c * γUp γ ηp u) := by
            noncomm_ring
      _ = (if u = a then 2 * (ηp u)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp c) -
          (if u = b then 2 * (ηp u)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp c) +
          (if u = c then 2 * (ηp u)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp b) := by
            rw [γUp_anticomm γ ηp hηp hγ u a, γUp_anticomm γ ηp hηp hγ u b,
              γUp_anticomm γ ηp hηp hγ u c]
            simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  have hpush : (∑ a : Fin dp, ((γUp γ ηp u * (∑ b : Fin dp, ∑ c : Fin dp,
        f a b c • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c))) +
      (∑ b : Fin dp, ∑ c : Fin dp, f a b c • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) * γUp γ ηp u)) =
      ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, f a b c •
        (γUp γ ηp u * (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c) +
          (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c) * γUp γ ηp u) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add]
  rw [hpush]
  simp_rw [hid, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
      f a b c • ((if u = a then 2 * (ηp u)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp c))) =
      (2 * (ηp u)⁻¹) • ∑ b : Fin dp, ∑ c : Fin dp, f u b c • (γUp γ ηp b * γUp γ ηp c) := by
    rw [Finset.sum_eq_single u (fun a _ ha => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun c _ => by simp [Ne.symm ha])
      (fun hu => absurd (Finset.mem_univ u) hu)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos rfl, smul_smul, smul_smul, mul_comm]
  have ht2 : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
      f a b c • ((if u = b then 2 * (ηp u)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp c))) =
      -(2 * (ηp u)⁻¹) • ∑ a : Fin dp, ∑ c : Fin dp, f u a c • (γUp γ ηp a * γUp γ ηp c) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single u (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb])
      (fun hu => absurd (Finset.mem_univ u) hu)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos rfl, smul_smul, smul_smul, h12 a u c]
    congr 1; ring
  have ht3 : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
      f a b c • ((if u = c then 2 * (ηp u)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp b))) =
      (2 * (ηp u)⁻¹) • ∑ a : Fin dp, ∑ b : Fin dp, f u a b • (γUp γ ηp a * γUp γ ηp b) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single u (fun c _ hc => by simp [Ne.symm hc])
      (fun hu => absurd (Finset.mem_univ u) hu)]
    rw [if_pos rfl, smul_smul, smul_smul, (f_cyclic f h12 h23 u a b).1]
    congr 1; ring
  rw [ht1, ht2, ht3, neg_smul, sub_neg_eq_add, ← add_smul, ← add_smul]
  congr 1; ring

private lemma γUp_symmetric_bilin_sum {dp : ℕ} (γ : Fin dp → C) (ηp : Fin dp → ℝ)
    (hηp : ∀ a, ηp a ≠ 0)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then 2 * ηp a else 0) • (1 : C))
    (g : Fin dp → Fin dp → ℝ) (hg : ∀ u v, g u v = g v u) :
    (∑ u : Fin dp, ∑ v : Fin dp, g u v • (γUp γ ηp u * γUp γ ηp v)) =
      (∑ u : Fin dp, (ηp u)⁻¹ * g u u) • (1 : C) := by
  have h2 : (2 : ℝ) • (∑ u : Fin dp, ∑ v : Fin dp, g u v • (γUp γ ηp u * γUp γ ηp v)) =
      (2 * ∑ u : Fin dp, (ηp u)⁻¹ * g u u) • (1 : C) := by
    have hswap : (∑ u : Fin dp, ∑ v : Fin dp, g u v • (γUp γ ηp u * γUp γ ηp v)) =
        ∑ u : Fin dp, ∑ v : Fin dp, g u v • (γUp γ ηp v * γUp γ ηp u) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hg v u]
    rw [two_smul]
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    have hcomb : (∑ u : Fin dp, (∑ v : Fin dp, g u v • (γUp γ ηp u * γUp γ ηp v) +
        ∑ v : Fin dp, g u v • (γUp γ ηp v * γUp γ ηp u))) =
        ∑ u : Fin dp, ∑ v : Fin dp, g u v • (γUp γ ηp u * γUp γ ηp v + γUp γ ηp v * γUp γ ηp u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => (smul_add _ _ _).symm
    rw [hcomb]
    simp_rw [γUp_anticomm γ ηp hηp hγ]
    have hdiag : (∑ u : Fin dp, ∑ v : Fin dp,
        g u v • ((if u = v then 2 * (ηp u)⁻¹ else 0) • (1 : C))) =
        ∑ u : Fin dp, (2 * ((ηp u)⁻¹ * g u u)) • (1 : C) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u (fun v _ hv => by simp [Ne.symm hv])
        (fun hu => absurd (Finset.mem_univ u) hu)]
      rw [if_pos rfl, smul_smul]; congr 1; ring
    rw [hdiag, ← Finset.sum_smul, ← Finset.mul_sum]
  calc (∑ u : Fin dp, ∑ v : Fin dp, g u v • (γUp γ ηp u * γUp γ ηp v))
      = (1 / 2 : ℝ) • ((2 : ℝ) • ∑ u : Fin dp, ∑ v : Fin dp, g u v • (γUp γ ηp u * γUp γ ηp v)) := by
          rw [smul_smul]; norm_num
    _ = (1 / 2 : ℝ) • ((2 * ∑ u : Fin dp, (ηp u)⁻¹ * g u u) • (1 : C)) := by rw [h2]
    _ = (∑ u : Fin dp, (ηp u)⁻¹ * g u u) • (1 : C) := by rw [smul_smul]; congr 1; ring

private lemma clifford_cubic_sq_sub_Bpsq {dp : ℕ} (γ : Fin dp → C) (ηp : Fin dp → ℝ)
    (f : Fin dp → Fin dp → Fin dp → ℝ)
    (hηp : ∀ a, ηp a ≠ 0)
    (h12 : ∀ a b c, f a b c = -f b a c) (h23 : ∀ a b c, f a b c = -f a c b)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then 2 * ηp a else 0) • (1 : C)) :
    let Q := -(1 / 12 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
      f a b c • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)
    let Bp := fun x : Fin dp => ∑ a : Fin dp, ∑ b : Fin dp, f x a b • (γUp γ ηp a * γUp γ ηp b)
    let F2 := ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, (ηp a)⁻¹ * (ηp b)⁻¹ * (ηp c)⁻¹ * (f a b c) ^ 2
    (16 : ℝ) • (Q * Q) - ∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x) =
      ((4 / 3 : ℝ) * F2) • (1 : C) := by
  intro Q Bp F2
  let S3 : C := ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
    f a b c • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)
  have hBp_comm : ∀ x y : Fin dp,
      γUp γ ηp y * Bp x - Bp x * γUp γ ηp y =
        (4 * (ηp y)⁻¹) • ∑ m : Fin dp, f x y m • γUp γ ηp m := by
    intro x y
    have h1 := bivector_comm_γUp γ ηp hηp hγ (fun a b => f x a b) (fun a b => h23 x a b) y
    have h2 : γUp γ ηp y * Bp x - Bp x * γUp γ ηp y = -(Bp x * γUp γ ηp y - γUp γ ηp y * Bp x) := by
      abel
    rw [h2, h1, neg_smul, neg_neg]
  have hMx : ∀ x : Fin dp, S3 * γUp γ ηp x + γUp γ ηp x * S3 = (6 * (ηp x)⁻¹) • Bp x := by
    intro x
    rw [add_comm]
    exact γUp_anticomm_cubic γ ηp f hηp h12 h23 hγ x
  have hid3 : ∀ x y z : Fin dp,
      S3 * (γUp γ ηp x * γUp γ ηp y * γUp γ ηp z) +
        (γUp γ ηp x * γUp γ ηp y * γUp γ ηp z) * S3 =
      (S3 * γUp γ ηp x + γUp γ ηp x * S3) * (γUp γ ηp y * γUp γ ηp z) -
        γUp γ ηp x * (S3 * γUp γ ηp y + γUp γ ηp y * S3) * γUp γ ηp z +
        (γUp γ ηp x * γUp γ ηp y) * (S3 * γUp γ ηp z + γUp γ ηp z * S3) := by
    intro x y z; noncomm_ring
  have h2S3_exp : (2 : ℝ) • (S3 * S3) =
      ∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp, f x y z •
        ((6 * (ηp x)⁻¹) • (Bp x * (γUp γ ηp y * γUp γ ηp z)) -
          (6 * (ηp y)⁻¹) • ((γUp γ ηp x * Bp y) * γUp γ ηp z) +
          (6 * (ηp z)⁻¹) • ((γUp γ ηp x * γUp γ ηp y) * Bp z)) := by
    have hleft : S3 * S3 =
        ∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
          f x y z • (S3 * (γUp γ ηp x * γUp γ ηp y * γUp γ ηp z)) := by
      change S3 * (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
        f x y z • (γUp γ ηp x * γUp γ ηp y * γUp γ ηp z)) = _
      simp only [Finset.mul_sum, Algebra.mul_smul_comm]
    have hright : S3 * S3 =
        ∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
          f x y z • ((γUp γ ηp x * γUp γ ηp y * γUp γ ηp z) * S3) := by
      change (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
        f x y z • (γUp γ ηp x * γUp γ ηp y * γUp γ ηp z)) * S3 = _
      simp only [Finset.sum_mul, Algebra.smul_mul_assoc]
    calc
      (2 : ℝ) • (S3 * S3) = S3 * S3 + S3 * S3 := by rw [two_smul]
      _ =
          (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
            f x y z • (S3 * (γUp γ ηp x * γUp γ ηp y * γUp γ ηp z))) +
          (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
            f x y z • ((γUp γ ηp x * γUp γ ηp y * γUp γ ηp z) * S3)) :=
            congrArg₂ (fun a b : C => a + b) hleft hright
      _ = ∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
          f x y z • (S3 * (γUp γ ηp x * γUp γ ηp y * γUp γ ηp z) +
            (γUp γ ηp x * γUp γ ηp y * γUp γ ηp z) * S3) := by
          simp only [← Finset.sum_add_distrib, ← smul_add]
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hid3 x y z, hMx x, hMx y, hMx z]
          simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
  simp_rw [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2S3_exp
  -- Evaluate the three pieces:
  let Bsq : C := ∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x)
  have hT1 : (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
      f x y z • ((6 * (ηp x)⁻¹) • (Bp x * (γUp γ ηp y * γUp γ ηp z)))) = (6 : ℝ) • Bsq := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hBp_square : (∑ y : Fin dp, ∑ z : Fin dp,
        f x y z • (Bp x * (γUp γ ηp y * γUp γ ηp z))) = Bp x * Bp x := by
      calc
        _ = ∑ y : Fin dp, ∑ z : Fin dp,
            Bp x * (f x y z • (γUp γ ηp y * γUp γ ηp z)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Algebra.mul_smul_comm]
        _ = Bp x * Bp x := by
          conv_rhs => arg 2; dsimp [Bp]
          simp only [Finset.mul_sum, Algebra.mul_smul_comm]
    have h1 : (∑ y : Fin dp, ∑ z : Fin dp,
        f x y z • ((6 * (ηp x)⁻¹) • (Bp x * (γUp γ ηp y * γUp γ ηp z)))) =
        (6 * (ηp x)⁻¹) • (Bp x * Bp x) := by
      calc
        _ = ∑ y : Fin dp, ∑ z : Fin dp,
            (6 * (ηp x)⁻¹) •
              (f x y z • (Bp x * (γUp γ ηp y * γUp γ ηp z))) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [smul_smul, smul_smul, mul_comm (f x y z) (6 * (ηp x)⁻¹)]
        _ = (6 * (ηp x)⁻¹) •
            (∑ y : Fin dp, ∑ z : Fin dp,
              f x y z • (Bp x * (γUp γ ηp y * γUp γ ηp z))) := by
          calc
            _ = ∑ y : Fin dp,
                (6 * (ηp x)⁻¹) •
                  (∑ z : Fin dp,
                    f x y z • (Bp x * (γUp γ ηp y * γUp γ ηp z))) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← Finset.smul_sum]
            _ = (6 * (ηp x)⁻¹) •
                  (∑ y : Fin dp, ∑ z : Fin dp,
                    f x y z • (Bp x * (γUp γ ηp y * γUp γ ηp z))) := by
              rw [← Finset.smul_sum]
        _ = (6 * (ηp x)⁻¹) • (Bp x * Bp x) := by rw [hBp_square]
    rw [h1, smul_smul, mul_comm 6 _]
  let gGram : Fin dp → Fin dp → ℝ := fun u v =>
    ∑ x : Fin dp, ∑ y : Fin dp, (ηp x)⁻¹ * (ηp y)⁻¹ * f x y u * f x y v
  have hgGram_symm : ∀ u v, gGram u v = gGram v u := fun u v =>
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hGram_sum : (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp, ∑ m : Fin dp,
      ((ηp x)⁻¹ * (ηp y)⁻¹ * f x y z * f x y m) • (γUp γ ηp m * γUp γ ηp z)) = F2 • (1 : C) := by
    have hreord : (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp, ∑ m : Fin dp,
        ((ηp x)⁻¹ * (ηp y)⁻¹ * f x y z * f x y m) • (γUp γ ηp m * γUp γ ηp z)) =
        ∑ m : Fin dp, ∑ z : Fin dp, gGram m z • (γUp γ ηp m * γUp γ ηp z) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y; arg 2; ext z; rw [Finset.sum_comm]
      -- Swap `y` past `m` and `z`:
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun z _ => ?_
      dsimp [gGram]
      simp_rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [h12 y x z, h12 y x m]
      ring
    rw [hreord, γUp_symmetric_bilin_sum γ ηp hηp hγ gGram hgGram_symm]
    congr 1
    dsimp [gGram, F2]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  have hT2 : (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
      f x y z • ((6 * (ηp y)⁻¹) • ((γUp γ ηp x * Bp y) * γUp γ ηp z))) =
      (-6 : ℝ) • Bsq - (24 * F2) • (1 : C) := by
    have hsw : (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
        f x y z • ((6 * (ηp y)⁻¹) • ((γUp γ ηp x * Bp y) * γUp γ ηp z))) =
        ∑ y : Fin dp, ∑ x : Fin dp, ∑ z : Fin dp,
          (-f y x z) • ((6 * (ηp y)⁻¹) • ((γUp γ ηp x * Bp y) * γUp γ ηp z)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun z _ => by rw [h12 x y z]
    rw [hsw]
    have hsplit : ∀ y x z : Fin dp,
        (-f y x z) • ((6 * (ηp y)⁻¹) • ((γUp γ ηp x * Bp y) * γUp γ ηp z)) =
        -(6 * (ηp y)⁻¹) • (Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z))) -
          (24 * ((ηp y)⁻¹ * (ηp x)⁻¹ * f y x z)) •
            ∑ m : Fin dp, f y x m • (γUp γ ηp m * γUp γ ηp z) := by
      intro y x z
      have hcm := hBp_comm y x
      have heq : γUp γ ηp x * Bp y = Bp y * γUp γ ηp x +
          (4 * (ηp x)⁻¹) • ∑ m : Fin dp, f y x m • γUp γ ηp m :=
        calc
          γUp γ ηp x * Bp y =
              (γUp γ ηp x * Bp y - Bp y * γUp γ ηp x) + Bp y * γUp γ ηp x := by abel
          _ = (4 * (ηp x)⁻¹) • ∑ m : Fin dp, f y x m • γUp γ ηp m + Bp y * γUp γ ηp x := by
            rw [hcm]
          _ = Bp y * γUp γ ηp x +
              (4 * (ηp x)⁻¹) • ∑ m : Fin dp, f y x m • γUp γ ηp m := by abel
      have hCmul :
          ((4 * (ηp x)⁻¹) • ∑ m : Fin dp, f y x m • γUp γ ηp m) * γUp γ ηp z =
            (4 * (ηp x)⁻¹) • ∑ m : Fin dp,
              f y x m • (γUp γ ηp m * γUp γ ηp z) := by
        rw [Algebra.smul_mul_assoc, Finset.sum_mul]
        simp_rw [Algebra.smul_mul_assoc]
      rw [heq, add_mul, smul_add, smul_add, hCmul]
      simp only [smul_smul, mul_assoc, Algebra.mul_smul_comm]
      have hneg : -(f y x z * (6 * (ηp y)⁻¹)) • (Bp y * (γUp γ ηp x * γUp γ ηp z) +
            ∑ m : Fin dp, (4 * ((ηp x)⁻¹ * f y x m)) • (γUp γ ηp m * γUp γ ηp z)) =
          -(6 * (ηp y)⁻¹) • (Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z))) +
            -(24 * ((ηp y)⁻¹ * (ηp x)⁻¹ * f y x z)) •
              ∑ m : Fin dp, f y x m • (γUp γ ηp m * γUp γ ηp z) := by
        have hfirst :
            (-(f y x z * (6 * (ηp y)⁻¹))) •
                (Bp y * (γUp γ ηp x * γUp γ ηp z)) =
              -(6 * (ηp y)⁻¹) •
                (Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z))) := by
          rw [Algebra.mul_smul_comm, smul_smul]
          have hcoeff : -(f y x z * (6 * (ηp y)⁻¹)) =
              -(6 * (ηp y)⁻¹) * f y x z := by ring
          rw [hcoeff]
        have hsecond :
            (-(f y x z * (6 * (ηp y)⁻¹))) •
                ∑ m : Fin dp, (4 * ((ηp x)⁻¹ * f y x m)) •
                  (γUp γ ηp m * γUp γ ηp z) =
              -(24 * ((ηp y)⁻¹ * (ηp x)⁻¹ * f y x z)) •
                ∑ m : Fin dp, f y x m • (γUp γ ηp m * γUp γ ηp z) := by
          rw [Finset.smul_sum]
          simp_rw [smul_smul]
          rw [Finset.smul_sum]
          simp_rw [smul_smul]
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 1
          ring
        rw [smul_add, hfirst, hsecond]
      have hsum_norm :
          (-(f y x z * (6 * (ηp y)⁻¹))) •
              ∑ m : Fin dp, (4 * ((ηp x)⁻¹ * f y x m)) •
                (γUp γ ηp m * γUp γ ηp z) =
            ((-f y x z) * (6 * ((ηp y)⁻¹ * (4 * (ηp x)⁻¹)))) •
              ∑ m : Fin dp, f y x m • (γUp γ ηp m * γUp γ ηp z) := by
        calc
          _ = ∑ m : Fin dp,
                (-(f y x z * (6 * (ηp y)⁻¹)) *
                  (4 * ((ηp x)⁻¹ * f y x m))) •
                  (γUp γ ηp m * γUp γ ηp z) := by
              rw [Finset.smul_sum]
              simp_rw [smul_smul]
          _ = ∑ m : Fin dp,
                (((-f y x z) * (6 * ((ηp y)⁻¹ * (4 * (ηp x)⁻¹)))) *
                  f y x m) • (γUp γ ηp m * γUp γ ηp z) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              congr 1
              ring
          _ = ∑ m : Fin dp,
                ((-f y x z) * (6 * ((ηp y)⁻¹ * (4 * (ηp x)⁻¹)))) •
                  (f y x m • (γUp γ ηp m * γUp γ ηp z)) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              exact (smul_smul _ _ _).symm
          _ = _ := Finset.smul_sum.symm
      have hfirst_target :
          -(6 * (ηp y)⁻¹) • (Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z))) =
            (-(6 * (ηp y)⁻¹) * f y x z) •
              (Bp y * (γUp γ ηp x * γUp γ ηp z)) := by
        rw [Algebra.mul_smul_comm, smul_smul]
      have hcoeff₁ :
          -(f y x z * (6 * (ηp y)⁻¹)) = (-f y x z) * (6 * (ηp y)⁻¹) := by
        ring
      have hcoeff₃ :
          -(24 * ((ηp y)⁻¹ * (ηp x)⁻¹ * f y x z)) =
            -(24 * ((ηp y)⁻¹ * ((ηp x)⁻¹ * f y x z))) := by
        ring
      rw [smul_add, hsum_norm, hcoeff₁, hfirst_target, hcoeff₃] at hneg
      simpa only [neg_smul, sub_eq_add_neg] using hneg
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    ·
      have hpos : (∑ y : Fin dp, ∑ x : Fin dp, ∑ z : Fin dp,
          (6 * (ηp y)⁻¹) • (Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z)))) = (6 : ℝ) • Bsq := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hBp_eq : (∑ x : Fin dp, ∑ z : Fin dp, f y x z • (γUp γ ηp x * γUp γ ηp z)) = Bp y := rfl
        calc
          _ = (6 * (ηp y)⁻¹) •
                (∑ x : Fin dp, ∑ z : Fin dp,
                  Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z))) := by
            calc
              _ = ∑ x : Fin dp, (6 * (ηp y)⁻¹) •
                    (∑ z : Fin dp,
                      Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z))) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← Finset.smul_sum]
              _ = _ := by rw [← Finset.smul_sum]
          _ = (6 * (ηp y)⁻¹) •
                (Bp y * ∑ x : Fin dp, ∑ z : Fin dp,
                  f y x z • (γUp γ ηp x * γUp γ ηp z)) := by
            congr 1
            calc
              _ = ∑ x : Fin dp,
                    Bp y * ∑ z : Fin dp, f y x z • (γUp γ ηp x * γUp γ ηp z) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← Finset.mul_sum]
              _ = _ := by rw [← Finset.mul_sum]
          _ = (6 * (ηp y)⁻¹) • (Bp y * Bp y) := by rw [hBp_eq]
          _ = (6 : ℝ) • ((ηp y)⁻¹ • (Bp y * Bp y)) :=
            (smul_smul (6 : ℝ) (ηp y)⁻¹ (Bp y * Bp y)).symm
      have hnegative : (∑ y : Fin dp, ∑ x : Fin dp, ∑ z : Fin dp,
          (-(6 * (ηp y)⁻¹)) • (Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z)))) =
          -(∑ y : Fin dp, ∑ x : Fin dp, ∑ z : Fin dp,
            (6 * (ηp y)⁻¹) • (Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z)))) := by
        calc
          _ = ∑ y : Fin dp, ∑ x : Fin dp, ∑ z : Fin dp,
                -((6 * (ηp y)⁻¹) • (Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z)))) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            refine Finset.sum_congr rfl fun x _ => ?_
            refine Finset.sum_congr rfl fun z _ => ?_
            exact neg_smul _ _
          _ = -(∑ y : Fin dp, ∑ x : Fin dp, ∑ z : Fin dp,
                (6 * (ηp y)⁻¹) • (Bp y * (f y x z • (γUp γ ηp x * γUp γ ηp z)))) := by
            simp only [Finset.sum_neg_distrib]
      rw [hnegative, hpos]
      exact (neg_smul (6 : ℝ) Bsq).symm
    · simp_rw [Finset.smul_sum, smul_smul]
      have hfactor : (∑ y : Fin dp, ∑ x : Fin dp, ∑ z : Fin dp, ∑ m : Fin dp,
          (24 * ((ηp y)⁻¹ * (ηp x)⁻¹ * f y x z) * f y x m) • (γUp γ ηp m * γUp γ ηp z)) =
          (24 : ℝ) • ∑ y : Fin dp, ∑ x : Fin dp, ∑ z : Fin dp, ∑ m : Fin dp,
            ((ηp y)⁻¹ * (ηp x)⁻¹ * f y x z * f y x m) • (γUp γ ηp m * γUp γ ηp z) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_smul]; congr 1; ring
      rw [hfactor, hGram_sum, smul_smul]
  have hT3 : (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
      f x y z • ((6 * (ηp z)⁻¹) • ((γUp γ ηp x * γUp γ ηp y) * Bp z))) =
      (6 : ℝ) • Bsq := by
    have hsw : (∑ x : Fin dp, ∑ y : Fin dp, ∑ z : Fin dp,
        f x y z • ((6 * (ηp z)⁻¹) • ((γUp γ ηp x * γUp γ ηp y) * Bp z))) =
        ∑ z : Fin dp, ∑ x : Fin dp, ∑ y : Fin dp,
          f z x y • ((6 * (ηp z)⁻¹) • ((γUp γ ηp x * γUp γ ηp y) * Bp z)) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : x = y
      · subst y
        have hf₁ : f x x z = 0 := by linarith [h12 x x z]
        have hf₂ : f z x x = 0 := by linarith [h23 z x x]
        simp [hf₁, hf₂]
      · have hanti : γUp γ ηp x * γUp γ ηp y +
            γUp γ ηp y * γUp γ ηp x = 0 := by
          simpa [hxy] using γUp_anticomm γ ηp hηp hγ x y
        have hswap : (γUp γ ηp y * γUp γ ηp x) * Bp z =
            -((γUp γ ηp x * γUp γ ηp y) * Bp z) := by
          have hcomm := eq_neg_of_add_eq_zero_right hanti
          rw [hcomm]
          noncomm_ring
        rw [h12 y x z, hswap]
        simp only [smul_neg, neg_smul, neg_neg]
        rw [(f_cyclic f h12 h23 x y z).2]
    rw [hsw]
    have hsplit : ∀ z x y : Fin dp,
        f z x y • ((6 * (ηp z)⁻¹) • ((γUp γ ηp x * γUp γ ηp y) * Bp z)) =
        (6 * (ηp z)⁻¹) • (Bp z * (f z x y • (γUp γ ηp x * γUp γ ηp y))) +
          ((24 : ℝ) • ((ηp z)⁻¹ * (ηp x)⁻¹ * f z x y) •
            ∑ m : Fin dp, f z x m • (γUp γ ηp m * γUp γ ηp y) +
           (24 : ℝ) • ((ηp z)⁻¹ * (ηp y)⁻¹ * f z x y) •
            ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m)) := by
      intro z x y
      have hx := eq_add_of_sub_eq (hBp_comm z x)
      have hy := eq_add_of_sub_eq (hBp_comm z y)
      have hmove : ((4 * (ηp x)⁻¹) •
          (∑ m : Fin dp, f z x m • γUp γ ηp m)) * γUp γ ηp y =
          (4 * (ηp x)⁻¹) •
            (∑ m : Fin dp, f z x m • (γUp γ ηp m * γUp γ ηp y)) := by
        rw [Algebra.smul_mul_assoc, Finset.sum_mul]
        simp_rw [Algebra.smul_mul_assoc]
      have hcomm2 : (γUp γ ηp x * γUp γ ηp y) * Bp z =
          Bp z * (γUp γ ηp x * γUp γ ηp y) +
            ((4 * (ηp x)⁻¹) • ∑ m : Fin dp, f z x m • (γUp γ ηp m * γUp γ ηp y) +
             (4 * (ηp y)⁻¹) • ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m)) := by
        calc (γUp γ ηp x * γUp γ ηp y) * Bp z
            = γUp γ ηp x * (γUp γ ηp y * Bp z) := by noncomm_ring
          _ = γUp γ ηp x * (Bp z * γUp γ ηp y +
                (4 * (ηp y)⁻¹) • ∑ m : Fin dp, f z y m • γUp γ ηp m) := by
                rw [hy]
                congr 1
                abel
          _ = (γUp γ ηp x * Bp z) * γUp γ ηp y +
                (4 * (ηp y)⁻¹) • ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m) := by
                rw [mul_add, Algebra.mul_smul_comm, Finset.mul_sum]
                simp_rw [Algebra.mul_smul_comm, mul_assoc]
          _ = (Bp z * γUp γ ηp x +
                (4 * (ηp x)⁻¹) • ∑ m : Fin dp, f z x m • γUp γ ηp m) * γUp γ ηp y +
                (4 * (ηp y)⁻¹) • ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m) := by
                rw [hx]
                congr 1
                abel
          _ = Bp z * (γUp γ ηp x * γUp γ ηp y) +
                ((4 * (ηp x)⁻¹) • ∑ m : Fin dp, f z x m • (γUp γ ηp m * γUp γ ηp y) +
                 (4 * (ηp y)⁻¹) • ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m)) := by
            calc
              _ = (Bp z * γUp γ ηp x) * γUp γ ηp y +
                    ((4 * (ηp x)⁻¹) •
                      (∑ m : Fin dp, f z x m • γUp γ ηp m)) * γUp γ ηp y +
                    (4 * (ηp y)⁻¹) •
                      ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m) := by
                rw [add_mul]
              _ = Bp z * (γUp γ ηp x * γUp γ ηp y) +
                    ((4 * (ηp x)⁻¹) •
                      (∑ m : Fin dp, f z x m • γUp γ ηp m)) * γUp γ ηp y +
                    (4 * (ηp y)⁻¹) •
                      ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m) := by
                noncomm_ring
              _ = Bp z * (γUp γ ηp x * γUp γ ηp y) +
                    ((4 * (ηp x)⁻¹) •
                      ∑ m : Fin dp, f z x m • (γUp γ ηp m * γUp γ ηp y) +
                     (4 * (ηp y)⁻¹) •
                      ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m)) := by
                rw [hmove]
                abel
      have hfirst : f z x y • ((6 * (ηp z)⁻¹) •
          (Bp z * (γUp γ ηp x * γUp γ ηp y))) =
          (6 * (ηp z)⁻¹) •
            (Bp z * (f z x y • (γUp γ ηp x * γUp γ ηp y))) := by
        rw [smul_smul, Algebra.mul_smul_comm, smul_smul]
        congr 1
        ring
      have hsecond : f z x y • ((6 * (ηp z)⁻¹) •
          ((4 * (ηp x)⁻¹) • ∑ m : Fin dp,
            f z x m • (γUp γ ηp m * γUp γ ηp y))) =
          (24 * ((ηp z)⁻¹ * (ηp x)⁻¹ * f z x y)) •
            ∑ m : Fin dp, f z x m • (γUp γ ηp m * γUp γ ηp y) := by
        simp only [smul_smul]
        congr 1
        ring
      have hthird : f z x y • ((6 * (ηp z)⁻¹) •
          ((4 * (ηp y)⁻¹) • ∑ m : Fin dp,
            f z y m • (γUp γ ηp x * γUp γ ηp m))) =
          (24 * ((ηp z)⁻¹ * (ηp y)⁻¹ * f z x y)) •
            ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m) := by
        simp only [smul_smul]
        congr 1
        ring
      rw [hcomm2]
      simp only [smul_add]
      rw [hfirst, hsecond, hthird]
      simp only [smul_smul]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hBp3 : (∑ z : Fin dp, ∑ x : Fin dp, ∑ y : Fin dp,
        (6 * (ηp z)⁻¹) • (Bp z * (f z x y • (γUp γ ηp x * γUp γ ηp y)))) = (6 : ℝ) • Bsq := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hBp_eq : (∑ x : Fin dp, ∑ y : Fin dp, f z x y • (γUp γ ηp x * γUp γ ηp y)) = Bp z := rfl
      calc
        _ = (6 * (ηp z)⁻¹) •
              (∑ x : Fin dp, ∑ y : Fin dp,
                Bp z * (f z x y • (γUp γ ηp x * γUp γ ηp y))) := by
          calc
            _ = ∑ x : Fin dp, (6 * (ηp z)⁻¹) •
                  (∑ y : Fin dp, Bp z * (f z x y • (γUp γ ηp x * γUp γ ηp y))) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.smul_sum]
            _ = _ := by rw [← Finset.smul_sum]
        _ = (6 * (ηp z)⁻¹) •
              (Bp z * ∑ x : Fin dp, ∑ y : Fin dp,
                f z x y • (γUp γ ηp x * γUp γ ηp y)) := by
          congr 1
          calc
            _ = ∑ x : Fin dp,
                  Bp z * ∑ y : Fin dp, f z x y • (γUp γ ηp x * γUp γ ηp y) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.mul_sum]
            _ = _ := by rw [← Finset.mul_sum]
        _ = (6 * (ηp z)⁻¹) • (Bp z * Bp z) := by rw [hBp_eq]
        _ = (6 : ℝ) • ((ηp z)⁻¹ • (Bp z * Bp z)) :=
          (smul_smul (6 : ℝ) (ηp z)⁻¹ (Bp z * Bp z)).symm
    have hcancel1 : (∑ z : Fin dp, ∑ x : Fin dp, ∑ y : Fin dp,
        (24 : ℝ) • ((ηp z)⁻¹ * (ηp x)⁻¹ * f z x y) •
          ∑ m : Fin dp, f z x m • (γUp γ ηp m * γUp γ ηp y)) = (24 * F2) • (1 : C) := by
      have hterm (z x y : Fin dp) :
          (24 : ℝ) • ((ηp z)⁻¹ * (ηp x)⁻¹ * f z x y) •
              ∑ m : Fin dp, f z x m • (γUp γ ηp m * γUp γ ηp y) =
            ∑ m : Fin dp,
              (24 * ((ηp z)⁻¹ * (ηp x)⁻¹ * f z x y)) •
                (f z x m • (γUp γ ηp m * γUp γ ηp y)) := by
        rw [smul_smul, Finset.smul_sum]
      have hfac : (∑ z : Fin dp, ∑ x : Fin dp, ∑ y : Fin dp, ∑ m : Fin dp,
          (24 * ((ηp z)⁻¹ * (ηp x)⁻¹ * f z x y)) •
            (f z x m • (γUp γ ηp m * γUp γ ηp y))) =
          (24 : ℝ) • ∑ z : Fin dp, ∑ x : Fin dp, ∑ y : Fin dp, ∑ m : Fin dp,
            ((ηp z)⁻¹ * (ηp x)⁻¹ * f z x y * f z x m) • (γUp γ ηp m * γUp γ ηp y) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_smul, smul_smul]; congr 1; ring
      calc
        _ = ∑ z : Fin dp, ∑ x : Fin dp, ∑ y : Fin dp, ∑ m : Fin dp,
            (24 * ((ηp z)⁻¹ * (ηp x)⁻¹ * f z x y)) •
              (f z x m • (γUp γ ηp m * γUp γ ηp y)) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun y _ => ?_
          exact hterm z x y
        _ = (24 : ℝ) • ∑ z : Fin dp, ∑ x : Fin dp, ∑ y : Fin dp, ∑ m : Fin dp,
              ((ηp z)⁻¹ * (ηp x)⁻¹ * f z x y * f z x m) •
                (γUp γ ηp m * γUp γ ηp y) := hfac
        _ = (24 * F2) • (1 : C) := by rw [hGram_sum, smul_smul]
    have hcancel2 : (∑ z : Fin dp, ∑ x : Fin dp, ∑ y : Fin dp,
        (24 : ℝ) • ((ηp z)⁻¹ * (ηp y)⁻¹ * f z x y) •
          ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m)) = -(24 * F2) • (1 : C) := by
      -- Swap `x ↔ y` and use `f z y x = -f z x y`, then `(γUp y * γUp m)` gives `-Gram`!
      have hsw2 : (∑ z : Fin dp, ∑ x : Fin dp, ∑ y : Fin dp,
          (24 : ℝ) • ((ηp z)⁻¹ * (ηp y)⁻¹ * f z x y) •
            ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m)) =
          ∑ z : Fin dp, ∑ y : Fin dp, ∑ x : Fin dp,
            (24 : ℝ) • ((ηp z)⁻¹ * (ηp y)⁻¹ * (-f z y x)) •
              ∑ m : Fin dp, f z y m • (γUp γ ηp x * γUp γ ηp m) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        rw [h23 z x y]
      rw [hsw2]
      simp_rw [smul_smul, Finset.smul_sum]
      have hreord2 : (∑ z : Fin dp, ∑ y : Fin dp, ∑ x : Fin dp, ∑ m : Fin dp,
          (24 * ((ηp z)⁻¹ * (ηp y)⁻¹ * -f z y x)) •
            (f z y m • (γUp γ ηp x * γUp γ ηp m))) =
          (-24 : ℝ) • ∑ z : Fin dp, ∑ y : Fin dp, ∑ x : Fin dp, ∑ m : Fin dp,
            ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y x * f z y m) • (γUp γ ηp x * γUp γ ηp m) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_smul, smul_smul]; congr 1; ring
      -- Swap `x ↔ m` in the `hGram_sum` match (`γUp x * γUp m` -> `gGram x m`):
      have hGram2 : (∑ z : Fin dp, ∑ y : Fin dp, ∑ x : Fin dp, ∑ m : Fin dp,
          ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y x * f z y m) • (γUp γ ηp x * γUp γ ηp m)) = F2 • (1 : C) := by
        have hswm : (∑ z : Fin dp, ∑ y : Fin dp, ∑ x : Fin dp, ∑ m : Fin dp,
            ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y x * f z y m) • (γUp γ ηp x * γUp γ ηp m)) =
            ∑ z : Fin dp, ∑ y : Fin dp, ∑ x : Fin dp, ∑ m : Fin dp,
              ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y x * f z y m) • (γUp γ ηp m * γUp γ ηp x) := by
          have hpair (z y : Fin dp) :
              (∑ p : Fin dp × Fin dp,
                ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y p.1 * f z y p.2) •
                  (γUp γ ηp p.1 * γUp γ ηp p.2)) =
              ∑ p : Fin dp × Fin dp,
                ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y p.1 * f z y p.2) •
                  (γUp γ ηp p.2 * γUp γ ηp p.1) := by
            have hcoef (x m : Fin dp) :
                (ηp z)⁻¹ * (ηp y)⁻¹ * f z y x * f z y m =
                  (ηp z)⁻¹ * (ηp y)⁻¹ * f z y m * f z y x := by ring
            calc
              _ = ∑ p : Fin dp × Fin dp,
                    ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y p.2 * f z y p.1) •
                      (γUp γ ηp p.1 * γUp γ ηp p.2) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [hcoef p.1 p.2]
              _ = ∑ p : Fin dp × Fin dp,
                    ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y p.1 * f z y p.2) •
                      (γUp γ ηp p.2 * γUp γ ηp p.1) := by
                exact Equiv.sum_comp (Equiv.prodComm (Fin dp) (Fin dp))
                  (fun p : Fin dp × Fin dp =>
                    ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y p.1 * f z y p.2) •
                      (γUp γ ηp p.2 * γUp γ ηp p.1))
          have hleft (z y : Fin dp) :
              (∑ p : Fin dp × Fin dp,
                ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y p.1 * f z y p.2) •
                  (γUp γ ηp p.1 * γUp γ ηp p.2)) =
              ∑ x : Fin dp, ∑ m : Fin dp,
                ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y x * f z y m) •
                  (γUp γ ηp x * γUp γ ηp m) := by
            rw [Fintype.sum_prod_type]
          have hright (z y : Fin dp) :
              (∑ p : Fin dp × Fin dp,
                ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y p.1 * f z y p.2) •
                  (γUp γ ηp p.2 * γUp γ ηp p.1)) =
              ∑ x : Fin dp, ∑ m : Fin dp,
                ((ηp z)⁻¹ * (ηp y)⁻¹ * f z y x * f z y m) •
                  (γUp γ ηp m * γUp γ ηp x) := by
            rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
          exact (hleft z y).symm.trans ((hpair z y).trans (hright z y))
        rw [hswm, hGram_sum]
      rw [hreord2, hGram2, smul_smul]
      congr 1; ring
    rw [hBp3, hcancel1, hcancel2]
    simp only [neg_smul]
    abel
  rw [hT1, hT2, hT3] at h2S3_exp
  have h2S3 : (2 : ℝ) • (S3 * S3) = (18 : ℝ) • Bsq + (24 * F2) • (1 : C) := by
    calc (2 : ℝ) • (S3 * S3)
        = (6 : ℝ) • Bsq - ((-6 : ℝ) • Bsq - (24 * F2) • (1 : C)) + (6 : ℝ) • Bsq := h2S3_exp
      _ = (6 : ℝ) • Bsq + (6 : ℝ) • Bsq + (6 : ℝ) • Bsq + (24 * F2) • (1 : C) := by
          rw [neg_smul]
          abel
      _ = (18 : ℝ) • Bsq + (24 * F2) • (1 : C) := by
          rw [← add_smul, ← add_smul]; norm_num
  have hQ_eq : Q = -(1 / 12 : ℝ) • S3 := rfl
  have hQ_sq : (16 : ℝ) • (Q * Q) = (1 / 18 : ℝ) • ((2 : ℝ) • (S3 * S3)) := by
    rw [hQ_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [hQ_sq, h2S3, smul_add, smul_smul, smul_smul]
  simp only [Bsq]
  norm_num
  congr 1
  ring

private lemma Bpsq_plus_Bksq_eq_scalar {dk dp : ℕ} (γ : Fin dp → C) (ηk : Fin dk → ℝ) (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ)
    (hηp : ∀ a, ηp a ≠ 0)
    (h12 : ∀ x y z, f x y z = -f y x z) (h23 : ∀ x y z, f x y z = -f x z y)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then 2 * ηp a else 0) • (1 : C))
    (hJacobi : ∀ w x y z : Fin dk ⊕ Fin dp,
      ∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
        (f w x m * f m y z + f x y m * f m w z + f y w m * f m x z) = 0) :
    let Bp := fun x : Fin dp => ∑ a : Fin dp, ∑ b : Fin dp,
      f (.inr x) (.inr a) (.inr b) • (γUp γ ηp a * γUp γ ηp b)
    let Bk := fun i : Fin dk => ∑ a : Fin dp, ∑ b : Fin dp,
      f (.inl i) (.inr a) (.inr b) • (γUp γ ηp a * γUp γ ηp b)
    let F2 := ∑ a : Fin dp, ∑ b : Fin dp, ∑ m : Fin dk ⊕ Fin dp,
      (ηp a)⁻¹ * (ηp b)⁻¹ * (Sum.elim ηk ηp m)⁻¹ * (f (.inr a) (.inr b) m) ^ 2
    (∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x)) + (∑ i : Fin dk, (ηk i)⁻¹ • (Bk i * Bk i)) =
      (-2 * F2) • (1 : C) := by
  intro Bp Bk F2
  let Bg : (Fin dk ⊕ Fin dp) → C := fun m => ∑ a : Fin dp, ∑ b : Fin dp,
    f m (.inr a) (.inr b) • (γUp γ ηp a * γUp γ ηp b)
  let S : C := ∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ • (Bg m * Bg m)
  have hS_split : (∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x)) +
      (∑ i : Fin dk, (ηk i)⁻¹ • (Bk i * Bk i)) = S := by
    dsimp [S, Bg, Bp, Bk]
    rw [Fintype.sum_sum_type, add_comm]
    simp only [Sum.elim_inl, Sum.elim_inr]
  -- Evaluate `S` via Jacobi on `(a, b, c, d)` inside `g`:
  have h4cyc : ∀ a b c : Fin dp,
      γUp γ ηp a * γUp γ ηp b * γUp γ ηp c +
        γUp γ ηp c * γUp γ ηp a * γUp γ ηp b +
        γUp γ ηp b * γUp γ ηp c * γUp γ ηp a =
      (3 : ℝ) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c) +
        ((2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b) -
          (if b = c then 2 * (ηp b)⁻¹ else 0) • γUp γ ηp a -
          (if a = b then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp c) := by
    intro a b c
    have hac := eq_sub_of_add_eq' (γUp_anticomm γ ηp hηp hγ a c)
    have hbc := eq_sub_of_add_eq' (γUp_anticomm γ ηp hηp hγ b c)
    have hab := eq_sub_of_add_eq' (γUp_anticomm γ ηp hηp hγ a b)
    have hcab : γUp γ ηp c * γUp γ ηp a * γUp γ ηp b =
        γUp γ ηp a * γUp γ ηp b * γUp γ ηp c +
          (if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b -
          (if b = c then 2 * (ηp b)⁻¹ else 0) • γUp γ ηp a := by
      calc γUp γ ηp c * γUp γ ηp a * γUp γ ηp b
          = (γUp γ ηp c * γUp γ ηp a) * γUp γ ηp b := by noncomm_ring
        _ = ((if a = c then 2 * (ηp a)⁻¹ else 0) • 1 - γUp γ ηp a * γUp γ ηp c) * γUp γ ηp b := by
            rw [hac]
        _ = (if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b -
              γUp γ ηp a * (γUp γ ηp c * γUp γ ηp b) := by
            simp only [sub_mul, Algebra.smul_mul_assoc, one_mul]; noncomm_ring
        _ = (if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b -
              γUp γ ηp a * ((if b = c then 2 * (ηp b)⁻¹ else 0) • 1 - γUp γ ηp b * γUp γ ηp c) := by
            rw [hbc]
        _ = γUp γ ηp a * γUp γ ηp b * γUp γ ηp c +
              (if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b -
              (if b = c then 2 * (ηp b)⁻¹ else 0) • γUp γ ηp a := by
            simp only [mul_sub, Algebra.mul_smul_comm, mul_one]; noncomm_ring
    have hbca : γUp γ ηp b * γUp γ ηp c * γUp γ ηp a =
        γUp γ ηp a * γUp γ ηp b * γUp γ ηp c +
          (if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b -
          (if a = b then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp c := by
      calc γUp γ ηp b * γUp γ ηp c * γUp γ ηp a
          = γUp γ ηp b * (γUp γ ηp c * γUp γ ηp a) := by noncomm_ring
        _ = γUp γ ηp b * ((if a = c then 2 * (ηp a)⁻¹ else 0) • 1 - γUp γ ηp a * γUp γ ηp c) := by
            rw [hac]
        _ = (if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b -
              (γUp γ ηp b * γUp γ ηp a) * γUp γ ηp c := by
            simp only [mul_sub, Algebra.mul_smul_comm, mul_one]; noncomm_ring
        _ = (if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b -
              ((if a = b then 2 * (ηp a)⁻¹ else 0) • 1 - γUp γ ηp a * γUp γ ηp b) * γUp γ ηp c := by
            rw [hab]
        _ = γUp γ ηp a * γUp γ ηp b * γUp γ ηp c +
              (if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b -
              (if a = b then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp c := by
            simp only [sub_mul, Algebra.smul_mul_assoc, one_mul]; noncomm_ring
    rw [hcab, hbca]
    rw [show (3 : ℝ) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c) =
        γUp γ ηp a * γUp γ ηp b * γUp γ ηp c + γUp γ ηp a * γUp γ ηp b * γUp γ ηp c +
          γUp γ ηp a * γUp γ ηp b * γUp γ ηp c by
        rw [show (3 : ℝ) = (1 + 1) + 1 by norm_num, add_smul, add_smul]
        simp only [one_smul]]
    rw [show (2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b) =
        ((if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b) +
          ((if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b) by
      calc (2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b)
          = (1 + 1 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b) := by
              congr 1 <;> norm_num
        _ = ((if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b) +
              ((if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b) := by
              rw [add_smul, one_smul]]
    abel
  -- Expand Jacobi via cyclic relabeling on `a, b, c`:
  have hJac_sum :
      (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
          (f (.inr a) (.inr b) m * f m (.inr c) (.inr d) +
           f (.inr b) (.inr c) m * f m (.inr a) (.inr d) +
           f (.inr c) (.inr a) m * f m (.inr b) (.inr d))) •
          (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c * γUp γ ηp d)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    rw [hJacobi (.inr a) (.inr b) (.inr c) (.inr d), zero_smul]
  -- Wait: rewrite `f (.inr a) (.inr b) m * f m (.inr c) (.inr d) = f m (.inr a) (.inr b) * f m (.inr c) (.inr d)`!
  have h1 : ∀ a b c d m,
      f (.inr a) (.inr b) m * f m (.inr c) (.inr d) = f m (.inr a) (.inr b) * f m (.inr c) (.inr d) := by
    intro a b c d m; rw [(f_cyclic f h12 h23 (.inr a) (.inr b) m).2]
  have hJac2 :
      (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
          f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
          ((γUp γ ηp a * γUp γ ηp b * γUp γ ηp c +
            γUp γ ηp c * γUp γ ηp a * γUp γ ηp b +
            γUp γ ηp b * γUp γ ηp c * γUp γ ηp a) * γUp γ ηp d)) = 0 := by
    have hsplit_jac :
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
            (f (.inr a) (.inr b) m * f m (.inr c) (.inr d) +
             f (.inr b) (.inr c) m * f m (.inr a) (.inr d) +
             f (.inr c) (.inr a) m * f m (.inr b) (.inr d))) •
            (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c * γUp γ ηp d)) =
        ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
            f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
            ((γUp γ ηp a * γUp γ ηp b * γUp γ ηp c +
              γUp γ ηp c * γUp γ ηp a * γUp γ ηp b +
              γUp γ ηp b * γUp γ ηp c * γUp γ ηp a) * γUp γ ηp d) := by
      simp_rw [mul_add, Finset.sum_add_distrib, add_smul, Finset.sum_add_distrib]
      have htermA : ∀ a b c d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * (f (.inr a) (.inr b) m * f m (.inr c) (.inr d))) =
          ∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d) :=
        fun a b c d => Finset.sum_congr rfl fun m _ => by rw [h1 a b c d m, mul_assoc]
      have htermB :
          (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
            (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * (f (.inr b) (.inr c) m * f m (.inr a) (.inr d))) •
              (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c * γUp γ ηp d)) =
          ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
            (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
              (γUp γ ηp c * γUp γ ηp a * γUp γ ηp b * γUp γ ηp d) := by
        -- Cyclic relabel `(b, c, a) -> (a, b, c)`:
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        congr 1; refine Finset.sum_congr rfl fun m _ => by rw [h1 b c a d m, mul_assoc]
      have htermC :
          (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
            (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * (f (.inr c) (.inr a) m * f m (.inr b) (.inr d))) •
              (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c * γUp γ ηp d)) =
          ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
            (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
              (γUp γ ηp b * γUp γ ηp c * γUp γ ηp a * γUp γ ηp d) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
        congr 1; refine Finset.sum_congr rfl fun m _ => by rw [h1 c a b d m, mul_assoc]
      rw [htermB, htermC]
      simp_rw [h1]
      simp_rw [add_mul, smul_add, Finset.sum_add_distrib]
      simp_rw [mul_assoc]
    exact hsplit_jac.symm.trans hJac_sum
  simp_rw [h4cyc, add_mul, sub_mul, Algebra.smul_mul_assoc, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib] at hJac2
  -- First piece equals `3 • S`:
  have hJac2_simp :
      (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
          ((3 : ℝ) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c * γUp γ ηp d))) +
      (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
          ((2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp d)) -
            (if b = c then 2 * (ηp b)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp d) -
            (if a = b then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp c * γUp γ ηp d))) = 0 := by
    have hassoc : ∀ a b c d : Fin dp,
        (((2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp b) -
          (if b = c then 2 * (ηp b)⁻¹ else 0) • γUp γ ηp a -
          (if a = b then 2 * (ηp a)⁻¹ else 0) • γUp γ ηp c) * γUp γ ηp d) =
        (2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp d)) -
          (if b = c then 2 * (ηp b)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp d) -
          (if a = b then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp c * γUp γ ηp d) := by
      intro a b c d
      simp only [sub_mul, Algebra.smul_mul_assoc]
    have hsplit_defect :
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
            f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
            ((2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) •
                (γUp γ ηp b * γUp γ ηp d)) -
              (if b = c then 2 * (ηp b)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp d) -
              (if a = b then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp c * γUp γ ηp d))) =
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
            f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
            ((2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) •
                (γUp γ ηp b * γUp γ ηp d)))) -
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
            f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
            ((if b = c then 2 * (ηp b)⁻¹ else 0) •
              (γUp γ ηp a * γUp γ ηp d))) -
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
            f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
            ((if a = b then 2 * (ηp a)⁻¹ else 0) •
              (γUp γ ηp c * γUp γ ηp d))) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [hsplit_defect]
    simpa only [hassoc, Algebra.smul_mul_assoc, mul_assoc] using hJac2
  have hS_3 : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
      (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
        ((3 : ℝ) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c * γUp γ ηp d))) = (3 : ℝ) • S := by
    have hS_exp : S = ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
          (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c * γUp γ ηp d) := by
      dsimp [S, Bg]
      have hprod (m : Fin dk ⊕ Fin dp) (a b c d : Fin dp) :
          (Sum.elim ηk ηp m)⁻¹ •
              ((f m (.inr a) (.inr b) • (γUp γ ηp a * γUp γ ηp b)) *
                (f m (.inr c) (.inr d) • (γUp γ ηp c * γUp γ ηp d))) =
            ((Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
              (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c * γUp γ ηp d) := by
        rw [Algebra.smul_mul_assoc, smul_smul, Algebra.mul_smul_comm, smul_smul]
        congr 1
        <;> noncomm_ring
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, hprod]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_smul]
    rw [hS_exp, Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_smul, smul_smul, mul_comm 3 _]
  have hcontr_base :
      (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
          ((if a = c then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp d))) =
      (2 * F2) • (1 : C) := by
    let G : Fin dp → Fin dp → ℝ := fun b d =>
      ∑ a : Fin dp, ∑ m : Fin dk ⊕ Fin dp,
        (Sum.elim ηk ηp m)⁻¹ * (ηp a)⁻¹ * f m (.inr a) (.inr b) * f m (.inr a) (.inr d)
    have hG_symm : ∀ b d, G b d = G d b := by
      intro b d
      dsimp [G]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun m _ => ?_
      ring_nf
    have hre : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
          ((if a = c then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp d))) =
        (2 : ℝ) • ∑ b : Fin dp, ∑ d : Fin dp, G b d • (γUp γ ηp b * γUp γ ηp d) := by
      have hcol : ∀ a b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
            ((if a = c then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp d)) =
          ∑ d : Fin dp, (2 * ∑ m : Fin dk ⊕ Fin dp,
            (Sum.elim ηk ηp m)⁻¹ * (ηp a)⁻¹ * f m (.inr a) (.inr b) * f m (.inr a) (.inr d)) •
            (γUp γ ηp b * γUp γ ηp d) := by
        intro a b
        rw [Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun d _ => by simp [Ne.symm hc])
          (fun ha => absurd (Finset.mem_univ a) ha)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [if_pos rfl, smul_smul]
        apply congrArg (fun r : ℝ => r • (γUp γ ηp b * γUp γ ηp d))
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hcol]
      calc
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ d : Fin dp,
            (2 * ∑ m : Fin dk ⊕ Fin dp,
              (Sum.elim ηk ηp m)⁻¹ * (ηp a)⁻¹ * f m (.inr a) (.inr b) * f m (.inr a) (.inr d)) •
              (γUp γ ηp b * γUp γ ηp d)) =
            (2 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp, ∑ d : Fin dp,
              (∑ m : Fin dk ⊕ Fin dp,
                (Sum.elim ηk ηp m)⁻¹ * (ηp a)⁻¹ * f m (.inr a) (.inr b) * f m (.inr a) (.inr d)) •
                (γUp γ ηp b * γUp γ ηp d) := by
          calc
            (∑ a : Fin dp, ∑ b : Fin dp, ∑ d : Fin dp,
                (2 * ∑ m : Fin dk ⊕ Fin dp,
                  (Sum.elim ηk ηp m)⁻¹ * (ηp a)⁻¹ * f m (.inr a) (.inr b) * f m (.inr a) (.inr d)) •
                  (γUp γ ηp b * γUp γ ηp d)) =
                ∑ a : Fin dp, ∑ b : Fin dp, ∑ d : Fin dp,
                  (2 : ℝ) • ((∑ m : Fin dk ⊕ Fin dp,
                    (Sum.elim ηk ηp m)⁻¹ * (ηp a)⁻¹ * f m (.inr a) (.inr b) * f m (.inr a) (.inr d)) •
                    (γUp γ ηp b * γUp γ ηp d)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              refine Finset.sum_congr rfl fun b _ => ?_
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [← smul_smul]
            _ = (2 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp, ∑ d : Fin dp,
                (∑ m : Fin dk ⊕ Fin dp,
                  (Sum.elim ηk ηp m)⁻¹ * (ηp a)⁻¹ * f m (.inr a) (.inr b) * f m (.inr a) (.inr d)) •
                  (γUp γ ηp b * γUp γ ηp d) := by
              simp_rw [← Finset.smul_sum]
        _ = (2 : ℝ) • ∑ b : Fin dp, ∑ d : Fin dp,
              (∑ a : Fin dp, ∑ m : Fin dk ⊕ Fin dp,
                (Sum.elim ηk ηp m)⁻¹ * (ηp a)⁻¹ * f m (.inr a) (.inr b) * f m (.inr a) (.inr d)) •
                (γUp γ ηp b * γUp γ ηp d) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_smul]
        _ = (2 : ℝ) • ∑ b : Fin dp, ∑ d : Fin dp,
              G b d • (γUp γ ηp b * γUp γ ηp d) := by
          congr 1
    rw [hre, γUp_symmetric_bilin_sum γ ηp hηp hγ G hG_symm, smul_smul]
    congr 1
    dsimp [G, F2]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
    rw [(f_cyclic f h12 h23 (.inr a) (.inr b) m).2]
    ring
  have hcontr : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
      (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
        ((2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp d)) -
          (if b = c then 2 * (ηp b)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp d) -
          (if a = b then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp c * γUp γ ηp d))) =
      (6 * F2) • (1 : C) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    have htA : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
          ((2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp d)))) =
        (4 * F2) • (1 : C) := by
      have h2 : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
            ((2 : ℝ) • ((if a = c then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp d)))) =
          (2 : ℝ) • (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
            (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
              ((if a = c then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp b * γUp γ ηp d))) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
        simp only [smul_smul]
        congr 1; ring
      rw [h2, hcontr_base, smul_smul]; congr 1; ring
    have htB : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
          ((if b = c then 2 * (ηp b)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp d))) =
        -(2 * F2) • (1 : C) := by
      rw [Finset.sum_comm]
      have hsw : (∑ b : Fin dp, ∑ a : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
            ((if b = c then 2 * (ηp b)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp d))) =
          -(∑ b : Fin dp, ∑ a : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
            (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr b) (.inr a) * f m (.inr c) (.inr d)) •
              ((if b = c then 2 * (ηp b)⁻¹ else 0) • (γUp γ ηp a * γUp γ ηp d))) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
        rw [← neg_smul]; congr 1
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ => ?_
        rw [h23 m (.inr a) (.inr b)]; ring
      rw [hsw, hcontr_base, neg_smul]
    have htC : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
        (∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ * f m (.inr a) (.inr b) * f m (.inr c) (.inr d)) •
          ((if a = b then 2 * (ηp a)⁻¹ else 0) • (γUp γ ηp c * γUp γ ηp d))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun c _ =>
        Finset.sum_eq_zero fun d _ => by simp [Ne.symm hb])
        (fun ha => absurd (Finset.mem_univ a) ha)]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
      have hself : ∀ m, f m (.inr a) (.inr a) = 0 := fun m => by
        have h := h23 m (.inr a) (.inr a); linarith
      simp [hself]
    rw [htA, htB, htC, sub_zero, neg_smul, sub_neg_eq_add, ← add_smul]
    congr 1; ring
  rw [hS_3, hcontr] at hJac2_simp
  have hS_eq3 : (3 : ℝ) • S = -(6 * F2) • (1 : C) := by
    have h1 := eq_neg_of_add_eq_zero_left hJac2_simp
    simpa [neg_smul] using h1
  calc (∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x)) + ∑ i : Fin dk, (ηk i)⁻¹ • (Bk i * Bk i)
      = S := hS_split
    _ = (1 / 3 : ℝ) • ((3 : ℝ) • S) := by rw [smul_smul]; norm_num
    _ = (1 / 3 : ℝ) • (-(6 * F2) • (1 : C)) := by rw [hS_eq3]
    _ = (-2 * F2) • (1 : C) := by rw [smul_smul]; congr 1; ring

private lemma clifford_cubic_plus_adCl_sq {dk dp : ℕ} (γ : Fin dp → C)
    (ηk : Fin dk → ℝ) (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ)
    (hηp : ∀ a, ηp a ≠ 0)
    (h12 : ∀ x y z, f x y z = -f y x z) (h23 : ∀ x y z, f x y z = -f x z y)
    (hred : ∀ i j : Fin dk, ∀ a : Fin dp, f (.inl i) (.inl j) (.inr a) = 0)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then 2 * ηp a else 0) • (1 : C))
    (hJacobi : ∀ w x y z : Fin dk ⊕ Fin dp,
      ∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
        (f w x m * f m y z + f x y m * f m w z + f y w m * f m x z) = 0) :
    kostantRelCubicCl γ ηp f * kostantRelCubicCl γ ηp f +
      ∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i) =
      -(weylNormSq f (Sum.elim ηk ηp) -
        weylNormSq (fun i j l => f (.inl i) (.inl j) (.inl l)) ηk) • (1 : C) := by
  let Q := kostantRelCubicCl (dk := dk) γ ηp f
  let Bp := fun x : Fin dp => ∑ a : Fin dp, ∑ b : Fin dp,
    f (.inr x) (.inr a) (.inr b) • (γUp γ ηp a * γUp γ ηp b)
  let Bk := fun i : Fin dk => ∑ a : Fin dp, ∑ b : Fin dp,
    f (.inl i) (.inr a) (.inr b) • (γUp γ ηp a * γUp γ ηp b)
  let F2p := ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
    (ηp a)⁻¹ * (ηp b)⁻¹ * (ηp c)⁻¹ * (f (.inr a) (.inr b) (.inr c)) ^ 2
  let F2k := ∑ i : Fin dk, ∑ a : Fin dp, ∑ b : Fin dp,
    (ηk i)⁻¹ * (ηp a)⁻¹ * (ηp b)⁻¹ * (f (.inl i) (.inr a) (.inr b)) ^ 2
  let F2g := ∑ a : Fin dp, ∑ b : Fin dp, ∑ m : Fin dk ⊕ Fin dp,
    (ηp a)⁻¹ * (ηp b)⁻¹ * (Sum.elim ηk ηp m)⁻¹ * (f (.inr a) (.inr b) m) ^ 2
  have hQ_sub := clifford_cubic_sq_sub_Bpsq γ ηp (fun a b c => f (.inr a) (.inr b) (.inr c))
    hηp (fun a b c => h12 (.inr a) (.inr b) (.inr c)) (fun a b c => h23 (.inr a) (.inr b) (.inr c)) hγ
  have hB_sum := Bpsq_plus_Bksq_eq_scalar γ ηk ηp f hηp h12 h23 hγ hJacobi
  have hQ_sub' : (16 : ℝ) • (Q * Q) - ∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x) =
      ((4 / 3 : ℝ) * F2p) • (1 : C) := by
    simpa [Q, Bp, F2p, kostantRelCubicCl] using hQ_sub
  have hB_sum' : (∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x)) +
      ∑ i : Fin dk, (ηk i)⁻¹ • (Bk i * Bk i) = (-2 * F2g) • (1 : C) := by
    simpa [Bp, Bk, F2g] using hB_sum
  have had : (∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i)) =
      (1 / 16 : ℝ) • ∑ i : Fin dk, (ηk i)⁻¹ • (Bk i * Bk i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (ηk i)⁻¹ • ((-(1 / 4 : ℝ) • Bk i) * (-(1 / 4 : ℝ) • Bk i)) = _
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  have h16 : (16 : ℝ) • (Q * Q + ∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i)) =
      ((4 / 3 : ℝ) * F2p - 2 * F2g) • (1 : C) := by
    rw [smul_add, had, smul_smul, show (16 : ℝ) * (1 / 16 : ℝ) = 1 by norm_num, one_smul]
    have hcomb : (16 : ℝ) • (Q * Q) + ∑ i : Fin dk, (ηk i)⁻¹ • (Bk i * Bk i) =
        ((16 : ℝ) • (Q * Q) - ∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x)) +
        ((∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x)) + ∑ i : Fin dk, (ηk i)⁻¹ • (Bk i * Bk i)) := by
      abel
    rw [hcomb]
    change ((16 : ℝ) • (Q * Q) - ∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x)) +
        ((∑ x : Fin dp, (ηp x)⁻¹ • (Bp x * Bp x)) + ∑ i : Fin dk, (ηk i)⁻¹ • (Bk i * Bk i)) = _
    rw [hQ_sub', hB_sum', ← add_smul]
    congr 1; ring
  have hF2g_split : F2g = F2p + F2k := by
    have hKPP : (∑ a : Fin dp, ∑ b : Fin dp, ∑ i : Fin dk,
        (ηp a)⁻¹ * (ηp b)⁻¹ * (ηk i)⁻¹ * (f (.inr a) (.inr b) (.inl i)) ^ 2) = F2k := by
      calc
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ i : Fin dk,
            (ηp a)⁻¹ * (ηp b)⁻¹ * (ηk i)⁻¹ * (f (.inr a) (.inr b) (.inl i)) ^ 2) =
          ∑ a : Fin dp, ∑ i : Fin dk, ∑ b : Fin dp,
            (ηp a)⁻¹ * (ηp b)⁻¹ * (ηk i)⁻¹ * (f (.inr a) (.inr b) (.inl i)) ^ 2 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ i : Fin dk, ∑ a : Fin dp, ∑ b : Fin dp,
            (ηp a)⁻¹ * (ηp b)⁻¹ * (ηk i)⁻¹ * (f (.inr a) (.inr b) (.inl i)) ^ 2 := by
              rw [Finset.sum_comm]
        _ = F2k := by
          dsimp [F2k]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => ?_
          rw [(f_cyclic f h12 h23 (.inl i) (.inr a) (.inr b)).1]
          ring
    have hPKP : (∑ a : Fin dp, ∑ i : Fin dk, ∑ b : Fin dp,
        (ηp a)⁻¹ * (ηk i)⁻¹ * (ηp b)⁻¹ * (f (.inr a) (.inl i) (.inr b)) ^ 2) = F2k := by
      calc
        (∑ a : Fin dp, ∑ i : Fin dk, ∑ b : Fin dp,
            (ηp a)⁻¹ * (ηk i)⁻¹ * (ηp b)⁻¹ * (f (.inr a) (.inl i) (.inr b)) ^ 2) =
          ∑ i : Fin dk, ∑ a : Fin dp, ∑ b : Fin dp,
            (ηp a)⁻¹ * (ηk i)⁻¹ * (ηp b)⁻¹ * (f (.inr a) (.inl i) (.inr b)) ^ 2 := by
              rw [Finset.sum_comm]
        _ = F2k := by
          dsimp [F2k]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => ?_
          rw [h12 (.inr a) (.inl i) (.inr b)]
          ring
    have hPPart : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
        (ηp a)⁻¹ * (ηp b)⁻¹ * (ηp c)⁻¹ * (f (.inr a) (.inr b) (.inr c)) ^ 2) = F2p := rfl
    calc F2g =
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ i : Fin dk,
          (ηp a)⁻¹ * (ηp b)⁻¹ * (ηk i)⁻¹ * (f (.inr a) (.inr b) (.inl i)) ^ 2) +
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
          (ηp a)⁻¹ * (ηp b)⁻¹ * (ηp c)⁻¹ * (f (.inr a) (.inr b) (.inr c)) ^ 2) := by
          dsimp [F2g]
          simp_rw [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Finset.sum_add_distrib]
      _ = F2k + F2p := by rw [hKPP, hPPart]
      _ = F2p + F2k := by ring
  have hweyl_split :
      weylNormSq f (Sum.elim ηk ηp) -
        weylNormSq (fun i j l => f (.inl i) (.inl j) (.inl l)) ηk =
      (1 / 24 : ℝ) * (F2p + 3 * F2k) := by
    unfold weylNormSq
    simp_rw [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hzero_k : ∀ i j : Fin dk, ∀ a : Fin dp, f (.inl i) (.inl j) (.inr a) ^ 2 = 0 :=
      fun i j a => by rw [hred i j a]; norm_num
    have hzero_k2 : ∀ i : Fin dk, ∀ a : Fin dp, ∀ j : Fin dk, f (.inl i) (.inr a) (.inl j) ^ 2 = 0 :=
      fun i a j => by rw [h23 (.inl i) (.inr a) (.inl j), hred i j a]; norm_num
    have hzero_k3 : ∀ a : Fin dp, ∀ i j : Fin dk, f (.inr a) (.inl i) (.inl j) ^ 2 = 0 :=
      fun a i j => by
        rw [(f_cyclic f h12 h23 (.inr a) (.inl i) (.inl j)).1.symm, hred i j a]
        norm_num
    have hk_ab : ∀ (i : Fin dk) (a b : Fin dp),
        f (.inl i) (.inr a) (.inr b) ^ 2 = f (.inr a) (.inr b) (.inl i) ^ 2 ∧
        f (.inr a) (.inl i) (.inr b) ^ 2 = f (.inl i) (.inr a) (.inr b) ^ 2 ∧
        f (.inr a) (.inr b) (.inl i) ^ 2 = f (.inl i) (.inr a) (.inr b) ^ 2 := by
      intro i a b
      refine ⟨?_, ?_, ?_⟩
      · rw [(f_cyclic f h12 h23 (.inl i) (.inr a) (.inr b)).1]
      · rw [h12 (.inr a) (.inl i) (.inr b)]; ring
      · exact (show f (.inl i) (.inr a) (.inr b) ^ 2 =
          f (.inr a) (.inr b) (.inl i) ^ 2 from by
            rw [(f_cyclic f h12 h23 (.inl i) (.inr a) (.inr b)).1]).symm
    have hS_iab : (∑ a : Fin dp, ∑ b : Fin dp, ∑ i : Fin dk,
        (ηp a)⁻¹ * (ηp b)⁻¹ * (ηk i)⁻¹ * f (.inr a) (.inr b) (.inl i) ^ 2) = F2k := by
      calc
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ i : Fin dk,
            (ηp a)⁻¹ * (ηp b)⁻¹ * (ηk i)⁻¹ * f (.inr a) (.inr b) (.inl i) ^ 2) =
          ∑ a : Fin dp, ∑ i : Fin dk, ∑ b : Fin dp,
            (ηp a)⁻¹ * (ηp b)⁻¹ * (ηk i)⁻¹ * f (.inr a) (.inr b) (.inl i) ^ 2 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ i : Fin dk, ∑ a : Fin dp, ∑ b : Fin dp,
            (ηp a)⁻¹ * (ηp b)⁻¹ * (ηk i)⁻¹ * f (.inr a) (.inr b) (.inl i) ^ 2 := by
              rw [Finset.sum_comm]
        _ = F2k := by
          dsimp [F2k]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => ?_
          rw [(f_cyclic f h12 h23 (.inl i) (.inr a) (.inr b)).1]
          ring
    have hS_aib : (∑ a : Fin dp, ∑ i : Fin dk, ∑ b : Fin dp,
        (ηp a)⁻¹ * (ηk i)⁻¹ * (ηp b)⁻¹ * f (.inr a) (.inl i) (.inr b) ^ 2) = F2k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by rw [(hk_ab i a b).2.1]; ring
    simp only [hzero_k, hzero_k2, hzero_k3, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    simp_rw [Finset.sum_add_distrib]
    rw [hS_iab, hS_aib]
    have hS_iab0 : (∑ i : Fin dk, ∑ a : Fin dp, ∑ b : Fin dp,
        (ηk i)⁻¹ * (ηp a)⁻¹ * (ηp b)⁻¹ * f (.inl i) (.inr a) (.inr b) ^ 2) = F2k := rfl
    rw [hS_iab0]
    dsimp [F2p]
    ring
  calc Q * Q + ∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i)
      = (1 / 16 : ℝ) • ((16 : ℝ) • (Q * Q + ∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i))) := by
          rw [smul_smul]; norm_num
    _ = (1 / 16 : ℝ) • (((4 / 3 : ℝ) * F2p - 2 * F2g) • (1 : C)) := by rw [h16]
    _ = -(weylNormSq f (Sum.elim ηk ηp) -
          weylNormSq (fun i j l => f (.inl i) (.inl j) (.inl l)) ηk) • (1 : C) := by
          rw [smul_smul, hF2g_split, hweyl_split]
          change ((1 / 16 : ℝ) * ((4 / 3 : ℝ) * F2p - 2 * (F2p + F2k))) • (1 : C) =
            (-((1 / 24 : ℝ) * (F2p + 3 * F2k))) • (1 : C)
          apply congrArg (fun r : ℝ => r • (1 : C))
          ring

end KostantProofHelpers

section KostantMainTheorems

variable {U C : Type*} [Ring U] [Algebra ℝ U] [Ring C] [Algebra ℝ C]

/-- Commutativity of the relative Kostant cubic Dirac operator with the diagonal `𝔨`-embedding:
`[Δ(k_i), D(𝔤, 𝔨)] = 0` for every `i : Fin dk`. -/
theorem kostant_rel_cubic_dirac_comm_diagK {dk dp : ℕ}
    (k : Fin dk → U) (p : Fin dp → U) (γ : Fin dp → C)
    (ηk : Fin dk → ℝ) (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ)
    (hηp : ∀ a, ηp a ≠ 0)
    (h12 : ∀ x y z, f x y z = -f y x z)
    (h23 : ∀ x y z, f x y z = -f x z y)
    (hred : ∀ i j : Fin dk, ∀ a : Fin dp, f (.inl i) (.inl j) (.inr a) = 0)
    (hLieKP : ∀ i : Fin dk, ∀ a : Fin dp,
      k i * p a - p a * k i = ∑ b : Fin dp, ((ηp b)⁻¹ * f (.inl i) (.inr a) (.inr b)) • p b)
    (hγ : ∀ a b : Fin dp, γ a * γ b + γ b * γ a = (if a = b then 2 * ηp a else 0) • (1 : C))
    (hJacobi : ∀ w x y z : Fin dk ⊕ Fin dp,
      ∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
        (f w x m * f m y z + f x y m * f m w z + f y w m * f m x z) = 0)
    (i : Fin dk) :
    diagK k γ ηp f i * kostantRelCubicDirac p γ ηp f -
      kostantRelCubicDirac p γ ηp f * diagK k γ ηp f i = 0 := by
  let Lp : U ⊗[ℝ] C := ∑ a : Fin dp, p a ⊗ₜ[ℝ] γUp γ ηp a
  let Qp : C := kostantRelCubicCl γ ηp f
  have hcomm_L : diagK k γ ηp f i * Lp - Lp * diagK k γ ηp f i = 0 := by
    have hk_L : (k i ⊗ₜ[ℝ] (1 : C)) * Lp - Lp * (k i ⊗ₜ[ℝ] (1 : C)) =
        ∑ a : Fin dp, ∑ b : Fin dp,
          ((ηp b)⁻¹ * f (.inl i) (.inr a) (.inr b)) • (p b ⊗ₜ[ℝ] γUp γ ηp a) := by
      dsimp [Lp]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        ← TensorProduct.sub_tmul, hLieKP i a, TensorProduct.sum_tmul,
        TensorProduct.smul_tmul']
    have had_L : ((1 : U) ⊗ₜ[ℝ] adCl γ ηp f i) * Lp - Lp * ((1 : U) ⊗ₜ[ℝ] adCl γ ηp f i) =
        ∑ a : Fin dp, ∑ b : Fin dp,
          ((ηp a)⁻¹ * f (.inl i) (.inr a) (.inr b)) • (p a ⊗ₜ[ℝ] γUp γ ηp b) := by
      dsimp [Lp]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        ← TensorProduct.tmul_sub, adCl_comm_γUp γ ηp f hηp h23 hγ i a,
        TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    have hsw : (∑ a : Fin dp, ∑ b : Fin dp,
        ((ηp b)⁻¹ * f (.inl i) (.inr a) (.inr b)) • (p b ⊗ₜ[ℝ] γUp γ ηp a)) =
        -(∑ a : Fin dp, ∑ b : Fin dp,
          ((ηp a)⁻¹ * f (.inl i) (.inr a) (.inr b)) • (p a ⊗ₜ[ℝ] γUp γ ηp b)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h23 (.inl i) (.inr a) (.inr b), ← neg_smul]; congr 1; ring
    have hdecomp : diagK k γ ηp f i * Lp - Lp * diagK k γ ηp f i =
        ((k i ⊗ₜ[ℝ] (1 : C)) * Lp - Lp * (k i ⊗ₜ[ℝ] (1 : C))) +
        (((1 : U) ⊗ₜ[ℝ] adCl γ ηp f i) * Lp - Lp * ((1 : U) ⊗ₜ[ℝ] adCl γ ηp f i)) := by
      dsimp [diagK]; noncomm_ring
    rw [hdecomp, hk_L, had_L, hsw, neg_add_cancel]
  have hcomm_Q : adCl γ ηp f i * Qp - Qp * adCl γ ηp f i = 0 := by
    let A := adCl γ ηp f i
    have had_inv : ∀ d b c : Fin dp,
        ∑ a : Fin dp, (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c) +
          f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c) +
          f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a)) = 0 := by
      intro d b c
      have hj := hJacobi (.inl i) (.inr b) (.inr c) (.inr d)
      rw [Fintype.sum_sum_type] at hj
      have hzero_inl : (∑ j : Fin dk, (Sum.elim ηk ηp (.inl j))⁻¹ *
          (f (.inl i) (.inr b) (.inl j) * f (.inl j) (.inr c) (.inr d) +
           f (.inr b) (.inr c) (.inl j) * f (.inl j) (.inl i) (.inr d) +
           f (.inr c) (.inl i) (.inl j) * f (.inl j) (.inr b) (.inr d))) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have h1 : f (.inl i) (.inr b) (.inl j) = 0 := by
          rw [h23 (.inl i) (.inr b) (.inl j), hred i j b, neg_zero]
        have h2 : f (.inl j) (.inl i) (.inr d) = 0 := hred j i d
        have h3 : f (.inr c) (.inl i) (.inl j) = 0 := by
          rw [(f_cyclic f h12 h23 (.inr c) (.inl i) (.inl j)).1.symm, hred i j c]
        simp [h1, h2, h3]
      rw [hzero_inl, zero_add] at hj
      simp only [Sum.elim_inr] at hj
      have hsum_neg :
          (∑ a : Fin dp, (ηp a)⁻¹ *
            (f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c) +
             f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c) +
             f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a))) =
          -(∑ a : Fin dp, (ηp a)⁻¹ *
            (f (.inl i) (.inr b) (.inr a) * f (.inr a) (.inr c) (.inr d) +
             f (.inr b) (.inr c) (.inr a) * f (.inr a) (.inl i) (.inr d) +
             f (.inr c) (.inl i) (.inr a) * f (.inr a) (.inr b) (.inr d))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have p1 : f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c) =
            -(f (.inr b) (.inr c) (.inr a) * f (.inr a) (.inl i) (.inr d)) := by
          rw [(f_cyclic f h12 h23 (.inr a) (.inr b) (.inr c)).1.symm,
              h12 (.inr a) (.inl i) (.inr d)]
          ring
        have p2 : f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c) =
            -(f (.inl i) (.inr b) (.inr a) * f (.inr a) (.inr c) (.inr d)) := by
          rw [h23 (.inl i) (.inr b) (.inr a),
              (f_cyclic f h12 h23 (.inr a) (.inr c) (.inr d)).2.symm]
          ring
        have p3 : f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a) =
            -(f (.inr c) (.inl i) (.inr a) * f (.inr a) (.inr b) (.inr d)) := by
          rw [(f_cyclic f h12 h23 (.inl i) (.inr a) (.inr c)).2,
              h23 (.inr a) (.inr b) (.inr d),
              (f_cyclic f h12 h23 (.inr d) (.inr b) (.inr a)).2]
          ring
        rw [p1, p2, p3]
        ring
      calc
        (∑ a : Fin dp, (ηp a)⁻¹ *
            (f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c) +
             f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c) +
             f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a))) = _ := hsum_neg
        _ = 0 := by rw [hj]; simp
    dsimp [Qp, kostantRelCubicCl]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    have hsum : A * (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
          f (.inr a) (.inr b) (.inr c) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) -
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
          f (.inr a) (.inr b) (.inr c) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) * A = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      have h3 : (∑ a : Fin dp, (A * ∑ b : Fin dp, ∑ c : Fin dp,
            f (.inr a) (.inr b) (.inr c) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c) -
          (∑ b : Fin dp, ∑ c : Fin dp,
            f (.inr a) (.inr b) (.inr c) • (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) * A)) =
          ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, f (.inr a) (.inr b) (.inr c) •
            ((A * γUp γ ηp a - γUp γ ηp a * A) * (γUp γ ηp b * γUp γ ηp c) +
             γUp γ ηp a * (A * γUp γ ηp b - γUp γ ηp b * A) * γUp γ ηp c +
             (γUp γ ηp a * γUp γ ηp b) * (A * γUp γ ηp c - γUp γ ηp c * A)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
        congr 1; noncomm_ring
      rw [h3]
      dsimp [A]
      simp_rw [adCl_comm_γUp γ ηp f hηp h23 hγ i]
      simp only [Finset.sum_mul, Finset.mul_sum,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, Finset.smul_sum,
        Finset.sum_add_distrib]
      have hsum_addC (g h : Fin dp → C) :
          (∑ x, g x) + (∑ x, h x) = ∑ x, (g x + h x) := by
        simpa only [Finset.sum] using
          (Finset.sum_add_distrib (s := Finset.univ) (f := g) (g := h)).symm
      have hsum_addR (g h : Fin dp → ℝ) :
          (∑ x, g x) + (∑ x, h x) = ∑ x, (g x + h x) := by
        simpa only [Finset.sum] using
          (Finset.sum_add_distrib (s := Finset.univ) (f := g) (g := h)).symm
      have hsum_zeroC (g : Fin dp → C)
          (hg : ∀ x, g x = 0) : (∑ x, g x) = 0 := by
        simpa only [Finset.sum] using
          (Finset.sum_eq_zero (s := Finset.univ) fun x _ => hg x)
      -- Reindex each fourfold sum by the permutation that places the
      -- Clifford factors in the common order `γ_d γ_b γ_c`.
      have ht1 : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (f (.inr a) (.inr b) (.inr c) * ((ηp a)⁻¹ * f (.inl i) (.inr a) (.inr d))) •
            (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c)) =
          ∑ d : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
            (∑ a : Fin dp, (ηp a)⁻¹ * f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c)) •
              (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c) := by
        let e : (Fin dp × Fin dp × Fin dp × Fin dp) ≃
            (Fin dp × Fin dp × Fin dp × Fin dp) :=
          { toFun := fun x : Fin dp × Fin dp × Fin dp × Fin dp =>
              (x.2.2.2, x.2.1, x.2.2.1, x.1)
            invFun := fun x : Fin dp × Fin dp × Fin dp × Fin dp =>
              (x.2.2.2, x.2.1, x.2.2.1, x.1)
            left_inv := by intro x; rcases x with ⟨a, b, c, d⟩; rfl
            right_inv := by intro x; rcases x with ⟨a, b, c, d⟩; rfl }
        have hdist (d b c : Fin dp) :
            (∑ a : Fin dp, (ηp a)⁻¹ * f (.inl i) (.inr a) (.inr d) *
              f (.inr a) (.inr b) (.inr c)) •
                (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c) =
              ∑ a : Fin dp,
                ((ηp a)⁻¹ * f (.inl i) (.inr a) (.inr d) *
                  f (.inr a) (.inr b) (.inr c)) •
                  (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c) := by
          simpa using (Finset.sum_smul
            (f := fun a : Fin dp => (ηp a)⁻¹ * f (.inl i) (.inr a) (.inr d) *
              f (.inr a) (.inr b) (.inr c))
            (s := Finset.univ)
            (x := γUp γ ηp d * γUp γ ηp b * γUp γ ηp c))
        simp_rw [hdist]
        simp only [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        rintro ⟨a, b, c, d⟩
        dsimp [e]
        congr 1
        ring
      have ht2 : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (f (.inr a) (.inr b) (.inr c) * ((ηp b)⁻¹ * f (.inl i) (.inr b) (.inr d))) •
            (γUp γ ηp a * γUp γ ηp d * γUp γ ηp c)) =
          ∑ d : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
            (∑ a : Fin dp, (ηp a)⁻¹ * f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c)) •
              (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c) := by
        let e : (Fin dp × Fin dp × Fin dp × Fin dp) ≃
            (Fin dp × Fin dp × Fin dp × Fin dp) :=
          { toFun := fun x : Fin dp × Fin dp × Fin dp × Fin dp =>
              (x.1, x.2.2.2, x.2.2.1, x.2.1)
            invFun := fun x : Fin dp × Fin dp × Fin dp × Fin dp =>
              (x.1, x.2.2.2, x.2.2.1, x.2.1)
            left_inv := by intro x; rcases x with ⟨a, b, c, d⟩; rfl
            right_inv := by intro x; rcases x with ⟨a, b, c, d⟩; rfl }
        have hdist (d b c : Fin dp) :
            (∑ a : Fin dp, (ηp a)⁻¹ * f (.inl i) (.inr a) (.inr b) *
              f (.inr d) (.inr a) (.inr c)) •
                (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c) =
              ∑ a : Fin dp,
                ((ηp a)⁻¹ * f (.inl i) (.inr a) (.inr b) *
                  f (.inr d) (.inr a) (.inr c)) •
                  (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c) := by
          simpa using (Finset.sum_smul
            (f := fun a : Fin dp => (ηp a)⁻¹ * f (.inl i) (.inr a) (.inr b) *
              f (.inr d) (.inr a) (.inr c))
            (s := Finset.univ)
            (x := γUp γ ηp d * γUp γ ηp b * γUp γ ηp c))
        simp_rw [hdist]
        simp only [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        rintro ⟨a, b, c, d⟩
        dsimp [e]
        congr 1
        ring
      have ht3 : (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp, ∑ d : Fin dp,
          (f (.inr a) (.inr b) (.inr c) * ((ηp c)⁻¹ * f (.inl i) (.inr c) (.inr d))) •
            (γUp γ ηp a * γUp γ ηp b * γUp γ ηp d)) =
          ∑ d : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
            (∑ a : Fin dp, (ηp a)⁻¹ * f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a)) •
              (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c) := by
        let e : (Fin dp × Fin dp × Fin dp × Fin dp) ≃
            (Fin dp × Fin dp × Fin dp × Fin dp) :=
          { toFun := fun x : Fin dp × Fin dp × Fin dp × Fin dp =>
              (x.1, x.2.1, x.2.2.2, x.2.2.1)
            invFun := fun x : Fin dp × Fin dp × Fin dp × Fin dp =>
              (x.1, x.2.1, x.2.2.2, x.2.2.1)
            left_inv := by intro x; rcases x with ⟨a, b, c, d⟩; rfl
            right_inv := by intro x; rcases x with ⟨a, b, c, d⟩; rfl }
        have hdist (d b c : Fin dp) :
            (∑ a : Fin dp, (ηp a)⁻¹ * f (.inl i) (.inr a) (.inr c) *
              f (.inr d) (.inr b) (.inr a)) •
                (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c) =
              ∑ a : Fin dp,
                ((ηp a)⁻¹ * f (.inl i) (.inr a) (.inr c) *
                  f (.inr d) (.inr b) (.inr a)) •
                  (γUp γ ηp d * γUp γ ηp b * γUp γ ηp c) := by
          simpa using (Finset.sum_smul
            (f := fun a : Fin dp => (ηp a)⁻¹ * f (.inl i) (.inr a) (.inr c) *
              f (.inr d) (.inr b) (.inr a))
            (s := Finset.univ)
            (x := γUp γ ηp d * γUp γ ηp b * γUp γ ηp c))
        simp_rw [hdist]
        simp only [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ ?_
        rintro ⟨a, b, c, d⟩
        dsimp [e]
        congr 1
        ring
      simp_rw [mul_assoc] at ht1 ht2 ht3 ⊢
      rw [ht1, ht2, ht3]
      let T1 : Fin dp → C := fun d =>
        ∑ b : Fin dp, ∑ c : Fin dp,
          (∑ a : Fin dp, (ηp a)⁻¹ *
            (f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c))) •
            (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))
      let T2 : Fin dp → C := fun d =>
        ∑ b : Fin dp, ∑ c : Fin dp,
          (∑ a : Fin dp, (ηp a)⁻¹ *
            (f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c))) •
            (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))
      let T3 : Fin dp → C := fun d =>
        ∑ b : Fin dp, ∑ c : Fin dp,
          (∑ a : Fin dp, (ηp a)⁻¹ *
            (f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a))) •
            (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))
      change ((∑ d : Fin dp, T1 d) + (∑ d : Fin dp, T2 d)) +
        (∑ d : Fin dp, T3 d) = 0
      rw [hsum_addC T1 T2,
        hsum_addC (fun d => T1 d + T2 d) T3]
      apply hsum_zeroC
      intro d
      let B1 : Fin dp → C := fun b =>
        ∑ c : Fin dp,
          (∑ a : Fin dp, (ηp a)⁻¹ *
            (f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c))) •
            (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))
      let B2 : Fin dp → C := fun b =>
        ∑ c : Fin dp,
          (∑ a : Fin dp, (ηp a)⁻¹ *
            (f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c))) •
            (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))
      let B3 : Fin dp → C := fun b =>
        ∑ c : Fin dp,
          (∑ a : Fin dp, (ηp a)⁻¹ *
            (f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a))) •
            (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))
      change ((∑ b : Fin dp, B1 b) + (∑ b : Fin dp, B2 b)) +
        (∑ b : Fin dp, B3 b) = 0
      rw [hsum_addC B1 B2,
        hsum_addC (fun b => B1 b + B2 b) B3]
      apply hsum_zeroC
      intro b
      let C1 : Fin dp → C := fun c =>
        (∑ a : Fin dp, (ηp a)⁻¹ *
          (f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c))) •
          (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))
      let C2 : Fin dp → C := fun c =>
        (∑ a : Fin dp, (ηp a)⁻¹ *
          (f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c))) •
          (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))
      let C3 : Fin dp → C := fun c =>
        (∑ a : Fin dp, (ηp a)⁻¹ *
          (f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a))) •
          (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))
      change ((∑ c : Fin dp, C1 c) + (∑ c : Fin dp, C2 c)) +
        (∑ c : Fin dp, C3 c) = 0
      rw [hsum_addC C1 C2,
        hsum_addC (fun c => C1 c + C2 c) C3]
      apply hsum_zeroC
      intro c
      change (((∑ a : Fin dp,
          (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr d) *
            f (.inr a) (.inr b) (.inr c))) •
            (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c)) +
        (∑ a : Fin dp,
          (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr b) *
            f (.inr d) (.inr a) (.inr c))) •
            (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))) +
        (∑ a : Fin dp,
          (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr c) *
            f (.inr d) (.inr b) (.inr a))) •
            (γUp γ ηp d * (γUp γ ηp b * γUp γ ηp c))) = 0
      rw [← add_smul, ← add_smul]
      rw [hsum_addR (fun a =>
            (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr d) *
              f (.inr a) (.inr b) (.inr c)))
            (fun a =>
            (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr b) *
              f (.inr d) (.inr a) (.inr c))),
        hsum_addR (fun a =>
            (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr d) *
              f (.inr a) (.inr b) (.inr c)) +
            (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr b) *
              f (.inr d) (.inr a) (.inr c)))
            (fun a =>
            (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr c) *
              f (.inr d) (.inr b) (.inr a)))]
      have hsum_coeff : ∑ a : Fin dp,
          ((ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c)) +
           (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c)) +
           (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a))) = 0 := by
        calc ∑ a : Fin dp,
            ((ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c)) +
             (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c)) +
             (ηp a)⁻¹ * (f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a))) =
            ∑ a : Fin dp, (ηp a)⁻¹ *
              (f (.inl i) (.inr a) (.inr d) * f (.inr a) (.inr b) (.inr c) +
               f (.inl i) (.inr a) (.inr b) * f (.inr d) (.inr a) (.inr c) +
               f (.inl i) (.inr a) (.inr c) * f (.inr d) (.inr b) (.inr a)) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                ring
          _ = 0 := had_inv d b c
      rw [hsum_coeff, zero_smul]
    change (-(1 / 12 : ℝ)) •
      (A * (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
          f (.inr a) (.inr b) (.inr c) •
            (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) -
        (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
          f (.inr a) (.inr b) (.inr c) •
            (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) * A) = 0
    calc (-(1 / 12 : ℝ)) •
          (A * (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
              f (.inr a) (.inr b) (.inr c) •
                (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) -
            (∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
              f (.inr a) (.inr b) (.inr c) •
                (γUp γ ηp a * γUp γ ηp b * γUp γ ηp c)) * A) =
        (-(1 / 12 : ℝ)) • 0 := by rw [hsum]
      _ = 0 := smul_zero _
  have hcomb : diagK k γ ηp f i * kostantRelCubicDirac p γ ηp f -
      kostantRelCubicDirac p γ ηp f * diagK k γ ηp f i =
      (diagK k γ ηp f i * Lp - Lp * diagK k γ ηp f i) +
      (1 : U) ⊗ₜ[ℝ] (adCl γ ηp f i * Qp - Qp * adCl γ ηp f i) := by
    dsimp [kostantRelCubicDirac, diagK]
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    dsimp [Lp, Qp]
    simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add, TensorProduct.tmul_smul]
    abel_nf
  rw [hcomb, hcomm_L, hcomm_Q, TensorProduct.tmul_zero, add_zero]

/-- **Relative Kostant Cubic Dirac Square Formula (`kostant_rel_cubic_dirac_sq_eq`)**:
For any reductive Lie algebra decomposition `𝔤 = 𝔨 ⊕ 𝔭`,
`D(𝔤, 𝔨)² = C_𝔤 ⊗ 1 - Δ(C_𝔨) - (weylNormSq(f_𝔤, η_𝔤) - weylNormSq(f_𝔨, η_𝔨)) • (1 ⊗ 1)`. -/
theorem kostant_rel_cubic_dirac_sq_eq {dk dp : ℕ}
    (k : Fin dk → U) (p : Fin dp → U) (γ : Fin dp → C)
    (ηk : Fin dk → ℝ) (ηp : Fin dp → ℝ)
    (f : (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → (Fin dk ⊕ Fin dp) → ℝ)
    (hηp : ∀ a, ηp a ≠ 0)
    (h12 : ∀ x y z, f x y z = -f y x z)
    (h23 : ∀ x y z, f x y z = -f x z y)
    (hred : ∀ i j : Fin dk, ∀ a : Fin dp, f (.inl i) (.inl j) (.inr a) = 0)
    (hLie : ∀ x y : Fin dk ⊕ Fin dp,
      Sum.elim k p x * Sum.elim k p y - Sum.elim k p y * Sum.elim k p x =
        ∑ z : Fin dk ⊕ Fin dp, ((Sum.elim ηk ηp z)⁻¹ * f x y z) • Sum.elim k p z)
    (hγ : ∀ a b : Fin dp, γ a * γ b + γ b * γ a = (if a = b then 2 * ηp a else 0) • (1 : C))
    (hJacobi : ∀ w x y z : Fin dk ⊕ Fin dp,
      ∑ m : Fin dk ⊕ Fin dp, (Sum.elim ηk ηp m)⁻¹ *
        (f w x m * f m y z + f x y m * f m w z + f y w m * f m x z) = 0) :
    kostantRelCubicDirac p γ ηp f * kostantRelCubicDirac p γ ηp f =
      casimirG (Sum.elim k p) (Sum.elim ηk ηp) ⊗ₜ[ℝ] (1 : C) -
        diagCasimirK k γ ηk ηp f -
        (weylNormSq f (Sum.elim ηk ηp) -
          weylNormSq (fun i j l => f (.inl i) (.inl j) (.inl l)) ηk) •
          ((1 : U) ⊗ₜ[ℝ] (1 : C)) := by
  let Lp : U ⊗[ℝ] C := ∑ a : Fin dp, p a ⊗ₜ[ℝ] γUp γ ηp a
  let Qp : C := kostantRelCubicCl γ ηp f
  have hLp_sq : Lp * Lp =
      casimirG p ηp ⊗ₜ[ℝ] (1 : C) -
      (2 : ℝ) • (∑ i : Fin dk, (ηk i)⁻¹ • (k i ⊗ₜ[ℝ] adCl γ ηp f i)) +
      (1 / 2 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
        ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) • (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) := by
    have h2 : (2 : ℝ) • (Lp * Lp) =
        ∑ a : Fin dp, ∑ b : Fin dp,
          (p a * p b) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b + γUp γ ηp b * γUp γ ηp a) +
        ∑ a : Fin dp, ∑ b : Fin dp,
          (p a * p b - p b * p a) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b) := by
      rw [two_smul]
      dsimp [Lp]
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
      have hswap : (∑ a : Fin dp, ∑ b : Fin dp,
          (p a * p b) ⊗ₜ[ℝ] (γUp γ ηp b * γUp γ ηp a)) =
          ∑ a : Fin dp, ∑ b : Fin dp,
            (p b * p a) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b) := by
        exact Finset.sum_comm
      have hswapT : (∑ a : Fin dp, ∑ b : Fin dp,
          (p a * p b) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) =
          ∑ a : Fin dp, ∑ b : Fin dp,
            (p b * p a) ⊗ₜ[ℝ] (γUp γ ηp b * γUp γ ηp a) := by
        exact Finset.sum_comm
      have hsym : (∑ a : Fin dp, ∑ b : Fin dp,
          (p a * p b) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b + γUp γ ηp b * γUp γ ηp a)) =
          (∑ a : Fin dp, ∑ b : Fin dp,
            (p a * p b) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) +
          ∑ a : Fin dp, ∑ b : Fin dp,
            (p a * p b) ⊗ₜ[ℝ] (γUp γ ηp b * γUp γ ηp a) := by
        simp only [TensorProduct.tmul_add, Finset.sum_add_distrib]
      have hskew : (∑ a : Fin dp, ∑ b : Fin dp,
          (p a * p b - p b * p a) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) =
          (∑ a : Fin dp, ∑ b : Fin dp,
            (p a * p b) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) -
          ∑ a : Fin dp, ∑ b : Fin dp,
            (p b * p a) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b) := by
        simp only [TensorProduct.sub_tmul, Finset.sum_sub_distrib]
      rw [hsym, hskew, hswap, ← hswapT]
      abel_nf
    have hsym_part : (∑ a : Fin dp, ∑ b : Fin dp,
          (p a * p b) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b + γUp γ ηp b * γUp γ ηp a)) =
        (2 : ℝ) • (casimirG p ηp ⊗ₜ[ℝ] (1 : C)) := by
      simp_rw [γUp_anticomm γ ηp hηp hγ]
      have hdiag : (∑ a : Fin dp, ∑ b : Fin dp,
            (p a * p b) ⊗ₜ[ℝ] ((if a = b then 2 * (ηp a)⁻¹ else 0) • (1 : C))) =
          ∑ a : Fin dp, (2 * (ηp a)⁻¹) • ((p a * p a) ⊗ₜ[ℝ] (1 : C)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb])
          (fun ha => absurd (Finset.mem_univ a) ha)]
        rw [if_pos rfl, TensorProduct.tmul_smul]
      rw [hdiag]
      dsimp [casimirG]
      rw [TensorProduct.sum_tmul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change ((2 * (ηp a)⁻¹) • (p a * p a)) ⊗ₜ[ℝ] (1 : C) =
        2 • (((ηp a)⁻¹ • (p a * p a)) ⊗ₜ[ℝ] (1 : C))
      rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', smul_smul]
    have hLiePP : ∀ a b : Fin dp,
        p a * p b - p b * p a =
          (∑ i : Fin dk, ((ηk i)⁻¹ * f (.inl i) (.inr a) (.inr b)) • k i) +
          (∑ c : Fin dp, ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) • p c) := by
      intro a b
      have hl := hLie (.inr a) (.inr b)
      simp only [Sum.elim_inr] at hl
      rw [hl, Fintype.sum_sum_type]
      change (∑ i : Fin dk, ((ηk i)⁻¹ * f (.inr a) (.inr b) (.inl i)) • k i) +
          ∑ c : Fin dp, ((ηp c)⁻¹ * f (.inr a) (.inr b) (.inr c)) • p c =
        (∑ i : Fin dk, ((ηk i)⁻¹ * f (.inl i) (.inr a) (.inr b)) • k i) +
          ∑ c : Fin dp, ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) • p c
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [(f_cyclic f h12 h23 (.inl i) (.inr a) (.inr b)).1]
      · refine Finset.sum_congr rfl fun c _ => ?_
        rw [(f_cyclic f h12 h23 (.inr c) (.inr a) (.inr b)).1]
    have hskew_part : (∑ a : Fin dp, ∑ b : Fin dp,
          (p a * p b - p b * p a) ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) =
        -(4 : ℝ) • (∑ i : Fin dk, (ηk i)⁻¹ • (k i ⊗ₜ[ℝ] adCl γ ηp f i)) +
        ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
          ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) • (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) := by
      simp_rw [hLiePP, TensorProduct.add_tmul, Finset.sum_add_distrib,
        TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
      congr 1
      · dsimp [adCl]
        have hre : (∑ a : Fin dp, ∑ b : Fin dp, ∑ i : Fin dk,
              ((ηk i)⁻¹ * f (.inl i) (.inr a) (.inr b)) • (k i ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b))) =
            ∑ i : Fin dk, ∑ a : Fin dp, ∑ b : Fin dp,
              ((ηk i)⁻¹ * f (.inl i) (.inr a) (.inr b)) • (k i ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) := by
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hre]
        simp only [Finset.smul_sum, TensorProduct.tmul_smul, TensorProduct.tmul_sum,
          smul_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1; ring
    rw [hsym_part, hskew_part] at h2
    calc Lp * Lp = (1 / 2 : ℝ) • ((2 : ℝ) • (Lp * Lp)) := by rw [smul_smul]; norm_num
      _ = _ := by
          rw [h2, smul_add, smul_add, smul_smul, smul_smul]
          norm_num
          abel_nf
  have hLQ : Lp * ((1 : U) ⊗ₜ[ℝ] Qp) + ((1 : U) ⊗ₜ[ℝ] Qp) * Lp =
      -(1 / 2 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
        ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) • (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) := by
    have hQcomm (u : Fin dp) :
        γUp γ ηp u * Qp + Qp * γUp γ ηp u =
          -(1 / 2 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp,
            ((ηp u)⁻¹ * f (.inr u) (.inr a) (.inr b)) •
              (γUp γ ηp a * γUp γ ηp b) := by
      dsimp [Qp, kostantRelCubicCl]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_add,
        γUp_anticomm_cubic γ ηp (fun a b c => f (.inr a) (.inr b) (.inr c)) hηp
          (fun a b c => h12 (.inr a) (.inr b) (.inr c))
          (fun a b c => h23 (.inr a) (.inr b) (.inr c)) hγ u]
      simp only [smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      ring
    have horder : (∑ c : Fin dp, ∑ a : Fin dp, ∑ b : Fin dp,
        ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) •
          (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b))) =
        ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
          ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) •
            (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) := by
      calc
        _ = ∑ a : Fin dp, ∑ c : Fin dp, ∑ b : Fin dp,
              ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) •
                (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) := by
                  rw [Finset.sum_comm]
        _ = ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
              ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) •
                (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_comm]
    calc Lp * ((1 : U) ⊗ₜ[ℝ] Qp) + ((1 : U) ⊗ₜ[ℝ] Qp) * Lp
        = ∑ c : Fin dp,
            ((p c ⊗ₜ[ℝ] γUp γ ηp c) * ((1 : U) ⊗ₜ[ℝ] Qp) +
              ((1 : U) ⊗ₜ[ℝ] Qp) * (p c ⊗ₜ[ℝ] γUp γ ηp c)) := by
                dsimp [Lp]
                rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      _ = ∑ c : Fin dp, p c ⊗ₜ[ℝ]
            (γUp γ ηp c * Qp + Qp * γUp γ ηp c) := by
                refine Finset.sum_congr rfl fun c _ => ?_
                simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
                  TensorProduct.tmul_add]
      _ = -(1 / 2 : ℝ) • ∑ c : Fin dp, ∑ a : Fin dp, ∑ b : Fin dp,
            ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) •
              (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) := by
                simp_rw [hQcomm]
                simp only [TensorProduct.tmul_smul, TensorProduct.tmul_sum,
                  Finset.smul_sum]
      _ = -(1 / 2 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
            ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) •
              (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) := by
                exact congrArg (fun X : U ⊗[ℝ] C => (-(1 / 2 : ℝ)) • X) horder
  have hdiagK_exp : diagCasimirK k γ ηk ηp f =
      casimirK k ηk ⊗ₜ[ℝ] (1 : C) +
      (2 : ℝ) • (∑ i : Fin dk, (ηk i)⁻¹ • (k i ⊗ₜ[ℝ] adCl γ ηp f i)) +
      (1 : U) ⊗ₜ[ℝ] (∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i)) := by
    dsimp [diagCasimirK, diagK, casimirK]
    have hsq : ∀ i : Fin dk,
        (k i ⊗ₜ[ℝ] (1 : C) + (1 : U) ⊗ₜ[ℝ] adCl γ ηp f i) *
          (k i ⊗ₜ[ℝ] (1 : C) + (1 : U) ⊗ₜ[ℝ] adCl γ ηp f i) =
        (k i * k i) ⊗ₜ[ℝ] (1 : C) +
          (2 : ℝ) • (k i ⊗ₜ[ℝ] adCl γ ηp f i) +
          (1 : U) ⊗ₜ[ℝ] (adCl γ ηp f i * adCl γ ηp f i) := by
      intro i
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, two_smul]
      abel
    simp_rw [hsq, smul_add, Finset.sum_add_distrib, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, Finset.smul_sum]
    have hcross : (∑ i : Fin dk,
          ((ηk i)⁻¹ • ((2 : ℝ) • k i)) ⊗ₜ[ℝ] adCl γ ηp f i) =
        ∑ i : Fin dk, ((2 : ℝ) • ((ηk i)⁻¹ • k i)) ⊗ₜ[ℝ] adCl γ ηp f i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoef : (ηk i)⁻¹ • ((2 : ℝ) • k i) =
          (2 : ℝ) • ((ηk i)⁻¹ • k i) := by
        module
      exact congrArg (fun x : U => x ⊗ₜ[ℝ] adCl γ ηp f i) hcoef
    rw [hcross]
    rfl
  have hcas_split : casimirG (Sum.elim k p) (Sum.elim ηk ηp) = casimirK k ηk + casimirG p ηp := by
    dsimp [casimirG, casimirK]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
  have hcliff := clifford_cubic_plus_adCl_sq γ ηk ηp f hηp h12 h23 hred hγ hJacobi
  have hD_sq : kostantRelCubicDirac p γ ηp f * kostantRelCubicDirac p γ ηp f =
      Lp * Lp + (Lp * ((1 : U) ⊗ₜ[ℝ] Qp) + ((1 : U) ⊗ₜ[ℝ] Qp) * Lp) +
        (1 : U) ⊗ₜ[ℝ] (Qp * Qp) := by
    dsimp [kostantRelCubicDirac]
    rw [add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    abel
  have h10 : ((1 : U) ⊗ₜ[ℝ] (Qp * Qp)) +
      ((1 : U) ⊗ₜ[ℝ] (∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i))) =
      -(weylNormSq f (Sum.elim ηk ηp) -
        weylNormSq (fun i j l => f (.inl i) (.inl j) (.inl l)) ηk) •
        ((1 : U) ⊗ₜ[ℝ] (1 : C)) := by
    rw [← TensorProduct.tmul_add, hcliff, neg_smul, TensorProduct.tmul_neg,
      TensorProduct.tmul_smul, ← neg_smul]
  have hQ_sq : (1 : U) ⊗ₜ[ℝ] (Qp * Qp) =
      (-(weylNormSq f (Sum.elim ηk ηp) -
        weylNormSq (fun i j l => f (.inl i) (.inl j) (.inl l)) ηk) •
          ((1 : U) ⊗ₜ[ℝ] (1 : C))) -
        (1 : U) ⊗ₜ[ℝ]
          (∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i)) := by
    calc
      _ = ((1 : U) ⊗ₜ[ℝ] (Qp * Qp) +
          (1 : U) ⊗ₜ[ℝ]
            (∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i))) -
          (1 : U) ⊗ₜ[ℝ]
            (∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i)) := by abel
      _ = _ := by rw [h10]
  rw [hD_sq, hLp_sq, hLQ, hdiagK_exp, hcas_split, TensorProduct.add_tmul]
  have hsub_ad : ((casimirG p ηp ⊗ₜ[ℝ] (1 : C) -
        (2 : ℝ) • ∑ i : Fin dk, (ηk i)⁻¹ • (k i ⊗ₜ[ℝ] adCl γ ηp f i) +
        (1 / 2 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
          ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) • (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b))) +
        -(1 / 2 : ℝ) • ∑ a : Fin dp, ∑ b : Fin dp, ∑ c : Fin dp,
          ((ηp c)⁻¹ * f (.inr c) (.inr a) (.inr b)) • (p c ⊗ₜ[ℝ] (γUp γ ηp a * γUp γ ηp b)) +
        (1 : U) ⊗ₜ[ℝ] (Qp * Qp)) =
      (casimirK k ηk ⊗ₜ[ℝ] (1 : C) + casimirG p ηp ⊗ₜ[ℝ] (1 : C) -
        (casimirK k ηk ⊗ₜ[ℝ] (1 : C) +
          (2 : ℝ) • ∑ i : Fin dk, (ηk i)⁻¹ • (k i ⊗ₜ[ℝ] adCl γ ηp f i) +
          (1 : U) ⊗ₜ[ℝ] ∑ i : Fin dk, (ηk i)⁻¹ • (adCl γ ηp f i * adCl γ ηp f i)) -
        (weylNormSq f (Sum.elim ηk ηp) -
          weylNormSq (fun i j l => f (.inl i) (.inl j) (.inl l)) ηk) •
          ((1 : U) ⊗ₜ[ℝ] (1 : C))) := by
    rw [hQ_sq]
    module
  exact hsub_ad

/-- **Kostant Cubic Dirac Square Formula (`kostant_cubic_dirac_sq_eq`)**:
`kostantCubicDirac² = C_𝔤 ⊗ 1 - weylNormSq(f, η) • (1 ⊗ 1)` (the `dk = 0` specialization). -/
theorem kostant_cubic_dirac_sq_eq {d : ℕ}
    (e : Fin d → U) (γ : Fin d → C) (η : Fin d → ℝ)
    (f : Fin d → Fin d → Fin d → ℝ)
    (hη : ∀ a, η a ≠ 0)
    (h12 : ∀ a b c, f a b c = -f b a c)
    (h23 : ∀ a b c, f a b c = -f a c b)
    (hLie : ∀ a b, e a * e b - e b * e a = ∑ c : Fin d, ((η c)⁻¹ * f a b c) • e c)
    (hγ : ∀ a b, γ a * γ b + γ b * γ a = (if a = b then 2 * η a else 0) • (1 : C))
    (hJacobi : ∀ a b c x, ∑ m : Fin d, (η m)⁻¹ *
      (f a b m * f m c x + f b c m * f m a x + f c a m * f m b x) = 0) :
    kostantCubicDirac e γ η f * kostantCubicDirac e γ η f =
      casimirG e η ⊗ₜ[ℝ] (1 : C) - weylNormSq f η • ((1 : U) ⊗ₜ[ℝ] (1 : C)) := by
  have hrel := kostant_rel_cubic_dirac_sq_eq (dk := 0) (dp := d)
    Fin.elim0 e γ Fin.elim0 η
    (fun x y z => match x, y, z with
      | .inr a, .inr b, .inr c => f a b c
      | _, _, _ => 0)
    hη
    (fun x y z => by
      rcases x with i | a
      · exact Fin.elim0 i
      · rcases y with i | b
        · exact Fin.elim0 i
        · rcases z with i | c
          · exact Fin.elim0 i
          · exact h12 a b c)
    (fun x y z => by
      rcases x with i | a
      · exact Fin.elim0 i
      · rcases y with i | b
        · exact Fin.elim0 i
        · rcases z with i | c
          · exact Fin.elim0 i
          · exact h23 a b c)
    (fun i _ _ => Fin.elim0 i)
    (fun x y => by
      rcases x with i | a; exact Fin.elim0 i
      rcases y with i | b; exact Fin.elim0 i
      simp only [Sum.elim_inr, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      exact hLie a b)
    hγ
    (fun w x y z => by
      rcases w with i | a; exact Fin.elim0 i
      rcases x with i | b; exact Fin.elim0 i
      rcases y with i | c; exact Fin.elim0 i
      rcases z with i | d'; exact Fin.elim0 i
      simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Sum.elim_inr]
      exact hJacobi a b c d')
  have hCubic : kostantCubicTerm (U := U) γ η f =
      (1 : U) ⊗ₜ[ℝ] kostantRelCubicCl (dk := 0) γ η
        (fun x y z => match x, y, z with | .inr a, .inr b, .inr c => f a b c | _, _, _ => 0) := by
    simp only [kostantCubicTerm, kostantRelCubicCl, TensorProduct.tmul_smul,
      TensorProduct.tmul_sum]
  have hD : kostantCubicDirac e γ η f = kostantRelCubicDirac (dk := 0) e γ η
      (fun x y z => match x, y, z with | .inr a, .inr b, .inr c => f a b c | _, _, _ => 0) := by
    change kostantLinearDirac e γ η + kostantCubicTerm (U := U) γ η f =
      kostantLinearDirac e γ η + (1 : U) ⊗ₜ[ℝ]
        kostantRelCubicCl (dk := 0) γ η
          (fun x y z => match x, y, z with | .inr a, .inr b, .inr c => f a b c | _, _, _ => 0)
    rw [hCubic]
  have hcas : casimirG (Sum.elim (Fin.elim0 : Fin 0 → U) e) (Sum.elim Fin.elim0 η) = casimirG e η := by
    simp [casimirG, Fintype.sum_sum_type]
  have hdiagK0 : diagCasimirK (dk := 0) (dp := d)
      (Fin.elim0 : Fin 0 → U) γ (Fin.elim0 : Fin 0 → ℝ) η
      (fun x y z : Fin 0 ⊕ Fin d =>
        match x, y, z with | .inr a, .inr b, .inr c => f a b c | _, _, _ => 0) = 0 := by
    simp [diagCasimirK]
  have hweylG : weylNormSq
      (fun x y z : Fin 0 ⊕ Fin d => match x, y, z with | .inr a, .inr b, .inr c => f a b c | _, _, _ => 0)
      (Sum.elim Fin.elim0 η) = weylNormSq f η := by
    simp [weylNormSq, Fintype.sum_sum_type]
  have hweylK0 : weylNormSq (fun i j l : Fin 0 => (0 : ℝ)) Fin.elim0 = 0 := by
    simp [weylNormSq]
  rw [hD, hrel, hcas, hdiagK0, sub_zero, hweylG]
  simp [hweylK0]

end KostantMainTheorems

end SectionC_KostantCubicDirac

end

end InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
