/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.CanonicalProjectiveBerezinianCocycleSynthesis

open Matrix

private theorem isUnit_of_mulVec_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ v : Fin n → ℂ, M *ᵥ v = 0 → v = 0) : IsUnit M := by
  have hinj : Function.Injective (Matrix.toLin' M) := by
    intro u v huv
    have hsub : M *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.mpr (by simpa [Matrix.toLin'_apply] using huv)
    exact sub_eq_zero.mp (h (u - v) hsub)
  have hbij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
  let Minv : Matrix (Fin n) (Fin n) ℂ := fun i j => (e.symm (Pi.single j 1)) i
  have hMinv_mulVec : ∀ w : Fin n → ℂ, Minv *ᵥ w = e.symm w := by
    intro w
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have he : e.symm w = ∑ j : Fin n, w j • e.symm (Pi.single j (1 : ℂ)) := by
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
    ext i
    rw [he]
    simp only [Matrix.mulVec, dotProduct, Minv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h1 : M * Minv = 1 := by
    ext i j
    have hcol : (M * Minv) *ᵥ Pi.single j (1 : ℂ) = Pi.single j (1 : ℂ) := by
      rw [← Matrix.mulVec_mulVec, hMinv_mulVec]
      exact e.apply_symm_apply _
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using congrFun hcol i
  have h2 : Minv * M = 1 := by
    ext i j
    have hcol : (Minv * M) *ᵥ Pi.single j (1 : ℂ) = Pi.single j (1 : ℂ) := by
      rw [← Matrix.mulVec_mulVec, hMinv_mulVec]
      exact e.symm_apply_apply _
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using congrFun hcol i
  exact ⟨⟨M, Minv, h1, h2⟩, rfl⟩

section FreedProjectiveBaseAndCentralExtension

def vecNormSq {n : ℕ} (ψ : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (ψ i)

def projTransitionProb {n : ℕ} (ψ₁ ψ₂ : Fin n → ℂ) : ℝ :=
  Complex.normSq (star ψ₁ ⬝ᵥ ψ₂) / (vecNormSq ψ₁ * vecNormSq ψ₂)

theorem projTransitionProb_phase_invariant {n : ℕ} (ψ₁ ψ₂ : Fin n → ℂ)
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    projTransitionProb (c₁ • ψ₁) (c₂ • ψ₂) = projTransitionProb ψ₁ ψ₂ := by
  have h1 : Complex.normSq c₁ ≠ 0 := (Complex.normSq_pos.mpr hc₁).ne'
  have h2 : Complex.normSq c₂ ≠ 0 := (Complex.normSq_pos.mpr hc₂).ne'
  have hdot : star (c₁ • ψ₁) ⬝ᵥ (c₂ • ψ₂) = star c₁ * c₂ * (star ψ₁ ⬝ᵥ ψ₂) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hns : ∀ (c : ℂ) (ψ : Fin n → ℂ), vecNormSq (c • ψ) = Complex.normSq c * vecNormSq ψ := by
    intro c ψ
    unfold vecNormSq
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← Finset.mul_sum]
  unfold projTransitionProb
  rw [hdot, hns, hns, Complex.normSq_mul, Complex.normSq_mul, Complex.star_def,
    Complex.normSq_conj]
  field_simp [h1, h2]

def correlationRatio (Z₁₁ Z₂₂ Z₁₂ Z₂₁ : ℂ) : ℂ :=
  (Z₁₁ * Z₂₂) / (Z₁₂ * Z₂₁)

theorem correlation_ratio_stacking_invariant (Z₁₁ Z₂₂ Z₁₂ Z₂₁ : ℂ)
    {ℓ₁ ℓ₂ r₁ r₂ : ℂ} (hℓ₁ : ℓ₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    correlationRatio ((ℓ₁ * r₁) * Z₁₁) ((ℓ₂ * r₂) * Z₂₂)
      ((ℓ₁ * r₂) * Z₁₂) ((ℓ₂ * r₁) * Z₂₁) =
      correlationRatio Z₁₁ Z₂₂ Z₁₂ Z₂₁ := by
  unfold correlationRatio
  have hnum : ((ℓ₁ * r₁) * Z₁₁) * ((ℓ₂ * r₂) * Z₂₂) =
      (ℓ₁ * ℓ₂ * r₁ * r₂) * (Z₁₁ * Z₂₂) := by ring
  have hden : ((ℓ₁ * r₂) * Z₁₂) * ((ℓ₂ * r₁) * Z₂₁) =
      (ℓ₁ * ℓ₂ * r₁ * r₂) * (Z₁₂ * Z₂₁) := by ring
  have hne : ℓ₁ * ℓ₂ * r₁ * r₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hℓ₁ hℓ₂) hr₁) hr₂
  rw [hnum, hden, mul_div_mul_left _ _ hne]

structure MulTwoCocycle (G A : Type*) [Group G] [CommGroup A] where
  c : G → G → A
  c_one_left : ∀ g : G, c 1 g = 1
  c_one_right : ∀ g : G, c g 1 = 1
  cocycle_assoc : ∀ g₁ g₂ g₃ : G, c g₁ g₂ * c (g₁ * g₂) g₃ = c g₁ (g₂ * g₃) * c g₂ g₃

theorem MulTwoCocycle.c_inv_symm {G A : Type*} [Group G] [CommGroup A]
    (α : MulTwoCocycle G A) (g : G) :
    α.c g⁻¹ g = α.c g g⁻¹ := by
  have h := α.cocycle_assoc g g⁻¹ g
  rw [mul_inv_cancel, inv_mul_cancel, α.c_one_left, α.c_one_right, mul_one, one_mul] at h
  exact h.symm

@[ext]
structure CentralExt (G A : Type*) [Group G] [CommGroup A] (α : MulTwoCocycle G A) where
  g : G
  a : A

private def centralExtWitness :
    CentralExt ℂˣ ℂˣ ⟨fun _ _ => 1, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩ :=
  ⟨1, 1⟩

instance {G A : Type*} [Group G] [CommGroup A] (α : MulTwoCocycle G A) :
    Group (CentralExt G A α) where
  one := ⟨1, 1⟩
  mul x y := ⟨x.g * y.g, x.a * y.a * α.c x.g y.g⟩
  inv x := ⟨x.g⁻¹, x.a⁻¹ * (α.c x.g x.g⁻¹)⁻¹⟩
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.g y.g z.g
    · change (x.a * y.a * α.c x.g y.g) * z.a * α.c (x.g * y.g) z.g =
        x.a * (y.a * z.a * α.c y.g z.g) * α.c x.g (y.g * z.g)
      calc (x.a * y.a * α.c x.g y.g) * z.a * α.c (x.g * y.g) z.g
          = (x.a * y.a * z.a) * (α.c x.g y.g * α.c (x.g * y.g) z.g) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = (x.a * y.a * z.a) * (α.c x.g (y.g * z.g) * α.c y.g z.g) := by
              rw [α.cocycle_assoc]
        _ = x.a * (y.a * z.a * α.c y.g z.g) * α.c x.g (y.g * z.g) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
  one_mul x := by
    ext
    · exact one_mul x.g
    · change 1 * x.a * α.c 1 x.g = x.a
      rw [one_mul, α.c_one_left, mul_one]
  mul_one x := by
    ext
    · exact mul_one x.g
    · change x.a * 1 * α.c x.g 1 = x.a
      rw [mul_one, α.c_one_right, mul_one]
  inv_mul_cancel x := by
    ext
    · exact inv_mul_cancel x.g
    · change (x.a⁻¹ * (α.c x.g x.g⁻¹)⁻¹) * x.a * α.c x.g⁻¹ x.g = 1
      rw [α.c_inv_symm]
      calc (x.a⁻¹ * (α.c x.g x.g⁻¹)⁻¹) * x.a * α.c x.g x.g⁻¹
          = (x.a⁻¹ * x.a) * ((α.c x.g x.g⁻¹)⁻¹ * α.c x.g x.g⁻¹) := by
              simp only [mul_assoc, mul_left_comm, mul_comm]
        _ = 1 := by rw [inv_mul_cancel, inv_mul_cancel, mul_one]

def centralInclusion {G A : Type*} [Group G] [CommGroup A] (α : MulTwoCocycle G A) :
    A →* CentralExt G A α where
  toFun a := ⟨1, a⟩
  map_one' := rfl
  map_mul' a₁ a₂ := by
    ext
    · exact (one_mul 1).symm
    · change a₁ * a₂ = a₁ * a₂ * α.c 1 1
      rw [α.c_one_left, mul_one]

def centralProj {G A : Type*} [Group G] [CommGroup A] (α : MulTwoCocycle G A) :
    CentralExt G A α →* G where
  toFun x := x.g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem centralExt_short_exact {G A : Type*} [Group G] [CommGroup A]
    (α : MulTwoCocycle G A) :
    Function.Injective (centralInclusion α) ∧
      Function.Surjective (centralProj α) ∧
      (∀ x : CentralExt G A α, centralProj α x = 1 ↔ ∃ a : A, centralInclusion α a = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ h
    exact congrArg CentralExt.a h
  · intro g
    exact ⟨⟨g, 1⟩, rfl⟩
  · intro x
    constructor
    · intro hg
      refine ⟨x.a, ?_⟩
      ext
      · exact hg.symm
      · rfl
    · rintro ⟨a, rfl⟩
      rfl

end FreedProjectiveBaseAndCentralExtension

section KatoBruhatHorizonAndUpqDeterminantalCocycle

def katoUpsilon {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n ℂ) : Matrix n n ℂ :=
  (P + Q - 1) ^ 2

def katoTau {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n ℂ) : ℂ :=
  (katoUpsilon P Q).det

theorem katoUpsilon_algebra {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℂ}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    katoUpsilon P Q + (P - Q) ^ 2 = 1 ∧
      (P + Q - 1) * P = Q * (P + Q - 1) ∧
      P * (P + Q - 1) = (P + Q - 1) * Q ∧
      katoUpsilon P Q * P = P * katoUpsilon P Q ∧
      katoUpsilon P Q * Q = Q * katoUpsilon P Q ∧
      katoTau P Q = (P + Q - 1).det ^ 2 := by
  have hint1 : (P + Q - 1) * P = Q * (P + Q - 1) := by
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, hP, hQ]
    abel
  have hint2 : P * (P + Q - 1) = (P + Q - 1) * Q := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
      Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, hP, hQ]
    abel
  refine ⟨?_, hint1, hint2, ?_, ?_, ?_⟩
  · unfold katoUpsilon
    simp only [sq, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hP, hQ]
    abel
  · unfold katoUpsilon
    rw [sq, Matrix.mul_assoc, hint1, ← Matrix.mul_assoc, ← hint2, Matrix.mul_assoc]
  · unfold katoUpsilon
    rw [sq, Matrix.mul_assoc, ← hint2, ← Matrix.mul_assoc, hint1, Matrix.mul_assoc]
  · unfold katoTau katoUpsilon
    rw [sq, Matrix.det_mul, ← sq]

theorem katoBruhat_transverse_factorization {p : ℕ}
    (W Winv : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ)
    (hW : W * Winv = 1) :
    let P₀ : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := Matrix.fromBlocks 1 0 0 0
    let Q : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := W * (1 - P₀) * Winv
    let W₁₂ : Matrix (Fin p) (Fin p) ℂ := fun i j => W (Sum.inl i) (Sum.inr j)
    let W₂₁ : Matrix (Fin p) (Fin p) ℂ := fun i j => W (Sum.inr i) (Sum.inl j)
    (P₀ + Q - 1).det * W.det = W₂₁.det * W₁₂.det ∧
      katoTau P₀ Q * W.det ^ 2 = (W₂₁.det * W₁₂.det) ^ 2 := by
  intro P₀ Q W₁₂ W₂₁
  let W₁₁ : Matrix (Fin p) (Fin p) ℂ := fun i j => W (Sum.inl i) (Sum.inl j)
  let W₂₂ : Matrix (Fin p) (Fin p) ℂ := fun i j => W (Sum.inr i) (Sum.inr j)
  have hW_blocks : W = Matrix.fromBlocks W₁₁ W₁₂ W₂₁ W₂₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have hWinvW : Winv * W = 1 := by
    have hdetW : IsUnit W.det := by
      have hd : W.det * Winv.det = 1 := by rw [← Matrix.det_mul, hW, Matrix.det_one]
      exact ⟨⟨W.det, Winv.det, hd, mul_comm W.det Winv.det ▸ hd⟩, rfl⟩
    have hW1 : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hdetW
    have hWinv_eq : Winv = W⁻¹ := by
      calc Winv = (W⁻¹ * W) * Winv := by rw [hW1, Matrix.one_mul]
        _ = W⁻¹ * (W * Winv) := by rw [Matrix.mul_assoc]
        _ = W⁻¹ := by rw [hW, Matrix.mul_one]
    rw [hWinv_eq, hW1]
  have hPQW : (P₀ + Q - 1) * W = Matrix.fromBlocks 0 W₁₂ (-W₂₁) 0 := by
    have hQW : Q * W = W * (1 - P₀) := by
      dsimp [Q]
      rw [Matrix.mul_assoc, hWinvW, Matrix.mul_one]
    have hsub : (P₀ + Q - 1) * W = (P₀ - 1) * W + Q * W := by
      rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, Matrix.add_mul]
    rw [hsub, hQW]
    have h1P : (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ) - P₀ =
        Matrix.fromBlocks 0 0 0 1 := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [P₀, Matrix.one_apply]
    have hP1 : P₀ - 1 = Matrix.fromBlocks 0 0 0 (-1) := by
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [P₀, Matrix.one_apply]
    rw [h1P, hP1, hW_blocks, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add]
    simp
  have hJ_det : (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ)
      (1 : Matrix (Fin p) (Fin p) ℂ) (-1 : Matrix (Fin p) (Fin p) ℂ) 0).det = 1 := by
    let I : Matrix (Fin p) (Fin p) ℂ := 1
    have hJ_fac : Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) 1 (-1) 0 =
        Matrix.fromBlocks I I 0 I * Matrix.fromBlocks I 0 (-I) I *
          Matrix.fromBlocks I I 0 I := by
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [I]
    rw [hJ_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one]
    ring
  have hoff_det : (Matrix.fromBlocks 0 W₁₂ (-W₂₁) 0).det = W₂₁.det * W₁₂.det := by
    have hfac : Matrix.fromBlocks 0 W₁₂ (-W₂₁) 0 =
        Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) 1 (-1) 0 *
          Matrix.fromBlocks W₂₁ 0 0 W₁₂ := by
      rw [Matrix.fromBlocks_multiply]
      simp
    rw [hfac, Matrix.det_mul, hJ_det, one_mul, Matrix.det_fromBlocks_zero₁₂]
  have hdet1 : (P₀ + Q - 1).det * W.det = W₂₁.det * W₁₂.det := by
    rw [← Matrix.det_mul, hPQW, hoff_det]
  refine ⟨hdet1, ?_⟩
  unfold katoTau katoUpsilon
  rw [sq, Matrix.det_mul, ← sq, ← mul_pow, hdet1]

def kreinSig (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

def UpqGroup (p q : ℕ) : Subgroup ((Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) where
  carrier := {g | g.1ᴴ * kreinSig p q * g.1 = kreinSig p q}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change (g₁.1 * g₂.1)ᴴ * kreinSig p q * (g₁.1 * g₂.1) = kreinSig p q
    rw [Matrix.conjTranspose_mul]
    calc g₂.1ᴴ * g₁.1ᴴ * kreinSig p q * (g₁.1 * g₂.1)
        = g₂.1ᴴ * (g₁.1ᴴ * kreinSig p q * g₁.1) * g₂.1 := by
            rw [Matrix.mul_assoc g₂.1ᴴ, ← Matrix.mul_assoc _ g₁.1 g₂.1, Matrix.mul_assoc g₂.1ᴴ]
      _ = g₂.1ᴴ * kreinSig p q * g₂.1 := by rw [h₁]
      _ = kreinSig p q := h₂
  inv_mem' {g} hg := by
    change (g⁻¹).1ᴴ * kreinSig p q * (g⁻¹).1 = kreinSig p q
    have hmul : g.1 * (g⁻¹).1 = 1 := g.val_inv
    have hmulH : (g⁻¹).1ᴴ * g.1ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hmul, Matrix.conjTranspose_one]
    calc (g⁻¹).1ᴴ * kreinSig p q * (g⁻¹).1
        = (g⁻¹).1ᴴ * (g.1ᴴ * kreinSig p q * g.1) * (g⁻¹).1 := by rw [hg]
      _ = ((g⁻¹).1ᴴ * g.1ᴴ) * kreinSig p q * (g.1 * (g⁻¹).1) := by
            rw [← Matrix.mul_assoc (g⁻¹).1ᴴ (g.1ᴴ * kreinSig p q) g.1,
              Matrix.mul_assoc _ g.1 (g⁻¹).1, ← Matrix.mul_assoc (g⁻¹).1ᴴ g.1ᴴ (kreinSig p q)]
      _ = kreinSig p q := by rw [hmulH, hmul, Matrix.one_mul, Matrix.mul_one]

def topLeft {p q : ℕ} (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  fun i j => M (Sum.inl i) (Sum.inl j)

def topRight {p q : ℕ} (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    Matrix (Fin p) (Fin q) ℂ :=
  fun i j => M (Sum.inl i) (Sum.inr j)

def botLeft {p q : ℕ} (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    Matrix (Fin q) (Fin p) ℂ :=
  fun i j => M (Sum.inr i) (Sum.inl j)

theorem upq_topLeft_isUnit {p q : ℕ} (g : UpqGroup p q) :
    IsUnit (topLeft g.1.1) ∧ (topLeft g.1.1).det ≠ 0 := by
  let A := topLeft g.1.1
  let C := botLeft g.1.1
  have hblock : Aᴴ * A = 1 + Cᴴ * C := by
    ext i j
    have hij := congrFun (congrFun g.2 (Sum.inl i)) (Sum.inl j)
    simp only [kreinSig, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add,
      Matrix.conjTranspose_apply, mul_neg, neg_mul, Finset.sum_neg_distrib] at hij
    have hA : (Aᴴ * A) i j = ∑ x : Fin p, star (g.1.1 (Sum.inl x) (Sum.inl i)) *
        g.1.1 (Sum.inl x) (Sum.inl j) := rfl
    have hC : (Cᴴ * C) i j = ∑ x : Fin q, star (g.1.1 (Sum.inr x) (Sum.inl i)) *
        g.1.1 (Sum.inr x) (Sum.inl j) := rfl
    have h1ij : (1 : Matrix (Fin p) (Fin p) ℂ) i j = if i = j then 1 else 0 := rfl
    simp only [Matrix.add_apply]
    rw [hA, hC, h1ij]
    linear_combination hij
  have hunit : IsUnit A := by
    apply isUnit_of_mulVec_eq_zero
    intro v hv
    have h0 : star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, dotProduct_zero]
    rw [hblock, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at hre
    have hv_re : (star v ⬝ᵥ v).re = vecNormSq v := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, vecNormSq]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hCv_re : (star (C *ᵥ v) ⬝ᵥ (C *ᵥ v)).re = vecNormSq (C *ᵥ v) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, vecNormSq]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hv_re, hCv_re] at hre
    have hCv_nn : 0 ≤ vecNormSq (C *ᵥ v) :=
      Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    ext i
    have hi : Complex.normSq (v i) ≤ vecNormSq v :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    have hns0 : Complex.normSq (v i) = 0 :=
      le_antisymm (by linarith) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp hns0
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  exact ⟨hunit, hdet.ne_zero⟩

def upqTopLeftDetUnit {p q : ℕ} (g : UpqGroup p q) : ℂˣ :=
  Units.mk0 (topLeft g.1.1).det (upq_topLeft_isUnit g).2

private theorem upqTopLeftDetUnit_one (p q : ℕ) :
    upqTopLeftDetUnit (1 : UpqGroup p q) = 1 := by
  ext
  change (topLeft (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)).det = 1
  have htop : topLeft (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = 1 := by
    ext i j
    simp only [topLeft, Matrix.one_apply, Sum.inl.injEq]
  rw [htop, Matrix.det_one]

def upqDetCocycle (p q : ℕ) : MulTwoCocycle (UpqGroup p q) ℂˣ where
  c g₁ g₂ := upqTopLeftDetUnit (g₁ * g₂) * (upqTopLeftDetUnit g₁ * upqTopLeftDetUnit g₂)⁻¹
  c_one_left g := by
    rw [one_mul, upqTopLeftDetUnit_one, one_mul, mul_inv_cancel]
  c_one_right g := by
    rw [mul_one, upqTopLeftDetUnit_one, mul_one, mul_inv_cancel]
  cocycle_assoc g₁ g₂ g₃ := by
    rw [mul_assoc g₁ g₂ g₃]
    generalize upqTopLeftDetUnit g₁ = d₁
    generalize upqTopLeftDetUnit g₂ = d₂
    generalize upqTopLeftDetUnit g₃ = d₃
    generalize upqTopLeftDetUnit (g₁ * g₂) = d₁₂
    generalize upqTopLeftDetUnit (g₂ * g₃) = d₂₃
    generalize upqTopLeftDetUnit (g₁ * (g₂ * g₃)) = d₁₂₃
    rw [mul_inv, mul_inv, mul_inv, mul_inv]
    calc d₁₂ * (d₁⁻¹ * d₂⁻¹) * (d₁₂₃ * (d₁₂⁻¹ * d₃⁻¹))
        = (d₁₂ * d₁₂⁻¹) * d₁₂₃ * (d₁⁻¹ * d₂⁻¹ * d₃⁻¹) := by ac_rfl
      _ = d₁₂₃ * (d₁⁻¹ * d₂⁻¹ * d₃⁻¹) := by rw [mul_inv_cancel, one_mul]
      _ = (d₂₃ * d₂₃⁻¹) * d₁₂₃ * (d₁⁻¹ * d₂⁻¹ * d₃⁻¹) := by rw [mul_inv_cancel, one_mul]
      _ = d₁₂₃ * (d₁⁻¹ * d₂₃⁻¹) * (d₂₃ * (d₂⁻¹ * d₃⁻¹)) := by ac_rfl

theorem upqDetCocycle_pressleySegal_perturbation {p q : ℕ} (g₁ g₂ : UpqGroup p q) :
    let A₁ := topLeft g₁.1.1
    let B₁ := topRight g₁.1.1
    let A₂ := topLeft g₂.1.1
    let C₂ := botLeft g₂.1.1
    ((upqDetCocycle p q).c g₁ g₂ : ℂ) =
      (1 + A₁⁻¹ * B₁ * C₂ * A₂⁻¹).det := by
  intro A₁ B₁ A₂ C₂
  have hdet₁ : IsUnit A₁.det := (Matrix.isUnit_iff_isUnit_det A₁).mp (upq_topLeft_isUnit g₁).1
  have hdet₂ : IsUnit A₂.det := (Matrix.isUnit_iff_isUnit_det A₂).mp (upq_topLeft_isUnit g₂).1
  have hAA₁ : A₁ * A₁⁻¹ = 1 := Matrix.mul_nonsing_inv A₁ hdet₁
  have hAA₂ : A₂⁻¹ * A₂ = 1 := Matrix.nonsing_inv_mul A₂ hdet₂
  have htop_mul : topLeft ((g₁ * g₂).1.1) = A₁ * A₂ + B₁ * C₂ := by
    ext i j
    change (g₁.1.1 * g₂.1.1) (Sum.inl i) (Sum.inl j) = _
    dsimp [A₁, B₁, A₂, C₂]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, topLeft, topRight, botLeft]
  have hfac : A₁ * A₂ + B₁ * C₂ = A₁ * (1 + A₁⁻¹ * B₁ * C₂ * A₂⁻¹) * A₂ := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    congr 1
    calc B₁ * C₂ = (1 : Matrix (Fin p) (Fin p) ℂ) * B₁ * C₂ *
          (1 : Matrix (Fin p) (Fin p) ℂ) := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (A₁ * A₁⁻¹) * B₁ * C₂ * (A₂⁻¹ * A₂) := by rw [hAA₁, hAA₂]
      _ = A₁ * (A₁⁻¹ * B₁ * C₂ * A₂⁻¹) * A₂ := by
          rw [Matrix.mul_assoc A₁, Matrix.mul_assoc A₁, ← Matrix.mul_assoc _ A₂⁻¹ A₂,
            Matrix.mul_assoc A₁]
  have hc : ((upqDetCocycle p q).c g₁ g₂ : ℂ) =
      (topLeft ((g₁ * g₂).1.1)).det * ((topLeft g₁.1.1).det * (topLeft g₂.1.1).det)⁻¹ := by
    simp only [upqDetCocycle, upqTopLeftDetUnit, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0]
  rw [hc, htop_mul, hfac, Matrix.det_mul, Matrix.det_mul]
  have h1_ne : A₁.det ≠ 0 := (upq_topLeft_isUnit g₁).2
  have h2_ne : A₂.det ≠ 0 := (upq_topLeft_isUnit g₂).2
  have hA1 : (topLeft g₁.1.1).det = A₁.det := rfl
  have hA2 : (topLeft g₂.1.1).det = A₂.det := rfl
  rw [hA1, hA2, mul_comm A₁.det, mul_assoc _ A₁.det A₂.det, mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero h1_ne h2_ne), mul_one]

theorem chiralOperator_character_vs_real_square {n : ℕ}
    (W D U : Matrix (Fin n) (Fin n) ℂ) (hU : IsUnit U)
    (DR : Matrix (Fin n) (Fin n) ℝ) :
    (W * D * U⁻¹).det = W.det * D.det * (U.det)⁻¹ ∧
      (DRᵀ * DR).det = DR.det ^ 2 ∧
      0 ≤ (DRᵀ * DR).det := by
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  · rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
  · rw [Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact sq_nonneg _

end KatoBruhatHorizonAndUpqDeterminantalCocycle

section FierzQuillenBerezinianGHBridge

def fierzKreinAdj {n r : ℕ} (Jn : Matrix (Fin n) (Fin n) ℂ)
    (Jr : Matrix (Fin r) (Fin r) ℂ) (ψ : Matrix (Fin n) (Fin r) ℂ) :
    Matrix (Fin r) (Fin n) ℂ :=
  Jr * ψᴴ * Jn

def fierzGram {n r : ℕ} (Jn : Matrix (Fin n) (Fin n) ℂ)
    (Jr : Matrix (Fin r) (Fin r) ℂ) (ψ : Matrix (Fin n) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  fierzKreinAdj Jn Jr ψ * ψ

def fierzProjector {n r : ℕ} (Jn : Matrix (Fin n) (Fin n) ℂ)
    (Jr : Matrix (Fin r) (Fin r) ℂ) (ψ : Matrix (Fin n) (Fin r) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ψ * (fierzGram Jn Jr ψ)⁻¹ * fierzKreinAdj Jn Jr ψ

private theorem fierzGram_kreinSelfAdj {n r : ℕ}
    {Jn : Matrix (Fin n) (Fin n) ℂ} {Jr : Matrix (Fin r) (Fin r) ℂ}
    (hJnH : Jnᴴ = Jn) (hJrH : Jrᴴ = Jr) (hJr2 : Jr * Jr = 1)
    (ψ : Matrix (Fin n) (Fin r) ℂ) :
    Jr * (fierzGram Jn Jr ψ)ᴴ * Jr = fierzGram Jn Jr ψ := by
  dsimp [fierzGram, fierzKreinAdj]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hJnH, hJrH]
  rw [← Matrix.mul_assoc Jn ψ Jr, ← Matrix.mul_assoc Jr ψᴴ _,
    ← Matrix.mul_assoc (Jr * ψᴴ) (Jn * ψ) Jr, Matrix.mul_assoc _ Jr Jr, hJr2, Matrix.mul_one,
    ← Matrix.mul_assoc (Jr * ψᴴ) Jn ψ]

private theorem fierzGram_inv_kreinSelfAdj {r : ℕ}
    {Jr G : Matrix (Fin r) (Fin r) ℂ}
    (hJr2 : Jr * Jr = 1)
    (hGram_k : Jr * Gᴴ * Jr = G)
    (hGinvG : G⁻¹ * G = 1) :
    Jr * (G⁻¹)ᴴ * Jr = G⁻¹ := by
  have hmul : G * (Jr * (G⁻¹)ᴴ * Jr) = 1 := by
    calc G * (Jr * (G⁻¹)ᴴ * Jr)
        = (Jr * Gᴴ * Jr) * (Jr * (G⁻¹)ᴴ * Jr) := by rw [hGram_k]
      _ = (Jr * Gᴴ) * (Jr * (Jr * (G⁻¹)ᴴ * Jr)) := by rw [Matrix.mul_assoc (Jr * Gᴴ) Jr]
      _ = (Jr * Gᴴ) * ((Jr * (Jr * (G⁻¹)ᴴ)) * Jr) := by
            rw [← Matrix.mul_assoc Jr (Jr * (G⁻¹)ᴴ) Jr]
      _ = (Jr * Gᴴ) * ((G⁻¹)ᴴ * Jr) := by
            rw [← Matrix.mul_assoc Jr Jr (G⁻¹)ᴴ, hJr2, Matrix.one_mul]
      _ = Jr * ((G⁻¹ * G)ᴴ) * Jr := by
            rw [Matrix.mul_assoc Jr Gᴴ, ← Matrix.mul_assoc Gᴴ (G⁻¹)ᴴ Jr,
              ← Matrix.conjTranspose_mul, ← Matrix.mul_assoc Jr]
      _ = 1 := by rw [hGinvG, Matrix.conjTranspose_one, Matrix.mul_one, hJr2]
  calc Jr * (G⁻¹)ᴴ * Jr
      = (G⁻¹ * G) * (Jr * (G⁻¹)ᴴ * Jr) := by rw [hGinvG, Matrix.one_mul]
    _ = G⁻¹ * (G * (Jr * (G⁻¹)ᴴ * Jr)) := by rw [Matrix.mul_assoc]
    _ = G⁻¹ := by rw [hmul, Matrix.mul_one]

private theorem fierzProjector_kreinSelfAdj_core {n r : ℕ}
    {Jn : Matrix (Fin n) (Fin n) ℂ} {Jr : Matrix (Fin r) (Fin r) ℂ}
    (hJnH : Jnᴴ = Jn) (hJn2 : Jn * Jn = 1)
    (hJrH : Jrᴴ = Jr) (hJr2 : Jr * Jr = 1)
    (ψ : Matrix (Fin n) (Fin r) ℂ) (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : Jr * Aᴴ * Jr = A) :
    Jn * (ψ * A * (Jr * ψᴴ * Jn))ᴴ * Jn = ψ * A * (Jr * ψᴴ * Jn) := by
  have hconj : (ψ * A * (Jr * ψᴴ * Jn))ᴴ = Jn * ψ * Jr * Aᴴ * ψᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hJnH, hJrH,
      ← Matrix.mul_assoc Jn ψ Jr, ← Matrix.mul_assoc (Jn * ψ * Jr) Aᴴ ψᴴ]
  have hL : Jn * (Jn * ψ * Jr * Aᴴ * ψᴴ) = ψ * Jr * Aᴴ * ψᴴ := by
    rw [← Matrix.mul_assoc Jn (Jn * ψ * Jr * Aᴴ) ψᴴ,
      ← Matrix.mul_assoc Jn (Jn * ψ * Jr) Aᴴ,
      ← Matrix.mul_assoc Jn (Jn * ψ) Jr,
      ← Matrix.mul_assoc Jn Jn ψ, hJn2, Matrix.one_mul]
  rw [hconj, hL]
  calc (ψ * Jr * Aᴴ * ψᴴ) * Jn
      = ψ * (Jr * Aᴴ) * (ψᴴ * Jn) := by
          rw [Matrix.mul_assoc (ψ * Jr * Aᴴ) ψᴴ Jn, Matrix.mul_assoc ψ Jr Aᴴ]
    _ = ψ * ((Jr * Aᴴ) * (Jr * Jr)) * (ψᴴ * Jn) := by rw [hJr2, Matrix.mul_one]
    _ = ψ * (Jr * Aᴴ * Jr) * (Jr * ψᴴ * Jn) := by
          rw [← Matrix.mul_assoc (Jr * Aᴴ) Jr Jr,
            ← Matrix.mul_assoc ψ (Jr * Aᴴ * Jr) Jr,
            Matrix.mul_assoc (ψ * (Jr * Aᴴ * Jr)) Jr (ψᴴ * Jn),
            ← Matrix.mul_assoc Jr ψᴴ Jn]
    _ = ψ * A * (Jr * ψᴴ * Jn) := by rw [hA]

theorem fierzProjector_idempotent_and_kreinSelfAdj {n r : ℕ}
    {Jn : Matrix (Fin n) (Fin n) ℂ} {Jr : Matrix (Fin r) (Fin r) ℂ}
    (hJnH : Jnᴴ = Jn) (hJn2 : Jn * Jn = 1)
    (hJrH : Jrᴴ = Jr) (hJr2 : Jr * Jr = 1)
    {ψ : Matrix (Fin n) (Fin r) ℂ}
    (hG : IsUnit (fierzGram Jn Jr ψ)) :
    let R := fierzProjector Jn Jr ψ
    R * R = R ∧ Jn * Rᴴ * Jn = R := by
  intro R
  have hGram_k0 : Jr * (fierzGram Jn Jr ψ)ᴴ * Jr = fierzGram Jn Jr ψ :=
    fierzGram_kreinSelfAdj hJnH hJrH hJr2 ψ
  have hGdet : IsUnit (fierzGram Jn Jr ψ).det :=
    (Matrix.isUnit_iff_isUnit_det (fierzGram Jn Jr ψ)).mp hG
  have hGGinv : fierzGram Jn Jr ψ * (fierzGram Jn Jr ψ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (fierzGram Jn Jr ψ) hGdet
  have hGinvG : (fierzGram Jn Jr ψ)⁻¹ * fierzGram Jn Jr ψ = 1 :=
    Matrix.nonsing_inv_mul (fierzGram Jn Jr ψ) hGdet
  have hGinv_k : Jr * ((fierzGram Jn Jr ψ)⁻¹)ᴴ * Jr = (fierzGram Jn Jr ψ)⁻¹ :=
    fierzGram_inv_kreinSelfAdj hJr2 hGram_k0 hGinvG
  refine ⟨?_, ?_⟩
  · dsimp [R, fierzProjector]
    calc (ψ * (fierzGram Jn Jr ψ)⁻¹ * fierzKreinAdj Jn Jr ψ) *
          (ψ * (fierzGram Jn Jr ψ)⁻¹ * fierzKreinAdj Jn Jr ψ)
        = (ψ * (fierzGram Jn Jr ψ)⁻¹ *
            (fierzKreinAdj Jn Jr ψ * ψ * (fierzGram Jn Jr ψ)⁻¹)) *
            fierzKreinAdj Jn Jr ψ := by
            rw [← Matrix.mul_assoc (ψ * (fierzGram Jn Jr ψ)⁻¹ * fierzKreinAdj Jn Jr ψ)
                (ψ * (fierzGram Jn Jr ψ)⁻¹),
              Matrix.mul_assoc (ψ * (fierzGram Jn Jr ψ)⁻¹) (fierzKreinAdj Jn Jr ψ)
                (ψ * (fierzGram Jn Jr ψ)⁻¹),
              ← Matrix.mul_assoc (fierzKreinAdj Jn Jr ψ) ψ (fierzGram Jn Jr ψ)⁻¹]
      _ = ψ * (fierzGram Jn Jr ψ)⁻¹ * (fierzGram Jn Jr ψ * (fierzGram Jn Jr ψ)⁻¹) *
            fierzKreinAdj Jn Jr ψ := rfl
      _ = ψ * (fierzGram Jn Jr ψ)⁻¹ * fierzKreinAdj Jn Jr ψ := by
            rw [hGGinv, Matrix.mul_one]
  · dsimp [R, fierzProjector, fierzKreinAdj]
    exact fierzProjector_kreinSelfAdj_core hJnH hJn2 hJrH hJr2 ψ (fierzGram Jn Jr ψ)⁻¹ hGinv_k

theorem fierzProjector_H_gauge_invariant {n r : ℕ}
    (Jn : Matrix (Fin n) (Fin n) ℂ) {Jr : Matrix (Fin r) (Fin r) ℂ}
    (hJr2 : Jr * Jr = 1)
    (ψ : Matrix (Fin n) (Fin r) ℂ) (U : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (hG : IsUnit (fierzGram Jn Jr ψ)) :
    fierzProjector Jn Jr (ψ * U.1) = fierzProjector Jn Jr ψ := by
  let Uadj : (Matrix (Fin r) (Fin r) ℂ)ˣ :=
    { val := Jr * U.1ᴴ * Jr
      inv := Jr * (U⁻¹).1ᴴ * Jr
      val_inv := by
        calc (Jr * U.1ᴴ * Jr) * (Jr * (U⁻¹).1ᴴ * Jr)
            = (Jr * U.1ᴴ) * (Jr * (Jr * (U⁻¹).1ᴴ * Jr)) := by
                rw [Matrix.mul_assoc (Jr * U.1ᴴ) Jr]
          _ = (Jr * U.1ᴴ) * ((Jr * (Jr * (U⁻¹).1ᴴ)) * Jr) := by
                rw [← Matrix.mul_assoc Jr (Jr * (U⁻¹).1ᴴ) Jr]
          _ = (Jr * U.1ᴴ) * ((U⁻¹).1ᴴ * Jr) := by
                rw [← Matrix.mul_assoc Jr Jr (U⁻¹).1ᴴ, hJr2, Matrix.one_mul]
          _ = Jr * (((U⁻¹).1 * U.1)ᴴ) * Jr := by
                rw [Matrix.mul_assoc Jr U.1ᴴ, ← Matrix.mul_assoc U.1ᴴ (U⁻¹).1ᴴ Jr,
                  ← Matrix.conjTranspose_mul, ← Matrix.mul_assoc Jr]
          _ = 1 := by rw [Units.inv_mul, Matrix.conjTranspose_one, Matrix.mul_one, hJr2]
      inv_val := by
        calc (Jr * (U⁻¹).1ᴴ * Jr) * (Jr * U.1ᴴ * Jr)
            = (Jr * (U⁻¹).1ᴴ) * (Jr * (Jr * U.1ᴴ * Jr)) := by
                rw [Matrix.mul_assoc (Jr * (U⁻¹).1ᴴ) Jr]
          _ = (Jr * (U⁻¹).1ᴴ) * ((Jr * (Jr * U.1ᴴ)) * Jr) := by
                rw [← Matrix.mul_assoc Jr (Jr * U.1ᴴ) Jr]
          _ = (Jr * (U⁻¹).1ᴴ) * (U.1ᴴ * Jr) := by
                rw [← Matrix.mul_assoc Jr Jr U.1ᴴ, hJr2, Matrix.one_mul]
          _ = Jr * ((U.1 * (U⁻¹).1)ᴴ) * Jr := by
                rw [Matrix.mul_assoc Jr (U⁻¹).1ᴴ, ← Matrix.mul_assoc (U⁻¹).1ᴴ U.1ᴴ Jr,
                  ← Matrix.conjTranspose_mul, ← Matrix.mul_assoc Jr]
          _ = 1 := by rw [Units.mul_inv, Matrix.conjTranspose_one, Matrix.mul_one, hJr2] }
  have hadj_ψU : fierzKreinAdj Jn Jr (ψ * U.1) = Uadj.1 * fierzKreinAdj Jn Jr ψ := by
    unfold fierzKreinAdj
    rw [Matrix.conjTranspose_mul]
    calc Jr * (U.1ᴴ * ψᴴ) * Jn
        = Jr * ((U.1ᴴ * (Jr * Jr)) * ψᴴ) * Jn := by rw [hJr2, Matrix.mul_one]
      _ = (Jr * U.1ᴴ * Jr) * (Jr * ψᴴ * Jn) := by
            rw [← Matrix.mul_assoc U.1ᴴ Jr Jr, Matrix.mul_assoc (U.1ᴴ * Jr) Jr ψᴴ,
              ← Matrix.mul_assoc Jr (U.1ᴴ * Jr) (Jr * ψᴴ), ← Matrix.mul_assoc Jr U.1ᴴ Jr,
              Matrix.mul_assoc (Jr * U.1ᴴ * Jr) (Jr * ψᴴ) Jn]
  have hGram_U : fierzGram Jn Jr (ψ * U.1) = Uadj.1 * fierzGram Jn Jr ψ * U.1 := by
    unfold fierzGram
    rw [hadj_ψU, Matrix.mul_assoc Uadj.1, ← Matrix.mul_assoc (fierzKreinAdj Jn Jr ψ) ψ U.1,
      ← Matrix.mul_assoc Uadj.1]
  let G := fierzGram Jn Jr ψ
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hGGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGdet
  have hGram_inv : (fierzGram Jn Jr (ψ * U.1))⁻¹ = (U⁻¹).1 * G⁻¹ * (Uadj⁻¹).1 := by
    rw [hGram_U]
    refine Matrix.inv_eq_right_inv ?_
    calc (Uadj.1 * G * U.1) * ((U⁻¹).1 * G⁻¹ * (Uadj⁻¹).1)
        = (Uadj.1 * G * ((U.1 * (U⁻¹).1) * G⁻¹)) * (Uadj⁻¹).1 := by
            rw [← Matrix.mul_assoc (Uadj.1 * G * U.1) ((U⁻¹).1 * G⁻¹) (Uadj⁻¹).1,
              Matrix.mul_assoc (Uadj.1 * G) U.1 ((U⁻¹).1 * G⁻¹),
              ← Matrix.mul_assoc U.1 (U⁻¹).1 G⁻¹]
      _ = Uadj.1 * (G * G⁻¹) * (Uadj⁻¹).1 := by
            rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc Uadj.1 G G⁻¹]
      _ = 1 := by rw [hGGinv, Matrix.mul_one]; exact Uadj.val_inv
  unfold fierzProjector
  rw [hadj_ψU, hGram_inv]
  calc (ψ * U.1) * ((U⁻¹).1 * G⁻¹ * (Uadj⁻¹).1) * (Uadj.1 * fierzKreinAdj Jn Jr ψ)
      = (ψ * ((U.1 * (U⁻¹).1) * G⁻¹ * (Uadj⁻¹).1)) * (Uadj.1 * fierzKreinAdj Jn Jr ψ) := by
          rw [Matrix.mul_assoc ψ U.1 _, ← Matrix.mul_assoc U.1 ((U⁻¹).1 * G⁻¹) (Uadj⁻¹).1,
            ← Matrix.mul_assoc U.1 (U⁻¹).1 G⁻¹]
    _ = ψ * (G⁻¹ * ((Uadj⁻¹).1 * Uadj.1)) * fierzKreinAdj Jn Jr ψ := by
          rw [Units.mul_inv, Matrix.one_mul,
            ← Matrix.mul_assoc (ψ * (G⁻¹ * (Uadj⁻¹).1)) Uadj.1 _,
            Matrix.mul_assoc ψ (G⁻¹ * (Uadj⁻¹).1) Uadj.1,
            Matrix.mul_assoc G⁻¹ (Uadj⁻¹).1 Uadj.1]
    _ = ψ * G⁻¹ * fierzKreinAdj Jn Jr ψ := by
          rw [Units.inv_mul, Matrix.mul_one]

def overlapSection {n r : ℕ} (Jn : Matrix (Fin n) (Fin n) ℂ)
    (Jr : Matrix (Fin r) (Fin r) ℂ) (ψ₀ ψ : Matrix (Fin n) (Fin r) ℂ) : ℂ :=
  (fierzKreinAdj Jn Jr ψ₀ * ψ).det

theorem overlapSection_fiber_multiplier {n r : ℕ}
    (Jn : Matrix (Fin n) (Fin n) ℂ) (Jr : Matrix (Fin r) (Fin r) ℂ)
    (ψ₀ ψ : Matrix (Fin n) (Fin r) ℂ) (U : Matrix (Fin r) (Fin r) ℂ) :
    overlapSection Jn Jr ψ₀ (ψ * U) = overlapSection Jn Jr ψ₀ ψ * U.det := by
  unfold overlapSection
  rw [← Matrix.mul_assoc, Matrix.det_mul]

def berezinianCharacter (rF rB : ℕ) :
    ((Matrix (Fin rF) (Fin rF) ℂ)ˣ × (Matrix (Fin rB) (Fin rB) ℂ)ˣ) →* ℂˣ where
  toFun p :=
    Units.map (Matrix.detMonoidHom : Matrix (Fin rF) (Fin rF) ℂ →* ℂ) p.1 *
      (Units.map (Matrix.detMonoidHom : Matrix (Fin rB) (Fin rB) ℂ →* ℂ) p.2)⁻¹
  map_one' := by simp
  map_mul' p₁ p₂ := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv]
    simp only [mul_assoc, mul_left_comm]

theorem berezinian_odd_reflection_sign_flip {rF rB : ℕ}
    (UF : (Matrix (Fin rF) (Fin rF) ℂ)ˣ) (UB : (Matrix (Fin rB) (Fin rB) ℂ)ˣ)
    (RF : (Matrix (Fin rF) (Fin rF) ℂ)ˣ)
    (hodd : (RF.1).det = -1) :
    ((berezinianCharacter rF rB (UF * RF, UB) : ℂˣ) : ℂ) =
      -(((berezinianCharacter rF rB (UF, UB) : ℂˣ) : ℂ)) := by
  simp only [berezinianCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
    Units.val_inv_eq_inv_val, map_mul, Units.coe_map]
  change ((UF.1).det * (RF.1).det) * ((UB.1).det)⁻¹ = -((UF.1).det * ((UB.1).det)⁻¹)
  rw [hodd, mul_neg_one, neg_mul]

end FierzQuillenBerezinianGHBridge

end InfoGeometry.Canonical.CanonicalProjectiveBerezinianCocycleSynthesis
