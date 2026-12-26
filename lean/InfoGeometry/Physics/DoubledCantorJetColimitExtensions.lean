/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CantorFilteredJetColimit
import InfoGeometry.Physics.DoubledCantorTreeDrazin
import Mathlib.Tactic

set_option autoImplicit false

namespace InfoGeometry.Physics.DoubledCantorJetColimitExtensions

open InfoGeometry.Canonical InfoGeometry.Canonical.CantorFilteredJetColimit InfoGeometry.Physics
open CategoryTheory CategoryTheory.Limits Matrix Finset BigOperators

noncomputable section

/-! ## 1. Functorial Cantor Matrix Block-Doubling Tower & Filtered Colimit -/

section CantorMatrixTowerExtensions

private lemma div_two_lt_two_pow {n k : ℕ} (hk : k < 2 ^ (n + 1)) : k / 2 < 2 ^ n := by
  rw [pow_succ'] at hk
  omega

private lemma mul_two_add_lt_two_pow {n q r : ℕ} (hq : q < 2 ^ n) (hr : r < 2) :
    2 * q + r < 2 ^ (n + 1) := by
  rw [pow_succ']
  have hq2 : q + 1 ≤ 2 ^ n := hq
  have hr2 : r ≤ 1 := Nat.lt_succ_iff.mp hr
  omega

/-- Binary index splitting `Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))` via `(q, r) ↦ 2 * q + r`. -/
def finTwoPowSuccEquiv (n : ℕ) : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) where
  toFun p := ⟨2 * p.1.val + p.2.val, mul_two_add_lt_two_pow p.1.isLt p.2.isLt⟩
  invFun i := (⟨i.val / 2, div_two_lt_two_pow i.isLt⟩, ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      have h2 := p.2.isLt
      omega
    · apply Fin.ext
      dsimp only
      have h2 := p.2.isLt
      omega
  right_inv i := by
    apply Fin.ext
    dsimp only
    omega

universe u

variable (𝕜 : Type u) [CommRing 𝕜]

/-- **Functorial Cantor Block-Doubling Embedding (`M ↦ M ⊗ I₂`):**
Embeds `End(𝕜^{2^n})` into `End(𝕜^{2^{n+1}})` by interleaving two identical copies of `M`
along the new leaf bit: `(ι_n M)_{2p+r, 2q+s} = δ_{r, s} M_{p, q}`. -/
def cantorMatrixEmbed (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜 →ₗ[𝕜]
      Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) 𝕜 where
  toFun M := Matrix.of fun i j =>
    if i.val % 2 = j.val % 2 then
      M ⟨i.val / 2, div_two_lt_two_pow i.isLt⟩ ⟨j.val / 2, div_two_lt_two_pow j.isLt⟩
    else 0
  map_add' A B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

@[simp] theorem cantorMatrixEmbed_apply (n : ℕ)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜)
    (i j : Fin (2 ^ (n + 1))) :
    cantorMatrixEmbed 𝕜 n M i j =
      if i.val % 2 = j.val % 2 then
        M ⟨i.val / 2, div_two_lt_two_pow i.isLt⟩ ⟨j.val / 2, div_two_lt_two_pow j.isLt⟩
      else 0 := rfl

theorem cantorMatrixEmbed_one (n : ℕ) :
    cantorMatrixEmbed 𝕜 n (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜) = 1 := by
  ext i j
  simp only [cantorMatrixEmbed_apply, Matrix.one_apply]
  by_cases hmod : i.val % 2 = j.val % 2
  · simp only [hmod, ↓reduceIte]
    have hiff : (⟨i.val / 2, div_two_lt_two_pow i.isLt⟩ : Fin (2 ^ n)) =
        ⟨j.val / 2, div_two_lt_two_pow j.isLt⟩ ↔ i = j := by
      constructor
      · intro h
        apply Fin.ext
        have hd : i.val / 2 = j.val / 2 := congr_arg Fin.val h
        omega
      · intro h; subst h; rfl
    by_cases h : i = j
    · simp [h]
    · have hne : (⟨i.val / 2, div_two_lt_two_pow i.isLt⟩ : Fin (2 ^ n)) ≠
          ⟨j.val / 2, div_two_lt_two_pow j.isLt⟩ := fun hc => h (hiff.mp hc)
      simp [h, hne]
  · have hne : i ≠ j := fun h => hmod (by subst h; rfl)
    simp [hmod, hne]

theorem cantorMatrixEmbed_mul (n : ℕ)
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜) :
    cantorMatrixEmbed 𝕜 n (A * B) =
      cantorMatrixEmbed 𝕜 n A * cantorMatrixEmbed 𝕜 n B := by
  ext i j
  rw [Matrix.mul_apply, ← (finTwoPowSuccEquiv n).sum_comp]
  simp only [Fintype.sum_prod_type, finTwoPowSuccEquiv, Equiv.coe_fn_mk,
    cantorMatrixEmbed_apply]
  have hterm : ∀ (q : Fin (2 ^ n)) (r : Fin 2),
      (if i.val % 2 = (2 * q.val + r.val) % 2 then
          A ⟨i.val / 2, div_two_lt_two_pow i.isLt⟩
            ⟨(2 * q.val + r.val) / 2, div_two_lt_two_pow (mul_two_add_lt_two_pow q.isLt r.isLt)⟩
        else 0) *
      (if (2 * q.val + r.val) % 2 = j.val % 2 then
          B ⟨(2 * q.val + r.val) / 2, div_two_lt_two_pow (mul_two_add_lt_two_pow q.isLt r.isLt)⟩
            ⟨j.val / 2, div_two_lt_two_pow j.isLt⟩
        else 0) =
      if r.val = i.val % 2 ∧ r.val = j.val % 2 then
        A ⟨i.val / 2, div_two_lt_two_pow i.isLt⟩ q *
        B q ⟨j.val / 2, div_two_lt_two_pow j.isLt⟩
      else 0 := by
    intro q r
    have hr_lt := r.isLt
    have hrmod : (2 * q.val + r.val) % 2 = r.val := by omega
    have hrdiv :
        (⟨(2 * q.val + r.val) / 2, div_two_lt_two_pow (mul_two_add_lt_two_pow q.isLt r.isLt)⟩ :
          Fin (2 ^ n)) = q := by
      apply Fin.ext; dsimp only; omega
    rw [hrmod, hrdiv]
    by_cases h1 : i.val % 2 = r.val
    · by_cases h2 : r.val = j.val % 2
      · simp [h1, h2]
      · simp [h1, h2]
    · have h1' : r.val ≠ i.val % 2 := Ne.symm h1
      simp [h1, h1']
  simp_rw [hterm]
  by_cases hij : i.val % 2 = j.val % 2
  · simp only [hij, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    let r0 : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single r0]
    · simp [r0]
    · intro r _ hr
      have hne : r.val ≠ j.val % 2 := fun h => hr (Fin.ext h)
      simp [hne]
    · intro hr0; exact False.elim (hr0 (Finset.mem_univ r0))
  · simp only [hij, ↓reduceIte]
    refine (Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_).symm
    have hfalse : ¬(r.val = i.val % 2 ∧ r.val = j.val % 2) :=
      fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
    simp [hfalse]

theorem cantorMatrixEmbed_injective (n : ℕ) :
    Function.Injective (cantorMatrixEmbed 𝕜 n) := by
  intro A B h
  ext p q
  let i : Fin (2 ^ (n + 1)) := ⟨2 * p.val, by have := p.isLt; rw [pow_succ']; omega⟩
  let j : Fin (2 ^ (n + 1)) := ⟨2 * q.val, by have := q.isLt; rw [pow_succ']; omega⟩
  have hij := congr_fun (congr_fun h i) j
  simp only [cantorMatrixEmbed_apply, i, j] at hij
  have hmod : (2 * p.val) % 2 = (2 * q.val) % 2 := by omega
  have hp : (⟨(2 * p.val) / 2, div_two_lt_two_pow i.isLt⟩ : Fin (2 ^ n)) = p := by
    apply Fin.ext; dsimp only; omega
  have hq : (⟨(2 * q.val) / 2, div_two_lt_two_pow j.isLt⟩ : Fin (2 ^ n)) = q := by
    apply Fin.ext; dsimp only; omega
  simpa [hmod, hp, hq] using hij

/-- The object `End(𝕜^{2^n})` in `ModuleCat.{u} 𝕜`. -/
def cantorMatrixObj (n : ℕ) : ModuleCat.{u} 𝕜 :=
  ModuleCat.of 𝕜 (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜)

/-- The step morphism `ι_n : End(𝕜^{2^n}) ⟶ End(𝕜^{2^{n+1}})` in `ModuleCat.{u} 𝕜`. -/
def cantorMatrixStep (n : ℕ) : cantorMatrixObj 𝕜 n ⟶ cantorMatrixObj 𝕜 (n + 1) :=
  ModuleCat.ofHom (cantorMatrixEmbed 𝕜 n)

/-- Iterated transition morphism `ι_{n, m} : End(𝕜^{2^n}) ⟶ End(𝕜^{2^m})` for `n ≤ m`. -/
def cantorMatrixMap {n m : ℕ} (h : n ≤ m) :
    cantorMatrixObj 𝕜 n ⟶ cantorMatrixObj 𝕜 m :=
  Nat.leRec (𝟙 (cantorMatrixObj 𝕜 n)) (fun {k} _ f => f ≫ cantorMatrixStep 𝕜 k) h

theorem cantorMatrixMap_refl (n : ℕ) :
    cantorMatrixMap 𝕜 (le_refl n) = 𝟙 (cantorMatrixObj 𝕜 n) := by
  unfold cantorMatrixMap
  exact Nat.leRec_self _ _

theorem cantorMatrixMap_comp {n m l : ℕ} (hnm : n ≤ m) (hml : m ≤ l) :
    cantorMatrixMap 𝕜 (le_trans hnm hml) =
      cantorMatrixMap 𝕜 hnm ≫ cantorMatrixMap 𝕜 hml := by
  induction hml with
  | refl =>
    simp [cantorMatrixMap_refl]
  | step hmk ih =>
    have h1 : cantorMatrixMap 𝕜 (le_trans hnm (Nat.le_succ_of_le hmk)) =
        cantorMatrixMap 𝕜 (le_trans hnm hmk) ≫ cantorMatrixStep 𝕜 _ := by
      unfold cantorMatrixMap
      exact Nat.leRec_succ _ _ _
    have h2 : cantorMatrixMap 𝕜 (Nat.le_succ_of_le hmk) =
        cantorMatrixMap 𝕜 hmk ≫ cantorMatrixStep 𝕜 _ := by
      unfold cantorMatrixMap
      exact Nat.leRec_succ _ _ _
    rw [h1, ih, h2, Category.assoc]

/-- **Functorial Cantor Matrix Jet Tower `ℕ ⥤ ModuleCat.{u} 𝕜`:**
Assembles the finite-depth Cantor matrix algebras `End(𝕜^{2^n})` and block-doubling embeddings
`M ↦ M ⊗ I₂` into a filtered diagram over `(ℕ, ≤)`. -/
def cantorMatrixDiagram : CantorJetTower 𝕜 where
  obj n := cantorMatrixObj 𝕜 n
  map {_ _} f := cantorMatrixMap 𝕜 (leOfHom f)
  map_id n := cantorMatrixMap_refl 𝕜 n
  map_comp {_ _ _} f g := cantorMatrixMap_comp 𝕜 (leOfHom f) (leOfHom g)

/-- Unique mediating morphism from `cantorUniqueInfinity` to any cocone. -/
theorem cantorUniqueInfinity_iso_unique (R : Type u) [Ring R]
    (D : CantorJetTower R) (c : Cocone D) :
    ∃! f : cantorUniqueInfinity R D ⟶ c.pt,
      ∀ n : ℕ, colimit.ι D n ≫ f = c.ι.app n := by
  refine ⟨(colimit.isColimit D).desc c, ?_, ?_⟩
  · intro n
    exact (colimit.isColimit D).fac c n
  · intro g hg
    exact (colimit.isColimit D).uniq c g hg

/-- **Unique Infinite Cantor Matrix Limit:**
Any universal cocone over `cantorMatrixDiagram 𝕜` is canonically isomorphic to
`cantorUniqueInfinity 𝕜 (cantorMatrixDiagram 𝕜)`. -/
theorem cantorMatrixDiagram_unique_limit
    {c : Cocone (cantorMatrixDiagram 𝕜)} (hc : IsColimit c) :
    Nonempty (cantorUniqueInfinity 𝕜 (cantorMatrixDiagram 𝕜) ≅ c.pt) :=
  cantorUniqueInfinity_universal 𝕜 (cantorMatrixDiagram 𝕜) hc

end CantorMatrixTowerExtensions

/-! ## 2. Chiral Index & Full Length-`(n + 1)` Cantor Jet Scheme -/

section DoubledCantorIndexExtensions

/-- The maximal leaf `2 ^ n - 1` has exact Hamming weight `n`. -/
theorem bitWeight_two_pow_sub_one : ∀ n : ℕ, bitWeight (2 ^ n - 1) = n
  | 0 => by simp
  | n + 1 => by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hrew : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      rw [pow_succ']; omega
    rw [hrew, bitWeight_two_mul_add_one, bitWeight_two_pow_sub_one n]

variable (𝕜 : Type*) [CommRing 𝕜]

/-- Chiral anticommutation `Γ_n * D_n = -D_n * Γ_n` for the total Cantor Dirac operator. -/
theorem cantorΓ_anticomm_D (n : ℕ) :
    cantorΓ 𝕜 n * cantorD 𝕜 n = -(cantorD 𝕜 n * cantorΓ 𝕜 n) := by
  rw [cantorD_eq_add, Matrix.mul_add, Matrix.add_mul,
    cantorΓ_anticomm_d, cantorΓ_anticomm_δ, neg_add]

/-- At level `n = 0`, the chiral index is `Tr(Γ_0) = 1`. -/
theorem trace_cantorΓ_zero : Matrix.trace (cantorΓ 𝕜 0) = 1 := by
  simp [Matrix.trace, cantorΓ]

/-- For every level `n ≥ 1`, the chiral index vanishes: `Tr(Γ_{n+1}) = 0`
by pairing leaves `2k` and `2k + 1`. -/
theorem trace_cantorΓ_succ (n : ℕ) : Matrix.trace (cantorΓ 𝕜 (n + 1)) = 0 := by
  simp only [Matrix.trace, Matrix.diag, cantorΓ, Matrix.diagonal_apply_eq]
  rw [← (finTwoPowSuccEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Fin.sum_univ_two]
  simp only [finTwoPowSuccEquiv, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Nat.add_zero,
    bitWeight_two_mul, bitWeight_two_mul_add_one, pow_succ']
  ring

/-- The full-depth seed `W_n = Γ_n` annihilates `D_n^{n+1}`. -/
theorem cantorΓ_mul_cantorD_pow_succ_zero (n : ℕ) :
    cantorΓ 𝕜 n * cantorD 𝕜 n ^ (n + 1) = 0 := by
  rw [cantorD_pow_succ_zero, Matrix.mul_zero]

/-- Helper: `(-1)^n * x = 0` implies `x = 0` in any commutative ring (since `(-1)^n` is its own
inverse). -/
private lemma eq_zero_of_neg_one_pow_mul_eq_zero {x : 𝕜} {n : ℕ}
    (h : (-1 : 𝕜) ^ n * x = 0) : x = 0 := by
  have hsq : (-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    x = 1 * x := (one_mul x).symm
    _ = ((-1 : 𝕜) ^ n * (-1 : 𝕜) ^ n) * x := by rw [hsq]
    _ = (-1 : 𝕜) ^ n * ((-1 : 𝕜) ^ n * x) := by rw [mul_assoc]
    _ = 0 := by rw [h, mul_zero]

/-- In characteristic zero, `Γ_n * D_n^n ≠ 0`, certifying that `W_n = Γ_n`
realizes the full observable Cantor jet scheme of length `n + 1`. -/
theorem cantorΓ_mul_cantorD_pow_n_ne_zero [CharZero 𝕜] (n : ℕ) :
    cantorΓ 𝕜 n * cantorD 𝕜 n ^ n ≠ 0 := by
  intro h
  let top : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one⟩
  let bot : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  have hcorner := congr_fun (congr_fun h top) bot
  simp only [Matrix.zero_apply, cantorΓ, Matrix.diagonal_mul] at hcorner
  rw [show (top : ℕ) = 2 ^ n - 1 from rfl, bitWeight_two_pow_sub_one n,
    cantorD_pow_n_corner 𝕜 n] at hcorner
  have hzero : (Nat.factorial n : 𝕜) = 0 := eq_zero_of_neg_one_pow_mul_eq_zero 𝕜 hcorner
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) hzero

end DoubledCantorIndexExtensions

/-! ## 3. Augmented Bulk+Cavity Peirce Curvature Seed of Exact Length `n + 1` -/

section AugmentedCantorPeirceSeed

variable (𝕜 : Type*) [CommRing 𝕜]

/-- Augmented bulk projector `P_n = diag(0, 1)` on `Fin (2 ^ n) ⊕ Fin 1`. -/
def cantorAugP (n : ℕ) : Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) 𝕜 :=
  Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin 1) (Fin 1) 𝕜)

/-- Augmented cavity projector `Q_n = diag(I_{2^n}, 0)` on `Fin (2 ^ n) ⊕ Fin 1`. -/
def cantorAugQ (n : ℕ) : Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) 𝕜 :=
  Matrix.fromBlocks (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) 𝕜) 0 0 0

theorem cantorAugP_idem (n : ℕ) : cantorAugP 𝕜 n * cantorAugP 𝕜 n = cantorAugP 𝕜 n := by
  simp [cantorAugP, Matrix.fromBlocks_multiply]

theorem cantorAugQ_idem (n : ℕ) : cantorAugQ 𝕜 n * cantorAugQ 𝕜 n = cantorAugQ 𝕜 n := by
  simp [cantorAugQ, Matrix.fromBlocks_multiply]

theorem cantorAugP_add_Q (n : ℕ) : cantorAugP 𝕜 n + cantorAugQ 𝕜 n = 1 := by
  simp [cantorAugP, cantorAugQ, Matrix.fromBlocks_add, Matrix.fromBlocks_one]

theorem cantorAugP_mul_Q (n : ℕ) : cantorAugP 𝕜 n * cantorAugQ 𝕜 n = 0 := by
  simp [cantorAugP, cantorAugQ, Matrix.fromBlocks_multiply, Matrix.fromBlocks_zero]

/-- Augmented chiral grading `Γ_n ⊕ 1` on `Fin (2 ^ n) ⊕ Fin 1`. -/
def cantorAugΓ (n : ℕ) : Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) 𝕜 :=
  Matrix.fromBlocks (cantorΓ 𝕜 n) 0 0 (1 : Matrix (Fin 1) (Fin 1) 𝕜)

/-- Augmented nilpotent Drazin radical `N_n = D_n ⊕ 0` on `Fin (2 ^ n) ⊕ Fin 1`. -/
def cantorAugN (n : ℕ) : Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) 𝕜 :=
  Matrix.fromBlocks (cantorD 𝕜 n) 0 0 0

theorem cantorAugN_pow (n : ℕ) :
    ∀ (m : ℕ), 0 < m →
      cantorAugN 𝕜 n ^ m = Matrix.fromBlocks (cantorD 𝕜 n ^ m) 0 0 0
  | 0, hm => by omega
  | 1, _ => by simp [cantorAugN]
  | m + 2, _ => by
    rw [pow_succ, cantorAugN_pow n (m + 1) (Nat.succ_pos m), cantorAugN,
      Matrix.fromBlocks_multiply]
    simp [pow_succ]

theorem cantorAugN_pow_top_left (n m : ℕ) (i j : Fin (2 ^ n)) :
    (cantorAugN 𝕜 n ^ m) (Sum.inl i) (Sum.inl j) = (cantorD 𝕜 n ^ m) i j := by
  cases m with
  | zero => simp [Matrix.one_apply]
  | succ m =>
    rw [cantorAugN_pow 𝕜 n (m + 1) (Nat.succ_pos m)]
    rfl

theorem cantorAugN_pow_succ_zero (n : ℕ) : cantorAugN 𝕜 n ^ (n + 1) = 0 := by
  rw [cantorAugN_pow 𝕜 n (n + 1) (Nat.succ_pos n), cantorD_pow_succ_zero,
    Matrix.fromBlocks_zero]

/-- Maximal Cantor leaf index `top = 2 ^ n - 1`. -/
def cantorTop (n : ℕ) : Fin (2 ^ n) :=
  ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one⟩

/-- Minimal Cantor leaf index `bot = 0`. -/
def cantorBot (n : ℕ) : Fin (2 ^ n) :=
  ⟨0, Nat.two_pow_pos n⟩

/-- Coupling operator `A_n = E_{inl top, inr 0}` from bulk to cavity top leaf. -/
def cantorAugA (n : ℕ) : Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) 𝕜 :=
  Matrix.fromBlocks 0 (Matrix.single (cantorTop n) (0 : Fin 1) 1) 0 0

/-- Coupling operator `B_n = E_{inr 0, inl top}` from cavity top leaf to bulk. -/
def cantorAugB (n : ℕ) : Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) 𝕜 :=
  Matrix.fromBlocks 0 0 (Matrix.single (0 : Fin 1) (cantorTop n) 1) 0

/-- Peirce curvature `Ω_{Q_n}(A_n, B_n) = Q_n A_n P_n B_n Q_n - Q_n B_n P_n A_n Q_n`. -/
def cantorAugPeirceCurvature (n : ℕ) :
    Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) 𝕜 :=
  cantorAugQ 𝕜 n * cantorAugA 𝕜 n * cantorAugP 𝕜 n * cantorAugB 𝕜 n * cantorAugQ 𝕜 n -
    cantorAugQ 𝕜 n * cantorAugB 𝕜 n * cantorAugP 𝕜 n * cantorAugA 𝕜 n * cantorAugQ 𝕜 n

/-- Chiral Peirce curvature seed `W_n = Γ_n Ω_{Q_n}(A_n, B_n) Q_n`. -/
def cantorAugSeed (n : ℕ) : Matrix (Fin (2 ^ n) ⊕ Fin 1) (Fin (2 ^ n) ⊕ Fin 1) 𝕜 :=
  cantorAugΓ 𝕜 n * cantorAugPeirceCurvature 𝕜 n * cantorAugQ 𝕜 n

theorem cantorAugPeirceCurvature_eq_fromBlocks (n : ℕ) :
    cantorAugPeirceCurvature 𝕜 n =
      Matrix.fromBlocks (Matrix.single (cantorTop n) (cantorTop n) (1 : 𝕜)) 0 0 0 := by
  unfold cantorAugPeirceCurvature cantorAugP cantorAugQ cantorAugA cantorAugB
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add]
  have hprod :
      Matrix.single (cantorTop n) (0 : Fin 1) (1 : 𝕜) *
        Matrix.single (0 : Fin 1) (cantorTop n) (1 : 𝕜) =
      Matrix.single (cantorTop n) (cantorTop n) (1 : 𝕜) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Fin.sum_univ_one]
    by_cases hi : i = cantorTop n <;> by_cases hj : j = cantorTop n <;>
      simp [hi, hj, eq_comm]
  rw [hprod]
  simp [Matrix.fromBlocks_zero]

theorem cantorAugSeed_eq_fromBlocks (n : ℕ) :
    cantorAugSeed 𝕜 n =
      Matrix.fromBlocks (cantorΓ 𝕜 n * Matrix.single (cantorTop n) (cantorTop n) (1 : 𝕜)) 0 0 0 := by
  rw [cantorAugSeed, cantorAugPeirceCurvature_eq_fromBlocks]
  simp [cantorAugΓ, cantorAugQ, Matrix.fromBlocks_multiply]

/-- The augmented Peirce curvature seed `W_n` annihilates `N_n^{n+1}`. -/
theorem cantorAugSeed_mul_pow_succ_zero (n : ℕ) :
    cantorAugSeed 𝕜 n * cantorAugN 𝕜 n ^ (n + 1) = 0 := by
  rw [cantorAugN_pow_succ_zero, Matrix.mul_zero]

/-- In characteristic zero, the `(inl top, inl bot)` entry of `W_n * N_n^n` equals
`(-1)^n * n!`, certifying `W_n * N_n^n ≠ 0` and exact observable scheme length `r = n + 1`. -/
theorem cantorAugSeed_mul_pow_n_corner (n : ℕ) :
    (cantorAugSeed 𝕜 n * cantorAugN 𝕜 n ^ n)
      (Sum.inl (cantorTop n)) (Sum.inl (cantorBot n)) =
      (-1 : 𝕜) ^ n * (Nat.factorial n : 𝕜) := by
  rw [cantorAugSeed_eq_fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
    zero_mul, Finset.sum_const_zero, add_zero, cantorAugN_pow_top_left]
  have hmul :
      ∑ x : Fin (2 ^ n),
        (cantorΓ 𝕜 n * Matrix.single (cantorTop n) (cantorTop n) (1 : 𝕜)) (cantorTop n) x *
          (cantorD 𝕜 n ^ n) x (cantorBot n) =
      (cantorΓ 𝕜 n * Matrix.single (cantorTop n) (cantorTop n) (1 : 𝕜) * cantorD 𝕜 n ^ n)
        (cantorTop n) (cantorBot n) := by
    rw [Matrix.mul_apply]
  rw [hmul, Matrix.mul_assoc, Matrix.mul_apply]
  rw [Finset.sum_eq_single (cantorTop n)]
  · rw [cantorΓ, Matrix.diagonal_apply_eq, Matrix.mul_apply,
      Finset.sum_eq_single (cantorTop n)]
    · simp only [Matrix.single, Matrix.of_apply, and_self, ↓reduceIte, one_mul]
      rw [show (cantorTop n : ℕ) = 2 ^ n - 1 from rfl, bitWeight_two_pow_sub_one n]
      exact congrArg ((-1 : 𝕜) ^ n * ·) (cantorD_pow_n_corner 𝕜 n)
    · intro x _ hx
      simp [Matrix.single, Matrix.of_apply, Ne.symm hx]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro x _ hx
    simp [cantorΓ, Ne.symm hx]
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem cantorAugSeed_mul_pow_n_ne_zero [CharZero 𝕜] (n : ℕ) :
    cantorAugSeed 𝕜 n * cantorAugN 𝕜 n ^ n ≠ 0 := by
  intro h
  have hcorner := congr_fun (congr_fun h (Sum.inl (cantorTop n))) (Sum.inl (cantorBot n))
  rw [cantorAugSeed_mul_pow_n_corner, Matrix.zero_apply] at hcorner
  have hzero : (Nat.factorial n : 𝕜) = 0 := eq_zero_of_neg_one_pow_mul_eq_zero 𝕜 hcorner
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) hzero

end AugmentedCantorPeirceSeed

end

end InfoGeometry.Physics.DoubledCantorJetColimitExtensions
