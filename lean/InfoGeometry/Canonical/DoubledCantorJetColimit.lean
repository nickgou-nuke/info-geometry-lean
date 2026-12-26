/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Logic.Equiv.Fin.Basic
import InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Canonical

open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge

universe u

section CantorJetColimit

/-- A sequential directed tower of `R`-modules `V_0 → V_1 → V_2 → ...` over `ℕ`,
representing finite-depth Cantor lattice observable jet spaces. -/
structure CantorJetTower (R : Type u) [Ring R] where
  stage : ℕ → ModuleCat.{u} R
  iota : ∀ n : ℕ, stage n ⟶ stage (n + 1)

/-- Constructive T17 inhabitant for `CantorJetTower ℝ`. -/
instance : Inhabited (CantorJetTower ℝ) where
  default :=
    { stage := fun _ => ModuleCat.of ℝ PUnit
      iota := fun _ => 𝟙 _ }

namespace CantorJetTower

variable {R : Type u} [Ring R]

/-- Lift a `CantorJetTower R` to a functor `ℕ ⥤ ModuleCat R` via `Functor.ofSequence`. -/
def toFunctor (T : CantorJetTower R) : ℕ ⥤ ModuleCat.{u} R :=
  CategoryTheory.Functor.ofSequence T.iota

@[simp]
theorem toFunctor_obj (T : CantorJetTower R) (n : ℕ) :
    T.toFunctor.obj n = T.stage n :=
  rfl

@[simp]
theorem toFunctor_map_succ (T : CantorJetTower R) (n : ℕ) :
    T.toFunctor.map (homOfLE (Nat.le_add_right n 1)) = T.iota n :=
  CategoryTheory.Functor.ofSequence_map_homOfLE_succ T.iota n

end CantorJetTower

/-- `(ℕ, ≤)` is a filtered category (`IsFiltered ℕ`). -/
theorem nat_isFiltered : IsFiltered ℕ :=
  inferInstance

noncomputable section

/-- Because `(ℕ, ≤)` is filtered and `ModuleCat.{u} R` has sequential colimits,
`colimit T.toFunctor` defines the canonical infinite-depth Cantor limit module. -/
def cantorUniqueInfinity {R : Type u} [Ring R] (T : CantorJetTower R) : ModuleCat.{u} R :=
  colimit T.toFunctor

/-- Universal uniqueness of `cantorUniqueInfinity T`: any colimit cocone `c` on
`T.toFunctor` is canonically isomorphic to `cantorUniqueInfinity T`. -/
def cantorUniqueInfinity_universal {R : Type u} [Ring R] (T : CantorJetTower R)
    {c : Cocone T.toFunctor} (hc : IsColimit c) :
    cantorUniqueInfinity T ≅ c.pt :=
  (colimit.isColimit T.toFunctor).coconePointUniqueUpToIso hc

theorem cantorUniqueInfinity_universal_nonempty {R : Type u} [Ring R] (T : CantorJetTower R)
    {c : Cocone T.toFunctor} (hc : IsColimit c) :
    Nonempty (cantorUniqueInfinity T ≅ c.pt) :=
  ⟨cantorUniqueInfinity_universal T hc⟩

/-- Uniqueness of the mediating morphism out of `cantorUniqueInfinity T`. -/
theorem cantorUniqueInfinity_uniq {R : Type u} [Ring R] (T : CantorJetTower R)
    {c : Cocone T.toFunctor} (f : cantorUniqueInfinity T ⟶ c.pt)
    (hf : ∀ n : ℕ, colimit.ι T.toFunctor n ≫ f = c.ι.app n) :
    f = colimit.desc T.toFunctor c :=
  (colimit.isColimit T.toFunctor).uniq c f hf

end

end CantorJetColimit

section DoubledCantorTriple

open Matrix

/-- Index equivalence `Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))` for block doubling. -/
def cantorDoubleEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring : 2 ^ n + 2 ^ n = 2 ^ (n + 1)))

/-- Algebra equivalence reindexing block matrices along `cantorDoubleEquiv n`. -/
def cantorDoubleAlgEquiv (n : ℕ) :
    Matrix (Fin (2 ^ n) ⊕ Fin (2 ^ n)) (Fin (2 ^ n) ⊕ Fin (2 ^ n)) ℝ ≃ₐ[ℝ]
      Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ (cantorDoubleEquiv n)

/-- Block-diagonal embedding `diag(A, D)` along `cantorDoubleEquiv n`. -/
def cantorDoubleBlock {n : ℕ}
    (A D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℝ :=
  cantorDoubleAlgEquiv n (Matrix.fromBlocks A 0 0 D)

@[simp]
theorem cantorDoubleBlock_zero (n : ℕ) :
    cantorDoubleBlock (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) 0 = 0 := by
  unfold cantorDoubleBlock
  rw [Matrix.fromBlocks_zero, map_zero]

@[simp]
theorem cantorDoubleBlock_one (n : ℕ) :
    cantorDoubleBlock (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) 1 = 1 := by
  unfold cantorDoubleBlock
  rw [Matrix.fromBlocks_one, map_one]

theorem cantorDoubleBlock_add {n : ℕ}
    (A₁ D₁ A₂ D₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) :
    cantorDoubleBlock (A₁ + A₂) (D₁ + D₂) =
      cantorDoubleBlock A₁ D₁ + cantorDoubleBlock A₂ D₂ := by
  unfold cantorDoubleBlock
  have hfb : Matrix.fromBlocks (A₁ + A₂) (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) 0 (D₁ + D₂) =
      Matrix.fromBlocks A₁ 0 0 D₁ + Matrix.fromBlocks A₂ 0 0 D₂ := by
    rw [Matrix.fromBlocks_add, add_zero]
  rw [hfb, map_add]

theorem cantorDoubleBlock_neg {n : ℕ}
    (A D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) :
    cantorDoubleBlock (-A) (-D) = -cantorDoubleBlock A D := by
  unfold cantorDoubleBlock
  have hfb : Matrix.fromBlocks (-A) (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) 0 (-D) =
      -(Matrix.fromBlocks A 0 0 D) := by
    rw [Matrix.fromBlocks_neg, neg_zero]
  rw [hfb, map_neg]

theorem cantorDoubleBlock_smul {n : ℕ} (c : ℝ)
    (A D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) :
    cantorDoubleBlock (c • A) (c • D) = c • cantorDoubleBlock A D := by
  unfold cantorDoubleBlock
  have hfb : Matrix.fromBlocks (c • A) (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) 0 (c • D) =
      c • Matrix.fromBlocks A 0 0 D := by
    rw [Matrix.fromBlocks_smul, smul_zero]
  rw [hfb, map_smul]

theorem cantorDoubleBlock_mul {n : ℕ}
    (A₁ D₁ A₂ D₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) :
    cantorDoubleBlock A₁ D₁ * cantorDoubleBlock A₂ D₂ =
      cantorDoubleBlock (A₁ * A₂) (D₁ * D₂) := by
  unfold cantorDoubleBlock
  rw [← map_mul]
  congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem cantorDoubleBlock_pow {n : ℕ}
    (A D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) (m : ℕ) :
    cantorDoubleBlock A D ^ m = cantorDoubleBlock (A ^ m) (D ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero, cantorDoubleBlock_one]
  | succ m ih =>
    rw [pow_succ (cantorDoubleBlock A D) m, ih, cantorDoubleBlock_mul, ← pow_succ A m, ← pow_succ D m]

theorem cantorDoubleBlock_injective_left (n : ℕ) :
    Function.Injective (fun A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ => cantorDoubleBlock A 0) := by
  intro A B h
  unfold cantorDoubleBlock at h
  have hfb : Matrix.fromBlocks A (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) 0 0 =
      Matrix.fromBlocks B 0 0 0 :=
    (cantorDoubleAlgEquiv n).injective h
  have h11 := congrArg Matrix.toBlocks₁₁ hfb
  simpa using h11

/-- Block-doubled chiral Hodge–Dirac–Drazin triple `(d', δ', Γ')` from a nilpotent
stage triple `(d, δ, Γ)` satisfying `D ^ 2 = 0`. -/
noncomputable def doubleChiralTriple {n : ℕ}
    (T : ChiralHodgeDrazinTriple (Fin (2 ^ n))) (hD2 : T.D ^ 2 = 0) :
    ChiralHodgeDrazinTriple (Fin (2 ^ (n + 1))) where
  d := cantorDoubleBlock T.d (-T.d)
  δ := cantorDoubleBlock T.δ (-T.δ)
  Γ := cantorDoubleBlock T.Γ (-T.Γ)
  d_sq := by
    rw [cantorDoubleBlock_mul, T.d_sq, neg_mul_neg, T.d_sq, cantorDoubleBlock_zero]
  δ_sq := by
    rw [cantorDoubleBlock_mul, T.δ_sq, neg_mul_neg, T.δ_sq, cantorDoubleBlock_zero]
  Γ_sq := by
    rw [cantorDoubleBlock_mul, T.Γ_sq, neg_mul_neg, T.Γ_sq, cantorDoubleBlock_one]
  Γ_d := by
    rw [cantorDoubleBlock_mul, cantorDoubleBlock_mul, ← cantorDoubleBlock_neg]
    congr 1
    · exact T.Γ_d
    · rw [neg_mul_neg, neg_mul_neg, T.Γ_d]
  Γ_δ := by
    rw [cantorDoubleBlock_mul, cantorDoubleBlock_mul, ← cantorDoubleBlock_neg]
    congr 1
    · exact T.Γ_δ
    · rw [neg_mul_neg, neg_mul_neg, T.Γ_δ]
  D_D :=
    { inverse := 0
      index := 2
      commute := by simp
      reflexive := by simp
      power := by
        rw [Matrix.mul_zero]
        symm
        change (cantorDoubleBlock T.d (-T.d) + cantorDoubleBlock T.δ (-T.δ)) ^ 2 = 0
        rw [← cantorDoubleBlock_add, ← neg_add]
        change cantorDoubleBlock T.D (-T.D) ^ 2 = 0
        rw [cantorDoubleBlock_pow, hD2, neg_sq, hD2, cantorDoubleBlock_zero] }

private def fin2PowOneEquiv : Fin 2 ≃ Fin (2 ^ 1) :=
  finCongr (pow_one 2).symm

private def fin2AlgEquiv : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ fin2PowOneEquiv

private def baseHoppingD : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ :=
  fin2AlgEquiv !![0, 0; 1, 0]

private def baseHoppingΓ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ :=
  fin2AlgEquiv !![1, 0; 0, -1]

private theorem baseHoppingD_sq : baseHoppingD * baseHoppingD = 0 := by
  unfold baseHoppingD
  rw [← map_mul]
  have hm : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; 1, 0] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hm, map_zero]

private theorem baseHoppingΓ_sq : baseHoppingΓ * baseHoppingΓ = 1 := by
  unfold baseHoppingΓ
  rw [← map_mul]
  have hm : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hm, map_one]

private theorem baseHoppingΓ_d : baseHoppingΓ * baseHoppingD = -(baseHoppingD * baseHoppingΓ) := by
  unfold baseHoppingΓ baseHoppingD
  rw [← map_mul fin2AlgEquiv, ← map_mul fin2AlgEquiv, ← map_neg fin2AlgEquiv]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem baseHoppingD_ne_zero : baseHoppingD ≠ 0 := by
  intro h
  have h10 := congr_fun (congr_fun ((fin2AlgEquiv).injective (by simpa [baseHoppingD] using h)) 1) 0
  norm_num at h10

private noncomputable def cantorChiralTripleAux :
    ∀ n : ℕ, { T : ChiralHodgeDrazinTriple (Fin (2 ^ n)) //
      T.D ^ 2 = 0 ∧ T.D_D.inverse = 0 ∧ (n = 0 ∨ T.k = 2) }
  | 0 =>
    ⟨{ d := 0
       δ := 0
       Γ := 1
       d_sq := by simp
       δ_sq := by simp
       Γ_sq := by simp
       Γ_d := by simp
       Γ_δ := by simp
       D_D :=
         { inverse := 0
           index := 1
           commute := by simp
           reflexive := by simp
           power := by simp } },
     by
       refine ⟨?_, rfl, Or.inl rfl⟩
       change (0 + 0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℝ) ^ 2 = 0
       simp⟩
  | 1 =>
    ⟨{ d := baseHoppingD
       δ := 0
       Γ := baseHoppingΓ
       d_sq := baseHoppingD_sq
       δ_sq := by simp
       Γ_sq := baseHoppingΓ_sq
       Γ_d := baseHoppingΓ_d
       Γ_δ := by simp
       D_D :=
         { inverse := 0
           index := 2
           commute := by simp
           reflexive := by simp
           power := by
             rw [Matrix.mul_zero]
             symm
             change (baseHoppingD + 0) ^ 2 = 0
             rw [add_zero, pow_two, baseHoppingD_sq] } },
     by
       refine ⟨?_, rfl, Or.inr rfl⟩
       change (baseHoppingD + 0) ^ 2 = 0
       rw [add_zero, pow_two, baseHoppingD_sq]⟩
  | n + 2 =>
    let prev := cantorChiralTripleAux (n + 1)
    ⟨doubleChiralTriple prev.1 prev.2.1,
     by
       refine ⟨?_, rfl, Or.inr rfl⟩
       change (cantorDoubleBlock prev.1.d (-prev.1.d) + cantorDoubleBlock prev.1.δ (-prev.1.δ)) ^ 2 = 0
       rw [← cantorDoubleBlock_add, ← neg_add]
       change cantorDoubleBlock prev.1.D (-prev.1.D) ^ 2 = 0
       rw [cantorDoubleBlock_pow, prev.2.1, neg_sq, prev.2.1, cantorDoubleBlock_zero]⟩

/-- Recursive doubled Cantor tree hopping triple `(d_n, δ_n, Γ_n)` on `Fin (2 ^ n)`. -/
noncomputable def cantorChiralTriple (n : ℕ) : ChiralHodgeDrazinTriple (Fin (2 ^ n)) :=
  (cantorChiralTripleAux n).1

theorem cantorChiralTriple_D_sq (n : ℕ) :
    (cantorChiralTriple n).D ^ 2 = 0 :=
  (cantorChiralTripleAux n).2.1

theorem cantorChiralTriple_inverse_zero (n : ℕ) :
    (cantorChiralTriple n).D_D.inverse = 0 :=
  (cantorChiralTripleAux n).2.2.1

theorem cantorChiralTriple_Q_eq_one (n : ℕ) :
    (cantorChiralTriple n).Q = 1 := by
  change 1 - (cantorChiralTriple n).D * (cantorChiralTriple n).D_D.inverse = 1
  rw [cantorChiralTriple_inverse_zero n, Matrix.mul_zero, sub_zero]

theorem cantorChiralTriple_N_eq_D (n : ℕ) :
    (cantorChiralTriple n).N = (cantorChiralTriple n).D := by
  change (cantorChiralTriple n).D * (cantorChiralTriple n).Q = (cantorChiralTriple n).D
  rw [cantorChiralTriple_Q_eq_one n, Matrix.mul_one]

/-- Exact nilpotency `(cantorChiralTriple n).N ^ 2 = 0` at every stage `n : ℕ`. -/
theorem cantorChiralTriple_N_sq (n : ℕ) :
    (cantorChiralTriple n).N ^ 2 = 0 := by
  rw [cantorChiralTriple_N_eq_D n, cantorChiralTriple_D_sq n]

theorem cantorChiralTriple_zero_k :
    (cantorChiralTriple 0).k = 1 :=
  rfl

theorem cantorChiralTriple_succ_k (n : ℕ) :
    (cantorChiralTriple (n + 1)).k = 2 := by
  rcases (cantorChiralTripleAux (n + 1)).2.2.2 with h0 | hk
  · omega
  · exact hk

theorem cantorChiralTriple_one_N_ne_zero :
    (cantorChiralTriple 1).N ≠ 0 := by
  rw [cantorChiralTriple_N_eq_D 1]
  change baseHoppingD + 0 ≠ 0
  rw [add_zero]
  exact baseHoppingD_ne_zero

/-- Non-degeneracy of the radical nilpotent `N_n ≠ 0` for all `n ≥ 1`, certifying
exact nilpotency index `2` and exact Drazin index `2`. -/
theorem cantorChiralTriple_succ_N_ne_zero (n : ℕ) :
    (cantorChiralTriple (n + 1)).N ≠ 0 := by
  induction n with
  | zero => exact cantorChiralTriple_one_N_ne_zero
  | succ n ih =>
    rw [cantorChiralTriple_N_eq_D (n + 2)]
    intro hzero
    have hD_eq : (cantorChiralTriple (n + 2)).D =
        cantorDoubleBlock (cantorChiralTriple (n + 1)).D (-(cantorChiralTriple (n + 1)).D) := by
      change cantorDoubleBlock (cantorChiralTriple (n + 1)).d (-(cantorChiralTriple (n + 1)).d) +
        cantorDoubleBlock (cantorChiralTriple (n + 1)).δ (-(cantorChiralTriple (n + 1)).δ) = _
      rw [← cantorDoubleBlock_add, ← neg_add]
    rw [hD_eq] at hzero
    unfold cantorDoubleBlock at hzero
    have hfb : Matrix.fromBlocks (cantorChiralTriple (n + 1)).D 0 0
        (-(cantorChiralTriple (n + 1)).D) = 0 := by
      apply (cantorDoubleAlgEquiv (n + 1)).injective
      rw [hzero, map_zero]
    have h11 := congrArg Matrix.toBlocks₁₁ hfb
    simp only [Matrix.toBlocks_fromBlocks₁₁] at h11
    apply ih
    rw [cantorChiralTriple_N_eq_D (n + 1)]
    ext i j
    exact congr_fun (congr_fun h11 i) j

theorem cantorChiralTriple_succ_drazin_exact (n : ℕ) :
    (cantorChiralTriple (n + 1)).k = 2 ∧
      (cantorChiralTriple (n + 1)).N ≠ 0 ∧
      (cantorChiralTriple (n + 1)).N ^ 2 = 0 :=
  ⟨cantorChiralTriple_succ_k n, cantorChiralTriple_succ_N_ne_zero n,
    cantorChiralTriple_N_sq (n + 1)⟩

end DoubledCantorTriple

section CantorHoppingTower

open Matrix

/-- Injective linear embedding of stage `n` matrices into the upper-left block of
stage `n + 1` matrices along `Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1))`. -/
def cantorMatrixEmbed (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ →ₗ[ℝ]
      Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℝ where
  toFun M := cantorDoubleBlock M 0
  map_add' A B := by
    simpa only [add_zero] using cantorDoubleBlock_add A 0 B 0
  map_smul' c A := by
    simpa only [smul_zero, RingHom.id_apply] using cantorDoubleBlock_smul c A 0

theorem cantorMatrixEmbed_injective (n : ℕ) :
    Function.Injective (cantorMatrixEmbed n) :=
  cantorDoubleBlock_injective_left n

theorem cantorMatrixEmbed_mul (n : ℕ)
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) :
    cantorMatrixEmbed n (A * B) = cantorMatrixEmbed n A * cantorMatrixEmbed n B := by
  change cantorDoubleBlock (A * B) 0 = cantorDoubleBlock A 0 * cantorDoubleBlock B 0
  rw [cantorDoubleBlock_mul, Matrix.mul_zero]

/-- Compatibility of the upper-left stage embedding with the Krylov right-multiplication
action `X ↦ X * N` at stages `n + 1 → n + 2`. -/
theorem cantorMatrixEmbed_mul_N (n : ℕ)
    (M : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℝ) :
    cantorMatrixEmbed (n + 1) M * (cantorChiralTriple (n + 2)).N =
      cantorMatrixEmbed (n + 1) (M * (cantorChiralTriple (n + 1)).N) := by
  rw [cantorChiralTriple_N_eq_D (n + 2), cantorChiralTriple_N_eq_D (n + 1)]
  have hD_eq : (cantorChiralTriple (n + 2)).D =
      cantorDoubleBlock (cantorChiralTriple (n + 1)).D (-(cantorChiralTriple (n + 1)).D) := by
    change cantorDoubleBlock (cantorChiralTriple (n + 1)).d (-(cantorChiralTriple (n + 1)).d) +
      cantorDoubleBlock (cantorChiralTriple (n + 1)).δ (-(cantorChiralTriple (n + 1)).δ) = _
    rw [← cantorDoubleBlock_add, ← neg_add]
  rw [hD_eq]
  change cantorDoubleBlock M 0 *
      cantorDoubleBlock (cantorChiralTriple (n + 1)).D (-(cantorChiralTriple (n + 1)).D) =
    cantorDoubleBlock (M * (cantorChiralTriple (n + 1)).D) 0
  rw [cantorDoubleBlock_mul, Matrix.zero_mul]

/-- The sequential directed tower of doubled Cantor lattice matrix spaces
`M_{2^0}(ℝ) ↪ M_{2^1}(ℝ) ↪ M_{2^2}(ℝ) ↪ ...`. -/
def cantorHoppingTower : CantorJetTower ℝ where
  stage n := ModuleCat.of ℝ (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ)
  iota n := ModuleCat.ofHom (cantorMatrixEmbed n)

/-- Every transition morphism in `cantorHoppingTower.toFunctor` is injective. -/
theorem cantorHoppingTower_map_injective {n m : ℕ} (h : n ≤ m) :
    Function.Injective (cantorHoppingTower.toFunctor.map (homOfLE h)) := by
  induction h using Nat.leRec with
  | refl =>
    have hid : homOfLE (le_refl n) = 𝟙 n := rfl
    rw [hid, CategoryTheory.Functor.map_id]
    intro x y hxy
    change x = y at hxy
    exact hxy
  | @le_succ_of_le m h ih =>
    have hcomp : homOfLE (Nat.le_trans h (Nat.le_add_right m 1)) =
        homOfLE h ≫ homOfLE (Nat.le_add_right m 1) := rfl
    rw [hcomp, CategoryTheory.Functor.map_comp]
    intro x y hxy
    simp only [CantorJetTower.toFunctor_map_succ, cantorHoppingTower] at hxy
    exact ih (cantorMatrixEmbed_injective m hxy)

noncomputable section

/-- The canonical infinite-depth Cantor hopping observable limit module. -/
def cantorHoppingColimit : ModuleCat ℝ :=
  cantorUniqueInfinity cantorHoppingTower

/-- Universal isomorphism identifying `cantorHoppingColimit` up to unique isomorphism
with any colimit cocone over `cantorHoppingTower`. -/
def cantorHoppingColimit_universal
    {c : Cocone cantorHoppingTower.toFunctor} (hc : IsColimit c) :
    cantorHoppingColimit ≅ c.pt :=
  cantorUniqueInfinity_universal cantorHoppingTower hc

end

end CantorHoppingTower

section NoncommWitness

/-- Closed `2 × 2` (`Fin (2 ^ 1)`) real matrix non-commutativity witness (T16):
`Γ₁ * d₁ ≠ d₁ * Γ₁`. -/
theorem cantor_2x2_noncomm_witness :
    (cantorChiralTriple 1).Γ * (cantorChiralTriple 1).d ≠
      (cantorChiralTriple 1).d * (cantorChiralTriple 1).Γ := by
  intro h
  have h' : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; 1, 0] =
      !![0, 0; 1, 0] * !![1, 0; 0, -1] := by
    apply fin2AlgEquiv.injective
    rw [map_mul, map_mul]
    exact h
  have h10 := congr_fun (congr_fun h' 1) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h10

theorem cantor_fin2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, -1], !![0, 0; 1, 0], ?_⟩
  intro h
  have h10 := congr_fun (congr_fun h 1) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h10

theorem exists_cantor_noncomm_witness :
    ∃ A B : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℝ, A * B ≠ B * A :=
  ⟨(cantorChiralTriple 1).Γ, (cantorChiralTriple 1).d, cantor_2x2_noncomm_witness⟩

end NoncommWitness

end InfoGeometry.Canonical
