/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Block
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Active-Wedge Clifford Factorization, `Cl(5,5)` Parity Split, & Krein Bath Embedding

Formalizes the algebraic spine connecting Peirce active-wedge selection, CAR real-quadrature
Clifford factorization `Cl(N, N) ≅ Cl(|S|, |S|) ⊗̂ Cl(N - |S|, N - |S|)`, the 32-dimensional
`Cl(5, 5)` (`16₊ ⊕ 16₋`) active-wedge Fock space, and Krein split-orthogonal group embedding
`O(p, p) × O(q, q) ↪ O(p + q, p + q)`:

1. **CAR `→` Split Clifford `Cl(N, N)` Quadratures (`CARSystem N A`):**
   Real mode quadratures `x i = c i + cd i` (`x_i² = +1`) and `y i = c i - cd i` (`y_i² = -1`)
   satisfy exact split Clifford relations, and the mode-parity operators `modeParity i = y i * x i`
   mutually commute and square to `1`.
2. **Active-Wedge Super-Factorization & `Cl(5, 5)` Split (`16 + 16 = 32`):**
   For any active subset `S : Finset (Fin N)`, `wedgeParity S = ∏_{i ∈ S} (y i * x i)` squares
   to `1`, anticommutes with every active generator `i ∈ S`, commutes with every bath generator
   `i ∉ S`, and defines orthogonal `±` even/odd Fock projectors (`wedgeEvenProj S`, `wedgeOddProj S`).
   Every even-degree active monomial commutes with every bath generator. At `N = 5`, the
   subset Fock space splits cleanly as `16 + 16 = 32`.
3. **Krein Split-Orthogonal Active-Wedge Embedding:**
   Block-diagonal split-orthogonal operators `embedWedgeBath U V` preserve the combined Krein
   form `etaSum p q` and commute with the Krein self-adjoint active wedge projector
   `activeWedgeProj p q`.
-/

set_option autoImplicit false

namespace InfoGeometry.Clifford.ActiveWedgeCliffordFactorization

section CARSplitClifford

/-- Canonical anticommutation relations (CAR) and Pauli exclusion (`c_i² = (c_i†)² = 0`)
for `N` fermionic modes inside an associative ring `A`. -/
structure CARSystem (N : ℕ) (A : Type*) [Ring A] where
  c : Fin N → A
  cd : Fin N → A
  c_sq : ∀ i, c i * c i = 0
  cd_sq : ∀ i, cd i * cd i = 0
  cc_anticomm : ∀ i j, c i * c j + c j * c i = 0
  cdcd_anticomm : ∀ i j, cd i * cd j + cd j * cd i = 0
  c_cd_anticomm : ∀ i j, c i * cd j + cd j * c i = if i = j then 1 else 0

namespace CARSystem

variable {N : ℕ} {A : Type*} [Ring A] (C : CARSystem N A)

/-- Positive-signature real Majorana quadrature `x_i = c_i + c_i†`. -/
def x (i : Fin N) : A := C.c i + C.cd i

/-- Negative-signature real Majorana quadrature `y_i = c_i - c_i†`. -/
def y (i : Fin N) : A := C.c i - C.cd i

/-- Mode-parity operator `p_i = y_i * x_i` (`p_i² = +1`). -/
def modeParity (i : Fin N) : A := C.y i * C.x i

@[simp] theorem x_sq (i : Fin N) : C.x i * C.x i = 1 := by
  dsimp only [x]
  have h1 := C.c_sq i
  have h2 := C.cd_sq i
  have h3 := C.c_cd_anticomm i i
  simp only [↓reduceIte] at h3
  calc
    (C.c i + C.cd i) * (C.c i + C.cd i)
        = (C.c i * C.c i) + (C.cd i * C.cd i) + (C.c i * C.cd i + C.cd i * C.c i) := by
            noncomm_ring
    _ = 0 + 0 + 1 := by rw [h1, h2, h3]
    _ = 1 := by simp only [zero_add]

@[simp] theorem y_sq (i : Fin N) : C.y i * C.y i = -1 := by
  dsimp only [y]
  have h1 := C.c_sq i
  have h2 := C.cd_sq i
  have h3 := C.c_cd_anticomm i i
  simp only [↓reduceIte] at h3
  calc
    (C.c i - C.cd i) * (C.c i - C.cd i)
        = (C.c i * C.c i) + (C.cd i * C.cd i) - (C.c i * C.cd i + C.cd i * C.c i) := by
            noncomm_ring
    _ = 0 + 0 - 1 := by rw [h1, h2, h3]
    _ = -1 := by noncomm_ring

theorem x_anticomm {i j : Fin N} (hij : i ≠ j) :
    C.x i * C.x j + C.x j * C.x i = 0 := by
  dsimp only [x]
  have hcc := C.cc_anticomm i j
  have hdd := C.cdcd_anticomm i j
  have hcd := C.c_cd_anticomm i j
  have hdc := C.c_cd_anticomm j i
  simp only [hij, hij.symm, ↓reduceIte] at hcd hdc
  calc
    (C.c i + C.cd i) * (C.c j + C.cd j) + (C.c j + C.cd j) * (C.c i + C.cd i)
        = (C.c i * C.c j + C.c j * C.c i) + (C.cd i * C.cd j + C.cd j * C.cd i) +
            (C.c i * C.cd j + C.cd j * C.c i) + (C.c j * C.cd i + C.cd i * C.c j) := by
            noncomm_ring
    _ = 0 := by rw [hcc, hdd, hcd, hdc]; simp only [add_zero]

theorem y_anticomm {i j : Fin N} (hij : i ≠ j) :
    C.y i * C.y j + C.y j * C.y i = 0 := by
  dsimp only [y]
  have hcc := C.cc_anticomm i j
  have hdd := C.cdcd_anticomm i j
  have hcd := C.c_cd_anticomm i j
  have hdc := C.c_cd_anticomm j i
  simp only [hij, hij.symm, ↓reduceIte] at hcd hdc
  calc
    (C.c i - C.cd i) * (C.c j - C.cd j) + (C.c j - C.cd j) * (C.c i - C.cd i)
        = (C.c i * C.c j + C.c j * C.c i) + (C.cd i * C.cd j + C.cd j * C.cd i) -
            (C.c i * C.cd j + C.cd j * C.c i) - (C.c j * C.cd i + C.cd i * C.c j) := by
            noncomm_ring
    _ = 0 := by rw [hcc, hdd, hcd, hdc]; noncomm_ring

theorem xy_anticomm (i j : Fin N) :
    C.x i * C.y j + C.y j * C.x i = 0 := by
  dsimp only [x, y]
  by_cases hij : i = j
  · subst hij
    have hcc := C.c_sq i
    have hdd := C.cd_sq i
    calc
      (C.c i + C.cd i) * (C.c i - C.cd i) + (C.c i - C.cd i) * (C.c i + C.cd i)
          = (C.c i * C.c i) + (C.c i * C.c i) - (C.cd i * C.cd i) - (C.cd i * C.cd i) := by
              noncomm_ring
      _ = 0 := by rw [hcc, hdd]; noncomm_ring
  · have hcc := C.cc_anticomm i j
    have hdd := C.cdcd_anticomm i j
    have hcd := C.c_cd_anticomm i j
    have hdc := C.c_cd_anticomm j i
    simp only [hij, Ne.symm hij, ↓reduceIte] at hcd hdc
    calc
      (C.c i + C.cd i) * (C.c j - C.cd j) + (C.c j - C.cd j) * (C.c i + C.cd i)
          = (C.c i * C.c j + C.c j * C.c i) - (C.cd i * C.cd j + C.cd j * C.cd i) -
              (C.c i * C.cd j + C.cd j * C.c i) + (C.c j * C.cd i + C.cd i * C.c j) := by
              noncomm_ring
      _ = 0 := by rw [hcc, hdd, hcd, hdc]; noncomm_ring

theorem x_mul_y_eq_neg (i j : Fin N) : C.x i * C.y j = -(C.y j * C.x i) :=
  eq_neg_of_add_eq_zero_left (C.xy_anticomm i j)

theorem y_mul_x_eq_neg (i j : Fin N) : C.y j * C.x i = -(C.x i * C.y j) :=
  eq_neg_of_add_eq_zero_right (C.xy_anticomm i j)

theorem x_mul_x_eq_neg {i j : Fin N} (hij : i ≠ j) : C.x i * C.x j = -(C.x j * C.x i) :=
  eq_neg_of_add_eq_zero_left (C.x_anticomm hij)

theorem y_mul_y_eq_neg {i j : Fin N} (hij : i ≠ j) : C.y i * C.y j = -(C.y j * C.y i) :=
  eq_neg_of_add_eq_zero_left (C.y_anticomm hij)

/-- Any even-degree monomial `g₁ * g₂` commutes with `b` whenever both `g₁` and `g₂` anticommute
with `b`. -/
theorem even_monomial_comm {g₁ g₂ b : A}
    (h1 : g₁ * b = -(b * g₁)) (h2 : g₂ * b = -(b * g₂)) :
    (g₁ * g₂) * b = b * (g₁ * g₂) := by
  calc
    (g₁ * g₂) * b = g₁ * (g₂ * b) := by noncomm_ring
    _ = g₁ * (-(b * g₂)) := by rw [h2]
    _ = -(g₁ * b) * g₂ := by noncomm_ring
    _ = -(-(b * g₁)) * g₂ := by rw [h1]
    _ = b * (g₁ * g₂) := by noncomm_ring

@[simp] theorem modeParity_sq (i : Fin N) : C.modeParity i * C.modeParity i = 1 := by
  dsimp only [modeParity]
  calc
    (C.y i * C.x i) * (C.y i * C.x i)
        = C.y i * (C.x i * C.y i) * C.x i := by noncomm_ring
    _ = C.y i * (-(C.y i * C.x i)) * C.x i := by rw [C.x_mul_y_eq_neg i i]
    _ = -((C.y i * C.y i) * (C.x i * C.x i)) := by noncomm_ring
    _ = -((-1) * 1) := by rw [C.y_sq, C.x_sq]
    _ = 1 := by noncomm_ring

theorem modeParity_anticomm_x (i : Fin N) :
    C.modeParity i * C.x i = -(C.x i * C.modeParity i) := by
  dsimp only [modeParity]
  calc
    (C.y i * C.x i) * C.x i = C.y i * (C.x i * C.x i) := by noncomm_ring
    _ = C.y i := by rw [C.x_sq, mul_one]
    _ = -(C.x i * C.x i * -(C.y i)) := by rw [C.x_sq]; noncomm_ring
    _ = -(C.x i * (-(C.x i * C.y i))) := by noncomm_ring
    _ = -(C.x i * (C.y i * C.x i)) := by rw [C.x_mul_y_eq_neg i i]; noncomm_ring

theorem modeParity_anticomm_y (i : Fin N) :
    C.modeParity i * C.y i = -(C.y i * C.modeParity i) := by
  dsimp only [modeParity]
  calc
    (C.y i * C.x i) * C.y i = C.y i * (C.x i * C.y i) := by noncomm_ring
    _ = C.y i * (-(C.y i * C.x i)) := by rw [C.x_mul_y_eq_neg i i]
    _ = -(C.y i * C.y i * C.x i) := by noncomm_ring
    _ = -(C.y i * (C.y i * C.x i)) := by noncomm_ring

theorem modeParity_comm_other {i j : Fin N} (hij : i ≠ j) :
    C.modeParity i * C.x j = C.x j * C.modeParity i ∧
    C.modeParity i * C.y j = C.y j * C.modeParity i := by
  dsimp only [modeParity]
  exact ⟨even_monomial_comm (C.y_mul_x_eq_neg j i) (C.x_mul_x_eq_neg hij),
         even_monomial_comm (C.y_mul_y_eq_neg hij) (C.x_mul_y_eq_neg i j)⟩

theorem modeParity_comm (i j : Fin N) :
    Commute (C.modeParity i) (C.modeParity j) := by
  change C.modeParity i * C.modeParity j = C.modeParity j * C.modeParity i
  by_cases hij : i = j
  · subst hij; rfl
  · obtain ⟨hx, hy⟩ := C.modeParity_comm_other hij
    dsimp only [modeParity]
    calc
      C.modeParity i * (C.y j * C.x j) = (C.modeParity i * C.y j) * C.x j := by noncomm_ring
      _ = (C.y j * C.modeParity i) * C.x j := by rw [hy]
      _ = C.y j * (C.modeParity i * C.x j) := by noncomm_ring
      _ = C.y j * (C.x j * C.modeParity i) := by rw [hx]
      _ = (C.y j * C.x j) * C.modeParity i := by noncomm_ring

/-- Active-wedge parity operator `P_S = ∏_{i ∈ S} (y_i x_i)` grading `Cl(N, N)` into
`Cl(|S|, |S|) ⊗̂ Cl(N - |S|, N - |S|)`. -/
def wedgeParity (S : Finset (Fin N)) : A :=
  S.noncommProd C.modeParity (fun _ _ _ _ _ => C.modeParity_comm _ _)

private lemma wedgeParity_empty : C.wedgeParity ∅ = 1 :=
  Finset.noncommProd_empty C.modeParity _

private lemma wedgeParity_insert {a : Fin N} {s : Finset (Fin N)} (ha : a ∉ s) :
    C.wedgeParity (insert a s) = C.modeParity a * C.wedgeParity s :=
  Finset.noncommProd_insert_of_notMem s a C.modeParity _ ha

private lemma noncommProd_comm_of_forall {S : Finset (Fin N)} {u : A}
    (hu : ∀ j ∈ S, C.modeParity j * u = u * C.modeParity j) :
    C.wedgeParity S * u = u * C.wedgeParity S := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [C.wedgeParity_empty, one_mul, mul_one]
  | insert a s ha ih =>
      rw [C.wedgeParity_insert ha]
      have ha_u := hu a (Finset.mem_insert_self a s)
      have hs_u : ∀ j ∈ s, C.modeParity j * u = u * C.modeParity j :=
        fun j hj => hu j (Finset.mem_insert_of_mem hj)
      have ih' := ih hs_u
      calc
        (C.modeParity a * C.wedgeParity s) * u
            = C.modeParity a * (C.wedgeParity s * u) := by noncomm_ring
        _ = C.modeParity a * (u * C.wedgeParity s) := by rw [ih']
        _ = (C.modeParity a * u) * C.wedgeParity s := by noncomm_ring
        _ = (u * C.modeParity a) * C.wedgeParity s := by rw [ha_u]
        _ = u * (C.modeParity a * C.wedgeParity s) := by noncomm_ring

/-- `wedgeParity S` is an involution (`P_S² = 1`) for every active wedge `S`. -/
@[simp] theorem wedgeParity_sq (S : Finset (Fin N)) :
    C.wedgeParity S * C.wedgeParity S = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [C.wedgeParity_empty, one_mul]
  | insert a s ha ih =>
      rw [C.wedgeParity_insert ha]
      have hcomm : C.wedgeParity s * C.modeParity a = C.modeParity a * C.wedgeParity s :=
        C.noncommProd_comm_of_forall (fun j _ => (C.modeParity_comm j a).eq)
      calc
        (C.modeParity a * C.wedgeParity s) * (C.modeParity a * C.wedgeParity s)
            = C.modeParity a * (C.wedgeParity s * C.modeParity a) * C.wedgeParity s := by
                noncomm_ring
        _ = C.modeParity a * (C.modeParity a * C.wedgeParity s) * C.wedgeParity s := by
              rw [hcomm]
        _ = (C.modeParity a * C.modeParity a) * (C.wedgeParity s * C.wedgeParity s) := by
              noncomm_ring
        _ = 1 * 1 := by rw [C.modeParity_sq a, ih]
        _ = 1 := by noncomm_ring

/-- **Bath Commutation**: `wedgeParity S` commutes with every bath mode generator `i ∉ S`. -/
theorem wedgeParity_comm_bath {S : Finset (Fin N)} {i : Fin N} (hi : i ∉ S) :
    C.wedgeParity S * C.x i = C.x i * C.wedgeParity S ∧
    C.wedgeParity S * C.y i = C.y i * C.wedgeParity S := by
  constructor
  · apply C.noncommProd_comm_of_forall
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact (C.modeParity_comm_other hji).1
  · apply C.noncommProd_comm_of_forall
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact (C.modeParity_comm_other hji).2

/-- **Active Anticommutation**: `wedgeParity S` anticommutes with every active mode generator `i ∈ S`. -/
theorem wedgeParity_anticomm_active {S : Finset (Fin N)} {i : Fin N} (hi : i ∈ S) :
    C.wedgeParity S * C.x i = -(C.x i * C.wedgeParity S) ∧
    C.wedgeParity S * C.y i = -(C.y i * C.wedgeParity S) := by
  classical
  have hsplit : C.wedgeParity S = C.modeParity i * C.wedgeParity (S.erase i) := by
    dsimp only [wedgeParity]
    conv_lhs => rw [← Finset.insert_erase hi]
    exact Finset.noncommProd_insert_of_notMem (S.erase i) i C.modeParity _ (Finset.notMem_erase i S)
  obtain ⟨hbx, hby⟩ := C.wedgeParity_comm_bath (Finset.notMem_erase i S)
  constructor
  · rw [hsplit]
    calc
      (C.modeParity i * C.wedgeParity (S.erase i)) * C.x i
          = C.modeParity i * (C.wedgeParity (S.erase i) * C.x i) := by noncomm_ring
      _ = C.modeParity i * (C.x i * C.wedgeParity (S.erase i)) := by rw [hbx]
      _ = (C.modeParity i * C.x i) * C.wedgeParity (S.erase i) := by noncomm_ring
      _ = (-(C.x i * C.modeParity i)) * C.wedgeParity (S.erase i) := by
            rw [C.modeParity_anticomm_x i]
      _ = -(C.x i * (C.modeParity i * C.wedgeParity (S.erase i))) := by noncomm_ring
  · rw [hsplit]
    calc
      (C.modeParity i * C.wedgeParity (S.erase i)) * C.y i
          = C.modeParity i * (C.wedgeParity (S.erase i) * C.y i) := by noncomm_ring
      _ = C.modeParity i * (C.y i * C.wedgeParity (S.erase i)) := by rw [hby]
      _ = (C.modeParity i * C.y i) * C.wedgeParity (S.erase i) := by noncomm_ring
      _ = (-(C.y i * C.modeParity i)) * C.wedgeParity (S.erase i) := by
            rw [C.modeParity_anticomm_y i]
      _ = -(C.y i * (C.modeParity i * C.wedgeParity (S.erase i))) := by noncomm_ring

/-- Active and bath Clifford sectors mutually anticommute (`Cl(|S|,|S|) ⊗̂ Cl(N-|S|,N-|S|)`). -/
theorem active_bath_anticomm {S : Finset (Fin N)} {i j : Fin N} (hi : i ∈ S) (hj : j ∉ S) :
    C.x i * C.x j + C.x j * C.x i = 0 ∧
    C.x i * C.y j + C.y j * C.x i = 0 ∧
    C.y i * C.x j + C.x j * C.y i = 0 ∧
    C.y i * C.y j + C.y j * C.y i = 0 := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  exact ⟨C.x_anticomm hij, C.xy_anticomm i j,
         by rw [add_comm]; exact C.xy_anticomm j i, C.y_anticomm hij⟩

/-- Any even active-wedge operator `g₁ * g₂` (`i₁, i₂ ∈ S`) commutes with all bath modes `j ∉ S`. -/
theorem even_active_comm_bath {S : Finset (Fin N)} {i₁ i₂ j : Fin N}
    (h1 : i₁ ∈ S) (h2 : i₂ ∈ S) (hj : j ∉ S) :
    (C.x i₁ * C.x i₂) * C.x j = C.x j * (C.x i₁ * C.x i₂) ∧
    (C.y i₁ * C.x i₂) * C.x j = C.x j * (C.y i₁ * C.x i₂) ∧
    (C.x i₁ * C.y i₂) * C.y j = C.y j * (C.x i₁ * C.y i₂) ∧
    (C.y i₁ * C.y i₂) * C.y j = C.y j * (C.y i₁ * C.y i₂) := by
  have h1j : i₁ ≠ j := fun h => hj (h ▸ h1)
  have h2j : i₂ ≠ j := fun h => hj (h ▸ h2)
  exact ⟨even_monomial_comm (C.x_mul_x_eq_neg h1j) (C.x_mul_x_eq_neg h2j),
         even_monomial_comm (C.y_mul_x_eq_neg j i₁) (C.x_mul_x_eq_neg h2j),
         even_monomial_comm (C.x_mul_y_eq_neg i₁ j) (C.y_mul_y_eq_neg h2j),
         even_monomial_comm (C.y_mul_y_eq_neg h1j) (C.y_mul_y_eq_neg h2j)⟩

section RealParityProjectors

variable [Algebra ℝ A]

/-- Even-parity (`+1`, spinor `16₊` at `k = 5`) active-wedge projector. -/
noncomputable def wedgeEvenProj (S : Finset (Fin N)) : A :=
  (1 / 2 : ℝ) • (1 + C.wedgeParity S)

/-- Odd-parity (`-1`, spinor `16₋` at `k = 5`) active-wedge projector. -/
noncomputable def wedgeOddProj (S : Finset (Fin N)) : A :=
  (1 / 2 : ℝ) • (1 - C.wedgeParity S)

theorem wedgeEven_add_odd (S : Finset (Fin N)) :
    C.wedgeEvenProj S + C.wedgeOddProj S = 1 := by
  dsimp only [wedgeEvenProj, wedgeOddProj]
  rw [← smul_add]
  have hadd : (1 + C.wedgeParity S) + (1 - C.wedgeParity S) = (2 : ℝ) • (1 : A) := by
    rw [two_smul]
    noncomm_ring
  rw [hadd, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

@[simp] theorem wedgeEvenProj_idem (S : Finset (Fin N)) :
    C.wedgeEvenProj S * C.wedgeEvenProj S = C.wedgeEvenProj S := by
  dsimp only [wedgeEvenProj]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have hsq : (1 + C.wedgeParity S) * (1 + C.wedgeParity S) =
      (2 : ℝ) • (1 + C.wedgeParity S) := by
    calc
      (1 + C.wedgeParity S) * (1 + C.wedgeParity S)
          = 1 + C.wedgeParity S + C.wedgeParity S + C.wedgeParity S * C.wedgeParity S := by
              noncomm_ring
      _ = 1 + C.wedgeParity S + C.wedgeParity S + 1 := by rw [C.wedgeParity_sq]
      _ = (1 + C.wedgeParity S) + (1 + C.wedgeParity S) := by abel
      _ = (2 : ℝ) • (1 + C.wedgeParity S) := (two_smul ℝ _).symm
  rw [hsq, smul_smul]
  congr 1
  norm_num

@[simp] theorem wedgeOddProj_idem (S : Finset (Fin N)) :
    C.wedgeOddProj S * C.wedgeOddProj S = C.wedgeOddProj S := by
  dsimp only [wedgeOddProj]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have hsq : (1 - C.wedgeParity S) * (1 - C.wedgeParity S) =
      (2 : ℝ) • (1 - C.wedgeParity S) := by
    calc
      (1 - C.wedgeParity S) * (1 - C.wedgeParity S)
          = 1 - C.wedgeParity S - C.wedgeParity S + C.wedgeParity S * C.wedgeParity S := by
              noncomm_ring
      _ = 1 - C.wedgeParity S - C.wedgeParity S + 1 := by rw [C.wedgeParity_sq]
      _ = (1 - C.wedgeParity S) + (1 - C.wedgeParity S) := by abel
      _ = (2 : ℝ) • (1 - C.wedgeParity S) := (two_smul ℝ _).symm
  rw [hsq, smul_smul]
  congr 1
  norm_num

@[simp] theorem wedgeEven_mul_odd (S : Finset (Fin N)) :
    C.wedgeEvenProj S * C.wedgeOddProj S = 0 := by
  dsimp only [wedgeEvenProj, wedgeOddProj]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
  have hmul : (1 + C.wedgeParity S) * (1 - C.wedgeParity S) = 0 := by
    calc
      (1 + C.wedgeParity S) * (1 - C.wedgeParity S)
          = 1 - C.wedgeParity S * C.wedgeParity S := by noncomm_ring
      _ = 1 - 1 := by rw [C.wedgeParity_sq]
      _ = 0 := sub_self 1
  rw [hmul, smul_zero]

end RealParityProjectors

end CARSystem

end CARSplitClifford

section Cl55FockCounting

/-- Exact dimension `32` of the 5-mode Fock space `Λ•(ℝ⁵)`. -/
theorem fock5_total_card :
    (Finset.univ : Finset (Finset (Fin 5))).card = 32 := by
  decide

/-- Exact `16`-dimensional even-parity Weyl spinor sector `Λ^{even}(ℝ⁵) ≅ 16₊`. -/
theorem fock5_even_card :
    ((Finset.univ : Finset (Finset (Fin 5))).filter (fun s => s.card % 2 = 0)).card = 16 := by
  decide

/-- Exact `16`-dimensional odd-parity Weyl spinor sector `Λ^{odd}(ℝ⁵) ≅ 16₋`. -/
theorem fock5_odd_card :
    ((Finset.univ : Finset (Finset (Fin 5))).filter (fun s => s.card % 2 = 1)).card = 16 := by
  decide

end Cl55FockCounting

section KreinSplitOrthogonalEmbedding

open Matrix

/-- Split-signature `(p, p)` Krein metric `diag(+I_p, -I_p)` on `ℝ^{p, p}`. -/
def etaSplit (p : Type*) [DecidableEq p] : Matrix (p ⊕ p) (p ⊕ p) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Predicate asserting `M ∈ O(p, p)` (`Mᵀ η_{p,p} M = η_{p,p}`). -/
def IsSplitOrthogonal {p : Type*} [Fintype p] [DecidableEq p]
    (M : Matrix (p ⊕ p) (p ⊕ p) ℝ) : Prop :=
  Mᵀ * etaSplit p * M = etaSplit p

/-- Direct-sum Krein metric `η_{p,p} ⊕ η_{q,q}` on `ℝ^{p+q, p+q}`. -/
def etaSum (p q : Type*) [DecidableEq p] [DecidableEq q] :
    Matrix ((p ⊕ p) ⊕ (q ⊕ q)) ((p ⊕ p) ⊕ (q ⊕ q)) ℝ :=
  Matrix.fromBlocks (etaSplit p) 0 0 (etaSplit q)

/-- Active-wedge Peirce projector `P_{act} = diag(I_{p⊕p}, 0)` carving `ℝ^{p,p}` out of
`ℝ^{p+q, p+q}`. -/
def activeWedgeProj (p q : Type*) [DecidableEq p] [DecidableEq q] :
    Matrix ((p ⊕ p) ⊕ (q ⊕ q)) ((p ⊕ p) ⊕ (q ⊕ q)) ℝ :=
  Matrix.fromBlocks (1 : Matrix (p ⊕ p) (p ⊕ p) ℝ) 0 0 0

/-- Block embedding `O(p, p) × O(q, q) ↪ O(p + q, p + q)`. -/
def embedWedgeBath {p q : Type*} (U : Matrix (p ⊕ p) (p ⊕ p) ℝ)
    (V : Matrix (q ⊕ q) (q ⊕ q) ℝ) :
    Matrix ((p ⊕ p) ⊕ (q ⊕ q)) ((p ⊕ p) ⊕ (q ⊕ q)) ℝ :=
  Matrix.fromBlocks U 0 0 V

@[simp] theorem etaSplit_transpose (p : Type*) [DecidableEq p] :
    (etaSplit p)ᵀ = etaSplit p := by
  dsimp only [etaSplit]
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_one]

@[simp] theorem activeWedgeProj_idem (p q : Type*) [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] :
    activeWedgeProj p q * activeWedgeProj p q = activeWedgeProj p q := by
  dsimp only [activeWedgeProj]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]

/-- `activeWedgeProj` is Krein-self-adjoint: `η * P_{act} = P_{act}ᵀ * η`. -/
theorem activeWedgeProj_kreinSelfAdjoint (p q : Type*) [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] :
    etaSum p q * activeWedgeProj p q = (activeWedgeProj p q)ᵀ * etaSum p q := by
  dsimp only [etaSum, activeWedgeProj]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem embedWedgeBath_mul {p q : Type*} [Fintype p] [Fintype q]
    (U₁ U₂ : Matrix (p ⊕ p) (p ⊕ p) ℝ) (V₁ V₂ : Matrix (q ⊕ q) (q ⊕ q) ℝ) :
    embedWedgeBath (U₁ * U₂) (V₁ * V₂) =
      embedWedgeBath U₁ V₁ * embedWedgeBath U₂ V₂ := by
  dsimp only [embedWedgeBath]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- **Split-Orthogonal Wedge Embedding `O(p, p) × O(q, q) ↪ O(p + q, p + q)`**. -/
theorem embedWedgeBath_isSplitOrthogonal {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    {U : Matrix (p ⊕ p) (p ⊕ p) ℝ} {V : Matrix (q ⊕ q) (q ⊕ q) ℝ}
    (hU : IsSplitOrthogonal U) (hV : IsSplitOrthogonal V) :
    (embedWedgeBath U V)ᵀ * etaSum p q * embedWedgeBath U V = etaSum p q := by
  dsimp only [IsSplitOrthogonal] at hU hV
  dsimp only [embedWedgeBath, etaSum]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hU, hV]

/-- Embedded wedge/bath split-orthogonal transformations preserve the active wedge projector. -/
theorem embedWedgeBath_comm_activeWedgeProj {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q]
    (U : Matrix (p ⊕ p) (p ⊕ p) ℝ) (V : Matrix (q ⊕ q) (q ⊕ q) ℝ) :
    embedWedgeBath U V * activeWedgeProj p q = activeWedgeProj p q * embedWedgeBath U V := by
  dsimp only [embedWedgeBath, activeWedgeProj]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]

end KreinSplitOrthogonalEmbedding

end InfoGeometry.Clifford.ActiveWedgeCliffordFactorization
