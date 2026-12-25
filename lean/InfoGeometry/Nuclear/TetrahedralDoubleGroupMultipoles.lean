/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Nuclear.TetrahedralDoubleGroupMultipoles

open Matrix
open scoped BigOperators

/-!
# Tetrahedral (`𝒯_d / 𝒯_d^D`) & Octahedral (`𝒪_h`) Double-Group Multipoles

Self-contained minimal-import formalization of the fermionic and multipole geometry of
nuclear "pyramids" (`𝒯_d`) and "diamonds" (`𝒪_h`):

1. **Exact Polynomial Invariants (`OctupoleHexadecapoleInvariants`)**:
   - Every element `g ∈ tdGroupList` preserves the tetrahedral octupole form `x * y * z`
     (`td_preserves_xyz`).
   - Spatial inversion `negId = -1 ∈ ohGroupList` flips `x * y * z ↦ -(x * y * z)`
     (`oh_neg_id_flips_xyz`), while every `g ∈ ohGroupList` preserves the cubic/octahedral
     hexadecapole form `x^4 + y^4 + z^4 - 3 (x^2 y^2 + y^2 z^2 + z^2 x^2)`
     (`oh_preserves_cubic_hexadecapole`).
2. **Vanishing Quadrupole Tensor under `𝒯_d` (`TetrahedralZeroQuadrupole`)**:
   - Any finite distribution whose second moments are `tdGroupList`-invariant has identically
     vanishing quadrupole components `Q₂₀ = Q₂₂ = Q_xy = Q_yz = Q_zx = 0`
     (`td_invariant_quadrupole_vanishes`), proving `Q₂ = 0` in exact `𝒯_d` symmetry.
3. **Fermionic Double Group `𝒯_d^D` & 4-Fold `G_{3/2}` Spinor Degeneracy (`DoubleGroupSpinors`)**:
   - Proves exact Schur orthonormality across the 8 conjugacy classes of `𝒯_d^D` (order 48),
     including the 4-dimensional fermionic irrep `G_{3/2}` (`tdDouble_all_irreps_orthonormal`,
     `tdDouble_burnside_order_48`), and exact `SU(2)` half-integer branching using
     Chebyshev polynomials `chebPoly` (`su2_spinor_branching_td`: `j = 1/2 ↦ E_{1/2}`,
     `j = 3/2 ↦ G_{3/2}`, `j = 5/2 ↦ E_{5/2} ⊕ G_{3/2}`, `j = 7/2 ↦ E_{1/2} ⊕ E_{5/2} ⊕ G_{3/2}`,
     `j = 9/2 ↦ E_{1/2} ⊕ 2 G_{3/2}`).
   - Contrasts `𝒯_d^D` with the triaxial quaternion double group `D₂^D ≅ Q₈` (order 8), whose
     unique fermionic irrep has dimension 2 (`d2Double_only_kramers_doublets`), proving why
     `D_{2h}` supports only 2-fold Kramers doublets whereas `𝒯_d` / `𝒪_h` yield 4-fold
     spinor quartets responsible for the tetrahedral magic numbers `16, 20, 32, 40, ...`.
-/

/-! ## 1. Signed-permutation point groups `𝒯_d` and `𝒪_h` & exact multipole invariants -/

section OctupoleHexadecapoleInvariants

/-- Signed permutation matrix: row `i` carries `s i` in column `p i`. -/
def tdSpMat (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if p i = j then s i else 0

def tdPermList : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

/-- Sign vectors with an even number of `-1` entries. -/
def tdEvenSigns : List (Fin 3 → ℤ) :=
  [![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

def tdAllSigns : List (Fin 3 → ℤ) :=
  [![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1],
    ![-1, -1, -1], ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1]]

/-- The 24-element tetrahedral point group `𝒯_d`. -/
def tdGroupList : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  tdPermList.flatMap fun p => tdEvenSigns.map fun s => tdSpMat p s

/-- The 48-element octahedral/cubic point group `𝒪_h`. -/
def ohGroupList : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  tdPermList.flatMap fun p => tdAllSigns.map fun s => tdSpMat p s

/-- Real `3 × 3` matrix image of an integer matrix in `tdGroupList` or `ohGroupList`. -/
def toRealMat (g : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℝ :=
  g.map (Int.cast : ℤ → ℝ)

private lemma mulVec_tdSpMat (p : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤ) (v : Fin 3 → ℝ)
    (i : Fin 3) :
    ((toRealMat (tdSpMat p s)) *ᵥ v) i = (s i : ℝ) * v (p i) := by
  simp only [toRealMat, Matrix.mulVec, dotProduct, Matrix.map_apply, tdSpMat]
  rw [Finset.sum_eq_single (p i)]
  · simp
  · intro j _ hne
    have hne' : p i ≠ j := hne.symm
    simp [hne']
  · intro hmem
    exact (hmem (Finset.mem_univ (p i))).elim

private theorem tdEvenSigns_prod (s : Fin 3 → ℤ) (hs : s ∈ tdEvenSigns) :
    s 0 * s 1 * s 2 = 1 := by
  fin_cases hs <;> norm_num

private theorem tdAllSigns_sq (s : Fin 3 → ℤ) (hs : s ∈ tdAllSigns) (i : Fin 3) :
    s i * s i = 1 := by
  fin_cases hs <;> fin_cases i <;> norm_num

private theorem tdPermList_prod (p : Equiv.Perm (Fin 3)) (hp : p ∈ tdPermList) (v : Fin 3 → ℝ) :
    v (p 0) * v (p 1) * v (p 2) = v 0 * v 1 * v 2 := by
  fin_cases hp <;>
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte] <;>
    ring

/-- Tetrahedral octupole polynomial `Y₃₂ ∝ x * y * z`. -/
def tetraOctupoleXYZ (v : Fin 3 → ℝ) : ℝ := v 0 * v 1 * v 2

/-- Cubic/octahedral hexadecapole polynomial `x⁴ + y⁴ + z⁴ - 3(x²y² + y²z² + z²x²)`. -/
def cubicHexadecapole (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 -
    3 * (v 0 ^ 2 * v 1 ^ 2 + v 1 ^ 2 * v 2 ^ 2 + v 2 ^ 2 * v 0 ^ 2)

/-- Every matrix `g ∈ tdGroupList` strictly preserves `x * y * z`. -/
theorem td_preserves_xyz (g : Matrix (Fin 3) (Fin 3) ℤ) (hg : g ∈ tdGroupList)
    (v : Fin 3 → ℝ) :
    tetraOctupoleXYZ ((toRealMat g) *ᵥ v) = tetraOctupoleXYZ v := by
  simp only [tdGroupList, List.mem_flatMap, List.mem_map] at hg
  rcases hg with ⟨p, hp, s, hs, rfl⟩
  unfold tetraOctupoleXYZ
  rw [mulVec_tdSpMat p s v 0, mulVec_tdSpMat p s v 1, mulVec_tdSpMat p s v 2]
  have hprod : (s 0 : ℝ) * (s 1 : ℝ) * (s 2 : ℝ) = 1 := by
    have hz : s 0 * s 1 * s 2 = 1 := tdEvenSigns_prod s hs
    exact_mod_cast hz
  have hcomm : ((s 0 : ℝ) * v (p 0)) * ((s 1 : ℝ) * v (p 1)) * ((s 2 : ℝ) * v (p 2)) =
      ((s 0 : ℝ) * (s 1 : ℝ) * (s 2 : ℝ)) * (v (p 0) * v (p 1) * v (p 2)) := by
    simp only [mul_assoc, mul_left_comm]
  rw [hcomm, hprod, tdPermList_prod p hp v, one_mul]

/-- Spatial inversion `-I` in `ohGroupList`. -/
def negId : Matrix (Fin 3) (Fin 3) ℤ := tdSpMat 1 ![-1, -1, -1]

theorem negId_mem_ohGroupList : negId ∈ ohGroupList := by
  simp only [ohGroupList, List.mem_flatMap, List.mem_map]
  refine ⟨1, by simp [tdPermList], ![-1, -1, -1], by simp [tdAllSigns], rfl⟩

/-- Spatial inversion flips the sign of `x * y * z`. -/
theorem oh_neg_id_flips_xyz (v : Fin 3 → ℝ) :
    tetraOctupoleXYZ ((toRealMat negId) *ᵥ v) = -tetraOctupoleXYZ v := by
  unfold tetraOctupoleXYZ negId
  rw [mulVec_tdSpMat 1 ![-1, -1, -1] v 0,
      mulVec_tdSpMat 1 ![-1, -1, -1] v 1,
      mulVec_tdSpMat 1 ![-1, -1, -1] v 2]
  simp only [Equiv.Perm.coe_one, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_neg, Int.cast_one,
    neg_mul, one_mul, mul_neg, neg_neg]

private theorem tdPermList_cubic_hexadecapole (p : Equiv.Perm (Fin 3)) (hp : p ∈ tdPermList)
    (v : Fin 3 → ℝ) :
    v (p 0) ^ 4 + v (p 1) ^ 4 + v (p 2) ^ 4 -
        3 * (v (p 0) ^ 2 * v (p 1) ^ 2 + v (p 1) ^ 2 * v (p 2) ^ 2 + v (p 2) ^ 2 * v (p 0) ^ 2) =
      cubicHexadecapole v := by
  unfold cubicHexadecapole
  fin_cases hp <;>
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
      Fin.reduceEq, ↓reduceIte] <;>
    ring

/-- Every element of the 48-element cubic group `ohGroupList` preserves the `𝒪_h` hexadecapole. -/
theorem oh_preserves_cubic_hexadecapole (g : Matrix (Fin 3) (Fin 3) ℤ) (hg : g ∈ ohGroupList)
    (v : Fin 3 → ℝ) :
    cubicHexadecapole ((toRealMat g) *ᵥ v) = cubicHexadecapole v := by
  simp only [ohGroupList, List.mem_flatMap, List.mem_map] at hg
  rcases hg with ⟨p, hp, s, hs, rfl⟩
  have hsq : ∀ i : Fin 3, ((s i : ℝ) * v (p i)) ^ 2 = v (p i) ^ 2 := fun i => by
    have hsi : (s i : ℝ) * (s i : ℝ) = 1 := by exact_mod_cast tdAllSigns_sq s hs i
    rw [mul_pow, sq (s i : ℝ), hsi, one_mul]
  have hq4 : ∀ i : Fin 3, ((s i : ℝ) * v (p i)) ^ 4 = v (p i) ^ 4 := fun i => by
    have h4eq : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by
      rw [← pow_mul]
    rw [h4eq, hsq i, ← h4eq]
  unfold cubicHexadecapole
  rw [mulVec_tdSpMat p s v 0, mulVec_tdSpMat p s v 1, mulVec_tdSpMat p s v 2]
  rw [hq4 0, hq4 1, hq4 2, hsq 0, hsq 1, hsq 2]
  exact tdPermList_cubic_hexadecapole p hp v

end OctupoleHexadecapoleInvariants

/-! ## 2. Exact vanishing of the nuclear quadrupole tensor under `𝒯_d` invariance -/

section TetrahedralZeroQuadrupole

/-- Second-moment tensor component `M_{ab} = ∑ i, w i * r i a * r i b`. -/
def secondMoment {ι : Type*} [Fintype ι] (w : ι → ℝ) (r : ι → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ∑ i : ι, w i * (r i a * r i b)

def q20Moment {ι : Type*} [Fintype ι] (w : ι → ℝ) (r : ι → Fin 3 → ℝ) : ℝ :=
  2 * secondMoment w r 2 2 - secondMoment w r 0 0 - secondMoment w r 1 1

def q22Moment {ι : Type*} [Fintype ι] (w : ι → ℝ) (r : ι → Fin 3 → ℝ) : ℝ :=
  secondMoment w r 0 0 - secondMoment w r 1 1

private def c3CycleMat : Matrix (Fin 3) (Fin 3) ℤ :=
  tdSpMat (Equiv.swap 0 1 * Equiv.swap 1 2) ![1, 1, 1]

private def c2xMat : Matrix (Fin 3) (Fin 3) ℤ := tdSpMat 1 ![1, -1, -1]
private def c2yMat : Matrix (Fin 3) (Fin 3) ℤ := tdSpMat 1 ![-1, 1, -1]

private lemma c3CycleMat_mem : c3CycleMat ∈ tdGroupList := by
  simp only [tdGroupList, List.mem_flatMap, List.mem_map]
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp [tdPermList], ![1, 1, 1],
    by simp [tdEvenSigns], rfl⟩

private lemma c2xMat_mem : c2xMat ∈ tdGroupList := by
  simp only [tdGroupList, List.mem_flatMap, List.mem_map]
  refine ⟨1, by simp [tdPermList], ![1, -1, -1], by simp [tdEvenSigns], rfl⟩

private lemma c2yMat_mem : c2yMat ∈ tdGroupList := by
  simp only [tdGroupList, List.mem_flatMap, List.mem_map]
  refine ⟨1, by simp [tdPermList], ![-1, 1, -1], by simp [tdEvenSigns], rfl⟩

/-- **Zero-Quadrupole Theorem (`Q₂ = 0`):**
If a finite weighted density distribution has second moments invariant under `tdGroupList`, then
all five real spherical quadrupole moments (`Q₂₀`, `Q₂₂`, `M_xy`, `M_yz`, `M_zx`) vanish
identically. -/
theorem td_invariant_quadrupole_vanishes {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Fin 3 → ℝ)
    (h_inv : ∀ g ∈ tdGroupList, ∀ a b : Fin 3,
      secondMoment w (fun i => (toRealMat g) *ᵥ r i) a b = secondMoment w r a b) :
    q20Moment w r = 0 ∧
    q22Moment w r = 0 ∧
    secondMoment w r 0 1 = 0 ∧
    secondMoment w r 1 2 = 0 ∧
    secondMoment w r 2 0 = 0 := by
  have hc3_00 := h_inv c3CycleMat c3CycleMat_mem 0 0
  have hc3_11 := h_inv c3CycleMat c3CycleMat_mem 1 1
  have hc3_22 := h_inv c3CycleMat c3CycleMat_mem 2 2
  have hM01_eq : secondMoment w r 0 0 = secondMoment w r 1 1 := by
    simpa [secondMoment, c3CycleMat, mulVec_tdSpMat, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      using hc3_00.symm
  have hM12_eq : secondMoment w r 1 1 = secondMoment w r 2 2 := by
    simpa [secondMoment, c3CycleMat, mulVec_tdSpMat, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      using hc3_11.symm
  have hM20_eq : secondMoment w r 2 2 = secondMoment w r 0 0 := by
    simpa [secondMoment, c3CycleMat, mulVec_tdSpMat, Equiv.Perm.mul_apply,
      Equiv.swap_apply_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      using hc3_22.symm
  have hx_01 : ∑ i : ι, w i * (r i 0 * -r i 1) = secondMoment w r 0 1 := by
    simpa [secondMoment, c2xMat, mulVec_tdSpMat, Equiv.Perm.coe_one, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one] using h_inv c2xMat c2xMat_mem 0 1
  have hx_20 : ∑ i : ι, w i * (-r i 2 * r i 0) = secondMoment w r 2 0 := by
    simpa [secondMoment, c2xMat, mulVec_tdSpMat, Equiv.Perm.coe_one, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      using h_inv c2xMat c2xMat_mem 2 0
  have hy_12 : ∑ i : ι, w i * (r i 1 * -r i 2) = secondMoment w r 1 2 := by
    simpa [secondMoment, c2yMat, mulVec_tdSpMat, Equiv.Perm.coe_one, id_eq,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      using h_inv c2yMat c2yMat_mem 1 2
  have hneg01 : -secondMoment w r 0 1 = secondMoment w r 0 1 := by
    have hsum : (∑ i : ι, w i * (r i 0 * -r i 1)) = -∑ i : ι, w i * (r i 0 * r i 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    exact hsum.symm.trans hx_01
  have hneg20 : -secondMoment w r 2 0 = secondMoment w r 2 0 := by
    have hsum : (∑ i : ι, w i * (-r i 2 * r i 0)) = -∑ i : ι, w i * (r i 2 * r i 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    exact hsum.symm.trans hx_20
  have hneg12 : -secondMoment w r 1 2 = secondMoment w r 1 2 := by
    have hsum : (∑ i : ι, w i * (r i 1 * -r i 2)) = -∑ i : ι, w i * (r i 1 * r i 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    exact hsum.symm.trans hy_12
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold q20Moment
    linarith [hM01_eq, hM12_eq, hM20_eq]
  · unfold q22Moment
    linarith [hM01_eq]
  · linarith
  · linarith
  · linarith

end TetrahedralZeroQuadrupole

/-! ## 3. Double group `𝒯_d^D` (order 48), 4-fold `G_{3/2}` spinors, and `SU(2)` branching -/

section DoubleGroupSpinors

/-- Chebyshev recurrence `chebPoly s m = 2 cos(m θ)` when `s = 2 cos θ`. -/
def chebPoly {R : Type*} [CommRing R] (s : R) : ℕ → R
  | 0 => 2
  | 1 => s
  | n + 2 => s * chebPoly s (n + 1) - chebPoly s n

theorem chebPoly_two_cos (θ : ℝ) (n : ℕ) :
    chebPoly (2 * Real.cos θ) n = 2 * Real.cos (n * θ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [chebPoly]
    | 1 => simp [chebPoly]
    | n + 2 =>
      change (2 * Real.cos θ) * chebPoly (2 * Real.cos θ) (n + 1) -
          chebPoly (2 * Real.cos θ) n = _
      rw [ih (n + 1) (by omega), ih n (by omega)]
      push_cast
      have h1 : Real.cos (((n : ℝ) + 2) * θ) = Real.cos (((n : ℝ) + 1) * θ + θ) := by ring_nf
      have h2 : Real.cos ((n : ℝ) * θ) = Real.cos (((n : ℝ) + 1) * θ - θ) := by ring_nf
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring

/-- Conjugacy class sizes of the tetrahedral double group `𝒯_d^D` (order 48):
`[1E, 1Ē, 8C₃, 8C̄₃, 6(C₂+C̄₂), 6S₄, 6S̄₄, 12(σ_d+σ̄_d)]`. -/
def tdDoubleSizes : Fin 8 → ℤ := ![1, 1, 8, 8, 6, 6, 6, 12]

theorem tdDouble_order_eq_48 : (∑ c : Fin 8, tdDoubleSizes c) = 48 := by decide

/-- Unscaled character inner product `∑ c, size(c) * χ₁(c) * χ₂(c)` on `𝒯_d^D`. -/
def tdDoubleInner {R : Type*} [CommRing R] (χ₁ χ₂ : Fin 8 → R) : R :=
  ∑ c : Fin 8, (tdDoubleSizes c : ℤ) • (χ₁ c * χ₂ c)

section Irreps

variable {R : Type*} [CommRing R]

def chiA1  : Fin 8 → R := ![1, 1, 1, 1, 1, 1, 1, 1]
def chiA2  : Fin 8 → R := ![1, 1, 1, 1, 1, -1, -1, -1]
def chiE   : Fin 8 → R := ![2, 2, -1, -1, 2, 0, 0, 0]
def chiT1  : Fin 8 → R := ![3, 3, 0, 0, -1, 1, 1, -1]
def chiT2  : Fin 8 → R := ![3, 3, 0, 0, -1, -1, -1, 1]
def chiE12 (s2 : R) : Fin 8 → R := ![2, -2, 1, -1, 0, s2, -s2, 0]
def chiE52 (s2 : R) : Fin 8 → R := ![2, -2, 1, -1, 0, -s2, s2, 0]
def chiG32 : Fin 8 → R := ![4, -4, -1, 1, 0, 0, 0, 0]

/-- `SU(2)` half-integer spinor character `χ_{j}(θ) = ∑_{r=0}^{(2j-1)/2} 2 cos((2r+1)θ/2)`
expressed algebraically in `x = 2 cos(θ/2)` via `chebPoly`. -/
def spinorChar (twoJ : ℕ) (x : R) : R :=
  ∑ r ∈ Finset.range ((twoJ + 1) / 2), chebPoly x (2 * r + 1)

/-- Class parameter `x = 2 cos(θ/2)` on the 8 classes of `𝒯_d^D` given `s2 = √2`. -/
def tdDoubleX (s2 : R) : Fin 8 → R := ![2, -2, 1, -1, 0, s2, -s2, 0]

end Irreps

/-- Real specialization of `spinorChar` reproduces the `SU(2)` sum of odd half-angle cosines. -/
theorem spinorChar_two_cos_half (k : ℕ) (θ : ℝ) :
    spinorChar (2 * k + 1) (2 * Real.cos (θ / 2)) =
      ∑ r ∈ Finset.range (k + 1), 2 * Real.cos (((2 * r + 1 : ℕ) : ℝ) * (θ / 2)) := by
  unfold spinorChar
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact chebPoly_two_cos (θ / 2) (2 * r + 1)

/-- **Schur Orthonormality on `𝒯_d^D`:**
All 8 irreps (`A₁, A₂, E, T₁, T₂, E_{1/2}, E_{5/2}, G_{3/2}`) satisfy exact Schur
orthonormality `⟨χ_α, χ_β⟩ = 48 δ_{αβ}` over any commutative ring with `s2^2 = 2`. -/
theorem tdDouble_all_irreps_orthonormal {R : Type*} [CommRing R] (s2 : R) (hs2 : s2 * s2 = 2) :
    let irr : Fin 8 → (Fin 8 → R) :=
      ![chiA1, chiA2, chiE, chiT1, chiT2, chiE12 s2, chiE52 s2, chiG32]
    ∀ i j : Fin 8, tdDoubleInner (irr i) (irr j) = if i = j then 48 else 0 := by
  intro irr i j
  have hs2_pow : s2 ^ 2 = 2 := by rw [sq, hs2]
  fin_cases i <;> fin_cases j <;>
    simp [irr, tdDoubleInner, tdDoubleSizes, Fin.sum_univ_eight,
      chiA1, chiA2, chiE, chiT1, chiT2, chiE12, chiE52, chiG32] <;>
    · ring_nf; try simp only [hs2_pow]; try ring

/-- Check Burnside sum of squared dimensions `1² + 1² + 2² + 3² + 3² + 2² + 2² + 4² = 48`
and fermionic sector `2² + 2² + 4² = 24`. -/
theorem tdDouble_burnside_order_48 :
    (1 : ℤ) ^ 2 + 1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 3 ^ 2 + 2 ^ 2 + 2 ^ 2 + 4 ^ 2 = 48 ∧
    (2 : ℤ) ^ 2 + 2 ^ 2 + 4 ^ 2 = 24 := by
  norm_num

/-- **4-Fold `G_{3/2}` Spinor Branching of `SU(2)` Shells into `𝒯_d^D`:**
Proves the exact branching for `j = 1/2, 3/2, 5/2, 7/2, 9/2`:
- `j = 1/2` (`s_{1/2}, p_{1/2}`): `E_{1/2}` (2-fold)
- `j = 3/2` (`p_{3/2}, d_{3/2}`): `G_{3/2}` (pure unsplit 4-fold quartet!)
- `j = 5/2` (`d_{5/2}`): `E_{5/2} ⊕ G_{3/2}` (2-fold + 4-fold)
- `j = 7/2` (`f_{7/2}`): `E_{1/2} ⊕ E_{5/2} ⊕ G_{3/2}` (2 + 2 + 4)
- `j = 9/2` (`g_{9/2}`): `E_{1/2} ⊕ 2 G_{3/2}` (2 + 4 + 4). -/
private lemma chebPoly_s2_vals {R : Type*} [CommRing R] (s2 : R) (hs2 : s2 * s2 = 2) :
    chebPoly s2 2 = 0 ∧
    chebPoly s2 3 = -s2 ∧
    chebPoly s2 4 = -2 ∧
    chebPoly s2 5 = -s2 ∧
    chebPoly s2 6 = 0 ∧
    chebPoly s2 7 = s2 ∧
    chebPoly s2 8 = 2 ∧
    chebPoly s2 9 = s2 := by
  have h2 : chebPoly s2 2 = 0 := by change s2 * s2 - 2 = 0; rw [hs2]; ring
  have h3 : chebPoly s2 3 = -s2 := by change s2 * chebPoly s2 2 - s2 = -s2; rw [h2]; ring
  have h4 : chebPoly s2 4 = -2 := by
    change s2 * chebPoly s2 3 - chebPoly s2 2 = -2; rw [h3, h2]; rw [mul_neg, hs2]; ring
  have h5 : chebPoly s2 5 = -s2 := by
    change s2 * chebPoly s2 4 - chebPoly s2 3 = -s2; rw [h4, h3]; ring
  have h6 : chebPoly s2 6 = 0 := by
    change s2 * chebPoly s2 5 - chebPoly s2 4 = 0; rw [h5, h4]; rw [mul_neg, hs2]; ring
  have h7 : chebPoly s2 7 = s2 := by
    change s2 * chebPoly s2 6 - chebPoly s2 5 = s2; rw [h6, h5]; ring
  have h8 : chebPoly s2 8 = 2 := by
    change s2 * chebPoly s2 7 - chebPoly s2 6 = 2; rw [h7, h6]; rw [hs2]; ring
  have h9 : chebPoly s2 9 = s2 := by
    change s2 * chebPoly s2 8 - chebPoly s2 7 = s2; rw [h8, h7]; ring
  exact ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem su2_spinor_branching_td {R : Type*} [CommRing R] (s2 : R) (hs2 : s2 * s2 = 2)
    (c : Fin 8) :
    spinorChar 1 (tdDoubleX s2 c) = chiE12 s2 c ∧
    spinorChar 3 (tdDoubleX s2 c) = chiG32 c ∧
    spinorChar 5 (tdDoubleX s2 c) = chiE52 s2 c + chiG32 c ∧
    spinorChar 7 (tdDoubleX s2 c) = chiE12 s2 c + chiE52 s2 c + chiG32 c ∧
    spinorChar 9 (tdDoubleX s2 c) = chiE12 s2 c + 2 * chiG32 c := by
  have hp := chebPoly_s2_vals s2 hs2
  have hn : (-s2) * (-s2) = 2 := by rw [neg_mul_neg, hs2]
  have hnp := chebPoly_s2_vals (-s2) hn
  fin_cases c <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [spinorChar, tdDoubleX, chiE12, chiE52, chiG32, Finset.sum_range_succ,
      hp.2.1, hp.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2,
      hnp.2.1, hnp.2.2.2.1, hnp.2.2.2.2.2.1, hnp.2.2.2.2.2.2.2] <;>
    simp [chebPoly] <;>
    ring

/-- Wait-free algebraic contrast with the triaxial quaternion double group `D₂^D ≅ Q₈` (order 8):
the 5 irreps have dimensions `1, 1, 1, 1, 2` (`1² + 1² + 1² + 1² + 2² = 8`) on conjugacy classes of
sizes `1, 1, 2, 2, 2`, so `D_{2h}` admits only 2-fold Kramers doublets and cannot host a 4-fold `G_{3/2}` quartet. -/
theorem d2Double_only_kramers_doublets :
    let q8Sizes : Fin 5 → ℤ := ![1, 1, 2, 2, 2]
    let irrQ8 : Fin 5 → (Fin 5 → ℤ) :=
      ![![1, 1, 1, 1, 1],
        ![1, 1, 1, -1, -1],
        ![1, 1, -1, 1, -1],
        ![1, 1, -1, -1, 1],
        ![2, -2, 0, 0, 0]]
    (∑ c : Fin 5, q8Sizes c) = 8 ∧
    (∀ i j : Fin 5, (∑ c : Fin 5, q8Sizes c * (irrQ8 i c * irrQ8 j c)) = if i = j then 8 else 0) ∧
    ((1 : ℤ) ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2 + 2 ^ 2 = 8) := by
  decide

end DoubleGroupSpinors

end InfoGeometry.Nuclear.TetrahedralDoubleGroupMultipoles
