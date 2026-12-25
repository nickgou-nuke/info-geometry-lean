/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.PureMath.BinaryFormsMomentMaps
import InfoGeometry.Geometry.ModuliM04BranchedCover
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Closed Polygons in `ℝ³`, `M_{0,5}` Stasheff Pentagon, and Recoupling Identities

Formalizes the geometry of closed spatial polygons, the Hopf–Kempf–Ness correspondence,
cross-ratio coordinates on `M_{0,5}` and `Mbar_{0,5}`, and algebraic pentagon identities:

1. **Closed Polygons and Generalized Triangle-Inequality Closure**:
   - `ClosedPolygon n r` of `n`-tuples of vectors in `ℝ³` with prescribed norms `r : Fin n → ℝ`
     and zero sum.
   - `closed_polygon_closure_iff`: `Nonempty (ClosedPolygon n r)` iff `∀ i, 0 ≤ r i` and
     `∀ i, 2 * r i ≤ ∑ j, r j`, proved constructively via cumulative-sum folding onto a triangle.
   - Kapovich–Millson diagonal lengths `diagLength` and their `SO(3)` invariance and
     triangle chamber inequalities.

2. **Hopf Surjection and Hopf–Kempf–Ness Quotient Bijection**:
   - `hopf_sphere_surjective : ℂP¹ ↠ S²` and `hopf_sphere_injective`.
   - `su2ToSO3 : SU2 →* SO3` proved surjective via Shepperd's 4-chart extraction and
     intertwining `SU(2)` on `ℂP¹` with `SO(3)` on `ℝ³`.
   - `hopfKempfNessQuotientEquiv`: quotient bijection `(WeightedZeroTuple n r / SU2) ≃
     (ClosedPolygon n r / SO3)` for positive radii `∀ i, 0 < r i`.

3. **Configuration Moduli `M_{0,5}`, Stasheff Pentagon on `Mbar_{0,5}`, and Associator / `6j` Pentagons**:
   - `PGL(2, ℂ)`-invariant `crossRatio` and 5-cycle dihedral coordinates `dihedralCoord`
     satisfying `u i + u (i - 1) * u (i + 1) = 1` on `ZMod 5`, with boundary strata
     `u i = 0 ↦ u (i - 1) = u (i + 1) = 1 ∧ u (i + 2) + u (i - 2) = 1`.
   - Mac Lane associator pentagon on 4-fold tensor products `((V₁ ⊗ V₂) ⊗ V₃) ⊗ V₄`, and
     concrete `2 × 2` / `3 × 3` orthogonal Racah `6j` recoupling matrices satisfying the
     Biedenharn–Elliott pentagon identity.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.PolygonModuliPentagon

open scoped BigOperators Matrix TensorProduct
open InfoGeometry.PureMath.BinaryFormsMomentMaps

/-! ## 0. Non-Commutativity Ground Witnesses (T16) -/

/-- Closed non-commutativity witness for `2 × 2` real matrices. -/
theorem mat2_real_not_commute :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℝ), 1; 0, 0], !![(0 : ℝ), 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Closed non-commutativity witness for `3 × 3` real matrices. -/
theorem mat3_real_not_commute :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 (1 : ℝ), Matrix.single 1 0 (1 : ℝ), ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

/-- Closed non-commutativity witness for `3 × 3` rational matrices. -/
theorem mat3_rat_not_commute :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℚ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 (1 : ℚ), Matrix.single 1 0 (1 : ℚ), ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => M 0 0) h
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

/-! ## 1. Closed Polygons in `ℝ³`, Generalized Triangle Inequality, and Kapovich–Millson Coordinates -/

/-- Three-dimensional Euclidean vector carrier `ℝ³`. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- Convert `(x, y, z) ∈ ℝ × ℝ × ℝ` to `Vec3`. -/
def toVec3 (p : ℝ × ℝ × ℝ) : Vec3 := ![p.1, p.2.1, p.2.2]

/-- Convert `v : Vec3` to `ℝ × ℝ × ℝ`. -/
def ofVec3 (v : Vec3) : ℝ × ℝ × ℝ := (v 0, v 1, v 2)

theorem to_vec3_of_vec3 (v : Vec3) : toVec3 (ofVec3 v) = v := by
  ext i
  fin_cases i <;> rfl

theorem of_vec3_to_vec3 (p : ℝ × ℝ × ℝ) : ofVec3 (toVec3 p) = p := by
  rcases p with ⟨x, y, z⟩
  rfl

theorem to_vec3_add (p q : ℝ × ℝ × ℝ) : toVec3 (p + q) = toVec3 p + toVec3 q := by
  ext i
  fin_cases i <;> rfl

theorem to_vec3_smul (c : ℝ) (p : ℝ × ℝ × ℝ) : toVec3 (c • p) = c • toVec3 p := by
  ext i
  fin_cases i <;> rfl

theorem to_vec3_zero : toVec3 (0 : ℝ × ℝ × ℝ) = 0 := by
  ext i
  fin_cases i <;> rfl

theorem to_vec3_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ × ℝ × ℝ) :
    toVec3 (∑ i ∈ s, f i) = ∑ i ∈ s, toVec3 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [to_vec3_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, to_vec3_add, ih]

/-- Euclidean norm on `Vec3`. -/
def vec3Norm (v : Vec3) : ℝ := Real.sqrt (dotProduct v v)

theorem dot_product_self_nonneg (v : Vec3) : 0 ≤ dotProduct v v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem vec3_norm_nonneg (v : Vec3) : 0 ≤ vec3Norm v := Real.sqrt_nonneg _

theorem vec3_norm_sq (v : Vec3) : vec3Norm v ^ 2 = dotProduct v v :=
  Real.sq_sqrt (dot_product_self_nonneg v)

theorem vec3_norm_smul (c : ℝ) (hc : 0 ≤ c) (v : Vec3) :
    vec3Norm (c • v) = c * vec3Norm v := by
  unfold vec3Norm
  have hdot : dotProduct (c • v) (c • v) = c ^ 2 * dotProduct v v := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hdot, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem vec3_norm_neg (v : Vec3) : vec3Norm (-v) = vec3Norm v := by
  unfold vec3Norm
  have hdot : dotProduct (-v) (-v) = dotProduct v v := by
    simp only [dotProduct, Pi.neg_apply, neg_mul_neg]
  rw [hdot]

theorem vec3_cauchy_schwarz (u v : Vec3) :
    (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

theorem vec3_norm_add_le (u v : Vec3) : vec3Norm (u + v) ≤ vec3Norm u + vec3Norm v := by
  have hcs : dotProduct u v ≤ vec3Norm u * vec3Norm v := by
    have hsq : (dotProduct u v) ^ 2 ≤ (vec3Norm u * vec3Norm v) ^ 2 := by
      rw [mul_pow, vec3_norm_sq, vec3_norm_sq]
      exact vec3_cauchy_schwarz u v
    have hle := abs_le_of_sq_le_sq' hsq (mul_nonneg (vec3_norm_nonneg u) (vec3_norm_nonneg v))
    exact hle.2
  have hsq_sum : vec3Norm (u + v) ^ 2 ≤ (vec3Norm u + vec3Norm v) ^ 2 := by
    rw [vec3_norm_sq]
    have hdot : dotProduct (u + v) (u + v) = dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
      simp only [dotProduct, Pi.add_apply, Fin.sum_univ_three]
      ring
    rw [hdot, add_sq, vec3_norm_sq, vec3_norm_sq]
    linarith
  exact le_of_sq_le_sq hsq_sum (add_nonneg (vec3_norm_nonneg u) (vec3_norm_nonneg v))

theorem abs_sub_vec3_norm_le (u v : Vec3) :
    |vec3Norm u - vec3Norm v| ≤ vec3Norm (u + v) := by
  have h1 : vec3Norm u ≤ vec3Norm (u + v) + vec3Norm v := by
    have heq : u = (u + v) + (-v) := by ext i; simp
    calc
      vec3Norm u = vec3Norm ((u + v) + (-v)) := congrArg vec3Norm heq
      _ ≤ vec3Norm (u + v) + vec3Norm (-v) := vec3_norm_add_le _ _
      _ = vec3Norm (u + v) + vec3Norm v := by rw [vec3_norm_neg]
  have h2 : vec3Norm v ≤ vec3Norm (u + v) + vec3Norm u := by
    have heq : v = (u + v) + (-u) := by ext i; simp
    calc
      vec3Norm v = vec3Norm ((u + v) + (-u)) := congrArg vec3Norm heq
      _ ≤ vec3Norm (u + v) + vec3Norm (-u) := vec3_norm_add_le _ _
      _ = vec3Norm (u + v) + vec3Norm u := by rw [vec3_norm_neg]
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem vec3_norm_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Vec3) :
    vec3Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vec3Norm (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [vec3Norm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vec3_norm_add_le _ _).trans (add_le_add (le_refl _) ih)

/-- Closed `n`-gon in `ℝ³` with prescribed edge lengths `r : Fin n → ℝ`. -/
def ClosedPolygon (n : ℕ) (r : Fin n → ℝ) : Type :=
  { e : Fin n → Vec3 // (∀ i, vec3Norm (e i) = r i) ∧ (∑ i : Fin n, e i) = 0 }

/-- Constructive inhabitant of `ClosedPolygon 0 Fin.elim0`. -/
def emptyPolygon : ClosedPolygon 0 Fin.elim0 :=
  ⟨Fin.elim0, fun i => i.elim0, by simp⟩

/-- Constructive inhabitant of `ClosedPolygon 2 (fun _ => 1)`. -/
def pairUnitPolygon : ClosedPolygon 2 (fun _ => 1) :=
  ⟨fun i => if i = 0 then ![1, 0, 0] else ![-1, 0, 0],
    fun i => by
      fin_cases i <;> simp [vec3Norm, dotProduct, Fin.sum_univ_three],
    by
      rw [Fin.sum_univ_two]
      ext i
      fin_cases i <;> simp⟩

private theorem triangle_unit_vectors {A B C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hAB : C ≤ A + B) (hBC : A ≤ B + C) (hCA : B ≤ C + A) :
    ∃ u₁ u₂ u₃ : Vec3,
      vec3Norm u₁ = 1 ∧ vec3Norm u₂ = 1 ∧ vec3Norm u₃ = 1 ∧
        A • u₁ + B • u₂ + C • u₃ = 0 := by
  by_cases hA0 : A = 0
  · refine ⟨![1, 0, 0], ![1, 0, 0], ![-1, 0, 0], ?_, ?_, ?_, ?_⟩
    · simp [vec3Norm, dotProduct, Fin.sum_univ_three]
    · simp [vec3Norm, dotProduct, Fin.sum_univ_three]
    · simp [vec3Norm, dotProduct, Fin.sum_univ_three]
    · have hBC_eq : B = C := by linarith [hCA, hAB, hA0]
      ext i
      fin_cases i <;> simp [hA0, hBC_eq]
  · by_cases hB0 : B = 0
    · refine ⟨![1, 0, 0], ![1, 0, 0], ![-1, 0, 0], ?_, ?_, ?_, ?_⟩
      · simp [vec3Norm, dotProduct, Fin.sum_univ_three]
      · simp [vec3Norm, dotProduct, Fin.sum_univ_three]
      · simp [vec3Norm, dotProduct, Fin.sum_univ_three]
      · have hAC_eq : A = C := by linarith [hBC, hAB, hB0]
        ext i
        fin_cases i <;> simp [hB0, hAC_eq]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have h2AB : 0 < 2 * A * B := by positivity
      let c : ℝ := (C ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B)
      have hc_le : c ≤ 1 := by
        rw [div_le_one h2AB]
        have hdiff : C ^ 2 ≤ (A + B) ^ 2 := by nlinarith [hAB]
        linarith
      have hneg_le : -1 ≤ c := by
        rw [le_div_iff₀ h2AB]
        have hsq : (A - B) ^ 2 ≤ C ^ 2 := by
          by_cases hle : B ≤ A
          · have h1 : 0 ≤ A - B := sub_nonneg.mpr hle
            have h2 : A - B ≤ C := by linarith [hBC]
            nlinarith
          · have h1 : 0 ≤ B - A := sub_nonneg.mpr (le_of_not_ge hle)
            have h2 : B - A ≤ C := by linarith [hCA]
            nlinarith
        linarith
      have h1mc : 0 ≤ 1 - c ^ 2 := by nlinarith
      let s : ℝ := Real.sqrt (1 - c ^ 2)
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp only [s]
        rw [Real.sq_sqrt h1mc]
        ring
      have hu2_norm : vec3Norm ![c, s, 0] = 1 := by
        unfold vec3Norm
        have hd : dotProduct ![c, s, 0] ![c, s, 0] = 1 := by
          simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          linarith [hcs]
        rw [hd, Real.sqrt_one]
      by_cases hC0 : C = 0
      · have hAB_eq : A = B := by linarith
        have hc_m1 : c = -1 := by
          dsimp only [c]
          rw [hC0, hAB_eq]
          field_simp [hB_pos.ne']
          ring
        have hs0 : s = 0 := by
          dsimp only [s]
          rw [hc_m1]
          simp
        refine ⟨![1, 0, 0], ![c, s, 0], ![1, 0, 0], ?_, hu2_norm, ?_, ?_⟩
        · simp [vec3Norm, dotProduct, Fin.sum_univ_three]
        · simp [vec3Norm, dotProduct, Fin.sum_univ_three]
        · ext i
          fin_cases i <;> simp [hC0, hc_m1, hs0, hAB_eq]
      · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
        let u₃ : Vec3 := ![-(A + B * c) / C, -(B * s) / C, 0]
        have hc_def : 2 * A * B * c = C ^ 2 - A ^ 2 - B ^ 2 := by
          dsimp only [c]
          field_simp [hA_pos.ne', hB_pos.ne']
        have hu3_norm : vec3Norm u₃ = 1 := by
          unfold vec3Norm
          have hd : dotProduct u₃ u₃ = 1 := by
            simp only [u₃, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]
            field_simp [hC_pos.ne']
            nlinarith [hcs, hc_def]
          rw [hd, Real.sqrt_one]
        refine ⟨![1, 0, 0], ![c, s, 0], u₃, ?_, hu2_norm, hu3_norm, ?_⟩
        · simp [vec3Norm, dotProduct, Fin.sum_univ_three]
        · ext i
          fin_cases i
          · simp [u₃]; field_simp [hC_pos.ne']; ring
          · simp [u₃]; field_simp [hC_pos.ne']; ring
          · simp [u₃]

/-- **Generalized Triangle-Inequality Polygon Closure Theorem**:
A closed polygon with prescribed edge lengths `r : Fin n → ℝ` exists iff every length is
nonnegative and satisfies `2 * r i ≤ ∑ j, r j`. -/
theorem closed_polygon_closure_iff (n : ℕ) (r : Fin n → ℝ) :
    Nonempty (ClosedPolygon n r) ↔ (∀ i, 0 ≤ r i) ∧ (∀ i, 2 * r i ≤ ∑ j, r j) := by
  constructor
  · rintro ⟨⟨e, hnorm, hsum⟩⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [← hnorm i]; exact vec3_norm_nonneg (e i)
    · have hei : e i = -(∑ j ∈ Finset.univ.erase i, e j) := by
        have hadd : e i + ∑ j ∈ Finset.univ.erase i, e j = ∑ j : Fin n, e j :=
          Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
        rw [hsum] at hadd
        exact eq_neg_of_add_eq_zero_left hadd
      have hle : vec3Norm (e i) ≤ ∑ j ∈ Finset.univ.erase i, vec3Norm (e j) := by
        calc
          vec3Norm (e i) = vec3Norm (-(∑ j ∈ Finset.univ.erase i, e j)) := by rw [hei]
          _ = vec3Norm (∑ j ∈ Finset.univ.erase i, e j) := vec3_norm_neg _
          _ ≤ ∑ j ∈ Finset.univ.erase i, vec3Norm (e j) := vec3_norm_sum_le _ _
      have hsum_r : r i + ∑ j ∈ Finset.univ.erase i, r j = ∑ j : Fin n, r j :=
        Finset.add_sum_erase Finset.univ r (Finset.mem_univ i)
      have hle' : r i ≤ ∑ j ∈ Finset.univ.erase i, r j := by
        simpa [hnorm] using hle
      linarith
  · rintro ⟨hr_nonneg, hr_tri⟩
    let S : ℝ := ∑ j : Fin n, r j
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ => hr_nonneg j
    by_cases hS0 : S = 0
    · have hri0 : ∀ i : Fin n, r i = 0 := fun i => by
        have h2 : 2 * r i ≤ 0 := hS0 ▸ hr_tri i
        linarith [hr_nonneg i]
      exact ⟨⟨fun _ => 0, fun i => by simp [vec3Norm, hri0 i], by simp⟩⟩
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      have hn_pos : 0 < n := by
        by_contra hn0
        have hn' : n = 0 := by omega
        subst hn'
        simp [S] at hS_pos
      let pref : Fin n → ℝ := fun k => ∑ j : Fin n, if j.val ≤ k.val then r j else 0
      let valid : Finset (Fin n) := Finset.univ.filter (fun k => S / 2 ≤ pref k)
      have hlast_mem : (⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ : Fin n) ∈ valid := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hpref_last : pref ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩ = S := by
          dsimp only [pref, S]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : j.val ≤ n - 1 := Nat.le_pred_of_lt j.isLt
          simp [hj]
        rw [hpref_last]
        linarith
      let k₀ : Fin n := valid.min' ⟨_, hlast_mem⟩
      have hk₀_mem : k₀ ∈ valid := Finset.min'_mem valid ⟨_, hlast_mem⟩
      have hk₀_ge : S / 2 ≤ pref k₀ := (Finset.mem_filter.mp hk₀_mem).2
      let A : ℝ := ∑ j : Fin n, if j.val < k₀.val then r j else 0
      let B : ℝ := r k₀
      let C : ℝ := ∑ j : Fin n, if k₀.val < j.val then r j else 0
      have hA_lt : A < S / 2 := by
        by_cases hk0 : k₀.val = 0
        · have hA0 : A = 0 := by
            dsimp only [A]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hnot : ¬ j.val < k₀.val := by omega
            simp [hnot]
          rw [hA0]
          linarith
        · let kp : Fin n := ⟨k₀.val - 1, by omega⟩
          have hkp_lt : kp < k₀ := by
            change k₀.val - 1 < k₀.val
            omega
          have hkp_not : kp ∉ valid := fun h => not_lt_of_ge (Finset.min'_le valid kp h) hkp_lt
          rw [Finset.mem_filter] at hkp_not
          have hpref_lt : pref kp < S / 2 := by
            by_contra hge
            exact hkp_not ⟨Finset.mem_univ _, not_lt.mp hge⟩
          have hA_eq : A = pref kp := by
            dsimp only [A, pref, kp]
            refine Finset.sum_congr rfl fun j _ => ?_
            have heq : (j.val < k₀.val) ↔ (j.val ≤ k₀.val - 1) := by omega
            simp [heq]
          rw [hA_eq]
          exact hpref_lt
      have hpref_eq : pref k₀ = A + B := by
        dsimp only [pref, A, B]
        have hsplit : ∀ j : Fin n,
            (if j.val ≤ k₀.val then r j else 0) =
              (if j.val < k₀.val then r j else 0) + (if j = k₀ then r j else 0) := by
          intro j
          by_cases hj : j = k₀
          · subst hj; simp
          · have hneq : j.val ≠ k₀.val := fun h => hj (Fin.ext h)
            by_cases hlt : j.val < k₀.val
            · have hle : j.val ≤ k₀.val := le_of_lt hlt
              simp [hle, hlt, hj]
            · have hnle : ¬ j.val ≤ k₀.val := by omega
              simp [hnle, hlt, hj]
        simp_rw [hsplit, Finset.sum_add_distrib]
        simp
      have hABC : A + B + C = S := by
        dsimp only [A, B, C, S]
        have hsplit : ∀ j : Fin n,
            r j = (if j.val < k₀.val then r j else 0) +
              (if j = k₀ then r j else 0) + (if k₀.val < j.val then r j else 0) := by
          intro j
          by_cases hj : j = k₀
          · subst hj; simp
          · have hneq : j.val ≠ k₀.val := fun h => hj (Fin.ext h)
            rcases lt_trichotomy j.val k₀.val with h1 | h2 | h3
            · have hnot : ¬ k₀.val < j.val := by omega
              simp [h1, hj, hnot]
            · exact (hneq h2).elim
            · have hnot : ¬ j.val < k₀.val := by omega
              simp [hnot, hj, h3]
        calc
          (∑ j : Fin n, if j.val < k₀.val then r j else 0) + r k₀ +
                (∑ j : Fin n, if k₀.val < j.val then r j else 0) =
              ∑ j : Fin n, ((if j.val < k₀.val then r j else 0) +
                (if j = k₀ then r j else 0) + (if k₀.val < j.val then r j else 0)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          _ = ∑ j : Fin n, r j := Finset.sum_congr rfl fun j _ => (hsplit j).symm
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hr_nonneg j; exact le_rfl]
      have hB_nonneg : 0 ≤ B := hr_nonneg k₀
      have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hr_nonneg j; exact le_rfl]
      have hAB_ge : C ≤ A + B := by linarith
      have hBC_ge : A ≤ B + C := by linarith
      have hCA_ge : B ≤ C + A := by linarith [hr_tri k₀]
      obtain ⟨u₁, u₂, u₃, hu1, hu2, hu3, htri⟩ :=
        triangle_unit_vectors hA_nonneg hB_nonneg hC_nonneg hAB_ge hBC_ge hCA_ge
      let e : Fin n → Vec3 := fun j =>
        if j.val < k₀.val then r j • u₁ else if j = k₀ then r j • u₂ else r j • u₃
      refine ⟨⟨e, fun i => ?_, ?_⟩⟩
      · dsimp only [e]
        split_ifs
        · rw [vec3_norm_smul (r i) (hr_nonneg i), hu1, mul_one]
        · rw [vec3_norm_smul (r i) (hr_nonneg i), hu2, mul_one]
        · rw [vec3_norm_smul (r i) (hr_nonneg i), hu3, mul_one]
      · have hsplit : ∀ j : Fin n,
            e j = (if j.val < k₀.val then r j • u₁ else 0) +
              (if j = k₀ then r j • u₂ else 0) +
              (if k₀.val < j.val then r j • u₃ else 0) := by
          intro j
          dsimp only [e]
          by_cases hj : j = k₀
          · subst hj; simp
          · have hneq : j.val ≠ k₀.val := fun h => hj (Fin.ext h)
            rcases lt_trichotomy j.val k₀.val with h1 | h2 | h3
            · have hnot : ¬ k₀.val < j.val := by omega
              simp [h1, hj, hnot]
            · exact (hneq h2).elim
            · have hnot : ¬ j.val < k₀.val := by omega
              simp [hnot, hj, h3]
        have hsum_e : ∑ j : Fin n, e j = A • u₁ + B • u₂ + C • u₃ := by
          simp_rw [hsplit, Finset.sum_add_distrib]
          have hs1 : (∑ j : Fin n, if j.val < k₀.val then r j • u₁ else 0) = A • u₁ := by
            have hite : ∀ j : Fin n, (if j.val < k₀.val then r j • u₁ else 0) =
                (if j.val < k₀.val then r j else 0) • u₁ := fun j => by split_ifs <;> simp
            simp_rw [hite, ← Finset.sum_smul]
            rfl
          have hs2 : (∑ j : Fin n, if j = k₀ then r j • u₂ else 0) = B • u₂ := by
            simp [B]
          have hs3 : (∑ j : Fin n, if k₀.val < j.val then r j • u₃ else 0) = C • u₃ := by
            have hite : ∀ j : Fin n, (if k₀.val < j.val then r j • u₃ else 0) =
                (if k₀.val < j.val then r j else 0) • u₃ := fun j => by split_ifs <;> simp
            simp_rw [hite, ← Finset.sum_smul]
            rfl
          rw [hs1, hs2, hs3]
        rw [hsum_e, htri]

/-- Special orthogonal group `SO(3)`. -/
def SO3 : Type :=
  { Q : Matrix (Fin 3) (Fin 3) ℝ // Qᵀ * Q = 1 ∧ Q.det = 1 }

instance : Inhabited SO3 := ⟨⟨1, by simp, by simp⟩⟩

instance : One SO3 := ⟨⟨1, by simp, by simp⟩⟩

private theorem so3_mul_transpose {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) (hdet : Q.det = 1) :
    Q * Qᵀ = 1 := by
  have hunit : IsUnit Q.det := by rw [hdet]; exact isUnit_one
  have hinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hunit
  have ht : Qᵀ = Q⁻¹ := by
    calc
      Qᵀ = Qᵀ * (Q * Q⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (Qᵀ * Q) * Q⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Q⁻¹ := by rw [hQ]
      _ = Q⁻¹ := Matrix.one_mul _
  rw [ht]
  exact hinv

instance : Mul SO3 where
  mul Q₁ Q₂ := ⟨Q₁.1 * Q₂.1, by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁.1ᵀ Q₁.1 Q₂.1,
      Q₁.2.1, Matrix.one_mul, Q₂.2.1],
    by rw [Matrix.det_mul, Q₁.2.2, Q₂.2.2, mul_one]⟩

instance : Inv SO3 where
  inv Q := ⟨Q.1ᵀ, by
    rw [Matrix.transpose_transpose]
    exact so3_mul_transpose Q.2.1 Q.2.2,
    by rw [Matrix.det_transpose, Q.2.2]⟩

instance : Group SO3 where
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext a.2.1

theorem so3_dot_product (Q : SO3) (u v : Vec3) :
    dotProduct (Q.1.mulVec u) (Q.1.mulVec v) = dotProduct u v := by
  have h : ∀ a b : Fin 3,
      Q.1 0 a * Q.1 0 b + Q.1 1 a * Q.1 1 b + Q.1 2 a * Q.1 2 b = if a = b then 1 else 0 := by
    intro a b
    have hm := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) Q.2.1
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] using hm
  have h00 := h 0 0
  have h11 := h 1 1
  have h22 := h 2 2
  have h01 := h 0 1
  have h02 := h 0 2
  have h12 := h 1 2
  simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] at h00 h11 h22 h01 h02 h12
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  calc
    (Q.1 0 0 * u 0 + Q.1 0 1 * u 1 + Q.1 0 2 * u 2) *
        (Q.1 0 0 * v 0 + Q.1 0 1 * v 1 + Q.1 0 2 * v 2) +
      (Q.1 1 0 * u 0 + Q.1 1 1 * u 1 + Q.1 1 2 * u 2) *
        (Q.1 1 0 * v 0 + Q.1 1 1 * v 1 + Q.1 1 2 * v 2) +
      (Q.1 2 0 * u 0 + Q.1 2 1 * u 1 + Q.1 2 2 * u 2) *
        (Q.1 2 0 * v 0 + Q.1 2 1 * v 1 + Q.1 2 2 * v 2)
    = (Q.1 0 0 * Q.1 0 0 + Q.1 1 0 * Q.1 1 0 + Q.1 2 0 * Q.1 2 0) * (u 0 * v 0) +
      (Q.1 0 1 * Q.1 0 1 + Q.1 1 1 * Q.1 1 1 + Q.1 2 1 * Q.1 2 1) * (u 1 * v 1) +
      (Q.1 0 2 * Q.1 0 2 + Q.1 1 2 * Q.1 1 2 + Q.1 2 2 * Q.1 2 2) * (u 2 * v 2) +
      (Q.1 0 0 * Q.1 0 1 + Q.1 1 0 * Q.1 1 1 + Q.1 2 0 * Q.1 2 1) * (u 0 * v 1 + u 1 * v 0) +
      (Q.1 0 0 * Q.1 0 2 + Q.1 1 0 * Q.1 1 2 + Q.1 2 0 * Q.1 2 2) * (u 0 * v 2 + u 2 * v 0) +
      (Q.1 0 1 * Q.1 0 2 + Q.1 1 1 * Q.1 1 2 + Q.1 2 1 * Q.1 2 2) * (u 1 * v 2 + u 2 * v 1) := by
        ring
    _ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
        rw [h00, h11, h22, h01, h02, h12]
        ring

theorem so3_vec3_norm (Q : SO3) (v : Vec3) : vec3Norm (Q.1.mulVec v) = vec3Norm v := by
  unfold vec3Norm
  rw [so3_dot_product]

instance : MulAction SO3 Vec3 where
  smul Q v := Q.1.mulVec v
  one_smul v := Matrix.one_mulVec v
  mul_smul Q₁ Q₂ v := (Matrix.mulVec_mulVec v Q₁.1 Q₂.1).symm

instance (n : ℕ) (r : Fin n → ℝ) : MulAction SO3 (ClosedPolygon n r) where
  smul Q e := ⟨fun i => Q.1.mulVec (e.1 i),
    fun i => by rw [so3_vec3_norm, e.2.1 i],
    by
      have hlin : (∑ i : Fin n, Q.1.mulVec (e.1 i)) = Q.1.mulVec (∑ i : Fin n, e.1 i) := by
        symm
        exact Matrix.mulVec_sum Q.1 Finset.univ e.1
      rw [hlin, e.2.2, Matrix.mulVec_zero]⟩
  one_smul e := by
    apply Subtype.ext
    ext i j
    exact congrFun (Matrix.one_mulVec (e.1 i)) j
  mul_smul Q₁ Q₂ e := by
    apply Subtype.ext
    ext i j
    exact congrFun (Matrix.mulVec_mulVec (e.1 i) Q₁.1 Q₂.1).symm j

/-- Kapovich–Millson partial-sum diagonal vector `∑_{i ≤ k} e_i`. -/
def diagVec {n : ℕ} {r : Fin n → ℝ} (e : ClosedPolygon n r) (k : ℕ) : Vec3 :=
  ∑ i : Fin n, if i.val ≤ k then e.1 i else 0

/-- Kapovich–Millson bending/diagonal length coordinate `d_k(e) = ‖∑_{i ≤ k} e_i‖`. -/
def diagLength {n : ℕ} {r : Fin n → ℝ} (e : ClosedPolygon n r) (k : ℕ) : ℝ :=
  vec3Norm (diagVec e k)

theorem diag_length_so3_invariant {n : ℕ} {r : Fin n → ℝ} (Q : SO3)
    (e : ClosedPolygon n r) (k : ℕ) :
    diagLength (Q • e) k = diagLength e k := by
  unfold diagLength diagVec
  have hlin : (∑ i : Fin n, if i.val ≤ k then (Q • e).1 i else 0) =
      Q.1.mulVec (∑ i : Fin n, if i.val ≤ k then e.1 i else 0) := by
    have hpt : ∀ i : Fin n,
        (if i.val ≤ k then (Q • e).1 i else 0) =
          Q.1.mulVec (if i.val ≤ k then e.1 i else 0) := by
      intro i
      split_ifs
      · rfl
      · simp
    simp_rw [hpt]
    exact (Matrix.mulVec_sum Q.1 Finset.univ _).symm
  rw [hlin, so3_vec3_norm]

theorem diag_length_zero {n : ℕ} {r : Fin n → ℝ} (hn : 0 < n) (e : ClosedPolygon n r) :
    diagLength e 0 = r ⟨0, hn⟩ := by
  unfold diagLength diagVec
  have hsum : (∑ i : Fin n, if i.val ≤ 0 then e.1 i else 0) = e.1 ⟨0, hn⟩ := by
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [le_refl, ↓reduceIte]
    · intro i _ hi
      have hne : ¬ i.val ≤ 0 := by
        intro hle
        apply hi
        exact Fin.ext (Nat.eq_zero_of_le_zero hle)
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hsum, e.2.1]

theorem diag_length_triangle_bounds {n : ℕ} {r : Fin n → ℝ} (e : ClosedPolygon n r)
    (k : Fin n) (hk : 0 < k.val) :
    |diagLength e (k.val - 1) - r k| ≤ diagLength e k.val ∧
      diagLength e k.val ≤ diagLength e (k.val - 1) + r k := by
  have hk_lt : 0 < k.val := hk
  have hsum_eq : diagVec e k.val = diagVec e (k.val - 1) + e.1 k := by
    unfold diagVec
    have hsplit : ∀ i : Fin n,
        (if i.val ≤ k.val then e.1 i else 0) =
          (if i.val ≤ k.val - 1 then e.1 i else 0) + (if i = k then e.1 i else 0) := by
      intro i
      by_cases hi : i = k
      · subst hi
        have hnot : ¬ i.val ≤ i.val - 1 := Nat.not_le_of_gt (Nat.sub_lt hk_lt Nat.zero_lt_one)
        simp [hnot]
      · have hneq : i.val ≠ k.val := fun h => hi (Fin.ext h)
        have heq : (i.val ≤ k.val) ↔ (i.val ≤ k.val - 1) := by omega
        by_cases hle : i.val ≤ k.val - 1
        · have hle' : i.val ≤ k.val := heq.mpr hle
          simp [hle, hle', hi]
        · have hnle' : ¬ i.val ≤ k.val := fun h => hle (heq.mp h)
          simp [hle, hnle', hi]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  unfold diagLength
  rw [hsum_eq, ← e.2.1 k]
  exact ⟨abs_sub_vec3_norm_le _ _, vec3_norm_add_le _ _⟩

theorem diag_length_last_edge {n : ℕ} {r : Fin n → ℝ} (hn : 2 ≤ n) (e : ClosedPolygon n r) :
    diagLength e (n - 2) = r ⟨n - 1, by omega⟩ := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn1 Nat.one_pos⟩
  have hsum_eq : diagVec e (n - 2) + e.1 last = 0 := by
    unfold diagVec
    have hsplit : ∀ i : Fin n,
        (if i.val ≤ n - 2 then e.1 i else 0) + (if i = last then e.1 i else 0) = e.1 i := by
      intro i
      by_cases hi : i = last
      · subst hi
        have hnot : ¬ n - 1 ≤ n - 2 := by omega
        simp [last, hnot]
      · have hneq : i.val ≠ n - 1 := fun h => hi (Fin.ext h)
        have hle : i.val ≤ n - 2 := by
          have := i.isLt
          omega
        simp [hle, hi]
    calc
      (∑ i : Fin n, if i.val ≤ n - 2 then e.1 i else 0) + e.1 last =
          ∑ i : Fin n, ((if i.val ≤ n - 2 then e.1 i else 0) + (if i = last then e.1 i else 0)) := by
        simp [Finset.sum_add_distrib]
      _ = ∑ i : Fin n, e.1 i := Finset.sum_congr rfl fun i _ => hsplit i
      _ = 0 := e.2.2
  have hneg : diagVec e (n - 2) = -e.1 last := eq_neg_of_add_eq_zero_left hsum_eq
  unfold diagLength
  rw [hneg, vec3_norm_neg, e.2.1 last]

theorem diag_length_end_zero {n : ℕ} {r : Fin n → ℝ} (hn : 1 ≤ n) (e : ClosedPolygon n r) :
    diagLength e (n - 1) = 0 := by
  have hn_add : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hsum : diagVec e (n - 1) = 0 := by
    unfold diagVec
    have heq : (∑ i : Fin n, if i.val ≤ n - 1 then e.1 i else 0) = ∑ i : Fin n, e.1 i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hle : i.val ≤ n - 1 := Nat.le_pred_of_lt i.isLt
      simp [hle]
    rw [heq, e.2.2]
  unfold diagLength
  rw [hsum]
  simp [vec3Norm]

/-! ## 2. Hopf Surjection `ℂP¹ ↠ S²`, `SU(2) ↠ SO(3)`, and Hopf–Kempf–Ness Bijection -/

/-- Surjectivity of the Hopf projection `hopfSphere : CP1 → S² ⊂ ℝ³`. -/
theorem hopf_sphere_surjective (x y z : ℝ) (hsph : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ∃ p : CP1, hopfSphere p = (x, y, z) := by
  by_cases hz : 1 + z = 0
  · have hz1 : z = -1 := by linarith
    have hxy : x ^ 2 + y ^ 2 = 0 := by nlinarith [hsph, hz1]
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, hxy]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, hxy]
    refine ⟨cp1South, ?_⟩
    rw [hopf_sphere_cp1_south, hx0, hy0, hz1]
  · refine ⟨cp1Affine (InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.invStereo x y z), ?_⟩
    rw [hopf_sphere_cp1_affine_eq_stereo_s2]
    exact InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2_invStereo hsph hz

/-- Injectivity of `hopfSphere : CP1 → ℝ³`. -/
theorem hopf_sphere_injective : Function.Injective hopfSphere := by
  intro p₁ p₂ h
  rcases cp1_cases p₁ with ⟨z₁, rfl⟩ | rfl <;> rcases cp1_cases p₂ with ⟨z₂, rfl⟩ | rfl
  · rw [hopf_sphere_cp1_affine_eq_stereo_s2, hopf_sphere_cp1_affine_eq_stereo_s2] at h
    have hz1 := congrArg (fun q : ℝ × ℝ × ℝ =>
      InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.invStereo q.1 q.2.1 q.2.2) h
    rw [InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.invStereo_stereoS2,
      InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.invStereo_stereoS2] at hz1
    rw [hz1]
  · rw [hopf_sphere_cp1_affine_eq_stereo_s2, hopf_sphere_cp1_south] at h
    have hz := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    dsimp only [InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2] at hz
    have hpos : 0 < 1 + Complex.normSq z₁ :=
      InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.one_add_normSq_pos z₁
    have hne : 1 + Complex.normSq z₁ ≠ 0 := hpos.ne'
    have hcontr : (1 : ℝ) = -1 := by
      field_simp [hne] at hz
      linarith
    norm_num at hcontr
  · rw [hopf_sphere_cp1_south, hopf_sphere_cp1_affine_eq_stereo_s2] at h
    have hz := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    dsimp only [InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.stereoS2] at hz
    have hpos : 0 < 1 + Complex.normSq z₂ :=
      InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge.one_add_normSq_pos z₂
    have hne : 1 + Complex.normSq z₂ ≠ 0 := hpos.ne'
    have hcontr : (1 : ℝ) = -1 := by
      field_simp [hne] at hz
      linarith
    norm_num at hcontr
  · rfl

/-- Explicit `3 × 3` rotation matrix induced by `(a_r + i a_i, b_r + i b_i)` with norm `1`. -/
def su2ParamsToMat3 (ar ai br bi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![ar ^ 2 - ai ^ 2 - br ^ 2 + bi ^ 2, 2 * (ar * ai + br * bi), -2 * (ar * br - ai * bi)],
    ![-2 * (ar * ai - br * bi), ar ^ 2 - ai ^ 2 + br ^ 2 - bi ^ 2, 2 * (ar * bi + ai * br)],
    ![2 * (ar * br + ai * bi), -2 * (ar * bi - ai * br), ar ^ 2 + ai ^ 2 - br ^ 2 - bi ^ 2]]

private theorem su2ParamsToMat3_orthog {ar ai br bi : ℝ}
    (hn : ar ^ 2 + ai ^ 2 + br ^ 2 + bi ^ 2 = 1) :
    (su2ParamsToMat3 ar ai br bi)ᵀ * su2ParamsToMat3 ar ai br bi = 1 := by
  have hn2 : (ar ^ 2 + ai ^ 2 + br ^ 2 + bi ^ 2) ^ 2 = 1 := by rw [hn, one_pow]
  ring_nf at hn2
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_three] <;>
    simp only [Matrix.transpose_apply] <;>
    simp [su2ParamsToMat3] <;>
    ring_nf <;>
    linarith [hn2]

private theorem su2ParamsToMat3_det {ar ai br bi : ℝ}
    (hn : ar ^ 2 + ai ^ 2 + br ^ 2 + bi ^ 2 = 1) :
    (su2ParamsToMat3 ar ai br bi).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [su2ParamsToMat3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : (ar ^ 2 + ai ^ 2 + br ^ 2 + bi ^ 2) ^ 3 = 1 := by rw [hn, one_pow]
  linarith [hsq]

private theorem su2_normSq_sum_coords (g : SU2) :
    (g.1 0 0).re ^ 2 + (g.1 0 0).im ^ 2 + (g.1 0 1).re ^ 2 + (g.1 0 1).im ^ 2 = 1 := by
  have hn := (su2_entries_form g).2.2
  rw [Complex.normSq_apply, Complex.normSq_apply] at hn
  linarith

/-- Double-cover group homomorphism `SU(2) →* SO(3)`. -/
def su2ToSO3 : SU2 →* SO3 where
  toFun g := ⟨su2ParamsToMat3 (g.1 0 0).re (g.1 0 0).im (g.1 0 1).re (g.1 0 1).im,
    su2ParamsToMat3_orthog (su2_normSq_sum_coords g),
    su2ParamsToMat3_det (su2_normSq_sum_coords g)⟩
  map_one' := by
    apply Subtype.ext
    have h100 : ((1 : SU2).1 0 0) = 1 := rfl
    have h101 : ((1 : SU2).1 0 1) = 0 := rfl
    have hso1 : (1 : SO3).1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
    rw [hso1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2ParamsToMat3, h100, h101]
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    ext i j
    have hg₂ := su2_entries_form g₂
    have h00 : ((g₁ * g₂).1 0 0) = g₁.1 0 0 * g₂.1 0 0 - g₁.1 0 1 * star (g₂.1 0 1) := by
      change (g₁.1 * g₂.1) 0 0 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hg₂.1]
      ring
    have h01 : ((g₁ * g₂).1 0 1) = g₁.1 0 0 * g₂.1 0 1 + g₁.1 0 1 * star (g₂.1 0 0) := by
      change (g₁.1 * g₂.1) 0 1 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hg₂.2.1]
    have hre00 : ((g₁ * g₂).1 0 0).re =
        (g₁.1 0 0).re * (g₂.1 0 0).re - (g₁.1 0 0).im * (g₂.1 0 0).im -
          (g₁.1 0 1).re * (g₂.1 0 1).re - (g₁.1 0 1).im * (g₂.1 0 1).im := by
      rw [h00]
      simp [Complex.mul_re]
      ring
    have him00 : ((g₁ * g₂).1 0 0).im =
        (g₁.1 0 0).re * (g₂.1 0 0).im + (g₁.1 0 0).im * (g₂.1 0 0).re +
          (g₁.1 0 1).re * (g₂.1 0 1).im - (g₁.1 0 1).im * (g₂.1 0 1).re := by
      rw [h00]
      simp [Complex.mul_im]
      ring
    have hre01 : ((g₁ * g₂).1 0 1).re =
        (g₁.1 0 0).re * (g₂.1 0 1).re - (g₁.1 0 0).im * (g₂.1 0 1).im +
          (g₁.1 0 1).re * (g₂.1 0 0).re + (g₁.1 0 1).im * (g₂.1 0 0).im := by
      rw [h01]
      simp [Complex.mul_re]
      ring
    have him01 : ((g₁ * g₂).1 0 1).im =
        (g₁.1 0 0).re * (g₂.1 0 1).im + (g₁.1 0 0).im * (g₂.1 0 1).re -
          (g₁.1 0 1).re * (g₂.1 0 0).im + (g₁.1 0 1).im * (g₂.1 0 0).re := by
      rw [h01]
      simp [Complex.mul_im]
      ring
    change su2ParamsToMat3 ((g₁ * g₂).1 0 0).re ((g₁ * g₂).1 0 0).im
        ((g₁ * g₂).1 0 1).re ((g₁ * g₂).1 0 1).im i j =
      (su2ParamsToMat3 (g₁.1 0 0).re (g₁.1 0 0).im (g₁.1 0 1).re (g₁.1 0 1).im *
        su2ParamsToMat3 (g₂.1 0 0).re (g₂.1 0 0).im (g₂.1 0 1).re (g₂.1 0 1).im) i j
    rw [hre00, him00, hre01, him01]
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.mul_apply, Fin.sum_univ_three]
        simp [su2ParamsToMat3]
        ring

private theorem so3_row_cross_eq {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQT : Q * Qᵀ = 1) (hdet : Q.det = 1) :
    Q 0 0 = Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1 ∧
      Q 0 1 = Q 1 2 * Q 2 0 - Q 1 0 * Q 2 2 ∧
      Q 0 2 = Q 1 0 * Q 2 1 - Q 1 1 * Q 2 0 := by
  have hrr : ∀ a b : Fin 3,
      Q a 0 * Q b 0 + Q a 1 * Q b 1 + Q a 2 * Q b 2 = if a = b then 1 else 0 := by
    intro a b
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) hQT
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using h
  have h00 := hrr 0 0
  have h11 := hrr 1 1
  have h22 := hrr 2 2
  have h01 := hrr 0 1
  have h02 := hrr 0 2
  have h12 := hrr 1 2
  simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide] at h00 h11 h22 h01 h02 h12
  rw [Matrix.det_fin_three] at hdet
  let w0 : ℝ := Q 1 1 * Q 2 2 - Q 1 2 * Q 2 1
  let w1 : ℝ := Q 1 2 * Q 2 0 - Q 1 0 * Q 2 2
  let w2 : ℝ := Q 1 0 * Q 2 1 - Q 1 1 * Q 2 0
  have hw_norm : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = 1 := by
    have hlag : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 =
        (Q 1 0 ^ 2 + Q 1 1 ^ 2 + Q 1 2 ^ 2) * (Q 2 0 ^ 2 + Q 2 1 ^ 2 + Q 2 2 ^ 2) -
          (Q 1 0 * Q 2 0 + Q 1 1 * Q 2 1 + Q 1 2 * Q 2 2) ^ 2 := by
      dsimp only [w0, w1, w2]
      ring
    rw [hlag]
    have h11' : Q 1 0 ^ 2 + Q 1 1 ^ 2 + Q 1 2 ^ 2 = 1 := by linarith [h11]
    have h22' : Q 2 0 ^ 2 + Q 2 1 ^ 2 + Q 2 2 ^ 2 = 1 := by linarith [h22]
    have h12' : Q 1 0 * Q 2 0 + Q 1 1 * Q 2 1 + Q 1 2 * Q 2 2 = 0 := by linarith [h12]
    rw [h11', h22', h12']
    norm_num
  have hdot : Q 0 0 * w0 + Q 0 1 * w1 + Q 0 2 * w2 = 1 := by
    dsimp only [w0, w1, w2]
    linarith [hdet]
  have hdiff : (w0 - Q 0 0) ^ 2 + (w1 - Q 0 1) ^ 2 + (w2 - Q 0 2) ^ 2 = 0 := by
    linarith [hw_norm, h00, hdot]
  have hw0 : w0 = Q 0 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith [hdiff, sq_nonneg (w0 - Q 0 0), sq_nonneg (w1 - Q 0 1), sq_nonneg (w2 - Q 0 2)]))
  have hw1 : w1 = Q 0 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith [hdiff, sq_nonneg (w0 - Q 0 0), sq_nonneg (w1 - Q 0 1), sq_nonneg (w2 - Q 0 2)]))
  have hw2 : w2 = Q 0 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith [hdiff, sq_nonneg (w0 - Q 0 0), sq_nonneg (w1 - Q 0 1), sq_nonneg (w2 - Q 0 2)]))
  exact ⟨hw0.symm, hw1.symm, hw2.symm⟩

private theorem so3_all_cofactors (Q : SO3) :
    (Q.1 0 0 = Q.1 1 1 * Q.1 2 2 - Q.1 1 2 * Q.1 2 1 ∧
     Q.1 0 1 = Q.1 1 2 * Q.1 2 0 - Q.1 1 0 * Q.1 2 2 ∧
     Q.1 0 2 = Q.1 1 0 * Q.1 2 1 - Q.1 1 1 * Q.1 2 0) ∧
    (Q.1 1 0 = Q.1 2 1 * Q.1 0 2 - Q.1 2 2 * Q.1 0 1 ∧
     Q.1 1 1 = Q.1 2 2 * Q.1 0 0 - Q.1 2 0 * Q.1 0 2 ∧
     Q.1 1 2 = Q.1 2 0 * Q.1 0 1 - Q.1 2 1 * Q.1 0 0) ∧
    (Q.1 2 0 = Q.1 0 1 * Q.1 1 2 - Q.1 0 2 * Q.1 1 1 ∧
     Q.1 2 1 = Q.1 0 2 * Q.1 1 0 - Q.1 0 0 * Q.1 1 2 ∧
     Q.1 2 2 = Q.1 0 0 * Q.1 1 1 - Q.1 0 1 * Q.1 1 0) := by
  have hQT : Q.1 * Q.1ᵀ = 1 := so3_mul_transpose Q.2.1 Q.2.2
  have h0 := so3_row_cross_eq hQT Q.2.2
  let σ : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1],
    fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩
  let Q1 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => Q.1 (σ i) j
  have hQ1T : Q1 * Q1ᵀ = 1 := by
    ext a b
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M (σ a) (σ b)) hQT
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h
    simp only [Matrix.transpose_apply] at h ⊢
    simpa [Q1, Matrix.one_apply] using h
  have hQ1det : Q1.det = 1 := by
    rw [Matrix.det_fin_three]
    have hdet := Q.2.2
    rw [Matrix.det_fin_three] at hdet
    simp only [Q1, σ, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [hdet]
  have h1 := so3_row_cross_eq hQ1T hQ1det
  let Q2 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => Q1 (σ i) j
  have hQ2T : Q2 * Q2ᵀ = 1 := by
    ext a b
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M (σ a) (σ b)) hQ1T
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h
    simp only [Matrix.transpose_apply] at h ⊢
    simpa [Q2, Matrix.one_apply] using h
  have hQ2det : Q2.det = 1 := by
    rw [Matrix.det_fin_three]
    rw [Matrix.det_fin_three] at hQ1det
    simp only [Q2, σ, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith [hQ1det]
  have h2 := so3_row_cross_eq hQ2T hQ2det
  refine ⟨h0, ?_, ?_⟩
  · simpa [Q1, σ] using h1
  · simpa [Q2, Q1, σ] using h2

private def su2FromParams (ar ai br bi : ℝ)
    (hn : ar ^ 2 + ai ^ 2 + br ^ 2 + bi ^ 2 = 1) : SU2 :=
  ⟨!![⟨ar, ai⟩, ⟨br, bi⟩; -⟨br, -bi⟩, ⟨ar, -ai⟩],
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        · apply Complex.ext <;>
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
              Complex.mul_re, Complex.mul_im] <;>
            linarith [hn],
    by
      rw [Matrix.det_fin_two]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith [hn]⟩

private theorem su2ToSO3_surjective_case0 (Q : SO3)
    (h0 : 1 ≤ 1 + Q.1 0 0 + Q.1 1 1 + Q.1 2 2) :
    ∃ g : SU2, su2ToSO3 g = Q := by
  have hQT : Q.1 * Q.1ᵀ = 1 := so3_mul_transpose Q.2.1 Q.2.2
  have hTQ : Q.1ᵀ * Q.1 = 1 := Q.2.1
  have hr : ∀ a b : Fin 3,
      Q.1 a 0 * Q.1 b 0 + Q.1 a 1 * Q.1 b 1 + Q.1 a 2 * Q.1 b 2 = if a = b then 1 else 0 := by
    intro a b
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) hQT
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] using h
  have hc : ∀ a b : Fin 3,
      Q.1 0 a * Q.1 0 b + Q.1 1 a * Q.1 1 b + Q.1 2 a * Q.1 2 b = if a = b then 1 else 0 := by
    intro a b
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) hTQ
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] using h
  have hr00 := hr 0 0
  have hr11 := hr 1 1
  have hr22 := hr 2 2
  have hr01 := hr 0 1
  have hr02 := hr 0 2
  have hr12 := hr 1 2
  have hc00 := hc 0 0
  have hc11 := hc 1 1
  have hc22 := hc 2 2
  have hc01 := hc 0 1
  have hc02 := hc 0 2
  have hc12 := hc 1 2
  simp only [↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
    at hr00 hr11 hr22 hr01 hr02 hr12 hc00 hc11 hc22 hc01 hc02 hc12
  have hcof := so3_all_cofactors Q
  have hcof00 := hcof.1.1
  have hcof01 := hcof.1.2.1
  have hcof02 := hcof.1.2.2
  have hcof10 := hcof.2.1.1
  have hcof11 := hcof.2.1.2.1
  have hcof12 := hcof.2.1.2.2
  have hcof20 := hcof.2.2.1
  have hcof21 := hcof.2.2.2.1
  have hcof22 := hcof.2.2.2.2
  ring_nf at hr00 hr11 hr22 hr01 hr02 hr12 hc00 hc11 hc22 hc01 hc02 hc12 hcof00 hcof01 hcof02 hcof10 hcof11 hcof12 hcof20 hcof21 hcof22
  let s0 : ℝ := 1 + Q.1 0 0 + Q.1 1 1 + Q.1 2 2
  have hpos : 0 < s0 := by dsimp [s0]; linarith [h0]
  let ar : ℝ := Real.sqrt s0 / 2
  have har_ne : ar ≠ 0 := by dsimp only [ar]; positivity
  have har4 : 4 * ar ^ 2 = s0 := by
    dsimp only [ar]; rw [div_pow, Real.sq_sqrt hpos.le]; ring
  have har2 : ar ^ 2 = s0 / 4 := by linarith [har4]
  let ai : ℝ := (Q.1 0 1 - Q.1 1 0) / (4 * ar)
  let br : ℝ := (Q.1 2 0 - Q.1 0 2) / (4 * ar)
  let bi : ℝ := (Q.1 1 2 - Q.1 2 1) / (4 * ar)
  have hn : ar ^ 2 + ai ^ 2 + br ^ 2 + bi ^ 2 = 1 := by
    dsimp only [ai, br, bi]
    field_simp [har_ne]
    ring_nf
    rw [show ar ^ 4 = (ar ^ 2) ^ 2 by ring, har2]
    dsimp only [s0]
    ring_nf
    linarith [hr00, hr11, hr22, hcof00, hcof11, hcof22]
  refine ⟨su2FromParams ar ai br bi hn, ?_⟩
  apply Subtype.ext
  change su2ParamsToMat3 ar ai br bi = Q.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [su2ParamsToMat3, ai, br, bi]
      field_simp [har_ne]
      ring_nf
      try rw [show ar ^ 4 = (ar ^ 2) ^ 2 by ring]
      rw [har2]
      dsimp only [s0]
      ring_nf
      linarith [hr00, hr11, hr22, hr01, hr02, hr12, hc00, hc11, hc22, hc01, hc02, hc12,
        hcof00, hcof01, hcof02, hcof10, hcof11, hcof12, hcof20, hcof21, hcof22]

private def su2I : SU2 := su2FromParams 0 0 0 1 (by norm_num)
private def su2J : SU2 := su2FromParams 0 0 1 0 (by norm_num)
private def su2K : SU2 := su2FromParams 0 1 0 0 (by norm_num)

private theorem su2ToSO3_I : (su2ToSO3 su2I).1 = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  have h : (su2ToSO3 su2I).1 =
      su2ParamsToMat3 (su2I.1 0 0).re (su2I.1 0 0).im (su2I.1 0 1).re (su2I.1 0 1).im := rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2I, su2FromParams, su2ParamsToMat3]

private theorem su2ToSO3_J : (su2ToSO3 su2J).1 = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := by
  have h : (su2ToSO3 su2J).1 =
      su2ParamsToMat3 (su2J.1 0 0).re (su2J.1 0 0).im (su2J.1 0 1).re (su2J.1 0 1).im := rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2J, su2FromParams, su2ParamsToMat3]

private theorem su2ToSO3_K : (su2ToSO3 su2K).1 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  have h : (su2ToSO3 su2K).1 =
      su2ParamsToMat3 (su2K.1 0 0).re (su2K.1 0 0).im (su2K.1 0 1).re (su2K.1 0 1).im := rfl
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2K, su2FromParams, su2ParamsToMat3]

/-- Surjectivity of `su2ToSO3 : SU2 →* SO3` via Shepperd's 4-chart extraction. -/
theorem su2_to_so3_surjective : Function.Surjective su2ToSO3 := by
  intro Q
  let s0 : ℝ := 1 + Q.1 0 0 + Q.1 1 1 + Q.1 2 2
  let s1 : ℝ := 1 + Q.1 0 0 - Q.1 1 1 - Q.1 2 2
  let s2 : ℝ := 1 - Q.1 0 0 + Q.1 1 1 - Q.1 2 2
  let s3 : ℝ := 1 - Q.1 0 0 - Q.1 1 1 + Q.1 2 2
  have hs_sum : s0 + s1 + s2 + s3 = 4 := by dsimp [s0, s1, s2, s3]; ring
  have hmax : 1 ≤ s0 ∨ 1 ≤ s1 ∨ 1 ≤ s2 ∨ 1 ≤ s3 := by
    by_contra h
    push Not at h
    linarith [h.1, h.2.1, h.2.2.1, h.2.2.2, hs_sum]
  rcases hmax with h0 | h1 | h2 | h3
  · exact su2ToSO3_surjective_case0 Q h0
  · have hQ1 : 1 ≤ 1 + ((su2ToSO3 su2I)⁻¹ * Q).1 0 0 + ((su2ToSO3 su2I)⁻¹ * Q).1 1 1 +
        ((su2ToSO3 su2I)⁻¹ * Q).1 2 2 := by
      have hm : ((su2ToSO3 su2I)⁻¹ * Q).1 = (su2ToSO3 su2I).1ᵀ * Q.1 := rfl
      rw [hm, su2ToSO3_I]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply]
      dsimp [s1] at h1
      linarith
    obtain ⟨g, hg⟩ := su2ToSO3_surjective_case0 ((su2ToSO3 su2I)⁻¹ * Q) hQ1
    refine ⟨su2I * g, ?_⟩
    rw [map_mul, hg, mul_inv_cancel_left]
  · have hQ2 : 1 ≤ 1 + ((su2ToSO3 su2J)⁻¹ * Q).1 0 0 + ((su2ToSO3 su2J)⁻¹ * Q).1 1 1 +
        ((su2ToSO3 su2J)⁻¹ * Q).1 2 2 := by
      have hm : ((su2ToSO3 su2J)⁻¹ * Q).1 = (su2ToSO3 su2J).1ᵀ * Q.1 := rfl
      rw [hm, su2ToSO3_J]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply]
      dsimp [s2] at h2
      linarith
    obtain ⟨g, hg⟩ := su2ToSO3_surjective_case0 ((su2ToSO3 su2J)⁻¹ * Q) hQ2
    refine ⟨su2J * g, ?_⟩
    rw [map_mul, hg, mul_inv_cancel_left]
  · have hQ3 : 1 ≤ 1 + ((su2ToSO3 su2K)⁻¹ * Q).1 0 0 + ((su2ToSO3 su2K)⁻¹ * Q).1 1 1 +
        ((su2ToSO3 su2K)⁻¹ * Q).1 2 2 := by
      have hm : ((su2ToSO3 su2K)⁻¹ * Q).1 = (su2ToSO3 su2K).1ᵀ * Q.1 := rfl
      rw [hm, su2ToSO3_K]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.of_apply]
      dsimp [s3] at h3
      linarith
    obtain ⟨g, hg⟩ := su2ToSO3_surjective_case0 ((su2ToSO3 su2K)⁻¹ * Q) hQ3
    refine ⟨su2K * g, ?_⟩
    rw [map_mul, hg, mul_inv_cancel_left]

private theorem hopfVec_su2ActVec (g : SU2) (w : ℂ × ℂ) :
    toVec3 (hopfVec (sl2ActVec (su2ToSL2 g) w)) =
      (su2ToSO3 g).1.mulVec (toVec3 (hopfVec w)) := by
  have hg := su2_entries_form g
  change toVec3 (hopfVec (sl2ActVec ⟨g.1, g.2.2⟩ w)) =
    (su2ParamsToMat3 (g.1 0 0).re (g.1 0 0).im (g.1 0 1).re (g.1 0 1).im).mulVec
      (toVec3 (hopfVec w))
  ext i
  fin_cases i <;>
    · simp [toVec3, hopfVec, sl2ActVec, su2ParamsToMat3, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hg.1, hg.2.1, Complex.normSq_apply]
      ring

theorem su2_to_so3_hopf_sphere (g : SU2) (p : CP1) :
    toVec3 (hopfSphere (g • p)) = (su2ToSO3 g).1.mulVec (toVec3 (hopfSphere p)) := by
  induction p using Quotient.inductionOn with
  | h w =>
    have hnorm_w : Complex.normSq (sl2ActVec (su2ToSL2 g) w.1).1 +
        Complex.normSq (sl2ActVec (su2ToSL2 g) w.1).2 =
        Complex.normSq w.1.1 + Complex.normSq w.1.2 := by
      have hg := su2_entries_form g
      have hnorm := su2_normSq_sum_coords g
      have h10re : (g.1 1 0).re = -(g.1 0 1).re := by rw [hg.1]; simp
      have h10im : (g.1 1 0).im = (g.1 0 1).im := by rw [hg.1]; simp
      have h11re : (g.1 1 1).re = (g.1 0 0).re := by rw [hg.2.1]; simp
      have h11im : (g.1 1 1).im = -(g.1 0 0).im := by rw [hg.2.1]; simp
      change Complex.normSq (sl2ActVec ⟨g.1, g.2.2⟩ w.1).1 +
          Complex.normSq (sl2ActVec ⟨g.1, g.2.2⟩ w.1).2 =
        Complex.normSq w.1.1 + Complex.normSq w.1.2
      simp only [sl2ActVec, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, h10re, h10im, h11re, h11im]
      calc
        ((g.1 0 0).re * w.1.1.re - (g.1 0 0).im * w.1.1.im +
              ((g.1 0 1).re * w.1.2.re - (g.1 0 1).im * w.1.2.im)) *
            ((g.1 0 0).re * w.1.1.re - (g.1 0 0).im * w.1.1.im +
              ((g.1 0 1).re * w.1.2.re - (g.1 0 1).im * w.1.2.im)) +
          ((g.1 0 0).re * w.1.1.im + (g.1 0 0).im * w.1.1.re +
              ((g.1 0 1).re * w.1.2.im + (g.1 0 1).im * w.1.2.re)) *
            ((g.1 0 0).re * w.1.1.im + (g.1 0 0).im * w.1.1.re +
              ((g.1 0 1).re * w.1.2.im + (g.1 0 1).im * w.1.2.re)) +
          ((-(g.1 0 1).re * w.1.1.re - (g.1 0 1).im * w.1.1.im +
              ((g.1 0 0).re * w.1.2.re - -(g.1 0 0).im * w.1.2.im)) *
            (-(g.1 0 1).re * w.1.1.re - (g.1 0 1).im * w.1.1.im +
              ((g.1 0 0).re * w.1.2.re - -(g.1 0 0).im * w.1.2.im)) +
            (-(g.1 0 1).re * w.1.1.im + (g.1 0 1).im * w.1.1.re +
              ((g.1 0 0).re * w.1.2.im + -(g.1 0 0).im * w.1.2.re)) *
            (-(g.1 0 1).re * w.1.1.im + (g.1 0 1).im * w.1.1.re +
              ((g.1 0 0).re * w.1.2.im + -(g.1 0 0).im * w.1.2.re)))
        = ((g.1 0 0).re ^ 2 + (g.1 0 0).im ^ 2 + (g.1 0 1).re ^ 2 + (g.1 0 1).im ^ 2) *
            (w.1.1.re * w.1.1.re + w.1.1.im * w.1.1.im +
              (w.1.2.re * w.1.2.re + w.1.2.im * w.1.2.im)) := by ring
        _ = w.1.1.re * w.1.1.re + w.1.1.im * w.1.1.im +
              (w.1.2.re * w.1.2.re + w.1.2.im * w.1.2.im) := by
            rw [hnorm, one_mul]
    let denom := Complex.normSq w.1.1 + Complex.normSq w.1.2
    have hv := hopfVec_su2ActVec g w.1
    change toVec3 (hopfSphere (Quotient.mk projPairSetoid (sl2ActNonzero (su2ToSL2 g) w))) =
      (su2ToSO3 g).1.mulVec (toVec3 (hopfSphere (Quotient.mk projPairSetoid w)))
    have hlhs : toVec3 (hopfSphere (Quotient.mk projPairSetoid (sl2ActNonzero (su2ToSL2 g) w))) =
        denom⁻¹ • toVec3 (hopfVec (sl2ActVec (su2ToSL2 g) w.1)) := by
      ext i
      fin_cases i <;>
        simp [hopfSphere, sl2ActNonzero, toVec3, denom, hnorm_w, div_eq_inv_mul]
    have hrhs : toVec3 (hopfSphere (Quotient.mk projPairSetoid w)) =
        denom⁻¹ • toVec3 (hopfVec w.1) := by
      ext i
      fin_cases i <;>
        simp [hopfSphere, toVec3, denom, div_eq_inv_mul]
    rw [hlhs, hrhs, hv, Matrix.mulVec_smul]

/-- Zero-moment `SU(2)` level set for weighted `ℂP¹` tuples. -/
def WeightedZeroTuple (n : ℕ) (r : Fin n → ℝ) : Type :=
  { w : Fin n → CP1 // ∑ i : Fin n, r i • hopfSphere (w i) = 0 }

theorem weighted_zero_tuple_iff_prod_moment_zero {n : ℕ} (w : Fin n → CP1) :
    (∑ i : Fin n, (1 : ℝ) • hopfSphere (w i) = 0) ↔
      prodMomentMap (⟨Multiset.ofList (List.ofFn w), by simp⟩ : RootMultiset n) = 0 := by
  rw [prod_moment_map_of_tuple]
  simp only [one_smul]

instance (n : ℕ) (r : Fin n → ℝ) : MulAction SU2 (WeightedZeroTuple n r) where
  smul g w := ⟨fun i => g • w.1 i, by
    have hsum : toVec3 (∑ i : Fin n, r i • hopfSphere (g • w.1 i)) = 0 := by
      rw [to_vec3_sum]
      have hpt : ∀ i : Fin n,
          toVec3 (r i • hopfSphere (g • w.1 i)) =
            (su2ToSO3 g).1.mulVec (toVec3 (r i • hopfSphere (w.1 i))) := by
        intro i
        rw [to_vec3_smul, su2_to_so3_hopf_sphere, to_vec3_smul, Matrix.mulVec_smul]
      simp_rw [hpt, ← Matrix.mulVec_sum, ← to_vec3_sum, w.2, to_vec3_zero, Matrix.mulVec_zero]
    rw [← of_vec3_to_vec3 (∑ i : Fin n, r i • hopfSphere (g • w.1 i)), hsum]
    rfl⟩
  one_smul w := by
    apply Subtype.ext
    ext i
    exact one_smul SU2 (w.1 i)
  mul_smul g₁ g₂ w := by
    apply Subtype.ext
    ext i
    exact mul_smul g₁ g₂ (w.1 i)

/-- **Hopf–Kempf–Ness Correspondence**:
For positive edge lengths `∀ i, 0 < r i`, the symplectic `SU(2)` quotient of the weighted
product moment-zero locus is canonically equivalent to the `SO(3)` polygon moduli space. -/
def hopfKempfNessQuotientEquiv {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) :
    Quotient (MulAction.orbitRel SU2 (WeightedZeroTuple n r)) ≃
      Quotient (MulAction.orbitRel SO3 (ClosedPolygon n r)) := by
  let fwd : WeightedZeroTuple n r → ClosedPolygon n r := fun w =>
    ⟨fun i => toVec3 (r i • hopfSphere (w.1 i)),
      fun i => by
        dsimp only
        rw [to_vec3_smul, vec3_norm_smul (r i) (hr i).le]
        have hu : vec3Norm (toVec3 (hopfSphere (w.1 i))) = 1 := by
          unfold vec3Norm
          have hdot : dotProduct (toVec3 (hopfSphere (w.1 i))) (toVec3 (hopfSphere (w.1 i))) = 1 := by
            simp only [toVec3, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, ← sq]
            exact hopf_sphere_unit (w.1 i)
          rw [hdot, Real.sqrt_one]
        rw [hu, mul_one],
      by rw [← to_vec3_sum, w.2, to_vec3_zero]⟩
  have hfwd_inj : Function.Injective fwd := by
    intro w₁ w₂ h
    apply Subtype.ext
    ext i
    have hi := congrFun (congrArg Subtype.val h) i
    dsimp only [fwd] at hi
    rw [to_vec3_smul, to_vec3_smul] at hi
    have hri : r i ≠ 0 := (hr i).ne'
    have hvec : toVec3 (hopfSphere (w₁.1 i)) = toVec3 (hopfSphere (w₂.1 i)) := by
      have h1 := congrArg (fun v : Vec3 => (r i)⁻¹ • v) hi
      simpa [smul_smul, hri] using h1
    have hsph : hopfSphere (w₁.1 i) = hopfSphere (w₂.1 i) := by
      rw [← of_vec3_to_vec3 (hopfSphere (w₁.1 i)), hvec, of_vec3_to_vec3]
    exact hopf_sphere_injective hsph
  have hfwd_surj : Function.Surjective fwd := by
    intro e
    have hunit : ∀ i : Fin n, ∃ p : CP1, r i • hopfSphere p = ofVec3 (e.1 i) := by
      intro i
      have hri : r i ≠ 0 := (hr i).ne'
      let v := (r i)⁻¹ • ofVec3 (e.1 i)
      have hsph : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1 := by
        have hnorm := e.2.1 i
        have hdot : e.1 i 0 ^ 2 + e.1 i 1 ^ 2 + e.1 i 2 ^ 2 = r i ^ 2 := by
          rw [← hnorm, vec3_norm_sq]
          simp only [dotProduct, Fin.sum_univ_three]
          ring
        dsimp only [v, ofVec3]
        simp only [Prod.smul_mk, smul_eq_mul]
        field_simp [hri]
        linarith
      obtain ⟨p, hp⟩ := hopf_sphere_surjective v.1 v.2.1 v.2.2 hsph
      refine ⟨p, ?_⟩
      rw [hp]
      dsimp only [v]
      rw [smul_smul, mul_inv_cancel₀ hri, one_smul]
    choose w hw using hunit
    refine ⟨⟨w, ?_⟩, ?_⟩
    · have hsum : toVec3 (∑ i : Fin n, r i • hopfSphere (w i)) = 0 := by
        rw [to_vec3_sum]
        simp_rw [hw, to_vec3_of_vec3]
        exact e.2.2
      rw [← of_vec3_to_vec3 (∑ i : Fin n, r i • hopfSphere (w i)), hsum]
      rfl
    · apply Subtype.ext
      ext i j
      dsimp only [fwd]
      rw [hw i, to_vec3_of_vec3]
  have hfwd_equiv : ∀ (g : SU2) (w : WeightedZeroTuple n r), fwd (g • w) = su2ToSO3 g • fwd w := by
    intro g w
    apply Subtype.ext
    ext i j
    change toVec3 (r i • hopfSphere (g • w.1 i)) j =
      ((su2ToSO3 g).1.mulVec (toVec3 (r i • hopfSphere (w.1 i)))) j
    rw [to_vec3_smul, su2_to_so3_hopf_sphere, to_vec3_smul, Matrix.mulVec_smul]
  refine Equiv.ofBijective
    (Quotient.map fwd (by
      rintro w₁ w₂ ⟨g, hg⟩
      change g • w₂ = w₁ at hg
      change (MulAction.orbitRel SO3 (ClosedPolygon n r)) (fwd w₁) (fwd w₂)
      refine ⟨su2ToSO3 g, ?_⟩
      change (su2ToSO3 g) • fwd w₂ = fwd w₁
      rw [← hfwd_equiv, hg]))
    ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | h w₁ =>
      induction q₂ using Quotient.inductionOn with
      | h w₂ =>
        obtain ⟨Q, hQ⟩ : (MulAction.orbitRel SO3 (ClosedPolygon n r)) (fwd w₁) (fwd w₂) :=
          Quotient.exact hq
        obtain ⟨g, rfl⟩ := su2_to_so3_surjective Q
        apply Quotient.sound
        refine ⟨g, hfwd_inj ?_⟩
        rw [hfwd_equiv]
        exact hQ
  · intro q
    induction q using Quotient.inductionOn with
    | h e =>
      obtain ⟨w, hw⟩ := hfwd_surj e
      refine ⟨Quotient.mk _ w, ?_⟩
      apply Quotient.sound
      rw [hw]

/-! ## 3. `PGL₂`-Invariant Cross-Ratio on `M_{0,5}` and Stasheff Pentagon on `Mbar_{0,5}` -/

/-- Four-point cross-ratio `((z₁ - z₃)(z₂ - z₄)) / ((z₁ - z₄)(z₂ - z₃))`. -/
def crossRatio (z₁ z₂ z₃ z₄ : ℂ) : ℂ :=
  ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))

/-- Fractional-linear action of `GL(2, ℂ)` on `ℂ`. -/
def mobiusGL2 (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (g.1 0 0 * z + g.1 0 1) / (g.1 1 0 * z + g.1 1 1)

private theorem mobiusGL2_diff (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (u v : ℂ)
    (hu : g.1 1 0 * u + g.1 1 1 ≠ 0) (hv : g.1 1 0 * v + g.1 1 1 ≠ 0) :
    mobiusGL2 g u - mobiusGL2 g v =
      (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) * (u - v) /
        ((g.1 1 0 * u + g.1 1 1) * (g.1 1 0 * v + g.1 1 1)) := by
  dsimp only [mobiusGL2]
  rw [div_sub_div _ _ hu hv, div_eq_div_iff (mul_ne_zero hu hv) (mul_ne_zero hu hv)]
  ring

/-- `PGL(2, ℂ)` invariance of the four-point cross-ratio. -/
theorem cross_ratio_pgl2_invariant (g : Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z₁ z₂ z₃ z₄ : ℂ)
    (hd₁ : g.1 1 0 * z₁ + g.1 1 1 ≠ 0)
    (hd₂ : g.1 1 0 * z₂ + g.1 1 1 ≠ 0)
    (hd₃ : g.1 1 0 * z₃ + g.1 1 1 ≠ 0)
    (hd₄ : g.1 1 0 * z₄ + g.1 1 1 ≠ 0)
    (h14 : z₁ - z₄ ≠ 0) (h23 : z₂ - z₃ ≠ 0) :
    crossRatio (mobiusGL2 g z₁) (mobiusGL2 g z₂) (mobiusGL2 g z₃) (mobiusGL2 g z₄) =
      crossRatio z₁ z₂ z₃ z₄ := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]
    exact g.det.ne_zero
  unfold crossRatio
  rw [mobiusGL2_diff g z₁ z₃ hd₁ hd₃, mobiusGL2_diff g z₂ z₄ hd₂ hd₄,
    mobiusGL2_diff g z₁ z₄ hd₁ hd₄, mobiusGL2_diff g z₂ z₃ hd₂ hd₃]
  field_simp [hd₁, hd₂, hd₃, hd₄, hdet, h14, h23]

/-- Dihedral affine chart of `M_{0,5}` avoiding the five boundary divisors. -/
def M05DihedralChart : Type :=
  { p : ℂ × ℂ // p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1 }

instance : Inhabited M05DihedralChart :=
  ⟨⟨(2, 3), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Five dihedral cross-ratio coordinates `(x, 1 - xy, y, (1 - y)/(1 - xy), (1 - x)/(1 - xy))`. -/
def dihedralCoord (p : M05DihedralChart) : ZMod 5 → ℂ
  | 0 => p.1.1
  | 1 => 1 - p.1.1 * p.1.2
  | 2 => p.1.2
  | 3 => (1 - p.1.2) / (1 - p.1.1 * p.1.2)
  | 4 => (1 - p.1.1) / (1 - p.1.1 * p.1.2)

/-- **Stasheff Pentagon Equations on `M_{0,5}`**:
For all `i ∈ ZMod 5`, `u_i + u_{i-1} * u_{i+1} = 1`. -/
theorem dihedral_coord_pentagon_eq (p : M05DihedralChart) (i : ZMod 5) :
    dihedralCoord p i + dihedralCoord p (i - 1) * dihedralCoord p (i + 1) = 1 := by
  have hden : 1 - p.1.1 * p.1.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm p.2.2.2.2.2)
  have hden' : 1 - p.1.2 * p.1.1 ≠ 0 := by rw [mul_comm]; exact hden
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    fin_cases i <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · rw [show (0 - 1 : ZMod 5) = 4 from rfl, show (0 + 1 : ZMod 5) = 1 from rfl]
    simp only [dihedralCoord]; field_simp [hden]; ring
  · rw [show (1 - 1 : ZMod 5) = 0 from rfl, show (1 + 1 : ZMod 5) = 2 from rfl]
    simp only [dihedralCoord]; field_simp [hden]; ring
  · rw [show (2 - 1 : ZMod 5) = 1 from rfl, show (2 + 1 : ZMod 5) = 3 from rfl]
    simp only [dihedralCoord]; field_simp [hden, hden']; ring
  · rw [show (3 - 1 : ZMod 5) = 2 from rfl, show (3 + 1 : ZMod 5) = 4 from rfl]
    simp only [dihedralCoord]; field_simp [hden, hden']; ring
  · rw [show (4 - 1 : ZMod 5) = 3 from rfl, show (4 + 1 : ZMod 5) = 0 from rfl]
    simp only [dihedralCoord]; field_simp [hden, hden']; ring

/-- Compactified real Stasheff pentagon `Mbar_{0,5}(ℝ)_+` via dihedral coordinates `u ∈ [0, 1]⁵`. -/
def Mbar05Pentagon : Type :=
  { u : ZMod 5 → ℝ // (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ (∀ i, u i + u (i - 1) * u (i + 1) = 1) }

instance : Inhabited Mbar05Pentagon :=
  ⟨⟨fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 1,
    fun i => by fin_cases i <;> norm_num,
    fun i => by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
        fin_cases i <;>
          first
          | exact Or.inl rfl
          | exact Or.inr (Or.inl rfl)
          | exact Or.inr (Or.inr (Or.inl rfl))
          | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · rw [show (0 - 1 : ZMod 5) = 4 from rfl, show (0 + 1 : ZMod 5) = 1 from rfl]; norm_num
      · rw [show (1 - 1 : ZMod 5) = 0 from rfl, show (1 + 1 : ZMod 5) = 2 from rfl]; norm_num
      · rw [show (2 - 1 : ZMod 5) = 1 from rfl, show (2 + 1 : ZMod 5) = 3 from rfl]; norm_num
      · rw [show (3 - 1 : ZMod 5) = 2 from rfl, show (3 + 1 : ZMod 5) = 4 from rfl]; norm_num
      · rw [show (4 - 1 : ZMod 5) = 3 from rfl, show (4 + 1 : ZMod 5) = 0 from rfl]; norm_num⟩⟩

/-- **Boundary-Stratum Degeneration on `Mbar_{0,5}`**:
On any boundary divisor `u_i = 0`, the adjacent dihedral coordinates lock to `1` and the
opposite pair satisfies `u_{i+2} + u_{i-2} = 1` (`Mbar_{0,4} ≃ ℝℙ¹`). -/
theorem mbar05_boundary_stratum (u : Mbar05Pentagon) (i : ZMod 5) (hi : u.1 i = 0) :
    u.1 (i - 1) = 1 ∧ u.1 (i + 1) = 1 ∧ u.1 (i + 2) + u.1 (i - 2) = 1 := by
  have hprev := u.2.2 (i - 1)
  have hnext := u.2.2 (i + 1)
  have hopp := u.2.2 (i + 2)
  have hi_prev : (i - 1) + 1 = i := by ring
  have hi_next : (i + 1) - 1 = i := by ring
  have hi_opp1 : (i + 2) - 1 = i + 1 := by ring
  have hi_opp2 : (i + 2) + 1 = i - 2 := by
    have h3 : (3 : ZMod 5) = -2 := rfl
    calc
      (i + 2) + 1 = i + 3 := by ring
      _ = i + (-2) := congrArg (i + ·) h3
      _ = i - 2 := by ring
  rw [hi_prev, hi, mul_zero, add_zero] at hprev
  rw [hi_next, hi, zero_mul, add_zero] at hnext
  rw [hi_opp1, hi_opp2, hnext, one_mul] at hopp
  exact ⟨hprev, hnext, hopp⟩

/-- Forgetful projection from `M05DihedralChart` to `ModuliM04BranchedCover.Punctured` (`M_{0,4}`). -/
def m05ForgetToM04 (p : M05DihedralChart) : InfoGeometry.Geometry.AnharmonicPunctures.Punctured :=
  ⟨p.1.1, p.2.1, p.2.2.1⟩

theorem m05_forget_to_m04_j_invariant_eq (p : M05DihedralChart) :
    InfoGeometry.Geometry.ModuliM04BranchedCover.jInvariant (m05ForgetToM04 p) =
      256 * (dihedralCoord p 0 ^ 2 - dihedralCoord p 0 + 1) ^ 3 /
        (dihedralCoord p 0 ^ 2 * (1 - dihedralCoord p 0) ^ 2) :=
  rfl

/-! ## 4. Mac Lane Associator Pentagon and Concrete Orthogonal `6j` Matrix Pentagon -/

/-- **Mac Lane Associator Pentagon on 4-Fold Tensor Spaces**:
The two associator paths from `((V₁ ⊗ V₂) ⊗ V₃) ⊗ V₄` to `V₁ ⊗ (V₂ ⊗ (V₃ ⊗ V₄))`
agree identically as linear equivalences over any commutative ring `R`. -/
theorem mac_lane_tensor_pentagon (R : Type*) [CommRing R]
    (V₁ V₂ V₃ V₄ : Type*)
    [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂]
    [AddCommGroup V₃] [Module R V₃]
    [AddCommGroup V₄] [Module R V₄] :
    (TensorProduct.assoc R (V₁ ⊗[R] V₂) V₃ V₄).trans
        (TensorProduct.assoc R V₁ V₂ (V₃ ⊗[R] V₄)) =
      ((TensorProduct.assoc R V₁ V₂ V₃).rTensor V₄).trans
        ((TensorProduct.assoc R V₁ (V₂ ⊗[R] V₃) V₄).trans
          ((TensorProduct.assoc R V₂ V₃ V₄).lTensor V₁)) :=
  LinearEquiv.toLinearMap_inj.mp <| TensorProduct.ext_fourfold fun _ _ _ _ => rfl

/-- First `2 × 2` orthogonal Racah `6j` recoupling block `F(1/2, 1/2, 1/2; 1/2)`. -/
def racahF1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 : ℝ) / 2, Real.sqrt 3 / 2;
     Real.sqrt 3 / 2, (1 : ℝ) / 2]

/-- Second `2 × 2` orthogonal Racah `6j` recoupling block `F(1/2, 1, 1/2; 1)`. -/
def racahF2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 : ℝ) / 3, 2 * Real.sqrt 2 / 3;
     2 * Real.sqrt 2 / 3, (1 : ℝ) / 3]

/-- Third `2 × 2` orthogonal Racah `6j` recoupling block `F(1/2, 1/2, 1; 1)`. -/
def racahF3 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1 / Real.sqrt 3, Real.sqrt 2 / Real.sqrt 3;
     Real.sqrt 2 / Real.sqrt 3, 1 / Real.sqrt 3]

theorem racah_f1_orthog : racahF1ᵀ * racahF1 = 1 ∧ racahF1 * racahF1 = 1 := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [racahF1, Matrix.mul_apply, Fin.sum_univ_two]
        linarith [hs3]

theorem racah_f2_orthog : racahF2ᵀ * racahF2 = 1 ∧ racahF2 * racahF2 = 1 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [racahF2, Matrix.mul_apply, Fin.sum_univ_two]
        linarith [hs2]

theorem racah_f3_orthog : racahF3ᵀ * racahF3 = 1 ∧ racahF3 * racahF3 = 1 := by
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [racahF3, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hs3_ne]
        linarith [hs2, hs3]

/-- First Biedenharn–Elliott `3 × 3` orthogonal recoupling move `(12)3 · 4 → 1(23) · 4`. -/
def racahMove1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![racahF1 0 0, racahF1 0 1, 0;
     racahF1 1 0, racahF1 1 1, 0;
     0, 0, 1]

/-- Second Biedenharn–Elliott `3 × 3` orthogonal recoupling move `1(23) · 4 → 1 · (23)4`. -/
def racahMove2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, racahF2 0 0, racahF2 0 1;
     0, racahF2 1 0, racahF2 1 1]

/-- Third Biedenharn–Elliott `3 × 3` orthogonal recoupling move `1 · (23)4 → 1 · 2(34)`. -/
def racahMove3 : Matrix (Fin 3) (Fin 3) ℝ := racahMove1

/-- Fourth Biedenharn–Elliott `3 × 3` orthogonal recoupling move `1 · 2(34) → (12)(34)`. -/
def racahMove4 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, racahF3 0 0, racahF3 0 1;
     1, 0, 0;
     0, racahF3 1 0, racahF3 1 1]

/-- Fifth Biedenharn–Elliott `3 × 3` orthogonal recoupling move `(12)(34) → ((12)3)4`. -/
def racahMove5 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, racahF3 0 0, racahF3 0 1;
     0, racahF3 1 0, racahF3 1 1]

theorem racah_moves_orthog :
    racahMove1ᵀ * racahMove1 = 1 ∧
    racahMove2ᵀ * racahMove2 = 1 ∧
    racahMove3ᵀ * racahMove3 = 1 ∧
    racahMove4ᵀ * racahMove4 = 1 ∧
    racahMove5ᵀ * racahMove5 = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [racahMove1, racahF1, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [hs3] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [racahMove2, racahF2, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [hs2] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [racahMove3, racahMove1, racahF1, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;> simp only [hs3] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [racahMove4, racahF3, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs3_ne] <;> ring_nf <;> simp only [hs2, hs3] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [racahMove5, racahF3, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs3_ne] <;> ring_nf <;> simp only [hs2, hs3] <;> ring

/-- **Biedenharn–Elliott Orthogonal Racah `6j` Matrix Pentagon Identity**:
The five non-identity orthogonal recoupling matrices built from the `2 × 2` orthogonal `6j`
blocks `racahF1`, `racahF2`, `racahF3` satisfy `M₅ M₄ M₃ M₂ M₁ = 1` (together with the `2 × 2`
identity `racahF1 * 1 * racahF1 * 1 * 1 = 1` in the `2`-dimensional multiplicity sector). -/
theorem biedenharn_elliott_racah_pentagon :
    racahF1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * racahF1 *
        (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧
      racahMove5 * racahMove4 * racahMove3 * racahMove2 * racahMove1 = 1 ∧
      racahMove1 ≠ 1 ∧ racahMove2 ≠ 1 ∧ racahMove3 ≠ 1 ∧
      racahMove4 ≠ 1 ∧ racahMove5 ≠ 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2]
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2x2 : racahF1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * racahF1 *
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
    exact racah_f1_orthog.2
  have h3x3 : racahMove5 * racahMove4 * racahMove3 * racahMove2 * racahMove1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, racahMove5, racahMove4,
        racahMove3, racahMove2, racahMove1, racahF1, racahF2, racahF3] <;>
      field_simp [hs3_ne] <;> ring_nf <;> simp only [hs2, hs3, hs2_3] <;> ring
  refine ⟨h2x2, h3x3, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
    norm_num [racahMove1, racahF1] at h00
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
    norm_num [racahMove2, racahF2] at h11
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
    norm_num [racahMove3, racahMove1, racahF1] at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
    norm_num [racahMove4] at h00
  · intro h
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
    simp only [racahMove5, racahF3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq] at h11
    have hsq : Real.sqrt 3 = -1 := by
      field_simp [hs3_ne] at h11
      linarith
    linarith [Real.sqrt_nonneg 3, hsq]

end InfoGeometry.PureMath.PolygonModuliPentagon
