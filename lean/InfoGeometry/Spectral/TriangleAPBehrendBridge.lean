/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import OAI.LinearAlgebra.SpectralBooks.TriangleAPDegeneration
import OAI.LinearAlgebra.SpectralBooks.TriangleAPFormat
import OAI.LinearAlgebra.SpectralBooks.RestrictionClosure
import OAI.LinearAlgebra.SpectralBooks.DiagonalProduct
import OAI.LinearAlgebra.SpectralBooks.DimensionLaw
import OAI.LinearAlgebra.SpectralBooks.Increment
import OAI.LinearAlgebra.SpectralBooks.IncrementLimit
import OAI.LinearAlgebra.SpectralBooks.IncrementEmbedding
import OAI.LinearAlgebra.SpectralBooks.IncrementFieldTransfer
import OAI.LinearAlgebra.SpectralBooks.IncrementMasks
import OAI.LinearAlgebra.SpectralBooks.MaskDiagonal
import OAI.LinearAlgebra.SpectralBooks.SpectralSpace
import OAI.LinearAlgebra.SpectralBooks.TensorGroupAdd
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.DiagonalEmbedding
import OAI.LinearAlgebra.SpectralBooks.TriangleWidth
import OAI.LinearAlgebra.SpectralBooks.RawLogPrice
import InfoGeometry.Geometry.PlanarMeanWidth
import InfoGeometry.Arithmetic.ERHArithmeticTensor.EuclideanArithmeticTensorTriangle
import InfoGeometry.Spectral.MatrixCutPrice

/-!
# Triangle AP / Behrend Sphere-Shell and Intersecting Submodularity Bridge

Connects:
1. The Behrend Euclidean sphere-shell 3-AP-free construction in `ℤ^d` (`behrendShell`,
   `IsThreeAPFree`, `behrendShell_isThreeAPFree`, `threeWire_apFree_collapse`).
2. The OAI spectral triangle-AP comparison (`diagonal_mem_triangleWireClosure`,
   `triangleDiagonal_value_le_wire`) and intersecting submodularity of placement
   diagonals (`placementDiagonal_intersectingSubmodular`,
   `placementDiagonal_diminishingIncrements`, `oai_triangleAP_spectral_comparison`),
   built directly over the in-scope compiling `OAI.LinearAlgebra.SpectralBooks`
   foundations (`TriangleAPDegeneration`, `DimensionLaw`, `IncrementLimit`,
   `IncrementFieldTransfer`, `SpectralSpace`).
3. Gaussian vs. planar mean width on the 3–4–5 triangle
   (`OAI.LinearAlgebra.SpectralBooks.meanWidth_triangle` vs.
   `InfoGeometry.Geometry.PlanarMeanWidth.meanWidth` / `tri345_meanWidth_eq_six`),
   `MatrixCutPrice.twoSitePrice`, and the per-bit cost reduction from `7` down to `6`.
-/

noncomputable section

namespace InfoGeometry.Spectral.TriangleAPBehrendBridge

open scoped BigOperators Classical NNReal
open OAI.LinearAlgebra.SpectralBooks
open InfoGeometry.Arithmetic.ERHArithmeticTensor
open InfoGeometry.Spectral.MatrixCutPrice

/-! ## 1. Behrend Sphere-Shell 3-AP-Free Construction in `ℤ^d` -/

/-- The Behrend Euclidean sphere shell of squared radius `R` in `ℤ^d`. -/
def behrendShell (d : ℕ) (R : ℤ) : Set (Fin d → ℤ) :=
  {x | ∑ i, x i ^ 2 = R}

/-- A subset `S` of an additive commutative monoid is 3-AP-free if every
three-term arithmetic progression `a + c = 2 • b` inside `S` is constant. -/
def IsThreeAPFree {α : Type*} [AddCommMonoid α] (S : Set α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 • b → a = b ∧ c = b

/-- Parallelogram identity for sums of squares on `Fin d → ℤ`. -/
theorem behrendShell_parallelogram (d : ℕ) (a c : Fin d → ℤ) :
    (∑ i, (a i + c i) ^ 2) + (∑ i, (a i - c i) ^ 2) =
      2 * (∑ i, a i ^ 2) + 2 * (∑ i, c i ^ 2) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Behrend Sphere-Shell Theorem**: every sphere shell `{x : Fin d → ℤ | ∑ i, x i ^ 2 = R}`
is 3-term arithmetic-progression-free. -/
theorem behrendShell_isThreeAPFree (d : ℕ) (R : ℤ) :
    IsThreeAPFree (behrendShell d R) := by
  intro a ha b hb c hc hAP
  have haR : ∑ i, a i ^ 2 = R := ha
  have hbR : ∑ i, b i ^ 2 = R := hb
  have hcR : ∑ i, c i ^ 2 = R := hc
  have hsum_eq : ∑ i, (a i + c i) ^ 2 = 4 * R := by
    have hcoord : ∀ i : Fin d, a i + c i = 2 * b i := by
      intro i
      have hi := congrFun hAP i
      simpa [two_nsmul] using hi
    calc
      ∑ i, (a i + c i) ^ 2 = ∑ i, (2 * b i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => by rw [hcoord i]
      _ = ∑ i, 4 * b i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => by ring
      _ = 4 * ∑ i, b i ^ 2 := by rw [← Finset.mul_sum]
      _ = 4 * R := by rw [hbR]
  have hdiff_zero : ∑ i, (a i - c i) ^ 2 = 0 := by
    have hpar := behrendShell_parallelogram d a c
    rw [hsum_eq, haR, hcR] at hpar
    linarith
  have hcoord_eq : ∀ i : Fin d, a i = c i := by
    intro i
    have hsq : (a i - c i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j - c j))).mp
        hdiff_zero i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hac : a = c := funext hcoord_eq
  have hab : a = b := by
    ext i
    have hi := congrFun hAP i
    have hci : c i = a i := (hcoord_eq i).symm
    simp only [Pi.add_apply, two_nsmul] at hi
    linarith
  exact ⟨hab, hac.symm.trans hab⟩

/-- **Finite 3-Wire AP-Free Label Collapse**: on any `IsThreeAPFree` subset `S`,
a three-wire corner labeling `(x, y, z)` with edge steps `y - x, z - y ∈ S` and
shortcut `z - x = 2 • d` (`d ∈ S`) collapses to `y - x = d` and `z - y = d`. -/
theorem threeWire_apFree_collapse {α : Type*} [AddCommGroup α] {S : Set α}
    (hS : IsThreeAPFree S) {x y z d : α}
    (hxy : y - x ∈ S) (hyz : z - y ∈ S) (hd : d ∈ S) (hxz : z - x = 2 • d) :
    y - x = d ∧ z - y = d ∧ y = x + d ∧ z = x + 2 • d := by
  have hsum : (y - x) + (z - y) = 2 • d := by
    calc
      (y - x) + (z - y) = z - x := by abel
      _ = 2 • d := hxz
  obtain ⟨h1, h2⟩ := hS (y - x) hxy d hd (z - y) hyz hsum
  have hy : y = x + d := eq_add_of_sub_eq' h1
  have hz : z = x + 2 • d := eq_add_of_sub_eq' hxz
  exact ⟨h1, h2, hy, hz⟩

/-- Specialization of `threeWire_apFree_collapse` to a Behrend sphere shell in `ℤ^d`. -/
theorem behrendShell_threeWire_collapse (d : ℕ) (R : ℤ)
    {x y z step : Fin d → ℤ}
    (hxy : y - x ∈ behrendShell d R)
    (hyz : z - y ∈ behrendShell d R)
    (hstep : step ∈ behrendShell d R)
    (hxz : z - x = 2 • step) :
    y - x = step ∧ z - y = step ∧ y = x + step ∧ z = x + 2 • step :=
  threeWire_apFree_collapse (behrendShell_isThreeAPFree d R) hxy hyz hstep hxz

/-- Concrete non-empty Behrend sphere shell witness `(1, 2), (2, 1) ∈ behrendShell 2 5`. -/
theorem behrendShell_two_five_witness :
    (![1, 2] : Fin 2 → ℤ) ∈ behrendShell 2 5 ∧
    (![2, 1] : Fin 2 → ℤ) ∈ behrendShell 2 5 := by
  refine ⟨?_, ?_⟩ <;> simp [behrendShell, Fin.sum_univ_two]

/-! ## 2. OAI Triangle-AP Comparison & Intersecting Submodularity Bridge -/

private theorem raw_restrict_by_read {I K : Type*} [Fintype I] [Field K]
    {X Y : SiteTensor.Raw.{0} I K} (g : ∀ i, X.Leg i → Y.Leg i)
    (hcoeff : ∀ x, X.coeff x = Y.coeff (fun i ↦ g i (x i))) : X.Restricts Y := by
  refine ⟨fun i x y ↦ if y = g i x then 1 else 0, fun x ↦ ?_⟩
  rw [hcoeff x]
  simp_rw [Fintype.prod_boole]
  have heq (y : ∀ i, Y.Leg i) : (∀ i, y i = g i (x i)) ↔ y = fun i ↦ g i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

private def twiceLabel {r : ℕ} (s : Fin r) : Fin (2 * r) := ⟨2 * s.val, by omega⟩
private def sumLabel {r : ℕ} (s t : Fin r) : Fin (2 * r) := ⟨s.val + t.val, by omega⟩

private def apProgression {r : ℕ} (a : Fin r × Fin r) :
    Fin (2 * r) × Fin (2 * r) × Fin (2 * r) :=
  (twiceLabel a.1, sumLabel a.1 a.2, twiceLabel a.2)

private def apReadPair {r : ℕ} (i : Fin 3) (a : Fin r × Fin r) : Fin (2 * r) × Fin (2 * r) :=
  triangleWireTerm (2 * r) (apProgression a) i

private theorem apProgression_weight {r : ℕ} (a : Fin r × Fin r) :
    let s := apProgression a
    (s.1.val : ℤ) - 2 * (s.2.1.val : ℤ) + (s.2.2.val : ℤ) = 0 := by
  simp [apProgression, twiceLabel, sumLabel]
  ring

private theorem coherent_of_apProgression {r : ℕ} (x : Fin 3 → Fin r × Fin r)
    (s : Fin (2 * r) × Fin (2 * r) × Fin (2 * r))
    (hread : (fun i ↦ apReadPair i (x i)) = triangleWireTerm (2 * r) s)
    (hAP : (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0) : ∀ i, x i = x 0 := by
  have h₀ : (twiceLabel (x 0).1, sumLabel (x 0).1 (x 0).2) = (s.1, s.2.1) := congrFun hread 0
  have h₁ : (sumLabel (x 1).1 (x 1).2, twiceLabel (x 1).2) = (s.2.1, s.2.2) := congrFun hread 1
  have h₂ : (twiceLabel (x 2).2, twiceLabel (x 2).1) = (s.2.2, s.1) := congrFun hread 2
  have first {a b c d : Fin (2 * r)} (h : (a, b) = (c, d)) : a.val = c.val :=
    congrArg (fun p ↦ p.1.val) h
  have second {a b c d : Fin (2 * r)} (h : (a, b) = (c, d)) : b.val = d.val :=
    congrArg (fun p ↦ p.2.val) h
  have h0a := first h₀
  have h0b := second h₀
  have h1a := first h₁
  have h1b := second h₁
  have h2a := first h₂
  have h2b := second h₂
  simp only [twiceLabel, sumLabel] at h0a h0b h1a h1b h2a h2b
  have hAP' : (s.1.val : ℤ) + (s.2.2.val : ℤ) = 2 * (s.2.1.val : ℤ) := by linarith [hAP]
  intro i
  fin_cases i
  · rfl
  · change x 1 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega
  · change x 2 = x 0
    apply Prod.ext <;> apply Fin.ext <;> omega

private theorem triangleAPTensor_eq_indicator (K : Type*) [Field K] (q : ℕ)
    (x : Fin 3 → Fin q × Fin q) :
    triangleAPTensor K q x = if ∃ s : Fin q × Fin q × Fin q, x = triangleWireTerm q s ∧
      (s.1.val : ℤ) - 2 * s.2.1.val + s.2.2.val = 0 then 1 else 0 := by
  unfold triangleAPTensor
  split_ifs with h
  · obtain ⟨s, hs, hp⟩ := h
    rw [Finset.sum_eq_single s]
    · simp [hs, hp]
    · intro t _ hts
      exact ite_eq_right fun hc ↦ hts (triangleWireTerm_injective q (hc.1.symm.trans hs))
    · simp
  · apply Finset.sum_eq_zero
    intro s _
    exact ite_eq_right fun hp ↦ h ⟨s, hp⟩

/-- The pair diagonal of size `r × r` is a local linear restriction of
`triangleAPTensor K (2 * r)`. -/
theorem diagonal_restricts_triangleAPTensor (K : Type*) [Field K] (r : ℕ) :
    Crossing.IsRestriction (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff
      (triangleAPTensor K (2 * r)) := by
  let Y : SiteTensor.Raw.{0} (Fin 3) K :=
    ⟨fun _ ↦ Fin (2 * r) × Fin (2 * r), fun _ ↦ inferInstance, triangleAPTensor K (2 * r)⟩
  apply raw_restrict_by_read (X := SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)) (Y := Y)
    apReadPair
  intro x
  change (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff x =
    triangleAPTensor K _ (fun i ↦ apReadPair i (x i))
  rw [SiteTensor.Raw.diagonal_coeff_at (0 : Fin 3) x, triangleAPTensor_eq_indicator]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨apProgression (x 0), funext (fun i ↦ congrArg (apReadPair i) (h i)),
      apProgression_weight _⟩
  · rintro ⟨s, hs, hp⟩
    exact coherent_of_apProgression x s hs hp

/-- The pair diagonal belongs to the restriction Zariski closure of the `2 * r` wire triangle. -/
theorem diagonal_mem_triangleWireClosure (K : Type*) [Field K] [Infinite K] (r : ℕ) :
    (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ∈
      affineZariskiClosure {Y | Crossing.IsRestriction Y
        (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r)))} :=
  mem_restrictionClosure_of_isRestriction (diagonal_restricts_triangleAPTensor K r)
    (triangleAPTensor_mem_restrictionClosure K (2 * r))

/-- Every ground-field spectral point values the common pair of labels at most
as highly as the three wires of twice the label dimension. -/
theorem triangleDiagonal_value_le_wire (K : Type*) [Field K] (r : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop)) :
    SiteTensor.coeffValue φ (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
      SiteTensor.coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r))) :=
  (φ.2.2.2.2.2 _ _ (show SiteTensor.ofCoeffs
      (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
      SiteTensor.ofCoeffs (triangleAPTensor K (2 * r)) from
        diagonal_restricts_triangleAPTensor K r)).trans
    (triangleAPTensor_value_le_wire K (2 * r) φ)

private theorem maskDiagonal_coeff_at {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (S : Finset I) {i₀ : I} (hi₀ : i₀ ∈ S) {α : Type} [Fintype α]
    (x : ∀ i, SiteTensor.MaskLeg S α i) :
    (SiteTensor.Raw.maskDiagonal K S α).coeff x =
      if ∀ (i : I) (hi : i ∈ S), x i hi = x i₀ hi₀ then 1 else 0 := by
  unfold SiteTensor.Raw.maskDiagonal Crossing.basisTensor
  dsimp only
  rw [Finset.sum_eq_single (x i₀ hi₀)]
  · simp only [funext_iff]
  · intro a _ hne
    exact ite_eq_right fun ha ↦ hne (congrFun (congrFun ha i₀) hi₀).symm
  · simp

private theorem maskDiagonal_ne_zero {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (S : Finset I) (hS : S.Nonempty) (α : Type) [Fintype α] [Nonempty α] :
    (SiteTensor.Raw.maskDiagonal K S α).coeff ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  let a : α := Classical.choice inferInstance
  intro hzero
  have h := congrFun hzero (fun _ _ ↦ a)
  change (SiteTensor.Raw.maskDiagonal K S α).coeff (fun _ _ ↦ a) = 0 at h
  exact one_ne_zero (by simpa only [maskDiagonal_coeff_at (K := K) S hi (fun _ _ ↦ a),
    implies_true, ite_true] using h)

private theorem maskDiagonal_restricts_of_embedding {I K : Type*} [Fintype I] [DecidableEq I]
    [Field K] (S : Finset I) (hS : S.Nonempty) {α β : Type} [Fintype α] [Fintype β]
    (e : α ↪ β) :
    (SiteTensor.Raw.maskDiagonal K S α).Restricts (SiteTensor.Raw.maskDiagonal K S β) := by
  obtain ⟨i₀, hi₀⟩ := hS
  let g (i : I) (x : SiteTensor.MaskLeg S α i) : SiteTensor.MaskLeg S β i := fun hi ↦ e (x hi)
  apply raw_restrict_by_read (X := SiteTensor.Raw.maskDiagonal K S α)
    (Y := SiteTensor.Raw.maskDiagonal K S β) g
  intro x
  calc
    _ = _ := maskDiagonal_coeff_at (K := K) S hi₀ x
    _ = _ := by simp [g]
    _ = _ := (maskDiagonal_coeff_at (K := K) S hi₀ (fun i ↦ g i (x i))).symm

private theorem ofRaw_maskDiagonal_equiv {I K : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field K] (S : Finset I) (hS : S.Nonempty) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) :
    SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S α) =
      SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S β) :=
  SiteTensor.ofRaw_eq_iff.mpr
    ⟨maskDiagonal_restricts_of_embedding S hS e.toEmbedding,
      maskDiagonal_restricts_of_embedding S hS e.symm.toEmbedding⟩

private theorem ofRaw_maskDiagonal_prod {I K : Type*} [Fintype I] [Nonempty I] [Field K]
    (S : Finset I) (α β : Type) [Fintype α] [Fintype β] :
    SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (α × β)) =
      SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S α) *
        SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S β) := by
  let a (x : α) (i : I) (_ : i ∈ S) := x
  let b (x : β) (i : I) (_ : i ∈ S) := x
  let c (x : α × β) (i : I) (_ : i ∈ S) := x
  let e (i : I) : SiteTensor.MaskLeg S (α × β) i ≃
      SiteTensor.MaskLeg S α i × SiteTensor.MaskLeg S β i :=
    { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      invFun := fun f j ↦ (f.1 j, f.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : ∀ i, Fintype (SiteTensor.MaskLeg S α i) := (SiteTensor.Raw.maskDiagonal K S α).finiteLeg
  let : ∀ i, Fintype (SiteTensor.MaskLeg S β i) := (SiteTensor.Raw.maskDiagonal K S β).finiteLeg
  let : ∀ i, Fintype (SiteTensor.MaskLeg S (α × β) i) :=
    (SiteTensor.Raw.maskDiagonal K S (α × β)).finiteLeg
  exact SiteTensor.basisTensor_paired_eq_mul (K := K)
    (A := SiteTensor.MaskLeg S α) (B := SiteTensor.MaskLeg S β)
    (C := SiteTensor.MaskLeg S (α × β)) a b c e (fun _ _ _ ↦ rfl)

private theorem maskDiagonal_log_price {I K : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    [Field K]
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} I K → _ → Prop))
    (S : Finset I) (hS : S.Nonempty) {q : ℕ} (hq : 0 < q) :
    Real.logb 2 (φ.val (SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin q))) : ℝ) =
      Real.logb 2 (φ.val (SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin 2))) : ℝ) *
        Real.logb 2 q := by
  let p (n : ℕ) : ℝ :=
    Real.logb 2 (φ.val (SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin n))) : ℝ)
  have hone_le (n : ℕ) (hn : 0 < n) :
      1 ≤ (φ.val (SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin n))) : ℝ) := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact_mod_cast SiteTensor.one_le_raw_spectralValue φ _
      (maskDiagonal_ne_zero S hS (Fin n))
  have hmono : ∀ a b, 0 < a → a ≤ b → p a ≤ p b := by
    intro a b ha hab
    apply Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (hone_le a ha))
    exact_mod_cast φ.property.2.2.2.2 _ _
      (maskDiagonal_restricts_of_embedding S hS (Fin.castLEEmb hab))
  have hone : p 1 = 0 := by
    obtain ⟨i, hi⟩ := hS
    have hclass : SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin 1)) = 1 := by
      apply SiteTensor.ofRaw_eq_iff.mpr
      apply SiteTensor.Raw.reindex_equivalent
        (X := SiteTensor.Raw.maskDiagonal K S (Fin 1))
        (Y := SiteTensor.Raw.one I K)
        (fun j ↦ Equiv.ofUnique (SiteTensor.MaskLeg S (Fin 1) j) PUnit)
      intro x
      calc
        _ = _ := maskDiagonal_coeff_at (K := K) S hi x
        _ = _ := ite_eq_left (fun _ _ ↦ Subsingleton.elim (α := Fin 1) _ _)
    simp [p, hclass, φ.property.2.1]
  have hmul : ∀ a b, 0 < a → 0 < b → p (a * b) = p a + p b := by
    intro a b ha hb
    have hclass : SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin (a * b))) =
        SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin a)) *
          SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin b)) :=
      (ofRaw_maskDiagonal_equiv S hS finProdFinEquiv.symm).trans
        (ofRaw_maskDiagonal_prod S (Fin a) (Fin b))
    have ha0 : (φ.val (SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin a))) : ℝ) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (hone_le a ha)).ne'
    have hb0 : (φ.val (SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin b))) : ℝ) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (hone_le b hb)).ne'
    simp only [p, hclass, φ.property.2.2.2.1, NNReal.coe_mul, Real.logb_mul ha0 hb0]
  exact dimension_price_eq_logb hmono hone hmul hq

private theorem ofRaw_group_diagonal_eq_mask {J I : Type} {K : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Field K] (σ : J ↪ I) (S : Finset I)
    (hS : ∀ i, i ∈ S ↔ ∃ j, σ j = i) (α : Type) [Fintype α] :
    SiteTensor.ofRaw ((SiteTensor.Raw.diagonal J K α).group σ) =
      SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S α) := by
  let fiber (i : I) (h : i ∈ S) : {j : J // σ j = i} :=
    ⟨((hS i).mp h).choose, ((hS i).mp h).choose_spec⟩
  have unique (i : I) (a b : {j : J // σ j = i}) : a = b :=
    Subtype.ext (σ.injective (a.property.trans b.property.symm))
  let e (i : I) : ((j : {j : J // σ j = i}) → α) ≃ (i ∈ S → α) :=
    { toFun := fun x h ↦ x (fiber i h)
      invFun := fun x j ↦ x ((hS i).mpr ⟨j, j.property⟩)
      left_inv := fun x ↦ funext fun j ↦ congrArg x (unique i _ j)
      right_inv := fun _ ↦ rfl }
  apply SiteTensor.ofRaw_eq_iff.mpr (SiteTensor.Raw.reindex_equivalent e ?_)
  intro x
  simp only [SiteTensor.Raw.group, SiteTensor.Raw.diagonal, SiteTensor.Raw.maskDiagonal,
    Crossing.basisTensor]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply propext
  constructor
  · intro hx
    funext i hi
    change x i (fiber i hi) = a
    obtain ⟨j, hj⟩ := fiber i hi
    subst i
    exact congrFun hx j
  · intro hx
    funext j
    have hj : σ j ∈ S := (hS _).mpr ⟨j, rfl⟩
    exact (congrArg (x _) (unique _ _ (fiber _ hj))).trans (congrFun (congrFun hx _) hj)

private theorem group_diagonal_eq_of_equiv {I J : Type} {K : Type*} [Fintype I] [Fintype J]
    [Nonempty J] [Field K] (e : I ≃ J) (α : Type) [Fintype α] :
    SiteTensor.ofRaw ((SiteTensor.Raw.diagonal I K α).group e) =
      SiteTensor.ofRaw (SiteTensor.Raw.diagonal J K α) := by
  let legEquiv (j : J) : ((i : {i : I // e i = j}) → α) ≃ α :=
    { toFun := fun x ↦ x ⟨e.symm j, e.apply_symm_apply j⟩
      invFun := fun a _ ↦ a
      left_inv := fun x ↦ funext fun i ↦ congrArg x (Subtype.ext (by
        have h : e i.1 = j := i.2
        exact e.injective ((e.apply_symm_apply j).trans h.symm)))
      right_inv := fun _ ↦ rfl }
  apply SiteTensor.ofRaw_eq_iff.mpr (SiteTensor.Raw.reindex_equivalent legEquiv ?_)
  intro x
  simp only [SiteTensor.Raw.group, SiteTensor.Raw.diagonal]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply propext
  constructor
  · intro hx
    funext j
    change x j ⟨e.symm j, e.apply_symm_apply j⟩ = a
    have hxj := congrFun hx (e.symm j)
    have htrans : ∀ {j₁ j₂ : J} (_hj : j₁ = j₂) (p : I) (h₁ : e p = j₁) (h₂ : e p = j₂),
        x j₁ ⟨p, h₁⟩ = x j₂ ⟨p, h₂⟩ := by
      rintro j₁ _ rfl p h₁ h₂
      rfl
    simpa [legEquiv] using ((htrans (e.apply_symm_apply j) (e.symm j) rfl
      (e.apply_symm_apply j)).symm.trans hxj)
  · intro hx
    funext i
    have hxi := congrFun hx (e i)
    have hsub : (⟨e.symm (e i), e.apply_symm_apply (e i)⟩ : {k : I // e k = e i}) = ⟨i, rfl⟩ :=
      Subtype.ext (e.symm_apply_apply i)
    dsimp [legEquiv] at hxi
    have hxi' : x (e i) ⟨e.symm (e i), e.apply_symm_apply (e i)⟩ = a := hxi
    exact (congrArg (x (e i)) (Subtype.ext (e.symm_apply_apply i).symm)).trans hxi'

/-- The binary diagonal price of a finite set of occupied sites in a `SpectralPlacementPrices`
space (extending by `0` on `∅`). -/
def placementDiagonal {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (S : Finset X) : ℝ :=
  if S.Nonempty then P.price (SiteTensor.Raw.diagonal (Fin S.card) K (Fin 2))
    (fun i ↦ (S.equivFin.symm i).val) else 0

private theorem placementDiagonal_nonneg {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (S : Finset X) :
    0 ≤ placementDiagonal P S := by
  by_cases h : S.Nonempty
  · simp only [placementDiagonal, h, ite_true]
    let i : Fin S.card := ⟨0, Finset.card_pos.mpr h⟩
    simpa only [dist_self] using P.dist_le_diagonal
      (fun j : Fin S.card ↦ (S.equivFin.symm j).val) i i
  · simp [placementDiagonal, h]

private theorem placementDiagonal_singleton {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) (x : X) :
    placementDiagonal P {x} = 0 := by
  simp only [placementDiagonal, Finset.singleton_nonempty, ite_true]
  have hconst : (fun i : Fin ({x} : Finset X).card ↦ (({x} : Finset X).equivFin.symm i).val) =
      fun _ ↦ x := by
    funext i
    exact Finset.mem_singleton.mp (({x} : Finset X).equivFin.symm i).property
  rw [hconst]
  exact P.collapsed _ x

private theorem placementDiagonal_eq_on_embedding {K X : Type*} [Field K] [PseudoMetricSpace X]
    (P : SpectralPlacementPrices K X) {I : Type} [Fintype I] [Nontrivial I] (x : I ↪ X) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} I K → _ → Prop),
      ∃ c : ℝ, 0 ≤ c ∧ ∀ T : Finset I, T.Nonempty →
        placementDiagonal P (T.map x) =
          c * Real.logb 2 (φ.val (SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K T (Fin 2))) : ℝ) := by
  obtain ⟨φ, hφ⟩ := P.normalized x
  let c := P.price (SiteTensor.Raw.diagonal I K (Fin 2)) x
  have hc : 0 ≤ c := by
    let i := Classical.arbitrary I
    simpa only [dist_self] using P.dist_le_diagonal x i i
  refine ⟨φ, c, hc, fun T hT => ?_⟩
  have hTmap : (T.map x).Nonempty :=
    ⟨x hT.choose, Finset.mem_map.mpr ⟨hT.choose, hT.choose_spec, rfl⟩⟩
  let eT : T ≃ ↥(T.map x) :=
    { toFun := fun t ↦ ⟨x t.1, Finset.mem_map.mpr ⟨t.1, t.2, rfl⟩⟩
      invFun := fun y ↦ ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
      left_inv := fun t ↦ Subtype.ext (x.injective (Finset.mem_map.mp
        (Finset.mem_map.mpr ⟨t.1, t.2, rfl⟩ : x t.1 ∈ T.map x)).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2 }
  let eFin : T ≃ Fin (T.map x).card := eT.trans (T.map x).equivFin
  let σ : T ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hs (i : I) : i ∈ T ↔ ∃ j, σ j = i :=
    ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.property⟩
  have hpath : (x ∘ σ) =
      (fun j : Fin (T.map x).card ↦ ((T.map x).equivFin.symm j).val) ∘ eFin := by
    funext t
    simp only [Function.comp_apply, eFin, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hd : (SiteTensor.Raw.diagonal T K (Fin 2)).coeff ≠ 0 := by
    obtain ⟨t, ht⟩ := hT
    intro hz
    have h0 := congrFun hz (fun _ : T ↦ (0 : Fin 2))
    change (SiteTensor.Raw.diagonal T K (Fin 2)).coeff (fun _ : T ↦ (0 : Fin 2)) = (0 : K) at h0
    rw [SiteTensor.Raw.diagonal_coeff_at (⟨t, ht⟩ : T)] at h0
    simp at h0
  have hdFin : (SiteTensor.Raw.diagonal (Fin (T.map x).card) K (Fin 2)).coeff ≠ 0 := by
    let : Nonempty (Fin (T.map x).card) := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hTmap)
    intro hz
    have h0 := congrFun hz (fun _ ↦ (0 : Fin 2))
    change (SiteTensor.Raw.diagonal _ K (Fin 2)).coeff (fun _ ↦ (0 : Fin 2)) = (0 : K) at h0
    rw [SiteTensor.Raw.diagonal_coeff_at ⟨0, Finset.card_pos.mpr hTmap⟩] at h0
    simp at h0
  have hcard : Nonempty (Fin (T.map x).card) :=
    Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hTmap)
  have hdiag_class :
      SiteTensor.ofRaw ((SiteTensor.Raw.diagonal T K (Fin 2)).group σ) =
        SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K T (Fin 2)) :=
    ofRaw_group_diagonal_eq_mask σ T hs (Fin 2)
  have hprice_lhs : placementDiagonal P (T.map x) =
      P.price ((SiteTensor.Raw.diagonal T K (Fin 2)).group eFin)
        (fun j ↦ ((T.map x).equivFin.symm j).val) := by
    simp only [placementDiagonal, hTmap, ite_true]
    let pMap : Fin (T.map x).card → X := fun j ↦ ((T.map x).equivFin.symm j).val
    have hEqClass : SiteTensor.ofRaw ((SiteTensor.Raw.diagonal T K (Fin 2)).group eFin) =
        SiteTensor.ofRaw (SiteTensor.Raw.diagonal (Fin (T.map x).card) K (Fin 2)) :=
      group_diagonal_eq_of_equiv eFin (Fin 2)
    have hgrp_nz : ((SiteTensor.Raw.diagonal T K (Fin 2)).group eFin).coeff ≠ 0 :=
      (SiteTensor.Raw.group_ne_zero_iff _ eFin).mpr hd
    have hcases := subsingleton_or_nontrivial (Fin (T.map x).card)
    rcases hcases with hsub | hnt
    · obtain ⟨j0⟩ := hcard
      have hpconst : pMap = fun _ ↦ pMap j0 := funext fun j ↦ congrArg pMap (Subsingleton.elim j j0)
      change P.price _ pMap = P.price _ pMap
      rw [hpconst, P.collapsed, P.collapsed]
    · have hpMap_inj : Function.Injective pMap := by
        intro a b hab
        exact (T.map x).equivFin.symm.injective (Subtype.ext hab)
      obtain ⟨ψ, hψ⟩ := P.normalized ⟨pMap, hpMap_inj⟩
      have h1 := hψ _ hdFin
      have h2 := hψ _ hgrp_nz
      dsimp only [Function.Embedding.coeFn_mk] at h1 h2
      change P.price _ pMap = P.price _ pMap
      rw [h1, h2, hEqClass]
  rw [hprice_lhs, ← P.group, ← hpath, P.group, hφ _ ((SiteTensor.Raw.group_ne_zero_iff _ σ).mpr hd),
    hdiag_class]

/-- **Intersecting Submodularity of Placement Diagonals**:
for every `SpectralPlacementPrices K X` (`[MetricSpace X]`), `placementDiagonal P` satisfies
`IntersectingSubmodular` in `OAI.LinearAlgebra.SpectralBooks`. -/
theorem placementDiagonal_intersectingSubmodular {K X : Type*} [Field K] [MetricSpace X]
    [DecidableEq X] (P : SpectralPlacementPrices K X) :
    IntersectingSubmodular (placementDiagonal P) := by
  apply intersectingSubmodular_iff_diminishingIncrements.mpr
  intro I A z hI hIA hz
  let k := I.card - 1
  let m := (A \ I).card
  obtain ⟨e, hj, ho, ha, hu⟩ := exists_incrementSite_embedding hI hIA hz
  have hcard := Finset.card_pos.mpr hI
  have hk : k + 1 = I.card := by dsimp [k]; omega
  have hjne : (incrementJointMask k m).Nonempty := ⟨.inl 0, by simp [incrementJointMask]⟩
  have hone : (incrementOldMask k m).Nonempty := ⟨.inl 0, by simp [incrementOldMask]⟩
  have hane : (incrementAuxMask k m).Nonempty := Finset.insert_nonempty _ _
  have hune : (Finset.univ : Finset (IncrementSite k m)).Nonempty := Finset.univ_nonempty
  obtain ⟨φ, c, hc, hd⟩ := placementDiagonal_eq_on_embedding P e
  apply priceIncrement_of_finite_diagonal hcard (placementDiagonal_nonneg P _)
  intro q hq
  let L := 2 * (k + 1) * (q - 1) + 1
  have hqpos : 0 < q := by omega
  have hL : 0 < L := Nat.zero_lt_succ _
  let D (S : Finset (IncrementSite k m)) (n : ℕ) :=
    (φ.val (SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin n))) : ℝ)
  have hD (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      0 < D S n := by
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h := φ.property.2.2.2.2 _ _
      (show (1 : SiteTensor.TensorClass.{0} (IncrementSite k m) K) ≤
          SiteTensor.ofRaw (SiteTensor.Raw.maskDiagonal K S (Fin n)) from
        SiteTensor.Raw.one_restricts_of_nonzero _ (maskDiagonal_ne_zero S hs (Fin n)))
    rw [φ.property.2.1] at h
    exact_mod_cast zero_lt_one.trans_le h
  have comp := commonLabel_value_le K q k m φ
  unfold SiteTensor.coeffValue at comp
  rw [ofCoeffs_incrementTargetBasis, ofCoeffs_incrementSourceBasis,
    φ.property.2.2.2.1, φ.property.2.2.2.1] at comp
  have hr : D Finset.univ q * D (incrementJointMask k m) q ≤
      D (incrementOldMask k m) q * D (incrementAuxMask k m) L := by exact_mod_cast comp
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (hD _ hune q hqpos) (hD _ hjne q hqpos)) hr
  rw [Real.logb_mul (hD _ hune _ hqpos).ne' (hD _ hjne _ hqpos).ne',
    Real.logb_mul (hD _ hone _ hqpos).ne' (hD _ hane _ hL).ne'] at hlog
  have hp (S : Finset (IncrementSite k m)) (hs : S.Nonempty) (n : ℕ) (hn : 0 < n) :
      c * Real.logb 2 (D S n) = placementDiagonal P (S.map e) * Real.logb 2 n := by
    dsimp only [D]
    rw [maskDiagonal_log_price φ S hs hn, hd S hs, mul_assoc]
  have res := mul_le_mul_of_nonneg_left hlog hc
  rw [mul_add, mul_add, hp _ hune _ hqpos, hp _ hjne _ hqpos, hp _ hone _ hqpos,
    hp _ hane _ hL, hu, hj, ho, ha, ← add_mul] at res
  simpa only [L, hk] using res

/-- **Diminishing Increments of Placement Diagonals**: one-site increment inequality for
`placementDiagonal P`. -/
theorem placementDiagonal_diminishingIncrements {K X : Type*} [Field K] [MetricSpace X]
    [DecidableEq X] (P : SpectralPlacementPrices K X) :
    DiminishingIncrements (placementDiagonal P) :=
  intersectingSubmodular_iff_diminishingIncrements.mp
    (placementDiagonal_intersectingSubmodular P)

/-- **OAI Triangle-AP & Intersecting-Submodularity Bridge**:
Unifies the OAI triangle diagonal-vs-wire spectral bound (`triangleDiagonal_value_le_wire`),
intersecting submodularity (`placementDiagonal_intersectingSubmodular`),
one-site diminishing increments (`placementDiagonal_diminishingIncrements`),
and finite-union increment monotonicity (`diminishingIncrements_union`). -/
theorem oai_triangleAP_spectral_comparison {K X : Type*} [Field K] [MetricSpace X]
    [DecidableEq X] (r : ℕ)
    (φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop))
    (P : SpectralPlacementPrices K X)
    {I A : Finset X} (hI : I.Nonempty) (hIA : I ⊆ A) (S : Finset X) (hdis : Disjoint S A) :
    SiteTensor.coeffValue φ (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≤
      SiteTensor.coeffValue φ (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r))) ∧
    IntersectingSubmodular (placementDiagonal P) ∧
    DiminishingIncrements (placementDiagonal P) ∧
    placementDiagonal P (A ∪ S) - placementDiagonal P A ≤
      placementDiagonal P (I ∪ S) - placementDiagonal P I :=
  ⟨triangleDiagonal_value_le_wire K r φ,
    placementDiagonal_intersectingSubmodular P,
    placementDiagonal_diminishingIncrements P,
    diminishingIncrements_union (placementDiagonal_diminishingIncrements P) hI hIA S hdis⟩

/-- Logarithmic placement price bound on an injective 3-site configuration `x : Fin 3 ↪ X`:
at a normalized spectral point realizing `P` on `x`, the pair-diagonal price is bounded by
the scaled logarithm of the `2 * r` triangle wire tensor. -/
theorem triangleDiagonal_placement_price_le_wire {K X : Type*} [Field K] [MetricSpace X]
    (P : SpectralPlacementPrices K X) (x : Fin 3 ↪ X) {r : ℕ} (hr : 0 < r) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{0} (Fin 3) K → _ → Prop),
      0 < P.price (SiteTensor.Raw.diagonal (Fin 3) K (Fin 2)) x ∧
      P.price (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)) x ≤
        P.price (SiteTensor.Raw.diagonal (Fin 3) K (Fin 2)) x *
          Real.logb 2 (SiteTensor.coeffValue φ
            (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r))) : ℝ) := by
  obtain ⟨ψ, hψ⟩ := P.normalized x
  have hdiag_ne : (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff ≠ 0 := by
    intro hz
    let a₀ : Fin r × Fin r := (⟨0, hr⟩, ⟨0, hr⟩)
    have hcoeff := congrFun hz (fun _ : Fin 3 => a₀)
    change (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff
        (fun _ : Fin 3 => a₀) = (0 : K) at hcoeff
    rw [SiteTensor.Raw.diagonal_coeff_at (0 : Fin 3)] at hcoeff
    simp at hcoeff
  have hpos_val : 0 < (SiteTensor.coeffValue ψ
      (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff : ℝ) := by
    have hone : 1 ≤ ψ.val (SiteTensor.ofRaw (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r))) :=
      SiteTensor.one_le_raw_spectralValue ψ _ hdiag_ne
    exact_mod_cast zero_lt_one.trans_le hone
  have hval_le : (SiteTensor.coeffValue ψ
      (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff : ℝ) ≤
      (SiteTensor.coeffValue ψ
        (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r))) : ℝ) :=
    NNReal.coe_le_coe.mpr (triangleDiagonal_value_le_wire K r ψ)
  have hlog : Real.logb 2 (SiteTensor.coeffValue ψ
      (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff : ℝ) ≤
      Real.logb 2 (SiteTensor.coeffValue ψ
        (Crossing.basisTensor (F := K) (triangleWireTerm (2 * r))) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hpos_val hval_le
  have hprice : P.price (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)) x =
      P.price (SiteTensor.Raw.diagonal (Fin 3) K (Fin 2)) x *
        Real.logb 2 (SiteTensor.coeffValue ψ
          (SiteTensor.Raw.diagonal (Fin 3) K (Fin r × Fin r)).coeff : ℝ) :=
    hψ _ hdiag_ne
  refine ⟨ψ, P.diagonal_pos x, ?_⟩
  rw [hprice]
  exact mul_le_mul_of_nonneg_left hlog (P.diagonal_pos x).le

/-! ## 3. Gaussian vs. Planar Mean Width and `7 → 6` Per-Bit Cost Reduction -/

/-- Vertex `a = (0, 0)` of the 3–4–5 triangle in `EuclideanSpace ℝ (Fin 2)`. -/
def triAE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 triA

/-- Vertex `b = (4, 0)` of the 3–4–5 triangle in `EuclideanSpace ℝ (Fin 2)`. -/
def triBE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 triB

/-- Vertex `c = (0, 3)` of the 3–4–5 triangle in `EuclideanSpace ℝ (Fin 2)`. -/
def triCE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 triC

theorem dist_triAE_triBE : dist triAE triBE = 4 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hsq : dist (triAE 0) (triBE 0) ^ 2 + dist (triAE 1) (triBE 1) ^ 2 = (4 : ℝ) ^ 2 := by
    simp [triAE, triBE, triA, triB, Real.dist_eq]
  rw [hsq, Real.sqrt_sq (by norm_num)]

theorem dist_triBE_triCE : dist triBE triCE = 5 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hsq : dist (triBE 0) (triCE 0) ^ 2 + dist (triBE 1) (triCE 1) ^ 2 = (5 : ℝ) ^ 2 := by
    simp [triBE, triCE, triB, triC, Real.dist_eq]
    norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]

theorem dist_triCE_triAE : dist triCE triAE = 3 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hsq : dist (triCE 0) (triAE 0) ^ 2 + dist (triCE 1) (triAE 1) ^ 2 = (3 : ℝ) ^ 2 := by
    simp [triCE, triAE, triC, triA]
  rw [hsq, Real.sqrt_sq (by norm_num)]

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (Trap T16 compliance). -/
theorem matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  tensor_matrix2_noncomm_witness

/-- **Gaussian vs. Planar 3–4–5 Mean Width & MatrixCutPrice Bridge**:
Connects OAI Gaussian mean width (`OAI.LinearAlgebra.SpectralBooks.meanWidth_triangle`),
planar mean width (`InfoGeometry.Geometry.PlanarMeanWidth.meanWidth` and `tri345_meanWidth_eq_six`),
binary shared cost (`tri345_sharedInfoCost_two`), and `MatrixCutPrice.twoSitePrice_binary` on the
three edges (`4`, `5`, `3`) of the 3–4–5 triangle. -/
theorem gaussian_vs_planar_tri345_meanWidth :
    OAI.LinearAlgebra.SpectralBooks.meanWidth {triAE, triBE, triCE}
        (Finset.insert_nonempty triAE {triBE, triCE}) =
      InfoGeometry.Geometry.PlanarMeanWidth.meanWidth {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) ∧
    OAI.LinearAlgebra.SpectralBooks.meanWidth {triAE, triBE, triCE}
        (Finset.insert_nonempty triAE {triBE, triCE}) = 6 ∧
    InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) 2 = 6 ∧
    twoSitePrice triAE triBE (1 : Matrix (Fin 2) (Fin 2) ℝ) = 4 ∧
    twoSitePrice triBE triCE (1 : Matrix (Fin 2) (Fin 2) ℝ) = 5 ∧
    twoSitePrice triCE triAE (1 : Matrix (Fin 2) (Fin 2) ℝ) = 3 := by
  have hgauss : OAI.LinearAlgebra.SpectralBooks.meanWidth {triAE, triBE, triCE}
      (Finset.insert_nonempty triAE {triBE, triCE}) = 6 := by
    rw [OAI.LinearAlgebra.SpectralBooks.meanWidth_triangle,
      dist_triAE_triBE, dist_triBE_triCE, dist_triCE_triAE]
    norm_num
  have hplanar : InfoGeometry.Geometry.PlanarMeanWidth.meanWidth {triA, triB, triC}
      (Finset.insert_nonempty triA {triB, triC}) = 6 :=
    tri345_meanWidth_eq_six
  have hcost : InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
      (Finset.insert_nonempty triA {triB, triC}) 2 = 6 :=
    tri345_sharedInfoCost_two
  have h4 : twoSitePrice triAE triBE (1 : Matrix (Fin 2) (Fin 2) ℝ) = 4 := by
    rw [twoSitePrice_binary, dist_triAE_triBE]
  have h5 : twoSitePrice triBE triCE (1 : Matrix (Fin 2) (Fin 2) ℝ) = 5 := by
    rw [twoSitePrice_binary, dist_triBE_triCE]
  have h3 : twoSitePrice triCE triAE (1 : Matrix (Fin 2) (Fin 2) ℝ) = 3 := by
    rw [twoSitePrice_binary, dist_triCE_triAE]
  exact ⟨hgauss.trans hplanar.symm, hgauss, hcost, h4, h5, h3⟩

/-- **Half-Perimeter Binary Two-Site Price Sum Equals `6`**:
`(twoSitePrice ab 1 + twoSitePrice bc 1 + twoSitePrice ca 1) / 2 = 6`. -/
theorem tri345_twoSitePrice_half_perimeter_eq_six :
    (twoSitePrice triAE triBE (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      twoSitePrice triBE triCE (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      twoSitePrice triCE triAE (1 : Matrix (Fin 2) (Fin 2) ℝ)) / 2 = 6 := by
  have h := gaussian_vs_planar_tri345_meanWidth
  rw [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  norm_num

/-- **Per-Bit Cost Reduction (`7` down to `6`)**:
The 3–4–5 triangle shared binary information cost is `6`, strictly beating `7`. -/
theorem tri345_per_bit_cost_six_lt_seven :
    InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) 2 = 6 ∧
    InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) 2 < 7 := by
  rw [tri345_sharedInfoCost_two]
  norm_num

/-- **Amortized `k`-Bit Cost Reduction (`6 * k < 7 * k`)**:
For every `k ≥ 1`, sharing `2 ^ k` labels on the 3–4–5 triangle has cost `6 * k < 7 * k`. -/
theorem tri345_pow_two_cost_reduction (k : ℕ) (hk : 1 ≤ k) :
    InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) (2 ^ k) = 6 * (k : ℝ) ∧
    InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) (2 ^ k) < 7 * (k : ℝ) := by
  rw [InfoGeometry.Geometry.PlanarMeanWidth.sharedInfoCost_two_pow, tri345_meanWidth_eq_six]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨by ring, ?_⟩
  linarith

end InfoGeometry.Spectral.TriangleAPBehrendBridge
