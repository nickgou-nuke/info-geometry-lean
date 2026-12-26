/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ChiralHodgeDrazinAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.RealHodgeHarmonicProjector
open Matrix ChiralHodgeDrazinAlgebra DrazinPeirceSpectralResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gram_diagonal (X : Matrix ι ι ℝ) (i : ι) :
    (Xᵀ*X) i i = ∑ j, (X j i)^2 := by
  simp [Matrix.mul_apply, pow_two]

theorem gram_add_zero (X Y : Matrix ι ι ℝ) (h : Xᵀ*X+Yᵀ*Y=0) :
    X=0 ∧ Y=0 := by
  have hh (i : ι) : (∑ j, (X j i)^2) + (∑ j, (Y j i)^2) = 0 := by
    have hh := congrArg (fun M : Matrix ι ι ℝ => M i i) h
    simpa [gram_diagonal] using hh
  have hx (i : ι) : (∑ j, (X j i)^2) = 0 := by
    have h₁ : 0 ≤ ∑ j, (X j i)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h₂ : 0 ≤ ∑ j, (Y j i)^2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    exact (add_eq_zero_iff_of_nonneg h₁ h₂).mp (hh i) |>.1
  have hy (i : ι) : (∑ j, (Y j i)^2) = 0 := by
    simpa [hx i] using hh i
  constructor
  · ext j i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (X a i))).mp (hx i) j (Finset.mem_univ _)
    have h' : X j i=0 := by nlinarith
    simpa using h'
  · ext j i
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (Y a i))).mp (hy i) j (Finset.mem_univ _)
    have h' : Y j i=0 := by nlinarith
    simpa using h'

theorem gram_zero (X : Matrix ι ι ℝ) (h : Xᵀ*X=0) : X=0 := by
  exact (gram_add_zero X 0 (by simpa using h)).1

theorem symmetric_square_kernel (H X : Matrix ι ι ℝ) (hH : Hᵀ=H)
    (h : H*(H*X)=0) : H*X=0 := by
  apply gram_zero
  rw [transpose_mul,hH, mul_assoc,h,mul_zero]

theorem symmetric_power_kernel (H : Matrix ι ι ℝ) (hH : Hᵀ=H) (k : ℕ)
    (X : Matrix ι ι ℝ) (h : H^k*X=0) : H*X=0 := by
  induction k with
  | zero => simp at h; simp [h]
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ k =>
      apply ih
      have hh : H*(H*(H^k*X))=0 := by simpa only [pow_succ', mul_assoc] using h
      simpa only [pow_succ', mul_assoc] using symmetric_square_kernel H (H^k*X) hH hh

/-- Symmetry makes every certified Drazin radical semisimple, regardless
of the witness's (possibly nonminimal) certified index. -/
theorem symmetric_drazin_semisimple (H : Matrix ι ι ℝ) (hH : Hᵀ=H)
    (C : DrazinWitness H) : H*C.radical=0 :=
  symmetric_power_kernel H hH C.index C.radical C.power_radical_zero

/-- The radical of every certified Drazin inverse of a real symmetric
matrix is an orthogonal projector, not just an idempotent. -/
theorem symmetric_radical_selfadjoint (H : Matrix ι ι ℝ) (hH : Hᵀ=H)
    (C : DrazinWitness H) : C.radicalᵀ=C.radical := by
  have hR := symmetric_drazin_semisimple H hH C
  have hL : C.radical*H=0 := by rw [← C.radical_commutes.eq,hR]
  have hRt : H*C.radicalᵀ=0 := by
    simpa [transpose_mul,hH] using congrArg Matrix.transpose hL
  have hp : C.radical*C.stableᵀ=0 := by
    unfold DrazinWitness.stable
    rw [C.commute,transpose_mul,hH,← mul_assoc,hL,zero_mul]
  have hp' : C.stable*C.radicalᵀ=0 := by
    unfold DrazinWitness.stable
    rw [C.commute,mul_assoc,hRt,mul_zero]
  have h₁ : C.radical*C.radicalᵀ=C.radical := by
    have hh := congrArg (fun M : Matrix ι ι ℝ => C.radical*Mᵀ) C.stable_add_radical
    rw [transpose_add,Matrix.mul_add,hp,zero_add,transpose_one,mul_one] at hh
    exact hh
  have h₂ : C.radical*C.radicalᵀ=C.radicalᵀ := by
    have hh := congrArg (fun M : Matrix ι ι ℝ => M*C.radicalᵀ) C.stable_add_radical
    rw [add_mul,hp',zero_add,one_mul] at hh
    exact hh
  exact h₂.symm.trans h₁

/-- The Green operator itself is symmetric, for any certificate of a
real symmetric H, not just for the chosen spectral construction. -/
theorem symmetric_green_selfadjoint (H : Matrix ι ι ℝ) (hH : Hᵀ=H)
    (C : DrazinWitness H) : C.inverseᵀ=C.inverse := by
  have hQ := symmetric_radical_selfadjoint H hH C
  have hP : C.stableᵀ=C.stable := by
    have hh := congrArg Matrix.transpose C.stable_add_radical
    rw [transpose_add,hQ,transpose_one] at hh
    exact add_right_cancel (hh.trans C.stable_add_radical.symm)
  have hL : C.inverseᵀ*H=C.stable := by
    have hh := congrArg Matrix.transpose (show H*C.inverse=C.stable from rfl)
    simpa [transpose_mul,hH,hP] using hh
  have hs : C.inverseᵀ*C.stable=C.inverseᵀ := by
    simpa [transpose_mul,hP] using congrArg Matrix.transpose C.inverse_support_left
  calc
    _ = C.inverseᵀ*C.stable := hs.symm
    _ = (C.inverseᵀ*H)*C.inverse := by rw [DrazinWitness.stable,mul_assoc]
    _ = _ := by rw [hL,C.inverse_support_left]

theorem hodge_symmetry (d : Matrix ι ι ℝ) :
    (laplacian d dᵀ)ᵀ = laplacian d dᵀ := by
  simp [laplacian, transpose_add, transpose_mul]

theorem hodge_positive_semidefinite (d : Matrix ι ι ℝ) :
    (laplacian d dᵀ).PosSemidef := by
  simpa only [laplacian,conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_self_mul_conjTranspose d).add (posSemidef_conjTranspose_mul_self d)

theorem hodge_kernel (d X : Matrix ι ι ℝ) :
    laplacian d dᵀ * X=0 ↔ d*X=0 ∧ dᵀ*X=0 := by
  constructor
  · intro h
    have hh : (d*X)ᵀ*(d*X)+(dᵀ*X)ᵀ*(dᵀ*X)=0 := by
      calc
        _ = Xᵀ*(laplacian d dᵀ * X) := by
          simp only [transpose_mul,transpose_transpose,laplacian,add_mul,mul_add]
          noncomm_ring
        _ = 0 := by rw [h,mul_zero]
    exact gram_add_zero _ _ hh
  · rintro ⟨hd,hδ⟩
    simp [laplacian, add_mul, mul_assoc, hd,hδ]

theorem hodge_radical_harmonic (d : Matrix ι ι ℝ) (C : DrazinWitness (laplacian d dᵀ)) :
    d*C.radical=0 ∧ dᵀ*C.radical=0 :=
  (hodge_kernel d C.radical).mp (symmetric_drazin_semisimple _ (hodge_symmetry d) C)

theorem hodge_drazin_projectors (d : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ)) :
    exactProjector d dᵀ C.inverse * exactProjector d dᵀ C.inverse = exactProjector d dᵀ C.inverse ∧
      coexactProjector d dᵀ C.inverse * coexactProjector d dᵀ C.inverse = coexactProjector d dᵀ C.inverse := by
  have hδ : dᵀ*dᵀ=0 := by
    have h := congrArg Matrix.transpose hd
    simpa [transpose_mul] using h
  exact hodge_projectors d dᵀ hd hδ C (symmetric_drazin_semisimple _ (hodge_symmetry d) C)

/-- The exact and coexact Hodge projectors are both orthogonal. -/
theorem hodge_projectors_selfadjoint (d : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ)) :
    (exactProjector d dᵀ C.inverse)ᵀ=exactProjector d dᵀ C.inverse ∧
      (coexactProjector d dᵀ C.inverse)ᵀ=coexactProjector d dᵀ C.inverse := by
  have hδ : dᵀ*dᵀ=0 := by simpa [transpose_mul] using congrArg Matrix.transpose hd
  have hQ := symmetric_drazin_semisimple _ (hodge_symmetry d) C
  have hG := symmetric_green_selfadjoint _ (hodge_symmetry d) C
  have hg := (semisimple_commutant C hQ d (differential_commutes d dᵀ hd)).symm
  have hg' := (semisimple_commutant C hQ dᵀ (codifferential_commutes d dᵀ hδ)).symm
  constructor
  · unfold exactProjector
    rw [transpose_mul,transpose_mul,transpose_transpose,hG,← mul_assoc,hg.eq,mul_assoc,hg'.eq,← mul_assoc]
  · unfold coexactProjector
    rw [transpose_mul,transpose_mul,transpose_transpose,hG,← mul_assoc,hg'.eq,mul_assoc,hg.eq,← mul_assoc]

/-- The Drazin projector is the identity on the common closed/coclosed kernel. -/
theorem harmonic_projection_iff (d X : Matrix ι ι ℝ) (C : DrazinWitness (laplacian d dᵀ)) :
    C.radical*X=X ↔ d*X=0 ∧ dᵀ*X=0 := by
  constructor
  · intro h
    obtain ⟨hd,hδ⟩ := hodge_radical_harmonic d C
    constructor
    · rw [← h, ← mul_assoc,hd,zero_mul]
    · rw [← h, ← mul_assoc,hδ,zero_mul]
  · intro h
    have hh := (hodge_kernel d X).mpr h
    unfold DrazinWitness.radical DrazinWitness.stable
    rw [sub_mul,one_mul,C.commute,mul_assoc,hh,mul_zero,sub_zero]

end InfoGeometry.Canonical.RealHodgeHarmonicProjector
