/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.RealHodgeHarmonicProjector
import InfoGeometry.Canonical.CurvatureDrazinSpectralJet
import Mathlib.Analysis.Matrix.Spectrum

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ChiralHodgeGreen
open Matrix ChiralHodgeDrazinAlgebra DrazinPeirceSpectralResolvent RealHodgeHarmonicProjector
open scoped BigOperators SchwartzMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal Green operator with exact null-mode exclusion. -/
def diagonalDrazin (e : ι → ℝ) : DrazinWitness (diagonal e) where
  inverse := diagonal (fun i => (e i)⁻¹)
  index := 1
  commute := by
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  reflexive := by
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : e i=0 <;> simp [h, inv_mul_cancel₀]
  power := by
    rw [show (1:ℕ)+1=2 by decide,pow_two,pow_one,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1; funext i
    by_cases h : e i=0
    · simp [h]
    · rw [mul_assoc,mul_inv_cancel₀ h,mul_one]

/-- Transport the certified inverse by the actual spectral theorem. -/
def mapWitness {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (H : R)
    (C : DrazinWitness H) : DrazinWitness (φ H) where
  inverse := φ C.inverse
  index := C.index
  commute := by rw [← map_mul,C.commute,map_mul]
  reflexive := by rw [← map_mul,← map_mul,C.reflexive]
  power := by rw [← map_pow,← map_mul,C.power,map_pow]

/-- Existence of a Green/Drazin certificate for every real symmetric matrix,
using mathlib's native real Hermitian spectral theorem. -/
def hermitianDrazin (H : Matrix ι ι ℝ) (hH : H.IsHermitian) : DrazinWitness H := by
  let e := hH.eigenvalues
  let φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hH.eigenvectorUnitary
  have hh : H = φ (diagonal e) := by simpa [φ,e] using hH.spectral_theorem
  rw [hh]
  exact mapWitness φ.toRingHom (diagonal e) (diagonalDrazin e)

def hodgeGreen (d : Matrix ι ι ℝ) : DrazinWitness (laplacian d dᵀ) :=
  hermitianDrazin _ (by
    change (laplacian d dᵀ).conjTranspose = laplacian d dᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hodge_symmetry])

/-- Dirac's inverse on the stable sector is D times the Laplacian Green operator. -/
def diracGreen (d : Matrix ι ι ℝ) (C : DrazinWitness (laplacian d dᵀ)) : Matrix ι ι ℝ :=
  dirac d dᵀ * C.inverse

theorem dirac_green_inverse (d : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ)) :
    dirac d dᵀ * diracGreen d C = C.stable ∧
      diracGreen d C * dirac d dᵀ = C.stable := by
  have hδ : dᵀ*dᵀ=0 := by
    simpa [transpose_mul] using congrArg Matrix.transpose hd
  have hQ := symmetric_drazin_semisimple _ (hodge_symmetry d) C
  have he := (semisimple_commutant C hQ d (differential_commutes d dᵀ hd)).symm
  have ho := (semisimple_commutant C hQ dᵀ (codifferential_commutes d dᵀ hδ)).symm
  have hcomm : Commute C.inverse (dirac d dᵀ) := he.add_right ho
  constructor
  · rw [diracGreen, ← mul_assoc, dirac_square _ _ hd hδ]
    rfl
  · rw [diracGreen,mul_assoc,hcomm.eq,← mul_assoc,dirac_square _ _ hd hδ]
    rfl

theorem dirac_radical_zero (d : Matrix ι ι ℝ) (C : DrazinWitness (laplacian d dᵀ)) :
    dirac d dᵀ * C.radical=0 := by
  obtain ⟨hd,hδ⟩ := hodge_radical_harmonic d C
  simp [dirac,add_mul,hd,hδ]

/-- The Dirac Green operator is itself a certified index-one Drazin inverse,
and carries exactly the Hodge harmonic projector. -/
def diracDrazin (d : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ)) : DrazinWitness (dirac d dᵀ) where
  inverse := diracGreen d C
  index := 1
  commute := (dirac_green_inverse d hd C).1.trans (dirac_green_inverse d hd C).2.symm
  reflexive := by
    rw [mul_assoc, (dirac_green_inverse d hd C).1, diracGreen, mul_assoc, C.inverse_support_right]
  power := by
    rw [show (1:ℕ)+1=2 by decide, pow_two,pow_one,mul_assoc,(dirac_green_inverse d hd C).1]
    have h := dirac_radical_zero d C
    unfold DrazinWitness.radical at h
    rw [mul_sub,mul_one,sub_eq_zero] at h
    exact h.symm

theorem dirac_drazin_radical (d : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ)) :
    (diracDrazin d hd C).radical=C.radical := by
  unfold DrazinWitness.radical DrazinWitness.stable
  change 1-dirac d dᵀ*diracGreen d C=1-laplacian d dᵀ*C.inverse
  rw [(dirac_green_inverse d hd C).1]
  rfl

/-- The Green homotopy contracts the entire stable subcomplex;
the harmonic projection is the induced identity on cohomology. -/
theorem hodge_chain_homotopy (d : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ)) :
    d*(dᵀ*C.inverse)+(dᵀ*C.inverse)*d = 1-C.radical := by
  have hQ := symmetric_drazin_semisimple _ (hodge_symmetry d) C
  have hg := (semisimple_commutant C hQ d (differential_commutes d dᵀ hd)).symm
  rw [mul_assoc dᵀ C.inverse d,hg.eq,← mul_assoc,← mul_assoc,← add_mul,← laplacian,
    ← DrazinWitness.stable]
  unfold DrazinWitness.radical
  abel

/-- Every closed matrix of cochains admits a harmonic representative,
differing from it by an explicit exact matrix of cochains. -/
theorem closed_harmonic_representative (d X : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ)) (hX : d*X=0) :
    X = C.radical*X + d*(dᵀ*C.inverse*X) := by
  have hQ := symmetric_drazin_semisimple _ (hodge_symmetry d) C
  have hg := semisimple_commutant C hQ d (differential_commutes d dᵀ hd)
  have hc : coexactProjector d dᵀ C.inverse * X=0 := by
    unfold coexactProjector
    calc
      _ = dᵀ*(d*C.inverse)*X := by noncomm_ring
      _ = dᵀ*C.inverse*(d*X) := by rw [hg.eq]; noncomm_ring
      _ = 0 := by rw [hX,mul_zero]
  have h := congrArg (fun M => M*X) (hodge_sum d dᵀ C)
  rw [add_mul,add_mul,hc,add_zero,one_mul] at h
  unfold exactProjector at h
  calc
    X = (d*dᵀ*C.inverse)*X+C.radical*X := h.symm
    _ = _ := by noncomm_ring

/-- An exact harmonic cochain vanishes, proving uniqueness of the harmonic
representative in any closed class. -/
theorem harmonic_exact_zero (d Y : Matrix ι ι ℝ) (h : dᵀ*(d*Y)=0) : d*Y=0 := by
  apply InfoGeometry.Canonical.RealHodgeHarmonicProjector.gram_zero
  rw [transpose_mul,mul_assoc,h,mul_zero]

end InfoGeometry.Canonical.ChiralHodgeGreen
