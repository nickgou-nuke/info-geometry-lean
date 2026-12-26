/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ChiralHodgeGreen

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ChiralHodgeIndexTrace
open Matrix ChiralHodgeDrazinAlgebra DrazinPeirceSpectralResolvent RealHodgeHarmonicProjector
open ChiralHodgeGreen GradedSpectralResolvent CurvatureDrazinSpectralJet DrazinDiracJet
open scoped SchwartzMap BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def chiralTrace (Γ X : Matrix ι ι ℝ) : ℝ := (Γ*X).trace

/-- Odd trace cancellation by cyclicity; no spectral decomposition needed. -/
theorem odd_trace_zero (Γ D X : Matrix ι ι ℝ)
    (hΓ : Γ*D= -(D*Γ)) (hX : Commute X D) :
    chiralTrace Γ (D*X)=0 := by
  have hh : chiralTrace Γ (D*X) = -chiralTrace Γ (D*X) := by
    unfold chiralTrace
    calc
      _ = ((Γ*D)*X).trace := by rw [mul_assoc]
      _ = -(D*(Γ*X)).trace := by rw [hΓ,Matrix.neg_mul,Matrix.trace_neg,mul_assoc]
      _ = -((Γ*X)*D).trace := by rw [Matrix.trace_mul_comm D]
      _ = _ := by rw [mul_assoc,hX.eq]
  exact self_eq_neg.mp hh

/-- Nonzero chiral Dirac modes cancel for every observable commuting with D;
the harmonic sector alone remains. -/
theorem chiral_drazin_localization (Γ D W : Matrix ι ι ℝ) (C : DrazinWitness D)
    (hΓ : Γ*D= -(D*Γ)) (hW : Commute W D) :
    chiralTrace Γ W = chiralTrace Γ (C.radical*W) := by
  have hi : Commute C.inverse D := C.commute.symm
  have hz := odd_trace_zero Γ D (C.inverse*W) hΓ (hi.mul_left hW)
  have he : chiralTrace Γ (C.stable*W)=0 := by
    unfold DrazinWitness.stable
    rwa [mul_assoc]
  calc
    _ = chiralTrace Γ ((C.stable+C.radical)*W) := by rw [C.stable_add_radical,one_mul]
    _ = chiralTrace Γ (C.stable*W)+chiralTrace Γ (C.radical*W) := by
      unfold chiralTrace
      rw [add_mul,Matrix.mul_add,Matrix.trace_add]
    _ = _ := by rw [he,zero_add]

theorem hodge_chiral_localization (Γ d W : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ))
    (hΓ : Γ*d= -(d*Γ)) (hΓ' : Γ*dᵀ= -(dᵀ*Γ)) (hW : Commute W (dirac d dᵀ)) :
    chiralTrace Γ W = chiralTrace Γ (C.radical*W) := by
  have h := chiral_drazin_localization Γ (dirac d dᵀ) W (diracDrazin d hd C)
    (chirality_dirac Γ d dᵀ hΓ hΓ') hW
  simpa only [dirac_drazin_radical] using h

/-- Finite McKean–Singer identity at the identity observable. -/
theorem harmonic_chiral_index (Γ d : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ))
    (hΓ : Γ*d= -(d*Γ)) (hΓ' : Γ*dᵀ= -(dᵀ*Γ)) :
    chiralTrace Γ C.radical = Γ.trace := by
  have h := hodge_chiral_localization Γ d 1 hd C hΓ hΓ' (Commute.one_left _)
  simpa [chiralTrace] using h.symm

/-- On a genuine even/odd finite complex the harmonic supertrace equals
the difference of the original graded dimensions. -/
def grading {α β : Type*} [DecidableEq α] [DecidableEq β] : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  diagonal (Sum.elim (fun _ : α => 1) (fun _ : β => -1))

theorem grading_trace {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    (grading (α := α) (β := β)).trace = (Fintype.card α : ℝ)-(Fintype.card β : ℝ) := by
  simp [grading,Matrix.trace,Fintype.sum_sum_type,sub_eq_add_neg]

theorem graded_hodge_index {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (d : Matrix (α ⊕ β) (α ⊕ β) ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ))
    (hΓ : grading*d= -(d*grading)) (hΓ' : grading*dᵀ= -(dᵀ*grading)) :
    chiralTrace grading C.radical = (Fintype.card α : ℝ)-(Fintype.card β : ℝ) := by
  rw [harmonic_chiral_index _ d hd C hΓ hΓ',grading_trace]

/-- A certified inverse commutes with everything commuting with its pencil. -/
theorem certificate_commute {H : Matrix ι ι ℝ} (C : InverseCertificate H)
    (B : Matrix ι ι ℝ) (hB : Commute B H) : Commute C.inverse B := by
  change C.inverse*B=B*C.inverse
  calc
    _ = C.inverse*B*(H*C.inverse) := by rw [C.right,mul_one]
    _ = C.inverse*(B*H)*C.inverse := by noncomm_ring
    _ = (C.inverse*H)*B*C.inverse := by rw [hB.eq]; noncomm_ring
    _ = _ := by rw [C.left,one_mul]

theorem hodge_chiral_resolvent (Γ d : Matrix ι ι ℝ) (hd : d*d=0)
    (C : DrazinWitness (laplacian d dᵀ)) (z : ℝ) (hz : z ≠ 0)
    (R : InverseCertificate (pencil (laplacian d dᵀ) z))
    (hΓ : Γ*d= -(d*Γ)) (hΓ' : Γ*dᵀ= -(dᵀ*Γ)) :
    chiralTrace Γ R.inverse = z⁻¹ * chiralTrace Γ C.radical := by
  have hδ : dᵀ*dᵀ=0 := by simpa [transpose_mul] using congrArg Matrix.transpose hd
  have hD : Commute (dirac d dᵀ) (laplacian d dᵀ) := by
    rw [← dirac_square _ _ hd hδ]
    exact (Commute.refl _).mul_right (Commute.refl _)
  have hp : Commute (dirac d dᵀ) (pencil (laplacian d dᵀ) z) := by
    unfold pencil
    exact ((Commute.one_right _).smul_right z).sub_right hD
  rw [hodge_chiral_localization Γ d R.inverse hd C hΓ hΓ' (certificate_commute R _ hp)]
  have hQ := symmetric_drazin_semisimple _ (hodge_symmetry d) C
  have hQ' : C.radical * laplacian d dᵀ=0 := by rw [← C.radical_commutes.eq,hQ]
  have h : C.radical*pencil (laplacian d dᵀ) z = z • C.radical := by
    rw [pencil,Matrix.mul_sub,Matrix.mul_smul,mul_one,hQ',sub_zero]
  have hR : C.radical*R.inverse = z⁻¹ • C.radical := by
    have hh := congrArg (fun M => M*R.inverse) h
    rw [mul_assoc,R.right,mul_one,Matrix.smul_mul] at hh
    calc
      _ = z⁻¹ • (z • (C.radical*R.inverse)) := by rw [smul_smul,inv_mul_cancel₀ hz,one_smul]
      _ = _ := congrArg (fun M => z⁻¹ • M) hh.symm
  rw [hR]
  unfold chiralTrace
  rw [Matrix.mul_smul,Matrix.trace_smul]
  rfl

/-- A Laplacian Green certificate has no higher radical jet, even after
a curvature weight is inserted. -/
theorem hodge_weightedJet_order_zero (d W : Matrix ι ι ℝ)
    (C : DrazinWitness (laplacian d dᵀ)) :
    weightedJet (laplacian d dᵀ) C W =
      ((W*C.radical).trace : ℂ) • TemperedDistribution.delta (0 : ℝ) := by
  unfold weightedJet jet
  rw [Finset.sum_eq_single 0]
  · simp [moment,deltaDerivative]
  · intro j hj hj0
    simp [moment,symmetric_drazin_semisimple _ (hodge_symmetry d) C,zero_pow hj0]
    ext f
    simp
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

end InfoGeometry.Canonical.ChiralHodgeIndexTrace
