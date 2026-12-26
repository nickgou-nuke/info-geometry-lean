/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.DrazinPeirceSpectralResolvent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ChiralHodgeDrazinAlgebra
open DrazinPeirceSpectralResolvent

variable {R : Type*} [Ring R]

def dirac (d δ : R) : R := d+δ
def laplacian (d δ : R) : R := d*δ+δ*d

theorem dirac_square (d δ : R) (hd : d*d=0) (hδ : δ*δ=0) :
    dirac d δ * dirac d δ = laplacian d δ := by
  unfold dirac laplacian
  noncomm_ring [hd,hδ]

theorem differential_commutes (d δ : R) (hd : d*d=0) :
    Commute d (laplacian d δ) := by
  change d*(d*δ+δ*d)=(d*δ+δ*d)*d
  rw [mul_add,add_mul,← mul_assoc d d δ,hd,zero_mul,zero_add, mul_assoc δ d d,hd,mul_zero,add_zero,mul_assoc]

theorem codifferential_commutes (d δ : R) (hδ : δ*δ=0) :
    Commute δ (laplacian d δ) := by
  change δ*(d*δ+δ*d)=(d*δ+δ*d)*δ
  rw [mul_add,add_mul,← mul_assoc δ δ d,hδ,zero_mul,add_zero, mul_assoc d δ δ,hδ,mul_zero,zero_add,mul_assoc]

theorem chirality_dirac (Γ d δ : R) (hd : Γ*d= -(d*Γ)) (hδ : Γ*δ= -(δ*Γ)) :
    Γ*dirac d δ = -(dirac d δ*Γ) := by
  unfold dirac
  rw [mul_add, add_mul, hd,hδ,neg_add]

theorem chirality_laplacian (Γ d δ : R) (hd : Γ*d= -(d*Γ)) (hδ : Γ*δ= -(δ*Γ)) :
    Commute Γ (laplacian d δ) := by
  change Γ*(d*δ+δ*d)=(d*δ+δ*d)*Γ
  rw [mul_add, ← mul_assoc, hd, neg_mul, mul_assoc d Γ δ, hδ, mul_neg, neg_neg,
    ← mul_assoc, ← mul_assoc Γ δ d, hδ, neg_mul, mul_assoc δ Γ d, hd, mul_neg,
    neg_neg, ← mul_assoc, add_mul]

/-- On an index-one radical, every commutant of H commutes with its
certified inverse. No extra commutation hypothesis on the inverse. -/
theorem semisimple_commutant {H : R} (C : DrazinWitness H)
    (hQ : H*C.radical=0) (B : R) (hB : Commute B H) :
    Commute B C.inverse := by
  have hL : C.radical*H=0 := by rw [← C.radical_commutes.eq,hQ]
  have h₁ : C.radical*B*C.stable=0 := by
    unfold DrazinWitness.stable
    rw [mul_assoc, ← mul_assoc B H C.inverse, hB.eq, mul_assoc, ← mul_assoc C.radical H, hL,zero_mul]
  have h₂ : C.stable*B*C.radical=0 := by
    unfold DrazinWitness.stable
    rw [C.commute, mul_assoc C.inverse H B, ← hB.eq, mul_assoc, mul_assoc, hQ, mul_zero,mul_zero]
  have hP : B*C.stable=C.stable*B := by
    calc
      _ = (C.stable+C.radical)*B*C.stable := by rw [C.stable_add_radical,one_mul]
      _ = C.stable*B*C.stable := by rw [add_mul,add_mul,h₁,add_zero]
      _ = C.stable*B*(C.stable+C.radical) := by rw [mul_add,h₂,add_zero]
      _ = _ := by rw [C.stable_add_radical,mul_one]
  change B*C.inverse=C.inverse*B
  calc
    _ = B*(C.stable*C.inverse) := by rw [C.inverse_support_left]
    _ = C.stable*B*C.inverse := by rw [← mul_assoc,hP]
    _ = C.inverse*H*B*C.inverse := by rw [DrazinWitness.stable,C.commute]
    _ = C.inverse*(B*(H*C.inverse)) := by rw [mul_assoc C.inverse H B, ← hB.eq]; noncomm_ring
    _ = C.inverse*(B*C.stable) := rfl
    _ = _ := by rw [hP,← mul_assoc,C.inverse_support_right]

def exactProjector (d δ G : R) : R := d*δ*G
def coexactProjector (d δ G : R) : R := δ*d*G

/-- The Hodge splitting into exact, coexact and harmonic components. -/
theorem hodge_sum (d δ : R) (C : DrazinWitness (laplacian d δ)) :
    exactProjector d δ C.inverse + coexactProjector d δ C.inverse + C.radical = 1 := by
  unfold exactProjector coexactProjector
  rw [← add_mul, ← laplacian, ← DrazinWitness.stable, C.stable_add_radical]

theorem hodge_cross_zero (d δ G : R) (hd : d*d=0) (hδ : δ*δ=0)
    (hg : Commute G d) (hg' : Commute G δ) :
    exactProjector d δ G * coexactProjector d δ G = 0 ∧
      coexactProjector d δ G * exactProjector d δ G = 0 := by
  unfold exactProjector coexactProjector
  have h1 := hg.eq
  have h2 := hg'.eq
  constructor
  · calc
      _ = d*δ*(G*δ)*d*G := by noncomm_ring
      _ = d*(δ*δ)*G*d*G := by rw [h2]; noncomm_ring
      _ = 0 := by rw [hδ]; simp
  · calc
      _ = δ*d*(G*d)*δ*G := by noncomm_ring
      _ = δ*(d*d)*G*δ*G := by rw [h1]; noncomm_ring
      _ = 0 := by rw [hd]; simp

theorem hodge_projectors (d δ : R) (hd : d*d=0) (hδ : δ*δ=0)
    (C : DrazinWitness (laplacian d δ)) (hQ : laplacian d δ * C.radical=0) :
    exactProjector d δ C.inverse * exactProjector d δ C.inverse = exactProjector d δ C.inverse ∧
      coexactProjector d δ C.inverse * coexactProjector d δ C.inverse = coexactProjector d δ C.inverse := by
  have hg := (semisimple_commutant C hQ d (differential_commutes d δ hd)).symm
  have hg' := (semisimple_commutant C hQ δ (codifferential_commutes d δ hδ)).symm
  have hs : exactProjector d δ C.inverse + coexactProjector d δ C.inverse = C.stable := by
    unfold exactProjector coexactProjector
    rw [← add_mul, ← laplacian]
    rfl
  have he : exactProjector d δ C.inverse * C.stable = exactProjector d δ C.inverse := by
    unfold exactProjector
    rw [mul_assoc, C.inverse_support_right]
  have hc : coexactProjector d δ C.inverse * C.stable = coexactProjector d δ C.inverse := by
    unfold coexactProjector
    rw [mul_assoc, C.inverse_support_right]
  obtain ⟨h₁,h₂⟩ := hodge_cross_zero d δ C.inverse hd hδ hg hg'
  rw [← hs,mul_add,h₁,add_zero] at he
  rw [← hs,mul_add,h₂,zero_add] at hc
  exact ⟨he,hc⟩

end InfoGeometry.Canonical.ChiralHodgeDrazinAlgebra
