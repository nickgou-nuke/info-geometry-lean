/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Nuclear.FixedJMajoranaConstellationBridge
import InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge

/-!
# Canonical BCS pair as a fixed-spin Majorana constellation

This bridge identifies the projective polynomial of one normalized, real-gauge
canonical BCS pair with a fixed `j = 1/2` Majorana polynomial, including the
fully occupied case whose star is at infinity.  It is a statement about one
two-level pair sector.  It does not identify a many-pair RHB vacuum with a
single fixed-total-spin state, and it does not identify the pair Bloch sphere
with the Lorentzian Dirac-Krein carrier.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.CanonicalBCSPairMajoranaSpinHalfBridge

open InfoGeometry.Nuclear.FixedJMajoranaConstellationBridge
open InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge

/-- The fixed-spin `j = 1/2` constellation determined by one canonical BCS pair.
For `n < 1` the star is the finite root `v/u`; at `n = 1` it is the South-Pole
point at infinity. -/
def canonicalBCSPairConstellation (d : CanonicalBCSPairData) :
    FixedJMajoranaConstellation 1 :=
  if _h : d.occupation = 1 then
    constellationWithInf 1 0 Fin.elim0
  else
    vietaConstellation 1 (fun _ =>
      ((bcsPairHoleAmplitude d / bcsPairParticleAmplitude d : ℝ) : ℂ))

/-- The BCS homogeneous polynomial is a nonzero scalar multiple of the
fixed-spin Majorana polynomial, in both the finite-root and infinite-root
cases. -/
theorem bcsPairPolynomial_eq_scaled_fixedJ
    (d : CanonicalBCSPairData) (U V : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧
      bcsPairMajoranaHomogeneousPolynomial d U V =
        c * homogMajoranaPoly 1 (canonicalBCSPairConstellation d).state U V := by
  by_cases hocc : d.occupation = 1
  · have hu : bcsPairParticleAmplitude d = 0 := by
      have hs := bcsPairParticleAmplitude_sq d
      rw [hocc] at hs
      simp at hs
      nlinarith
    have hpoly :
        homogMajoranaPoly 1 (constellationWithInf 1 0 Fin.elim0).state U V = U := by
      have hfac := (constellationWithInf 1 0 Fin.elim0).homog_factorization U V
      have hstar : (constellationWithInf 1 0 Fin.elim0).starsAffine 0 = none :=
        constellationWithInf_spinHalf_southPole.1
      simpa [constellationWithInf, hstar] using hfac
    refine ⟨-1, by norm_num, ?_⟩
    have hv : bcsPairHoleAmplitude d = 1 := by
      simp [bcsPairHoleAmplitude, hocc]
    have hC : canonicalBCSPairConstellation d =
        constellationWithInf 1 0 Fin.elim0 := by
      simp [canonicalBCSPairConstellation, hocc]
    rw [bcsPairMajoranaHomogeneousPolynomial, hu, hv, hC, hpoly]
    simp
  · have hnlt : d.occupation < 1 := lt_of_le_of_ne d.occupation_le_one hocc
    have hu : 0 < bcsPairParticleAmplitude d := bcsPairParticleAmplitude_pos hnlt
    let r : ℝ := bcsPairHoleAmplitude d / bcsPairParticleAmplitude d
    have hpoly :
        homogMajoranaPoly 1
          (vietaConstellation 1 (fun _ => (r : ℂ))).state U V =
          V - (r : ℂ) * U := by
      change homogMajoranaPoly 1
          (vietaKet 1 (fun _ => (r : ℂ))) U V = V - (r : ℂ) * U
      rw [homogMajoranaPoly_vietaKet]
      simp
    have hratio :
        (bcsPairParticleAmplitude d : ℂ) * (r : ℂ) =
          (bcsPairHoleAmplitude d : ℂ) := by
      dsimp [r]
      exact_mod_cast (mul_div_cancel₀ (bcsPairHoleAmplitude d) hu.ne')
    have hC : canonicalBCSPairConstellation d =
        vietaConstellation 1 (fun _ => (r : ℂ)) := by
      simp [canonicalBCSPairConstellation, hocc, r]
    refine ⟨(bcsPairParticleAmplitude d : ℂ), by exact_mod_cast hu.ne', ?_⟩
    rw [bcsPairMajoranaHomogeneousPolynomial, hC, hpoly]
    calc (bcsPairParticleAmplitude d : ℂ) * V -
          (bcsPairHoleAmplitude d : ℂ) * U
        = (bcsPairParticleAmplitude d : ℂ) * V -
            ((bcsPairParticleAmplitude d : ℂ) * (r : ℂ)) * U := by rw [hratio]
      _ = (bcsPairParticleAmplitude d : ℂ) *
            (V - (r : ℂ) * U) := by ring

end InfoGeometry.Synthesis.CanonicalBCSPairMajoranaSpinHalfBridge
