/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Nuclear.MajoranaConstellationMultipoles
import InfoGeometry.Canonical.ZetaLogarithmicPoleCirclePeriod
import InfoGeometry.Canonical.LogDerivativeLocalFactorizationBridge
import InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
import InfoGeometry.Clifford.Cl44Cl11Periodicity
import InfoGeometry.OperatorAlgebra.IwasawaKANPositiveConeDeWitt
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebra.DeWittPeirceSuperalgebra
import InfoGeometry.Synthesis.PlatonicMissingLinkBridge
import InfoGeometry.OperatorAlgebra.HalmosTwoProjectionBruhatHorizon
import InfoGeometry.Nuclear.Pr134ChiralTriadMajoranaBridge
import InfoGeometry.Holographic.BoundaryReconstruction

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Punctured Celestial Spheres, de Rham Log Monodromy, DeWitt–Peirce Split, and Projective Nuclear Holography

Unified formalization composing all 13 existing repository owners across the four archetypes:

1. **Punctured Celestial Sphere (`ℂP¹ \ {z₁, …, z_n}` & Borel–Weil Divisor)**:
   - `monicMajoranaDivisor` and `puncturedCP1`, non-vanishing on the punctured sphere,
     direct composition with `MajoranaSpinCoherentVietaBridge.vietaKet`, `majoranaPoly_vietaKet`,
     `vietaKet_perm`, `vietaKet_const`, and `spin1VietaKet`.
   - `starChordalSqDist`, chordal Bloch identity `‖n_w - n_z‖² = 2 - 2 (n_w · n_z)`,
     and exact `SU(2)` Möbius invariance via `mobiusSU2_preserves_chordal_overlap`.

2. **de Rham Cohomology, Logarithmic Monodromy & Chiral Barrier**:
   - `majoranaLogOneForm` and `majoranaNormalizedLogForm`, exact logarithmic derivative of
     `monicMajoranaDivisor` on `puncturedCP1`.
   - Contour period via `circleIntegral` and `ZetaLogarithmicPoleCirclePeriod.logarithmicPole`
     (handling its explicit minus sign): normalized period equals the exact count of enclosed stars,
     residue `+1` per simple star, positive multiplicity `+(μ : ℂ)` via
     `LogDerivativeLocalFactorizationBridge.normalized_logDerivative_circleIntegral_eq_neg_natCast_derived`,
     and non-exactness witness `majoranaLogOneForm_nonexact_of_nonempty` in `H¹_dR`.
   - Decoupled Berry monodromy (`berry_pi_diabolical_encirclement_uniform` + `diracMonopoleConn (π/2)`)
     vs. quartic root-collision threshold `triaxial_quartic_equatorial_threshold` at `γ_c = 30° = π/6`.

3. **The Two Sheets, DeWitt–Peirce Split, Potapov–Ginzburg & Kato–Bruhat Horizon**:
   - Concrete `nambu4TripotentFrame` (`Pp = pPP`, `Pm = pMM`, `P0 = pMP + pPM` via `peirce4_complete`)
     and Nambu particle-hole `nambuParticleHoleTripotentFrame` (`Pp = pPP + pMP`, `Pm = pPM + pMM`),
     `tripotentBody`, `tripotentCrossTalk`, `rhbBlock4_even_pairing_in_crossTalk`, plus bridges to
     `DeWittPeirceSuperalgebra.ChiralPeirceSystem`, `Cl44Cl11Periodicity.majoranaProj_laws`, and
     `RelativisticNambuPeirceKreinRHB.K_parakahler_sq`.
   - Iwasawa `KAN` DeWitt metric (`kanPullbackY2_poincare_dewitt`), Potapov–Ginzburg unit-ball
     compactification (`pg_isometry_iff_krein_isometry`), and Kato–Bruhat horizon crossing
     (`¬ IsUnit (PlatonicMissingLinkBridge.katoUpsilon P Q)` when `H.P₀ ≠ 0`).

4. **Projective & Holographic Nuclear Encoding & Permutation-Invariant 3D Aplanarity**:
   - Homogeneous Borel–Weil polynomial `majoranaHomogPoly`, dehomogenization, projective scaling,
     and `BoundaryReconstruction.reconstruction_idempotent` bulk-boundary split.
   - Gram determinant identity `chiralDet3_sq_eq_gram3_det` (`O(3)` invariance) and exact Platonic
     benchmarks of `Pr134ChiralTriadMajoranaBridge.majoranaAplanarity` /
     `majoranaAplanarityNormalized` / `majoranaAplanarity_eq_zero_iff_planar`
     (`128/9` & `2/9` for `regularTetrahedron4`, `48` & `2/9` for `regularOctahedron6`, `0` for
     `planarSquare4` and `axial4`).
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.PuncturedCelestialDeRhamPeirceHolographyBridge

open scoped BigOperators Matrix
open InfoGeometry.Canonical
open InfoGeometry.Nuclear
open InfoGeometry.Clifford
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Algebra
open InfoGeometry.Synthesis
open InfoGeometry.Holographic

-- ============================================================================
-- Section 1: Punctured Celestial Sphere (ℂP¹ \ {z₁, …, zₙ}) & Divisor
-- ============================================================================

section PuncturedCelestialSphere

/-- Monic Majorana divisor polynomial `aLead * ∏ m, (z - stars m)` on `ℂ`. -/
def monicMajoranaDivisor {n : ℕ} (aLead : ℂ) (stars : Fin n → ℂ) (z : ℂ) : ℂ :=
  aLead * ∏ m : Fin n, (z - stars m)

/-- Punctured Riemann sphere `ℂP¹ \ {stars 0, …, stars (n - 1)}` (affine chart `ℂ`). -/
def puncturedCP1 {n : ℕ} (stars : Fin n → ℂ) : Set ℂ :=
  {z : ℂ | ∀ m : Fin n, z ≠ stars m}

/-- For `aLead ≠ 0`, `monicMajoranaDivisor` vanishes iff `z` coincides with one of the Majorana stars. -/
theorem monicMajoranaDivisor_eq_zero_iff {n : ℕ} {aLead : ℂ} (ha : aLead ≠ 0)
    (stars : Fin n → ℂ) (z : ℂ) :
    monicMajoranaDivisor aLead stars z = 0 ↔ ∃ m : Fin n, z = stars m := by
  unfold monicMajoranaDivisor
  rw [mul_eq_zero, or_iff_right ha, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]

/-- On `puncturedCP1 stars`, `monicMajoranaDivisor` is everywhere nonzero. -/
theorem monicMajoranaDivisor_ne_zero_on_puncturedCP1 {n : ℕ} {aLead : ℂ} (ha : aLead ≠ 0)
    {stars : Fin n → ℂ} {z : ℂ} (hz : z ∈ puncturedCP1 stars) :
    monicMajoranaDivisor aLead stars z ≠ 0 := by
  rw [ne_eq, monicMajoranaDivisor_eq_zero_iff ha]
  rintro ⟨m, rfl⟩
  exact hz m rfl

/-- Exact Borel–Weil / Vieta composition: `monicMajoranaDivisor` equals `aLead` times
`MajoranaSpinCoherentVietaBridge.majoranaPoly n (vietaKet n stars) z`, is invariant under root
permutations `stars ∘ σ`, and recovers spin-coherent and spin-1 Vieta kets. -/
theorem monicMajoranaDivisor_eq_smul_majoranaPoly_vietaKet {n : ℕ} (aLead : ℂ)
    (stars : Fin n → ℂ) (z : ℂ) :
    monicMajoranaDivisor aLead stars z =
      aLead * MajoranaSpinCoherentVietaBridge.majoranaPoly n
        (MajoranaSpinCoherentVietaBridge.vietaKet n stars) z := by
  unfold monicMajoranaDivisor
  rw [MajoranaSpinCoherentVietaBridge.majoranaPoly_vietaKet]

theorem monicMajoranaDivisor_perm {n : ℕ} (aLead : ℂ) (σ : Equiv.Perm (Fin n))
    (stars : Fin n → ℂ) (z : ℂ) :
    monicMajoranaDivisor aLead (stars ∘ σ) z = monicMajoranaDivisor aLead stars z := by
  rw [monicMajoranaDivisor_eq_smul_majoranaPoly_vietaKet,
    monicMajoranaDivisor_eq_smul_majoranaPoly_vietaKet,
    MajoranaSpinCoherentVietaBridge.vietaKet_perm]

theorem monicMajoranaDivisor_const_eq_spinCoherent {n : ℕ} (aLead α z : ℂ) :
    monicMajoranaDivisor aLead (fun _ : Fin n => α) z =
      aLead * MajoranaSpinCoherentVietaBridge.majoranaPoly n
        (MajoranaSpinCoherentVietaBridge.spinCoherentUnnorm n α) z := by
  rw [monicMajoranaDivisor_eq_smul_majoranaPoly_vietaKet,
    MajoranaSpinCoherentVietaBridge.vietaKet_const]

theorem monicMajoranaDivisor_spin1_eq_vieta (aLead r₁ r₂ z : ℂ) :
    monicMajoranaDivisor aLead ![r₁, r₂] z =
      aLead * MajoranaSpinCoherentVietaBridge.majoranaPoly 2
        (MajoranaSpinCoherentVietaBridge.spin1VietaKet r₁ r₂) z := by
  rw [MajoranaSpinCoherentVietaBridge.majoranaPoly_spin1_vieta]
  unfold monicMajoranaDivisor
  rw [Fin.prod_univ_two]
  simp

/-- Squared Euclidean chordal distance `‖n(w) - n(z)‖²` on `S² ⊂ ℝ³` between two stereographic
Majorana stars `w, z : ℂ`. -/
noncomputable def starChordalSqDist (w z : ℂ) : ℝ :=
  let nw := MajoranaSpinCoherentVietaBridge.stereoS2 w
  let nz := MajoranaSpinCoherentVietaBridge.stereoS2 z
  (nw.1 - nz.1) ^ 2 + (nw.2.1 - nz.2.1) ^ 2 + (nw.2.2 - nz.2.2) ^ 2

private lemma vieta_stereoS2_unit_norm (z : ℂ) :
    let nz := MajoranaSpinCoherentVietaBridge.stereoS2 z
    nz.1 ^ 2 + nz.2.1 ^ 2 + nz.2.2 ^ 2 = 1 := by
  dsimp only [MajoranaSpinCoherentVietaBridge.stereoS2]
  have hden : 1 + Complex.normSq z ≠ 0 :=
    (MajoranaSpinCoherentVietaBridge.one_add_normSq_pos z).ne'
  have hns : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  have hden' : 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := by rw [← hns]; exact hden
  rw [hns]
  field_simp [hden']
  ring

/-- Exact chordal-overlap identity:
`‖n_w - n_z‖² = 2 - 2 (n_w · n_z) = 4 * (1 - |1 + w̄ z|² / ((1 + |w|²)(1 + |z|²)))`. -/
theorem chordalSqDist_eq_two_sub_two_dot (w z : ℂ) :
    let nw := MajoranaSpinCoherentVietaBridge.stereoS2 w
    let nz := MajoranaSpinCoherentVietaBridge.stereoS2 z
    starChordalSqDist w z = 2 - 2 * (nw.1 * nz.1 + nw.2.1 * nz.2.1 + nw.2.2 * nz.2.2) ∧
    starChordalSqDist w z =
      4 * (1 - Complex.normSq (1 + star w * z) /
        ((1 + Complex.normSq w) * (1 + Complex.normSq z))) := by
  intro nw nz
  have hw := vieta_stereoS2_unit_norm w
  have hz := vieta_stereoS2_unit_norm z
  have hdot : starChordalSqDist w z =
      2 - 2 * (nw.1 * nz.1 + nw.2.1 * nz.2.1 + nw.2.2 * nz.2.2) := by
    unfold starChordalSqDist
    dsimp only [nw, nz] at hw hz ⊢
    linear_combination hw + hz
  refine ⟨hdot, ?_⟩
  have hch := MajoranaSpinCoherentVietaBridge.spinCoherent_chordal_overlap_eq_bloch w z
  dsimp only at hch
  rw [hdot, hch]
  ring

/-- Rigid `SU(2)` Möbius covariance preserves all pairwise Euclidean spherical distances between
Majorana stars on `S²`. -/
theorem mobiusSU2_preserves_star_chordal_dist {a b w z : ℂ}
    (hdet : Complex.normSq a + Complex.normSq b = 1)
    (hw : -star b * w + star a ≠ 0)
    (hz : -star b * z + star a ≠ 0) :
    starChordalSqDist
      (MajoranaSpinCoherentVietaBridge.mobiusSU2 a b w)
      (MajoranaSpinCoherentVietaBridge.mobiusSU2 a b z) =
    starChordalSqDist w z := by
  rw [(chordalSqDist_eq_two_sub_two_dot
    (MajoranaSpinCoherentVietaBridge.mobiusSU2 a b w)
    (MajoranaSpinCoherentVietaBridge.mobiusSU2 a b z)).2,
    (chordalSqDist_eq_two_sub_two_dot w z).2,
    MajoranaSpinCoherentVietaBridge.mobiusSU2_preserves_chordal_overlap hdet hw hz]

end PuncturedCelestialSphere

-- ============================================================================
-- Section 2: de Rham Cohomology, Logarithmic Monodromy & Chiral Barrier
-- ============================================================================

section DeRhamLogMonodromy

open Classical

/-- Unnormalized Majorana logarithmic 1-form coefficient `∑ m, (z - stars m)⁻¹`. -/
noncomputable def majoranaLogOneForm {n : ℕ} (stars : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∑ m : Fin n, (z - stars m)⁻¹

/-- Normalized Majorana logarithmic 1-form `(2πi)⁻¹ ∑ m, (z - stars m)⁻¹ ∈ H¹_dR(ℂP¹ \ {z_m})`. -/
noncomputable def majoranaNormalizedLogForm {n : ℕ} (stars : Fin n → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ * majoranaLogOneForm stars z

private lemma hasDerivAt_finset_prod_sub (s : Finset ℕ) (stars : ℕ → ℂ) (z : ℂ) :
    HasDerivAt (fun w => ∏ m ∈ s, (w - stars m))
      (∑ m ∈ s, ∏ k ∈ s.erase m, (z - stars k)) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hlin : HasDerivAt (fun w : ℂ => w - stars a) 1 z :=
      (hasDerivAt_id z).sub_const (stars a)
    have hmul := hlin.mul ih
    have hfun : ((fun w : ℂ => w - stars a) * (fun w : ℂ => ∏ m ∈ s, (w - stars m))) =
        (fun w : ℂ => ∏ m ∈ insert a s, (w - stars m)) := by
      ext w
      simp [Finset.prod_insert ha]
    rw [hfun] at hmul
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    have hterm_eq : ∀ m ∈ s,
        (z - stars a) * ∏ k ∈ s.erase m, (z - stars k) =
          ∏ k ∈ (insert a s).erase m, (z - stars k) := by
      intro m hm
      have hne : m ≠ a := fun h => ha (h ▸ hm)
      have her : (insert a s).erase m = insert a (s.erase m) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_insert]
        by_cases hka : k = a
        · subst hka; simp [hne.symm]
        · simp [hka]
      have ha_not : a ∉ s.erase m := fun h => ha (Finset.mem_of_mem_erase h)
      rw [her, Finset.prod_insert ha_not]
    rw [Finset.sum_congr rfl hterm_eq]
    ring

private lemma hasDerivAt_fin_prod_sub {n : ℕ} (stars : Fin n → ℂ) (z : ℂ) :
    HasDerivAt (fun w => ∏ m : Fin n, (w - stars m))
      (∑ m : Fin n, ∏ k ∈ Finset.univ.erase m, (z - stars k)) z := by
  let starsN : ℕ → ℂ := fun m => if hm : m < n then stars ⟨m, hm⟩ else 0
  have hprod : (fun w : ℂ => ∏ m : Fin n, (w - stars m)) =
      (fun w : ℂ => ∏ m ∈ Finset.range n, (w - starsN m)) := by
    ext w
    rw [← Fin.prod_univ_eq_prod_range (fun m => w - starsN m)]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [starsN, m.isLt]
  have hder := hasDerivAt_finset_prod_sub (Finset.range n) starsN z
  rw [← hprod] at hder
  refine hder.congr_deriv ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hmap : (Finset.univ.erase m).map emb = (Finset.range n).erase m.val := by
    ext k
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_range, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, ⟨hj_ne, _⟩, rfl⟩
      exact ⟨Fin.val_ne_of_ne hj_ne, j.isLt⟩
    · rintro ⟨hk_ne, hk_lt⟩
      exact ⟨⟨k, hk_lt⟩, ⟨fun h => hk_ne (congrArg Fin.val h), Finset.mem_univ _⟩, rfl⟩
  rw [← hmap, Finset.prod_map]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [emb, starsN, k.isLt]

/-- Exact derivative of `monicMajoranaDivisor aLead stars` on `ℂ` (and in logarithmic form on
`puncturedCP1 stars`). -/
theorem monicMajoranaDivisor_hasDerivAt {n : ℕ} (aLead : ℂ) (stars : Fin n → ℂ) (z : ℂ) :
    HasDerivAt (monicMajoranaDivisor aLead stars)
      (aLead * ∑ m : Fin n, ∏ k ∈ Finset.univ.erase m, (z - stars k)) z := by
  have h := (hasDerivAt_fin_prod_sub stars z).const_mul aLead
  exact h

/-- On `puncturedCP1 stars`, the logarithmic derivative of `monicMajoranaDivisor` equals
`majoranaLogOneForm stars z`. -/
theorem monicMajoranaDivisor_logDeriv_eq_logOneForm {n : ℕ} {aLead : ℂ} (ha : aLead ≠ 0)
    {stars : Fin n → ℂ} {z : ℂ} (hz : z ∈ puncturedCP1 stars) :
    deriv (monicMajoranaDivisor aLead stars) z / monicMajoranaDivisor aLead stars z =
      majoranaLogOneForm stars z := by
  have hder := (monicMajoranaDivisor_hasDerivAt aLead stars z).deriv
  have hPne : monicMajoranaDivisor aLead stars z ≠ 0 :=
    monicMajoranaDivisor_ne_zero_on_puncturedCP1 ha hz
  rw [hder]
  unfold monicMajoranaDivisor majoranaLogOneForm
  have hterm : ∀ m : Fin n,
      (∏ k ∈ Finset.univ.erase m, (z - stars k)) =
        (∏ k : Fin n, (z - stars k)) * (z - stars m)⁻¹ := by
    intro m
    have hzm : z - stars m ≠ 0 := sub_ne_zero.mpr (hz m)
    have hsplit : (z - stars m) * ∏ k ∈ Finset.univ.erase m, (z - stars k) =
        ∏ k : Fin n, (z - stars k) :=
      Finset.mul_prod_erase Finset.univ (fun k => z - stars k) (Finset.mem_univ m)
    calc ∏ k ∈ Finset.univ.erase m, (z - stars k)
        = ((z - stars m) * ∏ k ∈ Finset.univ.erase m, (z - stars k)) * (z - stars m)⁻¹ := by
          field_simp [hzm]
      _ = (∏ k : Fin n, (z - stars k)) * (z - stars m)⁻¹ := by rw [hsplit]
  simp_rw [hterm, ← Finset.mul_sum]
  have hprod_ne : (∏ k : Fin n, (z - stars k)) ≠ 0 := by
    intro hp
    apply hPne
    simp [monicMajoranaDivisor, hp]
  field_simp [ha, hprod_ne]

private lemma circleIntegrable_sub_inv_of_dist_ne (rho c : ℂ) {R : ℝ} (hR : 0 < R)
    (hne : ‖rho - c‖ ≠ R) :
    CircleIntegrable (fun z : ℂ => (z - rho)⁻¹) c R := by
  have hcont : ContinuousOn (fun z : ℂ => (z - rho)⁻¹) (Metric.sphere c R) := by
    refine (Continuous.sub continuous_id continuous_const).continuousOn.inv₀ ?_
    intro z hz hsub
    rw [Metric.mem_sphere] at hz
    have hzr : z = rho := sub_eq_zero.mp hsub
    subst hzr
    rw [Complex.dist_eq] at hz
    exact hne hz
  exact hcont.circleIntegrable hR.le

private lemma star_term_circleIntegral_of_mem_ball (rho c : ℂ) (R : ℝ)
    (hmem : rho ∈ Metric.ball c R) :
    (∮ z in C(c, R), (z - rho)⁻¹) = (2 * Real.pi * Complex.I : ℂ) := by
  have hpole : (fun z : ℂ => (z - rho)⁻¹) =
      fun z => -(ZetaLogarithmicPoleCirclePeriod.logarithmicPole rho 1 z) := by
    ext z
    simp [ZetaLogarithmicPoleCirclePeriod.logarithmicPole, div_eq_mul_inv]
  have hdiff : DifferentiableOn ℂ (fun _ : ℂ => -(1 : ℂ)) (Metric.closedBall c R) :=
    differentiableOn_const (c := -(1 : ℂ))
  have hcauchy := ComplexAnalyticBridge.cauchyIntegralFormulaOnClosedDisc
    (c := c) (w := rho) (f := fun _ : ℂ => -(1 : ℂ)) hdiff hmem
  have hfun : (fun z : ℂ => ZetaLogarithmicPoleCirclePeriod.logarithmicPole rho 1 z) =
      fun z : ℂ => (z - rho)⁻¹ • (-(1 : ℂ)) := by
    ext z
    simp [ZetaLogarithmicPoleCirclePeriod.logarithmicPole, smul_eq_mul, div_eq_mul_inv]
  have hlog : (∮ z in C(c, R), ZetaLogarithmicPoleCirclePeriod.logarithmicPole rho 1 z) =
      -(2 * Real.pi * Complex.I : ℂ) := by
    rw [hfun, hcauchy]
    simp [smul_eq_mul]
  have hneg : (fun z : ℂ => -ZetaLogarithmicPoleCirclePeriod.logarithmicPole rho 1 z) =
      fun z : ℂ => (-1 : ℂ) * ZetaLogarithmicPoleCirclePeriod.logarithmicPole rho 1 z := by
    ext z; ring
  rw [hpole, hneg, circleIntegral.integral_const_mul, hlog]
  ring

private lemma star_term_circleIntegral_of_not_mem_ball (rho c : ℂ) {R : ℝ} (hR : 0 < R)
    (hne : ‖rho - c‖ ≠ R) (hout : rho ∉ Metric.ball c R) :
    (∮ z in C(c, R), (z - rho)⁻¹) = 0 := by
  have hgt : R < ‖rho - c‖ := by
    have hle : R ≤ ‖rho - c‖ := by
      simpa [Metric.mem_ball, Complex.dist_eq, not_lt] using hout
    exact lt_of_le_of_ne hle hne.symm
  have hg : DifferentiableOn ℂ (fun z : ℂ => z - rho) (Metric.closedBall c R) :=
    (differentiable_id.sub_const rho).differentiableOn
  have hh : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.closedBall c R) :=
    differentiableOn_const 1
  have hg0 : ∀ z ∈ Metric.closedBall c R, z - rho ≠ 0 := by
    intro z hz hzr
    have hzr' : z = rho := sub_eq_zero.mp hzr
    subst hzr'
    rw [Metric.mem_closedBall, Complex.dist_eq] at hz
    linarith
  have hz := ZetaLogarithmicPoleCirclePeriod.circleIntegral_div_eq_zero_of_differentiableOn_nonzero
    c (fun z => z - rho) (fun _ => 1) hR.le hg hh hg0
  simpa [one_div] using hz

/-- **Exact Logarithmic Residue Count on `ℂP¹ \ {z_m}`:**
For any star configuration `stars : Fin n → ℂ` avoiding the circle `C(c, R)` (`‖stars m - c‖ ≠ R`),
the normalized logarithmic contour integral equals the exact integer count of enclosed stars
(handling the minus sign of `ZetaLogarithmicPoleCirclePeriod.logarithmicPole` explicitly). -/
theorem majoranaLogOneForm_circleIntegral_eq_enclosed_card {n : ℕ} (stars : Fin n → ℂ)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (havoid : ∀ m : Fin n, ‖stars m - c‖ ≠ R) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(c, R), majoranaLogOneForm stars z) =
      ((Finset.univ.filter (fun m : Fin n => stars m ∈ Metric.ball c R)).card : ℂ) := by
  have hint : ∀ m ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z : ℂ => (z - stars m)⁻¹) c R :=
    fun m _ => circleIntegrable_sub_inv_of_dist_ne (stars m) c hR (havoid m)
  have hsum : (∮ z in C(c, R), majoranaLogOneForm stars z) =
      ∑ m : Fin n, ∮ z in C(c, R), (z - stars m)⁻¹ := by
    unfold majoranaLogOneForm
    exact circleIntegral.integral_fun_sum hint
  have hterm : ∀ m : Fin n,
      (∮ z in C(c, R), (z - stars m)⁻¹) =
        if stars m ∈ Metric.ball c R then (2 * Real.pi * Complex.I : ℂ) else 0 := by
    intro m
    split_ifs with hmem
    · exact star_term_circleIntegral_of_mem_ball (stars m) c R hmem
    · exact star_term_circleIntegral_of_not_mem_ball (stars m) c hR (havoid m) hmem
  rw [hsum]
  simp_rw [hterm]
  have hsplit : (∑ m : Fin n, if stars m ∈ Metric.ball c R then (2 * Real.pi * Complex.I : ℂ) else 0) =
      ((Finset.univ.filter (fun m : Fin n => stars m ∈ Metric.ball c R)).card : ℂ) *
        (2 * Real.pi * Complex.I : ℂ) := by
    rw [← Finset.sum_filter (p := fun m : Fin n => stars m ∈ Metric.ball c R)
      (f := fun _ => (2 * Real.pi * Complex.I : ℂ))]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [hpi]

/-- Simple-star residue `+1`: a circle isolating a single star `stars m₀ = c` yields exact
normalized logarithmic residue `+1`. -/
theorem majoranaLogOneForm_simple_star_residue_one {n : ℕ} (stars : Fin n → ℂ)
    (m₀ : Fin n) {c : ℂ} (hm₀ : stars m₀ = c) {R : ℝ} (hR : 0 < R)
    (hsep : ∀ m : Fin n, m ≠ m₀ → R < ‖stars m - c‖) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(c, R), majoranaLogOneForm stars z) = 1 := by
  have havoid : ∀ m : Fin n, ‖stars m - c‖ ≠ R := by
    intro m
    by_cases hm : m = m₀
    · subst hm; rw [hm₀, sub_self, norm_zero]; exact hR.ne
    · exact (hsep m hm).ne'
  rw [majoranaLogOneForm_circleIntegral_eq_enclosed_card stars c hR havoid]
  have hfilt : Finset.univ.filter (fun m : Fin n => stars m ∈ Metric.ball c R) = {m₀} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Metric.mem_ball,
      Complex.dist_eq]
    constructor
    · intro hlt
      by_contra hne
      have hgt := hsep m hne
      linarith
    · intro hm
      subst hm
      simpa [hm₀] using hR
  rw [hfilt, Finset.card_singleton]
  norm_num

/-- **Multiplicity-`μ` Positive Residue Bridge:**
Composes `LogDerivativeLocalFactorizationBridge.normalized_logDerivative_circleIntegral_eq_neg_natCast_derived`
and negates its minus-sign convention via `circleIntegral.integral_neg` to recover the positive
holomorphic multiplicity `+(μ : ℂ)`. -/
theorem monicMajoranaDivisor_local_multiplicity_residue
    (rho : ℂ) (μ : ℕ) (f g h : ℂ → ℂ) {R : ℝ} (hR : 0 < R) (hμ : 0 < μ)
    (hfactor : f = fun z => (z - rho) ^ μ * g z)
    (hg : DifferentiableOn ℂ g (Metric.closedBall rho R))
    (hh : DifferentiableOn ℂ h (Metric.closedBall rho R))
    (hg_deriv : ∀ z, HasDerivAt g (h z) z)
    (hg0 : ∀ z, g z ≠ 0) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(rho, R), deriv f z / f z) = (μ : ℂ) := by
  have hneg := LogDerivativeLocalFactorizationBridge.normalized_logDerivative_circleIntegral_eq_neg_natCast_derived
    rho μ f g h hR hμ hfactor hg hh hg_deriv hg0
  have hfn : (fun z : ℂ => -(deriv f z / f z)) = fun z : ℂ => (-1 : ℂ) * (deriv f z / f z) := by
    ext z; ring
  have hint_neg : (∮ z in C(rho, R), -(deriv f z / f z)) = -(∮ z in C(rho, R), deriv f z / f z) := by
    rw [hfn, circleIntegral.integral_const_mul]
    ring
  rw [hint_neg, mul_neg] at hneg
  exact neg_inj.mp hneg

/-- **Non-Exactness in `H¹_dR(ℂP¹ \ {z_m})`:**
For any nonempty constellation (`n ≥ 1`), there exists a circle `C(c, R) ⊆ puncturedCP1 stars`
with nonzero period `(∮ z in C(c, R), majoranaLogOneForm stars z) ≠ 0`, obstructing any global
primitive `F` on `puncturedCP1 stars` (or even on `Metric.sphere c R`). -/
theorem majoranaLogOneForm_nonexact_of_nonempty {n : ℕ} (hn : 0 < n) (stars : Fin n → ℂ) :
    ∃ c : ℂ, ∃ R : ℝ, 0 < R ∧
      Metric.sphere c R ⊆ puncturedCP1 stars ∧
      (∮ z in C(c, R), majoranaLogOneForm stars z) ≠ 0 ∧
      ¬ ∃ F : ℂ → ℂ, ∀ z ∈ Metric.sphere c R, HasDerivAt F (majoranaLogOneForm stars z) z := by
  let c : ℂ := stars ⟨0, hn⟩
  let R : ℝ := 1 + ∑ m : Fin n, ‖stars m - c‖
  have hR : 0 < R := by
    have hsum_nn : 0 ≤ ∑ m : Fin n, ‖stars m - c‖ :=
      Finset.sum_nonneg fun m _ => norm_nonneg _
    linarith
  have hlt_all : ∀ m : Fin n, ‖stars m - c‖ < R := by
    intro m
    have hle : ‖stars m - c‖ ≤ ∑ k : Fin n, ‖stars k - c‖ :=
      Finset.single_le_sum (fun k _ => norm_nonneg _) (Finset.mem_univ m)
    dsimp only [R]
    linarith
  have hsphere : Metric.sphere c R ⊆ puncturedCP1 stars := by
    intro z hz m heq
    subst heq
    rw [Metric.mem_sphere, Complex.dist_eq] at hz
    linarith [hlt_all m]
  have havoid : ∀ m : Fin n, ‖stars m - c‖ ≠ R := fun m => (hlt_all m).ne
  have hnorm_int := majoranaLogOneForm_circleIntegral_eq_enclosed_card stars c hR havoid
  have hfilt : Finset.univ.filter (fun m : Fin n => stars m ∈ Metric.ball c R) = Finset.univ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Metric.mem_ball, Complex.dist_eq,
      iff_true]
    exact hlt_all m
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hnorm_int
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint_eq : (∮ z in C(c, R), majoranaLogOneForm stars z) =
      (n : ℂ) * (2 * Real.pi * Complex.I : ℂ) := by
    calc (∮ z in C(c, R), majoranaLogOneForm stars z)
        = (2 * Real.pi * Complex.I : ℂ) *
            ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (∮ z in C(c, R), majoranaLogOneForm stars z)) := by
          field_simp [hpi]
      _ = (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by rw [hnorm_int]
      _ = (n : ℂ) * (2 * Real.pi * Complex.I : ℂ) := mul_comm _ _
  have hint_ne : (∮ z in C(c, R), majoranaLogOneForm stars z) ≠ 0 := by
    rw [hint_eq]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hpi
  refine ⟨c, R, hR, hsphere, hint_ne, ?_⟩
  rintro ⟨F, hF⟩
  have hint_zero : (∮ z in C(c, R), majoranaLogOneForm stars z) = 0 :=
    circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR.le
      (fun z hz => (hF z hz).hasDerivWithinAt)
  exact hint_ne hint_zero

/-- **Decoupled Berry Monodromy Bridge (`π mod 2π`):**
Composes the `L ≥ 3` diabolical loop `berry_pi_diabolical_encirclement_uniform` around
`chiralDoubletHam2` with the equatorial Dirac-monopole holonomy `diracMonopoleConn (π/2)`. -/
theorem diabolical_and_equatorial_berry_monodromy_bridge (L : ℕ) (hL : 3 ≤ L) :
    let θ : ℕ → ℝ := fun m => (m : ℝ) * (2 * Real.pi / (L : ℝ))
    let ψ : ℕ → (Fin 2 → ℝ) := fun m =>
      if m = L then MajoranaSpinCoherentVietaBridge.chiralYrastKet2 (θ 0)
      else MajoranaSpinCoherentVietaBridge.chiralYrastKet2 (θ m)
    (∏ m ∈ Finset.range L, dotProduct (ψ m) (ψ (m + 1))) = -(Real.cos (Real.pi / (L : ℝ))) ^ L ∧
    (∏ m ∈ Finset.range L, dotProduct (ψ m) (ψ (m + 1))) < 0 ∧
    2 * Real.pi * MajoranaConstellationMultipoles.diracMonopoleConn (Real.pi / 2) = -Real.pi ∧
    Complex.exp (Complex.I *
      ((2 * Real.pi * MajoranaConstellationMultipoles.diracMonopoleConn (Real.pi / 2) : ℝ) : ℂ)) = -1 := by
  intro θ ψ
  have hdiab := MajoranaSpinCoherentVietaBridge.berry_pi_diabolical_encirclement_uniform L hL
  have hflux : 2 * Real.pi * MajoranaConstellationMultipoles.diracMonopoleConn (Real.pi / 2) =
      -Real.pi := by
    rw [MajoranaConstellationMultipoles.bruno_monopole_flux_eq_neg_half_solid_angle,
      Real.cos_pi_div_two]
    ring
  refine ⟨hdiab.1, hdiab.2, hflux, ?_⟩
  rw [hflux]
  push_cast
  rw [show Complex.I * -(Real.pi : ℂ) = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

/-- **Planar Chiral-Barrier Quartic Threshold (`γ_c = 30° = π/6`):**
Composes `MajoranaConstellationMultipoles.triaxial_quartic_equatorial_threshold` for the
Bohr `2⁺₂(γ)` amplitudes `(c₀, c₂) = (sin γ, -cos γ / √2)`, proving exact discriminant
vanishing `6 c₀² - 4 c₂² = 0` (`c₀² / c₂² = 2/3`) at `γ = π / 6`. -/
theorem chiral_barrier_gamma_30_deg :
    let c0 := Real.sin (Real.pi / 6)
    let c2 := -Real.cos (Real.pi / 6) / Real.sqrt 2
    c2 ≠ 0 ∧
    6 * c0 ^ 2 - 4 * c2 ^ 2 = 0 ∧
    c0 ^ 2 / c2 ^ 2 = 2 / 3 ∧
    ¬ (6 * c0 ^ 2 - 4 * c2 ^ 2 < 0) ∧
    ¬ (c0 ^ 2 / c2 ^ 2 < 2 / 3) := by
  intro c0 c2
  have hc0 : c0 = 1 / 2 := by simp [c0, Real.sin_pi_div_six]
  have hc2_sq : c2 ^ 2 = 3 / 8 := by
    have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp [c2]
    rw [neg_div, neg_sq, div_pow, hcos, div_pow, hsq3, hsq2]
    norm_num
  have hc2_ne : c2 ≠ 0 := by
    intro h0
    rw [h0] at hc2_sq
    norm_num at hc2_sq
  have hdisc : 6 * c0 ^ 2 - 4 * c2 ^ 2 = 0 := by
    rw [hc0, hc2_sq]; norm_num
  have hratio : c0 ^ 2 / c2 ^ 2 = 2 / 3 := by
    rw [hc0, hc2_sq]; norm_num
  have hnot_lt : ¬ (6 * c0 ^ 2 - 4 * c2 ^ 2 < 0) := by linarith [hdisc]
  have hthresh := (@MajoranaConstellationMultipoles.triaxial_quartic_equatorial_threshold c0 c2 hc2_ne).not
  refine ⟨hc2_ne, hdisc, hratio, hnot_lt, hthresh.mp hnot_lt⟩

end DeRhamLogMonodromy

-- ============================================================================
-- Section 3: The Two Sheets, DeWitt–Peirce Split, PG & Kato–Bruhat Horizon
-- ============================================================================

section TwoSheetsDeWittPeirce

/-- Concrete 5-graded Nambu–Dirac `TripotentFrame` built from `RelativisticNambuPeirceKreinRHB.pPP`
and `pMM`, with intermediate `P0 = pMP + pPM`. -/
def nambu4TripotentFrame {A : Type*} [Ring A] :
    FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame (Matrix (Fin 4) (Fin 4) A) where
  Pp := RelativisticNambuPeirceKreinRHB.pPP
  Pm := RelativisticNambuPeirceKreinRHB.pMM
  hpp := RelativisticNambuPeirceKreinRHB.pPP_sq
  hmm := RelativisticNambuPeirceKreinRHB.pMM_sq
  hpm := RelativisticNambuPeirceKreinRHB.peirce4_ortho.2.2.1
  hmp := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [RelativisticNambuPeirceKreinRHB.pMM, RelativisticNambuPeirceKreinRHB.pPP,
        Matrix.mul_apply, Fin.sum_univ_four]

/-- In `nambu4TripotentFrame`, `P0` equals `pMP + pPM` and `pPP + (pMP + pPM) + pMM = 1`. -/
theorem nambu4TripotentFrame_P0 {A : Type*} [Ring A] :
    (nambu4TripotentFrame (A := A)).P0 =
      RelativisticNambuPeirceKreinRHB.pMP + RelativisticNambuPeirceKreinRHB.pPM ∧
    (RelativisticNambuPeirceKreinRHB.pPP : Matrix (Fin 4) (Fin 4) A) +
      (RelativisticNambuPeirceKreinRHB.pMP + RelativisticNambuPeirceKreinRHB.pPM) +
      RelativisticNambuPeirceKreinRHB.pMM = 1 := by
  have hcomp := RelativisticNambuPeirceKreinRHB.peirce4_complete (A := A)
  have hP0 : (nambu4TripotentFrame (A := A)).P0 =
      RelativisticNambuPeirceKreinRHB.pMP + RelativisticNambuPeirceKreinRHB.pPM := by
    unfold FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.P0 nambu4TripotentFrame
    calc (1 : Matrix (Fin 4) (Fin 4) A) - RelativisticNambuPeirceKreinRHB.pPP -
          RelativisticNambuPeirceKreinRHB.pMM
        = (RelativisticNambuPeirceKreinRHB.pPP + RelativisticNambuPeirceKreinRHB.pMP +
            RelativisticNambuPeirceKreinRHB.pPM + RelativisticNambuPeirceKreinRHB.pMM) -
          RelativisticNambuPeirceKreinRHB.pPP - RelativisticNambuPeirceKreinRHB.pMM := by
          rw [hcomp]
      _ = RelativisticNambuPeirceKreinRHB.pMP + RelativisticNambuPeirceKreinRHB.pPM := by
          abel
  refine ⟨hP0, ?_⟩
  calc (RelativisticNambuPeirceKreinRHB.pPP : Matrix (Fin 4) (Fin 4) A) +
        (RelativisticNambuPeirceKreinRHB.pMP + RelativisticNambuPeirceKreinRHB.pPM) +
        RelativisticNambuPeirceKreinRHB.pMM
      = RelativisticNambuPeirceKreinRHB.pPP + RelativisticNambuPeirceKreinRHB.pMP +
          RelativisticNambuPeirceKreinRHB.pPM + RelativisticNambuPeirceKreinRHB.pMM := by abel
    _ = 1 := hcomp

/-- Concrete two-sheet Nambu particle-hole `TripotentFrame` (`Pp = pPP + pMP`, `Pm = pPM + pMM`,
so `P0 = 0` and `J = tauZ4`). -/
def nambuParticleHoleTripotentFrame {A : Type*} [Ring A] :
    FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame (Matrix (Fin 4) (Fin 4) A) where
  Pp := RelativisticNambuPeirceKreinRHB.pPP + RelativisticNambuPeirceKreinRHB.pMP
  Pm := RelativisticNambuPeirceKreinRHB.pPM + RelativisticNambuPeirceKreinRHB.pMM
  hpp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [RelativisticNambuPeirceKreinRHB.pPP, RelativisticNambuPeirceKreinRHB.pMP,
        Matrix.mul_apply, Fin.sum_univ_four]
  hmm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [RelativisticNambuPeirceKreinRHB.pPM, RelativisticNambuPeirceKreinRHB.pMM,
        Matrix.mul_apply, Fin.sum_univ_four]
  hpm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [RelativisticNambuPeirceKreinRHB.pPP, RelativisticNambuPeirceKreinRHB.pMP,
        RelativisticNambuPeirceKreinRHB.pPM, RelativisticNambuPeirceKreinRHB.pMM,
        Matrix.mul_apply, Fin.sum_univ_four]
  hmp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [RelativisticNambuPeirceKreinRHB.pPP, RelativisticNambuPeirceKreinRHB.pMP,
        RelativisticNambuPeirceKreinRHB.pPM, RelativisticNambuPeirceKreinRHB.pMM,
        Matrix.mul_apply, Fin.sum_univ_four]

/-- DeWitt bosonic body projection `F.grade0 X` on a `TripotentFrame`. -/
def tripotentBody {A : Type*} [Ring A]
    (F : FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame A) (X : A) : A :=
  F.grade0 X

/-- Peirce-odd `±2` particle-hole cross-talk `F.gradeP2 X + F.gradeM2 X`. -/
def tripotentCrossTalk {A : Type*} [Ring A]
    (F : FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame A) (X : A) : A :=
  F.gradeP2 X + F.gradeM2 X

/-- **Nambu–RHB DeWitt Body vs. Pairing Cross-Talk Theorem:**
1. On the particle-hole two-sheet frame `nambuParticleHoleTripotentFrame` (`P_+ = pPP + pMP`,
   `P_- = pPM + pMM`), the full single-particle mean field (`M+S, V-λ, sp`) of `rhbBlock4` lies
   strictly in `tripotentBody`, while the anomalous pairing gap (`dpp, dpm, dmp, dmm`) lies
   strictly in `tripotentCrossTalk` (`gradeP2 + gradeM2`).
2. On the 5-graded Dirac frame `nambu4TripotentFrame` (`P_+ = pPP`, `P_- = pMM`, `P₀ = pMP + pPM`),
   even-parity pairing (`dpm = 0, dmp = 0`) annihilates `gradeP2` and `gradeM2` (`0` in `(++, --)`
   cross-talk) and places the diagonal mass/vector terms strictly in `grade0`. -/
private lemma nambuParticleHole_P0_eq_zero {A : Type*} [Ring A] :
    (nambuParticleHoleTripotentFrame (A := A)).P0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.P0,
      nambuParticleHoleTripotentFrame, RelativisticNambuPeirceKreinRHB.pPP,
      RelativisticNambuPeirceKreinRHB.pMP, RelativisticNambuPeirceKreinRHB.pPM,
      RelativisticNambuPeirceKreinRHB.pMM]

private lemma nambuParticleHole_body_apply {A : Type*} [Ring A]
    (X : Matrix (Fin 4) (Fin 4) A) (i j : Fin 4) :
    tripotentBody nambuParticleHoleTripotentFrame X i j =
      if ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))
      then X i j else 0 := by
  unfold tripotentBody FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.grade0
  rw [nambuParticleHole_P0_eq_zero]
  fin_cases i <;> fin_cases j <;>
    simp [nambuParticleHoleTripotentFrame, RelativisticNambuPeirceKreinRHB.pPP,
      RelativisticNambuPeirceKreinRHB.pMP, RelativisticNambuPeirceKreinRHB.pPM,
      RelativisticNambuPeirceKreinRHB.pMM, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four]

private lemma nambuParticleHole_crossTalk_apply {A : Type*} [Ring A]
    (X : Matrix (Fin 4) (Fin 4) A) (i j : Fin 4) :
    tripotentCrossTalk nambuParticleHoleTripotentFrame X i j =
      if ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 0 ∨ j = 1))
      then X i j else 0 := by
  unfold tripotentCrossTalk FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeP2
    FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeM2
  fin_cases i <;> fin_cases j <;>
    simp [nambuParticleHoleTripotentFrame, RelativisticNambuPeirceKreinRHB.pPP,
      RelativisticNambuPeirceKreinRHB.pMP, RelativisticNambuPeirceKreinRHB.pPM,
      RelativisticNambuPeirceKreinRHB.pMM, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four]

private lemma nambu4_crossTalk_apply {A : Type*} [Ring A]
    (X : Matrix (Fin 4) (Fin 4) A) (i j : Fin 4) :
    tripotentCrossTalk nambu4TripotentFrame X i j =
      if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then X i j else 0 := by
  unfold tripotentCrossTalk FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeP2
    FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.gradeM2
  fin_cases i <;> fin_cases j <;>
    simp [nambu4TripotentFrame, RelativisticNambuPeirceKreinRHB.pPP,
      RelativisticNambuPeirceKreinRHB.pMM, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four]

private lemma nambu4_P0_eq {A : Type*} [Ring A] :
    (nambu4TripotentFrame (A := A)).P0 =
      RelativisticNambuPeirceKreinRHB.pMP + RelativisticNambuPeirceKreinRHB.pPM :=
  (nambu4TripotentFrame_P0 (A := A)).1

private lemma nambu4_body_diag_apply {A : Type*} [Ring A]
    (X : Matrix (Fin 4) (Fin 4) A) (i j : Fin 4) :
    tripotentBody nambu4TripotentFrame X i j =
      if (i = 0 ∧ j = 0) ∨ ((i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2)) ∨ (i = 3 ∧ j = 3)
      then X i j else 0 := by
  unfold tripotentBody FiveGradedSplit55TripotentAndSuperPoincare.TripotentFrame.grade0
  rw [nambu4_P0_eq]
  fin_cases i <;> fin_cases j <;>
    simp [nambu4TripotentFrame, RelativisticNambuPeirceKreinRHB.pPP,
      RelativisticNambuPeirceKreinRHB.pMP, RelativisticNambuPeirceKreinRHB.pPM,
      RelativisticNambuPeirceKreinRHB.pMM, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four]

theorem rhbBlock4_even_pairing_in_crossTalk {A : Type*} [Ring A] [StarRing A]
    (M S V lam sp dpp dmm : A) :
    let H := RelativisticNambuPeirceKreinRHB.rhbBlock4 M S V lam sp dpp 0 0 dmm
    let H_mf := RelativisticNambuPeirceKreinRHB.rhbBlock4 M S V lam sp 0 0 0 0
    let H_pair := RelativisticNambuPeirceKreinRHB.rhbBlock4 0 0 0 0 0 dpp 0 0 dmm
    let H_diag := RelativisticNambuPeirceKreinRHB.rhbBlock4 M S V lam 0 0 0 0 0
    tripotentBody nambuParticleHoleTripotentFrame H = H_mf ∧
    tripotentCrossTalk nambuParticleHoleTripotentFrame H = H_pair ∧
    H = H_mf + H_pair ∧
    tripotentCrossTalk nambu4TripotentFrame H = 0 ∧
    tripotentBody nambu4TripotentFrame H_diag = H_diag := by
  intro H H_mf H_pair H_diag
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    rw [nambuParticleHole_body_apply]
    fin_cases i <;> fin_cases j <;>
      simp [H, H_mf, RelativisticNambuPeirceKreinRHB.rhbBlock4]
  · ext i j
    rw [nambuParticleHole_crossTalk_apply]
    fin_cases i <;> fin_cases j <;>
      simp [H, H_pair, RelativisticNambuPeirceKreinRHB.rhbBlock4]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, H_mf, H_pair, RelativisticNambuPeirceKreinRHB.rhbBlock4]
  · ext i j
    rw [nambu4_crossTalk_apply]
    fin_cases i <;> fin_cases j <;>
      simp [H, RelativisticNambuPeirceKreinRHB.rhbBlock4]
  · ext i j
    rw [nambu4_body_diag_apply]
    fin_cases i <;> fin_cases j <;>
      simp [H_diag, RelativisticNambuPeirceKreinRHB.rhbBlock4]

/-- Realization of `DeWittPeirceSuperalgebra.ChiralPeirceSystem` on Nambu 4-block space
(`P_L = pPP + pMP`, `P_R = pPM + pMM`, grading `G = τ_z`). -/
@[instance_reducible]
def nambu4ChiralPeirceSystem {A : Type*} [Ring A] :
    DeWittPeirceSuperalgebra.ChiralPeirceSystem (Matrix (Fin 4) (Fin 4) A) where
  PL := nambuParticleHoleTripotentFrame.Pp
  PR := nambuParticleHoleTripotentFrame.Pm
  h_PL_sq := nambuParticleHoleTripotentFrame.hpp
  h_PR_sq := nambuParticleHoleTripotentFrame.hmm
  h_sum := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [nambuParticleHoleTripotentFrame, RelativisticNambuPeirceKreinRHB.pPP,
        RelativisticNambuPeirceKreinRHB.pMP, RelativisticNambuPeirceKreinRHB.pPM,
        RelativisticNambuPeirceKreinRHB.pMM]
  h_PL_PR := nambuParticleHoleTripotentFrame.hpm

/-- Realization of `DeWittPeirceSuperalgebra.ChiralPeirceSystem` on `Cl(n,n) ≃ Mat(2ⁿ, ℝ)`
via `Cl44Cl11Periodicity.majoranaProj`. -/
@[instance_reducible]
noncomputable def majoranaChiralPeirceSystem (n : ℕ) :
    DeWittPeirceSuperalgebra.ChiralPeirceSystem (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) where
  PL := Cl44Cl11Periodicity.majoranaProj n 1
  PR := Cl44Cl11Periodicity.majoranaProj n (-1)
  h_PL_sq := (Cl44Cl11Periodicity.majoranaProj_laws n).1
  h_PR_sq := (Cl44Cl11Periodicity.majoranaProj_laws n).2.1
  h_sum := (Cl44Cl11Periodicity.majoranaProj_laws n).2.2.2
  h_PL_PR := (Cl44Cl11Periodicity.majoranaProj_laws n).2.2.1

/-- Bridge combining the DeWitt–Peirce body/soul split on `nambu4ChiralPeirceSystem`,
nilpotency of chiral cross-talk (`soul_LR`, `soul_RL`), para-Kähler involution `K_parakahler² = 1`,
and `Cl(5,5)` Majorana–Weyl spinor trace `2^4 = 16`. -/
theorem nambu_parakahler_clifford_peirce_bridge {A : Type*} [Ring A]
    (X : Matrix (Fin 4) (Fin 4) A) (η : Matrix (Fin 4) (Fin 4) A) (hη : η * η = 1) :
    X = @DeWittPeirceSuperalgebra.body _ _ nambu4ChiralPeirceSystem X +
        @DeWittPeirceSuperalgebra.soul _ _ nambu4ChiralPeirceSystem X ∧
    @DeWittPeirceSuperalgebra.soul_LR _ _ nambu4ChiralPeirceSystem X *
      @DeWittPeirceSuperalgebra.soul_LR _ _ nambu4ChiralPeirceSystem X = 0 ∧
    @DeWittPeirceSuperalgebra.soul_RL _ _ nambu4ChiralPeirceSystem X *
      @DeWittPeirceSuperalgebra.soul_RL _ _ nambu4ChiralPeirceSystem X = 0 ∧
    RelativisticNambuPeirceKreinRHB.K_parakahler η *
      RelativisticNambuPeirceKreinRHB.K_parakahler η = 1 ∧
    (Cl44Cl11Periodicity.majoranaProj 5 1).trace = 16 := by
  refine ⟨@DeWittPeirceSuperalgebra.dewitt_split _ _ nambu4ChiralPeirceSystem X,
    @DeWittPeirceSuperalgebra.soul_LR_sq_zero _ _ nambu4ChiralPeirceSystem X,
    @DeWittPeirceSuperalgebra.soul_RL_sq_zero _ _ nambu4ChiralPeirceSystem X,
    RelativisticNambuPeirceKreinRHB.K_parakahler_sq hη, ?_⟩
  rw [Cl44Cl11Periodicity.majoranaProj_pos_trace 5 (by norm_num)]
  norm_num [Cl44Cl11Periodicity.chiralSpinorDim]

/-- **Iwasawa `KAN` DeWitt Positive-Cone Metric & Conformal–Hyperbolic Split:**
Composes `coneOf_kan_eq_an`, `kanCone2_det`, `dewittQuad2_eq_neg_two_det`, and
`kanPullbackY2_poincare_dewitt`, separating the conformal ray `2 dφ²` from the hyperbolic `ℍ³`
sheet `-2 (dχ² + exp(2χ) |dζ|²)`. -/
theorem iwasawa_dewitt_conformal_hyperbolic_split {A : Type*} [Ring A] [StarRing A]
    (K A_op N : A) (hK : star K * K = 1) (φ χ dφ dχ : ℝ) (ζ dζ : ℂ) :
    IwasawaKANPositiveConeDeWitt.coneOf (K * A_op * N) = star N * (star A_op * A_op) * N ∧
    (IwasawaKANPositiveConeDeWitt.kanCone2 φ χ ζ).det = Complex.exp (2 * (φ : ℂ)) ∧
    IwasawaKANPositiveConeDeWitt.dewittQuad2 (IwasawaKANPositiveConeDeWitt.kanPullbackY2 χ dφ dχ dζ) =
      -2 * (IwasawaKANPositiveConeDeWitt.kanPullbackY2 χ dφ dχ dζ).det ∧
    (Matrix.trace (IwasawaKANPositiveConeDeWitt.kanPullbackY2 χ dφ dχ dζ)) ^ 2 -
      Matrix.trace (IwasawaKANPositiveConeDeWitt.kanPullbackY2 χ dφ dχ dζ *
        IwasawaKANPositiveConeDeWitt.kanPullbackY2 χ dφ dχ dζ) =
      2 * ((dφ : ℂ) ^ 2 - ((dχ : ℂ) ^ 2 + Complex.exp (2 * (χ : ℂ)) * (dζ * star dζ))) :=
  ⟨IwasawaKANPositiveConeDeWitt.coneOf_kan_eq_an K A_op N hK,
   IwasawaKANPositiveConeDeWitt.kanCone2_det φ χ ζ,
   IwasawaKANPositiveConeDeWitt.dewittQuad2_eq_neg_two_det _,
   IwasawaKANPositiveConeDeWitt.kanPullbackY2_poincare_dewitt χ dφ dχ dζ⟩

/-- **Potapov–Ginzburg Compactification of Krein Boosts:**
Composes `PlatonicMissingLinkBridge.pg_isometry_iff_krein_isometry`: a Krein `Z_P`-isometry `g`
maps via `pgTransform P g Binv` to a compact unitary `U* U = 1`. -/
theorem krein_boost_to_potapov_ginzburg_unitary {A : Type*} [Ring A] [StarRing A]
    {P g Binv : A} (hP : P * P = P) (hPstar : star P = P)
    (hL : Binv * PlatonicMissingLinkBridge.pgDen P g = 1)
    (hR : PlatonicMissingLinkBridge.pgDen P g * Binv = 1) :
    star (PlatonicMissingLinkBridge.pgTransform P g Binv) *
      PlatonicMissingLinkBridge.pgTransform P g Binv = 1 ↔
    star g * PlatonicMissingLinkBridge.cartanZ P * g =
      PlatonicMissingLinkBridge.cartanZ P :=
  PlatonicMissingLinkBridge.pg_isometry_iff_krein_isometry hP hPstar hL hR

/-- Equivalence between `PlatonicMissingLinkBridge.katoUpsilon P Q` and
`TwoIdempotentModularCutting.upsilon P Q` for idempotents `P, Q`. -/
theorem platonic_katoUpsilon_eq_twoIdempotent_upsilon {A : Type*} [Ring A]
    {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    PlatonicMissingLinkBridge.katoUpsilon P Q = TwoIdempotentModularCutting.upsilon P Q := by
  unfold PlatonicMissingLinkBridge.katoUpsilon TwoIdempotentModularCutting.upsilon
    TwoIdempotentModularCutting.B
  calc P * Q + (1 - Q) * (1 - P)
      = P * Q + Q * P - P - Q + 1 := by noncomm_ring
    _ = P * P + Q * Q + P * Q + Q * P - 2 * P - 2 * Q + 1 := by
        rw [hP, hQ]; noncomm_ring
    _ = (P + Q - 1) * (P + Q - 1) := by noncomm_ring

/-- **Kato–Bruhat Horizon Crossing (`λ_min(Υ) → 0`):**
Whenever the certified Halmos horizon slice `H.P₀ ≠ 0` is nontrivial, Kato's overlap operator
`PlatonicMissingLinkBridge.katoUpsilon P Q` is non-invertible (`¬ IsUnit`). -/
theorem kato_bruhat_horizon_crossing {A : Type*} [Ring A] {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (H : HalmosTwoProjectionBruhatHorizon.HalmosDecomposition P Q) (hne : H.P₀ ≠ 0) :
    ¬ IsUnit (PlatonicMissingLinkBridge.katoUpsilon P Q) := by
  rw [platonic_katoUpsilon_eq_twoIdempotent_upsilon hP hQ]
  exact H.horizon_nonzero_not_isUnit_upsilon hne

end TwoSheetsDeWittPeirce

-- ============================================================================
-- Section 4: Projective & Holographic Nuclear Encoding & 3D Aplanarity
-- ============================================================================

section ProjectiveHolographyAplanarity

/-- Homogeneous Borel–Weil Majorana polynomial `P_hom(u, v)` on `ℂP¹` for spin `I = n/2`. -/
noncomputable def majoranaHomogPoly {n : ℕ} (ψ : Fin (n + 1) → ℂ) (u v : ℂ) : ℂ :=
  ∑ k : Fin (n + 1),
    (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * ψ k * u ^ (n - k.val) * v ^ k.val

/-- Dehomogenizing at `v = 1` recovers `MajoranaSpinCoherentVietaBridge.majoranaPoly`. -/
theorem majoranaHomogPoly_dehomog {n : ℕ} (ψ : Fin (n + 1) → ℂ) (z : ℂ) :
    majoranaHomogPoly ψ z 1 = MajoranaSpinCoherentVietaBridge.majoranaPoly n ψ z := by
  simp [majoranaHomogPoly, MajoranaSpinCoherentVietaBridge.majoranaPoly]

/-- Projective scaling covariance in both the bulk ray `ψ ↦ c • ψ` (`ℂP^{2I}`) and the
boundary coordinate `(u, v) ↦ (λ u, λ v)` (`ℂP¹`). -/
theorem majoranaHomogPoly_projective_scaling {n : ℕ} (ψ : Fin (n + 1) → ℂ) (c lam u v : ℂ) :
    majoranaHomogPoly (fun k => c * ψ k) (lam * u) (lam * v) =
      c * lam ^ n * majoranaHomogPoly ψ u v := by
  unfold majoranaHomogPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hpow : lam ^ (n - k.val) * lam ^ k.val = lam ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [mul_pow, mul_pow]
  calc (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * (c * ψ k) *
        (lam ^ (n - k.val) * u ^ (n - k.val)) * (lam ^ k.val * v ^ k.val)
      = c * (lam ^ (n - k.val) * lam ^ k.val) *
          ((-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * ψ k *
            u ^ (n - k.val) * v ^ k.val) := by ring
    _ = c * lam ^ n *
          ((-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * ψ k *
            u ^ (n - k.val) * v ^ k.val) := by rw [hpow]

/-- Zero divisor invariance under projective scaling `(c ≠ 0, λ ≠ 0)`. -/
theorem majoranaHomogPoly_zero_set_invariant {n : ℕ} (ψ : Fin (n + 1) → ℂ)
    {c lam : ℂ} (hc : c ≠ 0) (hlam : lam ≠ 0) (u v : ℂ) :
    majoranaHomogPoly (fun k => c * ψ k) (lam * u) (lam * v) = 0 ↔
      majoranaHomogPoly ψ u v = 0 := by
  rw [majoranaHomogPoly_projective_scaling, mul_eq_zero, or_iff_right (mul_ne_zero hc (pow_ne_zero n hlam))]

/-- Holographic bulk-boundary idempotent projector and splitting bridge composing
`BoundaryReconstruction.reconstruction_idempotent` and `BoundaryReconstruction.splitEquiv`. -/
theorem holographic_bulk_boundary_projector {R Bulk Boundary : Type*} [Ring R]
    [AddCommGroup Bulk] [Module R Bulk] [AddCommGroup Boundary] [Module R Boundary]
    (E : Bulk →ₗ[R] Boundary) (D : Boundary →ₗ[R] Bulk)
    (h : E.comp D = LinearMap.id) :
    (D.comp E).comp (D.comp E) = D.comp E ∧
      Nonempty (Bulk ≃ₗ[R] Boundary × LinearMap.ker E) :=
  ⟨BoundaryReconstruction.reconstruction_idempotent E D h,
   ⟨BoundaryReconstruction.splitEquiv E D h⟩⟩

/-- **Lagrange / Gram Determinant Identity (`O(3)` Invariance of `chiralDet3²`):**
`[a · (b × c)]² = det G(a, b, c)` over any commutative ring `R`, expressing `chiralDet3²`
purely in terms of pairwise inner products. -/
theorem chiralDet3_sq_eq_gram3_det {R : Type*} [CommRing R] (a b c : Fin 3 → R) :
    let dotR : (Fin 3 → R) → (Fin 3 → R) → R := fun u v => u 0 * v 0 + u 1 * v 1 + u 2 * v 2
    let G : Matrix (Fin 3) (Fin 3) R :=
      !![dotR a a, dotR a b, dotR a c;
         dotR b a, dotR b b, dotR b c;
         dotR c a, dotR c b, dotR c c]
    (Pr134ChiralTriadMajoranaBridge.chiralDet3 a b c) ^ 2 = Matrix.det G := by
  intro dotR G
  rw [Matrix.det_fin_three]
  simp [G, Pr134ChiralTriadMajoranaBridge.chiralDet3, dotR]
  ring

/-- Over `ℝ`, `Pr134ChiralTriadMajoranaBridge.majoranaAplanarity n` equals the sum of
`3 × 3` Gram determinants built from `MajoranaConstellationMultipoles.dot3`. -/
theorem majoranaAplanarity_eq_sum_gram3_det {M : ℕ} (n : Fin M → Fin 3 → ℝ) :
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarity n =
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        Matrix.det (!![MajoranaConstellationMultipoles.dot3 (n i) (n i),
                       MajoranaConstellationMultipoles.dot3 (n i) (n j),
                       MajoranaConstellationMultipoles.dot3 (n i) (n k);
                       MajoranaConstellationMultipoles.dot3 (n j) (n i),
                       MajoranaConstellationMultipoles.dot3 (n j) (n j),
                       MajoranaConstellationMultipoles.dot3 (n j) (n k);
                       MajoranaConstellationMultipoles.dot3 (n k) (n i),
                       MajoranaConstellationMultipoles.dot3 (n k) (n j),
                       MajoranaConstellationMultipoles.dot3 (n k) (n k)]) := by
  unfold Pr134ChiralTriadMajoranaBridge.majoranaAplanarity
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simpa [MajoranaConstellationMultipoles.dot3] using chiralDet3_sq_eq_gram3_det (n i) (n j) (n k)

/-- Regular tetrahedron Majorana constellation (`4` unit vertices on `S²`, `T_d` `2₂⁺`). -/
noncomputable def regularTetrahedron4 : Fin 4 → Fin 3 → ℝ
  | 0 => ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  | 1 => ![1 / Real.sqrt 3, -1 / Real.sqrt 3, -1 / Real.sqrt 3]
  | 2 => ![-1 / Real.sqrt 3, 1 / Real.sqrt 3, -1 / Real.sqrt 3]
  | 3 => ![-1 / Real.sqrt 3, -1 / Real.sqrt 3, 1 / Real.sqrt 3]

/-- Regular octahedron Majorana constellation (`6` unit vertices on `S²`, `O_h` `3₁⁻`). -/
def regularOctahedron6 : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![0, 0, -1]

/-- Planar equatorial square constellation (`4` stars on `z = 0`, `γ = 60°`). -/
def planarSquare4 : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]

/-- Axial polar constellation (`4` stars on `±z`, `γ = 0°`). -/
def axial4 : Fin 4 → Fin 3 → ℝ
  | 0 => ![0, 0, 1]
  | 1 => ![0, 0, 1]
  | 2 => ![0, 0, -1]
  | 3 => ![0, 0, -1]

private def tetInt4 : Fin 4 → Fin 3 → ℤ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

private def octInt6 : Fin 6 → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![0, 0, -1]

private lemma tetInt4_sum_sq :
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarity tetInt4 = 384 := by
  decide

private lemma octInt6_sum_sq :
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarity octInt6 = 48 := by
  decide

/-- **Exact Platonic Tetrahedron Aplanarity:**
`majoranaAplanarity regularTetrahedron4 = 128 / 9` and
`majoranaAplanarityNormalized regularTetrahedron4 = 2 / 9 > 0`. -/
theorem regularTetrahedron4_aplanarity :
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarity regularTetrahedron4 = 128 / 9 ∧
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized regularTetrahedron4 = 2 / 9 ∧
    0 < Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized regularTetrahedron4 := by
  have hvec : ∀ i : Fin 4, ∀ c : Fin 3,
      regularTetrahedron4 i c = (1 / Real.sqrt 3) * (tetInt4 i c : ℝ) := by
    intro i c
    fin_cases i <;> fin_cases c <;> simp [regularTetrahedron4, tetInt4] <;> ring
  have hdet : ∀ i j k : Fin 4,
      (Pr134ChiralTriadMajoranaBridge.chiralDet3
        (regularTetrahedron4 i) (regularTetrahedron4 j) (regularTetrahedron4 k)) ^ 2 =
      (1 / 27 : ℝ) *
        ((Pr134ChiralTriadMajoranaBridge.chiralDet3 (tetInt4 i) (tetInt4 j) (tetInt4 k) : ℤ) : ℝ) ^ 2 := by
    intro i j k
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hscale :
        Pr134ChiralTriadMajoranaBridge.chiralDet3
          (regularTetrahedron4 i) (regularTetrahedron4 j) (regularTetrahedron4 k) =
        (1 / Real.sqrt 3) ^ 3 *
          ((Pr134ChiralTriadMajoranaBridge.chiralDet3 (tetInt4 i) (tetInt4 j) (tetInt4 k) : ℤ) : ℝ) := by
      unfold Pr134ChiralTriadMajoranaBridge.chiralDet3
      simp only [hvec, Int.cast_sub, Int.cast_add, Int.cast_mul]
      ring
    rw [hscale, mul_pow, ← pow_mul]
    have hpow6 : (1 / Real.sqrt 3) ^ 6 = 1 / 27 := by
      rw [div_pow, one_pow, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hsq3]
      norm_num
    rw [hpow6]
  have hsum : Pr134ChiralTriadMajoranaBridge.majoranaAplanarity regularTetrahedron4 = 128 / 9 := by
    unfold Pr134ChiralTriadMajoranaBridge.majoranaAplanarity
    simp_rw [hdet, ← Finset.mul_sum]
    have hcast :
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
          ((Pr134ChiralTriadMajoranaBridge.chiralDet3 (tetInt4 i) (tetInt4 j) (tetInt4 k) : ℤ) : ℝ) ^ 2) =
        ((Pr134ChiralTriadMajoranaBridge.majoranaAplanarity tetInt4 : ℤ) : ℝ) := by
      unfold Pr134ChiralTriadMajoranaBridge.majoranaAplanarity
      push_cast
      rfl
    rw [hcast, tetInt4_sum_sq]
    norm_num
  have hchi :
      Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized regularTetrahedron4 = 2 / 9 := by
    unfold Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized
    rw [hsum]
    norm_num
  refine ⟨hsum, hchi, ?_⟩
  rw [hchi]
  norm_num

/-- **Exact Platonic Octahedron Aplanarity:**
`majoranaAplanarity regularOctahedron6 = 48` and
`majoranaAplanarityNormalized regularOctahedron6 = 2 / 9 > 0`. -/
theorem regularOctahedron6_aplanarity :
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarity regularOctahedron6 = 48 ∧
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized regularOctahedron6 = 2 / 9 ∧
    0 < Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized regularOctahedron6 := by
  have hvec : ∀ i : Fin 6, ∀ c : Fin 3, regularOctahedron6 i c = (octInt6 i c : ℝ) := by
    intro i c
    fin_cases i <;> fin_cases c <;> simp [regularOctahedron6, octInt6]
  have hdet : ∀ i j k : Fin 6,
      (Pr134ChiralTriadMajoranaBridge.chiralDet3
        (regularOctahedron6 i) (regularOctahedron6 j) (regularOctahedron6 k)) ^ 2 =
      ((Pr134ChiralTriadMajoranaBridge.chiralDet3 (octInt6 i) (octInt6 j) (octInt6 k) : ℤ) : ℝ) ^ 2 := by
    intro i j k
    have hscale :
        Pr134ChiralTriadMajoranaBridge.chiralDet3
          (regularOctahedron6 i) (regularOctahedron6 j) (regularOctahedron6 k) =
        ((Pr134ChiralTriadMajoranaBridge.chiralDet3 (octInt6 i) (octInt6 j) (octInt6 k) : ℤ) : ℝ) := by
      unfold Pr134ChiralTriadMajoranaBridge.chiralDet3
      simp only [hvec, Int.cast_sub, Int.cast_add, Int.cast_mul]
    rw [hscale]
  have hsum : Pr134ChiralTriadMajoranaBridge.majoranaAplanarity regularOctahedron6 = 48 := by
    unfold Pr134ChiralTriadMajoranaBridge.majoranaAplanarity
    simp_rw [hdet]
    have hcast :
        (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
          ((Pr134ChiralTriadMajoranaBridge.chiralDet3 (octInt6 i) (octInt6 j) (octInt6 k) : ℤ) : ℝ) ^ 2) =
        ((Pr134ChiralTriadMajoranaBridge.majoranaAplanarity octInt6 : ℤ) : ℝ) := by
      unfold Pr134ChiralTriadMajoranaBridge.majoranaAplanarity
      push_cast
      rfl
    rw [hcast, octInt6_sum_sq]
    norm_num
  have hchi :
      Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized regularOctahedron6 = 2 / 9 := by
    unfold Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized
    rw [hsum]
    norm_num
  refine ⟨hsum, hchi, ?_⟩
  rw [hchi]
  norm_num

/-- Equatorial square (`γ = 60°`) is planar, hence `majoranaAplanarity planarSquare4 = 0`
and `majoranaAplanarityNormalized planarSquare4 = 0`. -/
theorem planarSquare4_aplanarity_zero :
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarity planarSquare4 = 0 ∧
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized planarSquare4 = 0 := by
  let v : Fin 3 → ℝ := ![0, 0, 1]
  have hv : v ≠ 0 := by
    intro h
    have h2 := congrFun h 2
    norm_num [v] at h2
  have hsum : Pr134ChiralTriadMajoranaBridge.majoranaAplanarity planarSquare4 = 0 := by
    rw [Pr134ChiralTriadMajoranaBridge.majoranaAplanarity_eq_zero_iff_planar]
    refine ⟨v, hv, fun i => ?_⟩
    rw [dotProduct, Fin.sum_univ_three]
    fin_cases i <;> norm_num [v, planarSquare4]
  refine ⟨hsum, ?_⟩
  unfold Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized
  rw [hsum]
  norm_num

/-- Axial polar constellation (`γ = 0°`) is planar, hence `majoranaAplanarity axial4 = 0`
and `majoranaAplanarityNormalized axial4 = 0`. -/
theorem axial4_aplanarity_zero :
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarity axial4 = 0 ∧
    Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized axial4 = 0 := by
  let v : Fin 3 → ℝ := ![1, 0, 0]
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [v] at h0
  have hsum : Pr134ChiralTriadMajoranaBridge.majoranaAplanarity axial4 = 0 := by
    rw [Pr134ChiralTriadMajoranaBridge.majoranaAplanarity_eq_zero_iff_planar]
    refine ⟨v, hv, fun i => ?_⟩
    rw [dotProduct, Fin.sum_univ_three]
    fin_cases i <;> norm_num [v, axial4]
  refine ⟨hsum, ?_⟩
  unfold Pr134ChiralTriadMajoranaBridge.majoranaAplanarityNormalized
  rw [hsum]
  norm_num

end ProjectiveHolographyAplanarity

end InfoGeometry.Canonical.PuncturedCelestialDeRhamPeirceHolographyBridge
