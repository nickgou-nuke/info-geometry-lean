/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArithmeticSpectralRelativeFaithfulness
import InfoGeometry.Canonical.HermitianBKMSynthesis
import InfoGeometry.Canonical.ArtinSpectralMonodromy

/-!
# Arithmetic Spectral Monodromy and Explicit Formula

BKM reflection positivity, Artin monodromy covariance, Pin central-sign cancellation,
and conditional explicit-formula reduction.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ArithmeticSpectralMonodromyExplicitFormula
open InfoGeometry.Canonical
open PrimeMellinJetSynthesis ArithmeticSpectralRelativeFaithfulness
open SynthesisFaithfulnessCriterion ArithmeticExplicitFormulaNormalization
open HermitianBKMSynthesis KuboMoriBogoliubov ArtinSpectralMonodromy

section Main
variable {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
local notation "Mat" => Matrix a a ℂ

/-- Finite thermodynamic BKM reflection positivity is equivalent to trivial
spectral reflection, assuming exactly the relative visibility condition. -/
theorem bkm_positivity_iff_critical (rho : FaithfulDensityState a)
    (z : Fin n → ℂ) (hz : Function.Injective z)
    (sigma : Fin n → Fin n) (hs : Function.Involutive sigma)
    (hm : ∀ i, z (sigma i)=mirror (z i)) (F : Fin n → ℕ → Mat)
    (hv : PairVisible sigma F) :
    (∀ s v, 0 ≤ realBKM rho (channel z F s v)
      (channel z F s (reflection sigma v))) ↔ ∀ i, (z i).re=1/2 := by
  change (∀ s v, 0 ≤ twisted (realBKM rho) (channel z F s) (reflection sigma) v) ↔ _
  rw [family_twisted_nonneg_iff (fun _ : Stage => realBKM rho)
    (fun _ => realBKM_zero rho) (fun _ => realBKM_neg_right rho)
    (fun _ => realBKM_pos rho) (channel z F) (reflection sigma)
    (reflection_involutive sigma hs) ((relative_faithfulness_iff z hz sigma hs F).mpr hv),
    reflection_critical_iff z hz sigma hm]

/-- Joint relabeling and metric-isometric frame transport preserve the
twisted BKM response. Reflection itself is transported by conjugacy. -/
theorem bkm_monodromy_covariance (rho tau : FaithfulDensityState a)
    (z : Fin n → ℂ) (F : Fin n → ℕ → Mat)
    (e : Equiv.Perm (Fin n)) (sigma sigma' : Fin n → Fin n)
    (he : ∀ i, e (sigma' i)=sigma (e i))
    (U : Mat →ₗ[ℂ] Mat)
    (hU : ∀ X Y, realBKM tau (U X) (U Y)=realBKM rho X Y)
    (s : Stage) (v : Fin n → ℂ) :
    twisted (realBKM tau) (channel (z ∘ e) (fun i j => U (F (e i) j)) s)
      (reflection sigma') (v ∘ e) =
      twisted (realBKM rho) (channel z F s) (reflection sigma) v := by
  have hr : reflection sigma' (v ∘ e) = (reflection sigma v) ∘ e := by
    funext i
    exact congrArg v (he i)
  have hc (w : Fin n → ℂ) :
      channel (z ∘ e) (fun i j => U (F (e i) j)) s (w ∘ e) =
        U (channel z F s w) := by
    change channel (z ∘ e) (fun i j => U ((F ∘ e) i j)) s (w ∘ e) = _
    rw [channel_transport, channel_relabel]
  unfold twisted
  rw [hr,hc,hc,hU]

/-- Projective frame signs cancel on each adjoint feature. This is separate
from the determinant/Berezinian global line cocycle. -/
theorem central_sign_adjoint (U V X : Mat) :
    (-U) * X * (-V) = U * X * V := by noncomm_ring

/-- Approximate test localization: exact stage observations are no longer
required. The cross-energy error and counterterm have separate upper bounds.
These are analytic inputs, not consequences of the positive BKM metric. -/
structure ApproximateRealization {Test : Type*} (z : Fin n → ℂ)
    (sigma : Fin n → Fin n) (F : Fin n → ℕ → Mat) (rho : FaithfulDensityState a)
    (Weil : Test → ℝ) where
  eval : Test → (Fin n → ℂ)
  correction : Stage → Test → ℝ
  formula : ∀ s g, Weil g =
    twisted (realBKM rho) (channel z F s) (reflection sigma) (eval g) + correction s g
  localize : ∀ s u, reflection sigma u = -u → ∀ eps : ℝ, 0 < eps →
    ∃ g : Test,
      twisted (realBKM rho) (channel z F s) (reflection sigma) (eval g) ≤
        -realBKM rho (channel z F s u) (channel z F s u) + eps ∧
      correction s g ≤ eps

private lemma empty_channel_eq_zero (s : Stage) (g : Fin 0 → ℂ) :
    channel (n := 0) (a := a) Fin.elim0 Fin.elim0 s g = 0 := by
  ext x y; rw [channel_apply]; simp

private lemma empty_realBKM_zero (rho : FaithfulDensityState a) :
    realBKM rho 0 0 = 0 := by
  have hr : reMatrix (0 : Mat) = 0 := by ext i j; simp [reMatrix]
  have hi : imMatrix (0 : Mat) = 0 := by ext i j; simp [imMatrix]
  simp [realBKM, hr, hi, FaithfulDensityState.bkmInnerProduct]

private lemma empty_formula_eq (rho : FaithfulDensityState a) (s : Stage) (g : Fin 0 → ℂ) :
    (0 : ℝ) = twisted (realBKM rho) (channel (n := 0) (a := a) Fin.elim0 Fin.elim0 s)
      (reflection id) (id g) + 0 := by
  simp [twisted, empty_channel_eq_zero, empty_realBKM_zero]

private lemma empty_localize_prop (rho : FaithfulDensityState a) (s : Stage)
    (u : Fin 0 → ℂ) (eps : ℝ) (heps : 0 < eps) :
    twisted (realBKM rho) (channel (n := 0) (a := a) Fin.elim0 Fin.elim0 s)
        (reflection id) (id u) ≤
      -realBKM rho (channel (n := 0) (a := a) Fin.elim0 Fin.elim0 s u)
        (channel (n := 0) (a := a) Fin.elim0 Fin.elim0 s u) + eps ∧
      (0 : ℝ) ≤ eps := by
  refine ⟨?_, le_of_lt heps⟩
  simp [twisted, empty_channel_eq_zero, empty_realBKM_zero]
  exact le_of_lt heps

theorem approximate_odd_zero {Test : Type*} (rho : FaithfulDensityState a)
    (z : Fin n → ℂ) (sigma : Fin n → Fin n) (F : Fin n → ℕ → Mat)
    (Weil : Test → ℝ) (E : ApproximateRealization z sigma F rho Weil)
    (hw : ∀ g, 0 ≤ Weil g) (s : Stage) (u : Fin n → ℂ)
    (hu : reflection sigma u = -u) : channel z F s u = 0 := by
  by_contra hn
  have hp := realBKM_pos rho _ hn
  obtain ⟨g,hg,hc⟩ := E.localize s u hu
    (realBKM rho (channel z F s u) (channel z F s u)/4) (by linarith)
  have he := E.formula s g
  have h := hw g
  linarith

/-- Main reduction, using the proved prime-power relative faithfulness.
The actual arithmetic explicit formula and approximate localization must
still be instantiated for the intended global test-function space. -/
theorem arithmetic_spectral_monodromy_explicit_formula_relative_faithfulness
    {Test : Type*} (rho : FaithfulDensityState a)
    (z : Fin n → ℂ) (hz : Function.Injective z)
    (sigma : Fin n → Fin n) (hs : Function.Involutive sigma)
    (hm : ∀ i, z (sigma i)=mirror (z i))
    (Gamma Omega N Q : Fin n → Mat) (k : ℕ)
    (hN : ∀ i, N i ^ k=0)
    (hv : ∀ i, sigma i ≠ i → ∃ j : Fin k,
      drazinFeature Gamma Omega N Q i j.val ≠ 0 ∨
      drazinFeature Gamma Omega N Q (sigma i) j.val ≠ 0)
    (Weil : Test → ℝ)
    (E : ApproximateRealization z sigma (drazinFeature Gamma Omega N Q) rho Weil)
    (hw : ∀ g, 0 ≤ Weil g) :
    (∀ s v, k ≤ s.2.2 →
      channel z (drazinFeature Gamma Omega N Q) s v=0) ∧
      (∀ i, (z i).re=1/2) := by
  let F := drazinFeature Gamma Omega N Q
  have hvis : PairVisible sigma F :=
    (finite_pair_visibility sigma F k
      (fun i j hj => drazinFeature_truncates Gamma Omega N Q k hN i j hj)).mpr hv
  have ht := (relative_faithfulness_iff z hz sigma hs F).mpr hvis
  refine ⟨fun s v hs' => drazin_channel_truncates z Gamma Omega N Q k hN s hs' v, ?_⟩
  apply (reflection_critical_iff z hz sigma hm).mp
  apply LinearMap.ext
  intro v
  have he : ∀ s, channel z F s (v-reflection sigma v)=0 := by
    intro s
    exact approximate_odd_zero rho z sigma F Weil E hw s _
      (difference_odd (reflection sigma) (reflection_involutive sigma hs) v)
  have hh := sub_eq_zero.mp (ht v he)
  exact hh.symm

/-- Specialization of relabeling to the actual preceding Artin-sheet owner. -/
theorem artin_channel_invariance {L : Type*} [Group L] {m : ℕ}
    (b : L →* ArtinGroup m) (P : Fin m → Equiv.Perm (Fin n))
    (hP : BerezinianBraidCharacter.ArtinRelations P)
    (l : L) (z : Fin n → ℂ) (F : Fin n → ℕ → Mat)
    (s : Stage) (v : Fin n → ℂ) :
    channel (z ∘ sheetMonodromy b P hP l) (F ∘ sheetMonodromy b P hP l) s
      (v ∘ sheetMonodromy b P hP l) = channel z F s v :=
  channel_relabel (sheetMonodromy b P hP l) z F s v

end Main

section Witness

private def unitState1 : FaithfulDensityState (Fin 1) :=
  ⟨fun _ => 1, fun _ => one_pos, by simp⟩

/-- Constructive empty-packet witness for `ApproximateRealization` (`n = 0`, `Fin 1`). -/
def emptyApproximateRealization :
    ApproximateRealization (n := 0) Fin.elim0 id
      (Fin.elim0 : Fin 0 → ℕ → Matrix (Fin 1) (Fin 1) ℂ) unitState1
      (fun _x : Fin 0 → ℂ => 0) where
  eval := id
  correction _s _g := 0
  formula s g := empty_formula_eq unitState1 s g
  localize s u _hu eps heps := ⟨u, empty_localize_prop unitState1 s u eps heps⟩

end Witness

end InfoGeometry.Physics.ArithmeticSpectralMonodromyExplicitFormula
