/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.GradedSpectralResolvent
import InfoGeometry.Canonical.GaloisPrimeEcho
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
namespace InfoGeometry.Canonical.GaloisSpectralTraceResolvent
open Matrix GradedSpectralResolvent
open InfoGeometry.Canonical.GaloisPrimeEcho
open InfoGeometry.Canonical.PrimeEchoVonMangoldt
open PrimeDrumScatteringAndConvexGenerator
open scoped BigOperators ArithmeticFunction

variable {G : Type*} [Group G] {d : ℕ}

def transfer (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (p : ℕ) (s : ℂ) (σ : G) : Matrix (Fin d) (Fin d) ℂ :=
  primeRoundTripAmp p s • (ρ σ : Matrix (Fin d) (Fin d) ℂ)

/-- Finite-order Frobenius makes the local resolvent invertible without
assuming that its matrix is unitary in the chosen coordinates. -/
def frobeniusCertificate (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) (σ : G)
    (f : ℕ) (hf : 0 < f) (hσ : σ^f = 1) :
    InverseCertificate (1-transfer ρ p s σ) := by
  let T := transfer ρ p s σ
  let r := primeRoundTripAmp p s
  have hpow : T^f = r^f • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    dsimp [T, r, transfer]
    rw [smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hσ, map_one, Units.val_one]
  have hne : 1-r^f ≠ 0 := by
    intro hz
    have hh := congrArg norm (sub_eq_zero.mp hz)
    rw [norm_one, norm_pow] at hh
    have hlt := pow_lt_one₀ (norm_nonneg r) (primeRoundTripAmp_norm_lt_one hp hs) hf.ne'
    linarith
  have hfac : (1 : Matrix (Fin d) (Fin d) ℂ) - r^f • 1 = (1-r^f) • 1 := by
    rw [sub_smul, one_smul]
  refine ⟨(1-r^f)⁻¹ • ∑ j ∈ Finset.range f, T^j, ?_, ?_⟩
  · rw [Matrix.smul_mul, geom_sum_mul_neg, hpow]
    rw [hfac, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rw [Matrix.mul_smul, mul_neg_geom_sum, hpow]
    rw [hfac, smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem transfer_power_trace (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (p : ℕ) (s : ℂ) (σ : G) (m : ℕ) :
    ((transfer ρ p s σ)^m).trace =
      primeRoundTripAmp p s ^ m * artinFrobeniusEchoTrace ρ σ m := by
  unfold transfer artinFrobeniusEchoTrace
  rw [smul_pow, Matrix.trace_smul, ← Units.val_pow_eq_pow_val, ← map_pow]
  rfl

/-- The noncommuting matrix determinant differentiates without diagonalization. -/
theorem artin_invEuler_derivative (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (p : ℕ) (s : ℂ) (σ : G) (C : InverseCertificate (1-transfer ρ p s σ)) :
    HasDerivAt (fun t => artinLocalInvEuler ρ p t σ)
      (artinLocalInvEuler ρ p s σ *
        ((Real.log (p:ℝ):ℂ) * (C.inverse * transfer ρ p s σ).trace)) s := by
  let M : Matrix (Fin d) (Fin d) ℂ := ρ σ
  let r := primeRoundTripAmp p s
  have he : 1-transfer ρ p s σ = 1+r • (-M) := by
    simp [transfer, r, M, sub_eq_add_neg, smul_neg]
  let C' : InverseCertificate (1+r • (-M)) :=
    ⟨C.inverse, by rw [← he]; exact C.left, by rw [← he]; exact C.right⟩
  have hC : C'.inverse = C.inverse := rfl
  have hd := affine_det_deriv 1 (-M) r C'
  have ha := amplitude_derivative p s
  have hh := hd.comp s (h := primeRoundTripAmp p) ha
  have hdet : (1+r • (-M)).det = artinLocalInvEuler ρ p s σ := by
    rw [← he]; rfl
  rw [hC, hdet] at hh
  convert hh using 1
  · funext t
    change (1-transfer ρ p t σ).det = (1 + primeRoundTripAmp p t • (-M)).det
    simp [transfer, M, sub_eq_add_neg, smul_neg]
  · rw [Matrix.mul_neg, Matrix.trace_neg]
    unfold transfer
    rw [Matrix.mul_smul, Matrix.trace_smul]
    ring

/-- Branch-free negative logarithmic derivative of the actual local Artin L-factor. -/
theorem artin_local_log_derivative (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (p : ℕ) (s : ℂ) (σ : G) (C : InverseCertificate (1-transfer ρ p s σ)) :
    -deriv (fun t => (artinLocalInvEuler ρ p t σ)⁻¹) s /
      (artinLocalInvEuler ρ p s σ)⁻¹ =
        (Real.log (p:ℝ):ℂ) * (C.inverse * transfer ρ p s σ).trace := by
  have hn : artinLocalInvEuler ρ p s σ ≠ 0 := C.det_ne_zero
  have h := (artin_invEuler_derivative ρ p s σ C).inv hn
  change -deriv ((fun t => artinLocalInvEuler ρ p t σ)⁻¹) s / _ = _
  rw [h.deriv]
  field_simp [hn]

/-- Every finite echo truncation has an exact matrix remainder, no spectral
diagonalization or analytic continuation used. -/
theorem finite_matrix_echo_remainder (T : Matrix (Fin d) (Fin d) ℂ)
    (C : InverseCertificate (1-T)) (N : ℕ) :
    (∑ j ∈ Finset.range N, T^j) + T^N * C.inverse = C.inverse := by
  calc (∑ j ∈ Finset.range N, T^j) + T^N * C.inverse =
      ((∑ j ∈ Finset.range N, T^j)*(1-T))*C.inverse + T^N*C.inverse := by
        rw [mul_assoc, C.right, mul_one]
    _ = _ := by
      rw [geom_sum_mul_neg, ← Matrix.add_mul, sub_add_cancel, one_mul]

theorem finite_artin_echo_trace (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (p : ℕ) (s : ℂ) (σ : G) (C : InverseCertificate (1-transfer ρ p s σ))
    (N : ℕ) :
    (∑ j ∈ Finset.range N, primeRoundTripAmp p s ^ (j+1) *
      artinFrobeniusEchoTrace ρ σ (j+1)) +
      ((transfer ρ p s σ)^(N+1)*C.inverse).trace =
      (C.inverse * transfer ρ p s σ).trace := by
  let T := transfer ρ p s σ
  have h := congrArg (fun M => (T*M).trace) (finite_matrix_echo_remainder T C N)
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum,
    ← pow_succ', ← mul_assoc, Matrix.trace_mul_comm T C.inverse] at h
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact (transfer_power_trace ρ p s σ (j+1)).symm

/-- The finite representation bounds all power traces, so the scalar echo
series converges absolutely even in a nonunitary matrix frame. -/
theorem artin_echo_hasSum [Fintype G]
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) (σ : G)
    (C : InverseCertificate (1-transfer ρ p s σ)) :
    HasSum (fun j : ℕ => primeRoundTripAmp p s ^ (j+1) *
      artinFrobeniusEchoTrace ρ σ (j+1)) (C.inverse * transfer ρ p s σ).trace := by
  let r := primeRoundTripAmp p s
  let T := transfer ρ p s σ
  let B : ℝ := ∑ g : G, ‖(↑(ρ g) : Matrix (Fin d) (Fin d) ℂ).trace‖
  let B' : ℝ := ∑ g : G, ‖((↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)*C.inverse).trace‖
  have hr : ‖r‖ < 1 := primeRoundTripAmp_norm_lt_one hp hs
  have hb (g : G) : ‖(↑(ρ g) : Matrix (Fin d) (Fin d) ℂ).trace‖ ≤ B := by
    unfold B
    exact Finset.single_le_sum (f := fun i : G => ‖(↑(ρ i) : Matrix (Fin d) (Fin d) ℂ).trace‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ g)
  have hb' (g : G) : ‖((↑(ρ g) : Matrix (Fin d) (Fin d) ℂ)*C.inverse).trace‖ ≤ B' := by
    unfold B'
    exact Finset.single_le_sum (f := fun i : G => ‖((↑(ρ i) : Matrix (Fin d) (Fin d) ℂ)*C.inverse).trace‖)
      (fun i _ => norm_nonneg _) (Finset.mem_univ g)
  have hsum : Summable (fun j : ℕ => r^(j+1) * artinFrobeniusEchoTrace ρ σ (j+1)) := by
    have hg : Summable (fun j : ℕ => ‖r‖^(j+1)*B) := by
      simpa only [pow_succ, mul_assoc] using
        (summable_geometric_of_lt_one (norm_nonneg r) hr).mul_right (‖r‖*B)
    apply hg.of_norm_bounded
    intro j
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hb (σ^(j+1))) (by positivity)
  apply (hsum.hasSum_iff_tendsto_nat).2
  rw [← tendsto_sub_nhds_zero_iff]
  have hrem : Filter.Tendsto (fun n : ℕ => (T^(n+1)*C.inverse).trace)
      Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => ‖r‖^(n+1)*B')
    · intro n
      dsimp [T, transfer]
      rw [smul_pow, Matrix.smul_mul, Matrix.trace_smul]
      change ‖r^(n+1) * _‖ ≤ _
      rw [norm_mul, norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
      exact mul_le_mul_of_nonneg_left (hb' (σ^(n+1))) (by positivity)
    · have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg r) hr).mul_const (‖r‖*B')
      simpa only [pow_succ, mul_assoc, zero_mul] using h
  have he (n : ℕ) :
      (∑ j ∈ Finset.range n, r^(j+1)*artinFrobeniusEchoTrace ρ σ (j+1)) -
        (C.inverse*T).trace = -(T^(n+1)*C.inverse).trace := by
    have hh := finite_artin_echo_trace ρ p s σ C n
    change (∑ j ∈ Finset.range n, r^(j+1)*artinFrobeniusEchoTrace ρ σ (j+1)) +
      (T^(n+1)*C.inverse).trace = (C.inverse*T).trace at hh
    rw [← hh]
    abel
  change Filter.Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, r^(j+1)*artinFrobeniusEchoTrace ρ σ (j+1)) - (C.inverse*T).trace) Filter.atTop (nhds 0)
  rw [funext he]
  simpa only [neg_zero] using hrem.neg

theorem mangoldt_artin_log_derivative [Fintype G]
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) (σ : G)
    (C : InverseCertificate (1-transfer ρ p s σ)) :
    -deriv (fun t => (artinLocalInvEuler ρ p t σ)⁻¹) s /
      (artinLocalInvEuler ρ p s σ)⁻¹ =
      ∑' j : ℕ, (Real.log (p:ℝ):ℂ) * (primeRoundTripAmp p s)^(j+1) *
        artinFrobeniusEchoTrace ρ σ (j+1) := by
  rw [artin_local_log_derivative ρ p s σ C]
  have h := (artin_echo_hasSum ρ hp.two_le hs σ C).mul_left (Real.log (p:ℝ):ℂ)
  simpa only [mul_assoc] using h.tsum_eq.symm

/-- A finite Galois group supplies the Frobenius order certificate automatically. -/
def finiteFrobeniusCertificate [Fintype G]
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) (σ : G) :
    InverseCertificate (1-transfer ρ p s σ) :=
  frobeniusCertificate ρ hp hs σ (Fintype.card G) Fintype.card_pos (by exact pow_card_eq_one)

/-- Artin inverse Euler Berezinian for an even and an odd representation. -/
def gradedArtinInvEuler {e : ℕ} (ρE : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (ρO : G →* (Matrix (Fin e) (Fin e) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) : ℂ :=
  artinLocalInvEuler ρE p s σ / artinLocalInvEuler ρO p s σ

theorem graded_artin_derivative {e : ℕ}
    (ρE : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (ρO : G →* (Matrix (Fin e) (Fin e) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G)
    (CE : InverseCertificate (1-transfer ρE p s σ))
    (CO : InverseCertificate (1-transfer ρO p s σ)) :
    HasDerivAt (fun t => gradedArtinInvEuler ρE ρO p t σ)
      (gradedArtinInvEuler ρE ρO p s σ *
        ((Real.log (p:ℝ):ℂ)*supertrace (CE.inverse*transfer ρE p s σ)
           (CO.inverse*transfer ρO p s σ))) s := by
  have hn : artinLocalInvEuler ρO p s σ ≠ 0 := CO.det_ne_zero
  have hh := (artin_invEuler_derivative ρE p s σ CE).div
    (artin_invEuler_derivative ρO p s σ CO) hn
  convert hh using 1
  · rfl
  · unfold gradedArtinInvEuler supertrace
    field_simp [hn]

/-- The arithmetic graded determinant has the actual mathlib von Mangoldt
function as its local prime-power echo weight. -/
theorem graded_mangoldt_artin_correspondence [Fintype G] {e : ℕ}
    (ρE : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (ρO : G →* (Matrix (Fin e) (Fin e) ℂ)ˣ) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) (σ : G) :
    deriv (fun t => gradedArtinInvEuler ρE ρO p t σ) s /
      gradedArtinInvEuler ρE ρO p s σ =
      ∑' j : ℕ, ((Λ (p^(j+1)) : ℝ):ℂ) * primeRoundTripAmp p s ^ (j+1) *
        (artinFrobeniusEchoTrace ρE σ (j+1)-artinFrobeniusEchoTrace ρO σ (j+1)) := by
  let CE := finiteFrobeniusCertificate ρE hp.two_le hs σ
  let CO := finiteFrobeniusCertificate ρO hp.two_le hs σ
  have hn : gradedArtinInvEuler ρE ρO p s σ ≠ 0 := div_ne_zero CE.det_ne_zero CO.det_ne_zero
  rw [(graded_artin_derivative ρE ρO p s σ CE CO).deriv, mul_div_cancel_left₀ _ hn]
  have h := ((artin_echo_hasSum ρE hp.two_le hs σ CE).sub
    (artin_echo_hasSum ρO hp.two_le hs σ CO)).mul_left (Real.log (p:ℝ):ℂ)
  have he : HasSum (fun j : ℕ => ((Λ (p^(j+1)) : ℝ):ℂ) * primeRoundTripAmp p s ^ (j+1) *
        (artinFrobeniusEchoTrace ρE σ (j+1)-artinFrobeniusEchoTrace ρO σ (j+1)))
      ((Real.log (p:ℝ):ℂ)*supertrace (CE.inverse*transfer ρE p s σ)
           (CO.inverse*transfer ρO p s σ)) := by
    apply h.congr_fun
    intro j
    rw [mangoldt_prime_power p j hp]
    simp only [mul_sub, mul_assoc]
  exact he.tsum_eq.symm

end InfoGeometry.Canonical.GaloisSpectralTraceResolvent
