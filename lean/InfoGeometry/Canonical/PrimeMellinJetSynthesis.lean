/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeMellinSeparation
import InfoGeometry.Physics.PrimeOperatorCurvatureJet
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Prime Mellin Jet Synthesis

Arithmetic von Mangoldt Taylor weights, Drazin nilpotent jets, and exact synthesis
joint-kernel characterization.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.PrimeMellinJetSynthesis
open PrimeMellinSeparation
open scoped BigOperators

/-- A positive power is encoded by m+1; the third coordinate is jet order. -/
abbrev Stage := {p : ℕ // p.Prime} × ℕ × ℕ

/-- Taylor coefficient of the half-density Mellin kernel, including the
von Mangoldt prime-power weight log p. -/
def scale (s : Stage) : ℝ :=
  Real.log (s.1.val : ℝ) *
    (((s.2.1+1 : ℕ) : ℝ) * Real.log (s.1.val : ℝ)) ^ s.2.2 /
      (s.2.2.factorial : ℝ)

theorem scale_pos (s : Stage) : 0 < scale s := by
  have hp := log_prime_pos s.1.property
  have hm : 0 < ((s.2.1+1 : ℕ) : ℝ) := by positivity
  have hf : 0 < (s.2.2.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  exact div_pos (mul_pos hp (pow_pos (mul_pos hm hp) _)) hf

/-- Actual native arithmetic weight, not an independent fitted parameter. -/
theorem mangoldt_scale (s : Stage) :
    scale s = _root_.ArithmeticFunction.vonMangoldt (s.1.val ^ (s.2.1+1)) *
      (((s.2.1+1 : ℕ) : ℝ) * Real.log (s.1.val : ℝ)) ^ s.2.2 /
        (s.2.2.factorial : ℝ) := by
  rw [_root_.ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero s.2.1),
    _root_.ArithmeticFunction.vonMangoldt_apply_prime s.1.property]
  rfl

theorem scale_complex_ne_zero (s : Stage) : (scale s : ℂ) ≠ 0 := by
  exact_mod_cast (scale_pos s).ne'

/-- The order-j Taylor coefficient is scale times the Mellin exponential.
The exponential itself is evaluated on actual complex spectral coordinates. -/
theorem coefficient_formula (s : Stage) (z : ℂ) :
    (scale s : ℂ) * node s.1.val z ^ (s.2.1+1) =
      (scale s : ℂ) * Complex.exp
        (((s.2.1+1 : ℕ) : ℂ) * (Real.log (s.1.val : ℝ) : ℂ) * (z-1/2)) := by
  rw [node_pow]

variable {n : ℕ} {a : Type*} [Fintype a] [DecidableEq a]
local notation "Mat" => Matrix a a ℂ

/-- Retain each curvature jet as a separate channel, with its exact Mellin
Taylor weight. Summing over the jet order is a different observation map. -/
def channel (z : Fin n → ℂ) (F : Fin n → ℕ → Mat) (s : Stage) :
    (Fin n → ℂ) →ₗ[ℂ] Mat where
  toFun v := (scale s : ℂ) •
    ∑ i, (v i * node s.1.val (z i)^(s.2.1+1)) • F i s.2.2
  map_add' v w := by
    simp [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c v := by
    apply Matrix.ext
    intro x y
    change ((scale s : ℂ) • ∑ i, ((c • v) i * node s.1.val (z i)^(s.2.1+1)) •
      F i s.2.2) x y =
      (c • ((scale s : ℂ) • ∑ i, (v i * node s.1.val (z i)^(s.2.1+1)) • F i s.2.2)) x y
    simp [Pi.smul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

omit [Fintype a] [DecidableEq a] in
theorem channel_apply (z : Fin n → ℂ) (F : Fin n → ℕ → Mat) (s : Stage)
    (v : Fin n → ℂ) (x y : a) :
    channel z F s v x y = (scale s : ℂ) *
      ∑ i, (v i * F i s.2.2 x y) * node s.1.val (z i)^(s.2.1+1) := by
  change ((scale s : ℂ) • ∑ i, (v i * node s.1.val (z i)^(s.2.1+1)) •
    F i s.2.2) x y = _
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every sheet whose jet seed is visible is recovered by the positive powers
of one good prime. No linear independence of matrix-valued features assumed. -/
theorem visible_coefficient_zero (z : Fin n → ℂ) (F : Fin n → ℕ → Mat)
    (p : {p : ℕ // p.Prime}) (hp : Function.Injective (fun i => node p.val (z i)))
    (v : Fin n → ℂ) (j : ℕ)
    (h : ∀ m : Fin n, channel z F (p,m.val,j) v = 0)
    (i : Fin n) (hi : F i j ≠ 0) : v i = 0 := by
  classical
  by_contra hv
  apply hi
  apply Matrix.ext
  intro x y
  have hsum : ∀ m : Fin n,
      ∑ k, (v k * F k j x y) * node p.val (z k) ^ (m.val+1) = 0 := by
    intro m
    have hh := congrArg (fun M : Mat => M x y) (h m)
    rw [channel_apply] at hh
    change (scale (p,m.val,j) : ℂ) * _ = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (scale_complex_ne_zero _)
  have hz := positive_power_separation (fun k => node p.val (z k)) hp
    (fun k => node_ne_zero p.val (z k)) (fun k => v k * F k j x y) hsum
  have hentry : v i * F i j x y = 0 := congrFun hz i
  exact (mul_eq_zero.mp hentry).resolve_left hv

/-- Exact joint kernel: only sheets with identically zero jet families can
remain invisible. The nonzero prime-power weight never creates a new kernel. -/
theorem joint_kernel_iff (z : Fin n → ℂ) (hz : Function.Injective z)
    (F : Fin n → ℕ → Mat) (v : Fin n → ℂ) :
    (∀ s : Stage, channel z F s v = 0) ↔
      ∀ i j, v i • F i j = 0 := by
  constructor
  · intro h i j
    by_cases hF : F i j = 0
    · simp [hF]
    · obtain ⟨p,_,hp,hinj⟩ := exists_separating_prime z hz 0
      have hv := visible_coefficient_zero z F ⟨p,hp⟩ hinj v j
        (fun m => h (⟨p,hp⟩,m.val,j)) i hF
      simp [hv]
  · intro h s
    change (scale s : ℂ) • ∑ i, (v i * node s.1.val (z i)^(s.2.1+1)) •
      F i s.2.2 = 0
    have he : ∀ i : Fin n, (v i * node s.1.val (z i)^(s.2.1+1)) •
        F i s.2.2 = 0 := by
      intro i
      rw [mul_comm, ← smul_smul, h i, smul_zero]
    simp [he]

/-- Concrete Drazin-Peirce feature, reusing the existing owner. -/
def drazinFeature (Gamma Omega N Q : Fin n → Mat) (i : Fin n) (j : ℕ) : Mat :=
  InfoGeometry.Physics.PrimeOperatorCurvatureJet.jetFeature (Gamma i) (Omega i) (N i) (Q i) j

theorem drazinFeature_truncates (Gamma Omega N Q : Fin n → Mat)
    (k : ℕ) (hN : ∀ i, N i ^ k = 0) (i : Fin n) (j : ℕ) (hj : k ≤ j) :
    drazinFeature Gamma Omega N Q i j = 0 :=
  InfoGeometry.Physics.PrimeOperatorCurvatureJet.jetFeature_truncates
    (Gamma i) (Omega i) (N i) (Q i) k j (hN i) hj

theorem drazin_channel_truncates (z : Fin n → ℂ) (Gamma Omega N Q : Fin n → Mat)
    (k : ℕ) (hN : ∀ i, N i ^ k = 0) (s : Stage) (hs : k ≤ s.2.2)
    (v : Fin n → ℂ) : channel z (drazinFeature Gamma Omega N Q) s v = 0 := by
  change (scale s : ℂ) • ∑ i, (v i * node s.1.val (z i)^(s.2.1+1)) •
    drazinFeature Gamma Omega N Q i s.2.2 = 0
  simp [drazinFeature_truncates Gamma Omega N Q k hN _ _ hs]

/-- The Drazin commutation law makes all operator jets right multiples of
the zeroth seed. A higher *trace* can survive a zero trace, but a higher
operator jet cannot survive an identically zero operator seed. -/
theorem drazinFeature_seed_factor (Gamma Omega N Q : Fin n → Mat)
    (i : Fin n) (hQ : Q i * N i = N i * Q i) (j : ℕ) :
    drazinFeature Gamma Omega N Q i j =
      drazinFeature Gamma Omega N Q i 0 * N i ^ j := by
  have hc : Q i * N i ^ j = N i ^ j * Q i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hQ, ← mul_assoc]
  unfold drazinFeature InfoGeometry.Physics.PrimeOperatorCurvatureJet.jetFeature
  simp only [pow_zero,mul_one]
  calc
    Gamma i * Omega i * N i ^ j * Q i =
        Gamma i * Omega i * (N i ^ j * Q i) := by noncomm_ring
    _ = Gamma i * Omega i * (Q i * N i ^ j) := by rw [hc]
    _ = Gamma i * Omega i * Q i * N i ^ j := by noncomm_ring

theorem drazin_seed_visible_iff (Gamma Omega N Q : Fin n → Mat)
    (i : Fin n) (hQ : Q i * N i = N i * Q i) :
    (∃ j, drazinFeature Gamma Omega N Q i j ≠ 0) ↔
      drazinFeature Gamma Omega N Q i 0 ≠ 0 := by
  constructor
  · rintro ⟨j,hj⟩ hzero
    exact hj (by rw [drazinFeature_seed_factor Gamma Omega N Q i hQ j,hzero,zero_mul])
  · intro h
    exact ⟨0,h⟩

/-- Relabel all sheets, coefficients and features together. This covers the
sheet permutations of the preceding Artin monodromy module. -/
theorem channel_relabel (e : Equiv.Perm (Fin n)) (z : Fin n → ℂ)
    (F : Fin n → ℕ → Mat) (s : Stage) (v : Fin n → ℂ) :
    channel (z ∘ e) (F ∘ e) s (v ∘ e) = channel z F s v := by
  ext x y
  rw [channel_apply, channel_apply]
  exact congr_arg ((scale s : ℂ) * ·)
    (Equiv.sum_comp e
      (fun i => (v i * F i s.2.2 x y) * node s.1.val (z i) ^ (s.2.1 + 1)))

/-- Any invertible frame transport preserves separation; covariance holds
even before taking the metric or the trace. -/
theorem channel_transport (U : Mat →ₗ[ℂ] Mat) (z : Fin n → ℂ)
    (F : Fin n → ℕ → Mat) (s : Stage) (v : Fin n → ℂ) :
    channel z (fun i j => U (F i j)) s v = U (channel z F s v) := by
  change (scale s : ℂ) • ∑ i, (v i * node s.1.val (z i)^(s.2.1+1)) • U (F i s.2.2) =
    U ((scale s : ℂ) • ∑ i, (v i * node s.1.val (z i)^(s.2.1+1)) • F i s.2.2)
  simp only [map_smul, map_sum]

end InfoGeometry.Canonical.PrimeMellinJetSynthesis
