/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction

/-!
# Galois Groups, Artin/Weil L-Functions, and the Riemann Hypothesis

This module connects finite Galois representations, cyclotomic Dirichlet
characters, completed Artin functional equations, and function-field
Weil–Frobenius duality directly to the repository's Riemann Hypothesis corridor:

1. **Artin Galois Representations & Prime Drum Echoes**: conjugation-invariant
   local Euler factors and Frobenius echo traces, the positive-definite
   `G`-invariant Weyl metric forcing every finite-group representation
   eigenvalue onto the unit circle, the regular-representation echo dichotomy,
   cyclic root-of-unity character orthogonality, and geometric-series echo sums.
2. **Cyclotomic Galois Characters & Completed Artin Functional Equations**:
   `galoisToDirichlet` via `IsCyclotomicExtension.Rat.galEquivZMod`, unit-norm
   and conjugation identities for Dirichlet characters, the critical mirror
   `s ↦ 1 - star s`, `CompletedArtinLSystem`, zero/norm symmetry, and reality
   of the rotated Hardy `Z`-function on `Re(s) = 1/2`.
3. **Function-Field Weil–Frobenius RH**: Poincaré duality eigenvalue pairing
   `α ↔ q / α`, equivalence between `‖q^s‖ = √q` and `Re(s) = 1/2`, unitary
   normalization of Frobenius implying `Re(s) = 1/2`, and the Hasse–Weil
   point-count bound `|N_{q^m} - (q^m + 1)| ≤ 2 g q^{m/2}`.
4. **Classical RH & Right-Half-Plane Corridor Bridge**: collapsing the virtual
   mirror `criticalMirror ρ = ρ` and minimizing the prime-drum envelope under
   `RiemannHypothesis` and under
   `RiemannHypothesisHalfPlaneReduction.ZetaRightHalfPlaneNonvanishing`.
5. **Non-Vacuity & Non-Commutativity Witnesses**: explicit quadratic
   `CompletedArtinLSystem` witness and non-commuting `Mat₂(ℂ)` witness.

This module does not assert an unconditional proof of the classical Riemann
Hypothesis or the Generalized Riemann Hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses

open Matrix

private theorem norm_eq_one_of_pow_eq_one {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz, norm_one]
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exfalso
    have hlt' : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hlt hm.ne'
    linarith
  · exact heq
  · exfalso
    have hgt' : 1 < ‖z‖ ^ m := one_lt_pow₀ hgt hm.ne'
    linarith

private theorem norm_exp_eq (z : ℂ) : ‖Complex.exp z‖ = Real.exp z.re := by
  have hsq : ‖Complex.exp z‖ ^ 2 = (Real.exp z.re) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_re, Complex.exp_im]
    calc Real.exp z.re * Real.cos z.im * (Real.exp z.re * Real.cos z.im) +
          Real.exp z.re * Real.sin z.im * (Real.exp z.re * Real.sin z.im)
        = (Real.exp z.re) ^ 2 * (Real.cos z.im ^ 2 + Real.sin z.im ^ 2) := by ring
      _ = (Real.exp z.re) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.exp_pos z.re).le] at h

section ArtinGaloisRepresentationsAndPrimeDrumEchoes

def artinLocalInvEuler {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) : ℂ :=
  (1 - Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) • (ρ σ : Matrix (Fin d) (Fin d) ℂ)).det

def artinFrobeniusEchoTrace {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G) (m : ℕ) : ℂ :=
  ((ρ (σ ^ m) : Matrix (Fin d) (Fin d) ℂ)).trace

theorem artinLocalInvEuler_conj_invariant {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (g σ : G) :
    artinLocalInvEuler ρ p s (g * σ * g⁻¹) = artinLocalInvEuler ρ p s σ := by
  unfold artinLocalInvEuler
  let c : ℂ := Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))
  let Ug : Matrix (Fin d) (Fin d) ℂ := (ρ g : Matrix (Fin d) (Fin d) ℂ)
  let Uginv : Matrix (Fin d) (Fin d) ℂ := (ρ g⁻¹ : Matrix (Fin d) (Fin d) ℂ)
  have hUg_inv : Ug * Uginv = 1 := by
    dsimp [Ug, Uginv]
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hconj : (1 : Matrix (Fin d) (Fin d) ℂ) - c • (ρ (g * σ * g⁻¹) : Matrix (Fin d) (Fin d) ℂ) =
      Ug * (1 - c • (ρ σ : Matrix (Fin d) (Fin d) ℂ)) * Uginv := by
    have hmap : (ρ (g * σ * g⁻¹) : Matrix (Fin d) (Fin d) ℂ) =
        Ug * (ρ σ : Matrix (Fin d) (Fin d) ℂ) * Uginv := by
      dsimp [Ug, Uginv]
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    rw [hmap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUg_inv,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hconj, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm (Ug.det) _ (Uginv.det)]
  have hdet1 : Ug.det * Uginv.det = 1 := by
    rw [← Matrix.det_mul, hUg_inv, Matrix.det_one]
  rw [hdet1, one_mul]

theorem artinFrobeniusEchoTrace_conj_invariant {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (g σ : G) (m : ℕ) :
    artinFrobeniusEchoTrace ρ (g * σ * g⁻¹) m = artinFrobeniusEchoTrace ρ σ m := by
  unfold artinFrobeniusEchoTrace
  have hpow : (g * σ * g⁻¹) ^ m = g * σ ^ m * g⁻¹ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      group
  rw [hpow, map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm]
  have hinv : ((ρ g⁻¹ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) *
      ((ρ g : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

open scoped ComplexOrder

def weylGaloisMetric {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ g : G, ((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)

theorem weylGaloisMetric_posDef_and_invariant {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) :
    (weylGaloisMetric ρ).PosDef ∧
      ∀ σ : G, ((ρ σ : Matrix (Fin d) (Fin d) ℂ))ᴴ * weylGaloisMetric ρ *
        (ρ σ : Matrix (Fin d) (Fin d) ℂ) = weylGaloisMetric ρ := by
  have hH : (weylGaloisMetric ρ).IsHermitian := by
    change (weylGaloisMetric ρ)ᴴ = weylGaloisMetric ρ
    unfold weylGaloisMetric
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hquad : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ),
      star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = ((∑ i : Fin d, Complex.normSq ((M *ᵥ v) i) : ℝ) : ℂ) := by
    intro M v
    have h1 : star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [h1]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]
  have hpos : (weylGaloisMetric ρ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => ?_
    have hmv : weylGaloisMetric ρ *ᵥ v =
        ∑ g : G, (((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v := by
      unfold weylGaloisMetric
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
      exact Finset.sum_comm
    rw [hmv]
    change 0 < star v ⬝ᵥ ∑ g : G, (((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v
    rw [dotProduct_sum]
    have hnn : ∀ g : G,
        0 ≤ (star v ⬝ᵥ
          ((((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v)).re := by
      intro g
      rw [hquad, Complex.ofReal_re]
      exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have h1_pos : 0 < (star v ⬝ᵥ
        ((((ρ 1 : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ 1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v)).re := by
      rw [hquad, map_one, Units.val_one, Matrix.one_mulVec, Complex.ofReal_re]
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
        (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀))
    have hsum_pos : 0 < (∑ g : G,
        (star v ⬝ᵥ
          ((((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v))).re := by
      rw [Complex.re_sum]
      exact lt_of_lt_of_le h1_pos
        (Finset.single_le_sum (fun g _ => hnn g) (Finset.mem_univ (1 : G)))
    rw [RCLike.pos_iff]
    exact ⟨by simpa [RCLike.re_to_complex] using hsum_pos, by
      have him : ∀ g : G, (star v ⬝ᵥ
          ((((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v)).im = 0 := by
        intro g; rw [hquad, Complex.ofReal_im]
      simp [RCLike.im_to_complex, him]⟩
  refine ⟨hpos, fun σ => ?_⟩
  unfold weylGaloisMetric
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight σ)
    (fun g => ((ρ σ : Matrix (Fin d) (Fin d) ℂ))ᴴ *
      (((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)) *
      (ρ σ : Matrix (Fin d) (Fin d) ℂ))
    (fun h => ((ρ h : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ h : Matrix (Fin d) (Fin d) ℂ))
    fun g => ?_
  change ((ρ σ : Matrix (Fin d) (Fin d) ℂ))ᴴ *
      (((ρ g : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ g : Matrix (Fin d) (Fin d) ℂ)) *
      (ρ σ : Matrix (Fin d) (Fin d) ℂ) =
    ((ρ (g * σ) : Matrix (Fin d) (Fin d) ℂ))ᴴ * (ρ (g * σ) : Matrix (Fin d) (Fin d) ℂ)
  rw [map_mul, Units.val_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem artinGalois_eigenvalue_unit_circle {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G)
    {α : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (heig : (ρ σ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v = α • v) :
    ‖α‖ = 1 := by
  obtain ⟨hpos, hinv⟩ := weylGaloisMetric_posDef_and_invariant ρ
  let H := weylGaloisMetric ρ
  let M : Matrix (Fin d) (Fin d) ℂ := (ρ σ : Matrix (Fin d) (Fin d) ℂ)
  have h1 : star v ⬝ᵥ (H *ᵥ v) = star (M *ᵥ v) ⬝ᵥ (H *ᵥ (M *ᵥ v)) := by
    have hinv' : Mᴴ * H * M = H := hinv σ
    calc star v ⬝ᵥ (H *ᵥ v)
        = star v ⬝ᵥ ((Mᴴ * H * M) *ᵥ v) := by rw [hinv']
      _ = star v ⬝ᵥ (Mᴴ *ᵥ (H *ᵥ (M *ᵥ v))) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = star (M *ᵥ v) ⬝ᵥ (H *ᵥ (M *ᵥ v)) := by rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rw [heig, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, RCLike.star_def, mul_comm ((starRingEnd ℂ) α), Complex.mul_conj,
    ← Complex.sq_norm] at h1
  have hre := congrArg RCLike.re h1
  simp only [smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul] at hre
  have hv_pos : 0 < (star v ⬝ᵥ (H *ᵥ v)).re := by
    simpa [RCLike.re_to_complex] using hpos.re_dotProduct_pos hv
  have hsq : ‖α‖ ^ 2 = 1 := by
    have hsub : (‖α‖ ^ 2 - 1) * (star v ⬝ᵥ (H *ᵥ v)).re = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hv_pos.ne')
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg α), Real.sqrt_one] at h

def regularGaloisMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G] (σ : G) :
    Matrix G G ℂ :=
  Matrix.of fun g h => if g = σ * h then 1 else 0

theorem regularGalois_echo_trace_dichotomy {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (σ : G) (m : ℕ) :
    (regularGaloisMatrix (σ ^ m)).trace =
      if σ ^ m = 1 then (Fintype.card G : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, regularGaloisMatrix, Matrix.of_apply]
  by_cases h : σ ^ m = 1
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun g _ => ?_
    have hne : g ≠ σ ^ m * g := by
      intro heq
      apply h
      have h1 : (1 : G) * g = σ ^ m * g := by rw [one_mul]; exact heq
      exact (mul_right_cancel h1).symm
    simp [hne]

theorem cyclic_galois_character_echo_sum {ζ : ℂ} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (m : ℕ) :
    (∑ j : Fin n, (ζ ^ m) ^ (j : ℕ)) = if n ∣ m then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (ζ ^ m) ^ j) n]
  by_cases hdvd : n ∣ m
  · rw [ite_eq_left hdvd]
    have h1 : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).mpr hdvd
    simp [h1]
  · rw [ite_eq_right hdvd]
    have hne1 : ζ ^ m ≠ 1 := fun h1 => hdvd ((hζ.pow_eq_one_iff_dvd m).mp h1)
    have hmul := geom_sum_mul (ζ ^ m) n
    have htop : (ζ ^ m) ^ n - 1 = 0 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    rw [htop] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)

theorem artin_eigenvalue_echo_hasSum {d : ℕ} (α : Fin d → ℂ)
    (hα : ∀ j, ‖α j‖ = 1) {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    let rp : ℂ := Complex.exp (-((Real.log (p : ℝ) : ℂ) * s))
    ∀ j : Fin d,
      HasSum (fun m : ℕ => (Real.log (p : ℝ) : ℂ) * (α j * rp) ^ (m + 1))
        (((Real.log (p : ℝ) : ℂ) * α j * rp) / (1 - α j * rp)) := by
  intro rp j
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hnorm_lt : ‖α j * rp‖ < 1 := by
    rw [norm_mul, hα j, one_mul]
    dsimp [rp]
    rw [norm_exp_eq]
    have hre : (-((Real.log (p : ℝ) : ℂ) * s)).re = -(Real.log (p : ℝ) * s.re) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [Real.log_pos hp1]
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left
    ((Real.log (p : ℝ) : ℂ) * (α j * rp))
  rw [← div_eq_mul_inv, ← mul_assoc] at hgeom
  refine hgeom.congr_fun fun m => ?_
  rw [pow_succ']
  ring

end ArtinGaloisRepresentationsAndPrimeDrumEchoes

section CyclotomicGaloisDirichletAndGRH

def galoisToDirichlet (q : ℕ) [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] (χ : DirichletCharacter ℂ q)
    (σ : K ≃ₐ[ℚ] K) : ℂ :=
  χ ((IsCyclotomicExtension.Rat.galEquivZMod q K σ : (ZMod q)ˣ) : ZMod q)

theorem galoisToDirichlet_mul (q : ℕ) [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] (χ : DirichletCharacter ℂ q)
    (σ τ : K ≃ₐ[ℚ] K) :
    galoisToDirichlet q K χ (σ * τ) =
      galoisToDirichlet q K χ σ * galoisToDirichlet q K χ τ := by
  unfold galoisToDirichlet
  rw [map_mul, Units.val_mul, map_mul]

theorem dirichletChar_unit_norm_and_conj (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) (hχ1 : χ 1 = 1) :
    ‖χ (u : ZMod q)‖ = 1 ∧ star (χ (u : ZMod q)) = χ (↑(u⁻¹) : ZMod q) := by
  have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, hχ1]
  have hnorm : ‖χ (u : ZMod q)‖ = 1 :=
    norm_eq_one_of_pow_eq_one Fintype.card_pos hpow
  have hmul_inv : χ (u : ZMod q) * χ (↑(u⁻¹) : ZMod q) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, hχ1]
  have hmul_conj : χ (u : ZMod q) * star (χ (u : ZMod q)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hnorm, one_pow, Complex.ofReal_one]
  have hne : χ (u : ZMod q) ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  exact ⟨hnorm, mul_left_cancel₀ hne (hmul_conj.trans hmul_inv.symm)⟩

def criticalMirror (s : ℂ) : ℂ :=
  1 - star s

structure CompletedArtinLSystem where
  Λ : ℂ → ℂ
  Λdual : ℂ → ℂ
  rootNumber : ℂ
  rootNumber_unit : ‖rootNumber‖ = 1
  functional_eq : ∀ s : ℂ, Λ (1 - s) = rootNumber * Λdual s
  schwarz_dual : ∀ s : ℂ, Λdual (star s) = star (Λ s)

theorem completedArtinL_criticalMirror (L : CompletedArtinLSystem) (s : ℂ) :
    L.Λ (criticalMirror s) = L.rootNumber * star (L.Λ s) := by
  unfold criticalMirror
  rw [L.functional_eq (star s), L.schwarz_dual s]

theorem completedArtinL_potential_symmetric_and_zero_mirror
    (L : CompletedArtinLSystem) (s : ℂ) :
    ‖L.Λ (criticalMirror s)‖ = ‖L.Λ s‖ ∧
      (L.Λ s = 0 ↔ L.Λ (criticalMirror s) = 0) ∧
      (criticalMirror s = s ↔ s.re = 1 / 2) := by
  have hnorm : ‖L.Λ (criticalMirror s)‖ = ‖L.Λ s‖ := by
    rw [completedArtinL_criticalMirror, norm_mul, L.rootNumber_unit, one_mul, norm_star]
  have hzero : L.Λ s = 0 ↔ L.Λ (criticalMirror s) = 0 := by
    rw [← norm_eq_zero (a := L.Λ s), ← norm_eq_zero (a := L.Λ (criticalMirror s)), hnorm]
  have hfix : criticalMirror s = s ↔ s.re = 1 / 2 := by
    constructor
    · intro h
      have hr := congrArg Complex.re h
      simp only [criticalMirror, Complex.sub_re, Complex.one_re, Complex.star_def,
        Complex.conj_re] at hr
      linarith
    · intro hr
      apply Complex.ext <;> simp [criticalMirror, hr]; norm_num
  exact ⟨hnorm, hzero, hfix⟩

theorem completedArtinL_hardyZ_real_on_criticalLine
    (L : CompletedArtinLSystem) {θ : ℝ}
    (hphase : Complex.exp (2 * (θ : ℂ) * Complex.I) = L.rootNumber) (t : ℝ) :
    let Z := fun τ : ℝ =>
      Complex.exp (-((θ : ℂ) * Complex.I)) * L.Λ ((1 / 2 : ℂ) + (τ : ℂ) * Complex.I)
    (Z t).im = 0 := by
  intro Z
  let s₀ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hfix : criticalMirror s₀ = s₀ := by
    apply Complex.ext <;> simp [criticalMirror, s₀]; norm_num
  have hmir := completedArtinL_criticalMirror L s₀
  rw [hfix, ← hphase] at hmir
  have hconj : star (Z t) = Z t := by
    dsimp [Z]
    change star (Complex.exp (-((θ : ℂ) * Complex.I)) * L.Λ s₀) =
      Complex.exp (-((θ : ℂ) * Complex.I)) * L.Λ s₀
    rw [star_mul', RCLike.star_def, ← Complex.exp_conj, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
    calc Complex.exp ((θ : ℂ) * Complex.I) * (starRingEnd ℂ) (L.Λ s₀)
        = Complex.exp (-((θ : ℂ) * Complex.I)) *
            (Complex.exp (2 * (θ : ℂ) * Complex.I) * star (L.Λ s₀)) := by
            rw [← mul_assoc, ← Complex.exp_add]
            congr 2; ring
      _ = Complex.exp (-((θ : ℂ) * Complex.I)) * L.Λ s₀ := by
            rw [← hmir]
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

end CyclotomicGaloisDirichletAndGRH

section FunctionFieldWeilFrobeniusRH

theorem frobenius_poincare_duality_eigenvalue_pairing
    {n : ℕ} (F J : Matrix (Fin n) (Fin n) ℂ) {q : ℂ}
    (hq : q ≠ 0) (hJ : J.det ≠ 0)
    (hdual : Fᵀ * J * F = q • J) :
    F.det ≠ 0 ∧
      ∀ {α : ℂ}, α ≠ 0 →
        ((α • (1 : Matrix (Fin n) (Fin n) ℂ) - F).det = 0 ↔
          ((q / α) • (1 : Matrix (Fin n) (Fin n) ℂ) - F).det = 0) := by
  have hdet_eq : F.det ^ 2 * J.det = q ^ n * J.det := by
    have hd := congrArg Matrix.det hdual
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Fintype.card_fin] at hd
    linear_combination hd
  have hF2 : F.det ^ 2 = q ^ n := mul_right_cancel₀ hJ hdet_eq
  have hFdet : F.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hF2
    exact pow_ne_zero n hq hF2.symm
  refine ⟨hFdet, fun {α} hα => ?_⟩
  have hmat : (α • (1 : Matrix (Fin n) (Fin n) ℂ) - Fᵀ) * J * F =
      (-α) • (J * ((q / α) • (1 : Matrix (Fin n) (Fin n) ℂ) - F)) := by
    calc (α • (1 : Matrix (Fin n) (Fin n) ℂ) - Fᵀ) * J * F
        = α • (J * F) - Fᵀ * J * F := by
            rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
              Matrix.smul_mul]
      _ = α • (J * F) - q • J := by rw [hdual]
      _ = (-α) • (J * ((q / α) • (1 : Matrix (Fin n) (Fin n) ℂ) - F)) := by
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul]
            have hqα : -α * (q / α) = -q := by field_simp [hα]
            rw [hqα, neg_smul, neg_smul, sub_neg_eq_add, add_comm]
            rfl
  have hdet_rel : (α • (1 : Matrix (Fin n) (Fin n) ℂ) - F).det * J.det * F.det =
      (-α) ^ n * J.det * ((q / α) • (1 : Matrix (Fin n) (Fin n) ℂ) - F).det := by
    have hd := congrArg Matrix.det hmat
    have hT : (α • (1 : Matrix (Fin n) (Fin n) ℂ) - Fᵀ) =
        (α • (1 : Matrix (Fin n) (Fin n) ℂ) - F)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    rw [hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Matrix.det_mul, Fintype.card_fin] at hd
    simpa [mul_assoc] using hd
  have hαn : (-α) ^ n ≠ 0 := pow_ne_zero n (neg_ne_zero.mpr hα)
  constructor
  · intro h0
    rw [h0, zero_mul, zero_mul] at hdet_rel
    exact ((mul_eq_zero.mp hdet_rel.symm).resolve_left (mul_ne_zero hαn hJ))
  · intro h0
    rw [h0, mul_zero] at hdet_rel
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hdet_rel).resolve_right hFdet)).resolve_right hJ)

theorem weil_frobenius_norm_iff_criticalLine {q : ℝ} (hq : 1 < q) (s : ℂ) :
    let α : ℂ := Complex.exp ((Real.log q : ℂ) * s)
    ‖α‖ = Real.sqrt q ↔ s.re = 1 / 2 := by
  intro α
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hlog : 0 < Real.log q := Real.log_pos hq
  have hnorm_α : ‖α‖ = Real.exp (Real.log q * s.re) := by
    dsimp [α]
    rw [norm_exp_eq]
    simp
  have hsqrt_q : Real.sqrt q = Real.exp (Real.log q * (1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0]
  rw [hnorm_α, hsqrt_q, Real.exp_eq_exp]
  constructor
  · exact mul_left_cancel₀ hlog.ne'
  · intro h; rw [h]

theorem weil_unitary_normalized_frobenius_implies_RH
    {n : ℕ} {q : ℝ} (hq : 1 < q)
    (F U : Matrix (Fin n) (Fin n) ℂ)
    (hFU : F = (Real.sqrt q : ℂ) • U)
    (hU : Uᴴ * U = 1)
    {s : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : F *ᵥ v = Complex.exp ((Real.log q : ℂ) * s) • v) :
    s.re = 1 / 2 := by
  let α : ℂ := Complex.exp ((Real.log q : ℂ) * s)
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hUv_norm : ∑ i : Fin n, Complex.normSq ((U *ᵥ v) i) =
      ∑ i : Fin n, Complex.normSq (v i) := by
    have hdot : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by
      symm
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hU, Matrix.one_mulVec] at hdot
    have hre := congrArg Complex.re hdot
    have hnorm_dot : ∀ w : Fin n → ℂ,
        (star w ⬝ᵥ w).re = ∑ i : Fin n, Complex.normSq (w i) := fun w => by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
      refine Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rwa [hnorm_dot, hnorm_dot] at hre
  have hFv : ∑ i : Fin n, Complex.normSq ((F *ᵥ v) i) =
      q * ∑ i : Fin n, Complex.normSq (v i) := by
    rw [hFU]
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul,
      Complex.normSq_ofReal, Real.mul_self_sqrt hq0.le, ← Finset.mul_sum, hUv_norm]
  have hαv : ∑ i : Fin n, Complex.normSq ((F *ᵥ v) i) =
      ‖α‖ ^ 2 * ∑ i : Fin n, Complex.normSq (v i) := by
    rw [heig]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_eq_norm_sq, norm_mul, mul_pow,
      ← Finset.mul_sum, α]
  have hv_pos : 0 < ∑ i : Fin n, Complex.normSq (v i) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀))
  have hsq : ‖α‖ ^ 2 = q := mul_right_cancel₀ hv_pos.ne' (hαv.symm.trans hFv)
  have hnorm : ‖α‖ = Real.sqrt q := by
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg α)] at h
  exact (weil_frobenius_norm_iff_criticalLine hq s).mp hnorm

theorem hasse_weil_point_count_bound {g m : ℕ} {q : ℝ}
    (α : Fin (2 * g) → ℂ) (hweil : ∀ j, ‖α j‖ = Real.sqrt q)
    (Nqm : ℝ)
    (hlefschetz : (Nqm : ℂ) = ((q ^ m + 1 : ℝ) : ℂ) - ∑ j : Fin (2 * g), (α j) ^ m) :
    |Nqm - (q ^ m + 1)| ≤ 2 * (g : ℝ) * (Real.sqrt q) ^ m := by
  have hdiff : (((Nqm - (q ^ m + 1) : ℝ) : ℂ)) = -(∑ j : Fin (2 * g), (α j) ^ m) := by
    push_cast at hlefschetz ⊢
    linear_combination hlefschetz
  have hnorm := congrArg norm hdiff
  rw [Complex.norm_real, Real.norm_eq_abs, norm_neg] at hnorm
  rw [hnorm]
  calc ‖∑ j : Fin (2 * g), (α j) ^ m‖
      ≤ ∑ j : Fin (2 * g), ‖(α j) ^ m‖ := norm_sum_le _ _
    _ = ∑ _j : Fin (2 * g), (Real.sqrt q) ^ m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_pow, hweil j]
    _ = 2 * (g : ℝ) * (Real.sqrt q) ^ m := by
        simp [Nat.cast_mul]

end FunctionFieldWeilFrobeniusRH

section ClassicalRHConsequencesForMirrorAndStaircase

theorem riemannHypothesis_collapses_virtual_mirror_and_minimizes_drum_envelope
    (hRH : RiemannHypothesis) {ρ : ℂ}
    (hzero : riemannZeta ρ = 0)
    (htrivial : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1))
    (hone : ρ ≠ 1) :
    ρ.re = 1 / 2 ∧
      criticalMirror ρ = ρ ∧
      (∀ k : ℝ, (2 * ρ.re - 1) / ((1 / 2 - ρ.re) ^ 2 + (k - ρ.im) ^ 2) = 0) ∧
      (∀ x : ℝ, 1 < x → max (x ^ ρ.re) (x ^ (criticalMirror ρ).re) = Real.sqrt x) := by
  have hre : ρ.re = 1 / 2 := hRH ρ hzero htrivial hone
  have hmir : criticalMirror ρ = ρ := by
    apply Complex.ext <;> simp [criticalMirror, hre]; norm_num
  have hperp : ∀ k : ℝ, (2 * ρ.re - 1) / ((1 / 2 - ρ.re) ^ 2 + (k - ρ.im) ^ 2) = 0 := by
    intro k
    rw [hre]
    norm_num
  have henv : ∀ x : ℝ, 1 < x →
      max (x ^ ρ.re) (x ^ (criticalMirror ρ).re) = Real.sqrt x := by
    intro x _
    rw [hmir, max_self, hre, Real.sqrt_eq_rpow]
  exact ⟨hre, hmir, hperp, henv⟩

/-- Bridge from the repository's right-half-plane nonvanishing corridor to
mirror collapse and prime-drum envelope minimization. -/
theorem rightHalfPlane_collapses_virtual_mirror_and_minimizes_drum_envelope
    (hnv : InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction.ZetaRightHalfPlaneNonvanishing)
    {ρ : ℂ} (hzero : riemannZeta ρ = 0)
    (htrivial : ¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) (hone : ρ ≠ 1) :
    ρ.re = 1 / 2 ∧
      criticalMirror ρ = ρ ∧
      (∀ k : ℝ, (2 * ρ.re - 1) / ((1 / 2 - ρ.re) ^ 2 + (k - ρ.im) ^ 2) = 0) ∧
      (∀ x : ℝ, 1 < x → max (x ^ ρ.re) (x ^ (criticalMirror ρ).re) = Real.sqrt x) :=
  riemannHypothesis_collapses_virtual_mirror_and_minimizes_drum_envelope
    (InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction.riemannHypothesis_of_rightHalfPlane hnv)
    hzero htrivial hone

end ClassicalRHConsequencesForMirrorAndStaircase

section Witnesses

/-- Concrete non-vacuous `CompletedArtinLSystem` witness (`Λ(s) = (s - 1/2)^2`, `ε = 1`). -/
def quadraticCompletedArtinL : CompletedArtinLSystem where
  Λ s := (s - 1 / 2) ^ 2
  Λdual s := (s - 1 / 2) ^ 2
  rootNumber := 1
  rootNumber_unit := norm_one
  functional_eq s := by ring
  schwarz_dual s := by
    simp

theorem quadraticCompletedArtinL_nonvacuous_witness :
    quadraticCompletedArtinL.Λ (1 / 2) = 0 ∧
      quadraticCompletedArtinL.Λ 1 ≠ 0 := by
  constructor
  · simp [quadraticCompletedArtinL]
  · simp only [quadraticCompletedArtinL]
    norm_num

/-- Concrete non-commuting generator pair in `Matrix (Fin 2) (Fin 2) ℂ`. -/
def artinMatE1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def artinMatE2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ` confirming genuine
non-Abelian Artin representation matrix arithmetic. -/
theorem artin_mat2_noncomm_witness :
    artinMatE1 * artinMatE2 ≠ artinMatE2 * artinMatE1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [artinMatE1, artinMatE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Non-commutativity witness on `Matrix (Fin n) (Fin n) ℂ` for every `n ≥ 2`. -/
theorem artin_mat_fin_noncomm_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A * B ≠ B * A := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; simp [i0, i1, Fin.ext_iff] at h
  refine ⟨Matrix.single i0 i1 (1 : ℂ), Matrix.single i0 i0 (1 : ℂ), ?_⟩
  intro h
  have h01 := congrFun (congrFun h i0) i1
  simp [Matrix.mul_apply, Matrix.single_apply, hne] at h01

end Witnesses

end InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses
