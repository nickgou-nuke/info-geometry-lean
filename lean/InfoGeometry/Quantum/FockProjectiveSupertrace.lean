/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Fock Occupation Parity Counts, Projective Rays, and Graded Partition Supertraces

Formalizes the finite fermionic Fock space on `n` modes indexed by `FockBasis n = Fin n → Bool`,
defines occupation counts `particleCount`, fermion parity `(-1)^N`, unnormalized Gibbs state
vectors `unnormFockVec z`, their homogeneous projective ray `fockProjectiveRay z : ℙ ℝ (FockVec n)`,
and proves exact closed-form product laws for both the partition function
`fockPartitionZ z = ∏ i, (1 + exp(z i))` and graded supertrace
`fockSupertraceZ z = ∏ i, (1 - exp(z i))`, linking their normalized ratio directly to
`∏ i, (-tanh(z i / 2))`.
-/

namespace InfoGeometry.Quantum.FockProjectiveSupertrace

open scoped LinearAlgebra.Projectivization
open scoped BigOperators

set_option autoImplicit false

/-- Computational occupation basis for `n` fermionic modes. -/
abbrev FockBasis (n : ℕ) := Fin n → Bool

/-- Real Fock state vectors on `n` fermionic modes. -/
abbrev FockVec (n : ℕ) := FockBasis n → ℝ

/-- Total fermion number `N(s)` of an occupation bitstring `s`. -/
def particleCount {n : ℕ} (s : FockBasis n) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

/-- Fermion parity sign `(-1)^N(s)` as a real scalar. -/
def fermionParity {n : ℕ} (s : FockBasis n) : ℝ :=
  (-1 : ℝ) ^ particleCount s

/-- Unnormalized occupation amplitude `∏ᵢ exp(zᵢ)^{sᵢ}` with rapidity/fugacity logits `z`. -/
noncomputable def unnormFockVec {n : ℕ} (z : Fin n → ℝ) (s : FockBasis n) : ℝ :=
  ∏ i : Fin n, if s i then Real.exp (z i) else 1

theorem unnormFockVec_pos {n : ℕ} (z : Fin n → ℝ) (s : FockBasis n) :
    0 < unnormFockVec z s := by
  unfold unnormFockVec
  refine Finset.prod_pos fun i _ => ?_
  by_cases hs : s i <;> simp [hs, Real.exp_pos]

theorem unnormFockVec_ne_zero {n : ℕ} (z : Fin n → ℝ) :
    unnormFockVec z ≠ 0 := by
  intro h0
  have hpos := unnormFockVec_pos z (fun _ => false)
  have hz : unnormFockVec z (fun _ => false) = 0 := congrFun h0 _
  linarith

/-- Homogeneous projective ray `[unnormFockVec z]` in `ℙ ℝ (FockVec n)`. -/
noncomputable def fockProjectiveRay {n : ℕ} (z : Fin n → ℝ) : ℙ ℝ (FockVec n) :=
  Projectivization.mk ℝ (unnormFockVec z) (unnormFockVec_ne_zero z)

theorem fockProjectiveRay_scale {n : ℕ} (z : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    Projectivization.mk ℝ (c • unnormFockVec z)
        (smul_ne_zero hc (unnormFockVec_ne_zero z)) =
      fockProjectiveRay z := by
  exact (Projectivization.mk_eq_mk_iff ℝ (c • unnormFockVec z) (unnormFockVec z)
    (smul_ne_zero hc (unnormFockVec_ne_zero z)) (unnormFockVec_ne_zero z)).mpr
    ⟨Units.mk0 c hc, by
      simp [Units.smul_def]⟩

/-- Graded Fock partition supertrace `Str(exp(N̂·z)) = ∑_s (-1)^{N(s)} ∏ᵢ e^{sᵢ zᵢ}`. -/
noncomputable def fockSupertraceZ {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  ∑ s : FockBasis n, fermionParity s * unnormFockVec z s

/-- Unnormalized partition normalization sum `Z(z) = ∑_s ∏ᵢ e^{sᵢ zᵢ}`. -/
noncomputable def fockPartitionZ {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  ∑ s : FockBasis n, unnormFockVec z s

private def fockSplitEquiv (n : ℕ) : FockBasis (n + 1) ≃ Bool × FockBasis n where
  toFun s := (s 0, fun i : Fin n => s i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv s := by
    ext i
    refine Fin.cases rfl (fun j => rfl) i
  right_inv p := by
    ext
    · rfl
    · rfl

private theorem particleCount_cons {n : ℕ} (b : Bool) (s : FockBasis n) :
    particleCount (Fin.cons b s) = (if b then 1 else 0) + particleCount s := by
  simp only [particleCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem fermionParity_cons {n : ℕ} (b : Bool) (s : FockBasis n) :
    fermionParity (Fin.cons b s) = (if b then (-1 : ℝ) else 1) * fermionParity s := by
  simp only [fermionParity, particleCount_cons, pow_add]
  cases b <;> simp [pow_zero, pow_one]

private theorem unnormFockVec_cons {n : ℕ} (z : Fin (n + 1) → ℝ) (b : Bool) (s : FockBasis n) :
    unnormFockVec z (Fin.cons b s) =
      (if b then Real.exp (z 0) else 1) * unnormFockVec (fun i : Fin n => z i.succ) s := by
  simp only [unnormFockVec, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem fockSupertraceZ_eq_prod :
    ∀ (n : ℕ) (z : Fin n → ℝ), fockSupertraceZ z = ∏ i : Fin n, (1 - Real.exp (z i))
  | 0, z => by
      simp [fockSupertraceZ, fermionParity, particleCount, unnormFockVec]
  | n + 1, z => by
      unfold fockSupertraceZ
      rw [← Fintype.sum_equiv (fockSplitEquiv n).symm
        (fun p : Bool × FockBasis n =>
          fermionParity (Fin.cons p.1 p.2) * unnormFockVec z (Fin.cons p.1 p.2))
        (fun s : FockBasis (n + 1) => fermionParity s * unnormFockVec z s)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue :
          (∑ s : FockBasis n,
            fermionParity (Fin.cons true s) * unnormFockVec z (Fin.cons true s)) =
            -Real.exp (z 0) * fockSupertraceZ (fun i => z i.succ) := by
        simp only [fermionParity_cons, unnormFockVec_cons, ↓reduceIte, fockSupertraceZ,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      have hfalse :
          (∑ s : FockBasis n,
            fermionParity (Fin.cons false s) * unnormFockVec z (Fin.cons false s)) =
            fockSupertraceZ (fun i => z i.succ) := by
        simp [fermionParity_cons, unnormFockVec_cons, fockSupertraceZ]
      rw [htrue, hfalse, fockSupertraceZ_eq_prod n (fun i => z i.succ), Fin.prod_univ_succ]
      ring

theorem fockPartitionZ_eq_prod :
    ∀ (n : ℕ) (z : Fin n → ℝ), fockPartitionZ z = ∏ i : Fin n, (1 + Real.exp (z i))
  | 0, z => by
      simp [fockPartitionZ, unnormFockVec]
  | n + 1, z => by
      unfold fockPartitionZ
      rw [← Fintype.sum_equiv (fockSplitEquiv n).symm
        (fun p : Bool × FockBasis n => unnormFockVec z (Fin.cons p.1 p.2))
        (fun s : FockBasis (n + 1) => unnormFockVec z s)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue :
          (∑ s : FockBasis n, unnormFockVec z (Fin.cons true s)) =
            Real.exp (z 0) * fockPartitionZ (fun i => z i.succ) := by
        simp only [unnormFockVec_cons, ↓reduceIte, fockPartitionZ, Finset.mul_sum]
      have hfalse :
          (∑ s : FockBasis n, unnormFockVec z (Fin.cons false s)) =
            fockPartitionZ (fun i => z i.succ) := by
        simp [unnormFockVec_cons, fockPartitionZ]
      rw [htrue, hfalse, fockPartitionZ_eq_prod n (fun i => z i.succ), Fin.prod_univ_succ]
      ring

theorem fockPartitionZ_pos (n : ℕ) (z : Fin n → ℝ) :
    0 < fockPartitionZ z := by
  rw [fockPartitionZ_eq_prod]
  refine Finset.prod_pos fun i _ => ?_
  linarith [Real.exp_pos (z i)]

private theorem neg_tanh_half_eq (x : ℝ) :
    -Real.tanh (x / 2) = (1 - Real.exp x) / (1 + Real.exp x) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hx : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add, add_halves]
  have he : Real.exp (x / 2) ≠ 0 := Real.exp_ne_zero (x / 2)
  have hpos : 1 + Real.exp x ≠ 0 := by linarith [Real.exp_pos x]
  have hcosh : (Real.exp (x / 2) + (Real.exp (x / 2))⁻¹) / 2 ≠ 0 := by
    positivity
  rw [hx]
  field_simp
  ring

theorem fockSupertraceZ_div_partitionZ (n : ℕ) (z : Fin n → ℝ) :
    fockSupertraceZ z / fockPartitionZ z = ∏ i : Fin n, (-Real.tanh (z i / 2)) := by
  rw [fockSupertraceZ_eq_prod, fockPartitionZ_eq_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (neg_tanh_half_eq (z i)).symm

end InfoGeometry.Quantum.FockProjectiveSupertrace
