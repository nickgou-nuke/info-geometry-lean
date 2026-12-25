/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.GradedSpectralResolvent
import Mathlib.Algebra.Ring.GeomSum

noncomputable section
namespace InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
open GradedSpectralResolvent Matrix
open scoped BigOperators

section Ring
variable {R : Type*} [Ring R]

/-- Algebraic Drazin conditions, without claiming existence or minimal index. -/
structure DrazinWitness (A : R) where
  inverse : R
  index : ℕ
  commute : A * inverse = inverse * A
  reflexive : inverse * A * inverse = inverse
  power : A^(index+1) * inverse = A^index

namespace DrazinWitness
variable {A : R} (D : DrazinWitness A)

def stable : R := A * D.inverse
def radical : R := 1 - D.stable

theorem stable_idempotent : D.stable * D.stable = D.stable := by
  unfold stable
  rw [← mul_assoc, mul_assoc A D.inverse A, mul_assoc, D.reflexive]

theorem radical_idempotent : D.radical * D.radical = D.radical := by
  unfold radical
  noncomm_ring [D.stable_idempotent]

theorem stable_radical_zero : D.stable * D.radical = 0 := by
  unfold radical
  rw [mul_sub, mul_one, D.stable_idempotent, sub_self]

theorem radical_stable_zero : D.radical * D.stable = 0 := by
  unfold radical
  rw [sub_mul, one_mul, D.stable_idempotent, sub_self]

theorem stable_add_radical : D.stable + D.radical = 1 := by
  unfold radical
  abel

theorem stable_commutes : Commute A D.stable := by
  unfold stable
  change A * (A * D.inverse) = A * D.inverse * A
  rw [mul_assoc, ← D.commute]

theorem radical_commutes : Commute A D.radical := by
  unfold radical
  exact (Commute.one_right A).sub_right D.stable_commutes

theorem inverse_support_left : D.stable * D.inverse = D.inverse := by
  unfold stable
  rw [D.commute, D.reflexive]

theorem inverse_support_right : D.inverse * D.stable = D.inverse := by
  unfold stable
  rw [← mul_assoc, D.reflexive]

theorem power_radical_zero : A^D.index * D.radical = 0 := by
  unfold radical stable
  rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, D.power, sub_self]

theorem radical_pow_succ (n : ℕ) : D.radical^(n+1) = D.radical := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, D.radical_idempotent]

/-- The Peirce radical is genuinely nilpotent under the Drazin certificate. -/
theorem radical_operator_nilpotent : IsNilpotent (A * D.radical) := by
  refine ⟨D.index+1, ?_⟩
  rw [D.radical_commutes.mul_pow, D.radical_pow_succ, pow_succ',
    mul_assoc, D.power_radical_zero, mul_zero]

end DrazinWitness
end Ring

section Matrix
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Finite Laurent resolvent of a nilpotent sector, evaluated away from zero. -/
def nilpotentResolvent (N : Matrix ι ι 𝕜) (k : ℕ) (z : 𝕜) : Matrix ι ι 𝕜 :=
  z⁻¹ • ∑ j ∈ Finset.range k, (z⁻¹ • N)^j

def nilpotent_resolvent_certificate (N : Matrix ι ι 𝕜) (k : ℕ) (hk : N^k = 0)
    (z : 𝕜) (hz : z ≠ 0) :
    InverseCertificate (pencil N z) := by
  let X := z⁻¹ • N
  have hX : X^k = 0 := by dsimp [X]; rw [smul_pow, hk, smul_zero]
  have hp : pencil N z = z • (1-X) := by
    unfold pencil
    dsimp [X]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  refine ⟨nilpotentResolvent N k z, ?_, ?_⟩
  · rw [hp, nilpotentResolvent, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hz, one_smul]
    change (∑ j ∈ Finset.range k, X^j)*(1-X) = 1
    rw [geom_sum_mul_neg, hX, sub_zero]
  · rw [hp, nilpotentResolvent, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ hz, one_smul]
    change (1-X)*(∑ j ∈ Finset.range k, X^j) = 1
    rw [mul_neg_geom_sum, hX, sub_zero]

theorem nilpotent_trace_pole (N : Matrix ι ι 𝕜) (k : ℕ) (hk : 0 < k)
    (hN : N^k = 0) (z : 𝕜) :
    (nilpotentResolvent N k z).trace = z⁻¹ * (Fintype.card ι : 𝕜) := by
  unfold nilpotentResolvent
  rw [Matrix.trace_smul, Matrix.trace_sum]
  change z⁻¹ * (∑ j ∈ Finset.range k, ((z⁻¹ • N)^j).trace) = _
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    have hX : IsNilpotent (z⁻¹ • N) := ⟨k, by rw [smul_pow, hN, smul_zero]⟩
    exact (Matrix.isNilpotent_trace_of_isNilpotent
      (hX.pow_of_pos hne)).eq_zero
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hk))

theorem nilpotent_spectralDet (N : Matrix ι ι 𝕜) (hN : IsNilpotent N) (z : 𝕜) :
    spectralDet N z = z^(Fintype.card ι) := by
  have hp := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN).eq_zero
  rw [sub_eq_zero] at hp
  rw [spectralDet_charpoly, hp, Polynomial.eval_pow, Polynomial.eval_X]

/-- A real or complex nilpotent even/odd sector contributes only the graded zero-mode pole. -/
theorem graded_nilpotent_log_derivative (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hE : E^k = 0) (hO : O^l = 0)
    (z : 𝕜) (hz : z ≠ 0) :
    deriv (spectralBerezinian E O) z / spectralBerezinian E O z =
      z⁻¹ * ((Fintype.card ι : 𝕜) - (Fintype.card κ : 𝕜)) := by
  rw [spectral_log_derivative E O z
    (nilpotent_resolvent_certificate E k hE z hz)
    (nilpotent_resolvent_certificate O l hO z hz)]
  change (nilpotentResolvent E k z).trace - (nilpotentResolvent O l z).trace = _
  rw [nilpotent_trace_pole E k hk hE, nilpotent_trace_pole O l hl hO, mul_sub]

/-- The Peirce projector inserted on both sides selects the actual nilpotent sector,
rather than treating the entire ambient matrix as a zero mode. -/
def radicalResolvent (A : Matrix ι ι 𝕜) (D : DrazinWitness A) (z : 𝕜) :
    Matrix ι ι 𝕜 :=
  D.radical * nilpotentResolvent (A * D.radical) (D.index+1) z * D.radical

theorem radical_pencil_intertwine (A : Matrix ι ι 𝕜) (D : DrazinWitness A) (z : 𝕜) :
    pencil A z * D.radical = D.radical * pencil (A * D.radical) z ∧
    D.radical * pencil A z = pencil (A * D.radical) z * D.radical := by
  have hc : A * D.radical = D.radical * A := D.radical_commutes.eq
  have h1 : D.radical * (A * D.radical) = A * D.radical := by
    rw [← mul_assoc, ← hc, mul_assoc, D.radical_idempotent]
  have h2 : (A * D.radical) * D.radical = A * D.radical := by
    rw [mul_assoc, D.radical_idempotent]
  constructor
  · simp only [pencil, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, h1]
  · simp only [pencil, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, h2, ← hc]

theorem radical_resolvent_partial (A : Matrix ι ι 𝕜) (D : DrazinWitness A)
    (z : 𝕜) (hz : z ≠ 0) :
    pencil A z * radicalResolvent A D z = D.radical ∧
      radicalResolvent A D z * pencil A z = D.radical := by
  have hn : (A * D.radical)^(D.index+1) = 0 := by
    rw [D.radical_commutes.mul_pow, D.radical_pow_succ, pow_succ',
      mul_assoc, D.power_radical_zero, mul_zero]
  let C := nilpotent_resolvent_certificate (A * D.radical) (D.index+1) hn z hz
  have hi := radical_pencil_intertwine A D z
  change pencil A z * (D.radical * C.inverse * D.radical) = D.radical ∧
    (D.radical * C.inverse * D.radical) * pencil A z = D.radical
  constructor
  · rw [← mul_assoc, ← mul_assoc, hi.1, mul_assoc D.radical, C.right, mul_one,
      D.radical_idempotent]
  · rw [mul_assoc, hi.2, ← mul_assoc, mul_assoc D.radical, C.left, mul_one,
      D.radical_idempotent]

/-- A supplied inverse on the stable Peirce sector plus the finite nilpotent
Laurent resolvent constructs an actual inverse on the ambient space. -/
def drazinResolventCertificate (A : Matrix ι ι 𝕜) (D : DrazinWitness A)
    (z : 𝕜) (hz : z ≠ 0) (S : Matrix ι ι 𝕜)
    (hL : S * pencil A z = D.stable)
    (hR : pencil A z * S = D.stable) :
    InverseCertificate (pencil A z) where
  inverse := S + radicalResolvent A D z
  left := by rw [Matrix.add_mul, hL, (radical_resolvent_partial A D z hz).2, D.stable_add_radical]
  right := by rw [Matrix.mul_add, hR, (radical_resolvent_partial A D z hz).1, D.stable_add_radical]

theorem radical_resolvent_trace (A : Matrix ι ι 𝕜) (D : DrazinWitness A) (z : 𝕜) :
    (radicalResolvent A D z).trace = z⁻¹ * D.radical.trace := by
  let N := A * D.radical
  let X := z⁻¹ • N
  have hN : IsNilpotent X := by
    obtain ⟨k, hk⟩ := D.radical_operator_nilpotent
    refine ⟨k, ?_⟩
    dsimp [X, N]
    rw [smul_pow, hk, smul_zero]
  have hXQ : X * D.radical = X := by
    dsimp [X,N]
    rw [Matrix.smul_mul, mul_assoc, D.radical_idempotent]
  have hpow (j : ℕ) (hj : j ≠ 0) : X^j * D.radical = X^j := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [pow_succ, mul_assoc, hXQ]
  change (D.radical * (z⁻¹ • ∑ j ∈ Finset.range (D.index+1), X^j) * D.radical).trace = _
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  change z⁻¹ * (∑ j ∈ Finset.range (D.index+1), (D.radical * X^j * D.radical).trace) = _
  congr 1
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one, D.radical_idempotent]
  · intro j hj hne
    rw [Matrix.trace_mul_comm, ← mul_assoc, D.radical_idempotent,
      Matrix.trace_mul_comm, hpow j hne]
    exact (Matrix.isNilpotent_trace_of_isNilpotent (hN.pow_of_pos hne)).eq_zero
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

theorem drazin_resolvent_trace (A : Matrix ι ι 𝕜) (D : DrazinWitness A)
    (z : 𝕜) (hz : z ≠ 0) (S : Matrix ι ι 𝕜)
    (hL : S * pencil A z = D.stable) (hR : pencil A z * S = D.stable) :
    (drazinResolventCertificate A D z hz S hL hR).inverse.trace =
      S.trace + z⁻¹ * D.radical.trace := by
  change (S + radicalResolvent A D z).trace = _
  rw [Matrix.trace_add, radical_resolvent_trace]

private lemma scalar_drazin_combine (a b c d z : 𝕜) :
    (a + z * b) - (c + z * d) = (a - c) + z * (b - d) := by ring

/-- Graded Drazin subtraction: only the regular traces survive after removing
the signed projector pole. -/
theorem graded_drazin_resolvent_correspondence
    (E : Matrix ι ι 𝕜) (O : Matrix κ κ 𝕜) (DE : DrazinWitness E) (DO : DrazinWitness O)
    (z : 𝕜) (hz : z ≠ 0) (SE : Matrix ι ι 𝕜) (SO : Matrix κ κ 𝕜)
    (hEL : SE * pencil E z = DE.stable) (hER : pencil E z * SE = DE.stable)
    (hOL : SO * pencil O z = DO.stable) (hOR : pencil O z * SO = DO.stable) :
    deriv (spectralBerezinian E O) z / spectralBerezinian E O z =
      supertrace SE SO + z⁻¹ * supertrace DE.radical DO.radical := by
  rw [spectral_log_derivative E O z
    (drazinResolventCertificate E DE z hz SE hEL hER)
    (drazinResolventCertificate O DO z hz SO hOL hOR)]
  unfold supertrace
  rw [drazin_resolvent_trace, drazin_resolvent_trace]
  exact scalar_drazin_combine _ _ _ _ _

end Matrix
end InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
