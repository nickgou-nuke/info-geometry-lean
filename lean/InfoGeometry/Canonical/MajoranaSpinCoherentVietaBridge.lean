/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majorana Spin-Coherent States, Vieta Constellation Reconstruction, and SU(2) Möbius Isometry

Epistemically compiles the geometric spin-$j$ Majorana stellar representation into native Mathlib v4.36.0:

1. **Qubit Bloch–Stereographic Equivalence & $SU(2)$ Double Cover**:
   - `blochVec α β = (2 Re(ᾱ β), 2 Im(ᾱ β), |α|² - |β|²)` lies on `S²`, is invariant under
     `U(1)` rephasing and the `-1` double-cover sign flip, and coincides identically with
     `stereoS2 (β / α)` for `α ≠ 0`.
   - `invStereo` is the strict two-sided inverse of `stereoS2` on `S² \ {(0, 0, -1)}`.
   - Antipodal spinors `(-z̄, 1)` and `(1, -1/z̄)` are strictly orthogonal to `(1, z)`.

2. **Spin-$j$ (`n = 2j`) Coherent States, Majorana Polynomial, and Vieta Reconstruction**:
   - Norm-squared sum `‖|z⟩‖² = (1 + |z|²)ⁿ` and Bargmann–Gram overlap
     `⟨w|z⟩ = (1 + w̄ z)ⁿ`, vanishing iff `1 + w̄ z = 0` (`z = -1/w̄`, zeros opposite stars).
   - Universal Majorana polynomial identity `P_{|α⟩^⊗n}(z) = (z - α)ⁿ` and exact spin-1 Vieta
     round-trip `P_{ket(r₁, r₂)}(z) = (z - r₁)(z - r₂)`.

3. **Bargmann–Husimi Chordal Overlap & Rigid $SU(2)$ Möbius Covariance**:
   - Exact chordal Bloch formula `|1 + w̄ z|² / ((1 + |w|²)(1 + |z|²)) = (1 + n(w)·n(z)) / 2`.
   - Rigid preservation of the chordal overlap under fractional-linear `SU(2)` Möbius maps
     `z ↦ (a z + b) / (-b̄ z + ā)` (`|a|² + |b|² = 1`).
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge

open scoped BigOperators Matrix

section QubitBlochStereographic

/-- Pauli expectation vector `(⟨X⟩, ⟨Y⟩, ⟨Z⟩)` for a qubit `α |↑⟩ + β |↓⟩`. -/
def blochVec (α β : ℂ) : ℝ × ℝ × ℝ :=
  (2 * (star α * β).re, 2 * (star α * β).im, Complex.normSq α - Complex.normSq β)

/-- Stereographic projection `ℂ → S² ⊂ ℝ³` from the South Pole `z = ∞ ↦ (0, 0, -1)`. -/
noncomputable def stereoS2 (z : ℂ) : ℝ × ℝ × ℝ :=
  (2 * z.re / (1 + Complex.normSq z),
   2 * z.im / (1 + Complex.normSq z),
   (1 - Complex.normSq z) / (1 + Complex.normSq z))

/-- Inverse stereographic projection `S² \ {(0, 0, -1)} → ℂ`. -/
noncomputable def invStereo (x y z : ℝ) : ℂ :=
  ⟨x / (1 + z), y / (1 + z)⟩

lemma one_add_normSq_pos (z : ℂ) : 0 < 1 + Complex.normSq z := by
  linarith [Complex.normSq_nonneg z]

private lemma normSq_star_mul (α β : ℂ) :
    (star α * β).re ^ 2 + (star α * β).im ^ 2 = Complex.normSq α * Complex.normSq β := by
  have h1 : (star α * β).re ^ 2 + (star α * β).im ^ 2 = Complex.normSq (star α * β) := by
    rw [Complex.normSq_apply]; ring
  rw [h1, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]

/-- Normalized qubits map onto the unit Bloch sphere `S²`. -/
theorem blochVec_unit {α β : ℂ} (hnorm : Complex.normSq α + Complex.normSq β = 1) :
    (blochVec α β).1 ^ 2 + (blochVec α β).2.1 ^ 2 + (blochVec α β).2.2 ^ 2 = 1 := by
  unfold blochVec
  dsimp only
  have hcross := normSq_star_mul α β
  calc (2 * (star α * β).re) ^ 2 + (2 * (star α * β).im) ^ 2 +
        (Complex.normSq α - Complex.normSq β) ^ 2
      = 4 * ((star α * β).re ^ 2 + (star α * β).im ^ 2) +
        (Complex.normSq α - Complex.normSq β) ^ 2 := by ring
    _ = 4 * (Complex.normSq α * Complex.normSq β) +
        (Complex.normSq α - Complex.normSq β) ^ 2 := by rw [hcross]
    _ = (Complex.normSq α + Complex.normSq β) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hnorm]
    _ = 1 := one_pow 2

/-- For `α ≠ 0`, the Pauli Bloch vector equals `stereoS2 (β / α)` identically. -/
theorem blochVec_eq_stereoS2_ratio {α β : ℂ}
    (hnorm : Complex.normSq α + Complex.normSq β = 1) (hα : α ≠ 0) :
    blochVec α β = stereoS2 (β / α) := by
  have hα_pos : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα
  have hα_ne : Complex.normSq α ≠ 0 := hα_pos.ne'
  have hden_ne : 1 + Complex.normSq (β / α) ≠ 0 := (one_add_normSq_pos _).ne'
  have hratio : Complex.normSq α * (1 + Complex.normSq (β / α)) = 1 := by
    rw [Complex.normSq_div]
    field_simp [hα_ne]
    exact hnorm
  have h_num_re : (β / α).re = (star α * β).re / Complex.normSq α := by
    rw [Complex.div_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h_num_im : (β / α).im = (star α * β).im / Complex.normSq α := by
    rw [Complex.div_im, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have h_inv_den : (1 + Complex.normSq (β / α))⁻¹ = Complex.normSq α := by
    have hmul : (1 + Complex.normSq (β / α)) * Complex.normSq α = 1 := by
      rw [mul_comm]; exact hratio
    exact inv_eq_of_mul_eq_one_right hmul
  unfold blochVec stereoS2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    rw [div_eq_mul_inv, h_inv_den, h_num_re]
    field_simp [hα_ne]
  · dsimp only
    rw [div_eq_mul_inv, h_inv_den, h_num_im]
    field_simp [hα_ne]
  · dsimp only
    have hns_div : Complex.normSq (β / α) = Complex.normSq β / Complex.normSq α :=
      Complex.normSq_div β α
    rw [div_eq_mul_inv, h_inv_den, hns_div]
    field_simp [hα_ne]

/-- Global `U(1)` phase invariance of the Bloch vector. -/
theorem blochVec_phase_invariant {u α β : ℂ} (hu : Complex.normSq u = 1) :
    blochVec (u * α) (u * β) = blochVec α β := by
  have hstar_u : star u * u = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hu]
    norm_num
  have hcross : star (u * α) * (u * β) = star α * β := by
    calc star (u * α) * (u * β)
        = (star α * star u) * (u * β) := by rw [star_mul]
      _ = star α * (star u * u) * β := by ring
      _ = star α * 1 * β := by rw [hstar_u]
      _ = star α * β := by ring
  unfold blochVec
  rw [hcross, Complex.normSq_mul, Complex.normSq_mul, hu, one_mul, one_mul]

/-- $SU(2)$ double-cover sign invariance: `|-ψ⟩` maps to the exact same Bloch point as `|ψ⟩`. -/
theorem blochVec_neg_invariant (α β : ℂ) :
    blochVec (-α) (-β) = blochVec α β := by
  have h := blochVec_phase_invariant (u := (-1 : ℂ)) (α := α) (β := β) (by simp)
  simpa using h

/-- Projective `ℂℙ¹` Bloch invariance modulo `ℂˣ` scaling: rescaling a qubit `(α, β) ↦ (c α, c β)`
by any nonzero complex scalar `c ≠ 0` leaves the norm-normalized Bloch vector unchanged. -/
theorem blochVec_unit_scale_invariant {c α β : ℂ} (hc : c ≠ 0) :
    let s := (Complex.normSq α + Complex.normSq β)⁻¹
    let s' := (Complex.normSq (c * α) + Complex.normSq (c * β))⁻¹
    s' • blochVec (c * α) (c * β) = s • blochVec α β := by
  dsimp only
  have hc_ns : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hstar_mul : star c * c = (Complex.normSq c : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hcross : star (c * α) * (c * β) = (Complex.normSq c : ℂ) * (star α * β) := by
    calc star (c * α) * (c * β)
        = (star α * star c) * (c * β) := by rw [star_mul]
      _ = (star c * c) * (star α * β) := by ring
      _ = (Complex.normSq c : ℂ) * (star α * β) := by rw [hstar_mul]
  have hbloch : blochVec (c * α) (c * β) = Complex.normSq c • blochVec α β := by
    unfold blochVec
    rw [hcross, Complex.normSq_mul, Complex.normSq_mul]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hs' : (Complex.normSq (c * α) + Complex.normSq (c * β))⁻¹ =
      (Complex.normSq c)⁻¹ * (Complex.normSq α + Complex.normSq β)⁻¹ := by
    rw [Complex.normSq_mul, Complex.normSq_mul, ← mul_add, mul_inv]
  rw [hs', hbloch, smul_smul]
  congr 1
  field_simp [hc_ns]

/-- `invStereo (stereoS2 z) = z` everywhere on `ℂ`. -/
theorem invStereo_stereoS2 (z : ℂ) :
    let p := stereoS2 z
    invStereo p.1 p.2.1 p.2.2 = z := by
  dsimp only [stereoS2, invStereo]
  have hden : 1 + Complex.normSq z ≠ 0 := (one_add_normSq_pos z).ne'
  have h1z : 1 + (1 - Complex.normSq z) / (1 + Complex.normSq z) = 2 / (1 + Complex.normSq z) := by
    field_simp [hden]
    ring
  rw [h1z]
  apply Complex.ext
  · dsimp only
    field_simp [hden]
  · dsimp only
    field_simp [hden]

/-- `stereoS2 (invStereo x y z) = (x, y, z)` for every unit vector with `z ≠ -1`. -/
theorem stereoS2_invStereo {x y z : ℝ} (hsph : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hz : 1 + z ≠ 0) :
    stereoS2 (invStereo x y z) = (x, y, z) := by
  have hxy : x ^ 2 + y ^ 2 = 1 - z ^ 2 := by linarith [hsph]
  have hns : Complex.normSq (invStereo x y z) = (1 - z) / (1 + z) := by
    unfold invStereo
    rw [Complex.normSq_apply]
    dsimp only
    calc (x / (1 + z)) * (x / (1 + z)) + (y / (1 + z)) * (y / (1 + z))
        = (x ^ 2 + y ^ 2) / (1 + z) ^ 2 := by field_simp [hz]
      _ = (1 - z ^ 2) / (1 + z) ^ 2 := by rw [hxy]
      _ = ((1 - z) * (1 + z)) / ((1 + z) * (1 + z)) := by ring
      _ = (1 - z) / (1 + z) := by field_simp [hz]
  have hden : 1 + Complex.normSq (invStereo x y z) = 2 / (1 + z) := by
    rw [hns]
    field_simp [hz]
    ring
  have hnum : 1 - Complex.normSq (invStereo x y z) = 2 * z / (1 + z) := by
    rw [hns]
    field_simp [hz]
    ring
  unfold stereoS2
  rw [hden, hnum]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [invStereo]; field_simp [hz]
  · dsimp only [invStereo]; field_simp [hz]
  · field_simp [hz]

/-- Antipodal Bloch vectors correspond to orthogonal spinors in `ℂ²`. -/
theorem antipodal_spinor_orthogonal (z : ℂ) :
    star (1 : ℂ) * (-star z) + star z * (1 : ℂ) = 0 := by
  simp

/-- Rational stereographic antipode `z ↦ -1 / star z` is orthogonal to `(1, z)` for `z ≠ 0`. -/
theorem antipodal_ratio_orthogonal {z : ℂ} (hz : z ≠ 0) :
    star (1 : ℂ) * (1 : ℂ) + star z * (-(star z)⁻¹) = 0 := by
  have hstar : star z ≠ 0 := star_ne_zero.mpr hz
  rw [Complex.star_def] at hstar ⊢
  simp only [mul_one, mul_neg, map_one]
  rw [mul_inv_cancel₀ hstar]
  ring

end QubitBlochStereographic

section SpinCoherentAndMajoranaVieta

/-- Unnormalized Dicke amplitudes of the spin-`j` (`n = 2j`) coherent state at `z ∈ ℂ`. -/
noncomputable def spinCoherentUnnorm (n : ℕ) (z : ℂ) (k : Fin (n + 1)) : ℂ :=
  (Real.sqrt (Nat.choose n k.val) : ℂ) * z ^ k.val

private lemma sqrt_choose_sq_complex (n k : ℕ) :
    ((Real.sqrt (Nat.choose n k) : ℂ) * (Real.sqrt (Nat.choose n k) : ℂ)) = (Nat.choose n k : ℂ) := by
  have hnonneg : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
  have hsq : Real.sqrt (Nat.choose n k) * Real.sqrt (Nat.choose n k) = (Nat.choose n k : ℝ) :=
    Real.mul_self_sqrt hnonneg
  exact_mod_cast hsq

/-- Exact squared norm `‖|z⟩‖² = (1 + |z|²)ⁿ` of the unnormalized spin-`j` coherent ket. -/
theorem spinCoherentUnnorm_normSq_sum (n : ℕ) (z : ℂ) :
    ∑ k : Fin (n + 1), Complex.normSq (spinCoherentUnnorm n z k) =
      (1 + Complex.normSq z) ^ n := by
  change ∑ k : Fin (n + 1), Complex.normSq ((Real.sqrt (Nat.choose n k.val) : ℂ) * z ^ k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => Complex.normSq ((Real.sqrt (Nat.choose n k) : ℂ) * z ^ k))]
  calc ∑ k ∈ Finset.range (n + 1),
        Complex.normSq ((Real.sqrt (Nat.choose n k) : ℂ) * z ^ k)
      = ∑ k ∈ Finset.range (n + 1),
          (Complex.normSq z) ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpow : ∀ m : ℕ, Complex.normSq (z ^ m) = (Complex.normSq z) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [pow_succ, Complex.normSq_mul, ih, pow_succ]
        rw [Complex.normSq_mul, Complex.normSq_ofReal, hpow k]
        have hsq : Real.sqrt (Nat.choose n k) * Real.sqrt (Nat.choose n k) = (Nat.choose n k : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        rw [hsq]
        ring
    _ = (Complex.normSq z + 1) ^ n := (add_pow (Complex.normSq z) 1 n).symm
    _ = (1 + Complex.normSq z) ^ n := by rw [add_comm]

/-- Bargmann–Gram inner product `⟨w|z⟩ = (1 + w̄ z)ⁿ` between spin-`j` coherent states. -/
theorem spinCoherentUnnorm_inner (n : ℕ) (w z : ℂ) :
    ∑ k : Fin (n + 1), star (spinCoherentUnnorm n w k) * spinCoherentUnnorm n z k =
      (1 + star w * z) ^ n := by
  change ∑ k : Fin (n + 1),
      star ((Real.sqrt (Nat.choose n k.val) : ℂ) * w ^ k.val) *
        ((Real.sqrt (Nat.choose n k.val) : ℂ) * z ^ k.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k =>
      star ((Real.sqrt (Nat.choose n k) : ℂ) * w ^ k) *
        ((Real.sqrt (Nat.choose n k) : ℂ) * z ^ k))]
  calc ∑ k ∈ Finset.range (n + 1),
        star ((Real.sqrt (Nat.choose n k) : ℂ) * w ^ k) *
          ((Real.sqrt (Nat.choose n k) : ℂ) * z ^ k)
      = ∑ k ∈ Finset.range (n + 1),
          (star w * z) ^ k * 1 ^ (n - k) * (Nat.choose n k : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hconj : star (Real.sqrt (Nat.choose n k) : ℂ) = (Real.sqrt (Nat.choose n k) : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [star_mul, hconj, star_pow]
        calc (star w ^ k * (Real.sqrt (Nat.choose n k) : ℂ)) *
              ((Real.sqrt (Nat.choose n k) : ℂ) * z ^ k)
            = ((Real.sqrt (Nat.choose n k) : ℂ) * (Real.sqrt (Nat.choose n k) : ℂ)) *
                (star w ^ k * z ^ k) := by ring
          _ = (Nat.choose n k : ℂ) * (star w * z) ^ k := by
                rw [sqrt_choose_sq_complex, mul_pow]
          _ = (star w * z) ^ k * 1 ^ (n - k) * (Nat.choose n k : ℂ) := by ring
    _ = (star w * z + 1) ^ n := (add_pow (star w * z) 1 n).symm
    _ = (1 + star w * z) ^ n := by rw [add_comm]

/-- For `n ≥ 1`, the spin-coherent overlap vanishes iff `z` is antipodal to `w` (`1 + w̄ z = 0`). -/
theorem spinCoherentUnnorm_inner_eq_zero_iff {n : ℕ} (hn : 0 < n) (w z : ℂ) :
    (∑ k : Fin (n + 1), star (spinCoherentUnnorm n w k) * spinCoherentUnnorm n z k = 0) ↔
      1 + star w * z = 0 := by
  rw [spinCoherentUnnorm_inner]
  exact pow_eq_zero_iff hn.ne'

/-- Majorana polynomial `P_ψ(z) = ∑_{k=0}^n (-1)^k √(C(n,k)) ψ_k z^{n-k}` for `n = 2j`. -/
noncomputable def majoranaPoly (n : ℕ) (ψ : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ k : Fin (n + 1),
    (-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * ψ k * z ^ (n - k.val)

/-- Homogeneous `ℂˣ` scaling of the Majorana polynomial: rescaling the state vector `ψ ↦ c • ψ`
rescales `P_ψ(z) ↦ c P_ψ(z)`, so the Majorana constellation (zero locus on `ℂℙ¹`) is strictly
invariant under `ℂˣ` scaling. -/
theorem majoranaPoly_scale_homog (n : ℕ) (c : ℂ) (ψ : Fin (n + 1) → ℂ) (z : ℂ) :
    majoranaPoly n (fun k => c * ψ k) z = c * majoranaPoly n ψ z := by
  unfold majoranaPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- A spin-`j` coherent state at `α` has all `n = 2j` Majorana stars coalesced at `α`:
`P_{|α⟩}(z) = (z - α)ⁿ`. -/
theorem majoranaPoly_spinCoherent_eq_pow (n : ℕ) (α z : ℂ) :
    majoranaPoly n (spinCoherentUnnorm n α) z = (z - α) ^ n := by
  unfold majoranaPoly spinCoherentUnnorm
  rw [Fin.sum_univ_eq_sum_range (fun k =>
      (-1 : ℂ) ^ k * (Real.sqrt (Nat.choose n k) : ℂ) *
        ((Real.sqrt (Nat.choose n k) : ℂ) * α ^ k) * z ^ (n - k))]
  calc ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (Real.sqrt (Nat.choose n k) : ℂ) *
          ((Real.sqrt (Nat.choose n k) : ℂ) * α ^ k) * z ^ (n - k)
      = ∑ k ∈ Finset.range (n + 1),
          (-α) ^ k * z ^ (n - k) * (Nat.choose n k : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        calc (-1 : ℂ) ^ k * (Real.sqrt (Nat.choose n k) : ℂ) *
              ((Real.sqrt (Nat.choose n k) : ℂ) * α ^ k) * z ^ (n - k)
            = ((-1 : ℂ) ^ k * α ^ k) *
                ((Real.sqrt (Nat.choose n k) : ℂ) * (Real.sqrt (Nat.choose n k) : ℂ)) *
                z ^ (n - k) := by ring
          _ = (-α) ^ k * (Nat.choose n k : ℂ) * z ^ (n - k) := by
                rw [sqrt_choose_sq_complex, ← mul_pow, neg_one_mul]
          _ = (-α) ^ k * z ^ (n - k) * (Nat.choose n k : ℂ) := by ring
    _ = (-α + z) ^ n := (add_pow (-α) z n).symm
    _ = (z - α) ^ n := by rw [add_comm, sub_eq_add_neg]

/-- Spin-1 (`n = 2`) Vieta reconstruction from two roots `(r₁, r₂)` to Dicke vector
`(1, (r₁ + r₂) / √2, r₁ r₂)`. -/
noncomputable def spin1VietaKet (r₁ r₂ : ℂ) : Fin 3 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (r₁ + r₂) / (Real.sqrt 2 : ℂ)
  | ⟨2, _⟩ => r₁ * r₂

/-- Exact spin-1 Vieta round-trip: `majoranaPoly 2 (spin1VietaKet r₁ r₂) z = (z - r₁)(z - r₂)`. -/
theorem majoranaPoly_spin1_vieta (r₁ r₂ z : ℂ) :
    majoranaPoly 2 (spin1VietaKet r₁ r₂) z = (z - r₁) * (z - r₂) := by
  unfold majoranaPoly
  rw [Fin.sum_univ_three]
  have hsq2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [spin1VietaKet, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [Nat.choose]
  field_simp [hsq2]
  ring

end SpinCoherentAndMajoranaVieta

section BargmannHusimiAndMobiusCovariance

private lemma normSq_one_add_star_mul (w z : ℂ) :
    Complex.normSq (1 + star w * z) =
      1 + 2 * (w.re * z.re + w.im * z.im) + Complex.normSq w * Complex.normSq z := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.one_im, Complex.mul_im]
  have hnw : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hnz : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
  rw [hnw, hnz]
  ring

/-- Normalized Bargmann–Husimi overlap factor equals the chordal Bloch inner product `(1 + n(w)·n(z)) / 2`. -/
theorem spinCoherent_chordal_overlap_eq_bloch (w z : ℂ) :
    let nw := stereoS2 w
    let nz := stereoS2 z
    Complex.normSq (1 + star w * z) / ((1 + Complex.normSq w) * (1 + Complex.normSq z)) =
      (1 + (nw.1 * nz.1 + nw.2.1 * nz.2.1 + nw.2.2 * nz.2.2)) / 2 := by
  have hw : 1 + Complex.normSq w ≠ 0 := (one_add_normSq_pos w).ne'
  have hz : 1 + Complex.normSq z ≠ 0 := (one_add_normSq_pos z).ne'
  unfold stereoS2
  dsimp only
  rw [normSq_one_add_star_mul]
  field_simp [hw, hz]
  ring

/-- `SU(2)` Möbius fractional-linear action `z ↦ (a z + b) / (-b̄ z + ā)` on `ℂP¹`. -/
noncomputable def mobiusSU2 (a b z : ℂ) : ℂ :=
  (a * z + b) / (-star b * z + star a)

private lemma mobius_denom_identity (a b z : ℂ) :
    Complex.normSq (-star b * z + star a) + Complex.normSq (a * z + b) =
      (Complex.normSq a + Complex.normSq b) * (1 + Complex.normSq z) := by
  have ha : Complex.normSq a = a.re ^ 2 + a.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hb : Complex.normSq b = b.re ^ 2 + b.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hz : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by rw [Complex.normSq_apply]; ring
  rw [Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.neg_im, Complex.mul_im]
  rw [ha, hb, hz]
  ring

private lemma mobius_cross_identity (a b w z : ℂ) :
    star (-star b * w + star a) * (-star b * z + star a) +
      star (a * w + b) * (a * z + b) =
      ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) * (1 + star w * z) := by
  have h1 : Complex.normSq a = a.re ^ 2 + a.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have h2 : Complex.normSq b = b.re ^ 2 + b.im ^ 2 := by rw [Complex.normSq_apply]; ring
  apply Complex.ext <;>
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [h1, h2]
    ring

/-- Rigid `SU(2)` covariance: `mobiusSU2 a b` preserves the normalized chordal overlap on `S²`. -/
theorem mobiusSU2_preserves_chordal_overlap {a b w z : ℂ}
    (hdet : Complex.normSq a + Complex.normSq b = 1)
    (hw : -star b * w + star a ≠ 0)
    (hz : -star b * z + star a ≠ 0) :
    let w' := mobiusSU2 a b w
    let z' := mobiusSU2 a b z
    Complex.normSq (1 + star w' * z') / ((1 + Complex.normSq w') * (1 + Complex.normSq z')) =
      Complex.normSq (1 + star w * z) / ((1 + Complex.normSq w) * (1 + Complex.normSq z)) := by
  dsimp only [mobiusSU2]
  set dw := -star b * w + star a
  set dz := -star b * z + star a
  have hdw_pos : Complex.normSq dw ≠ 0 := (Complex.normSq_pos.mpr hw).ne'
  have hdz_pos : Complex.normSq dz ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have hstardw : star dw ≠ 0 := star_ne_zero.mpr hw
  have hw_den : 1 + Complex.normSq ((a * w + b) / dw) =
      (1 + Complex.normSq w) / Complex.normSq dw := by
    rw [Complex.normSq_div]
    field_simp [hdw_pos]
    have hm := mobius_denom_identity a b w
    rw [hdet, one_mul] at hm
    exact hm
  have hz_den : 1 + Complex.normSq ((a * z + b) / dz) =
      (1 + Complex.normSq z) / Complex.normSq dz := by
    rw [Complex.normSq_div]
    field_simp [hdz_pos]
    have hm := mobius_denom_identity a b z
    rw [hdet, one_mul] at hm
    exact hm
  have h_num_frac :
      1 + star ((a * w + b) / dw) * ((a * z + b) / dz) =
        (1 + star w * z) / (star dw * dz) := by
    rw [Complex.star_def, map_div₀, ← Complex.star_def]
    field_simp [hstardw, hz]
    have hc := mobius_cross_identity a b w z
    rw [hdet, Complex.ofReal_one, one_mul] at hc
    dsimp only [dw, dz]
    simpa [mul_comm] using hc
  have h_star_dz : Complex.normSq (star dw * dz) = Complex.normSq dw * Complex.normSq dz := by
    rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
  rw [h_num_frac, hw_den, hz_den, Complex.normSq_div, h_star_dz]
  have hw1 : 1 + Complex.normSq w ≠ 0 := (one_add_normSq_pos w).ne'
  have hz1 : 1 + Complex.normSq z ≠ 0 := (one_add_normSq_pos z).ne'
  field_simp [hdw_pos, hdz_pos, hw1, hz1]

end BargmannHusimiAndMobiusCovariance

section GeneralDegreeNVieta

/-- Elementary symmetric polynomial `e_k(r₀, ..., r_{n-1})` of degree `k` in `n` complex roots. -/
def elemSym (n k : ℕ) (r : Fin n → ℂ) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, r i

@[simp] theorem elemSym_zero (n : ℕ) (r : Fin n → ℂ) : elemSym n 0 r = 1 := by
  simp [elemSym]

theorem elemSym_gt {n k : ℕ} (hk : n < k) (r : Fin n → ℂ) : elemSym n k r = 0 := by
  unfold elemSym
  have hemp : (Finset.univ : Finset (Fin n)).powersetCard k = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simpa using hk
  rw [hemp, Finset.sum_empty]

/-- **Root Permutation Symmetry of `elemSym`:**
Every elementary symmetric polynomial is invariant under `σ : Equiv.Perm (Fin n)`. -/
theorem elemSym_perm (n k : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n → ℂ) :
    elemSym n k (r ∘ σ) = elemSym n k r := by
  unfold elemSym
  refine Finset.sum_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective σ.toEmbedding h
  · intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨t.map σ.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
        simpa using ha
      · intro hx
        exact ⟨σ.symm x, ⟨x, hx, rfl⟩, by simp⟩
  · intro s _
    rw [Finset.prod_map]
    rfl

theorem elemSym_neg (n k : ℕ) (r : Fin n → ℂ) :
    elemSym n k (-r) = (-1 : ℂ) ^ k * elemSym n k r := by
  unfold elemSym
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  simp only [Pi.neg_apply, Finset.prod_neg, hs.2]

theorem elemSym_scale (n k : ℕ) (c : ℂ) (r : Fin n → ℂ) :
    elemSym n k (fun i => c * r i) = c ^ k * elemSym n k r := by
  unfold elemSym
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  rw [Finset.prod_mul_distrib, Finset.prod_const, hs.2]

theorem elemSym_const (n k : ℕ) (α : ℂ) :
    elemSym n k (fun _ => α) = (Nat.choose n k : ℂ) * α ^ k := by
  unfold elemSym
  simp only [Finset.prod_const]
  have hsum : ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, α ^ s.card =
      ∑ _s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, α ^ k := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_powersetCard.mp hs).2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private lemma prod_sub_eq_sum_powerset {n : ℕ} (s : Finset (Fin n)) (r : Fin n → ℂ) (z : ℂ) :
    ∏ i ∈ s, (z - r i) =
      ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * (∏ i ∈ t, r i) * z ^ (s.card - t.card) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht himg
      rw [Finset.mem_powerset] at ht
      rw [Finset.mem_image] at himg
      rcases himg with ⟨u, _, rfl⟩
      exact ha (ht (Finset.mem_insert_self a u))
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have h1 : z * ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * (∏ i ∈ t, r i) * z ^ (s.card - t.card) =
          ∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * (∏ i ∈ t, r i) *
            z ^ ((insert a s).card - t.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hle : t.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp ht)
        have hcard : (insert a s).card - t.card = (s.card - t.card) + 1 := by
          rw [Finset.card_insert_of_notMem ha]; omega
        rw [hcard, pow_succ]
        ring
      have h2 : (-r a) * ∑ t ∈ s.powerset,
            (-1 : ℂ) ^ t.card * (∏ i ∈ t, r i) * z ^ (s.card - t.card) =
          ∑ t ∈ s.powerset, (-1 : ℂ) ^ (insert a t).card * (∏ i ∈ insert a t, r i) *
            z ^ ((insert a s).card - (insert a t).card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun hmem => ha (Finset.mem_powerset.mp ht hmem)
        rw [Finset.card_insert_of_notMem hat, Finset.prod_insert hat,
          Finset.card_insert_of_notMem ha, Nat.succ_sub_succ_eq_sub, pow_succ]
        ring
      calc (z - r a) * ∑ t ∈ s.powerset,
              (-1 : ℂ) ^ t.card * (∏ i ∈ t, r i) * z ^ (s.card - t.card)
          = z * (∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * (∏ i ∈ t, r i) * z ^ (s.card - t.card)) +
            (-r a) * (∑ t ∈ s.powerset, (-1 : ℂ) ^ t.card * (∏ i ∈ t, r i) * z ^ (s.card - t.card)) := by
              ring
        _ = _ := by rw [h1, h2]
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : a ∉ u₁ := fun hmem => ha (Finset.mem_powerset.mp hu₁ hmem)
      have h2 : a ∉ u₂ := fun hmem => ha (Finset.mem_powerset.mp hu₂ hmem)
      ext x
      by_cases hx : x = a
      · subst hx; simp [h1, h2]
      · have hmem := Finset.ext_iff.mp heq x
        simpa [Finset.mem_insert, hx] using hmem

/-- **General Degree-`n` Vieta Factorization Identity:**
`∏_{i=0}^{n-1} (z - r_i) = ∑_{k=0}^n (-1)^k e_k(r) z^{n-k}`. -/
theorem prod_sub_eq_sum_elemSym (n : ℕ) (r : Fin n → ℂ) (z : ℂ) :
    (∏ i : Fin n, (z - r i)) =
      ∑ k : Fin (n + 1), (-1 : ℂ) ^ k.val * elemSym n k.val r * z ^ (n - k.val) := by
  rw [prod_sub_eq_sum_powerset Finset.univ r z]
  have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin n)).powerset, t.card ∈ Finset.range (n + 1) := by
    intro t _
    rw [Finset.mem_range]
    have hle : t.card ≤ Fintype.card (Fin n) := Finset.card_le_univ t
    rw [Fintype.card_fin] at hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ k * elemSym n k r * z ^ (n - k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun t => t.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext t
    simp [Finset.mem_powersetCard]
  rw [hfilt]
  unfold elemSym
  have hcongr : ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (-1 : ℂ) ^ t.card * (∏ i ∈ t, r i) *
          z ^ ((Finset.univ : Finset (Fin n)).card - t.card) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ((-1 : ℂ) ^ k * z ^ (n - k)) * (∏ i ∈ t, r i) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_powersetCard] at ht
    rw [ht.2, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hcongr, ← Finset.mul_sum]
  ring

/-- General degree-`n` (`n = 2j`) Vieta Dicke-ket reconstruction from `n` Majorana roots. -/
noncomputable def vietaKet (n : ℕ) (r : Fin n → ℂ) (k : Fin (n + 1)) : ℂ :=
  elemSym n k.val r / (Real.sqrt (Nat.choose n k.val) : ℂ)

/-- **Permutation Symmetry of `vietaKet`:** reordering Majorana stars leaves the ket invariant. -/
theorem vietaKet_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n → ℂ) :
    vietaKet n (r ∘ σ) = vietaKet n r := by
  ext k
  unfold vietaKet
  rw [elemSym_perm]

/-- **General Degree-`n` Majorana–Vieta Reconstruction Theorem:**
For arbitrary `n : ℕ` and roots `r : Fin n → ℂ`, `majoranaPoly n (vietaKet n r) z = ∏ i, (z - r i)`. -/
theorem majoranaPoly_vietaKet (n : ℕ) (r : Fin n → ℂ) (z : ℂ) :
    majoranaPoly n (vietaKet n r) z = ∏ i : Fin n, (z - r i) := by
  rw [prod_sub_eq_sum_elemSym]
  unfold majoranaPoly vietaKet
  refine Finset.sum_congr rfl fun k _ => ?_
  have hpos : 0 < Nat.choose n k.val := Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have hsqrt : (Real.sqrt (Nat.choose n k.val) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  field_simp [hsqrt]

theorem majoranaPoly_vietaKet_root (n : ℕ) (r : Fin n → ℂ) (i : Fin n) :
    majoranaPoly n (vietaKet n r) (r i) = 0 := by
  rw [majoranaPoly_vietaKet]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (r i))

/-- Exact zero-locus characterization of the Vieta Majorana constellation:
`P_{vietaKet r}(z) = 0` if and only if `z` coincides with one of the `n` Majorana stars `r i`. -/
theorem majoranaPoly_vietaKet_eq_zero_iff_root (n : ℕ) (r : Fin n → ℂ) (z : ℂ) :
    majoranaPoly n (vietaKet n r) z = 0 ↔ ∃ i : Fin n, z = r i := by
  rw [majoranaPoly_vietaKet, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- Coalescing all `n` Vieta roots at `α` recovers `spinCoherentUnnorm n α` identically. -/
theorem vietaKet_const (n : ℕ) (α : ℂ) :
    vietaKet n (fun _ => α) = spinCoherentUnnorm n α := by
  ext k
  unfold vietaKet spinCoherentUnnorm
  rw [elemSym_const]
  have hpos : 0 < Nat.choose n k.val := Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have hsqrt : (Real.sqrt (Nat.choose n k.val) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)).ne'
  field_simp [hsqrt]
  rw [sq, sqrt_choose_sq_complex]
  ring

/-- **Real-Ket Root-Conjugation Symmetry:**
If all Dicke coefficients `ψ k` are real, then `P_ψ(z̄) = conj(P_ψ(z))` (stars pair under `z ↔ z̄`). -/
theorem majoranaPoly_real_ket_conj (n : ℕ) (ψ : Fin (n + 1) → ℂ)
    (hreal : ∀ k : Fin (n + 1), (ψ k).im = 0) (z : ℂ) :
    majoranaPoly n ψ (star z) = star (majoranaPoly n ψ z) := by
  unfold majoranaPoly
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hψstar : star (ψ k) = ψ k := Complex.ext rfl (by simp [hreal k])
  have hsqstar : star (Real.sqrt (Nat.choose n k.val) : ℂ) =
      (Real.sqrt (Nat.choose n k.val) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hm1 : star (-1 : ℂ) = (-1 : ℂ) := by norm_num
  simp only [star_mul, star_pow, hm1, hsqstar, hψstar]
  ring

end GeneralDegreeNVieta

section BerryPhaseDiabolicalEncirclement

/-- 2-band real-symmetric chiral doublet Hamiltonian around a planar diabolical degeneracy:
`H(θ) = Ē I₂ + r [[cos θ, sin θ], [sin θ, -cos θ]]`. -/
noncomputable def chiralDoubletHam2 (Ebar r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Ebar + r * Real.cos θ, r * Real.sin θ;
     r * Real.sin θ,        Ebar - r * Real.cos θ]

/-- Lower (yrast) real eigenstate `|ψ₋(θ)⟩ = (sin(θ/2), -cos(θ/2))ᵀ`. -/
noncomputable def chiralYrastKet2 (θ : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (θ / 2), -Real.cos (θ / 2)]

/-- Upper (chiral partner) real eigenstate `|ψ₊(θ)⟩ = (cos(θ/2), sin(θ/2))ᵀ`. -/
noncomputable def chiralPartnerKet2 (θ : ℝ) : Fin 2 → ℝ :=
  ![Real.cos (θ / 2), Real.sin (θ / 2)]

theorem chiralDoubletHam2_transpose (Ebar r θ : ℝ) :
    (chiralDoubletHam2 Ebar r θ)ᵀ = chiralDoubletHam2 Ebar r θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chiralDoubletHam2]

theorem chiralDoubletHam2_det (Ebar r θ : ℝ) :
    Matrix.det (chiralDoubletHam2 Ebar r θ) = Ebar ^ 2 - r ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [chiralDoubletHam2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have htrig := Real.sin_sq_add_cos_sq θ
  nlinarith

theorem chiralYrastKet2_norm (θ : ℝ) :
    dotProduct (chiralYrastKet2 θ) (chiralYrastKet2 θ) = 1 := by
  simp only [chiralYrastKet2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have htrig := Real.sin_sq_add_cos_sq (θ / 2)
  nlinarith

theorem chiralPartnerKet2_norm (θ : ℝ) :
    dotProduct (chiralPartnerKet2 θ) (chiralPartnerKet2 θ) = 1 := by
  simp only [chiralPartnerKet2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have htrig := Real.sin_sq_add_cos_sq (θ / 2)
  nlinarith

theorem chiralYrastKet2_orthog_partner (θ : ℝ) :
    dotProduct (chiralYrastKet2 θ) (chiralPartnerKet2 θ) = 0 := by
  simp only [chiralYrastKet2, chiralPartnerKet2, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Exact Eigenvalue Equation for `|ψ₋(θ)⟩`:**
`H_{2-band}(θ) |ψ₋(θ)⟩ = (Ē - r) |ψ₋(θ)⟩`. -/
theorem chiralDoubletHam2_mulVec_yrast (Ebar r θ : ℝ) :
    (chiralDoubletHam2 Ebar r θ).mulVec (chiralYrastKet2 θ) =
      (Ebar - r) • chiralYrastKet2 θ := by
  have hθ : θ = θ / 2 + θ / 2 := by ring
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [hθ, Real.sin_add]
    ring
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [hθ, Real.cos_add]
    ring
  have htrig := Real.sin_sq_add_cos_sq (θ / 2)
  have h1 : r * Real.sin (θ / 2) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) =
      r * Real.sin (θ / 2) := by rw [htrig, mul_one]
  have h2 : r * Real.cos (θ / 2) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) =
      r * Real.cos (θ / 2) := by rw [htrig, mul_one]
  ext i
  fin_cases i <;>
  · simp [chiralDoubletHam2, chiralYrastKet2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hsin, hcos]
    linarith [h1, h2]

/-- **Exact Eigenvalue Equation for `|ψ₊(θ)⟩`:**
`H_{2-band}(θ) |ψ₊(θ)⟩ = (Ē + r) |ψ₊(θ)⟩`. -/
theorem chiralDoubletHam2_mulVec_partner (Ebar r θ : ℝ) :
    (chiralDoubletHam2 Ebar r θ).mulVec (chiralPartnerKet2 θ) =
      (Ebar + r) • chiralPartnerKet2 θ := by
  have hθ : θ = θ / 2 + θ / 2 := by ring
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [hθ, Real.sin_add]
    ring
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [hθ, Real.cos_add]
    ring
  have htrig := Real.sin_sq_add_cos_sq (θ / 2)
  have h1 : r * Real.sin (θ / 2) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) =
      r * Real.sin (θ / 2) := by rw [htrig, mul_one]
  have h2 : r * Real.cos (θ / 2) * (Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2) =
      r * Real.cos (θ / 2) := by rw [htrig, mul_one]
  ext i
  fin_cases i <;>
  · simp [chiralDoubletHam2, chiralPartnerKet2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hsin, hcos]
    linarith [h1, h2]

/-- **ℤ₂ Sign Flip Around Closed Encirclement (`θ ↦ θ + 2π`):**
`|ψ₋(θ + 2π)⟩ = -|ψ₋(θ)⟩` and specifically `|ψ₋(2π)⟩ = -|ψ₋(0)⟩`. -/
theorem chiralYrastKet2_add_two_pi (θ : ℝ) :
    chiralYrastKet2 (θ + 2 * Real.pi) = -chiralYrastKet2 θ := by
  have hdiv : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  ext i
  fin_cases i <;>
    simp [chiralYrastKet2, hdiv, Real.sin_add_pi, Real.cos_add_pi]

theorem chiralYrastKet2_two_pi_z2_flip :
    chiralYrastKet2 (2 * Real.pi) = -chiralYrastKet2 0 := by
  simpa using chiralYrastKet2_add_two_pi 0

/-- Exact rank-1 density projector `P₋(θ) = |ψ₋(θ)⟩⟨ψ₋(θ)|` is `2π`-periodic even though
the eigenvector flips sign (`|ψ₋(2π)⟩ = -|ψ₋(0)⟩`). -/
noncomputable def chiralYrastProj2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => chiralYrastKet2 θ i * chiralYrastKet2 θ j

theorem chiralYrastProj2_add_two_pi (θ : ℝ) :
    chiralYrastProj2 (θ + 2 * Real.pi) = chiralYrastProj2 θ := by
  ext i j
  simp [chiralYrastProj2, chiralYrastKet2_add_two_pi]

/-- Exact Pancharatnam overlap `⟨ψ₋(θ₁) | ψ₋(θ₂)⟩ = cos((θ₂ - θ₁) / 2)`. -/
theorem chiralYrastKet2_dot (θ₁ θ₂ : ℝ) :
    dotProduct (chiralYrastKet2 θ₁) (chiralYrastKet2 θ₂) = Real.cos ((θ₂ - θ₁) / 2) := by
  have hsub : (θ₂ - θ₁) / 2 = θ₂ / 2 - θ₁ / 2 := by ring
  simp only [chiralYrastKet2, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [hsub, Real.cos_sub]
  ring

/-- **ℤ₂ Gauge Invariance of the Cyclic Pancharatnam Loop Product:**
For any periodic sign choices `s : ℕ → ℝ` (`(s m)² = 1`, `s L = s 0`),
`∏_{m=0}^{L-1} ⟨s_m φ_m | s_{m+1} φ_{m+1}⟩ = ∏_{m=0}^{L-1} ⟨φ_m | φ_{m+1}⟩`. -/
theorem pancharatnam_loop_z2_gauge_invariant (L : ℕ) (φ : ℕ → (Fin 2 → ℝ))
    (s : ℕ → ℝ) (hs : ∀ m, s m ^ 2 = 1) (hsper : s L = s 0) :
    (∏ m ∈ Finset.range L, dotProduct (s m • φ m) (s (m + 1) • φ (m + 1))) =
      ∏ m ∈ Finset.range L, dotProduct (φ m) (φ (m + 1)) := by
  have hterm : ∀ m, dotProduct (s m • φ m) (s (m + 1) • φ (m + 1)) =
      (s m * s (m + 1)) * dotProduct (φ m) (φ (m + 1)) := by
    intro m
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hsprod : (∏ m ∈ Finset.range L, s m) * (∏ m ∈ Finset.range L, s (m + 1)) = 1 := by
    induction L with
    | zero => simp
    | succ k _ =>
      have hshift : (∏ m ∈ Finset.range (k + 1), s (m + 1)) =
          (∏ m ∈ Finset.range k, s (m + 1)) * s (k + 1) := Finset.prod_range_succ _ k
      have hbase : (∏ m ∈ Finset.range (k + 1), s m) =
          s 0 * ∏ m ∈ Finset.range k, s (m + 1) :=
        (Finset.prod_range_succ' s k).trans (mul_comm _ _)
      rw [hbase, hshift, hsper]
      have hpair : (s 0 * ∏ m ∈ Finset.range k, s (m + 1)) *
            ((∏ m ∈ Finset.range k, s (m + 1)) * s 0) =
          (s 0 ^ 2) * ∏ m ∈ Finset.range k, (s (m + 1) ^ 2) := by
        calc (s 0 * ∏ m ∈ Finset.range k, s (m + 1)) *
              ((∏ m ∈ Finset.range k, s (m + 1)) * s 0)
            = (s 0 * s 0) * ((∏ m ∈ Finset.range k, s (m + 1)) *
                (∏ m ∈ Finset.range k, s (m + 1))) := by ring
          _ = s 0 ^ 2 * ∏ m ∈ Finset.range k, s (m + 1) ^ 2 := by
                rw [← sq, ← Finset.prod_mul_distrib]
                congr 1
                refine Finset.prod_congr rfl fun m _ => (sq (s (m + 1))).symm
      rw [hpair, hs 0]
      have hrest : (∏ m ∈ Finset.range k, s (m + 1) ^ 2) = 1 :=
        Finset.prod_eq_one fun m _ => hs (m + 1)
      rw [hrest, mul_one]
  rw [hsprod, one_mul]

/-- **Berry Phase `π (mod 2π)` Planar-Barrier Diabolical Encirclement Theorem (General Grid):**
For any closed loop partition `0 = θ₀ < θ₁ < ⋯ < θ_L = 2π` (`L ≥ 2`) with step sizes
`0 < θ_{m+1} - θ_m < π`, and periodic gauge representatives `ψ_m = s_m ψ₋(θ_m)` (`m < L`,
`s_m² = 1`, `ψ_L = ψ₀`), the discrete Pancharatnam loop product satisfies:
`∏_{m=0}^{L-1} ⟨ψ_m | ψ_{m+1}⟩ = - ∏_{m=0}^{L-1} cos((θ_{m+1} - θ_m) / 2) < 0`
(exact holonomy phase `π mod 2π`). -/
theorem berry_pi_diabolical_encirclement_grid (L : ℕ) (hL : 2 ≤ L)
    (θ : ℕ → ℝ) (h0 : θ 0 = 0) (h2pi : θ L = 2 * Real.pi)
    (hstep_pos : ∀ m < L, 0 < θ (m + 1) - θ m)
    (hstep_lt : ∀ m < L, θ (m + 1) - θ m < Real.pi)
    (s : ℕ → ℝ) (hs : ∀ m, s m ^ 2 = 1) (hsper : s L = s 0) :
    let ψ : ℕ → (Fin 2 → ℝ) := fun m =>
      if m = L then s 0 • chiralYrastKet2 (θ 0) else s m • chiralYrastKet2 (θ m)
    (∏ m ∈ Finset.range L, dotProduct (ψ m) (ψ (m + 1))) =
      -(∏ m ∈ Finset.range L, Real.cos ((θ (m + 1) - θ m) / 2)) ∧
    (∏ m ∈ Finset.range L, dotProduct (ψ m) (ψ (m + 1))) < 0 := by
  intro ψ
  let ψ0 : ℕ → (Fin 2 → ℝ) := fun m => if m = L then chiralYrastKet2 (θ 0) else chiralYrastKet2 (θ m)
  have hψeq : ∀ m, ψ m = s m • ψ0 m := by
    intro m
    dsimp [ψ, ψ0]
    split_ifs with hm
    · subst hm; rw [hsper]
    · rfl
  simp_rw [hψeq]
  rw [pancharatnam_loop_z2_gauge_invariant L ψ0 s hs hsper]
  have hLpos : 0 < L := Nat.lt_of_lt_of_le (by decide) hL
  have hsplit : (∏ m ∈ Finset.range L, dotProduct (ψ0 m) (ψ0 (m + 1))) =
      (∏ m ∈ Finset.range (L - 1), dotProduct (ψ0 m) (ψ0 (m + 1))) *
        dotProduct (ψ0 (L - 1)) (ψ0 L) := by
    have hpred : L = (L - 1) + 1 := (Nat.sub_add_cancel hLpos).symm
    conv_lhs => rw [hpred, Finset.prod_range_succ]
    rw [← hpred]
  have hprefix : (∏ m ∈ Finset.range (L - 1), dotProduct (ψ0 m) (ψ0 (m + 1))) =
      ∏ m ∈ Finset.range (L - 1), Real.cos ((θ (m + 1) - θ m) / 2) := by
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hm1 : m ≠ L := by omega
    have hm2 : m + 1 ≠ L := by omega
    simp only [ψ0, hm1, hm2, ↓reduceIte, chiralYrastKet2_dot]
  have hlast : dotProduct (ψ0 (L - 1)) (ψ0 L) = -Real.cos ((θ L - θ (L - 1)) / 2) := by
    have hm1 : L - 1 ≠ L := by omega
    simp only [ψ0, hm1, ↓reduceIte, h0]
    have hflip : chiralYrastKet2 0 = -chiralYrastKet2 (θ L) := by
      rw [h2pi, chiralYrastKet2_two_pi_z2_flip, neg_neg]
    rw [hflip, dotProduct_neg, chiralYrastKet2_dot]
  have hcos_pos : ∀ m ∈ Finset.range L, 0 < Real.cos ((θ (m + 1) - θ m) / 2) := by
    intro m hm
    rw [Finset.mem_range] at hm
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have h1 := hstep_pos m hm
      linarith [Real.pi_pos]
    · have h2 := hstep_lt m hm
      linarith
  have hprod_cos : (∏ m ∈ Finset.range (L - 1), Real.cos ((θ (m + 1) - θ m) / 2)) *
        (-Real.cos ((θ L - θ (L - 1)) / 2)) =
      -(∏ m ∈ Finset.range L, Real.cos ((θ (m + 1) - θ m) / 2)) := by
    have hpred : L = (L - 1) + 1 := (Nat.sub_add_cancel hLpos).symm
    conv_rhs => rw [hpred, Finset.prod_range_succ, ← hpred]
    ring
  have hval : (∏ m ∈ Finset.range L, dotProduct (ψ0 m) (ψ0 (m + 1))) =
      -(∏ m ∈ Finset.range L, Real.cos ((θ (m + 1) - θ m) / 2)) := by
    rw [hsplit, hprefix, hlast, hprod_cos]
  refine ⟨hval, ?_⟩
  rw [hval, neg_lt_zero]
  exact Finset.prod_pos hcos_pos

/-- **Uniform `L`-Step (`L ≥ 3`) Diabolical Encirclement Corollary:**
`∏_{m=0}^{L-1} ⟨ψ_m | ψ_{m+1}⟩ = -(cos(π / L))^L < 0`. -/
theorem berry_pi_diabolical_encirclement_uniform (L : ℕ) (hL : 3 ≤ L) :
    let θ : ℕ → ℝ := fun m => (m : ℝ) * (2 * Real.pi / (L : ℝ))
    let ψ : ℕ → (Fin 2 → ℝ) := fun m =>
      if m = L then chiralYrastKet2 (θ 0) else chiralYrastKet2 (θ m)
    (∏ m ∈ Finset.range L, dotProduct (ψ m) (ψ (m + 1))) = -(Real.cos (Real.pi / (L : ℝ))) ^ L ∧
    (∏ m ∈ Finset.range L, dotProduct (ψ m) (ψ (m + 1))) < 0 := by
  intro θ ψ
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h0 : θ 0 = 0 := by simp [θ]
  have h2pi : θ L = 2 * Real.pi := by
    dsimp [θ]
    field_simp [hLpos.ne']
  have hdiff : ∀ m, θ (m + 1) - θ m = 2 * Real.pi / (L : ℝ) := by
    intro m
    dsimp [θ]
    push_cast
    ring
  have hstep_pos : ∀ m < L, 0 < θ (m + 1) - θ m := fun m _ => by
    rw [hdiff]
    exact div_pos (by linarith [Real.pi_pos]) hLpos
  have hstep_lt : ∀ m < L, θ (m + 1) - θ m < Real.pi := fun m _ => by
    rw [hdiff, div_lt_iff₀ hLpos]
    nlinarith [Real.pi_pos]
  have hgen := berry_pi_diabolical_encirclement_grid L (by omega) θ h0 h2pi hstep_pos hstep_lt
    (fun _ => 1) (fun _ => by norm_num) rfl
  have hψsimp : (fun m => if m = L then (1 : ℝ) • chiralYrastKet2 (θ 0)
      else (1 : ℝ) • chiralYrastKet2 (θ m)) = ψ := by
    ext m i
    dsimp [ψ]
    split_ifs <;> simp
  rw [hψsimp] at hgen
  have hcos_eq : (∏ m ∈ Finset.range L, Real.cos ((θ (m + 1) - θ m) / 2)) =
      (Real.cos (Real.pi / (L : ℝ))) ^ L := by
    have harg : ∀ m, (θ (m + 1) - θ m) / 2 = Real.pi / (L : ℝ) := by
      intro m; rw [hdiff]; ring
    simp_rw [harg, Finset.prod_const, Finset.card_range]
  rw [hcos_eq] at hgen
  exact hgen

end BerryPhaseDiabolicalEncirclement

end InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
