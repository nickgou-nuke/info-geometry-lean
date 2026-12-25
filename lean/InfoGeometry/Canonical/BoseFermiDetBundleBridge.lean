/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bose–Fermi Determinant Line Bundle Bridge

The proved statements are scalar formulas and finite-dimensional matrix quotient results. This
file does not construct CAR/CCR algebras, Fock representations, analytic determinant line bundles,
or infinite-dimensional Fredholm determinants; the physical terminology below names the formulas
being compared.

This module formalizes the mathematical separation established in the Solvé/Coagula
determinant-line critique:

1. **Fermionic CAR (`Gr_res^U`) vs. Bosonic CCR (`Gr_res^Krein`) Duality:**
   * Fermionic unitary rotations at angle `θ` yield `Υ_Hilb = cos² θ ∈ [0, 1]` and vacuum
     overlap `|⟨Ω₀, Ω_θ⟩_ferm| = |cos θ|`, hitting genuine zeros (`θ = π/2`) inside `Gr_res^U`.
   * Bosonic Krein squeezes `c = tanh η` with `|c| < 1` yield `Υ_Krein = (1 - c²)⁻¹ = cosh² η ≥ 1`
     (never singular inside the contractible Siegel–Krein ball!) and fractional metaplectic overlap
     `(1 - c²)^(1/4) = (cosh η)^(-1/2) > 0`, which strictly decreases below `1` under pair
     production `c ≠ 0` yet **never vanishes** for any finite product of modes with `|c_i| < 1`.
   * In a combined super-Grassmannian Berezinian factor `|cos θ| · (1 - c²)^(1/4)`, vanishing is
     controlled exclusively by the fermionic factor `cos θ = 0`.
2. **Frame-Equivariant Determinant Line Bundle `Det*` (`DetLineFiber`):**
   * An operator `A` between subspaces yields a frame-equivariant section
     `[w, det(A * w)]` in the quotient `(Matrix n n K)ˣ × K / ~`, invariant under right frame
     changes `w ↦ w * t`, vanishing if and only if `det A = 0`.
3. **De Sitter Scarf Soliton Real-Axis Regularity vs. Euclidean Zeros:**
   * `scarfTauReal N t = (cosh t)^N ≥ 1 > 0` has zero poles on the Lorentzian real axis `t ∈ ℝ`,
     while `scarfTauComplex N z = (cosh z)^N` vanishes at Euclidean Wick-rotated points
     `z = i (π/2 + kπ)` (`N > 0`).
-/

namespace InfoGeometry.Canonical.BoseFermiDetBundleBridge

section BoseFermiDuality

/-- Fermionic Hilbert two-projection operator parameter `Υ_Hilb(θ) = cos² θ`. -/
noncomputable def fermionicUpsilon (θ : ℝ) : ℝ := (Real.cos θ) ^ 2

/-- Fermionic CAR vacuum overlap modulus `|⟨Ω₀, Ω_θ⟩_ferm| = |cos θ|`. -/
noncomputable def fermionicOverlap (θ : ℝ) : ℝ := |Real.cos θ|

theorem fermionicUpsilon_bounds (θ : ℝ) : 0 ≤ fermionicUpsilon θ ∧ fermionicUpsilon θ ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have habs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hsq : |Real.cos θ| ^ 2 ≤ 1 ^ 2 := by
    nlinarith [abs_nonneg (Real.cos θ)]
  simpa [fermionicUpsilon, sq_abs] using hsq

theorem fermionicOverlap_sq (θ : ℝ) : (fermionicOverlap θ) ^ 2 = fermionicUpsilon θ := by
  simp [fermionicOverlap, fermionicUpsilon, sq_abs]

theorem fermionic_singular_chart_at_pi_div_two :
    fermionicUpsilon (Real.pi / 2) = 0 ∧ fermionicOverlap (Real.pi / 2) = 0 := by
  simp [fermionicUpsilon, fermionicOverlap, Real.cos_pi_div_two]

/-- Bosonic Krein squeeze parameter `c = tanh η`. -/
noncomputable def bosonicSqueezeParam (η : ℝ) : ℝ := Real.tanh η

/-- Bosonic Krein denominator inverse `Υ_Krein(c) = (1 - c²)⁻¹`. -/
noncomputable def bosonicUpsilonKrein (c : ℝ) : ℝ := (1 - c ^ 2)⁻¹

/-- Bosonic CCR metaplectic vacuum overlap `|⟨Ω₀, Ω_c⟩_bos| = (1 - c²)^(1/4)`. -/
noncomputable def bosonicOverlap (c : ℝ) : ℝ := (1 - c ^ 2) ^ ((1 : ℝ) / 4)

theorem bosonicSqueezeParam_abs_lt_one (η : ℝ) : |bosonicSqueezeParam η| < 1 := by
  simpa [bosonicSqueezeParam] using Real.abs_tanh_lt_one η

theorem one_sub_tanh_sq (η : ℝ) : 1 - (Real.tanh η) ^ 2 = (Real.cosh η)⁻¹ ^ 2 := by
  have hcosh_ne : Real.cosh η ≠ 0 := ne_of_gt (Real.cosh_pos η)
  have hid : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]
  linarith

private lemma one_sub_sq_pos_of_abs_lt_one {c : ℝ} (hc : |c| < 1) : 0 < 1 - c ^ 2 := by
  have h1 : -1 < c := (abs_lt.mp hc).1
  have h2 : c < 1 := (abs_lt.mp hc).2
  nlinarith

theorem bosonicUpsilonKrein_ge_one {c : ℝ} (hc : |c| < 1) : 1 ≤ bosonicUpsilonKrein c := by
  have hpos : 0 < 1 - c ^ 2 := one_sub_sq_pos_of_abs_lt_one hc
  have hle : 1 - c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  simpa [bosonicUpsilonKrein] using (one_le_inv₀ hpos).mpr hle

theorem bosonicUpsilonKrein_tanh (η : ℝ) :
    bosonicUpsilonKrein (Real.tanh η) = (Real.cosh η) ^ 2 := by
  rw [bosonicUpsilonKrein, one_sub_tanh_sq η, inv_pow, inv_inv]

theorem bosonicOverlap_pos {c : ℝ} (hc : |c| < 1) : 0 < bosonicOverlap c := by
  exact Real.rpow_pos_of_pos (one_sub_sq_pos_of_abs_lt_one hc) _

theorem bosonicOverlap_strict_lt_one {c : ℝ} (hc : |c| < 1) (hne : c ≠ 0) :
    bosonicOverlap c < 1 := by
  have hpos : 0 < 1 - c ^ 2 := one_sub_sq_pos_of_abs_lt_one hc
  have hsq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hne
  have hlt : 1 - c ^ 2 < 1 := by linarith
  exact Real.rpow_lt_one (le_of_lt hpos) hlt (by norm_num)

theorem bosonicOverlap_pow_four {c : ℝ} (hc : |c| < 1) :
    (bosonicOverlap c) ^ 4 = 1 - c ^ 2 := by
  have hnn : 0 ≤ 1 - c ^ 2 := le_of_lt (one_sub_sq_pos_of_abs_lt_one hc)
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [bosonicOverlap, ← Real.rpow_natCast ((1 - c ^ 2) ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul hnn, h4]
  norm_num

theorem bosonicOverlap_tanh (η : ℝ) :
    bosonicOverlap (Real.tanh η) = (Real.cosh η) ^ (-(1 : ℝ) / 2) := by
  have hcosh_pos : 0 < Real.cosh η := Real.cosh_pos η
  have hinv_nn : 0 ≤ (Real.cosh η)⁻¹ := le_of_lt (inv_pos.mpr hcosh_pos)
  rw [bosonicOverlap, one_sub_tanh_sq η,
      ← Real.rpow_natCast (Real.cosh η)⁻¹ 2,
      ← Real.rpow_mul hinv_nn]
  have hexp : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4) = (1 : ℝ) / 2 := by norm_num
  rw [hexp, ← Real.rpow_neg_eq_inv_rpow, neg_div]

theorem bosonicOverlap_fin_prod_pos {N : ℕ} (c : Fin N → ℝ) (hc : ∀ i, |c i| < 1) :
    0 < ∏ i, bosonicOverlap (c i) := by
  exact Finset.prod_pos fun i _ => bosonicOverlap_pos (hc i)

/-- Combined super-Grassmannian Berezinian overlap `|cos θ| · (1 - c²)^(1/4)`. -/
noncomputable def superBerezinianOverlap (θ c : ℝ) : ℝ :=
  fermionicOverlap θ * bosonicOverlap c

theorem superBerezinianOverlap_eq_zero_iff {θ c : ℝ} (hc : |c| < 1) :
    superBerezinianOverlap θ c = 0 ↔ Real.cos θ = 0 := by
  have hbos : bosonicOverlap c ≠ 0 := ne_of_gt (bosonicOverlap_pos hc)
  simp [superBerezinianOverlap, fermionicOverlap, hbos]

end BoseFermiDuality

section FrameEquivariantDetLine

variable (n K : Type*) [Fintype n] [DecidableEq n] [CommRing K]

/-- Frame pair `(w, λ)` over invertible frames `w ∈ GL_n(K)` and scalars `λ ∈ K`. -/
abbrev DetFramePair := (Matrix n n K)ˣ × K

/-- Equivariance relation `[w * t, det(t) * λ] ~ [w, λ]` for the dual determinant line `Det*`. -/
def detFrameRel (p q : DetFramePair n K) : Prop :=
  ∃ t : (Matrix n n K)ˣ, p.1 = q.1 * t ∧ p.2 = Matrix.det (t : Matrix n n K) * q.2

lemma detFrameRel_refl (p : DetFramePair n K) : detFrameRel n K p p := by
  refine ⟨1, by simp, ?_⟩
  simp

lemma detFrameRel_symm {p q : DetFramePair n K} (h : detFrameRel n K p q) :
    detFrameRel n K q p := by
  rcases h with ⟨t, h1, h2⟩
  refine ⟨t⁻¹, ?_, ?_⟩
  · rw [h1, mul_assoc, mul_inv_cancel, mul_one]
  · have ht : Matrix.det ((t⁻¹ : (Matrix n n K)ˣ) : Matrix n n K) *
        Matrix.det (t : Matrix n n K) = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    rw [h2, ← mul_assoc]
    have hmul : Matrix.det ((t⁻¹ : (Matrix n n K)ˣ) : Matrix n n K) *
        Matrix.det (t : Matrix n n K) = 1 := ht
    calc
      q.2 = 1 * q.2 := (one_mul q.2).symm
      _ = (Matrix.det ((t⁻¹ : (Matrix n n K)ˣ) : Matrix n n K) *
            Matrix.det (t : Matrix n n K)) * q.2 := by rw [hmul]

lemma detFrameRel_trans {p q r : DetFramePair n K}
    (hpq : detFrameRel n K p q) (hqr : detFrameRel n K q r) :
    detFrameRel n K p r := by
  rcases hpq with ⟨t₁, hp1, hp2⟩
  rcases hqr with ⟨t₂, hq1, hq2⟩
  refine ⟨t₂ * t₁, ?_, ?_⟩
  · rw [hp1, hq1, mul_assoc]
  · rw [hp2, hq2, Units.val_mul, Matrix.det_mul, ← mul_assoc,
      mul_comm (Matrix.det (t₁ : Matrix n n K)) (Matrix.det (t₂ : Matrix n n K))]

/-- Setoid defining the frame-equivariant determinant line fiber `Det*`. -/
def detFrameSetoid : Setoid (DetFramePair n K) where
  r := detFrameRel n K
  iseqv := ⟨detFrameRel_refl n K, detFrameRel_symm n K, detFrameRel_trans n K⟩

/-- Quotient fiber of the dual determinant line bundle `Det*`. -/
abbrev DetLineFiber := Quotient (detFrameSetoid n K)

variable {n K}

/-- Frame-equivariant determinant section `σ(A) = [w, det(A * w)]` in `Det*`. -/
def canonicalDetSection (A : Matrix n n K) (w : (Matrix n n K)ˣ) : DetLineFiber n K :=
  Quotient.mk (detFrameSetoid n K) (w, Matrix.det (A * (w : Matrix n n K)))

/-- Right frame changes `w ↦ w * t` leave `canonicalDetSection A w` invariant in `Det*`. -/
theorem canonicalDetSection_mul_unit (A : Matrix n n K) (w t : (Matrix n n K)ˣ) :
    canonicalDetSection A (w * t) = canonicalDetSection A w := by
  apply Quotient.sound
  refine ⟨t, rfl, ?_⟩
  rw [Units.val_mul, ← Matrix.mul_assoc, Matrix.det_mul, mul_comm]

/-- Zero element `[w, 0]` in `DetLineFiber`. -/
def detLineZero (w : (Matrix n n K)ˣ) : DetLineFiber n K :=
  Quotient.mk (detFrameSetoid n K) (w, 0)

theorem detLineZero_indep (w₁ w₂ : (Matrix n n K)ˣ) :
    detLineZero w₁ = detLineZero w₂ := by
  apply Quotient.sound
  refine ⟨w₂⁻¹ * w₁, ?_, ?_⟩
  · simp
  · simp

/-- `canonicalDetSection A w` vanishes in `Det*` if and only if `det A = 0`. -/
theorem canonicalDetSection_eq_zero_iff (A : Matrix n n K) (w : (Matrix n n K)ˣ) :
    canonicalDetSection A w = detLineZero w ↔ Matrix.det A = 0 := by
  constructor
  · intro h
    have hrel : detFrameRel n K (w, Matrix.det (A * (w : Matrix n n K))) (w, 0) :=
      Quotient.exact h
    rcases hrel with ⟨t, _, hdet⟩
    simp only [mul_zero] at hdet
    have hmul := congrArg (· * Matrix.det ((w⁻¹ : (Matrix n n K)ˣ) : Matrix n n K)) hdet
    rw [Matrix.det_mul, mul_assoc, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.det_one, mul_one, zero_mul] at hmul
    exact hmul
  · intro hA
    simp [canonicalDetSection, detLineZero, Matrix.det_mul, hA]

end FrameEquivariantDetLine

section DeSitterScarfSoliton

/-- Real Lorentzian-axis de Sitter Scarf `τ`-function `τ_N(t) = cosh^N(t)`. -/
noncomputable def scarfTauReal (N : ℕ) (t : ℝ) : ℝ := (Real.cosh t) ^ N

theorem scarfTauReal_ge_one (N : ℕ) (t : ℝ) : 1 ≤ scarfTauReal N t := by
  exact one_le_pow₀ (Real.one_le_cosh t)

theorem scarfTauReal_pos (N : ℕ) (t : ℝ) : 0 < scarfTauReal N t := by
  exact pow_pos (Real.cosh_pos t) N

/-- Complexified de Sitter Scarf `τ`-function `τ_N(z) = cosh^N(z)`. -/
noncomputable def scarfTauComplex (N : ℕ) (z : ℂ) : ℂ := (Complex.cosh z) ^ N

/-- On the Euclidean imaginary axis `z = i(π/2 + kπ)`, `scarfTauComplex N z = 0` for `N > 0`. -/
theorem scarfTauComplex_euclidean_zero (N : ℕ) (hN : 0 < N) (k : ℤ) :
    scarfTauComplex N (Complex.I * ((Real.pi / 2 : ℝ) + k * Real.pi)) = 0 := by
  have hz : Complex.I * (((Real.pi / 2 : ℝ) : ℂ) + (k : ℂ) * (Real.pi : ℂ)) =
      (((Real.pi / 2 : ℝ) : ℂ) + (k : ℂ) * (Real.pi : ℂ)) * Complex.I := by ring
  have hcosh : Complex.cosh (Complex.I * ((Real.pi / 2 : ℝ) + k * Real.pi)) = 0 := by
    rw [hz, Complex.cosh_mul_I]
    have hcos : Complex.cos ((Real.pi / 2 : ℂ) + (k : ℂ) * Real.pi) = 0 := by
      rw [Complex.cos_add, Complex.cos_pi_div_two, zero_mul, zero_sub,
          Complex.sin_pi_div_two, one_mul, Complex.sin_int_mul_pi, neg_zero]
    simpa using hcos
  rw [scarfTauComplex, hcosh, zero_pow (Nat.ne_of_gt hN)]

end DeSitterScarfSoliton

end InfoGeometry.Canonical.BoseFermiDetBundleBridge
