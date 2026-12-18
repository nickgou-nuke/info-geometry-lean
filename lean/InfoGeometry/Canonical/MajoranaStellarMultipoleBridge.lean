/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Majorana Stellar Constellations, $SO(3)$-Invariant Legendre Multipoles, and $\mathbb{CP}^1$ Sheet Inversion

Formalizes the finite-dimensional algebraic invariants connecting nuclear collective multipole
amplitudes (`J = 2, 3`), stereographic Majorana star constellations on $\mathbb{CP}^1 \cong S^2$,
and $SO(3)$-invariant $k$-anticoherence multipole moments:

1. **Spin-2 Singlet Invariant $A_{00}$ & Time-Reversal Rule**:
   - Proves $|A_{00}| = 1$ across the entire time-reversal-even Bohr quadrupole nematic curve
     $(\sin\gamma/\sqrt{2}, 0, \cos\gamma, 0, \sin\gamma/\sqrt{2})$ and $A_{00} = 0$ at the cyclic
     tetrahedron $(1, 0, \sqrt{2}, 0, -1)$.
   - Records $(-1)^{J-K}$ time-reversal parity distinguishing $T$-odd $J=2, K=\pm 2$ from
     $T$-even $J=3, K=\pm 2$.

2. **Critical Triaxial Quartic Discriminant & Equatorial Unit Modulus**:
   - Formalizes $\Delta_u = 6 c_0^2 - 4 c_2^2$ vanishing at $3 c_0^2 = 2 c_2^2$ and unit modulus
     $|u|^2 = 1$ for reciprocal conjugate pairs.

3. **Stereographic $\mathbb{CP}^1 \to S^2$ & Sheet Parity vs. Equatorial Reflection**:
   - Proves $\|\mathbf{n}(z)\|^2 = 1$ universally, antipodal spatial inversion
     $\mathbf{n}(-1/\bar{z}) = -\mathbf{n}(z)$, and equatorial reflection
     $\mathbf{n}(1/\bar{z}) = (n_x, n_y, -n_z)$.

4. **Exact $SO(3)$-Invariant Legendre Multipole Moments $(T_1, T_2, T_3, T_4)$**:
   - Evaluates exact $(T_1, T_2, T_3, T_4)$ tuples for the axial $K=0$ poles $(0, 1, 0, 1)$,
     equatorial square $(0, 1/4, 0, 11/16)$, regular tetrahedron $(0, 0, 5/9, 7/27)$, and
     regular octahedron $(0, 0, 0, 7/12)$.

## Honest Scope Boundary
Analytical root-finding sensitivity across polynomial degeneracies and condensed-matter BEC
Hamiltonian dynamics lie outside this finite algebraic module.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.MajoranaStellarMultipoleBridge

section Spin2NematicAndTimeReversal

/-- Spin-2 rotational singlet amplitude `A₀₀ = g₀² - 2 g₁ g₋₁ + 2 g₂ g₋₂`. -/
def spin2SingletA00 (g2 g1 g0 gm1 gm2 : ℝ) : ℝ :=
  g0 ^ 2 - 2 * g1 * gm1 + 2 * g2 * gm2

/-- Across the Bohr-triaxial nematic curve `g₀ = cos γ`, `g_{±2} = sin γ / √2`, `A₀₀ ≡ 1`. -/
theorem spin2SingletA00_bohr_nematic (γ : ℝ) :
    spin2SingletA00 (Real.sin γ / Real.sqrt 2) 0 (Real.cos γ) 0 (Real.sin γ / Real.sqrt 2) = 1 := by
  unfold spin2SingletA00
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc Real.cos γ ^ 2 - 2 * 0 * 0 + 2 * (Real.sin γ / Real.sqrt 2) * (Real.sin γ / Real.sqrt 2)
      = Real.cos γ ^ 2 + Real.sin γ ^ 2 * (2 / Real.sqrt 2 ^ 2) := by ring
    _ = Real.cos γ ^ 2 + Real.sin γ ^ 2 * (2 / 2) := by rw [hsq]
    _ = Real.sin γ ^ 2 + Real.cos γ ^ 2 := by ring
    _ = 1 := Real.sin_sq_add_cos_sq γ

/-- At the cyclic tetrahedral configuration `(1, 0, √2, 0, -1)`, the singlet amplitude vanishes (`A₀₀ = 0`). -/
theorem spin2SingletA00_cyclic_tetrahedron :
    spin2SingletA00 1 0 (Real.sqrt 2) 0 (-1) = 0 := by
  unfold spin2SingletA00
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Time-reversal phase sign `(-1)^(J - K)` for `|J, K⟩`. -/
def timeRevSign (J K : ℕ) : ℤ := (-1 : ℤ) ^ (J - K)

/-- For `J = 2, K = 2`, `(-1)^(2 - 2) = +1`, so `|2, +2⟩ - |2, -2⟩` is `T`-odd. -/
theorem timeRev_antisym_J2_K2_odd : timeRevSign 2 2 = 1 := by
  unfold timeRevSign
  norm_num

/-- For `J = 3, K = 2`, `(-1)^(3 - 2) = -1`, so `|3, +2⟩ - |3, -2⟩` is `T`-even. -/
theorem timeRev_antisym_J3_K2_even : timeRevSign 3 2 = -1 := by
  unfold timeRevSign
  norm_num

end Spin2NematicAndTimeReversal

section TriaxialQuarticAndStereoS2

/-- Discriminant `Δ_u = 6 c₀² - 4 c₂²` of the $D_2$-triaxial $2^+$ quartic `c₂ z⁴ + √6 c₀ z² + c₂ = 0`. -/
def triaxialQuarticDisc (c0 c2 : ℝ) : ℝ := 6 * c0 ^ 2 - 4 * c2 ^ 2

theorem triaxialQuarticDisc_eq_zero_iff (c0 c2 : ℝ) :
    triaxialQuarticDisc c0 c2 = 0 ↔ 3 * c0 ^ 2 = 2 * c2 ^ 2 := by
  unfold triaxialQuarticDisc
  constructor <;> intro h <;> linarith

/-- Any root `u = z²` obeying `u * conj(u) = 1` lies on the unit circle `|u|² = 1`. -/
theorem triaxial_equatorial_unit_modulus {u : ℂ} (hconj : u * star u = 1) :
    Complex.normSq u = 1 := by
  rw [Complex.star_def, Complex.mul_conj] at hconj
  exact_mod_cast hconj

/-- Stereographic projection `ℂ → S² ⊂ ℝ³`. -/
noncomputable def stereoS2 (z : ℂ) : ℝ × ℝ × ℝ :=
  (2 * z.re / (1 + Complex.normSq z),
   2 * z.im / (1 + Complex.normSq z),
   (1 - Complex.normSq z) / (1 + Complex.normSq z))

/-- Every stereographic image lies identically on the unit sphere `x² + y² + z² = 1`. -/
theorem stereoS2_unit (z : ℂ) :
    (stereoS2 z).1 ^ 2 + (stereoS2 z).2.1 ^ 2 + (stereoS2 z).2.2 ^ 2 = 1 := by
  unfold stereoS2
  have hd : 1 + Complex.normSq z ≠ 0 := by
    linarith [Complex.normSq_nonneg z]
  have hns : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    ring
  field_simp [hd]
  rw [hns]
  ring

private lemma complex_inv_star_eq {z : ℂ} (hz : z ≠ 0) :
    (star z)⁻¹ = z * (((Complex.normSq z)⁻¹ : ℝ) : ℂ) := by
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hns_ne : (Complex.normSq z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hns_pos.ne'
  apply inv_eq_of_mul_eq_one_left
  calc z * (((Complex.normSq z)⁻¹ : ℝ) : ℂ) * star z
      = (z * star z) * (((Complex.normSq z)⁻¹ : ℝ) : ℂ) := by ring
    _ = (Complex.normSq z : ℂ) * (Complex.normSq z : ℂ)⁻¹ := by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_inv]
    _ = 1 := mul_inv_cancel₀ hns_ne

/-- Spatial parity inversion `n ↦ -n` on `S²` corresponds to the antipodal map `z ↦ -1 / star z`. -/
theorem stereoS2_antipodal {z : ℂ} (hz : z ≠ 0) :
    stereoS2 (- (star z)⁻¹) = (-(stereoS2 z).1, -(stereoS2 z).2.1, -(stereoS2 z).2.2) := by
  have hinv := complex_inv_star_eq hz
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hns_ne : Complex.normSq z ≠ 0 := hns_pos.ne'
  have hd1 : 1 + Complex.normSq z ≠ 0 := by linarith
  have hw_ns : Complex.normSq (- (star z)⁻¹) = (Complex.normSq z)⁻¹ := by
    rw [Complex.normSq_neg, Complex.normSq_inv, Complex.star_def, Complex.normSq_conj]
  have hw_re : (- (star z)⁻¹).re = - z.re * (Complex.normSq z)⁻¹ := by
    rw [Complex.neg_re, hinv]
    simp [Complex.mul_re]
  have hw_im : (- (star z)⁻¹).im = - z.im * (Complex.normSq z)⁻¹ := by
    rw [Complex.neg_im, hinv]
    simp [Complex.mul_im]
  have hd2 : 1 + (Complex.normSq z)⁻¹ ≠ 0 := by positivity
  unfold stereoS2
  rw [hw_ns, hw_re, hw_im]
  ext <;> dsimp
  · field_simp [hd1, hd2, hns_ne]
    ring
  · field_simp [hd1, hd2, hns_ne]
    ring
  · field_simp [hd1, hd2, hns_ne]
    ring

/-- Equatorial reflection `z ↦ +1 / star z` flips only `n_z ↦ -n_z` (leaving `n_x, n_y` fixed). -/
theorem stereoS2_equatorial_reflect {z : ℂ} (hz : z ≠ 0) :
    stereoS2 ((star z)⁻¹) = ((stereoS2 z).1, (stereoS2 z).2.1, -(stereoS2 z).2.2) := by
  have hinv := complex_inv_star_eq hz
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hns_ne : Complex.normSq z ≠ 0 := hns_pos.ne'
  have hd1 : 1 + Complex.normSq z ≠ 0 := by linarith
  have hw_ns : Complex.normSq ((star z)⁻¹) = (Complex.normSq z)⁻¹ := by
    rw [Complex.normSq_inv, Complex.star_def, Complex.normSq_conj]
  have hw_re : ((star z)⁻¹).re = z.re * (Complex.normSq z)⁻¹ := by
    rw [hinv]
    simp [Complex.mul_re]
  have hw_im : ((star z)⁻¹).im = z.im * (Complex.normSq z)⁻¹ := by
    rw [hinv]
    simp [Complex.mul_im]
  have hd2 : 1 + (Complex.normSq z)⁻¹ ≠ 0 := by positivity
  unfold stereoS2
  rw [hw_ns, hw_re, hw_im]
  ext <;> dsimp
  · field_simp [hd1, hd2, hns_ne]
    ring
  · field_simp [hd1, hd2, hns_ne]
    ring
  · field_simp [hd1, hd2, hns_ne]
    ring

end TriaxialQuarticAndStereoS2

section SO3LegendreMultipoles

/-- Euclidean inner product on `ℝ³`. -/
def dot3 (u v : ℝ × ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Legendre polynomials `P₁` through `P₄` used in `SO(3)`-invariant constellation classification. -/
def legendreP1 (x : ℝ) : ℝ := x
noncomputable def legendreP2 (x : ℝ) : ℝ := (3 * x ^ 2 - 1) / 2
noncomputable def legendreP3 (x : ℝ) : ℝ := (5 * x ^ 3 - 3 * x) / 2
noncomputable def legendreP4 (x : ℝ) : ℝ := (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8

/-- Pairwise $SO(3)$-invariant constellation multipole moment `T_ℓ = (1/M²) ∑_{a,b} P_ℓ(n_a · n_b)`. -/
noncomputable def multipoleT {n : ℕ} (stars : Fin n → ℝ × ℝ × ℝ) (P : ℝ → ℝ) : ℝ :=
  (∑ a : Fin n, ∑ b : Fin n, P (dot3 (stars a) (stars b))) / ((n : ℝ) ^ 2)

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- Axial $K = 0$ polar constellation (North + South poles). -/
def axialPolarStars : Fin 2 → ℝ × ℝ × ℝ
  | 0 => (0, 0, 1)
  | 1 => (0, 0, -1)

theorem axialPolar_multipoles :
    multipoleT axialPolarStars legendreP1 = 0 ∧
    multipoleT axialPolarStars legendreP2 = 1 ∧
    multipoleT axialPolarStars legendreP3 = 0 ∧
    multipoleT axialPolarStars legendreP4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold multipoleT; simp [Fin.sum_univ_two, axialPolarStars, dot3, legendreP1]
  · unfold multipoleT; simp [Fin.sum_univ_two, axialPolarStars, dot3, legendreP2]; norm_num
  · unfold multipoleT; simp [Fin.sum_univ_two, axialPolarStars, dot3, legendreP3]; norm_num
  · unfold multipoleT; simp [Fin.sum_univ_two, axialPolarStars, dot3, legendreP4]; norm_num

/-- Equatorial square constellation (`1 / √2` phases at $z = 0$): maximal $2^+$ triaxial $K = \pm 2$ limit. -/
def equatorialSquareStars : Fin 4 → ℝ × ℝ × ℝ
  | 0 => (1, 0, 0)
  | 1 => (-1, 0, 0)
  | 2 => (0, 1, 0)
  | 3 => (0, -1, 0)

theorem equatorialSquare_multipoles :
    multipoleT equatorialSquareStars legendreP1 = 0 ∧
    multipoleT equatorialSquareStars legendreP2 = 1 / 4 ∧
    multipoleT equatorialSquareStars legendreP3 = 0 ∧
    multipoleT equatorialSquareStars legendreP4 = 11 / 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold multipoleT; simp [Fin.sum_univ_four, equatorialSquareStars, dot3, legendreP1]
  · unfold multipoleT; simp [Fin.sum_univ_four, equatorialSquareStars, dot3, legendreP2]; norm_num
  · unfold multipoleT; simp [Fin.sum_univ_four, equatorialSquareStars, dot3, legendreP3]; norm_num
  · unfold multipoleT; simp [Fin.sum_univ_four, equatorialSquareStars, dot3, legendreP4]; norm_num

/-- Regular Platonic tetrahedron vertices on `S²`. -/
noncomputable def regularTetrahedronStars : Fin 4 → ℝ × ℝ × ℝ
  | 0 => ( 1 / Real.sqrt 3,  1 / Real.sqrt 3,  1 / Real.sqrt 3)
  | 1 => ( 1 / Real.sqrt 3, -1 / Real.sqrt 3, -1 / Real.sqrt 3)
  | 2 => (-1 / Real.sqrt 3,  1 / Real.sqrt 3, -1 / Real.sqrt 3)
  | 3 => (-1 / Real.sqrt 3, -1 / Real.sqrt 3,  1 / Real.sqrt 3)

private lemma regularTetrahedron_dot (a b : Fin 4) :
    dot3 (regularTetrahedronStars a) (regularTetrahedronStars b) = if a = b then 1 else -1 / 3 := by
  have hinv : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hdiv : (-1 : ℝ) / Real.sqrt 3 = -(Real.sqrt 3)⁻¹ := by ring
  fin_cases a <;> fin_cases b <;>
    simp [regularTetrahedronStars, dot3, hdiv, hinv] <;>
    norm_num

theorem regularTetrahedron_multipoles :
    multipoleT regularTetrahedronStars legendreP1 = 0 ∧
    multipoleT regularTetrahedronStars legendreP2 = 0 ∧
    multipoleT regularTetrahedronStars legendreP3 = 5 / 9 ∧
    multipoleT regularTetrahedronStars legendreP4 = 7 / 27 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold multipoleT
    simp [Fin.sum_univ_four, regularTetrahedron_dot,
          legendreP1, legendreP2, legendreP3, legendreP4]
    norm_num

/-- Regular Platonic octahedron vertices `{±x, ±y, ±z}` on `S²` (`T_d` $3_1^-$ state). -/
def regularOctahedronStars : Fin 6 → ℝ × ℝ × ℝ
  | 0 => (0, 0, 1)
  | 1 => (0, 0, -1)
  | 2 => (1, 0, 0)
  | 3 => (-1, 0, 0)
  | 4 => (0, 1, 0)
  | 5 => (0, -1, 0)

theorem regularOctahedron_multipoles :
    multipoleT regularOctahedronStars legendreP1 = 0 ∧
    multipoleT regularOctahedronStars legendreP2 = 0 ∧
    multipoleT regularOctahedronStars legendreP3 = 0 ∧
    multipoleT regularOctahedronStars legendreP4 = 7 / 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold multipoleT; simp [sum_fin6, regularOctahedronStars, dot3, legendreP1]
  · unfold multipoleT; simp [sum_fin6, regularOctahedronStars, dot3, legendreP2]; norm_num
  · unfold multipoleT; simp [sum_fin6, regularOctahedronStars, dot3, legendreP3]; norm_num
  · unfold multipoleT; simp [sum_fin6, regularOctahedronStars, dot3, legendreP4]; norm_num

end SO3LegendreMultipoles

end InfoGeometry.Canonical.MajoranaStellarMultipoleBridge
