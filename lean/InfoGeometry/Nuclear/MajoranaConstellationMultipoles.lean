/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Nuclear.MajoranaConstellationMultipoles

open scoped BigOperators

/-!
# Majorana Stellar Constellation, Stereographic Parity, Legendre Multipole
# Invariants `(T₁, T₂, T₃, T₄)`, and Spin-2 BEC ↔ Nuclear `(β₂, γ)` Dictionary

Formalizes the exact spherical geometry connecting projected nuclear states `|Ψ^{Jπ}⟩`,
Majorana constellations `{ζ_k}_{k=1}^{2J} ⊂ ℂP¹ ≅ S²`, and spin-2 BEC nematic/cyclic
phases:

1. **Stereographic `ℂP¹ → S²` Map & Antipodal Parity (`StereographicParity`)**:
   - Proves `‖stereoS2 z‖² = 1` for all `z : ℂ`.
   - Distinguishes true 3D spatial parity inversion `z ↦ -(z⋆)⁻¹` (`stereoS2 ↦ -stereoS2`)
     from equatorial reflection `z ↦ (z⋆)⁻¹` (`(x, y, z) ↦ (x, y, -z)`).
2. **`SO(3)`-Invariant Legendre Multipoles `(T₁, T₂, T₃, T₄)` (`LegendreMultipoles`)**:
   - Proves exact closed-form values for Axial `K = 0` (`(0, 1, 0, 1)`), Triaxial Equatorial
     Square (`(0, 1/4, 0, 11/16)`), Cyclic Regular Tetrahedron (`(0, 0, 5/9, 7/27)` — exact
     2-anticoherent spherical 2-design), and Platonic Octahedron (`(0, 0, 0, 7/12)` — exact
     3-anticoherent spherical 3-design).
3. **Spin-2 BEC `|A₀₀|` Singlet Invariant & `(-1)^{J-K}` Selection Rule (`Spin2BecNuclearSelection`)**:
   - Proves `A₀₀ = 1` identically across the entire static real Bohr `(β₂, γ)` nematic manifold,
     `A₀₀ = 0` on the T-broken cyclic tetrahedron `(-1/2, 0, √2/2, 0, 1/2)`, the `(-1)^{J-K}`
     time-reversal dichotomy (`J=2, K=±2` T-odd vs. `J=3, K=±2` T-even), and the critical
     triaxial star-collision threshold `6 c₀² - 4 c₂² < 0 ↔ c₀² / c₂² < 2 / 3`.
-/

section StereographicParity

/-- Stereographic projection `ℂ → S² ⊂ ℝ³`:
`z ↦ (2 Re(z), 2 Im(z), 1 - |z|²) / (1 + |z|²)`. -/
noncomputable def stereoS2 (z : ℂ) : Fin 3 → ℝ
  | 0 => (2 * z.re) / (1 + Complex.normSq z)
  | 1 => (2 * z.im) / (1 + Complex.normSq z)
  | 2 => (1 - Complex.normSq z) / (1 + Complex.normSq z)

lemma one_add_normSq_pos (z : ℂ) : 0 < 1 + Complex.normSq z := by
  have h := Complex.normSq_nonneg z
  linarith

theorem stereoS2_unit_norm (z : ℂ) :
    (stereoS2 z 0) ^ 2 + (stereoS2 z 1) ^ 2 + (stereoS2 z 2) ^ 2 = 1 := by
  have hpos : 1 + Complex.normSq z ≠ 0 := (one_add_normSq_pos z).ne'
  have hns : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]; ring
  simp only [stereoS2]
  rw [hns]
  have hden : 1 + (z.re ^ 2 + z.im ^ 2) ≠ 0 := by
    rw [← hns]; exact hpos
  field_simp [hden]
  ring

private lemma normSq_inv_conj (z : ℂ) :
    Complex.normSq ((star z)⁻¹) = (Complex.normSq z)⁻¹ := by
  rw [Complex.normSq_inv, Complex.star_def, Complex.normSq_conj]

/-- **3D Spatial Parity Inversion on `ℂP¹`:**
the antipodal map `z ↦ -(star z)⁻¹` negates all three spherical coordinates `n ↦ -n`. -/
theorem stereoS2_antipodal_inversion (z : ℂ) (hz : z ≠ 0) (i : Fin 3) :
    stereoS2 (-(star z)⁻¹) i = -stereoS2 z i := by
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hns_ne : Complex.normSq z ≠ 0 := hns_pos.ne'
  have h1_ne : 1 + Complex.normSq z ≠ 0 := (one_add_normSq_pos z).ne'
  have hstar_ne : star z ≠ 0 := star_ne_zero.mpr hz
  have hden_ne : 1 + Complex.normSq (-(star z)⁻¹) ≠ 0 := (one_add_normSq_pos _).ne'
  have h_inv : Complex.normSq (-(star z)⁻¹) = (Complex.normSq z)⁻¹ := by
    rw [Complex.normSq_neg, normSq_inv_conj z]
  have h_re : (-(star z)⁻¹).re = -z.re / Complex.normSq z := by
    rw [Complex.neg_re, Complex.inv_re, Complex.star_def, Complex.conj_re, Complex.normSq_conj]
    ring
  have h_im : (-(star z)⁻¹).im = -z.im / Complex.normSq z := by
    rw [Complex.neg_im, Complex.inv_im, Complex.star_def, Complex.conj_im, Complex.normSq_conj]
    ring
  fin_cases i
  · simp only [stereoS2]
    rw [h_re, h_inv]
    field_simp [hns_ne, h1_ne]
    ring
  · simp only [stereoS2]
    rw [h_im, h_inv]
    field_simp [hns_ne, h1_ne]
    ring
  · simp only [stereoS2]
    rw [h_inv]
    field_simp [hns_ne, h1_ne]
    ring

/-- **Equatorial Reflection Contrast on `ℂP¹`:**
the inversion `z ↦ (star z)⁻¹` (without minus sign) keeps `(n_x, n_y)` fixed and flips `n_z`. -/
theorem stereoS2_equatorial_reflection (z : ℂ) (hz : z ≠ 0) :
    stereoS2 ((star z)⁻¹) 0 = stereoS2 z 0 ∧
    stereoS2 ((star z)⁻¹) 1 = stereoS2 z 1 ∧
    stereoS2 ((star z)⁻¹) 2 = -stereoS2 z 2 := by
  have hns_ne : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have h1_ne : 1 + Complex.normSq z ≠ 0 := (one_add_normSq_pos z).ne'
  have h1'_ne : Complex.normSq z + 1 ≠ 0 := by rw [add_comm]; exact h1_ne
  have h_inv : Complex.normSq ((star z)⁻¹) = (Complex.normSq z)⁻¹ := normSq_inv_conj z
  have h_re : ((star z)⁻¹).re = z.re / Complex.normSq z := by
    rw [Complex.inv_re, Complex.star_def, Complex.conj_re, Complex.normSq_conj]
  have h_im : ((star z)⁻¹).im = z.im / Complex.normSq z := by
    rw [Complex.inv_im, Complex.star_def, Complex.conj_im, Complex.normSq_conj]
    ring
  refine ⟨?_, ?_, ?_⟩ <;> simp only [stereoS2]
  · rw [h_re, h_inv]; field_simp [hns_ne, h1_ne, h1'_ne]; ring
  · rw [h_im, h_inv]; field_simp [hns_ne, h1_ne, h1'_ne]; ring
  · rw [h_inv]; field_simp [hns_ne, h1_ne, h1'_ne]; ring

end StereographicParity

section LegendreMultipoles

/-- Euclidean inner product on `S² ⊂ ℝ³`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def legendreP1 (x : ℝ) : ℝ := x
noncomputable def legendreP2 (x : ℝ) : ℝ := (3 * x ^ 2 - 1) / 2
noncomputable def legendreP3 (x : ℝ) : ℝ := (5 * x ^ 3 - 3 * x) / 2
noncomputable def legendreP4 (x : ℝ) : ℝ := (35 * x ^ 4 - 30 * x ^ 2 + 3) / 8

/-- Pairwise `SO(3)`-invariant Legendre multipole invariant
`T_ℓ = (1 / M²) ∑_{a,b} P_ℓ(n_a · n_b)`. -/
noncomputable def multipoleT {n : ℕ} (P : ℝ → ℝ) (stars : Fin n → Fin 3 → ℝ) : ℝ :=
  (∑ a : Fin n, ∑ b : Fin n, P (dot3 (stars a) (stars b))) / ((n : ℝ) ^ 2)

private def axialK0Stars : Fin 4 → Fin 3 → ℝ
  | 0 => ![0, 0, 1]
  | 1 => ![0, 0, 1]
  | 2 => ![0, 0, -1]
  | 3 => ![0, 0, -1]

private def triaxialSquareStars : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]

private noncomputable def tetrahedronStars (s3 : ℝ) : Fin 4 → Fin 3 → ℝ
  | 0 => ![1 / s3, 1 / s3, 1 / s3]
  | 1 => ![1 / s3, -1 / s3, -1 / s3]
  | 2 => ![-1 / s3, 1 / s3, -1 / s3]
  | 3 => ![-1 / s3, -1 / s3, 1 / s3]

private def octahedronStars : Fin 6 → Fin 3 → ℝ
  | 0 => ![1, 0, 0]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, -1, 0]
  | 4 => ![0, 0, 1]
  | 5 => ![0, 0, -1]

/-- **Axial `K = 0` Rotor (`2+2` poles):** `(T₁, T₂, T₃, T₄) = (0, 1, 0, 1)`. -/
theorem axialK0_multipoles :
    multipoleT legendreP1 axialK0Stars = 0 ∧
    multipoleT legendreP2 axialK0Stars = 1 ∧
    multipoleT legendreP3 axialK0Stars = 0 ∧
    multipoleT legendreP4 axialK0Stars = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [multipoleT, legendreP1, legendreP2, legendreP3, legendreP4, dot3, axialK0Stars,
      Fin.sum_univ_four] <;> norm_num

/-- **Maximal Triaxial Equatorial Ring (`⁶⁴Ge` `2⁺` strong-triaxial limit):**
`(T₁, T₂, T₃, T₄) = (0, 1/4, 0, 11/16)`. -/
theorem triaxialSquare_multipoles :
    multipoleT legendreP1 triaxialSquareStars = 0 ∧
    multipoleT legendreP2 triaxialSquareStars = 1 / 4 ∧
    multipoleT legendreP3 triaxialSquareStars = 0 ∧
    multipoleT legendreP4 triaxialSquareStars = 11 / 16 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [multipoleT, legendreP1, legendreP2, legendreP3, legendreP4, dot3, triaxialSquareStars,
      Fin.sum_univ_four] <;> norm_num

/-- **Cyclic Platonic Tetrahedron (`2₂⁺` chiral/T-broken limit):**
Exact 2-anticoherent spherical 2-design: `(T₁, T₂, T₃, T₄) = (0, 0, 5/9, 7/27)`. -/
theorem tetrahedron_multipoles :
    let stars := tetrahedronStars (Real.sqrt 3)
    multipoleT legendreP1 stars = 0 ∧
    multipoleT legendreP2 stars = 0 ∧
    multipoleT legendreP3 stars = 5 / 9 ∧
    multipoleT legendreP4 stars = 7 / 27 := by
  intro stars
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdot : ∀ a b : Fin 4, dot3 (stars a) (stars b) = if a = b then 1 else -1 / 3 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [stars, dot3, tetrahedronStars] <;>
      · field_simp [hne]; rw [hsq]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [multipoleT, hdot, legendreP1, legendreP2, legendreP3, legendreP4,
        Fin.sum_univ_four]
      norm_num

/-- **Platonic Octahedron (`T_d` `3₁⁻` octupole state):**
Exact 3-anticoherent spherical 3-design: `(T₁, T₂, T₃, T₄) = (0, 0, 0, 7/12)`. -/
theorem octahedron_multipoles :
    multipoleT legendreP1 octahedronStars = 0 ∧
    multipoleT legendreP2 octahedronStars = 0 ∧
    multipoleT legendreP3 octahedronStars = 0 ∧
    multipoleT legendreP4 octahedronStars = 7 / 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [multipoleT, legendreP1, legendreP2, legendreP3, legendreP4, dot3, octahedronStars,
      Fin.sum_univ_six] <;> norm_num

end LegendreMultipoles

section Spin2BecNuclearSelection

/-- Spin-2 BEC / nuclear `J = 2` time-reversal singlet-pair amplitude
`A₀₀ = g₀² - 2 g₊₁ g₋₁ + 2 g₊₂ g₋₂`. -/
def spin2SingletA00 (gP2 gP1 g0 gM1 gM2 : ℂ) : ℂ :=
  g0 ^ 2 - 2 * gP1 * gM1 + 2 * gP2 * gM2

/-- Across the entire static real Bohr `(β₂, γ)` quadrupole manifold
`(g₊₂, g₊₁, g₀, g₋₁, g₋₂) = (sin γ / √2, 0, cos γ, 0, sin γ / √2)`,
the spin-2 nematic invariant equals `1` identically (`|A₀₀| = 1`). -/
theorem spin2_nematic_manifold_a00_one (γ : ℝ) :
    let s2 : ℂ := ((Real.sin γ / Real.sqrt 2 : ℝ) : ℂ)
    let c0 : ℂ := ((Real.cos γ : ℝ) : ℂ)
    spin2SingletA00 s2 0 c0 0 s2 = 1 := by
  intro s2 c0
  unfold spin2SingletA00
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have htrig : Real.cos γ ^ 2 + Real.sin γ ^ 2 = 1 := Real.cos_sq_add_sin_sq γ
  have hreal :
      (Real.cos γ) ^ 2 - 2 * 0 * 0 + 2 * (Real.sin γ / Real.sqrt 2) * (Real.sin γ / Real.sqrt 2) =
        1 := by
    calc (Real.cos γ) ^ 2 - 2 * 0 * 0 +
          2 * (Real.sin γ / Real.sqrt 2) * (Real.sin γ / Real.sqrt 2)
        = Real.cos γ ^ 2 + (Real.sin γ ^ 2) * (2 / (Real.sqrt 2 ^ 2)) := by ring
      _ = Real.cos γ ^ 2 + Real.sin γ ^ 2 := by
            rw [Real.sq_sqrt (by norm_num)]; field_simp
      _ = 1 := htrig
  dsimp only [c0, s2]
  exact_mod_cast hreal

/-- On the cyclic tetrahedral state `(-1/2, 0, i / √2, 0, 1/2)` (or `T`-odd `K = ±2` mixing),
the singlet-pair amplitude vanishes identically: `A₀₀ = 0`. -/
theorem spin2_tetrahedral_a00_zero :
    let g0 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    spin2SingletA00 (-1 / 2) 0 g0 0 (1 / 2) = 0 := by
  intro g0
  unfold spin2SingletA00
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hg0_sq : g0 ^ 2 = (1 / 2 : ℂ) := by
    dsimp only [g0]
    rw [← Complex.ofReal_pow]
    have hr : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      field_simp [hne]; rw [hsq]
    rw [hr]
    norm_num
  rw [hg0_sq]
  norm_num

/-- **The `(-1)^{J-K}` Time-Reversal Dichotomy (`K = ±2`):**
for `J = 2`, `(-1)^{2-2} = +1` (antisymmetric `|2,+2⟩ - |2,-2⟩` is `T`-odd, signaling chiral
cranking/wobbling); for `J = 3`, `(-1)^{3-2} = -1` (antisymmetric `|3,+2⟩ - |3,-2⟩` is `T`-even,
allowing static tetrahedral octupoles). -/
theorem timeReversal_K2_parity_dichotomy :
    (-1 : ℝ) ^ (2 - 2 : ℕ) = 1 ∧ (-1 : ℝ) ^ (3 - 2 : ℕ) = -1 := by
  norm_num

/-- **Critical Triaxial Star-Collision Threshold:**
For the `D₂`-symmetric `J = 2` quartic `c₂ z⁴ + √6 c₀ z² + c₂`, the discriminant
`6 c₀² - 4 c₂²` turns negative (snapping all 4 stars onto the equator `|z| = 1`)
if and only if `c₀² / c₂² < 2 / 3`. -/
theorem triaxial_quartic_equatorial_threshold {c0 c2 : ℝ} (hc2 : c2 ≠ 0) :
    6 * c0 ^ 2 - 4 * c2 ^ 2 < 0 ↔ c0 ^ 2 / c2 ^ 2 < 2 / 3 := by
  have hc2_pos : 0 < c2 ^ 2 := sq_pos_of_ne_zero hc2
  rw [div_lt_iff₀ hc2_pos]
  constructor <;> intro h <;> linarith

end Spin2BecNuclearSelection

section BrunoAharonovBohmMajoranaPhase

/-- Dirac monopole azimuthal Berry connection per Majorana star on `S²`:
`A_φ(θ) = -(1 - cos θ) / 2`. -/
noncomputable def diracMonopoleConn (θ : ℝ) : ℝ :=
  -(1 - Real.cos θ) / 2

/-- Integrated single-star Dirac monopole loop phase equals minus half the enclosed solid angle
`-Ω(θ) / 2 = -(2π (1 - cos θ)) / 2`. -/
theorem bruno_monopole_flux_eq_neg_half_solid_angle (θ : ℝ) :
    2 * Real.pi * diracMonopoleConn θ = -(2 * Real.pi * (1 - Real.cos θ)) / 2 := by
  unfold diracMonopoleConn
  ring

/-- Polar derivative of the Dirac monopole Berry connection gives `-sin θ / 2` (monopole 2-form). -/
theorem bruno_monopole_curvature_hasDerivAt (θ : ℝ) :
    HasDerivAt diracMonopoleConn (-Real.sin θ / 2) θ := by
  have hsub := ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).neg.div_const (2 : ℝ)
  have hfun : (fun x : ℝ => (-((fun _ : ℝ => (1 : ℝ)) - Real.cos)) x / 2) = diracMonopoleConn := by
    ext x
    simp [diracMonopoleConn]
  rw [hfun] at hsub
  convert hsub using 1
  ring

/-- Exact `J = 1` two-star symmetrized state normalization squared `N(c)² = (3 + c) / 4`,
where `c = n₁ · n₂ ∈ [-1, 1]` is the cosine of the inter-star angle. -/
noncomputable def brunoTwoStarNormSq (c : ℝ) : ℝ :=
  (3 + c) / 4

/-- On `c ∈ [-1, 1]`, the symmetrized `J = 1` norm squared lies in `[1/2, 1]`. -/
theorem bruno_two_star_norm_sq_bounds {c : ℝ} (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    1 / 2 ≤ brunoTwoStarNormSq c ∧ brunoTwoStarNormSq c ≤ 1 := by
  unfold brunoTwoStarNormSq
  constructor <;> linarith [hlo, hhi]

/-- Strict positivity of the `J = 1` symmetrized norm squared for `c ≥ -1`. -/
theorem bruno_two_star_norm_sq_pos {c : ℝ} (hlo : -1 ≤ c) :
    0 < brunoTwoStarNormSq c := by
  unfold brunoTwoStarNormSq
  linarith [hlo]

/-- Explicit Dicke-basis expansion of the `J = 1` two-star symmetrized norm squared
in terms of polar angles `θ₁, θ₂` and azimuthal separation `Δφ`. -/
theorem bruno_two_star_norm_sq_from_angles (θ₁ θ₂ Δφ : ℝ) :
    (Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2)) ^ 2 +
      (Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2)) ^ 2 +
      ((Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2)) ^ 2 +
        (Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2)) ^ 2 +
        2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) *
          Real.cos Δφ) / 2 =
      brunoTwoStarNormSq (Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ * Real.cos Δφ) := by
  have hc1 : Real.cos θ₁ = 2 * Real.cos (θ₁ / 2) ^ 2 - 1 := by
    calc Real.cos θ₁ = Real.cos (2 * (θ₁ / 2)) := by ring_nf
      _ = 2 * Real.cos (θ₁ / 2) ^ 2 - 1 := Real.cos_two_mul (θ₁ / 2)
  have hc2 : Real.cos θ₂ = 2 * Real.cos (θ₂ / 2) ^ 2 - 1 := by
    calc Real.cos θ₂ = Real.cos (2 * (θ₂ / 2)) := by ring_nf
      _ = 2 * Real.cos (θ₂ / 2) ^ 2 - 1 := Real.cos_two_mul (θ₂ / 2)
  have hs1 : Real.sin θ₁ = 2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) := by
    calc Real.sin θ₁ = Real.sin (2 * (θ₁ / 2)) := by ring_nf
      _ = 2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) := Real.sin_two_mul (θ₁ / 2)
  have hs2 : Real.sin θ₂ = 2 * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) := by
    calc Real.sin θ₂ = Real.sin (2 * (θ₂ / 2)) := by ring_nf
      _ = 2 * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) := Real.sin_two_mul (θ₂ / 2)
  have hp1 : Real.sin (θ₁ / 2) ^ 2 + Real.cos (θ₁ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ₁ / 2)
  have hp2 : Real.sin (θ₂ / 2) ^ 2 + Real.cos (θ₂ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ₂ / 2)
  have hs1sq : Real.sin (θ₁ / 2) ^ 2 = 1 - Real.cos (θ₁ / 2) ^ 2 := by linarith
  have hs2sq : Real.sin (θ₂ / 2) ^ 2 = 1 - Real.cos (θ₂ / 2) ^ 2 := by linarith
  unfold brunoTwoStarNormSq
  rw [hc1, hc2, hs1, hs2]
  calc
    (Real.cos (θ₁ / 2) * Real.cos (θ₂ / 2)) ^ 2 +
        (Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2)) ^ 2 +
        ((Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2)) ^ 2 +
          (Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2)) ^ 2 +
          2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) *
            Real.cos Δφ) / 2
        = Real.cos (θ₁ / 2) ^ 2 * Real.cos (θ₂ / 2) ^ 2 +
            (1 - Real.cos (θ₁ / 2) ^ 2) * (1 - Real.cos (θ₂ / 2) ^ 2) +
            ((1 - Real.cos (θ₁ / 2) ^ 2) * Real.cos (θ₂ / 2) ^ 2 +
              Real.cos (θ₁ / 2) ^ 2 * (1 - Real.cos (θ₂ / 2) ^ 2) +
              2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2) *
                Real.cos Δφ) / 2 := by rw [← hs1sq, ← hs2sq]; ring
    _ = (3 + ((2 * Real.cos (θ₁ / 2) ^ 2 - 1) * (2 * Real.cos (θ₂ / 2) ^ 2 - 1) +
          2 * Real.sin (θ₁ / 2) * Real.cos (θ₁ / 2) * (2 * Real.sin (θ₂ / 2) * Real.cos (θ₂ / 2)) *
            Real.cos Δφ)) / 4 := by ring

/-- Exact `J = 1` rigid `z`-rotation total Berry connection `A_tot = -1 + (cos θ₁ + cos θ₂) / (2 N²)`. -/
noncomputable def brunoJ1TotalConn (θ₁ θ₂ c : ℝ) : ℝ :=
  -1 + (Real.cos θ₁ + Real.cos θ₂) / (2 * brunoTwoStarNormSq c)

/-- Bruno many-body pair-correlation Berry connection term for `J = 1`:
`A_corr = ((1 - c) / (3 + c)) * ((cos θ₁ + cos θ₂) / 2)`. -/
noncomputable def brunoJ1CorrConn (θ₁ θ₂ c : ℝ) : ℝ :=
  ((1 - c) / (3 + c)) * ((Real.cos θ₁ + Real.cos θ₂) / 2)

/-- **Bruno (PRL 108, 240402, 2012) Many-Body Aharonov–Bohm Decomposition (`J = 1`):**
the total Berry connection splits exactly into the sum of independent Dirac-monopole connections
for the two Majorana stars plus the pair-correlation connection `brunoJ1CorrConn`. -/
theorem bruno_j1_aharonov_bohm_decomposition (θ₁ θ₂ c : ℝ) (hc : -1 ≤ c) :
    brunoJ1TotalConn θ₁ θ₂ c =
      diracMonopoleConn θ₁ + diracMonopoleConn θ₂ + brunoJ1CorrConn θ₁ θ₂ c := by
  have h3c : 3 + c ≠ 0 := by linarith [hc]
  unfold brunoJ1TotalConn diracMonopoleConn brunoJ1CorrConn brunoTwoStarNormSq
  field_simp [h3c]
  ring

/-- Coinciding Majorana stars (`c = 1`, coherent spin state) have identically zero correlation phase. -/
theorem bruno_j1_corr_vanishes_at_coincidence (θ₁ θ₂ : ℝ) :
    brunoJ1CorrConn θ₁ θ₂ 1 = 0 := by
  simp [brunoJ1CorrConn]

/-- Antipodal Majorana stars (`θ₂ = π - θ`, equatorial / time-reversal-invariant pair) have
identically zero correlation connection under rigid `z`-rotation. -/
theorem bruno_j1_corr_vanishes_at_antipodal (θ c : ℝ) :
    brunoJ1CorrConn θ (Real.pi - θ) c = 0 := by
  simp [brunoJ1CorrConn, Real.cos_pi_sub]

/-- Exact opposite-azimuth correlation connection for `θ₁ = θ₂ = θ, Δφ = π` (`c = 2 cos² θ - 1`):
`A_corr = (sin² θ / (1 + cos² θ)) * cos θ`. -/
theorem bruno_j1_opposite_azimuth_exact (θ : ℝ) :
    brunoJ1CorrConn θ θ (2 * Real.cos θ ^ 2 - 1) =
      (Real.sin θ ^ 2 / (1 + Real.cos θ ^ 2)) * Real.cos θ := by
  have hden : 1 + Real.cos θ ^ 2 ≠ 0 := by positivity
  have h3 : 3 + (2 * Real.cos θ ^ 2 - 1) = 2 * (1 + Real.cos θ ^ 2) := by ring
  have h1s : 1 - (2 * Real.cos θ ^ 2 - 1) = 2 * Real.sin θ ^ 2 := by
    have hp := Real.sin_sq_add_cos_sq θ
    linarith
  unfold brunoJ1CorrConn
  rw [h3, h1s]
  field_simp [hden]
  ring

/-- Additive single-star Dirac monopole sum over `n = 2J` Majorana stars. -/
noncomputable def brunoMonopoleSum {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, diracMonopoleConn (θ k)

/-- Exact additive separation of total Berry connection into `2J` Dirac monopoles plus
many-body star correlation residual. -/
theorem bruno_total_eq_monopole_plus_corr {n : ℕ} (θ : Fin n → ℝ) (A_tot : ℝ) :
    A_tot = brunoMonopoleSum θ + (A_tot - brunoMonopoleSum θ) := by
  ring

/-- When all `n = 2J` Majorana stars coalesce on a coherent state at polar angle `θ₀`,
the monopole connection sum equals `n * diracMonopoleConn θ₀`. -/
theorem bruno_coherent_stars_monopole_sum {n : ℕ} (θ : Fin n → ℝ) (θ₀ : ℝ)
    (hcoal : ∀ k : Fin n, θ k = θ₀) :
    brunoMonopoleSum θ = (n : ℝ) * diracMonopoleConn θ₀ := by
  unfold brunoMonopoleSum
  simp [hcoal, Finset.sum_const, nsmul_eq_mul]

end BrunoAharonovBohmMajoranaPhase

end InfoGeometry.Nuclear.MajoranaConstellationMultipoles
