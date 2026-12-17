/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.ChiralKreinIsotropyObstruction
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Twin-Waves Krein Pairing, Observer Metric `G = η J`, Metriplectic Loxodromic Tangents, and `SL(2, ℂ)` Cartan Torus

This module unifies four cross-cutting structures across `InfoGeometry`:

1. **Lane 1 — Twin-Waves Krein Pairing, Observer Metric, & Cross-Sheet Mass Coupling (`[StarRing A]`)**:
   - Reuses `ChiralKreinIsotropyObstruction.kreinAdj` to prove `star (pL * x) * η * (pL * y) = 0`
     and `star (pR * x) * η * (pR * y) = 0`: every pure-chirality wave packet is strictly
     Krein-isotropic (zero Lorentz scalar norm on its own).
   - `twin_wave_krein_decomp`: the entire Krein scalar pairing `star x * η * y` lives purely in
     cross-sheet `(pL ↔ pR)` twin interference, while diagonal operators vanish on pure sheets
     (`chiral_diag_operator_krein_zero`) and cross-sheet mass operators `m * η` pair them
     (`chiral_mass_coupling_krein_nonzero`).
   - Passing to an observer Hilbert metric `observerMetric η J = η * J` with `J = η` yields the
     positive pairing `star x * x` (`observerMetric_pairing_self`).
2. **Lane 2 — Doubled-Real Krein Embedding `Φ(a, b) = !![a, -b; b, a]`**:
   - Commutant with `doubledJ` (`J² = -I`), exact multiplication homomorphism, idempotent
     equations `a² - b² = a`, `ab + ba = b`, and the exact twin-wave Halmos–Kato order parameter
     `(2 * a - 1)² = 1 - 4 * (star b * b)` when `star b = -b`.
3. **Lane 3 — Metriplectic Loxodromic Grassmannian Tangents**:
   - For any projector `R` (`R² = R`, `star R = R`), conservative elliptic bracket `[R, H_skew]`
     (`star H_skew = -H_skew`) and dissipative hyperbolic bracket `[R, [R, S]]` (`star S = S`)
     are individually self-adjoint Grassmannian tangents (`R * T + T * R = T`), and their
     sum `loxodromicTangent R H_skew S` gives the unified metriplectic loxodromic velocity.
4. **Lane 4 — `SL(2, ℂ)` Loxodromic Cartan Torus on `Herm(2, ℂ)`**:
   - `loxCartan χ θ = diag(exp((χ + iθ)/2), exp(-(χ + iθ)/2))` has determinant `1`, obeys the
     additive torus law `loxCartan χ₁ θ₁ * loxCartan χ₂ θ₂ = loxCartan (χ₁ + χ₂) (θ₁ + θ₂)`,
     and acts on `Herm(2, ℂ)` by simultaneous hyperbolic boost `e^{±χ}` on longitudinal
     lightcone components and elliptic rotation `e^{±iθ}` on transverse shear components.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge

open InfoGeometry.OperatorAlgebra.ChiralKreinIsotropyObstruction

noncomputable section

section TwinWavesKreinObserver

section ObserverMetric

variable {A : Type*} [Ring A]

/-- Observer positive-definite metric candidate `G = η * J` induced by fundamental symmetry `J`. -/
def observerMetric (η J : A) : A :=
  η * J

@[simp]
theorem observerMetric_self (η : A) (hη_sq : η * η = 1) :
    observerMetric η η = 1 :=
  hη_sq

end ObserverMetric

variable {A : Type*} [Ring A] [StarRing A]

theorem observerMetric_pairing_self (η x : A) (hη_sq : η * η = 1) :
    star x * observerMetric η η * x = star x * x := by
  rw [observerMetric_self η hη_sq, mul_one]

/-- Left-multiply identity converting `kreinAdj η x * y` into `star x * η * y`. -/
private theorem mul_kreinAdj_left (η x y : A) (hη_sq : η * η = 1) :
    η * (kreinAdj η x * y) = star x * η * y := by
  unfold kreinAdj
  calc
    η * (η * star x * η * y) = (η * η) * star x * η * y := by noncomm_ring
    _ = star x * η * y := by rw [hη_sq, one_mul]

/-- Any two left-sheet states have identically zero Krein pairing `star (pL * x) * η * (pL * y) = 0`. -/
theorem twin_wave_left_sheet_null (η pL pR x y : A)
    (hη_sq : η * η = 1) (hRL : pR * pL = 0) (hswap : kreinAdj η pL = pR) :
    star (pL * x) * η * (pL * y) = 0 := by
  have h := chiral_left_sheet_isotropic η pL pR x y hη_sq hRL hswap
  rw [← mul_kreinAdj_left η (pL * x) (pL * y) hη_sq, h, mul_zero]

/-- Any two right-sheet states have identically zero Krein pairing `star (pR * x) * η * (pR * y) = 0`. -/
theorem twin_wave_right_sheet_null (η pL pR x y : A)
    (hη_sq : η * η = 1) (hη_sa : star η = η)
    (hLR : pL * pR = 0) (hswap : kreinAdj η pL = pR) :
    star (pR * x) * η * (pR * y) = 0 := by
  have h := chiral_right_sheet_isotropic η pL pR x y hη_sq hη_sa hLR hswap
  rw [← mul_kreinAdj_left η (pR * x) (pR * y) hη_sq, h, mul_zero]

/-- An isolated left-chiral state (`pL * x = x`) has zero Krein norm `star x * η * x = 0`. -/
theorem chiral_sheet_krein_null_left (η pL pR x : A)
    (hη_sq : η * η = 1) (hRL : pR * pL = 0) (hswap : kreinAdj η pL = pR)
    (hx : pL * x = x) :
    star x * η * x = 0 := by
  simpa [hx] using twin_wave_left_sheet_null η pL pR x x hη_sq hRL hswap

/-- An isolated right-chiral state (`pR * x = x`) has zero Krein norm `star x * η * x = 0`. -/
theorem chiral_sheet_krein_null_right (η pL pR x : A)
    (hη_sq : η * η = 1) (hη_sa : star η = η)
    (hLR : pL * pR = 0) (hswap : kreinAdj η pL = pR) (hx : pR * x = x) :
    star x * η * x = 0 := by
  simpa [hx] using twin_wave_right_sheet_null η pL pR x x hη_sq hη_sa hLR hswap

/-- Full Krein scalar pairing decomposes strictly into cross-twin interference `(pL ↔ pR)`. -/
theorem twin_wave_krein_decomp (η pL pR x y : A)
    (hη_sq : η * η = 1) (hη_sa : star η = η)
    (hsum : pL + pR = 1) (hLR : pL * pR = 0) (hRL : pR * pL = 0)
    (hswap : kreinAdj η pL = pR) :
    star x * η * y =
      star (pL * x) * η * (pR * y) + star (pR * x) * η * (pL * y) := by
  have h := chiral_krein_pairing_purely_cross_sheet η pL pR x y hη_sq hη_sa hsum hLR hRL hswap
  have hlhs := mul_kreinAdj_left η x y hη_sq
  have hr1 := mul_kreinAdj_left η (pL * x) (pR * y) hη_sq
  have hr2 := mul_kreinAdj_left η (pR * x) (pL * y) hη_sq
  calc
    star x * η * y = η * (kreinAdj η x * y) := hlhs.symm
    _ = η * (kreinAdj η (pL * x) * (pR * y) + kreinAdj η (pR * x) * (pL * y)) := by rw [h]
    _ = η * (kreinAdj η (pL * x) * (pR * y)) + η * (kreinAdj η (pR * x) * (pL * y)) :=
          mul_add _ _ _
    _ = star (pL * x) * η * (pR * y) + star (pR * x) * η * (pL * y) := by rw [hr1, hr2]

/-- Chiral-block-diagonal operators `(pL d pL + pR d pR)` have vanishing expectation value on any
    pure left-sheet state `pL * x = x`. -/
theorem chiral_diag_operator_krein_zero (η pL pR d x : A)
    (hη_sq : η * η = 1) (hRL : pR * pL = 0)
    (hswap : kreinAdj η pL = pR) (hx : pL * x = x) :
    star x * η * ((pL * d * pL + pR * d * pR) * x) = 0 := by
  have hR_zero : pR * x = 0 := by
    calc
      pR * x = pR * (pL * x) := by rw [hx]
      _ = (pR * pL) * x := by noncomm_ring
      _ = 0 := by rw [hRL, zero_mul]
  have hop : (pL * d * pL + pR * d * pR) * x = pL * (d * x) := by
    calc
      (pL * d * pL + pR * d * pR) * x
        = pL * d * (pL * x) + pR * d * (pR * x) := by noncomm_ring
      _ = pL * (d * x) := by rw [hx, hR_zero, mul_zero, add_zero]; noncomm_ring
  rw [hop]
  simpa [hx] using twin_wave_left_sheet_null η pL pR x (d * x) hη_sq hRL hswap

/-- Cross-sheet mass coupling `m * η` (with `η * m = m * η`) restores a nonzero Hilbert-like
    pairing `star x * m * x` from the Krein inner product. -/
theorem chiral_mass_coupling_krein_nonzero (η m x : A)
    (hη_sq : η * η = 1) (hm : η * m = m * η) :
    star x * η * ((m * η) * x) = star x * m * x := by
  calc
    star x * η * ((m * η) * x)
      = star x * ((η * m) * η) * x := by noncomm_ring
    _ = star x * (m * (η * η)) * x := by rw [hm]; noncomm_ring
    _ = star x * m * x := by rw [hη_sq, mul_one]

end TwinWavesKreinObserver

section DoubledRealKreinEmbedding

variable {A : Type*} [Ring A]

/-- Doubled-real `2×2` block matrix representation `Φ(a, b) = [[a, -b], [b, a]]`. -/
def doubledReal (a b : A) : Matrix (Fin 2) (Fin 2) A :=
  !![a, -b; b, a]

/-- Canonical complex structure `J = [[0, -1], [1, 0]]` on the doubled-real carrier. -/
def doubledJ : Matrix (Fin 2) (Fin 2) A :=
  !![0, -1; 1, 0]

theorem doubledJ_sq :
    (doubledJ : Matrix (Fin 2) (Fin 2) A) * doubledJ = -(1 : Matrix (Fin 2) (Fin 2) A) := by
  ext i j
  match i, j with
  | 0, 0 => simp [doubledJ, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [doubledJ, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [doubledJ, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [doubledJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem doubledReal_comm_J (a b : A) :
    doubledReal a b * doubledJ = doubledJ * doubledReal a b := by
  ext i j
  match i, j with
  | 0, 0 => simp [doubledReal, doubledJ, Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [doubledReal, doubledJ, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 => simp [doubledReal, doubledJ, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 => simp [doubledReal, doubledJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem doubledReal_mul (a₁ b₁ a₂ b₂ : A) :
    doubledReal a₁ b₁ * doubledReal a₂ b₂ =
      doubledReal (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  ext i j
  match i, j with
  | 0, 0 =>
      simp [doubledReal, Matrix.mul_apply, Fin.sum_univ_two]
      noncomm_ring
  | 0, 1 =>
      simp [doubledReal, Matrix.mul_apply, Fin.sum_univ_two]
      abel
  | 1, 0 =>
      simp [doubledReal, Matrix.mul_apply, Fin.sum_univ_two]
      abel
  | 1, 1 =>
      simp [doubledReal, Matrix.mul_apply, Fin.sum_univ_two]
      noncomm_ring

theorem doubledReal_idempotent_re {a b : A}
    (h : doubledReal a b * doubledReal a b = doubledReal a b) :
    a * a - b * b = a := by
  have h00 := congr_fun (congr_fun h 0) 0
  have hm := congr_fun (congr_fun (doubledReal_mul a b a b) 0) 0
  simpa [doubledReal] using hm.symm.trans h00

theorem doubledReal_idempotent_im {a b : A}
    (h : doubledReal a b * doubledReal a b = doubledReal a b) :
    b * a + a * b = b := by
  have h10 := congr_fun (congr_fun h 1) 0
  have hm := congr_fun (congr_fun (doubledReal_mul a b a b) 1) 0
  have heq : a * b + b * a = b := by
    simpa [doubledReal] using hm.symm.trans h10
  simpa [add_comm] using heq

/-- **Exact Twin-Wave Halmos–Kato Order Parameter Identity**:
    From `a² - b² = a` and skew-symmetry `star b = -b`,
    `(2 a - 1)² = 1 - 4 (b* b)`. -/
theorem twin_wave_upsilon_eq_one_sub_four_BstarB [StarRing A] {a b : A}
    (hre : a * a - b * b = a) (hb : star b = -b) :
    (2 * a - 1) * (2 * a - 1) = 1 - 4 * (star b * b) := by
  have ha2 : a * a = a + b * b := eq_add_of_sub_eq hre
  have hbb : b * b = -(star b * b) := by
    rw [hb, neg_mul, neg_neg]
  calc
    (2 * a - 1) * (2 * a - 1)
      = 4 * (a * a) - 4 * a + 1 := by noncomm_ring
    _ = 4 * (a + b * b) - 4 * a + 1 := by rw [ha2]
    _ = 4 * (b * b) + 1 := by noncomm_ring
    _ = 1 - 4 * (star b * b) := by rw [hbb]; noncomm_ring

theorem doubledReal_upsilon_eq_one_sub_four_BstarB [StarRing A] {a b : A}
    (h : doubledReal a b * doubledReal a b = doubledReal a b) (hb : star b = -b) :
    (2 * a - 1) * (2 * a - 1) = 1 - 4 * (star b * b) :=
  twin_wave_upsilon_eq_one_sub_four_BstarB (doubledReal_idempotent_re h) hb

end DoubledRealKreinEmbedding

section MetriplecticLoxodromic

variable {A : Type*} [Ring A]

/-- Conservative Hamiltonian Grassmannian tangent `[R, H_skew]` (`H_skew* = -H_skew`). -/
def ellipticTangent (R H_skew : A) : A :=
  R * H_skew - H_skew * R

/-- Dissipative Jordan-metric Grassmannian tangent `[R, [R, S]]` (`S* = S`). -/
def hyperbolicTangent (R S : A) : A :=
  R * (R * S - S * R) - (R * S - S * R) * R

/-- Combined metriplectic loxodromic Grassmannian velocity `[R, H_skew] + [R, [R, S]]`. -/
def loxodromicTangent (R H_skew S : A) : A :=
  ellipticTangent R H_skew + hyperbolicTangent R S

theorem ellipticTangent_selfAdjoint [StarRing A] (R H_skew : A)
    (hR_sa : star R = R) (hH : star H_skew = -H_skew) :
    star (ellipticTangent R H_skew) = ellipticTangent R H_skew := by
  unfold ellipticTangent
  rw [star_sub, star_mul, star_mul, hR_sa, hH]
  noncomm_ring

theorem hyperbolicTangent_eq_offDiag (R S : A) (hR_sq : R * R = R) :
    hyperbolicTangent R S = R * S * (1 - R) + (1 - R) * S * R := by
  unfold hyperbolicTangent
  calc
    R * (R * S - S * R) - (R * S - S * R) * R
      = (R * R) * S - R * S * R - R * S * R + S * (R * R) := by noncomm_ring
    _ = R * S - R * S * R - R * S * R + S * R := by rw [hR_sq]
    _ = R * S * (1 - R) + (1 - R) * S * R := by noncomm_ring

theorem hyperbolicTangent_selfAdjoint [StarRing A] (R S : A)
    (hR_sq : R * R = R) (hR_sa : star R = R) (hS : star S = S) :
    star (hyperbolicTangent R S) = hyperbolicTangent R S := by
  rw [hyperbolicTangent_eq_offDiag R S hR_sq]
  rw [star_add, star_mul, star_mul, star_mul, star_mul, star_sub, star_one, hR_sa, hS]
  noncomm_ring

theorem ellipticTangent_tangent (R H_skew : A) (hR_sq : R * R = R) :
    R * ellipticTangent R H_skew + ellipticTangent R H_skew * R =
      ellipticTangent R H_skew := by
  unfold ellipticTangent
  calc
    R * (R * H_skew - H_skew * R) + (R * H_skew - H_skew * R) * R
      = (R * R) * H_skew - H_skew * (R * R) := by noncomm_ring
    _ = R * H_skew - H_skew * R := by rw [hR_sq]

theorem hyperbolicTangent_tangent (R S : A) (hR_sq : R * R = R) :
    R * hyperbolicTangent R S + hyperbolicTangent R S * R =
      hyperbolicTangent R S := by
  rw [hyperbolicTangent_eq_offDiag R S hR_sq]
  calc
    R * (R * S * (1 - R) + (1 - R) * S * R) +
        (R * S * (1 - R) + (1 - R) * S * R) * R
      = (R * R) * S * (1 - R) + (R - R * R) * S * R +
          R * S * (R - R * R) + (1 - R) * S * (R * R) := by noncomm_ring
    _ = R * S * (1 - R) + (1 - R) * S * R := by rw [hR_sq]; noncomm_ring

theorem loxodromicTangent_selfAdjoint [StarRing A] (R H_skew S : A)
    (hR_sq : R * R = R) (hR_sa : star R = R)
    (hH : star H_skew = -H_skew) (hS : star S = S) :
    star (loxodromicTangent R H_skew S) = loxodromicTangent R H_skew S := by
  unfold loxodromicTangent
  rw [star_add, ellipticTangent_selfAdjoint R H_skew hR_sa hH,
    hyperbolicTangent_selfAdjoint R S hR_sq hR_sa hS]

theorem loxodromicTangent_tangent (R H_skew S : A) (hR_sq : R * R = R) :
    R * loxodromicTangent R H_skew S + loxodromicTangent R H_skew S * R =
      loxodromicTangent R H_skew S := by
  unfold loxodromicTangent
  calc
    R * (ellipticTangent R H_skew + hyperbolicTangent R S) +
        (ellipticTangent R H_skew + hyperbolicTangent R S) * R
      = (R * ellipticTangent R H_skew + ellipticTangent R H_skew * R) +
          (R * hyperbolicTangent R S + hyperbolicTangent R S * R) := by noncomm_ring
    _ = ellipticTangent R H_skew + hyperbolicTangent R S := by
          rw [ellipticTangent_tangent R H_skew hR_sq, hyperbolicTangent_tangent R S hR_sq]

end MetriplecticLoxodromic

section LoxodromicCartanTorus

/-- Complex `SL(2, ℂ)` loxodromic Cartan element `diag(exp((χ + iθ)/2), exp(-(χ + iθ)/2))`. -/
def loxCartan (χ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (((χ : ℂ) + Complex.I * (θ : ℂ)) / 2), 0;
     0, Complex.exp (-((χ : ℂ) + Complex.I * (θ : ℂ)) / 2)]

@[simp]
theorem loxCartan_det (χ θ : ℝ) : (loxCartan χ θ).det = 1 := by
  simp [loxCartan, Matrix.det_fin_two, ← Complex.exp_add]
  ring_nf
  simp

theorem loxCartan_mul (χ₁ θ₁ χ₂ θ₂ : ℝ) :
    loxCartan χ₁ θ₁ * loxCartan χ₂ θ₂ = loxCartan (χ₁ + χ₂) (θ₁ + θ₂) := by
  ext i j
  match i, j with
  | 0, 0 =>
      simp [loxCartan, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
      congr 1
      ring
  | 0, 1 =>
      simp [loxCartan, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 0 =>
      simp [loxCartan, Matrix.mul_apply, Fin.sum_univ_two]
  | 1, 1 =>
      simp [loxCartan, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
      congr 1
      ring

/-- Exact `SL(2, ℂ)` loxodromic action on Hermitian lightcone-screen matrices `Herm(2, ℂ)`:
    boosts longitudinal components by `e^{±χ}` while rotating transverse components by `e^{±iθ}`. -/
theorem loxCartan_conj_action (χ θ vPlus vMinus : ℝ) (vPerp : ℂ) :
    let V : Matrix (Fin 2) (Fin 2) ℂ := !![(vPlus : ℂ), vPerp; star vPerp, (vMinus : ℂ)]
    loxCartan χ θ * V * (loxCartan χ θ).conjTranspose =
      !![Complex.exp (χ : ℂ) * (vPlus : ℂ), Complex.exp (Complex.I * (θ : ℂ)) * vPerp;
         Complex.exp (-Complex.I * (θ : ℂ)) * star vPerp, Complex.exp (-(χ : ℂ)) * (vMinus : ℂ)] := by
  intro V
  have hstar1 : star (Complex.exp (((χ : ℂ) + Complex.I * (θ : ℂ)) / 2)) =
      Complex.exp (((χ : ℂ) - Complex.I * (θ : ℂ)) / 2) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hstar2 : star (Complex.exp (-((χ : ℂ) + Complex.I * (θ : ℂ)) / 2)) =
      Complex.exp (-((χ : ℂ) - Complex.I * (θ : ℂ)) / 2) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_div₀, map_neg, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  ext i j
  match i, j with
  | 0, 0 =>
      simp only [loxCartan, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        star_zero, zero_mul, mul_zero, add_zero, hstar1]
      rw [mul_right_comm, ← Complex.exp_add]
      congr 2
      ring
  | 0, 1 =>
      simp only [loxCartan, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        star_zero, zero_mul, mul_zero, add_zero, zero_add, hstar2]
      rw [mul_right_comm, ← Complex.exp_add]
      congr 2
      ring
  | 1, 0 =>
      simp only [loxCartan, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        star_zero, zero_mul, mul_zero, add_zero, zero_add, hstar1]
      rw [mul_right_comm, ← Complex.exp_add]
      congr 2
      ring
  | 1, 1 =>
      simp only [loxCartan, V, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        star_zero, zero_mul, mul_zero, zero_add, hstar2]
      rw [mul_right_comm, ← Complex.exp_add]
      congr 2
      ring

theorem loxCartan_conj_det (χ θ : ℝ) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (loxCartan χ θ * V * (loxCartan χ θ).conjTranspose).det = V.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, loxCartan_det, star_one,
    one_mul, mul_one]

end LoxodromicCartanTorus

end

end InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge
