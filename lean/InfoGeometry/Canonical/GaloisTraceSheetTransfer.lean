/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ERHArithmeticTensor.NumberFieldLogProductAndAsymptotics
import InfoGeometry.Canonical.CharacteristicSpectralCover
import InfoGeometry.Canonical.EquivariantSpectralCover
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.GaloisTraceSheetTransfer

open InfoGeometry.Canonical.EquivariantSpectralCover
open InfoGeometry.Canonical.CharacteristicSpectralCover

/-! ## 1. Exact `ℚ(√2)` Two-Face Algebra & Galois Trace Transfer -/

/-- Exact element `a + b√2 ∈ ℚ(√2)`. -/
@[ext]
structure QSqrt2 where
  a : ℚ
  b : ℚ
deriving DecidableEq

namespace QSqrt2

instance : Zero QSqrt2 := ⟨⟨0, 0⟩⟩
instance : One QSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg QSqrt2 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub QSqrt2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul QSqrt2 := ⟨fun x y => ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩

@[simp] lemma zero_a : (0 : QSqrt2).a = 0 := rfl
@[simp] lemma zero_b : (0 : QSqrt2).b = 0 := rfl
@[simp] lemma one_a : (1 : QSqrt2).a = 1 := rfl
@[simp] lemma one_b : (1 : QSqrt2).b = 0 := rfl
@[simp] lemma add_a (x y : QSqrt2) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : QSqrt2) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : QSqrt2) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : QSqrt2) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : QSqrt2) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : QSqrt2) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : QSqrt2) : (x * y).a = x.a * y.a + 2 * x.b * y.b := rfl
@[simp] lemma mul_b (x y : QSqrt2) : (x * y).b = x.a * y.b + x.b * y.a := rfl

instance : CommRing QSqrt2 where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

/-- Galois conjugation `a + b√2 ↦ a - b√2`. -/
def conj (x : QSqrt2) : QSqrt2 := ⟨x.a, -x.b⟩

/-- Field trace `Tr_{ℚ(√2)/ℚ}(a + b√2) = 2a`. -/
def tr (x : QSqrt2) : ℚ := 2 * x.a

/-- Field norm `N_{ℚ(√2)/ℚ}(a + b√2) = a² - 2b²`. -/
def nm (x : QSqrt2) : ℚ := x.a ^ 2 - 2 * x.b ^ 2

/-- Front real embedding `a + b√2`. -/
def facePos : QSqrt2 →+* ℝ where
  toFun x := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_b, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (-(x.b : ℝ) * (y.b : ℝ)) * hsq
  map_zero' := by simp
  map_add' x y := by
    simp only [add_a, add_b, Rat.cast_add]
    ring

/-- Back real embedding `a - b√2`. -/
def faceNeg : QSqrt2 →+* ℝ where
  toFun x := (x.a : ℝ) - (x.b : ℝ) * Real.sqrt 2
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_b, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (-(x.b : ℝ) * (y.b : ℝ)) * hsq
  map_zero' := by simp
  map_add' x y := by
    simp only [add_a, add_b, Rat.cast_add]
    ring

theorem faceNeg_eq_facePos_conj (x : QSqrt2) : faceNeg x = facePos (conj x) := by
  simp [faceNeg, facePos, conj]
  ring

theorem face_sum_eq_tr (x : QSqrt2) : facePos x + faceNeg x = (tr x : ℝ) := by
  simp [facePos, faceNeg, tr]
  ring

theorem face_prod_eq_nm (x : QSqrt2) : facePos x * faceNeg x = (nm x : ℝ) := by
  simp only [facePos, faceNeg, nm, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

/-- Fundamental Pell unit `u = 3 - 2√2`. -/
def pellU : QSqrt2 := ⟨3, -2⟩

theorem pellU_nm : nm pellU = 1 := by norm_num [nm, pellU]
theorem pellU_tr : tr pellU = 6 := by norm_num [tr, pellU]

theorem sqrt2_bounds : (1414 : ℝ) / 1000 < Real.sqrt 2 ∧ Real.sqrt 2 < (1415 : ℝ) / 1000 := by
  constructor
  · have : ((1414 : ℝ) / 1000) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · have : 2 < ((1415 : ℝ) / 1000) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem pellU_face_bounds :
    0 < facePos pellU ∧ facePos pellU < 1 / 5 ∧
    4 < faceNeg pellU ∧ faceNeg pellU < 8 := by
  obtain ⟨hlo, hhi⟩ := sqrt2_bounds
  simp only [facePos, faceNeg, pellU, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem pellU_pow4_exact : pellU ^ 4 = ⟨577, -408⟩ := by
  ext <;> norm_num [pellU, pow_succ]

theorem pellU_pow4_tr : tr (pellU ^ 4) = 1154 := by
  rw [pellU_pow4_exact]; norm_num [tr]

theorem pellU_pow4_face_bounds :
    0 < facePos (pellU ^ 4) ∧ facePos (pellU ^ 4) < 1 / 1000 ∧
    1153 < faceNeg (pellU ^ 4) := by
  have hprod : facePos (pellU ^ 4) * faceNeg (pellU ^ 4) = 1 := by
    rw [face_prod_eq_nm, pellU_pow4_exact]
    norm_num [nm]
  have hsum : facePos (pellU ^ 4) + faceNeg (pellU ^ 4) = 1154 := by
    rw [face_sum_eq_tr, pellU_pow4_tr]; norm_num
  have hpos_neg : 0 < faceNeg (pellU ^ 4) := by
    rw [map_pow]
    exact pow_pos (lt_trans (by norm_num : (0 : ℝ) < 4) pellU_face_bounds.2.2.1) 4
  have hpos_pos : 0 < facePos (pellU ^ 4) := by
    rw [map_pow]
    exact pow_pos pellU_face_bounds.1 4
  have hgt256 : (256 : ℝ) < faceNeg (pellU ^ 4) := by
    rw [map_pow]
    have h4 : (4 : ℝ) ^ 4 < faceNeg pellU ^ 4 :=
      pow_lt_pow_left₀ pellU_face_bounds.2.2.1 (by norm_num) (by norm_num)
    linarith [h4]
  have hlt1 : facePos (pellU ^ 4) < 1 := by
    nlinarith [hprod, hgt256, hpos_pos]
  have hbig : 1153 < faceNeg (pellU ^ 4) := by
    linarith [hsum, hlt1]
  have hsmall : facePos (pellU ^ 4) < 1 / 1000 := by
    nlinarith [hprod, hbig, hpos_pos]
  exact ⟨hpos_pos, hsmall, hbig⟩

/-- Entrywise Galois trace transfer identity for any indexed tensor `T : ι → QSqrt2`
and multiplier `lam : QSqrt2`. -/
theorem tensor_trace_transfer {ι : Type*} (lam : QSqrt2) (T : ι → QSqrt2) (i : ι) :
    (tr (lam * T i) : ℝ) = facePos lam * facePos (T i) + faceNeg lam * faceNeg (T i) := by
  rw [← face_sum_eq_tr, map_mul, map_mul]

/-- The transcript multiplier `λ = 1/2 + (7/20)√2`: near `1` on the front face
and near `0` on the back face. -/
def transcriptMul : QSqrt2 := ⟨1 / 2, 7 / 20⟩

theorem transcriptMul_bounds :
    |facePos transcriptMul - 1| < 1 / 100 ∧ |faceNeg transcriptMul| < 1 / 100 := by
  obtain ⟨hlo, hhi⟩ := sqrt2_bounds
  simp only [facePos, faceNeg, transcriptMul, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  push_cast
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- Exact two-error Galois trace decomposition identity:
isolates the front-face target `Y` as `Tr(λ T) - λ⁻ Z + L_err`. -/
theorem trace_two_face_decomp (lam T : QSqrt2) (Y Z ε₁ δ₁ δ₂ : ℝ)
    (hlam : facePos lam = 1 + ε₁)
    (hTpos : facePos T = Y + δ₁)
    (hTneg : faceNeg T = Z + δ₂) :
    Y = (tr (lam * T) : ℝ) - faceNeg lam * Z -
      (ε₁ * Y + (1 + ε₁) * δ₁ + faceNeg lam * δ₂) := by
  rw [← face_sum_eq_tr, map_mul, map_mul, hlam, hTpos, hTneg]
  ring

end QSqrt2

/-! ## 2. The `y² = x` Two-Sheet Polynomial Cover & Trace Recovery -/

/-- Normal-form polynomial `p₀(x) + y · p₁(x)` in `ℝ[x, y] / (y² - x)`. -/
structure SheetPoly where
  p0 : Polynomial ℝ
  p1 : Polynomial ℝ

/-! A concrete zero sheet supplies the finite-family base case without an
    axiom or an artificial scalar replacement. -/
def zeroSheetPoly : SheetPoly := { p0 := 0, p1 := 0 }

/-- Evaluate a `SheetPoly` on the sheet `(x, y)`. -/
def evalSheet (p : SheetPoly) (x y : ℝ) : ℝ :=
  p.p0.eval x + y * p.p1.eval x

/-- The two distinct real sheets `(±√x, 0)` over `x > 0` as an ordered
configuration in `EquivariantSpectralCover.Ordered (Fin 2) (ℝ × ℝ)`. -/
def sqrtSheetConfig (x : ℝ) (hx : 0 < x) : Ordered (Fin 2) (ℝ × ℝ) :=
  ⟨fun i => if i = 0 then (Real.sqrt x, 0) else (-Real.sqrt x, 0), by
    intro i j hij
    have hpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    fin_cases i <;> fin_cases j
    · rfl
    · have := congrArg Prod.fst hij
      norm_num at this
      linarith
    · have := congrArg Prod.fst hij
      norm_num at this
      linarith
    · rfl⟩

/-- Both points of `sqrtSheetConfig x hx` are exact roots of `Y² - x`
in the sense of `CharacteristicSpectralCover.root`. -/
theorem sqrtSheetConfig_are_roots (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    CharacteristicSpectralCover.root (Polynomial.X ^ 2 - Polynomial.C x)
      ((sqrtSheetConfig x hx).val i) := by
  unfold CharacteristicSpectralCover.root sqrtSheetConfig
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  fin_cases i <;>
    simp only [Fin.isValue, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
  · apply Complex.ext
    · simpa [pow_two] using sub_eq_zero.mpr hsq
    · simp [pow_two]
  · apply Complex.ext
    · simpa [pow_two] using sub_eq_zero.mpr hsq
    · simp [pow_two]

/-- Averaging the two sheets cancels the `y`-part and recovers `p₀(x)` exactly. -/
theorem sheet_trace_recovery (p : SheetPoly) (x : ℝ) :
    (evalSheet p x (Real.sqrt x) + evalSheet p x (-Real.sqrt x)) / 2 = p.p0.eval x := by
  unfold evalSheet
  ring

/-- Dividing the sheet difference by `2√x` recovers `p₁(x)` for all `x > 0`. -/
theorem sheet_diff_recovery (p : SheetPoly) {x : ℝ} (hx : 0 < x) :
    (evalSheet p x (Real.sqrt x) - evalSheet p x (-Real.sqrt x)) / (2 * Real.sqrt x) =
      p.p1.eval x := by
  unfold evalSheet
  have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hne]
  ring

/-- At the branch point `x = 0`, the two sheets collapse and only `p₀(0)` survives. -/
theorem sheet_branch_collapse (p : SheetPoly) :
    evalSheet p 0 0 = p.p0.eval 0 := by
  simp [evalSheet]

/-- Concrete transcript example: `y³ + 2xy + 5 ≡ 5 + 3x·y (mod y² - x)` evaluated at `x = 4`
gives `29` and `-19` on the two sheets `y = ±2`, with trace `5` and diff-quotient `12`. -/
theorem transcript_sheet_example :
    let p : SheetPoly := ⟨Polynomial.C 5, Polynomial.C 3 * Polynomial.X⟩
    evalSheet p 4 2 = 29 ∧
    evalSheet p 4 (-2) = -19 ∧
    (evalSheet p 4 (Real.sqrt 4) + evalSheet p 4 (-Real.sqrt 4)) / 2 = 5 ∧
    (evalSheet p 4 (Real.sqrt 4) - evalSheet p 4 (-Real.sqrt 4)) / (2 * Real.sqrt 4) = 12 := by
  intro p
  have hsqrt : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evalSheet, p]; norm_num
  · simp [evalSheet, p]; norm_num
  · rw [sheet_trace_recovery]; simp [p]
  · rw [sheet_diff_recovery p (by norm_num : (0 : ℝ) < 4)]; simp [p]; norm_num

end InfoGeometry.Canonical.GaloisTraceSheetTransfer
