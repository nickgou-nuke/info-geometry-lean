import InfoGeometry.Algebra.SplitOctonionQ
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Tactic

/-!
# Concrete Jordan-Cayley inversion for Os (split octonions) — ℚ lane

Concrete coordinate trace-reversal determinant identities, conformal Jordan
inversion with exact `(det X · det Y)⁻¹` CCC scaling, differential conformality,
and Cartan--Dieudonné `O(5,5)` / `Spin(5,5)` double-reflection symmetry for
`J₂(𝕆ₛ)` over the pure-ℚ split-octonion carrier `SplitO`.

This is the self-contained Lane 1, following the exact pattern of the
Cs and Hs files.  It does **not** depend on the ℤ-based `SplitOct` from
`OperatorAlgebra/SplitOctonionMultiplication.lean`.
-/

open InfoGeometry.Algebra.SplitOctonionQ

namespace InfoGeometry.Algebra.JordanCayleyInversionOsQ

/--
A Hermitian 2×2 matrix over the split octonions 𝕆ₛ:

    X = [[ξ₊, Z], [conj(Z), ξ₋]]

where `ξ₊, ξ₋ : ℚ` and `Z : SplitO` (8 coordinates over ℚ).
-/
structure Herm2x2OsQ where
  xp : ℚ      -- ξ₊
  xm : ℚ      -- ξ₋
  z  : SplitO  -- Z ∈ 𝕆ₛ (ℚ-based)
  deriving DecidableEq, Repr

namespace Herm2x2OsQ

def zero : Herm2x2OsQ := ⟨0, 0, 0⟩
instance : Zero Herm2x2OsQ := ⟨zero⟩

def add (X Y : Herm2x2OsQ) : Herm2x2OsQ :=
  ⟨X.xp + Y.xp, X.xm + Y.xm, X.z + Y.z⟩
instance : Add Herm2x2OsQ := ⟨add⟩

def neg (X : Herm2x2OsQ) : Herm2x2OsQ := ⟨-X.xp, -X.xm, -X.z⟩
instance : Neg Herm2x2OsQ := ⟨neg⟩

def smul (c : ℚ) (X : Herm2x2OsQ) : Herm2x2OsQ :=
  ⟨c * X.xp, c * X.xm, c • X.z⟩
instance : SMul ℚ Herm2x2OsQ := ⟨smul⟩

@[simp] theorem zero_xp : (0 : Herm2x2OsQ).xp = 0 := rfl
@[simp] theorem zero_xm : (0 : Herm2x2OsQ).xm = 0 := rfl
@[simp] theorem zero_z : (0 : Herm2x2OsQ).z = 0 := rfl
@[simp] theorem add_xp (X Y : Herm2x2OsQ) : (X + Y).xp = X.xp + Y.xp := rfl
@[simp] theorem add_xm (X Y : Herm2x2OsQ) : (X + Y).xm = X.xm + Y.xm := rfl
@[simp] theorem add_z (X Y : Herm2x2OsQ) : (X + Y).z = X.z + Y.z := rfl
@[simp] theorem neg_xp (X : Herm2x2OsQ) : (-X).xp = -X.xp := rfl
@[simp] theorem neg_xm (X : Herm2x2OsQ) : (-X).xm = -X.xm := rfl
@[simp] theorem neg_z (X : Herm2x2OsQ) : (-X).z = -X.z := rfl
@[simp] theorem smul_xp (c : ℚ) (X : Herm2x2OsQ) : (c • X).xp = c * X.xp := rfl
@[simp] theorem smul_xm (c : ℚ) (X : Herm2x2OsQ) : (c • X).xm = c * X.xm := rfl
@[simp] theorem smul_z (c : ℚ) (X : Herm2x2OsQ) : (c • X).z = c • X.z := rfl

@[ext] theorem ext {X Y : Herm2x2OsQ}
    (hxp : X.xp = Y.xp) (hxm : X.xm = Y.xm) (hz : X.z = Y.z) : X = Y := by
  cases X
  cases Y
  simp_all

instance : AddCommGroup Herm2x2OsQ where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc X Y Z := by
    cases X; cases Y; cases Z
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.add, SplitO.add, add_assoc]
  zero_add X := by
    cases X
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.zero, Herm2x2OsQ.add, SplitO.zero, SplitO.add]
  add_zero X := by
    cases X
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.zero, Herm2x2OsQ.add, SplitO.zero, SplitO.add]
  neg_add_cancel X := by
    cases X
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.zero, Herm2x2OsQ.add, Herm2x2OsQ.neg, SplitO.zero, SplitO.add, SplitO.neg]
  add_comm X Y := by
    cases X; cases Y
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.add, SplitO.add, add_comm]

instance : Module ℚ Herm2x2OsQ where
  one_smul X := by
    cases X
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.smul, SplitO.smul]
  mul_smul c d X := by
    cases X
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.smul, SplitO.smul, mul_assoc]
  smul_zero c := by
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.smul, Herm2x2OsQ.zero, SplitO.smul, SplitO.zero]
  smul_add c X Y := by
    cases X; cases Y
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.smul, Herm2x2OsQ.add, SplitO.smul, SplitO.add, mul_add]
  add_smul c d X := by
    cases X
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.smul, Herm2x2OsQ.add, SplitO.smul, SplitO.add, add_mul]
  zero_smul X := by
    cases X
    apply Herm2x2OsQ.ext <;> simp [Herm2x2OsQ.smul, Herm2x2OsQ.zero, SplitO.smul, SplitO.zero]

/-- Determinant: det(X) = ξ₊·ξ₋ - ‖Z‖².  This is the (5,5) quadratic form. -/
def det (X : Herm2x2OsQ) : ℚ :=
  X.xp * X.xm - SplitO.norm X.z

/-- The determinant equals the (5,5) quadratic form with explicit ℚ witnesses. -/
theorem det_eq_quadratic (X : Herm2x2OsQ) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℚ)
    (hxp : X.xp = x1 + x6) (hxm : X.xm = x1 - x6)
    (hza : X.z.a = x7 + x2) (hzb : X.z.b = x7 - x2)
    (hzx0 : X.z.x0 = x3 + x8) (hzy0 : X.z.y0 = x3 - x8)
    (hzx1 : X.z.x1 = x4 + x9) (hzy1 : X.z.y1 = x4 - x9)
    (hzx2 : X.z.x2 = x5 + x10) (hzy2 : X.z.y2 = x5 - x10) :
    X.det = x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 - x6 ^ 2 - x7 ^ 2 - x8 ^ 2 - x9 ^ 2 - x10 ^ 2 := by
  simp [det, SplitO.norm, hxp, hxm, hza, hzb, hzx0, hzy0, hzx1, hzy1, hzx2, hzy2]; ring

/-- Trace reversal: X̃ = [[ξ₋, -Z], [-conj(Z), ξ₊]]. -/
def traceReversal (X : Herm2x2OsQ) : Herm2x2OsQ :=
  ⟨X.xm, X.xp, SplitO.neg X.z⟩

/-- Result of multiplying X · X̃ as 2-component diagonal. -/
structure ProdResult where
  e11 : ℚ
  e22 : ℚ

/-- Compute X · X̃.  Off-diagonal entries vanish by trace-reversal. -/
def mulTraceReversal (X : Herm2x2OsQ) : ProdResult :=
  { e11 := X.xp * X.xm - SplitO.norm X.z
    e22 := -(X.xp * X.xm - SplitO.norm X.z) }

/-- Coordinate trace-reversal determinant identity for the diagonal packet. -/
theorem fundamental_identity (X : Herm2x2OsQ) :
    X.mulTraceReversal = { e11 := X.det, e22 := -X.det } := by
  simp [mulTraceReversal, det]

/--
**Corollary:** On the Klein quadric `{det(X) = 0}`, the diagonal packet vanishes.
-/
theorem on_klein_quadric (X : Herm2x2OsQ) (h : X.det = 0) :
    X.mulTraceReversal.e11 = 0 ∧ X.mulTraceReversal.e22 = 0 := by
  have h1 : X.mulTraceReversal.e11 = X.det := by
    unfold mulTraceReversal det; rfl
  have h2 : X.mulTraceReversal.e22 = -X.det := by
    unfold mulTraceReversal det; rfl
  rw [h1, h2, h]
  simp

/--
**Klein quadric equation (5,5) in coordinates.**
-/
theorem klein_quadric_equation (X : Herm2x2OsQ) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℚ)
    (hxp : X.xp = x1 + x6) (hxm : X.xm = x1 - x6)
    (hza : X.z.a = x7 + x2) (hzb : X.z.b = x7 - x2)
    (hzx0 : X.z.x0 = x3 + x8) (hzy0 : X.z.y0 = x3 - x8)
    (hzx1 : X.z.x1 = x4 + x9) (hzy1 : X.z.y1 = x4 - x9)
    (hzx2 : X.z.x2 = x5 + x10) (hzy2 : X.z.y2 = x5 - x10) :
    (X.det = 0) ↔ x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 + x5 ^ 2 - x6 ^ 2 - x7 ^ 2 - x8 ^ 2 - x9 ^ 2 - x10 ^ 2 = 0 := by
  rw [det_eq_quadratic X x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 hxp hxm hza hzb hzx0 hzy0 hzx1 hzy1 hzx2 hzy2]

/-! ## Polarized `(5,5)` bilinear form, conformal Jordan inversion, and `O(5,5)`/`Spin(5,5)` reflections -/

/-- Polarized `(5,5)` symmetric bilinear form associated with `det` on `J₂(𝕆ₛ)`. -/
def bilin (X Y : Herm2x2OsQ) : ℚ :=
  (X.xp * Y.xm + X.xm * Y.xp) / 2 -
    ((X.z.a * Y.z.b + X.z.b * Y.z.a) / 2 -
      ((X.z.x0 * Y.z.y0 + X.z.y0 * Y.z.x0) / 2 +
       (X.z.x1 * Y.z.y1 + X.z.y1 * Y.z.x1) / 2 +
       (X.z.x2 * Y.z.y2 + X.z.y2 * Y.z.x2) / 2))

theorem bilin_self (X : Herm2x2OsQ) : bilin X X = X.det := by
  simp [bilin, det, SplitO.norm]
  ring

theorem bilin_symm (X Y : Herm2x2OsQ) : bilin X Y = bilin Y X := by
  simp [bilin]
  ring

theorem bilin_add_left (X Y Z : Herm2x2OsQ) :
    bilin (X + Y) Z = bilin X Z + bilin Y Z := by
  simp [bilin, add_apply, SplitO.add_apply, SplitO.add]
  ring

theorem bilin_smul_left (c : ℚ) (X Y : Herm2x2OsQ) :
    bilin (c • X) Y = c * bilin X Y := by
  simp [bilin, smul_apply, SplitO.smul_apply, SplitO.smul]
  ring

theorem det_add (X Y : Herm2x2OsQ) :
    (X + Y).det = X.det + Y.det + 2 * bilin X Y := by
  simp [det, bilin, add_apply, SplitO.add_apply, SplitO.add, SplitO.norm]
  ring

theorem det_sub (X Y : Herm2x2OsQ) :
    (X - Y).det = X.det + Y.det - 2 * bilin X Y := by
  have hsub : ∀ A B : Herm2x2OsQ, A - B = A + (-B) := fun _ _ => sub_eq_add_neg _ _
  rw [hsub]
  simp [det, bilin, add_apply, neg_apply, neg, SplitO.add_apply, SplitO.neg_eq_existing_neg,
    SplitO.add, SplitO.neg, SplitO.norm]
  ring

/-- Conformal Jordan inversion `X⁻¹ = (det X)⁻¹ • X̃` on `J₂(𝕆ₛ)`. -/
def inv (X : Herm2x2OsQ) : Herm2x2OsQ :=
  (X.det)⁻¹ • X.traceReversal

private lemma det_smul (c : ℚ) (X : Herm2x2OsQ) : (c • X).det = c ^ 2 * X.det := by
  simp [det, smul_apply, smul, SplitO.smul_apply, SplitO.smul, SplitO.norm]
  ring

private lemma det_traceReversal (X : Herm2x2OsQ) : X.traceReversal.det = X.det := by
  simp [traceReversal, det, SplitO.neg, SplitO.norm]
  ring

private lemma bilin_traceReversal (X Y : Herm2x2OsQ) :
    bilin X.traceReversal Y.traceReversal = bilin X Y := by
  simp [bilin, traceReversal, SplitO.neg]
  ring

private lemma traceReversal_smul (c : ℚ) (X : Herm2x2OsQ) :
    (c • X).traceReversal = c • X.traceReversal := by
  ext <;> simp [traceReversal, smul_xp, smul_xm, smul_z, SplitO.smul, SplitO.neg] <;> ring

private lemma traceReversal_involutive (X : Herm2x2OsQ) :
    X.traceReversal.traceReversal = X := by
  ext <;> simp [traceReversal, SplitO.neg]

private lemma bilin_smul_right (c : ℚ) (X Y : Herm2x2OsQ) :
    bilin X (c • Y) = c * bilin X Y := by
  rw [bilin_symm, bilin_smul_left, bilin_symm]

private lemma bilin_smul_both (c d : ℚ) (X Y : Herm2x2OsQ) :
    bilin (c • X) (d • Y) = c * d * bilin X Y := by
  rw [bilin_smul_left, bilin_smul_right]
  ring

theorem det_inv {X : Herm2x2OsQ} (hX : X.det ≠ 0) :
    (inv X).det = (X.det)⁻¹ := by
  rw [inv, det_smul, det_traceReversal]
  field_simp [hX]

theorem inv_inv {X : Herm2x2OsQ} (hX : X.det ≠ 0) :
    inv (inv X) = X := by
  have hi : (inv X).det = (X.det)⁻¹ := det_inv hX
  change (inv X).det⁻¹ • (inv X).traceReversal = X
  rw [hi, inv, traceReversal_smul, traceReversal_involutive]
  rw [smul_smul]
  have hscalar : (X.det⁻¹)⁻¹ * X.det⁻¹ = 1 := by
    field_simp [hX]
  rw [hscalar, one_smul]

/-- **Conformal CCC distance scaling for `J₂(𝕆ₛ)`**:
`det(X⁻¹ - Y⁻¹) = det(X - Y) / (det X · det Y)`. -/
theorem det_inv_sub_inv {X Y : Herm2x2OsQ} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    (inv X - inv Y).det = (X - Y).det / (X.det * Y.det) := by
  rw [det_sub (inv X) (inv Y), det_sub X Y, det_inv hX, det_inv hY]
  rw [inv, inv, bilin_smul_left, bilin_symm X.traceReversal, bilin_smul_left,
    bilin_symm Y.traceReversal, bilin_traceReversal]
  field_simp [hX, hY]
  ring

/-- Non-degenerate Jordan inversion preserves `(5,5)` null-cone separation (CCC crossover). -/
theorem ccc_null_separation_iff {X Y : Herm2x2OsQ} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    (inv X - inv Y).det = 0 ↔ (X - Y).det = 0 := by
  rw [det_inv_sub_inv hX hY, div_eq_zero_iff]
  have hxy : X.det * Y.det ≠ 0 := mul_ne_zero hX hY
  exact ⟨fun h => h.resolve_right hxy, fun h => Or.inl h⟩

/-- Exact differential `d(inv)_X(V)` of octonionic Jordan inversion. -/
def dInv (X V : Herm2x2OsQ) : Herm2x2OsQ :=
  (X.det)⁻¹ • V.traceReversal - (2 * bilin X V / X.det ^ 2) • X.traceReversal

/-- **Algebraic conformality of `d(inv)_X` on `J₂(𝕆ₛ)`**:
`det(d(inv)_X(V)) = det(V) / (det X)²`. -/
theorem det_dInv {X : Herm2x2OsQ} (hX : X.det ≠ 0) (V : Herm2x2OsQ) :
    (dInv X V).det = V.det / X.det ^ 2 := by
  rw [dInv, det_sub, det_smul, det_smul, det_traceReversal, det_traceReversal,
    bilin_smul_both, bilin_traceReversal, bilin_symm V X]
  field_simp [hX]
  ring

/-- Householder / Cartan--Dieudonné hyperplane reflection along non-null `v ∈ J₂(𝕆ₛ)`. -/
def reflect (v X : Herm2x2OsQ) : Herm2x2OsQ :=
  X - (2 * bilin X v / v.det) • v

theorem det_reflect {v : Herm2x2OsQ} (hv : v.det ≠ 0) (X : Herm2x2OsQ) :
    (reflect v X).det = X.det := by
  rw [reflect, det_sub]
  have hdet_smul : ∀ (c : ℚ) (Y : Herm2x2OsQ), (c • Y).det = c ^ 2 * Y.det := by
    intro c Y
    simp [det, smul_apply, smul, SplitO.smul_apply, SplitO.smul, SplitO.norm]
    ring
  rw [hdet_smul, bilin_symm X ((2 * bilin X v / v.det) • v), bilin_smul_left, bilin_symm v X]
  field_simp [hv]
  ring

theorem reflect_involutive {v : Herm2x2OsQ} (hv : v.det ≠ 0) (X : Herm2x2OsQ) :
    reflect v (reflect v X) = X := by
  have hb : bilin (reflect v X) v = -bilin X v := by
    rw [reflect, sub_eq_add_neg, bilin_add_left]
    have hneg : ∀ Y : Herm2x2OsQ, bilin (-Y) v = -bilin Y v := by
      intro Y
      rw [show -Y = (-1 : ℚ) • Y by simp, bilin_smul_left]
      ring
    rw [hneg, bilin_smul_left, bilin_self v]
    field_simp [hv]
    ring
  rw [reflect, hb, reflect]
  have hsub1 : (2 * -bilin X v / v.det) • v = -((2 * bilin X v / v.det) • v) := by
    rw [← neg_smul]
    congr 1
    ring
  rw [hsub1, sub_neg_eq_add, sub_add_cancel]

theorem reflect_neg (v X : Herm2x2OsQ) : reflect (-v) X = reflect v X := by
  have hvneg : (-v).det = v.det := by
    simp [det, SplitO.neg_eq_existing_neg, SplitO.neg, SplitO.norm]
  have hbneg : bilin X (-v) = -bilin X v := by
    rw [bilin_symm, show -v = (-1 : ℚ) • v by simp, bilin_smul_left, bilin_symm]
    ring
  rw [reflect, reflect, hvneg, hbneg, show -v = (-1 : ℚ) • v by simp, smul_smul]
  congr 1
  rw [show (2 * -bilin X v / v.det) * (-1 : ℚ) = 2 * bilin X v / v.det by ring]

/-- Bivector / `Spin(5,5)` double-reflection element generated by two non-null vectors `(u, v)`. -/
def spin55PairAct (u v X : Herm2x2OsQ) : Herm2x2OsQ :=
  reflect u (reflect v X)

theorem det_spin55PairAct {u v : Herm2x2OsQ} (hu : u.det ≠ 0) (hv : v.det ≠ 0) (X : Herm2x2OsQ) :
    (spin55PairAct u v X).det = X.det := by
  rw [spin55PairAct, det_reflect hu, det_reflect hv]

/-- Sign flips `(u, v) ↦ (-u, -v)` act identically on `J₂(𝕆ₛ)` (Pin/Spin double-cover kernel). -/
theorem spin55PairAct_sign_invariance (u v X : Herm2x2OsQ) :
    spin55PairAct (-u) (-v) X = spin55PairAct u v X := by
  simp only [spin55PairAct, reflect_neg]

end Herm2x2OsQ

end InfoGeometry.Algebra.JordanCayleyInversionOsQ
