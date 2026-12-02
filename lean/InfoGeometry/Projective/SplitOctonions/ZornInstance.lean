import InfoGeometry.Projective.SplitOctonions.ZornConcrete
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Tactic

/-!
# Concrete projective Zorn instance

This file instantiates the abstract `ZornProjectiveDatum` using componentwise
unit scaling on the local Zorn cell

  [ a  v ]
  [ w  b ]

with determinant

  detZ X = a b - B v w.

The key theorem is

  detZ (u • X) = u^2 * detZ X,

so unit scaling preserves the null cone and therefore descends to the
projective null quotient.

This file is only the local projective Zorn layer, together with the full
algebraic `ZornMul` split-octonion product on `ZornCell R (Fin 3 → R)`:
it proves Zorn composition multiplicativity (`detZ_zornMul`), the quadratic
Cayley--Hamilton identity on diagonal trace-1 null elements, and explicit
non-associativity (`zornMul_associator_nonzero`).
-/

namespace InfoGeometry.Projective.SplitOctonions

universe u v

open ZornProjectiveDatum.PolarDatum

namespace ZornCell

variable {R : Type u} {V : Type v}
variable [CommRing R] [AddCommGroup V] [Module R V]

/-- The zero Zorn cell. -/
def zeroCell : ZornCell R V :=
  ⟨0, 0, 0, 0⟩

/--
Componentwise unit scaling of a Zorn cell.

For a unit `u : Rˣ`,

  u • [a v; w b] = [ua uv; uw ub].
-/
def scalarScale (u : Rˣ) (X : ZornCell R V) : ZornCell R V :=
  ⟨(u : R) * X.a,
   (u : R) * X.b,
   (u : R) • X.v,
   (u : R) • X.w⟩

@[simp]
theorem scalarScale_one (X : ZornCell R V) :
    scalarScale (1 : Rˣ) X = X := by
  ext <;> simp [scalarScale]

@[simp]
theorem scalarScale_mul (u v : Rˣ) (X : ZornCell R V) :
    scalarScale (u * v) X = scalarScale u (scalarScale v X) := by
  ext <;> simp [scalarScale, mul_assoc, smul_smul]

@[simp]
theorem scalarScale_zero (u : Rˣ) :
    scalarScale u (zeroCell : ZornCell R V) = zeroCell := by
  ext <;> simp [scalarScale, zeroCell]

@[simp]
theorem scalarScale_inv_scale (u : Rˣ) (X : ZornCell R V) :
    scalarScale u⁻¹ (scalarScale u X) = X := by
  ext <;> simp [scalarScale, smul_smul]

/--
Zorn determinant scaling law:

  detZ (u • X) = u² detZ X.
-/
theorem detZ_scalarScale
    (B : V →ₗ[R] V →ₗ[R] R)
    (u : Rˣ) (X : ZornCell R V) :
    ZornCell.detZ B (scalarScale u X)
      =
    ((u : R) ^ 2) * ZornCell.detZ B X := by
  unfold ZornCell.detZ scalarScale
  have hB :
      B ((u : R) • X.v) ((u : R) • X.w)
        =
      ((u : R) * (u : R)) * B X.v X.w := by
    simp [map_smul, mul_assoc]
  rw [hB]
  ring

/-- Multiplication by a unit preserves zero. -/
lemma unit_mul_eq_zero_iff (u : Rˣ) (x : R) :
    (u : R) * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : ((u⁻¹ : Rˣ) : R) * ((u : R) * x)
        =
      ((u⁻¹ : Rˣ) : R) * 0 := by
      rw [h]
    simpa [mul_assoc] using h'
  · intro hx
    simp [hx]

/--
Unit scaling preserves the null condition.
-/
theorem detZ_scalarScale_zero_iff
    (B : V →ₗ[R] V →ₗ[R] R)
    (u : Rˣ) (X : ZornCell R V) :
    ZornCell.detZ B (scalarScale u X) = 0
      ↔
    ZornCell.detZ B X = 0 := by
  rw [detZ_scalarScale]
  simpa [pow_two] using
    (unit_mul_eq_zero_iff (u * u) (ZornCell.detZ B X))

/--
Unit scaling preserves nonzeroness of Zorn cells.
-/
theorem scalarScale_ne_zero
    (u : Rˣ) (X : ZornCell R V)
    (hX : X ≠ zeroCell) :
    scalarScale u X ≠ zeroCell := by
  intro h
  apply hX
  have h' := congrArg (scalarScale u⁻¹) h
  simpa using h'

/--
The concrete projective datum for local Zorn cells.

The scale action is componentwise multiplication by a unit.
-/
def projectiveDatum
    (B : V →ₗ[R] V →ₗ[R] R) :
    ZornProjectiveDatum R V where
  B := B
  zero := zeroCell
  scale := scalarScale
  scale_one := scalarScale_one
  scale_mul := scalarScale_mul
  detZ_scale_zero := detZ_scalarScale_zero_iff B
  scale_ne_zero := scalarScale_ne_zero

/-! ## Canonical local null representatives -/

/-- Positive diagonal idempotent cell `[1 0; 0 0]`. -/
def pPlus : ZornCell R V :=
  ⟨1, 0, 0, 0⟩

/-- Negative diagonal idempotent cell `[0 0; 0 1]`. -/
def pMinus : ZornCell R V :=
  ⟨0, 1, 0, 0⟩

/-- Upper off-diagonal Zorn lightray cell `[0 v; 0 0]`. -/
def upperLightray (v : V) : ZornCell R V :=
  ⟨0, 0, v, 0⟩

/-- Lower off-diagonal Zorn lightray cell `[0 0; w 0]`. -/
def lowerLightray (w : V) : ZornCell R V :=
  ⟨0, 0, 0, w⟩

@[simp]
theorem pPlus_isNull
    (B : V →ₗ[R] V →ₗ[R] R) :
    ZornCell.detZ B (pPlus : ZornCell R V) = 0 := by
  simp [ZornCell.detZ, pPlus]

@[simp]
theorem pMinus_isNull
    (B : V →ₗ[R] V →ₗ[R] R) :
    ZornCell.detZ B (pMinus : ZornCell R V) = 0 := by
  simp [ZornCell.detZ, pMinus]

@[simp]
theorem upperLightray_isNull
    (B : V →ₗ[R] V →ₗ[R] R) (v : V) :
    ZornCell.detZ B (upperLightray v : ZornCell R V) = 0 := by
  simp [ZornCell.detZ, upperLightray]

@[simp]
theorem lowerLightray_isNull
    (B : V →ₗ[R] V →ₗ[R] R) (w : V) :
    ZornCell.detZ B (lowerLightray w : ZornCell R V) = 0 := by
  simp [ZornCell.detZ, lowerLightray]

omit [Module R V] in
theorem pPlus_ne_zero [Nontrivial R] :
    (pPlus : ZornCell R V) ≠ zeroCell := by
  intro h
  have ha : (1 : R) = 0 := by
    simpa [pPlus, zeroCell] using congrArg ZornCell.a h
  exact one_ne_zero ha

omit [Module R V] in
theorem pMinus_ne_zero [Nontrivial R] :
    (pMinus : ZornCell R V) ≠ zeroCell := by
  intro h
  have hb : (1 : R) = 0 := by
    simpa [pMinus, zeroCell] using congrArg ZornCell.b h
  exact one_ne_zero hb

omit [Module R V] in
theorem upperLightray_ne_zero {v : V} (hv : v ≠ 0) :
    (upperLightray v : ZornCell R V) ≠ zeroCell := by
  intro h
  apply hv
  simpa [upperLightray, zeroCell] using congrArg ZornCell.v h

omit [Module R V] in
theorem lowerLightray_ne_zero {w : V} (hw : w ≠ 0) :
    (lowerLightray w : ZornCell R V) ≠ zeroCell := by
  intro h
  apply hw
  simpa [lowerLightray, zeroCell] using congrArg ZornCell.w h

/-- `pPlus` as a nonzero null representative. -/
def pPlusNullRep
    [Nontrivial R]
    (B : V →ₗ[R] V →ₗ[R] R) :
    ZornProjectiveDatum.NullRep (projectiveDatum B) where
  rep := pPlus
  det_zero := pPlus_isNull B
  nonzero := pPlus_ne_zero

/-- `pMinus` as a nonzero null representative. -/
def pMinusNullRep
    [Nontrivial R]
    (B : V →ₗ[R] V →ₗ[R] R) :
    ZornProjectiveDatum.NullRep (projectiveDatum B) where
  rep := pMinus
  det_zero := pMinus_isNull B
  nonzero := pMinus_ne_zero

/-- An upper off-diagonal lightray as a nonzero null representative. -/
def upperLightrayNullRep
    (B : V →ₗ[R] V →ₗ[R] R)
    {v : V} (hv : v ≠ 0) :
    ZornProjectiveDatum.NullRep (projectiveDatum B) where
  rep := upperLightray v
  det_zero := upperLightray_isNull B v
  nonzero := upperLightray_ne_zero hv

/-- A lower off-diagonal lightray as a nonzero null representative. -/
def lowerLightrayNullRep
    (B : V →ₗ[R] V →ₗ[R] R)
    {w : V} (hw : w ≠ 0) :
    ZornProjectiveDatum.NullRep (projectiveDatum B) where
  rep := lowerLightray w
  det_zero := lowerLightray_isNull B w
  nonzero := lowerLightray_ne_zero hw

/-- The projective null ray represented by `pPlus`. -/
def pPlusNullRay
    [Nontrivial R]
    (B : V →ₗ[R] V →ₗ[R] R) :
    ZornProjectiveDatum.NullRay (projectiveDatum B) :=
  ZornProjectiveDatum.nullRayMk (projectiveDatum B) (pPlusNullRep B)

/-- The projective null ray represented by `pMinus`. -/
def pMinusNullRay
    [Nontrivial R]
    (B : V →ₗ[R] V →ₗ[R] R) :
    ZornProjectiveDatum.NullRay (projectiveDatum B) :=
  ZornProjectiveDatum.nullRayMk (projectiveDatum B) (pMinusNullRep B)

/-- The projective null ray represented by a nonzero upper lightray. -/
def upperLightrayNullRay
    (B : V →ₗ[R] V →ₗ[R] R)
    {v : V} (hv : v ≠ 0) :
    ZornProjectiveDatum.NullRay (projectiveDatum B) :=
  ZornProjectiveDatum.nullRayMk (projectiveDatum B) (upperLightrayNullRep B hv)

/-- The projective null ray represented by a nonzero lower lightray. -/
def lowerLightrayNullRay
    (B : V →ₗ[R] V →ₗ[R] R)
    {w : V} (hw : w ≠ 0) :
    ZornProjectiveDatum.NullRay (projectiveDatum B) :=
  ZornProjectiveDatum.nullRayMk (projectiveDatum B) (lowerLightrayNullRep B hw)

/-- The split-octonion projective null boundary contains the explicit `pPlus` ray. -/
theorem projectiveNullBoundary_nonempty
    [Nontrivial R]
    (B : V →ₗ[R] V →ₗ[R] R) :
    ∃ X : ZornProjectiveDatum.NullRep (projectiveDatum B),
      X.rep = pPlus ∧
        ZornProjectiveDatum.nullRayMk (projectiveDatum B) X = pPlusNullRay B := by
  exact ⟨pPlusNullRep B, rfl, rfl⟩

end ZornCell

/-! ## Concrete `ZornCell R (Fin 3 → R)` Split-Octonion Composition Algebra -/

section ZornAlgebraFin3

variable {R : Type u} [CommRing R]

/-- Standard Euclidean dot product on `Fin 3 → R`. -/
def stdDot (u v : Fin 3 → R) : R :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Standard Euclidean dot product bundled as a bilinear form `Fin 3 → R →ₗ Fin 3 → R →ₗ R`. -/
def stdDotLin : (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] R where
  toFun u :=
    { toFun := fun v => stdDot u v
      map_add' := fun v w => by simp [stdDot]; ring
      map_smul' := fun r v => by simp [stdDot, smul_eq_mul]; ring }
  map_add' u₁ u₂ := by
    ext v; simp [stdDot]; ring
  map_smul' r u := by
    ext v; simp [stdDot, smul_eq_mul]; ring

/-- Standard 3D vector cross product on `Fin 3 → R`. -/
def stdCross (u v : Fin 3 → R) : Fin 3 → R
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- Full Zorn vector-matrix multiplication on `ZornCell R (Fin 3 → R)`. -/
def zornMul (X Y : ZornCell R (Fin 3 → R)) : ZornCell R (Fin 3 → R) where
  a := X.a * Y.a + stdDot X.v Y.w
  b := X.b * Y.b + stdDot X.w Y.v
  v := X.a • Y.v + Y.b • X.v + stdCross X.w Y.w
  w := Y.a • X.w + X.b • Y.w - stdCross X.v Y.v

/-- Zorn unit element `[1, 0; 0, 1]`. -/
def zornOne : ZornCell R (Fin 3 → R) :=
  ⟨1, 1, 0, 0⟩

/-- Zorn trace `tr(X) = a + b`. -/
def zornTrace (X : ZornCell R (Fin 3 → R)) : R :=
  X.a + X.b

/-- Zorn associator `[X, Y, Z] = (X * Y) * Z - X * (Y * Z)`. -/
def zornAssociator (X Y Z : ZornCell R (Fin 3 → R)) : ZornCell R (Fin 3 → R) :=
  let XY := zornMul X Y
  let YZ := zornMul Y Z
  let L := zornMul XY Z
  let Rhs := zornMul X YZ
  ⟨L.a - Rhs.a, L.b - Rhs.b, L.v - Rhs.v, L.w - Rhs.w⟩

theorem stdDotLin_apply (u v : Fin 3 → R) : stdDotLin u v = stdDot u v := rfl

/-- **Split-Octonion Composition Multiplicativity**:
The quadratic determinant `detZ stdDotLin` is strictly multiplicative under
the nonassociative `zornMul` product over any commutative ring `R`. -/
theorem detZ_zornMul (X Y : ZornCell R (Fin 3 → R)) :
    ZornCell.detZ (stdDotLin (R := R)) (zornMul X Y) =
      ZornCell.detZ (stdDotLin (R := R)) X * ZornCell.detZ (stdDotLin (R := R)) Y := by
  simp only [ZornCell.detZ, stdDotLin_apply, zornMul, stdDot, stdCross,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Quadratic Cayley--Hamilton Law**:
Every trace-one null Zorn element satisfies `X * X = X` (`X² = X`). -/
theorem zornMul_self_eq_of_null_trace_one (X : ZornCell R (Fin 3 → R))
    (hnull : ZornCell.detZ (stdDotLin (R := R)) X = 0)
    (htr : zornTrace X = 1) :
    zornMul X X = X := by
  have hdot : stdDot X.v X.w = X.a * X.b := by
    have h := hnull
    simp only [ZornCell.detZ, stdDotLin_apply] at h
    exact (sub_eq_zero.mp h).symm
  have hsum : X.a + X.b = 1 := htr
  have hcross_v : stdCross X.v X.v = 0 := by
    funext i; fin_cases i <;> simp [stdCross] <;> ring
  have hcross_w : stdCross X.w X.w = 0 := by
    funext i; fin_cases i <;> simp [stdCross] <;> ring
  have hdot' : stdDot X.w X.v = X.a * X.b := by
    calc stdDot X.w X.v = stdDot X.v X.w := by simp [stdDot]; ring
      _ = X.a * X.b := hdot
  ext
  · change X.a * X.a + stdDot X.v X.w = X.a
    rw [hdot]
    calc X.a * X.a + X.a * X.b = X.a * (X.a + X.b) := by ring
      _ = X.a * 1 := by rw [hsum]
      _ = X.a := mul_one _
  · change X.b * X.b + stdDot X.w X.v = X.b
    rw [hdot']
    calc X.b * X.b + X.a * X.b = (X.a + X.b) * X.b := by ring
      _ = 1 * X.b := by rw [hsum]
      _ = X.b := one_mul _
  · change (X.a • X.v + X.b • X.v + stdCross X.w X.w) _ = X.v _
    rw [hcross_w, add_zero, ← add_smul, hsum, one_smul]
  · change (X.a • X.w + X.b • X.w - stdCross X.v X.v) _ = X.w _
    rw [hcross_v, sub_zero, ← add_smul, hsum, one_smul]

/-- **Explicit Non-Associativity Witness**:
There exist integral Zorn elements with strictly nonzero associator `[X, Y, Z] ≠ 0`. -/
theorem zornMul_associator_nonzero :
    ∃ X Y Z : ZornCell ℤ (Fin 3 → ℤ), zornAssociator X Y Z ≠ ZornCell.zeroCell := by
  let e0 : Fin 3 → ℤ := fun i => if i = 0 then 1 else 0
  let e1 : Fin 3 → ℤ := fun i => if i = 1 then 1 else 0
  let e2 : Fin 3 → ℤ := fun i => if i = 2 then 1 else 0
  let X : ZornCell ℤ (Fin 3 → ℤ) := ⟨0, 0, e0, 0⟩
  let Y : ZornCell ℤ (Fin 3 → ℤ) := ⟨0, 0, e1, 0⟩
  let Z : ZornCell ℤ (Fin 3 → ℤ) := ⟨0, 0, e2, 0⟩
  refine ⟨X, Y, Z, ?_⟩
  intro h
  have ha := congrArg ZornCell.a h
  simp [zornAssociator, zornMul, stdDot, stdCross, ZornCell.zeroCell, X, Y, Z, e0, e1, e2] at ha

end ZornAlgebraFin3

end InfoGeometry.Projective.SplitOctonions
