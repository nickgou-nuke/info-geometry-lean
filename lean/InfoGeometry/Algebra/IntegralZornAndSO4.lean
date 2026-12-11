/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.IntegerSplitOctonionOrder
import InfoGeometry.Algebra.ZornPinorReconstruction
import Mathlib.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Prod

/-!
# Left split-unit coordinates and the two-unit-quaternion action

Let `E` be the existing Hamilton quaternion embedding and `K = diag(1,-1)`.
In the coordinates `E(a) + K E(b)`, the product is
`(a,b)(c,d) = (a*c + d*star b, star a*d + c*b)`.
Putting the split unit on the left matters: `K E(b) = E(star b) K`.

The map `(a,b) ↦ (p*a*star p, p*b*star q)` for unitary quaternions `p,q`
is a multiplicative, norm-preserving linear equivalence of the full existing
Zorn vector-matrix carrier. The raw even coordinates `(r,x,-x,r)` reverse
Hamilton multiplication. No Lie-group identification or quotient is assumed.
-/

noncomputable section

namespace InfoGeometry.Algebra.IntegralZornAndSO4

open ZornPinorReconstruction

/-- Left multiplication by the existing split diagonal on the Hamilton image. -/
def leftOdd : Quaternion ℝ →ₗ[ℝ] Z where
  toFun b := ZornVectorMatrix.mul (ZornVectorMatrix.diagonal 1 (-1))
    (quaternionEmbedding b)
  map_add' b d := by
    rw [map_add]
    exact ZornVectorMatrix.mul_add _ _ _
  map_smul' r b := by
    rw [map_smul]
    exact ZornVectorMatrix.mul_smul _ _ _

theorem leftOdd_coordinates (b : Quaternion ℝ) :
    leftOdd b = ⟨b.re, ![-b.imI, -b.imJ, -b.imK],
      ![-b.imI, -b.imJ, -b.imK], -b.re⟩ := by
  ext i <;> (try fin_cases i) <;>
    simp [leftOdd, quaternionEmbedding, ZornVectorMatrix.diagonal,
      ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross]

/-- Conversion to the right split-unit convention conjugates the coefficient. -/
theorem leftOdd_eq_right (b : Quaternion ℝ) :
    leftOdd b = ZornVectorMatrix.mul (quaternionEmbedding (star b))
      (ZornVectorMatrix.diagonal 1 (-1)) := by
  rw [leftOdd_coordinates]
  ext i <;> (try fin_cases i) <;>
    simp [quaternionEmbedding, ZornVectorMatrix.diagonal,
      ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross]

theorem even_mul_leftOdd (a d : Quaternion ℝ) :
    ZornVectorMatrix.mul (quaternionEmbedding a) (leftOdd d) = leftOdd (star a * d) := by
  rw [leftOdd_coordinates, leftOdd_coordinates]
  ext i <;> (try fin_cases i) <;>
    simp [quaternionEmbedding, ZornVectorMatrix.mul, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three] <;> ring

theorem leftOdd_mul_even (b c : Quaternion ℝ) :
    ZornVectorMatrix.mul (leftOdd b) (quaternionEmbedding c) = leftOdd (c * b) := by
  rw [leftOdd_coordinates, leftOdd_coordinates]
  ext i <;> (try fin_cases i) <;>
    simp [quaternionEmbedding, ZornVectorMatrix.mul, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three] <;> ring

theorem leftOdd_mul_leftOdd (b d : Quaternion ℝ) :
    ZornVectorMatrix.mul (leftOdd b) (leftOdd d) = quaternionEmbedding (d * star b) := by
  rw [leftOdd_coordinates, leftOdd_coordinates]
  ext i <;> (try fin_cases i) <;>
    simp [quaternionEmbedding, ZornVectorMatrix.mul, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three] <;> ring

/-- The left split-unit chart; halves occur only in the inverse over ℝ. -/
def pairChart : (Quaternion ℝ × Quaternion ℝ) ≃ₗ[ℝ] Z where
  toFun z := quaternionEmbedding z.1 + leftOdd z.2
  invFun X :=
    (⟨(X.a + X.b) / 2, (X.w 0 - X.v 0) / 2, (X.w 1 - X.v 1) / 2,
        (X.w 2 - X.v 2) / 2⟩,
      ⟨(X.a - X.b) / 2, -(X.v 0 + X.w 0) / 2, -(X.v 1 + X.w 1) / 2,
        -(X.v 2 + X.w 2) / 2⟩)
  left_inv z := by
    simp only [leftOdd_coordinates]
    apply Prod.ext <;> apply QuaternionAlgebra.ext <;>
      simp [quaternionEmbedding] <;> ring
  right_inv X := by
    simp only [leftOdd_coordinates]
    ext i <;> (try fin_cases i) <;>
      simp [quaternionEmbedding] <;> ring
  map_add' z w := by
    change quaternionEmbedding (z.1 + w.1) + leftOdd (z.2 + w.2) = _
    rw [map_add, map_add]
    abel
  map_smul' r z := by
    change quaternionEmbedding (r • z.1) + leftOdd (r • z.2) =
      r • (quaternionEmbedding z.1 + leftOdd z.2)
    simp only [map_smul, smul_add]

theorem pairChart_apply (z : Quaternion ℝ × Quaternion ℝ) :
    pairChart z = quaternionEmbedding z.1 + leftOdd z.2 := rfl

/-- Assemble the four sector products using distributivity only in the Zorn carrier. -/
theorem pairChart_product (z w : Quaternion ℝ × Quaternion ℝ) :
    pairChart (z.1 * w.1 + w.2 * star z.2, star z.1 * w.2 + w.1 * z.2) =
      ZornVectorMatrix.mul (pairChart z) (pairChart w) := by
  have ha (X Y W : Z) : ZornVectorMatrix.mul (X + Y) W =
      ZornVectorMatrix.mul X W + ZornVectorMatrix.mul Y W :=
    ZornVectorMatrix.add_mul X Y W
  have hb (X Y W : Z) : ZornVectorMatrix.mul X (Y + W) =
      ZornVectorMatrix.mul X Y + ZornVectorMatrix.mul X W :=
    ZornVectorMatrix.mul_add X Y W
  simp only [pairChart_apply, ha, hb, map_add, ← quaternionEmbedding_mul,
    even_mul_leftOdd, leftOdd_mul_even, leftOdd_mul_leftOdd]
  abel

theorem pairChart_norm (z : Quaternion ℝ × Quaternion ℝ) :
    ZornVectorMatrix.norm (pairChart z) =
      Quaternion.normSq z.1 - Quaternion.normSq z.2 := by
  rw [pairChart_apply, leftOdd_coordinates]
  simp [quaternionEmbedding, ZornVectorMatrix.norm,
    ZornVec3.dot, Fin.sum_univ_three, Quaternion.normSq_def']
  ring

/-- The raw vector convention `(r,x,-x,r)` is conjugated Hamilton, hence opposite. -/
theorem quaternionEmbedding_star_coordinates (p : Quaternion ℝ) :
    quaternionEmbedding (star p) =
      ⟨p.re, ![p.imI, p.imJ, p.imK], ![-p.imI, -p.imJ, -p.imK], p.re⟩ := by
  ext i <;> (try fin_cases i) <;> simp [quaternionEmbedding]

theorem quaternionEmbedding_star_product (p q : Quaternion ℝ) :
    quaternionEmbedding (star (p * q)) =
      ZornVectorMatrix.mul (quaternionEmbedding (star q)) (quaternionEmbedding (star p)) := by
  rw [star_mul, quaternionEmbedding_mul]

/-- The inverse sandwich is `star p * a * q`, by the two unitary equations. -/
def sandwich (p q : unitary (Quaternion ℝ)) : Quaternion ℝ ≃ₗ[ℝ] Quaternion ℝ where
  toFun a := (p : Quaternion ℝ) * a * star (q : Quaternion ℝ)
  invFun a := star (p : Quaternion ℝ) * a * (q : Quaternion ℝ)
  left_inv a := by
    calc
      _ = (star (p : Quaternion ℝ) * (p : Quaternion ℝ)) * a *
          (star (q : Quaternion ℝ) * (q : Quaternion ℝ)) := by simp only [mul_assoc]
      _ = a := by rw [Unitary.star_mul_self_of_mem p.property,
        Unitary.star_mul_self_of_mem q.property, one_mul, mul_one]
  right_inv a := by
    calc
      _ = ((p : Quaternion ℝ) * star (p : Quaternion ℝ)) * a *
          ((q : Quaternion ℝ) * star (q : Quaternion ℝ)) := by simp only [mul_assoc]
      _ = a := by rw [Unitary.mul_star_self_of_mem p.property,
        Unitary.mul_star_self_of_mem q.property, one_mul, mul_one]
  map_add' a b := by rw [mul_add, add_mul]
  map_smul' r a := by
    change (p : Quaternion ℝ) * (r • a) * star (q : Quaternion ℝ) =
      r • ((p : Quaternion ℝ) * a * star (q : Quaternion ℝ))
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- A direct-product action as invertible linear maps on the full Zorn carrier. -/
def unitPairAction (p q : unitary (Quaternion ℝ)) : Z ≃ₗ[ℝ] Z :=
  (pairChart.symm.trans ((sandwich p p).prodCongr (sandwich p q))).trans pairChart

theorem unitPairAction_pairChart (p q : unitary (Quaternion ℝ))
    (z : Quaternion ℝ × Quaternion ℝ) :
    unitPairAction p q (pairChart z) =
      pairChart ((p : Quaternion ℝ) * z.1 * star (p : Quaternion ℝ),
        (p : Quaternion ℝ) * z.2 * star (q : Quaternion ℝ)) := by
  change pairChart (((sandwich p p).prodCongr (sandwich p q))
    (pairChart.symm (pairChart z))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private theorem unitary_left_cancel (p : unitary (Quaternion ℝ))
    (a : Quaternion ℝ) : star (p : Quaternion ℝ) * ((p : Quaternion ℝ) * a) = a := by
  rw [← mul_assoc, Unitary.star_mul_self_of_mem p.property, one_mul]

/-- The only associative cancellation in this proof takes place inside Hamilton ℍ. -/
theorem unitPairAction_product (p q : unitary (Quaternion ℝ)) (X Y : Z) :
    unitPairAction p q (ZornVectorMatrix.mul X Y) =
      ZornVectorMatrix.mul (unitPairAction p q X) (unitPairAction p q Y) := by
  obtain ⟨z, rfl⟩ := pairChart.surjective X
  obtain ⟨w, rfl⟩ := pairChart.surjective Y
  rw [← pairChart_product, unitPairAction_pairChart, unitPairAction_pairChart,
    unitPairAction_pairChart, ← pairChart_product]
  apply congrArg pairChart
  apply Prod.ext <;>
    simp only [star_mul, star_star, mul_add, add_mul, mul_assoc, unitary_left_cancel]

@[simp] theorem unitPairAction_one_one (X : Z) : unitPairAction 1 1 X = X := by
  obtain ⟨z, rfl⟩ := pairChart.surjective X
  rw [unitPairAction_pairChart]
  simp

theorem unitPairAction_comp (p₁ q₁ p₂ q₂ : unitary (Quaternion ℝ)) (X : Z) :
    unitPairAction p₁ q₁ (unitPairAction p₂ q₂ X) =
      unitPairAction (p₁ * p₂) (q₁ * q₂) X := by
  obtain ⟨z, rfl⟩ := pairChart.surjective X
  rw [unitPairAction_pairChart, unitPairAction_pairChart, unitPairAction_pairChart]
  simp [star_mul, mul_assoc]

theorem unitPairAction_inverse (p q : unitary (Quaternion ℝ)) (X : Z) :
    unitPairAction (star p) (star q) (unitPairAction p q X) = X := by
  rw [unitPairAction_comp, Unitary.star_mul_self, Unitary.star_mul_self,
    unitPairAction_one_one]

private theorem quaternion_normSq_unitary (p : unitary (Quaternion ℝ)) :
    Quaternion.normSq (p : Quaternion ℝ) = 1 := by
  rw [Quaternion.normSq_def, Unitary.mul_star_self_of_mem p.property, Quaternion.re_one]

theorem unitPairAction_norm (p q : unitary (Quaternion ℝ)) (X : Z) :
    ZornVectorMatrix.norm (unitPairAction p q X) = ZornVectorMatrix.norm X := by
  obtain ⟨z, rfl⟩ := pairChart.surjective X
  rw [unitPairAction_pairChart, pairChart_norm, pairChart_norm]
  simp only [map_mul, Quaternion.normSq_star, quaternion_normSq_unitary,
    one_mul, mul_one]

/-- At least the two diagonal signs have the same action; no quotient is needed. -/
theorem unitPairAction_neg_one_neg_one (X : Z) :
    unitPairAction (-1) (-1) X = X := by
  obtain ⟨z, rfl⟩ := pairChart.surjective X
  rw [unitPairAction_pairChart]
  simp [Unitary.coe_neg]

/-- The second sign acts by the Cartan coordinate swap, with both vectors negated. -/
theorem unitPairAction_one_neg_one_coordinates (X : Z) :
    unitPairAction 1 (-1) X = ⟨X.b, -X.w, -X.v, X.a⟩ := by
  obtain ⟨z, rfl⟩ := pairChart.surjective X
  rw [unitPairAction_pairChart]
  simp only [pairChart_apply, leftOdd_coordinates]
  ext i <;> (try fin_cases i) <;>
    simp [Unitary.coe_neg, quaternionEmbedding] <;> ring

/-- Reading both coefficients after quaternion conjugation reverses the lateral action. -/
theorem unitPairAction_raw (p q : unitary (Quaternion ℝ)) (a b : Quaternion ℝ) :
    unitPairAction p q (pairChart (star a, star b)) =
      pairChart (star ((p : Quaternion ℝ) * a * star (p : Quaternion ℝ)),
        star ((q : Quaternion ℝ) * b * star (p : Quaternion ℝ))) := by
  rw [unitPairAction_pairChart]
  simp only [star_mul, star_star, mul_assoc]

/-- The Cartan sign preserves the standard lattice, even though the inverse
quaternion chart uses halves. No such claim is made for arbitrary unit pairs. -/
theorem cartan_preserves_integer_points (X : ZornIntegerMatrix) :
    unitPairAction 1 (-1) (ZornIntegerMatrix.cast ℝ X) =
      ZornIntegerMatrix.cast ℝ ⟨X.b, -X.w, -X.v, X.a⟩ := by
  rw [unitPairAction_one_neg_one_coordinates]
  ext i <;> simp [ZornIntegerMatrix.cast]

/-- The odd unit forces the two factors to agree. Commuting with the even
Hamilton axes then forces this common unitary quaternion to be a sign. -/
theorem unitPairAction_kernel_iff (p q : unitary (Quaternion ℝ)) :
    (∀ X : Z, unitPairAction p q X = X) ↔
      (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1) := by
  constructor
  · intro h
    have fixed (a b : Quaternion ℝ) :
        ((p : Quaternion ℝ) * a * star (p : Quaternion ℝ),
         (p : Quaternion ℝ) * b * star (q : Quaternion ℝ)) = (a, b) :=
      pairChart.injective ((unitPairAction_pairChart p q (a, b)).symm.trans
        (h (pairChart (a, b))))
    have hpq : p = q := by
      have e : (p : Quaternion ℝ) * 1 * star (q : Quaternion ℝ) = 1 :=
        congrArg Prod.snd (fixed 0 1)
      apply Subtype.ext
      simpa only [mul_one, mul_assoc, Unitary.star_mul_self_of_mem q.property, one_mul]
        using congrArg (fun x : Quaternion ℝ => x * (q : Quaternion ℝ)) e
    have central (a : Quaternion ℝ) : (p : Quaternion ℝ) * a = a * (p : Quaternion ℝ) := by
      have e : (p : Quaternion ℝ) * a * star (p : Quaternion ℝ) = a :=
        congrArg Prod.fst (fixed a 0)
      simpa only [mul_assoc, Unitary.star_mul_self_of_mem p.property, mul_one]
        using congrArg (fun x : Quaternion ℝ => x * (p : Quaternion ℝ)) e
    have hs : star (p : Quaternion ℝ) = (p : Quaternion ℝ) := by
      have hi := central ⟨0, 1, 0, 0⟩
      have hj := central ⟨0, 0, 1, 0⟩
      apply QuaternionAlgebra.ext
      · exact Quaternion.re_star _
      · simpa [Quaternion.imK_mul] using
          congrArg (fun x : Quaternion ℝ => x.imK) hj.symm
      · simpa [Quaternion.imK_mul] using
          congrArg (fun x : Quaternion ℝ => x.imK) hi
      · simpa [Quaternion.imJ_mul] using
          congrArg (fun x : Quaternion ℝ => x.imJ) hi.symm
    have hsq := Unitary.star_mul_self_of_mem p.property
    rw [hs] at hsq
    rcases mul_self_eq_one_iff.mp hsq with hpos | hneg
    · have hp : p = 1 := Subtype.ext hpos
      exact Or.inl ⟨hp, hpq.symm.trans hp⟩
    · have hp : p = -1 := Subtype.ext hneg
      exact Or.inr ⟨hp, hpq.symm.trans hp⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact unitPairAction_one_one
    · exact unitPairAction_neg_one_neg_one

/-! ## Infinitesimal pair action on the seven trace-zero coordinates -/

/-- Polynomial extension of the two sandwiches in the left split-unit chart. -/
def pairPolynomial (p q : Quaternion ℝ) (z : Quaternion ℝ × Quaternion ℝ) :
    Quaternion ℝ × Quaternion ℝ :=
  (p * z.1 * star p, p * z.2 * star q)

theorem pairPolynomial_unitary (p q : unitary (Quaternion ℝ))
    (z : Quaternion ℝ × Quaternion ℝ) :
    pairChart (pairPolynomial p q z) = unitPairAction p q (pairChart z) :=
  (unitPairAction_pairChart p q z).symm

/-- The first factor acts by a commutator on the even component. -/
def pairGenerator (u v : Quaternion ℝ) :
    Module.End ℝ (Quaternion ℝ × Quaternion ℝ) where
  toFun z := (u * z.1 - z.1 * u, u * z.2 - z.2 * v)
  map_add' z w := by
    apply Prod.ext <;> simp [add_mul, mul_add] <;> abel
  map_smul' r z := by
    apply Prod.ext <;> simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

private theorem sandwich_expansion (u v a : Quaternion ℝ) (hv : star v = -v)
    (t : ℝ) :
    (1 + t • u) * a * star (1 + t • v) =
      a + t • (u * a - a * v) - t ^ 2 • (u * a * v) := by
  rw [star_add, star_one, Quaternion.star_smul, hv]
  simp only [add_mul, mul_add, one_mul, mul_one, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_neg, smul_neg, smul_sub, smul_add, smul_smul, sq]
  abel

/-- Exact first and second order terms. The affine perturbations themselves
need not be unitary for nonzero `t`. -/
theorem pairPolynomial_expansion (u v : Quaternion ℝ)
    (hu : star u = -u) (hv : star v = -v) (t : ℝ) (z : Quaternion ℝ × Quaternion ℝ) :
    pairPolynomial (1 + t • u) (1 + t • v) z =
      z + t • pairGenerator u v z - t ^ 2 • (u * z.1 * u, u * z.2 * v) := by
  apply Prod.ext
  · exact sandwich_expansion u u z.1 hu t
  · exact sandwich_expansion u v z.2 hv t

/-- The basis order is the three even imaginary axes followed by all four
odd quaternion coordinates. -/
def sevenInput (x : Fin 7 → ℝ) : Quaternion ℝ × Quaternion ℝ :=
  (⟨0, x 0, x 1, x 2⟩, ⟨x 3, x 4, x 5, x 6⟩)

def sevenOutput (z : Quaternion ℝ × Quaternion ℝ) : Fin 7 → ℝ :=
  ![z.1.imI, z.1.imJ, z.1.imK, z.2.re, z.2.imI, z.2.imJ, z.2.imK]

theorem sevenOutput_input (x : Fin 7 → ℝ) : sevenOutput (sevenInput x) = x := by
  funext i
  fin_cases i <;> rfl

theorem pairChart_trace (z : Quaternion ℝ × Quaternion ℝ) :
    ZornVectorMatrix.trace (pairChart z) = 2 * z.1.re := by
  rw [pairChart_apply, leftOdd_coordinates]
  simp [ZornVectorMatrix.trace, quaternionEmbedding]
  ring

theorem sevenInput_output_iff (z : Quaternion ℝ × Quaternion ℝ) :
    sevenInput (sevenOutput z) = z ↔ ZornVectorMatrix.trace (pairChart z) = 0 := by
  rw [pairChart_trace]
  constructor
  · intro h
    have e : 0 = z.1.re := congrArg (fun w : Quaternion ℝ × Quaternion ℝ => w.1.re) h
    rw [← e, mul_zero]
  · intro h
    have e : z.1.re = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    apply Prod.ext <;> apply QuaternionAlgebra.ext <;> simp [sevenInput, sevenOutput, e]

/-- The generator preserves the trace-zero sector, so dropping the first
scalar in the coordinate readout loses no component of its output. -/
theorem sevenInput_output_generator (u v : Quaternion ℝ) (z : Quaternion ℝ × Quaternion ℝ) :
    sevenInput (sevenOutput (pairGenerator u v z)) = pairGenerator u v z := by
  rw [sevenInput_output_iff, pairChart_trace]
  simp [pairGenerator]
  ring

/-- Column `j` is the square of the actual linear generator evaluated on the
`j`-th vector of the above seven-coordinate basis. -/
def generatorSquareMatrix (u v : Quaternion ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j =>
    sevenOutput (pairGenerator u v (pairGenerator u v
      (sevenInput (fun k => if k = j then 1 else 0)))) i

set_option maxHeartbeats 800000 in
theorem generatorSquareMatrix_trace (u v : Quaternion ℝ)
    (hu : star u = -u) (hv : star v = -v) :
    (generatorSquareMatrix u v).trace =
      -12 * Quaternion.normSq u - 4 * Quaternion.normSq v := by
  have hu0 := Quaternion.star_eq_neg.mp hu
  have hv0 := Quaternion.star_eq_neg.mp hv
  rw [Matrix.trace, Fin.sum_univ_seven]
  norm_num [Matrix.diag_apply, generatorSquareMatrix, sevenInput, sevenOutput,
    pairGenerator, Quaternion.normSq_def', hu0, hv0]
  ring

/-- Equal unit imaginary axes in the two factors give traces of the squared generators
`-12` and `-4`, respectively. -/
theorem generatorSquareMatrix_trace_axes :
    (generatorSquareMatrix ⟨0, 1, 0, 0⟩ 0).trace = -12 ∧
      (generatorSquareMatrix 0 ⟨0, 1, 0, 0⟩).trace = -4 := by
  have h : star (⟨0, 1, 0, 0⟩ : Quaternion ℝ) = -⟨0, 1, 0, 0⟩ :=
    Quaternion.star_eq_neg.mpr rfl
  have hz : star (0 : Quaternion ℝ) = -0 := by simp
  rw [generatorSquareMatrix_trace _ _ h hz, generatorSquareMatrix_trace _ _ hz h]
  norm_num [Quaternion.normSq_def']

end InfoGeometry.Algebra.IntegralZornAndSO4
