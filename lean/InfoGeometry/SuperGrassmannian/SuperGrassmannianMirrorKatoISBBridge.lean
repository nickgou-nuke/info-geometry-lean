/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# 5-Graded Super-Grassmannian Mirror Symmetry and Kato Overlap ISB Bridge

Lifts mirror-nuclei isospin symmetry breaking (ISB) into the coordinate-free
5-graded Super-Grassmannian framework:
- **Mirror Involution on the Krein Spectrahedron:** `mirrorConj T R := T * R * T` for
  an involutive parity-isospin swap `T^2 = 1`, preserving idempotence `R^2 = R` and
  Krein self-adjointness `J * star R * J = R`.
- **Kato Projection Overlap & Mirror Displacement:** `mirrorDisp T R_plus R_minus :=
  T * R_plus * T - R_minus` and `katoOverlap T R_plus R_minus := 1 - mirrorDisp^2`,
  satisfying Kato's identity `katoOverlap = (1 - katoSum)^2`, `katoOverlap * P = P * Q * P`,
  and exact commutation with both mirror-partner projectors.
- **5-Graded Parabolic Closure & Isovector Sum Law:** Under an adjoint parabolic grading
  `D * X - X * D = k • X`, `mirrorConj T` preserves all 5 grades `{-2, -1, 0, +1, +2}`,
  multiplication shifts grades additively (`j + k`), and any `T`-invariant additive
  trace functional satisfies the exact mirror isovector residual identity
  `τ (R_minus * O) + τ (R_plus * O) = -τ (mirrorDisp T R_plus R_minus * O)`.
- **Kato–Frobenius Super-Grassmannian ISB Bound:** For any symmetric observable `Oᵀ = O`,
  `(Tr((T R₊ T - R₋) O))^2 ≤ ‖T R₊ T - R₋‖_F^2 * ‖O‖_F^2`, proving that any surviving
  ISB expectation residual is bounded by the Super-Grassmannian Kato displacement norm.
-/

namespace InfoGeometry.SuperGrassmannian.SuperGrassmannianMirrorKatoISBBridge

section MirrorInvolutionAndKatoOverlap

variable {A : Type*} [Ring A]

/-- Conjugation of an operator or projector `R` by the mirror involution `T`. -/
def mirrorConj (T R : A) : A := T * R * T

/-- Kato mirror-symmetry displacement `P - Q` between `P = T * R_plus * T` and `Q = R_minus`. -/
def mirrorDisp (T R_plus R_minus : A) : A := mirrorConj T R_plus - R_minus

/-- Kato projector sum `P + Q` between `P = T * R_plus * T` and `Q = R_minus`. -/
def katoSum (T R_plus R_minus : A) : A := mirrorConj T R_plus + R_minus

/-- Kato overlap operator `Υ = 1 - (P - Q)^2`. -/
def katoOverlap (T R_plus R_minus : A) : A :=
  1 - mirrorDisp T R_plus R_minus * mirrorDisp T R_plus R_minus

theorem mirrorConj_mul (T X Y : A) (hT : T * T = 1) :
    mirrorConj T (X * Y) = mirrorConj T X * mirrorConj T Y := by
  dsimp [mirrorConj]
  calc
    T * (X * Y) * T = T * X * 1 * Y * T := by noncomm_ring
    _ = T * X * (T * T) * Y * T := by rw [hT]
    _ = T * X * T * (T * Y * T) := by noncomm_ring

theorem mirrorConj_involutive (T R : A) (hT : T * T = 1) :
    mirrorConj T (mirrorConj T R) = R := by
  dsimp [mirrorConj]
  calc
    T * (T * R * T) * T = (T * T) * R * (T * T) := by noncomm_ring
    _ = 1 * R * 1 := by rw [hT]
    _ = R := by noncomm_ring

theorem mirrorConj_preserves_idem (T R : A) (hT : T * T = 1) (hR : R * R = R) :
    mirrorConj T R * mirrorConj T R = mirrorConj T R := by
  rw [← mirrorConj_mul T R R hT, hR]

theorem mirrorConj_preserves_krein_selfadjoint [StarRing A]
    (T J R : A) (hT_star : star T = T) (hTJ : T * J = J * T) (hR : J * star R * J = R) :
    J * star (mirrorConj T R) * J = mirrorConj T R := by
  dsimp [mirrorConj]
  rw [star_mul, star_mul, hT_star]
  calc
    J * (T * (star R * T)) * J = (J * T) * star R * (T * J) := by noncomm_ring
    _ = (T * J) * star R * (J * T) := by rw [hTJ]
    _ = T * (J * star R * J) * T := by noncomm_ring
    _ = T * R * T := by rw [hR]

theorem exact_mirror_symmetry_iff_disp_zero (T R_plus R_minus : A) :
    mirrorConj T R_plus = R_minus ↔ mirrorDisp T R_plus R_minus = 0 :=
  sub_eq_zero.symm

theorem exact_mirror_symmetry_kato_unit (T R_plus R_minus : A)
    (hEq : mirrorConj T R_plus = R_minus) :
    katoOverlap T R_plus R_minus = 1 := by
  have hDisp : mirrorDisp T R_plus R_minus = 0 :=
    (exact_mirror_symmetry_iff_disp_zero T R_plus R_minus).mp hEq
  dsimp [katoOverlap]
  rw [hDisp]
  noncomm_ring

/-- Kato's complementary square identity: `1 - (P - Q)^2 = (1 - (P + Q))^2` for idempotents. -/
theorem katoOverlap_eq_one_sub_katoSum_sq (T R_plus R_minus : A)
    (hT : T * T = 1) (hPlus : R_plus * R_plus = R_plus) (hMinus : R_minus * R_minus = R_minus) :
    katoOverlap T R_plus R_minus =
      (1 - katoSum T R_plus R_minus) * (1 - katoSum T R_plus R_minus) := by
  have hP : mirrorConj T R_plus * mirrorConj T R_plus = mirrorConj T R_plus :=
    mirrorConj_preserves_idem T R_plus hT hPlus
  dsimp [katoOverlap, mirrorDisp, katoSum]
  set P := mirrorConj T R_plus
  set Q := R_minus
  calc
    1 - (P - Q) * (P - Q) = 1 - P * P + P * Q + Q * P - Q * Q := by noncomm_ring
    _ = 1 - P + P * Q + Q * P - Q := by rw [hP, hMinus]
    _ = 1 - 2 * P - 2 * Q + P * P + P * Q + Q * P + Q * Q := by rw [hP, hMinus]; noncomm_ring
    _ = (1 - (P + Q)) * (1 - (P + Q)) := by noncomm_ring

/-- Anticommutation of Kato displacement `(P - Q)` with `(1 - (P + Q))`. -/
theorem mirrorDisp_anticomm_one_sub_katoSum (T R_plus R_minus : A)
    (hT : T * T = 1) (hPlus : R_plus * R_plus = R_plus) (hMinus : R_minus * R_minus = R_minus) :
    mirrorDisp T R_plus R_minus * (1 - katoSum T R_plus R_minus) +
      (1 - katoSum T R_plus R_minus) * mirrorDisp T R_plus R_minus = 0 := by
  have hP : mirrorConj T R_plus * mirrorConj T R_plus = mirrorConj T R_plus :=
    mirrorConj_preserves_idem T R_plus hT hPlus
  dsimp [mirrorDisp, katoSum]
  set P := mirrorConj T R_plus
  set Q := R_minus
  have hExpand : (P - Q) * (1 - (P + Q)) + (1 - (P + Q)) * (P - Q) =
      -2 * (P * P) + 2 * P + 2 * (Q * Q) - 2 * Q := by noncomm_ring
  rw [hExpand, hP, hMinus]
  noncomm_ring

/-- Kato overlap intertwines `P * Q * P` on the mirror-conjugated projector `P = T R₊ T`. -/
theorem katoOverlap_mul_mirrorConj (T R_plus R_minus : A)
    (hT : T * T = 1) (hPlus : R_plus * R_plus = R_plus) (hMinus : R_minus * R_minus = R_minus) :
    katoOverlap T R_plus R_minus * mirrorConj T R_plus =
      mirrorConj T R_plus * R_minus * mirrorConj T R_plus := by
  have hP : mirrorConj T R_plus * mirrorConj T R_plus = mirrorConj T R_plus :=
    mirrorConj_preserves_idem T R_plus hT hPlus
  dsimp [katoOverlap, mirrorDisp]
  set P := mirrorConj T R_plus
  set Q := R_minus
  have hExpand : (1 - (P - Q) * (P - Q)) * P =
      P - (P * P) * P + P * Q * P + Q * (P * P) - (Q * Q) * P := by noncomm_ring
  rw [hExpand, hP, hMinus, hP]
  noncomm_ring

theorem katoOverlap_comm_mirrorConj (T R_plus R_minus : A)
    (hT : T * T = 1) (hPlus : R_plus * R_plus = R_plus) (hMinus : R_minus * R_minus = R_minus) :
    katoOverlap T R_plus R_minus * mirrorConj T R_plus =
      mirrorConj T R_plus * katoOverlap T R_plus R_minus := by
  have hP : mirrorConj T R_plus * mirrorConj T R_plus = mirrorConj T R_plus :=
    mirrorConj_preserves_idem T R_plus hT hPlus
  dsimp [katoOverlap, mirrorDisp]
  set P := mirrorConj T R_plus
  set Q := R_minus
  have hExpandL : (1 - (P - Q) * (P - Q)) * P =
      P - (P * P) * P + P * Q * P + Q * (P * P) - (Q * Q) * P := by noncomm_ring
  have hExpandR : P * (1 - (P - Q) * (P - Q)) =
      P - P * (P * P) + (P * P) * Q + P * Q * P - P * (Q * Q) := by noncomm_ring
  rw [hExpandL, hExpandR, hP, hMinus, hP]
  noncomm_ring

theorem katoOverlap_comm_partner (T R_plus R_minus : A)
    (hT : T * T = 1) (hPlus : R_plus * R_plus = R_plus) (hMinus : R_minus * R_minus = R_minus) :
    katoOverlap T R_plus R_minus * R_minus =
      R_minus * katoOverlap T R_plus R_minus := by
  have hP : mirrorConj T R_plus * mirrorConj T R_plus = mirrorConj T R_plus :=
    mirrorConj_preserves_idem T R_plus hT hPlus
  dsimp [katoOverlap, mirrorDisp]
  set P := mirrorConj T R_plus
  set Q := R_minus
  have hExpandL : (1 - (P - Q) * (P - Q)) * Q =
      Q - (P * P) * Q + P * (Q * Q) + Q * P * Q - Q * (Q * Q) := by noncomm_ring
  have hExpandR : Q * (1 - (P - Q) * (P - Q)) =
      Q - Q * (P * P) + Q * (P * Q) + (Q * Q) * P - Q * (Q * Q) := by noncomm_ring
  rw [hExpandL, hExpandR, hP, hMinus, hMinus]
  noncomm_ring

end MirrorInvolutionAndKatoOverlap

section FiveGradedParabolicSymmetry

variable {A : Type*} [Ring A]

/-- Adjoint parabolic degree `k` with respect to the grading operator `D`: `D*X - X*D = k • X`. -/
def hasParabolicGrade (D : A) (k : ℤ) (X : A) : Prop :=
  D * X - X * D = k • X

theorem mirrorConj_preserves_grade (D T X : A) (k : ℤ)
    (hDT : D * T = T * D) (hX : hasParabolicGrade D k X) :
    hasParabolicGrade D k (mirrorConj T X) := by
  dsimp [hasParabolicGrade, mirrorConj] at hX ⊢
  have hk : T * (k : A) = (k : A) * T := (Int.cast_commute k T).symm.eq
  calc
    D * (T * X * T) - (T * X * T) * D
        = (D * T) * X * T - T * X * (T * D) := by noncomm_ring
    _ = (T * D) * X * T - T * X * (D * T) := by rw [hDT]
    _ = T * (D * X - X * D) * T := by noncomm_ring
    _ = T * (k • X) * T := by rw [hX]
    _ = (T * (k : A)) * X * T := by rw [zsmul_eq_mul]; noncomm_ring
    _ = ((k : A) * T) * X * T := by rw [hk]
    _ = k • (T * X * T) := by rw [zsmul_eq_mul]; noncomm_ring

theorem fiveGrade_mul_closure (D X Y : A) (j k : ℤ)
    (hX : hasParabolicGrade D j X) (hY : hasParabolicGrade D k Y) :
    hasParabolicGrade D (j + k) (X * Y) := by
  dsimp [hasParabolicGrade] at hX hY ⊢
  have hk : X * (k : A) = (k : A) * X := (Int.cast_commute k X).symm.eq
  calc
    D * (X * Y) - (X * Y) * D
        = (D * X - X * D) * Y + X * (D * Y - Y * D) := by noncomm_ring
    _ = (j • X) * Y + X * (k • Y) := by rw [hX, hY]
    _ = (j : A) * X * Y + (X * (k : A)) * Y := by rw [zsmul_eq_mul, zsmul_eq_mul]; noncomm_ring
    _ = (j : A) * X * Y + ((k : A) * X) * Y := by rw [hk]
    _ = (j + k) • (X * Y) := by rw [zsmul_eq_mul, Int.cast_add]; noncomm_ring

theorem fiveGrade_commutator_closure (D X Y : A) (j k : ℤ)
    (hX : hasParabolicGrade D j X) (hY : hasParabolicGrade D k Y) :
    hasParabolicGrade D (j + k) (X * Y - Y * X) := by
  have hXY := fiveGrade_mul_closure D X Y j k hX hY
  have hYX := fiveGrade_mul_closure D Y X k j hY hX
  dsimp [hasParabolicGrade] at hXY hYX ⊢
  calc
    D * (X * Y - Y * X) - (X * Y - Y * X) * D
        = (D * (X * Y) - (X * Y) * D) - (D * (Y * X) - (Y * X) * D) := by noncomm_ring
    _ = (j + k) • (X * Y) - (k + j) • (Y * X) := by rw [hXY, hYX]
    _ = (j + k) • (X * Y - Y * X) := by rw [add_comm k j, zsmul_sub]

/-- Isoscalar / isovector doubled splitting `2 • O = O_is + O_iv` under `mirrorConj T`. -/
theorem mirror_isoscalar_isovector_split (T O : A) (hT : T * T = 1) :
    2 • O = (O + mirrorConj T O) + (O - mirrorConj T O) ∧
      mirrorConj T (O + mirrorConj T O) = (O + mirrorConj T O) ∧
      mirrorConj T (O - mirrorConj T O) = -(O - mirrorConj T O) := by
  have hInv := mirrorConj_involutive T O hT
  have hAdd : mirrorConj T (O + mirrorConj T O) = mirrorConj T O + mirrorConj T (mirrorConj T O) := by
    dsimp [mirrorConj]; noncomm_ring
  have hSub : mirrorConj T (O - mirrorConj T O) = mirrorConj T O - mirrorConj T (mirrorConj T O) := by
    dsimp [mirrorConj]; noncomm_ring
  refine ⟨by rw [two_nsmul]; abel, ?_, ?_⟩
  · rw [hAdd, hInv, add_comm]
  · rw [hSub, hInv]; abel

/-- Exact trace-level mirror isovector sum law: for an isovector observable (`T O T = -O`)
and a `T`-invariant additive functional `τ`, the mirror-pair sum equals `-τ (mirrorDisp * O)`. -/
theorem mirror_isovector_sum_eq_neg_disp {M : Type*} [AddCommGroup M]
    (τ : A →+ M) (T R_plus R_minus O : A)
    (hT : T * T = 1)
    (hTau : ∀ X : A, τ (mirrorConj T X) = τ X)
    (hIsovector : mirrorConj T O = -O) :
    τ (R_minus * O) + τ (R_plus * O) = -τ (mirrorDisp T R_plus R_minus * O) := by
  have hPlusConj : τ (R_plus * O) = -τ (mirrorConj T R_plus * O) := by
    calc
      τ (R_plus * O) = τ (mirrorConj T (R_plus * O)) := (hTau (R_plus * O)).symm
      _ = τ (mirrorConj T R_plus * mirrorConj T O) := by rw [mirrorConj_mul T R_plus O hT]
      _ = τ (mirrorConj T R_plus * (-O)) := by rw [hIsovector]
      _ = τ (-(mirrorConj T R_plus * O)) := by rw [mul_neg]
      _ = -τ (mirrorConj T R_plus * O) := map_neg τ _
  calc
    τ (R_minus * O) + τ (R_plus * O)
        = τ (R_minus * O) + -τ (mirrorConj T R_plus * O) := by rw [hPlusConj]
    _ = τ (R_minus * O - mirrorConj T R_plus * O) := by
        rw [← sub_eq_add_neg, ← map_sub τ]
    _ = τ (-(mirrorDisp T R_plus R_minus * O)) := by
        congr 1
        dsimp [mirrorDisp]
        noncomm_ring
    _ = -τ (mirrorDisp T R_plus R_minus * O) := map_neg τ _

/-- Under exact mirror symmetry (`T R₊ T = R₋`), any isovector mirror-pair sum vanishes. -/
theorem exact_mirror_annihilates_isovector_sum {M : Type*} [AddCommGroup M]
    (τ : A →+ M) (T R_plus R_minus O : A)
    (hT : T * T = 1)
    (hTau : ∀ X : A, τ (mirrorConj T X) = τ X)
    (hIsovector : mirrorConj T O = -O)
    (hMirror : mirrorConj T R_plus = R_minus) :
    τ (R_minus * O) + τ (R_plus * O) = 0 := by
  rw [mirror_isovector_sum_eq_neg_disp τ T R_plus R_minus O hT hTau hIsovector]
  have hDisp : mirrorDisp T R_plus R_minus = 0 :=
    (exact_mirror_symmetry_iff_disp_zero T R_plus R_minus).mp hMirror
  rw [hDisp, zero_mul, map_zero, neg_zero]

end FiveGradedParabolicSymmetry

section KatoFrobeniusCauchySchwarz

/-- Frobenius inner product on real `n × n` matrices: `⟨A, B⟩_F = ∑ i j, A i j * B i j`. -/
def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Squared Frobenius norm `‖A‖_F^2 = ∑ i j, A i j * A i j`. -/
def frobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frobInner A A

/-- **Kato–Frobenius Super-Grassmannian ISB Bound:**
For any symmetric observable `Oᵀ = O`, the squared mirror expectation residual
`(Tr((T R₊ T - R₋) O))^2` is bounded by `‖T R₊ T - R₋‖_F^2 * ‖O‖_F^2`. -/
theorem kato_frobenius_isb_cauchy_schwarz {n : ℕ}
    (T R_plus R_minus O : Matrix (Fin n) (Fin n) ℝ) (hO : O.transpose = O) :
    (Matrix.trace (mirrorDisp T R_plus R_minus * O)) ^ 2 ≤
      frobNormSq (mirrorDisp T R_plus R_minus) * frobNormSq O := by
  set ΔR := mirrorDisp T R_plus R_minus
  have hTr : Matrix.trace (ΔR * O) = ∑ p : Fin n × Fin n, ΔR p.1 p.2 * O p.1 p.2 := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hOji : O j i = O i j := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hO i) j
    rw [hOji]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => ΔR p.1 p.2) (fun p => O p.1 p.2)
  have hNormL : frobNormSq ΔR = ∑ p : Fin n × Fin n, (ΔR p.1 p.2) ^ 2 := by
    dsimp [frobNormSq, frobInner]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => (sq (ΔR i j)).symm
  have hNormR : frobNormSq O = ∑ p : Fin n × Fin n, (O p.1 p.2) ^ 2 := by
    dsimp [frobNormSq, frobInner]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => (sq (O i j)).symm
  rw [hTr, hNormL, hNormR]
  exact hCS

/-- Under exact mirror symmetry (`T R₊ T = R₋`), the Kato Frobenius displacement norm vanishes. -/
theorem exact_mirror_zero_kato_frob_norm {n : ℕ}
    (T R_plus R_minus : Matrix (Fin n) (Fin n) ℝ)
    (hMirror : mirrorConj T R_plus = R_minus) :
    frobNormSq (mirrorDisp T R_plus R_minus) = 0 := by
  have hDisp : mirrorDisp T R_plus R_minus = 0 :=
    (exact_mirror_symmetry_iff_disp_zero T R_plus R_minus).mp hMirror
  simp [frobNormSq, frobInner, hDisp]

end KatoFrobeniusCauchySchwarz

section ConcreteMatrixWitness

/-- Concrete 2×2 isospin-swap involution `σ_x`. -/
def matIsoSwap : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- Concrete 2×2 proton projector `diag(1, 0)`. -/
def matProjP : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

theorem mirror_involution_sq_one : matIsoSwap * matIsoSwap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matIsoSwap, Matrix.mul_apply]

theorem mirror_involution_noncomm_witness : matIsoSwap * matProjP ≠ matProjP * matIsoSwap := by
  intro hEq
  have hEntry := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hEq
  simp [matIsoSwap, matProjP, Matrix.mul_apply] at hEntry

end ConcreteMatrixWitness

end InfoGeometry.SuperGrassmannian.SuperGrassmannianMirrorKatoISBBridge
