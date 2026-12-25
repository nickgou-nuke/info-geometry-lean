/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import InfoGeometry.QuantumContext.MatrixGNS

/-!
# Tracial GNS–Adjoint Bridge, Weighted Inertia Tensor, Cyclic Gap & Graded Entailment

Formalizes Priority Adapters 1, 2, 4, and 5 of the Grammar–GNS–Cartan–Hopf
literature synthesis using lightweight matrix and finite-sum identities:
1. **Tracial GNS–Adjoint & Cartan Bridge**: for `[x, y] = -2 (x × y)` represented
   by `adMat x : Matrix (Fin 3) (Fin 3) ℝ` and uniform tracial GNS pairing
   `tracialGNS A B = (1 / 3) * trace (Aᵀ * B)`:
   - `(adMat x)ᵀ = -(adMat x)`
   - `dotProduct x y = (3 / 8) * tracialGNS (adMat x) (adMat y)`
   - `cartanHat x y z = -(3 / 16) * tracialGNS (adMat x) (adMat y * adMat z - adMat z * adMat y)`.
2. **Weighted GNS Inertia Tensor**:
   `trace (R * (adMat x)ᵀ * adMat y) = 4 * (dotProduct x y * trace R - dotProduct x (R *ᵥ y))`,
   specializing on normalized diagonals `∑ p = 1` to `4 * ∑ i, (1 - p i) * x i * y i`
   with positive semidefiniteness for probability diagonals, strict positivity
   exactly when every coordinate weight is below one, and vanishing along a
   rank-one state direction `v`.
3. **Quantitative Cyclic Hull Obstruction**: `Q = (1/12) !![1, 10, 1; 10, 1, 1; 1, 1, 10]`
   has distance `≥ 3/8` from every matrix `P` satisfying `P 0 0 = P 2 2`.
4. **Measure-and-Prepare Channel & Graded Löwner Entailment**:
   `eventDensity`, `mpChannel`, `mpChannel_diag_event`, and inclusion monotonicity
   `(p S / p T) * qForm (normDensity T_feat S) v ≤ qForm (normDensity T_feat T) v`.
-/

noncomputable section

namespace InfoGeometry.Canonical.TracialGNSAdjointInertiaBridge

open Matrix
open scoped BigOperators

section TracialGNSAdjoint

/-- Matrix of `ad_x(y) = -2 (x × y)` in standard `ℝ³` coordinates. -/
def adMat (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 2 * x 2, -2 * x 1; -2 * x 2, 0, 2 * x 0; 2 * x 1, -2 * x 0, 0]

/-- Euclidean cross product in the repository's `Fin 3 → ℝ` coordinates. -/
def cross3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Compact bracket represented by `adMat`: `[x,y] = -2 (x × y)`. -/
def compactBracket3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ := (-2 : ℝ) • cross3 x y

/-- The concrete adjoint matrix acts on a vector by the compact bracket. -/
theorem adMat_mulVec (x y : Fin 3 → ℝ) : adMat x *ᵥ y = compactBracket3 x y := by
  ext i
  fin_cases i <;>
    simp [adMat, compactBracket3, cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private lemma mat3_mul_apply (M N : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j := by
  erw [Matrix.mul_apply]
  rw [Fin.sum_univ_three]

theorem adMat_transpose (x : Fin 3 → ℝ) : (adMat x)ᵀ = -(adMat x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adMat]

/-- Uniform tracial real GNS inner product `ω(Aᵀ B) = (1/3) tr(Aᵀ B)` on `M₃(ℝ)`. -/
noncomputable def tracialGNS (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 3 : ℝ) * Matrix.trace (Aᵀ * B)

/-- Density matrix for the uniform trace state on `M₃(ℝ)`. -/
def uniformTraceDensity : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun _ : Fin 3 => (1 / 3 : ℝ)

/-- The uniform density has unit trace. -/
theorem uniformTraceDensity_trace : Matrix.trace uniformTraceDensity = 1 := by
  simp [uniformTraceDensity, Matrix.trace_diagonal]

/-- The existing matrix GNS form is positive on the uniform trace density. -/
theorem uniformTraceGNS_self_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ InfoGeometry.QuantumContext.MatrixGNS.gnsInner uniformTraceDensity A A := by
  simpa [uniformTraceDensity] using
    InfoGeometry.QuantumContext.MatrixGNS.gnsInner_self_nonneg
      (fun _ : Fin 3 => (1 / 3 : ℝ)) (by intro i; norm_num) A

/-- The uniform trace state is faithful in the existing finite matrix GNS
construction. -/
theorem uniformTraceGNS_faithful (A : Matrix (Fin 3) (Fin 3) ℝ) :
    InfoGeometry.QuantumContext.MatrixGNS.gnsLeftIdeal uniformTraceDensity A ↔ A = 0 := by
  simpa [uniformTraceDensity] using
    InfoGeometry.QuantumContext.MatrixGNS.gnsLeftIdeal_faithful
      (fun _ : Fin 3 => (1 / 3 : ℝ)) (by intro i; norm_num) A

/-- The pairing used by the adjoint-metric bridge is exactly the existing finite
matrix GNS inner form at the uniform trace density. -/
theorem tracialGNS_eq_matrixGNS (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    tracialGNS A B =
      InfoGeometry.QuantumContext.MatrixGNS.gnsInner uniformTraceDensity A B := by
  calc
    tracialGNS A B = (1 / 3 : ℝ) * ∑ i, (Aᵀ * B) i i := by rfl
    _ = ∑ i, (1 / 3 : ℝ) * (Aᵀ * B) i i := by rw [Finset.mul_sum]
    _ = InfoGeometry.QuantumContext.MatrixGNS.gnsInner uniformTraceDensity A B := by
      rw [InfoGeometry.QuantumContext.MatrixGNS.gnsInner_eq_trace,
        uniformTraceDensity,
        InfoGeometry.QuantumContext.MatrixGNS.diagonal_trace_mul]

/-- Compact invariant Killing-normalized metric `g(x, y) = ∑ x_i y_i`. -/
def euclid3 (x y : Fin 3 → ℝ) : ℝ :=
  dotProduct x y

/-- Normalized Cartan three-form `(1/16) tr(ad_x [ad_y, ad_z])`. -/
noncomputable def cartanHat (x y z : Fin 3 → ℝ) : ℝ :=
  (1 / 16 : ℝ) * Matrix.trace (adMat x * (adMat y * adMat z - adMat z * adMat y))

theorem killing_eq_neg_eight_euclid (x y : Fin 3 → ℝ) :
    Matrix.trace (adMat x * adMat y) = -8 * euclid3 x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    adMat, euclid3, dotProduct, of_apply, cons_val_zero, cons_val_one, cons_val_two,
    tail_cons, head_cons]
  ring

/-- The commutator of the concrete adjoint matrices represents the same
compact bracket, establishing the adjoint representation law on `ℝ³`. -/
theorem adMat_commutator (y z : Fin 3 → ℝ) :
    adMat y * adMat z - adMat z * adMat y = adMat (compactBracket3 y z) := by
  ext i j
  simp only [Matrix.sub_apply, mat3_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [adMat, compactBracket3, cross3] <;>
    ring

/-- The adjoint-matrix model is faithful: equality of its operators determines
the underlying vector in the compact three-dimensional Lie algebra. -/
theorem adMat_injective : Function.Injective adMat := by
  intro x y h
  have h0 : 2 * x 0 = 2 * y 0 := by
    have hxy := congrFun (congrFun h 1) 2
    simpa [adMat] using hxy
  have h1 : -2 * x 1 = -2 * y 1 := by
    have hxy := congrFun (congrFun h 0) 2
    simpa [adMat] using hxy
  have h2 : 2 * x 2 = 2 * y 2 := by
    have hxy := congrFun (congrFun h 0) 1
    simpa [adMat] using hxy
  have hx0 : x 0 = y 0 :=
    mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h0
  have hx1 : x 1 = y 1 :=
    mul_left_cancel₀ (by norm_num : (-2 : ℝ) ≠ 0) h1
  have hx2 : x 2 = y 2 :=
    mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h2
  funext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2

/-- Explicit non-commutativity witness for `3 × 3` matrices in the adjoint model:
`[ad_{e₀}, ad_{e₁}] ≠ 0`. -/
theorem adMat_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨adMat ![1, 0, 0], adMat ![0, 1, 0], fun h => ?_⟩
  have hcomm : adMat ![1, 0, 0] * adMat ![0, 1, 0] -
      adMat ![0, 1, 0] * adMat ![1, 0, 0] = 0 := sub_eq_zero.mpr h
  rw [adMat_commutator] at hcomm
  have h01 := congrFun (congrFun hcomm 0) 1
  simp [adMat, compactBracket3, cross3] at h01

theorem euclid3_eq_tracialGNS (x y : Fin 3 → ℝ) :
    euclid3 x y = (3 / 8 : ℝ) * tracialGNS (adMat x) (adMat y) := by
  dsimp only [tracialGNS]
  rw [adMat_transpose, Matrix.neg_mul, Matrix.trace_neg, killing_eq_neg_eight_euclid]
  rw [neg_mul, neg_neg, ← mul_assoc, ← mul_assoc]
  rw [show (3 / 8 : ℝ) * (1 / 3 : ℝ) * 8 = 1 by norm_num, one_mul]

/-- The compact metric identity stated directly in the repository's matrix GNS
construction, specialized to the uniform trace density. -/
theorem euclid3_eq_uniformMatrixGNS (x y : Fin 3 → ℝ) :
    euclid3 x y = (3 / 8 : ℝ) *
      InfoGeometry.QuantumContext.MatrixGNS.gnsInner uniformTraceDensity
        (adMat x) (adMat y) := by
  rw [← tracialGNS_eq_matrixGNS]
  exact euclid3_eq_tracialGNS x y

/-- The adjoint representation does not collapse a nonzero Lie vector in the
uniform-trace matrix GNS space: its squared GNS norm is strictly positive. -/
theorem uniformMatrixGNS_adMat_self_pos (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    0 < InfoGeometry.QuantumContext.MatrixGNS.gnsInner uniformTraceDensity
      (adMat x) (adMat x) := by
  have hsupp : ∃ i : Fin 3, x i ≠ 0 := by
    by_contra h
    apply hx
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hsupp
  have hdot : 0 < euclid3 x x := by
    unfold euclid3 dotProduct
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hscaled : 0 < (3 / 8 : ℝ) *
      InfoGeometry.QuantumContext.MatrixGNS.gnsInner uniformTraceDensity
        (adMat x) (adMat x) := by
    rw [← euclid3_eq_uniformMatrixGNS x x]
    exact hdot
  have hcoeff : 0 < (3 / 8 : ℝ) := by norm_num
  linarith

theorem cartanHat_eq_tracialGNS (x y z : Fin 3 → ℝ) :
    cartanHat x y z =
      -(3 / 16 : ℝ) * tracialGNS (adMat x) (adMat y * adMat z - adMat z * adMat y) := by
  dsimp only [cartanHat, tracialGNS]
  rw [adMat_transpose, Matrix.neg_mul, Matrix.trace_neg,
    mul_neg, neg_mul_neg, ← mul_assoc,
    show (3 / 16 : ℝ) * (1 / 3 : ℝ) = (1 / 16 : ℝ) by norm_num]

/-- In the chosen compact-bracket normalization, the normalized Cartan form
reduces to the Euclidean scalar triple product. -/
theorem cartanHat_eq_scalarTriple (x y z : Fin 3 → ℝ) :
    cartanHat x y z = dotProduct x (cross3 y z) := by
  dsimp only [cartanHat]
  rw [adMat_commutator, killing_eq_neg_eight_euclid]
  simp only [euclid3, compactBracket3, cross3, dotProduct, Fin.sum_univ_three,
    smul_eq_mul, Pi.smul_apply]
  ring

/-- The normalized Cartan form paired through the existing finite matrix GNS
inner form, with its commutator taken before applying the GNS pairing. -/
theorem cartanHat_eq_uniformMatrixGNS (x y z : Fin 3 → ℝ) :
    cartanHat x y z = -(3 / 16 : ℝ) *
      InfoGeometry.QuantumContext.MatrixGNS.gnsInner uniformTraceDensity
        (adMat x) (adMat y * adMat z - adMat z * adMat y) := by
  rw [← tracialGNS_eq_matrixGNS]
  exact cartanHat_eq_tracialGNS x y z

end TracialGNSAdjoint

section WeightedInertiaTensor

/-- Weighted GNS form `tr(R * ad_xᵀ * ad_y)` for any `3×3` matrix `R`. -/
def weightedGNS (R : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  Matrix.trace (R * ((adMat x)ᵀ * adMat y))

/-- Exact identification of `weightedGNS R x y` with `4` times the moment-of-inertia
bilinear expression `4 ((x · y) tr R - xᵀ R y)`. This is an algebraic identity
for every real `3 × 3` matrix `R`; symmetry and positivity are not required. -/
theorem weightedGNS_eq_inertia (R : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) :
    weightedGNS R x y = 4 * (dotProduct x y * Matrix.trace R - dotProduct x (R *ᵥ y)) := by
  dsimp only [weightedGNS]
  rw [adMat_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    adMat, Fin.sum_univ_three]
  ring

theorem weightedGNS_diagonal_prob (p x y : Fin 3 → ℝ) (hp : ∑ i, p i = 1) :
    weightedGNS (Matrix.diagonal p) x y = 4 * ∑ i : Fin 3, (1 - p i) * x i * y i := by
  rw [weightedGNS_eq_inertia _, Matrix.trace_diagonal, hp, mul_one]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  ring

/-- A normalized nonnegative diagonal state induces a positive semidefinite
weighted adjoint form. The normalization is what bounds each weight by one. -/
theorem weightedGNS_diagonal_prob_nonneg (p x : Fin 3 → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    0 ≤ weightedGNS (Matrix.diagonal p) x x := by
  rw [weightedGNS_diagonal_prob p x x hp_sum]
  have hterms : ∀ i : Fin 3, 0 ≤ (1 - p i) * x i * x i := by
    intro i
    have hpi : p i ≤ 1 := by
      calc
        p i ≤ ∑ j : Fin 3, p j := Finset.single_le_sum
          (fun j _ => hp_nonneg j) (Finset.mem_univ i)
        _ = 1 := hp_sum
    calc
      0 ≤ (1 - p i) * (x i * x i) :=
        mul_nonneg (sub_nonneg.mpr hpi) (mul_self_nonneg (x i))
      _ = (1 - p i) * x i * x i := by ring
  exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
    (Finset.sum_nonneg fun i _ => hterms i)

/-- If every normalized weight is strictly below one, the weighted adjoint form
is positive on every nonzero vector. For a probability vector this is exactly
the nondegenerate case; a point mass has a null direction as shown below. -/
theorem weightedGNS_diagonal_prob_pos (p x : Fin 3 → ℝ)
    (hp_sum : ∑ i, p i = 1) (hp_lt_one : ∀ i, p i < 1) (hx : x ≠ 0) :
    0 < weightedGNS (Matrix.diagonal p) x x := by
  rw [weightedGNS_diagonal_prob p x x hp_sum]
  have hx_support : ∃ i : Fin 3, x i ≠ 0 := by
    by_contra h
    apply hx
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  have hterms : ∀ i : Fin 3, 0 ≤ (1 - p i) * x i * x i := by
    intro i
    have hweight : 0 ≤ 1 - p i := (sub_nonneg.mpr (le_of_lt (hp_lt_one i)))
    calc
      0 ≤ (1 - p i) * (x i * x i) := mul_nonneg hweight (mul_self_nonneg (x i))
      _ = (1 - p i) * x i * x i := by ring
  obtain ⟨i, hi⟩ := hx_support
  have hpositive : 0 < (1 - p i) * x i * x i := by
    have hweight : 0 < 1 - p i := sub_pos.mpr (hp_lt_one i)
    have hsquare : 0 < x i * x i := mul_self_pos.mpr hi
    calc
      0 < (1 - p i) * (x i * x i) := mul_pos hweight hsquare
      _ = (1 - p i) * x i * x i := by ring
  have hsum : 0 < ∑ i : Fin 3, (1 - p i) * x i * x i :=
    Finset.sum_pos' (fun j _ => hterms j) ⟨i, Finset.mem_univ i, hpositive⟩
  exact mul_pos (by norm_num : (0 : ℝ) < 4) hsum

/-- Exact positive-definiteness criterion for a normalized diagonal state:
the weighted adjoint form is positive on every nonzero vector iff no coordinate
has full probability mass; a point mass fails on its corresponding basis vector. -/
theorem weightedGNS_diagonal_prob_pos_iff (p : Fin 3 → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    (∀ x : Fin 3 → ℝ, x ≠ 0 →
      0 < weightedGNS (Matrix.diagonal p) x x) ↔ ∀ i, p i < 1 := by
  constructor
  · intro hpos i
    by_contra hnot
    have hle : p i ≤ 1 := by
      calc
        p i ≤ ∑ j : Fin 3, p j := Finset.single_le_sum
          (fun j _ => hp_nonneg j) (Finset.mem_univ i)
        _ = 1 := hp_sum
    have heq : p i = 1 := le_antisymm hle (le_of_not_gt hnot)
    let e : Fin 3 → ℝ := Pi.single i 1
    have he : e ≠ 0 := by
      intro hz
      have hzi : e i = 0 := congrFun hz i
      have hei : e i = 1 := by simp [e]
      rw [hei] at hzi
      norm_num at hzi
    have hzero : weightedGNS (Matrix.diagonal p) e e = 0 := by
      rw [weightedGNS_diagonal_prob p e e hp_sum]
      simp [e, heq, Pi.single_apply]
    have hstrict := hpos e he
    rw [hzero] at hstrict
    exact (lt_irrefl 0) hstrict
  · intro hlt x hx
    exact weightedGNS_diagonal_prob_pos p x hp_sum hlt hx

theorem weightedGNS_rankOne_null (v : Fin 3 → ℝ) :
    weightedGNS (Matrix.of fun i j => v i * v j) v v = 0 := by
  rw [weightedGNS_eq_inertia _]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_three]
  ring

/-- A single point mass contributes its classical inertia bilinear form to the
weighted adjoint metric. -/
theorem weightedGNS_rankOne_inertia (r x y : Fin 3 → ℝ) :
    weightedGNS (Matrix.of fun i j => r i * r j) x y =
      4 * (dotProduct x y * dotProduct r r - dotProduct x r * dotProduct r y) := by
  rw [weightedGNS_eq_inertia _]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_three]
  ring

/-- For a finite weighted collection of points, the adjoint metric is the sum
of their individual inertia contributions. This is the discrete second-moment
decomposition, with no positivity assumption on the real weights. -/
theorem weightedGNS_finiteMasses {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Fin 3 → ℝ) (x y : Fin 3 → ℝ) :
    weightedGNS (∑ a, w a • Matrix.of fun i j => r a i * r a j) x y =
      4 * ∑ a, w a *
        (dotProduct x y * dotProduct (r a) (r a) -
          dotProduct x (r a) * dotProduct (r a) y) := by
  calc
    weightedGNS (∑ a, w a • Matrix.of fun i j => r a i * r a j) x y =
        ∑ a, w a * weightedGNS (Matrix.of fun i j => r a i * r a j) x y := by
      simp only [weightedGNS, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
        Matrix.trace_smul, smul_eq_mul]
    _ = ∑ a, w a * (4 *
          (dotProduct x y * dotProduct (r a) (r a) -
            dotProduct x (r a) * dotProduct (r a) y)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [weightedGNS_rankOne_inertia]
    _ = 4 * ∑ a, w a *
          (dotProduct x y * dotProduct (r a) (r a) -
            dotProduct x (r a) * dotProduct (r a) y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring

/-- The Euclidean triple-product identity converts each point-mass inertia
term into a cross-product pairing. -/
theorem cross3_dot_cross3 (x y r : Fin 3 → ℝ) :
    dotProduct (cross3 x r) (cross3 y r) =
      dotProduct x y * dotProduct r r - dotProduct x r * dotProduct r y := by
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

private theorem dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ dotProduct v v := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem dotProduct_self_pos_iff (v : Fin 3 → ℝ) :
    0 < dotProduct v v ↔ v ≠ 0 := by
  constructor
  · intro h hv
    subst v
    simp [dotProduct] at h
  · intro hv
    have hsupp : ∃ i : Fin 3, v i ≠ 0 := by
      by_contra h
      apply hv
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hsupp
    unfold dotProduct
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Cross-product form of the finite-mass inertia decomposition. For a single
direction `x`, each summand is a nonnegative squared transverse component when
the weights are nonnegative. -/
theorem weightedGNS_finiteMasses_crossProduct {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Fin 3 → ℝ) (x y : Fin 3 → ℝ) :
    weightedGNS (∑ a, w a • Matrix.of fun i j => r a i * r a j) x y =
      4 * ∑ a, w a * dotProduct (cross3 x (r a)) (cross3 y (r a)) := by
  rw [weightedGNS_finiteMasses]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [cross3_dot_cross3]

/-- Nonnegative point masses induce a positive semidefinite weighted adjoint
form, expressed through the squared transverse cross-product components. -/
theorem weightedGNS_finiteMasses_nonneg {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Fin 3 → ℝ) (hw : ∀ a, 0 ≤ w a) (x : Fin 3 → ℝ) :
    0 ≤ weightedGNS (∑ a, w a • Matrix.of fun i j => r a i * r a j) x x := by
  rw [weightedGNS_finiteMasses_crossProduct]
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
  exact Finset.sum_nonneg fun a _ =>
    mul_nonneg (hw a) (dotProduct_self_nonneg (cross3 x (r a)))

/-- With strictly positive atom weights, the finite-mass inertia form is
positive in direction `x` exactly when at least one support vector has a
nonzero transverse component relative to `x`. -/
theorem weightedGNS_finiteMasses_pos_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Fin 3 → ℝ) (hw : ∀ a, 0 < w a) (x : Fin 3 → ℝ) :
    0 < weightedGNS (∑ a, w a • Matrix.of fun i j => r a i * r a j) x x ↔
      ∃ a, cross3 x (r a) ≠ 0 := by
  rw [weightedGNS_finiteMasses_crossProduct]
  constructor
  · intro hpos
    by_contra hnone
    have hz : ∀ a, cross3 x (r a) = 0 := by
      intro a
      by_contra ha
      exact hnone ⟨a, ha⟩
    simp [hz] at hpos
  · rintro ⟨a, ha⟩
    have hterm : 0 < w a * dotProduct (cross3 x (r a)) (cross3 x (r a)) :=
      mul_pos (hw a) ((dotProduct_self_pos_iff (cross3 x (r a))).2 ha)
    have hterms : ∀ b ∈ (Finset.univ : Finset ι),
        0 ≤ w b * dotProduct (cross3 x (r b)) (cross3 x (r b)) := by
      intro b hb
      exact mul_nonneg (hw b).le (dotProduct_self_nonneg _)
    have hsum : 0 < ∑ b, w b *
        dotProduct (cross3 x (r b)) (cross3 x (r b)) :=
      Finset.sum_pos' hterms ⟨a, Finset.mem_univ a, hterm⟩
    exact mul_pos (by norm_num : (0 : ℝ) < 4) hsum

/-- The null directions of the finite-mass inertia form are exactly those
parallel to every support vector. -/
theorem weightedGNS_finiteMasses_eq_zero_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Fin 3 → ℝ) (hw : ∀ a, 0 < w a) (x : Fin 3 → ℝ) :
    weightedGNS (∑ a, w a • Matrix.of fun i j => r a i * r a j) x x = 0 ↔
      ∀ a, cross3 x (r a) = 0 := by
  constructor
  · intro hzero a
    by_contra hcross
    have hpos := (weightedGNS_finiteMasses_pos_iff w r hw x).2 ⟨a, hcross⟩
    rw [hzero] at hpos
    exact (lt_irrefl 0) hpos
  · intro hall
    have hnonneg := weightedGNS_finiteMasses_nonneg w r (fun a => (hw a).le) x
    by_contra hne
    have hpos : 0 < weightedGNS
        (∑ a, w a • Matrix.of fun i j => r a i * r a j) x x :=
      lt_of_le_of_ne hnonneg (Ne.symm hne)
    obtain ⟨a, ha⟩ := (weightedGNS_finiteMasses_pos_iff w r hw x).1 hpos
    exact ha (hall a)

/-- Positive definiteness of the finite-mass inertia form is equivalent to the
absence of a nonzero direction parallel to every atom, expressed here by the
vanishing of all transverse cross products. -/
theorem weightedGNS_finiteMasses_positiveDefinite_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Fin 3 → ℝ) (hw : ∀ a, 0 < w a) :
    (∀ x : Fin 3 → ℝ, x ≠ 0 →
      0 < weightedGNS (∑ a, w a • Matrix.of fun i j => r a i * r a j) x x) ↔
      ¬ ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ ∀ a, cross3 x (r a) = 0 := by
  constructor
  · intro hpos hex
    obtain ⟨x, hx, hcross⟩ := hex
    have htransverse :=
      (weightedGNS_finiteMasses_pos_iff w r hw x).mp (hpos x hx)
    obtain ⟨a, ha⟩ := htransverse
    exact ha (hcross a)
  · intro hnoKernel x hx
    apply (weightedGNS_finiteMasses_pos_iff w r hw x).mpr
    by_contra hnoTransverse
    apply hnoKernel
    refine ⟨x, hx, ?_⟩
    intro a
    by_contra ha
    exact hnoTransverse ⟨a, ha⟩

end WeightedInertiaTensor

section QuantitativeCyclicGap

/-- Non-realizable positive bistochastic counterexample `Q = (1/12) !![1, 10, 1; 10, 1, 1; 1, 1, 10]`. -/
def cyclicWitnessQ : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 12 : ℝ) • !![1, 10, 1; 10, 1, 1; 1, 1, 10]

theorem cyclicWitnessQ_00 : cyclicWitnessQ 0 0 = 1 / 12 := by
  simp only [cyclicWitnessQ, Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero]
  norm_num

theorem cyclicWitnessQ_22 : cyclicWitnessQ 2 2 = 10 / 12 := by
  simp only [cyclicWitnessQ, Matrix.smul_apply, smul_eq_mul, of_apply,
    cons_val_two, tail_cons, head_cons]
  norm_num

/-- Quantitative lower bound `≥ 3/8` separating `cyclicWitnessQ` from every matrix `P`
whose `(0,0)` and `(2,2)` diagonal entries coincide (as holds on the cyclic hull). -/
theorem cyclic_hull_gap_ge_three_eighths (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hdiag : P 0 0 = P 2 2) :
    (3 / 8 : ℝ) ≤ max |cyclicWitnessQ 0 0 - P 0 0| |cyclicWitnessQ 2 2 - P 2 2| := by
  rw [cyclicWitnessQ_00, cyclicWitnessQ_22, hdiag]
  have htri : (9 / 12 : ℝ) ≤ |1 / 12 - P 2 2| + |10 / 12 - P 2 2| := by
    have h1 := le_abs_self (10 / 12 - P 2 2)
    have h2 := neg_le_abs (1 / 12 - P 2 2)
    linarith
  have hmax : |1 / 12 - P 2 2| + |10 / 12 - P 2 2| ≤
      2 * max |1 / 12 - P 2 2| |10 / 12 - P 2 2| := by
    linarith [le_max_left |1 / 12 - P 2 2| |10 / 12 - P 2 2|,
      le_max_right |1 / 12 - P 2 2| |10 / 12 - P 2 2|]
  linarith

end QuantitativeCyclicGap

section GradedLowenerChannel

variable {D F : Type*} [Fintype F]

/-- Unnormalized event density operator `∑_{d ∈ S} p_d u_d u_dᵀ`. -/
def eventDensity (p : D → ℝ) (u : D → F → ℝ) (S : Finset D) : Matrix F F ℝ :=
  ∑ d ∈ S, p d • Matrix.of fun i j => u d i * u d j

/-- Measure-and-prepare channel `Φ(X) = ∑_d K_d X K_dᵀ` for `K_d = u_d e_dᵀ`. -/
def mpChannel [Fintype D] (u : D → F → ℝ) (X : Matrix D D ℝ) : Matrix F F ℝ :=
  ∑ d : D, Matrix.of fun i j => (u d i * X d d) * u d j

omit [Fintype F] in
theorem mpChannel_diag_event [Fintype D] [DecidableEq D]
    (p : D → ℝ) (u : D → F → ℝ) (S : Finset D) :
    mpChannel u (Matrix.diagonal fun d => if d ∈ S then p d else 0) = eventDensity p u S := by
  ext i j
  simp only [mpChannel, eventDensity, Matrix.sum_apply, Matrix.of_apply, Matrix.diagonal_apply,
    ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ c : D, (u c i * if c ∈ S then p c else 0) * u c j =
      if c ∈ S then p c * (u c i * u c j) else 0 := fun c => by
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun d : D => d ∈ S) = S := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hf]

/-- Quadratic form `vᵀ M v` certifying positive semidefinite Löwner comparison. -/
def quadForm (M : Matrix F F ℝ) (v : F → ℝ) : ℝ :=
  dotProduct v (M *ᵥ v)

theorem quadForm_rankOne (u v : F → ℝ) :
    quadForm (Matrix.of fun i j => u i * u j) v = (dotProduct v u) ^ 2 := by
  simp only [quadForm, Matrix.mulVec, dotProduct, Matrix.of_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quadForm_eventDensity (p : D → ℝ) (u : D → F → ℝ) (S : Finset D) (v : F → ℝ) :
    quadForm (eventDensity p u S) v = ∑ d ∈ S, p d * (dotProduct v (u d)) ^ 2 := by
  simp only [quadForm, eventDensity, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : dotProduct v ((Matrix.of fun i j => u d i * u d j) *ᵥ v) = (dotProduct v (u d)) ^ 2 :=
    quadForm_rankOne (u d) v
  rw [h1]

/-- Monotonicity of unnormalized event density in the Löwner (PSD) order:
for `S ⊆ T` and nonnegative `p`, `vᵀ ρ̃_S v ≤ vᵀ ρ̃_T v`. -/
theorem eventDensity_lowner_mono (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (u : D → F → ℝ)
    {S T : Finset D} (hST : S ⊆ T) (v : F → ℝ) :
    quadForm (eventDensity p u S) v ≤ quadForm (eventDensity p u T) v := by
  rw [quadForm_eventDensity, quadForm_eventDensity]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun d _ _ =>
    mul_nonneg (hp d) (sq_nonneg _)

/-- Graded entailment inequality: for normalized event densities
`ρ_S = (∑_{d ∈ S} p_d)⁻¹ • ρ̃_S`, `S ⊆ T` yields `(p S / p T) ρ_S ⪯ ρ_T`. -/
theorem graded_lowner_entailment (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (u : D → F → ℝ)
    {S T : Finset D} (hST : S ⊆ T) (hS : 0 < ∑ d ∈ S, p d) (hT : 0 < ∑ d ∈ T, p d)
    (v : F → ℝ) :
    ((∑ d ∈ S, p d) / ∑ d ∈ T, p d) *
        quadForm ((∑ d ∈ S, p d)⁻¹ • eventDensity p u S) v ≤
      quadForm ((∑ d ∈ T, p d)⁻¹ • eventDensity p u T) v := by
  dsimp only [quadForm]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hmono : dotProduct v (eventDensity p u S *ᵥ v) ≤
      dotProduct v (eventDensity p u T *ᵥ v) := eventDensity_lowner_mono p hp u hST v
  have hs1 : ((∑ d ∈ S, p d) / ∑ d ∈ T, p d) *
      ((∑ d ∈ S, p d)⁻¹ * dotProduct v (eventDensity p u S *ᵥ v)) =
      (∑ d ∈ T, p d)⁻¹ * dotProduct v (eventDensity p u S *ᵥ v) := by
    field_simp [hS.ne', hT.ne']
  rw [hs1]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hT.le)

end GradedLowenerChannel

end InfoGeometry.Canonical.TracialGNSAdjointInertiaBridge
