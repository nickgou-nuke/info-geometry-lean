/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.CayleyBergmanSouriauLegendreBridge
import InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge
import InfoGeometry.Potential.Thermo
import InfoGeometry.Jordan.Core
import InfoGeometry.Jordan.SPD
import InfoGeometry.Jordan.LogDet
import InfoGeometry.Jordan.BurgStein
import InfoGeometry.Canonical.KoszulVinbergOnsagerCompatibility
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Cones, Unified ε-Cayley Domains, and Legendre–Bregman Duality

Pure-mathematics formalization of:
1. The Euclidean Jordan algebra `JordanAlgebra (SymmMat n)` of real symmetric `n × n` matrices,
   its trace inner product, and the open cone of squares `Ω = interior {B ⊙ B} = {A | A.PosDef}`.
2. The `ν`-scaled logarithmic determinant potential `Ψ_ν(X) = -ν log det X`, dual inversion
   `y_ν(X) = ν X⁻¹`, dual potential `S_ν(Y) = -nν + nν log ν - ν log det Y`, full-matrix
   nonnegativity of `steinLoss` via spectral decomposition, exact matrix Fenchel–Young
   inequality with equality characterization `Y = ν X⁻¹`, Hessian metric congruence and
   duality, and `LegendreModel` Bregman–Fenchel gap connection.
3. Unified `ε`-Cayley defect identities on `Matrix (Fin n) (Fin n) ℂ` (`ε = -1`) and
   `Matrix (Fin n) (Fin n) SplitComplex` (`ε = +1`).
4. Mirror-descent linear relaxation flow `X(t) = (1 - e^{-γ t}) X₀ + e^{-γ t} X₁` preserving
   `SPD n` for `t ≥ 0` and its `HasDerivAt` transport via normed-ring matrix inversion to
   the dual Riccati ODE `Y'(t) = γ (Y(t) - ν⁻¹ Y(t) X₀ Y(t))`.
5. Explicit Trap T16 non-commutativity witnesses for `Matrix (Fin 2) (Fin 2) ℝ`,
   `Matrix (Fin 2) (Fin 2) ℂ`, and `Matrix (Fin 2) (Fin 2) SplitComplex`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.SymmetricConeCayleyLegendre

open Matrix
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator InfoGeometryJordan ComplexOrder Topology
open InfoGeometry.Jordan
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.Canonical.KoszulVinbergOnsagerCompatibility
open InfoGeometry.Synthesis.CayleyBergmanSouriauLegendreBridge
open InfoGeometry.Synthesis.UnifiedKahlerParaKahlerCayleyBridge

section EuclideanJordanSymmetricMatrices

/-- Subtype of real `n × n` symmetric matrices. -/
def SymmMat (n : ℕ) : Type :=
  { A : Matrix (Fin n) (Fin n) ℝ // A.IsSymm }

namespace SymmMat

variable {n : ℕ}

@[ext]
lemma ext {X Y : SymmMat n} (h : X.1 = Y.1) : X = Y :=
  Subtype.ext h

instance : Zero (SymmMat n) := ⟨⟨0, Matrix.isSymm_zero⟩⟩
instance : One (SymmMat n) := ⟨⟨1, Matrix.isSymm_one⟩⟩
instance : Inhabited (SymmMat n) := ⟨0⟩

instance : Add (SymmMat n) :=
  ⟨fun X Y => ⟨X.1 + Y.1, X.2.add Y.2⟩⟩

instance : Neg (SymmMat n) :=
  ⟨fun X => ⟨-X.1, X.2.neg⟩⟩

instance : Sub (SymmMat n) :=
  ⟨fun X Y => ⟨X.1 - Y.1, X.2.sub Y.2⟩⟩

instance : SMul ℝ (SymmMat n) :=
  ⟨fun r X => ⟨r • X.1, X.2.smul r⟩⟩

instance : AddCommGroup (SymmMat n) where
  add_assoc a b c := SymmMat.ext (add_assoc a.1 b.1 c.1)
  zero_add a := SymmMat.ext (zero_add a.1)
  add_zero a := SymmMat.ext (add_zero a.1)
  neg_add_cancel a := SymmMat.ext (neg_add_cancel a.1)
  add_comm a b := SymmMat.ext (add_comm a.1 b.1)
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg a b := SymmMat.ext (sub_eq_add_neg a.1 b.1)

instance : Module ℝ (SymmMat n) where
  one_smul x := SymmMat.ext (one_smul ℝ x.1)
  mul_smul r s x := SymmMat.ext (mul_smul r s x.1)
  smul_zero r := SymmMat.ext (smul_zero r)
  smul_add r x y := SymmMat.ext (smul_add r x.1 y.1)
  add_smul r s x := SymmMat.ext (add_smul r s x.1)
  zero_smul x := SymmMat.ext (zero_smul ℝ x.1)

private lemma symm_jordan_isSymm (X Y : SymmMat n) :
    ((1 / 2 : ℝ) • (X.1 * Y.1 + Y.1 * X.1)).IsSymm := by
  change ((1 / 2 : ℝ) • (X.1 * Y.1 + Y.1 * X.1))ᵀ = (1 / 2 : ℝ) • (X.1 * Y.1 + Y.1 * X.1)
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_mul, X.2.eq, Y.2.eq, add_comm]

private noncomputable def symmJordanProd (X Y : SymmMat n) : SymmMat n :=
  ⟨(1 / 2 : ℝ) • (X.1 * Y.1 + Y.1 * X.1), symm_jordan_isSymm X Y⟩

/-- Canonical Euclidean Jordan algebra structure on `SymmMat n` with `X ⊙ Y = (1/2)(XY + YX)`. -/
noncomputable instance instJordanAlgebra : JordanAlgebra (SymmMat n) where
  jordanProd := symmJordanProd
  add_left x y z := by
    apply SymmMat.ext
    change (1 / 2 : ℝ) • ((x.1 + y.1) * z.1 + z.1 * (x.1 + y.1)) =
      (1 / 2 : ℝ) • (x.1 * z.1 + z.1 * x.1) + (1 / 2 : ℝ) • (y.1 * z.1 + z.1 * y.1)
    rw [← smul_add]
    congr 1
    noncomm_ring
  smul_left a x y := by
    apply SymmMat.ext
    change (1 / 2 : ℝ) • ((a • x.1) * y.1 + y.1 * (a • x.1)) =
      a • ((1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1))
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm]
  comm x y := by
    apply SymmMat.ext
    change (1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1) = (1 / 2 : ℝ) • (y.1 * x.1 + x.1 * y.1)
    rw [add_comm]
  jordan_identity x y := by
    apply SymmMat.ext
    have hsq : (symmJordanProd x x).1 = x.1 * x.1 := by
      change (1 / 2 : ℝ) • (x.1 * x.1 + x.1 * x.1) = x.1 * x.1
      rw [← two_smul ℝ, smul_smul]; norm_num
    change (1 / 2 : ℝ) • ((symmJordanProd x x).1 * ((1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1)) +
        ((1 / 2 : ℝ) • (x.1 * y.1 + y.1 * x.1)) * (symmJordanProd x x).1) =
      (1 / 2 : ℝ) • (x.1 * ((1 / 2 : ℝ) • ((symmJordanProd x x).1 * y.1 +
          y.1 * (symmJordanProd x x).1)) +
        ((1 / 2 : ℝ) • ((symmJordanProd x x).1 * y.1 +
          y.1 * (symmJordanProd x x).1)) * x.1)
    rw [hsq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← smul_add, ← smul_add, smul_smul, smul_smul]
    congr 1
    noncomm_ring

@[simp]
lemma jordan_prod_val (X Y : SymmMat n) :
    (X ⊙ Y).1 = (1 / 2 : ℝ) • (X.1 * Y.1 + Y.1 * X.1) := rfl

lemma jordan_prod_self_val (X : SymmMat n) :
    (X ⊙ X).1 = X.1 * X.1 := by
  rw [jordan_prod_val, ← two_smul ℝ, smul_smul]
  norm_num

/-- Trace inner product `⟨X, Y⟩ = Tr(X Y)` on `SymmMat n`. -/
noncomputable def traceInner (X Y : SymmMat n) : ℝ :=
  Matrix.trace (X.1 * Y.1)

lemma trace_inner_symm (X Y : SymmMat n) : traceInner X Y = traceInner Y X :=
  Matrix.trace_mul_comm X.1 Y.1

lemma trace_inner_self_nonneg (X : SymmMat n) : 0 ≤ traceInner X X := by
  unfold traceInner
  rw [trace_mul_self_eq_sum_sq X.1 X.2.eq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

lemma trace_inner_self_eq_zero_iff (X : SymmMat n) : traceInner X X = 0 ↔ X = 0 := by
  unfold traceInner
  rw [trace_mul_self_eq_sum_sq X.1 X.2.eq]
  constructor
  · intro h
    ext i j
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg (X.1 k l)))).mp h i (Finset.mem_univ i)
    have hcol := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => sq_nonneg (X.1 i l))).mp hrow j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hcol
  · intro h
    subst h
    have h0 : ∀ i j : Fin n, (0 : SymmMat n).1 i j = 0 := fun _ _ => rfl
    simp [h0]

/-- Associativity of the Jordan trace inner product: `⟨X ⊙ Y, Z⟩ = ⟨X, Y ⊙ Z⟩`. -/
theorem trace_inner_jordan_assoc (X Y Z : SymmMat n) :
    traceInner (X ⊙ Y) Z = traceInner X (Y ⊙ Z) := by
  unfold traceInner
  rw [jordan_prod_val, jordan_prod_val, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, add_mul, mul_add,
      Matrix.trace_add, Matrix.trace_add, smul_eq_mul, smul_eq_mul]
  congr 1
  have h1 : Matrix.trace (X.1 * Y.1 * Z.1) = Matrix.trace (X.1 * (Y.1 * Z.1)) := by
    rw [mul_assoc]
  have h2 : Matrix.trace (Y.1 * X.1 * Z.1) = Matrix.trace (X.1 * (Z.1 * Y.1)) := by
    calc Matrix.trace (Y.1 * X.1 * Z.1)
        = Matrix.trace (Y.1 * (X.1 * Z.1)) := by rw [mul_assoc]
      _ = Matrix.trace ((X.1 * Z.1) * Y.1) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (X.1 * (Z.1 * Y.1)) := by rw [mul_assoc]
  rw [h1, h2]

noncomputable instance : MetricSpace (SymmMat n) :=
  inferInstanceAs (MetricSpace { A : Matrix (Fin n) (Fin n) ℝ // A.IsSymm })

end SymmMat

end EuclideanJordanSymmetricMatrices

section OpenConeOfSquares

variable {n : ℕ}

/-- Embed an `SPD n` matrix into `SymmMat n`. -/
def spdToSymmMat (X : SPD n) : SymmMat n := ⟨X.mat, X.symm⟩

/-- Open positive-definite cone inside `SymmMat n`. -/
def spdConeSet (n : ℕ) : Set (SymmMat n) :=
  { X : SymmMat n | X.1.PosDef }

/-- Closed cone of Jordan squares `{B ⊙ B | B ∈ SymmMat n}`. -/
def coneOfSquares (n : ℕ) : Set (SymmMat n) :=
  { X : SymmMat n | ∃ B : SymmMat n, X = B ⊙ B }

/-- Every `PosDef` real matrix has a unique `SPD n` square root, and conversely `B^2` is `PosDef`. -/
theorem spd_iff_exists_spd_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    A.PosDef ↔ ∃ B : SPD n, A = B.mat * B.mat := by
  constructor
  · intro hA
    let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
    have hAnonneg : 0 ≤ A := hA.posSemidef.nonneg
    have hCnonneg : 0 ≤ C := CFC.sqrt_nonneg A
    have hCpsd : C.PosSemidef := hCnonneg.posSemidef
    have hCunit : IsUnit C := (CFC.isUnit_sqrt_iff A hAnonneg).2 hA.isUnit
    have hCdet : C.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C).1 hCunit |>.ne_zero
    have heig_pos : ∀ i : Fin n, 0 < hCpsd.1.eigenvalues i := by
      intro i
      have hne : hCpsd.1.eigenvalues i ≠ 0 := by
        intro hz
        have hdet0 : C.det = 0 := by
          rw [hCpsd.isHermitian.det_eq_prod_eigenvalues]
          exact Finset.prod_eq_zero (Finset.mem_univ i) hz
        exact hCdet hdet0
      exact lt_of_le_of_ne (hCpsd.eigenvalues_nonneg i) (Ne.symm hne)
    have hCpos : C.PosDef := hCpsd.isHermitian.posDef_iff_eigenvalues_pos.mpr heig_pos
    exact ⟨⟨C, hCpsd.isHermitian, hCpos⟩, (CFC.sqrt_mul_sqrt_self A hAnonneg).symm⟩
  · rintro ⟨B, rfl⟩
    have hmul : B.mat * B.mat = B.matᵀ * 1 * B.mat := by
      rw [B.symm, mul_one]
    rw [hmul]
    exact Matrix.PosDef.one.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit B.pos.isUnit)

/-- Equivalence between positive semidefiniteness and membership in the cone of squares. -/
theorem symm_mat_pos_semidef_iff_mem_cone_of_squares (X : SymmMat n) :
    X.1.PosSemidef ↔ X ∈ coneOfSquares n := by
  constructor
  · intro hX
    let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt X.1
    have hCpsd : C.PosSemidef := (CFC.sqrt_nonneg X.1).posSemidef
    let Cs : SymmMat n := ⟨C, hCpsd.isHermitian⟩
    refine ⟨Cs, ?_⟩
    apply SymmMat.ext
    rw [SymmMat.jordan_prod_self_val]
    exact (CFC.sqrt_mul_sqrt_self X.1 hX.nonneg).symm
  · rintro ⟨B, rfl⟩
    rw [SymmMat.jordan_prod_self_val]
    have hB : B.1 * B.1 = B.1ᴴ * B.1 := by
      rw [show B.1ᴴ = B.1ᵀ from rfl, B.2.eq]
    rw [hB]
    exact Matrix.posSemidef_conjTranspose_mul_self B.1

private lemma scalar_abs_sub_add_pos {d x : ℝ} (hd : |d| < x) : 0 < x + d := by
  linarith [(abs_lt.mp hd).1]

private lemma scalar_quad_sub_pos {a b t : ℝ} (ht : 0 < t) (hbt : 0 < b) (hb : 0 ≤ a - t * b) :
    0 < a := by
  nlinarith [ht, hbt, hb]

private lemma scalar_norm_bound_lt_one {d c r : ℝ} (hd : 0 ≤ d) (hr1 : r * (c ^ 2 + 1) = 1)
    (hdist : d * (c ^ 2 + 1) < r * (c ^ 2 + 1)) : d * c ^ 2 < 1 := by
  nlinarith [hd, hr1, hdist]

private lemma scalar_le_mul_of_le {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c * d) : a ≤ c * d :=
  ha.trans hb

private lemma scalar_mul_half (ν t : ℝ) : ν * t = (2 * ν) * ((1 / 2 : ℝ) * t) := by ring

private lemma scalar_fenchel_quad {a θ η : ℝ} (ha : 0 < a) :
    θ * η ≤ (1 / 2 : ℝ) * a * θ ^ 2 + (1 / 2 : ℝ) * a⁻¹ * η ^ 2 := by
  have hsq : 0 ≤ (a * θ - η) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
  have hid : (1 / 2 : ℝ) * a * θ ^ 2 + (1 / 2 : ℝ) * a⁻¹ * η ^ 2 - θ * η =
      (a * θ - η) ^ 2 / (2 * a) := by
    field_simp [ha.ne']
    ring
  linarith

private lemma scalar_contact_quad {a θ : ℝ} (ha : 0 < a) :
    (1 / 2 : ℝ) * a⁻¹ * (a * θ) ^ 2 = θ * (a * θ) - (1 / 2 : ℝ) * a * θ ^ 2 := by
  field_simp [ha.ne']
  ring

private lemma inner_toLp_eq_dotProduct (u v : Fin n → ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Openness of `spdConeSet n` in `SymmMat n`. -/
theorem is_open_spd_cone_set : IsOpen (spdConeSet n) := by
  rw [Metric.isOpen_iff]
  intro X hX
  have hXpos : X.1.PosDef := hX
  let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt X.1
  have hXnonneg : 0 ≤ X.1 := hXpos.posSemidef.nonneg
  have hCnonneg : 0 ≤ C := CFC.sqrt_nonneg X.1
  have hCsymm : C.IsSymm := hCnonneg.posSemidef.isHermitian
  have hCsq : C * C = X.1 := CFC.sqrt_mul_sqrt_self X.1 hXnonneg
  have hCunit : IsUnit C := (CFC.isUnit_sqrt_iff X.1 hXnonneg).2 hXpos.isUnit
  have hCdet_unit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hCunit
  have hCinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hCdet_unit
  let r : ℝ := (‖C⁻¹‖ ^ 2 + 1)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  refine ⟨r, hr, fun {Y} hYX => ?_⟩
  have hdist : ‖Y.1 - X.1‖ < r := by
    rw [← dist_eq_norm]
    exact hYX
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Y.2 fun x hx => ?_
  let u : Fin n → ℝ := C *ᵥ x
  have hu : u ≠ 0 := fun h0 =>
    hx (Matrix.mulVec_injective_of_isUnit hCunit (by simpa [u] using h0))
  have hux : C⁻¹ *ᵥ u = x := by
    rw [show C⁻¹ *ᵥ (C *ᵥ x) = (C⁻¹ * C) *ᵥ x by rw [Matrix.mulVec_mulVec], hCinv, one_mulVec]
  have hu_pos : 0 < u ⬝ᵥ u := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hu
  have hX_quad : x ⬝ᵥ (X.1 *ᵥ x) = u ⬝ᵥ u := by
    calc x ⬝ᵥ (X.1 *ᵥ x)
        = x ⬝ᵥ ((C * C) *ᵥ x) := by rw [hCsq]
      _ = x ⬝ᵥ (C *ᵥ (C *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
      _ = (x ᵥ* C) ⬝ᵥ (C *ᵥ x) := Matrix.dotProduct_mulVec x C (C *ᵥ x)
      _ = (Cᵀ *ᵥ x) ⬝ᵥ (C *ᵥ x) := by rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ u := by rw [hCsymm.eq]
  have h_norm_u : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  have h_norm_x : ‖WithLp.toLp 2 x‖ ≤ ‖C⁻¹‖ * ‖WithLp.toLp 2 u‖ := by
    have hmv := Matrix.l2_opNorm_mulVec C⁻¹ (WithLp.toLp 2 u)
    simpa [hux] using hmv
  have h_diff_bound : |x ⬝ᵥ ((Y.1 - X.1) *ᵥ x)| ≤ ‖Y.1 - X.1‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by
    have hcs : |@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 x)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Y.1 - X.1) (WithLp.toLp 2 x))| ≤
        ‖WithLp.toLp 2 x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Y.1 - X.1) (WithLp.toLp 2 x)‖ :=
      abs_real_inner_le_norm _ _
    have hin : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (WithLp.toLp 2 x)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Y.1 - X.1) (WithLp.toLp 2 x)) =
        x ⬝ᵥ ((Y.1 - X.1) *ᵥ x) := by
      rw [Matrix.inner_toEuclideanCLM]
    rw [hin] at hcs
    have hclm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Y.1 - X.1) (WithLp.toLp 2 x)‖ ≤
        ‖Y.1 - X.1‖ * ‖WithLp.toLp 2 x‖ := by
      have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) (Y.1 - X.1)).le_opNorm (WithLp.toLp 2 x)
      rwa [Matrix.l2_opNorm_toEuclideanCLM] at h1
    calc |x ⬝ᵥ ((Y.1 - X.1) *ᵥ x)|
        ≤ ‖WithLp.toLp 2 x‖ * (‖Y.1 - X.1‖ * ‖WithLp.toLp 2 x‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hclm (norm_nonneg _))
      _ = ‖Y.1 - X.1‖ * ‖WithLp.toLp 2 x‖ ^ 2 := by ring
  have h_diff_lt : |x ⬝ᵥ ((Y.1 - X.1) *ᵥ x)| < x ⬝ᵥ (X.1 *ᵥ x) := by
    have hx2 : ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖C⁻¹‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
      have h := sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr h_norm_x
      simpa [mul_pow] using h
    have h1 : ‖Y.1 - X.1‖ * ‖WithLp.toLp 2 x‖ ^ 2 ≤
        ‖Y.1 - X.1‖ * (‖C⁻¹‖ ^ 2 * (u ⬝ᵥ u)) := by
      rw [← h_norm_u]
      exact mul_le_mul_of_nonneg_left hx2 (norm_nonneg _)
    have h2 : ‖Y.1 - X.1‖ * ‖C⁻¹‖ ^ 2 < 1 :=
      scalar_norm_bound_lt_one (norm_nonneg _) (inv_mul_cancel₀ (by positivity))
        (mul_lt_mul_of_pos_right hdist (by positivity))
    calc |x ⬝ᵥ ((Y.1 - X.1) *ᵥ x)|
        ≤ ‖Y.1 - X.1‖ * ‖WithLp.toLp 2 x‖ ^ 2 := h_diff_bound
      _ ≤ ‖Y.1 - X.1‖ * (‖C⁻¹‖ ^ 2 * (u ⬝ᵥ u)) := h1
      _ = (‖Y.1 - X.1‖ * ‖C⁻¹‖ ^ 2) * (u ⬝ᵥ u) := (mul_assoc _ _ _).symm
      _ < 1 * (u ⬝ᵥ u) := mul_lt_mul_of_pos_right h2 hu_pos
      _ = x ⬝ᵥ (X.1 *ᵥ x) := by rw [one_mul, hX_quad]
  have hY_eq : x ⬝ᵥ (Y.1 *ᵥ x) = x ⬝ᵥ (X.1 *ᵥ x) + x ⬝ᵥ ((Y.1 - X.1) *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  change 0 < x ⬝ᵥ (Y.1 *ᵥ x)
  rw [hY_eq]
  exact scalar_abs_sub_add_pos h_diff_lt

/-- The open cone of squares `interior {B ⊙ B}` coincides identically with `spdConeSet n`. -/
theorem interior_cone_of_squares_eq_spd_cone_set :
    interior (coneOfSquares n) = spdConeSet n := by
  apply Set.Subset.antisymm
  · intro X hX
    have hnhds : coneOfSquares n ∈ 𝓝 X := mem_interior_iff_mem_nhds.mp hX
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    have hnorm1 : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
      have hdiag : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ => 1) := rfl
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ => by norm_num)
    let t : ℝ := ε / 2
    have ht : 0 < t := half_pos hε
    let Y : SymmMat n := X - t • (1 : SymmMat n)
    have hdist : dist Y X < ε := by
      have hsub : Y.1 - X.1 = -(t • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
        rw [show Y.1 = X.1 - t • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl]
        abel
      change dist Y.1 X.1 < ε
      rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
      calc t * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hnorm1 ht.le
        _ = ε / 2 := by rw [mul_one]
        _ < ε := half_lt_self hε
    have hY_mem : Y ∈ coneOfSquares n := hball hdist
    have hY_psd : Y.1.PosSemidef := (symm_mat_pos_semidef_iff_mem_cone_of_squares Y).2 hY_mem
    refine Matrix.PosDef.of_dotProduct_mulVec_pos X.2 fun x hx => ?_
    have hquad : 0 ≤ x ⬝ᵥ (Y.1 *ᵥ x) := hY_psd.dotProduct_mulVec_nonneg x
    have hY_eq : x ⬝ᵥ (Y.1 *ᵥ x) = x ⬝ᵥ (X.1 *ᵥ x) - t * (x ⬝ᵥ x) := by
      rw [show Y.1 = X.1 - t • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl,
          Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
    have hxx : 0 < x ⬝ᵥ x := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hx
    rw [hY_eq] at hquad
    exact scalar_quad_sub_pos ht hxx hquad
  · refine interior_maximal (fun X hX => ?_) is_open_spd_cone_set
    rw [← symm_mat_pos_semidef_iff_mem_cone_of_squares]
    exact hX.posSemidef

end OpenConeOfSquares

section LegendreFenchelBregmanDuality

variable {n : ℕ}

/-- `ν`-scaled LogDet potential `Ψ_ν(X) = -ν log det X` on `SPD n`. -/
noncomputable def conePsi (ν : ℝ) (X : SPD n) : ℝ :=
  ν * logDetBarrier X

/-- Dual Legendre inversion map `y_ν(X) = ν X⁻¹` on `SPD n`. -/
noncomputable def dualConeMap (ν : ℝ) (hν : 0 < ν) (X : SPD n) : SPD n where
  mat := ν • X.mat⁻¹
  symm := by
    change (ν • X.mat⁻¹)ᵀ = ν • X.mat⁻¹
    rw [Matrix.transpose_smul, Matrix.transpose_nonsing_inv, X.transpose_eq_self]
  pos := X.pos.inv.smul hν

/-- Dual symmetric-cone potential `S_ν(Y) = -nν + nν log ν - ν log det Y`. -/
noncomputable def coneDualPot (ν : ℝ) (Y : SPD n) : ℝ :=
  -(n : ℝ) * ν + (n : ℝ) * ν * Real.log ν - ν * Real.log (Matrix.det Y.mat)

@[simp]
lemma dual_cone_map_mat (ν : ℝ) (hν : 0 < ν) (X : SPD n) :
    (dualConeMap ν hν X).mat = ν • X.mat⁻¹ := rfl

/-- The dual map `y_ν(X) = ν X⁻¹` is an involution on `SPD n`. -/
theorem dual_cone_map_involutive (ν : ℝ) (hν : 0 < ν) (X : SPD n) :
    dualConeMap ν hν (dualConeMap ν hν X) = X := by
  ext1
  simp only [dual_cone_map_mat]
  let : Invertible ν := invertibleOfNonzero hν.ne'
  have : Invertible X.mat :=
    Matrix.invertibleOfIsUnitDet X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
  rw [Matrix.inv_smul (A := X.mat⁻¹) ν (isUnit_iff_ne_zero.mpr X.pos.inv.det_pos.ne'),
      invOf_eq_inv, Matrix.inv_inv_of_invertible X.mat,
      smul_smul, mul_inv_cancel₀ hν.ne', one_smul]

/-- Exact Legendre contact identity `Ψ_ν(X) + S_ν(y_ν(X)) + Tr(X y_ν(X)) = 0`. -/
theorem cone_legendre_contact (ν : ℝ) (hν : 0 < ν) (X : SPD n) :
    conePsi ν X + coneDualPot ν (dualConeMap ν hν X) +
      Matrix.trace (X.mat * (dualConeMap ν hν X).mat) = 0 := by
  have hXinv : X.mat * X.mat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
  have htr : Matrix.trace (X.mat * (dualConeMap ν hν X).mat) = (n : ℝ) * ν := by
    rw [dual_cone_map_mat, Matrix.mul_smul, hXinv, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, mul_comm]
  have hdet : Matrix.det (dualConeMap ν hν X).mat = ν ^ n * (Matrix.det X.mat)⁻¹ := by
    rw [dual_cone_map_mat, Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv]
  have hlog : Real.log (Matrix.det (dualConeMap ν hν X).mat) =
      (n : ℝ) * Real.log ν - Real.log (Matrix.det X.mat) := by
    rw [hdet, Real.log_mul (pow_ne_zero n hν.ne') (inv_ne_zero X.det_ne_zero),
        Real.log_pow, Real.log_inv]
    ring
  unfold conePsi logDetBarrier coneDualPot
  rw [htr, hlog]
  ring

/-- Spectral representation of `steinLoss X Y` as a sum of `burgKernel` values. -/
theorem stein_loss_eq_sum_burg_kernel (X Y : SPD n) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, ∃ hM : M.PosDef,
      steinLoss X Y = ∑ i : Fin n, burgKernel (hM.isHermitian.eigenvalues i) ∧
      Matrix.trace M = Matrix.trace (normalizedDistortion X Y) ∧
      M.det = Matrix.det (normalizedDistortion X Y) ∧
      (M = 1 ↔ X = Y) := by
  let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Y.mat⁻¹
  have hYnonneg : 0 ≤ Y.mat⁻¹ := Y.pos.inv.posSemidef.nonneg
  have hCunit : IsUnit C := (CFC.isUnit_sqrt_iff Y.mat⁻¹ hYnonneg).2 Y.pos.inv.isUnit
  have hCdet_unit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hCunit
  have hCself : Cᴴ = C := (CFC.sqrt_nonneg Y.mat⁻¹).posSemidef.isHermitian
  have hCsq : C * C = Y.mat⁻¹ := CFC.sqrt_mul_sqrt_self Y.mat⁻¹ hYnonneg
  let M : Matrix (Fin n) (Fin n) ℝ := Cᴴ * X.mat * C
  have hMpos : M.PosDef :=
    X.pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCunit)
  have hMtr : Matrix.trace M = Matrix.trace (normalizedDistortion X Y) := by
    dsimp [M]
    rw [hCself, Matrix.trace_mul_cycle, hCsq]
    rfl
  have hMdet : M.det = Matrix.det (normalizedDistortion X Y) := by
    dsimp [M, normalizedDistortion]
    rw [hCself, Matrix.det_mul, Matrix.det_mul, mul_comm (C.det * X.mat.det) C.det,
        ← mul_assoc C.det C.det X.mat.det, ← Matrix.det_mul, hCsq, Matrix.det_mul]
  have heig_tr : Matrix.trace M = ∑ i : Fin n, hMpos.isHermitian.eigenvalues i := by
    conv_lhs => rw [hMpos.isHermitian.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.trace_diagonal]
  have heig_det : M.det = ∏ i : Fin n, hMpos.isHermitian.eigenvalues i :=
    hMpos.isHermitian.det_eq_prod_eigenvalues
  have hlog_det : Real.log M.det = ∑ i : Fin n, Real.log (hMpos.isHermitian.eigenvalues i) := by
    rw [heig_det, Real.log_prod]
    intro i _
    exact (hMpos.eigenvalues_pos i).ne'
  have hloss : steinLoss X Y = ∑ i : Fin n, burgKernel (hMpos.isHermitian.eigenvalues i) := by
    unfold steinLoss burgKernel
    rw [← hMtr, ← hMdet, heig_tr, hlog_det]
    simp [Finset.sum_sub_distrib]
  have hM_one : M = 1 ↔ X = Y := by
    constructor
    · intro h1
      have hCinv_R : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hCdet_unit
      have hCinv_L : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hCdet_unit
      have hX_eq : X.mat = C⁻¹ * C⁻¹ := by
        have hM1 : C * X.mat * C = 1 := by
          calc C * X.mat * C = Cᴴ * X.mat * C := by rw [hCself]
            _ = 1 := h1
        calc X.mat = (C⁻¹ * C) * X.mat * (C * C⁻¹) := by rw [hCinv_L, hCinv_R, one_mul, mul_one]
          _ = C⁻¹ * (C * X.mat * C) * C⁻¹ := by noncomm_ring
          _ = C⁻¹ * 1 * C⁻¹ := by rw [hM1]
          _ = C⁻¹ * C⁻¹ := by rw [mul_one]
      have hCinv_sq : C⁻¹ * C⁻¹ = Y.mat := by
        have : Invertible Y.mat :=
          Matrix.invertibleOfIsUnitDet Y.mat (isUnit_iff_ne_zero.mpr Y.det_ne_zero)
        calc C⁻¹ * C⁻¹ = (C * C)⁻¹ := by
              rw [Matrix.mul_inv_rev]
          _ = (Y.mat⁻¹)⁻¹ := by rw [hCsq]
          _ = Y.mat := Matrix.inv_inv_of_invertible Y.mat
      ext1
      exact hX_eq.trans hCinv_sq
    · intro hXY
      dsimp [M]
      have : Invertible X.mat :=
        Matrix.invertibleOfIsUnitDet X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
      have hC_comm : C * X.mat = X.mat * C := by
        have hCC : C * (C * C) = (C * C) * C := by rw [mul_assoc]
        have hinv : X.mat = (C * C)⁻¹ := by
          rw [hCsq, ← hXY, Matrix.inv_inv_of_invertible]
        have hu : IsUnit (C * C) := hCunit.mul hCunit
        have hudet : IsUnit (C * C).det := (Matrix.isUnit_iff_isUnit_det (C * C)).mp hu
        have hC_mul_inv : C * (C * C)⁻¹ = (C * C)⁻¹ * C := by
          calc C * (C * C)⁻¹ = (C * C)⁻¹ * (C * C) * C * (C * C)⁻¹ := by
                rw [Matrix.nonsing_inv_mul _ hudet, one_mul]
            _ = (C * C)⁻¹ * (C * (C * C)) * (C * C)⁻¹ := by noncomm_ring
            _ = (C * C)⁻¹ * ((C * C) * C) * (C * C)⁻¹ := by rw [hCC]
            _ = (C * C)⁻¹ * C * ((C * C) * (C * C)⁻¹) := by noncomm_ring
            _ = (C * C)⁻¹ * C := by rw [Matrix.mul_nonsing_inv _ hudet, mul_one]
        rwa [← hinv] at hC_mul_inv
      calc Cᴴ * X.mat * C = C * X.mat * C := by rw [hCself]
        _ = X.mat * (C * C) := by rw [hC_comm, mul_assoc]
        _ = X.mat * Y.mat⁻¹ := by rw [hCsq]
        _ = X.mat * X.mat⁻¹ := by rw [hXY]
        _ = 1 := Matrix.mul_nonsing_inv X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
  exact ⟨M, hMpos, hloss, hMtr, hMdet, hM_one⟩

/-- Full-matrix nonnegativity of `steinLoss X Y` for all `X, Y : SPD n`. -/
theorem stein_loss_nonneg (X Y : SPD n) : 0 ≤ steinLoss X Y := by
  obtain ⟨M, hM, hloss, _⟩ := stein_loss_eq_sum_burg_kernel X Y
  rw [hloss]
  exact Finset.sum_nonneg fun i _ => burgKernel_nonneg (hM.eigenvalues_pos i)

/-- `steinLoss X Y = 0` if and only if `X = Y`. -/
theorem stein_loss_eq_zero_iff (X Y : SPD n) : steinLoss X Y = 0 ↔ X = Y := by
  obtain ⟨M, hM, hloss, _, _, hM1⟩ := stein_loss_eq_sum_burg_kernel X Y
  rw [hloss, ← hM1]
  constructor
  · intro hz
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        burgKernel (hM.isHermitian.eigenvalues i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        burgKernel_nonneg (hM.eigenvalues_pos i))).mp hz
    have heig1 : ∀ i : Fin n, hM.isHermitian.eigenvalues i = 1 := fun i =>
      (burgKernel_eq_zero_iff (hM.eigenvalues_pos i)).mp (hall i (Finset.mem_univ i))
    have hd : Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [heig1, Matrix.one_apply, hij]
    conv_lhs => rw [hM.isHermitian.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, hd, mul_one]
    exact Unitary.coe_mul_star_self _
  · intro h1
    rw [hM1] at h1
    subst h1
    rw [← hloss, steinLoss_self]

/-- Exact identity connecting the symmetric-cone Fenchel–Young gap to `steinLoss`:
    `Ψ_ν(X) + S_ν(Y) + Tr(X Y) = ν * steinLoss X (ν Y⁻¹)`. -/
theorem cone_fenchel_young_eq_stein_loss (ν : ℝ) (hν : 0 < ν) (X Y : SPD n) :
    conePsi ν X + coneDualPot ν Y + Matrix.trace (X.mat * Y.mat) =
      ν * steinLoss X (dualConeMap ν hν Y) := by
  let Z := dualConeMap ν hν Y
  have hYinv : Y.mat⁻¹ * Y.mat = 1 :=
    Matrix.nonsing_inv_mul Y.mat (isUnit_iff_ne_zero.mpr Y.det_ne_zero)
  have hZinv : Z.mat⁻¹ = ν⁻¹ • Y.mat := by
    dsimp [Z]
    let : Invertible ν := invertibleOfNonzero hν.ne'
    have : Invertible Y.mat :=
      Matrix.invertibleOfIsUnitDet Y.mat (isUnit_iff_ne_zero.mpr Y.det_ne_zero)
    rw [Matrix.inv_smul (A := Y.mat⁻¹) ν (isUnit_iff_ne_zero.mpr Y.pos.inv.det_pos.ne'),
        invOf_eq_inv, Matrix.inv_inv_of_invertible Y.mat]
  have hdist : normalizedDistortion X Z = ν⁻¹ • (Y.mat * X.mat) := by
    unfold normalizedDistortion
    rw [hZinv, Matrix.smul_mul]
  have htr : Matrix.trace (normalizedDistortion X Z) = ν⁻¹ * Matrix.trace (X.mat * Y.mat) := by
    rw [hdist, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm Y.mat X.mat]
  have hdet : Matrix.det (normalizedDistortion X Z) =
      (ν⁻¹) ^ n * (Matrix.det Y.mat * Matrix.det X.mat) := by
    rw [hdist, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
  have hlog : Real.log (Matrix.det (normalizedDistortion X Z)) =
      -(n : ℝ) * Real.log ν + Real.log (Matrix.det Y.mat) + Real.log (Matrix.det X.mat) := by
    rw [hdet, Real.log_mul (pow_ne_zero n (inv_ne_zero hν.ne'))
          (mul_ne_zero Y.det_ne_zero X.det_ne_zero),
        Real.log_mul Y.det_ne_zero X.det_ne_zero, Real.log_pow, Real.log_inv]
    ring
  unfold steinLoss conePsi logDetBarrier coneDualPot
  rw [htr, hlog]
  field_simp [hν.ne']
  ring

/-- Nonnegative symmetric-cone Fenchel–Young inequality:
    `Ψ_ν(X) + S_ν(Y) + Tr(X Y) ≥ 0` for all `X, Y : SPD n` and `ν > 0`. -/
theorem cone_fenchel_young_nonneg (ν : ℝ) (hν : 0 < ν) (X Y : SPD n) :
    0 ≤ conePsi ν X + coneDualPot ν Y + Matrix.trace (X.mat * Y.mat) := by
  rw [cone_fenchel_young_eq_stein_loss ν hν X Y]
  exact mul_nonneg hν.le (stein_loss_nonneg X (dualConeMap ν hν Y))

/-- Equality in the symmetric-cone Fenchel–Young inequality characterizes `Y = ν X⁻¹`. -/
theorem cone_fenchel_young_eq_zero_iff (ν : ℝ) (hν : 0 < ν) (X Y : SPD n) :
    conePsi ν X + coneDualPot ν Y + Matrix.trace (X.mat * Y.mat) = 0 ↔
      Y = dualConeMap ν hν X := by
  rw [cone_fenchel_young_eq_stein_loss ν hν X Y, mul_eq_zero]
  simp only [hν.ne', false_or, stein_loss_eq_zero_iff]
  constructor
  · intro h
    calc Y = dualConeMap ν hν (dualConeMap ν hν Y) := (dual_cone_map_involutive ν hν Y).symm
      _ = dualConeMap ν hν X := by rw [← h]
  · intro h
    rw [h, dual_cone_map_involutive]

/-- Hessian metric of `Ψ_ν` at `X : SPD n`: `g_{ν, X}(H₁, H₂) = ν Tr(X⁻¹ H₁ X⁻¹ H₂)`. -/
noncomputable def coneHessianMetric (ν : ℝ) (X : SPD n)
    (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ν * Matrix.trace (X.mat⁻¹ * H₁ * X.mat⁻¹ * H₂)

/-- Normalization bridge to `MatrixSymmetricConeFisherRao.fisherRaoMetric`:
    `coneHessianMetric ν X H₁ H₂ = (2 * ν) * fisherRaoMetric X⁻¹ H₁ H₂`. -/
theorem cone_hessian_metric_eq_two_mul_fisher_rao (ν : ℝ) (X : SPD n)
    (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) :
    coneHessianMetric ν X H₁ H₂ =
      (2 * ν) * fisherRaoMetric X.mat⁻¹ H₁ H₂ := by
  unfold coneHessianMetric fisherRaoMetric
  exact scalar_mul_half ν _

/-- Strict positivity of the symmetric-cone Hessian metric on nonzero symmetric tangents. -/
theorem cone_hessian_metric_pos (ν : ℝ) (hν : 0 < ν) (X : SPD n) (H : SymmMat n)
    (hH : H.1 ≠ 0) : 0 < coneHessianMetric ν X H.1 H.1 := by
  let C : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt X.mat⁻¹
  have hXnonneg : 0 ≤ X.mat⁻¹ := X.pos.inv.posSemidef.nonneg
  have hCunit : IsUnit C := (CFC.isUnit_sqrt_iff X.mat⁻¹ hXnonneg).2 X.pos.inv.isUnit
  have hCself : Cᵀ = C := (CFC.sqrt_nonneg X.mat⁻¹).posSemidef.isHermitian
  have hCsq : C * C = X.mat⁻¹ := CFC.sqrt_mul_sqrt_self X.mat⁻¹ hXnonneg
  let B : Matrix (Fin n) (Fin n) ℝ := C * H.1 * C
  have hBsymm : B.IsSymm := by
    change (C * H.1 * C)ᵀ = C * H.1 * C
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hCself, H.2.eq, mul_assoc]
  have hBne : B ≠ 0 := by
    intro h0
    have h1 : C * H.1 = 0 := hCunit.mul_right_cancel (by simpa [B, zero_mul] using h0)
    exact hH (hCunit.mul_left_cancel (by simpa [mul_zero] using h1))
  have htr : Matrix.trace (X.mat⁻¹ * H.1 * X.mat⁻¹ * H.1) = Matrix.trace (B * B) := by
    dsimp [B]
    rw [← hCsq]
    calc Matrix.trace ((C * C) * H.1 * (C * C) * H.1)
        = Matrix.trace (C * (C * H.1 * C * C * H.1)) := by simp only [mul_assoc]
      _ = Matrix.trace ((C * H.1 * C * C * H.1) * C) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((C * H.1 * C) * (C * H.1 * C)) := by simp only [mul_assoc]
  unfold coneHessianMetric
  rw [htr]
  let Bs : SymmMat n := ⟨B, hBsymm⟩
  have hBne_symm : Bs ≠ 0 := by
    intro h0
    exact hBne (congrArg Subtype.val h0)
  have hB_pos : 0 < Matrix.trace (B * B) := by
    change 0 < SymmMat.traceInner Bs Bs
    exact lt_of_le_of_ne (SymmMat.trace_inner_self_nonneg Bs)
      (Ne.symm (mt (SymmMat.trace_inner_self_eq_zero_iff Bs).mp hBne_symm))
  exact mul_pos hν hB_pos

/-- Hessian metric isometry under the Legendre involution `Y = ν X⁻¹`, via
    `souriau_legendre_metric_duality`. -/
theorem cone_hessian_metric_dual_isometry (ν : ℝ) (hν : 0 < ν) (X : SPD n)
    (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) :
    let Y := dualConeMap ν hν X
    let δY₁ := (-ν) • (X.mat⁻¹ * H₁ * X.mat⁻¹)
    let δY₂ := (-ν) • (X.mat⁻¹ * H₂ * X.mat⁻¹)
    coneHessianMetric ν Y δY₁ δY₂ = coneHessianMetric ν X H₁ H₂ := by
  intro Y δY₁ δY₂
  have hR : X.mat * X.mat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
  have hYinv : Y.mat⁻¹ = ν⁻¹ • X.mat := by
    dsimp [Y]
    let : Invertible ν := invertibleOfNonzero hν.ne'
    have : Invertible X.mat :=
      Matrix.invertibleOfIsUnitDet X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
    rw [Matrix.inv_smul (A := X.mat⁻¹) ν (isUnit_iff_ne_zero.mpr X.pos.inv.det_pos.ne'),
        invOf_eq_inv, Matrix.inv_inv_of_invertible X.mat]
  unfold coneHessianMetric
  rw [hYinv]
  exact souriau_legendre_metric_duality ν hν.ne' X.mat X.mat⁻¹ H₁ H₂ hR

/-- Compatibility between `kvMobility` and the symmetric-cone Hessian geometry:
    `kvMobility (dualConeMap ν hν X) = ν⁻¹ • X.mat`, its quadratic form is strictly positive
    in every nonzero direction, and `coneHessianMetric` factors through `kvMobility X`. -/
theorem cone_kv_mobility_dual_hessian (ν : ℝ) (hν : 0 < ν) (X : SPD n)
    (H₁ H₂ : Matrix (Fin n) (Fin n) ℝ) :
    kvMobility (dualConeMap ν hν X) = ν⁻¹ • X.mat ∧
      (∀ v : Fin n → ℝ, v ≠ 0 →
        0 < dotProduct v ((kvMobility (dualConeMap ν hν X)).mulVec v)) ∧
      coneHessianMetric ν X H₁ H₂ =
        ν * Matrix.trace (kvMobility X * H₁ * kvMobility X * H₂) := by
  have hkv : kvMobility (dualConeMap ν hν X) = ν⁻¹ • X.mat := by
    let : Invertible ν := invertibleOfNonzero hν.ne'
    have : Invertible X.mat :=
      Matrix.invertibleOfIsUnitDet X.mat (isUnit_iff_ne_zero.mpr X.det_ne_zero)
    unfold kvMobility
    rw [dual_cone_map_mat,
      Matrix.inv_smul (A := X.mat⁻¹) ν (isUnit_iff_ne_zero.mpr X.pos.inv.det_pos.ne'),
      invOf_eq_inv, Matrix.inv_inv_of_invertible X.mat]
  refine ⟨hkv, fun v hv => ?_, rfl⟩
  rw [hkv]
  exact (X.pos.smul (inv_pos.mpr hν)).dotProduct_mulVec_pos hv

/-- Directional quadratic `LegendreModel` attached to the cone Hessian `a = g_{ν, X}(H, H) > 0`,
    connecting matrix Hessian positivity to `Potential.Thermo.LegendreModel` Bregman–Fenchel duality. -/
noncomputable def coneHessianLegendreModel (ν : ℝ) (hν : 0 < ν) (X : SPD n) (H : SymmMat n)
    (hH : H.1 ≠ 0) : InfoGeometry.LogPotential.LegendreModel :=
  let a := coneHessianMetric ν X H.1 H.1
  { L := { ψ := fun θ => (1 / 2 : ℝ) * a * θ ^ 2 }
    grad := fun θ => a * θ
    φ := fun η => (1 / 2 : ℝ) * a⁻¹ * η ^ 2
    fenchel_ineq := fun _ _ =>
      scalar_fenchel_quad (cone_hessian_metric_pos ν hν X H hH)
    contact := fun _ =>
      scalar_contact_quad (cone_hessian_metric_pos ν hν X H hH) }

/-- Exact Bregman–Fenchel gap identity on `coneHessianLegendreModel`, reusing
    `primalBregman_eq_fenchelGap_at_dualCoord_of_grad_eq_deriv`. -/
theorem cone_hessian_legendre_model_bregman_eq_fenchel_gap (ν : ℝ) (hν : 0 < ν)
    (X : SPD n) (H : SymmMat n) (hH : H.1 ≠ 0) (θ θ₀ : ℝ) :
    (coneHessianLegendreModel ν hν X H hH).primalBregman θ θ₀ =
      (coneHessianLegendreModel ν hν X H hH).fenchelGap θ
        ((coneHessianLegendreModel ν hν X H hH).dualCoord θ₀) ∧
    0 ≤ (coneHessianLegendreModel ν hν X H hH).primalBregman θ θ₀ := by
  set M := coneHessianLegendreModel ν hν X H hH
  have hderiv : HasDerivAt M.L.ψ (M.grad θ₀) θ₀ := by
    change HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * coneHessianMetric ν X H.1 H.1 * t ^ 2)
      (coneHessianMetric ν X H.1 H.1 * θ₀) θ₀
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * θ₀) θ₀ := by
      simpa using hasDerivAt_pow 2 θ₀
    have hm := hd.const_mul ((1 / 2 : ℝ) * coneHessianMetric ν X H.1 H.1)
    convert hm using 1
    ring
  have hgrad : M.grad θ₀ = deriv M.L.ψ θ₀ := hderiv.deriv.symm
  exact ⟨M.primalBregman_eq_fenchelGap_at_dualCoord_of_grad_eq_deriv θ θ₀ hgrad,
    M.primalBregman_nonneg_of_grad_eq_deriv θ θ₀ hgrad⟩

end LegendreFenchelBregmanDuality

section UnifiedCayleyConeDomains

variable {n : ℕ}

/-- Real-to-complex matrix embedding `A ↦ (A : Matrix (Fin n) (Fin n) ℂ)`. -/
def ofRealMat (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  A.map Complex.ofReal

lemma of_real_mat_hermitian (X : SymmMat n) : (ofRealMat X.1)ᴴ = ofRealMat X.1 := by
  ext i j
  simp only [ofRealMat, Matrix.conjTranspose_apply, Matrix.map_apply,
    Complex.star_def, Complex.conj_ofReal]
  exact congrArg Complex.ofReal (X.2.apply i j)

/-- Real `SPD n` embeds into complex `Matrix.PosDef`. -/
theorem of_real_mat_pos_def (β : SPD n) : (ofRealMat β.mat).PosDef := by
  have hsymm : (ofRealMat β.mat).IsHermitian := of_real_mat_hermitian ⟨β.mat, β.symm⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have hre : 0 < Complex.re (star x ⬝ᵥ (ofRealMat β.mat *ᵥ x)) := by
    have hsplit : Complex.re (star x ⬝ᵥ (ofRealMat β.mat *ᵥ x)) =
        (fun i => (x i).re) ⬝ᵥ (β.mat *ᵥ fun i => (x i).re) +
        (fun i => (x i).im) ⬝ᵥ (β.mat *ᵥ fun i => (x i).im) := by
      simp only [dotProduct, Matrix.mulVec, ofRealMat, Matrix.map_apply, Pi.star_apply,
        Complex.star_def, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.conj_re, Complex.conj_im]
    rw [hsplit]
    have hne : (fun i => (x i).re) ≠ (0 : Fin n → ℝ) ∨
        (fun i => (x i).im) ≠ (0 : Fin n → ℝ) := by
      by_contra hboth
      push Not at hboth
      apply hx
      funext i
      exact Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i)
    rcases hne with hre_ne | him_ne
    · exact add_pos_of_pos_of_nonneg (β.pos.dotProduct_mulVec_pos hre_ne)
        (β.pos.posSemidef.dotProduct_mulVec_nonneg _)
    · exact add_pos_of_nonneg_of_pos (β.pos.posSemidef.dotProduct_mulVec_nonneg _)
        (β.pos.dotProduct_mulVec_pos him_ne)
  have him : Complex.im (star x ⬝ᵥ (ofRealMat β.mat *ᵥ x)) = 0 := by
    rw [← Complex.conj_eq_iff_im]
    change star (star x ⬝ᵥ (ofRealMat β.mat *ᵥ x)) = star x ⬝ᵥ (ofRealMat β.mat *ᵥ x)
    conv_lhs =>
      rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hsymm.eq,
          ← Matrix.dotProduct_mulVec]
  exact RCLike.pos_iff.mpr ⟨hre, him⟩

/-- Kähler (`ε = -1`) Cayley defect identity on the tube `Z = X + i β` over `SymmMat n × SPD n`,
    reusing `cayley_bergman_identity`. -/
theorem symm_cone_kahler_cayley_identity (X : SymmMat n) (β : SPD n)
    (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : ((ofRealMat X.1 + Complex.I • ofRealMat β.mat) +
      Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * V = 1) :
    let Z := ofRealMat X.1 + Complex.I • ofRealMat β.mat
    let W := InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge.cayleyW Z V
    (1 : Matrix (Fin n) (Fin n) ℂ) - Wᴴ * W = (4 : ℂ) • (Vᴴ * ofRealMat β.mat * V) :=
  cayley_bergman_identity (ofRealMat X.1) (ofRealMat β.mat) V
    (of_real_mat_hermitian X) (of_real_mat_hermitian ⟨β.mat, β.symm⟩) hV

/-- Embed a real matrix into `Matrix (Fin n) (Fin n) SplitComplex`. -/
def ofRealSplitMat (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) SplitComplex :=
  A.map (fun r => (⟨r, 0⟩ : SplitComplex))

private instance instStarModuleMatrixSplitComplex :
    StarModule ℝ (Matrix (Fin n) (Fin n) SplitComplex) where
  star_smul r M := by
    ext i j <;>
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.smul_apply]

lemma of_real_split_mat_self_adjoint (X : SymmMat n) :
    star (ofRealSplitMat X.1) = ofRealSplitMat X.1 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ofRealSplitMat,
    Matrix.map_apply]
  apply SplitComplex.ext
  · simpa using X.2.apply i j
  · simp

/-- Para-Kähler (`ε = +1`) Cayley defect identity on `Matrix (Fin n) (Fin n) SplitComplex`
    over `SymmMat n × SPD n`, reusing `unified_cayley_parakahler_case`. -/
theorem symm_cone_parakahler_cayley_identity (X : SymmMat n) (β : SPD n)
    (V : Matrix (Fin n) (Fin n) SplitComplex)
    (hV : ((ofRealSplitMat X.1 +
        Matrix.diagonal (fun _ : Fin n => SplitComplex.jUnit) * ofRealSplitMat β.mat) +
        Matrix.diagonal (fun _ : Fin n => SplitComplex.jUnit)) * V = 1) :
    let jMat : Matrix (Fin n) (Fin n) SplitComplex :=
      Matrix.diagonal (fun _ => SplitComplex.jUnit)
    let W := ((ofRealSplitMat X.1 + jMat * ofRealSplitMat β.mat) - jMat) * V
    star W * W - 1 = (4 : ℝ) • (star V * ofRealSplitMat β.mat * V) := by
  intro jMat W
  have hj_sq : jMat * jMat = (1 : ℝ) • (1 : Matrix (Fin n) (Fin n) SplitComplex) := by
    apply Matrix.ext
    intro i k
    by_cases h : i = k
    · subst h; simp [jMat, SplitComplex.jUnit_sq]
    · simp [jMat, h]
  have hj_star : star jMat = -jMat := by
    apply Matrix.ext
    intro i k
    by_cases h : i = k
    · subst h
      apply SplitComplex.ext <;> simp [jMat, SplitComplex.jUnit]
    · have hki : k ≠ i := Ne.symm h
      apply SplitComplex.ext <;> simp [jMat, h, hki]
  have hj_comm : ∀ M : Matrix (Fin n) (Fin n) SplitComplex, jMat * M = M * jMat := by
    intro M
    apply Matrix.ext
    intro i k
    simp [jMat, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  exact unified_cayley_parakahler_case jMat (ofRealSplitMat X.1) (ofRealSplitMat β.mat) V
    hj_sq hj_star hj_comm (of_real_split_mat_self_adjoint X)
    (of_real_split_mat_self_adjoint ⟨β.mat, β.symm⟩) hV

end UnifiedCayleyConeDomains

section MirrorDescentConeFlow

variable {n : ℕ}

/-- Closed-form primal affine relaxation flow in `SymmMat n`:
    `X(t) = (1 - e^{-γ t}) X₀ + e^{-γ t} X₁`. -/
noncomputable def primalConeFlow (X₀ X₁ : SPD n) (γ t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - Real.exp (-γ * t)) • X₀.mat + Real.exp (-γ * t) • X₁.mat

lemma primal_cone_flow_symm (X₀ X₁ : SPD n) (γ t : ℝ) :
    (primalConeFlow X₀ X₁ γ t).IsSymm := by
  unfold primalConeFlow
  exact (X₀.symm.smul _).add (X₁.symm.smul _)

/-- Cone invariance: for `γ ≥ 0` and all `t ≥ 0`, `primalConeFlow X₀ X₁ γ t ∈ SPD n`. -/
theorem primal_cone_flow_pos_def (X₀ X₁ : SPD n) {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (primalConeFlow X₀ X₁ γ t).PosDef := by
  have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
  have hexp_le : Real.exp (-γ * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have h1_nonneg : 0 ≤ 1 - Real.exp (-γ * t) := sub_nonneg.mpr hexp_le
  have hpsd : ((1 - Real.exp (-γ * t)) • X₀.mat).PosSemidef :=
    X₀.pos.posSemidef.smul h1_nonneg
  have hpd : (Real.exp (-γ * t) • X₁.mat).PosDef := X₁.pos.smul hexp_pos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hpsd.isHermitian.add hpd.isHermitian) fun x hx => ?_
  change 0 < star x ⬝ᵥ (((1 - Real.exp (-γ * t)) • X₀.mat + Real.exp (-γ * t) • X₁.mat) *ᵥ x)
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hpsd.dotProduct_mulVec_nonneg x) (hpd.dotProduct_mulVec_pos hx)

/-- Bundled `SPD n`-valued primal flow for `γ ≥ 0` and `t ≥ 0`. -/
noncomputable def primalConeFlowSPD (X₀ X₁ : SPD n) {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    SPD n where
  mat := primalConeFlow X₀ X₁ γ t
  symm := primal_cone_flow_symm X₀ X₁ γ t
  pos := primal_cone_flow_pos_def X₀ X₁ hγ ht

private lemma scalar_flow_deriv_coef_a (γ t : ℝ) :
    -(Real.exp (-γ * t) * (-γ)) = γ - γ * (1 - Real.exp (-γ * t)) := by ring

private lemma scalar_flow_deriv_coef_b (γ t : ℝ) :
    Real.exp (-γ * t) * (-γ) = -(γ * Real.exp (-γ * t)) := by ring

/-- Exact linear relaxation ODE: `X'(t) = γ • (X₀ - X(t))` for all `t : ℝ`. -/
theorem primal_cone_flow_has_deriv_at (X₀ X₁ : SPD n) (γ t : ℝ) :
    HasDerivAt (primalConeFlow X₀ X₁ γ) (γ • (X₀.mat - primalConeFlow X₀ X₁ γ t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -γ * s) (-γ) t := by
    simpa using (hasDerivAt_id t).const_mul (-γ)
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (Real.exp (-γ * t) * (-γ)) t :=
    hlin.exp
  have h1 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-γ * s)) (-(Real.exp (-γ * t) * (-γ))) t :=
    hexp.const_sub 1
  have hA : HasDerivAt (fun s : ℝ => (1 - Real.exp (-γ * s)) • X₀.mat)
      ((-(Real.exp (-γ * t) * (-γ))) • X₀.mat) t :=
    h1.smul_const X₀.mat
  have hB : HasDerivAt (fun s : ℝ => Real.exp (-γ * s) • X₁.mat)
      ((Real.exp (-γ * t) * (-γ)) • X₁.mat) t :=
    hexp.smul_const X₁.mat
  have hfun : (fun s : ℝ => (1 - Real.exp (-γ * s)) • X₀.mat) +
      (fun s : ℝ => Real.exp (-γ * s) • X₁.mat) = primalConeFlow X₀ X₁ γ := by
    funext s
    rfl
  have hderiv :
      (-(Real.exp (-γ * t) * (-γ))) • X₀.mat + (Real.exp (-γ * t) * (-γ)) • X₁.mat =
        γ • (X₀.mat - primalConeFlow X₀ X₁ γ t) := by
    rw [scalar_flow_deriv_coef_a γ t, scalar_flow_deriv_coef_b γ t]
    unfold primalConeFlow
    rw [smul_sub, smul_add, smul_smul, smul_smul, sub_add_eq_sub_sub,
        ← sub_smul, neg_smul]
    rw [← sub_eq_add_neg]
  have hsum := (hA.add hB).congr_deriv hderiv
  rwa [hfun] at hsum

/-- Dual mirror-descent flow `Y(t) = ν (X(t))⁻¹`. -/
noncomputable def dualConeFlow (ν : ℝ) (X₀ X₁ : SPD n) (γ t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ν • (primalConeFlow X₀ X₁ γ t)⁻¹

/-- Cone invariance of the dual flow: `Y(t) ∈ SPD n` for `ν > 0, γ ≥ 0, t ≥ 0`. -/
theorem dual_cone_flow_pos_def {ν : ℝ} (hν : 0 < ν) (X₀ X₁ : SPD n) {γ t : ℝ}
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    (dualConeFlow ν X₀ X₁ γ t).PosDef :=
  (primal_cone_flow_pos_def X₀ X₁ hγ ht).inv.smul hν

/-- Positive-definite inverse mobility along `primalConeFlow`, identifying `kvMobility`
    with `dualConeFlow 1 X₀ X₁ γ t` and proving strict quadratic-form positivity. -/
theorem primal_cone_flow_kv_mobility_pos_def (X₀ X₁ : SPD n) {γ t : ℝ}
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    kvMobility ⟨primalConeFlow X₀ X₁ γ t, primal_cone_flow_symm X₀ X₁ γ t,
      primal_cone_flow_pos_def X₀ X₁ hγ ht⟩ = dualConeFlow 1 X₀ X₁ γ t ∧
      (kvMobility ⟨primalConeFlow X₀ X₁ γ t, primal_cone_flow_symm X₀ X₁ γ t,
        primal_cone_flow_pos_def X₀ X₁ hγ ht⟩).PosDef ∧
      (∀ v : Fin n → ℝ, v ≠ 0 →
        0 < dotProduct v ((kvMobility ⟨primalConeFlow X₀ X₁ γ t,
          primal_cone_flow_symm X₀ X₁ γ t,
          primal_cone_flow_pos_def X₀ X₁ hγ ht⟩).mulVec v)) := by
  have heq : kvMobility ⟨primalConeFlow X₀ X₁ γ t, primal_cone_flow_symm X₀ X₁ γ t,
      primal_cone_flow_pos_def X₀ X₁ hγ ht⟩ = dualConeFlow 1 X₀ X₁ γ t := by
    simp [kvMobility, dualConeFlow]
  have hpos : (kvMobility ⟨primalConeFlow X₀ X₁ γ t, primal_cone_flow_symm X₀ X₁ γ t,
      primal_cone_flow_pos_def X₀ X₁ hγ ht⟩).PosDef := by
    rw [heq]
    exact dual_cone_flow_pos_def zero_lt_one X₀ X₁ hγ ht
  exact ⟨heq, hpos, fun v hv => hpos.dotProduct_mulVec_pos hv⟩

/-- Matrix-inverse derivative in the `L2Operator` normed ring:
    if `HasDerivAt f f' t` and `IsUnit (f t)`, then
    `HasDerivAt (fun s => (f s)⁻¹) (-(f t)⁻¹ * f' * (f t)⁻¹) t`. -/
theorem matrix_inv_has_deriv_at {f : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hu : IsUnit (f t)) :
    HasDerivAt (fun s => (f s)⁻¹) (-(f t)⁻¹ * f' * (f t)⁻¹) t := by
  have hring : (fun s => (f s)⁻¹) = (fun s => Ring.inverse (f s)) := by
    funext s
    exact Matrix.nonsing_inv_eq_ringInverse (f s)
  rw [hring]
  rcases hu with ⟨u, hu_eq⟩
  have hF : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) ↑u⁻¹ ↑u⁻¹) (f t) := by
    simpa [hu_eq] using hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hcomp := hF.comp_hasDerivAt t hf
  have hderiv :
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ) ↑u⁻¹ ↑u⁻¹) f' =
        -(f t)⁻¹ * f' * (f t)⁻¹ := by
    rw [_root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
        Matrix.nonsing_inv_eq_ringInverse, ← hu_eq, Ring.inverse_unit,
        neg_mul, neg_mul]
  exact hcomp.congr_deriv hderiv

/-- Mirror-descent dual Riccati ODE on `SPD n` for all `t ≥ 0`:
    `Y'(t) = γ • (Y(t) - ν⁻¹ • (Y(t) * X₀ * Y(t)))`, bridging directly to
    `souriau_riccati_eq_linear_beta_flow`. -/
theorem dual_cone_flow_has_deriv_at {ν : ℝ} (hν : 0 < ν) (X₀ X₁ : SPD n) {γ t : ℝ}
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    HasDerivAt (dualConeFlow ν X₀ X₁ γ)
      (γ • (dualConeFlow ν X₀ X₁ γ t -
        ν⁻¹ • (dualConeFlow ν X₀ X₁ γ t * X₀.mat * dualConeFlow ν X₀ X₁ γ t))) t := by
  let X := primalConeFlow X₀ X₁ γ
  have hXpos : (X t).PosDef := primal_cone_flow_pos_def X₀ X₁ hγ ht
  have hXu : IsUnit (X t) := hXpos.isUnit
  have hXderiv : HasDerivAt X (γ • (X₀.mat - X t)) t :=
    primal_cone_flow_has_deriv_at X₀ X₁ γ t
  have hInvDeriv := matrix_inv_has_deriv_at hXderiv hXu
  have hYderiv : HasDerivAt (dualConeFlow ν X₀ X₁ γ)
      (ν • (-(X t)⁻¹ * (γ • (X₀.mat - X t)) * (X t)⁻¹)) t :=
    hInvDeriv.const_smul ν
  have hL : (X t)⁻¹ * X t = 1 :=
    Matrix.nonsing_inv_mul (X t) (isUnit_iff_ne_zero.mpr hXpos.det_pos.ne')
  have hR : X t * (X t)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (X t) (isUnit_iff_ne_zero.mpr hXpos.det_pos.ne')
  have hL_dual : (ν⁻¹ • X t) * dualConeFlow ν X₀ X₁ γ t = 1 := by
    dsimp [dualConeFlow]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hν.ne', one_smul, hR]
  have hR_dual : dualConeFlow ν X₀ X₁ γ t * (ν⁻¹ • X t) = 1 := by
    dsimp [dualConeFlow]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hν.ne', one_smul, hL]
  have hric := souriau_riccati_eq_linear_beta_flow ν hν.ne'
    (dualConeFlow ν X₀ X₁ γ t) (ν⁻¹ • X t) X₀.mat hL_dual hR_dual
  have hX_sub : X₀.mat - X t =
      (-ν) • ((ν⁻¹ • X t) * (dualConeFlow ν X₀ X₁ γ t -
        ν⁻¹ • (dualConeFlow ν X₀ X₁ γ t * X₀.mat * dualConeFlow ν X₀ X₁ γ t)) *
        (ν⁻¹ • X t)) := by
    have hbeta : ν • (ν⁻¹ • X t) = X t := by
      rw [smul_smul, mul_inv_cancel₀ hν.ne', one_smul]
    simpa [hbeta] using hric.symm
  have h_alg :
      ν • (-(X t)⁻¹ * (γ • (X₀.mat - X t)) * (X t)⁻¹) =
        γ • (dualConeFlow ν X₀ X₁ γ t -
          ν⁻¹ • (dualConeFlow ν X₀ X₁ γ t * X₀.mat * dualConeFlow ν X₀ X₁ γ t)) := by
    set Qdot := dualConeFlow ν X₀ X₁ γ t -
      ν⁻¹ • (dualConeFlow ν X₀ X₁ γ t * X₀.mat * dualConeFlow ν X₀ X₁ γ t)
    rw [hX_sub]
    simp only [Matrix.mul_smul, Matrix.smul_mul, neg_mul, mul_neg, smul_neg, neg_smul,
        neg_neg, smul_smul]
    have hcancel : (X t)⁻¹ * (X t * Qdot * X t) * (X t)⁻¹ = Qdot := by
      calc (X t)⁻¹ * (X t * Qdot * X t) * (X t)⁻¹
          = ((X t)⁻¹ * X t) * Qdot * (X t * (X t)⁻¹) := by noncomm_ring
        _ = Qdot := by rw [hL, hR, one_mul, mul_one]
    rw [hcancel]
    congr 1
    field_simp [hν.ne']
  exact hYderiv.congr_deriv h_alg

end MirrorDescentConeFlow

section NoncommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨matSplitA, matSplitB, matrix2_split_noncomm⟩

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨pauli1C, pauli2C, herm2_sigma1_sigma2_noncomm⟩

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) SplitComplex`. -/
theorem matrix2_split_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) SplitComplex, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) SplitComplex => (M 0 0).re) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommutativityWitnesses

end InfoGeometry.PureMath.SymmetricConeCayleyLegendre

