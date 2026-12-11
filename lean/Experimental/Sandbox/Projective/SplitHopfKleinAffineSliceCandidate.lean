/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Projective.SplitQuaternionHopfBundle
import InfoGeometry.Categorical.SplitQuaternionDoubledHopf
import InfoGeometry.Projective.SplitQuaternionNativeBridge
import InfoGeometry.Projective.KleinQuadricPlucker
import InfoGeometry.Canonical.SplitOctonionHopfNullCone
import InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis
import InfoGeometry.Canonical.Gr24ComplementaryKleinPositroidCellForm
import InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-!
# Split-quaternion Hopf base as a normalized affine slice of the Klein quadric

The existing Hopf base is the affine level set `t^2 + reducedNorm q = 1`,
with split-quaternion norm signature `(2,2)`. The explicit Pluecker coordinates
below identify it with the affine slice of the real Klein cone specified by
`p03 - p12 = 2`. The normalization condition is essential: this is not an
identification of the projective Klein quadric with the Hopf base, and makes no
claim about Engel's `S^6` construction.
-/

noncomputable section

namespace InfoGeometry.Experimental.SplitHopfKleinAffineSlice

open InfoGeometry.Canonical.SplitCayleyDicksonEquiv
open InfoGeometry.Projective.SplitQuaternionHopf
open InfoGeometry.Projective.KleinQuadricPlucker
open scoped LinearAlgebra.Projectivization

/-! ## Klein quadric as a linear section of the split-octonion Hermitian cone -/

/-- Injectively encode six Plücker coordinates in the Hermitian
split-octonion carrier. The Zorn vector entries use only one coordinate axis. -/
def kleinToHermitian (P : Plucker6 ℝ) :
    _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.HermitianCoordinates :=
  (P.p01, P.p23,
    _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornMk
      P.p02 P.p13 ![P.p03, 0, 0] ![P.p12, 0, 0])

/-- On this six-coordinate section, the split-octonion Hermitian
determinant is exactly the Klein quadratic, with the Plücker sign convention
used by `KleinQuadricPlucker`. -/
theorem kleinToHermitian_determinant (P : Plucker6 ℝ) :
    _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.determinant
      (kleinToHermitian P) = Plucker6.kleinQ P := by
  simp [kleinToHermitian,
    _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.determinant,
    _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornNorm,
    _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornMk,
    _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornA,
    _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornB,
    _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornX,
    _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornY,
    _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.dot3,
    Plucker6.kleinQ]
  ring

/-- The Klein quadric equation is equivalent to nullity in the split
octonion Hermitian determinant restricted to the displayed linear section. -/
theorem kleinToHermitian_null_iff (P : Plucker6 ℝ) :
    Plucker6.kleinQ P = 0 ↔
      _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.determinant
        (kleinToHermitian P) = 0 := by
  rw [kleinToHermitian_determinant]

/-- The coordinate embedding loses no Plücker coordinate. -/
theorem kleinToHermitian_injective : Function.Injective kleinToHermitian := by
  intro P Q h
  apply Plucker6.ext
  · exact congrArg Prod.fst h
  · simpa [kleinToHermitian,
      _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornMk] using
      congrArg (fun X : _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.HermitianCoordinates =>
        _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornA X.2.2) h
  · simpa [kleinToHermitian,
      _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornMk] using
      congrArg (fun X : _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.HermitianCoordinates =>
        _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornX X.2.2 0) h
  · simpa [kleinToHermitian,
      _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornMk] using
      congrArg (fun X : _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.HermitianCoordinates =>
        _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornY X.2.2 0) h
  · simpa [kleinToHermitian,
      _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornMk] using
      congrArg (fun X : _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.HermitianCoordinates =>
        _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornB X.2.2) h
  · exact congrArg (fun X : _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.HermitianCoordinates => X.2.1) h

/-! ## Split-quaternion subalgebra in the explicit Zorn carrier -/

open _root_.InfoGeometry.Canonical.ZornVectorMatrixExplicit

/-- Embed a real `2 × 2` matrix into the axis-zero Zorn slice.  On this
four-dimensional slice, the Zorn product is ordinary matrix multiplication. -/
def matrix2ToZornCoord (A : Matrix (Fin 2) (Fin 2) ℝ) : ZornCoord :=
  zornMk (A 0 0) (A 1 1) ![A 0 1, 0, 0] ![A 1 0, 0, 0]

/-- The axis-zero Zorn slice retains all four entries of the matrix. -/
theorem matrix2ToZornCoord_injective : Function.Injective matrix2ToZornCoord := by
  intro A B h
  ext i j
  fin_cases i <;> fin_cases j
  · have h00 := congrArg zornA h
    simpa [matrix2ToZornCoord, zornMk, zornA] using h00
  · have h01 := congrArg (fun z : ZornCoord => zornX z 0) h
    simpa [matrix2ToZornCoord, zornMk, zornX] using h01
  · have h10 := congrArg (fun z : ZornCoord => zornY z 0) h
    simpa [matrix2ToZornCoord, zornMk, zornY] using h10
  · have h11 := congrArg zornB h
    simpa [matrix2ToZornCoord, zornMk, zornB] using h11

/-- The axis-zero Zorn embedding preserves multiplication. -/
theorem matrix2ToZornCoord_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    zornMul (matrix2ToZornCoord A) (matrix2ToZornCoord B) =
      matrix2ToZornCoord (A * B) := by
  apply Prod.ext
  · simp [matrix2ToZornCoord, zornMul, zornMk, zornA, zornB, zornX, zornY,
      dot3, cross3, Matrix.mul_apply, Fin.sum_univ_two]
  · apply Prod.ext
    · simp [matrix2ToZornCoord, zornMul, zornMk, zornA, zornB, zornX, zornY,
        dot3, cross3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    · apply Prod.ext
      · funext i
        fin_cases i <;> simp [matrix2ToZornCoord, zornMul, zornMk, zornA, zornB,
          zornX, zornY, dot3, cross3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      · funext i
        fin_cases i <;> simp [matrix2ToZornCoord, zornMul, zornMk, zornA, zornB,
          zornX, zornY, dot3, cross3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The Zorn norm on the embedded slice is the ordinary matrix determinant. -/
theorem zornNorm_matrix2ToZornCoord (A : Matrix (Fin 2) (Fin 2) ℝ) :
    zornNorm (matrix2ToZornCoord A) = Matrix.det A := by
  simp [matrix2ToZornCoord, zornNorm, zornMk, zornA, zornB, zornX, zornY,
    dot3, Matrix.det_fin_two]

/-- Mathlib's native split-quaternion carrier embeds multiplicatively into the
explicit real Zorn coordinates through its existing matrix algebra equivalence. -/
def splitQuaternionToZornCoord
    (q : _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.SplitQuaternion) : ZornCoord :=
  matrix2ToZornCoord
    (_root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionEquivMatrix q)

/-- The native split-quaternion carrier is faithfully represented in `ZornCoord`. -/
theorem splitQuaternionToZornCoord_injective : Function.Injective splitQuaternionToZornCoord := by
  intro q r h
  apply _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionEquivMatrix.injective
  exact matrix2ToZornCoord_injective h

/-- The native split-quaternion image in the explicit Zorn carrier is exactly
the four-dimensional axis-zero slice. -/
theorem splitQuaternionToZornCoord_range_iff (z : ZornCoord) :
    (∃ q : SplitQuaternion, splitQuaternionToZornCoord q = z) ↔
      zornX z 1 = 0 ∧ zornX z 2 = 0 ∧ zornY z 1 = 0 ∧ zornY z 2 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp [splitQuaternionToZornCoord, matrix2ToZornCoord,
      zornMk, zornX, zornY]
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    rcases z with ⟨a, b, x, y⟩
    change x 1 = 0 at hx1
    change x 2 = 0 at hx2
    change y 1 = 0 at hy1
    change y 2 = 0 at hy2
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, x 0; y 0, b]
    refine ⟨_root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionEquivMatrix.symm A, ?_⟩
    change matrix2ToZornCoord (_root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionEquivMatrix
      (_root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionEquivMatrix.symm A)) =
        (a, b, x, y)
    rw [_root_.AlgEquiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext i
          fin_cases i
          · rfl
          · exact hx1.symm
          · exact hx2.symm
        · funext i
          fin_cases i
          · rfl
          · exact hy1.symm
          · exact hy2.symm

theorem splitQuaternionToZornCoord_mul
    (q r : _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.SplitQuaternion) :
    splitQuaternionToZornCoord (q * r) =
      zornMul (splitQuaternionToZornCoord q) (splitQuaternionToZornCoord r) := by
  rw [splitQuaternionToZornCoord, splitQuaternionToZornCoord,
    splitQuaternionToZornCoord,
    map_mul _ q r, matrix2ToZornCoord_mul]

theorem zornNorm_splitQuaternionToZornCoord
    (q : _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.SplitQuaternion) :
    zornNorm (splitQuaternionToZornCoord q) =
      _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.reducedNorm q := by
  rw [splitQuaternionToZornCoord, zornNorm_matrix2ToZornCoord,
    ← _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.reducedNorm_eq_det]

/-- Quaternionic conjugation on the native split-quaternion carrier agrees
with principal Zorn conjugation on its embedded matrix slice. -/
theorem splitQuaternionToZornCoord_star
    (q : _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.SplitQuaternion) :
    splitQuaternionToZornCoord (star q) = zornConj (splitQuaternionToZornCoord q) := by
  ext <;> simp [splitQuaternionToZornCoord, matrix2ToZornCoord, zornConj, zornMk,
    zornA, zornB, zornX, zornY,
    _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionEquivMatrix,
    _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionToMatrix] <;> ring

/-- Restriction of the split-octonion Hermitian quadratic map to the embedded
split-quaternion pair. Its two diagonal entries are the native reduced norms,
and its off-diagonal entry is the embedded native Hopf product. -/
theorem splitQuaternionPair_hopfHermitian
    (q r : _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.SplitQuaternion) :
    _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.hopfHermitian
      (splitQuaternionToZornCoord q) (splitQuaternionToZornCoord r) =
      (_root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.reducedNorm q,
        _root_.InfoGeometry.Canonical.SplitCayleyDicksonEquiv.reducedNorm r,
        splitQuaternionToZornCoord (q * star r)) := by
  apply Prod.ext
  · exact zornNorm_splitQuaternionToZornCoord q
  · apply Prod.ext
    · exact zornNorm_splitQuaternionToZornCoord r
    · change zornMul (splitQuaternionToZornCoord q)
        (zornConj (splitQuaternionToZornCoord r)) = _
      rw [← splitQuaternionToZornCoord_star r, ← splitQuaternionToZornCoord_mul]

/-- Pluecker coordinates of a Hopf-base point, in the order `01,02,03,12,13,23`.
The two affine constants encode the norm-one normalization. -/
def toPlucker (b : Base) : Plucker6 ℝ where
  p01 := b.val.1 + b.val.2.imJ
  p02 := b.val.2.imK + b.val.2.re
  p03 := b.val.2.imI + 1
  p12 := b.val.2.imI - 1
  p13 := b.val.2.imK - b.val.2.re
  p23 := b.val.1 - b.val.2.imJ

/-- The image is the normalized affine slice of the Klein quadric. -/
def IsHopfSlice (P : Plucker6 ℝ) : Prop :=
  P.p03 - P.p12 = 2 ∧ Plucker6.kleinQ P = 0

/-- Coordinate tuple used to give the native Plücker carrier its ordinary
six-dimensional real topology. -/
def pluckerCoordinates (P : Plucker6 ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (P.p01, P.p02, P.p03, P.p12, P.p13, P.p23)

def pluckerOfCoordinates (c : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : Plucker6 ℝ :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩

def pluckerCoordinatesEquiv : Plucker6 ℝ ≃ ℝ × ℝ × ℝ × ℝ × ℝ × ℝ where
  toFun := pluckerCoordinates
  invFun := pluckerOfCoordinates
  left_inv P := by cases P; rfl
  right_inv c := by cases c with | mk a rest => cases rest with
    | mk b rest => cases rest with
      | mk c rest => cases rest with
        | mk d rest => cases rest with
          | mk e f => rfl

instance plucker6RealTopologicalSpace : TopologicalSpace (Plucker6 ℝ) :=
  TopologicalSpace.induced pluckerCoordinates inferInstance

def pluckerCoordinatesHomeomorph : Plucker6 ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  pluckerCoordinatesEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

abbrev HopfKleinSlice := {P : Plucker6 ℝ // IsHopfSlice P}

/-- Exact polynomial compatibility: before imposing the Hopf-base equation,
the Klein quadratic evaluated on these coordinates is the base quadratic minus
one. This identity is the algebraic reason the Hopf base lands on the quadric. -/
theorem toPlucker_klein_residual (b : Base) :
    Plucker6.kleinQ (toPlucker b) =
      b.val.1 ^ 2 + reducedNorm b.val.2 - 1 := by
  change (b.val.1 + b.val.2.imJ) * (b.val.1 - b.val.2.imJ) -
    (b.val.2.imK + b.val.2.re) * (b.val.2.imK - b.val.2.re) +
    (b.val.2.imI + 1) * (b.val.2.imI - 1) = _
  rw [reducedNorm_def]
  ring

theorem toPlucker_mem_slice (b : Base) : IsHopfSlice (toPlucker b) := by
  constructor
  · simp [toPlucker]
    norm_num
  · rw [toPlucker_klein_residual]
    linarith [b.property]

@[fun_prop]
theorem continuous_toPlucker : Continuous toPlucker := by
  apply pluckerCoordinatesHomeomorph.isInducing.continuous_iff.mpr
  change Continuous (fun b : Base =>
    (b.val.1 + b.val.2.imJ, b.val.2.imK + b.val.2.re,
      b.val.2.imI + 1, b.val.2.imI - 1,
      b.val.2.imK - b.val.2.re, b.val.1 - b.val.2.imJ))
  fun_prop

/-- Every normalized Hopf-base image is represented by an actual line in the
native four-coordinate projective carrier. The affine normalization guarantees
that at least one of the `p03` and `p12` charts is available. -/
theorem toPlucker_is_pluckerLine (b : Base) :
    ∃ X Y : Vec4 ℝ, Plucker6.pluckerLine X Y = toPlucker b := by
  have hslice := toPlucker_mem_slice b
  have hklein : Plucker6.kleinQ (toPlucker b) = 0 := hslice.2
  by_cases hp03 : (toPlucker b).p03 ≠ 0
  · exact kleinRel_exists_pluckerLine_of_p03_ne_zero (toPlucker b) hklein hp03
  · have hp03zero : (toPlucker b).p03 = 0 := not_ne_iff.mp hp03
    have hp12 : (toPlucker b).p12 ≠ 0 := by
      intro hp12zero
      have h := hslice.1
      change (toPlucker b).p03 - (toPlucker b).p12 = 2 at h
      rw [hp03zero, hp12zero] at h
      norm_num at h
    exact kleinRel_exists_pluckerLine_of_p12_ne_zero (toPlucker b) hklein hp12

/-- The coordinate map is injective: the paired sums and differences recover
the scalar and all four split-quaternion coordinates. -/
theorem toPlucker_injective : Function.Injective toPlucker := by
  intro b c h
  rcases b with ⟨⟨bt, bq⟩, hb⟩
  rcases c with ⟨⟨ct, cq⟩, hc⟩
  change toPlucker ⟨(bt, bq), hb⟩ = toPlucker ⟨(ct, cq), hc⟩ at h
  have h01 := congrArg Plucker6.p01 h
  have h23 := congrArg Plucker6.p23 h
  have h02 := congrArg Plucker6.p02 h
  have h13 := congrArg Plucker6.p13 h
  have h03 := congrArg Plucker6.p03 h
  have h12 := congrArg Plucker6.p12 h
  simp [toPlucker] at h01 h23 h02 h13 h03 h12
  have ht : bt = ct := by linarith [h01, h23]
  have hw : bq.re = cq.re := by linarith [h02, h13]
  have hx : bq.imI = cq.imI := by linarith [h03, h12]
  have hy : bq.imJ = cq.imJ := by linarith [h01, h23]
  have hz : bq.imK = cq.imK := by linarith [h02, h13]
  apply Subtype.ext
  apply Prod.ext
  · exact ht
  · cases bq
    cases cq
    simp_all

/-- Recover the normalized split-quaternion base coordinates from a point on
the affine Klein slice. -/
def sliceCoordinates (P : HopfKleinSlice) : ℝ × SplitQuaternion :=
  let c := P.val
  (((c.p01 + c.p23) / 2),
    ⟨(c.p02 - c.p13) / 2, (c.p03 + c.p12) / 2,
      (c.p01 - c.p23) / 2, (c.p02 + c.p13) / 2⟩)

theorem sliceCoordinates_mem_base (P : HopfKleinSlice) :
    (sliceCoordinates P).1 ^ 2 + reducedNorm (sliceCoordinates P).2 = 1 := by
  have haff := P.property.1
  have hklein := P.property.2
  change P.val.p01 * P.val.p23 - P.val.p02 * P.val.p13 +
      P.val.p03 * P.val.p12 = 0 at hklein
  rw [reducedNorm_def]
  dsimp [sliceCoordinates]
  nlinarith

def sliceToBase (P : HopfKleinSlice) : Base :=
  ⟨sliceCoordinates P, sliceCoordinates_mem_base P⟩

@[fun_prop]
theorem continuous_sliceCoordinates : Continuous sliceCoordinates := by
  have hcoords : Continuous (fun P : HopfKleinSlice => pluckerCoordinates P.val) :=
    pluckerCoordinatesHomeomorph.continuous.comp
      (continuous_subtype_val : Continuous (fun P : HopfKleinSlice => P.val))
  have h01 : Continuous (fun P : HopfKleinSlice => P.val.p01) := by
    change Continuous (fun P : HopfKleinSlice => (pluckerCoordinates P.val).1)
    exact continuous_fst.comp hcoords
  have h02 : Continuous (fun P : HopfKleinSlice => P.val.p02) := by
    change Continuous (fun P : HopfKleinSlice => (pluckerCoordinates P.val).2.1)
    exact continuous_fst.comp (continuous_snd.comp hcoords)
  have h03 : Continuous (fun P : HopfKleinSlice => P.val.p03) := by
    change Continuous (fun P : HopfKleinSlice => (pluckerCoordinates P.val).2.2.1)
    exact continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hcoords))
  have h12 : Continuous (fun P : HopfKleinSlice => P.val.p12) := by
    change Continuous (fun P : HopfKleinSlice => (pluckerCoordinates P.val).2.2.2.1)
    exact continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hcoords)))
  have h13 : Continuous (fun P : HopfKleinSlice => P.val.p13) := by
    change Continuous (fun P : HopfKleinSlice => (pluckerCoordinates P.val).2.2.2.2.1)
    exact continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp hcoords))))
  have h23 : Continuous (fun P : HopfKleinSlice => P.val.p23) := by
    change Continuous (fun P : HopfKleinSlice => (pluckerCoordinates P.val).2.2.2.2.2)
    exact continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp hcoords))))
  have hscalar : Continuous (fun P : HopfKleinSlice =>
      (P.val.p01 + P.val.p23) / 2) := by
    exact (h01.add h23).div_const 2
  have hquat : Continuous (fun P : HopfKleinSlice =>
      (⟨(P.val.p02 - P.val.p13) / 2, (P.val.p03 + P.val.p12) / 2,
        (P.val.p01 - P.val.p23) / 2, (P.val.p02 + P.val.p13) / 2⟩ : SplitQuaternion)) := by
    apply continuous_iff_coordinates.mpr
    exact ⟨(h02.sub h13).div_const 2, (h03.add h12).div_const 2,
      (h01.sub h23).div_const 2, (h02.add h13).div_const 2⟩
  exact hscalar.prodMk hquat

@[fun_prop]
theorem continuous_sliceToBase : Continuous sliceToBase := by
  change Continuous (fun P : HopfKleinSlice =>
    (⟨sliceCoordinates P, sliceCoordinates_mem_base P⟩ : Base))
  exact Continuous.subtype_mk continuous_sliceCoordinates sliceCoordinates_mem_base

/-- The Hopf base is homeomorphic to its normalized affine Klein slice. The
homeomorphism is given by the six Plücker coordinates and their explicit
linear inverse; it is not a projective identification. -/
def baseKleinSliceHomeomorph : Base ≃ₜ HopfKleinSlice where
  toFun b := ⟨toPlucker b, toPlucker_mem_slice b⟩
  invFun := sliceToBase
  left_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · simp [sliceToBase, sliceCoordinates, toPlucker]
    · ext <;> simp [sliceToBase, sliceCoordinates, toPlucker]
  right_inv P := by
    apply Subtype.ext
    apply Plucker6.ext <;>
      simp [sliceToBase, sliceCoordinates, toPlucker] <;> linarith [P.property.1]
  continuous_toFun := continuous_toPlucker.subtype_mk _
  continuous_invFun := continuous_sliceToBase

/-- The quotient of the native split-quaternion Hopf total space by equality
of Hopf readouts is homeomorphic to the normalized affine Klein slice. -/
def hopfQuotientKleinSliceHomeomorph :
    Quotient (Setoid.ker hopf) ≃ₜ HopfKleinSlice :=
  hopfQuotientHomeomorph.trans baseKleinSliceHomeomorph

/-- The native split-Hopf base cannot be homeomorphic to a compact space.
This records the precise topological boundary relevant to the compact `S⁶`
fragment: that fragment cannot be identified with the Hopf base itself. -/
theorem no_homeomorph_hopfBase_to_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] : ¬ Nonempty (Base ≃ₜ X) := by
  rintro ⟨e⟩
  have hcompactImage : IsCompact (e.symm '' (Set.univ : Set X)) :=
    isCompact_univ.image e.symm.continuous
  have himage : e.symm '' (Set.univ : Set X) = Set.univ := by
    ext b
    simp
  apply base_not_compact
  rw [← himage]
  exact hcompactImage

/-- The standard smooth six-sphere as the unit sphere in the seven-dimensional
real Euclidean space. Its compactness rules out a homeomorphism from the
split-Hopf base, whose scalar coordinate is unbounded. This is a carrier-level
obstruction only; it does not identify this base with Engel's complex threefold. -/
abbrev StandardSixSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1

theorem no_homeomorph_hopfBase_to_standardSixSphere :
    ¬ Nonempty (Base ≃ₜ StandardSixSphere) := by
  letI : CompactSpace StandardSixSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)
  exact no_homeomorph_hopfBase_to_compact

/-- The normalized affine Klein slice is likewise not homeomorphic to the
standard six-sphere, by transporting a hypothetical homeomorphism through the
already-proved base/slice homeomorphism. -/
theorem no_homeomorph_kleinSlice_to_standardSixSphere :
    ¬ Nonempty (HopfKleinSlice ≃ₜ StandardSixSphere) := by
  rintro ⟨e⟩
  exact no_homeomorph_hopfBase_to_standardSixSphere
    ⟨baseKleinSliceHomeomorph.trans e⟩

/-- The normalized split-quaternion Hopf total space is noncompact: its first
split-quaternion real coordinate is a continuous unbounded function. Thus the
total space also cannot be homeomorphic to the compact standard six-sphere.
This carrier obstruction does not identify it with Engel's threefold. -/
theorem no_homeomorph_hopfTotal_to_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] : ¬ Nonempty (Total ≃ₜ X) := by
  rintro ⟨e⟩
  have hcompact : IsCompact (Set.univ : Set Total) := by
    have h := isCompact_univ.image e.symm.continuous
    have heq : e.symm '' (Set.univ : Set X) = Set.univ := by
      ext v
      simp
    rw [← heq]
    exact h
  have hreadout : Continuous (fun v : Total => v.val.1.re) := by
    exact InfoGeometry.Canonical.SplitCayleyDicksonEquiv.continuous_re.comp
      (continuous_fst.comp continuous_subtype_val)
  have hbounded : BddAbove
      ((fun v : Total => v.val.1.re) '' (Set.univ : Set Total)) :=
    IsCompact.bddAbove_image hcompact hreadout.continuousOn
  obtain ⟨C, hC⟩ := bddAbove_def.mp hbounded
  obtain ⟨v, hv⟩ := total_first_coordinate_unbounded C
  have hmem : v.val.1.re ∈
      (fun v : Total => v.val.1.re) '' (Set.univ : Set Total) :=
    ⟨v, Set.mem_univ _, rfl⟩
  exact (not_lt_of_ge (hC _ hmem)) hv

theorem no_homeomorph_hopfTotal_to_standardSixSphere :
    ¬ Nonempty (Total ≃ₜ StandardSixSphere) := by
  letI : CompactSpace StandardSixSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 7)) 1)
  exact no_homeomorph_hopfTotal_to_compact

/-- Coordinate action on Plücker space induced by exchanging the two columns
of a split-quaternion Hopf vector. -/
def pluckerTwist (P : Plucker6 ℝ) : Plucker6 ℝ where
  p01 := -P.p01
  p02 := -P.p13
  p03 := -P.p12
  p12 := -P.p03
  p13 := -P.p02
  p23 := -P.p23

theorem pluckerTwist_preserves_klein (P : Plucker6 ℝ) :
    Plucker6.kleinQ (pluckerTwist P) = Plucker6.kleinQ P := by
  simp [pluckerTwist, Plucker6.kleinQ]
  ring

def kleinSliceTwist (P : HopfKleinSlice) : HopfKleinSlice :=
  ⟨pluckerTwist P.val, by
    constructor
    · change -P.val.p12 - -P.val.p03 = 2
      linarith [P.property.1]
    · rw [pluckerTwist_preserves_klein]
      exact P.property.2⟩

theorem pluckerTwist_involutive (P : Plucker6 ℝ) :
    pluckerTwist (pluckerTwist P) = P := by
  apply Plucker6.ext <;> simp [pluckerTwist]

theorem kleinSliceTwist_involutive (P : HopfKleinSlice) :
    kleinSliceTwist (kleinSliceTwist P) = P := by
  apply Subtype.ext
  exact pluckerTwist_involutive P.val

/-- The native doubled-Hopf base involution acts on the affine Klein slice by
the explicit Plücker coordinate transformation `pluckerTwist`. -/
theorem toPlucker_baseSwap (b : Base) :
    toPlucker (baseSwap b) = pluckerTwist (toPlucker b) := by
  apply Plucker6.ext <;> simp [toPlucker, pluckerTwist, baseSwap] <;> ring

theorem baseKleinSliceHomeomorph_intertwines_twist (b : Base) :
    baseKleinSliceHomeomorph (baseSwap b) =
      kleinSliceTwist (baseKleinSliceHomeomorph b) := by
  apply Subtype.ext
  exact toPlucker_baseSwap b

/-- The Plücker involution on the normalized Klein slice is genuinely
nontrivial: it moves the image of the split-Hopf north pole. This transports
the existing base-twist witness through the proved homeomorphism. -/
theorem kleinSliceTwist_nontrivial :
    ∃ P : HopfKleinSlice, kleinSliceTwist P ≠ P := by
  let b : Base := InfoGeometry.Projective.SplitQuaternionHopf.hopf
    InfoGeometry.Projective.SplitQuaternionHopf.northPole
  refine ⟨baseKleinSliceHomeomorph b, ?_⟩
  intro hfixed
  have htransport := baseKleinSliceHomeomorph_intertwines_twist b
  have hbase : baseKleinSliceHomeomorph (baseSwap b) =
      baseKleinSliceHomeomorph b := htransport.trans hfixed
  have hmove : baseSwap b ≠ b := by
    change InfoGeometry.Categorical.SplitQuaternionDoubledHopf.doubledHopf.baseTwist
        (InfoGeometry.Projective.SplitQuaternionHopf.hopf
          InfoGeometry.Projective.SplitQuaternionHopf.northPole) ≠
      InfoGeometry.Projective.SplitQuaternionHopf.hopf
        InfoGeometry.Projective.SplitQuaternionHopf.northPole
    exact InfoGeometry.Categorical.SplitQuaternionDoubledHopf.baseTwist_nontrivial
  exact hmove (baseKleinSliceHomeomorph.injective hbase)

/-- Projectivize the normalized affine Hopf/Klein slice into the repository's
canonical projective Klein locus. The normalization `p03 - p12 = 2` gives a
nonzero representative, while the Klein equation supplies locus membership. -/
noncomputable def hopfSliceProjectiveKleinReadout (P : HopfKleinSlice) :
    InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.ProjectivePluckerQuadricLocus := by
  let V := InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6 P.val
  have hV : V ≠ 0 := by
    intro hzero
    have h03 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p03 hzero
    have h12 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p12 hzero
    have hz03 : (0 : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4).p03 = 0 := by
      have hz := congrArg (fun f : Fin 6 → ℝ => f 2)
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv.map_zero
      simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply]
        using hz
    have hz12 : (0 : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4).p12 = 0 := by
      have hz := congrArg (fun f : Fin 6 → ℝ => f 3)
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv.map_zero
      simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply]
        using hz
    simp [V, InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6,
      hz03, hz12] at h03 h12
    linarith [P.property.1]
  refine ⟨Projectivization.mk ℝ V hV, ?_⟩
  apply (InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.projectiveIsKleinFormZero_mk_iff
    V hV).2
  simpa [V,
    InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6,
    InfoGeometry.Canonical.FierzKleinFoundation.kleinForm,
    InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.kleinQ] using P.property.2

/-- The projective Hopf readout lies inside the projective affine chart cut out
by `p03 - p12 ≠ 0`. Its chosen representative may have another scale, but
projective equality carries the normalized value `2` to a nonzero scalar
multiple. -/
theorem hopfSliceProjectiveKleinReadout_avoids_chart_boundary (P : HopfKleinSlice) :
    let q := hopfSliceProjectiveKleinReadout P
    q.val.rep.p03 - q.val.rep.p12 ≠ 0 := by
  dsimp
  let V := InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6 P.val
  have hV : V ≠ 0 := by
    intro hzero
    have h03 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p03 hzero
    have h12 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p12 hzero
    have hz03 : (0 : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4).p03 = 0 := by
      have hz := congrArg (fun f : Fin 6 → ℝ => f 2)
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv.map_zero
      simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply]
        using hz
    have hz12 : (0 : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4).p12 = 0 := by
      have hz := congrArg (fun f : Fin 6 → ℝ => f 3)
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv.map_zero
      simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply]
        using hz
    simp [V, InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6,
      hz03, hz12] at h03 h12
    linarith [P.property.1]
  have hproj :
      Projectivization.mk ℝ (hopfSliceProjectiveKleinReadout P).val.rep
          (Projectivization.rep_nonzero _) = Projectivization.mk ℝ V hV := by
    calc
      Projectivization.mk ℝ (hopfSliceProjectiveKleinReadout P).val.rep
          (Projectivization.rep_nonzero _) = (hopfSliceProjectiveKleinReadout P).val :=
            Projectivization.mk_rep _
      _ = Projectivization.mk ℝ V hV := rfl
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff ℝ
      (hopfSliceProjectiveKleinReadout P).val.rep V
      (Projectivization.rep_nonzero _) hV).mp hproj
  rw [Units.smul_def] at hc
  have hlin := congrArg
    InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv hc
  rw [map_smul] at hlin
  have h03 := congrFun hlin 2
  have h12 := congrFun hlin 3
  simp [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv,
    InfoGeometry.Canonical.FierzKleinFoundation.bivector4Coordinates,
    V, InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6] at h03 h12
  have hnorm : V.p03 - V.p12 = 2 := by
    simp [V, InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6]
    exact P.property.1
  have hcut : (c : ℝ) * 2 =
      (hopfSliceProjectiveKleinReadout P).val.rep.p03 -
        (hopfSliceProjectiveKleinReadout P).val.rep.p12 := by
    have hnorm' : (P.val.p03 : ℝ) - P.val.p12 = 2 := P.property.1
    rw [← h03, ← h12]
    rw [← mul_sub, hnorm']
  intro hzero
  have hc0 : (c : ℝ) = 0 := by
    have hmul : (c : ℝ) * 2 = 0 := by rw [← hzero]; exact hcut
    exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)
  exact c.ne_zero hc0

/-- Every real projective Klein point whose representative has
`p03 - p12 ≠ 0` has a unique normalized affine representative in the Hopf
Klein slice. Thus the projectivized Hopf readout has exactly this chart as its
image, rather than merely landing in the projective Klein locus. -/
theorem hopfSliceProjectiveKleinReadout_surjective_onto_chart
    (q : InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.ProjectivePluckerQuadricLocus)
    (hchart : q.val.rep.p03 - q.val.rep.p12 ≠ 0) :
    ∃ P : HopfKleinSlice, hopfSliceProjectiveKleinReadout P = q := by
  let c : ℝ := 2 / (q.val.rep.p03 - q.val.rep.p12)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero (by norm_num) hchart
  have hklein :
      InfoGeometry.Canonical.FierzKleinFoundation.kleinForm q.val.rep = 0 := by
    have hrep := q.property
    change Projectivization.lift _ _ q.val at hrep
    rw [← Projectivization.mk_rep q.val] at hrep
    rw [Projectivization.lift_mk] at hrep
    simpa using hrep
  let P : Plucker6 ℝ :=
    ⟨c * q.val.rep.p01, c * q.val.rep.p02, c * q.val.rep.p03,
      c * q.val.rep.p12, c * q.val.rep.p13, c * q.val.rep.p23⟩
  have hslice : IsHopfSlice P := by
    constructor
    · dsimp [P, c]
      field_simp [hchart]
    · change (c * q.val.rep.p01) * (c * q.val.rep.p23) -
          (c * q.val.rep.p02) * (c * q.val.rep.p13) +
          (c * q.val.rep.p03) * (c * q.val.rep.p12) = 0
      calc
        (c * q.val.rep.p01) * (c * q.val.rep.p23) -
            (c * q.val.rep.p02) * (c * q.val.rep.p13) +
            (c * q.val.rep.p03) * (c * q.val.rep.p12) =
          c ^ 2 * InfoGeometry.Canonical.FierzKleinFoundation.kleinForm q.val.rep := by
            simp [InfoGeometry.Canonical.FierzKleinFoundation.kleinForm]
            ring
        _ = 0 := by rw [hklein]; ring
  let p : HopfKleinSlice := ⟨P, hslice⟩
  have hV :
      InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6 P ≠ 0 := by
    intro hzero
    have h03 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p03 hzero
    have h12 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p12 hzero
    have h03' : P.p03 = 0 := by
      change P.p03 = 0 at h03
      exact h03
    have h12' : P.p12 = 0 := by
      change P.p12 = 0 at h12
      exact h12
    have hnorm := hslice.1
    rw [h03', h12'] at hnorm
    norm_num at hnorm
  have hscale :
      InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6 P =
        c • q.val.rep := by
    apply InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv.injective
    ext i
    fin_cases i <;>
      simp [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv,
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4Coordinates,
        InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6,
        P, c]
  have hpoint :
      Projectivization.mk ℝ
          (InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6 P)
          hV = q.val := by
    calc
      Projectivization.mk ℝ
          (InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6 P) hV =
        Projectivization.mk ℝ q.val.rep (Projectivization.rep_nonzero _) :=
          (Projectivization.mk_eq_mk_iff ℝ _ _ hV (Projectivization.rep_nonzero _)).2
            ⟨Units.mk0 c hc, by change c • q.val.rep = c • q.val.rep; rfl⟩
      _ = q.val := Projectivization.mk_rep _
  have hreadout : hopfSliceProjectiveKleinReadout p = q := by
    apply Subtype.ext
    change Projectivization.mk ℝ
      (InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6 P) hV = q.val
    exact hpoint
  exact ⟨p, hreadout⟩

/-- The projective Klein readout is injective on the normalized Hopf slice.
Projectivization forgets scale, but the affine equation `p03 - p12 = 2`
recovers that scale uniquely. -/
theorem hopfSliceProjectiveKleinReadout_injective :
    Function.Injective hopfSliceProjectiveKleinReadout := by
  intro P Q hPQ
  apply Subtype.ext
  let VP := InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6 P.val
  let VQ := InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6 Q.val
  have hVP : VP ≠ 0 := by
    intro hzero
    have h03 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p03 hzero
    have h12 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p12 hzero
    have hz03 : (0 : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4).p03 = 0 := by
      have hz := congrArg (fun f : Fin 6 → ℝ => f 2)
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv.map_zero
      simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply]
        using hz
    have hz12 : (0 : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4).p12 = 0 := by
      have hz := congrArg (fun f : Fin 6 → ℝ => f 3)
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv.map_zero
      simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply]
        using hz
    simp [VP, InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6,
      hz03, hz12] at h03 h12
    linarith [P.property.1]
  have hVQ : VQ ≠ 0 := by
    intro hzero
    have h03 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p03 hzero
    have h12 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p12 hzero
    have hz03 : (0 : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4).p03 = 0 := by
      have hz := congrArg (fun f : Fin 6 → ℝ => f 2)
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv.map_zero
      simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply]
        using hz
    have hz12 : (0 : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4).p12 = 0 := by
      have hz := congrArg (fun f : Fin 6 → ℝ => f 3)
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv.map_zero
      simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply]
        using hz
    simp [VQ, InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6,
      hz03, hz12] at h03 h12
    linarith [Q.property.1]
  have hproj : Projectivization.mk ℝ VP hVP = Projectivization.mk ℝ VQ hVQ := by
    exact congrArg Subtype.val hPQ
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff ℝ VP VQ hVP hVQ).mp hproj
  rw [Units.smul_def] at hc
  have hlin := congrArg
    InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv hc
  rw [map_smul] at hlin
  have h03 := congrFun hlin 2
  have h12 := congrFun hlin 3
  simp [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv,
    InfoGeometry.Canonical.FierzKleinFoundation.bivector4Coordinates,
    VP, VQ,
    InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6] at h03 h12
  have hcval : (c : ℝ) = 1 := by
    have hP := P.property.1
    have hQ := Q.property.1
    nlinarith
  have hVQVP : VQ = VP := by
    rw [hcval, one_smul] at hc
    exact hc
  have hV : VP = VQ := hVQVP.symm
  apply InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.ext
  · simpa [VP, VQ,
      InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6] using
        congrArg (fun X : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4 => X.p01) hV
  · simpa [VP, VQ,
      InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6] using
        congrArg (fun X : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4 => X.p02) hV
  · simpa [VP, VQ,
      InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6] using
        congrArg (fun X : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4 => X.p03) hV
  · simpa [VP, VQ,
      InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6] using
        congrArg (fun X : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4 => X.p12) hV
  · simpa [VP, VQ,
      InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6] using
        congrArg (fun X : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4 => X.p13) hV
  · simpa [VP, VQ,
      InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.bivector4OfPlucker6] using
        congrArg (fun X : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4 => X.p23) hV

/-- The projective Klein chart cut out by `p03 - p12 ≠ 0` is the exact image
of the normalized Hopf slice, with each projective point having one affine
normalization. -/
theorem hopfSliceProjectiveKleinReadout_chart_existsUnique
    (q : InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.ProjectivePluckerQuadricLocus)
    (hchart : q.val.rep.p03 - q.val.rep.p12 ≠ 0) :
    ∃! P : HopfKleinSlice, hopfSliceProjectiveKleinReadout P = q := by
  obtain ⟨P, hP⟩ := hopfSliceProjectiveKleinReadout_surjective_onto_chart q hchart
  refine ⟨P, hP, ?_⟩
  intro Q hQ
  exact hopfSliceProjectiveKleinReadout_injective (hQ.trans hP.symm)

/-- The projective Klein quadric has a genuine boundary point outside the
Hopf chart: the projective class of `p01 = 1` is Klein-null, but its `p03`
and `p12` coordinates vanish. Therefore the projective readout is not
surjective onto the full projective Klein locus. -/
theorem hopfSliceProjectiveKleinReadout_misses_projective_boundary :
    ∃ q : InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.ProjectivePluckerQuadricLocus,
      q.val.rep.p03 - q.val.rep.p12 = 0 ∧
        ∀ P : HopfKleinSlice, hopfSliceProjectiveKleinReadout P ≠ q := by
  let b : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4 :=
    ⟨1, 0, 0, 0, 0, 0⟩
  have hb : b ≠ 0 := by
    intro h
    have h01 := congrArg InfoGeometry.Canonical.FierzKleinFoundation.Bivector4.p01 h
    change 1 = 0 at h01
    norm_num at h01
  have hklein : InfoGeometry.Canonical.FierzKleinFoundation.kleinForm b = 0 := by
    simp [b, InfoGeometry.Canonical.FierzKleinFoundation.kleinForm]
  let q : InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.ProjectivePluckerQuadricLocus :=
    ⟨Projectivization.mk ℝ b hb,
      (InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.projectiveIsKleinFormZero_mk_iff
        b hb).2 hklein⟩
  have hrep : q.val.rep.p03 = 0 ∧ q.val.rep.p12 = 0 := by
    have hproj : Projectivization.mk ℝ q.val.rep (Projectivization.rep_nonzero _) =
        Projectivization.mk ℝ b hb := by
      rw [Projectivization.mk_rep]
    obtain ⟨u, hu⟩ :=
      (Projectivization.mk_eq_mk_iff ℝ q.val.rep b
        (Projectivization.rep_nonzero _) hb).mp hproj
    rw [Units.smul_def] at hu
    have hcoords := congrArg
      InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv hu
    rw [map_smul] at hcoords
    have h03 := congrFun hcoords 2
    have h12 := congrFun hcoords 3
    simp [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv,
      InfoGeometry.Canonical.FierzKleinFoundation.bivector4Coordinates, b] at h03 h12
    constructor <;> linarith
  refine ⟨q, ?_, ?_⟩
  · rw [hrep.1, hrep.2]
    norm_num
  · intro P hP
    have hchart := hopfSliceProjectiveKleinReadout_avoids_chart_boundary P
    change (hopfSliceProjectiveKleinReadout P).val.rep.p03 -
      (hopfSliceProjectiveKleinReadout P).val.rep.p12 ≠ 0 at hchart
    rw [hP, hrep.1, hrep.2] at hchart
    norm_num at hchart

/-! ## Comparison with the positive complementary `Gr(2,4)` Klein cell

The positive positroid cell is another repository-owned projective Klein
interpretation. Its support makes both coordinates used by the Hopf chart
functional vanish. The following map and separation theorem compare the
actual projective representatives; they do not identify the two cells.
-/

/-- Projective Klein readout of a normalized positive Plücker point, using
the canonical coordinate order `01, 02, 03, 12, 13, 23`. -/
noncomputable def positivePluckerProjectiveKleinReadout
    (P : InfoGeometry.Canonical.Gr24ComplementaryKleinPositroidCellForm.ComplementaryKleinCell) :
    InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.ProjectivePluckerQuadricLocus := by
  let x := P.1
  let B : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4 :=
    InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointBivector x
  have hB : B ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ :=
      (InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointRepresentative
        x).coordinates_nonzero
    have hcoord : ∀ j : Fin 6, x.coord j = 0 := by
      intro j
      have hlin := congrArg
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv h
      rw [map_zero] at hlin
      have hj := congrFun hlin j
      fin_cases j <;>
        simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply,
          InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointBivector, B] using hj
    have hcoord_i := hcoord i
    have hi' : x.coord i ≠ 0 := by
      simpa [InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointRepresentative,
        InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointBivector_coordinate]
        using hi
    exact hi' hcoord_i
  have hklein : InfoGeometry.Canonical.FierzKleinFoundation.kleinForm B = 0 := by
    exact (InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointRepresentative
      x).klein_eq_zero
  exact ⟨Projectivization.mk ℝ B hB,
    (InfoGeometry.Canonical.PluckerGrassmannKleinUnifiedSynthesis.projectiveIsKleinFormZero_mk_iff
      B hB).2 hklein⟩

/-- A point in the exact complementary positive positroid support lies on the
projective boundary `p03 - p12 = 0` of the Hopf chart. -/
theorem positivePluckerProjectiveKleinReadout_on_hopfChartBoundary
    (P : InfoGeometry.Canonical.Gr24ComplementaryKleinPositroidCellForm.ComplementaryKleinCell) :
    (positivePluckerProjectiveKleinReadout P).val.rep.p03 -
      (positivePluckerProjectiveKleinReadout P).val.rep.p12 = 0 := by
  let x := P.1
  let B : InfoGeometry.Canonical.FierzKleinFoundation.Bivector4 :=
    InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointBivector x
  have hB : B ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ :=
      (InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointRepresentative
        x).coordinates_nonzero
    have hcoord : ∀ j : Fin 6, x.coord j = 0 := by
      intro j
      have hlin := congrArg
        InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv h
      rw [map_zero] at hlin
      have hj := congrFun hlin j
      fin_cases j <;>
        simpa [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv_apply,
          InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointBivector, B] using hj
    have hcoord_i := hcoord i
    have hi' : x.coord i ≠ 0 := by
      simpa [InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointRepresentative,
        InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointBivector_coordinate]
        using hi
    exact hi' hcoord_i
  have hproj : Projectivization.mk ℝ
      (positivePluckerProjectiveKleinReadout P).val.rep
        (Projectivization.rep_nonzero _) = Projectivization.mk ℝ B hB := by
    change Projectivization.mk ℝ
      (Projectivization.mk ℝ B hB).rep (Projectivization.rep_nonzero _) =
        Projectivization.mk ℝ B hB
    exact Projectivization.mk_rep _
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff ℝ
      (positivePluckerProjectiveKleinReadout P).val.rep B
      (Projectivization.rep_nonzero _) hB).mp hproj
  rw [Units.smul_def] at hc
  have hlin := congrArg
    InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv hc
  rw [map_smul] at hlin
  have h03 := congrFun hlin 2
  have h12 := congrFun hlin 3
  have hzero03 : x.coord 2 = 0 :=
    InfoGeometry.Topology.Gr24PositroidCanonicalForm.supportStratum_coordinate_eq_zero
      P.2 (by simp)
  have hzero12 : x.coord 3 = 0 :=
    InfoGeometry.Topology.Gr24PositroidCanonicalForm.supportStratum_coordinate_eq_zero
      P.2 (by simp)
  simp [InfoGeometry.Canonical.FierzKleinFoundation.bivector4CoordinateLinearEquiv,
    InfoGeometry.Canonical.FierzKleinFoundation.bivector4Coordinates, B, x,
    InfoGeometry.Topology.Gr24ProjectivePositroidDecomposition.normalizedPointBivector,
    hzero03, hzero12] at h03 h12
  rw [← h03, ← h12]
  ring

/-- The projectivized Hopf image is disjoint from the projective image of the
positive complementary `Gr(2,4)` cell: the former avoids the chart boundary,
while the latter lies on it. -/
theorem hopfProjectiveReadout_disjoint_positiveComplementaryCell
    (P : HopfKleinSlice)
    (Q : InfoGeometry.Canonical.Gr24ComplementaryKleinPositroidCellForm.ComplementaryKleinCell) :
    hopfSliceProjectiveKleinReadout P ≠ positivePluckerProjectiveKleinReadout Q := by
  intro h
  have hhopf := hopfSliceProjectiveKleinReadout_avoids_chart_boundary P
  have hcell := positivePluckerProjectiveKleinReadout_on_hopfChartBoundary Q
  rw [h] at hhopf
  exact hhopf hcell

/-- Every point of the normalized affine Klein slice comes from exactly one
Hopf-base point. This is the inverse statement of `baseKleinSliceHomeomorph`. -/
theorem existsUnique_base_of_slice (P : Plucker6 ℝ) (hP : IsHopfSlice P) :
    ∃! b : Base, toPlucker b = P := by
  let s : HopfKleinSlice := ⟨P, hP⟩
  have hback : toPlucker (sliceToBase s) = P :=
    congrArg Subtype.val (baseKleinSliceHomeomorph.apply_symm_apply s)
  refine ⟨sliceToBase s, hback, ?_⟩
  intro b hb
  exact toPlucker_injective (hb.trans hback.symm)

/-- The total-space Pluecker readout has exactly the same fibers as the
existing split-quaternion Hopf map. -/
def totalToPlucker (v : Total) : Plucker6 ℝ := toPlucker (hopf v)

/-- The native split-quaternion Hopf readout, after the Klein-coordinate map,
lands in the null cone of the split-octonion Hermitian determinant restricted
to the displayed Klein coordinate section. This is a quadratic-form comparison;
it does not assert an octonionic gauge action on the quaternionic total space. -/
theorem hopfKleinSection_isHermitianNull (v : Total) :
    _root_.InfoGeometry.Canonical.SplitOctonionHopfNullCone.determinant
      (kleinToHermitian (totalToPlucker v)) = 0 := by
  rw [kleinToHermitian_determinant]
  exact (toPlucker_mem_slice (hopf v)).2

theorem totalToPlucker_eq_iff_hopf_eq (v w : Total) :
    totalToPlucker v = totalToPlucker w ↔ hopf v = hopf w := by
  constructor
  · intro h
    exact toPlucker_injective h
  · intro h
    exact congrArg toPlucker h

/-- The Pluecker readout's fibers are precisely the already-proved unique
unitary gauge orbits of the native Hopf bundle. -/
theorem totalToPlucker_eq_iff_unique_gauge (v w : Total) :
    totalToPlucker v = totalToPlucker w ↔
      ∃! u : Gauge, rightAction v u = w := by
  rw [totalToPlucker_eq_iff_hopf_eq, sameHopf_iff_existsUnique_gauge]

/-- The existing motivic coquaternion projector fibers, native unitary gauge
orbits, and Plücker Klein readout fibers agree exactly under the repository's
proved coquaternion-to-split-quaternion equivalence. -/
theorem motivicUniqueGauge_iff_kleinReadout_eq
    (v w : {v : InfoGeometry.Projective.SplitComposition.SphereVector2 ℝ //
      InfoGeometry.Projective.SplitComposition.normSq2 v = 1}) :
    (∃! u : Gauge,
        rightAction (InfoGeometry.Projective.SplitQuaternionNativeBridge.totalEquiv v) u =
          InfoGeometry.Projective.SplitQuaternionNativeBridge.totalEquiv w) ↔
      (totalToPlucker (InfoGeometry.Projective.SplitQuaternionNativeBridge.totalEquiv v) =
        totalToPlucker (InfoGeometry.Projective.SplitQuaternionNativeBridge.totalEquiv w)) := by
  rw [← InfoGeometry.Projective.SplitQuaternionNativeBridge.projector_eq_iff_existsUnique_gauge,
    InfoGeometry.Projective.SplitQuaternionNativeBridge.projector_eq_iff_hopf_eq,
    totalToPlucker_eq_iff_hopf_eq]

/-- Exchange the two components in the pre-existing motivic sphere carrier. -/
def motivicComponentSwap
    (v : InfoGeometry.Projective.SplitComposition.SphereVector2 ℝ) :
    InfoGeometry.Projective.SplitComposition.SphereVector2 ℝ :=
  ⟨v.v2, v.v1⟩

theorem motivicComponentSwap_preserves_norm
    (v : InfoGeometry.Projective.SplitComposition.SphereVector2 ℝ) :
    InfoGeometry.Projective.SplitComposition.normSq2 (motivicComponentSwap v) =
      InfoGeometry.Projective.SplitComposition.normSq2 v := by
  simp [motivicComponentSwap, InfoGeometry.Projective.SplitComposition.normSq2, add_comm]

/-- The native doubled-Hopf exchange is exactly the image of the motivic
component swap under the already-owned `totalEquiv`. -/
theorem totalEquiv_motivicComponentSwap
    (v : {v : InfoGeometry.Projective.SplitComposition.SphereVector2 ℝ //
      InfoGeometry.Projective.SplitComposition.normSq2 v = 1}) :
    InfoGeometry.Projective.SplitQuaternionNativeBridge.totalEquiv
      ⟨motivicComponentSwap v.val, by
        rw [motivicComponentSwap_preserves_norm, v.property]⟩ =
      totalSwap (InfoGeometry.Projective.SplitQuaternionNativeBridge.totalEquiv v) := by
  apply Subtype.ext
  apply Prod.ext <;> rfl

/-- The motivic component exchange descends through the native Hopf readout to
the explicit Klein-slice involution `pluckerTwist`. -/
theorem motivicComponentSwap_intertwines_kleinTwist
    (v : {v : InfoGeometry.Projective.SplitComposition.SphereVector2 ℝ //
      InfoGeometry.Projective.SplitComposition.normSq2 v = 1}) :
    toPlucker (hopf (InfoGeometry.Projective.SplitQuaternionNativeBridge.totalEquiv
      ⟨motivicComponentSwap v.val, by
        rw [motivicComponentSwap_preserves_norm, v.property]⟩)) =
      pluckerTwist (totalToPlucker
        (InfoGeometry.Projective.SplitQuaternionNativeBridge.totalEquiv v)) := by
  rw [totalEquiv_motivicComponentSwap, hopf_totalSwap, toPlucker_baseSwap,
    totalToPlucker]

/-- Swapping the two total-space columns is carried by the Plücker readout to
the explicit Klein-slice involution. -/
theorem totalToPlucker_intertwines_totalSwap (v : Total) :
    toPlucker (hopf (totalSwap v)) = pluckerTwist (totalToPlucker v) := by
  rw [hopf_totalSwap, toPlucker_baseSwap, totalToPlucker]

/-- The normalized affine slice is unbounded in its scalar Pluecker direction,
matching the existing noncompactness theorem for the split Hopf base. -/
theorem slice_scalar_unbounded : ∀ C : ℝ, ∃ P : Plucker6 ℝ,
    IsHopfSlice P ∧ C < P.p01 + P.p23 := by
  intro C
  obtain ⟨v, hv⟩ := hopf_base_scalar_unbounded (C / 2)
  refine ⟨toPlucker (hopf v), toPlucker_mem_slice (hopf v), ?_⟩
  have hsum : (toPlucker (hopf v)).p01 + (toPlucker (hopf v)).p23 =
      2 * (hopf v).val.1 := by
    dsimp [toPlucker]
    ring
  rw [hsum]
  nlinarith [hv]

end InfoGeometry.Experimental.SplitHopfKleinAffineSlice
