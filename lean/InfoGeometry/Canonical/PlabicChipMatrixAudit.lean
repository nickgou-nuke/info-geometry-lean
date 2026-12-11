/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import InfoGeometry.Canonical.PlabicPluckerSlaterBridge

set_option autoImplicit false

/-!
# Scope-safe algebra for scalar chip matrices

This file records two exact, finite-dimensional facts relevant to a possible
Plabic-to-spin comparison. The first is an obstruction: the usual ordered
`2 × 2` minor of an intersecting-path matrix is a commutator over a
noncommutative ring. The second is the real `2 × 2` product of opposite
unipotent shears. Neither result identifies a Plabic transfer matrix with a
nuclear Hamiltonian or proves a spin-network correspondence.
-/

namespace InfoGeometry.Canonical.PlabicChipMatrixAudit

open Matrix

/-- The ordered polynomial expression used as a `2 × 2` minor. It is defined
without calling `Matrix.det`, which requires commutative coefficients. -/
def orderedMinor2 {R : Type*} [Ring R] (M : Matrix (Fin 2) (Fin 2) R) : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Two families of intersecting paths with shared middle vertices give the
path-weight matrix `[[d,b],[d,b]]` when the outer edge weights are one. Its
ordered minor is exactly the coefficient commutator. -/
theorem intersecting_path_orderedMinor_eq_commutator
    {R : Type*} [Ring R] (b d : R) :
    orderedMinor2 (!![d, b; d, b] : Matrix (Fin 2) (Fin 2) R) = d * b - b * d := by
  simp [orderedMinor2]

/-- The `22` quasideterminant expression for the rank-one crossing matrix
`[[a*d, a*b], [c*d, c*b]]`. -/
def crossingQuasideterminant22 {K : Type*} [DivisionRing K]
    (a b c d : K) : K :=
  c * b - (c * d) * (a * d)⁻¹ * (a * b)

/-- The rank-one crossing quasideterminant vanishes when the outer factors
`a` and `d` are invertible. This is an ordered noncommutative calculation;
it does not assert an LGV theorem for arbitrary noncommutative networks. -/
theorem crossing_quasideterminant22_eq_zero
    {K : Type*} [DivisionRing K] (a b c d : K)
    (ha : a ≠ 0) (hd : d ≠ 0) :
    crossingQuasideterminant22 a b c d = 0 := by
  unfold crossingQuasideterminant22
  rw [_root_.mul_inv_rev]
  have hprod : (c * d) * (d⁻¹ * a⁻¹) * (a * b) = c * b := by
    calc
      (c * d) * (d⁻¹ * a⁻¹) * (a * b) =
          c * ((d * d⁻¹) * (a⁻¹ * a)) * b := by noncomm_ring
      _ = c * b := by
        rw [mul_inv_cancel₀ hd, inv_mul_cancel₀ ha]
        noncomm_ring
  rw [hprod]
  exact sub_self _

/-- Upper unipotent shear `I + t E₀₁`. -/
def upperShear (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, t; 0, 1]

/-- Lower unipotent shear `I + s E₁₀`. -/
def lowerShear (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; s, 1]

/-- Ordered product of the upper and lower shears. -/
def oppositeShearProduct (t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  upperShear t * lowerShear s

@[simp] theorem oppositeShearProduct_entries (t s : ℝ) :
    oppositeShearProduct t s = !![1 + t * s, t; s, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oppositeShearProduct, upperShear, lowerShear, Matrix.mul_apply,
      Fin.sum_univ_succ]

/-- The real trace of the ordered shear product. -/
def trace2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := M 0 0 + M 1 1

/-- The real determinant polynomial of a `2 × 2` matrix. -/
def det2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

theorem oppositeShearProduct_trace (t s : ℝ) :
    trace2 (oppositeShearProduct t s) = 2 + t * s := by
  rw [oppositeShearProduct_entries]
  simp [trace2]
  ring

theorem oppositeShearProduct_det (t s : ℝ) :
    det2 (oppositeShearProduct t s) = 1 := by
  rw [oppositeShearProduct_entries]
  simp [det2]

/-- The opposite-shear product is symmetric exactly when its two real
parameters agree. Symmetry is not automatic from positivity. -/
theorem oppositeShearProduct_symmetric_iff (t s : ℝ) :
    oppositeShearProduct t s = (oppositeShearProduct t s)ᵀ ↔ t = s := by
  rw [oppositeShearProduct_entries]
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simpa using h01
  · intro h
    subst s
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Matrix.transpose_apply]
      · simp [Matrix.transpose_apply]
    · fin_cases j
      · simp [Matrix.transpose_apply]
      · simp [Matrix.transpose_apply]

def ChipSlope : Type := Bool

def ChipSlope.up : ChipSlope := true
def ChipSlope.down : ChipSlope := false

instance : DecidableEq ChipSlope := inferInstanceAs (DecidableEq Bool)
instance : Repr ChipSlope := inferInstanceAs (Repr Bool)

/-- Finite scalar edge data corresponding to an adjacent Cobord/Plabic chip.
The inspected package encodes either slope as a directed edge from strand `i`
to strand `i+1`; the slope affects the drawing, not the index order of this
edge. -/
def AdjacentChip (n : ℕ) : Type :=
  { p : ChipSlope × Fin n × Fin n × ℝ // p.2.1.val + 1 = p.2.2.1.val }

def AdjacentChip.slope {n : ℕ} (c : AdjacentChip n) : ChipSlope := c.1.1
def AdjacentChip.source {n : ℕ} (c : AdjacentChip n) : Fin n := c.1.2.1
def AdjacentChip.target {n : ℕ} (c : AdjacentChip n) : Fin n := c.1.2.2.1
theorem AdjacentChip.adjacent {n : ℕ} (c : AdjacentChip n) :
    c.source.val + 1 = c.target.val := c.2
def AdjacentChip.weight {n : ℕ} (c : AdjacentChip n) : ℝ := c.1.2.2.2

/-- The scalar transfer factor `I + w E(source,target)` for one adjacent
UP/DOWN chip. -/
def adjacentChipFactor {n : ℕ} (c : AdjacentChip n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else if i = c.source ∧ j = c.target then c.weight else 0

/-- Edge data for the package's FLAT chip, which adds a weighted parallel
edge on one strand in addition to the vertical identity edge. -/
def FlatChip (n : ℕ) : Type := Fin n × ℝ

def FlatChip.strand {n : ℕ} (c : FlatChip n) : Fin n := c.1
def FlatChip.weight {n : ℕ} (c : FlatChip n) : ℝ := c.2

/-- A FLAT chip has diagonal transfer entry `1 + weight` on its strand and
identity entries on the other strands. -/
def flatChipFactor {n : ℕ} (c : FlatChip n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i = c.strand then 1 + c.weight else 1)

/-- The three package chip types, with UP/DOWN represented by forward adjacent
edges and FLAT by its weighted parallel edge. -/
def ScalarChip (n : ℕ) : Type := AdjacentChip n ⊕ FlatChip n

def ScalarChip.adjacent {n : ℕ} (c : AdjacentChip n) : ScalarChip n := Sum.inl c
def ScalarChip.flat {n : ℕ} (c : FlatChip n) : ScalarChip n := Sum.inr c

/-- Transfer factor for any of the three scalar package chip types. -/
def scalarChipFactor {n : ℕ} : ScalarChip n → Matrix (Fin n) (Fin n) ℝ
  | .inl c => adjacentChipFactor c
  | .inr c => flatChipFactor c

private theorem adjacentChip_source_lt_target {n : ℕ} (c : AdjacentChip n) :
    c.source < c.target := by
  change c.source.val < c.target.val
  have hadj := c.adjacent
  omega

/-- Each directed adjacent chip factor is upper triangular in strand order. -/
theorem adjacentChipFactor_upperTriangular {n : ℕ} (c : AdjacentChip n) :
    (adjacentChipFactor c).IsUpperTriangular := by
  intro i j hji
  have hdiag : i ≠ j := by
    intro hij
    subst j
    exact (lt_irrefl i) hji
  have hedge : ¬ (i = c.source ∧ j = c.target) := by
    rintro ⟨rfl, rfl⟩
    change c.target.val < c.source.val at hji
    have hsource := adjacentChip_source_lt_target c
    change c.source.val < c.target.val at hsource
    omega
  simp [adjacentChipFactor, hdiag, hedge]

private theorem upperTriangular_one (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ).IsUpperTriangular := by
  intro i j hji
  have hne : i ≠ j := by
    intro h
    subst j
    exact (lt_irrefl i) hji
  simp [hne]

private theorem upperTriangular_mul {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A * B).IsUpperTriangular := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hki : k < i
  · simp [hA hki]
  · have hik : i ≤ k := le_of_not_gt hki
    have hjk : j < k := lt_of_lt_of_le hji hik
    simp [hB hjk]

/-- Transfer matrix for an ordered finite word of adjacent chips. -/
def adjacentChipWordTransfer {n : ℕ} (word : List (AdjacentChip n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (word.map adjacentChipFactor).prod

private theorem list_prod_upperTriangular {n : ℕ}
    (xs : List (Matrix (Fin n) (Fin n) ℝ))
    (hxs : ∀ A ∈ xs, A.IsUpperTriangular) : xs.prod.IsUpperTriangular := by
  induction xs with
  | nil =>
      simpa using upperTriangular_one n
  | cons A xs ih =>
      simp only [List.prod_cons]
      apply upperTriangular_mul
      · exact hxs A (by simp)
      · apply ih
        intro B hB
        exact hxs B (by simp [hB])

/-- Ordered products of these package-convention chip factors remain upper
triangular. This is a proved restriction on the modeled chip words, not a
claim about every Plabic network representation. -/
theorem adjacentChipWordTransfer_upperTriangular {n : ℕ}
    (word : List (AdjacentChip n)) :
    (adjacentChipWordTransfer word).IsUpperTriangular := by
  unfold adjacentChipWordTransfer
  apply list_prod_upperTriangular
  intro A hA
  rcases List.mem_map.mp hA with ⟨c, hc, hEq⟩
  subst A
  exact adjacentChipFactor_upperTriangular c

/-- For two strands, every such forward-index chip word has zero lower-left
entry, so it cannot equal the opposite-shear product when `s ≠ 0`. -/
theorem adjacentChipWordTransfer_ne_oppositeShearProduct
    (word : List (AdjacentChip 2)) (t s : ℝ) (hs : s ≠ 0) :
    adjacentChipWordTransfer word ≠ oppositeShearProduct t s := by
  intro hEq
  have hzero : adjacentChipWordTransfer word 1 0 = 0 := by
    exact adjacentChipWordTransfer_upperTriangular word
      (i := 1) (j := 0) (by decide)
  have hentry := congrFun (congrFun hEq 1) 0
  rw [hzero, oppositeShearProduct_entries] at hentry
  exact hs hentry.symm

/-- Layered-network path-weight recursion for a chip word. At each layer a
path either stays on its strand via the identity edge or traverses the chip
edge; intermediate strands are summed over with their path weights. -/
def adjacentChipPathSum {n : ℕ} : List (AdjacentChip n) → Fin n → Fin n → ℝ
  | [], i, j => if i = j then 1 else 0
  | c :: cs, i, j =>
      ∑ k : Fin n, adjacentChipFactor c i k * adjacentChipPathSum cs k j

/-- The dynamic path sum of the layered adjacent-chip network agrees entrywise
with the ordered product of its transfer factors. This proves a path-sum
interpretation for this explicit layered model, not an LGV theorem for general
graphs. -/
theorem adjacentChipWordTransfer_entry_eq_pathSum {n : ℕ}
    (word : List (AdjacentChip n)) (i j : Fin n) :
    adjacentChipWordTransfer word i j = adjacentChipPathSum word i j := by
  induction word generalizing i j with
  | nil =>
      simp [adjacentChipWordTransfer, adjacentChipPathSum, Matrix.one_apply]
  | cons c cs ih =>
      change (adjacentChipFactor c * adjacentChipWordTransfer cs) i j =
        ∑ k : Fin n, adjacentChipFactor c i k * adjacentChipPathSum cs k j
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k hk
      rw [ih]

/-- Every scalar adjacent-chip factor has determinant one: it is upper
triangular with all diagonal entries equal to one. -/
theorem adjacentChipFactor_det {n : ℕ} (c : AdjacentChip n) :
    (adjacentChipFactor c).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (adjacentChipFactor_upperTriangular c)]
  simp [adjacentChipFactor]

/-- The ordered transfer matrix of any finite adjacent-chip word has
 determinant one. This is a linear-algebraic invariant of the modeled
 transfer factors, not a physical unitarity statement. -/
theorem adjacentChipWordTransfer_det {n : ℕ}
    (word : List (AdjacentChip n)) : (adjacentChipWordTransfer word).det = 1 := by
  induction word with
  | nil => simp [adjacentChipWordTransfer]
  | cons c cs ih =>
      change (adjacentChipFactor c * (List.map adjacentChipFactor cs).prod).det = 1
      rw [Matrix.det_mul, adjacentChipFactor_det]
      have ih' : (List.map adjacentChipFactor cs).prod.det = 1 := ih
      rw [ih']
      simp

/-- For the two-strand chip model, the induced action on the fully occupied
2-mode Slater state is exactly trivial. The reason is the determinant-one
transfer theorem above and the exact Plücker-to-exterior expansion from the
existing Slater owner. This is not a claim about a many-mode Slater sector. -/
theorem adjacentChipWordTransfer_preserves_twoModeSlater
    (word : List (AdjacentChip 2)) :
    InfoGeometry.Canonical.PlabicPluckerSlaterBridge.slaterState2
        (adjacentChipWordTransfer word) =
      InfoGeometry.Canonical.PlabicPluckerSlaterBridge.orbitalVec (R := ℝ) 0 *
        InfoGeometry.Canonical.PlabicPluckerSlaterBridge.orbitalVec (R := ℝ) 1 := by
  rw [InfoGeometry.Canonical.PlabicPluckerSlaterBridge.slaterState2_eq_sum_minor2]
  have hpairs : InfoGeometry.Canonical.PlabicPluckerSlaterBridge.upperPairs 2 =
      {(0, 1)} := by decide
  rw [hpairs, Finset.sum_singleton]
  have hminor :
      InfoGeometry.Amplituhedron.minor2
          (adjacentChipWordTransfer word) 0 1 = 1 := by
    have hdet := adjacentChipWordTransfer_det word
    simpa [InfoGeometry.Amplituhedron.minor2,
      Matrix.det_fin_two, mul_comm, mul_left_comm, mul_assoc] using hdet
  rw [hminor]
  simp

/-- The first adjacent UP chip on three strands (zero-based Lean indexing). -/
def upChip01 (w : ℝ) : AdjacentChip 3 :=
  ⟨⟨.up, 0, 1, w⟩, rfl⟩

/-- The second adjacent UP chip on three strands (zero-based Lean indexing). -/
def upChip12 (w : ℝ) : AdjacentChip 3 :=
  ⟨⟨.up, 1, 2, w⟩, rfl⟩

/-- Exact two-chip layered-network fixture: the path from strand 0 to strand 2
uses both chip edges and has weight `a*b`. This pins the ordered product
convention for the explicit scalar model. -/
theorem twoUpChipWordTransfer_entries (a b : ℝ) :
    adjacentChipWordTransfer [upChip01 a, upChip12 b] =
      !![1, a, a * b; 0, 1, b; 0, 0, 1] := by
  ext i j
  rw [adjacentChipWordTransfer_entry_eq_pathSum]
  fin_cases i <;> fin_cases j <;>
    simp [adjacentChipPathSum, upChip01, upChip12, adjacentChipFactor,
      AdjacentChip.source, AdjacentChip.target, AdjacentChip.weight, Fin.sum_univ_three]

/-- The trace lies strictly between `-2` and `2` precisely in the interval
`-4 < t*s < 0`. This is a trace-range statement only, not a proof of
unitarity or of a Spin(3) realization. -/
theorem oppositeShearProduct_trace_between_neg_two_two_iff (t s : ℝ) :
    -2 < trace2 (oppositeShearProduct t s) ∧
      trace2 (oppositeShearProduct t s) < 2 ↔ -4 < t * s ∧ t * s < 0 := by
  rw [oppositeShearProduct_trace]
  constructor
  · intro h
    constructor
    · linarith
    · linarith
  · intro h
    constructor
    · linarith
    · linarith

private def plabicMatA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def plabicMatB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem plabicMat_noncomm : plabicMatA * plabicMatB ≠ plabicMatB * plabicMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [plabicMatA, plabicMatB, Matrix.mul_apply] at h01

end InfoGeometry.Canonical.PlabicChipMatrixAudit

#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.intersecting_path_orderedMinor_eq_commutator
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.crossing_quasideterminant22_eq_zero
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.oppositeShearProduct_symmetric_iff
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.oppositeShearProduct_det
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.oppositeShearProduct_trace_between_neg_two_two_iff
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.adjacentChipWordTransfer_upperTriangular
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.adjacentChipWordTransfer_ne_oppositeShearProduct
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.adjacentChipWordTransfer_det
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.adjacentChipWordTransfer_entry_eq_pathSum
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.adjacentChipWordTransfer_preserves_twoModeSlater
#print axioms InfoGeometry.Canonical.PlabicChipMatrixAudit.twoUpChipWordTransfer_entries
