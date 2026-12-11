/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryMapperCover

set_option autoImplicit false

/-!
# Exact interval endpoints for the Python Mapper cover

The Python implementation sets `width = (hi - lo) / n` for a nonconstant
filter range and `step = width * (1 - overlap)`, then emits closed intervals
`[lo + j * step, lo + j * step + width]` for `j < n`. This file records those
formulas over `ℚ` and proves the final endpoint. In particular, for `n ≥ 2`
and positive overlap, the last interval ends strictly below `hi`; this is the
exact-rational consequence of the formula. This does not establish that the
Python `float64` runtime always omits the maximum: floating-point rounding can
close the rational gap for some inputs. NumPy float rounding remains outside
this model.
-/

namespace SelfReference.AgentMemoryPythonPort

/-- Width used by the Python Mapper formula, over exact rationals. -/
def mapperIntervalWidth (n : Nat) (lo hi : ℚ) : ℚ :=
  if lo < hi then (hi - lo) / (n : ℚ) else 1

/-- Stride between adjacent cover intervals. -/
def mapperIntervalStride (n : Nat) (lo hi overlap : ℚ) : ℚ :=
  mapperIntervalWidth n lo hi * (1 - overlap)

/-- Left endpoint of cover interval `j`. -/
def mapperIntervalLeft (n : Nat) (lo hi overlap : ℚ) (j : Fin n) : ℚ :=
  lo + (j.val : ℚ) * mapperIntervalStride n lo hi overlap

/-- Right endpoint of cover interval `j`. -/
def mapperIntervalRight (n : Nat) (lo hi overlap : ℚ) (j : Fin n) : ℚ :=
  mapperIntervalLeft n lo hi overlap j + mapperIntervalWidth n lo hi

/-- The final index in a positive-size finite cover. -/
def mapperFinalCoverIndex (n : Nat) (hn : 0 < n) : Fin n :=
  ⟨n - 1, by omega⟩

@[simp] theorem mapperFinalCoverIndex_val_succ (n : Nat) (hn : 0 < n) :
    (mapperFinalCoverIndex n hn).val + 1 = n := by
  simp [mapperFinalCoverIndex]
  omega

/-- For a nonconstant range, `n` times the Python interval width recovers the
whole filter range. -/
theorem mapperIntervalWidth_mul_count {n : Nat} (hn : 0 < n)
    {lo hi : ℚ} (hrange : lo < hi) :
    (n : ℚ) * mapperIntervalWidth n lo hi = hi - lo := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  simp [mapperIntervalWidth, hrange]
  field_simp

/-- The interval width is positive for a nonconstant filter range. -/
theorem mapperIntervalWidth_pos {n : Nat} (hn : 0 < n)
    {lo hi : ℚ} (hrange : lo < hi) :
    0 < mapperIntervalWidth n lo hi := by
  unfold mapperIntervalWidth
  split
  · have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
    exact div_pos (sub_pos.mpr hrange) hnq
  · rename_i h
    exact (h hrange).elim

/-- Exact endpoint formula for an interval whose index is the last index. -/
theorem mapperIntervalRight_final_eq {n : Nat} (hn : 0 < n)
    {lo hi overlap : ℚ} (hrange : lo < hi) (j : Fin n)
    (hj : j.val + 1 = n) :
    mapperIntervalRight n lo hi overlap j =
      hi - (j.val : ℚ) * mapperIntervalWidth n lo hi * overlap := by
  have hwidth := mapperIntervalWidth_mul_count hn hrange
  have hjq : (j.val : ℚ) + 1 = (n : ℚ) := by exact_mod_cast hj
  change lo + (j.val : ℚ) *
      (mapperIntervalWidth n lo hi * (1 - overlap)) +
      mapperIntervalWidth n lo hi = _
  calc
    _ = lo + ((j.val : ℚ) + 1) * mapperIntervalWidth n lo hi -
        (j.val : ℚ) * mapperIntervalWidth n lo hi * overlap := by ring
    _ = lo + (n : ℚ) * mapperIntervalWidth n lo hi -
        (j.val : ℚ) * mapperIntervalWidth n lo hi * overlap := by rw [hjq]
    _ = hi - (j.val : ℚ) * mapperIntervalWidth n lo hi * overlap := by
      rw [hwidth]
      ring

/-- The current equal-width/overlap formula leaves a strict terminal gap when
there is more than one interval and overlap is positive. -/
theorem mapperIntervalRight_final_lt_hi {n : Nat} (hn : 2 ≤ n)
    {lo hi overlap : ℚ} (hrange : lo < hi)
    (hoverlap_pos : 0 < overlap) :
    mapperIntervalRight n lo hi overlap (mapperFinalCoverIndex n (by omega)) < hi := by
  have hnpos : 0 < n := by omega
  let j := mapperFinalCoverIndex n hnpos
  have hj : j.val + 1 = n := mapperFinalCoverIndex_val_succ n hnpos
  rw [mapperIntervalRight_final_eq hnpos hrange j hj]
  have hjpos : (0 : ℚ) < (j.val : ℚ) := by
    dsimp [j, mapperFinalCoverIndex]
    have hnat : 0 < n - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le Nat.one_lt_two hn)
    exact_mod_cast hnat
  have hwidth_pos := mapperIntervalWidth_pos (n := n) hnpos hrange
  have hgap : 0 < (j.val : ℚ) * mapperIntervalWidth n lo hi * overlap :=
    mul_pos (mul_pos hjpos hwidth_pos) hoverlap_pos
  linarith

/-- Closed interval membership used by the Python `values >= left` and
`values <= right` filters. -/
def mapperIntervalContains (n : Nat) (lo hi overlap value : ℚ)
    (j : Fin n) : Prop :=
  mapperIntervalLeft n lo hi overlap j ≤ value ∧
    value ≤ mapperIntervalRight n lo hi overlap j

/-- The indexed family of closed intervals used as the Mapper cover. -/
def mapperGeneratedIntervalCover (n : Nat) (lo hi overlap : ℚ) :
    Fin n → Set ℚ :=
  fun j => Set.Icc (mapperIntervalLeft n lo hi overlap j)
    (mapperIntervalRight n lo hi overlap j)

/-- Cover membership is exactly the pair of endpoint inequalities used by
the Python `np.flatnonzero((values >= left) & (values <= right))` step. -/
theorem mapperGeneratedIntervalCover_mem_iff {n : Nat}
    (lo hi overlap value : ℚ) (j : Fin n) :
    value ∈ mapperGeneratedIntervalCover n lo hi overlap j ↔
      mapperIntervalContains n lo hi overlap value j := by
  simp [mapperGeneratedIntervalCover, mapperIntervalContains, Set.mem_Icc]

/-- A sample in the generated cover preimage has exactly the Python interval
membership condition. -/
theorem mapperGeneratedIntervalSample_mem_iff {m n : Nat}
    (lo hi overlap : ℚ) (encode : Fin m → ℚ) (j : Fin n)
    (sample : Fin m) :
    encode sample ∈ mapperGeneratedIntervalCover n lo hi overlap j ↔
      mapperIntervalContains n lo hi overlap (encode sample) j :=
  mapperGeneratedIntervalCover_mem_iff lo hi overlap (encode sample) j

/-- In the exact-rational interval model, the maximum value belongs to no
interval in the nonconstant, positive-overlap case with at least two
intervals. This theorem does not assert the same result for IEEE-754 runtime
arithmetic. -/
theorem mapperMaximum_uncovered_exactRational {n : Nat}
    (hn : 2 ≤ n) {lo hi overlap : ℚ} (hrange : lo < hi)
    (hoverlap_pos : 0 < overlap) (hoverlap_lt : overlap < 1) :
    ∀ j : Fin n, ¬ mapperIntervalContains n lo hi overlap hi j := by
  have hnpos : 0 < n := by omega
  intro j hj
  have hstride_nonneg : 0 ≤ mapperIntervalStride n lo hi overlap := by
    unfold mapperIntervalStride
    apply mul_nonneg
    · have hwidth_pos := mapperIntervalWidth_pos (n := n) hnpos hrange
      exact le_of_lt hwidth_pos
    · exact sub_nonneg.mpr (le_of_lt hoverlap_lt)
  have hjle : (j.val : ℚ) ≤
      ((mapperFinalCoverIndex n hnpos).val : ℚ) := by
    have hnat : j.val ≤ (mapperFinalCoverIndex n hnpos).val := by
      simp [mapperFinalCoverIndex]
      omega
    exact_mod_cast hnat
  have hlast : mapperIntervalRight n lo hi overlap j ≤
      mapperIntervalRight n lo hi overlap (mapperFinalCoverIndex n hnpos) := by
    change lo + (j.val : ℚ) * mapperIntervalStride n lo hi overlap +
        mapperIntervalWidth n lo hi ≤
      lo + ((mapperFinalCoverIndex n hnpos).val : ℚ) *
        mapperIntervalStride n lo hi overlap + mapperIntervalWidth n lo hi
    gcongr
  have hstrict := mapperIntervalRight_final_lt_hi hn hrange hoverlap_pos
  have hjupper := hj.2
  linarith [hstrict, hlast]

/-- Any input point whose exact filter value is `hi` is absent from every
generated cover preimage under the stated rational hypotheses. -/
theorem mapperPoint_at_hi_absent_from_cover {m n : Nat}
    (hn : 2 ≤ n) {lo hi overlap : ℚ} (hrange : lo < hi)
    (hoverlap_pos : 0 < overlap) (hoverlap_lt : overlap < 1)
    (encode : Fin m → ℚ) (point : Fin m) (hpoint : encode point = hi) :
    ∀ j : Fin n,
      ¬ ∃ sample : {i : Fin m // encode i ∈ mapperGeneratedIntervalCover n lo hi overlap j},
        sample.1 = point := by
  intro j ⟨sample, hsample⟩
  have hmem := sample.2
  rw [hsample, hpoint] at hmem
  have hmem' : encode point ∈
      mapperGeneratedIntervalCover n lo hi overlap j := by
    simpa [hpoint] using hmem
  have hinterval :=
    (mapperGeneratedIntervalSample_mem_iff lo hi overlap encode j point).mp hmem'
  exact (mapperMaximum_uncovered_exactRational hn hrange hoverlap_pos
    hoverlap_lt j) (by simpa [hpoint] using hinterval)

end SelfReference.AgentMemoryPythonPort
