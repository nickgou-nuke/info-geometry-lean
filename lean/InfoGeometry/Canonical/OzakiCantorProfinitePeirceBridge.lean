/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic
import InfoGeometry.Algebra.CuntzN
import InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Canonical.OzakiISliceExactness
import InfoGeometry.Canonical.OzakiCRTDFTHeisenbergGaussBridge
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Canonical.UHFInductiveColimitBoundaryTopology
import InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerMartingale

set_option autoImplicit false

/-!
# Ozaki-I / Ozaki-II Cantor-Tree, Profinite CRT Peirce Idempotents, & Dual Filtered Diagrams

This module formalizes Construction 2 of the dual filtered-diagram architecture, bridging:

1. **Symbolic Cantor Space `Σ_B` & Ozaki-I Cuntz `O_B` Cylinder Projections:**
   * `CantorWord B n`, `CantorSpace B`, and `prefixCyl B n w`: clopenness, compactness,
     equal-depth disjointness, full depth-`n` partition, and `B`-ary branching refinement
     `prefixCyl B n w = ⋃ d : Fin B, prefixCyl B (n + 1) (appendDigit w d)`.
   * For any `O : CuntzNAlgebra (N := B) Op`, `cuntzWord O w` and `wordProj O w` define
     orthogonal range projections organizing each depth `M` into a
     `RecursivePeirceTower.PeircePartition Op (Fin M → Fin B)` that refines across `M → M + 1`
     and satisfies the Peirce martingale laws.
   * Connects depth-`S` radix-`2^b` cylinder evaluation to `OzakiISliceExactness`
     (`ozaki1_slice_dot_product_exact`, `ozaki1_bitwidth_exact_accumulation`,
     `ozaki1_triangular_pair_count`, `ozaki1_triangular_truncation_error`).

2. **Profinite Cantor Ring `ZHat` (`varprojlim_M ZMod M`):**
   * `ZHat` with `CommRing`, subspace `TopologicalSpace`, `CompactSpace`, `T2Space`,
     `TotallyDisconnectedSpace`, continuous surjective `ZHat.proj M : ZHat →+* ZMod M`
     with clopen fibers, injective canonical embedding `ZHat.ofInt : ℤ →+* ZHat`,
     and continuous injective local projection `ZHat.toLocalProduct` into `∏_p varprojlim_r ZMod (p^r)`.

3. **CRT Peirce Idempotents, Matrix Splitting, GB10 Moduli, & `ZHat` Clopen Partitions:**
   * `crtPeirceIdemp m j : ZMod P` for pairwise coprime positive moduli `m : Fin L → ℕ`,
     proving `crtPeirceIdemp_cast_self`, `crtPeirceIdemp_cast_ne`, `crtPeirceIdemp_idem`,
     `crtPeirceIdemp_orth`, `crtPeirceIdemp_sum_one`, `crtPeircePartition`, `crtRingEquiv`,
     `crtMatrixProdEquiv`, explicit OpenGauss T16 non-commutativity witnesses, instantiation
     on `gb10Moduli15` / `gb10Moduli16`, and clopen preimage partitioning on `ZHat`.

4. **`varinjlim ↔ varprojlim` Duality via Base-`B` AF/UHF Cylinder Algebras:**
   * Generalized base-`B` diagonal stages `DiagAlgB B n`, direct limit `DiagDirectLimitB B`
     (via `DirectLimitSuperClosureLemmas`), inverse limit `limit (prefixDiagramB B)`
     (generalizing `UHFInductiveColimitBoundaryInverseLimit`), base-`2` correspondence,
     and the ring isomorphism `DiagDirectLimitB B ≃+* LocallyConstant (↑(limit (prefixDiagramB B))) ℂ`.
-/

noncomputable section

namespace InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge

open scoped BigOperators
open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Algebra.Cuntz
open InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Canonical.OzakiISliceExactness
open InfoGeometry.Canonical.OzakiCRTDFTHeisenbergGaussBridge
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.UHFInductiveColimitBoundaryInverseLimit
open InfoGeometry.OperatorAlgebra.RecursivePeirceTower

/-! ## 1. Symbolic Cantor Space `Σ_B` & Ozaki-I Cuntz `O_B` Cylinder Projections -/

section SymbolicCantor

/-- Finite `B`-ary words of length `n`. -/
abbrev CantorWord (B n : ℕ) : Type := Fin n → Fin B

/-- Symbolic Cantor space `Σ_B = ℕ → Fin B` equipped with the product topology. -/
abbrev CantorSpace (B : ℕ) : Type := ℕ → Fin B

/-- Prefix projection of an infinite `B`-ary sequence onto its first `n` digits. -/
def cantorPrefix (B n : ℕ) (x : CantorSpace B) : CantorWord B n :=
  fun i => x i.1

theorem continuous_cantorPrefix (B n : ℕ) : Continuous (cantorPrefix B n) := by
  apply continuous_pi
  intro i
  exact continuous_apply i.1

/-- Truncate a word of length `n + 1` to its length-`n` prefix. -/
def initWord {B n : ℕ} (w : CantorWord B (n + 1)) : CantorWord B n :=
  fun i => w i.castSucc

/-- Append one `B`-ary digit `d : Fin B` to a length-`n` word. -/
def appendDigit {B n : ℕ} (w : CantorWord B n) (d : Fin B) : CantorWord B (n + 1) :=
  Fin.snoc w d

@[simp]
theorem initWord_appendDigit {B n : ℕ} (w : CantorWord B n) (d : Fin B) :
    initWord (appendDigit w d) = w := by
  ext i
  simp [initWord, appendDigit, Fin.snoc_castSucc]

@[simp]
theorem appendDigit_last {B n : ℕ} (w : CantorWord B n) (d : Fin B) :
    appendDigit w d (Fin.last n) = d := by
  simp [appendDigit]

theorem appendDigit_init_last {B n : ℕ} (w : CantorWord B (n + 1)) :
    appendDigit (initWord w) (w (Fin.last n)) = w := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [appendDigit]
  · intro j
    simp [appendDigit, initWord, Fin.snoc_castSucc]

theorem appendDigit_injective {B n : ℕ} (w : CantorWord B n) :
    Function.Injective (appendDigit w) := by
  intro d₁ d₂ h
  have hlast := congrFun h (Fin.last n)
  simpa using hlast

/-- Prefix cylinder set determined by `w : CantorWord B n` in `CantorSpace B`. -/
def prefixCyl (B n : ℕ) (w : CantorWord B n) : Set (CantorSpace B) :=
  cantorPrefix B n ⁻¹' ({w} : Set (CantorWord B n))

theorem mem_prefixCyl_iff {B n : ℕ} {w : CantorWord B n} {x : CantorSpace B} :
    x ∈ prefixCyl B n w ↔ cantorPrefix B n x = w :=
  Iff.rfl

theorem prefixCyl_isClopen (B n : ℕ) (w : CantorWord B n) :
    IsClopen (prefixCyl B n w) :=
  (isClopen_discrete ({w} : Set (CantorWord B n))).preimage (continuous_cantorPrefix B n)

theorem prefixCyl_isCompact (B n : ℕ) [NeZero B] (w : CantorWord B n) :
    IsCompact (prefixCyl B n w) :=
  (prefixCyl_isClopen B n w).isClosed.isCompact

theorem prefixCyl_disjoint (B n : ℕ) {w v : CantorWord B n} (hwv : w ≠ v) :
    Disjoint (prefixCyl B n w) (prefixCyl B n v) := by
  rw [Set.disjoint_left]
  intro x hx hv
  rw [mem_prefixCyl_iff] at hx hv
  exact hwv (hx.symm.trans hv)

theorem prefixCyl_iUnion_eq_univ (B n : ℕ) :
    (⋃ w : CantorWord B n, prefixCyl B n w) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_prefixCyl_iff, Set.mem_univ, iff_true]
  exact ⟨cantorPrefix B n x, rfl⟩

theorem cantorPrefix_succ_eq_appendDigit (B n : ℕ) (x : CantorSpace B) :
    cantorPrefix B (n + 1) x = appendDigit (cantorPrefix B n x) (x n) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [cantorPrefix, appendDigit]
  · intro j
    simp [cantorPrefix, appendDigit, Fin.snoc_castSucc]

/-- `B`-ary branching refinement of prefix cylinders across depth `n → n + 1`. -/
theorem prefixCyl_refine (B n : ℕ) (w : CantorWord B n) :
    prefixCyl B n w = ⋃ d : Fin B, prefixCyl B (n + 1) (appendDigit w d) := by
  ext x
  simp only [Set.mem_iUnion, mem_prefixCyl_iff]
  constructor
  · intro hx
    refine ⟨x n, ?_⟩
    rw [cantorPrefix_succ_eq_appendDigit, hx]
  · rintro ⟨d, hd⟩
    have hinit := congrArg initWord hd
    simpa [initWord, cantorPrefix_succ_eq_appendDigit] using hinit

theorem prefixCyl_appendDigit_disjoint {B n : ℕ} (w : CantorWord B n)
    {d₁ d₂ : Fin B} (hd : d₁ ≠ d₂) :
    Disjoint (prefixCyl B (n + 1) (appendDigit w d₁))
      (prefixCyl B (n + 1) (appendDigit w d₂)) :=
  prefixCyl_disjoint B (n + 1) fun h => hd (appendDigit_injective w h)

end SymbolicCantor

section CuntzCylinderProjections

/-- Cuntz word `S_{w(0)} ⋯ S_{w(n-1)}` in `CuntzNAlgebra (N := B) Op`. -/
def cuntzWord {B : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) : ∀ {n : ℕ}, CantorWord B n → Op
  | 0, _ => 1
  | _ + 1, w => cuntzWord O (initWord w) * O.S (w (Fin.last _))

@[simp]
theorem cuntzWord_zero {B : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) (w : CantorWord B 0) :
    cuntzWord O w = 1 := rfl

@[simp]
theorem cuntzWord_appendDigit {B n : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) (w : CantorWord B n) (d : Fin B) :
    cuntzWord O (appendDigit w d) = cuntzWord O w * O.S d := by
  simp [cuntzWord]

/-- Range projection `S_w S_w*` associated to a finite Cuntz word `w`. -/
def wordProj {B n : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) (w : CantorWord B n) : Op :=
  cuntzWord O w * star (cuntzWord O w)

theorem cuntzWord_isometry {B : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) :
    ∀ {n : ℕ} (w v : CantorWord B n),
      star (cuntzWord O w) * cuntzWord O v = if w = v then 1 else 0
  | 0, w, v => by
      have hwv : w = v := Subsingleton.elim w v
      subst hwv
      simp [cuntzWord]
  | n + 1, w, v => by
      have hsub :
          star (cuntzWord O w) * cuntzWord O v =
            star (O.S (w (Fin.last n))) *
              (star (cuntzWord O (initWord w)) * cuntzWord O (initWord v)) *
              O.S (v (Fin.last n)) := by
        change star (cuntzWord O (initWord w) * O.S (w (Fin.last n))) *
            (cuntzWord O (initWord v) * O.S (v (Fin.last n))) = _
        rw [star_mul]
        noncomm_ring
      rw [hsub, cuntzWord_isometry O (initWord w) (initWord v)]
      by_cases hinit : initWord w = initWord v
      · simp only [hinit, ↓reduceIte, mul_one, O.isometry]
        by_cases hlast : w (Fin.last n) = v (Fin.last n)
        · have hwv : w = v := by
            rw [← appendDigit_init_last w, ← appendDigit_init_last v, hinit, hlast]
          simp only [hwv, ↓reduceIte]
        · have hwv : w ≠ v := fun h => hlast (congrFun h (Fin.last n))
          simp only [hlast, hwv, ↓reduceIte]
      · have hwv : w ≠ v := fun h => hinit (congrArg initWord h)
        simp [hinit, hwv]

theorem wordProj_idem {B n : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) (w : CantorWord B n) :
    wordProj O w * wordProj O w = wordProj O w := by
  have hiso : star (cuntzWord O w) * cuntzWord O w = 1 := by
    simpa using cuntzWord_isometry O w w
  calc
    wordProj O w * wordProj O w
        = cuntzWord O w * (star (cuntzWord O w) * cuntzWord O w) * star (cuntzWord O w) := by
            unfold wordProj
            noncomm_ring
    _ = wordProj O w := by
          rw [hiso, mul_one]
          rfl

theorem wordProj_orthog {B n : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) {w v : CantorWord B n} (hwv : w ≠ v) :
    wordProj O w * wordProj O v = 0 := by
  have horth : star (cuntzWord O w) * cuntzWord O v = 0 := by
    simpa [hwv] using cuntzWord_isometry O w v
  calc
    wordProj O w * wordProj O v
        = cuntzWord O w * (star (cuntzWord O w) * cuntzWord O v) * star (cuntzWord O v) := by
            unfold wordProj
            noncomm_ring
    _ = 0 := by rw [horth, mul_zero, zero_mul]

theorem wordProj_branch_sum {B n : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) (w : CantorWord B n) :
    ∑ d : Fin B, wordProj O (appendDigit w d) = wordProj O w := by
  have hterm : ∀ d : Fin B,
      wordProj O (appendDigit w d) =
        cuntzWord O w * (O.S d * star (O.S d)) * star (cuntzWord O w) := by
    intro d
    unfold wordProj
    rw [cuntzWord_appendDigit, star_mul]
    noncomm_ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, O.range_sum, mul_one]
  rfl

theorem wordProj_sum_one {B : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) :
    ∀ M : ℕ, ∑ w : CantorWord B M, wordProj O w = 1
  | 0 => by
      have huniq : ∀ w : CantorWord B 0, w = Fin.elim0 := fun w => Subsingleton.elim w Fin.elim0
      rw [Fintype.sum_eq_single (Fin.elim0 : CantorWord B 0) (fun w hw => absurd (huniq w) hw)]
      dsimp [wordProj]
      simp
  | M + 1 => by
      let e : CantorWord B M × Fin B ≃ CantorWord B (M + 1) :=
        { toFun := fun p => appendDigit p.1 p.2
          invFun := fun w => (initWord w, w (Fin.last M))
          left_inv := fun p => by ext <;> simp
          right_inv := fun w => appendDigit_init_last w }
      rw [← Fintype.sum_equiv e (fun p => wordProj O (e p)) (fun w => wordProj O w) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [e, Equiv.coe_fn_mk, wordProj_branch_sum O]
      exact wordProj_sum_one O M

/-- Fixed-depth Cuntz cylinder projections form an orthogonal `PeircePartition`. -/
def cuntzPeircePartition {B : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) (M : ℕ) :
    PeircePartition Op (CantorWord B M) where
  proj := wordProj O
  idem := wordProj_idem O
  orthog := wordProj_orthog O
  complete := wordProj_sum_one O M

theorem wordProj_absorb_appendDigit {B M : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) (w : CantorWord B M) (d : Fin B) :
    wordProj O w * wordProj O (appendDigit w d) = wordProj O (appendDigit w d) ∧
      wordProj O (appendDigit w d) * wordProj O w = wordProj O (appendDigit w d) := by
  have hiso : star (cuntzWord O w) * cuntzWord O w = 1 := by
    simpa using cuntzWord_isometry O w w
  constructor
  · unfold wordProj
    rw [cuntzWord_appendDigit, star_mul]
    calc
      (cuntzWord O w * star (cuntzWord O w)) *
          (cuntzWord O w * O.S d * (star (O.S d) * star (cuntzWord O w)))
          = cuntzWord O w * (star (cuntzWord O w) * cuntzWord O w) *
              O.S d * star (O.S d) * star (cuntzWord O w) := by noncomm_ring
      _ = cuntzWord O w * O.S d * (star (O.S d) * star (cuntzWord O w)) := by
          rw [hiso, mul_one]
          noncomm_ring
  · unfold wordProj
    rw [cuntzWord_appendDigit, star_mul]
    calc
      (cuntzWord O w * O.S d * (star (O.S d) * star (cuntzWord O w))) *
          (cuntzWord O w * star (cuntzWord O w))
          = cuntzWord O w * O.S d * star (O.S d) *
              (star (cuntzWord O w) * cuntzWord O w) * star (cuntzWord O w) := by noncomm_ring
      _ = cuntzWord O w * O.S d * (star (O.S d) * star (cuntzWord O w)) := by
          rw [hiso, mul_one]
          noncomm_ring

/-- Depth-`M + 1` Cuntz cylinder partition refines depth-`M` along prefix truncation. -/
def cuntzPeircePartition_refines {B : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) (M : ℕ) :
    PeircePartition.Refines (cuntzPeircePartition O M) (cuntzPeircePartition O (M + 1)) where
  parent := initWord
  absorb_left w := by
    have h := (wordProj_absorb_appendDigit O (initWord w) (w (Fin.last M))).1
    simpa [cuntzPeircePartition, appendDigit_init_last] using h
  absorb_right w := by
    have h := (wordProj_absorb_appendDigit O (initWord w) (w (Fin.last M))).2
    simpa [cuntzPeircePartition, appendDigit_init_last] using h

theorem cuntzPeirce_martingale_laws {B : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    (O : CuntzNAlgebra (N := B) Op) (M : ℕ) (X : Op) :
    (cuntzPeircePartition O (M + 1)).pinch ((cuntzPeircePartition O M).pinch X) =
        (cuntzPeircePartition O (M + 1)).pinch X ∧
      (cuntzPeircePartition O M).pinch ((cuntzPeircePartition O (M + 1)).pinch X) =
        (cuntzPeircePartition O (M + 1)).pinch X :=
  ⟨PeircePartition.pinch_comp_of_refines_left (cuntzPeircePartition_refines O M) X,
   PeircePartition.pinch_comp_of_refines_right (cuntzPeircePartition_refines O M) X⟩

end CuntzCylinderProjections

section OzakiISliceConnection

/-- Base-`2^b` depth-`S` radix cylinder evaluation of a symbolic word `w : CantorWord (2 ^ b) S`. -/
def radixSliceEval (b S : ℕ) (w : CantorWord (2 ^ b) S) : ℝ :=
  ∑ p : Fin S, ((w p).val : ℝ) * (2 : ℝ) ^ (-((b * p.val : ℕ) : ℤ))

/-- Depth-`S` cylinder function on `CantorSpace (2 ^ b)` evaluating the first `S` radix-`2^b` slices. -/
def radixCylinderEval (b S : ℕ) (x : CantorSpace (2 ^ b)) : ℝ :=
  radixSliceEval b S (cantorPrefix (2 ^ b) S x)

theorem radixCylinderEval_const_on_cyl (b S : ℕ) (w : CantorWord (2 ^ b) S)
    {x : CantorSpace (2 ^ b)} (hx : x ∈ prefixCyl (2 ^ b) S w) :
    radixCylinderEval b S x = radixSliceEval b S w := by
  rw [mem_prefixCyl_iff] at hx
  simp [radixCylinderEval, hx]

/-- Depth-`S` Cuntz diagonal cylinder observable representing `radixSliceEval b S`. -/
def cuntzRadixObservable {b S : ℕ} {Op : Type*} [Ring Op] [StarRing Op] [Algebra ℝ Op]
    (O : CuntzNAlgebra (N := 2 ^ b) Op) : Op :=
  ∑ w : CantorWord (2 ^ b) S, radixSliceEval b S w • wordProj O w

theorem cuntzRadixObservable_pinch_invariant {b S : ℕ} {Op : Type*} [Ring Op] [StarRing Op]
    [Algebra ℝ Op] (O : CuntzNAlgebra (N := 2 ^ b) Op) :
    (cuntzPeircePartition O S).pinch (cuntzRadixObservable (b := b) (S := S) O) =
      cuntzRadixObservable (b := b) (S := S) O := by
  rw [PeircePartition.pinch_eq_self_iff_comm]
  intro w
  unfold cuntzRadixObservable
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1
  by_cases h : w = v
  · subst h
    rfl
  · simp [cuntzPeircePartition, wordProj_orthog O h, wordProj_orthog O (Ne.symm h)]

/-- **Ozaki-I Cantor Cylinder Evaluation Bridge**:
For `K ≤ 2^r` vectors of depth-`S` radix-`2^b` Cantor words satisfying `2 * b + r ≤ p_acc`,
the dot product of depth-`S` cylinder evaluations expands bilinearly over `Fin S × Fin S`
(via `ozaki1_slice_dot_product_exact`), every slice-pair integer inner product accumulates
within `[-2^p_acc, 2^p_acc]` (`ozaki1_bitwidth_exact_accumulation`), the active lower
triangle has `count * 2 = S * (S + 1)` pairs (`ozaki1_triangular_pair_count`), and
upper-triangle truncation error is bounded by `S² * K * (2^b)² * 2^(-(b * S))`
(`ozaki1_triangular_truncation_error`). -/
theorem ozaki1_cantor_cylinder_dot_synthesis (K S b r p_acc : ℕ)
    (hK : K ≤ 2 ^ r) (hw : 2 * b + r ≤ p_acc)
    (x y : Fin K → CantorSpace (2 ^ b)) :
    let a : Fin S → Fin K → ℤ := fun p i => ((cantorPrefix (2 ^ b) S (x i) p).val : ℤ)
    let bs : Fin S → Fin K → ℤ := fun q i => ((cantorPrefix (2 ^ b) S (y i) q).val : ℤ)
    (∑ i : Fin K, radixCylinderEval b S (x i) * radixCylinderEval b S (y i)) =
        ∑ p : Fin S, ∑ q : Fin S,
          (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
            ((∑ i : Fin K, a p i * bs q i : ℤ) : ℝ) ∧
      (∀ p q : Fin S, |∑ i : Fin K, a p i * bs q i| ≤ (2 : ℤ) ^ p_acc) ∧
      (Finset.univ.filter fun pq : Fin S × Fin S => pq.1.val + pq.2.val < S).card * 2 =
        S * (S + 1) ∧
      |∑ p : Fin S, ∑ q : Fin S,
        if S ≤ p.val + q.val then
          (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
            ((∑ i : Fin K, a p i * bs q i : ℤ) : ℝ)
        else 0| ≤
        (S : ℝ) ^ 2 * ((K : ℝ) * ((2 : ℤ) ^ b : ℝ) ^ 2 * (2 : ℝ) ^ (-((b * S : ℕ) : ℤ))) := by
  intro a bs
  have ha_bd : ∀ p : Fin S, ∀ i : Fin K, |a p i| ≤ (2 : ℤ) ^ b := by
    intro p i
    have hlt : (cantorPrefix (2 ^ b) S (x i) p).val < 2 ^ b :=
      (cantorPrefix (2 ^ b) S (x i) p).isLt
    have hnonneg : 0 ≤ a p i := Int.natCast_nonneg _
    rw [abs_of_nonneg hnonneg]
    have hle : a p i ≤ ((2 ^ b : ℕ) : ℤ) := Int.ofNat_le.mpr hlt.le
    simpa using hle
  have hbs_bd : ∀ q : Fin S, ∀ i : Fin K, |bs q i| ≤ (2 : ℤ) ^ b := by
    intro q i
    have hlt : (cantorPrefix (2 ^ b) S (y i) q).val < 2 ^ b :=
      (cantorPrefix (2 ^ b) S (y i) q).isLt
    have hnonneg : 0 ≤ bs q i := Int.natCast_nonneg _
    rw [abs_of_nonneg hnonneg]
    have hle : bs q i ≤ ((2 ^ b : ℕ) : ℤ) := Int.ofNat_le.mpr hlt.le
    simpa using hle
  refine ⟨?_, ?_, ozaki1_triangular_pair_count S, ?_⟩
  · simpa [radixCylinderEval, radixSliceEval, a, bs] using
      ozaki1_slice_dot_product_exact K S b a bs
  · intro p q
    exact ozaki1_bitwidth_exact_accumulation K r b p_acc hK hw (a p) (bs q) (ha_bd p) (hbs_bd q)
  · simpa using
      ozaki1_triangular_truncation_error K S b ((2 : ℤ) ^ b) (by positivity) a bs ha_bd hbs_bd

end OzakiISliceConnection

/-! ## 2. Profinite Cantor Ring `ZHat = varprojlim_M ZMod M` -/

section ProfiniteZHat

/-- Compatibility predicate for projective systems in `∀ M : ℕ+, ZMod M`. -/
def zHatCompat (f : ∀ M : ℕ+, ZMod M) : Prop :=
  ∀ {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)), ZMod.castHom h (ZMod M) (f N) = f M

/-- Subring of compatible sequences in `∀ M : ℕ+, ZMod M`. -/
def zHatSubring : Subring (∀ M : ℕ+, ZMod M) where
  carrier := { f : ∀ M : ℕ+, ZMod M | zHatCompat f }
  mul_mem' {a b} ha hb {M N} h := by
    change ZMod.castHom h (ZMod M) (a N * b N) = a M * b M
    rw [map_mul, ha h, hb h]
  one_mem' {M N} h := by
    change ZMod.castHom h (ZMod M) 1 = 1
    exact map_one _
  add_mem' {a b} ha hb {M N} h := by
    change ZMod.castHom h (ZMod M) (a N + b N) = a M + b M
    rw [map_add, ha h, hb h]
  zero_mem' {M N} h := by
    change ZMod.castHom h (ZMod M) 0 = 0
    exact map_zero _
  neg_mem' {a} ha {M N} h := by
    change ZMod.castHom h (ZMod M) (-a N) = -a M
    rw [map_neg, ha h]

/-- The profinite completion `ZHat = varprojlim_M (ℤ / Mℤ)`. -/
def ZHat : Type :=
  { f : ∀ M : ℕ+, ZMod M // ∀ {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)),
    ZMod.castHom h (ZMod M) (f N) = f M }

namespace ZHat

instance : CommRing ZHat :=
  zHatSubring.toCommRing

instance : TopologicalSpace ZHat :=
  instTopologicalSpaceSubtype

@[ext]
theorem ext {x y : ZHat} (h : ∀ M : ℕ+, x.1 M = y.1 M) : x = y :=
  Subtype.ext (funext h)

@[simp] theorem val_zero (M : ℕ+) : (0 : ZHat).1 M = 0 := rfl
@[simp] theorem val_one (M : ℕ+) : (1 : ZHat).1 M = 1 := rfl
@[simp] theorem val_add (x y : ZHat) (M : ℕ+) : (x + y).1 M = x.1 M + y.1 M := rfl
@[simp] theorem val_sub (x y : ZHat) (M : ℕ+) : (x - y).1 M = x.1 M - y.1 M := rfl
@[simp] theorem val_neg (x : ZHat) (M : ℕ+) : (-x).1 M = -x.1 M := rfl
@[simp] theorem val_mul (x y : ZHat) (M : ℕ+) : (x * y).1 M = x.1 M * y.1 M := rfl

theorem isClosed_zHatSet :
    IsClosed { f : ∀ M : ℕ+, ZMod M | ∀ {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)),
      ZMod.castHom h (ZMod M) (f N) = f M } := by
  have heq :
      { f : ∀ M : ℕ+, ZMod M | ∀ {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)),
        ZMod.castHom h (ZMod M) (f N) = f M } =
        ⋂ (M : ℕ+) (N : ℕ+) (h : (M : ℕ) ∣ (N : ℕ)),
          { f : ∀ K : ℕ+, ZMod K | ZMod.castHom h (ZMod M) (f N) = f M } := by
    ext f
    simp
  rw [heq]
  refine isClosed_iInter fun M => isClosed_iInter fun N => isClosed_iInter fun h => ?_
  have hcontL : Continuous (fun f : ∀ K : ℕ+, ZMod K => ZMod.castHom h (ZMod M) (f N)) :=
    continuous_of_discreteTopology.comp (continuous_apply N)
  have hcontR : Continuous (fun f : ∀ K : ℕ+, ZMod K => f M) :=
    continuous_apply M
  exact isClosed_eq hcontL hcontR

instance : CompactSpace ZHat :=
  isCompact_iff_compactSpace.mp isClosed_zHatSet.isCompact

instance : T2Space ZHat :=
  Topology.IsEmbedding.subtypeVal.t2Space

instance : TotallyDisconnectedSpace ZHat := by
  change TotallyDisconnectedSpace { f : ∀ M : ℕ+, ZMod M // ∀ {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)),
    ZMod.castHom h (ZMod M) (f N) = f M }
  infer_instance

/-- Canonical continuous ring projection `ZHat →+* ZMod M`. -/
def proj (M : ℕ+) : ZHat →+* ZMod M where
  toFun x := x.1 M
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem proj_apply (M : ℕ+) (x : ZHat) : proj M x = x.1 M := rfl

theorem proj_compat {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)) (x : ZHat) :
    ZMod.castHom h (ZMod M) (proj N x) = proj M x :=
  x.2 h

theorem continuous_proj (M : ℕ+) : Continuous (proj M) :=
  (continuous_apply M).comp continuous_subtype_val

theorem isClopen_proj_preimage (M : ℕ+) (s : Set (ZMod M)) :
    IsClopen (proj M ⁻¹' s) :=
  (isClopen_discrete s).preimage (continuous_proj M)

theorem isClopen_proj_fiber (M : ℕ+) (a : ZMod M) :
    IsClopen (proj M ⁻¹' {a}) :=
  isClopen_proj_preimage M {a}

/-- Canonical ring embedding `ℤ →+* ZHat`. -/
def ofInt : ℤ →+* ZHat where
  toFun k :=
    ⟨fun M => (k : ZMod M), fun {M N} h => by
      change ZMod.castHom h (ZMod M) (k : ZMod N) = (k : ZMod M)
      exact map_intCast (ZMod.castHom h (ZMod M)) k⟩
  map_one' := by ext M; simp
  map_mul' x y := by
    ext M
    change ((x * y : ℤ) : ZMod M) = (x : ZMod M) * (y : ZMod M)
    exact Int.cast_mul x y
  map_zero' := by ext M; simp
  map_add' x y := by
    ext M
    change ((x + y : ℤ) : ZMod M) = (x : ZMod M) + (y : ZMod M)
    exact Int.cast_add x y

@[simp]
theorem proj_ofInt (M : ℕ+) (k : ℤ) : proj M (ofInt k) = (k : ZMod M) := rfl

theorem ofInt_injective : Function.Injective ofInt := by
  intro a b hab
  let N : ℕ+ := ⟨(a - b).natAbs + 1, Nat.succ_pos _⟩
  have hN : (a : ZMod N) = (b : ZMod N) := congrArg (fun z => proj N z) hab
  have hsub : ((a - b : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub, hN, sub_self]
  have hdvd : (N : ℤ) ∣ (a - b) := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) N).mp hsub
  have habs : (N : ℕ) ∣ (a - b).natAbs := Int.natCast_dvd.mp hdvd
  by_contra hne
  have hpos : 0 < (a - b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hle : (N : ℕ) ≤ (a - b).natAbs := Nat.le_of_dvd hpos habs
  change (a - b).natAbs + 1 ≤ (a - b).natAbs at hle
  omega

theorem proj_surjective (M : ℕ+) : Function.Surjective (proj M) := by
  intro a
  refine ⟨ofInt (a.val : ℤ), ?_⟩
  rw [proj_ofInt, Int.cast_natCast, ZMod.natCast_zmod_val]

end ZHat

/-- Projective limit `varprojlim_r (ℤ / p^r ℤ)` for a natural number `p`. -/
def PrimePowerLimit (p : ℕ) : Type :=
  { g : ∀ r : ℕ, ZMod (p ^ r) // ∀ {r s : ℕ} (hrs : r ≤ s),
    ZMod.castHom (Nat.pow_dvd_pow p hrs) (ZMod (p ^ r)) (g s) = g r }

def primePowerSubring (p : ℕ) : Subring (∀ r : ℕ, ZMod (p ^ r)) where
  carrier :=
    { g | ∀ {r s : ℕ} (hrs : r ≤ s),
      ZMod.castHom (Nat.pow_dvd_pow p hrs) (ZMod (p ^ r)) (g s) = g r }
  mul_mem' {a b} ha hb {r s} hrs := by
    change ZMod.castHom (Nat.pow_dvd_pow p hrs) (ZMod (p ^ r)) (a s * b s) = a r * b r
    rw [map_mul, ha hrs, hb hrs]
  one_mem' {r s} hrs := by
    change ZMod.castHom (Nat.pow_dvd_pow p hrs) (ZMod (p ^ r)) 1 = 1
    exact map_one _
  add_mem' {a b} ha hb {r s} hrs := by
    change ZMod.castHom (Nat.pow_dvd_pow p hrs) (ZMod (p ^ r)) (a s + b s) = a r + b r
    rw [map_add, ha hrs, hb hrs]
  zero_mem' {r s} hrs := by
    change ZMod.castHom (Nat.pow_dvd_pow p hrs) (ZMod (p ^ r)) 0 = 0
    exact map_zero _
  neg_mem' {a} ha {r s} hrs := by
    change ZMod.castHom (Nat.pow_dvd_pow p hrs) (ZMod (p ^ r)) (-a s) = -a r
    rw [map_neg, ha hrs]

namespace PrimePowerLimit

instance (p : ℕ) : CommRing (PrimePowerLimit p) :=
  (primePowerSubring p).toCommRing

instance (p : ℕ) : TopologicalSpace (PrimePowerLimit p) :=
  instTopologicalSpaceSubtype

instance (p : ℕ) : T2Space (PrimePowerLimit p) :=
  Topology.IsEmbedding.subtypeVal.t2Space

instance (p : ℕ) : TotallyDisconnectedSpace (PrimePowerLimit p) := by
  change TotallyDisconnectedSpace { g : ∀ r : ℕ, ZMod (p ^ r) // ∀ {r s : ℕ} (hrs : r ≤ s),
    ZMod.castHom (Nat.pow_dvd_pow p hrs) (ZMod (p ^ r)) (g s) = g r }
  infer_instance

@[ext]
theorem ext {p : ℕ} {x y : PrimePowerLimit p} (h : ∀ r : ℕ, x.1 r = y.1 r) :
    x = y :=
  Subtype.ext (funext h)

/-- Stage-`r` projection from `PrimePowerLimit p` to `ZMod (p ^ r)`. -/
def proj (p : ℕ) (r : ℕ) : PrimePowerLimit p →+* ZMod (p ^ r) where
  toFun g := g.1 r
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end PrimePowerLimit

namespace ZHat

/-- Compatible local projection from `ZHat` into `varprojlim_r ZMod (p ^ r)`. -/
def toLocalPrime (p : ℕ) (hp : p.Prime) : ZHat →+* PrimePowerLimit p where
  toFun x :=
    ⟨fun r => x.1 ⟨p ^ r, pow_pos hp.pos r⟩, fun {r s} hrs => by
      exact x.2 (show ((⟨p ^ r, pow_pos hp.pos r⟩ : ℕ+) : ℕ) ∣ (⟨p ^ s, pow_pos hp.pos s⟩ : ℕ+)
        from Nat.pow_dvd_pow p hrs)⟩
  map_one' := by ext r; rfl
  map_mul' _ _ := by ext r; rfl
  map_zero' := by ext r; rfl
  map_add' _ _ := by ext r; rfl

@[simp]
theorem toLocalPrime_proj (p : ℕ) (hp : p.Prime) (r : ℕ) (x : ZHat) :
    PrimePowerLimit.proj p r (toLocalPrime p hp x) =
      proj ⟨p ^ r, pow_pos hp.pos r⟩ x := rfl

theorem continuous_toLocalPrime (p : ℕ) (hp : p.Prime) : Continuous (toLocalPrime p hp) := by
  refine Continuous.subtype_mk ?_ _
  apply continuous_pi
  intro r
  exact continuous_proj ⟨p ^ r, pow_pos hp.pos r⟩

/-- Global-to-local product homomorphism `ZHat →+* ∏_p varprojlim_r ZMod (p ^ r)`. -/
def toLocalProduct : ZHat →+* ∀ p : Nat.Primes, PrimePowerLimit p.1 :=
  RingHom.pi fun p => toLocalPrime p.1 p.2

theorem continuous_toLocalProduct : Continuous toLocalProduct := by
  apply continuous_pi
  intro p
  exact continuous_toLocalPrime p.1 p.2

private lemma coprime_ordProj_ordCompl (n p : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    Nat.Coprime (ordProj[p] n) (ordCompl[p] n) := by
  refine Nat.Coprime.pow_left _ ?_
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  have hpow : p ^ (n.factorization p + 1) ∣ n := by
    have hmul : p ^ (n.factorization p + 1) = ordProj[p] n * p := by
      rw [pow_succ]
    rw [hmul]
    conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    exact Nat.mul_dvd_mul_left (ordProj[p] n) hdvd
  have hle : n.factorization p + 1 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn).mp hpow
  omega

/-- The global-to-local product map `ZHat →+* ∏_p varprojlim_r ZMod (p ^ r)` is injective. -/
theorem toLocalProduct_injective : Function.Injective toLocalProduct := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hpp : ∀ (p : ℕ) (hp : p.Prime) (r : ℕ), proj ⟨p ^ r, pow_pos hp.pos r⟩ x = 0 := by
    intro p hp r
    have hx' : toLocalPrime p hp x = 0 := congrFun hx ⟨p, hp⟩
    have hpx : PrimePowerLimit.proj p r (toLocalPrime p hp x) = 0 := by
      rw [hx', map_zero]
    exact hpx
  have hall : ∀ (m : ℕ) (hm : 0 < m), proj ⟨m, hm⟩ x = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hm1 : m = 1
      · subst hm1
        exact @Subsingleton.elim (ZMod 1) _ (proj ⟨1, hm⟩ x) 0
      · let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpdvd : p ∣ m := Nat.minFac_dvd m
        let q₁ := ordProj[p] m
        let q₂ := ordCompl[p] m
        have hq₁_pos : 0 < q₁ := Nat.ordProj_pos m p
        have hq₂_pos : 0 < q₂ := Nat.ordCompl_pos p hm.ne'
        have hprod : q₁ * q₂ = m := Nat.ordProj_mul_ordCompl_eq_self m p
        have hq₁_gt : 1 < q₁ := by
          have h1le : 1 ≤ m.factorization p :=
            Nat.Prime.factorization_pos_of_dvd hp hm.ne' hpdvd
          calc
            1 < p := hp.one_lt
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ m.factorization p := Nat.pow_le_pow_right hp.pos h1le
        have hq₂_lt : q₂ < m := by
          rw [← hprod]
          exact lt_mul_of_one_lt_left hq₂_pos hq₁_gt
        have hcop : Nat.Coprime q₁ q₂ := coprime_ordProj_ordCompl m p hp hm.ne'
        let M : ℕ+ := ⟨m, hm⟩
        let Q₁ : ℕ+ := ⟨q₁, hq₁_pos⟩
        let Q₂ : ℕ+ := ⟨q₂, hq₂_pos⟩
        have hq₁_zero : proj Q₁ x = 0 := hpp p hp (m.factorization p)
        have hq₂_zero : proj Q₂ x = 0 := ih q₂ hq₂_lt hq₂_pos
        have hdvd₁ : (Q₁ : ℕ) ∣ (M : ℕ) := Nat.ordProj_dvd m p
        have hdvd₂ : (Q₂ : ℕ) ∣ (M : ℕ) := Nat.ordCompl_dvd m p
        have hc₁ : ZMod.castHom hdvd₁ (ZMod Q₁) (proj M x) = 0 :=
          (proj_compat hdvd₁ x).trans hq₁_zero
        have hc₂ : ZMod.castHom hdvd₂ (ZMod Q₂) (proj M x) = 0 :=
          (proj_compat hdvd₂ x).trans hq₂_zero
        have : NeZero (M : ℕ) := ⟨hm.ne'⟩
        let k : ℕ := (proj M x).val
        have hk : (k : ZMod (M : ℕ)) = proj M x := ZMod.natCast_zmod_val _
        have hk₁ : (k : ZMod (Q₁ : ℕ)) = 0 := by
          have h1 : ZMod.castHom hdvd₁ (ZMod Q₁) (k : ZMod (M : ℕ)) = (k : ZMod (Q₁ : ℕ)) :=
            map_natCast (ZMod.castHom hdvd₁ (ZMod Q₁)) k
          rw [hk] at h1
          exact h1.symm.trans hc₁
        have hk₂ : (k : ZMod (Q₂ : ℕ)) = 0 := by
          have h2 : ZMod.castHom hdvd₂ (ZMod Q₂) (k : ZMod (M : ℕ)) = (k : ZMod (Q₂ : ℕ)) :=
            map_natCast (ZMod.castHom hdvd₂ (ZMod Q₂)) k
          rw [hk] at h2
          exact h2.symm.trans hc₂
        have hdvd_k1 : q₁ ∣ k := (ZMod.natCast_eq_zero_iff k q₁).mp hk₁
        have hdvd_k2 : q₂ ∣ k := (ZMod.natCast_eq_zero_iff k q₂).mp hk₂
        have hdvd_km : m ∣ k := by
          rw [← hprod]
          exact hcop.mul_dvd_of_dvd_of_dvd hdvd_k1 hdvd_k2
        change proj M x = 0
        rw [← hk]
        exact (ZMod.natCast_eq_zero_iff k m).mpr hdvd_km
  ext M
  exact hall M.1 M.2

end ZHat

end ProfiniteZHat

/-! ## 3. CRT Peirce Idempotents, Matrix Splitting, GB10 Moduli, & `ZHat` Clopen Partitions -/

section CRTPeirceIdempotents

/-- CRT Peirce idempotent `e_j = M_j * (M_j⁻¹ mod m_j)` in `ZMod (∏ k, m k)`,
where `M_j = (∏ k, m k) / m j`. -/
def crtPeirceIdemp {L : ℕ} (m : Fin L → ℕ) (j : Fin L) : ZMod (∏ k : Fin L, m k) :=
  let P : ℕ := ∏ k : Fin L, m k
  let Mj : ℕ := P / m j
  ((Mj : ℤ) * modInvInt (Mj : ℤ) (m j) : ℤ)

private lemma prod_erase_mul_eq_prod {L : ℕ} (m : Fin L → ℕ) (j : Fin L) :
    (∏ k ∈ Finset.univ.erase j, m k) * m j = ∏ k : Fin L, m k := by
  simpa [mul_comm] using Finset.mul_prod_erase Finset.univ m (Finset.mem_univ j)

private lemma prod_div_eq_prod_erase {L : ℕ} (m : Fin L → ℕ) (j : Fin L) (hmj : 0 < m j) :
    (∏ k : Fin L, m k) / m j = ∏ k ∈ Finset.univ.erase j, m k := by
  rw [← prod_erase_mul_eq_prod m j]
  exact Nat.mul_div_cancel _ hmj

private lemma coprime_prod_erase_self {L : ℕ} (m : Fin L → ℕ)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) (j : Fin L) :
    Nat.Coprime (∏ k ∈ Finset.univ.erase j, m k) (m j) := by
  refine Nat.Coprime.prod_left fun k hk => ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  exact hm_cop hkj

private lemma crt_modEq_prod_fin {L : ℕ} (m : Fin L → ℕ)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (a b : ℤ) (h : ∀ j : Fin L, a ≡ b [ZMOD (m j : ℤ)]) :
    a ≡ b [ZMOD ((∏ j : Fin L, m j : ℕ) : ℤ)] := by
  have hpair : ∀ (s : Finset (Fin L)),
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) →
      a ≡ b [ZMOD ((∏ j ∈ s, m j : ℕ) : ℤ)] := by
    intro s
    induction s using Finset.induction with
    | empty =>
        intro _
        simp [Int.modEq_iff_dvd]
    | @insert k s hks ih =>
        intro hs
        have htail : a ≡ b [ZMOD ((∏ j ∈ s, m j : ℕ) : ℤ)] :=
          ih fun i hi j hj hij =>
            hs i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
        have hhead : a ≡ b [ZMOD (m k : ℤ)] := h k
        have hcop : Nat.Coprime (m k) (∏ j ∈ s, m j) := by
          refine Nat.Coprime.prod_right fun j hj => ?_
          have hkj : k ≠ j := fun heq => hks (heq ▸ hj)
          exact hm_cop hkj
        rw [Finset.prod_insert hks, Nat.cast_mul]
        exact (Int.modEq_and_modEq_iff_modEq_mul
          (by simpa [Int.natAbs_natCast] using hcop)).mp ⟨hhead, htail⟩
  exact hpair Finset.univ fun i _ j _ hij => hm_cop hij

@[simp]
theorem crtPeirceIdemp_cast_self {L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (j : Fin L) :
    ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (ZMod (m j))
      (crtPeirceIdemp m j) = 1 := by
  unfold crtPeirceIdemp
  rw [map_intCast]
  set Mj : ℕ := (∏ k : Fin L, m k) / m j
  have hMj_eq : Mj = ∏ k ∈ Finset.univ.erase j, m k := prod_div_eq_prod_erase m j (hm_pos j)
  have hcop : Nat.Coprime ((Mj : ℤ).natAbs) (m j) := by
    rw [Int.natAbs_natCast, hMj_eq]
    exact coprime_prod_erase_self m hm_cop j
  have hmod : (Mj : ℤ) * modInvInt (Mj : ℤ) (m j) ≡ 1 [ZMOD (m j : ℤ)] :=
    mul_modInvInt_modEq_one (hm_pos j) hcop
  simpa using (ZMod.intCast_eq_intCast_iff _ 1 (m j)).mpr hmod

theorem crtPeirceIdemp_cast_ne {L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j) {i j : Fin L} (hij : i ≠ j) :
    ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))
      (crtPeirceIdemp m j) = 0 := by
  unfold crtPeirceIdemp
  rw [map_intCast, Int.cast_mul]
  set Mj : ℕ := (∏ k : Fin L, m k) / m j
  have hMj_eq : Mj = ∏ k ∈ Finset.univ.erase j, m k := prod_div_eq_prod_erase m j (hm_pos j)
  have hdvd : m i ∣ Mj := by
    rw [hMj_eq]
    exact Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  have hMj0 : ((Mj : ℤ) : ZMod (m i)) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff Mj (m i)).mpr hdvd
  rw [hMj0, zero_mul]

/-- Canonical CRT ring homomorphism `ZMod (∏ j, m j) →+* ∀ j, ZMod (m j)`. -/
def crtRingHom {L : ℕ} (m : Fin L → ℕ) :
    ZMod (∏ j : Fin L, m j) →+* ∀ j : Fin L, ZMod (m j) :=
  RingHom.pi fun j => ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (ZMod (m j))

theorem crtRingHom_injective {L : ℕ} (m : Fin L → ℕ)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    Function.Injective (crtRingHom m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases ZMod.intCast_surjective x with ⟨k, rfl⟩
  have hfor : ∀ j : Fin L, k ≡ 0 [ZMOD (m j : ℤ)] := by
    intro j
    have hj := congrFun hx j
    simp only [crtRingHom, RingHom.pi_apply, map_intCast, Pi.zero_apply] at hj
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k (m j)).mp hj |> Int.modEq_zero_iff_dvd.mpr
  have hprod : k ≡ 0 [ZMOD ((∏ j : Fin L, m j : ℕ) : ℤ)] := crt_modEq_prod_fin m hm_cop k 0 hfor
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k (∏ j : Fin L, m j)).mpr (Int.modEq_zero_iff_dvd.mp hprod)

theorem crtPeirceIdemp_idem {L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (j : Fin L) :
    crtPeirceIdemp m j * crtPeirceIdemp m j = crtPeirceIdemp m j := by
  apply crtRingHom_injective m hm_cop
  ext i
  simp only [crtRingHom, map_mul, RingHom.pi_apply]
  by_cases hij : i = j
  · subst hij
    rw [crtPeirceIdemp_cast_self m hm_pos hm_cop, mul_one]
  · rw [crtPeirceIdemp_cast_ne m hm_pos hij, mul_zero]

theorem crtPeirceIdemp_orth {L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    {i j : Fin L} (hij : i ≠ j) :
    crtPeirceIdemp m i * crtPeirceIdemp m j = 0 := by
  apply crtRingHom_injective m hm_cop
  ext k
  simp only [crtRingHom, map_mul, map_zero, RingHom.pi_apply]
  by_cases hki : k = i
  · subst hki
    rw [crtPeirceIdemp_cast_ne m hm_pos hij, mul_zero]
  · rw [crtPeirceIdemp_cast_ne m hm_pos hki, zero_mul]

theorem crtPeirceIdemp_sum_one {L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    ∑ j : Fin L, crtPeirceIdemp m j = 1 := by
  apply crtRingHom_injective m hm_cop
  ext i
  simp only [crtRingHom, map_sum, map_one, RingHom.pi_apply]
  rw [Finset.sum_eq_single i]
  · exact crtPeirceIdemp_cast_self m hm_pos hm_cop i
  · intro j _ hji
    exact crtPeirceIdemp_cast_ne m hm_pos (Ne.symm hji)
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Constructive `PeircePartition` of `ZMod (∏ j, m j)` by CRT Peirce idempotents. -/
def crtPeircePartition {L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    PeircePartition (ZMod (∏ j : Fin L, m j)) (Fin L) where
  proj := crtPeirceIdemp m
  idem := crtPeirceIdemp_idem m hm_pos hm_cop
  orthog := crtPeirceIdemp_orth m hm_pos hm_cop
  complete := crtPeirceIdemp_sum_one m hm_pos hm_cop

/-- CRT ring isomorphism `ZMod (∏ j, m j) ≃+* ∀ j : Fin L, ZMod (m j)` with explicit inverse
given by linear combination of CRT Peirce idempotents. -/
def crtRingEquiv {L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    ZMod (∏ j : Fin L, m j) ≃+* ∀ j : Fin L, ZMod (m j) :=
  RingEquiv.ofBijective (crtRingHom m)
    ⟨crtRingHom_injective m hm_cop, fun r => by
      refine ⟨∑ j : Fin L, ((r j).val : ZMod (∏ k : Fin L, m k)) * crtPeirceIdemp m j, ?_⟩
      ext i
      have : NeZero (m i) := ⟨(hm_pos i).ne'⟩
      simp only [crtRingHom, map_sum, map_mul, map_natCast, RingHom.pi_apply]
      rw [Finset.sum_eq_single i]
      · rw [crtPeirceIdemp_cast_self m hm_pos hm_cop i, mul_one]
        exact ZMod.natCast_zmod_val (r i)
      · intro j _ hji
        rw [crtPeirceIdemp_cast_ne m hm_pos (Ne.symm hji), mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))⟩

theorem crtRingEquiv_symm_apply {L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (r : ∀ j : Fin L, ZMod (m j)) :
    (crtRingEquiv m hm_pos hm_cop).symm r =
      ∑ j : Fin L, ((r j).val : ZMod (∏ k : Fin L, m k)) * crtPeirceIdemp m j := by
  apply (crtRingEquiv m hm_pos hm_cop).injective
  rw [RingEquiv.apply_symm_apply]
  ext i
  have : NeZero (m i) := ⟨(hm_pos i).ne'⟩
  change r i = crtRingHom m (∑ j : Fin L, ((r j).val : ZMod (∏ k : Fin L, m k)) * crtPeirceIdemp m j) i
  simp only [crtRingHom, map_sum, map_mul, map_natCast, RingHom.pi_apply]
  rw [Finset.sum_eq_single i]
  · rw [crtPeirceIdemp_cast_self m hm_pos hm_cop i, mul_one]
    exact (ZMod.natCast_zmod_val (r i)).symm
  · intro j _ hji
    rw [crtPeirceIdemp_cast_ne m hm_pos (Ne.symm hji), mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Ring isomorphism between matrices over a dependent product ring and dependent products of matrices. -/
def matrixPiEquiv {n : ℕ} {ι : Type*} (R : ι → Type*) [∀ j, NonAssocSemiring (R j)] :
    Matrix (Fin n) (Fin n) (∀ j, R j) ≃+* ∀ j, Matrix (Fin n) (Fin n) (R j) where
  toFun M j i k := M i k j
  invFun P i k j := P j i k
  left_inv M := by ext i k j; rfl
  right_inv P := by ext j i k; rfl
  map_mul' A B := by
    ext j i k
    change (∑ l : Fin n, A i l * B l k) j = ∑ l : Fin n, A i l j * B l k j
    simp only [Finset.sum_apply, Pi.mul_apply]
  map_add' A B := by
    ext j i k
    rfl

/-- Multi-modulus CRT matrix-ring isomorphism:
`Matrix (Fin n) (Fin n) (ZMod (∏ j, m j)) ≃+* ∀ j, Matrix (Fin n) (Fin n) (ZMod (m j))`. -/
def crtMatrixProdEquiv {n L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    Matrix (Fin n) (Fin n) (ZMod (∏ j : Fin L, m j)) ≃+*
      ∀ j : Fin L, Matrix (Fin n) (Fin n) (ZMod (m j)) :=
  (RingEquiv.mapMatrix (crtRingEquiv m hm_pos hm_cop)).trans
    (matrixPiEquiv (fun j => ZMod (m j)))

/-- OpenGauss T16 non-commutativity witness for `Matrix (Fin n) (Fin n) (ZMod P)`
whenever `2 ≤ n` and `1 < P`. -/
theorem matrixProduct_zmod_noncomm_witness {n P : ℕ} (hn : 2 ≤ n) (hP : 1 < P) :
    ∃ A B : Matrix (Fin n) (Fin n) (ZMod P), A * B ≠ B * A := by
  have : Fact (1 < P) := ⟨hP⟩
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let i₁ : Fin n := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hn⟩
  have hi : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [i₀, i₁] at hval
  let A : Matrix (Fin n) (Fin n) (ZMod P) := fun i j => if i = i₀ ∧ j = i₁ then 1 else 0
  let B : Matrix (Fin n) (Fin n) (ZMod P) := fun i j => if i = i₁ ∧ j = i₀ then 1 else 0
  have hAB : (A * B) i₀ i₀ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp [A, B, i₀, i₁]
    · intro k _ hk
      simp [A, i₀, i₁, hk]
    · simp
  have hBA : (B * A) i₀ i₀ = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp [A, B, i₀, i₁, hi]
  refine ⟨A, B, ?_⟩
  intro heq
  have hval := congrArg (fun C : Matrix (Fin n) (Fin n) (ZMod P) => C i₀ i₀) heq
  rw [hAB, hBA] at hval
  exact one_ne_zero hval

/-- OpenGauss T16 non-commutativity witness for `Matrix (Fin n) (Fin n) (∀ j, ZMod (m j))`
whenever `2 ≤ n` and some modulus `m j₀ > 1`. -/
theorem matrixProduct_pi_zmod_noncomm_witness {n L : ℕ} (m : Fin L → ℕ)
    (hn : 2 ≤ n) (j₀ : Fin L) (hmj : 1 < m j₀) :
    ∃ A B : Matrix (Fin n) (Fin n) (∀ j : Fin L, ZMod (m j)), A * B ≠ B * A := by
  have : Fact (1 < m j₀) := ⟨hmj⟩
  let i₀ : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hn⟩
  let i₁ : Fin n := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hn⟩
  have hi : i₀ ≠ i₁ := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [i₀, i₁] at hval
  let A : Matrix (Fin n) (Fin n) (∀ j : Fin L, ZMod (m j)) :=
    fun i j => if i = i₀ ∧ j = i₁ then 1 else 0
  let B : Matrix (Fin n) (Fin n) (∀ j : Fin L, ZMod (m j)) :=
    fun i j => if i = i₁ ∧ j = i₀ then 1 else 0
  have hAB : (A * B) i₀ i₀ j₀ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp [A, B, i₀, i₁]
    · intro k _ hk
      simp [A, i₀, i₁, hk]
    · simp
  have hBA : (B * A) i₀ i₀ j₀ = 0 := by
    rw [Matrix.mul_apply, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp [A, B, i₀, i₁, hi]
  refine ⟨A, B, ?_⟩
  intro heq
  have hval := congrArg (fun C : Matrix (Fin n) (Fin n) (∀ j : Fin L, ZMod (m j)) => C i₀ i₀ j₀) heq
  rw [hAB, hBA] at hval
  exact one_ne_zero hval

/-- CRT matrix isomorphism preserves non-commutativity (`A * B ≠ B * A` in both `M_n(Z/Pℤ)` and
`∏_j M_n(Z/m_jℤ)`). -/
theorem crtMatrixProdEquiv_noncomm_witness {n L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (hn : 2 ≤ n) (hP : 1 < ∏ j : Fin L, m j) :
    ∃ A B : Matrix (Fin n) (Fin n) (ZMod (∏ j : Fin L, m j)),
      A * B ≠ B * A ∧
        crtMatrixProdEquiv m hm_pos hm_cop A * crtMatrixProdEquiv m hm_pos hm_cop B ≠
          crtMatrixProdEquiv m hm_pos hm_cop B * crtMatrixProdEquiv m hm_pos hm_cop A := by
  obtain ⟨A, B, hne⟩ := matrixProduct_zmod_noncomm_witness hn hP
  refine ⟨A, B, hne, ?_⟩
  intro heq
  rw [← map_mul, ← map_mul] at heq
  exact hne ((crtMatrixProdEquiv m hm_pos hm_cop).injective heq)

section GB10Instantiations

/-- Indexed view of a list of CRT moduli `ms : List ℕ`. -/
def listModuli (ms : List ℕ) : Fin ms.length → ℕ :=
  fun j => ms[j]

theorem listModuli_prod : ∀ ms : List ℕ, ∏ j : Fin ms.length, listModuli ms j = ms.prod
  | [] => by simp
  | a :: l => by
      simp [listModuli, Fin.prod_univ_succ]

theorem listModuli_pos {ms : List ℕ} (hpos : ∀ m ∈ ms, 0 < m) (j : Fin ms.length) :
    0 < listModuli ms j :=
  hpos (ms[j]) (List.getElem_mem _)

theorem listModuli_pairwise_coprime {ms : List ℕ} (hpair : ms.Pairwise Nat.Coprime) :
    Pairwise (fun i j : Fin ms.length => Nat.Coprime (listModuli ms i) (listModuli ms j)) := by
  intro i j hij
  rw [List.pairwise_iff_get] at hpair
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact hpair i j hlt
  · exact False.elim (hij (Fin.ext heq))
  · exact (hpair j i hgt).symm

/-- GB10 15-modulus CRT `PeircePartition` over `ZMod gb10Moduli15.prod`. -/
def gb10Moduli15_peircePartition :
    PeircePartition (ZMod (∏ j : Fin gb10Moduli15.length, listModuli gb10Moduli15 j))
      (Fin gb10Moduli15.length) :=
  crtPeircePartition (listModuli gb10Moduli15)
    (listModuli_pos gb10Moduli15_pos)
    (listModuli_pairwise_coprime gb10Moduli15_pairwise_coprime)

/-- GB10 15-modulus CRT matrix-ring isomorphism. -/
def gb10Moduli15_matrixEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod (∏ j : Fin gb10Moduli15.length, listModuli gb10Moduli15 j)) ≃+*
      ∀ j : Fin gb10Moduli15.length, Matrix (Fin n) (Fin n) (ZMod (listModuli gb10Moduli15 j)) :=
  crtMatrixProdEquiv (listModuli gb10Moduli15)
    (listModuli_pos gb10Moduli15_pos)
    (listModuli_pairwise_coprime gb10Moduli15_pairwise_coprime)

theorem gb10Moduli15_prod_gt_one :
    1 < ∏ j : Fin gb10Moduli15.length, listModuli gb10Moduli15 j := by
  rw [listModuli_prod]
  have hgt : (2 ^ 114 : ℤ) < (gb10Moduli15.prod : ℤ) := gb10Moduli15_prod_gt_two_pow_114
  have hpow : (1 : ℤ) ≤ 2 ^ 114 := by norm_num
  exact_mod_cast lt_of_le_of_lt hpow hgt

theorem gb10Moduli15_matrix_noncomm_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n)
        (ZMod (∏ j : Fin gb10Moduli15.length, listModuli gb10Moduli15 j)),
      A * B ≠ B * A :=
  matrixProduct_zmod_noncomm_witness hn gb10Moduli15_prod_gt_one

/-- GB10 16-modulus CRT `PeircePartition` over `ZMod gb10Moduli16.prod`. -/
def gb10Moduli16_peircePartition :
    PeircePartition (ZMod (∏ j : Fin gb10Moduli16.length, listModuli gb10Moduli16 j))
      (Fin gb10Moduli16.length) :=
  crtPeircePartition (listModuli gb10Moduli16)
    (listModuli_pos gb10Moduli16_pos)
    (listModuli_pairwise_coprime gb10Moduli16_pairwise_coprime)

/-- GB10 16-modulus CRT matrix-ring isomorphism. -/
def gb10Moduli16_matrixEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod (∏ j : Fin gb10Moduli16.length, listModuli gb10Moduli16 j)) ≃+*
      ∀ j : Fin gb10Moduli16.length, Matrix (Fin n) (Fin n) (ZMod (listModuli gb10Moduli16 j)) :=
  crtMatrixProdEquiv (listModuli gb10Moduli16)
    (listModuli_pos gb10Moduli16_pos)
    (listModuli_pairwise_coprime gb10Moduli16_pairwise_coprime)

theorem gb10Moduli16_prod_gt_one :
    1 < ∏ j : Fin gb10Moduli16.length, listModuli gb10Moduli16 j := by
  rw [listModuli_prod]
  have hgt : (2 ^ 125 : ℤ) < (gb10Moduli16.prod : ℤ) := gb10Moduli16_prod_gt_two_pow_125
  have hpow : (1 : ℤ) ≤ 2 ^ 125 := by norm_num
  exact_mod_cast lt_of_le_of_lt hpow hgt

theorem gb10Moduli16_matrix_noncomm_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n)
        (ZMod (∏ j : Fin gb10Moduli16.length, listModuli gb10Moduli16 j)),
      A * B ≠ B * A :=
  matrixProduct_zmod_noncomm_witness hn gb10Moduli16_prod_gt_one

end GB10Instantiations

section ZHatCRTClopenPartition

/-- Clopen CRT sector in `ZHat` carved out by residue vector `r : ∀ j : Fin L, ZMod (m j)`. -/
def zHatCRTSector {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (r : ∀ j : Fin L, ZMod (m j)) : Set ZHat :=
  let Pplus : ℕ+ := ⟨∏ j : Fin L, m j, Finset.prod_pos fun j _ => hm_pos j⟩
  ZHat.proj Pplus ⁻¹' {(crtRingEquiv m hm_pos hm_cop).symm r}

theorem zHatCRTSector_eq_iInter {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (r : ∀ j : Fin L, ZMod (m j)) :
    zHatCRTSector m hm_pos hm_cop r =
      ⋂ j : Fin L, ZHat.proj ⟨m j, hm_pos j⟩ ⁻¹' {r j} := by
  let Pplus : ℕ+ := ⟨∏ k : Fin L, m k, Finset.prod_pos fun k _ => hm_pos k⟩
  ext x
  simp only [zHatCRTSector, Set.mem_preimage, Set.mem_iInter]
  constructor
  · intro hx j
    have happ := congrArg (fun u => (crtRingEquiv m hm_pos hm_cop) u j) hx
    rw [RingEquiv.apply_symm_apply] at happ
    have hdvd : (⟨m j, hm_pos j⟩ : ℕ+).1 ∣ Pplus.1 :=
      Finset.dvd_prod_of_mem m (Finset.mem_univ j)
    have hproj : (crtRingEquiv m hm_pos hm_cop) (ZHat.proj Pplus x) j =
        ZHat.proj ⟨m j, hm_pos j⟩ x := by
      change ZMod.castHom hdvd (ZMod (m j)) (ZHat.proj Pplus x) = ZHat.proj ⟨m j, hm_pos j⟩ x
      exact ZHat.proj_compat hdvd x
    exact hproj.symm.trans happ
  · intro hx
    apply (crtRingEquiv m hm_pos hm_cop).injective
    rw [RingEquiv.apply_symm_apply]
    ext j
    have hdvd : (⟨m j, hm_pos j⟩ : ℕ+).1 ∣ Pplus.1 :=
      Finset.dvd_prod_of_mem m (Finset.mem_univ j)
    have hproj : (crtRingEquiv m hm_pos hm_cop) (ZHat.proj Pplus x) j =
        ZHat.proj ⟨m j, hm_pos j⟩ x := by
      change ZMod.castHom hdvd (ZMod (m j)) (ZHat.proj Pplus x) = ZHat.proj ⟨m j, hm_pos j⟩ x
      exact ZHat.proj_compat hdvd x
    exact hproj.trans (hx j)

theorem zHatCRTSector_isClopen {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (r : ∀ j : Fin L, ZMod (m j)) :
    IsClopen (zHatCRTSector m hm_pos hm_cop r) :=
  ZHat.isClopen_proj_fiber _ _

theorem zHatCRTSector_disjoint {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    {r₁ r₂ : ∀ j : Fin L, ZMod (m j)} (h : r₁ ≠ r₂) :
    Disjoint (zHatCRTSector m hm_pos hm_cop r₁) (zHatCRTSector m hm_pos hm_cop r₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [zHatCRTSector, Set.mem_preimage] at hx₁ hx₂
  exact h ((crtRingEquiv m hm_pos hm_cop).symm.injective (hx₁.symm.trans hx₂))

theorem zHatCRTSector_iUnion_eq_univ {L : ℕ} (m : Fin L → ℕ) (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    (⋃ r : ∀ j : Fin L, ZMod (m j), zHatCRTSector m hm_pos hm_cop r) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, zHatCRTSector, Set.mem_preimage, Set.mem_univ, iff_true]
  let Pplus : ℕ+ := ⟨∏ j : Fin L, m j, Finset.prod_pos fun j _ => hm_pos j⟩
  refine ⟨crtRingEquiv m hm_pos hm_cop (ZHat.proj Pplus x), ?_⟩
  exact ((crtRingEquiv m hm_pos hm_cop).symm_apply_apply (ZHat.proj Pplus x)).symm

end ZHatCRTClopenPartition

end CRTPeirceIdempotents

/-! ## 4. `varinjlim ↔ varprojlim` Duality via Base-`B` AF/UHF Cylinder Algebras -/

section DirectInverseLimitDuality

/-- Finite-stage diagonal cylinder algebra at depth `n` over alphabet `Fin B`. -/
abbrev DiagAlgB (B n : ℕ) : Type := CantorWord B n → ℂ

/-- Base-`B` diagonal successor embedding `DiagAlgB B n →+* DiagAlgB B (n + 1)`. -/
def diagEmbedSuccB (B n : ℕ) : DiagAlgB B n →+* DiagAlgB B (n + 1) where
  toFun f w := f (initWord w)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem diagEmbedSuccB_apply (B n : ℕ) (f : DiagAlgB B n) (w : CantorWord B (n + 1)) :
    diagEmbedSuccB B n f w = f (initWord w) := rfl

theorem diagEmbedSuccB_injective (B n : ℕ) [NeZero B] :
    Function.Injective (diagEmbedSuccB B n) := by
  intro f g hfg
  ext w
  let d₀ : Fin B := ⟨0, Nat.pos_of_ne_zero (NeZero.ne B)⟩
  have happ := congrFun hfg (appendDigit w d₀)
  simpa [diagEmbedSuccB_apply, initWord_appendDigit] using happ

/-- Algebraic direct limit `varinjlim_n DiagAlgB B n` via `DirectLimitSuperClosureLemmas`. -/
abbrev DiagDirectLimitB (B : ℕ) : Type :=
  DirectLimitSuperClosure (diagEmbedSuccB B)

/-- Canonical stage-`n` map into `DiagDirectLimitB B`. -/
def directLimitOfB (B n : ℕ) : DiagAlgB B n →+* DiagDirectLimitB B :=
  directLimitOf (diagEmbedSuccB B) n

theorem directLimitOfB_injective (B n : ℕ) [NeZero B] :
    Function.Injective (directLimitOfB B n) :=
  directLimitOf_injective (diagEmbedSuccB B) (fun k => diagEmbedSuccB_injective B k) n

/-- Restriction map along `ℕᵒᵖ` on finite `B`-ary words. -/
def prefixRestrictionB {B : ℕ} {m n : ℕᵒᵖ} (f : m ⟶ n) :
    CantorWord B m.unop → CantorWord B n.unop :=
  fun w i => w (Fin.castLE (leOfHom f.unop) i)

/-- Inverse-system diagram `ℕᵒᵖ ⥤ TopCat` of finite `B`-ary prefix spaces. -/
def prefixDiagramB (B : ℕ) : ℕᵒᵖ ⥤ TopCat where
  obj n := TopCat.of (CantorWord B n.unop)
  map f :=
    { hom' :=
        { toFun := prefixRestrictionB f
          continuous_toFun := by
            apply continuous_pi
            intro i
            exact continuous_apply _ } }
  map_id n := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro w
    funext i
    rfl
  map_comp f g := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro w
    funext i
    rfl

/-- Cone over `prefixDiagramB B` with apex `TopCat.of (CantorSpace B)`. -/
def prefixConeB (B : ℕ) : Cone (prefixDiagramB B) where
  pt := TopCat.of (CantorSpace B)
  π :=
    { app := fun n =>
        { hom' :=
            { toFun := cantorPrefix B n.unop
              continuous_toFun := continuous_cantorPrefix B n.unop } }
      naturality := by
        intro X Y f
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro x
        funext i
        rfl }

/-- Mediating morphism into `TopCat.of (CantorSpace B)` from any cone over `prefixDiagramB B`. -/
def prefixLimitLiftB (B : ℕ) (s : Cone (prefixDiagramB B)) : s.pt ⟶ (prefixConeB B).pt :=
  let f : s.pt → CantorSpace B := fun x n => (s.π.app (Opposite.op (n + 1))).hom x (Fin.last n)
  have hf : Continuous f := by
    apply continuous_pi
    intro n
    exact (continuous_apply (Fin.last n)).comp (s.π.app (Opposite.op (n + 1))).hom.continuous
  { hom' := { toFun := f, continuous_toFun := hf } }

/-- `prefixConeB B` is a topological limit cone in `TopCat`. -/
def prefixConeIsLimitB (B : ℕ) : IsLimit (prefixConeB B) := by
  refine IsLimit.mk (prefixLimitLiftB B) ?_ ?_
  · intro s j
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    funext i
    rcases j with ⟨j⟩
    cases j with
    | zero => exact Fin.elim0 i
    | succ k =>
      let hki : i.val + 1 ≤ k + 1 := Nat.succ_le_of_lt i.isLt
      let f : (Opposite.op (k + 1) : ℕᵒᵖ) ⟶ Opposite.op (i.val + 1) := (homOfLE hki).op
      have hn := congrArg (fun q => (ConcreteCategory.hom q) x) (s.π.naturality f)
      have hi := congrFun hn (Fin.last i.val)
      change (s.π.app (Opposite.op (i.val + 1))).hom x (Fin.last i.val) =
        (s.π.app (Opposite.op (k + 1))).hom x (Fin.castLE hki (Fin.last i.val)) at hi
      have hcast : Fin.castLE hki (Fin.last i.val) = i := Fin.ext rfl
      rw [hcast] at hi
      exact hi
  · intro s m hm
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    funext n
    have h := congrArg (fun q => (ConcreteCategory.hom q) x) (hm (Opposite.op (n + 1)))
    exact congrFun h (Fin.last n)

/-- Canonical `TopCat` isomorphism `TopCat.of (CantorSpace B) ≅ limit (prefixDiagramB B)`. -/
def prefixBoundaryLimitIsoB (B : ℕ) :
    TopCat.of (CantorSpace B) ≅ limit (prefixDiagramB B) :=
  (prefixConeIsLimitB B).conePointUniqueUpToIso (limit.isLimit (prefixDiagramB B))

instance (B : ℕ) : CompactSpace (↑(limit (prefixDiagramB B))) where
  isCompact_univ := by
    let H := TopCat.homeoOfIso (prefixBoundaryLimitIsoB B)
    have h := H.isCompact_image.mpr (isCompact_univ : IsCompact (Set.univ : Set (CantorSpace B)))
    simpa using h

instance (B : ℕ) : T2Space (↑(limit (prefixDiagramB B))) :=
  (TopCat.homeoOfIso (prefixBoundaryLimitIsoB B)).t2Space

instance (B : ℕ) : TotallyDisconnectedSpace (↑(limit (prefixDiagramB B))) := by
  rw [totallyDisconnectedSpace_iff]
  let H := TopCat.homeoOfIso (prefixBoundaryLimitIsoB B)
  have htd : TotallyDisconnectedSpace (CantorSpace B) := inferInstance
  have himg : IsTotallyDisconnected (Set.range H) :=
    H.isEmbedding.isTotallyDisconnected_range.mpr htd
  simpa [H.range_eq_univ] using himg

theorem prefixBoundaryLimitIsoB_hom_comp (B n : ℕ) :
    (prefixBoundaryLimitIsoB B).hom ≫ limit.π (prefixDiagramB B) (Opposite.op n) =
      (prefixConeB B).π.app (Opposite.op n) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (prefixConeIsLimitB B)
    (limit.isLimit (prefixDiagramB B)) (Opposite.op n)

theorem prefixLimitB_projection_eq_cantorPrefix (B n : ℕ) (x : ↑(limit (prefixDiagramB B))) :
    (limit.π (prefixDiagramB B) (Opposite.op n)).hom x =
      cantorPrefix B n ((TopCat.homeoOfIso (prefixBoundaryLimitIsoB B)).symm x) := by
  let H := TopCat.homeoOfIso (prefixBoundaryLimitIsoB B)
  have hcomp := congrArg (fun q => (ConcreteCategory.hom q) (H.symm x))
    (prefixBoundaryLimitIsoB_hom_comp B n)
  have heq : (prefixBoundaryLimitIsoB B).hom.hom (H.symm x) = x := H.apply_symm_apply x
  change (limit.π (prefixDiagramB B) (Opposite.op n)).hom
      ((prefixBoundaryLimitIsoB B).hom.hom (H.symm x)) = cantorPrefix B n (H.symm x) at hcomp
  rw [heq] at hcomp
  exact hcomp

/-- Extend a finite word `w : CantorWord B n` to `CantorSpace B` by padding with `0`. -/
def extendWordB (B n : ℕ) [NeZero B] (w : CantorWord B n) : CantorSpace B :=
  fun k => if hk : k < n then w ⟨k, hk⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne B)⟩

theorem cantorPrefix_extendWordB (B n : ℕ) [NeZero B] (w : CantorWord B n) :
    cantorPrefix B n (extendWordB B n w) = w := by
  ext i
  simp [cantorPrefix, extendWordB, i.isLt]

theorem prefixLimitB_projection_surjective (B n : ℕ) [NeZero B] :
    Function.Surjective ((limit.π (prefixDiagramB B) (Opposite.op n)).hom :
      ↑(limit (prefixDiagramB B)) → CantorWord B n) := by
  intro w
  let H := TopCat.homeoOfIso (prefixBoundaryLimitIsoB B)
  refine ⟨H (extendWordB B n w), ?_⟩
  rw [prefixLimitB_projection_eq_cantorPrefix]
  simp only [H, Homeomorph.symm_apply_apply]
  exact cantorPrefix_extendWordB B n w

/-- Locally-constant realization of a stage-`n` diagonal observable on `limit (prefixDiagramB B)`. -/
def limitCylinderLC (B n : ℕ) (f : DiagAlgB B n) :
    LocallyConstant (↑(limit (prefixDiagramB B))) ℂ where
  toFun x := f ((limit.π (prefixDiagramB B) (Opposite.op n)).hom x)
  isLocallyConstant :=
    (IsLocallyConstant.of_discrete f).comp_continuous
      (limit.π (prefixDiagramB B) (Opposite.op n)).hom.continuous

@[simp]
theorem limitCylinderLC_apply (B n : ℕ) (f : DiagAlgB B n) (x : ↑(limit (prefixDiagramB B))) :
    limitCylinderLC B n f x = f ((limit.π (prefixDiagramB B) (Opposite.op n)).hom x) := rfl

/-- Stage-`n` ring homomorphism `DiagAlgB B n →+* LocallyConstant (↑(limit (prefixDiagramB B))) ℂ`. -/
def limitCylinderHom (B n : ℕ) :
    DiagAlgB B n →+* LocallyConstant (↑(limit (prefixDiagramB B))) ℂ where
  toFun := limitCylinderLC B n
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl

theorem limitCylinderHom_compatible (B : ℕ) :
    CompatibleCone (diagEmbedSuccB B) (limitCylinderHom B) := by
  intro n f
  ext x
  simp only [limitCylinderHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    limitCylinderLC_apply]
  have hw := congrArg (fun q => (ConcreteCategory.hom q) x)
    (limit.w (prefixDiagramB B) (homOfLE (Nat.le_succ n)).op)
  have hinit : initWord ((limit.π (prefixDiagramB B) (Opposite.op (n + 1))).hom x) =
      (limit.π (prefixDiagramB B) (Opposite.op n)).hom x := by
    funext i
    exact congrFun hw i
  change f (initWord ((limit.π (prefixDiagramB B) (Opposite.op (n + 1))).hom x)) =
    f ((limit.π (prefixDiagramB B) (Opposite.op n)).hom x)
  rw [hinit]

/-- Canonical ring homomorphism from the algebraic direct limit `DiagDirectLimitB B` to
locally-constant functions on the topological inverse limit `limit (prefixDiagramB B)`. -/
def directLimitToLocallyConstant (B : ℕ) :
    DiagDirectLimitB B →+* LocallyConstant (↑(limit (prefixDiagramB B))) ℂ :=
  directLimitLift (diagEmbedSuccB B) (limitCylinderHom B) (limitCylinderHom_compatible B)

@[simp]
theorem directLimitToLocallyConstant_of (B n : ℕ) (f : DiagAlgB B n) :
    directLimitToLocallyConstant B (directLimitOfB B n f) = limitCylinderHom B n f :=
  directLimitLift_of (diagEmbedSuccB B) (limitCylinderHom B) (limitCylinderHom_compatible B) n f

theorem directLimitToLocallyConstant_injective (B : ℕ) [NeZero B] :
    Function.Injective (directLimitToLocallyConstant B) := by
  rw [injective_iff_map_eq_zero]
  intro z
  induction z using DirectLimit.induction with
  | ih n f =>
      intro hz
      change directLimitToLocallyConstant B (directLimitOfB B n f) = 0 at hz
      rw [directLimitToLocallyConstant_of] at hz
      have hf0 : f = 0 := by
        ext w
        obtain ⟨x, hx⟩ := prefixLimitB_projection_surjective B n w
        have hzx := congrArg (fun g : LocallyConstant (↑(limit (prefixDiagramB B))) ℂ => g x) hz
        simpa [limitCylinderHom, hx] using hzx
      change directLimitOfB B n f = 0
      rw [hf0, map_zero]

private lemma cantorPrefix_eq_of_le {B m n : ℕ} (h : m ≤ n) {x y : CantorSpace B}
    (hxy : cantorPrefix B n x = cantorPrefix B n y) :
    cantorPrefix B m x = cantorPrefix B m y := by
  ext i
  exact congrArg Fin.val (congrFun hxy ⟨i.1, lt_of_lt_of_le i.2 h⟩)

theorem directLimitToLocallyConstant_surjective (B : ℕ) [NeZero B] :
    Function.Surjective (directLimitToLocallyConstant B) := by
  intro g
  let H := TopCat.homeoOfIso (prefixBoundaryLimitIsoB B)
  let g' : CantorSpace B → ℂ := fun x => g (H x)
  have hg'_lc : IsLocallyConstant g' := g.isLocallyConstant.comp_continuous H.continuous
  have hdepth : ∀ x : CantorSpace B, ∃ n : ℕ,
      ∀ y : CantorSpace B, cantorPrefix B n y = cantorPrefix B n x → g' y = g' x := by
    intro x
    have hopen : IsOpen (g' ⁻¹' {g' x}) := hg'_lc.isOpen_fiber (g' x)
    have hx : x ∈ g' ⁻¹' {g' x} := rfl
    rw [isOpen_pi_iff] at hopen
    obtain ⟨F, U, hU, hsub⟩ := hopen x hx
    obtain ⟨k, hk⟩ := Finset.bddAbove F
    refine ⟨k + 1, fun y hy => ?_⟩
    apply hsub
    intro i hiF
    have hilt : i < k + 1 := Nat.lt_succ_of_le (hk hiF)
    have hi_eq : y i = x i := congrFun hy ⟨i, hilt⟩
    rw [hi_eq]
    exact (hU i hiF).2
  choose n_of hn_of using hdepth
  have hcover : (Set.univ : Set (CantorSpace B)) ⊆
      ⋃ x : CantorSpace B, prefixCyl B (n_of x) (cantorPrefix B (n_of x) x) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, rfl⟩
  have hopen_cov : ∀ x : CantorSpace B,
      IsOpen (prefixCyl B (n_of x) (cantorPrefix B (n_of x) x)) :=
    fun x => (prefixCyl_isClopen B (n_of x) (cantorPrefix B (n_of x) x)).isOpen
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => prefixCyl B (n_of x) (cantorPrefix B (n_of x) x)) hopen_cov hcover
  let N : ℕ := s.sup n_of
  let f : DiagAlgB B N := fun w => g' (extendWordB B N w)
  refine ⟨directLimitOfB B N f, ?_⟩
  rw [directLimitToLocallyConstant_of]
  ext z
  let x : CantorSpace B := H.symm z
  have hx_mem : x ∈ ⋃ a ∈ s, prefixCyl B (n_of a) (cantorPrefix B (n_of a) a) :=
    hs (Set.mem_univ x)
  simp only [Set.mem_iUnion, exists_prop, mem_prefixCyl_iff] at hx_mem
  obtain ⟨a, ha_mem, ha_pref⟩ := hx_mem
  have ha_le : n_of a ≤ N := Finset.le_sup ha_mem
  let y : CantorSpace B := extendWordB B N (cantorPrefix B N x)
  have hy_prefN : cantorPrefix B N y = cantorPrefix B N x :=
    cantorPrefix_extendWordB B N (cantorPrefix B N x)
  have hy_pref_a : cantorPrefix B (n_of a) y = cantorPrefix B (n_of a) a :=
    (cantorPrefix_eq_of_le ha_le hy_prefN).trans ha_pref
  have hgx : g' x = g' a := hn_of a x ha_pref
  have hgy : g' y = g' a := hn_of a y hy_pref_a
  have hxz : H x = z := H.apply_symm_apply z
  calc
    limitCylinderHom B N f z
        = f ((limit.π (prefixDiagramB B) (Opposite.op N)).hom z) := rfl
    _ = f (cantorPrefix B N x) := by
        rw [prefixLimitB_projection_eq_cantorPrefix]
    _ = g' y := rfl
    _ = g' x := hgy.trans hgx.symm
    _ = g z := by simp [g', hxz]

/-- **Duality Ring Isomorphism (`varinjlim ↔ varprojlim`)**:
The algebraic direct limit of base-`B` finite-stage cylinder algebras is canonically
isomorphic as a ring to the algebra of locally-constant functions on the topological
inverse limit `limit (prefixDiagramB B)`. -/
def directLimitLocallyConstantEquiv (B : ℕ) [NeZero B] :
    DiagDirectLimitB B ≃+* LocallyConstant (↑(limit (prefixDiagramB B))) ℂ :=
  RingEquiv.ofBijective (directLimitToLocallyConstant B)
    ⟨directLimitToLocallyConstant_injective B, directLimitToLocallyConstant_surjective B⟩

section Base2Comparison

/-- Canonical equivalence `Bool ≃ Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.1 = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Stage-`n` ring isomorphism linking `UHFInductiveColimitBoundary.DiagAlg n` to `DiagAlgB 2 n`. -/
def diagAlgEquivBase2 (n : ℕ) : DiagAlg n ≃+* DiagAlgB 2 n where
  toFun f w := f (fun i => boolEquivFin2.symm (w i))
  invFun g w := g (fun i => boolEquivFin2 (w i))
  left_inv f := by ext w; simp
  right_inv g := by ext w; simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem diagAlgEquivBase2_comm_succ (n : ℕ) (f : DiagAlg n) :
    diagAlgEquivBase2 (n + 1) (diagEmbedSuccRingHom n f) =
      diagEmbedSuccB 2 n (diagAlgEquivBase2 n f) := by
  ext w
  rfl

/-- Homeomorphism between `UHFInductiveColimitBoundary.CantorBoundary` and `CantorSpace 2`. -/
def cantorBoundaryHomeoBase2 : CantorBoundary ≃ₜ CantorSpace 2 :=
  Homeomorph.piCongrRight fun _ => boolEquivFin2.toHomeomorphOfDiscrete

/-- Canonical `TopCat` isomorphism linking `UHFInductiveColimitBoundaryInverseLimit.prefixDiagram`
to `prefixDiagramB 2`. -/
def prefixLimitBase2Iso : limit prefixDiagram ≅ limit (prefixDiagramB 2) :=
  prefixBoundaryLimitIso.symm ≪≫
    { hom := { hom' := { toFun := cantorBoundaryHomeoBase2, continuous_toFun := cantorBoundaryHomeoBase2.continuous } }
      inv := { hom' := { toFun := cantorBoundaryHomeoBase2.symm, continuous_toFun := cantorBoundaryHomeoBase2.symm.continuous } }
      hom_inv_id := by
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro x
        exact cantorBoundaryHomeoBase2.symm_apply_apply x
      inv_hom_id := by
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro x
        exact cantorBoundaryHomeoBase2.apply_symm_apply x } ≪≫
    prefixBoundaryLimitIsoB 2

end Base2Comparison

end DirectInverseLimitDuality

end InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
