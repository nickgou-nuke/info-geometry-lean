/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.External.Virasoro.VirasoroCocycle
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
set_option autoImplicit false

/-!
# The algebraic half-density sea and its finite crossing trace

The carrier is the native finitely supported module `ℤ →₀ ℚ`. The mode `m`
sends `eₖ` to `(k - (m + 1) / 2) eₖ₋ₘ`, and `positiveProjection` keeps the
strictly positive modes. These operators represent the repository's Witt
bracket `[Lₘ,Lₙ] = (m-n)Lₘ₊ₙ`.

The projector commutator is supported on at most `|m|` input columns. This
is a bound, not an equality: the commutator for `m = 1` is zero. Compression
curvature has a finite diagonal, whose full finite sum is computed here.
Its coefficient is `+(m^3-m)/12`, with the sign determined by defining
curvature as `[PXP,PYP] - P[X,Y]P`.

`boundaryCocycleBilin` is constructed from the finite sum of the actual
curvature's diagonal entries. The identification with `virasoroCocycle`
comes after this computation. Ambient `LinearMap.trace ℚ Sea` is not used:
that definition is zero on this infinite-dimensional carrier.
-/

noncomputable section

open scoped BigOperators
open Module VirasoroProject

attribute [local instance 100] LieRing.ofAssociativeRing

namespace InfoGeometry.OperatorAlgebra.WittHalfDensitySea

/-- Algebraic Laurent modes, with finite support. -/
local notation "Sea" => (ℤ →₀ ℚ)

/-- The native single-vector basis of the algebraic sea. -/
def seaBasis : Basis ℤ ℚ Sea := Finsupp.basisSingleOne

theorem seaBasis_eq_single (k : ℤ) : seaBasis k = Finsupp.single k 1 := by
  exact congrFun (Finsupp.coe_basisSingleOne (R := ℚ) (ι := ℤ)) k

@[simp] theorem seaBasis_apply (k j : ℤ) :
    seaBasis k j = if k = j then 1 else 0 := by
  rw [seaBasis_eq_single]
  simp [Finsupp.single_apply]

/-- Half-density coefficient, over the explicit characteristic-zero field. -/
def modeCoefficient (m k : ℤ) : ℚ := (k : ℚ) - ((m : ℚ) + 1) / 2

/-- The genuine linear endomorphism representing a Witt generator. -/
def mode (m : ℤ) : Module.End ℚ Sea :=
  seaBasis.constr ℚ fun k => modeCoefficient m k • seaBasis (k - m)

@[simp] theorem mode_basis (m k : ℤ) :
    mode m (seaBasis k) = modeCoefficient m k • seaBasis (k - m) := by
  simp [mode]

theorem modeCoefficient_bracket (m n k : ℤ) :
    modeCoefficient n k * modeCoefficient m (k - n) -
      modeCoefficient m k * modeCoefficient n (k - m) =
        (m - n : ℚ) * modeCoefficient (m + n) k := by
  simp only [modeCoefficient, Int.cast_add, Int.cast_sub]
  ring

/-- The mode operators obey exactly the existing Witt sign convention. -/
theorem mode_bracket (m n : ℤ) :
    ⁅mode m, mode n⁆ = (m - n : ℚ) • mode (m + n) := by
  apply seaBasis.ext
  intro k
  have h₁ : k - n - m = k - (m + n) := by omega
  have h₂ : k - m - n = k - (m + n) := by omega
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    Module.End.mul_apply, mode_basis, map_smul, LinearMap.smul_apply,
    smul_smul, h₁, h₂, ← sub_smul]
  rw [modeCoefficient_bracket]

/-- Linear extension of the actual mode operators. -/
def actionLinear : WittAlgebra ℚ →ₗ[ℚ] Module.End ℚ Sea :=
  (WittAlgebra.lgen ℚ).constr ℚ mode

@[simp] theorem actionLinear_lgen (m : ℤ) :
    actionLinear (WittAlgebra.lgen ℚ m) = mode m := by
  simp [actionLinear]

theorem actionLinear_map_lie (X Y : WittAlgebra ℚ) :
    actionLinear ⁅X, Y⁆ = ⁅actionLinear X, actionLinear Y⁆ := by
  have h :
      (LieAlgebra.bracketHom ℚ (WittAlgebra ℚ)).compr₂ actionLinear =
        ((LieAlgebra.bracketHom ℚ (Module.End ℚ Sea)).compl₂ actionLinear).comp
          actionLinear := by
    apply LinearMap.ext_basis (WittAlgebra.lgen ℚ) (WittAlgebra.lgen ℚ)
    intro m n
    simp only [LinearMap.compr₂_apply, LieAlgebra.bracketHom_apply,
      LinearMap.comp_apply, LinearMap.compl₂_apply,
      WittAlgebra.bracket_lgen_lgen, map_smul, actionLinear_lgen, mode_bracket]
  exact LinearMap.congr_fun₂ h X Y

/-- A native Lie algebra homomorphism, with its bracket law proved on the basis. -/
def representation : WittAlgebra ℚ →ₗ⁅ℚ⁆ Module.End ℚ Sea where
  toLinearMap := actionLinear
  map_lie' := by
    intro X Y
    exact actionLinear_map_lie X Y

@[simp] theorem representation_lgen (m : ℤ) :
    representation (WittAlgebra.lgen ℚ m) = mode m := actionLinear_lgen m

/-- The scalar characteristic function of the positive algebraic sea. -/
def cut (k : ℤ) : ℚ := if 0 < k then 1 else 0

/-- The idempotent retaining exactly `k ≥ 1`. -/
def positiveProjection : Module.End ℚ Sea :=
  seaBasis.constr ℚ fun k => cut k • seaBasis k

@[simp] theorem positiveProjection_basis (k : ℤ) :
    positiveProjection (seaBasis k) = cut k • seaBasis k := by
  simp [positiveProjection]

theorem positiveProjection_idempotent :
    positiveProjection * positiveProjection = positiveProjection := by
  apply seaBasis.ext
  intro k
  simp only [Module.End.mul_apply, positiveProjection_basis, map_smul, smul_smul]
  by_cases hk : 0 < k <;> simp [cut, hk]

/-- All input columns on which mode `m` can cross the cut. -/
def crossingInputs (m : ℤ) : Finset ℤ :=
  if 0 ≤ m then Finset.Icc 1 m else Finset.Icc (m + 1) 0

theorem crossingInputs_card (m : ℤ) : (crossingInputs m).card = m.natAbs := by
  unfold crossingInputs
  split_ifs with hm
  · rw [Int.card_Icc, show m + 1 - 1 = m by omega]
    have hcast : (m.toNat : ℤ) = (m.natAbs : ℤ) := by
      rw [Int.toNat_of_nonneg hm, Int.natAbs_of_nonneg hm]
    exact_mod_cast hcast
  · rw [Int.card_Icc, show 0 + 1 - (m + 1) = -m by omega]
    have hneg : 0 ≤ -m := by omega
    have hcast : ((-m).toNat : ℤ) = (m.natAbs : ℤ) := by
      rw [Int.toNat_of_nonneg hneg, ← Int.natAbs_neg, Int.natAbs_of_nonneg hneg]
    exact_mod_cast hcast

theorem projection_mode_bracket_basis (m k : ℤ) :
    ⁅positiveProjection, mode m⁆ (seaBasis k) =
      (modeCoefficient m k * (cut (k - m) - cut k)) • seaBasis (k - m) := by
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    Module.End.mul_apply, mode_basis, positiveProjection_basis, map_smul, smul_smul]
  rw [← sub_smul]
  congr 1
  ring

theorem cut_eq_of_not_mem_crossingInputs (m k : ℤ)
    (hk : k ∉ crossingInputs m) : cut (k - m) = cut k := by
  unfold crossingInputs at hk
  split_ifs at hk with hm
  · have hk' : k ≤ 0 ∨ m < k := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      omega
    rcases hk' with hk0 | hmk
    · have hmk' : ¬ m < k := by omega
      simp [cut, hk0, hmk']
    · have hkm : 0 < k - m := by omega
      have hkpos : 0 < k := by omega
      simp [cut, hkpos]
      omega
  · have hk' : k ≤ m ∨ 0 < k := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      omega
    rcases hk' with hkm | hkpos
    · have hdiff : ¬ 0 < k - m := by omega
      have hk0 : ¬ 0 < k := by omega
      simp [cut, hk0]
      omega
    · have hdiff : 0 < k - m := by omega
      simp [cut, hkpos]
      omega

/-- The crossing commutator has finitely many nonzero input columns. -/
theorem projection_mode_bracket_basis_of_not_mem (m k : ℤ)
    (hk : k ∉ crossingInputs m) :
    ⁅positiveProjection, mode m⁆ (seaBasis k) = 0 := by
  rw [projection_mode_bracket_basis, cut_eq_of_not_mem_crossingInputs m k hk]
  simp

/-- An exact finite-column expansion, suitable for pairing with finite-rank trace. -/
theorem operator_eq_sum_of_basis_vanish (T : Module.End ℚ Sea) (s : Finset ℤ)
    (hT : ∀ k ∉ s, T (seaBasis k) = 0) :
    T = ∑ k ∈ s, (Finsupp.lapply k : Sea →ₗ[ℚ] ℚ).smulRight (T (seaBasis k)) := by
  classical
  apply seaBasis.ext
  intro j
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, Finsupp.lapply_apply,
    seaBasis_apply]
  by_cases hj : j ∈ s
  · simp [hj]
  · simp [hj, hT j hj]

theorem projection_mode_bracket_eq_sum (m : ℤ) :
    ⁅positiveProjection, mode m⁆ =
      ∑ k ∈ crossingInputs m,
        (Finsupp.lapply k : Sea →ₗ[ℚ] ℚ).smulRight
          (⁅positiveProjection, mode m⁆ (seaBasis k)) :=
  operator_eq_sum_of_basis_vanish _ _ (projection_mode_bracket_basis_of_not_mem m)

/-- A finite family of possible output vectors of the crossing commutator. -/
def crossingOutputs (m : ℤ) : Finset Sea :=
  (crossingInputs m).image fun k => seaBasis (k - m)

theorem projection_mode_bracket_range_le (m : ℤ) :
    LinearMap.range ⁅positiveProjection, mode m⁆ ≤
      Submodule.span ℚ (crossingOutputs m : Set Sea) := by
  rw [← seaBasis.constr_self ℚ (⁅positiveProjection, mode m⁆), seaBasis.constr_range]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  change ⁅positiveProjection, mode m⁆ (seaBasis k) ∈ _
  by_cases hk : k ∈ crossingInputs m
  · rw [projection_mode_bracket_basis]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  · rw [projection_mode_bracket_basis_of_not_mem m k hk]
    exact Submodule.zero_mem _

theorem projection_mode_bracket_finiteRank (m : ℤ) :
    FiniteDimensional ℚ (LinearMap.range ⁅positiveProjection, mode m⁆) :=
  Submodule.finiteDimensional_of_le (projection_mode_bracket_range_le m)

/-- The rank is bounded by the number of crossing columns. -/
theorem projection_mode_bracket_finrank_le (m : ℤ) :
    Module.finrank ℚ (LinearMap.range ⁅positiveProjection, mode m⁆) ≤ m.natAbs := by
  calc
    Module.finrank ℚ (LinearMap.range ⁅positiveProjection, mode m⁆) ≤
        Module.finrank ℚ (Submodule.span ℚ (crossingOutputs m : Set Sea)) :=
      Submodule.finrank_mono (projection_mode_bracket_range_le m)
    _ ≤ (crossingOutputs m).card := finrank_span_finset_le_card _
    _ ≤ (crossingInputs m).card := Finset.card_image_le
    _ = m.natAbs := crossingInputs_card m

/-- The only possible crossing column of `L₁` has coefficient zero. -/
theorem projection_mode_one_bracket_eq_zero :
    ⁅positiveProjection, mode 1⁆ = 0 := by
  apply seaBasis.ext
  intro k
  by_cases hk : k = 1
  · subst k
    simp [projection_mode_bracket_basis, modeCoefficient]
  · have hnot : k ∉ crossingInputs 1 := by
      simp only [crossingInputs, show (0 : ℤ) ≤ 1 by omega, if_pos,
        Finset.mem_Icc]
      omega
    simpa using projection_mode_bracket_basis_of_not_mem 1 k hnot

/-- A finite input window for the crossing of an arbitrary Witt element. -/
def representationCrossingInputs (X : WittAlgebra ℚ) : Finset ℤ :=
  ((WittAlgebra.lgen ℚ).repr X).support.biUnion crossingInputs

theorem projection_representation_bracket_expansion (X : WittAlgebra ℚ) :
    ⁅positiveProjection, representation X⁆ =
      ∑ m ∈ ((WittAlgebra.lgen ℚ).repr X).support,
        (WittAlgebra.lgen ℚ).repr X m • ⁅positiveProjection, mode m⁆ := by
  let L : WittAlgebra ℚ →ₗ[ℚ] Module.End ℚ Sea :=
    (LieAlgebra.bracketHom ℚ (Module.End ℚ Sea) positiveProjection).comp actionLinear
  have hL : L = (WittAlgebra.lgen ℚ).constr ℚ
      (fun m => ⁅positiveProjection, mode m⁆) := by
    apply (WittAlgebra.lgen ℚ).ext
    intro m
    simp [L]
  change L X = _
  rw [hL, Basis.constr_apply]
  rfl

/-- Every Witt element, not only an individual generator, has finite crossing. -/
theorem projection_representation_bracket_basis_of_not_mem
    (X : WittAlgebra ℚ) (k : ℤ) (hk : k ∉ representationCrossingInputs X) :
    ⁅positiveProjection, representation X⁆ (seaBasis k) = 0 := by
  rw [projection_representation_bracket_expansion, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro m hm
  have hkm : k ∉ crossingInputs m := by
    intro h
    apply hk
    exact Finset.mem_biUnion.mpr ⟨m, hm, h⟩
  simp only [LinearMap.smul_apply,
    projection_mode_bracket_basis_of_not_mem m k hkm, smul_zero]

/-- Explicit rank-one decomposition for pairing arbitrary Witt elements
with the general finite-rank-operator trace. -/
theorem projection_representation_bracket_eq_sum (X : WittAlgebra ℚ) :
    ⁅positiveProjection, representation X⁆ =
      ∑ k ∈ representationCrossingInputs X,
        (Finsupp.lapply k : Sea →ₗ[ℚ] ℚ).smulRight
          (⁅positiveProjection, representation X⁆ (seaBasis k)) :=
  operator_eq_sum_of_basis_vanish _ _
    (projection_representation_bracket_basis_of_not_mem X)

/-- Compression of one actual mode by the positive projection. -/
def compressedMode (m : ℤ) : Module.End ℚ Sea :=
  positiveProjection * mode m * positiveProjection

def compressedCoefficient (m k : ℤ) : ℚ :=
  cut k * cut (k - m) * modeCoefficient m k

@[simp] theorem compressedMode_basis (m k : ℤ) :
    compressedMode m (seaBasis k) =
      compressedCoefficient m k • seaBasis (k - m) := by
  simp only [compressedMode, Module.End.mul_apply, positiveProjection_basis,
    mode_basis, map_smul, smul_smul, compressedCoefficient]
  congr 1
  ring

/-- `[Pρ(Lₘ)P,Pρ(Lₙ)P] - Pρ([Lₘ,Lₙ])P`, with no assumed cocycle law. -/
def modeCurvature (m n : ℤ) : Module.End ℚ Sea :=
  ⁅compressedMode m, compressedMode n⁆ - (m - n : ℚ) • compressedMode (m + n)

theorem modeCurvature_eq_compression_defect (m n : ℤ) :
    modeCurvature m n =
      ⁅positiveProjection * mode m * positiveProjection,
        positiveProjection * mode n * positiveProjection⁆ -
          positiveProjection * ⁅mode m, mode n⁆ * positiveProjection := by
  rw [mode_bracket]
  simp only [modeCurvature, compressedMode, mul_smul_comm, smul_mul_assoc]

def curvatureCoefficient (m n k : ℤ) : ℚ :=
  compressedCoefficient n k * compressedCoefficient m (k - n) -
    compressedCoefficient m k * compressedCoefficient n (k - m) -
      (m - n : ℚ) * compressedCoefficient (m + n) k

theorem modeCurvature_basis (m n k : ℤ) :
    modeCurvature m n (seaBasis k) =
      curvatureCoefficient m n k • seaBasis (k - m - n) := by
  have h₁ : k - n - m = k - m - n := by omega
  have h₂ : k - (m + n) = k - m - n := by omega
  simp only [modeCurvature, LieRing.of_associative_ring_bracket,
    LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    compressedMode_basis, map_smul, smul_smul, h₁, h₂, ← sub_smul]
  rfl

theorem modeCurvature_swap (m n : ℤ) : modeCurvature n m = -modeCurvature m n := by
  have h : (n - m : ℚ) = -(m - n : ℚ) := by ring
  simp only [modeCurvature, LieRing.of_associative_ring_bracket, h,
    add_comm n m, neg_smul]
  module

/-- Off the opposite-mode diagonal, every matrix diagonal entry is zero. -/
theorem modeCurvature_diagonal_eq_zero (m n k : ℤ) (hmn : m + n ≠ 0) :
    modeCurvature m n (seaBasis k) k = 0 := by
  have hshift : k - m - n ≠ k := fun heq => hmn (by omega)
  rw [modeCurvature_basis]
  simp [Finsupp.smul_apply, seaBasis_apply, hshift]

/-- For a nonnegative lowering mode, the opposite-mode curvature consists
exactly of the finitely many positive crossing squares. -/
theorem modeCurvature_nonneg_opposite_basis (m k : ℤ) (hm : 0 ≤ m) :
    modeCurvature m (-m) (seaBasis k) =
      if 0 < k ∧ k ≤ m then (modeCoefficient m k) ^ 2 • seaBasis k else 0 := by
  rw [modeCurvature_basis]
  have hs : k - m - -m = k := by omega
  rw [hs]
  by_cases hk : 0 < k
  · have hkp : 0 < k + m := add_pos_of_pos_of_nonneg hk hm
    by_cases hkm : k ≤ m
    · have hmk : ¬ m < k := by omega
      rw [if_pos ⟨hk, hkm⟩]
      congr 1
      simp [curvatureCoefficient, compressedCoefficient, cut, hk, hkp,
        hmk, modeCoefficient, sub_neg_eq_add, add_sub_cancel_right]
      ring
    · have hmk : m < k := by omega
      rw [if_neg (by omega)]
      have hzero : curvatureCoefficient m (-m) k = 0 := by
        simp [curvatureCoefficient, compressedCoefficient, cut, hk, hkp, hmk,
          modeCoefficient, sub_neg_eq_add, add_sub_cancel_right]
        ring
      rw [hzero, zero_smul]
  · rw [if_neg (by omega)]
    have hzero : curvatureCoefficient m (-m) k = 0 := by
      simp [curvatureCoefficient, compressedCoefficient, cut, hk]
    rw [hzero, zero_smul]

/-- The complete finite window containing the diagonal support. -/
def diagonalWindow (m : ℤ) : Finset ℤ := Finset.Icc 1 |m|

/-- A finite sum of diagonal entries of the actual compressed mode curvature. -/
def modeTrace (m n : ℤ) : ℚ :=
  ∑ k ∈ diagonalWindow m, modeCurvature m n (seaBasis k) k

theorem modeTrace_eq_zero (m n : ℤ) (hmn : m + n ≠ 0) : modeTrace m n = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  exact modeCurvature_diagonal_eq_zero m n k hmn

theorem modeTrace_neg_opposite (m : ℤ) : modeTrace (-m) m = -modeTrace m (-m) := by
  simp only [modeTrace, diagonalWindow, abs_neg, modeCurvature_swap m (-m),
    LinearMap.neg_apply, Finsupp.neg_apply, Finset.sum_neg_distrib]

private theorem sum_range_cast (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem sum_range_cast_sq (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℚ) ^ 2) =
      (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

/-- The finite crossing-square calculation, independent of Lie cohomology. -/
theorem halfDensity_square_sum (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k : ℚ) + 1 - ((n : ℚ) + 1) / 2) ^ 2) =
      ((n : ℚ) ^ 3 - (n : ℚ)) / 12 := by
  calc
    (∑ k ∈ Finset.range n, ((k : ℚ) + 1 - ((n : ℚ) + 1) / 2) ^ 2) =
        ∑ k ∈ Finset.range n,
          ((k : ℚ) ^ 2 + (1 - (n : ℚ)) * (k : ℚ) + ((n : ℚ) - 1) ^ 2 / 4) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ((n : ℚ) ^ 3 - (n : ℚ)) / 12 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_range_cast, sum_range_cast_sq, Finset.sum_const, Finset.card_range]
      simp only [nsmul_eq_mul]
      ring

theorem modeTrace_nat_neg (m : ℕ) :
    modeTrace (m : ℤ) (-(m : ℤ)) = ((m : ℚ) ^ 3 - (m : ℚ)) / 12 := by
  have hsum : modeTrace (m : ℤ) (-(m : ℤ)) =
      ∑ k ∈ Finset.Icc (1 : ℤ) (m : ℤ), modeCoefficient (m : ℤ) k ^ 2 := by
    unfold modeTrace diagonalWindow
    rw [abs_of_nonneg (Int.natCast_nonneg m)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : 0 < k ∧ k ≤ (m : ℤ) := by
      simp only [Finset.mem_Icc] at hk
      omega
    rw [modeCurvature_nonneg_opposite_basis _ _ (Int.natCast_nonneg m), if_pos hk']
    simp
  rw [hsum, Int.Icc_eq_finset_map]
  simp only [add_sub_cancel_right, Int.toNat_natCast, Finset.sum_map]
  convert halfDensity_square_sum m using 1
  apply Finset.sum_congr rfl
  intro k _
  change (((1 + (k : ℤ) : ℤ) : ℚ) - (((m : ℤ) : ℚ) + 1) / 2) ^ 2 = _
  push_cast
  ring

theorem modeTrace_opposite (m : ℤ) :
    modeTrace m (-m) = ((m : ℚ) ^ 3 - (m : ℚ)) / 12 := by
  by_cases hm : 0 ≤ m
  · let p : ℕ := m.toNat
    have hp : (p : ℤ) = m := Int.toNat_of_nonneg hm
    rw [← hp, modeTrace_nat_neg]
    norm_cast
  · let p : ℕ := (-m).toNat
    have hp : (p : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have hm' : m = -(p : ℤ) := by omega
    rw [hm', neg_neg, modeTrace_neg_opposite, modeTrace_nat_neg]
    push_cast
    ring

/-- Every omitted diagonal entry is zero: the preceding sum is the full
finite diagonal trace, not an arbitrary cutoff or a regularization. -/
theorem modeCurvature_diagonal_of_not_mem (m n k : ℤ)
    (hk : k ∉ diagonalWindow m) : modeCurvature m n (seaBasis k) k = 0 := by
  by_cases hmn : m + n = 0
  · have hn : n = -m := by omega
    subst n
    by_cases hm : 0 ≤ m
    · have hnot : ¬(0 < k ∧ k ≤ m) := by
        intro h
        apply hk
        simp only [diagonalWindow, abs_of_nonneg hm, Finset.mem_Icc]
        omega
      rw [modeCurvature_nonneg_opposite_basis m k hm, if_neg hnot]
      rfl
    · have hneg : 0 ≤ -m := by omega
      have hnot : ¬(0 < k ∧ k ≤ -m) := by
        intro h
        apply hk
        simp only [diagonalWindow, abs_of_neg (by omega : m < 0), Finset.mem_Icc]
        omega
      have hswap : modeCurvature m (-m) = -modeCurvature (-m) m :=
        modeCurvature_swap (-m) m
      have hzero : modeCurvature (-m) m (seaBasis k) = 0 := by
        simpa only [neg_neg, if_neg hnot] using
          modeCurvature_nonneg_opposite_basis (-m) k hneg
      rw [hswap, LinearMap.neg_apply, hzero]
      simp
  · exact modeCurvature_diagonal_eq_zero m n k hmn

/-- The computed finite trace has the Virasoro coefficient with positive sign. -/
theorem modeTrace_formula (m n : ℤ) :
    modeTrace m n = if m + n = 0 then ((m : ℚ) ^ 3 - (m : ℚ)) / 12 else 0 := by
  by_cases hmn : m + n = 0
  · have hn : n = -m := by omega
    rw [if_pos hmn, hn, modeTrace_opposite]
  · rw [if_neg hmn, modeTrace_eq_zero m n hmn]

/-- Bilinear extension of the actual finite crossing trace coefficients. -/
def boundaryCocycleBilin : WittAlgebra ℚ →ₗ[ℚ] WittAlgebra ℚ →ₗ[ℚ] ℚ :=
  (WittAlgebra.lgen ℚ).constr ℚ fun m =>
    (WittAlgebra.lgen ℚ).constr ℚ fun n => modeTrace m n

@[simp] theorem boundaryCocycleBilin_lgen (m n : ℤ) :
    boundaryCocycleBilin (WittAlgebra.lgen ℚ m) (WittAlgebra.lgen ℚ n) =
      modeTrace m n := by
  simp [boundaryCocycleBilin]

theorem boundaryCocycleBilin_eq_virasoro :
    boundaryCocycleBilin = WittAlgebra.virasoroCocycleBilin ℚ := by
  apply LinearMap.ext_basis (WittAlgebra.lgen ℚ) (WittAlgebra.lgen ℚ)
  intro m n
  rw [boundaryCocycleBilin_lgen, modeTrace_formula,
    WittAlgebra.virasoroCocycleBilin_apply_lgen_lgen]

/-- The cocycle law follows from the proved computation; it is not an input. -/
def boundaryCocycle : LieTwoCocycle ℚ (WittAlgebra ℚ) ℚ where
  toBilin := boundaryCocycleBilin
  self' X := by
    rw [boundaryCocycleBilin_eq_virasoro]
    exact (WittAlgebra.virasoroCocycle ℚ).self' X
  leibniz' X Y Z := by
    rw [boundaryCocycleBilin_eq_virasoro]
    exact (WittAlgebra.virasoroCocycle ℚ).leibniz' X Y Z

theorem boundaryCocycle_eq_virasoro :
    boundaryCocycle = WittAlgebra.virasoroCocycle ℚ := by
  apply LieTwoCocycle.ext
  exact boundaryCocycleBilin_eq_virasoro

/-- Nontriviality is transferred only after identifying the computed cochain. -/
theorem boundaryCocycle_class_ne_zero : boundaryCocycle.cohomologyClass ≠ 0 := by
  rw [boundaryCocycle_eq_virasoro]
  exact WittAlgebra.cohomologyClass_virasoroCocycle_ne_zero ℚ

end InfoGeometry.OperatorAlgebra.WittHalfDensitySea

#print axioms InfoGeometry.OperatorAlgebra.WittHalfDensitySea.projection_mode_bracket_finiteRank
#print axioms InfoGeometry.OperatorAlgebra.WittHalfDensitySea.boundaryCocycle_class_ne_zero
