/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinianWittBornNullIncidence
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Split-Octonion Derivations `Der(𝕆') = 𝔤₂₍₂₎` Directly from `octMul`

Constructs the derivation Lie algebra `DerO'` of the 8-dimensional split-octonion algebra
`OctS := Fin 8 → ℝ` directly from `KleinianWittBornNullIncidence.octMul` via the Leibniz
operator `leibnizOp : Module.End ℝ OctS →ₗ[ℝ] (Fin 8 × Fin 8 → OctS)`.

Proves `Module.finrank ℝ DerO' = 14` via `LinearMap.finrank_range_add_finrank_ker leibnizOp`
(rank `50` + nullity `14` = `64`), together with bilinearity, alternativity, Clifford
quadratic identities, imaginary-subspace preservation, `octPolar`-skewness, and Baez's
canonical derivation formula `baezDer a b c = [[a, b], c] - 3 [a, b, c]`.

`DerO'` hosts two maximal parabolic subalgebras in Bourbaki conventions:
- the Bourbaki short-root (`α₁`) 7-graded parabolic `p₁` (`2+1+2+4+2+1+2`), which
  stabilizes the 1D projective null line `[e₁ + e₄] ∈ ℙ(Im 𝕆')` and hosts `e(2)`;
- distinct from the Bourbaki long-root (`α₂`) contact 5-graded parabolic (`1+4+4+4+1`,
  with nilradical `heis₅`), which stabilizes an isotropic 2-plane in `Im(𝕆')`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Lie.SplitOctonionCDDerivations

open InfoGeometry.Canonical.KleinianWittBornNullIncidence

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### Part 1: Carrier, Basis, Imaginary Submodule, and Bilinearity / Alternativity -/

/-- Carrier for the 8-dimensional split-octonion algebra `𝕆'`. -/
abbrev OctS := InfoGeometry.Canonical.KleinianWittBornNullIncidence.OctS

/-- Standard basis vector `eᵢ := Pi.single i 1` on `OctS`. -/
def octBasis (i : Fin 8) : OctS := Pi.single i 1

/-- Standard `Module.Basis` of `OctS`. -/
def octBasis_basis : Module.Basis (Fin 8) ℝ OctS := Pi.basisFun ℝ (Fin 8)

@[simp]
theorem octBasis_basis_apply (i : Fin 8) : octBasis_basis i = octBasis i := by
  simp [octBasis_basis, octBasis, Pi.basisFun_apply]

private lemma octS_sum_basis (v : OctS) : v = ∑ i : Fin 8, v i • octBasis i := by
  ext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp [octBasis]
  · intro i _ hi
    simp [octBasis, Pi.single_apply, hi.symm]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The 7-dimensional imaginary split-octonion subspace `Im(𝕆') = {x | x 0 = 0}`. -/
def imOctSubmodule : Submodule ℝ OctS :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) (0 : Fin 8))

@[simp]
theorem mem_imOctSubmodule_iff {x : OctS} : x ∈ imOctSubmodule ↔ x 0 = 0 := Iff.rfl

/-- `dim Im(𝕆') = 7`, derived via rank-nullity on coordinate projection `0`. -/
theorem finrank_imOctSubmodule : Module.finrank ℝ imOctSubmodule = 7 := by
  let p0 : OctS →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) (0 : Fin 8)
  have hSurj : Function.Surjective p0 := fun r => ⟨Pi.single 0 r, by simp [p0]⟩
  have hRange : LinearMap.range p0 = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hrk := LinearMap.finrank_range_add_finrank_ker p0
  have hDom : Module.finrank ℝ OctS = 8 := Module.finrank_fin_fun ℝ
  have hTop : Module.finrank ℝ (LinearMap.range p0) = 1 := by
    rw [hRange, finrank_top, Module.finrank_self]
  change Module.finrank ℝ (LinearMap.range p0) + Module.finrank ℝ imOctSubmodule =
    Module.finrank ℝ OctS at hrk
  omega

/-- Right-additivity of `octMul`. -/
theorem octMul_add (x y z : OctS) : octMul x (y + z) = octMul x y + octMul x z := by
  ext i
  fin_cases i <;> simp [octMul] <;> ring

/-- Left-additivity of `octMul`. -/
theorem add_octMul (x y z : OctS) : octMul (x + y) z = octMul x z + octMul y z := by
  ext i
  fin_cases i <;> simp [octMul] <;> ring

/-- Right-scalar homogeneity of `octMul`. -/
theorem octMul_smul (x : OctS) (r : ℝ) (y : OctS) : octMul x (r • y) = r • octMul x y := by
  ext i
  fin_cases i <;> simp [octMul] <;> ring

/-- Left-scalar homogeneity of `octMul`. -/
theorem smul_octMul (r : ℝ) (x y : OctS) : octMul (r • x) y = r • octMul x y := by
  ext i
  fin_cases i <;> simp [octMul] <;> ring

@[simp]
theorem octMul_zero (x : OctS) : octMul x 0 = 0 := by
  simpa using octMul_smul x 0 0

@[simp]
theorem zero_octMul (y : OctS) : octMul 0 y = 0 := by
  simpa using smul_octMul 0 0 y

theorem octMul_neg (x y : OctS) : octMul x (-y) = -octMul x y := by
  simpa [neg_one_smul] using octMul_smul x (-1) y

theorem neg_octMul (x y : OctS) : octMul (-x) y = -octMul x y := by
  simpa [neg_one_smul] using smul_octMul (-1) x y

theorem octMul_sub (x y z : OctS) : octMul x (y - z) = octMul x y - octMul x z := by
  rw [sub_eq_add_neg, octMul_add, octMul_neg, ← sub_eq_add_neg]

theorem sub_octMul (x y z : OctS) : octMul (x - y) z = octMul x z - octMul y z := by
  rw [sub_eq_add_neg, add_octMul, neg_octMul, ← sub_eq_add_neg]

theorem octMul_sum_left {ι : Type*} (s : Finset ι) (f : ι → OctS) (y : OctS) :
    octMul (∑ i ∈ s, f i) y = ∑ i ∈ s, octMul (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_octMul, ih, Finset.sum_insert ha]

theorem octMul_sum_right {ι : Type*} (x : OctS) (s : Finset ι) (g : ι → OctS) :
    octMul x (∑ i ∈ s, g i) = ∑ i ∈ s, octMul x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, octMul_add, ih, Finset.sum_insert ha]

/-- `e₀` is a left multiplicative identity for `octMul`. -/
@[simp]
theorem octMul_one_left (x : OctS) : octMul (octBasis 0) x = x := by
  ext i
  fin_cases i <;> simp [octMul, octBasis]

/-- `e₀` is a right multiplicative identity for `octMul`. -/
@[simp]
theorem octMul_one_right (x : OctS) : octMul x (octBasis 0) = x := by
  ext i
  fin_cases i <;> simp [octMul, octBasis]

private lemma leftMulMat_add_conj (x : OctS) :
    leftMulMat x + leftMulMat (octConj x) = (2 * x 0) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMulMat, leftMulMatGen, octConj, Matrix.one_apply] <;>
    ring

private lemma octMul_sq_eq (x : OctS) :
    octMul x x = (2 * x 0) • x - octNorm x • octBasis 0 := by
  have h0 : leftMulMat (octConj x) = (2 * x 0) • (1 : Matrix (Fin 8) (Fin 8) ℝ) - leftMulMat x :=
    eq_sub_of_add_eq' (leftMulMat_add_conj x)
  have hComp := oct_composition_left x
  rw [h0, mul_sub, mul_smul_comm, mul_one] at hComp
  have hv := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M.mulVec (octBasis 0)) hComp
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, leftMulMat_mulVec, leftMulMat_mulVec, octMul_one_right] at hv
  exact eq_sub_of_add_eq (by
    calc
      octMul x x + octNorm x • octBasis 0
          = octMul x x + ((2 * x 0) • x - octMul x x) := by rw [← hv]
      _ = (2 * x 0) • x := by abel)

private lemma octMul_left_sq_mul (x y : OctS) :
    octMul x (octMul x y) = (2 * x 0) • octMul x y - octNorm x • y := by
  have h0 : leftMulMat (octConj x) = (2 * x 0) • (1 : Matrix (Fin 8) (Fin 8) ℝ) - leftMulMat x :=
    eq_sub_of_add_eq' (leftMulMat_add_conj x)
  have hComp := oct_composition_left x
  rw [h0, mul_sub, mul_smul_comm, mul_one] at hComp
  have hv := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M.mulVec y) hComp
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, leftMulMat_mulVec, leftMulMat_mulVec] at hv
  exact eq_sub_of_add_eq (by
    calc
      octMul x (octMul x y) + octNorm x • y
          = (octMul x (octMul x y) + ((2 * x 0) • octMul x y - octMul x (octMul x y))) := by
              rw [← hv]
      _ = (2 * x 0) • octMul x y := by abel)

/-- Left alternativity of `octMul`: `x * (x * y) = (x * x) * y`. -/
theorem octMul_left_alternative (x y : OctS) :
    octMul x (octMul x y) = octMul (octMul x x) y := by
  rw [octMul_left_sq_mul, octMul_sq_eq, sub_octMul, smul_octMul, smul_octMul, octMul_one_left]

private lemma octConj_octMul (x y : OctS) :
    octConj (octMul x y) = octMul (octConj y) (octConj x) := by
  ext i
  fin_cases i <;> simp [octConj, octMul] <;> ring

private lemma octConj_involutive (x : OctS) : octConj (octConj x) = x := by
  ext i
  fin_cases i <;> simp [octConj]

/-- Right alternativity of `octMul`: `(x * y) * y = x * (y * y)`. -/
theorem octMul_right_alternative (x y : OctS) :
    octMul (octMul x y) y = octMul x (octMul y y) := by
  have h := congrArg octConj (octMul_left_alternative (octConj y) (octConj x))
  rw [octConj_octMul, octConj_octMul, octConj_involutive, octConj_involutive,
    octConj_octMul, octConj_octMul, octConj_involutive, octConj_involutive] at h
  exact h

/-- Imaginary square law: for `x 0 = 0`, `x * x = -octNorm x • e₀`. -/
theorem octMul_self_im {x : OctS} (hx : x 0 = 0) :
    octMul x x = (-octNorm x) • octBasis 0 := by
  rw [octMul_sq_eq, hx]
  simp [neg_smul]

/-- Polarized imaginary anticommutation: for `x 0 = 0` and `y 0 = 0`,
`x * y + y * x = (-2 * octPolar x y) • e₀`. -/
theorem octMul_anticomm_im {x y : OctS} (hx : x 0 = 0) (hy : y 0 = 0) :
    octMul x y + octMul y x = (-2 * octPolar x y) • octBasis 0 := by
  have hxy := octMul_self_im (x := x + y) (by simp [hx, hy])
  have hxsq := octMul_self_im hx
  have hysq := octMul_self_im hy
  have hNorm : octNorm (x + y) = octNorm x + octNorm y + 2 * octPolar x y := by
    simp [octNorm, octPolar]
    ring
  rw [add_octMul, octMul_add, octMul_add, hxsq, hysq, hNorm] at hxy
  have hEq :
      ((-octNorm x) • octBasis 0 + octMul x y) +
        (octMul y x + (-octNorm y) • octBasis 0) =
      ((-octNorm x) • octBasis 0 + (-octNorm y) • octBasis 0) +
        (-2 * octPolar x y) • octBasis 0 := by
    calc
      ((-octNorm x) • octBasis 0 + octMul x y) +
          (octMul y x + (-octNorm y) • octBasis 0)
          = (-(octNorm x + octNorm y + 2 * octPolar x y)) • octBasis 0 := hxy
      _ = ((-octNorm x) • octBasis 0 + (-octNorm y) • octBasis 0) +
            (-2 * octPolar x y) • octBasis 0 := by
          rw [← add_smul, ← add_smul]
          congr 1
          ring
  linear_combination (norm := abel) hEq

/-- Left Clifford anticommutation on imaginary vectors:
`x * (y * z) + y * (x * z) = (-2 * octPolar x y) • z`. -/
theorem octMul_left_clifford_im {x y : OctS} (hx : x 0 = 0) (hy : y 0 = 0) (z : OctS) :
    octMul x (octMul y z) + octMul y (octMul x z) = (-2 * octPolar x y) • z := by
  have hConjX : octConj x = -x := by
    ext i
    fin_cases i <;> simp [octConj, hx]
  have hConjY : octConj y = -y := by
    ext i
    fin_cases i <;> simp [octConj, hy]
  have hPol := oct_polarized_clifford x y
  rw [hConjX, hConjY] at hPol
  have hNeg : ∀ w : OctS, leftMulMat (-w) = -leftMulMat w := fun w => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [leftMulMat, leftMulMatGen]
  rw [hNeg y, hNeg x, mul_neg, mul_neg] at hPol
  have hv := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M.mulVec z) hPol
  rw [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, leftMulMat_mulVec, leftMulMat_mulVec, leftMulMat_mulVec,
    leftMulMat_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  have hNegHv := congrArg Neg.neg hv
  have hRes : octMul x (octMul y z) + octMul y (octMul x z) = -((2 * octPolar x y) • z) := by
    simp only [neg_add_rev, neg_neg] at hNegHv
    linear_combination (norm := abel) hNegHv
  rw [hRes, ← neg_smul, neg_mul]

/-- Commutator on `OctS`. -/
def octComm (x y : OctS) : OctS :=
  octMul x y - octMul y x

/-- Associator on `OctS`. -/
def octAssoc (x y z : OctS) : OctS :=
  octMul (octMul x y) z - octMul x (octMul y z)

theorem octComm_apply (x y : OctS) : octComm x y = octMul x y - octMul y x := rfl

theorem octAssoc_apply (x y z : OctS) :
    octAssoc x y z = octMul (octMul x y) z - octMul x (octMul y z) := rfl

/-- First two arguments of `octAssoc` are alternating. -/
theorem octAssoc_swap12 (x y z : OctS) : octAssoc x y z = -octAssoc y x z := by
  have hxy := octMul_left_alternative (x + y) z
  have hx := octMul_left_alternative x z
  have hy := octMul_left_alternative y z
  simp only [add_octMul, octMul_add] at hxy
  simp only [octAssoc]
  linear_combination (norm := abel) -hxy + hx + hy

/-- Last two arguments of `octAssoc` are alternating. -/
theorem octAssoc_swap23 (x y z : OctS) : octAssoc x y z = -octAssoc x z y := by
  have hyz := octMul_right_alternative x (y + z)
  have hy := octMul_right_alternative x y
  have hz := octMul_right_alternative x z
  simp only [octMul_add, add_octMul] at hyz
  simp only [octAssoc]
  linear_combination (norm := abel) hyz - hy - hz

/-- Flexibility of `octMul`: `(x * y) * x = x * (y * x)`. -/
theorem octMul_flexible (x y : OctS) :
    octMul (octMul x y) x = octMul x (octMul y x) := by
  have hAssoc : octAssoc x y x = 0 := by
    calc
      octAssoc x y x = -octAssoc y x x := octAssoc_swap12 x y x
      _ = -(octMul (octMul y x) x - octMul y (octMul x x)) := rfl
      _ = 0 := by rw [octMul_right_alternative, sub_self, neg_zero]
  exact sub_eq_zero.mp hAssoc

/-! ### Part 2: `leibnizOp`, `DerO'`, and `finrank DerO' = 14` via Rank-Nullity -/

/-- The Leibniz operator `D ↦ ((i, j) ↦ D(eᵢ * eⱼ) - (D(eᵢ) * eⱼ + eᵢ * D(eⱼ)))`. -/
def leibnizOp : Module.End ℝ OctS →ₗ[ℝ] (Fin 8 × Fin 8 → OctS) where
  toFun D p :=
    D (octMul (octBasis p.1) (octBasis p.2)) -
      (octMul (D (octBasis p.1)) (octBasis p.2) +
       octMul (octBasis p.1) (D (octBasis p.2)))
  map_add' D E := by
    ext p i
    simp [octMul_add, add_octMul]
    ring
  map_smul' r D := by
    ext p i
    simp [octMul_smul, smul_octMul]
    ring

/-- Predicate characterizing real-linear derivations of `octMul`. -/
def IsSplitOctDerivation (D : Module.End ℝ OctS) : Prop :=
  ∀ x y : OctS, D (octMul x y) = octMul (D x) y + octMul x (D y)

/-- `D ∈ ker leibnizOp` iff `D` satisfies the Leibniz rule on all `x, y : OctS`. -/
theorem mem_ker_leibnizOp_iff (D : Module.End ℝ OctS) :
    D ∈ LinearMap.ker leibnizOp ↔ IsSplitOctDerivation D := by
  constructor
  · intro hD x y
    have hx : x = ∑ i : Fin 8, x i • octBasis i := octS_sum_basis x
    have hy : y = ∑ j : Fin 8, y j • octBasis j := octS_sum_basis y
    have hKer : ∀ i j : Fin 8,
        D (octMul (octBasis i) (octBasis j)) =
          octMul (D (octBasis i)) (octBasis j) + octMul (octBasis i) (D (octBasis j)) := by
      intro i j
      have hp := congrFun hD (i, j)
      exact sub_eq_zero.mp hp
    conv_lhs => rw [hx, hy, octMul_sum_left]
    simp_rw [octMul_sum_right, smul_octMul, octMul_smul, map_sum, map_smul, hKer]
    conv_rhs => rw [hx, hy]
    simp_rw [map_sum, map_smul, octMul_sum_left, octMul_sum_right, smul_octMul, octMul_smul,
      smul_add, Finset.sum_add_distrib]
  · intro hD
    ext p k
    have hp := congrFun (hD (octBasis p.1) (octBasis p.2)) k
    change (D (octMul (octBasis p.1) (octBasis p.2)) -
        (octMul (D (octBasis p.1)) (octBasis p.2) +
         octMul (octBasis p.1) (D (octBasis p.2)))) k = 0
    simp [hp]

/-- The Lie subalgebra `Der(𝕆') ≤ End_ℝ(𝕆')` of split-octonion derivations. -/
def DerO' : LieSubalgebra ℝ (Module.End ℝ OctS) where
  carrier := {D | IsSplitOctDerivation D}
  zero_mem' := by
    intro x y
    simp
  add_mem' := by
    intro D E hD hE x y
    change (D + E) (octMul x y) = octMul ((D + E) x) y + octMul x ((D + E) y)
    simp only [LinearMap.add_apply, hD x y, hE x y, add_octMul, octMul_add]
    abel
  smul_mem' := by
    intro r D hD x y
    change (r • D) (octMul x y) = octMul ((r • D) x) y + octMul x ((r • D) y)
    simp only [LinearMap.smul_apply, hD x y, smul_octMul, octMul_smul, smul_add]
  lie_mem' := by
    intro D E hD hE x y
    change ⁅D, E⁆ (octMul x y) = octMul (⁅D, E⁆ x) y + octMul x (⁅D, E⁆ y)
    rw [LieRing.of_associative_ring_bracket]
    change D (E (octMul x y)) - E (D (octMul x y)) =
      octMul (D (E x) - E (D x)) y + octMul x (D (E y) - E (D y))
    rw [hE, hD, map_add, map_add, hD, hD, hE, hE, sub_octMul, octMul_sub]
    abel

@[simp]
theorem mem_derO'_iff (D : Module.End ℝ OctS) :
    D ∈ DerO' ↔ IsSplitOctDerivation D := Iff.rfl

/-- Submodule equality `(DerO' : Submodule ℝ (Module.End ℝ OctS)) = ker leibnizOp`. -/
theorem derO'_toSubmodule_eq_ker :
    (DerO' : Submodule ℝ (Module.End ℝ OctS)) = LinearMap.ker leibnizOp := by
  ext D
  exact (mem_ker_leibnizOp_iff D).symm

/-! ### Part 3: Integer Kernel & Witness Infrastructure for `finrank DerO' = 14` -/

private def basisProdIdx (i j : Fin 8) : Fin 8 :=
  ⟨(i.val ^^^ j.val) % 8, Nat.mod_lt _ (by decide)⟩

private def basisProdSign (i j : Fin 8) : ℤ :=
  match i.val with
  | 0 => match j.val with  | _ => 1
  | 1 => match j.val with | 1 => -1 | 3 => -1 | 5 => -1 | 6 => -1 | _ => 1
  | 2 => match j.val with | 1 => -1 | 2 => -1 | 6 => -1 | 7 => -1 | _ => 1
  | 3 => match j.val with | 2 => -1 | 3 => -1 | 5 => -1 | 7 => -1 | _ => 1
  | 4 => match j.val with | 1 => -1 | 2 => -1 | 3 => -1 | 5 => -1 | 6 => -1 | 7 => -1 | _ => 1
  | 5 => match j.val with | 2 => -1 | 7 => -1 | _ => 1
  | 6 => match j.val with | 3 => -1 | 5 => -1 | _ => 1
  | _ => match j.val with | 1 => -1 | 6 => -1 | _ => 1

private def derMatIntFun (d : Fin 14) (r c : Fin 8) : ℤ :=
  match d.val with
  | 0 => match r.val, c.val with | 2, 5 => 1 | 3, 4 => -1 | 4, 3 => -1 | 5, 2 => 1 | _, _ => 0
  | 1 => match r.val, c.val with | 2, 4 => 1 | 3, 5 => 1 | 4, 2 => 1 | 5, 3 => 1 | _, _ => 0
  | 2 => match r.val, c.val with | 2, 3 => 1 | 3, 2 => -1 | 4, 5 => -1 | 5, 4 => 1 | _, _ => 0
  | 3 => match r.val, c.val with | 1, 6 => 1 | 3, 4 => 1 | 4, 3 => 1 | 6, 1 => 1 | _, _ => 0
  | 4 => match r.val, c.val with | 1, 5 => -1 | 2, 6 => 1 | 5, 1 => -1 | 6, 2 => 1 | _, _ => 0
  | 5 => match r.val, c.val with | 1, 4 => -1 | 3, 6 => 1 | 4, 1 => -1 | 6, 3 => 1 | _, _ => 0
  | 6 => match r.val, c.val with | 1, 3 => -1 | 3, 1 => 1 | 4, 6 => -1 | 6, 4 => 1 | _, _ => 0
  | 7 => match r.val, c.val with | 1, 2 => -1 | 2, 1 => 1 | 5, 6 => -1 | 6, 5 => 1 | _, _ => 0
  | 8 => match r.val, c.val with | 1, 7 => 1 | 2, 4 => -1 | 4, 2 => -1 | 7, 1 => 1 | _, _ => 0
  | 9 => match r.val, c.val with | 1, 4 => 1 | 2, 7 => 1 | 4, 1 => 1 | 7, 2 => 1 | _, _ => 0
  | 10 => match r.val, c.val with | 1, 5 => -1 | 3, 7 => 1 | 5, 1 => -1 | 7, 3 => 1 | _, _ => 0
  | 11 => match r.val, c.val with | 1, 2 => 1 | 2, 1 => -1 | 4, 7 => -1 | 7, 4 => 1 | _, _ => 0
  | 12 => match r.val, c.val with | 1, 3 => -1 | 3, 1 => 1 | 5, 7 => -1 | 7, 5 => 1 | _, _ => 0
  | _ => match r.val, c.val with | 2, 3 => -1 | 3, 2 => 1 | 6, 7 => -1 | 7, 6 => 1 | _, _ => 0

private def derFreeCoord (d : Fin 14) : Fin 8 × Fin 8 :=
  match d.val with
  | 0 => (5, 2)
  | 1 => (5, 3)
  | 2 => (5, 4)
  | 3 => (6, 1)
  | 4 => (6, 2)
  | 5 => (6, 3)
  | 6 => (6, 4)
  | 7 => (6, 5)
  | 8 => (7, 1)
  | 9 => (7, 2)
  | 10 => (7, 3)
  | 11 => (7, 4)
  | 12 => (7, 5)
  | _ => (7, 6)

private def pivotTriple (n : Fin 50) : Fin 8 × Fin 8 × Fin 8 :=
  match n.val with
  | 0 => (0, 0, 0)
  | 1 => (0, 0, 1)
  | 2 => (0, 0, 2)
  | 3 => (0, 0, 3)
  | 4 => (0, 0, 4)
  | 5 => (0, 0, 5)
  | 6 => (0, 0, 6)
  | 7 => (0, 0, 7)
  | 8 => (1, 1, 0)
  | 9 => (1, 1, 1)
  | 10 => (2, 2, 0)
  | 11 => (1, 2, 3)
  | 12 => (2, 2, 2)
  | 13 => (3, 3, 3)
  | 14 => (4, 4, 0)
  | 15 => (1, 4, 5)
  | 16 => (2, 4, 6)
  | 17 => (1, 6, 7)
  | 18 => (4, 4, 4)
  | 19 => (5, 5, 5)
  | 20 => (6, 6, 6)
  | 21 => (7, 7, 7)
  | 22 => (1, 2, 0)
  | 23 => (1, 2, 1)
  | 24 => (1, 2, 2)
  | 25 => (1, 2, 4)
  | 26 => (1, 2, 5)
  | 27 => (1, 2, 6)
  | 28 => (1, 2, 7)
  | 29 => (1, 4, 0)
  | 30 => (1, 4, 1)
  | 31 => (1, 4, 2)
  | 32 => (1, 4, 3)
  | 33 => (1, 4, 4)
  | 34 => (1, 4, 6)
  | 35 => (1, 4, 7)
  | 36 => (1, 6, 0)
  | 37 => (1, 6, 1)
  | 38 => (1, 6, 2)
  | 39 => (1, 6, 3)
  | 40 => (1, 6, 4)
  | 41 => (1, 6, 5)
  | 42 => (1, 6, 6)
  | 43 => (2, 4, 0)
  | 44 => (2, 4, 1)
  | 45 => (2, 4, 2)
  | 46 => (2, 4, 3)
  | 47 => (2, 4, 4)
  | 48 => (2, 4, 5)
  | _ => (2, 4, 7)

private def witnessDiag (m : Fin 50) : ℤ :=
  match m.val with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | _ => 1

private def witnessMatIntFun (m : Fin 50) (r c : Fin 8) : ℤ :=
  match m.val with
  | 0 => match r.val, c.val with | 0, 0 => -2 | 1, 1 => -1 | 2, 2 => -1 | 3, 3 => -2 | 4, 4 => -1 | 5, 5 => -2 | 6, 6 => -2 | 7, 7 => -3 | _, _ => 0
  | 1 => match r.val, c.val with | 1, 0 => -2 | 0, 1 => 1 | 2, 3 => 1 | 4, 5 => 1 | 6, 7 => -1 | _, _ => 0
  | 2 => match r.val, c.val with | 2, 0 => -2 | 0, 2 => 1 | 1, 3 => 1 | 4, 6 => 1 | 5, 7 => -1 | _, _ => 0
  | 3 => match r.val, c.val with | 3, 0 => -2 | 0, 3 => 1 | 1, 2 => -1 | 4, 7 => -1 | 5, 6 => -1 | _, _ => 0
  | 4 => match r.val, c.val with | 4, 0 => -2 | 0, 4 => -1 | 1, 5 => -1 | 2, 6 => -1 | 3, 7 => 1 | _, _ => 0
  | 5 => match r.val, c.val with | 5, 0 => -2 | 0, 5 => -1 | 1, 4 => 1 | 2, 7 => -1 | 3, 6 => -1 | _, _ => 0
  | 6 => match r.val, c.val with | 6, 0 => -2 | 0, 6 => -1 | 1, 7 => 1 | 2, 4 => 1 | 3, 5 => 1 | _, _ => 0
  | 7 => match r.val, c.val with | 7, 0 => -2 | 0, 7 => -1 | 1, 6 => -1 | 2, 5 => 1 | 3, 4 => -1 | _, _ => 0
  | 8 => match r.val, c.val with | 1, 1 => 1 | 3, 3 => 1 | 5, 5 => 1 | 7, 7 => 1 | _, _ => 0
  | 9 => match r.val, c.val with | 0, 1 => -1 | 2, 3 => -1 | 4, 5 => -1 | 6, 7 => 1 | _, _ => 0
  | 10 => match r.val, c.val with | 2, 2 => 1 | 3, 3 => 1 | 6, 6 => 1 | 7, 7 => 1 | _, _ => 0
  | 11 => match r.val, c.val with | 3, 3 => 1 | _, _ => 0
  | 12 => match r.val, c.val with | 0, 2 => -1 | 1, 3 => -1 | 4, 6 => -1 | 5, 7 => 1 | _, _ => 0
  | 13 => match r.val, c.val with | 0, 3 => -1 | 1, 2 => 1 | 4, 7 => 1 | 5, 6 => 1 | _, _ => 0
  | 14 => match r.val, c.val with | 4, 4 => -1 | 5, 5 => -1 | 6, 6 => -1 | 7, 7 => -1 | _, _ => 0
  | 15 => match r.val, c.val with | 5, 5 => 1 | _, _ => 0
  | 16 => match r.val, c.val with | 6, 6 => 1 | 7, 7 => 1 | _, _ => 0
  | 17 => match r.val, c.val with | 7, 7 => -1 | _, _ => 0
  | 18 => match r.val, c.val with | 0, 4 => -1 | 1, 5 => -1 | 2, 6 => -1 | 3, 7 => 1 | _, _ => 0
  | 19 => match r.val, c.val with | 0, 5 => -1 | 1, 4 => 1 | 2, 7 => -1 | 3, 6 => -1 | _, _ => 0
  | 20 => match r.val, c.val with | 0, 6 => -1 | 1, 7 => 1 | 2, 4 => 1 | 3, 5 => 1 | _, _ => 0
  | 21 => match r.val, c.val with | 0, 7 => -1 | 1, 6 => -1 | 2, 5 => 1 | 3, 4 => -1 | _, _ => 0
  | 22 => match r.val, c.val with | 1, 2 => 1 | 4, 7 => 1 | 5, 6 => 1 | _, _ => 0
  | 23 => match r.val, c.val with | 1, 3 => 1 | _, _ => 0
  | 24 => match r.val, c.val with | 2, 3 => 1 | _, _ => 0
  | 25 => match r.val, c.val with | 4, 3 => 1 | _, _ => 0
  | 26 => match r.val, c.val with | 2, 4 => -1 | 3, 5 => -1 | 4, 2 => -1 | _, _ => 0
  | 27 => match r.val, c.val with | 1, 4 => 1 | 3, 6 => -1 | 4, 1 => 1 | _, _ => 0
  | 28 => match r.val, c.val with | 1, 5 => 1 | 3, 7 => -1 | 5, 1 => 1 | _, _ => 0
  | 29 => match r.val, c.val with | 1, 4 => 1 | 2, 7 => -1 | 3, 6 => -1 | _, _ => 0
  | 30 => match r.val, c.val with | 1, 5 => 1 | _, _ => 0
  | 31 => match r.val, c.val with | 2, 5 => 1 | _, _ => 0
  | 32 => match r.val, c.val with | 3, 5 => 1 | _, _ => 0
  | 33 => match r.val, c.val with | 4, 5 => 1 | _, _ => 0
  | 34 => match r.val, c.val with | 1, 2 => 1 | 2, 1 => -1 | 5, 6 => 1 | _, _ => 0
  | 35 => match r.val, c.val with | 1, 3 => 1 | 3, 1 => -1 | 5, 7 => 1 | _, _ => 0
  | 36 => match r.val, c.val with | 1, 6 => 1 | 2, 5 => -1 | 3, 4 => 1 | _, _ => 0
  | 37 => match r.val, c.val with | 1, 7 => -1 | _, _ => 0
  | 38 => match r.val, c.val with | 2, 7 => -1 | _, _ => 0
  | 39 => match r.val, c.val with | 3, 7 => -1 | _, _ => 0
  | 40 => match r.val, c.val with | 4, 7 => -1 | _, _ => 0
  | 41 => match r.val, c.val with | 5, 7 => -1 | _, _ => 0
  | 42 => match r.val, c.val with | 6, 7 => -1 | _, _ => 0
  | 43 => match r.val, c.val with | 2, 4 => 1 | 3, 5 => 1 | _, _ => 0
  | 44 => match r.val, c.val with | 2, 5 => 1 | 3, 4 => -1 | _, _ => 0
  | 45 => match r.val, c.val with | 2, 6 => 1 | 3, 7 => -1 | _, _ => 0
  | 46 => match r.val, c.val with | 2, 7 => 1 | 3, 6 => 1 | _, _ => 0
  | 47 => match r.val, c.val with | 4, 6 => 1 | 5, 7 => -1 | _, _ => 0
  | 48 => match r.val, c.val with | 4, 7 => 1 | 5, 6 => 1 | _, _ => 0
  | _ => match r.val, c.val with | 2, 3 => 1 | 3, 2 => -1 | _, _ => 0

private def leibnizFast (M : Fin 8 → Fin 8 → ℤ) (i j k : Fin 8) : ℤ :=
  basisProdSign i j * M k (basisProdIdx i j) -
    basisProdSign (basisProdIdx k j) j * M (basisProdIdx k j) i -
    basisProdSign i (basisProdIdx i k) * M (basisProdIdx i k) j

private lemma octMul_single_single_real (i j : Fin 8) :
    octMul (octBasis i) (octBasis j) =
      ((basisProdSign i j : ℤ) : ℝ) • octBasis (basisProdIdx i j) := by
  have hInt : ∀ a b c : Fin 8,
      octMul (Pi.single a (1 : ℤ)) (Pi.single b (1 : ℤ)) c =
        if c = basisProdIdx a b then basisProdSign a b else 0 := by
    decide
  ext k
  have hk := congrArg (Int.cast (R := ℝ)) (hInt i j k)
  have hCast :
      octMul (octBasis i) (octBasis j) k =
        ((octMul (Pi.single i (1 : ℤ)) (Pi.single j (1 : ℤ)) k : ℤ) : ℝ) := by
    fin_cases k <;> simp [octMul, octBasis, Pi.single_apply]
  rw [hCast, hk]
  simp [octBasis, Pi.single_apply]

private lemma octMul_vec_single_real (v : OctS) (j k : Fin 8) :
    octMul v (octBasis j) k =
      ((basisProdSign (basisProdIdx k j) j : ℤ) : ℝ) * v (basisProdIdx k j) := by
  have hv : v = ∑ r : Fin 8, v r • octBasis r := octS_sum_basis v
  conv_lhs => rw [hv, octMul_sum_left]
  simp_rw [smul_octMul, octMul_single_single_real, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    octBasis, Pi.single_apply]
  have hUnique : ∀ a b c : Fin 8, basisProdIdx a b = c ↔ a = basisProdIdx c b := by
    decide
  rw [Finset.sum_eq_single (basisProdIdx k j)]
  · have hSelf : basisProdIdx (basisProdIdx k j) j = k := (hUnique (basisProdIdx k j) j k).mpr rfl
    simp [hSelf, mul_comm]
  · intro r _ hr
    have hne : k ≠ basisProdIdx r j := fun h => hr ((hUnique r j k).mp h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma octMul_single_vec_real (i : Fin 8) (v : OctS) (k : Fin 8) :
    octMul (octBasis i) v k =
      ((basisProdSign i (basisProdIdx i k) : ℤ) : ℝ) * v (basisProdIdx i k) := by
  have hv : v = ∑ r : Fin 8, v r • octBasis r := octS_sum_basis v
  conv_lhs => rw [hv, octMul_sum_right]
  simp_rw [octMul_smul, octMul_single_single_real, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    octBasis, Pi.single_apply]
  have hUnique : ∀ a b c : Fin 8, basisProdIdx a b = c ↔ b = basisProdIdx a c := by
    decide
  rw [Finset.sum_eq_single (basisProdIdx i k)]
  · have hSelf : basisProdIdx i (basisProdIdx i k) = k := (hUnique i (basisProdIdx i k) k).mpr rfl
    simp [hSelf, mul_comm]
  · intro r _ hr
    have hne : k ≠ basisProdIdx i r := fun h => hr ((hUnique i r k).mp h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma leibnizOp_toLin'_int (M : Fin 8 → Fin 8 → ℤ) (i j k : Fin 8) :
    leibnizOp (Matrix.toLin' (Matrix.of (fun r c => (M r c : ℝ)))) (i, j) k =
      ((leibnizFast M i j k : ℤ) : ℝ) := by
  let D : Module.End ℝ OctS := Matrix.toLin' (Matrix.of (fun r c => (M r c : ℝ)))
  have hDcol : ∀ c r : Fin 8, D (octBasis c) r = (M r c : ℝ) := by
    intro c r
    change (Matrix.of (fun a b => (M a b : ℝ))).mulVec (Pi.single c 1) r = (M r c : ℝ)
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  change D (octMul (octBasis i) (octBasis j)) k -
      (octMul (D (octBasis i)) (octBasis j) k +
       octMul (octBasis i) (D (octBasis j)) k) =
    ((leibnizFast M i j k : ℤ) : ℝ)
  rw [octMul_single_single_real, map_smul, Pi.smul_apply, smul_eq_mul, hDcol,
    octMul_vec_single_real, octMul_single_vec_real, hDcol, hDcol]
  simp only [leibnizFast, Int.cast_sub, Int.cast_mul]
  ring

private def derBasisEnd (d : Fin 14) : Module.End ℝ OctS :=
  Matrix.toLin' (Matrix.of (fun r c => (derMatIntFun d r c : ℝ)))

private lemma derMatIntFun_ker_0 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 0) i j k = 0 := by decide
private lemma derMatIntFun_ker_1 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 1) i j k = 0 := by decide
private lemma derMatIntFun_ker_2 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 2) i j k = 0 := by decide
private lemma derMatIntFun_ker_3 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 3) i j k = 0 := by decide
private lemma derMatIntFun_ker_4 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 4) i j k = 0 := by decide
private lemma derMatIntFun_ker_5 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 5) i j k = 0 := by decide
private lemma derMatIntFun_ker_6 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 6) i j k = 0 := by decide
private lemma derMatIntFun_ker_7 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 7) i j k = 0 := by decide
private lemma derMatIntFun_ker_8 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 8) i j k = 0 := by decide
private lemma derMatIntFun_ker_9 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 9) i j k = 0 := by decide
private lemma derMatIntFun_ker_10 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 10) i j k = 0 := by decide
private lemma derMatIntFun_ker_11 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 11) i j k = 0 := by decide
private lemma derMatIntFun_ker_12 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 12) i j k = 0 := by decide
private lemma derMatIntFun_ker_13 : ∀ i j k : Fin 8, leibnizFast (derMatIntFun 13) i j k = 0 := by decide

private lemma derBasisEnd_mem_ker (d : Fin 14) : derBasisEnd d ∈ LinearMap.ker leibnizOp := by
  rw [LinearMap.mem_ker]
  ext p k
  dsimp [derBasisEnd]
  rw [leibnizOp_toLin'_int]
  have h0 : leibnizFast (derMatIntFun d) p.1 p.2 k = 0 := by
    fin_cases d
    · exact derMatIntFun_ker_0 p.1 p.2 k
    · exact derMatIntFun_ker_1 p.1 p.2 k
    · exact derMatIntFun_ker_2 p.1 p.2 k
    · exact derMatIntFun_ker_3 p.1 p.2 k
    · exact derMatIntFun_ker_4 p.1 p.2 k
    · exact derMatIntFun_ker_5 p.1 p.2 k
    · exact derMatIntFun_ker_6 p.1 p.2 k
    · exact derMatIntFun_ker_7 p.1 p.2 k
    · exact derMatIntFun_ker_8 p.1 p.2 k
    · exact derMatIntFun_ker_9 p.1 p.2 k
    · exact derMatIntFun_ker_10 p.1 p.2 k
    · exact derMatIntFun_ker_11 p.1 p.2 k
    · exact derMatIntFun_ker_12 p.1 p.2 k
    · exact derMatIntFun_ker_13 p.1 p.2 k
  simp [h0]

private lemma derBasisEnd_linearIndependent : LinearIndependent ℝ derBasisEnd := by
  have hFree : ∀ d d' : Fin 14,
      derMatIntFun d (derFreeCoord d').1 (derFreeCoord d').2 = if d = d' then 1 else 0 := by
    decide
  rw [Fintype.linearIndependent_iff]
  intro c hc d'
  have hEv := congrArg (fun F : Module.End ℝ OctS =>
    F (octBasis (derFreeCoord d').2) (derFreeCoord d').1) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply] at hEv
  have hEntry : ∀ d : Fin 14,
      derBasisEnd d (octBasis (derFreeCoord d').2) (derFreeCoord d').1 =
        if d = d' then 1 else 0 := fun d => by
    have hm : (Matrix.of (fun r a => (derMatIntFun d r a : ℝ))).mulVec
        (Pi.single (derFreeCoord d').2 1) (derFreeCoord d').1 =
        (derMatIntFun d (derFreeCoord d').1 (derFreeCoord d').2 : ℝ) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    change (Matrix.of (fun r a => (derMatIntFun d r a : ℝ))).mulVec
        (Pi.single (derFreeCoord d').2 1) (derFreeCoord d').1 = if d = d' then 1 else 0
    rw [hm, hFree d d']
    split_ifs <;> simp
  simp_rw [hEntry] at hEv
  simpa using hEv

private def proj50 : (Fin 8 × Fin 8 → OctS) →ₗ[ℝ] (Fin 50 → ℝ) where
  toFun v n := v ((pivotTriple n).1, (pivotTriple n).2.1) (pivotTriple n).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def witnessEnd (m : Fin 50) : Module.End ℝ OctS :=
  Matrix.toLin' (Matrix.of (fun r c => (witnessMatIntFun m r c : ℝ)))

private lemma witness_proj50_diag :
    ∀ m n : Fin 50,
      leibnizFast (witnessMatIntFun m) (pivotTriple n).1 (pivotTriple n).2.1 (pivotTriple n).2.2 =
        if m = n then witnessDiag m else 0 := by
  decide

private lemma witnessDiag_ne_zero (m : Fin 50) : (witnessDiag m : ℝ) ≠ 0 := by
  have hPos : ∀ k : Fin 50, 0 < witnessDiag k := by decide
  exact_mod_cast (ne_of_gt (hPos m))

private lemma witness_range_linearIndependent :
    LinearIndependent ℝ (fun m : Fin 50 => proj50 (leibnizOp (witnessEnd m))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m0
  have hEv := congrFun hc m0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hEv
  have hEntry : ∀ m : Fin 50,
      proj50 (leibnizOp (witnessEnd m)) m0 =
        if m = m0 then (witnessDiag m : ℝ) else 0 := fun m => by
    change leibnizOp (witnessEnd m) ((pivotTriple m0).1, (pivotTriple m0).2.1)
        (pivotTriple m0).2.2 = if m = m0 then (witnessDiag m : ℝ) else 0
    rw [witnessEnd, leibnizOp_toLin'_int, witness_proj50_diag]
    split_ifs <;> simp
  simp_rw [hEntry] at hEv
  have hMul : c m0 * (witnessDiag m0 : ℝ) = 0 := by
    simpa using hEv
  exact (mul_eq_zero.mp hMul).resolve_right (witnessDiag_ne_zero m0)

/-- **Main dimension theorem**: `dim Der(𝕆') = 14`, proved via
`LinearMap.finrank_range_add_finrank_ker leibnizOp` (`50 + 14 = 64`). -/
theorem finrank_derO' : Module.finrank ℝ DerO' = 14 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker leibnizOp
  have hEnd : Module.finrank ℝ (Module.End ℝ OctS) = 64 := by
    rw [Module.finrank_linearMap, Module.finrank_fin_fun]
  have hKerLB : 14 ≤ Module.finrank ℝ (LinearMap.ker leibnizOp) := by
    let f : Fin 14 → LinearMap.ker leibnizOp := fun d => ⟨derBasisEnd d, derBasisEnd_mem_ker d⟩
    have hLI : LinearIndependent ℝ f := by
      refine LinearIndependent.of_comp (LinearMap.ker leibnizOp).subtype ?_
      exact derBasisEnd_linearIndependent
    simpa using hLI.fintype_card_le_finrank
  have hRangeLB : 50 ≤ Module.finrank ℝ (LinearMap.range leibnizOp) := by
    let g : Fin 50 → LinearMap.range leibnizOp := fun m => ⟨leibnizOp (witnessEnd m), ⟨witnessEnd m, rfl⟩⟩
    have hLI : LinearIndependent ℝ g := by
      refine LinearIndependent.of_comp (proj50.comp (LinearMap.range leibnizOp).subtype) ?_
      exact witness_range_linearIndependent
    simpa using hLI.fintype_card_le_finrank
  have hKerEq : Module.finrank ℝ (LinearMap.ker leibnizOp) = 14 := by omega
  rw [← derO'_toSubmodule_eq_ker] at hKerEq
  exact hKerEq

/-! ### Part 4: Structural Identities & Baez Derivations for M3 -/

/-- Every split-octonion derivation annihilates the unit `e₀`. -/
theorem derO'_map_one (D : DerO') : D.1 (octBasis 0) = 0 := by
  have h := D.2 (octBasis 0) (octBasis 0)
  rw [octMul_one_left, octMul_one_left, octMul_one_right] at h
  exact left_eq_add.mp h

private lemma octMul_apply_zero (u v : OctS) :
    (octMul u v) 0 = 2 * u 0 * v 0 - octPolar u v := by
  simp [octMul, octPolar]
  ring

/-- Every split-octonion derivation preserves the 7D imaginary subspace `Im(𝕆')`. -/
theorem derO'_preserves_imOct (D : DerO') {x : OctS} (hx : x ∈ imOctSubmodule) :
    D.1 x ∈ imOctSubmodule := by
  rw [mem_imOctSubmodule_iff] at hx ⊢
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hSq := octMul_self_im hx
    have hApp := congrArg D.1 hSq
    rw [D.2 x x, map_smul, derO'_map_one D, smul_zero] at hApp
    let y : OctS := D.1 x
    let yIm : OctS := y - y 0 • octBasis 0
    have hyIm0 : yIm 0 = 0 := by simp [yIm, octBasis]
    have hyDecomp : y = y 0 • octBasis 0 + yIm := by simp [yIm]
    have hAnti : octMul y x + octMul x y =
        (2 * y 0) • x + (-2 * octPolar yIm x) • octBasis 0 := by
      conv_lhs => rw [hyDecomp]
      rw [add_octMul, octMul_add, smul_octMul, octMul_smul, octMul_one_left, octMul_one_right]
      have hIm := octMul_anticomm_im hyIm0 hx
      calc
        y 0 • x + octMul yIm x + (y 0 • x + octMul x yIm)
            = (y 0 • x + y 0 • x) + (octMul yIm x + octMul x yIm) := by abel
        _ = (2 * y 0) • x + (-2 * octPolar yIm x) • octBasis 0 := by
            rw [← add_smul, hIm]
            congr 2
            ring
    have hZero : (2 * y 0) • x + (-2 * octPolar yIm x) • octBasis 0 = 0 := by
      rw [← hAnti]
      exact hApp
    have hNe : ∃ i : Fin 8, i ≠ 0 ∧ x i ≠ 0 := by
      by_contra hAll
      push Not at hAll
      apply hx0
      ext i
      by_cases hi : i = 0
      · subst hi; exact hx
      · exact hAll i hi
    obtain ⟨i, hi0, hxi⟩ := hNe
    have hCoord := congrFun hZero i
    simp only [octBasis, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_false hi0,
      ite_false, mul_zero, add_zero, Pi.zero_apply] at hCoord
    have hProd : 2 * y 0 * x i = 0 := by simpa [mul_assoc] using hCoord
    rcases mul_eq_zero.mp hProd with h2y | hxi0
    · exact (mul_eq_zero.mp h2y).resolve_left (by norm_num)
    · exact absurd hxi0 hxi

theorem octPolar_symm (x y : OctS) : octPolar x y = octPolar y x := by
  simp [octPolar]
  ring

theorem octPolar_add_left (x y z : OctS) :
    octPolar (x + y) z = octPolar x z + octPolar y z := by
  simp [octPolar]
  ring

theorem octPolar_add_right (x y z : OctS) :
    octPolar x (y + z) = octPolar x y + octPolar x z := by
  simp [octPolar]
  ring

theorem octPolar_smul_left (r : ℝ) (x y : OctS) :
    octPolar (r • x) y = r * octPolar x y := by
  simp [octPolar]
  ring

theorem octPolar_smul_right (r : ℝ) (x y : OctS) :
    octPolar x (r • y) = r * octPolar x y := by
  simp [octPolar]
  ring

theorem octPolar_self (x : OctS) : octPolar x x = octNorm x := by
  simp [octPolar, octNorm]
  ring

/-- Every split-octonion derivation is skew-symmetric with respect to `octPolar`. -/
theorem derO'_octPolar_skew (D : DerO') (x y : OctS) :
    octPolar (D.1 x) y + octPolar x (D.1 y) = 0 := by
  have hSkewIm : ∀ z : OctS, z 0 = 0 → octPolar (D.1 z) z = 0 := by
    intro z hz
    have hDz0 : (D.1 z) 0 = 0 := derO'_preserves_imOct D hz
    have hSq := octMul_self_im hz
    have hApp := congrArg D.1 hSq
    rw [D.2 z z, map_smul, derO'_map_one D, smul_zero, octMul_anticomm_im hDz0 hz] at hApp
    have h0 := congrFun hApp 0
    simp [octBasis] at h0
    linarith
  have hPolarIm : ∀ u v : OctS, u 0 = 0 → v 0 = 0 →
      octPolar (D.1 u) v + octPolar u (D.1 v) = 0 := by
    intro u v hu hv
    have huv := hSkewIm (u + v) (by simp [hu, hv])
    have hu0 := hSkewIm u hu
    have hv0 := hSkewIm v hv
    rw [map_add, octPolar_add_left, octPolar_add_right, octPolar_add_right, hu0, hv0] at huv
    rw [octPolar_symm (D.1 v) u] at huv
    linarith
  let xIm : OctS := x - x 0 • octBasis 0
  let yIm : OctS := y - y 0 • octBasis 0
  have hxIm0 : xIm 0 = 0 := by simp [xIm, octBasis]
  have hyIm0 : yIm 0 = 0 := by simp [yIm, octBasis]
  have hxDecomp : x = x 0 • octBasis 0 + xIm := by simp [xIm]
  have hyDecomp : y = y 0 • octBasis 0 + yIm := by simp [yIm]
  have hDx0 : (D.1 x) 0 = 0 := by
    rw [hxDecomp, map_add, map_smul, derO'_map_one D, smul_zero, zero_add]
    exact derO'_preserves_imOct D hxIm0
  have hDy0 : (D.1 y) 0 = 0 := by
    rw [hyDecomp, map_add, map_smul, derO'_map_one D, smul_zero, zero_add]
    exact derO'_preserves_imOct D hyIm0
  have hDxEq : D.1 x = D.1 xIm := by
    rw [hxDecomp, map_add, map_smul, derO'_map_one D, smul_zero, zero_add]
  have hDyEq : D.1 y = D.1 yIm := by
    rw [hyDecomp, map_add, map_smul, derO'_map_one D, smul_zero, zero_add]
  have h1 : octPolar (D.1 x) (y 0 • octBasis 0) = 0 := by
    rw [octPolar_smul_right]
    have : octPolar (D.1 x) (octBasis 0) = (D.1 x) 0 := by
      simp [octPolar, octBasis]
    rw [this, hDx0, mul_zero]
  have h2 : octPolar (x 0 • octBasis 0) (D.1 y) = 0 := by
    rw [octPolar_smul_left]
    have : octPolar (octBasis 0) (D.1 y) = (D.1 y) 0 := by
      simp [octPolar, octBasis]
    rw [this, hDy0, mul_zero]
  rw [hDxEq, hDyEq]
  calc
    octPolar (D.1 xIm) y + octPolar x (D.1 yIm)
        = octPolar (D.1 xIm) (y 0 • octBasis 0 + yIm) +
            octPolar (x 0 • octBasis 0 + xIm) (D.1 yIm) := by
          conv_lhs => rw [hyDecomp, hxDecomp]
    _ = octPolar (D.1 xIm) (y 0 • octBasis 0) + octPolar (D.1 xIm) yIm +
          (octPolar (x 0 • octBasis 0) (D.1 yIm) + octPolar xIm (D.1 yIm)) := by
          rw [octPolar_add_right, octPolar_add_left]
    _ = octPolar (D.1 x) (y 0 • octBasis 0) + octPolar (D.1 xIm) yIm +
          (octPolar (x 0 • octBasis 0) (D.1 y) + octPolar xIm (D.1 yIm)) := by
          rw [← hDxEq, ← hDyEq]
    _ = octPolar (D.1 xIm) yIm + octPolar xIm (D.1 yIm) := by rw [h1, h2]; ring
    _ = 0 := hPolarIm xIm yIm hxIm0 hyIm0

/-- Cyclic symmetry of `octAssoc`. -/
theorem octAssoc_cyclic (x y z : OctS) : octAssoc x y z = octAssoc y z x := by
  calc
    octAssoc x y z = -octAssoc y x z := octAssoc_swap12 x y z
    _ = octAssoc y z x := by rw [octAssoc_swap23 y x z, neg_neg]

private lemma octAssoc_add_right (a b c d : OctS) :
    octAssoc a b (c + d) = octAssoc a b c + octAssoc a b d := by
  simp only [octAssoc, octMul_add]
  abel

private lemma octAssoc_sub_right (a b c d : OctS) :
    octAssoc a b (c - d) = octAssoc a b c - octAssoc a b d := by
  simp only [octAssoc, octMul_sub]
  abel

private lemma octAssoc_smul_right (a b : OctS) (r : ℝ) (c : OctS) :
    octAssoc a b (r • c) = r • octAssoc a b c := by
  simp only [octAssoc, octMul_smul, smul_sub]

private lemma octAssoc_teichmueller (w x y z : OctS) :
    octMul w (octAssoc x y z) - octAssoc (octMul w x) y z + octAssoc w (octMul x y) z -
        octAssoc w x (octMul y z) + octMul (octAssoc w x y) z = 0 := by
  simp only [octAssoc, octMul_sub, sub_octMul]
  abel

/-- Associator product rule in an alternative algebra. -/
theorem octAssoc_product_rule (x y a b : OctS) :
    octAssoc x y (octMul a b) - octMul (octAssoc x y a) b - octMul a (octAssoc x y b) =
      -octAssoc a b (octComm x y) := by
  have h1 := octAssoc_teichmueller x y a b
  have h2 := octAssoc_teichmueller x y b a
  have h3 := octAssoc_teichmueller y x b a
  have h4 := octAssoc_teichmueller y a x b
  have h5 := octAssoc_teichmueller a x y b
  have cyc := octAssoc_cyclic
  have cyc2 (p q r : OctS) : octAssoc p q r = octAssoc r p q := by
    rw [cyc p q r, cyc q r p]
  have rev (p q r : OctS) : octAssoc p q r = -octAssoc r q p := by
    rw [octAssoc_swap23 p q r, cyc p r q]
  rw [cyc y a b, cyc x (octMul y a) b, cyc2 x y (octMul a b), cyc2 x y a] at h1
  rw [rev y b a, rev (octMul x y) b a, cyc2 a b (octMul x y), cyc x (octMul y b) a,
    cyc2 x y (octMul b a), cyc2 x y b] at h2
  rw [rev x b a, rev (octMul y x) b a, cyc2 a b (octMul y x), cyc y (octMul x b) a,
    rev y x (octMul b a), rev y x b] at h3
  rw [rev a x b, cyc2 b x a, rev (octMul y a) x b, cyc2 b x (octMul y a),
    cyc y (octMul a x) b, rev y a (octMul x b), cyc y a x] at h4
  rw [cyc2 x y b, rev (octMul a x) y b, cyc2 b y (octMul a x), rev a (octMul x y) b,
    cyc b (octMul x y) a, cyc2 a x (octMul y b)] at h5
  have hsub : octAssoc a b (octComm x y) =
      octAssoc a b (octMul x y) - octAssoc a b (octMul y x) := by
    simpa [octComm] using octAssoc_sub_right a b (octMul x y) (octMul y x)
  rw [hsub, cyc2 x y (octMul a b), cyc2 x y a, cyc2 x y b,
    cyc2 a b (octMul x y), cyc2 a b (octMul y x)]
  rw [sub_eq_add_neg]
  have hcancel1 :
      octMul x (octAssoc a b y) + octMul x (-octAssoc a b y) = 0 := by
    rw [← octMul_add, add_neg_cancel, octMul_zero]
  have hcancel2 :
      octMul (octAssoc b x y) a + octMul (-octAssoc b x y) a = 0 := by
    rw [← add_octMul, add_neg_cancel, zero_octMul]
  linear_combination (norm := abel) -h1 - h2 - h3 + h4 - h5 + hcancel1 + hcancel2

/-- Baez's canonical derivation `D_{a,b}(c) = [[a, b], c] - 3 [a, b, c]`. -/
def baezDer (a b : OctS) : Module.End ℝ OctS where
  toFun c := octComm (octComm a b) c - (3 : ℝ) • octAssoc a b c
  map_add' c d := by
    simp only [octComm, octMul_add, add_octMul, octAssoc_add_right, smul_add]
    abel
  map_smul' r c := by
    simp only [octComm, octMul_smul, smul_octMul, octAssoc_smul_right, RingHom.id_apply, smul_sub,
      smul_comm r (3 : ℝ)]

theorem baezDer_apply (a b c : OctS) :
    baezDer a b c = octComm (octComm a b) c - (3 : ℝ) • octAssoc a b c := rfl

/-- Baez's operator `baezDer a b` satisfies the Leibniz rule on `OctS`. -/
theorem baezDer_mem_derO' (a b : OctS) : IsSplitOctDerivation (baezDer a b) := by
  intro x y
  let c : OctS := octComm a b
  have hcyc := octAssoc_cyclic
  have hcomm :
      octComm c (octMul x y) - (octMul (octComm c x) y + octMul x (octComm c y)) =
        -((3 : ℝ) • octAssoc x y c) := by
    have hraw :
        octComm c (octMul x y) - (octMul (octComm c x) y + octMul x (octComm c y)) =
          -octAssoc c x y + octAssoc x c y - octAssoc x y c := by
      simp only [octComm, octAssoc, octMul_sub, sub_octMul]
      abel
    rw [hcyc c x y, octAssoc_swap23 x c y] at hraw
    rw [hraw]
    have h3 : (3 : ℝ) • octAssoc x y c = octAssoc x y c + octAssoc x y c + octAssoc x y c := by
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [h3]
    abel
  have hassoc := octAssoc_product_rule a b x y
  change octComm c (octMul x y) - (3 : ℝ) • octAssoc a b (octMul x y) =
    octMul (octComm c x - (3 : ℝ) • octAssoc a b x) y +
      octMul x (octComm c y - (3 : ℝ) • octAssoc a b y)
  rw [sub_octMul, octMul_sub, smul_octMul, octMul_smul]
  have h3assoc :
      (3 : ℝ) • (octAssoc a b (octMul x y) - octMul (octAssoc a b x) y - octMul x (octAssoc a b y)) =
        -((3 : ℝ) • octAssoc x y c) := by
    rw [hassoc, smul_neg]
  have hdiff :
      (octComm c (octMul x y) - (octMul (octComm c x) y + octMul x (octComm c y))) -
        ((3 : ℝ) • octAssoc a b (octMul x y) - (3 : ℝ) • octMul (octAssoc a b x) y -
          (3 : ℝ) • octMul x (octAssoc a b y)) = 0 := by
    rw [hcomm, ← smul_sub, ← smul_sub, h3assoc, sub_self]
  linear_combination (norm := abel) hdiff

/-- Bundled element of `DerO'` for Baez's derivation `baezDer a b`. -/
def baezDerEl (a b : OctS) : DerO' :=
  ⟨baezDer a b, baezDer_mem_derO' a b⟩

end InfoGeometry.Lie.SplitOctonionCDDerivations
