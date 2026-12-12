/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LeechTurynCRTAndFiveGradedClosure
import InfoGeometry.Combinatorics.LeechEvenIntegral
import InfoGeometry.GrandUnification.RiemannThetaSiegel
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Even Lorentzian Lattice `II_{1,25} = Λ₂₄ ⊕ II_{1,1}` and `E₈` Siegel Polarization

Formalizes two core structural claims from the lattice–Riemann-theta correspondence:

1. **Unimodular Even `E₈` Basis, Cartan–Gram Matrix, and Siegel Polarization (`E8`):**
   - `e8DoubledBasis : Matrix (Fin 8) (Fin 8) ℤ` with rows inside `e8Lattice`, scaled by `1 / 2`
     to `e8Basis : Matrix (Fin 8) (Fin 8) ℝ` (`det e8Basis = -1`), generating the symmetric
     positive-definite Gram matrix `e8Gram := e8Basis * e8Basisᵀ`.
   - `e8SiegelPoint`: embeds `τ : SiegelUpperHalfSpace 1` into `SiegelUpperHalfSpace 8` via
     `Ω = τ₀₀ • e8Gram`.
   - `e8_scaled_normSq_ge_two_of_ne_zero`: proves every nonzero vector in `(1 / 2) • e8Lattice`
     has squared norm `≥ 2` (roots of norm² `2`, giving Euclidean Voronoi radius `τ < 1 / 2`,
     compared with `Λ₂₄`'s minimal squared norm `4` and Voronoi radius `τ < 1`).

2. **Lorentzian Lattice `II_{1,25} ≃ Λ₂₄ ⊕ II_{1,1}` and Null-Vector Quotient (`II125`):**
   - `II125 := LeechLattice.numeratorAddSubgroup × ℤ × ℤ` equipped with the symmetric bilinear
     form `intHypBilin` (`(∑ u_i v_i) - 8 * (a d + b c)` in `1/8`-scaled normalization).
   - `intHypNormSq_sixteen_dvd`: proves `16 ∣ intHypNormSq x` identically via
     `LeechEvenIntegral.leech_sixteen_dvd_normSq` (so `(1 / 8) * intHypNormSq x ∈ 2ℤ`, i.e., even).
   - `weylPlus` and `weylMinus`: hyperbolic null basis (`intHypNormSq = 0`, `intHypBilin = -8`).
   - `ii125NullQuotientEquiv`: explicit additive isomorphism
     `(nullPerp ⧸ nullSpan) ≃+ LeechLattice.numeratorAddSubgroup` descending `intHypNormSq`
     identically onto `normSqNumerator`.
-/

noncomputable section

namespace InfoGeometry.GrandUnification.II125NullReduction

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Canonical.LeechTurynCRTAndFiveGradedClosure
open InfoGeometry.GrandUnification
open InfoGeometry.GrandUnification.RiemannThetaSiegel

section E8UnimodularGram

/-- Integer `2 * E₈` simple-root basis matrix (rows lie in `e8Lattice`). -/
def e8DoubledBasis : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1, -1, -1, -1, -1, -1, -1,  1;
      2,  2,  0,  0,  0,  0,  0,  0;
     -2,  2,  0,  0,  0,  0,  0,  0;
      0, -2,  2,  0,  0,  0,  0,  0;
      0,  0, -2,  2,  0,  0,  0,  0;
      0,  0,  0, -2,  2,  0,  0,  0;
      0,  0,  0,  0, -2,  2,  0,  0;
      0,  0,  0,  0,  0, -2,  2,  0]

/-- Standard `1 / 2`-scaled unimodular simple-root basis of `E₈` in `ℝ^8`. -/
def e8Basis : Matrix (Fin 8) (Fin 8) ℝ :=
  (1 / 2 : ℝ) • e8DoubledBasis.map Int.cast

/-- Positive-definite symmetric Gram matrix `G_{E₈} = B Bᵀ` of `E₈`. -/
def e8Gram : Matrix (Fin 8) (Fin 8) ℝ :=
  e8Basis * e8Basisᵀ

theorem e8DoubledBasis_row_mem_e8Lattice (i : Fin 8) :
    e8DoubledBasis i ∈ e8Lattice := by
  rw [mem_e8Lattice_iff]
  fin_cases i
  · refine ⟨Or.inr fun j => ?_, ⟨-1, by decide⟩⟩
    fin_cases j <;> decide
  all_goals
    refine ⟨Or.inl fun j => ?_, ?_⟩
    · fin_cases j <;> decide
    · decide

private theorem e8DoubledBasis_det : e8DoubledBasis.det = -256 := by
  let U : Matrix (Fin 8) (Fin 8) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  have hU_upper : U.IsUpperTriangular := by
    intro i j hij
    have hlt : j < i := hij
    simp only [U, Matrix.of_apply]
    have hne : i ≠ j := ne_of_gt hlt
    have h0 : ¬(i = 0 ∧ j = 1) := by
      rintro ⟨rfl, rfl⟩
      exact absurd hlt (by decide)
    simp [hne, h0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    simp [U]
  let σ : Equiv.Perm (Fin 8) :=
    Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 *
      Equiv.swap 4 5 * Equiv.swap 5 6 * Equiv.swap 6 7
  have hσ_sign : Equiv.Perm.sign σ = -1 := by
    simp only [σ, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 8) ≠ 2),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 8) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (3 : Fin 8) ≠ 4),
      Equiv.Perm.sign_swap (by decide : (4 : Fin 8) ≠ 5),
      Equiv.Perm.sign_swap (by decide : (5 : Fin 8) ≠ 6),
      Equiv.Perm.sign_swap (by decide : (6 : Fin 8) ≠ 7)]
    decide
  have hσ_apply : ∀ i : Fin 8,
      σ i = if (i : ℕ) < 7 then i + 1 else 0 := by
    intro i
    fin_cases i <;> decide
  let L : Matrix (Fin 8) (Fin 8) ℤ := (e8DoubledBasis.submatrix σ id) * U
  have hL_lower : L.IsLowerTriangular := by
    intro i j hij
    dsimp [L]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hσ_apply, U, Matrix.of_apply]
    revert i j hij
    decide
  have hL_det : L.det = 256 := by
    rw [Matrix.det_of_isLowerTriangular L hL_lower]
    dsimp [L]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, hσ_apply, U, Matrix.of_apply]
    decide
  have hmul : L.det = (-1 : ℤ) * e8DoubledBasis.det := by
    dsimp [L]
    rw [Matrix.det_mul, Matrix.det_permute σ e8DoubledBasis, hσ_sign, hU_det, mul_one]
    rfl
  linarith

/-- Coordinate-swap matrix in `GL(8, ℤ)` exchanging the first two simple-root coordinates. -/
def e8CoordSwap : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j => if j = Equiv.swap (0 : Fin 8) 1 i then 1 else 0

/-- Genuine non-commutativity witness on `Matrix (Fin 8) (Fin 8) ℤ`: `e8DoubledBasis` does not
commute with `e8CoordSwap`. -/
theorem e8DoubledBasis_mul_e8CoordSwap_ne_comm :
    e8DoubledBasis * e8CoordSwap ≠ e8CoordSwap * e8DoubledBasis := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ => M 1 0) h
  revert h10
  decide

theorem e8Basis_det : e8Basis.det = -1 := by
  dsimp [e8Basis]
  rw [Matrix.det_smul, Fintype.card_fin]
  have hmap : (e8DoubledBasis.map (Int.cast : ℤ → ℝ)).det = (e8DoubledBasis.det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) e8DoubledBasis).symm
  rw [hmap, e8DoubledBasis_det]
  norm_num

/-- Real coordinate-swap matrix in `O(8, ℝ)` exchanging coordinates `0` and `1`. -/
def e8CoordSwapR : Matrix (Fin 8) (Fin 8) ℝ :=
  e8CoordSwap.map Int.cast

/-- Genuine non-commutativity witness on `Matrix (Fin 8) (Fin 8) ℝ`: `e8Basis` does not
commute with `e8CoordSwapR`. -/
theorem e8Basis_mul_e8CoordSwapR_ne_comm :
    e8Basis * e8CoordSwapR ≠ e8CoordSwapR * e8Basis := by
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M 1 0) h
  dsimp [e8Basis, e8CoordSwapR, e8CoordSwap, e8DoubledBasis] at h10
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.sum_univ_eight] at h10
  norm_num at h10

theorem e8Gram_isSymm : e8Gram.IsSymm :=
  Matrix.isSymm_mul_transpose_self e8Basis

theorem e8Gram_posDef : e8Gram.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos e8Gram_isSymm fun v hv => ?_
  have hdetT : e8Basisᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, e8Basis_det]
    norm_num
  have hne : e8Basisᵀ *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    let hunit : IsUnit e8Basisᵀ.det := isUnit_iff_ne_zero.mpr hdetT
    have hinv := congrArg (fun w => e8Basisᵀ⁻¹ *ᵥ w) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hinv
  have hquad : v ⬝ᵥ (e8Gram *ᵥ v) = (e8Basisᵀ *ᵥ v) ⬝ᵥ (e8Basisᵀ *ᵥ v) := by
    dsimp [e8Gram]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [star_trivial, hquad]
  have hnn : ∀ i : Fin 8, 0 ≤ (e8Basisᵀ *ᵥ v) i * (e8Basisᵀ *ᵥ v) i :=
    fun i => mul_self_nonneg _
  have hex : ∃ i : Fin 8, (e8Basisᵀ *ᵥ v) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hpos_i : 0 < (e8Basisᵀ *ᵥ v) i₀ * (e8Basisᵀ *ᵥ v) i₀ := mul_self_pos.mpr hi₀
  exact Finset.sum_pos' (fun i _ => hnn i) ⟨i₀, Finset.mem_univ i₀, hpos_i⟩

/-- Siegel upper-half-space point `Ω = τ₀₀ • G_{E₈} ∈ 𝔓₈` for the `E₈` lattice. -/
def e8SiegelPoint (τ : SiegelUpperHalfSpace 1) : SiegelUpperHalfSpace 8 :=
  latticeSiegelPoint τ e8Gram e8Gram_isSymm e8Gram_posDef

/-- Every nonzero vector in unit-root-scaled `(1 / 2) • e8Lattice` has squared norm `≥ 2`
(contrasting with `Λ₂₄`'s minimal squared norm `4` under `1 / √8` scaling). -/
theorem e8_scaled_normSq_ge_two_of_ne_zero {u : Fin 8 → ℤ} (hu : u ∈ e8Lattice) (hne : u ≠ 0) :
    (2 : ℝ) ≤ ∑ i : Fin 8, ((u i : ℝ) / 2) ^ 2 := by
  have h8 : (8 : ℤ) ∣ ∑ i : Fin 8, u i * u i := e8_eight_dvd_normSq u hu
  have hex : ∃ i₀ : Fin 8, u i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  have hsum_pos : 0 < ∑ i : Fin 8, u i * u i := by
    refine Finset.sum_pos' (fun i _ => mul_self_nonneg (u i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  rcases h8 with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by omega
  have h8le : (8 : ℝ) ≤ ∑ i : Fin 8, (u i : ℝ) * (u i : ℝ) := by
    have hcast : (∑ i : Fin 8, (u i : ℝ) * (u i : ℝ)) = ((8 * k : ℤ) : ℝ) := by
      rw [← hk]
      push_cast
      rfl
    rw [hcast]
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    push_cast
    linarith
  have hdiv : ∑ i : Fin 8, ((u i : ℝ) / 2) ^ 2 = (∑ i : Fin 8, (u i : ℝ) * (u i : ℝ)) / 4 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hdiv]
  linarith

end E8UnimodularGram

section LorentzianII125

/-- Carrier for the Lorentzian even lattice `II_{1,25} = Λ₂₄ ⊕ II_{1,1}` (with the spatial
`Λ₂₄` component in `LeechLattice.numeratorAddSubgroup` under `1 / √8` scaling). -/
abbrev II125 := numeratorAddSubgroup × ℤ × ℤ

/-- Symmetric bilinear pairing on `II_{1,25}` in `1 / 8` integral units:
`8 * ⟨(λ, a, b), (μ, c, d)⟩_{1,25} = ∑ i, λ_i μ_i - 8 * (a d + b c)`. -/
def intHypBilin (x y : II125) : ℤ :=
  (∑ i : Fin 24, x.1.1 i * y.1.1 i) - 8 * (x.2.1 * y.2.2 + x.2.2 * y.2.1)

/-- Lorentzian quadratic form `intHypNormSq x = intHypBilin x x`. -/
def intHypNormSq (x : II125) : ℤ :=
  intHypBilin x x

theorem intHypBilin_symm (x y : II125) : intHypBilin x y = intHypBilin y x := by
  dsimp [intHypBilin]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · ring

theorem intHypBilin_add_left (x y z : II125) :
    intHypBilin (x + y) z = intHypBilin x z + intHypBilin y z := by
  dsimp [intHypBilin]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

theorem intHypBilin_add_right (x y z : II125) :
    intHypBilin x (y + z) = intHypBilin x y + intHypBilin x z := by
  rw [intHypBilin_symm x (y + z), intHypBilin_add_left, intHypBilin_symm y x,
    intHypBilin_symm z x]

theorem intHypBilin_neg_left (x y : II125) :
    intHypBilin (-x) y = -intHypBilin x y := by
  dsimp [intHypBilin]
  simp only [neg_mul, Finset.sum_neg_distrib]
  ring

/-- Every vector of `II_{1,25}` has quadratic norm divisible by `16` (`8 * 2ℤ`), proving
evenness `(1 / 8) * intHypNormSq x ∈ 2ℤ`. -/
theorem intHypNormSq_sixteen_dvd (x : II125) : (16 : ℤ) ∣ intHypNormSq x := by
  dsimp [intHypNormSq, intHypBilin]
  have h16 : (16 : ℤ) ∣ ∑ i : Fin 24, x.1.1 i * x.1.1 i :=
    leech_sixteen_dvd_normSq x.1.2
  have hhyp : (16 : ℤ) ∣ 8 * (x.2.1 * x.2.2 + x.2.2 * x.2.1) :=
    ⟨x.2.1 * x.2.2, by ring⟩
  exact dvd_sub h16 hhyp

/-- Primitive lightlike Weyl vector `e₊ = (0, 1, 0) ∈ II_{1,25}`. -/
def weylPlus : II125 := (0, 1, 0)

/-- Dual lightlike Weyl vector `e₋ = (0, 0, 1) ∈ II_{1,25}`. -/
def weylMinus : II125 := (0, 0, 1)

theorem weylPlus_null : intHypNormSq weylPlus = 0 := by
  simp [intHypNormSq, intHypBilin, weylPlus]

theorem weylMinus_null : intHypNormSq weylMinus = 0 := by
  simp [intHypNormSq, intHypBilin, weylMinus]

theorem weylPlus_weylMinus_pairing : intHypBilin weylPlus weylMinus = -8 := by
  simp [intHypBilin, weylPlus, weylMinus]

theorem intHypBilin_weylPlus_eq (x : II125) :
    intHypBilin weylPlus x = -8 * x.2.2 := by
  simp [intHypBilin, weylPlus]

theorem intHypBilin_weylPlus_eq_zero_iff (x : II125) :
    intHypBilin weylPlus x = 0 ↔ x.2.2 = 0 := by
  rw [intHypBilin_weylPlus_eq]
  omega

/-- Orthogonal complement `weylPlus^⊥ ⊂ II_{1,25}` (`{ (λ, a, 0) }`). -/
def nullPerp : AddSubgroup II125 where
  carrier := {x | intHypBilin weylPlus x = 0}
  zero_mem' := by simp [intHypBilin, weylPlus]
  add_mem' := by
    intro x y hx hy
    change intHypBilin weylPlus (x + y) = 0
    rw [intHypBilin_add_right, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change intHypBilin weylPlus (-x) = 0
    rw [intHypBilin_symm, intHypBilin_neg_left, intHypBilin_symm, hx, neg_zero]

@[simp]
theorem mem_nullPerp_iff (x : II125) : x ∈ nullPerp ↔ x.2.2 = 0 :=
  intHypBilin_weylPlus_eq_zero_iff x

/-- Isotropic subgroup `ℤ • weylPlus ≤ nullPerp`. -/
def nullSpan : AddSubgroup nullPerp :=
  AddSubgroup.zmultiples ⟨weylPlus, by simp [weylPlus]⟩

@[simp]
theorem mem_nullSpan_iff (x : nullPerp) :
    x ∈ nullSpan ↔ x.1.1 = 0 ∧ x.1.2.2 = 0 := by
  rw [nullSpan, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hk1 := congrArg (fun p : nullPerp => p.1) hk
    simp only [AddSubgroup.coe_zsmul] at hk1
    rw [← hk1]
    simp [weylPlus]
  · rintro ⟨h1, h2⟩
    refine ⟨x.1.2.1, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · simpa [weylPlus] using h1.symm
    · apply Prod.ext
      · simp [weylPlus]
      · simpa [weylPlus] using h2.symm

/-- Projection from `weylPlus^⊥` to `Λ₂₄`, descending identically to `(weylPlus^⊥) ⧸ (ℤ • weylPlus)`. -/
def nullPerpProj : nullPerp →+ numeratorAddSubgroup where
  toFun x := x.1.1
  map_zero' := rfl
  map_add' _ _ := rfl

theorem nullPerpProj_surjective : Function.Surjective nullPerpProj := by
  intro x₀
  exact ⟨⟨(x₀, 0, 0), by simp⟩, rfl⟩

theorem nullPerpProj_ker : nullPerpProj.ker = nullSpan := by
  ext x
  rw [AddMonoidHom.mem_ker, mem_nullSpan_iff]
  have hx2 : x.1.2.2 = 0 := (mem_nullPerp_iff x.1).mp x.2
  simp [nullPerpProj, hx2]

/-- Canonical null-vector reduction isomorphism `(weylPlus^⊥ ⧸ ℤ • weylPlus) ≃+ Λ₂₄`. -/
def ii125NullQuotientEquiv : (nullPerp ⧸ nullSpan) ≃+ numeratorAddSubgroup :=
  (QuotientAddGroup.quotientAddEquivOfEq nullPerpProj_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective nullPerpProj nullPerpProj_surjective)

@[simp]
theorem ii125NullQuotientEquiv_mk (x : nullPerp) :
    ii125NullQuotientEquiv (QuotientAddGroup.mk x) = x.1.1 :=
  rfl

/-- Null-vector reduction preserves the even quadratic norm identically on `weylPlus^⊥`:
`intHypNormSq x = ∑ i, (ii125NullQuotientEquiv ⟦x⟧)_i ^ 2`. -/
theorem intHypNormSq_nullPerp_eq (x : nullPerp) :
    intHypNormSq x.1 =
      ∑ i : Fin 24,
        (ii125NullQuotientEquiv (QuotientAddGroup.mk x)).1 i *
          (ii125NullQuotientEquiv (QuotientAddGroup.mk x)).1 i := by
  have hx2 : x.1.2.2 = 0 := (mem_nullPerp_iff x.1).mp x.2
  simp [intHypNormSq, intHypBilin, hx2]

end LorentzianII125

end InfoGeometry.GrandUnification.II125NullReduction
