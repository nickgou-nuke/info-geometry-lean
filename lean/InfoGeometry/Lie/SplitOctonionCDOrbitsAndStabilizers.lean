/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.SplitOctonionCDDerivations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Split-Octonion Derivation Stabilizers and Universal Null Orbit-Stabilizer Theorems

Formalizes the vector and projective-line evaluation maps `evVec` and `evLine` on
`DerO' = Der(𝕆')`, the five stabilizer Lie subalgebras (`stabVec_e1`, `stabVec_e4`,
`stabLine_null`, `stab_e1_e2`, `stab_e1_e4`) with explicit commutator closure (`lie_mem'`)
and kernel bridges, the universal coordinate-free null-case orbit-stabilizer dimension
theorems (`14 = 6 + 8` for `evVec x` and `14 = 5 + 9` for `evLine x`) via
`LinearMap.finrank_range_add_finrank_ker`, and the concrete stabilizer dimensions
(`8`, `8`, `9`, `3`, `3`).

Note on Bourbaki parabolic distinction in `𝔤₂₍₂₎`:
- The **short-root (`α₁`) 7-graded parabolic** `p₁ = stabLine_null` (`2+1+2+4+2+1+2`)
  stabilizes the 1D projective null line `[e₁ + e₄] ∈ ℙ(Im 𝕆')` and hosts `e(2)`.
- Distinct from the **long-root (`α₂`) contact 5-graded parabolic** (`1+4+4+4+1`,
  nilradical `heis₅`) stabilizing an isotropic 2-plane in `Im(𝕆')`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers

open InfoGeometry.Canonical.KleinianWittBornNullIncidence hiding OctS
open InfoGeometry.Lie.SplitOctonionCDDerivations

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### Part 1: Evaluation Maps `evVec` and `evLine` -/

/-- Vector evaluation map `evVec x : DerO' →ₗ[ℝ] Im(𝕆')`, `D ↦ D(x)`. -/
def evVec (x : imOctSubmodule) : DerO' →ₗ[ℝ] imOctSubmodule where
  toFun D := ⟨D.1 x.1, derO'_preserves_imOct D x.2⟩
  map_add' _ _ := by
    apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    rfl

@[simp]
theorem evVec_apply (x : imOctSubmodule) (D : DerO') :
    (evVec x D).1 = D.1 x.1 := rfl

/-- Projective null-line evaluation map `evLine x : DerO' →ₗ[ℝ] Im(𝕆') / (ℝ ∙ x)`. -/
def evLine (x : imOctSubmodule) : DerO' →ₗ[ℝ] (imOctSubmodule ⧸ (ℝ ∙ x)) :=
  (ℝ ∙ x).mkQ.comp (evVec x)

@[simp]
theorem evLine_apply (x : imOctSubmodule) (D : DerO') :
    evLine x D = (ℝ ∙ x).mkQ (evVec x D) := rfl

/-! ### Part 2: Stabilizer Lie Subalgebras and Kernel Bridges -/

/-- Pointwise vector stabilizer `{D ∈ DerO' | D(x) = 0}` as a Lie subalgebra of `DerO'`. -/
def stabVec (x : OctS) : LieSubalgebra ℝ DerO' where
  carrier := {D | D.1 x = 0}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    change (0 : Module.End ℝ OctS) x = 0
    simp
  add_mem' := by
    intro D E hD hE
    simp only [Set.mem_ofPred_eq] at hD hE ⊢
    change (D.1 + E.1) x = 0
    simp [hD, hE]
  smul_mem' := by
    intro r D hD
    simp only [Set.mem_ofPred_eq] at hD ⊢
    change (r • D.1) x = 0
    simp [hD]
  lie_mem' := by
    intro D E hD hE
    simp only [Set.mem_ofPred_eq] at hD hE ⊢
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    change D.1 (E.1 x) - E.1 (D.1 x) = 0
    rw [hD, hE, map_zero, map_zero, sub_self]

@[simp]
theorem mem_stabVec_iff (x : OctS) (D : DerO') : D ∈ stabVec x ↔ D.1 x = 0 := Iff.rfl

/-- Stabilizer `ker(ev_{e₁}) ≅ su(2,1)` of the positive-norm unit `e₁` (`N(e₁) = +1`). -/
def stabVec_e1 : LieSubalgebra ℝ DerO' := stabVec (octBasis 1)

/-- Stabilizer `ker(ev_{e₄}) ≅ sl(3,ℝ)` of the negative-norm unit `e₄` (`N(e₄) = -1`). -/
def stabVec_e4 : LieSubalgebra ℝ DerO' := stabVec (octBasis 4)

/-- Submodule bridge identifying `stabVec x.1` with `LinearMap.ker (evVec x)`. -/
theorem stabVec_toSubmodule_eq_ker (x : imOctSubmodule) :
    (stabVec x.1).toSubmodule = LinearMap.ker (evVec x) := by
  ext D
  simp only [LieSubalgebra.mem_toSubmodule, mem_stabVec_iff, LinearMap.mem_ker,
    Subtype.ext_iff, evVec_apply, ZeroMemClass.coe_zero]

/-- Projective line stabilizer `{D ∈ DerO' | D(x) ∈ ℝ ∙ x}` as a Lie subalgebra of `DerO'`. -/
def stabLine (x : OctS) : LieSubalgebra ℝ DerO' where
  carrier := {D | D.1 x ∈ (ℝ ∙ x : Submodule ℝ OctS)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    change (0 : Module.End ℝ OctS) x ∈ (ℝ ∙ x : Submodule ℝ OctS)
    rw [LinearMap.zero_apply]
    exact Submodule.zero_mem _
  add_mem' := by
    intro D E hD hE
    simp only [Set.mem_ofPred_eq] at hD hE ⊢
    change (D.1 + E.1) x ∈ (ℝ ∙ x : Submodule ℝ OctS)
    rw [LinearMap.add_apply]
    exact Submodule.add_mem _ hD hE
  smul_mem' := by
    intro r D hD
    simp only [Set.mem_ofPred_eq] at hD ⊢
    change (r • D.1) x ∈ (ℝ ∙ x : Submodule ℝ OctS)
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ r hD
  lie_mem' := by
    intro D E hD hE
    simp only [Set.mem_ofPred_eq] at hD hE ⊢
    rw [Submodule.mem_span_singleton] at hD hE ⊢
    rcases hD with ⟨a, ha⟩
    rcases hE with ⟨b, hb⟩
    refine ⟨0, ?_⟩
    rw [zero_smul, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    change 0 = D.1 (E.1 x) - E.1 (D.1 x)
    rw [← hb, ← ha, map_smul, map_smul, ← ha, ← hb, smul_smul, smul_smul, mul_comm b a, sub_self]

@[simp]
theorem mem_stabLine_iff (x : OctS) (D : DerO') :
    D ∈ stabLine x ↔ D.1 x ∈ (ℝ ∙ x : Submodule ℝ OctS) := Iff.rfl

/-- Maximal Bourbaki short-root (`α₁`) 7-graded parabolic `p₁ = ker(evLine_{e₁+e₄})`
(`2+1+2+4+2+1+2`), stabilizing the 1D projective null line `[e₁ + e₄] ∈ ℙ(Im 𝕆')` and
hosting `e(2)` (distinct from the long-root `α₂` contact 5-graded parabolic `1+4+4+4+1`
with nilradical `heis₅` stabilizing an isotropic 2-plane in `Im(𝕆')`). -/
def stabLine_null : LieSubalgebra ℝ DerO' := stabLine (octBasis 1 + octBasis 4)

/-- Submodule bridge identifying `stabLine x.1` with `LinearMap.ker (evLine x)`. -/
theorem stabLine_toSubmodule_eq_ker (x : imOctSubmodule) :
    (stabLine x.1).toSubmodule = LinearMap.ker (evLine x) := by
  ext D
  rw [LieSubalgebra.mem_toSubmodule, mem_stabLine_iff, LinearMap.mem_ker, evLine_apply,
    ← LinearMap.mem_ker (f := (ℝ ∙ x).mkQ), Submodule.ker_mkQ,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Subtype.val ha⟩

/-- Joint two-vector stabilizer `stabVec x ⊓ stabVec y` as a Lie subalgebra of `DerO'`. -/
def stabPair (x y : OctS) : LieSubalgebra ℝ DerO' :=
  stabVec x ⊓ stabVec y

/-- Joint stabilizer `ker(ev_{e₁}) ∩ ker(ev_{e₂}) ≅ so(3)`. -/
def stab_e1_e2 : LieSubalgebra ℝ DerO' := stabPair (octBasis 1) (octBasis 2)

/-- Joint stabilizer `ker(ev_{e₁}) ∩ ker(ev_{e₄}) ≅ so(2,1)`. -/
def stab_e1_e4 : LieSubalgebra ℝ DerO' := stabPair (octBasis 1) (octBasis 4)

/-- Explicit commutator closure for `stab_e1_e2`. -/
theorem stab_e1_e2_lie_mem {D E : DerO'} (hD : D ∈ stab_e1_e2) (hE : E ∈ stab_e1_e2) :
    ⁅D, E⁆ ∈ stab_e1_e2 :=
  stab_e1_e2.lie_mem hD hE

/-- Explicit commutator closure for `stab_e1_e4`. -/
theorem stab_e1_e4_lie_mem {D E : DerO'} (hD : D ∈ stab_e1_e4) (hE : E ∈ stab_e1_e4) :
    ⁅D, E⁆ ∈ stab_e1_e4 :=
  stab_e1_e4.lie_mem hD hE

/-- Submodule bridge identifying `stabPair x.1 y.1` with `LinearMap.ker ((evVec x).prod (evVec y))`. -/
theorem stabPair_toSubmodule_eq_ker (x y : imOctSubmodule) :
    (stabPair x.1 y.1).toSubmodule = LinearMap.ker ((evVec x).prod (evVec y)) := by
  rw [stabPair, LieSubalgebra.inf_toSubmodule, LinearMap.ker_prod,
    stabVec_toSubmodule_eq_ker, stabVec_toSubmodule_eq_ker]

/-! ### Part 3: Orthogonal Complement, Non-Null & Universal Null Orbit-Stabilizer Theorems -/

/-- Polarized pairing functional `y ↦ octPolar x.1 y.1` on `Im(𝕆')`. -/
def polarFun (x : imOctSubmodule) : imOctSubmodule →ₗ[ℝ] ℝ where
  toFun y := octPolar x.1 y.1
  map_add' y z := octPolar_add_right x.1 y.1 z.1
  map_smul' r y := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact octPolar_smul_right r x.1 y.1

@[simp]
theorem polarFun_apply (x y : imOctSubmodule) : polarFun x y = octPolar x.1 y.1 := rfl

/-- Orthogonal complement `{y ∈ Im(𝕆') | octPolar x.1 y.1 = 0}` inside `Im(𝕆')`. -/
def imOrtho (x : imOctSubmodule) : Submodule ℝ imOctSubmodule :=
  LinearMap.ker (polarFun x)

@[simp]
theorem mem_imOrtho_iff (x y : imOctSubmodule) : y ∈ imOrtho x ↔ octPolar x.1 y.1 = 0 :=
  Iff.rfl

/-- For any nonzero imaginary `x`, `dim (imOrtho x) = 6`. -/
theorem imOrtho_finrank (x : imOctSubmodule) (hx : x ≠ 0) :
    Module.finrank ℝ (imOrtho x) = 6 := by
  let etaX : OctS := ![0, x.1 1, x.1 2, x.1 3, -x.1 4, -x.1 5, -x.1 6, -x.1 7]
  have hetaXMem : etaX ∈ imOctSubmodule := by
    rw [mem_imOctSubmodule_iff]
    rfl
  let y0 : imOctSubmodule := ⟨etaX, hetaXMem⟩
  have hx0 : x.1 0 = 0 := x.2
  have hPos : polarFun x y0 ≠ 0 := by
    intro hZero
    have hSum : x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 +
        x.1 4 ^ 2 + x.1 5 ^ 2 + x.1 6 ^ 2 + x.1 7 ^ 2 = 0 := by
      have hCalc : polarFun x y0 =
          x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 +
            x.1 4 ^ 2 + x.1 5 ^ 2 + x.1 6 ^ 2 + x.1 7 ^ 2 := by
        simp [polarFun, octPolar, y0, etaX, hx0]
        ring
      linarith
    have hnn : ∀ i : Fin 8, 0 ≤ x.1 i ^ 2 := fun i => sq_nonneg (x.1 i)
    have h1 : x.1 1 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7])
    have h2 : x.1 2 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7])
    have h3 : x.1 3 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7])
    have h4 : x.1 4 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7])
    have h5 : x.1 5 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7])
    have h6 : x.1 6 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7])
    have h7 : x.1 7 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hnn 4, hnn 5, hnn 6, hnn 7])
    apply hx
    apply Subtype.ext
    ext i
    fin_cases i <;> assumption
  have hSurj : Function.Surjective (polarFun x) := fun r =>
    ⟨(r / polarFun x y0) • y0, by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hPos]⟩
  have hRange : LinearMap.range (polarFun x) = ⊤ := LinearMap.range_eq_top.mpr hSurj
  have hrk := LinearMap.finrank_range_add_finrank_ker (polarFun x)
  have hTop : Module.finrank ℝ (LinearMap.range (polarFun x)) = 1 := by
    rw [hRange, finrank_top, Module.finrank_self]
  change Module.finrank ℝ (LinearMap.range (polarFun x)) + Module.finrank ℝ (imOrtho x) =
    Module.finrank ℝ imOctSubmodule at hrk
  rw [hTop, finrank_imOctSubmodule] at hrk
  omega

/-- Every derivation image `D(x)` is `octPolar`-orthogonal to `x`. -/
theorem evVec_range_le_imOrtho (x : imOctSubmodule) :
    LinearMap.range (evVec x) ≤ imOrtho x := by
  rintro _ ⟨D, rfl⟩
  rw [mem_imOrtho_iff, evVec_apply]
  have hSkew := derO'_octPolar_skew D x.1 x.1
  rw [octPolar_symm (D.1 x.1) x.1] at hSkew
  exact add_self_eq_zero.mp hSkew

private lemma octAssoc_add_right (a b c d : OctS) :
    octAssoc a b (c + d) = octAssoc a b c + octAssoc a b d := by
  simp only [octAssoc_apply, octMul_add, add_octMul]
  abel

private lemma octAssoc_smul_right (a b : OctS) (r : ℝ) (c : OctS) :
    octAssoc a b (r • c) = r • octAssoc a b c := by
  simp only [octAssoc_apply, octMul_smul, smul_octMul, smul_sub]

private lemma octAssoc_add_middle (a b₁ b₂ c : OctS) :
    octAssoc a (b₁ + b₂) c = octAssoc a b₁ c + octAssoc a b₂ c := by
  rw [octAssoc_swap23, octAssoc_add_right, octAssoc_swap23 a c b₁, octAssoc_swap23 a c b₂, neg_add]
  simp only [neg_neg]

private lemma octAssoc_smul_middle (a : OctS) (r : ℝ) (b c : OctS) :
    octAssoc a (r • b) c = r • octAssoc a b c := by
  rw [octAssoc_swap23, octAssoc_smul_right, octAssoc_swap23 a c b, smul_neg]
  simp only [neg_neg]

private lemma octComm_add_right (a b₁ b₂ : OctS) :
    octComm a (b₁ + b₂) = octComm a b₁ + octComm a b₂ := by
  simp only [octComm, octMul_add, add_octMul]
  abel

private lemma octComm_add_left (a₁ a₂ b : OctS) :
    octComm (a₁ + a₂) b = octComm a₁ b + octComm a₂ b := by
  simp only [octComm, add_octMul, octMul_add]
  abel

private lemma octComm_smul_right (a : OctS) (r : ℝ) (b : OctS) :
    octComm a (r • b) = r • octComm a b := by
  simp only [octComm, octMul_smul, smul_octMul, smul_sub]

private lemma octComm_smul_left (r : ℝ) (a b : OctS) :
    octComm (r • a) b = r • octComm a b := by
  simp only [octComm, smul_octMul, octMul_smul, smul_sub]

private lemma baezDer_add_middle (a b₁ b₂ c : OctS) :
    baezDer a (b₁ + b₂) c = baezDer a b₁ c + baezDer a b₂ c := by
  simp only [baezDer_apply, octComm_add_right, octComm_add_left, octAssoc_add_middle, smul_add]
  abel

private lemma baezDer_smul_middle (a : OctS) (r : ℝ) (b c : OctS) :
    baezDer a (r • b) c = r • baezDer a b c := by
  simp only [baezDer_apply, octComm_smul_right, octComm_smul_left, octAssoc_smul_middle,
    smul_sub, smul_comm r (3 : ℝ)]

/-- For any orthogonal imaginary vectors `x, y ∈ Im(𝕆')` (`⟨x, y⟩ = 0`),
`baezDer x y x = (4 * octNorm x) • y`. -/
theorem baezDer_ortho_im {x y : OctS} (hx : x 0 = 0) (hy : y 0 = 0)
    (hxy : octPolar x y = 0) :
    baezDer x y x = (4 * octNorm x) • y := by
  have hAnti : octMul x y + octMul y x = 0 := by
    rw [octMul_anticomm_im hx hy, hxy]
    simp
  have hyx : octMul y x = -octMul x y := eq_neg_of_add_eq_zero_right hAnti
  have hComm : octComm x y = (2 : ℝ) • octMul x y := by
    rw [octComm_apply, hyx, sub_neg_eq_add, two_smul]
  have hAssoc : octAssoc x y x = 0 := by
    rw [octAssoc_apply, octMul_flexible, sub_self]
  have hInner : octMul (octMul x y) x - octMul x (octMul x y) = (2 * octNorm x) • y := by
    have hFlex : octMul (octMul x y) x = -octMul x (octMul x y) := by
      rw [octMul_flexible, hyx, octMul_neg]
    have hLeft : octMul x (octMul x y) = (-octNorm x) • y := by
      rw [octMul_left_alternative, octMul_self_im hx, smul_octMul, octMul_one_left]
    rw [hFlex, hLeft]
    module
  rw [baezDer_apply, hComm, hAssoc, smul_zero, sub_zero, octComm_smul_left,
    octComm_apply (octMul x y) x, hInner]
  module

/-- For any non-null imaginary vector `x ∈ Im(𝕆')` (`octNorm x ≠ 0`),
`rank (evVec x) = 6` and `nullity (evVec x) = 8` (`14 = 6 + 8`). -/
theorem nonnull_evVec_rank_nullity (x : imOctSubmodule) (hxnorm : octNorm x.1 ≠ 0) :
    Module.finrank ℝ (LinearMap.range (evVec x)) = 6 ∧
      Module.finrank ℝ (LinearMap.ker (evVec x)) = 8 := by
  have hxNe : x ≠ 0 := by
    intro h0
    apply hxnorm
    have hxVal : x.1 = 0 := congrArg Subtype.val h0
    simp [hxVal, octNorm]
  have hRangeEq : LinearMap.range (evVec x) = imOrtho x := by
    apply le_antisymm (evVec_range_le_imOrtho x)
    intro y hy
    rw [mem_imOrtho_iff] at hy
    refine ⟨(1 / (4 * octNorm x.1)) • baezDerEl x.1 y.1, ?_⟩
    apply Subtype.ext
    rw [map_smul, Submodule.coe_smul, evVec_apply]
    change (1 / (4 * octNorm x.1)) • baezDer x.1 y.1 x.1 = y.1
    rw [baezDer_ortho_im x.2 y.2 hy, smul_smul]
    have h4 : (4 * octNorm x.1) ≠ 0 := mul_ne_zero (by norm_num) hxnorm
    rw [one_div_mul_cancel h4, one_smul]
  have hRank : Module.finrank ℝ (LinearMap.range (evVec x)) = 6 := by
    rw [hRangeEq, imOrtho_finrank x hxNe]
  have hrk := LinearMap.finrank_range_add_finrank_ker (evVec x)
  rw [hRank, finrank_derO'] at hrk
  exact ⟨hRank, by omega⟩

private lemma octMul_apply_zero_im {a b : OctS} (ha : a 0 = 0) (hb : b 0 = 0) :
    (octMul a b) 0 = -octPolar a b := by
  simp [octMul, octPolar, ha, hb]
  ring

private lemma exists_dual_null_im (x : imOctSubmodule) (hx : x ≠ 0) (hxnorm : octNorm x.1 = 0) :
    ∃ y : imOctSubmodule, octNorm y.1 = 0 ∧ octPolar x.1 y.1 = 1 := by
  let r2 : ℝ := x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2
  have hx0 : x.1 0 = 0 := x.2
  have hNegSum : x.1 4 ^ 2 + x.1 5 ^ 2 + x.1 6 ^ 2 + x.1 7 ^ 2 = r2 := by
    have hn : octNorm x.1 = 0 := hxnorm
    simp only [octNorm, hx0] at hn
    dsimp [r2]
    linarith
  have hr2Ne : r2 ≠ 0 := by
    intro hr2Zero
    have hNegZero : x.1 4 ^ 2 + x.1 5 ^ 2 + x.1 6 ^ 2 + x.1 7 ^ 2 = 0 := by
      rw [hNegSum, hr2Zero]
    have hnn : ∀ i : Fin 8, 0 ≤ x.1 i ^ 2 := fun i => sq_nonneg (x.1 i)
    have h1 : x.1 1 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hr2Zero])
    have h2 : x.1 2 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hr2Zero])
    have h3 : x.1 3 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 1, hnn 2, hnn 3, hr2Zero])
    have h4 : x.1 4 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 4, hnn 5, hnn 6, hnn 7, hNegZero])
    have h5 : x.1 5 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 4, hnn 5, hnn 6, hnn 7, hNegZero])
    have h6 : x.1 6 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 4, hnn 5, hnn 6, hnn 7, hNegZero])
    have h7 : x.1 7 = 0 := sq_eq_zero_iff.mp (by linarith [hnn 4, hnn 5, hnn 6, hnn 7, hNegZero])
    apply hx
    apply Subtype.ext
    ext i
    fin_cases i <;> assumption
  let d : ℝ := 2 * r2
  have hdNe : d ≠ 0 := mul_ne_zero (by norm_num) hr2Ne
  let yRaw : OctS :=
    ![0, x.1 1 / d, x.1 2 / d, x.1 3 / d, -x.1 4 / d, -x.1 5 / d, -x.1 6 / d, -x.1 7 / d]
  refine ⟨⟨yRaw, by rw [mem_imOctSubmodule_iff]; rfl⟩, ?_, ?_⟩
  · simp only [octNorm, yRaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hCalc :
        (0 : ℝ) ^ 2 + (x.1 1 / d) ^ 2 + (x.1 2 / d) ^ 2 + (x.1 3 / d) ^ 2 -
          (-x.1 4 / d) ^ 2 - (-x.1 5 / d) ^ 2 - (-x.1 6 / d) ^ 2 - (-x.1 7 / d) ^ 2 =
        (r2 - (x.1 4 ^ 2 + x.1 5 ^ 2 + x.1 6 ^ 2 + x.1 7 ^ 2)) / d ^ 2 := by
      dsimp [r2]
      ring
    rw [hCalc, hNegSum, sub_self, zero_div]
  · simp only [octPolar, yRaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hCalc :
        x.1 0 * 0 + x.1 1 * (x.1 1 / d) + x.1 2 * (x.1 2 / d) + x.1 3 * (x.1 3 / d) -
          x.1 4 * (-x.1 4 / d) - x.1 5 * (-x.1 5 / d) - x.1 6 * (-x.1 6 / d) - x.1 7 * (-x.1 7 / d) =
        (r2 + (x.1 4 ^ 2 + x.1 5 ^ 2 + x.1 6 ^ 2 + x.1 7 ^ 2)) / d := by
      dsimp [r2]
      ring
    rw [hCalc, hNegSum]
    change (r2 + r2) / (2 * r2) = 1
    rw [← two_mul]
    exact div_self hdNe

/-- **Universal null-vector orbit-stabilizer theorem**: for every nonzero null imaginary
split octonion `x ∈ Im(𝕆')` (`x ≠ 0`, `octNorm x = 0`), vector evaluation
`evVec x : DerO' →ₗ[ℝ] Im(𝕆')` has `rank = 6` and `nullity = 8` (`14 = 6 + 8`). -/
theorem null_evVec_rank_nullity (x : imOctSubmodule) (hx : x ≠ 0) (hxnorm : octNorm x.1 = 0) :
    Module.finrank ℝ (LinearMap.range (evVec x)) = 6 ∧
      Module.finrank ℝ (LinearMap.ker (evVec x)) = 8 := by
  obtain ⟨y, hynorm, hxyPolar⟩ := exists_dual_null_im x hx hxnorm
  have hx0 : x.1 0 = 0 := x.2
  have hy0 : y.1 0 = 0 := y.2
  have hxSq : octMul x.1 x.1 = 0 := by
    rw [octMul_self_im hx0, hxnorm, neg_zero, zero_smul]
  have hySq : octMul y.1 y.1 = 0 := by
    rw [octMul_self_im hy0, hynorm, neg_zero, zero_smul]
  have hxyAnti : octMul x.1 y.1 + octMul y.1 x.1 = (-2 : ℝ) • octBasis 0 := by
    rw [octMul_anticomm_im hx0 hy0, hxyPolar]
    congr 1
    ring
  have hyxEq : octMul y.1 x.1 = (-2 : ℝ) • octBasis 0 - octMul x.1 y.1 :=
    eq_sub_of_add_eq' hxyAnti
  have hx_xy : octMul x.1 (octMul x.1 y.1) = 0 := by
    rw [octMul_left_alternative, hxSq, zero_octMul]
  have hxy_x : octMul (octMul x.1 y.1) x.1 = (-2 : ℝ) • x.1 := by
    rw [octMul_flexible, hyxEq, octMul_sub, octMul_smul, octMul_one_right, hx_xy, sub_zero]
  have hxy_y : octMul (octMul x.1 y.1) y.1 = 0 := by
    rw [octMul_right_alternative, hySq, octMul_zero]
  have hy_xy : octMul y.1 (octMul x.1 y.1) = (-2 : ℝ) • y.1 := by
    have hCl := octMul_left_clifford_im hx0 hy0 y.1
    rw [hySq, octMul_zero, zero_add, hxyPolar] at hCl
    convert hCl using 2
    ring
  have hxy_sq : octMul (octMul x.1 y.1) (octMul x.1 y.1) = (-2 : ℝ) • octMul x.1 y.1 := by
    have hAssocZero : octAssoc (octMul x.1 y.1) x.1 y.1 = 0 := by
      rw [octAssoc_cyclic, octAssoc_swap23, octAssoc_apply, hx_xy, zero_octMul,
        hxy_y, octMul_zero, sub_self, neg_zero]
    have hSplit :
        octMul (octMul x.1 y.1) (octMul x.1 y.1) =
          octMul (octMul (octMul x.1 y.1) x.1) y.1 - octAssoc (octMul x.1 y.1) x.1 y.1 := by
      simp only [octAssoc_apply]
      abel
    rw [hSplit, hAssocZero, sub_zero, hxy_x, smul_octMul]
  let u : OctS := octMul x.1 y.1 + octBasis 0
  have huMem : u ∈ imOctSubmodule := by
    rw [mem_imOctSubmodule_iff]
    change (octMul x.1 y.1) 0 + (octBasis 0) 0 = 0
    rw [octMul_apply_zero_im hx0 hy0, hxyPolar]
    simp [octBasis]
  have hu0 : u 0 = 0 := huMem
  let uSub : imOctSubmodule := ⟨u, huMem⟩
  have huSq : octMul u u = octBasis 0 := by
    dsimp [u]
    rw [add_octMul, octMul_add, octMul_add, octMul_one_left, octMul_one_right, octMul_one_left,
      hxy_sq]
    module
  have huNorm : octNorm u = -1 := by
    have hSelf := octMul_self_im hu0
    rw [huSq] at hSelf
    have h0 := congrFun hSelf 0
    simp [octBasis] at h0
    linarith
  have hx_u : octMul x.1 u = x.1 := by
    dsimp [u]
    rw [octMul_add, hx_xy, octMul_one_right, zero_add]
  have hu_x : octMul u x.1 = -x.1 := by
    dsimp [u]
    rw [add_octMul, hxy_x, octMul_one_left]
    module
  have hy_u : octMul y.1 u = -y.1 := by
    dsimp [u]
    rw [octMul_add, hy_xy, octMul_one_right]
    module
  have hu_y : octMul u y.1 = y.1 := by
    dsimp [u]
    rw [add_octMul, hxy_y, octMul_one_left, zero_add]
  have hPolar_xu : octPolar x.1 u = 0 := by
    have hAnti := octMul_anticomm_im hx0 hu0
    rw [hx_u, hu_x, add_neg_cancel] at hAnti
    have h0 := congrFun hAnti.symm 0
    simp [octBasis] at h0
    linarith
  have hPolar_yu : octPolar y.1 u = 0 := by
    have hAnti := octMul_anticomm_im hy0 hu0
    rw [hy_u, hu_y, neg_add_cancel] at hAnti
    have h0 := congrFun hAnti.symm 0
    simp [octBasis] at h0
    linarith
  have h_baez_xy : baezDer x.1 y.1 x.1 = (-4 : ℝ) • x.1 := by
    have hComm : octComm x.1 y.1 = (2 : ℝ) • u := by
      rw [octComm_apply, hyxEq]
      dsimp [u]
      module
    have hAssoc : octAssoc x.1 y.1 x.1 = 0 := by
      rw [octAssoc_apply, octMul_flexible, sub_self]
    rw [baezDer_apply, hComm, hAssoc, smul_zero, sub_zero, octComm_smul_left, octComm_apply,
      hu_x, hx_u]
    module
  have h_baez_yu : baezDer y.1 u x.1 = (4 : ℝ) • u := by
    have hComm : octComm y.1 u = (-2 : ℝ) • y.1 := by
      rw [octComm_apply, hy_u, hu_y]
      module
    have hComm_yx : octComm y.1 x.1 = (-2 : ℝ) • u := by
      rw [octComm_apply, hyxEq]
      dsimp [u]
      module
    have hAssoc : octAssoc y.1 u x.1 = 0 := by
      rw [octAssoc_apply, hy_u, hu_x, neg_octMul, octMul_neg, sub_self]
    rw [baezDer_apply, hComm, hAssoc, smul_zero, sub_zero, octComm_smul_left, hComm_yx]
    module
  let Hperp : Submodule ℝ imOctSubmodule :=
    imOrtho x ⊓ imOrtho y ⊓ imOrtho uSub
  have h_uz_mem : ∀ z : imOctSubmodule, z ∈ Hperp →
      ∃ uz : imOctSubmodule, uz.1 = octMul u z.1 ∧ uz ∈ Hperp := by
    intro z hz
    have hz0 : z.1 0 = 0 := z.2
    have hxz : octPolar x.1 z.1 = 0 := hz.1.1
    have hyz : octPolar y.1 z.1 = 0 := hz.1.2
    have huz : octPolar u z.1 = 0 := hz.2
    have h_uz0 : (octMul u z.1) 0 = 0 := by
      rw [octMul_apply_zero_im hu0 hz0, huz, neg_zero]
    have h_yz_anti : octMul z.1 y.1 = -octMul y.1 z.1 := by
      have hA := octMul_anticomm_im hy0 hz0
      rw [hyz] at hA
      simp only [mul_zero, zero_smul] at hA
      exact eq_neg_of_add_eq_zero_right hA
    have h_xz_anti : octMul z.1 x.1 = -octMul x.1 z.1 := by
      have hA := octMul_anticomm_im hx0 hz0
      rw [hxz] at hA
      simp only [mul_zero, zero_smul] at hA
      exact eq_neg_of_add_eq_zero_right hA
    have h_uz_anti : octMul z.1 u = -octMul u z.1 := by
      have hA := octMul_anticomm_im hu0 hz0
      rw [huz] at hA
      simp only [mul_zero, zero_smul] at hA
      exact eq_neg_of_add_eq_zero_right hA
    have h_x_yz : octMul x.1 (octMul y.1 z.1) = -octMul u z.1 - z.1 := by
      have hCl := octMul_left_clifford_im hx0 hz0 y.1
      rw [hxz] at hCl
      simp only [mul_zero, zero_smul] at hCl
      have hxzy : octMul x.1 (octMul z.1 y.1) = -octMul z.1 (octMul x.1 y.1) :=
        eq_neg_of_add_eq_zero_left hCl
      have hyz_flip : octMul y.1 z.1 = -octMul z.1 y.1 := by
        rw [h_yz_anti, neg_neg]
      rw [hyz_flip, octMul_neg, hxzy, neg_neg]
      have hxyu : octMul x.1 y.1 = u - octBasis 0 := by
        dsimp [u]
        abel
      rw [hxyu, octMul_sub, octMul_one_right, h_uz_anti]
    have h_yz_x : octMul (octMul y.1 z.1) x.1 = octMul u z.1 + z.1 := by
      have hAssoc : octAssoc x.1 y.1 z.1 = (2 : ℝ) • octMul u z.1 := by
        rw [octAssoc_apply]
        have hxyu : octMul x.1 y.1 = u - octBasis 0 := by
          dsimp [u]
          abel
        rw [hxyu, sub_octMul, octMul_one_left, h_x_yz]
        rw [two_smul]
        abel
      have hClxy : octMul y.1 (octMul x.1 z.1) = (-2 : ℝ) • z.1 - octMul x.1 (octMul y.1 z.1) := by
        have hCl := octMul_left_clifford_im hx0 hy0 z.1
        rw [hxyPolar] at hCl
        refine eq_sub_of_add_eq' ?_
        convert hCl using 2
        ring
      have h_y_zx : octMul y.1 (octMul z.1 x.1) = -octMul u z.1 + z.1 := by
        rw [h_xz_anti, octMul_neg, hClxy, h_x_yz]
        rw [show (-2 : ℝ) • z.1 = -(z.1 + z.1) by rw [← two_smul ℝ, neg_smul]]
        abel
      have hSplit :
          octMul (octMul y.1 z.1) x.1 = octMul y.1 (octMul z.1 x.1) + octAssoc y.1 z.1 x.1 := by
        simp only [octAssoc_apply]
        abel
      rw [hSplit, octAssoc_cyclic, octAssoc_cyclic, hAssoc, h_y_zx, two_smul]
      abel
    have hPolar_x_uz : octPolar x.1 (octMul u z.1) = 0 := by
      have hSum : octMul x.1 (octMul u z.1) + octMul (octMul u z.1) x.1 = 0 := by
        have hu1 : octMul u z.1 = octMul (octMul y.1 z.1) x.1 - z.1 := by
          rw [h_yz_x]
          abel
        have hu2 : octMul u z.1 = -octMul x.1 (octMul y.1 z.1) - z.1 := by
          rw [h_x_yz]
          abel
        calc
          octMul x.1 (octMul u z.1) + octMul (octMul u z.1) x.1
              = octMul x.1 (octMul (octMul y.1 z.1) x.1 - z.1) +
                  octMul (-octMul x.1 (octMul y.1 z.1) - z.1) x.1 := by
                conv_lhs => arg 1; rw [hu1]
                conv_lhs => arg 2; rw [hu2]
          _ = (octMul x.1 (octMul (octMul y.1 z.1) x.1) -
                  octMul (octMul x.1 (octMul y.1 z.1)) x.1) -
                (octMul x.1 z.1 + octMul z.1 x.1) := by
                rw [octMul_sub, sub_octMul, neg_octMul]
                abel
          _ = 0 := by
                rw [octMul_flexible, sub_self, h_xz_anti, add_neg_cancel, sub_self]
      have hAnti := octMul_anticomm_im hx0 h_uz0
      rw [hSum] at hAnti
      have h0 := congrFun hAnti.symm 0
      simp [octBasis] at h0
      linarith
    have hPolar_y_uz : octPolar y.1 (octMul u z.1) = 0 := by
      have hClxy : octMul y.1 (octMul x.1 z.1) = (-2 : ℝ) • z.1 - octMul x.1 (octMul y.1 z.1) := by
        have hCl := octMul_left_clifford_im hx0 hy0 z.1
        rw [hxyPolar] at hCl
        refine eq_sub_of_add_eq' ?_
        convert hCl using 2
        ring
      have h_y_xz : octMul y.1 (octMul x.1 z.1) = octMul u z.1 - z.1 := by
        rw [hClxy, h_x_yz]
        rw [show (-2 : ℝ) • z.1 = -(z.1 + z.1) by rw [← two_smul ℝ, neg_smul]]
        abel
      have h_xz_y : octMul (octMul x.1 z.1) y.1 = -octMul u z.1 + z.1 := by
        have hAssoc : octAssoc x.1 z.1 y.1 = (-2 : ℝ) • octMul u z.1 := by
          rw [octAssoc_swap23]
          have hAssoc_xyz : octAssoc x.1 y.1 z.1 = (2 : ℝ) • octMul u z.1 := by
            rw [octAssoc_apply]
            have hxyu : octMul x.1 y.1 = u - octBasis 0 := by
              dsimp [u]
              abel
            rw [hxyu, sub_octMul, octMul_one_left, h_x_yz, two_smul]
            abel
          rw [hAssoc_xyz, ← neg_smul]
        have hSplit :
            octMul (octMul x.1 z.1) y.1 = octMul x.1 (octMul z.1 y.1) + octAssoc x.1 z.1 y.1 := by
          simp only [octAssoc_apply]
          abel
        rw [hSplit, h_yz_anti, octMul_neg, h_x_yz, hAssoc]
        module
      have hu1 : octMul u z.1 = -octMul (octMul x.1 z.1) y.1 + z.1 := by
        rw [h_xz_y]
        abel
      have hu2 : octMul u z.1 = octMul y.1 (octMul x.1 z.1) + z.1 := by
        rw [h_y_xz]
        abel
      have hSum : octMul y.1 (octMul u z.1) + octMul (octMul u z.1) y.1 = 0 := by
        calc
          octMul y.1 (octMul u z.1) + octMul (octMul u z.1) y.1
              = octMul y.1 (-octMul (octMul x.1 z.1) y.1 + z.1) +
                  octMul (octMul y.1 (octMul x.1 z.1) + z.1) y.1 := by
                conv_lhs => arg 1; rw [hu1]
                conv_lhs => arg 2; rw [hu2]
          _ = (octMul (octMul y.1 (octMul x.1 z.1)) y.1 -
                  octMul y.1 (octMul (octMul x.1 z.1) y.1)) +
                (octMul y.1 z.1 + octMul z.1 y.1) := by
                rw [octMul_add, octMul_neg, add_octMul]
                abel
          _ = 0 := by
                rw [octMul_flexible, sub_self, h_yz_anti, add_neg_cancel, zero_add]
      have hAnti := octMul_anticomm_im hy0 h_uz0
      rw [hSum] at hAnti
      have h0 := congrFun hAnti.symm 0
      simp [octBasis] at h0
      linarith
    have hPolar_u_uz : octPolar u (octMul u z.1) = 0 := by
      have h_uz' : octMul u z.1 = -octMul z.1 u := by
        rw [h_uz_anti, neg_neg]
      have hSum : octMul u (octMul u z.1) + octMul (octMul u z.1) u = 0 := by
        rw [octMul_left_alternative, huSq, octMul_one_left,
          h_uz', neg_octMul, octMul_right_alternative, huSq, octMul_one_right, add_neg_cancel]
      have hAnti := octMul_anticomm_im hu0 h_uz0
      rw [hSum] at hAnti
      have h0 := congrFun hAnti.symm 0
      simp [octBasis] at h0
      linarith
    exact ⟨⟨octMul u z.1, h_uz0⟩, rfl, ⟨⟨hPolar_x_uz, hPolar_y_uz⟩, hPolar_u_uz⟩⟩
  have h_baez_yz : ∀ z : imOctSubmodule, z ∈ Hperp →
      baezDer y.1 z.1 x.1 = (4 : ℝ) • z.1 - (2 : ℝ) • octMul u z.1 := by
    intro z hz
    have hz0 : z.1 0 = 0 := z.2
    have hxz : octPolar x.1 z.1 = 0 := hz.1.1
    have hyz : octPolar y.1 z.1 = 0 := hz.1.2
    have huz : octPolar u z.1 = 0 := hz.2
    have h_yz_anti : octMul z.1 y.1 = -octMul y.1 z.1 := by
      have hA := octMul_anticomm_im hy0 hz0
      rw [hyz] at hA
      simp only [mul_zero, zero_smul] at hA
      exact eq_neg_of_add_eq_zero_right hA
    have h_xz_anti : octMul z.1 x.1 = -octMul x.1 z.1 := by
      have hA := octMul_anticomm_im hx0 hz0
      rw [hxz] at hA
      simp only [mul_zero, zero_smul] at hA
      exact eq_neg_of_add_eq_zero_right hA
    have h_uz_anti : octMul z.1 u = -octMul u z.1 := by
      have hA := octMul_anticomm_im hu0 hz0
      rw [huz] at hA
      simp only [mul_zero, zero_smul] at hA
      exact eq_neg_of_add_eq_zero_right hA
    have h_x_yz : octMul x.1 (octMul y.1 z.1) = -octMul u z.1 - z.1 := by
      have hCl := octMul_left_clifford_im hx0 hz0 y.1
      rw [hxz] at hCl
      simp only [mul_zero, zero_smul] at hCl
      have hxzy : octMul x.1 (octMul z.1 y.1) = -octMul z.1 (octMul x.1 y.1) :=
        eq_neg_of_add_eq_zero_left hCl
      have hyz_flip : octMul y.1 z.1 = -octMul z.1 y.1 := by
        rw [h_yz_anti, neg_neg]
      rw [hyz_flip, octMul_neg, hxzy, neg_neg]
      have hxyu : octMul x.1 y.1 = u - octBasis 0 := by
        dsimp [u]
        abel
      rw [hxyu, octMul_sub, octMul_one_right, h_uz_anti]
    have hAssoc : octAssoc x.1 y.1 z.1 = (2 : ℝ) • octMul u z.1 := by
      rw [octAssoc_apply]
      have hxyu : octMul x.1 y.1 = u - octBasis 0 := by
        dsimp [u]
        abel
      rw [hxyu, sub_octMul, octMul_one_left, h_x_yz, two_smul]
      abel
    have h_yz_x : octMul (octMul y.1 z.1) x.1 = octMul u z.1 + z.1 := by
      have hClxy : octMul y.1 (octMul x.1 z.1) = (-2 : ℝ) • z.1 - octMul x.1 (octMul y.1 z.1) := by
        have hCl := octMul_left_clifford_im hx0 hy0 z.1
        rw [hxyPolar] at hCl
        refine eq_sub_of_add_eq' ?_
        convert hCl using 2
        ring
      have h_y_zx : octMul y.1 (octMul z.1 x.1) = -octMul u z.1 + z.1 := by
        rw [h_xz_anti, octMul_neg, hClxy, h_x_yz]
        rw [show (-2 : ℝ) • z.1 = -(z.1 + z.1) by rw [← two_smul ℝ, neg_smul]]
        abel
      have hSplit :
          octMul (octMul y.1 z.1) x.1 = octMul y.1 (octMul z.1 x.1) + octAssoc y.1 z.1 x.1 := by
        simp only [octAssoc_apply]
        abel
      rw [hSplit, octAssoc_cyclic, octAssoc_cyclic, hAssoc, h_y_zx, two_smul]
      abel
    have hComm_yz : octComm y.1 z.1 = (2 : ℝ) • octMul y.1 z.1 := by
      rw [octComm_apply, h_yz_anti, sub_neg_eq_add, two_smul]
    rw [baezDer_apply, hComm_yz, octComm_smul_left, octComm_apply, h_yz_x, h_x_yz,
      octAssoc_cyclic, octAssoc_cyclic, hAssoc]
    module
  have hHperp_le : Hperp ≤ LinearMap.range (evVec x) := by
    intro z hz
    obtain ⟨uz, huzEq, huzMem⟩ := h_uz_mem z hz
    let w : OctS := (1 / 12 : ℝ) • ((4 : ℝ) • z.1 + (2 : ℝ) • uz.1)
    refine ⟨baezDerEl y.1 w, ?_⟩
    apply Subtype.ext
    rw [evVec_apply]
    change baezDer y.1 w x.1 = z.1
    dsimp [w]
    rw [baezDer_smul_middle, baezDer_add_middle, baezDer_smul_middle, baezDer_smul_middle,
      h_baez_yz z hz, h_baez_yz uz huzMem, huzEq, octMul_left_alternative, huSq,
      octMul_one_left]
    module
  have hx_range : x ∈ LinearMap.range (evVec x) := by
    refine ⟨(-1 / 4 : ℝ) • baezDerEl x.1 y.1, ?_⟩
    apply Subtype.ext
    rw [map_smul, Submodule.coe_smul, evVec_apply]
    change (-1 / 4 : ℝ) • baezDer x.1 y.1 x.1 = x.1
    rw [h_baez_xy]
    module
  have hu_range : uSub ∈ LinearMap.range (evVec x) := by
    refine ⟨(1 / 4 : ℝ) • baezDerEl y.1 u, ?_⟩
    apply Subtype.ext
    rw [map_smul, Submodule.coe_smul, evVec_apply]
    change (1 / 4 : ℝ) • baezDer y.1 u x.1 = u
    rw [h_baez_yu]
    module
  have hRangeEq : LinearMap.range (evVec x) = imOrtho x := by
    apply le_antisymm (evVec_range_le_imOrtho x)
    intro v hv
    rw [mem_imOrtho_iff] at hv
    let a : ℝ := octPolar y.1 v.1
    let b : ℝ := -octPolar u v.1
    let z0 : imOctSubmodule := v - a • x - b • uSub
    have hz0Mem : z0 ∈ Hperp := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change octPolar x.1 (v.1 - a • x.1 - b • u) = 0
        rw [sub_eq_add_neg, sub_eq_add_neg, octPolar_add_right, octPolar_add_right,
          ← neg_smul, ← neg_smul, octPolar_smul_right, octPolar_smul_right,
          hv, octPolar_self, hxnorm, hPolar_xu]
        ring
      · change octPolar y.1 (v.1 - a • x.1 - b • u) = 0
        rw [sub_eq_add_neg, sub_eq_add_neg, octPolar_add_right, octPolar_add_right,
          ← neg_smul, ← neg_smul, octPolar_smul_right, octPolar_smul_right,
          octPolar_symm y.1 x.1, hxyPolar, hPolar_yu]
        dsimp [a]
        ring
      · change octPolar u (v.1 - a • x.1 - b • u) = 0
        rw [sub_eq_add_neg, sub_eq_add_neg, octPolar_add_right, octPolar_add_right,
          ← neg_smul, ← neg_smul, octPolar_smul_right, octPolar_smul_right,
          octPolar_symm u x.1, hPolar_xu, octPolar_self, huNorm]
        dsimp [b]
        ring
    have hvEq : v = z0 + a • x + b • uSub := by
      dsimp [z0]
      abel
    rw [hvEq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hHperp_le hz0Mem)
      (Submodule.smul_mem _ a hx_range)) (Submodule.smul_mem _ b hu_range)
  have hRank : Module.finrank ℝ (LinearMap.range (evVec x)) = 6 := by
    rw [hRangeEq, imOrtho_finrank x hx]
  have hrk := LinearMap.finrank_range_add_finrank_ker (evVec x)
  rw [hRank, finrank_derO'] at hrk
  exact ⟨hRank, by omega⟩

/-- **Universal projective null-line orbit-stabilizer theorem**: for every nonzero null
imaginary split octonion `x ∈ Im(𝕆')` (`x ≠ 0`, `octNorm x = 0`), projective line evaluation
`evLine x : DerO' →ₗ[ℝ] Im(𝕆') / (ℝ ∙ x)` has `rank = 5` and `nullity = 9` (`14 = 5 + 9`). -/
theorem null_evLine_rank_nullity (x : imOctSubmodule) (hx : x ≠ 0) (hxnorm : octNorm x.1 = 0) :
    Module.finrank ℝ (LinearMap.range (evLine x)) = 5 ∧
      Module.finrank ℝ (LinearMap.ker (evLine x)) = 9 := by
  have hxOrtho : x ∈ imOrtho x := by
    rw [mem_imOrtho_iff, octPolar_self]
    exact hxnorm
  have hRangeVec : LinearMap.range (evVec x) = imOrtho x := by
    have hLe := evVec_range_le_imOrtho x
    have hFin : Module.finrank ℝ (LinearMap.range (evVec x)) = Module.finrank ℝ (imOrtho x) := by
      rw [(null_evVec_rank_nullity x hx hxnorm).1, imOrtho_finrank x hx]
    exact Submodule.eq_of_le_of_finrank_eq hLe hFin
  let qRes : imOrtho x →ₗ[ℝ] (imOctSubmodule ⧸ (ℝ ∙ x)) :=
    (ℝ ∙ x).mkQ.comp (imOrtho x).subtype
  have hRangeEq : LinearMap.range (evLine x) = LinearMap.range qRes := by
    dsimp [qRes]
    rw [evLine, LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype, hRangeVec]
  let xO : imOrtho x := ⟨x, hxOrtho⟩
  have hKerEq : LinearMap.ker qRes = (ℝ ∙ xO : Submodule ℝ (imOrtho x)) := by
    dsimp [qRes]
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    ext ⟨v, hv⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, congrArg Subtype.val ha⟩
  have hKerMap : (LinearMap.ker qRes).map (imOrtho x).subtype =
      (ℝ ∙ x : Submodule ℝ imOctSubmodule) := by
    rw [hKerEq, Submodule.map_span, Set.image_singleton, Submodule.subtype_apply]
  have hKerEquiv : LinearMap.ker qRes ≃ₗ[ℝ] (ℝ ∙ x : Submodule ℝ imOctSubmodule) :=
    (Submodule.equivMapOfInjective (imOrtho x).subtype (Submodule.injective_subtype _)
      (LinearMap.ker qRes)).trans (LinearEquiv.ofEq _ _ hKerMap)
  have hKerFin : Module.finrank ℝ (LinearMap.ker qRes) = 1 := by
    rw [LinearEquiv.finrank_eq hKerEquiv, finrank_span_singleton hx]
  have hrkQ : Module.finrank ℝ (LinearMap.range qRes) + Module.finrank ℝ (LinearMap.ker qRes) =
      Module.finrank ℝ (imOrtho x) := by
    convert LinearMap.finrank_range_add_finrank_ker
      (K := ℝ) (V := ↥(imOrtho x)) (V₂ := ↥imOctSubmodule ⧸ (ℝ ∙ x))
      { toFun := qRes.toFun
        map_add' := fun a b => by
          change (ℝ ∙ x).mkQ (a.1 + b.1) = (ℝ ∙ x).mkQ a.1 + (ℝ ∙ x).mkQ b.1
          exact (ℝ ∙ x).mkQ.map_add a.1 b.1
        map_smul' := fun r a => by
          change (ℝ ∙ x).mkQ (r • a.1) = r • (ℝ ∙ x).mkQ a.1
          exact (ℝ ∙ x).mkQ.map_smul r a.1 }
  rw [hKerFin, imOrtho_finrank x hx, ← hRangeEq] at hrkQ
  have hRank : Module.finrank ℝ (LinearMap.range (evLine x)) = 5 := by omega
  have hrkL := LinearMap.finrank_range_add_finrank_ker (evLine x)
  rw [hRank, finrank_derO'] at hrkL
  exact ⟨hRank, by omega⟩

/-! ### Part 4: Concrete Stabilizer Dimensions via `LinearMap.finrank_range_add_finrank_ker` -/

private def e1Im : imOctSubmodule := ⟨octBasis 1, by simp [octBasis]⟩
private def e2Im : imOctSubmodule := ⟨octBasis 2, by simp [octBasis]⟩
private def e4Im : imOctSubmodule := ⟨octBasis 4, by simp [octBasis]⟩
private def nullIm : imOctSubmodule := ⟨octBasis 1 + octBasis 4, by simp [octBasis]⟩

private lemma e1Im_val : e1Im.1 = octBasis 1 := rfl
private lemma e2Im_val : e2Im.1 = octBasis 2 := rfl
private lemma e4Im_val : e4Im.1 = octBasis 4 := rfl

private lemma evVec_baezDerEl (x : imOctSubmodule) (a b : OctS) :
    (evVec x (baezDerEl a b)).1 = baezDer a b x.1 := rfl

/-- `dim stabVec_e1 = 8` (`su(2,1)`), derived via `LinearMap.finrank_range_add_finrank_ker`. -/
theorem finrank_stabVec_e1 : Module.finrank ℝ stabVec_e1 = 8 := by
  have hNorm : octNorm e1Im.1 ≠ 0 := by
    simp [e1Im, octNorm, octBasis]
  have hNull := (nonnull_evVec_rank_nullity e1Im hNorm).2
  change Module.finrank ℝ stabVec_e1.toSubmodule = 8
  rw [stabVec_e1, show octBasis 1 = e1Im.1 from rfl, stabVec_toSubmodule_eq_ker]
  exact hNull

/-- `dim stabVec_e4 = 8` (`sl(3,ℝ)`), derived via `LinearMap.finrank_range_add_finrank_ker`. -/
theorem finrank_stabVec_e4 : Module.finrank ℝ stabVec_e4 = 8 := by
  have hNorm : octNorm e4Im.1 ≠ 0 := by
    simp [e4Im, octNorm, octBasis]
  have hNull := (nonnull_evVec_rank_nullity e4Im hNorm).2
  change Module.finrank ℝ stabVec_e4.toSubmodule = 8
  rw [stabVec_e4, show octBasis 4 = e4Im.1 from rfl, stabVec_toSubmodule_eq_ker]
  exact hNull

/-- `dim stabLine_null = 9` (`p₁`), derived via `LinearMap.finrank_range_add_finrank_ker`. -/
theorem finrank_stabLine_null : Module.finrank ℝ stabLine_null = 9 := by
  have hNe : nullIm ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : imOctSubmodule => v.1 1) h0
    simp [nullIm, octBasis] at h1
  have hNorm : octNorm nullIm.1 = 0 := by
    simp [nullIm, octNorm, octBasis]
  have hNull := (null_evLine_rank_nullity nullIm hNe hNorm).2
  change Module.finrank ℝ stabLine_null.toSubmodule = 9
  rw [stabLine_null, show octBasis 1 + octBasis 4 = nullIm.1 from rfl,
    stabLine_toSubmodule_eq_ker]
  exact hNull

private def pairConstraints (x y : imOctSubmodule) :
    (imOctSubmodule × imOctSubmodule) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![octPolar x.1 p.1.1, octPolar y.1 p.2.1,
    octPolar p.1.1 y.1 + octPolar x.1 p.2.1]
  map_add' p q := by
    ext i
    fin_cases i
    · simp [octPolar_add_right]
    · simp [octPolar_add_right]
    · simp [octPolar_add_right, octPolar_add_left]; ring
  map_smul' r p := by
    ext i
    fin_cases i
    · simp [octPolar_smul_right]
    · simp [octPolar_smul_right]
    · simp [octPolar_smul_right, octPolar_smul_left]; ring

private lemma evPair_range_le_ker_pairConstraints (x y : imOctSubmodule) :
    LinearMap.range ((evVec x).prod (evVec y)) ≤ LinearMap.ker (pairConstraints x y) := by
  rintro _ ⟨D, rfl⟩
  rw [LinearMap.mem_ker]
  ext i
  fin_cases i
  · dsimp [pairConstraints]
    have hSkew := derO'_octPolar_skew D x.1 x.1
    rw [octPolar_symm (D.1 x.1) x.1] at hSkew
    exact add_self_eq_zero.mp hSkew
  · dsimp [pairConstraints]
    have hSkew := derO'_octPolar_skew D y.1 y.1
    rw [octPolar_symm (D.1 y.1) y.1] at hSkew
    exact add_self_eq_zero.mp hSkew
  · dsimp [pairConstraints]
    exact derO'_octPolar_skew D x.1 y.1

private def castIntVec (v : Fin 8 → ℤ) : OctS := fun r => (v r : ℝ)

private lemma octMul_castInt (x y : Fin 8 → ℤ) :
    octMul (castIntVec x) (castIntVec y) = castIntVec (octMul x y) := by
  ext r
  fin_cases r <;> simp [octMul, castIntVec]

private def octCommInt (x y : Fin 8 → ℤ) : Fin 8 → ℤ := octMul x y - octMul y x

private def octAssocInt (x y z : Fin 8 → ℤ) : Fin 8 → ℤ :=
  octMul (octMul x y) z - octMul x (octMul y z)

private def baezDerInt (a b c : Fin 8 → ℤ) : Fin 8 → ℤ :=
  octCommInt (octCommInt a b) c - (3 : ℤ) • octAssocInt a b c

private lemma octComm_castInt (x y : Fin 8 → ℤ) :
    octComm (castIntVec x) (castIntVec y) = castIntVec (octCommInt x y) := by
  ext r
  have hm1 := congrFun (octMul_castInt x y) r
  have hm2 := congrFun (octMul_castInt y x) r
  simp only [octComm_apply, octCommInt, Pi.sub_apply] at hm1 hm2 ⊢
  rw [hm1, hm2]
  simp [castIntVec]

private lemma octAssoc_castInt (x y z : Fin 8 → ℤ) :
    octAssoc (castIntVec x) (castIntVec y) (castIntVec z) = castIntVec (octAssocInt x y z) := by
  ext r
  have h1 : octMul (octMul (castIntVec x) (castIntVec y)) (castIntVec z) r =
      castIntVec (octMul (octMul x y) z) r := by
    rw [octMul_castInt, octMul_castInt]
  have h2 : octMul (castIntVec x) (octMul (castIntVec y) (castIntVec z)) r =
      castIntVec (octMul x (octMul y z)) r := by
    rw [octMul_castInt, octMul_castInt]
  simp only [octAssoc_apply, octAssocInt, Pi.sub_apply] at h1 h2 ⊢
  rw [h1, h2]
  simp [castIntVec]

private lemma baezDer_castInt (a b c : Fin 8 → ℤ) :
    baezDer (castIntVec a) (castIntVec b) (castIntVec c) = castIntVec (baezDerInt a b c) := by
  ext r
  have hc : octComm (octComm (castIntVec a) (castIntVec b)) (castIntVec c) r =
      castIntVec (octCommInt (octCommInt a b) c) r := by
    rw [octComm_castInt, octComm_castInt]
  have ha := congrFun (octAssoc_castInt a b c) r
  simp only [baezDer_apply, baezDerInt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hc ha ⊢
  rw [hc, ha]
  simp [castIntVec]

private def eZ (i : Fin 8) : Fin 8 → ℤ := Pi.single i 1

private lemma octBasis_eq_castInt (i : Fin 8) : octBasis i = castIntVec (eZ i) := by
  ext r
  simp [octBasis, castIntVec, eZ, Pi.single_apply, apply_ite]

private lemma baezDer_basis_eq_castInt (i j k : Fin 8) :
    baezDer (octBasis i) (octBasis j) (octBasis k) =
      castIntVec (baezDerInt (eZ i) (eZ j) (eZ k)) := by
  rw [octBasis_eq_castInt i, octBasis_eq_castInt j, octBasis_eq_castInt k, baezDer_castInt]

private lemma baez_1_2_1 : baezDerInt (eZ 1) (eZ 2) (eZ 1) = (4 : ℤ) • eZ 2 := by decide
private lemma baez_1_2_2 : baezDerInt (eZ 1) (eZ 2) (eZ 2) = (-4 : ℤ) • eZ 1 := by decide
private lemma baez_1_3_1 : baezDerInt (eZ 1) (eZ 3) (eZ 1) = (4 : ℤ) • eZ 3 := by decide
private lemma baez_1_3_2 : baezDerInt (eZ 1) (eZ 3) (eZ 2) = 0 := by decide
private lemma baez_2_3_1 : baezDerInt (eZ 2) (eZ 3) (eZ 1) = 0 := by decide
private lemma baez_2_3_2 : baezDerInt (eZ 2) (eZ 3) (eZ 2) = (4 : ℤ) • eZ 3 := by decide
private lemma baez_1_4_1 : baezDerInt (eZ 1) (eZ 4) (eZ 1) = (4 : ℤ) • eZ 4 := by decide
private lemma baez_1_4_2 : baezDerInt (eZ 1) (eZ 4) (eZ 2) = (2 : ℤ) • eZ 7 := by decide
private lemma baez_2_7_1 : baezDerInt (eZ 2) (eZ 7) (eZ 1) = (2 : ℤ) • eZ 4 := by decide
private lemma baez_2_7_2 : baezDerInt (eZ 2) (eZ 7) (eZ 2) = (4 : ℤ) • eZ 7 := by decide
private lemma baez_1_5_1 : baezDerInt (eZ 1) (eZ 5) (eZ 1) = (4 : ℤ) • eZ 5 := by decide
private lemma baez_1_5_2 : baezDerInt (eZ 1) (eZ 5) (eZ 2) = (-2 : ℤ) • eZ 6 := by decide
private lemma baez_2_6_1 : baezDerInt (eZ 2) (eZ 6) (eZ 1) = (-2 : ℤ) • eZ 5 := by decide
private lemma baez_2_6_2 : baezDerInt (eZ 2) (eZ 6) (eZ 2) = (4 : ℤ) • eZ 6 := by decide
private lemma baez_1_6_1 : baezDerInt (eZ 1) (eZ 6) (eZ 1) = (4 : ℤ) • eZ 6 := by decide
private lemma baez_1_6_2 : baezDerInt (eZ 1) (eZ 6) (eZ 2) = (2 : ℤ) • eZ 5 := by decide
private lemma baez_2_5_1 : baezDerInt (eZ 2) (eZ 5) (eZ 1) = (2 : ℤ) • eZ 6 := by decide
private lemma baez_2_5_2 : baezDerInt (eZ 2) (eZ 5) (eZ 2) = (4 : ℤ) • eZ 5 := by decide
private lemma baez_1_7_1 : baezDerInt (eZ 1) (eZ 7) (eZ 1) = (4 : ℤ) • eZ 7 := by decide
private lemma baez_1_7_2 : baezDerInt (eZ 1) (eZ 7) (eZ 2) = (-2 : ℤ) • eZ 4 := by decide
private lemma baez_2_4_1 : baezDerInt (eZ 2) (eZ 4) (eZ 1) = (-2 : ℤ) • eZ 7 := by decide
private lemma baez_2_4_2 : baezDerInt (eZ 2) (eZ 4) (eZ 2) = (4 : ℤ) • eZ 4 := by decide

private lemma baez_1_4_4 : baezDerInt (eZ 1) (eZ 4) (eZ 4) = (4 : ℤ) • eZ 1 := by decide
private lemma baez_1_5_4 : baezDerInt (eZ 1) (eZ 5) (eZ 4) = 0 := by decide
private lemma baez_4_5_1 : baezDerInt (eZ 4) (eZ 5) (eZ 1) = 0 := by decide
private lemma baez_4_5_4 : baezDerInt (eZ 4) (eZ 5) (eZ 4) = (-4 : ℤ) • eZ 5 := by decide
private lemma baez_1_2_4 : baezDerInt (eZ 1) (eZ 2) (eZ 4) = (-2 : ℤ) • eZ 7 := by decide
private lemma baez_4_7_1 : baezDerInt (eZ 4) (eZ 7) (eZ 1) = (2 : ℤ) • eZ 2 := by decide
private lemma baez_4_7_4 : baezDerInt (eZ 4) (eZ 7) (eZ 4) = (-4 : ℤ) • eZ 7 := by decide
private lemma baez_1_3_4 : baezDerInt (eZ 1) (eZ 3) (eZ 4) = (2 : ℤ) • eZ 6 := by decide
private lemma baez_4_6_1 : baezDerInt (eZ 4) (eZ 6) (eZ 1) = (-2 : ℤ) • eZ 3 := by decide
private lemma baez_4_6_4 : baezDerInt (eZ 4) (eZ 6) (eZ 4) = (-4 : ℤ) • eZ 6 := by decide
private lemma baez_1_6_4 : baezDerInt (eZ 1) (eZ 6) (eZ 4) = (2 : ℤ) • eZ 3 := by decide
private lemma baez_3_4_1 : baezDerInt (eZ 3) (eZ 4) (eZ 1) = (2 : ℤ) • eZ 6 := by decide
private lemma baez_3_4_4 : baezDerInt (eZ 3) (eZ 4) (eZ 4) = (4 : ℤ) • eZ 3 := by decide
private lemma baez_1_7_4 : baezDerInt (eZ 1) (eZ 7) (eZ 4) = (-2 : ℤ) • eZ 2 := by decide
private lemma baez_2_4_4 : baezDerInt (eZ 2) (eZ 4) (eZ 4) = (4 : ℤ) • eZ 2 := by decide

private lemma castInt_smul_eZ (k : ℤ) (i : Fin 8) :
    castIntVec (k • eZ i) = (k : ℝ) • octBasis i := by
  ext r
  by_cases h : r = i <;> simp [castIntVec, eZ, octBasis, h]

private lemma castInt_zero : castIntVec 0 = (0 : OctS) := by
  ext r
  rfl

private def witness12 (m : Fin 11) : DerO' :=
  match m.val with
  | 0 => baezDerEl (octBasis 1) (octBasis 2)
  | 1 => baezDerEl (octBasis 1) (octBasis 3)
  | 2 => baezDerEl (octBasis 2) (octBasis 3)
  | 3 => (2 : ℝ) • baezDerEl (octBasis 1) (octBasis 4) - baezDerEl (octBasis 2) (octBasis 7)
  | 4 => (2 : ℝ) • baezDerEl (octBasis 2) (octBasis 7) - baezDerEl (octBasis 1) (octBasis 4)
  | 5 => (2 : ℝ) • baezDerEl (octBasis 1) (octBasis 5) + baezDerEl (octBasis 2) (octBasis 6)
  | 6 => (2 : ℝ) • baezDerEl (octBasis 2) (octBasis 6) + baezDerEl (octBasis 1) (octBasis 5)
  | 7 => (2 : ℝ) • baezDerEl (octBasis 1) (octBasis 6) - baezDerEl (octBasis 2) (octBasis 5)
  | 8 => (2 : ℝ) • baezDerEl (octBasis 2) (octBasis 5) - baezDerEl (octBasis 1) (octBasis 6)
  | 9 => (2 : ℝ) • baezDerEl (octBasis 1) (octBasis 7) + baezDerEl (octBasis 2) (octBasis 4)
  | _ => (2 : ℝ) • baezDerEl (octBasis 2) (octBasis 4) + baezDerEl (octBasis 1) (octBasis 7)

private def coordProj12 : (imOctSubmodule × imOctSubmodule) →ₗ[ℝ] (Fin 11 → ℝ) where
  toFun p m :=
    match m.val with
    | 0 => p.1.1 2
    | 1 => p.1.1 3
    | 2 => p.2.1 3
    | 3 => p.1.1 4
    | 4 => p.2.1 7
    | 5 => p.1.1 5
    | 6 => p.2.1 6
    | 7 => p.1.1 6
    | 8 => p.2.1 5
    | 9 => p.1.1 7
    | _ => p.2.1 4
  map_add' p q := by
    ext m
    fin_cases m <;> rfl
  map_smul' r p := by
    ext m
    fin_cases m <;> rfl

private lemma evPair12_witness (m : Fin 11) :
    ((evVec e1Im).prod (evVec e2Im)) (witness12 m) =
      match m.val with
        | 0 => (⟨(4 : ℝ) • octBasis 2, by simp [octBasis]⟩, ⟨(-4 : ℝ) • octBasis 1, by simp [octBasis]⟩)
        | 1 => (⟨(4 : ℝ) • octBasis 3, by simp [octBasis]⟩, 0)
        | 2 => (0, ⟨(4 : ℝ) • octBasis 3, by simp [octBasis]⟩)
        | 3 => (⟨(6 : ℝ) • octBasis 4, by simp [octBasis]⟩, 0)
        | 4 => (0, ⟨(6 : ℝ) • octBasis 7, by simp [octBasis]⟩)
        | 5 => (⟨(6 : ℝ) • octBasis 5, by simp [octBasis]⟩, 0)
        | 6 => (0, ⟨(6 : ℝ) • octBasis 6, by simp [octBasis]⟩)
        | 7 => (⟨(6 : ℝ) • octBasis 6, by simp [octBasis]⟩, 0)
        | 8 => (0, ⟨(6 : ℝ) • octBasis 5, by simp [octBasis]⟩)
        | 9 => (⟨(6 : ℝ) • octBasis 7, by simp [octBasis]⟩, 0)
        | _ => (0, ⟨(6 : ℝ) • octBasis 4, by simp [octBasis]⟩) := by
  fin_cases m <;>
    (dsimp only [witness12]; rw [LinearMap.prod_apply, Function.prod_apply];
      apply Prod.ext <;> apply Subtype.ext <;>
      simp only [map_add, map_sub, map_smul, Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_smul, ZeroMemClass.coe_zero, evVec_baezDerEl, e1Im_val, e2Im_val] <;>
      simp only [baezDer_basis_eq_castInt, baez_1_2_1, baez_1_2_2, baez_1_3_1, baez_1_3_2,
        baez_2_3_1, baez_2_3_2, baez_1_4_1, baez_1_4_2, baez_2_7_1, baez_2_7_2,
        baez_1_5_1, baez_1_5_2, baez_2_6_1, baez_2_6_2, baez_1_6_1, baez_1_6_2,
        baez_2_5_1, baez_2_5_2, baez_1_7_1, baez_1_7_2, baez_2_4_1, baez_2_4_2,
        castInt_smul_eZ, castInt_zero] <;>
      push_cast <;> module)

private lemma coordProj12_witness_diag (m m' : Fin 11) :
    coordProj12 (((evVec e1Im).prod (evVec e2Im)) (witness12 m)) m' =
      if m = m' then (if m.val < 3 then (4 : ℝ) else 6) else 0 := by
  rw [evPair12_witness m]
  fin_cases m <;> fin_cases m' <;>
    simp only [coordProj12, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero,
      Pi.zero_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, octBasis,
      Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  all_goals norm_num

/-- `dim stab_e1_e2 = 3` (`so(3)`), derived via `LinearMap.finrank_range_add_finrank_ker`
(`rank 11 + nullity 3 = 14`). -/
theorem finrank_stab_e1_e2 : Module.finrank ℝ stab_e1_e2 = 3 := by
  let ev12 := (evVec e1Im).prod (evVec e2Im)
  have hSurj : Function.Surjective (pairConstraints e1Im e2Im) := fun c => by
    refine ⟨(c 0 • e1Im + c 2 • e2Im, c 1 • e2Im), ?_⟩
    ext i
    fin_cases i <;>
      simp [pairConstraints, e1Im, e2Im, octPolar, octBasis]
  have hRangeC : LinearMap.range (pairConstraints e1Im e2Im) = ⊤ :=
    LinearMap.range_eq_top.mpr hSurj
  have hrkC := LinearMap.finrank_range_add_finrank_ker (pairConstraints e1Im e2Im)
  have hDomC : Module.finrank ℝ (imOctSubmodule × imOctSubmodule) = 14 := by
    rw [Module.finrank_prod, finrank_imOctSubmodule]
  have hTopC : Module.finrank ℝ (LinearMap.range (pairConstraints e1Im e2Im)) = 3 := by
    rw [hRangeC, finrank_top, Module.finrank_fin_fun]
  have hKerC : Module.finrank ℝ (LinearMap.ker (pairConstraints e1Im e2Im)) = 11 := by omega
  have hUB : Module.finrank ℝ (LinearMap.range ev12) ≤ 11 := by
    rw [← hKerC]
    exact Submodule.finrank_mono (evPair_range_le_ker_pairConstraints e1Im e2Im)
  have hLI : LinearIndependent ℝ (fun m : Fin 11 => coordProj12 (ev12 (witness12 m))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m0
    have hEv := congrFun hc m0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hEv
    have hEntry : ∀ m : Fin 11,
        coordProj12 (ev12 (witness12 m)) m0 =
          if m = m0 then (if m.val < 3 then (4 : ℝ) else 6) else 0 := fun m =>
      coordProj12_witness_diag m m0
    simp_rw [hEntry] at hEv
    have hMul : c m0 * (if m0.val < 3 then (4 : ℝ) else 6) = 0 := by
      simpa using hEv
    have hNe : (if m0.val < 3 then (4 : ℝ) else 6) ≠ 0 := by
      split_ifs <;> norm_num
    exact (mul_eq_zero.mp hMul).resolve_right hNe
  have hLB : 11 ≤ Module.finrank ℝ (LinearMap.range ev12) := by
    let g : Fin 11 → LinearMap.range ev12 := fun m => ⟨ev12 (witness12 m), ⟨witness12 m, rfl⟩⟩
    have hLIG : LinearIndependent ℝ g :=
      LinearIndependent.of_comp (coordProj12.comp (LinearMap.range ev12).subtype) hLI
    simpa using hLIG.fintype_card_le_finrank
  have hRank11 : Module.finrank ℝ (LinearMap.range ev12) = 11 := by omega
  have hrk := LinearMap.finrank_range_add_finrank_ker ev12
  rw [hRank11, finrank_derO'] at hrk
  have hKer3 : Module.finrank ℝ (LinearMap.ker ev12) = 3 := by omega
  change Module.finrank ℝ stab_e1_e2.toSubmodule = 3
  rw [stab_e1_e2, show octBasis 1 = e1Im.1 from rfl, show octBasis 2 = e2Im.1 from rfl,
    stabPair_toSubmodule_eq_ker]
  exact hKer3

private def witness14 (m : Fin 11) : DerO' :=
  match m.val with
  | 0 => baezDerEl (octBasis 1) (octBasis 4)
  | 1 => baezDerEl (octBasis 1) (octBasis 5)
  | 2 => baezDerEl (octBasis 4) (octBasis 5)
  | 3 => (2 : ℝ) • baezDerEl (octBasis 1) (octBasis 2) - baezDerEl (octBasis 4) (octBasis 7)
  | 4 => (2 : ℝ) • baezDerEl (octBasis 4) (octBasis 7) - baezDerEl (octBasis 1) (octBasis 2)
  | 5 => (2 : ℝ) • baezDerEl (octBasis 1) (octBasis 3) + baezDerEl (octBasis 4) (octBasis 6)
  | 6 => (2 : ℝ) • baezDerEl (octBasis 4) (octBasis 6) + baezDerEl (octBasis 1) (octBasis 3)
  | 7 => (2 : ℝ) • baezDerEl (octBasis 1) (octBasis 6) - baezDerEl (octBasis 3) (octBasis 4)
  | 8 => (2 : ℝ) • baezDerEl (octBasis 3) (octBasis 4) - baezDerEl (octBasis 1) (octBasis 6)
  | 9 => (2 : ℝ) • baezDerEl (octBasis 1) (octBasis 7) + baezDerEl (octBasis 2) (octBasis 4)
  | _ => (2 : ℝ) • baezDerEl (octBasis 2) (octBasis 4) + baezDerEl (octBasis 1) (octBasis 7)

private def coordProj14 : (imOctSubmodule × imOctSubmodule) →ₗ[ℝ] (Fin 11 → ℝ) where
  toFun p m :=
    match m.val with
    | 0 => p.1.1 4
    | 1 => p.1.1 5
    | 2 => p.2.1 5
    | 3 => p.1.1 2
    | 4 => p.2.1 7
    | 5 => p.1.1 3
    | 6 => p.2.1 6
    | 7 => p.1.1 6
    | 8 => p.2.1 3
    | 9 => p.1.1 7
    | _ => p.2.1 2
  map_add' p q := by
    ext m
    fin_cases m <;> rfl
  map_smul' r p := by
    ext m
    fin_cases m <;> rfl

private lemma evPair14_witness (m : Fin 11) :
    ((evVec e1Im).prod (evVec e4Im)) (witness14 m) =
      match m.val with
        | 0 => (⟨(4 : ℝ) • octBasis 4, by simp [octBasis]⟩, ⟨(4 : ℝ) • octBasis 1, by simp [octBasis]⟩)
        | 1 => (⟨(4 : ℝ) • octBasis 5, by simp [octBasis]⟩, 0)
        | 2 => (0, ⟨(-4 : ℝ) • octBasis 5, by simp [octBasis]⟩)
        | 3 => (⟨(6 : ℝ) • octBasis 2, by simp [octBasis]⟩, 0)
        | 4 => (0, ⟨(-6 : ℝ) • octBasis 7, by simp [octBasis]⟩)
        | 5 => (⟨(6 : ℝ) • octBasis 3, by simp [octBasis]⟩, 0)
        | 6 => (0, ⟨(-6 : ℝ) • octBasis 6, by simp [octBasis]⟩)
        | 7 => (⟨(6 : ℝ) • octBasis 6, by simp [octBasis]⟩, 0)
        | 8 => (0, ⟨(6 : ℝ) • octBasis 3, by simp [octBasis]⟩)
        | 9 => (⟨(6 : ℝ) • octBasis 7, by simp [octBasis]⟩, 0)
        | _ => (0, ⟨(6 : ℝ) • octBasis 2, by simp [octBasis]⟩) := by
  fin_cases m <;>
    (dsimp only [witness14]; rw [LinearMap.prod_apply, Function.prod_apply];
      apply Prod.ext <;> apply Subtype.ext <;>
      simp only [map_add, map_sub, map_smul, Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_smul, ZeroMemClass.coe_zero, evVec_baezDerEl, e1Im_val, e4Im_val] <;>
      simp only [baezDer_basis_eq_castInt, baez_1_4_1, baez_1_4_4, baez_1_5_1, baez_1_5_4,
        baez_4_5_1, baez_4_5_4, baez_1_2_1, baez_1_2_4, baez_4_7_1, baez_4_7_4,
        baez_1_3_1, baez_1_3_4, baez_4_6_1, baez_4_6_4, baez_1_6_1, baez_1_6_4,
        baez_3_4_1, baez_3_4_4, baez_1_7_1, baez_1_7_4, baez_2_4_1, baez_2_4_4,
        castInt_smul_eZ, castInt_zero] <;>
      push_cast <;> module)

private def witness14Diag (m : Fin 11) : ℝ :=
  match m.val with
  | 0 => 4
  | 1 => 4
  | 2 => -4
  | 4 => -6
  | 6 => -6
  | _ => 6

private lemma coordProj14_witness_diag (m m' : Fin 11) :
    coordProj14 (((evVec e1Im).prod (evVec e4Im)) (witness14 m)) m' =
      if m = m' then witness14Diag m else 0 := by
  rw [evPair14_witness m]
  fin_cases m <;> fin_cases m' <;>
    simp only [coordProj14, witness14Diag, LinearMap.coe_mk, AddHom.coe_mk,
      ZeroMemClass.coe_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      octBasis, Pi.single_apply, Fin.ext_iff, Fin.val_one, Fin.val_two]
  all_goals norm_num

/-- `dim stab_e1_e4 = 3` (`so(2,1)`), derived via `LinearMap.finrank_range_add_finrank_ker`
(`rank 11 + nullity 3 = 14`). -/
theorem finrank_stab_e1_e4 : Module.finrank ℝ stab_e1_e4 = 3 := by
  let ev14 := (evVec e1Im).prod (evVec e4Im)
  have hSurj : Function.Surjective (pairConstraints e1Im e4Im) := fun c => by
    refine ⟨(c 0 • e1Im, c 2 • e1Im - c 1 • e4Im), ?_⟩
    ext i
    fin_cases i <;>
      simp [pairConstraints, e1Im, e4Im, octPolar, octBasis]
  have hRangeC : LinearMap.range (pairConstraints e1Im e4Im) = ⊤ :=
    LinearMap.range_eq_top.mpr hSurj
  have hrkC := LinearMap.finrank_range_add_finrank_ker (pairConstraints e1Im e4Im)
  have hDomC : Module.finrank ℝ (imOctSubmodule × imOctSubmodule) = 14 := by
    rw [Module.finrank_prod, finrank_imOctSubmodule]
  have hTopC : Module.finrank ℝ (LinearMap.range (pairConstraints e1Im e4Im)) = 3 := by
    rw [hRangeC, finrank_top, Module.finrank_fin_fun]
  have hKerC : Module.finrank ℝ (LinearMap.ker (pairConstraints e1Im e4Im)) = 11 := by omega
  have hUB : Module.finrank ℝ (LinearMap.range ev14) ≤ 11 := by
    rw [← hKerC]
    exact Submodule.finrank_mono (evPair_range_le_ker_pairConstraints e1Im e4Im)
  have hLI : LinearIndependent ℝ (fun m : Fin 11 => coordProj14 (ev14 (witness14 m))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc m0
    have hEv := congrFun hc m0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hEv
    have hEntry : ∀ m : Fin 11,
        coordProj14 (ev14 (witness14 m)) m0 =
          if m = m0 then witness14Diag m else 0 := fun m =>
      coordProj14_witness_diag m m0
    simp_rw [hEntry] at hEv
    have hMul : c m0 * witness14Diag m0 = 0 := by
      simpa using hEv
    have hNe : witness14Diag m0 ≠ 0 := by
      fin_cases m0 <;> (dsimp only [witness14Diag]; norm_num)
    exact (mul_eq_zero.mp hMul).resolve_right hNe
  have hLB : 11 ≤ Module.finrank ℝ (LinearMap.range ev14) := by
    let g : Fin 11 → LinearMap.range ev14 := fun m => ⟨ev14 (witness14 m), ⟨witness14 m, rfl⟩⟩
    have hLIG : LinearIndependent ℝ g :=
      LinearIndependent.of_comp (coordProj14.comp (LinearMap.range ev14).subtype) hLI
    simpa using hLIG.fintype_card_le_finrank
  have hRank11 : Module.finrank ℝ (LinearMap.range ev14) = 11 := by omega
  have hrk := LinearMap.finrank_range_add_finrank_ker ev14
  rw [hRank11, finrank_derO'] at hrk
  have hKer3 : Module.finrank ℝ (LinearMap.ker ev14) = 3 := by omega
  change Module.finrank ℝ stab_e1_e4.toSubmodule = 3
  rw [stab_e1_e4, show octBasis 1 = e1Im.1 from rfl, show octBasis 4 = e4Im.1 from rfl,
    stabPair_toSubmodule_eq_ker]
  exact hKer3

end InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers
