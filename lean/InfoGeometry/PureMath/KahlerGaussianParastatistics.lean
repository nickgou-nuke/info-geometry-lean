/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.HacklBianchiKahlerGaussian
import InfoGeometry.QuantumGeometry.HacklBianchiKahlerGaussianBridge
import InfoGeometry.Superalgebra.StoilovaParityCharacterParity2026
import InfoGeometry.Superalgebra.PalevStoilova1995Osp12QYBE
import InfoGeometry.PureMath.SymplecticCocycleDoubleBracket
import InfoGeometry.PureMath.MetriplecticAndSU11
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Kähler Gaussian States, Double-Bracket Flows, and Parastatistics (`A04`, `A07`, `A13`)

Pure-mathematical formalization bridging Archetypes `A04` (Kähler Compatibility Triples
& Cartan Splitting), `A07` (Root-of-Unity `U_q[osp(1|2)]`, QYBE, Braid Group `B_N`, and
Character-Parity Spectra), and `A13` (Double-Bracket Dissipative Geometry & `su(1,1)`):

1. **Single-Mode Bosonic Squeezed Gaussian State (`A04`)**:
   - `singleModeBosonSqueeze r : Matrix (Fin 2) (Fin 2) ℝ`: proves membership in the
     real symplectic group `stdKahler2.IsSymp`, explicit inverse `singleModeBosonSqueeze (-r)`,
     relative complex structure `relativeJ (T * J * T⁻¹) J = T * T` via
     `relativeJ_of_TJ_eq_JTinv`, and purity trace identity
     `Matrix.trace (T * T) / 2 = Real.cosh (2 * r) = Real.cosh r ^ 4 - Real.sinh r ^ 4`
     via `boson_renyi2_identity`.
2. **Kähler–Brockett Double-Bracket Bridge (`A04` × `A13`)**:
   - Connects `brockett_double_comm_trace`, `doubleBracketField`,
     `double_bracket_cartan_orthogonal`, and strict potential dissipation
     `trace_potential_double_bracket_field_re_neg` (`γ > 0`, `[ρ, H] ≠ 0`) with
     `kahlerToUnifiedCartan` and `cartan_split_and_killing_orth`.
3. **4-Site Braid Group `B_4` Representation (`A07`, Eq. 3.21 of Palev–Stoilova 1995)**:
   - Lifts `fermRtilde` and `fermR_braid_relation` to 4-fold tensor operators
     `sigma4_1, sigma4_2, sigma4_3` on `State4 := Fin 2 × Fin 2 × Fin 2 × Fin 2`,
     proving far-commutativity `σ₁ * σ₃ = σ₃ * σ₁` and adjacent Artin braid relations
     `σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂` and `σ₂ * σ₃ * σ₂ = σ₃ * σ₂ * σ₃` algebraically.
4. **Parafermion & Paraboson Parity-Spectrum ↔ Alternating-Sum Link (`A07`, Eq. 6.5)**:
   - Directly composes `parafermionParityEig_bounds`, `parafermionParityEig_modEq`,
     `parabosonParityEig_pos_eq_length_add_signSum`, `altSum_conjList_eq_oddCount`,
     and `two_mul_altSum_conjList_eq_length_sub_signSum` from
     `StoilovaParityCharacterParity2026` with the `gl(3)` Weyl dimension
     polynomial `gl3Dim μ` (`0 < gl3Dim μ` for antitone `μ`).
5. **Non-Commutativity Witnesses (Trap T16)** across `Matrix (Fin 2) (Fin 2) ℝ`,
   `Matrix (Fin 2) (Fin 2) ℂ`, and `Matrix (Fin 4) (Fin 4) ℝ`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.KahlerGaussianParastatistics

open InfoGeometry.Analysis.HacklBianchiKahlerGaussian
open InfoGeometry.QuantumGeometry.HacklBianchiKahlerGaussianBridge
open InfoGeometry.Superalgebra.StoilovaParityCharacter2026
open InfoGeometry.Superalgebra.PalevStoilova1995Osp12QYBE
open InfoGeometry.PureMath.SymplecticCocycleDoubleBracket
open InfoGeometry.PureMath.MetriplecticAndSU11
open scoped Matrix

-- ============================================================================
-- Section 1: Single-Mode Bosonic Squeezed Gaussian State & Purity (`A04`)
-- ============================================================================

section SingleModeBosonSqueeze

/-- Single-mode bosonic squeezing symplectic matrix
    `T(r) = [[cosh r, sinh r], [sinh r, cosh r]]` in `Sp(2, ℝ)`. -/
def singleModeBosonSqueeze (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh r, Real.sinh r;
     Real.sinh r, Real.cosh r]

/-- `singleModeBosonSqueeze r` lies in the standard symplectic group `stdKahler2.IsSymp`. -/
theorem single_mode_boson_squeeze_symp (r : ℝ) :
    stdKahler2.IsSymp (singleModeBosonSqueeze r) := by
  have hcs : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  unfold KahlerTriple.IsSymp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singleModeBosonSqueeze, stdKahler2, stdΩ2, Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · calc -(Real.sinh r * Real.sinh r) + Real.cosh r * Real.cosh r
        = Real.cosh r ^ 2 - Real.sinh r ^ 2 := by ring
      _ = 1 := hcs
  · calc -(Real.cosh r * Real.cosh r) + Real.sinh r * Real.sinh r
        = -(Real.cosh r ^ 2 - Real.sinh r ^ 2) := by ring
      _ = -1 := by rw [hcs]
  · ring

/-- Exact inverse of `singleModeBosonSqueeze r` is `singleModeBosonSqueeze (-r)`. -/
theorem single_mode_boson_squeeze_inv (r : ℝ) :
    singleModeBosonSqueeze r * singleModeBosonSqueeze (-r) = 1 ∧
    singleModeBosonSqueeze (-r) * singleModeBosonSqueeze r = 1 := by
  have hcs : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [singleModeBosonSqueeze, Matrix.mul_apply, Fin.sum_univ_two,
        Real.cosh_neg, Real.sinh_neg]) <;>
    nlinarith [hcs]

/-- Intertwining identity `T(r) * J = J * T(-r)` for `J = stdKahler2.J`. -/
theorem single_mode_boson_squeeze_tj_eq (r : ℝ) :
    singleModeBosonSqueeze r * stdKahler2.J = stdKahler2.J * singleModeBosonSqueeze (-r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singleModeBosonSqueeze, stdKahler2, stdΩ2, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cosh_neg, Real.sinh_neg]

/-- Relative complex structure `Δ = -(J_M J)` of the squeezed Gaussian state equals `T(r)²`. -/
theorem single_mode_boson_squeeze_relative_j (r : ℝ) :
    relativeJ (singleModeBosonSqueeze r * stdKahler2.J * singleModeBosonSqueeze (-r))
        stdKahler2.J =
      singleModeBosonSqueeze r * singleModeBosonSqueeze r :=
  (relativeJ_of_TJ_eq_JTinv stdKahler2.J (singleModeBosonSqueeze r) (singleModeBosonSqueeze (-r))
    stdKahler2.J_sq (single_mode_boson_squeeze_tj_eq r)).2

/-- Squeezed Gaussian purity / Rényi-2 trace identity connecting `Matrix.trace (T(r)²)`
    with `Real.cosh (2 * r)` and `boson_renyi2_identity`. -/
theorem single_mode_boson_squeeze_purity_cosh (r : ℝ) :
    Matrix.trace (singleModeBosonSqueeze r * singleModeBosonSqueeze r) / 2 =
      Real.cosh (2 * r) ∧
    Matrix.trace (singleModeBosonSqueeze r * singleModeBosonSqueeze r) / 2 =
      Real.cosh r ^ 4 - Real.sinh r ^ 4 := by
  have htr : Matrix.trace (singleModeBosonSqueeze r * singleModeBosonSqueeze r) / 2 =
      Real.cosh r ^ 2 + Real.sinh r ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, singleModeBosonSqueeze,
      Matrix.mul_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hcosh2 : Real.cosh (2 * r) = Real.cosh r ^ 2 + Real.sinh r ^ 2 := by
    rw [two_mul, Real.cosh_add]
    ring
  refine ⟨?_, ?_⟩
  · rw [htr, hcosh2]
  · rw [htr, ← boson_renyi2_identity r]

end SingleModeBosonSqueeze

-- ============================================================================
-- Section 2: Kähler–Brockett Double-Bracket Bridge (`A04` × `A13`)
-- ============================================================================

section KahlerBrockettBridge

/-- **Kähler–Brockett Double-Bracket Dissipation Bridge:**
    Combines the `KahlerTriple` Cartan orthogonality `Tr(cartanUPerp X * cartanU X) = 0`
    and `kahlerToUnifiedCartan` with the complex Hermitian double-bracket flow
    (`brockett_double_comm_trace`, `double_bracket_cartan_orthogonal`, and strict
    potential dissipation `trace_potential_double_bracket_field_re_neg` for `γ > 0`,
    `[ρ, H] ≠ 0`). -/
theorem kahler_brockett_double_bracket_bridge {n : ℕ}
    (K : KahlerTriple n) (X : Matrix (Fin n) (Fin n) ℝ)
    {H ρ : Matrix (Fin n) (Fin n) ℂ} {γ : ℝ}
    (hγ : 0 < γ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian)
    (hcomm : ρ * H - H * ρ ≠ 0) :
    (kahlerToUnifiedCartan K).cartanK X + (kahlerToUnifiedCartan K).cartanP X = X ∧
    Matrix.trace (K.cartanUPerp X * K.cartanU X) = 0 ∧
    Matrix.trace (H * (ρ * (ρ * H - H * ρ) - (ρ * H - H * ρ) * ρ)) =
      -(Matrix.trace ((ρ * H - H * ρ) * (ρ * H - H * ρ))) ∧
    Matrix.trace ((doubleBracketSkewPart H ρ)ᴴ * doubleBracketGradPart H γ ρ) = 0 ∧
    (Matrix.trace (H * doubleBracketField H γ ρ)).re < 0 :=
  ⟨((kahlerToUnifiedCartan K).cartan_split_and_orth X).1,
   (K.cartan_split_and_killing_orth X).2.2.2,
   brockett_double_comm_trace H ρ,
   double_bracket_cartan_orthogonal γ hH hρ,
   trace_potential_double_bracket_field_re_neg hγ hH hρ hcomm⟩

end KahlerBrockettBridge

-- ============================================================================
-- Section 3: 4-Site Braid Group `B_4` Representation (`A07`, Eq. 3.21)
-- ============================================================================

section BraidGroupFourSites

/-- 4-site tensor-product state index `Fin 2 × Fin 2 × Fin 2 × Fin 2`. -/
abbrev State4 := Fin 2 × Fin 2 × Fin 2 × Fin 2

variable {R : Type*} [CommRing R]

private def drop4 (i : State4) : State3 := (i.1, i.2.1, i.2.2.1)
private def drop1 (i : State4) : State3 := (i.2.1, i.2.2.1, i.2.2.2)

/-- Braid generator `σ₁ = R̃ ⊗ I ⊗ I` acting on sites `(1, 2)` of `State4`. -/
def sigma4_1 (a b c : R) : Matrix State4 State4 R :=
  fun i j =>
    if i.2.2.1 = j.2.2.1 then
      if i.2.2.2 = j.2.2.2 then
        fermRtilde a b c (idx2 i.1 i.2.1) (idx2 j.1 j.2.1)
      else 0
    else 0

/-- Braid generator `σ₂ = I ⊗ R̃ ⊗ I` acting on sites `(2, 3)` of `State4`. -/
def sigma4_2 (a b c : R) : Matrix State4 State4 R :=
  fun i j =>
    if i.1 = j.1 then
      if i.2.2.2 = j.2.2.2 then
        fermRtilde a b c (idx2 i.2.1 i.2.2.1) (idx2 j.2.1 j.2.2.1)
      else 0
    else 0

/-- Braid generator `σ₃ = I ⊗ I ⊗ R̃` acting on sites `(3, 4)` of `State4`. -/
def sigma4_3 (a b c : R) : Matrix State4 State4 R :=
  fun i j =>
    if i.1 = j.1 then
      if i.2.1 = j.2.1 then
        fermRtilde a b c (idx2 i.2.2.1 i.2.2.2) (idx2 j.2.2.1 j.2.2.2)
      else 0
    else 0

private lemma sigma4_1_eq_sigma1 (a b c : R) (i j : State4) :
    sigma4_1 a b c i j =
      if i.2.2.2 = j.2.2.2 then sigma1 a b c (drop4 i) (drop4 j) else 0 := by
  unfold sigma4_1 sigma1 drop4
  by_cases h4 : i.2.2.2 = j.2.2.2 <;> by_cases h3 : i.2.2.1 = j.2.2.1 <;> simp [h4, h3]

private lemma sigma4_2_eq_sigma2 (a b c : R) (i j : State4) :
    sigma4_2 a b c i j =
      if i.2.2.2 = j.2.2.2 then sigma2 a b c (drop4 i) (drop4 j) else 0 := by
  unfold sigma4_2 sigma2 drop4
  by_cases h4 : i.2.2.2 = j.2.2.2 <;> by_cases h1 : i.1 = j.1 <;> simp [h4, h1]

private lemma sigma4_2_eq_sigma1 (a b c : R) (i j : State4) :
    sigma4_2 a b c i j =
      if i.1 = j.1 then sigma1 a b c (drop1 i) (drop1 j) else 0 := by
  unfold sigma4_2 sigma1 drop1
  by_cases h1 : i.1 = j.1 <;> by_cases h4 : i.2.2.2 = j.2.2.2 <;> simp [h1, h4]

private lemma sigma4_3_eq_sigma2 (a b c : R) (i j : State4) :
    sigma4_3 a b c i j =
      if i.1 = j.1 then sigma2 a b c (drop1 i) (drop1 j) else 0 := by
  unfold sigma4_3 sigma2 drop1
  by_cases h1 : i.1 = j.1 <;> by_cases h2 : i.2.1 = j.2.1 <;> simp [h1, h2]

private lemma mul_lift_fix4 (A B : Matrix State4 State4 R) (A3 B3 : Matrix State3 State3 R)
    (hA : ∀ i j, A i j = if i.2.2.2 = j.2.2.2 then A3 (drop4 i) (drop4 j) else 0)
    (hB : ∀ i j, B i j = if i.2.2.2 = j.2.2.2 then B3 (drop4 i) (drop4 j) else 0) :
    ∀ i j, (A * B) i j = if i.2.2.2 = j.2.2.2 then (A3 * B3) (drop4 i) (drop4 j) else 0 := by
  intro ⟨i₁, i₂, i₃, i₄⟩ ⟨j₁, j₂, j₃, j₄⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hA, hB]
  by_cases h4 : i₄ = j₄
  · subst h4
    simp only [↓reduceIte, drop4]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    refine Finset.sum_congr rfl fun k₃ _ => ?_
    have hsum : (∑ k₄ : Fin 2,
        (if i₄ = k₄ then A3 (i₁, i₂, i₃) (k₁, k₂, k₃) else 0) *
          (if k₄ = i₄ then B3 (k₁, k₂, k₃) (j₁, j₂, j₃) else 0)) =
        A3 (i₁, i₂, i₃) (k₁, k₂, k₃) * B3 (k₁, k₂, k₃) (j₁, j₂, j₃) := by
      rw [Finset.sum_eq_single i₄]
      · simp
      · intro k₄ _ hk; simp [hk.symm]
      · intro hi; exact absurd (Finset.mem_univ i₄) hi
    exact hsum
  · simp only [h4, ↓reduceIte]
    refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
      Finset.sum_eq_zero fun k₃ _ => Finset.sum_eq_zero fun k₄ _ => ?_
    by_cases hk : i₄ = k₄
    · subst hk; simp [h4]
    · simp [hk]

private lemma mul_lift_fix1 (A B : Matrix State4 State4 R) (A3 B3 : Matrix State3 State3 R)
    (hA : ∀ i j, A i j = if i.1 = j.1 then A3 (drop1 i) (drop1 j) else 0)
    (hB : ∀ i j, B i j = if i.1 = j.1 then B3 (drop1 i) (drop1 j) else 0) :
    ∀ i j, (A * B) i j = if i.1 = j.1 then (A3 * B3) (drop1 i) (drop1 j) else 0 := by
  intro ⟨i₁, i₂, i₃, i₄⟩ ⟨j₁, j₂, j₃, j₄⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hA, hB]
  by_cases h1 : i₁ = j₁
  · subst h1
    simp only [↓reduceIte, drop1]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum : (∑ k₁ : Fin 2, ∑ k₂ : Fin 2, ∑ k₃ : Fin 2, ∑ k₄ : Fin 2,
        (if i₁ = k₁ then A3 (i₂, i₃, i₄) (k₂, k₃, k₄) else 0) *
          (if k₁ = i₁ then B3 (k₂, k₃, k₄) (j₂, j₃, j₄) else 0)) =
        ∑ k₂ : Fin 2, ∑ k₃ : Fin 2, ∑ k₄ : Fin 2,
          A3 (i₂, i₃, i₄) (k₂, k₃, k₄) * B3 (k₂, k₃, k₄) (j₂, j₃, j₄) := by
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro k₁ _ hk; simp [hk.symm]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    rw [hsum]
    simp_rw [Fintype.sum_prod_type]
  · simp only [h1, ↓reduceIte]
    refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
      Finset.sum_eq_zero fun k₃ _ => Finset.sum_eq_zero fun k₄ _ => ?_
    by_cases hk : i₁ = k₁
    · subst hk; simp [h1]
    · simp [hk]

/-- **Far-Commutativity in `B_4` (`|1 - 3| > 1`, Eq. 3.21 of Palev–Stoilova 1995):**
    `σ₁ * σ₃ = σ₃ * σ₁` unconditionally over any `CommRing R`. -/
theorem braid_op_far_commute (a b c : R) :
    sigma4_1 a b c * sigma4_3 a b c = sigma4_3 a b c * sigma4_1 a b c := by
  ext ⟨i₁, i₂, i₃, i₄⟩ ⟨j₁, j₂, j₃, j₄⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : (∑ k : State4, sigma4_1 a b c (i₁, i₂, i₃, i₄) k * sigma4_3 a b c k (j₁, j₂, j₃, j₄)) =
      fermRtilde a b c (idx2 i₁ i₂) (idx2 j₁ j₂) * fermRtilde a b c (idx2 i₃ i₄) (idx2 j₃ j₄) := by
    rw [Finset.sum_eq_single (j₁, j₂, i₃, i₄)]
    · simp [sigma4_1, sigma4_3]
    · rintro ⟨k₁, k₂, k₃, k₄⟩ _ hk
      by_cases h3 : i₃ = k₃ <;> by_cases h4 : i₄ = k₄ <;>
        by_cases h1 : k₁ = j₁ <;> by_cases h2 : k₂ = j₂ <;>
        simp [sigma4_1, sigma4_3, h3, h4, h1, h2]
      subst h3 h4 h1 h2
      exact absurd rfl hk
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hR : (∑ k : State4, sigma4_3 a b c (i₁, i₂, i₃, i₄) k * sigma4_1 a b c k (j₁, j₂, j₃, j₄)) =
      fermRtilde a b c (idx2 i₃ i₄) (idx2 j₃ j₄) * fermRtilde a b c (idx2 i₁ i₂) (idx2 j₁ j₂) := by
    rw [Finset.sum_eq_single (i₁, i₂, j₃, j₄)]
    · simp [sigma4_1, sigma4_3]
    · rintro ⟨k₁, k₂, k₃, k₄⟩ _ hk
      by_cases h1 : i₁ = k₁ <;> by_cases h2 : i₂ = k₂ <;>
        by_cases h3 : k₃ = j₃ <;> by_cases h4 : k₄ = j₄ <;>
        simp [sigma4_1, sigma4_3, h1, h2, h3, h4]
      subst h1 h2 h3 h4
      exact absurd rfl hk
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hL, hR, mul_comm]

/-- **Adjacent Artin Braid Relations in `B_4` (Eq. 3.21 of Palev–Stoilova 1995):**
    Under `b² = a (a - c)`, both `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` and `σ₂ σ₃ σ₂ = σ₃ σ₂ σ₃`
    hold on `State4` by lifting `fermR_braid_relation`. -/
theorem braid_op_adjacent_relation (a b c : R) (h : b ^ 2 = a * (a - c)) :
    sigma4_1 a b c * sigma4_2 a b c * sigma4_1 a b c =
      sigma4_2 a b c * sigma4_1 a b c * sigma4_2 a b c ∧
    sigma4_2 a b c * sigma4_3 a b c * sigma4_2 a b c =
      sigma4_3 a b c * sigma4_2 a b c * sigma4_3 a b c := by
  have hb3 := fermR_braid_relation a b c h
  refine ⟨?_, ?_⟩
  · ext i j
    have h12 := mul_lift_fix4 (sigma4_1 a b c) (sigma4_2 a b c) (sigma1 a b c) (sigma2 a b c)
      (sigma4_1_eq_sigma1 a b c) (sigma4_2_eq_sigma2 a b c)
    have h121 := mul_lift_fix4 (sigma4_1 a b c * sigma4_2 a b c) (sigma4_1 a b c)
      (sigma1 a b c * sigma2 a b c) (sigma1 a b c) h12 (sigma4_1_eq_sigma1 a b c)
    have h21 := mul_lift_fix4 (sigma4_2 a b c) (sigma4_1 a b c) (sigma2 a b c) (sigma1 a b c)
      (sigma4_2_eq_sigma2 a b c) (sigma4_1_eq_sigma1 a b c)
    have h212 := mul_lift_fix4 (sigma4_2 a b c * sigma4_1 a b c) (sigma4_2 a b c)
      (sigma2 a b c * sigma1 a b c) (sigma2 a b c) h21 (sigma4_2_eq_sigma2 a b c)
    rw [h121 i j, h212 i j, hb3]
  · ext i j
    have h23 := mul_lift_fix1 (sigma4_2 a b c) (sigma4_3 a b c) (sigma1 a b c) (sigma2 a b c)
      (sigma4_2_eq_sigma1 a b c) (sigma4_3_eq_sigma2 a b c)
    have h232 := mul_lift_fix1 (sigma4_2 a b c * sigma4_3 a b c) (sigma4_2 a b c)
      (sigma1 a b c * sigma2 a b c) (sigma1 a b c) h23 (sigma4_2_eq_sigma1 a b c)
    have h32 := mul_lift_fix1 (sigma4_3 a b c) (sigma4_2 a b c) (sigma2 a b c) (sigma1 a b c)
      (sigma4_3_eq_sigma2 a b c) (sigma4_2_eq_sigma1 a b c)
    have h323 := mul_lift_fix1 (sigma4_3 a b c * sigma4_2 a b c) (sigma4_3 a b c)
      (sigma2 a b c * sigma1 a b c) (sigma2 a b c) h32 (sigma4_3_eq_sigma2 a b c)
    rw [h232 i j, h323 i j, hb3]

end BraidGroupFourSites

-- ============================================================================
-- Section 4: Parafermion & Paraboson Parity-Spectrum ↔ Alternating-Sum Link
-- ============================================================================

section ParitySpectrumAndGL3

/-- Weyl dimension of the irreducible `gl(3)` representation labeled by a partition
    `μ = (μ₀, μ₁, μ₂)`:
    `dim(μ) = (μ₀ - μ₁ + 1) * (μ₁ - μ₂ + 1) * (μ₀ - μ₂ + 2) / 2`. -/
def gl3Dim (μ : Fin 3 → ℕ) : ℕ :=
  ((μ 0 - μ 1 + 1) * (μ 1 - μ 2 + 1) * (μ 0 - μ 2 + 2)) / 2

/-- For any antitone partition `μ : Fin 3 → ℕ`, the `gl(3)` Weyl numerator is even
    and `gl3Dim μ` is strictly positive (`1 ≤ gl3Dim μ`). -/
theorem gl3_dim_formula_and_pos (μ : Fin 3 → ℕ) (hμ : Antitone μ) :
    2 * gl3Dim μ = (μ 0 - μ 1 + 1) * (μ 1 - μ 2 + 1) * (μ 0 - μ 2 + 2) ∧
    0 < gl3Dim μ := by
  have h01 : μ 1 ≤ μ 0 := hμ (by decide : (0 : Fin 3) ≤ 1)
  have h12 : μ 2 ≤ μ 1 := hμ (by decide : (1 : Fin 3) ≤ 2)
  set a : ℕ := μ 0 - μ 1 + 1
  set b : ℕ := μ 1 - μ 2 + 1
  have hc : μ 0 - μ 2 + 2 = a + b := by omega
  have hdvd : 2 ∣ a * b * (a + b) := by
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * b * (a + b), ?_⟩
      rw [hk]; ring
    · rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨a * m * (a + b), ?_⟩
        rw [hm]; ring
      · refine ⟨a * b * (k + m + 1), ?_⟩
        rw [hk, hm]; ring
  have hmul : 2 * gl3Dim μ = a * b * (a + b) := by
    unfold gl3Dim
    rw [hc]
    exact Nat.mul_div_cancel' hdvd
  have hpos_num : 2 ≤ a * b * (a + b) := by
    have ha : 0 < a := by omega
    have hb : 0 < b := by omega
    have h1 : 2 ≤ a + b := by omega
    have h2 : 1 ≤ a * b := Nat.mul_pos ha hb
    calc 2 = 1 * 2 := by ring
      _ ≤ (a * b) * (a + b) := Nat.mul_le_mul h2 h1
  refine ⟨hc ▸ hmul, ?_⟩
  have h2gl : 2 ≤ 2 * gl3Dim μ := hmul ▸ hpos_num
  omega

/-- **Parafermion & Paraboson Parity-Spectrum ↔ Alternating-Sum Link (`A07`, Eq. 6.5):**
    Directly composes `StoilovaParityCharacter2026.parafermionParityEig_bounds`,
    `parafermionParityEig_modEq`, `parabosonParityEig_pos_eq_length_add_signSum`,
    `altSum_conjList_eq_oddCount`, and `two_mul_altSum_conjList_eq_length_sub_signSum`
    with `gl3Dim μ` positivity on `n = 3`. -/
theorem parafermion_paraboson_parity_alt_sum_link
    (plusSheet : Bool) (p M : ℕ) (μ : Fin 3 → ℕ)
    (hanti : Antitone μ) (hboundP : ∀ i : Fin 3, μ i ≤ p) (hboundM : ∀ i : Fin 3, μ i ≤ M) :
    let μList : List ℕ := List.ofFn μ
    (-(p : ℤ) ≤ parafermionParityEig plusSheet 3 p μ ∧
      parafermionParityEig plusSheet 3 p μ ≤ (p : ℤ)) ∧
    parafermionParityEig plusSheet 3 p μ ≡ (p : ℤ) [ZMOD 2] ∧
    altSum (conjList M μList) = (oddCount μList : ℤ) ∧
    2 * altSum (conjList M μList) = (3 : ℤ) - signSum μList ∧
    parabosonParityEig true p μList = (p : ℤ) - 2 * altSum (conjList M μList) ∧
    parabosonParityEig true p μList = (p : ℤ) - 3 + signSum μList ∧
    0 < gl3Dim μ := by
  intro μList
  have hmemM : ∀ x ∈ μList, x ≤ M := by
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    exact hboundM i
  have hlen : (μList.length : ℤ) = 3 := by simp [μList]
  have hpara := parafermionParityEig_bounds plusSheet p μ hanti hboundP
  have hmod := parafermionParityEig_modEq plusSheet 3 p μ
  have hconj : altSum (conjList M μList) = (oddCount μList : ℤ) :=
    altSum_conjList_eq_oddCount M μList hmemM
  have htwo : 2 * altSum (conjList M μList) = (3 : ℤ) - signSum μList := by
    have h := two_mul_altSum_conjList_eq_length_sub_signSum M μList hmemM
    rw [hlen] at h
    exact h
  have hpb_conj : parabosonParityEig true p μList = (p : ℤ) - 2 * altSum (conjList M μList) := by
    unfold parabosonParityEig
    rw [hconj]
    simp
  have hpb : parabosonParityEig true p μList = (p : ℤ) - 3 + signSum μList := by
    have h := parabosonParityEig_pos_eq_length_add_signSum p μList
    rw [hlen] at h
    exact h
  exact ⟨hpara, hmod, hconj, htwo, hpb_conj, hpb, (gl3_dim_formula_and_pos μ hanti).2⟩

end ParitySpectrumAndGL3

-- ============================================================================
-- Section 5: Non-Commutativity Witnesses (Trap T16)
-- ============================================================================

section NonCommutativityWitnesses

/-- Standalone Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨stdKahler2.J, singleModeBosonSqueeze 1, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [stdKahler2, stdΩ2, singleModeBosonSqueeze, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact (Real.sinh_pos_iff.mpr one_pos).ne' (eq_zero_of_neg_eq h00.symm)

/-- Standalone Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨su11Elem 1 0, su11Elem 0 1, su11_noncomm_witness⟩

/-- Standalone Trap T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ⟨superPerm2, fermR1, superPerm2_fermR_noncomm⟩

/-- **Combined Kähler–Parastatistics Non-Commutativity Witness:**
    Simultaneously certifies non-commutativity across all three matrix carriers
    used in this module (`M₂(ℝ)` via `stdKahler2.J` and `singleModeBosonSqueeze 1`,
    `M₂(ℂ)` via `su11Elem`, and `M₄(ℝ)` via `fermR1` and `superPerm2`). -/
theorem kahler_parastatistics_noncomm_witness :
    (stdKahler2.J * singleModeBosonSqueeze 1 ≠ singleModeBosonSqueeze 1 * stdKahler2.J) ∧
    (su11Elem 1 0 * su11Elem 0 1 ≠ su11Elem 0 1 * su11Elem 1 0) ∧
    ((superPerm2 : Matrix (Fin 4) (Fin 4) ℝ) * fermR1 ≠ fermR1 * superPerm2) := by
  refine ⟨?_, su11_noncomm_witness, superPerm2_fermR_noncomm⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [stdKahler2, stdΩ2, singleModeBosonSqueeze, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact (Real.sinh_pos_iff.mpr one_pos).ne' (eq_zero_of_neg_eq h00.symm)

/-- Explicit existential non-commutativity witness for `Matrix (Fin n) (Fin n) ℝ`
    (`2 ≤ n`), discharging Trap T16 on symbolic-dimension Kähler–Brockett products. -/
theorem matrix_n_real_noncomm_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B ≠ B * A := by
  have h0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  have h1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
  let e01 : Matrix (Fin n) (Fin n) ℝ := Matrix.single ⟨0, h0⟩ ⟨1, h1⟩ 1
  let e10 : Matrix (Fin n) (Fin n) ℝ := Matrix.single ⟨1, h1⟩ ⟨0, h0⟩ 1
  refine ⟨e01, e10, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M ⟨0, h0⟩ ⟨0, h0⟩) h
  have hL : (e01 * e10) ⟨0, h0⟩ ⟨0, h0⟩ = 1 := by
    simp [e01, e10, Matrix.mul_apply, Matrix.single]
  have hR : (e10 * e01) ⟨0, h0⟩ ⟨0, h0⟩ = 0 := by
    simp [e01, e10, Matrix.mul_apply, Matrix.single]
  rw [hL, hR] at h00
  exact one_ne_zero h00

/-- Explicit existential non-commutativity witness for `Matrix (Fin n) (Fin n) ℂ`
    (`2 ≤ n`), discharging Trap T16 on symbolic-dimension complex double-bracket products. -/
theorem matrix_n_complex_noncomm_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A * B ≠ B * A := by
  have h0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  have h1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
  let e01 : Matrix (Fin n) (Fin n) ℂ := Matrix.single ⟨0, h0⟩ ⟨1, h1⟩ 1
  let e10 : Matrix (Fin n) (Fin n) ℂ := Matrix.single ⟨1, h1⟩ ⟨0, h0⟩ 1
  refine ⟨e01, e10, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ⟨0, h0⟩ ⟨0, h0⟩) h
  have hL : (e01 * e10) ⟨0, h0⟩ ⟨0, h0⟩ = 1 := by
    simp [e01, e10, Matrix.mul_apply, Matrix.single]
  have hR : (e10 * e01) ⟨0, h0⟩ ⟨0, h0⟩ = 0 := by
    simp [e01, e10, Matrix.mul_apply, Matrix.single]
  rw [hL, hR] at h00
  exact one_ne_zero h00

end NonCommutativityWitnesses

end InfoGeometry.PureMath.KahlerGaussianParastatistics
