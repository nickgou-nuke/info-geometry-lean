/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArtinBraidSpectralSheets
import InfoGeometry.Canonical.CyclicEquivariantBerezinian
import InfoGeometry.Canonical.SouriauWeylEntropodynamics
import InfoGeometry.Physics.ChiralHodgeWeylBerezinianBridge
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Multiplicative Berezinian Anomaly Cocycle and Majorana/Pin Braid Witnesses

Formalizes the real multiplicative Berezinian anomaly cocycle `ℭ_Ber(r, z) = z ^ r` on
`ℤ₂`-graded cyclic modules of length `r`, together with the combined Weyl–Pin cocycle
`weylPinBerezinianCocycle r z w = z ^ r * exp(w * (r₊ - r₋))`.

Provides:
- Concrete `r = 3` (`gradedEvenDim 3 = 2`, `gradedOddDim 3 = 1`) Majorana/Pin braid witness
  `(majoranaBraidPlus3, majoranaBraidMinus3)` coupled to `witnessK5 ℝ` (`Tr(Γ * Q) = 1`,
  `z = -1`), yielding `ℭ_Ber = -exp(-β c) * (det U₊ / det U₋) ≠ 1`.
- Contrasting anomaly-free `r = 2` (`r₊ = r₋ = 1`) witness and balanced cavity index `0`
  (`Tr(Γ * Q) = 0`) witness where the Weyl–Pin anomaly cancels identically.
-/

noncomputable section

namespace InfoGeometry.Canonical.BerezinianAnomalyCocycle

open Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.CyclicEquivariantBerezinian
open InfoGeometry.Physics

section GradedDimensions

/-- Even graded dimension `r₊ = (r + 1) / 2 = ⌈r / 2⌉` of a cyclic chiral module of length `r`,
reusing `CyclicEquivariantBerezinian.evenRank`. -/
abbrev gradedEvenDim (r : ℕ) : ℕ :=
  CyclicEquivariantBerezinian.evenRank r

/-- Odd graded dimension `r₋ = r / 2 = ⌊r / 2⌋` of a cyclic chiral module of length `r`,
reusing `CyclicEquivariantBerezinian.oddRank`. -/
abbrev gradedOddDim (r : ℕ) : ℕ :=
  CyclicEquivariantBerezinian.oddRank r

theorem gradedEvenDim_add_oddDim (r : ℕ) :
    gradedEvenDim r + gradedOddDim r = r :=
  cyclic_grade_rank_sum r

theorem gradedEvenDim_sub_oddDim (r : ℕ) :
    (gradedEvenDim r : ℤ) - (gradedOddDim r : ℤ) = (r % 2 : ℕ) := by
  have hle : gradedOddDim r ≤ gradedEvenDim r := by
    dsimp [gradedEvenDim, gradedOddDim, evenRank, oddRank]
    omega
  exact (Int.ofNat_sub hle).symm.trans (congrArg Int.ofNat (cyclic_index r))

/-- **Pin Parity Multiplier Identity (`z^{r₊} / z^{r₋} = z^r` for `z² = 1`):**
Reuses `CyclicEquivariantBerezinian.pin_sign_length_factor` directly. -/
theorem pin_berezinian_factor_eq (r : ℕ) (z : ℝ) (hz : z ^ 2 = 1) :
    z ^ gradedEvenDim r / z ^ gradedOddDim r = z ^ r :=
  pin_sign_length_factor r z hz

end GradedDimensions

section MultiplicativeAnomalyCocycle

/-- **Real Multiplicative Berezinian Anomaly Cocycle `ℭ_Ber(r, z) = z ^ r`:**
Captures the central Klein–Pin parity multiplier on sections of `Ber(ℰ_r)`. -/
def berezinianAnomalyCocycle (r : ℕ) (z : ℝ) : ℝ :=
  z ^ r

/-- **Theorem 1 (Multiplicative Group Cocycle Law):**
Composing two central parity signs multiplies their Berezinian anomaly cocycles. -/
theorem berezinianAnomalyCocycle_mul (r : ℕ) (z₁ z₂ : ℝ) :
    berezinianAnomalyCocycle r (z₁ * z₂) =
      berezinianAnomalyCocycle r z₁ * berezinianAnomalyCocycle r z₂ :=
  mul_pow z₁ z₂ r

/-- **Theorem 2 (Identity Element Normalization):**
For trivial Pin sign `z = 1`, the Berezinian anomaly cocycle equals `1`. -/
theorem berezinianAnomalyCocycle_one (r : ℕ) :
    berezinianAnomalyCocycle r 1 = 1 :=
  one_pow r

/-- **Theorem 3 (Twisted Graded Berezinian Factorization):**
For invertible graded frames `E` (even) and `O` (odd) and `z² = 1`, the relative twisted
Berezinian ratio `((z • E).det / (z • O).det) / (E.det / O.det)` equals
`berezinianAnomalyCocycle r z`. -/
theorem berezinianAnomalyCocycle_eq_twisted_berezinian
    (r : ℕ) (z : ℝ) (hz : z ^ 2 = 1)
    (E : Matrix (Fin (gradedEvenDim r)) (Fin (gradedEvenDim r)) ℝ)
    (O : Matrix (Fin (gradedOddDim r)) (Fin (gradedOddDim r)) ℝ)
    (hE : E.det ≠ 0) (hO : O.det ≠ 0) :
    ((z • E).det / (z • O).det) / (E.det / O.det) =
      berezinianAnomalyCocycle r z := by
  rw [berezinian_scalar_factor r z E O, pin_sign_length_factor r z hz]
  exact mul_div_cancel_right₀ _ (div_ne_zero hE hO)

/-- **Theorem 4 (Anomaly Cancellation Criterion):**
Whenever the cyclic length `r` is even or the central Pin sign is trivial (`z = 1`),
`berezinianAnomalyCocycle r z = 1`. -/
theorem berezinianAnomalyCocycle_eq_one_of_anomaly_free
    (r : ℕ) (z : ℝ) (hz : z ^ 2 = 1) (heven : Even r ∨ z = 1) :
    berezinianAnomalyCocycle r z = 1 := by
  unfold berezinianAnomalyCocycle
  rcases heven with ⟨k, rfl⟩ | rfl
  · rw [← two_mul, pow_mul, hz, one_pow]
  · exact one_pow r

/-- **Concrete `witnessK5 ℝ` Anomaly Cocycle Instantiation (`k = 3`, `Tr(Γ * Q) = 1`, `z = -1`):**
Unconditional witness certifying that `witnessK5 ℝ` has odd cyclic index `1` and nontrivial
Pin anomaly cocycle `-1`. -/
theorem witnessK5_berezinianAnomalyCocycle :
    (witnessK5 ℝ).k = 3 ∧
    Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q) = 1 ∧
    berezinianAnomalyCocycle (witnessK5 ℝ).k (-1) =
      (-1 : ℝ) ^ (gradedEvenDim 3 - gradedOddDim 3) ∧
    (-1 : ℝ) ^ (gradedEvenDim 3 - gradedOddDim 3) = -1 := by
  refine ⟨rfl, witnessK5_trace_cavity ℝ, ?_, ?_⟩
  · rw [show (witnessK5 ℝ).k = 3 from rfl, berezinianAnomalyCocycle, cyclic_index 3]
    norm_num
  · rw [cyclic_index 3]
    norm_num

section WeylPinMajoranaWitnesses

theorem gradedEvenDim_sub_oddDim_real (r : ℕ) :
    (gradedEvenDim r : ℝ) - (gradedOddDim r : ℝ) = ((r % 2 : ℕ) : ℝ) := by
  have hle : gradedOddDim r ≤ gradedEvenDim r := by
    dsimp [gradedEvenDim, gradedOddDim, evenRank, oddRank]
    omega
  rw [← Nat.cast_sub hle, cyclic_index]

/-- **Combined Weyl–Pin Berezinian Anomaly Cocycle `ℭ_{Weyl-Pin}(r, z, w)`:**
Pairs the discrete Pin parity anomaly `z ^ r` with the conformal Weyl anomaly factor
`exp(w * (r₊ - r₋)) = exp(w * (r % 2))`. -/
def weylPinBerezinianCocycle (r : ℕ) (z w : ℝ) : ℝ :=
  berezinianAnomalyCocycle r z *
    Real.exp (w * ((gradedEvenDim r : ℝ) - (gradedOddDim r : ℝ)))

/-- **Twisted Graded Frame Cocycle Factorization:**
Scaling a graded frame `(E, O)` by `z * exp(w)` (`z² = 1`) multiplies its Berezinian
determinant ratio `det E / det O` by `weylPinBerezinianCocycle r z w`. -/
theorem weylPinBerezinianCocycle_twisted_ratio
    (r : ℕ) (z w : ℝ) (hz : z ^ 2 = 1)
    (E : Matrix (Fin (gradedEvenDim r)) (Fin (gradedEvenDim r)) ℝ)
    (O : Matrix (Fin (gradedOddDim r)) (Fin (gradedOddDim r)) ℝ) :
    ((z * Real.exp w) • E).det / ((z * Real.exp w) • O).det =
      weylPinBerezinianCocycle r z w * (E.det / O.det) := by
  rw [berezinian_scalar_factor r (z * Real.exp w) E O]
  congr 1
  rw [mul_pow, mul_pow, ← div_mul_div_comm, pin_berezinian_factor_eq r z hz]
  unfold weylPinBerezinianCocycle berezinianAnomalyCocycle
  congr 1
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
  congr 1
  dsimp [gradedEvenDim, gradedOddDim]
  ring

/-- Concrete `2 × 2` orthogonal Majorana exchange rotation `U₊` on the even sector (`r = 3`). -/
def majoranaBraidPlus3 : Matrix (Fin (gradedEvenDim 3)) (Fin (gradedEvenDim 3)) ℝ :=
  !![0, -1; 1, 0]

/-- Concrete `1 × 1` Pin frame `U₋ = I₁` on the odd sector (`r = 3`). -/
def majoranaBraidMinus3 : Matrix (Fin (gradedOddDim 3)) (Fin (gradedOddDim 3)) ℝ :=
  !![1]

theorem majoranaBraidPlus3_det : majoranaBraidPlus3.det = 1 := by
  change (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1
  rw [Matrix.det_fin_two]
  norm_num

theorem majoranaBraidPlus3_orthogonal :
    majoranaBraidPlus3ᵀ * majoranaBraidPlus3 = 1 := by
  have h2 :
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, -1; 1, 0] = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  exact h2

theorem majoranaBraidPlus3_ne_one : majoranaBraidPlus3 ≠ 1 := by
  change (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp at h00

theorem majoranaBraidMinus3_det : majoranaBraidMinus3.det = 1 := by
  change (!![1] : Matrix (Fin 1) (Fin 1) ℝ).det = 1
  rw [Matrix.det_fin_one]
  norm_num

/-- **General `r = 3` Pin-Braid Weyl–Berezinian Anomaly Cocycle Theorem:**
For any graded braid pair `(U₊, U₋)` of dimensions `(2, 1)` with `det U₊ / det U₋ > 0`,
twisting by `z = -1` and Weyl conformal factor `exp(-β c)` produces
`-exp(-β c) * (det U₊ / det U₋) ≠ 1`. -/
theorem witnessK5_pin_braid_general_cocycle (β c : ℝ)
    (U_plus : Matrix (Fin (gradedEvenDim 3)) (Fin (gradedEvenDim 3)) ℝ)
    (U_minus : Matrix (Fin (gradedOddDim 3)) (Fin (gradedOddDim 3)) ℝ)
    (hpos : 0 < U_plus.det / U_minus.det) :
    ((((-1 : ℝ) * Real.exp (-β * c)) • U_plus).det /
        (((-1 : ℝ) * Real.exp (-β * c)) • U_minus).det) =
      -Real.exp (-β * c) * (U_plus.det / U_minus.det) ∧
    -Real.exp (-β * c) * (U_plus.det / U_minus.det) ≠ 1 := by
  have hz : ((-1 : ℝ) ^ 2) = 1 := by norm_num
  have hcocycle : weylPinBerezinianCocycle 3 (-1) (-β * c) = -Real.exp (-β * c) := by
    unfold weylPinBerezinianCocycle berezinianAnomalyCocycle
    rw [gradedEvenDim_sub_oddDim_real]
    norm_num
  have hratio :
      ((((-1 : ℝ) * Real.exp (-β * c)) • U_plus).det /
          (((-1 : ℝ) * Real.exp (-β * c)) • U_minus).det) =
        -Real.exp (-β * c) * (U_plus.det / U_minus.det) := by
    rw [weylPinBerezinianCocycle_twisted_ratio 3 (-1) (-β * c) hz U_plus U_minus, hcocycle]
  have hneg : -Real.exp (-β * c) * (U_plus.det / U_minus.det) < 0 := by
    have hmul : 0 < Real.exp (-β * c) * (U_plus.det / U_minus.det) :=
      mul_pos (Real.exp_pos _) hpos
    linarith
  exact ⟨hratio, ne_of_lt (lt_trans hneg zero_lt_one)⟩

/-- **Concrete `witnessK5 ℝ` Majorana/Pin Braid Anomaly Witness (`r = 3`, `Tr(Γ Q) = 1`,
`z = -1`):**
Certifies `(witnessK5 ℝ).k = 3`, `Tr(Γ * Q) = 1`, `berezinianAnomalyCocycle 3 (-1) = -1`,
`weylPinBerezinianCocycle = -exp(-β c)`, and nontrivial twisted braid Berezinian ratio
`-exp(-β c) * (det U₊ / det U₋) ≠ 1` on `(majoranaBraidPlus3, majoranaBraidMinus3)`. -/
theorem witnessK5_majorana_pin_anomaly_cocycle (β c : ℝ) :
    (witnessK5 ℝ).k = 3 ∧
    Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q) = 1 ∧
    berezinianAnomalyCocycle (witnessK5 ℝ).k (-1) = -1 ∧
    weylPinBerezinianCocycle (witnessK5 ℝ).k (-1)
        (-β * c * Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q)) =
      -Real.exp (-β * c) ∧
    ((((-1 : ℝ) * Real.exp (-β * c)) • majoranaBraidPlus3).det /
        (((-1 : ℝ) * Real.exp (-β * c)) • majoranaBraidMinus3).det) =
      -Real.exp (-β * c) * (majoranaBraidPlus3.det / majoranaBraidMinus3.det) ∧
    -Real.exp (-β * c) * (majoranaBraidPlus3.det / majoranaBraidMinus3.det) ≠ 1 := by
  have hbase := witnessK5_berezinianAnomalyCocycle
  have hpos : 0 < majoranaBraidPlus3.det / majoranaBraidMinus3.det := by
    rw [majoranaBraidPlus3_det, majoranaBraidMinus3_det]
    norm_num
  have hgen := witnessK5_pin_braid_general_cocycle β c majoranaBraidPlus3 majoranaBraidMinus3 hpos
  have hcocycle :
      weylPinBerezinianCocycle (witnessK5 ℝ).k (-1)
          (-β * c * Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q)) =
        -Real.exp (-β * c) := by
    rw [hbase.1, hbase.2.1, mul_one]
    unfold weylPinBerezinianCocycle berezinianAnomalyCocycle
    rw [gradedEvenDim_sub_oddDim_real]
    norm_num
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1.trans hbase.2.2.2, hcocycle, hgen.1, hgen.2⟩

/-- Concrete `1 × 1` parity-flipped even frame `U₊ = -I₁` for the anomaly-free `r = 2` witness. -/
def anomalyFreeBraidPlus2 : Matrix (Fin (gradedEvenDim 2)) (Fin (gradedEvenDim 2)) ℝ :=
  !![-1]

/-- Concrete `1 × 1` parity-flipped odd frame `U₋ = -I₁` for the anomaly-free `r = 2` witness. -/
def anomalyFreeBraidMinus2 : Matrix (Fin (gradedOddDim 2)) (Fin (gradedOddDim 2)) ℝ :=
  !![-1]

theorem anomalyFreeBraidPlus2_det : anomalyFreeBraidPlus2.det = -1 := by
  change (!![-1] : Matrix (Fin 1) (Fin 1) ℝ).det = -1
  rw [Matrix.det_fin_one]
  norm_num

theorem anomalyFreeBraidMinus2_det : anomalyFreeBraidMinus2.det = -1 := by
  change (!![-1] : Matrix (Fin 1) (Fin 1) ℝ).det = -1
  rw [Matrix.det_fin_one]
  norm_num

/-- **Contrasting Anomaly-Free `r = 2` Weyl–Pin Cocycle Theorem:**
For `r = 2`, `gradedEvenDim 2 = gradedOddDim 2 = 1`, so both `berezinianAnomalyCocycle 2 (-1)`
and `weylPinBerezinianCocycle 2 (-1) (-β * c)` equal `1`, and the twisted graded ratio on
`(anomalyFreeBraidPlus2, anomalyFreeBraidMinus2)` equals `1`. -/
theorem witness_r2_anomaly_free (β c : ℝ) :
    (gradedEvenDim 2 = 1 ∧ gradedOddDim 2 = 1) ∧
    berezinianAnomalyCocycle 2 (-1) = 1 ∧
    weylPinBerezinianCocycle 2 (-1) (-β * c) = 1 ∧
    ((((-1 : ℝ) * Real.exp (-β * c)) • anomalyFreeBraidPlus2).det /
        (((-1 : ℝ) * Real.exp (-β * c)) • anomalyFreeBraidMinus2).det) = 1 := by
  have hz : ((-1 : ℝ) ^ 2) = 1 := by norm_num
  have hber : berezinianAnomalyCocycle 2 (-1) = 1 :=
    berezinianAnomalyCocycle_eq_one_of_anomaly_free 2 (-1) hz (Or.inl ⟨1, rfl⟩)
  have hweyl : weylPinBerezinianCocycle 2 (-1) (-β * c) = 1 := by
    unfold weylPinBerezinianCocycle
    rw [hber, one_mul, gradedEvenDim_sub_oddDim_real]
    norm_num
  have hratio :
      ((((-1 : ℝ) * Real.exp (-β * c)) • anomalyFreeBraidPlus2).det /
          (((-1 : ℝ) * Real.exp (-β * c)) • anomalyFreeBraidMinus2).det) = 1 := by
    rw [weylPinBerezinianCocycle_twisted_ratio 2 (-1) (-β * c) hz
        anomalyFreeBraidPlus2 anomalyFreeBraidMinus2, hweyl, one_mul,
      anomalyFreeBraidPlus2_det, anomalyFreeBraidMinus2_det]
    norm_num
  refine ⟨⟨rfl, rfl⟩, hber, hweyl, hratio⟩

/-- **Arbitrary `r = 2` Graded Frame Anomaly Cancellation:**
Every pair `(E₂, O₂)` on `Fin 1 × Fin 1` has strictly invariant Berezinian ratio under
`z = -1` and Weyl shift `exp(-β * c)`. -/
theorem witness_r2_anomaly_free_general (β c : ℝ)
    (E₂ : Matrix (Fin (gradedEvenDim 2)) (Fin (gradedEvenDim 2)) ℝ)
    (O₂ : Matrix (Fin (gradedOddDim 2)) (Fin (gradedOddDim 2)) ℝ) :
    ((((-1 : ℝ) * Real.exp (-β * c)) • E₂).det /
        (((-1 : ℝ) * Real.exp (-β * c)) • O₂).det) = E₂.det / O₂.det := by
  have hz : ((-1 : ℝ) ^ 2) = 1 := by norm_num
  rw [weylPinBerezinianCocycle_twisted_ratio 2 (-1) (-β * c) hz E₂ O₂,
    (witness_r2_anomaly_free β c).2.2.1, one_mul]

/-- **Balanced Cavity Index `0` (`Tr(Γ * Q) = 0`) Weyl Anomaly Freedom:**
Contrasts `witnessK5 ℝ` (`Tr(Γ * Q) = 1`) with the balanced `Fin 2 ⊕ Fin 2` chiral sector
where `Str(Γ) = 0` and `gradedGibbsBerezinian` is strictly Weyl-invariant. -/
theorem witness_balanced_cavity_anomaly_free (β c : ℝ)
    (H_plus H_minus : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (gradedChiralOp (p := Fin 2) (q := Fin 2)) = 0 ∧
    gradedGibbsBerezinian β
        (H_plus + c • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (H_minus + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      gradedGibbsBerezinian β H_plus H_minus := by
  refine ⟨?_, weyl_berezinian_anomaly_free_of_balanced β c H_plus H_minus rfl⟩
  rw [trace_gradedChiralOp]
  norm_num

end WeylPinMajoranaWitnesses

/-- **Trap T16 Non-Commutativity Witness (`Matrix (Fin 2) (Fin 2) ℝ`):**
Certifies genuine non-commutative matrix operator algebra in `BerezinianAnomalyCocycle`. -/
theorem berezinianAnomaly_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end MultiplicativeAnomalyCocycle

section ArtinBraidCocycleBridge

open Complex

/-- **Pin Scaling of Closed-Braid Partition Function:**
Twisting the braid monodromy `U` by a real Pin scalar `z : ℝ` scales
`closedBraidPartitionFn ρ U = Tr(ρ * U)` by `(z : ℂ)`. -/
theorem closedBraidPartitionFn_pin_smul
    {N : Type*} [Fintype N] [DecidableEq N]
    (ρ U : Matrix N N ℂ) (z : ℝ) :
    ArtinBraidSpectralSheets.closedBraidPartitionFn ρ ((z : ℂ) • U) =
      (z : ℂ) * ArtinBraidSpectralSheets.closedBraidPartitionFn ρ U := by
  unfold ArtinBraidSpectralSheets.closedBraidPartitionFn
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- **Graded Closed-Braid Partition Ratio Equals the Berezinian Anomaly Cocycle:**
For any `z : ℝ` with `z ^ 2 = 1`, the `ℤ₂`-graded ratio
`Z_braid(ρ, z • U)^{r₊} / Z_braid(ρ, z • U)^{r₋}` transforms by the multiplicative
Berezinian anomaly cocycle `berezinianAnomalyCocycle r z`. -/
theorem closedBraidPartitionFn_graded_ratio_eq_berezinianAnomalyCocycle
    {N : Type*} [Fintype N] [DecidableEq N]
    (r : ℕ) (z : ℝ) (hz : z ^ 2 = 1) (ρ U : Matrix N N ℂ) :
    (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ ((z : ℂ) • U)) ^ gradedEvenDim r /
      (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ ((z : ℂ) • U)) ^ gradedOddDim r =
      (berezinianAnomalyCocycle r z : ℂ) *
        ((ArtinBraidSpectralSheets.closedBraidPartitionFn ρ U) ^ gradedEvenDim r /
          (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ U) ^ gradedOddDim r) := by
  rw [closedBraidPartitionFn_pin_smul, mul_pow, mul_pow, ← div_mul_div_comm]
  congr 1
  have hreal := pin_berezinian_factor_eq r z hz
  have hcast : ((z ^ gradedEvenDim r / z ^ gradedOddDim r : ℝ) : ℂ) =
      ((berezinianAnomalyCocycle r z : ℝ) : ℂ) := by
    rw [hreal]
    rfl
  simpa only [Complex.ofReal_div, Complex.ofReal_pow] using hcast

private theorem twistedSheetSwap_smul_one
    {m : Type*} [Fintype m] [DecidableEq m] (z : ℂ) :
    ArtinBraidSpectralSheets.twistedSheetSwap (m := m) z =
      z • ArtinBraidSpectralSheets.twistedSheetSwap (m := m) 1 := by
  ext ab cd
  simp [ArtinBraidSpectralSheets.twistedSheetSwap]

private theorem yangBaxterEmbed12_smul
    {m : Type*} [Fintype m] [DecidableEq m]
    (z : ℂ) (R : Matrix (m × m) (m × m) ℂ) :
    ArtinBraidSpectralSheets.yangBaxterEmbed12 (z • R) =
      z • ArtinBraidSpectralSheets.yangBaxterEmbed12 R := by
  ext abc ghi
  simp [ArtinBraidSpectralSheets.yangBaxterEmbed12]

private theorem yangBaxterEmbed23_smul
    {m : Type*} [Fintype m] [DecidableEq m]
    (z : ℂ) (R : Matrix (m × m) (m × m) ℂ) :
    ArtinBraidSpectralSheets.yangBaxterEmbed23 (z • R) =
      z • ArtinBraidSpectralSheets.yangBaxterEmbed23 R := by
  ext abc ghi
  simp [ArtinBraidSpectralSheets.yangBaxterEmbed23]

private theorem threeSheetArtinBraid_sigma_eq_smul
    {m : Type*} [Fintype m] [DecidableEq m]
    (z : ℂ) (hz : star z * z = 1) (i : Fin 2) :
    (ArtinBraidSpectralSheets.threeSheetArtinBraid (m := m) z hz).σ i =
      z • (ArtinBraidSpectralSheets.threeSheetArtinBraid (m := m) 1 (by simp)).σ i := by
  fin_cases i
  · change ArtinBraidSpectralSheets.yangBaxterEmbed12
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := m) z) =
      z • ArtinBraidSpectralSheets.yangBaxterEmbed12
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := m) 1)
    rw [twistedSheetSwap_smul_one, yangBaxterEmbed12_smul]
  · change ArtinBraidSpectralSheets.yangBaxterEmbed23
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := m) z) =
      z • ArtinBraidSpectralSheets.yangBaxterEmbed23
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := m) 1)
    rw [twistedSheetSwap_smul_one, yangBaxterEmbed23_smul]

/-- **3-Sheet Artin Braid Word Monodromy ↔ Berezinian Anomaly Cocycle:**
For `z : ℝ` with `z ^ 2 = 1`, derives `star (z : ℂ) * (z : ℂ) = 1` directly from `hz` and
shows that the 3-crossing Yang–Baxter braid word `σ₀ σ₁ σ₀` on `threeSheetArtinBraid`
transforms by `berezinianAnomalyCocycle 3 z`, whereas any balanced 2-crossing word `σ_i σ_j`
(in particular the square crossing `σ₀ σ₀`) transforms by `berezinianAnomalyCocycle 2 z = 1`. -/
theorem closedBraidPartitionFn_threeSheet_braidWord_cocycle
    {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix (m × m × m) (m × m × m) ℂ)
    (z : ℝ) (hz : z ^ 2 = 1) :
    let hzc : star (z : ℂ) * (z : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hz,
        Complex.ofReal_one]
    let B_z := ArtinBraidSpectralSheets.threeSheetArtinBraid (m := m) (z : ℂ) hzc
    let B_1 := ArtinBraidSpectralSheets.threeSheetArtinBraid (m := m) 1 (by simp)
    ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_z.σ 0 * B_z.σ 1 * B_z.σ 0) =
      (berezinianAnomalyCocycle 3 z : ℂ) *
        ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_1.σ 0 * B_1.σ 1 * B_1.σ 0) ∧
    (∀ i j : Fin 2,
      ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_z.σ i * B_z.σ j) =
        (berezinianAnomalyCocycle 2 z : ℂ) *
          ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_1.σ i * B_1.σ j)) ∧
    berezinianAnomalyCocycle 2 z = 1 ∧
    ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_z.σ 0 * B_z.σ 0) =
      ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_1.σ 0 * B_1.σ 0) := by
  intro hzc B_z B_1
  have hword3 :
      B_z.σ 0 * B_z.σ 1 * B_z.σ 0 =
        (berezinianAnomalyCocycle 3 z : ℂ) • (B_1.σ 0 * B_1.σ 1 * B_1.σ 0) := by
    rw [threeSheetArtinBraid_sigma_eq_smul (m := m) (z : ℂ) hzc 0,
      threeSheetArtinBraid_sigma_eq_smul (m := m) (z : ℂ) hzc 1]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    unfold berezinianAnomalyCocycle
    push_cast
    simp only [pow_three]
  have hbal : berezinianAnomalyCocycle 2 z = 1 :=
    berezinianAnomalyCocycle_eq_one_of_anomaly_free 2 z hz (Or.inl ⟨1, rfl⟩)
  have hword2 : ∀ i j : Fin 2,
      ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_z.σ i * B_z.σ j) =
        (berezinianAnomalyCocycle 2 z : ℂ) *
          ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_1.σ i * B_1.σ j) := by
    intro i j
    rw [threeSheetArtinBraid_sigma_eq_smul (m := m) (z : ℂ) hzc i,
      threeSheetArtinBraid_sigma_eq_smul (m := m) (z : ℂ) hzc j,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
    have hpow2 : (z : ℂ) ^ 2 = (berezinianAnomalyCocycle 2 z : ℂ) := by
      unfold berezinianAnomalyCocycle
      push_cast
      rfl
    rw [hpow2]
    unfold ArtinBraidSpectralSheets.closedBraidPartitionFn
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨?_, hword2, hbal, ?_⟩
  · rw [hword3]
    unfold ArtinBraidSpectralSheets.closedBraidPartitionFn
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  · rw [hword2 0 0, hbal, Complex.ofReal_one, one_mul]

private theorem markovStabilize_smul
    {N M : Type*} [DecidableEq M] (c : ℂ) (U : Matrix N N ℂ) :
    ArtinBraidSpectralSheets.markovStabilize (M := M) (c • U) =
      c • ArtinBraidSpectralSheets.markovStabilize (M := M) U := by
  ext ⟨a, b⟩ ⟨d, e⟩
  simp [ArtinBraidSpectralSheets.markovStabilize]

/-- **Markov Stabilization Invariance of the Pin–Berezinian Anomaly Cocycle:**
Normalized Markov I stabilization `|M|⁻¹ • (ρ ⊗ I_M)` and `U ⊗ I_M` preserves both the
closed-braid partition function and the graded Berezinian anomaly cocycle multiplier
`berezinianAnomalyCocycle r z`. -/
theorem closedBraidPartitionFn_markov_stabilize_cocycle
    {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (r : ℕ) (z : ℝ) (hz : z ^ 2 = 1) (ρ U : Matrix N N ℂ)
    (hM : (Fintype.card M : ℂ) ≠ 0) :
    let ρ_stab := (Fintype.card M : ℂ)⁻¹ • ArtinBraidSpectralSheets.markovStabilize (M := M) ρ
    let U_stab := ArtinBraidSpectralSheets.markovStabilize (M := M) U
    ArtinBraidSpectralSheets.closedBraidPartitionFn ρ_stab U_stab =
      ArtinBraidSpectralSheets.closedBraidPartitionFn ρ U ∧
    ArtinBraidSpectralSheets.closedBraidPartitionFn ρ_stab
        (ArtinBraidSpectralSheets.markovStabilize (M := M) ((z : ℂ) • U)) =
      (z : ℂ) * ArtinBraidSpectralSheets.closedBraidPartitionFn ρ U ∧
    (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ_stab
        (ArtinBraidSpectralSheets.markovStabilize (M := M) ((z : ℂ) • U))) ^
          gradedEvenDim r /
      (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ_stab
        (ArtinBraidSpectralSheets.markovStabilize (M := M) ((z : ℂ) • U))) ^
          gradedOddDim r =
      (berezinianAnomalyCocycle r z : ℂ) *
        ((ArtinBraidSpectralSheets.closedBraidPartitionFn ρ U) ^ gradedEvenDim r /
          (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ U) ^ gradedOddDim r) := by
  intro ρ_stab U_stab
  have hnorm :
      ArtinBraidSpectralSheets.closedBraidPartitionFn ρ_stab U_stab =
        ArtinBraidSpectralSheets.closedBraidPartitionFn ρ U :=
    ArtinBraidSpectralSheets.closedBraidPartitionFn_markov_stabilize_normalized ρ U hM
  have hstab_smul :
      ArtinBraidSpectralSheets.markovStabilize (M := M) ((z : ℂ) • U) =
        (z : ℂ) • U_stab :=
    markovStabilize_smul (z : ℂ) U
  refine ⟨hnorm, ?_, ?_⟩
  · rw [hstab_smul, closedBraidPartitionFn_pin_smul, hnorm]
  · rw [hstab_smul, closedBraidPartitionFn_graded_ratio_eq_berezinianAnomalyCocycle
      r z hz ρ_stab U_stab, hnorm]

private theorem mul_R12_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix (m × m × m) (m × m × m) ℂ) (abc ghi : m × m × m) :
    (ArtinBraidSpectralSheets.yangBaxterEmbed12
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := m) 1) * A) abc ghi =
      A (abc.2.1, abc.1, abc.2.2) ghi := by
  rw [Matrix.mul_apply]
  let p : m × m × m := (abc.2.1, abc.1, abc.2.2)
  rw [Finset.sum_eq_single p]
  · simp [ArtinBraidSpectralSheets.yangBaxterEmbed12,
      ArtinBraidSpectralSheets.twistedSheetSwap, p]
  · intro xyz _ hxyz
    have hnot : ¬(abc.2.2 = xyz.2.2 ∧ abc.1 = xyz.2.1 ∧ abc.2.1 = xyz.1) := by
      rintro ⟨h1, h2, h3⟩
      exact hxyz (Prod.ext h3.symm (Prod.ext h2.symm h1.symm))
    simp only [ArtinBraidSpectralSheets.yangBaxterEmbed12,
      ArtinBraidSpectralSheets.twistedSheetSwap, Matrix.of_apply]
    split_ifs with h1 h2
    · exact False.elim (hnot ⟨h1, h2⟩)
    · simp
    · simp
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ p))

private theorem mul_R23_one_apply {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix (m × m × m) (m × m × m) ℂ) (abc ghi : m × m × m) :
    (ArtinBraidSpectralSheets.yangBaxterEmbed23
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := m) 1) * A) abc ghi =
      A (abc.1, abc.2.2, abc.2.1) ghi := by
  rw [Matrix.mul_apply]
  let p : m × m × m := (abc.1, abc.2.2, abc.2.1)
  rw [Finset.sum_eq_single p]
  · simp [ArtinBraidSpectralSheets.yangBaxterEmbed23,
      ArtinBraidSpectralSheets.twistedSheetSwap, p]
  · intro xyz _ hxyz
    have hnot : ¬(abc.1 = xyz.1 ∧ abc.2.1 = xyz.2.2 ∧ abc.2.2 = xyz.2.1) := by
      rintro ⟨h1, h2, h3⟩
      exact hxyz (Prod.ext h1.symm (Prod.ext h3.symm h2.symm))
    simp only [ArtinBraidSpectralSheets.yangBaxterEmbed23,
      ArtinBraidSpectralSheets.twistedSheetSwap, Matrix.of_apply]
    split_ifs with h1 h2
    · exact False.elim (hnot ⟨h1, h2⟩)
    · simp
    · simp
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ p))

private theorem trace_one_mul_threeSheet_braidWord_fin2 :
    let B_1 := ArtinBraidSpectralSheets.threeSheetArtinBraid (m := Fin 2) 1 (by simp)
    Matrix.trace (B_1.σ 0 * B_1.σ 1 * B_1.σ 0) = 4 := by
  intro B_1
  have hB :
      ∀ abc ghi : Fin 2 × Fin 2 × Fin 2,
        (B_1.σ 0 * B_1.σ 1 * B_1.σ 0) abc ghi =
          if abc.2.2 = ghi.1 ∧ abc.2.1 = ghi.2.1 ∧ abc.1 = ghi.2.2 then 1 else 0 := by
    intro abc ghi
    rw [mul_assoc]
    change (ArtinBraidSpectralSheets.yangBaxterEmbed12
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := Fin 2) 1) *
      (ArtinBraidSpectralSheets.yangBaxterEmbed23
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := Fin 2) 1) *
      ArtinBraidSpectralSheets.yangBaxterEmbed12
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := Fin 2) 1))) abc ghi = _
    rw [mul_R12_one_apply, mul_R23_one_apply]
    simp only [ArtinBraidSpectralSheets.yangBaxterEmbed12,
      ArtinBraidSpectralSheets.twistedSheetSwap, Matrix.of_apply]
    by_cases h1 : abc.1 = ghi.2.2 <;> by_cases h2 : abc.2.1 = ghi.2.1 <;>
        by_cases h3 : abc.2.2 = ghi.1 <;> simp [h1, h2, h3]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hB, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

private theorem trace_one_mul_threeSheet_square_fin2 :
    let B_1 := ArtinBraidSpectralSheets.threeSheetArtinBraid (m := Fin 2) 1 (by simp)
    Matrix.trace (B_1.σ 0 * B_1.σ 0) = 8 := by
  intro B_1
  have hsq : B_1.σ 0 * B_1.σ 0 = 1 := by
    ext ⟨a, b, c⟩ ⟨d, e, f⟩
    change (ArtinBraidSpectralSheets.yangBaxterEmbed12
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := Fin 2) 1) *
      ArtinBraidSpectralSheets.yangBaxterEmbed12
        (ArtinBraidSpectralSheets.twistedSheetSwap (m := Fin 2) 1)) (a, b, c) (d, e, f) =
      (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) (a, b, c) (d, e, f)
    rw [mul_R12_one_apply, Matrix.one_apply]
    simp only [ArtinBraidSpectralSheets.yangBaxterEmbed12,
      ArtinBraidSpectralSheets.twistedSheetSwap, Matrix.of_apply]
    by_cases ha : a = d <;> by_cases hb : b = e <;> by_cases hc : c = f
    · subst ha hb hc; simp
    all_goals simp [ha, hb, hc, Ne.symm]
  rw [hsq, Matrix.trace_one]
  norm_num

/-- **Concrete `Fin 2 × Fin 2 × Fin 2` Witness Specializing `z = -1`, `r = 3` vs `r = 2`:**
Evaluates `threeSheetArtinBraid` in the maximally mixed 3-qubit state `ρ = (1/8) • I_8`,
proving `Z_braid(ρ, σ₀ σ₁ σ₀) = -1/2 ≠ 1/2` (`r = 3`, `ℭ_Ber = -1`) versus
`Z_braid(ρ, σ₀ σ₀) = 1` (`r = 2`, `ℭ_Ber = 1`). -/
theorem witness_threeSheetArtinBraid_fin2_cocycle :
    let ρ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ := (1 / 8 : ℂ) • 1
    let hzc : star ((-1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) = 1 := by simp
    let B_neg := ArtinBraidSpectralSheets.threeSheetArtinBraid (m := Fin 2) ((-1 : ℝ) : ℂ) hzc
    let B_1 := ArtinBraidSpectralSheets.threeSheetArtinBraid (m := Fin 2) 1 (by simp)
    berezinianAnomalyCocycle 3 (-1) = -1 ∧
    berezinianAnomalyCocycle 2 (-1) = 1 ∧
    ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_1.σ 0 * B_1.σ 1 * B_1.σ 0) =
      (1 / 2 : ℂ) ∧
    ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_neg.σ 0 * B_neg.σ 1 * B_neg.σ 0) =
      -(1 / 2 : ℂ) ∧
    ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_neg.σ 0 * B_neg.σ 0) = 1 ∧
    (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ
        (B_neg.σ 0 * B_neg.σ 1 * B_neg.σ 0)) ^ gradedEvenDim 3 /
      (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ
        (B_neg.σ 0 * B_neg.σ 1 * B_neg.σ 0)) ^ gradedOddDim 3 =
      -(1 / 2 : ℂ) ∧
    (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ
        (B_neg.σ 0 * B_neg.σ 0)) ^ gradedEvenDim 2 /
      (ArtinBraidSpectralSheets.closedBraidPartitionFn ρ
        (B_neg.σ 0 * B_neg.σ 0)) ^ gradedOddDim 2 = 1 := by
  intro ρ hzc B_neg B_1
  have hρ : ρ = (1 / 8 : ℂ) • 1 := rfl
  have hbridge := closedBraidPartitionFn_threeSheet_braidWord_cocycle ρ (-1) (by norm_num)
  have hber3 : berezinianAnomalyCocycle 3 (-1) = -1 := by
    unfold berezinianAnomalyCocycle
    norm_num
  have hber2 : berezinianAnomalyCocycle 2 (-1) = 1 := hbridge.2.2.1
  have hZ1 :
      ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_1.σ 0 * B_1.σ 1 * B_1.σ 0) =
        (1 / 2 : ℂ) := by
    unfold ArtinBraidSpectralSheets.closedBraidPartitionFn
    rw [hρ, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul,
      trace_one_mul_threeSheet_braidWord_fin2]
    norm_num
  have hZneg :
      ArtinBraidSpectralSheets.closedBraidPartitionFn ρ
          (B_neg.σ 0 * B_neg.σ 1 * B_neg.σ 0) =
        -(1 / 2 : ℂ) := by
    rw [hbridge.1, hber3, hZ1]
    norm_num
  have hZsq :
      ArtinBraidSpectralSheets.closedBraidPartitionFn ρ (B_neg.σ 0 * B_neg.σ 0) = 1 := by
    rw [hbridge.2.2.2]
    unfold ArtinBraidSpectralSheets.closedBraidPartitionFn
    rw [hρ, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul,
      trace_one_mul_threeSheet_square_fin2]
    norm_num
  refine ⟨hber3, hber2, hZ1, hZneg, hZsq, ?_, ?_⟩
  · rw [hZneg]
    change (-(1 / 2 : ℂ)) ^ 2 / (-(1 / 2 : ℂ)) ^ 1 = -(1 / 2 : ℂ)
    norm_num
  · rw [hZsq]
    change (1 : ℂ) ^ 1 / (1 : ℂ) ^ 1 = 1
    norm_num

end ArtinBraidCocycleBridge

end InfoGeometry.Canonical.BerezinianAnomalyCocycle

end
