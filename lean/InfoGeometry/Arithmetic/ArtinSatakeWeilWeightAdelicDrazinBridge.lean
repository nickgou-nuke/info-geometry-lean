/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.BlochKatoMotivicTamagawaBridge

/-!
# Artin-Satake-Weil Purity-Adelic Drazin-Berezinian Bridge

Connects Weil-weight metric purity (`Fᴴ H F = q^w H`, `H > 0`), integral
Smith normal form / adelic height (`log |det F| = ∑_p v_p(d_i) log p`),
graded Berezinian volume scaling, and semisimplicity (absence of Jordan
nilpotent defects):

1. `scaled_metric_det_sq_real` & `scaled_metric_det_normSq_complex`:
   `Fᴴ H F = c • H` with `H.det ≠ 0` implies `‖F.det‖^2 = c^d`.
2. `integral_weil_det_natAbs_sq` & `integral_weil_log_smith_prod`:
   For an integral operator `F_Z : Matrix (Fin d) (Fin d) ℤ` with `SmithDecomposition`,
   `log (∏ i, |(hS.d i)|) = (d * w / 2) * log q`.
3. `integral_weil_weight_zero_unimodular`:
   Weight-zero integral purity (`w = 0`) forces `F_Z.det.natAbs = 1` and
   `(hS.d i).natAbs = 1` for all `i` (zero adelic information loss).
4. `graded_weil_berezinian_norm`, `graded_weil_berezinian_log`, `central_pin_det_sign`:
   Signed Berezinian volume `q^((n₊ - n₋) * w / 2)` and central Pin sign.
5. `weilWeight_no_nilpotent_jordan_index_two`:
   Any `H`-isometry (`Uᴴ H U = H`, `H.PosDef`) with `(U - μ • 1)^2 *ᵥ v = 0` (`‖μ‖ = 1`)
   satisfies `(U - μ • 1) *ᵥ v = 0` (ruling out nilpotent Jordan defects).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.ArtinSatakeWeilWeightAdelicDrazinBridge

open Matrix
open InfoGeometry.Arithmetic.LanglandsArtinPurityReciprocity
open InfoGeometry.Canonical.AdelicSmithBKMBerezinianLoss
open scoped BigOperators ComplexOrder

/-! ## 1. Scaled Metric Determinant Identities (Real & Complex) -/

/-- Real scaled metric determinant identity: `Fᵀ H F = c • H` with `H.det ≠ 0`
    implies `F.det ^ 2 = c ^ Fintype.card n`. -/
theorem scaled_metric_det_sq_real {n : Type*} [Fintype n] [DecidableEq n]
    (F H : Matrix n n ℝ) (c : ℝ) (hH : H.det ≠ 0)
    (hF : Fᵀ * H * F = c • H) :
    F.det ^ 2 = c ^ Fintype.card n := by
  have hd := congrArg Matrix.det hF
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at hd
  apply mul_right_cancel₀ hH
  calc F.det ^ 2 * H.det = (F.det * F.det) * H.det := by rw [pow_two]
    _ = (F.det * H.det) * F.det := by rw [mul_right_comm]
    _ = c ^ Fintype.card n * H.det := hd

/-- Complex Hermitian scaled metric determinant identity: `Fᴴ H F = (c : ℂ) • H`
    with `H.PosDef` implies `‖F.det‖ ^ 2 = c ^ Fintype.card n`. -/
theorem scaled_metric_det_normSq_complex {n : Type*} [Fintype n] [DecidableEq n]
    (F H : Matrix n n ℂ) (hH : H.PosDef) (c : ℝ)
    (hF : Fᴴ * H * F = (c : ℂ) • H) :
    ‖F.det‖ ^ 2 = c ^ Fintype.card n := by
  have hd := congrArg Matrix.det hF
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul] at hd
  have hnorm : (star F.det * H.det) * F.det =
      ((‖F.det‖ ^ 2 : ℝ) : ℂ) * H.det := by
    calc (star F.det * H.det) * F.det
        = (F.det * star F.det) * H.det := by rw [mul_right_comm, mul_comm (star F.det) F.det]
      _ = ((‖F.det‖ ^ 2 : ℝ) : ℂ) * H.det := by
        rw [RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
  rw [hnorm] at hd
  have hHne : H.det ≠ 0 := hH.det_pos.ne'
  have heq : ((‖F.det‖ ^ 2 : ℝ) : ℂ) = ((c ^ Fintype.card n : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hHne
    simpa [Complex.ofReal_pow] using hd
  exact Complex.ofReal_injective heq

/-- Weil-weight determinant norm: `Fᴴ H F = q^w • H` (`H > 0`, `q > 0`) implies
    `‖F.det‖ = q ^ ((Fintype.card n : ℝ) * w / 2)`. -/
theorem weilWeight_det_norm {n : Type*} [Fintype n] [DecidableEq n]
    (F H : Matrix n n ℂ) (hH : H.PosDef) (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hF : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H) :
    ‖F.det‖ = q ^ ((Fintype.card n : ℝ) * w / 2) := by
  have hsq := scaled_metric_det_normSq_complex F H hH (q ^ w) hF
  have hpow : (q ^ w) ^ Fintype.card n = q ^ ((Fintype.card n : ℝ) * w) := by
    rw [← Real.rpow_natCast (q ^ w) (Fintype.card n), ← Real.rpow_mul hq.le, mul_comm]
  rw [hpow] at hsq
  have hsqrt := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg F.det), Real.sqrt_eq_rpow, ← Real.rpow_mul hq.le,
    ← div_eq_mul_one_div] at hsqrt
  exact hsqrt

/-! ## 2. Integral Lattice Purity & Smith Valuation Conservation -/

/-- Integral Weil-weight determinant identity in terms of Smith invariant factors. -/
theorem integral_weil_det_natAbs_sq {d : ℕ}
    (F_Z : Matrix (Fin d) (Fin d) ℤ) (hS : SmithDecomposition F_Z)
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (q : ℝ) (w : ℝ)
    (hF : (F_Z.map (Int.castRingHom ℂ))ᴴ * H * (F_Z.map (Int.castRingHom ℂ)) =
      ((q ^ w : ℝ) : ℂ) • H) :
    (∏ i : Fin d, ((hS.d i).natAbs : ℝ)) ^ 2 = (q ^ w) ^ d := by
  have hdet_map : (F_Z.map (Int.castRingHom ℂ)).det = (F_Z.det : ℂ) :=
    ((Int.castRingHom ℂ).map_det F_Z).symm
  have hsq := scaled_metric_det_normSq_complex (F_Z.map (Int.castRingHom ℂ)) H hH (q ^ w) hF
  have habs : (|(F_Z.det : ℝ)|) = ∏ i : Fin d, ((hS.d i).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, smith_det_natAbs hS, Nat.cast_prod]
    simp
  rw [hdet_map, Complex.norm_intCast, habs] at hsq
  simpa [Fintype.card_fin] using hsq

/-- Adelic logarithmic Smith height equals `(d * w / 2) * log q`. -/
theorem integral_weil_log_smith_prod {d : ℕ}
    (F_Z : Matrix (Fin d) (Fin d) ℤ) (hS : SmithDecomposition F_Z)
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hF : (F_Z.map (Int.castRingHom ℂ))ᴴ * H * (F_Z.map (Int.castRingHom ℂ)) =
      ((q ^ w : ℝ) : ℂ) • H) :
    Real.log (∏ i : Fin d, ((hS.d i).natAbs : ℝ)) = ((d : ℝ) * w / 2) * Real.log q := by
  have hnorm := weilWeight_det_norm (F_Z.map (Int.castRingHom ℂ)) H hH q hq w hF
  have hdet_map : (F_Z.map (Int.castRingHom ℂ)).det = (F_Z.det : ℂ) :=
    ((Int.castRingHom ℂ).map_det F_Z).symm
  rw [hdet_map, Complex.norm_intCast, Fintype.card_fin] at hnorm
  have hnat : (|(F_Z.det : ℝ)|) = ∏ i : Fin d, ((hS.d i).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, smith_det_natAbs hS, Nat.cast_prod]
    simp
  rw [hnat] at hnorm
  rw [hnorm, Real.log_rpow hq]

/-- Weight-zero integral purity (`w = 0`, `Fᴴ H F = H`) forces `F_Z` to be unimodular
    and every Smith invariant factor to have `natAbs = 1` (zero adelic loss). -/
theorem integral_weil_weight_zero_unimodular {d : ℕ}
    (F_Z : Matrix (Fin d) (Fin d) ℤ) (hS : SmithDecomposition F_Z)
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (hF : (F_Z.map (Int.castRingHom ℂ))ᴴ * H * (F_Z.map (Int.castRingHom ℂ)) = H) :
    F_Z.det.natAbs = 1 ∧ ∀ i : Fin d, (hS.d i).natAbs = 1 := by
  have hF' : (F_Z.map (Int.castRingHom ℂ))ᴴ * H * (F_Z.map (Int.castRingHom ℂ)) =
      (((1 : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) • H := by
    simpa using hF
  have hsq := integral_weil_det_natAbs_sq F_Z hS H hH 1 0 hF'
  simp only [Real.one_rpow, one_pow] at hsq
  have hprod_nat : (∏ i : Fin d, (hS.d i).natAbs) ^ 2 = 1 := by
    have hcast : (((∏ i : Fin d, (hS.d i).natAbs) ^ 2 : ℕ) : ℝ) = (1 : ℕ) := by
      push_cast
      exact hsq
    exact Nat.cast_injective hcast
  have hprod1 : ∏ i : Fin d, (hS.d i).natAbs = 1 :=
    Nat.eq_one_of_mul_eq_one_left (by rw [← pow_two]; exact hprod_nat)
  refine ⟨(smith_det_natAbs hS).trans hprod1, ?_⟩
  intro i
  exact Finset.prod_eq_one_iff.mp hprod1 i (Finset.mem_univ i)

/-! ## 3. Graded Pure Frobenius Berezinian Volume & Central Pin Sign -/

theorem graded_weil_berezinian_norm {n_pos n_neg : ℕ}
    (F_pos H_pos : Matrix (Fin n_pos) (Fin n_pos) ℂ) (hH_pos : H_pos.PosDef)
    (F_neg H_neg : Matrix (Fin n_neg) (Fin n_neg) ℂ) (hH_neg : H_neg.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hs_pos : F_posᴴ * H_pos * F_pos = ((q ^ w : ℝ) : ℂ) • H_pos)
    (hs_neg : F_negᴴ * H_neg * F_neg = ((q ^ w : ℝ) : ℂ) • H_neg) :
    ‖F_pos.det / F_neg.det‖ = q ^ (((n_pos : ℝ) - n_neg) * w / 2) := by
  have h1 := weilWeight_det_norm F_pos H_pos hH_pos q hq w hs_pos
  have h2 := weilWeight_det_norm F_neg H_neg hH_neg q hq w hs_neg
  rw [Fintype.card_fin] at h1 h2
  rw [norm_div, h1, h2, ← Real.rpow_sub hq, sub_mul, sub_div]

theorem graded_weil_berezinian_log {n_pos n_neg : ℕ}
    (F_pos H_pos : Matrix (Fin n_pos) (Fin n_pos) ℂ) (hH_pos : H_pos.PosDef)
    (F_neg H_neg : Matrix (Fin n_neg) (Fin n_neg) ℂ) (hH_neg : H_neg.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hs_pos : F_posᴴ * H_pos * F_pos = ((q ^ w : ℝ) : ℂ) • H_pos)
    (hs_neg : F_negᴴ * H_neg * F_neg = ((q ^ w : ℝ) : ℂ) • H_neg) :
    Real.log ‖F_pos.det / F_neg.det‖ = (((n_pos : ℝ) - n_neg) * w / 2) * Real.log q := by
  rw [graded_weil_berezinian_norm F_pos H_pos hH_pos F_neg H_neg hH_neg q hq w hs_pos hs_neg,
    Real.log_rpow hq]

theorem central_pin_det_sign (n_pos n_neg : ℕ) :
    (-1 : Matrix (Fin n_pos) (Fin n_pos) ℂ).det / (-1 : Matrix (Fin n_neg) (Fin n_neg) ℂ).det =
      (-1 : ℂ) ^ n_pos / (-1 : ℂ) ^ n_neg := by
  rw [Matrix.det_neg, Matrix.det_neg, Matrix.det_one, Matrix.det_one,
    Fintype.card_fin, Fintype.card_fin, mul_one, mul_one]

/-! ## 4. Purity Rules Out Nilpotent Jordan Defects -/

/-- Any `H`-isometry (`Uᴴ H U = H`, `H.PosDef`) cannot have a Jordan block of
    size ≥ 2 at any unit-circle spectral value `μ` (`‖μ‖ = 1`):
    `(U - μ • 1)^2 *ᵥ v = 0` implies `(U - μ • 1) *ᵥ v = 0`. -/
theorem weilWeight_no_nilpotent_jordan_index_two {d : ℕ}
    (U H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (hU : Uᴴ * H * U = H)
    {μ : ℂ} (hμ : ‖μ‖ = 1) (v : Fin d → ℂ)
    (hJ : ((U - μ • (1 : Matrix (Fin d) (Fin d) ℂ)) ^ 2) *ᵥ v = 0) :
    (U - μ • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v = 0 := by
  let z : Fin d → ℂ := (U - μ • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v
  have hz_eig : (U - μ • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ z = 0 := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, ← pow_two]
    exact hJ
  have hUz : U *ᵥ z = μ • z := by
    have hsub : U *ᵥ z - μ • z = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hz_eig
    exact sub_eq_zero.mp hsub
  have hUv : U *ᵥ v = μ • v + z := by
    have hdef : z = U *ᵥ v - μ • v := by
      dsimp [z]
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hdef]
    abel
  have hisom : star (U *ᵥ z) ⬝ᵥ (H *ᵥ (U *ᵥ v)) = star z ⬝ᵥ (H *ᵥ v) := by
    calc star (U *ᵥ z) ⬝ᵥ (H *ᵥ (U *ᵥ v))
        = (star z ᵥ* Uᴴ) ⬝ᵥ (H *ᵥ (U *ᵥ v)) := by rw [Matrix.star_mulVec]
      _ = star z ⬝ᵥ (Uᴴ *ᵥ (H *ᵥ (U *ᵥ v))) := by rw [← Matrix.dotProduct_mulVec]
      _ = star z ⬝ᵥ ((Uᴴ * H * U) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = star z ⬝ᵥ (H *ᵥ v) := by rw [hU]
  rw [hUz, hUv, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    smul_dotProduct, RCLike.star_def, mul_comm ((starRingEnd ℂ) μ),
    Complex.mul_conj, ← Complex.sq_norm, hμ, one_pow, Complex.ofReal_one,
    one_smul] at hisom
  have hzero_term : (starRingEnd ℂ) μ * (star z ⬝ᵥ (H *ᵥ z)) = 0 := by
    have hsub := congrArg (fun x => x - star z ⬝ᵥ (H *ᵥ v)) hisom.symm
    simpa [smul_eq_mul] using hsub
  have hμ_ne : (starRingEnd ℂ) μ ≠ 0 := by
    rw [map_ne_zero]
    exact norm_ne_zero_iff.mp (by rw [hμ]; norm_num)
  have hzH : star z ⬝ᵥ (H *ᵥ z) = 0 := (mul_eq_zero.mp hzero_term).resolve_left hμ_ne
  by_contra hz_ne
  have hpos := hH.re_dotProduct_pos hz_ne
  rw [hzH, RCLike.zero_re] at hpos
  exact lt_irrefl 0 hpos

end InfoGeometry.Arithmetic.ArtinSatakeWeilWeightAdelicDrazinBridge
