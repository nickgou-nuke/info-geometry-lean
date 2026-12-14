/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Divisibility Colimits, Finite-Stage Coordinates, and Ordered C*-Algebra `CFC.log` Limits

Complements `InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit` with:
1. Categorical `CategoryTheory.Functor.Final` for the factorial chain `ℕ ⥤ (ℕ+, ∣)` and the
   exact parity counterexample separating divisibility convergence from sequential convergence.
2. Exact finite-stage coordinate equivalence `stageEquiv : (-n, ∞) ≃ (0, ∞)`, the positive-base
   branch counterexample `E_2(-4) = 1`, deformed addition `u ⊕_n v = u + v + uv / n`, and the
   explicit `Type`-valued chart-refinement colimit `D ≅ (0, ∞)`.
3. Genuine order-category `IsColimit` certificates (`Preorder.colimitCoconeOfIsLUB`) for:
   - `Real.log x = inf_{n : PNatDiv} n * (x^{1/n} - 1)` in `ℝᵒᵖ` (`x > 0`), and
   - `Real.exp z = sup_{n : EulerIndex z} (1 + z / n)^n` in `ℝ`.
4. Quantitative scalar bound `|F_n(x) - log x| ≤ |log x|² / n`, variable-input Euler convergence
   `z_n → a ⇒ (1 + z_n / n)^n → exp a` (valid in any Banach algebra `A`), `exp (log x) = x`,
   and the complex non-injectivity boundary (`Complex.exp` has no global left inverse).
5. Ordered `C⋆`-algebra continuous functional calculus (`CFC.log`) fractional-root convergence
   `n • (a^{1/n} - 1) → CFC.log a` and `-n • (a^{1/n} - 1) → -CFC.log a` for
   `IsStrictlyPositive a`, plus the exact finite-stage identity `(1 + n⁻¹ • F_n(a))^n = a`.
-/

noncomputable section

namespace InfoGeometry.Analysis.DivisibilityExpLogCFCColimitBridge

open scoped Topology
open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit

/-! ## Section 1: Divisibility Finality and Convergence Separation -/

/-- The monotone functor `k ↦ (k + 1)!` from `(ℕ, ≤)` into `(PNatDiv, ∣)`. -/
abbrev factorialFunctor : ℕ ⥤ PNatDiv :=
  factorialChain_mono.functor

/-- `factorialFunctor` is categorically final (`Functor.Final`), since `(k + 1)!` is cofinal
in `(ℕ+, ∣)`. -/
instance : Functor.Final factorialFunctor :=
  (Monotone.final_functor_iff factorialChain_mono).mpr factorialChain_cofinal

/-- Parity indicator along divisibility `(ℕ+, ∣)`. -/
def parityDivSeq (n : PNatDiv) : ℝ :=
  if 2 ∣ (n.val : ℕ) then 0 else 1

/-- Parity indicator along ordinary natural numbers `ℕ`. -/
def parityNatSeq (k : ℕ) : ℝ :=
  if 2 ∣ k then 0 else 1

/-- Along divisibility `(ℕ+, ∣)`, the parity indicator converges to `0` since every multiple
of `2` lies above `⟨2⟩`. -/
theorem tendsto_parityDivSeq :
    Filter.Tendsto parityDivSeq Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨⟨2⟩, fun n hn => ?_⟩
  have hdvd : 2 ∣ (n.val : ℕ) := hn
  simp [parityDivSeq, hdvd]

/-- Along ordinary `ℕ`, the parity indicator oscillates between `0` and `1` and has no limit,
showing cofinality preserves colimits of specified diagrams without identifying general
divisibility convergence with sequential convergence. -/
theorem not_exists_tendsto_parityNatSeq :
    ¬ ∃ L : ℝ, Filter.Tendsto parityNatSeq Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have heven : Filter.Tendsto (fun m : ℕ => parityNatSeq (2 * m)) Filter.atTop (nhds L) :=
    hL.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩)
  have hodd : Filter.Tendsto (fun m : ℕ => parityNatSeq (2 * m + 1)) Filter.atTop (nhds L) :=
    hL.comp (by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun m hm => by omega⟩)
  have heven0 : (fun m : ℕ => parityNatSeq (2 * m)) = fun _ => 0 := by
    funext m
    simp [parityNatSeq]
  have hodd1 : (fun m : ℕ => parityNatSeq (2 * m + 1)) = fun _ => 1 := by
    funext m
    have hndvd : ¬ 2 ∣ (2 * m + 1) := by omega
    simp [parityNatSeq, hndvd]
  rw [heven0] at heven
  rw [hodd1] at hodd
  have hL0 : L = 0 := tendsto_nhds_unique heven tendsto_const_nhds
  have hL1 : L = 1 := tendsto_nhds_unique hodd tendsto_const_nhds
  linarith

/-! ## Section 2: Finite-Stage Coordinates, Deformed Addition, and `Type` Chart Colimit -/

/-- Scalar Euler map `opEuler n z = (1 + z / n)^n` simplifies explicitly on `ℝ`. -/
theorem opEuler_real_eq (n : PNatDiv) (z : ℝ) :
    opEuler n z = (1 + z / (n.val : ℝ)) ^ (n.val : ℕ) := by
  simp only [opEuler, smul_eq_mul, inv_mul_eq_div]

/-- Fractional-root difference coordinate map `F_n(x) = n * (x^{1/n} - 1)` on `ℝ`. -/
def rootLog (n : PNatDiv) (x : ℝ) : ℝ :=
  (n.val : ℝ) * (x ^ ((n.val : ℝ)⁻¹) - 1)

theorem rootLog_eq_opRootDiff (n : PNatDiv) (x : ℝ) :
    rootLog n x = opRootDiff n (x ^ ((n.val : ℝ)⁻¹)) := by
  simp only [rootLog, opRootDiff, smul_eq_mul]

private lemma pnat_real_pos (n : PNatDiv) : (0 : ℝ) < (n.val : ℝ) := by
  exact_mod_cast n.val.pos

private lemma pnat_real_ne_zero (n : PNatDiv) : (n.val : ℝ) ≠ 0 :=
  (pnat_real_pos n).ne'

/-- Positivity preservation: `z > -n` implies `opEuler n z > 0`. -/
theorem opEuler_pos {n : PNatDiv} {z : ℝ} (hz : -(n.val : ℝ) < z) :
    0 < opEuler n z := by
  rw [opEuler_real_eq]
  have hn : (0 : ℝ) < (n.val : ℝ) := pnat_real_pos n
  have hbase : 0 < 1 + z / (n.val : ℝ) := by
    have hdiv : -1 < z / (n.val : ℝ) := by
      rw [lt_div_iff₀ hn]
      linarith
    linarith
  exact pow_pos hbase _

/-- Domain preservation: `x > 0` implies `rootLog n x > -n`. -/
theorem neg_lt_rootLog {n : PNatDiv} {x : ℝ} (hx : 0 < x) :
    -(n.val : ℝ) < rootLog n x := by
  have hn : (0 : ℝ) < (n.val : ℝ) := pnat_real_pos n
  have hr : 0 < x ^ ((n.val : ℝ)⁻¹) := Real.rpow_pos_of_pos hx _
  rw [rootLog]
  nlinarith

/-- Right inverse `E_n (F_n x) = x` for `x > 0`. -/
theorem opEuler_rootLog {n : PNatDiv} {x : ℝ} (hx : 0 < x) :
    opEuler n (rootLog n x) = x := by
  rw [rootLog_eq_opRootDiff, opEuler_opRootDiff]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    inv_mul_cancel₀ (pnat_real_ne_zero n), Real.rpow_one]

/-- Left inverse `F_n (E_n z) = z` on the positive-base branch `z > -n`. -/
theorem rootLog_opEuler {n : PNatDiv} {z : ℝ} (hz : -(n.val : ℝ) < z) :
    rootLog n (opEuler n z) = z := by
  have hn : (0 : ℝ) < (n.val : ℝ) := pnat_real_pos n
  have hbase : 0 < 1 + z / (n.val : ℝ) := by
    have : -1 < z / (n.val : ℝ) := by rw [lt_div_iff₀ hn]; linarith
    linarith
  rw [rootLog, opEuler_real_eq, ← Real.rpow_natCast (1 + z / (n.val : ℝ)) n.val,
    ← Real.rpow_mul hbase.le, mul_inv_cancel₀ hn.ne', Real.rpow_one]
  field_simp [hn.ne']
  ring

/-- Exact finite-stage bijection `E_n : (-n, ∞) ≃ (0, ∞)` with inverse `F_n`. -/
def stageEquiv (n : PNatDiv) : {z : ℝ // -(n.val : ℝ) < z} ≃ {x : ℝ // 0 < x} where
  toFun z := ⟨opEuler n z.1, opEuler_pos z.2⟩
  invFun x := ⟨rootLog n x.1, neg_lt_rootLog x.2⟩
  left_inv z := Subtype.ext (rootLog_opEuler z.2)
  right_inv x := Subtype.ext (opEuler_rootLog x.2)

/-- Branch-restriction counterexample: outside `(-n, ∞)`, `E_2(-4) = 1` yet `F_2(1) = 0 ≠ -4`. -/
theorem opEuler_two_neg_four :
    opEuler ⟨2⟩ (-4 : ℝ) = 1 ∧ rootLog ⟨2⟩ 1 = 0 ∧ (0 : ℝ) ≠ -4 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [opEuler_real_eq]
    norm_num
  · rw [rootLog]
    norm_num

/-- Deformed stage addition `u ⊕_n v := u + v + (u * v) / n`. -/
def deformedAdd (n : PNatDiv) (u v : ℝ) : ℝ :=
  u + v + (u * v) / (n.val : ℝ)

theorem deformedAdd_comm (n : PNatDiv) (u v : ℝ) :
    deformedAdd n u v = deformedAdd n v u := by
  simp only [deformedAdd]; ring

theorem deformedAdd_zero (n : PNatDiv) (u : ℝ) :
    deformedAdd n u 0 = u := by
  simp only [deformedAdd]; ring

theorem zero_deformedAdd (n : PNatDiv) (v : ℝ) :
    deformedAdd n 0 v = v := by
  simp only [deformedAdd]; ring

theorem deformedAdd_assoc (n : PNatDiv) (u v w : ℝ) :
    deformedAdd n (deformedAdd n u v) w = deformedAdd n u (deformedAdd n v w) := by
  have hn := pnat_real_ne_zero n
  simp only [deformedAdd]
  field_simp [hn]
  ring

/-- The interval `(-n, ∞)` is closed under `deformedAdd n`. -/
theorem neg_lt_deformedAdd {n : PNatDiv} {u v : ℝ}
    (hu : -(n.val : ℝ) < u) (hv : -(n.val : ℝ) < v) :
    -(n.val : ℝ) < deformedAdd n u v := by
  have hn := pnat_real_pos n
  have h1 : 0 < u + (n.val : ℝ) := by linarith
  have h2 : 0 < v + (n.val : ℝ) := by linarith
  have hprod : 0 < (u + (n.val : ℝ)) * (v + (n.val : ℝ)) := mul_pos h1 h2
  have hid : (n.val : ℝ) * (deformedAdd n u v + (n.val : ℝ)) =
      (u + (n.val : ℝ)) * (v + (n.val : ℝ)) := by
    simp only [deformedAdd]
    field_simp [hn.ne']
    ring
  nlinarith

/-- Homomorphism law `E_n(u ⊕_n v) = E_n(u) * E_n(v)`. -/
theorem opEuler_deformedAdd (n : PNatDiv) (u v : ℝ) :
    opEuler n (deformedAdd n u v) = opEuler n u * opEuler n v := by
  have hn := pnat_real_ne_zero n
  simp only [opEuler_real_eq, deformedAdd, ← mul_pow]
  congr 1
  field_simp [hn]
  ring

/-- Logarithmic deformed-addition law `F_n(xy) = F_n(x) ⊕_n F_n(y)` for `x, y ≥ 0`. -/
theorem rootLog_mul (n : PNatDiv) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rootLog n (x * y) = deformedAdd n (rootLog n x) (rootLog n y) := by
  have hn := pnat_real_ne_zero n
  rw [rootLog_eq_opRootDiff, rootLog_eq_opRootDiff, rootLog_eq_opRootDiff,
    Real.mul_rpow hx hy, opRootDiff_mul_noncomm]
  simp only [deformedAdd, smul_eq_mul]
  ring

/-- Transition map `T_{n,m} = F_m ∘ E_n` between finite coordinate charts `(-n, ∞) → (-m, ∞)`. -/
def chartTransition (n m : PNatDiv) (z : {u : ℝ // -(n.val : ℝ) < u}) :
    {v : ℝ // -(m.val : ℝ) < v} :=
  (stageEquiv m).symm (stageEquiv n z)

/-- Type-valued chart refinement functor `D(n) = (-n, ∞)`. -/
def chartDiagram : PNatDiv ⥤ Type where
  obj n := {z : ℝ // -(n.val : ℝ) < z}
  map {n m} _ := TypeCat.ofHom (chartTransition n m)
  map_id n := by
    refine TypeCat.homEquiv.injective (funext fun z => ?_)
    exact (stageEquiv n).symm_apply_apply z
  map_comp {n m k} _ _ := by
    refine TypeCat.homEquiv.injective (funext fun z => ?_)
    exact (congrArg (stageEquiv k).symm ((stageEquiv m).apply_symm_apply (stageEquiv n z))).symm

/-- Explicit cocone on `chartDiagram` with apex `{x : ℝ // 0 < x}`. -/
def chartCocone : Cocone chartDiagram where
  pt := {x : ℝ // 0 < x}
  ι :=
    { app n := TypeCat.ofHom (stageEquiv n)
      naturality {n m} _ := by
        refine TypeCat.homEquiv.injective (funext fun z => ?_)
        exact (stageEquiv m).apply_symm_apply (stageEquiv n z) }

/-- `chartCocone` is a genuine `IsColimit` cocone in `Type`, witnessing the natural
isomorphism `chartDiagram ≅ (0, ∞)` across refinements. -/
def chartCocone_isColimit : IsColimit chartCocone where
  desc s := TypeCat.ofHom fun z => s.ι.app ⟨1⟩ ((stageEquiv ⟨1⟩).symm z)
  fac s n := by
    refine TypeCat.homEquiv.injective (funext fun u => ?_)
    have h1n : (⟨1⟩ : PNatDiv) ≤ n := one_dvd (n.val : ℕ)
    have hnat := congrArg (fun φ : chartDiagram.obj ⟨1⟩ ⟶ s.pt =>
      φ ((stageEquiv ⟨1⟩).symm (stageEquiv n u))) (s.ι.naturality (homOfLE h1n))
    have hback : chartTransition ⟨1⟩ n ((stageEquiv ⟨1⟩).symm (stageEquiv n u)) = u :=
      (congrArg (stageEquiv n).symm ((stageEquiv ⟨1⟩).apply_symm_apply (stageEquiv n u))).trans
        ((stageEquiv n).symm_apply_apply u)
    change (s.ι.app ⟨1⟩) ((stageEquiv ⟨1⟩).symm (stageEquiv n u)) = (s.ι.app n) u
    exact (hnat.symm).trans (congrArg (s.ι.app n) hback)
  uniq s m hm := by
    refine TypeCat.homEquiv.injective (funext fun x => ?_)
    have h := congrArg (fun φ : chartDiagram.obj ⟨1⟩ ⟶ s.pt =>
      φ ((stageEquiv ⟨1⟩).symm x)) (hm ⟨1⟩)
    change m x = s.ι.app ⟨1⟩ ((stageEquiv ⟨1⟩).symm x)
    exact Eq.trans (congrArg m ((stageEquiv ⟨1⟩).apply_symm_apply x)).symm h

/-- Coordinate transitions are generally non-identity: `T_{1,2}(1) = 2(√2 - 1) ≠ 1`. -/
theorem chartTransition_one_two_at_one :
    (chartTransition ⟨1⟩ ⟨2⟩ ⟨1, by norm_num⟩).1 = 2 * (Real.sqrt 2 - 1) ∧
      (chartTransition ⟨1⟩ ⟨2⟩ ⟨1, by norm_num⟩).1 ≠ 1 := by
  have heq : (chartTransition ⟨1⟩ ⟨2⟩ ⟨1, by norm_num⟩).1 = 2 * (Real.sqrt 2 - 1) := by
    have h0 : (chartTransition ⟨1⟩ ⟨2⟩ ⟨1, by norm_num⟩).1 = rootLog ⟨2⟩ (opEuler ⟨1⟩ 1) := rfl
    rw [h0, opEuler_real_eq, rootLog]
    simp only [PNat.val_ofNat, Nat.cast_one, div_one, pow_one, Nat.cast_ofNat]
    rw [show (1 + (1 : ℝ)) = 2 by norm_num, Real.sqrt_eq_rpow, one_div]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-! ## Section 3: Order-Category `IsColimit` Certificates in `ℝᵒᵖ` and `ℝ` -/

/-- Bernoulli monotonicity: for `x > 0`, `n ∣ m` implies `F_m(x) ≤ F_n(x)`. -/
theorem rootLog_antitone {x : ℝ} (hx : 0 < x) :
    Antitone fun n : PNatDiv => rootLog n x := by
  intro n m hdvd
  rcases hdvd with ⟨k, hk⟩
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := pnat_real_pos n
  have hm_pos : (0 : ℝ) < (m.val : ℝ) := pnat_real_pos m
  have hk_pos : 0 < k := by
    rcases k with _ | k'
    · exfalso; have := m.val.pos; omega
    · exact Nat.succ_pos k'
  let r : ℝ := x ^ ((m.val : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hx _
  have hbern : 1 + (k : ℝ) * (r - 1) ≤ r ^ k := by
    have h := one_add_mul_le_pow (by linarith : -2 ≤ r - 1) k
    rwa [add_sub_cancel] at h
  have hpow : r ^ k = x ^ ((n.val : ℝ)⁻¹) := by
    dsimp [r]
    rw [← Real.rpow_natCast (x ^ ((m.val : ℝ)⁻¹)) k, ← Real.rpow_mul hx.le]
    congr 1
    have hcast : (m.val : ℝ) = (n.val : ℝ) * (k : ℝ) := by exact_mod_cast hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    rw [hcast]
    field_simp [hn_pos.ne', hk_ne]
  have hdiff : (k : ℝ) * (r - 1) ≤ x ^ ((n.val : ℝ)⁻¹) - 1 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiff hn_pos.le
  have hcast : (m.val : ℝ) = (n.val : ℝ) * (k : ℝ) := by exact_mod_cast hk
  calc rootLog m x
      = (m.val : ℝ) * (r - 1) := rfl
    _ = (n.val : ℝ) * ((k : ℝ) * (r - 1)) := by rw [hcast]; ring
    _ ≤ (n.val : ℝ) * (x ^ ((n.val : ℝ)⁻¹) - 1) := hmul
    _ = rootLog n x := rfl

/-- Divisibility convergence `F_n(x) → Real.log x` for `x > 0`. -/
theorem tendsto_rootLog_divisibility {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun n : PNatDiv => rootLog n x) Filter.atTop (nhds (Real.log x)) := by
  have hbase := (tendsto_rpow_sub_one_log hx).congr (fun p => by rw [mul_comm])
  have hinv_within :
      Filter.Tendsto (fun n : PNatDiv => ((n.val : ℝ)⁻¹)) Filter.atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨pnatDiv_inv_tendsto, Filter.Eventually.of_forall fun n => ?_⟩
    exact inv_pos.mpr (pnat_real_pos n)
  exact (hbase.comp hinv_within).congr fun n => by
    simp only [Function.comp_apply, rootLog, inv_inv, mul_comm]

/-- For `x > 0`, `Real.log x` is the greatest lower bound of `{F_n(x) | n : PNatDiv}`. -/
theorem rootLog_isGLB {x : ℝ} (hx : 0 < x) :
    IsGLB (Set.range fun n : PNatDiv => rootLog n x) (Real.log x) := by
  have ht := tendsto_rootLog_divisibility hx
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine le_of_tendsto_of_tendsto ht tendsto_const_nhds ?_
    exact Filter.eventually_atTop.mpr ⟨n, fun m hm => rootLog_antitone hx hm⟩
  · intro a ha
    refine ge_of_tendsto ht ?_
    exact Filter.Eventually.of_forall fun n => ha ⟨n, rfl⟩

/-- Universal property of `log x` as an infimum over divisibility stages. -/
theorem le_log_iff_le_all_rootLog {x : ℝ} (hx : 0 < x) (a : ℝ) :
    a ≤ Real.log x ↔ ∀ n : PNatDiv, a ≤ rootLog n x := by
  have hglb := rootLog_isGLB hx
  exact ⟨fun ha n => le_trans ha (hglb.1 ⟨n, rfl⟩), fun h => hglb.2 (by rintro _ ⟨n, rfl⟩; exact h n)⟩

private lemma rootLog_dual_monotone {x : ℝ} (hx : 0 < x) :
    Monotone fun n : PNatDiv => OrderDual.toDual (rootLog n x) :=
  fun _ _ hab => OrderDual.toDual_le_toDual.mpr (rootLog_antitone hx hab)

/-- Diagram `(ℕ+, ∣) ⥤ ℝᵒᵈ` assigning `n ↦ toDual (F_n(x))`. -/
def rootLogOrderFunctor (x : ℝ) (hx : 0 < x) : PNatDiv ⥤ ℝᵒᵈ :=
  (rootLog_dual_monotone hx).functor

/-- Colimit cocone for `rootLogOrderFunctor x hx` in `ℝᵒᵈ` with apex `toDual (Real.log x)`. -/
def rootLogOrderColimit (x : ℝ) (hx : 0 < x) :
    ColimitCocone (rootLogOrderFunctor x hx) :=
  Preorder.colimitCoconeOfIsLUB (rootLogOrderFunctor x hx) (by
    have hglb := rootLog_isGLB hx
    refine ⟨?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact OrderDual.toDual_le_toDual.mpr (hglb.1 ⟨n, rfl⟩)
    · intro b hb
      exact OrderDual.toDual_le_toDual.mpr (hglb.2 (by
        rintro _ ⟨n, rfl⟩
        exact OrderDual.toDual_le_toDual.mp (hb ⟨n, rfl⟩))))

/-- Genuine `IsColimit` certificate identifying `colim_{(ℕ+, ∣)}^{ℝᵒᵈ} F_n(x) = Real.log x`. -/
def rootLogOrderColimit_isColimit (x : ℝ) (hx : 0 < x) :
    IsColimit (rootLogOrderColimit x hx).cocone :=
  (rootLogOrderColimit x hx).isColimit

/-- Admissible positive-base index subposet `{n : PNatDiv // -n < z}` for `opEuler n z`. -/
abbrev EulerIndex (z : ℝ) : Type :=
  {n : PNatDiv // -(n.val : ℝ) < z}

instance (z : ℝ) : Nonempty (EulerIndex z) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-z)
  refine ⟨⟨⟨k + 1, Nat.succ_pos k⟩⟩, ?_⟩
  have h1 : -z < ((k + 1 : ℕ) : ℝ) := lt_trans hk (by exact_mod_cast Nat.lt_succ_self k)
  change -(↑(k + 1) : ℝ) < z
  linarith

instance (z : ℝ) : IsDirectedOrder (EulerIndex z) where
  directed a b := by
    refine ⟨⟨⟨a.1.val * b.1.val⟩, ?_⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩
    have ha1 : (1 : ℝ) ≤ (a.1.val : ℝ) := by exact_mod_cast a.1.val.pos
    have hb1 : (1 : ℝ) ≤ (b.1.val : ℝ) := by exact_mod_cast b.1.val.pos
    have hmul : (a.1.val : ℝ) ≤ (a.1.val : ℝ) * (b.1.val : ℝ) := by nlinarith
    have hle : ((a.1.val * b.1.val : ℕ+) : ℝ) = (a.1.val : ℝ) * (b.1.val : ℝ) := by push_cast; rfl
    linarith [a.2]

/-- On `EulerIndex z`, `E_n(z) ≤ E_m(z)` whenever `n ∣ m` (by Bernoulli's inequality). -/
theorem euler_monotone (z : ℝ) :
    Monotone fun n : EulerIndex z => opEuler n.1 z := by
  intro n m hdvd
  change (n.1.val : ℕ) ∣ (m.1.val : ℕ) at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hn_pos : (0 : ℝ) < (n.1.val : ℝ) := pnat_real_pos n.1
  have hm_pos : (0 : ℝ) < (m.1.val : ℝ) := pnat_real_pos m.1
  have hk_pos : 0 < k := by
    rcases k with _ | k'
    · exfalso; have := m.1.val.pos; omega
    · exact Nat.succ_pos k'
  have hm_base : 0 < 1 + z / (m.1.val : ℝ) := by
    have : -1 < z / (m.1.val : ℝ) := by rw [lt_div_iff₀ hm_pos]; linarith [m.2]
    linarith
  have hn_base : 0 < 1 + z / (n.1.val : ℝ) := by
    have : -1 < z / (n.1.val : ℝ) := by rw [lt_div_iff₀ hn_pos]; linarith [n.2]
    linarith
  let t : ℝ := z / (m.1.val : ℝ)
  have hbern : 1 + (k : ℝ) * t ≤ (1 + t) ^ k :=
    one_add_mul_le_pow (by linarith : -2 ≤ t) k
  have hkt : 1 + (k : ℝ) * t = 1 + z / (n.1.val : ℝ) := by
    dsimp [t]
    have hcast : (m.1.val : ℝ) = (n.1.val : ℝ) * (k : ℝ) := by exact_mod_cast hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    rw [hcast]
    field_simp [hn_pos.ne', hk_ne]
  rw [hkt] at hbern
  have hpow := pow_le_pow_left₀ hn_base.le hbern (n.1.val : ℕ)
  rw [← pow_mul, mul_comm k (n.1.val : ℕ), ← hk] at hpow
  dsimp only
  rwa [opEuler_real_eq, opEuler_real_eq]

/-- Divisibility convergence along the admissible subposet `EulerIndex z`. -/
theorem tendsto_euler_subposet (z : ℝ) :
    Filter.Tendsto (fun n : EulerIndex z => opEuler n.1 z) Filter.atTop (nhds (Real.exp z)) := by
  have ht := tendsto_opEuler_exp_divisibility z
  rw [Real.exp_eq_exp_ℝ]
  refine ht.comp ?_
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨m, hm⟩ := exists_ge_ge (Subtype.val (Classical.arbitrary (EulerIndex z))) b
  have hm_idx : -(m.val : ℝ) < z := by
    have hle : (Classical.arbitrary (EulerIndex z)).1.val ≤ m.val :=
      Nat.le_of_dvd m.val.pos hm.1
    have hcast : ((Classical.arbitrary (EulerIndex z)).1.val : ℝ) ≤ (m.val : ℝ) := by
      exact_mod_cast hle
    linarith [(Classical.arbitrary (EulerIndex z)).2]
  exact ⟨⟨m, hm_idx⟩, fun n hn => le_trans hm.2 hn⟩

/-- `Real.exp z` is the least upper bound of `{E_n(z) | n : EulerIndex z}`. -/
theorem euler_isLUB (z : ℝ) :
    IsLUB (Set.range fun n : EulerIndex z => opEuler n.1 z) (Real.exp z) := by
  have ht := tendsto_euler_subposet z
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    dsimp only
    rw [opEuler_real_eq]
    exact Real.one_add_div_pow_le_exp (by linarith [n.2])
  · intro b hb
    exact le_of_tendsto ht (Filter.Eventually.of_forall fun n => hb ⟨n, rfl⟩)

/-- Universal property of `exp z` as a supremum over positive-base divisibility stages. -/
theorem exp_le_iff_all_euler_le (z b : ℝ) :
    Real.exp z ≤ b ↔ ∀ n : EulerIndex z, opEuler n.1 z ≤ b := by
  have hlub := euler_isLUB z
  exact ⟨fun hb n => le_trans (hlub.1 ⟨n, rfl⟩) hb, fun h => hlub.2 (by rintro _ ⟨n, rfl⟩; exact h n)⟩

/-- Diagram `EulerIndex z ⥤ ℝ` assigning `n ↦ (1 + z / n)^n`. -/
def eulerOrderFunctor (z : ℝ) : EulerIndex z ⥤ ℝ :=
  (euler_monotone z).functor

/-- Colimit cocone for `eulerOrderFunctor z` in `ℝ` with apex `Real.exp z`. -/
def eulerOrderColimit (z : ℝ) : ColimitCocone (eulerOrderFunctor z) :=
  Preorder.colimitCoconeOfIsLUB (eulerOrderFunctor z) (euler_isLUB z)

/-- Genuine `IsColimit` certificate identifying `colim_{n ∈ ℐ_z}^{ℝ} (1 + z / n)^n = Real.exp z`. -/
def eulerOrderColimit_isColimit (z : ℝ) : IsColimit (eulerOrderColimit z).cocone :=
  (eulerOrderColimit z).isColimit

/-! ## Section 4: Quantitative Error Bound, Variable-Input Euler, and Complex Boundary -/

/-- Quantitative error estimate `|F_n(x) - log x| ≤ |log x|² / n` whenever `|log x / n| ≤ 1`. -/
theorem abs_rootLog_sub_log_le (n : PNatDiv) {x : ℝ} (hx : 0 < x)
    (hstep : |Real.log x / (n.val : ℝ)| ≤ 1) :
    |rootLog n x - Real.log x| ≤ |Real.log x| ^ 2 / (n.val : ℝ) := by
  have hn_pos : (0 : ℝ) < (n.val : ℝ) := pnat_real_pos n
  have hinv_pos : (0 : ℝ) < (n.val : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hstep' : ‖(n.val : ℝ)⁻¹ * Real.log x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, inv_mul_eq_div, abs_div, abs_of_pos hn_pos]
    rwa [abs_div, abs_of_pos hn_pos] at hstep
  have hbound := Real.norm_inv_mul_rpow_sub_one_sub_log_le hinv_pos hx hstep'
  simpa [Real.norm_eq_abs, rootLog, mul_comm (n.val : ℝ), inv_inv, div_eq_inv_mul] using hbound

/-- Varying-input Banach-algebra Euler theorem along `(ℕ+, ∣)`:
if `z n → a` along `PNatDiv`, then `(1 + n⁻¹ • z n)^n → NormedSpace.exp a`. -/
theorem tendsto_variable_euler {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A]
    (z : PNatDiv → A) (a : A)
    (hz : Filter.Tendsto z Filter.atTop (nhds a)) :
    Filter.Tendsto (fun n : PNatDiv => opEuler n (z n)) Filter.atTop (nhds (NormedSpace.exp a)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdiff : Filter.Tendsto (fun n : PNatDiv => opEuler n (z n) - opEuler n a)
      Filter.atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ n : PNatDiv in Filter.atTop,
        ‖opEuler n (z n) - opEuler n a - 0‖ ≤ Real.exp (‖a‖ + 1) * ‖z n - a‖ := by
      have hz_ball : ∀ᶠ n : PNatDiv in Filter.atTop, ‖z n - a‖ < 1 := by
        refine (Metric.tendsto_nhds.mp hz 1 one_pos).mono fun n hn_dist => ?_
        rwa [← dist_eq_norm]
      refine hz_ball.mono fun n hn_ball => ?_
      rw [sub_zero]
      have hn_pos : (0 : ℝ) < (n.val : ℝ) := pnat_real_pos n
      let M : ℝ := ‖a‖ + 1
      let u : A := 1 + ((n.val : ℝ)⁻¹) • z n
      let v : A := 1 + ((n.val : ℝ)⁻¹) • a
      have hz_norm : ‖z n‖ ≤ M := by
        calc ‖z n‖ = ‖a + (z n - a)‖ := by rw [add_sub_cancel]
          _ ≤ ‖a‖ + ‖z n - a‖ := norm_add_le _ _
          _ ≤ ‖a‖ + 1 := add_le_add_right hn_ball.le ‖a‖
      have ha_norm : ‖a‖ ≤ M := le_add_of_nonneg_right zero_le_one
      have hu : ‖u‖ ≤ 1 + M / (n.val : ℝ) := by
        refine le_trans (norm_add_le _ _) (add_le_add norm_one.le ?_)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hz_norm hn_pos.le
      have hv : ‖v‖ ≤ 1 + M / (n.val : ℝ) := by
        refine le_trans (norm_add_le _ _) (add_le_add norm_one.le ?_)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right ha_norm hn_pos.le
      have hM_nonneg : 0 ≤ M := add_nonneg (norm_nonneg a) zero_le_one
      have hbase_ge1 : 1 ≤ 1 + M / (n.val : ℝ) :=
        le_add_of_nonneg_right (div_nonneg hM_nonneg hn_pos.le)
      have hpow_le_exp : (1 + M / (n.val : ℝ)) ^ ((n.val : ℕ) - 1) ≤ Real.exp M := by
        have h1 : (1 + M / (n.val : ℝ)) ^ ((n.val : ℕ) - 1) ≤
            (1 + M / (n.val : ℝ)) ^ (n.val : ℕ) :=
          pow_le_pow_right₀ hbase_ge1 (Nat.sub_le _ 1)
        exact le_trans h1 (Real.one_add_div_pow_le_exp (by linarith : -(n.val : ℝ) ≤ M))
      have huv : ‖u - v‖ = (n.val : ℝ)⁻¹ * ‖z n - a‖ := by
        have hsub : u - v = ((n.val : ℝ)⁻¹) • (z n - a) := by
          dsimp [u, v]
          rw [smul_sub]
          abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have htele := norm_pow_sub_pow_le hu hv (le_trans zero_le_one hbase_ge1) n.val
      calc ‖opEuler n (z n) - opEuler n a‖
          = ‖u ^ (n.val : ℕ) - v ^ (n.val : ℕ)‖ := rfl
        _ ≤ (n.val : ℝ) * (1 + M / (n.val : ℝ)) ^ ((n.val : ℕ) - 1) * ‖u - v‖ := htele
        _ = (1 + M / (n.val : ℝ)) ^ ((n.val : ℕ) - 1) * ‖z n - a‖ := by
            rw [huv]
            field_simp [hn_pos.ne']
        _ ≤ Real.exp M * ‖z n - a‖ :=
            mul_le_mul_of_nonneg_right hpow_le_exp (norm_nonneg _)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
    simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hz).const_mul (Real.exp (‖a‖ + 1))
  have ha_lim : Filter.Tendsto (fun n : PNatDiv => opEuler n a - NormedSpace.exp a)
      Filter.atTop (nhds 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_opEuler_exp_divisibility a)) |> fun _ =>
      by simpa [sub_self] using (tendsto_opEuler_exp_divisibility a).sub_const (NormedSpace.exp a)
  have hsum : Filter.Tendsto (fun n : PNatDiv => opEuler n (z n) - NormedSpace.exp a)
      Filter.atTop (nhds 0) := by
    have heq : (fun n : PNatDiv => opEuler n (z n) - NormedSpace.exp a) =
        fun n => (opEuler n (z n) - opEuler n a) + (opEuler n a - NormedSpace.exp a) := by
      funext n; abel
    rw [heq]
    simpa using hdiff.add ha_lim
  exact hsum.norm |> fun h => by simpa [norm_zero] using h

/-- Passage to the limit in `E_n(F_n(x)) = x` via `tendsto_variable_euler`. -/
theorem exp_log_via_finite_inverses {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x) = x := by
  have h1 : Filter.Tendsto (fun n : PNatDiv => opEuler n (rootLog n x))
      Filter.atTop (nhds (NormedSpace.exp (Real.log x))) :=
    tendsto_variable_euler (fun n => rootLog n x) (Real.log x) (tendsto_rootLog_divisibility hx)
  have hconst : (fun n : PNatDiv => opEuler n (rootLog n x)) = fun _ => x :=
    funext fun n => opEuler_rootLog hx
  rw [hconst] at h1
  rw [Real.exp_eq_exp_ℝ]
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- Complex boundary: `Complex.exp` is not injective (`exp (2πi) = exp 0`). -/
theorem complex_exp_not_injective : ¬ Function.Injective Complex.exp := by
  intro hinj
  have heq : Complex.exp (2 * Real.pi * Complex.I) = Complex.exp 0 := by
    rw [Complex.exp_two_pi_mul_I, Complex.exp_zero]
  have h0 : 2 * Real.pi * Complex.I = 0 := hinj heq
  have hpi := congrArg Complex.im h0
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im] at hpi
  linarith [Real.pi_pos]

/-- No global left inverse exists for `Complex.exp`. -/
theorem no_global_complex_log : ¬ ∃ g : ℂ → ℂ, ∀ z : ℂ, g (Complex.exp z) = z := by
  rintro ⟨g, hg⟩
  apply complex_exp_not_injective
  intro z₁ z₂ h
  calc z₁ = g (Complex.exp z₁) := (hg z₁).symm
    _ = g (Complex.exp z₂) := by rw [h]
    _ = z₂ := hg z₂

/-! ## Section 5: Ordered `C⋆`-Algebra `CFC.log` Root Limit & Bounded Modular Hamiltonian -/

section OrderedCStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Principal continuous-functional-calculus `n`-th root `a^{1/n}` in an ordered `C⋆`-algebra. -/
def opNthRoot (n : PNatDiv) (a : A) : A :=
  a ^ ((n.val : ℝ)⁻¹)

/-- Exact finite-stage identity `(1 + n⁻¹ • F_n(a^{1/n}))^n = a` for `IsStrictlyPositive a`. -/
theorem opEuler_opRootDiff_cfc (n : PNatDiv) {a : A} (ha : IsStrictlyPositive a) :
    opEuler n (opRootDiff n (opNthRoot n a)) = a := by
  rw [opEuler_opRootDiff, opNthRoot]
  have h0 : 0 ≤ a ^ ((n.val : ℝ)⁻¹) := CFC.rpow_nonneg
  rw [← CFC.rpow_natCast _ (n.val : ℕ) h0,
    CFC.rpow_inv_rpow a (n.val : ℝ) (pnat_real_ne_zero n) ha]

/-- Norm convergence `n • (a^{1/n} - 1) → CFC.log a` along `(ℕ+, ∣)` for strictly positive
elements `a` of an ordered `C⋆`-algebra. -/
theorem tendsto_opRootDiff_cfc_log {a : A} (ha : IsStrictlyPositive a) :
    Filter.Tendsto (fun n : PNatDiv => opRootDiff n (opNthRoot n a))
      Filter.atTop (nhds (CFC.log a)) := by
  have hbase : Filter.Tendsto (fun p : ℝ => cfc (fun x : ℝ => p⁻¹ * (x ^ p - 1)) a)
      (𝓝[>] 0) (nhds (CFC.log a)) :=
    CFC.tendsto_cfc_rpow_sub_one_log ha
  have hinv : Filter.Tendsto (fun n : PNatDiv => ((n.val : ℝ)⁻¹))
      Filter.atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨pnatDiv_inv_tendsto, Filter.Eventually.of_forall fun n => ?_⟩
    exact inv_pos.mpr (pnat_real_pos n)
  refine (hbase.comp hinv).congr fun n => ?_
  have hn_ne : (n.val : ℝ) ≠ 0 := pnat_real_ne_zero n
  have hinv_inv : ((n.val : ℝ)⁻¹)⁻¹ = (n.val : ℝ) := inv_inv (n.val : ℝ)
  have hrpow : opNthRoot n a = cfc (fun x : ℝ => x ^ ((n.val : ℝ)⁻¹)) a :=
    CFC.rpow_eq_cfc_real ha.nonneg
  have hfun : (fun x : ℝ => ((n.val : ℝ)⁻¹)⁻¹ * (x ^ ((n.val : ℝ)⁻¹) - 1)) =
      fun x : ℝ => (n.val : ℝ) * (x ^ ((n.val : ℝ)⁻¹) - 1) := by
    funext x; rw [hinv_inv]
  dsimp [Function.comp_def, opRootDiff]
  rw [hfun, cfc_const_mul (n.val : ℝ) (fun x : ℝ => x ^ ((n.val : ℝ)⁻¹) - 1) a,
    cfc_sub (fun x : ℝ => x ^ ((n.val : ℝ)⁻¹)) (fun _ => 1) a ?_ continuousOn_const,
    cfc_const_one ℝ a, ← hrpow]
  exact ContinuousOn.rpow_const continuousOn_id (fun _ hx => Or.inl (ha.spectrum_pos hx).ne')

/-- Bounded modular Hamiltonian limit `-n • (a^{1/n} - 1) → -CFC.log a` for strictly positive `a`
(`K = -CFC.log a`). -/
theorem tendsto_bounded_modularHamiltonian {a : A} (ha : IsStrictlyPositive a) :
    Filter.Tendsto (fun n : PNatDiv => -opRootDiff n (opNthRoot n a))
      Filter.atTop (nhds (-CFC.log a)) :=
  (tendsto_opRootDiff_cfc_log ha).neg

end OrderedCStarAlgebra

end InfoGeometry.Analysis.DivisibilityExpLogCFCColimitBridge
