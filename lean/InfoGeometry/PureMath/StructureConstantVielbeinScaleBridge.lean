/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Structure-Constant Vielbeins, Euler–Weyl Scaling, and Trace-Balance Identities

Pure-mathematical formalization in `InfoGeometry.PureMath`:
1. Matrix-pencil vielbein contraction and constant Euler–Weyl trace law
   `∑ a, β a * tr (A_inv * F a) = n` for `A = ∑ a, β a • F a`.
2. Positive-root cone metric factorization `g_{ab}(β) = ∑ k, α_{ka} α_{kb} / α_k(β)^2`,
   symmetry, positive semidefiniteness, and Euler contractions.
3. Breaking of the constant scaling law by the log-exp potential
   `φ(β, h) = log (1 + exp (-(β * h)))`.
4. Core–radical orthogonality split for structure-constant vielbeins under an
   idempotent projector `P` with `P * M_D = M_D = M_D * P`.
5. Algebraic signature-(1,3) trace-vs-active balance identities: vanishing of the
   mean spatial coordinate forces both the trace sum and active sum to equal `∑ ρ`,
   while the traceless-plus-scalar decomposition splits `ρ` and `p` with opposite signs.
-/

namespace InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge

open scoped Matrix BigOperators

/-! ### 1. Non-commutativity witness -/

theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ### 2. Matrix-pencil vielbein contraction and Euler–Weyl trace law -/

theorem pencil_vielbein_contraction {d n : ℕ}
    (F : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (β : Fin d → ℝ)
    (A A_inv : Matrix (Fin n) (Fin n) ℝ)
    (hA : A = ∑ a : Fin d, β a • F a)
    (hInv : A_inv * A = 1) :
    ∑ a : Fin d, β a • (A_inv * F a) = 1 := by
  calc ∑ a : Fin d, β a • (A_inv * F a)
      = ∑ a : Fin d, A_inv * (β a • F a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.mul_smul]
    _ = A_inv * ∑ a : Fin d, β a • F a := by
          rw [Matrix.mul_sum]
    _ = A_inv * A := by rw [← hA]
    _ = 1 := hInv

theorem pencil_vielbein_euler_trace {d n : ℕ}
    (F : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (β : Fin d → ℝ)
    (A A_inv : Matrix (Fin n) (Fin n) ℝ)
    (hA : A = ∑ a : Fin d, β a • F a)
    (hInv : A_inv * A = 1) :
    ∑ a : Fin d, β a * (A_inv * F a).trace = (n : ℝ) := by
  have hcon := pencil_vielbein_contraction F β A A_inv hA hInv
  have htr : (∑ a : Fin d, β a • (A_inv * F a)).trace = (1 : Matrix (Fin n) (Fin n) ℝ).trace :=
    congrArg Matrix.trace hcon
  rw [Matrix.trace_sum] at htr
  simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at htr
  exact htr

/-- Symmetric Koszul–Fisher / Dikin matrix-vielbein metric `g_{ab} = Tr(E_a E_b)`. -/
def vielbeinMetric {d n : ℕ} (E : Fin d → Matrix (Fin n) (Fin n) ℝ) (a b : Fin d) : ℝ :=
  Matrix.trace (E a * E b)

theorem vielbein_metric_symm {d n : ℕ}
    (E : Fin d → Matrix (Fin n) (Fin n) ℝ) (a b : Fin d) :
    vielbeinMetric E a b = vielbeinMetric E b a :=
  Matrix.trace_mul_comm (E a) (E b)

theorem vielbein_metric_euler_contract {d n : ℕ}
    (E : Fin d → Matrix (Fin n) (Fin n) ℝ) (β : Fin d → ℝ)
    (h_euler : ∑ a : Fin d, β a • E a = 1) (b : Fin d) :
    ∑ a : Fin d, β a * vielbeinMetric E a b = (E b).trace := by
  calc ∑ a : Fin d, β a * vielbeinMetric E a b
      = ∑ a : Fin d, ((β a • E a) * E b).trace := by
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold vielbeinMetric
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = (∑ a : Fin d, (β a • E a) * E b).trace := by rw [Matrix.trace_sum]
    _ = ((∑ a : Fin d, β a • E a) * E b).trace := by rw [Matrix.sum_mul]
    _ = (1 * E b).trace := by rw [h_euler]
    _ = (E b).trace := by rw [one_mul]

theorem vielbein_metric_quad_contract {d n : ℕ}
    (E : Fin d → Matrix (Fin n) (Fin n) ℝ) (β : Fin d → ℝ)
    (h_euler : ∑ a : Fin d, β a • E a = 1) :
    ∑ a : Fin d, ∑ b : Fin d, β a * β b * vielbeinMetric E a b = (n : ℝ) := by
  calc ∑ a : Fin d, ∑ b : Fin d, β a * β b * vielbeinMetric E a b
      = ∑ b : Fin d, ∑ a : Fin d, β b * (β a * vielbeinMetric E a b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [mul_assoc, mul_left_comm (β a) (β b)]
    _ = ∑ b : Fin d, β b * ∑ a : Fin d, β a * vielbeinMetric E a b := by
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ b : Fin d, β b * (E b).trace := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [vielbein_metric_euler_contract E β h_euler b]
    _ = ∑ b : Fin d, (β b • E b).trace := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.trace_smul, smul_eq_mul]
    _ = (∑ b : Fin d, β b • E b).trace := by rw [Matrix.trace_sum]
    _ = (1 : Matrix (Fin n) (Fin n) ℝ).trace := by rw [h_euler]
    _ = (n : ℝ) := by simp [Matrix.trace_one]

/-! ### 3. Positive-root cone metric factorization and Euler contractions -/

def rootVal {n d : ℕ} (α : Fin n → Fin d → ℝ) (β : Fin d → ℝ) (k : Fin n) : ℝ :=
  ∑ a : Fin d, α k a * β a

noncomputable def koszulConeMetric {n d : ℕ} (α : Fin n → Fin d → ℝ) (β : Fin d → ℝ) (a b : Fin d) : ℝ :=
  ∑ k : Fin n, (α k a * α k b) / (rootVal α β k) ^ 2

theorem koszul_cone_metric_symm {n d : ℕ}
    (α : Fin n → Fin d → ℝ) (β : Fin d → ℝ) (a b : Fin d) :
    koszulConeMetric α β a b = koszulConeMetric α β b a := by
  unfold koszulConeMetric
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem koszul_cone_metric_psd {n d : ℕ}
    (α : Fin n → Fin d → ℝ) (β : Fin d → ℝ) (v : Fin d → ℝ) :
    0 ≤ ∑ a : Fin d, ∑ b : Fin d, v a * koszulConeMetric α β a b * v b := by
  have hrew :
      ∑ a : Fin d, ∑ b : Fin d, v a * koszulConeMetric α β a b * v b =
        ∑ k : Fin n, (∑ a : Fin d, α k a * v a) ^ 2 / (rootVal α β k) ^ 2 := by
    calc ∑ a : Fin d, ∑ b : Fin d, v a * koszulConeMetric α β a b * v b
        = ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin n,
            (v a * α k a) * (v b * α k b) / (rootVal α β k) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            unfold koszulConeMetric
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ a : Fin d, ∑ k : Fin n, ∑ b : Fin d,
            (v a * α k a) * (v b * α k b) / (rootVal α β k) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d,
            (v a * α k a) * (v b * α k b) / (rootVal α β k) ^ 2 := Finset.sum_comm
      _ = ∑ k : Fin n, (∑ a : Fin d, α k a * v a) ^ 2 / (rootVal α β k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hsq :
                (∑ a : Fin d, α k a * v a) ^ 2 =
                  ∑ a : Fin d, ∑ b : Fin d, (v a * α k a) * (v b * α k b) := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [hsq]
            simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hrew]
  refine Finset.sum_nonneg fun k _ => ?_
  positivity

theorem koszul_cone_metric_euler_contract {n d : ℕ}
    (α : Fin n → Fin d → ℝ) (β : Fin d → ℝ)
    (h_ne : ∀ k : Fin n, rootVal α β k ≠ 0) (b : Fin d) :
    ∑ a : Fin d, β a * koszulConeMetric α β a b =
      ∑ k : Fin n, α k b / rootVal α β k := by
  calc ∑ a : Fin d, β a * koszulConeMetric α β a b
      = ∑ a : Fin d, ∑ k : Fin n, (α k a * β a) * (α k b / (rootVal α β k) ^ 2) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold koszulConeMetric
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, ∑ a : Fin d, (α k a * β a) * (α k b / (rootVal α β k) ^ 2) :=
          Finset.sum_comm
    _ = ∑ k : Fin n, (∑ a : Fin d, α k a * β a) * (α k b / (rootVal α β k) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ k : Fin n, rootVal α β k * (α k b / (rootVal α β k) ^ 2) := rfl
    _ = ∑ k : Fin n, α k b / rootVal α β k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := h_ne k
          field_simp [hk]

theorem koszul_cone_metric_quad_contract {n d : ℕ}
    (α : Fin n → Fin d → ℝ) (β : Fin d → ℝ)
    (h_ne : ∀ k : Fin n, rootVal α β k ≠ 0) :
    ∑ a : Fin d, ∑ b : Fin d, β a * koszulConeMetric α β a b * β b = (n : ℝ) := by
  calc ∑ a : Fin d, ∑ b : Fin d, β a * koszulConeMetric α β a b * β b
      = ∑ b : Fin d, ∑ a : Fin d, β a * koszulConeMetric α β a b * β b := Finset.sum_comm
    _ = ∑ b : Fin d, (∑ a : Fin d, β a * koszulConeMetric α β a b) * β b := by
          refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ b : Fin d, (∑ k : Fin n, α k b / rootVal α β k) * β b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [koszul_cone_metric_euler_contract α β h_ne b]
    _ = ∑ b : Fin d, ∑ k : Fin n, (α k b * β b) / rootVal α β k := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin n, ∑ b : Fin d, (α k b * β b) / rootVal α β k := Finset.sum_comm
    _ = ∑ k : Fin n, (∑ b : Fin d, α k b * β b) / rootVal α β k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = ∑ k : Fin n, rootVal α β k / rootVal α β k := rfl
    _ = ∑ _k : Fin n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => div_self (h_ne k)
    _ = (n : ℝ) := by simp

/-! ### 4. Scale-invariance breaking by the log-exp potential -/

theorem log_exp_weyl_hasDerivAt (β h : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1 + Real.exp (-(t * h))))
      (-(h * Real.exp (-(β * h)) / (1 + Real.exp (-(β * h))))) β := by
  have hlin : HasDerivAt (fun t : ℝ => -(t * h)) (-h) β := by
    have hmul : HasDerivAt (fun t : ℝ => t * (-h)) (1 * (-h)) β :=
      (hasDerivAt_id β).mul_const (-h)
    have hmul' : HasDerivAt (fun t : ℝ => t * (-h)) (-h) β := by
      simpa only [one_mul] using hmul
    exact hmul'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by ring)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t * h))) (Real.exp (-(β * h)) * (-h)) β :=
    hlin.exp
  have hadd : HasDerivAt (fun t : ℝ => 1 + Real.exp (-(t * h)))
      (Real.exp (-(β * h)) * (-h)) β :=
    hexp.const_add 1
  have hpos : 1 + Real.exp (-(β * h)) ≠ 0 := by
    have he := Real.exp_pos (-(β * h))
    linarith [he]
  have hlog := hadd.log hpos
  convert hlog using 1
  ring

theorem log_exp_weyl_readout_bounds (β h : ℝ) (hβ : 0 < β) (hh : 0 < h) :
    let w : ℝ := β * (h * Real.exp (-(β * h)) / (1 + Real.exp (-(β * h))))
    0 < w ∧ w < β * h := by
  intro w
  have he : 0 < Real.exp (-(β * h)) := Real.exp_pos (-(β * h))
  have hden : 0 < 1 + Real.exp (-(β * h)) := by linarith [he]
  have hfrac_pos : 0 < Real.exp (-(β * h)) / (1 + Real.exp (-(β * h))) := div_pos he hden
  have hfrac_lt : Real.exp (-(β * h)) / (1 + Real.exp (-(β * h))) < 1 := by
    rw [div_lt_one hden]
    linarith [he]
  have hbh : 0 < β * h := mul_pos hβ hh
  have hw_eq : w = (β * h) * (Real.exp (-(β * h)) / (1 + Real.exp (-(β * h)))) := by
    dsimp only [w]; ring
  rw [hw_eq]
  refine ⟨mul_pos hbh hfrac_pos, ?_⟩
  have hlt := mul_lt_mul_of_pos_left hfrac_lt hbh
  linarith [hlt]

/-! ### 5. Drazin core–radical split of structure-constant vielbeins -/

theorem core_radical_vielbein_orthogonality {n : ℕ}
    (P M_D F G : Matrix (Fin n) (Fin n) ℝ)
    (hP : P * P = P)
    (hPM : P * M_D = M_D)
    (hMP : M_D * P = M_D)
    (hFP : F * P = P * F) :
    let Q : Matrix (Fin n) (Fin n) ℝ := 1 - P
    Q * Q = Q ∧
    Q * P = 0 ∧
    P * Q = 0 ∧
    Q * (M_D * F) = 0 ∧
    P * (M_D * F) = M_D * F ∧
    (M_D * F) * (Q * G) = 0 ∧
    (Q * F) * (M_D * G) = 0 := by
  intro Q
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P - P + P := by rw [hP]
      _ = 1 - P := by noncomm_ring
  have hQP : Q * P = 0 := by
    dsimp only [Q]
    calc (1 - P) * P = P - P * P := by noncomm_ring
      _ = P - P := by rw [hP]
      _ = 0 := sub_self P
  have hPQ : P * Q = 0 := by
    dsimp only [Q]
    calc P * (1 - P) = P - P * P := by noncomm_ring
      _ = P - P := by rw [hP]
      _ = 0 := sub_self P
  have hFQ : F * Q = Q * F := by
    dsimp only [Q]
    calc F * (1 - P) = F - F * P := by noncomm_ring
      _ = F - P * F := by rw [hFP]
      _ = (1 - P) * F := by noncomm_ring
  have hQMF : Q * (M_D * F) = 0 := by
    calc Q * (M_D * F) = Q * ((P * M_D) * F) := by rw [hPM]
      _ = (Q * P) * (M_D * F) := by noncomm_ring
      _ = 0 * (M_D * F) := by rw [hQP]
      _ = 0 := Matrix.zero_mul _
  have hPMF : P * (M_D * F) = M_D * F := by
    calc P * (M_D * F) = (P * M_D) * F := by noncomm_ring
      _ = M_D * F := by rw [hPM]
  have hMFQG : (M_D * F) * (Q * G) = 0 := by
    calc (M_D * F) * (Q * G) = M_D * (F * Q) * G := by noncomm_ring
      _ = M_D * (Q * F) * G := by rw [hFQ]
      _ = (M_D * P) * (Q * F) * G := by rw [hMP]
      _ = M_D * (P * Q) * (F * G) := by noncomm_ring
      _ = M_D * 0 * (F * G) := by rw [hPQ]
      _ = 0 := by simp
  have hQFMG : (Q * F) * (M_D * G) = 0 := by
    calc (Q * F) * (M_D * G) = Q * F * ((P * M_D) * G) := by rw [hPM]
      _ = Q * (F * P) * M_D * G := by noncomm_ring
      _ = Q * (P * F) * M_D * G := by rw [hFP]
      _ = (Q * P) * (F * M_D * G) := by noncomm_ring
      _ = 0 * (F * M_D * G) := by rw [hQP]
      _ = 0 := Matrix.zero_mul _
  exact ⟨hQQ, hQP, hPQ, hQMF, hPMF, hMFQG, hQFMG⟩

/-! ### 6. Algebraic signature-(1,3) trace-vs-active balance identities -/

def sig13Trace (ρ p : ℝ) : ℝ := ρ - 3 * p
def sig13Active (ρ p : ℝ) : ℝ := ρ + 3 * p

theorem sig13_active_eq_two_sub_trace (ρ p : ℝ) :
    sig13Active ρ p = 2 * ρ - sig13Trace ρ p := by
  unfold sig13Active sig13Trace
  ring

theorem scale_invariant_positive_obstruction (ρ p : ℝ)
    (htr : sig13Trace ρ p = 0) (hρ : 0 < ρ) :
    0 < p ∧ sig13Active ρ p = 2 * ρ := by
  unfold sig13Trace at htr
  unfold sig13Active
  exact ⟨by linarith [htr, hρ], by linarith [htr]⟩

theorem equilibrium_trace_and_active_sum {m : ℕ}
    (ρ p : Fin m → ℝ) (h_eq : ∑ i : Fin m, p i = 0) :
    (∑ i : Fin m, sig13Trace (ρ i) (p i) = ∑ i : Fin m, ρ i) ∧
    (∑ i : Fin m, sig13Active (ρ i) (p i) = ∑ i : Fin m, ρ i) := by
  constructor
  · unfold sig13Trace
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h_eq, mul_zero, sub_zero]
  · unfold sig13Active
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_eq, mul_zero, add_zero]

theorem traceless_scalar_split (ρ p : ℝ) :
    let tbar_0 : ℝ := (3 / 4 : ℝ) * (ρ + p)
    let tbar_i : ℝ := (1 / 4 : ℝ) * (ρ + p)
    let scalar_part : ℝ := (1 / 4 : ℝ) * sig13Trace ρ p
    ρ = tbar_0 + scalar_part ∧
    p = tbar_i - scalar_part ∧
    sig13Trace tbar_0 tbar_i = 0 := by
  unfold sig13Trace
  exact ⟨by ring, by ring, by ring⟩

end InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
