/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge
import InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
import InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Synthesis.TripotentDrazinMetriplectic

section TripotentTangency

section

variable {A : Type*} [Ring A]

/-- Tangent-space equation of the tripotent Super-Grassmannian `T³ = T`. -/
def IsTripotentTangent (T dT : A) : Prop :=
  dT * (T * T) + T * dT * T + (T * T) * dT = dT

/-- Every inner derivation `[X, T]` is strictly tangent to the tripotent manifold `T³ = T`. -/
theorem tripotent_tangent_of_comm {T : A} (hT : T * T * T = T) (X : A) :
    IsTripotentTangent T (X * T - T * X) := by
  unfold IsTripotentTangent
  calc (X * T - T * X) * (T * T) + T * (X * T - T * X) * T + (T * T) * (X * T - T * X)
      = X * (T * T * T) - (T * T * T) * X := by noncomm_ring
    _ = X * T - T * X := by rw [hT]

/-- Combined conservative + Brockett metriplectic flow `[K, T] - γ • [T, [T, H]]`
    is strictly tangent to `T³ = T`. -/
theorem metriplectic_tripotent_tangent [Algebra ℝ A] {T : A} (hT : T * T * T = T) (K H : A) (γ : ℝ) :
    IsTripotentTangent T
      ((K * T - T * K) - γ • (T * (T * H - H * T) - (T * H - H * T) * T)) := by
  have hrewrite :
      (K * T - T * K) - γ • (T * (T * H - H * T) - (T * H - H * T) * T) =
      (K + γ • (T * H - H * T)) * T - T * (K + γ • (T * H - H * T)) := by
    simp only [smul_sub, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    abel
  rw [hrewrite]
  exact tripotent_tangent_of_comm hT (K + γ • (T * H - H * T))

/-- If an idempotent `P` (`P² = P`, e.g. Drazin `P_core = M Mᴰ`) commutes with a tripotent `T`,
    then `T_core = P T P` is again a tripotent with zero radial leakage (`Q T_core = T_core Q = 0`). -/
theorem core_preserves_tripotent {P T : A} (hP : P * P = P) (hPT : P * T = T * P)
    (hT : T * T * T = T) :
    let Tc := P * T * P
    let Q := 1 - P
    Tc * Tc * Tc = Tc ∧ Q * Tc = 0 ∧ Tc * Q = 0 := by
  intro Tc Q
  have hPTc : P * T * P = P * T := by
    calc P * T * P = P * (P * T) := by rw [mul_assoc, ← hPT]
      _ = (P * P) * T := by noncomm_ring
      _ = P * T := by rw [hP]
  have hTc3 : Tc * Tc * Tc = Tc := by
    dsimp [Tc]
    rw [hPTc]
    calc (P * T) * (P * T) * (P * T)
        = P * (T * P) * T * (P * T) := by noncomm_ring
      _ = P * (P * T) * T * (P * T) := by rw [← hPT]
      _ = (P * P) * T * (T * P) * T := by noncomm_ring
      _ = P * T * (P * T) * T := by rw [hP, ← hPT]
      _ = P * (T * P) * T * T := by noncomm_ring
      _ = (P * P) * (T * T * T) := by rw [← hPT]; noncomm_ring
      _ = P * T := by rw [hP, hT]
  have hQT : Q * Tc = 0 := by
    dsimp [Q, Tc]
    calc (1 - P) * (P * T * P) = (P - P * P) * T * P := by
            simp only [sub_mul, one_mul, mul_assoc]
      _ = 0 := by rw [hP, sub_self, zero_mul, zero_mul]
  have hTQ : Tc * Q = 0 := by
    dsimp [Q, Tc]
    calc (P * T * P) * (1 - P) = P * T * (P - P * P) := by noncomm_ring
      _ = 0 := by rw [hP, sub_self, mul_zero]
  exact ⟨hTc3, hQT, hTQ⟩

/-- Cyclic-trace energy dissipation law for the core metriplectic flow:
    when `[Kc, Hc] = 0`, `τ(Hc * ([Kc, Tc] - γ [Tc, [Tc, Hc]])) = γ • τ([Tc, Hc]²)`. -/
theorem core_metriplectic_dissipation_trace [Algebra ℝ A] {R : Type*} [AddCommGroup R] [Module ℝ R]
    (τ : A →ₗ[ℝ] R) (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    (Kc Hc Tc : A) (hKH : Kc * Hc = Hc * Kc) (γ : ℝ) :
    τ (Hc * ((Kc * Tc - Tc * Kc) -
        γ • (Tc * (Tc * Hc - Hc * Tc) - (Tc * Hc - Hc * Tc) * Tc))) =
      γ • τ ((Tc * Hc - Hc * Tc) * (Tc * Hc - Hc * Tc)) := by
  have hcons : τ (Hc * (Kc * Tc - Tc * Kc)) = 0 := by
    rw [mul_sub, map_sub]
    have h1 : τ (Hc * (Kc * Tc)) = τ (Hc * (Tc * Kc)) := by
      calc τ (Hc * (Kc * Tc)) = τ ((Hc * Kc) * Tc) := by rw [mul_assoc]
        _ = τ ((Kc * Hc) * Tc) := by rw [hKH]
        _ = τ (Kc * (Hc * Tc)) := by rw [mul_assoc]
        _ = τ ((Hc * Tc) * Kc) := hcyc _ _
        _ = τ (Hc * (Tc * Kc)) := by rw [mul_assoc]
    rw [h1, sub_self]
  have hdiss :
      τ (Hc * (Tc * (Tc * Hc - Hc * Tc) - (Tc * Hc - Hc * Tc) * Tc)) =
        -τ ((Tc * Hc - Hc * Tc) * (Tc * Hc - Hc * Tc)) := by
    let C := Tc * Hc - Hc * Tc
    change τ (Hc * (Tc * C - C * Tc)) = -τ (C * C)
    rw [mul_sub, map_sub]
    have hswap : τ (Hc * (C * Tc)) = τ (Tc * Hc * C) := by
      calc τ (Hc * (C * Tc)) = τ ((Hc * C) * Tc) := by rw [mul_assoc]
        _ = τ (Tc * (Hc * C)) := hcyc _ _
        _ = τ (Tc * Hc * C) := by rw [mul_assoc]
    rw [hswap, ← mul_assoc, ← map_sub, ← sub_mul]
    have hneg : (Hc * Tc - Tc * Hc) * C = -(C * C) := by dsimp [C]; noncomm_ring
    rw [hneg, map_neg]
  rw [mul_sub, Algebra.mul_smul_comm, map_sub, map_smul, hcons, hdiss, smul_neg, zero_sub, neg_neg]

end

end TripotentTangency

section CayleyBoundaryObstruction

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Boundary Invariant 2: For any Cayley rotor `S = (1 - B) V` with `(1 + B) V = 1` and
    `V (1 + B) = 1`, `S + 1` is a two-sided unit with inverse `(1/2) • (1 + B)`.
    Consequently, `-1` can never be an eigenvalue of a single Cayley chart. -/
theorem cayley_add_one_is_unit (B V : A)
    (hR : (1 + B) * V = 1) (hL : V * (1 + B) = 1) :
    let S := (1 - B) * V
    (S + 1) * ((1 / 2 : ℝ) • (1 + B)) = 1 ∧ ((1 / 2 : ℝ) • (1 + B)) * (S + 1) = 1 := by
  intro S
  have hS1 : S + 1 = (2 : ℝ) • V := by
    dsimp [S]
    calc (1 - B) * V + 1 = (1 - B) * V + (1 + B) * V := by rw [hR]
      _ = V + V := by noncomm_ring
      _ = (2 : ℝ) • V := by rw [show (2 : ℝ) = 1 + 1 by ring, add_smul, one_smul]
  rw [hS1]
  constructor
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by ring, one_smul, hL]
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (1 / 2 : ℝ) * (2 : ℝ) = 1 by ring, one_smul, hR]

/-- No nonzero vector/element can satisfy `S * v = -v` for a single-chart Cayley rotor `S`. -/
theorem cayley_no_neg_one_eigenvector (B V v : A)
    (hR : (1 + B) * V = 1) (hL : V * (1 + B) = 1)
    (heig : ((1 - B) * V) * v = -v) : v = 0 := by
  have hinv := (cayley_add_one_is_unit B V hR hL).2
  have h0 : (((1 - B) * V) + 1) * v = 0 := by
    rw [add_mul, one_mul, heig, neg_add_cancel]
  calc v = 1 * v := (one_mul v).symm
    _ = (((1 / 2 : ℝ) • (1 + B)) * (((1 - B) * V) + 1)) * v := by rw [hinv]
    _ = ((1 / 2 : ℝ) • (1 + B)) * ((((1 - B) * V) + 1) * v) := by rw [mul_assoc]
    _ = 0 := by rw [h0, mul_zero]

end CayleyBoundaryObstruction

#print axioms tripotent_tangent_of_comm
#print axioms metriplectic_tripotent_tangent
#print axioms core_preserves_tripotent
#print axioms core_metriplectic_dissipation_trace
#print axioms cayley_add_one_is_unit
#print axioms cayley_no_neg_one_eigenvector

section CoreTangentFlowInvariance

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge

/-- Drazin core compression `P * Xdot * P` is strictly invariant under `P` and
    annihilated on both sides by the radical projector `Q = 1 - P`. -/
theorem drazin_core_tangent_invariant {A : Type*} [Ring A] {M MD : A} {k : ℕ}
    (hD : IsDrazinInverse M MD k) (Xdot : A) :
    let P := IsDrazinInverse.projection M MD
    let Q := IsDrazinInverse.complementaryProjection M MD
    let Xdot_core := P * Xdot * P
    P * Xdot_core * P = Xdot_core ∧ Q * Xdot_core = 0 ∧ Xdot_core * Q = 0 := by
  intro P Q Xdot_core
  exact ⟨coreD_idem hD Xdot, coreD_zero_leakage hD Xdot⟩

/-- Any metriplectic flow built from core-projected operators `Tc = P T P`,
    `Kc = P K P`, `Hc = P H P` is tangent to `Tc³ = Tc` and remains strictly
    inside the Drazin core subspace (`P dTc P = dTc`, `Q dTc = dTc Q = 0`). -/
theorem core_metriplectic_tangent_stays_in_core {A : Type*} [Ring A] [Algebra ℝ A]
    {P T K H : A} (hP : P * P = P) (hPT : P * T = T * P) (hT : T * T * T = T)
    (γ : ℝ) :
    let Tc := P * T * P
    let Kc := P * K * P
    let Hc := P * H * P
    let Q := 1 - P
    let dTc := (Kc * Tc - Tc * Kc) - γ • (Tc * (Tc * Hc - Hc * Tc) - (Tc * Hc - Hc * Tc) * Tc)
    IsTripotentTangent Tc dTc ∧ P * dTc * P = dTc ∧ Q * dTc = 0 ∧ dTc * Q = 0 := by
  intro Tc Kc Hc Q dTc
  have hTc3 : Tc * Tc * Tc = Tc := (core_preserves_tripotent hP hPT hT).1
  have htan : IsTripotentTangent Tc dTc := metriplectic_tripotent_tangent hTc3 Kc Hc γ
  have hmem : ∀ X : A, P * (P * X * P) * P = P * X * P := fun X => by
    calc P * (P * X * P) * P = (P * P) * X * (P * P) := by noncomm_ring
      _ = P * X * P := by rw [hP]
  let t : CoreAlgebra P hP := ⟨Tc, hmem T⟩
  let k : CoreAlgebra P hP := ⟨Kc, hmem K⟩
  let hh : CoreAlgebra P hP := ⟨Hc, hmem H⟩
  let dt : CoreAlgebra P hP :=
    (k * t - t * k) - γ • (t * (t * hh - hh * t) - (t * hh - hh * t) * t)
  have hPdP : P * dTc * P = dTc := dt.mem
  have hQd : Q * dTc = 0 := by
    calc Q * dTc = (1 - P) * (P * dTc * P) := by rw [hPdP]
      _ = (P - P * P) * dTc * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self, zero_mul, zero_mul]
  have hdQ : dTc * Q = 0 := by
    calc dTc * Q = (P * dTc * P) * (1 - P) := by rw [hPdP]
      _ = P * dTc * (P - P * P) := by noncomm_ring
      _ = 0 := by rw [hP, sub_self, mul_zero]
  exact ⟨htan, hPdP, hQd, hdQ⟩

end CoreTangentFlowInvariance

section Index2GoldstoneWitness

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge
open scoped Matrix

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨jordan2, jordan2MP, jordan2_mul_jordan2MP_ne_comm⟩

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h00

/-- Shear-conjugated `3 × 3` stability matrix `S(a) * diag(c, jordan2) * S(a)⁻¹`
    combining a non-zero core mode `c` with an oblique index-2 Goldstone Jordan block. -/
def goldstoneStab3 (c a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c, -c * a, a; 0, 0, 1; 0, 0, 0]

/-- Exact Drazin inverse `S(a) * diag(c⁻¹, 0, 0) * S(a)⁻¹` of `goldstoneStab3 c a`. -/
noncomputable def goldstoneStab3Drazin (c a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c⁻¹, -c⁻¹ * a, 0; 0, 0, 0; 0, 0, 0]

/-- Witness that `ker(goldstoneStab3 c a) ∩ im(goldstoneStab3 c a) ≠ {0}` via
    `v = ![a, 1, 0] ≠ 0` and `w = ![0, 0, 1]`. -/
theorem goldstoneStab3_ker_inter_im_nonempty (c a : ℝ) :
    let M := goldstoneStab3 c a
    let v : Fin 3 → ℝ := ![a, 1, 0]
    let w : Fin 3 → ℝ := ![0, 0, 1]
    v ≠ 0 ∧ M *ᵥ w = v ∧ M *ᵥ v = 0 := by
  intro M v w
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    have h1 : v 1 = 0 := congrFun hv 1
    norm_num [v] at h1
  · ext i; fin_cases i <;>
      simp [M, goldstoneStab3, w, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      simp [M, goldstoneStab3, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact index-2 Drazin core–radical splitting for `goldstoneStab3 c a` (`c ≠ 0`):
    proves `IsDrazinInverse M MD 2`, `[M, P_core] = 0`, `P_core Q_rad = Q_rad P_core = 0`,
    `(M Q_rad)² = 0` with `M Q_rad ≠ 0`, and genuine obliqueness `P_coreᵀ ≠ P_core` for `a ≠ 0`. -/
theorem goldstoneStab3_drazin_split {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    let M := goldstoneStab3 c a
    let MD := goldstoneStab3Drazin c a
    let P_core := IsDrazinInverse.projection M MD
    let Q_rad := IsDrazinInverse.complementaryProjection M MD
    IsDrazinInverse M MD 2 ∧
    M * P_core = P_core * M ∧
    P_core * Q_rad = 0 ∧
    Q_rad * P_core = 0 ∧
    (M * Q_rad) * (M * Q_rad) = 0 ∧
    M * Q_rad ≠ 0 ∧
    (a ≠ 0 → P_coreᵀ ≠ P_core) := by
  intro M MD P_core Q_rad
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have hcc' : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  have hD : IsDrazinInverse M MD 2 := by
    refine IsDrazinInverse.mk ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, MD, goldstoneStab3, goldstoneStab3Drazin,
          Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, MD, goldstoneStab3, goldstoneStab3Drazin,
          Matrix.mul_apply, Fin.sum_univ_three, hcc']
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, MD, goldstoneStab3, goldstoneStab3Drazin, pow_succ,
          Matrix.mul_apply, Fin.sum_univ_three]
      · calc c * c * c * c⁻¹ = c * c * (c * c⁻¹) := by ring
          _ = c * c := by rw [hcc, mul_one]
      · calc c * c * c * (c⁻¹ * a) = c * c * (c * c⁻¹) * a := by ring
          _ = c * (c * a) := by rw [hcc, mul_one, mul_assoc]
  have hsplit := drazin_core_nilpotent_split hD
  have hMQ_sq : (M * Q_rad) * (M * Q_rad) = 0 := by
    have hMQ_comm : M * Q_rad = Q_rad * M :=
      (IsDrazinInverse.complementaryProjection_comm_self hD).symm
    have hQQ : Q_rad * Q_rad = Q_rad := hsplit.2.1
    have hQM2 : Q_rad * M ^ 2 = 0 := hsplit.2.2.2.2.2.2.2.2.2.2.1
    calc (M * Q_rad) * (M * Q_rad) = M * (Q_rad * M) * Q_rad := by noncomm_ring
      _ = M * (M * Q_rad) * Q_rad := by rw [← hMQ_comm]
      _ = (M * M) * (Q_rad * Q_rad) := by noncomm_ring
      _ = M ^ 2 * Q_rad := by rw [hQQ, pow_two]
      _ = Q_rad * M ^ 2 := by
          calc M ^ 2 * Q_rad = M * (M * Q_rad) := by rw [pow_two, mul_assoc]
            _ = M * (Q_rad * M) := by rw [hMQ_comm]
            _ = (M * Q_rad) * M := by noncomm_ring
            _ = (Q_rad * M) * M := by rw [hMQ_comm]
            _ = Q_rad * M ^ 2 := by rw [pow_two, mul_assoc]
      _ = 0 := hQM2
  have hMQ_ne : M * Q_rad ≠ 0 := by
    intro h
    have h12 := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X 1 2) h
    simp [M, MD, Q_rad, IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection,
      goldstoneStab3, goldstoneStab3Drazin, Matrix.mul_apply, Fin.sum_univ_three] at h12
  have h_oblique : a ≠ 0 → P_coreᵀ ≠ P_core := by
    intro ha hsym
    have h01 := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℝ => X 0 1) hsym
    simp [P_core, IsDrazinInverse.projection, M, MD, goldstoneStab3, goldstoneStab3Drazin] at h01
    rcases h01 with hc0 | ha0
    · exact hc hc0
    · exact ha ha0
  exact ⟨hD, hsplit.2.2.2.2.2.1, hsplit.2.2.1, hsplit.2.2.2.1, hMQ_sq, hMQ_ne, h_oblique⟩

/-- Both Moore–Penrose orthogonal projectors (`P_im = N N⁺` and `P_ker = I - N⁺ N`) fail
    to commute with the `2 × 2` Goldstone Jordan block `jordan2`, whereas the Drazin
    projector `P_drazin = jordan2 * 0` commutes identically. -/
theorem jordan2_mp_projectors_fail_comm :
    let P_im := jordan2 * jordan2MP
    let P_ker := (1 : Matrix (Fin 2) (Fin 2) ℝ) - jordan2MP * jordan2
    let P_drazin := IsDrazinInverse.projection jordan2 0
    jordan2 * P_im ≠ P_im * jordan2 ∧
    jordan2 * P_ker ≠ P_ker * jordan2 ∧
    jordan2 * P_drazin = P_drazin * jordan2 := by
  intro P_im P_ker P_drazin
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h
    simp [P_im, jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 1) h
    simp [P_ker, jordan2, jordan2MP, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · exact (IsDrazinInverse.projection_comm_self goldstone_jordan2_drazin_ne_mp.1).symm

end Index2GoldstoneWitness

section DiracKreinCayleyExtension

open InfoGeometry.Twistor.CayleyMinkowskiCartanDomain

/-- Dirac–Krein Cayley boundary/interior defect identity: for any Cayley rotor
    `S = (1 - B) V` with `(1 + B) V = 1` and `V (1 + B) = 1`,
    `γ₀ - S* γ₀ S = 2 • (V* (B* γ₀ + γ₀ B) V)`. -/
theorem dirac_krein_cayley_defect_identity
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (γ₀ B V : A) (hR : (1 + B) * V = 1) (hL : V * (1 + B) = 1) :
    let S := (1 - B) * V
    γ₀ - star S * γ₀ * S = (2 : ℝ) • (star V * (star B * γ₀ + γ₀ * B) * V) := by
  intro S
  have hBV : B * V = 1 - V := by
    calc B * V = (1 + B) * V - V := by noncomm_ring
      _ = 1 - V := by rw [hR]
  have hVB : V * B = 1 - V := by
    calc V * B = V * (1 + B) - V := by noncomm_ring
      _ = 1 - V := by rw [hL]
  have hstarBV : star V * star B = 1 - star V := by
    rw [← star_mul, hBV.trans hVB.symm, hVB, star_sub, star_one]
  have hS : S = (V + V) - 1 := by
    dsimp [S]
    calc (1 - B) * V = V - B * V := by noncomm_ring
      _ = V - (1 - V) := by rw [hBV]
      _ = (V + V) - 1 := by noncomm_ring
  have hS_star : star S = (star V + star V) - 1 := by
    rw [hS, star_sub, star_add, star_one]
  have h_lhs :
      γ₀ - star S * γ₀ * S =
        (γ₀ * V + star V * γ₀ - (star V * γ₀ * V + star V * γ₀ * V)) +
          (γ₀ * V + star V * γ₀ - (star V * γ₀ * V + star V * γ₀ * V)) := by
    rw [hS]
    simp only [star_sub, star_add, star_one]
    noncomm_ring
  have h_rhs :
      star V * (star B * γ₀ + γ₀ * B) * V =
        γ₀ * V + star V * γ₀ - (star V * γ₀ * V + star V * γ₀ * V) := by
    calc star V * (star B * γ₀ + γ₀ * B) * V
        = (star V * star B) * γ₀ * V + star V * γ₀ * (B * V) := by noncomm_ring
      _ = (1 - star V) * γ₀ * V + star V * γ₀ * (1 - V) := by rw [hstarBV, hBV]
      _ = γ₀ * V + star V * γ₀ - (star V * γ₀ * V + star V * γ₀ * V) := by noncomm_ring
  rw [h_lhs, h_rhs, two_smul]

/-- Every `γ₀`-skew-adjoint generator `B* γ₀ + γ₀ B = 0` produces a Dirac–Krein
    unitary rotor `S` (`S* γ₀ S = γ₀`, `S^{#_{γ₀}} S = 1` when `γ₀² = 1`) with `S + 1` a unit. -/
theorem dirac_krein_cayley_unitary_of_skew
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {γ₀ B V : A} (hskew : star B * γ₀ + γ₀ * B = 0)
    (hR : (1 + B) * V = 1) (hL : V * (1 + B) = 1) :
    let S := (1 - B) * V
    star S * γ₀ * S = γ₀ ∧ IsUnit (S + 1) := by
  intro S
  have hid := dirac_krein_cayley_defect_identity γ₀ B V hR hL
  simp only [hskew, mul_zero, zero_mul, smul_zero, sub_eq_zero] at hid
  refine ⟨hid.symm, ?_⟩
  have hunit := cayley_add_one_is_unit B V hR hL
  exact ⟨⟨S + 1, (1 / 2 : ℝ) • (1 + B), hunit.1, hunit.2⟩, rfl⟩

/-- `-1` lies outside every single Cayley chart in any nontrivial `ℝ`-algebra. -/
theorem neg_one_outside_cayley_chart {A : Type*} [Ring A] [Algebra ℝ A] [Nontrivial A] :
    ¬ ∃ B V : A, (1 + B) * V = 1 ∧ V * (1 + B) = 1 ∧ (1 - B) * V = -1 := by
  rintro ⟨B, V, hR, hL, hneg⟩
  have hv := cayley_no_neg_one_eigenvector B V (1 : A) hR hL (by rw [hneg, mul_one])
  exact absurd hv one_ne_zero

/-- Any nontrivial self-adjoint involution `γ₀` (`γ₀² = 1`, `γ₀* = γ₀`, `γ₀ ≠ 1`)
    preserves the Krein metric, admits a `-1` eigenvector `1 - γ₀ ≠ 0`, and lies
    outside every single Cayley chart. -/
theorem pin_involution_outside_cayley_chart
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {γ₀ : A} (hsq : γ₀ * γ₀ = 1) (hsa : star γ₀ = γ₀) (hne : γ₀ ≠ 1) :
    star γ₀ * γ₀ * γ₀ = γ₀ ∧
    (∃ v : A, v ≠ 0 ∧ γ₀ * v = -v) ∧
    ¬ ∃ B V : A, (1 + B) * V = 1 ∧ V * (1 + B) = 1 ∧ (1 - B) * V = γ₀ := by
  have hkrein : star γ₀ * γ₀ * γ₀ = γ₀ := by
    rw [hsa, mul_assoc, hsq, mul_one]
  have hv_ne : (1 : A) - γ₀ ≠ 0 := by
    intro h0
    exact hne (sub_eq_zero.mp h0).symm
  have hv_eig : γ₀ * (1 - γ₀) = -(1 - γ₀) := by
    calc γ₀ * (1 - γ₀) = γ₀ - γ₀ * γ₀ := by noncomm_ring
      _ = γ₀ - 1 := by rw [hsq]
      _ = -(1 - γ₀) := by noncomm_ring
  refine ⟨hkrein, ⟨1 - γ₀, hv_ne, hv_eig⟩, ?_⟩
  rintro ⟨B, V, hR, hL, hS⟩
  have heig : ((1 - B) * V) * (1 - γ₀) = -(1 - γ₀) := by
    rw [hS, hv_eig]
  exact hv_ne (cayley_no_neg_one_eigenvector B V (1 - γ₀) hR hL heig)

/-- Multiplying a Cayley rotor `S` by a discrete `Pin` factor `P` preserves Krein unitarity,
    extending the single Cayley chart across the `-1` boundary. -/
theorem pin_factor_cayley_preserves_krein
    {A : Type*} [Ring A] [StarRing A]
    {γ₀ P S : A} (hP : star P * γ₀ * P = γ₀) (hS : star S * γ₀ * S = γ₀) :
    star (P * S) * γ₀ * (P * S) = γ₀ := by
  calc star (P * S) * γ₀ * (P * S)
      = (star S * star P) * γ₀ * (P * S) := by rw [star_mul]
    _ = star S * (star P * γ₀ * P) * S := by noncomm_ring
    _ = star S * γ₀ * S := by rw [hP]
    _ = γ₀ := hS

/-- Equivalence to `CayleyMinkowskiCartanDomain.diracAdjoint`: any `γ₀`-skew-adjoint
    Cayley generator satisfies `diracAdjoint γ₀ S * S = 1` when `γ₀² = 1`. -/
theorem dirac_krein_cayley_diracAdjoint_unitary
    {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    {γ₀ B V : A} (hsq : γ₀ * γ₀ = 1) (hskew : star B * γ₀ + γ₀ * B = 0)
    (hR : (1 + B) * V = 1) (hL : V * (1 + B) = 1) :
    diracAdjoint γ₀ ((1 - B) * V) * ((1 - B) * V) = 1 :=
  (isDiracKreinUnitary_iff hsq ((1 - B) * V)).2
    (dirac_krein_cayley_unitary_of_skew hskew hR hL).1

end DiracKreinCayleyExtension

#print axioms drazin_core_tangent_invariant
#print axioms core_metriplectic_tangent_stays_in_core
#print axioms mat2_noncomm_witness
#print axioms mat3_noncomm_witness
#print axioms goldstoneStab3_ker_inter_im_nonempty
#print axioms goldstoneStab3_drazin_split
#print axioms jordan2_mp_projectors_fail_comm
#print axioms dirac_krein_cayley_defect_identity
#print axioms dirac_krein_cayley_unitary_of_skew
#print axioms neg_one_outside_cayley_chart
#print axioms pin_involution_outside_cayley_chart
#print axioms pin_factor_cayley_preserves_krein
#print axioms dirac_krein_cayley_diracAdjoint_unitary

end InfoGeometry.Synthesis.TripotentDrazinMetriplectic
