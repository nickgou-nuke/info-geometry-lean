/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.GolayPauli
import Mathlib.Tactic

/-!
# Cartan Projectors for Commuting Stabilizer Check Involutions

Formalizes the Cartan projector pair `P_±(S) = (I ± S) / 2` associated with
any real-linear involution `S` (`S * S = 1`), proves idempotence, orthogonality,
completeness, mutual commutativity across commuting checks, and error-dependent
sector projection for the `[[23, 1, 7]]` quantum Golay code.
-/

namespace InfoGeometry.Quantum.GolayCartan

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Quantum.GolayLogical
open InfoGeometry.Quantum.GolayPauli

set_option autoImplicit false

section AbstractInvolution

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Cartan projector `(1 + σ • S) / 2` for an involution `S` and sign `σ ∈ {1, -1}`. -/
noncomputable def cartanProj (S : Module.End ℝ V) (σ : ℝ) : Module.End ℝ V :=
  (1 / 2 : ℝ) • (1 + σ • S)

theorem cartanProj_sq {S : Module.End ℝ V} (hS : S * S = 1)
    {σ : ℝ} (hσ : σ * σ = 1) :
    cartanProj S σ * cartanProj S σ = cartanProj S σ := by
  apply LinearMap.ext
  intro v
  have hS_v : S (S v) = v := by
    have := LinearMap.congr_fun hS v
    simpa [Module.End.mul_apply, Module.End.one_apply] using this
  simp only [cartanProj, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.one_apply, map_smul, map_add, smul_add, smul_smul, hS_v]
  have hv1 : (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * σ * ((1 / 2) * σ) = 1 / 2 := by
    calc
      (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * σ * ((1 / 2) * σ) =
          1 / 4 + (1 / 4) * (σ * σ) := by ring
      _ = 1 / 2 := by rw [hσ]; norm_num
  have hv2 : (1 / 2 : ℝ) * ((1 / 2) * σ) + (1 / 2) * σ * (1 / 2) = (1 / 2) * σ := by ring
  calc
    ((1 / 2 : ℝ) * (1 / 2)) • v + ((1 / 2) * ((1 / 2) * σ)) • S v +
        (((1 / 2) * σ * (1 / 2)) • S v + ((1 / 2) * σ * ((1 / 2) * σ)) • v)
      = (((1 / 2 : ℝ) * (1 / 2)) • v + ((1 / 2) * σ * ((1 / 2) * σ)) • v) +
          (((1 / 2) * ((1 / 2) * σ)) • S v + ((1 / 2) * σ * (1 / 2)) • S v) := by abel
    _ = (1 / 2 : ℝ) • v + ((1 / 2 : ℝ) * σ) • S v := by rw [← add_smul, ← add_smul, hv1, hv2]

theorem cartanProj_orthogonal {S : Module.End ℝ V} (hS : S * S = 1)
    {σ : ℝ} (hσ : σ * σ = 1) :
    cartanProj S σ * cartanProj S (-σ) = 0 := by
  apply LinearMap.ext
  intro v
  have hS_v : S (S v) = v := by
    have := LinearMap.congr_fun hS v
    simpa [Module.End.mul_apply, Module.End.one_apply] using this
  simp only [cartanProj, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.zero_apply, map_smul, map_add, smul_add, smul_smul, hS_v]
  have hs1 : (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * -σ * ((1 / 2) * σ) = 0 := by
    calc
      (1 / 2 : ℝ) * (1 / 2) + (1 / 2) * -σ * ((1 / 2) * σ) =
          1 / 4 - (1 / 4) * (σ * σ) := by ring
      _ = 0 := by rw [hσ]; norm_num
  have hs2 : (1 / 2 : ℝ) * ((1 / 2) * σ) + (1 / 2) * -σ * (1 / 2) = 0 := by ring
  calc
    ((1 / 2 : ℝ) * (1 / 2)) • v + ((1 / 2) * ((1 / 2) * σ)) • S v +
        (((1 / 2) * -σ * (1 / 2)) • S v + ((1 / 2) * -σ * ((1 / 2) * σ)) • v)
      = (((1 / 2 : ℝ) * (1 / 2)) • v + ((1 / 2) * -σ * ((1 / 2) * σ)) • v) +
          (((1 / 2) * ((1 / 2) * σ)) • S v + ((1 / 2) * -σ * (1 / 2)) • S v) := by abel
    _ = 0 := by rw [← add_smul, ← add_smul, hs1, hs2, zero_smul, zero_smul, add_zero]

theorem cartanProj_add_neg (S : Module.End ℝ V) (σ : ℝ) :
    cartanProj S σ + cartanProj S (-σ) = 1 := by
  apply LinearMap.ext
  intro v
  simp only [cartanProj, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
  rw [← smul_add]
  have h1 : v + σ • S v + (v + (-σ) • S v) = (2 : ℝ) • v := by
    rw [neg_smul, two_smul ℝ v]
    abel
  rw [h1, smul_smul]
  norm_num

theorem cartanProj_comm {S₁ S₂ : Module.End ℝ V} (hcomm : S₁ * S₂ = S₂ * S₁)
    (σ₁ σ₂ : ℝ) :
    cartanProj S₁ σ₁ * cartanProj S₂ σ₂ = cartanProj S₂ σ₂ * cartanProj S₁ σ₁ := by
  apply LinearMap.ext
  intro v
  have h12 : S₁ (S₂ v) = S₂ (S₁ v) := by
    have := LinearMap.congr_fun hcomm v
    simpa [Module.End.mul_apply] using this
  simp only [cartanProj, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply,
    Module.End.one_apply, map_smul, map_add, smul_add, smul_smul, h12]
  have hs1 : (1 / 2 : ℝ) * ((1 / 2) * σ₂) = (1 / 2) * σ₂ * (1 / 2) := by ring
  have hs2 : (1 / 2 : ℝ) * ((1 / 2) * σ₁) = (1 / 2) * σ₁ * (1 / 2) := by ring
  have hs3 : (1 / 2 : ℝ) * σ₁ * ((1 / 2) * σ₂) = (1 / 2) * σ₂ * ((1 / 2) * σ₁) := by ring
  rw [hs1, ← hs2, hs3]
  abel

theorem cartanProj_eigen_split {S : Module.End ℝ V} {v : V} {σ : ℝ}
    (hσ : σ * σ = 1) (heig : S v = σ • v) :
    cartanProj S σ v = v ∧ cartanProj S (-σ) v = 0 := by
  constructor
  · simp only [cartanProj, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
      heig, smul_smul, hσ, one_smul]
    rw [← two_smul ℝ v, smul_smul]
    norm_num
  · simp only [cartanProj, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
      heig, smul_smul]
    have hneg : -σ * σ = -1 := by
      calc
        -σ * σ = -(σ * σ) := by ring
        _ = -1 := by rw [hσ]
    rw [hneg, neg_one_smul, add_neg_cancel, smul_zero]

end AbstractInvolution

section QuantumGolayChecks

theorem checkX_cartanProj_sq (k : Word23) (b : F₂) :
    cartanProj (checkX k) (f2Sign b) * cartanProj (checkX k) (f2Sign b) =
      cartanProj (checkX k) (f2Sign b) :=
  cartanProj_sq (checkX_sq k) (f2Sign_mul_self b)

theorem checkZ_cartanProj_sq (k : Word23) (b : F₂) :
    cartanProj (checkZ k) (f2Sign b) * cartanProj (checkZ k) (f2Sign b) =
      cartanProj (checkZ k) (f2Sign b) :=
  cartanProj_sq (checkZ_sq k) (f2Sign_mul_self b)

theorem checkX_cartanProj_comm_checkZ {k₁ k₂ : Word23}
    (h1 : k₁ ∈ evenCyclicSubmodule) (h2 : k₂ ∈ evenCyclicSubmodule) (σ₁ σ₂ : ℝ) :
    cartanProj (checkX k₁) σ₁ * cartanProj (checkZ k₂) σ₂ =
      cartanProj (checkZ k₂) σ₂ * cartanProj (checkX k₁) σ₁ :=
  cartanProj_comm (checkX_comm_checkZ h1 h2) σ₁ σ₂

theorem checkX_pauliOp_cartan_split {k : Word23} (hk : k ∈ evenCyclicSubmodule)
    (x z : Word23) (ψ : F₂ → ℝ) :
    cartanProj (checkX k) (f2Sign (dot k z)) (pauliOp x z (encodeQubit ψ)) =
        pauliOp x z (encodeQubit ψ) ∧
      cartanProj (checkX k) (-f2Sign (dot k z)) (pauliOp x z (encodeQubit ψ)) = 0 :=
  cartanProj_eigen_split (f2Sign_mul_self (dot k z)) (checkX_pauliOp_encodeQubit hk x z ψ)

theorem checkZ_pauliOp_cartan_split {k : Word23} (hk : k ∈ evenCyclicSubmodule)
    (x z : Word23) (ψ : F₂ → ℝ) :
    cartanProj (checkZ k) (f2Sign (dot k x)) (pauliOp x z (encodeQubit ψ)) =
        pauliOp x z (encodeQubit ψ) ∧
      cartanProj (checkZ k) (-f2Sign (dot k x)) (pauliOp x z (encodeQubit ψ)) = 0 :=
  cartanProj_eigen_split (f2Sign_mul_self (dot k x)) (checkZ_pauliOp_encodeQubit hk x z ψ)

end QuantumGolayChecks

end InfoGeometry.Quantum.GolayCartan
