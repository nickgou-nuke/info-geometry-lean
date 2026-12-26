/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SynthesisGrassmannianBundle
import InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false

namespace InfoGeometry.Canonical

open Matrix Polynomial ChiralHodgeDiracDrazinBridge

noncomputable section

/-! ## 1. Drazin Cyclic Module & Non-Reduced Artinian Scheme `𝕜[X] / (X^r)` -/

section CyclicModule

variable {𝕜 : Type*} [Field 𝕜] {m : Type*} [Fintype m] [DecidableEq m]

/-- Right-multiplication Krylov operator `R_N(X) = X * N` on `Matrix m m 𝕜`. -/
def rightMulOp (N : Matrix m m 𝕜) : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜 where
  toFun X := X * N
  map_add' X Y := add_mul X Y N
  map_smul' c X := Matrix.smul_mul c X N

/-- Polynomial Krylov synthesis map `S(p) = W * p(N)` from `𝕜[X]` into `Matrix m m 𝕜`. -/
def krylovSynthesis (W N : Matrix m m 𝕜) : 𝕜[X] →ₗ[𝕜] Matrix m m 𝕜 where
  toFun p := W * Polynomial.aeval N p
  map_add' p q := by rw [map_add, mul_add]
  map_smul' c p := by rw [map_smul, RingHom.id_apply, Matrix.mul_smul]

@[simp]
theorem krylovSynthesis_X_pow (W N : Matrix m m 𝕜) (j : ℕ) :
    krylovSynthesis W N (X ^ j) = W * N ^ j := by
  simp [krylovSynthesis]

/-- Annihilator ideal `Ann(W) = { p ∈ 𝕜[X] | W * p(N) = 0 }` of the curvature seed `W`. -/
def seedAnnihilator (W N : Matrix m m 𝕜) : Ideal 𝕜[X] where
  carrier := {p | krylovSynthesis W N p = 0}
  zero_mem' := by simp [krylovSynthesis]
  add_mem' hp hq := by
    change krylovSynthesis W N (_ + _) = 0
    rw [map_add, hp, hq, add_zero]
  smul_mem' r p hp := by
    change W * Polynomial.aeval N (r * p) = 0
    change W * Polynomial.aeval N p = 0 at hp
    rw [mul_comm r p, map_mul, ← Matrix.mul_assoc, hp, Matrix.zero_mul]

theorem mem_seedAnnihilator_iff (W N : Matrix m m 𝕜) (p : 𝕜[X]) :
    p ∈ seedAnnihilator W N ↔ W * Polynomial.aeval N p = 0 := Iff.rfl

/-- **Artinian Annihilator Theorem (`Ann(W) = (X^r)`):**
If `W * N^r = 0` and `{W, W*N, ..., W*N^(r-1)}` are linearly independent (equivalently, no
nonzero polynomial of degree `< r` annihilates `W`), then `Ann(W) = Ideal.span {X^r}`. -/
theorem seedAnnihilator_eq_span_X_pow (W N : Matrix m m 𝕜) (r : ℕ)
    (hkill : W * N ^ r = 0)
    (hmin : ∀ q : 𝕜[X], q.natDegree < r → krylovSynthesis W N q = 0 → q = 0) :
    seedAnnihilator W N = Ideal.span {X ^ r} := by
  apply le_antisymm
  · intro p hp
    rw [Ideal.mem_span_singleton]
    have hdiv := (Polynomial.modByMonic_add_div p (X ^ r)).symm
    -- `p = p %ₘ X^r + (X^r) * (p /ₘ X^r)`
    set q := p /ₘ (X ^ r)
    set rem := p %ₘ (X ^ r)
    have hXpow_mem : (X ^ r : 𝕜[X]) ∈ seedAnnihilator W N := by
      rw [mem_seedAnnihilator_iff, map_pow, aeval_X, hkill]
    have hmul_mem : (X ^ r) * q ∈ seedAnnihilator W N := by
      rw [mul_comm]
      exact (seedAnnihilator W N).smul_mem q hXpow_mem
    have hrem_mem : rem ∈ seedAnnihilator W N := by
      have hsub : rem = p - (X ^ r) * q := eq_sub_of_add_eq hdiv.symm
      rw [hsub]
      exact (seedAnnihilator W N).sub_mem hp hmul_mem
    have hrem_zero : rem = 0 := by
      rcases eq_or_ne rem 0 with h0 | hne
      · exact h0
      · have hdeg : rem.natDegree < (X ^ r : 𝕜[X]).natDegree :=
          Polynomial.natDegree_lt_natDegree hne (Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow r))
        rw [Polynomial.natDegree_X_pow] at hdeg
        exact hmin rem hdeg hrem_mem
    rw [hdiv, hrem_zero, zero_add]
    exact dvd_mul_right _ _
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_seedAnnihilator_iff,
      map_pow, aeval_X]
    exact hkill

/-- **Universal Quotient Equivalence (`𝕜[X] / Ann(W) ≃ₗ[𝕜] im(S)`):**
First isomorphism theorem identifying the Artinian scheme quotient with the realized
Krylov curvature subspace `LinearMap.range (krylovSynthesis W N)`. -/
def cyclicSchemeEquivRange (W N : Matrix m m 𝕜) :
    (𝕜[X] ⧸ (LinearMap.ker (krylovSynthesis W N))) ≃ₗ[𝕜]
      LinearMap.range (krylovSynthesis W N) :=
  (krylovSynthesis W N).quotKerEquivRange

end CyclicModule

/-! ## 2. Pullback BKM Gram Kernel Faithfulness `ker(S* K_ρ S) = ker S` -/

section PullbackKernel

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Pullback Gram Kernel Theorem (`ker(S* K_ρ S) = ker S`):**
For any strictly positive susceptibility pairing `B : W → W → ℝ` (`B w w = 0 ↔ w = 0`),
the null space of the pullback quadratic form `v ↦ B (S v) (S v)` coincides with `ker S`. -/
theorem pullback_gram_ker_eq_ker
    (S : V →ₗ[ℝ] W)
    (B : W → W → ℝ)
    (hB_def : ∀ w : W, 0 ≤ B w w ∧ (B w w = 0 → w = 0))
    (hB_zero : B 0 0 = 0) (v : V) :
    B (S v) (S v) = 0 ↔ v ∈ LinearMap.ker S := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h0
    exact (hB_def (S v)).2 h0
  · intro hSv
    rw [hSv, hB_zero]

end PullbackKernel

/-! ## 3. Commutator Obstruction Between `P_S` (`grassmannProj`) and `P_D` (`activeProj`) -/

section ProjectorCommutatorObstruction

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Thermodynamic vs. Spectral Projector Commutator Obstruction:**
Let `P_S = F.grassmannProj` be the observable Grassmannian projector and `P_D = C.activeProj`
be the Hodge–Drazin active-sector projector (with complementary radical `Q_D = 1 - P_D`).
Then `[P_S, P_D] = 0` if and only if both off-diagonal cross-sector blocks vanish
(`P_D * P_S * Q_D = 0` and `Q_D * P_S * P_D = 0`), i.e., `P_S` splits cleanly across
the active/harmonic decomposition `P_S = P_D * P_S * P_D + Q_D * P_S * Q_D`. -/
theorem grassmannProj_comm_activeProj_iff_blocks_zero
    {r : Type*} [Fintype r] [DecidableEq r]
    (F : SusceptibilitySynthesisFrame m r)
    (C : ChiralHodgeDrazin (Matrix m m ℂ)) :
    let P_S := F.grassmannProj
    let P_D := C.activeProj
    let Q_D := C.harmonicProj
    P_S * P_D = P_D * P_S ↔
      (P_D * P_S * Q_D = 0 ∧ Q_D * P_S * P_D = 0) := by
  dsimp only
  have hPD_idem : C.activeProj * C.activeProj = C.activeProj := by
    unfold ChiralHodgeDrazin.activeProj
    calc
      (C.laplacian * C.ΔD) * (C.laplacian * C.ΔD)
          = C.laplacian * (C.ΔD * C.laplacian * C.ΔD) := by simp only [Matrix.mul_assoc]
      _ = C.laplacian * C.ΔD := by rw [C.drazin_ΔD]
  have hQD_def : C.harmonicProj = 1 - C.activeProj := rfl
  constructor
  · intro hcomm
    refine ⟨?_, ?_⟩
    · rw [hQD_def, mul_sub, mul_one, ← hcomm,
        Matrix.mul_assoc F.grassmannProj C.activeProj C.activeProj, hPD_idem, sub_self]
    · rw [hQD_def, sub_mul, one_mul, sub_mul,
        Matrix.mul_assoc C.activeProj F.grassmannProj C.activeProj, hcomm,
        ← Matrix.mul_assoc, hPD_idem, sub_self]
  · rintro ⟨hPQ, hQP⟩
    rw [hQD_def, mul_sub, mul_one, sub_eq_zero] at hPQ
    rw [hQD_def, sub_mul, one_mul, sub_mul, sub_eq_zero] at hQP
    calc
      F.grassmannProj * C.activeProj
          = C.activeProj * F.grassmannProj * C.activeProj := hQP
      _ = C.activeProj * F.grassmannProj := hPQ.symm

/-- Non-commutativity witness for `3 × 3` matrices in `CyclicSpectralSchemeSynthesis`:
`diag(1, 0, 0)` and `!![0, 1, 0; 1, 0, 0; 0, 0, 0]` do not commute. -/
theorem projector_commutator_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  refine ⟨!![1, 0, 0; 0, 0, 0; 0, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h01

end ProjectorCommutatorObstruction

end

end InfoGeometry.Canonical
