/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.DrazinCyclicModule
import InfoGeometry.Physics.ModularSynthesisSoldering

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.SimplicialPeirceTensorNerve

open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## 0-Simplex (Vertex): Single Projector `Q` -/

/-- 0-simplex vertex projector attached to a certified Chiral–Hodge–Drazin triple. -/
def vertexProjector (T : ChiralHodgeDrazinTriple ι) : Matrix ι ι ℝ := T.Q

theorem vertex_idempotent (T : ChiralHodgeDrazinTriple ι) :
    vertexProjector T * vertexProjector T = vertexProjector T :=
  T.D_D.radical_idempotent

/-- A single vertex has zero Peirce curvature (no 2-edge transport loop). -/
theorem vertex_curvature_zero (T : ChiralHodgeDrazinTriple ι) :
    T.peirceCurvature T.Q T.Q = 0 := by
  rw [ChiralHodgeDrazinTriple.peirceCurvature_eq, sub_self]

/-! ## 1-Simplex (Edge): Bilinear BKM Susceptibility Form -/

/-- 1-simplex edge bilinear form given by the faithful Kubo–Mori–Bogoliubov pairing. -/
def edgeBKMForm (p : ι → ℝ) (X Y : Matrix ι ι ℝ) : ℝ :=
  kuboPair p X Y

theorem edgeBKMForm_symm (p : ι → ℝ) (X Y : Matrix ι ι ℝ) :
    edgeBKMForm p X Y = edgeBKMForm p Y X :=
  kubo_pair_symm p X Y

theorem edgeBKMForm_nonneg (p : ι → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix ι ι ℝ) :
    0 ≤ edgeBKMForm p X X :=
  pair_nonneg p hp X

theorem edgeBKMForm_pos (p : ι → ℝ) (hp : ∀ i, 0 < p i) {X : Matrix ι ι ℝ} (hX : X ≠ 0) :
    0 < edgeBKMForm p X X :=
  kubo_pair_positive p hp X hX

/-! ## 2-Simplex (Planar Triangle): Trilinear Curvature 3-Tensor -/

/-- 2-simplex curvature 3-tensor `(A, B, v) ↦ Ω_Q(A, B) N^j Q v`. -/
def triangleCurvature3Tensor (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (A B : Matrix ι ι ℝ) (v : ι → ℝ) : ι → ℝ :=
  (T.peirceCurvature A B * T.N ^ j * T.Q).mulVec v

theorem triangleCurvature3Tensor_antisymm (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    triangleCurvature3Tensor T j B A v = -triangleCurvature3Tensor T j A B v := by
  unfold triangleCurvature3Tensor
  rw [ChiralHodgeDrazinTriple.peirceCurvature_eq, ChiralHodgeDrazinTriple.peirceCurvature_eq]
  have h : T.Q * A * T.P * B * T.Q - T.Q * B * T.P * A * T.Q =
      -(T.Q * B * T.P * A * T.Q - T.Q * A * T.P * B * T.Q) := by noncomm_ring
  rw [h, neg_mul, neg_mul, Matrix.neg_mulVec]

theorem triangleCurvature3Tensor_self (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    triangleCurvature3Tensor T j A A v = 0 := by
  unfold triangleCurvature3Tensor
  rw [ChiralHodgeDrazinTriple.peirceCurvature_eq, sub_self, zero_mul, zero_mul, Matrix.zero_mulVec]

theorem triangleCurvature3Tensor_add_left (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (A₁ A₂ B : Matrix ι ι ℝ) (v : ι → ℝ) :
    triangleCurvature3Tensor T j (A₁ + A₂) B v =
      triangleCurvature3Tensor T j A₁ B v + triangleCurvature3Tensor T j A₂ B v := by
  unfold triangleCurvature3Tensor
  simp only [ChiralHodgeDrazinTriple.peirceCurvature_eq]
  have h : (T.Q * B * T.P * (A₁ + A₂) * T.Q - T.Q * (A₁ + A₂) * T.P * B * T.Q) =
      (T.Q * B * T.P * A₁ * T.Q - T.Q * A₁ * T.P * B * T.Q) +
      (T.Q * B * T.P * A₂ * T.Q - T.Q * A₂ * T.P * B * T.Q) := by noncomm_ring
  rw [h, add_mul, add_mul, Matrix.add_mulVec]

theorem triangleCurvature3Tensor_add_right (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (A B₁ B₂ : Matrix ι ι ℝ) (v : ι → ℝ) :
    triangleCurvature3Tensor T j A (B₁ + B₂) v =
      triangleCurvature3Tensor T j A B₁ v + triangleCurvature3Tensor T j A B₂ v := by
  unfold triangleCurvature3Tensor
  simp only [ChiralHodgeDrazinTriple.peirceCurvature_eq]
  have h : (T.Q * (B₁ + B₂) * T.P * A * T.Q - T.Q * A * T.P * (B₁ + B₂) * T.Q) =
      (T.Q * B₁ * T.P * A * T.Q - T.Q * A * T.P * B₁ * T.Q) +
      (T.Q * B₂ * T.P * A * T.Q - T.Q * A * T.P * B₂ * T.Q) := by noncomm_ring
  rw [h, add_mul, add_mul, Matrix.add_mulVec]

theorem triangleCurvature3Tensor_add_vec (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (A B : Matrix ι ι ℝ) (v w : ι → ℝ) :
    triangleCurvature3Tensor T j A B (v + w) =
      triangleCurvature3Tensor T j A B v + triangleCurvature3Tensor T j A B w := by
  unfold triangleCurvature3Tensor
  rw [Matrix.mulVec_add]

theorem triangleCurvature3Tensor_smul_left (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (c : ℝ) (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    triangleCurvature3Tensor T j (c • A) B v =
      c • triangleCurvature3Tensor T j A B v := by
  unfold triangleCurvature3Tensor
  simp only [ChiralHodgeDrazinTriple.peirceCurvature_eq, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, Matrix.smul_mulVec]

theorem triangleCurvature3Tensor_smul_right (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (c : ℝ) (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    triangleCurvature3Tensor T j A (c • B) v =
      c • triangleCurvature3Tensor T j A B v := by
  unfold triangleCurvature3Tensor
  simp only [ChiralHodgeDrazinTriple.peirceCurvature_eq, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_sub, Matrix.smul_mulVec]

theorem triangleCurvature3Tensor_smul_vec (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (c : ℝ) (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    triangleCurvature3Tensor T j A B (c • v) =
      c • triangleCurvature3Tensor T j A B v := by
  unfold triangleCurvature3Tensor
  rw [Matrix.mulVec_smul]

/-- The 2-simplex curvature 3-tensor annihilates the active Drazin subspace `im(P)`. -/
theorem triangleCurvature3Tensor_active_zero (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    triangleCurvature3Tensor T j A B (T.P.mulVec v) = 0 := by
  unfold triangleCurvature3Tensor
  have hQP : T.Q * T.P = 0 := T.D_D.radical_stable_zero
  rw [Matrix.mulVec_mulVec, mul_assoc, hQP, mul_zero, Matrix.zero_mulVec]

/-- Beyond the certified Drazin index bound, every higher 2-simplex curvature jet vanishes. -/
theorem triangleCurvature3Tensor_truncation (T : ChiralHodgeDrazinTriple ι) (j : ℕ)
    (hj : T.D_D.index ≤ j) (A B : Matrix ι ι ℝ) (v : ι → ℝ) :
    triangleCurvature3Tensor T j A B v = 0 := by
  unfold triangleCurvature3Tensor
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hpow : T.N ^ T.D_D.index * T.Q = 0 := by
    have hcomm : Commute T.D T.Q := T.D_D.radical_commutes
    have hNpow : T.N ^ T.D_D.index = T.D ^ T.D_D.index * T.Q ^ T.D_D.index := by
      exact hcomm.mul_pow T.D_D.index
    have hQQ : T.Q * T.Q = T.Q := T.D_D.radical_idempotent
    have hQpow : T.Q ^ T.D_D.index * T.Q = T.Q := by
      induction T.D_D.index with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, hQQ, ih]
    rw [hNpow, mul_assoc, hQpow]
    exact T.D_D.power_radical_zero
  have hNQ : T.N ^ m * T.Q = T.Q * T.N ^ m := by
    have hNQ0 : T.N * T.Q = T.N := by
      unfold ChiralHodgeDrazinTriple.N ChiralHodgeDrazinTriple.Q
      rw [mul_assoc, T.D_D.radical_idempotent]
    have hQN0 : T.Q * T.N = T.N := by
      unfold ChiralHodgeDrazinTriple.N ChiralHodgeDrazinTriple.Q
      rw [← mul_assoc, (T.D_D.radical_commutes.eq).symm, mul_assoc,
        T.D_D.radical_idempotent]
    have hcomm : Commute T.N T.Q := by
      exact hNQ0.trans hQN0.symm
    exact (hcomm.pow_left m).eq
  rw [pow_add]
  have hz : T.peirceCurvature A B * (T.N ^ T.D_D.index * T.N ^ m) * T.Q = 0 := by
    calc
      T.peirceCurvature A B * (T.N ^ T.D_D.index * T.N ^ m) * T.Q =
          T.peirceCurvature A B * T.N ^ T.D_D.index * (T.N ^ m * T.Q) := by ac_rfl
      _ = T.peirceCurvature A B * T.N ^ T.D_D.index * (T.Q * T.N ^ m) := by rw [hNQ]
      _ = (T.peirceCurvature A B * (T.N ^ T.D_D.index * T.Q)) * T.N ^ m := by ac_rfl
      _ = 0 := by simp [hpow]
  rw [hz, Matrix.zero_mulVec]

/-! ## 3-Point Bargmann Triangle Holonomy -/

/-- Gauge-invariant 3-point Bargmann triangle invariant `Δ₃(P₀, P₁, P₂) = Tr(P₀ P₁ P₂)`. -/
def triangleHolonomy (P₀ P₁ P₂ : Matrix ι ι ℝ) : ℝ :=
  (P₀ * P₁ * P₂).trace

theorem triangleHolonomy_cyclic (P₀ P₁ P₂ : Matrix ι ι ℝ) :
    triangleHolonomy P₀ P₁ P₂ = triangleHolonomy P₁ P₂ P₀ := by
  unfold triangleHolonomy
  rw [Matrix.mul_assoc P₀ P₁ P₂, Matrix.trace_mul_comm P₀ (P₁ * P₂)]

theorem triangleHolonomy_gauge_invariant (U : (Matrix ι ι ℝ)ˣ)
    (P₀ P₁ P₂ : Matrix ι ι ℝ) :
    triangleHolonomy
      (((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) * P₀ * (U : Matrix ι ι ℝ))
      (((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) * P₁ * (U : Matrix ι ι ℝ))
      (((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) * P₂ * (U : Matrix ι ι ℝ)) =
    triangleHolonomy P₀ P₁ P₂ := by
  unfold triangleHolonomy
  let V : Matrix ι ι ℝ := ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)
  let W : Matrix ι ι ℝ := (U : Matrix ι ι ℝ)
  have hWV : W * V = 1 := by
    show (U : Matrix ι ι ℝ) * ((U⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc
    ((V * P₀ * W) * (V * P₁ * W) * (V * P₂ * W)).trace
      = (V * P₀ * (W * V) * P₁ * (W * V) * P₂ * W).trace := by
        congr 1; noncomm_ring
    _ = (V * (P₀ * P₁ * P₂) * W).trace := by
        rw [hWV, mul_one, mul_one]; congr 1; noncomm_ring
    _ = (P₀ * P₁ * P₂).trace := Matrix.trace_units_conj' U _

end InfoGeometry.Physics.SimplicialPeirceTensorNerve
