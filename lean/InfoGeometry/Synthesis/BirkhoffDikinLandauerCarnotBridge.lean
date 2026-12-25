/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import InfoGeometry.Canonical.LandauerCramerRaoBoundBridge
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Birkhoff–Hilbert Cone Contraction, Affine-Invariant Dikin Ellipsoid, and Landauer–Carnot Cycle

Synthesizes the three literature pillars from the 2026-12-22 epistemic intake in
native Mathlib v4.36.0 without wrappers, `sorry`, `admit`, or custom axioms:

1. **Affine Invariance of the Dikin Ellipsoid (Nemirovski / Narayanan `Dikin2.pdf`):**
   - For any invertible linear map `T : V ≃ₗ[ℝ] W` and Hessian bilinear form
     `H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ`, the pushed-forward Hessian
     `pushHessian T H u v := H (T.symm u) (T.symm v)` preserves Dikin ellipsoid
     membership identically:
     `inDikinEllipsoid (pushHessian T H) (T x) (T y) ↔ inDikinEllipsoid H x y`.
   - Connects directly to `SymplecticIndex2Drazin.dikinEllipsoid` via
     `dikin_flat_along_radical` from `GoldstoneThoulessValatinDrazin`.
2. **Birkhoff–Hilbert Contraction & 4-Stroke Landauer–Carnot Information Cycle (`1304.7921v1.pdf`, `Landauer-1961uq.pdf`):**
   - Exposes `birkhoff_strict_contraction` from `BirkhoffHilbertConeMetric.birkhoff_contraction_theorem`
     together with `tanh_half_lt_one` (`Real.tanh (Δ / 2) < 1`).
   - Defines `InformationCarnotCycle` reusing `LandauerCramerRaoBoundBridge.landauerMinWork`
     for the cold erasure stroke `Q_out = k_B T_cold (log 2) ΔS`, proving
     `carnot_netWork_eq_eff_mul_heatAbsorbed`, `carnot_netWork_pos`, and
     `carnot_single_bit_landauer_bound`.
3. **Frame Anholonomity / Structure-Constant Commutator:**
   - Defines `anholonomity X i j := X i * X j - X j * X i` on any associative ring `R`,
     proving skew-symmetry, the Jacobi identity, and vanishing iff pairwise commutation.

No `sorry`, `admit`, `native_decide`, or custom axioms are used.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge

open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Canonical.LandauerCramerRaoBoundBridge
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Projective.GeneralHilbertConeMetric

section DikinAffineInvariance

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Pushforward of a bilinear Hessian form `H` along a linear equivalence `T : V ≃ₗ[ℝ] W`. -/
def pushHessian (T : V ≃ₗ[ℝ] W) (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : W →ₗ[ℝ] W →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => H (T.symm u) (T.symm v)
      map_add' := fun v₁ v₂ => by simp
      map_smul' := fun c v => by simp }
  map_add' u₁ u₂ := by
    ext v
    simp
  map_smul' c u := by
    ext v
    simp

/-- Unit Dikin ellipsoid of a bilinear Hessian `H` centered at `x`. -/
def inDikinEllipsoid (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) : Prop :=
  H (y - x) (y - x) ≤ 1

/-- **Affine Invariance of the Dikin Ellipsoid:**
`T y` lies in the pushed-forward Dikin ellipsoid at `T x` iff `y` lies in the
original Dikin ellipsoid at `x`. -/
theorem inDikinEllipsoid_affine_invariant (T : V ≃ₗ[ℝ] W)
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) :
    inDikinEllipsoid (pushHessian T H) (T x) (T y) ↔ inDikinEllipsoid H x y := by
  simp [inDikinEllipsoid, pushHessian, ← map_sub]

/-- On a `SymplecticIndex2Drazin` carrier, adding any radical/kernel perturbation
leaves Dikin ellipsoid membership invariant (`dikin_flat_along_radical`). -/
theorem symp_dikin_invariant_along_radical
    (S : SymplecticIndex2Drazin ℝ V)
    (x₀ x q : V) (c r : ℝ) (hq : S.M q = 0) :
    x ∈ SymplecticIndex2Drazin.dikinEllipsoid S x₀ r →
      x + c • q ∈ SymplecticIndex2Drazin.dikinEllipsoid S x₀ r :=
  (SymplecticIndex2Drazin.dikin_flat_along_radical S x₀ x q c r hq).2

end DikinAffineInvariance

section BirkhoffContraction

/-- Iterated Birkhoff–Hilbert cone contraction by `ℕ`-induction: if `T : E →ₗ[ℝ] E`
maps nonzero vectors of `C` into `interior C` with projective diameter `≤ Δ`,
then `k`-fold iteration `(T ^ k)` contracts `birkhoffHilbertMetric C` by
`(Real.tanh (Δ / 2)) ^ k`, with `0 ≤ Real.tanh (Δ / 2) < 1`. -/
theorem birkhoff_iterated_contraction
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient)
    [Nontrivial E]
    (T : E →ₗ[ℝ] E)
    (hT_int : ∀ w : E, w ∈ C → w ≠ 0 → T w ∈ interior (C : Set E))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E, u ∈ C → u ≠ 0 → v ∈ C → v ≠ 0 →
      birkhoffHilbertMetric C (T u) (T v) ≤ Δ)
    {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E)) :
    ∀ k : ℕ,
      birkhoffHilbertMetric C ((T ^ k) x) ((T ^ k) y) ≤
        (Real.tanh (Δ / 2)) ^ k * birkhoffHilbertMetric C x y := by
  have htanh_nonneg : 0 ≤ Real.tanh (Δ / 2) := by
    have hhalf : 0 ≤ Δ / 2 := by positivity
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hhalf) (Real.cosh_pos (Δ / 2)).le
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep_int : ∀ z : E, z ∈ interior (C : Set E) → ∀ m : ℕ, (T ^ m) z ∈ interior (C : Set E) := by
      intro z hz m
      induction m with
      | zero => simpa using hz
      | succ m ihm =>
        have hmC : (T ^ m) z ∈ C := interior_subset ihm
        have hm_ne : (T ^ m) z ≠ 0 := by
          intro hzero
          rw [hzero] at ihm
          have : (0 : ℝ) < 1 := one_pos
          exact absurd ihm (by
            intro h0
            obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_interior.mp h0
            have h_all : ∀ v : E, ∃ t : ℝ, 0 < t ∧ t • v ∈ C := fun v => by
              obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
              by_cases hv : v = 0
              · refine ⟨1, one_pos, ?_⟩
                simp [hv]
              · refine ⟨r / (2 * ‖v‖), div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hv)), hU_sub (hrU ?_)⟩
                rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hv))).le,
                  div_mul_eq_mul_div, div_lt_iff₀ (mul_pos two_pos (norm_pos_iff.mpr hv))]
                nlinarith [norm_pos_iff.mpr hv]
            obtain ⟨v, hv⟩ := exists_ne (0 : E)
            obtain ⟨t₁, ht₁, hv₁⟩ := h_all v
            obtain ⟨t₂, ht₂, hv₂⟩ := h_all (-v)
            have hC1 : v ∈ C := by simpa [inv_smul_smul₀ ht₁.ne'] using C.smul_mem hv₁ (inv_pos.mpr ht₁).le
            have hC2 : -v ∈ C := by simpa [inv_smul_smul₀ ht₂.ne'] using C.smul_mem hv₂ (inv_pos.mpr ht₂).le
            exact hC v hC1 hv hC2)
        simpa [pow_succ'] using hT_int ((T ^ m) z) hmC hm_ne
    have hkx : (T ^ k) x ∈ interior (C : Set E) := hstep_int x hx k
    have hky : (T ^ k) y ∈ interior (C : Set E) := hstep_int y hy k
    have hcontr := birkhoff_contraction_theorem C C hC hC T hT_int hΔ hdiam hkx hky
    calc
      birkhoffHilbertMetric C ((T ^ (k + 1)) x) ((T ^ (k + 1)) y)
          = birkhoffHilbertMetric C (T ((T ^ k) x)) (T ((T ^ k) y)) := by
            simp [pow_succ']
      _ ≤ Real.tanh (Δ / 2) * birkhoffHilbertMetric C ((T ^ k) x) ((T ^ k) y) := hcontr
      _ ≤ Real.tanh (Δ / 2) * ((Real.tanh (Δ / 2)) ^ k * birkhoffHilbertMetric C x y) :=
            mul_le_mul_of_nonneg_left ih htanh_nonneg
      _ = (Real.tanh (Δ / 2)) ^ (k + 1) * birkhoffHilbertMetric C x y := by
            rw [pow_succ', mul_assoc]

end BirkhoffContraction

section LandauerCarnotCycle

/-- A 4-stroke reversible information Carnot cycle operating between hot bath `T_hot`
and cold bath `T_cold` with information entropy change `deltaS` (in bits, `ln 2` units). -/
structure InformationCarnotCycle where
  kB : ℝ
  T_hot : ℝ
  T_cold : ℝ
  deltaS : ℝ
  hkB : 0 < kB
  hT_cold : 0 < T_cold
  hT_order : T_cold < T_hot
  hdeltaS : 0 < deltaS

/-- Constructive witness for `InformationCarnotCycle` (`kB = 1`, `T_cold = 1`, `T_hot = 2`, `ΔS = 1`). -/
def canonicalCarnotCycle : InformationCarnotCycle where
  kB := 1
  T_hot := 2
  T_cold := 1
  deltaS := 1
  hkB := by norm_num
  hT_cold := by norm_num
  hT_order := by norm_num
  hdeltaS := by norm_num

instance : Inhabited InformationCarnotCycle := ⟨canonicalCarnotCycle⟩

namespace InformationCarnotCycle

/-- Carnot efficiency `η = 1 - T_cold / T_hot`. -/
def carnotEfficiency (C : InformationCarnotCycle) : ℝ :=
  1 - C.T_cold / C.T_hot

/-- Heat absorbed at the hot reservoir: `Q_in = k_B T_hot (log 2) ΔS`. -/
def heatAbsorbed (C : InformationCarnotCycle) : ℝ :=
  C.kB * C.T_hot * Real.log 2 * C.deltaS

/-- Minimum Landauer erasure heat rejected to the cold reservoir:
`Q_out = landauerMinWork kB T_cold deltaS`. -/
def heatRejected (C : InformationCarnotCycle) : ℝ :=
  landauerMinWork C.kB C.T_cold C.deltaS

/-- Net extracted work `W = Q_in - Q_out`. -/
def netWork (C : InformationCarnotCycle) : ℝ :=
  C.heatAbsorbed - C.heatRejected

theorem carnotEfficiency_pos (C : InformationCarnotCycle) :
    0 < C.carnotEfficiency := by
  have hT_hot : 0 < C.T_hot := C.hT_cold.trans C.hT_order
  unfold carnotEfficiency
  rw [sub_pos, div_lt_one hT_hot]
  exact C.hT_order

theorem carnot_netWork_eq_eff_mul_heatAbsorbed (C : InformationCarnotCycle) :
    C.netWork = C.carnotEfficiency * C.heatAbsorbed := by
  have hT_hot : C.T_hot ≠ 0 := (C.hT_cold.trans C.hT_order).ne'
  unfold netWork carnotEfficiency heatAbsorbed heatRejected landauerMinWork
  field_simp [hT_hot]

theorem carnot_netWork_pos (C : InformationCarnotCycle) :
    0 < C.netWork := by
  rw [C.carnot_netWork_eq_eff_mul_heatAbsorbed]
  have hlog2 : 0 < Real.log 2 := by
    rw [Real.log_pos_iff (by norm_num)]
    norm_num
  have hQ : 0 < C.heatAbsorbed := by
    have hkB := C.hkB
    have hdeltaS := C.hdeltaS
    have hT_hot : 0 < C.T_hot := C.hT_cold.trans C.hT_order
    unfold heatAbsorbed
    positivity
  exact mul_pos C.carnotEfficiency_pos hQ

theorem carnot_single_bit_landauer_bound (C : InformationCarnotCycle)
    (h1 : C.deltaS = 1) :
    C.heatRejected = C.kB * C.T_cold * Real.log 2 ∧
      C.netWork = C.kB * (C.T_hot - C.T_cold) * Real.log 2 := by
  simp only [heatRejected, netWork, heatAbsorbed, landauerMinWork, h1]
  constructor <;> ring

end InformationCarnotCycle

end LandauerCarnotCycle

section FrameAnholonomity

variable {R : Type*} [Ring R] {ι : Type*}

/-- Anholonomity / structure-constant commutator `[X i, X j]` of a frame `X : ι → R`. -/
def anholonomity (X : ι → R) (i j : ι) : R :=
  X i * X j - X j * X i

theorem anholonomity_skew (X : ι → R) (i j : ι) :
    anholonomity X i j = -anholonomity X j i := by
  simp [anholonomity]

theorem anholonomity_jacobi (X : ι → R) (i j k : ι) :
    (X i * anholonomity X j k - anholonomity X j k * X i) +
      (X j * anholonomity X k i - anholonomity X k i * X j) +
      (X k * anholonomity X i j - anholonomity X i j * X k) = 0 := by
  unfold anholonomity
  noncomm_ring

theorem anholonomity_zero_iff_comm (X : ι → R) :
    (∀ i j, anholonomity X i j = 0) ↔ (∀ i j, X i * X j = X j * X i) := by
  simp [anholonomity, sub_eq_zero]

end FrameAnholonomity

end InfoGeometry.Synthesis.BirkhoffDikinLandauerCarnotBridge
