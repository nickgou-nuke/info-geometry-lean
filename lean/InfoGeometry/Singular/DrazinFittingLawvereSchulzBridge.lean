/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import InfoGeometry.Algebraic.Fitting
import InfoGeometry.Singular.Drazin
import InfoGeometry.Singular.MoorePenrose
import InfoGeometry.Canonical.DrazinSpectralFittingBridge
import InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
import InfoGeometry.Singular.SchulzMoorePenroseDrazin
import InfoGeometry.Singular.SchulzNormedConvergence
import InfoGeometry.Physics.WillertonIsbellAmariDuality

set_option autoImplicit false

/-!
# Drazin Core–Nilpotent Fitting Colimit and Lawvere–Schulz Metric Convergence Bridge

Formalizes Construction 1 of the Dual Filtered-Diagram architecture, cleanly
separating the finite-step algebraic colimit/limit Fitting decomposition from
doubly-exponential metric Schulz $\omega$-chain convergence:

1. **Ascending Kernel Colimit & Descending Range Limit:**
   `algKernelColimit T := ⨆ m, (T ^ m).ker` and `algRangeLimit T := ⨅ m, (T ^ m).range`,
   their finite-step stabilization at `k` and at `2 ^ r ≥ k` (repeated squaring),
   the `IsCompl` Fitting split `V = N_∞(T) ⊕ C_∞(T)`, explicit bridging between
   `InfoGeometry.Singular.Drazin.IsDrazinInverse` and
   `InfoGeometry.Canonical.Drazin.IsDrazinInverse`, and the action of any Drazin
   inverse `D` (specialized to `drazinInverse T`) on the algebraic split.
2. **Lawvere Metric Space & Schulz $\omega$-Chain Subcategories:**
   `d_norm x y := ‖x - y‖` satisfies `WillertonIsbellAmari.isLawvereMetric` on any
   `[NormedRing R]`, `schulzIter A X₀` forms a Lawvere Cauchy $\omega$-chain with
   doubly-exponential error and step bounds, Moore–Penrose (`X₀ = α • A†`) and
   Drazin (`X₀ = α • A ^ l`) subcategories remain trapped in `(B * A, A * B)` and
   commute with `A` when `X₀` does, and an explicit $2 \times 2$ non-normal witness
   `M = !![1, 1; 0, 0]` over `ℝ` separates `M^D = M` from `M⁺` (with an explicit
   OpenGauss T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`).
3. **Two-Stage Idempotent Range-Projection Retraction:**
   `rangeRetract P X := P * X * P` annihilates `N_∞` leakage (`(1 - P) * Π(X) = 0`
   and `Π(X) * (1 - P) = 0`), forces immediate re-entry into `(D * A, A * D)` and
   the `schulzStep` basin, and satisfies exact and approximate-projector `P̃`
   perturbation bounds.
4. **Explicit Algebraic-vs-Metric Separation Theorem:**
   `algebraic_colimit_finite_vs_metric_nonterminating` jointly certifies finite-step
   algebraic stabilization versus non-terminating metric Schulz convergence.
-/

namespace InfoGeometry.Singular.DrazinFittingLawvereSchulzBridge

open InfoGeometry.Algebraic.Fitting
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.Singular.SchulzMoorePenroseDrazin
open InfoGeometry.Singular.SchulzNormedConvergence
open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
open InfoGeometry.Physics.WillertonIsbellAmari
open InfoGeometry.Canonical.DrazinSpectralFittingBridge

/-! ### Section 1: Ascending Kernel Colimit, Descending Range Limit, & Fitting Split -/

section AlgebraicColimitLimit

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Monotonicity of the ascending kernel filtration `m ↦ ker (T ^ m)`. -/
theorem kerPowChain_mono (T : Module.End K V) {m n : ℕ} (hmn : m ≤ n) :
    (T ^ m).ker ≤ (T ^ n).ker := by
  rcases Nat.exists_eq_add_of_le hmn with ⟨t, rfl⟩
  intro x hx
  simp only [LinearMap.mem_ker] at hx ⊢
  have hpow : T ^ (m + t) = T ^ t * T ^ m := by
    rw [Nat.add_comm, pow_add]
  rw [hpow]
  change (T ^ t) ((T ^ m) x) = 0
  rw [hx, map_zero]

/-- Antitonicity of the descending range filtration `m ↦ range (T ^ m)`. -/
theorem rangePowChain_anti (T : Module.End K V) {m n : ℕ} (hmn : m ≤ n) :
    (T ^ n).range ≤ (T ^ m).range := by
  rcases Nat.exists_eq_add_of_le hmn with ⟨t, rfl⟩
  intro y hy
  rcases hy with ⟨x, rfl⟩
  refine ⟨(T ^ t) x, ?_⟩
  rw [pow_add]
  rfl

/-- Algebraic kernel colimit `N_∞(T) := ⨆ m, ker (T ^ m)`. -/
noncomputable def algKernelColimit (T : Module.End K V) : Submodule K V :=
  ⨆ m : ℕ, (T ^ m).ker

/-- Algebraic range limit `C_∞(T) := ⨅ m, range (T ^ m)`. -/
noncomputable def algRangeLimit (T : Module.End K V) : Submodule K V :=
  ⨅ m : ℕ, (T ^ m).range

/-- Each finite-stage kernel embeds into the algebraic kernel colimit. -/
theorem ker_pow_le_algKernelColimit (T : Module.End K V) (m : ℕ) :
    (T ^ m).ker ≤ algKernelColimit T :=
  le_iSup (fun n : ℕ => (T ^ n).ker) m

/-- The algebraic range limit lies inside every finite-stage range. -/
theorem algRangeLimit_le_range_pow (T : Module.End K V) (m : ℕ) :
    algRangeLimit T ≤ (T ^ m).range :=
  iInf_le (fun n : ℕ => (T ^ n).range) m

/-- Finite-step stabilization of the algebraic kernel colimit at the ascent index `k`. -/
theorem algKernelColimit_eq_ker_pow {T : Module.End K V} {k : ℕ}
    (ha : AscentStabilized T k) :
    algKernelColimit T = (T ^ k).ker := by
  apply le_antisymm
  · refine iSup_le fun m => ?_
    rcases le_total m k with hmk | hkm
    · exact kerPowChain_mono T hmk
    · rw [ker_pow_eq_of_ascent_stabilized ha hkm]
  · exact ker_pow_le_algKernelColimit T k

/-- Finite-step stabilization of the algebraic kernel colimit at every `m ≥ k`. -/
theorem algKernelColimit_eq_ker_pow_of_le {T : Module.End K V} {k m : ℕ}
    (ha : AscentStabilized T k) (hkm : k ≤ m) :
    algKernelColimit T = (T ^ m).ker := by
  rw [algKernelColimit_eq_ker_pow ha, ker_pow_eq_of_ascent_stabilized ha hkm]

/-- Repeated-squaring stabilization: `N_∞(T) = ker (T ^ (2 ^ r))` for any `2 ^ r ≥ k`. -/
theorem algKernelColimit_eq_ker_two_pow {T : Module.End K V} {k r : ℕ}
    (ha : AscentStabilized T k) (hkr : k ≤ 2 ^ r) :
    algKernelColimit T = (T ^ (2 ^ r)).ker :=
  algKernelColimit_eq_ker_pow_of_le ha hkr

/-- Finite-step stabilization of the algebraic range limit at the descent index `k`. -/
theorem algRangeLimit_eq_range_pow {T : Module.End K V} {k : ℕ}
    (hd : DescentStabilized T k) :
    algRangeLimit T = (T ^ k).range := by
  apply le_antisymm
  · exact algRangeLimit_le_range_pow T k
  · refine le_iInf fun m => ?_
    rcases le_total m k with hmk | hkm
    · exact rangePowChain_anti T hmk
    · rw [range_pow_eq_of_descent_stabilized hd hkm]

/-- Finite-step stabilization of the algebraic range limit at every `m ≥ k`. -/
theorem algRangeLimit_eq_range_pow_of_le {T : Module.End K V} {k m : ℕ}
    (hd : DescentStabilized T k) (hkm : k ≤ m) :
    algRangeLimit T = (T ^ m).range := by
  rw [algRangeLimit_eq_range_pow hd, range_pow_eq_of_descent_stabilized hd hkm]

/-- Repeated-squaring stabilization: `C_∞(T) = range (T ^ (2 ^ r))` for any `2 ^ r ≥ k`. -/
theorem algRangeLimit_eq_range_two_pow {T : Module.End K V} {k r : ℕ}
    (hd : DescentStabilized T k) (hkr : k ≤ 2 ^ r) :
    algRangeLimit T = (T ^ (2 ^ r)).range :=
  algRangeLimit_eq_range_pow_of_le hd hkr

/-- Fitting complementary split between the algebraic kernel colimit and range limit:
`V = N_∞(T) ⊕ C_∞(T)`. -/
theorem isCompl_algKernelColimit_algRangeLimit {T : Module.End K V} {k : ℕ}
    (ha : AscentStabilized T k) (hd : DescentStabilized T k) :
    IsCompl (algKernelColimit T) (algRangeLimit T) := by
  rw [algKernelColimit_eq_ker_pow ha, algRangeLimit_eq_range_pow hd]
  exact isCompl_ker_pow_range_pow ha hd

end AlgebraicColimitLimit

/-! ### Explicit Bridge Between Singular.Drazin and Canonical.Drazin -/

section DrazinBridges

/-- Transport from `InfoGeometry.Singular.Drazin.IsDrazinInverse` to
`InfoGeometry.Canonical.Drazin.IsDrazinInverse`. -/
theorem singularDrazin_to_canonicalDrazin {R : Type*} [Ring R] {a d : R} {k : ℕ}
    (h : InfoGeometry.Singular.Drazin.IsDrazinInverse a d k) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse a d k :=
  InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk h.comm h.dad_eq_d h.pow_eq_pow_succ_mul.symm

/-- Transport from `InfoGeometry.Canonical.Drazin.IsDrazinInverse` to
`InfoGeometry.Singular.Drazin.IsDrazinInverse`. -/
theorem canonicalDrazin_to_singularDrazin {R : Type*} [Ring R] {a d : R} {k : ℕ}
    (h : InfoGeometry.Canonical.Drazin.IsDrazinInverse a d k) :
    InfoGeometry.Singular.Drazin.IsDrazinInverse a d k :=
  InfoGeometry.Singular.Drazin.IsDrazinInverse.mk h.idempotent h.comm h.power.symm

/-- Equivalence between `InfoGeometry.Singular.Drazin.IsDrazinInverse` and
`InfoGeometry.Canonical.Drazin.IsDrazinInverse`. -/
theorem singularDrazin_iff_canonicalDrazin {R : Type*} [Ring R] (a d : R) (k : ℕ) :
    InfoGeometry.Singular.Drazin.IsDrazinInverse a d k ↔
      InfoGeometry.Canonical.Drazin.IsDrazinInverse a d k :=
  ⟨singularDrazin_to_canonicalDrazin, canonicalDrazin_to_singularDrazin⟩

section EndomorphismSplit

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Any Drazin inverse witness of index `k` enforces kernel ascent stabilization at `k`. -/
theorem ascentStabilized_of_isDrazinInverse {T D : Module.End K V} {k : ℕ}
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse T D k) :
    AscentStabilized T k := by
  apply le_antisymm
  · exact kerPowChain_mono T (Nat.le_succ k)
  · intro v hv
    simp only [LinearMap.mem_ker] at hv ⊢
    calc
      (T ^ k) v = (T ^ (k + 1) * D) v := by rw [← hD.pow_eq_pow_succ_mul]
      _ = (D * T ^ (k + 1)) v := by
          have hcomm : Commute T D := hD.comm
          rw [(hcomm.pow_left (k + 1)).eq]
      _ = D ((T ^ (k + 1)) v) := rfl
      _ = 0 := by rw [hv, map_zero]

/-- Any Drazin inverse witness of index `k` enforces range descent stabilization at `k`. -/
theorem descentStabilized_of_isDrazinInverse {T D : Module.End K V} {k : ℕ}
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse T D k) :
    DescentStabilized T k := by
  apply le_antisymm
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    refine ⟨D x, ?_⟩
    calc
      (T ^ (k + 1)) (D x) = (T ^ (k + 1) * D) x := rfl
      _ = (T ^ k) x := by rw [← hD.pow_eq_pow_succ_mul]
  · exact rangePowChain_anti T (Nat.le_succ k)

/-- Action of a Drazin inverse `D` on the algebraic colimit/limit split `V = N_∞(T) ⊕ C_∞(T)`:
`D` annihilates `N_∞(T)`, inverts `T` on `C_∞(T)`, and `T * D` is the idempotent projector
onto `C_∞(T)` along `N_∞(T)`. -/
theorem drazin_on_algColimit_split {T D : Module.End K V} {k : ℕ}
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse T D k) :
    IsCompl (algKernelColimit T) (algRangeLimit T) ∧
      (∀ v ∈ algKernelColimit T, D v = 0) ∧
      (∀ v ∈ algRangeLimit T, D (T v) = v ∧ T (D v) = v) ∧
      (T * D) * (T * D) = T * D ∧
      (T * D).range = algRangeLimit T ∧
      (T * D).ker = algKernelColimit T := by
  have ha : AscentStabilized T k := ascentStabilized_of_isDrazinInverse hD
  have hd : DescentStabilized T k := descentStabilized_of_isDrazinInverse hD
  have hCan := singularDrazin_to_canonicalDrazin hD
  have hCompl : IsCompl (algKernelColimit T) (algRangeLimit T) :=
    isCompl_algKernelColimit_algRangeLimit ha hd
  have hAnn : ∀ v ∈ algKernelColimit T, D v = 0 := by
    intro v hv
    rw [algKernelColimit_eq_ker_pow ha] at hv
    have hv0 : (T ^ k) v = 0 := hv
    have hred : D = D ^ (k + 1) * T ^ k := drazin_pow_reduction hCan k
    calc
      D v = (D ^ (k + 1) * T ^ k) v := by rw [← hred]
      _ = (D ^ (k + 1)) ((T ^ k) v) := rfl
      _ = 0 := by rw [hv0, map_zero]
  have hInv : ∀ v ∈ algRangeLimit T, D (T v) = v ∧ T (D v) = v := by
    intro v hv
    rw [algRangeLimit_eq_range_pow hd] at hv
    rcases hv with ⟨u, rfl⟩
    have hproj : InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection T D * T ^ k = T ^ k :=
      projection_mul_power hCan (le_refl k)
    have hTD : T (D ((T ^ k) u)) = (T ^ k) u := by
      calc
        T (D ((T ^ k) u)) = (InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection T D * T ^ k) u := rfl
        _ = (T ^ k) u := by rw [hproj]
    have hDT : D (T ((T ^ k) u)) = (T ^ k) u := by
      calc
        D (T ((T ^ k) u)) = ((D * T) * T ^ k) u := rfl
        _ = ((T * D) * T ^ k) u := by rw [hD.comm]
        _ = T (D ((T ^ k) u)) := rfl
        _ = (T ^ k) u := hTD
    exact ⟨hDT, hTD⟩
  have hIdem : (T * D) * (T * D) = T * D := drazinProj_idem hD.dad_eq_d
  have hRan : (T * D).range = algRangeLimit T := by
    apply le_antisymm
    · rw [algRangeLimit_eq_range_pow hd]
      rintro y ⟨x, rfl⟩
      have hpow : T ^ (k + 1) * D ^ (k + 1) = InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection T D :=
        pow_succ_mul_pow_succ_eq_projection hCan k
      refine ⟨T ((D ^ (k + 1)) x), ?_⟩
      calc
        (T ^ k) (T ((D ^ (k + 1)) x)) = ((T ^ k * T) * D ^ (k + 1)) x := rfl
        _ = (T ^ (k + 1) * D ^ (k + 1)) x := by rw [← pow_succ]
        _ = (T * D) x := by rw [hpow]; rfl
    · intro v hv
      refine ⟨v, ?_⟩
      exact (hInv v hv).2
  have hKer : (T * D).ker = algKernelColimit T := by
    apply le_antisymm
    · rw [algKernelColimit_eq_ker_pow ha]
      intro v hv
      simp only [LinearMap.mem_ker] at hv ⊢
      have hcomp : T ^ k * InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection T D = 0 :=
        InfoGeometry.Canonical.Drazin.IsDrazinInverse.power_mul_complementaryProjection_eq_zero hCan
      have hsub : v = (1 - T * D) v := by
        calc
          v = v - (T * D) v := by rw [hv, sub_zero]
          _ = (1 - T * D) v := rfl
      calc
        (T ^ k) v = (T ^ k) ((1 - T * D) v) := by rw [← hsub]
        _ = (T ^ k * InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection T D) v := rfl
        _ = 0 := by rw [hcomp]; rfl
    · intro v hv
      simp only [LinearMap.mem_ker]
      calc
        (T * D) v = T (D v) := rfl
        _ = T 0 := by rw [hAnn v hv]
        _ = 0 := map_zero T
  exact ⟨hCompl, hAnn, hInv, hIdem, hRan, hKer⟩

/-- Finite-dimensional specialization of `drazin_on_algColimit_split` to
`InfoGeometry.Singular.Drazin.drazinInverse T` and `drazinProjector T`. -/
theorem drazinInverse_on_algColimit_split [FiniteDimensional K V] (T : Module.End K V) :
    IsCompl (algKernelColimit T) (algRangeLimit T) ∧
      (∀ v ∈ algKernelColimit T, InfoGeometry.Singular.Drazin.drazinInverse T v = 0) ∧
      (∀ v ∈ algRangeLimit T,
        InfoGeometry.Singular.Drazin.drazinInverse T (T v) = v ∧
        T (InfoGeometry.Singular.Drazin.drazinInverse T v) = v) ∧
      InfoGeometry.Singular.Drazin.drazinProjector T * InfoGeometry.Singular.Drazin.drazinProjector T =
        InfoGeometry.Singular.Drazin.drazinProjector T ∧
      (InfoGeometry.Singular.Drazin.drazinProjector T).range = algRangeLimit T ∧
      (InfoGeometry.Singular.Drazin.drazinProjector T).ker = algKernelColimit T := by
  simpa [InfoGeometry.Singular.Drazin.drazinProjector] using
    drazin_on_algColimit_split (InfoGeometry.Singular.Drazin.drazinInverse_spec T)

end EndomorphismSplit

end DrazinBridges

/-! ### Section 2: Lawvere Metric Space & Schulz ω-Chain Subcategories -/

section LawvereSchulz

/-- Norm-induced distance function `d_norm x y := ‖x - y‖` on any normed ring. -/
def d_norm {R : Type*} [NormedRing R] (x y : R) : ℝ :=
  ‖x - y‖

/-- Every `[NormedRing R]` equipped with `d_norm x y := ‖x - y‖` is a Lawvere metric
space in the sense of `WillertonIsbellAmari.isLawvereMetric`. -/
theorem normedRing_lawvereMetric {R : Type*} [NormedRing R] :
    isLawvereMetric (d_norm (R := R)) := by
  constructor
  · intro x
    simp [d_norm]
  · intro x y z
    dsimp [d_norm, costTensor]
    calc
      ‖x - z‖ = ‖(x - y) + (y - z)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _

/-- Symmetry of `d_norm`. -/
theorem d_norm_symm {R : Type*} [NormedRing R] (x y : R) :
    d_norm x y = d_norm y x :=
  norm_sub_rev x y

/-- Definitional bridge between `SchulzMoorePenroseDrazin.schulzStep` and
`NewtonSchulzClineDrazinBridge.nsStep`. -/
theorem schulzStep_eq_nsStep {R : Type*} [Ring R] (A X : R) :
    schulzStep A X = nsStep A X := rfl

/-- Exact equality between `SchulzNormedConvergence.schulzIter` and
`NewtonSchulzClineDrazinBridge.nsIter`. -/
theorem schulzIter_eq_nsIter {R : Type*} [Ring R] (A X₀ : R) :
    ∀ m : ℕ, schulzIter A X₀ m = nsIter A X₀ m
  | 0 => rfl
  | m + 1 => by
      rw [schulzIter, nsIter, schulzIter_eq_nsIter A X₀ m, schulzStep_eq_nsStep]

/-- **Lawvere-Metric Schulz ω-Chain Contraction Theorem:**
For an outer inverse `B * A * B = B` and subspace-aligned seed `X₀` with
`ε := ‖A * B - A * X₀‖ < 1`, the Schulz iterates form a Lawvere Cauchy $\omega$-chain
converging to `B` with doubly-exponential target distance and step bounds. -/
theorem schulz_lawvere_chain_contraction {R : Type*} [NormedRing R] {A B X₀ : R}
    (hB : B * A * B = B) (h_left : B * A * X₀ = X₀) (h_right : X₀ * A * B = X₀)
    (h_contr : ‖A * B - A * X₀‖ < 1) :
    let ε : ℝ := ‖A * B - A * X₀‖
    (∀ m : ℕ, d_norm B (schulzIter A X₀ m) ≤ ‖B‖ * ε ^ (2 ^ m)) ∧
    (∀ m : ℕ,
      d_norm (schulzIter A X₀ (m + 1)) (schulzIter A X₀ m) ≤
        ‖B‖ * (ε ^ (2 ^ m) + ε ^ (2 ^ (m + 1)))) ∧
    CauchySeq (schulzIter A X₀) ∧
    Filter.Tendsto (schulzIter A X₀) Filter.atTop (nhds B) := by
  intro ε
  have hBound : ∀ m : ℕ, d_norm B (schulzIter A X₀ m) ≤ ‖B‖ * ε ^ (2 ^ m) := fun m =>
    schulzIter_norm_error_le hB h_left h_right m
  have hStep : ∀ m : ℕ,
      d_norm (schulzIter A X₀ (m + 1)) (schulzIter A X₀ m) ≤
        ‖B‖ * (ε ^ (2 ^ m) + ε ^ (2 ^ (m + 1))) := by
    intro m
    have htri : d_norm (schulzIter A X₀ (m + 1)) (schulzIter A X₀ m) ≤
        costTensor (d_norm (schulzIter A X₀ (m + 1)) B) (d_norm B (schulzIter A X₀ m)) :=
      (normedRing_lawvereMetric (R := R)).2 (schulzIter A X₀ (m + 1)) B (schulzIter A X₀ m)
    have h1 : d_norm (schulzIter A X₀ (m + 1)) B ≤ ‖B‖ * ε ^ (2 ^ (m + 1)) := by
      rw [d_norm_symm]
      exact hBound (m + 1)
    have h2 : d_norm B (schulzIter A X₀ m) ≤ ‖B‖ * ε ^ (2 ^ m) := hBound m
    calc
      d_norm (schulzIter A X₀ (m + 1)) (schulzIter A X₀ m)
          ≤ d_norm (schulzIter A X₀ (m + 1)) B + d_norm B (schulzIter A X₀ m) := htri
      _ ≤ ‖B‖ * ε ^ (2 ^ (m + 1)) + ‖B‖ * ε ^ (2 ^ m) := add_le_add h1 h2
      _ = ‖B‖ * (ε ^ (2 ^ m) + ε ^ (2 ^ (m + 1))) := by ring
  have hTendsto : Filter.Tendsto (schulzIter A X₀) Filter.atTop (nhds B) :=
    schulzIter_tendsto_outerInv hB h_left h_right h_contr
  exact ⟨hBound, hStep, hTendsto.cauchySeq, hTendsto⟩

/-- **Moore–Penrose Subcategory Trapping:**
Seeds of the form `X₀ = α • star A` remain trapped in the `(B * A, A * B)` subcategory
for all Schulz iterations, and converge to `B = A⁺` when `‖A * B - A * (α • star A)‖ < 1`. -/
theorem moorePenrose_subcategory_trapping {R : Type*} [NormedRing R] [StarRing R]
    [NormedAlgebra ℝ R] {A B : R} (hMP : IsMoorePenroseInverse A B) (α : ℝ) :
    let X₀ : R := α • star A
    B * A * X₀ = X₀ ∧ X₀ * A * B = X₀ ∧
    (∀ m : ℕ,
      B * A * schulzIter A X₀ m = schulzIter A X₀ m ∧
      schulzIter A X₀ m * A * B = schulzIter A X₀ m) ∧
    (‖A * B - A * X₀‖ < 1 → Filter.Tendsto (schulzIter A X₀) Filter.atTop (nhds B)) := by
  intro X₀
  have hsubStar := moorePenrose_star_in_subspace hMP
  have h_left : B * A * X₀ = X₀ := by
    dsimp [X₀]
    rw [Algebra.mul_smul_comm, hsubStar.1]
  have h_right : X₀ * A * B = X₀ := by
    dsimp [X₀]
    rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hsubStar.2]
  refine ⟨h_left, h_right, schulzIter_preserves_subspace hMP.2.1 h_left h_right, ?_⟩
  intro h_contr
  exact schulzIter_tendsto_moorePenrose hMP h_left h_right h_contr

/-- **Fitting-Core Drazin Subcategory Trapping:**
Seeds of the form `X₀ = α • A ^ l` with `k ≤ l` commute with `A` for all Schulz iterations,
remain trapped in the `(D * A, A * D)` subcategory, and converge to `D = A^D` whenever
`‖A * D - A * (α • A ^ l)‖ < 1`. -/
theorem drazin_subcategory_trapping {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {A D : R} {k l : ℕ} (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse A D k)
    (hkl : k ≤ l) (α : ℝ) :
    let X₀ : R := α • A ^ l
    (∀ m : ℕ, A * schulzIter A X₀ m = schulzIter A X₀ m * A) ∧
    D * A * X₀ = X₀ ∧ X₀ * A * D = X₀ ∧
    (∀ m : ℕ,
      D * A * schulzIter A X₀ m = schulzIter A X₀ m ∧
      schulzIter A X₀ m * A * D = schulzIter A X₀ m) ∧
    (‖A * D - A * X₀‖ < 1 → Filter.Tendsto (schulzIter A X₀) Filter.atTop (nhds D)) := by
  intro X₀
  have hCan := singularDrazin_to_canonicalDrazin hD
  have hproj : A * D * A ^ l = A ^ l := projection_mul_power hCan hkl
  have hcommX₀ : A * X₀ = X₀ * A := by
    dsimp [X₀]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← pow_succ', ← pow_succ]
  have hcommIter : ∀ m : ℕ, A * schulzIter A X₀ m = schulzIter A X₀ m * A := by
    intro m
    rw [schulzIter_eq_nsIter]
    exact nsIter_preserves_comm hcommX₀ m
  have h_left : D * A * X₀ = X₀ := by
    dsimp [X₀]
    rw [Algebra.mul_smul_comm, ← hD.comm, hproj]
  have h_right : X₀ * A * D = X₀ := by
    dsimp [X₀]
    have hcommAD_pow : (A ^ l) * (A * D) = (A * D) * (A ^ l) := by
      have hcomm1 : A * (A * D) = (A * D) * A :=
        InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection_comm_self hCan |>.symm
      exact (Commute.pow_left hcomm1 l).eq
    calc
      (α • A ^ l) * A * D = α • (A ^ l * (A * D)) := by
            rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_assoc]
      _ = α • ((A * D) * A ^ l) := by rw [hcommAD_pow]
      _ = α • A ^ l := by rw [hproj]
  refine ⟨hcommIter, h_left, h_right, schulzIter_preserves_subspace hD.dad_eq_d h_left h_right, ?_⟩
  intro h_contr
  exact schulzIter_tendsto_drazin hD h_left h_right h_contr

end LawvereSchulz

/-! ### Explicit 2×2 Non-Normal MP vs Drazin Witness (with OpenGauss T16 Witness) -/

section NonNormalWitness2x2

/-- Non-normal index-1 witness matrix `M = !![1, 1; 0, 0]` over `ℝ`. -/
def witnessMatM : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]

/-- Moore–Penrose pseudoinverse `M⁺ = (1/2) !![1, 0; 1, 0]` of `witnessMatM`. -/
noncomputable def witnessMatM_MP : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 0; (1 / 2 : ℝ), 0]

/-- Explicit OpenGauss T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem matrix2_real_noncomm_witness :
    witnessMatM * witnessMatM_MP ≠ witnessMatM_MP * witnessMatM := by
  intro h
  have h00 : (witnessMatM * witnessMatM_MP) 0 0 = (witnessMatM_MP * witnessMatM) 0 0 :=
    congrFun (congrFun h 0) 0
  simp only [witnessMatM, witnessMatM_MP, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
  norm_num at h00

/-- `witnessMatM` is idempotent: `M * M = M`. -/
theorem witnessMatM_idempotent : witnessMatM * witnessMatM = witnessMatM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessMatM, Matrix.mul_apply, Fin.sum_univ_two]

/-- `witnessMatM` is non-normal: `M * M† ≠ M† * M`. -/
theorem witnessMatM_not_normal :
    witnessMatM * star witnessMatM ≠ star witnessMatM * witnessMatM := by
  intro h
  have h00 : (witnessMatM * star witnessMatM) 0 0 = (star witnessMatM * witnessMatM) 0 0 :=
    congrFun (congrFun h 0) 0
  simp only [witnessMatM, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial] at h00
  norm_num at h00

/-- `witnessMatM` is its own index-1 Drazin inverse (`M^D = M`). -/
theorem witnessMatM_drazin :
    InfoGeometry.Singular.Drazin.IsDrazinInverse witnessMatM witnessMatM 1 :=
  InfoGeometry.Singular.Drazin.IsDrazinInverse.of_idempotent witnessMatM_idempotent

/-- `witnessMatM_MP` is the exact Moore–Penrose pseudoinverse of `witnessMatM`. -/
theorem witnessMatM_moorePenrose :
    IsMoorePenroseInverse witnessMatM witnessMatM_MP := by
  refine IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessMatM, witnessMatM_MP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessMatM, witnessMatM_MP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessMatM, witnessMatM_MP, Matrix.mul_apply, Matrix.star_apply,
        Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessMatM, witnessMatM_MP, Matrix.mul_apply, Matrix.star_apply,
        Fin.sum_univ_two]

/-- Strict separation of the Drazin inverse and Moore–Penrose pseudoinverse on `witnessMatM`. -/
theorem witnessMatM_drazin_ne_moorePenrose : witnessMatM ≠ witnessMatM_MP := by
  intro h
  have h01 : witnessMatM 0 1 = witnessMatM_MP 0 1 := congrFun (congrFun h 0) 1
  simp [witnessMatM, witnessMatM_MP] at h01

/-- Non-vanishing chiral anomaly `[P_MP, P_D] ≠ 0` on `witnessMatM`. -/
theorem witnessMatM_chiralAnomaly_ne_zero :
    InfoGeometry.Singular.Drazin.ChiralAnomaly
      witnessMatM witnessMatM_MP witnessMatM 1
      witnessMatM_moorePenrose witnessMatM_drazin ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [InfoGeometry.Singular.Drazin.ChiralAnomaly,
    InfoGeometry.Singular.MoorePenrose.MP_Projector,
    InfoGeometry.Singular.Drazin.Drazin_Projector,
    witnessMatM, witnessMatM_MP] at h01

end NonNormalWitness2x2

/-! ### Section 3: Two-Stage Idempotent Range-Projection Retraction -/

section RangeProjectionRetraction

/-- Two-stage idempotent range-projection retraction `Π_P(X) := P * X * P`. -/
def rangeRetract {R : Type*} [Ring R] (P X : R) : R :=
  P * X * P

/-- Exact algebraic leakage annihilation: for any idempotent `P * P = P`,
both `(1 - P) * Π_P(X) = 0` and `Π_P(X) * (1 - P) = 0`. -/
theorem rangeRetract_annihilates_leakage {R : Type*} [Ring R] {P : R}
    (hP : P * P = P) (X : R) :
    (1 - P) * rangeRetract P X = 0 ∧ rangeRetract P X * (1 - P) = 0 := by
  unfold rangeRetract
  constructor
  · calc
      (1 - P) * (P * X * P) = (P - P * P) * X * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self, zero_mul, zero_mul]
  · calc
      (P * X * P) * (1 - P) = P * X * (P - P * P) := by noncomm_ring
      _ = 0 := by rw [hP, sub_self, mul_zero]

/-- Subspace re-entry: retracting any leaked matrix `X̃` by `P = A * D` returns it to
`(D * A, A * D)`, places `schulzStep A (rangeRetract (A * D) X̃)` inside `(D * A, A * D)`,
and guarantees Schulz convergence to `D` whenever `‖A * D - A * rangeRetract (A * D) X̃‖ < 1`. -/
theorem rangeRetract_subspace_reentry {R : Type*} [NormedRing R] {A D : R} {k : ℕ}
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse A D k) (X : R) :
    let P := A * D
    D * A * rangeRetract P X = rangeRetract P X ∧
    rangeRetract P X * A * D = rangeRetract P X ∧
    D * A * schulzStep A (rangeRetract P X) = schulzStep A (rangeRetract P X) ∧
    schulzStep A (rangeRetract P X) * A * D = schulzStep A (rangeRetract P X) ∧
    (‖A * D - A * rangeRetract P X‖ < 1 →
      Filter.Tendsto (schulzIter A (rangeRetract P X)) Filter.atTop (nhds D)) := by
  intro P
  have hP : P * P = P := InfoGeometry.Singular.Drazin.drazin_projector_idempotent' hD
  have h_left : D * A * rangeRetract P X = rangeRetract P X := by
    dsimp [P, rangeRetract]
    calc
      D * A * (A * D * X * (A * D)) = ((A * D) * (A * D)) * X * (A * D) := by
            rw [← hD.comm]; noncomm_ring
      _ = A * D * X * (A * D) := by rw [show (A * D) * (A * D) = A * D from hP]
  have h_right : rangeRetract P X * A * D = rangeRetract P X := by
    dsimp [P, rangeRetract]
    calc
      A * D * X * (A * D) * A * D = A * D * X * ((A * D) * (A * D)) := by noncomm_ring
      _ = A * D * X * (A * D) := by rw [show (A * D) * (A * D) = A * D from hP]
  have hstep := schulzStep_preserves_subspace h_left h_right
  refine ⟨h_left, h_right, hstep.1, hstep.2, ?_⟩
  intro h_contr
  exact schulzIter_tendsto_drazin hD h_left h_right h_contr

/-- Exact algebraic error factorization for `rangeRetract` when `P * D * P = D`. -/
theorem rangeRetract_sub_eq {R : Type*} [Ring R] {P D : R}
    (hPDP : P * D * P = D) (X : R) :
    rangeRetract P X - D = P * (X - D) * P := by
  unfold rangeRetract
  calc
    P * X * P - D = P * X * P - P * D * P := by rw [hPDP]
    _ = P * (X - D) * P := by noncomm_ring

/-- For any Drazin inverse `D` of `A`, the spectral projector `P = A * D` satisfies
`P * D * P = D`. -/
theorem drazin_proj_sandwich {R : Type*} [Ring R] {A D : R} {k : ℕ}
    (hD : InfoGeometry.Singular.Drazin.IsDrazinInverse A D k) :
    (A * D) * D * (A * D) = D := by
  calc
    (A * D) * D * (A * D) = (D * A) * D * (A * D) := by rw [hD.comm]
    _ = (D * A * D) * (A * D) := rfl
    _ = D * (A * D) := by rw [hD.dad_eq_d]
    _ = (D * A) * D := by noncomm_ring
    _ = D := hD.dad_eq_d

/-- Norm error bound for exact range-projection retraction:
`‖rangeRetract P X - D‖ ≤ ‖P‖ ^ 2 * ‖X - D‖` whenever `P * D * P = D`. -/
theorem rangeRetract_error_bound {R : Type*} [NormedRing R] {P D : R}
    (hPDP : P * D * P = D) (X : R) :
    ‖rangeRetract P X - D‖ ≤ ‖P‖ ^ 2 * ‖X - D‖ := by
  rw [rangeRetract_sub_eq hPDP X]
  calc
    ‖P * (X - D) * P‖ ≤ ‖P * (X - D)‖ * ‖P‖ := norm_mul_le _ _
    _ ≤ (‖P‖ * ‖X - D‖) * ‖P‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg P)
    _ = ‖P‖ ^ 2 * ‖X - D‖ := by ring

/-- Algebraic perturbation decomposition for an approximate projector `P_tilde`. -/
theorem rangeRetract_approx_sub_eq {R : Type*} [Ring R] (P_tilde P X : R) :
    rangeRetract P_tilde X - rangeRetract P X =
      (P_tilde - P) * X * P_tilde + P * X * (P_tilde - P) := by
  unfold rangeRetract
  noncomm_ring

/-- Norm perturbation bound for retracting `X` by an approximate projector `P_tilde`
satisfying `‖P_tilde - P‖ ≤ η`. -/
theorem rangeRetract_approx_perturbation_bound {R : Type*} [NormedRing R]
    {P_tilde P : R} {η : ℝ} (hη : ‖P_tilde - P‖ ≤ η) (X : R) :
    ‖rangeRetract P_tilde X - rangeRetract P X‖ ≤ η * ‖X‖ * (2 * ‖P‖ + η) := by
  rw [rangeRetract_approx_sub_eq P_tilde P X]
  have hP_tilde : ‖P_tilde‖ ≤ ‖P‖ + η := by
    have hle : ‖P_tilde‖ ≤ ‖P‖ + ‖P_tilde - P‖ := by
      calc
        ‖P_tilde‖ = ‖P + (P_tilde - P)‖ := by rw [add_sub_cancel]
        _ ≤ ‖P‖ + ‖P_tilde - P‖ := norm_add_le _ _
    linarith
  have hη_nonneg : 0 ≤ η := le_trans (norm_nonneg _) hη
  have hsum : ‖P_tilde‖ + ‖P‖ ≤ 2 * ‖P‖ + η := by linarith
  have hterm1 : ‖(P_tilde - P) * X * P_tilde‖ ≤ ‖P_tilde - P‖ * ‖X‖ * ‖P_tilde‖ := by
    calc
      ‖(P_tilde - P) * X * P_tilde‖ ≤ ‖(P_tilde - P) * X‖ * ‖P_tilde‖ := norm_mul_le _ _
      _ ≤ (‖P_tilde - P‖ * ‖X‖) * ‖P_tilde‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg P_tilde)
  have hterm2 : ‖P * X * (P_tilde - P)‖ ≤ ‖P‖ * ‖X‖ * ‖P_tilde - P‖ := by
    calc
      ‖P * X * (P_tilde - P)‖ ≤ ‖P * X‖ * ‖P_tilde - P‖ := norm_mul_le _ _
      _ ≤ (‖P‖ * ‖X‖) * ‖P_tilde - P‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
  have h_mid :
      ‖P_tilde - P‖ * ‖X‖ * ‖P_tilde‖ + ‖P‖ * ‖X‖ * ‖P_tilde - P‖ =
        ‖P_tilde - P‖ * ‖X‖ * (‖P_tilde‖ + ‖P‖) := by ring
  have h_step1 :
      ‖P_tilde - P‖ * ‖X‖ * (‖P_tilde‖ + ‖P‖) ≤ η * ‖X‖ * (‖P_tilde‖ + ‖P‖) := by
    refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (norm_nonneg P_tilde) (norm_nonneg P))
    exact mul_le_mul_of_nonneg_right hη (norm_nonneg X)
  have h_step2 :
      η * ‖X‖ * (‖P_tilde‖ + ‖P‖) ≤ η * ‖X‖ * (2 * ‖P‖ + η) :=
    mul_le_mul_of_nonneg_left hsum (mul_nonneg hη_nonneg (norm_nonneg X))
  calc
    ‖(P_tilde - P) * X * P_tilde + P * X * (P_tilde - P)‖
        ≤ ‖(P_tilde - P) * X * P_tilde‖ + ‖P * X * (P_tilde - P)‖ := norm_add_le _ _
    _ ≤ ‖P_tilde - P‖ * ‖X‖ * ‖P_tilde‖ + ‖P‖ * ‖X‖ * ‖P_tilde - P‖ :=
          add_le_add hterm1 hterm2
    _ = ‖P_tilde - P‖ * ‖X‖ * (‖P_tilde‖ + ‖P‖) := h_mid
    _ ≤ η * ‖X‖ * (‖P_tilde‖ + ‖P‖) := h_step1
    _ ≤ η * ‖X‖ * (2 * ‖P‖ + η) := h_step2

/-- Combined error bound for retracting `X` using an approximate projector `P_tilde`
(`‖P_tilde - P‖ ≤ η`) when `P * D * P = D`. -/
theorem rangeRetract_approx_error_bound {R : Type*} [NormedRing R]
    {P_tilde P D : R} {η : ℝ} (hPDP : P * D * P = D) (hη : ‖P_tilde - P‖ ≤ η) (X : R) :
    ‖rangeRetract P_tilde X - D‖ ≤ ‖P‖ ^ 2 * ‖X - D‖ + η * ‖X‖ * (2 * ‖P‖ + η) := by
  have hsplit : rangeRetract P_tilde X - D =
      (rangeRetract P_tilde X - rangeRetract P X) + (rangeRetract P X - D) := by
    abel
  calc
    ‖rangeRetract P_tilde X - D‖
        = ‖(rangeRetract P_tilde X - rangeRetract P X) + (rangeRetract P X - D)‖ := by
            rw [hsplit]
    _ ≤ ‖rangeRetract P_tilde X - rangeRetract P X‖ + ‖rangeRetract P X - D‖ :=
          norm_add_le _ _
    _ ≤ η * ‖X‖ * (2 * ‖P‖ + η) + ‖P‖ ^ 2 * ‖X - D‖ :=
          add_le_add (rangeRetract_approx_perturbation_bound hη X)
            (rangeRetract_error_bound hPDP X)
    _ = ‖P‖ ^ 2 * ‖X - D‖ + η * ‖X‖ * (2 * ‖P‖ + η) := by ring

end RangeProjectionRetraction

/-! ### Section 4: Explicit Algebraic-Colimit vs Metric-Limit Separation Theorem -/

section AlgebraicVsMetricSeparation

/-- **Explicit Separation Theorem (Algebraic Colimit vs Metric Cauchy Limit):**
Jointly certifies:
1. Finite-step stabilization of the algebraic kernel colimit `N_∞(T)` and range limit
   `C_∞(T)` at index `k` (and at every `m ≥ k`, including repeated-squaring power `2 ^ k ≥ k`)
   yielding `V = N_∞(T) ⊕ C_∞(T)`; versus
2. Non-terminating metric Schulz $\omega$-chain convergence `schulzIter A X₀ → B` while
   `schulzIter A X₀ m ≠ B` for every finite step `m ∈ ℕ`. -/
theorem algebraic_colimit_finite_vs_metric_nonterminating
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {T : Module.End K V} {k : ℕ}
    (ha : AscentStabilized T k) (hd : DescentStabilized T k)
    {R : Type*} [NormedRing R] {A B X₀ : R}
    (hB : B * A * B = B) (h_left : B * A * X₀ = X₀) (h_right : X₀ * A * B = X₀)
    (h_contr : ‖A * B - A * X₀‖ < 1)
    (h_nonterm : ∀ m : ℕ, B * (A * B - A * X₀) ^ (2 ^ m) ≠ 0) :
    (IsCompl (algKernelColimit T) (algRangeLimit T) ∧
      (∀ m : ℕ, k ≤ m → (T ^ m).ker = algKernelColimit T ∧ (T ^ m).range = algRangeLimit T) ∧
      (∃ r : ℕ, k ≤ 2 ^ r ∧
        (T ^ (2 ^ r)).ker = algKernelColimit T ∧ (T ^ (2 ^ r)).range = algRangeLimit T)) ∧
    (Filter.Tendsto (schulzIter A X₀) Filter.atTop (nhds B) ∧
      (∀ m : ℕ, schulzIter A X₀ m ≠ B)) := by
  refine ⟨⟨isCompl_algKernelColimit_algRangeLimit ha hd, ?_, ?_⟩, ?_, ?_⟩
  · intro m hm
    exact ⟨(algKernelColimit_eq_ker_pow_of_le ha hm).symm,
      (algRangeLimit_eq_range_pow_of_le hd hm).symm⟩
  · refine ⟨k, ?_, ?_, ?_⟩
    · exact Nat.le_of_lt Nat.lt_two_pow_self
    · exact (algKernelColimit_eq_ker_two_pow ha (Nat.le_of_lt Nat.lt_two_pow_self)).symm
    · exact (algRangeLimit_eq_range_two_pow hd (Nat.le_of_lt Nat.lt_two_pow_self)).symm
  · exact schulzIter_tendsto_outerInv hB h_left h_right h_contr
  · intro m hm_eq
    have herr := schulzIter_error_eq_mul_pow hB h_left h_right m
    rw [hm_eq, sub_self] at herr
    exact h_nonterm m herr.symm

/-- Concrete inhabited witness certifying non-vacuity of
`algebraic_colimit_finite_vs_metric_nonterminating`:
on `T = (1 : Module.End ℝ ℝ)` the algebraic colimit stabilizes at `k = 0`, whereas on
`R = ℝ` with `A = 1`, `B = 1`, `X₀ = 1 / 2`, the Schulz $\omega$-chain converges to `1`
without terminating at any finite `m ∈ ℕ`. -/
theorem algebraic_vs_metric_concrete_separation_witness :
    let T : Module.End ℝ ℝ := 1
    let X₀ : ℝ := 1 / 2
    (IsCompl (algKernelColimit T) (algRangeLimit T) ∧
      (∀ m : ℕ, (T ^ m).ker = algKernelColimit T ∧ (T ^ m).range = algRangeLimit T)) ∧
    (Filter.Tendsto (schulzIter (1 : ℝ) X₀) Filter.atTop (nhds (1 : ℝ)) ∧
      (∀ m : ℕ, schulzIter (1 : ℝ) X₀ m ≠ (1 : ℝ))) := by
  intro T X₀
  have hD : InfoGeometry.Singular.Drazin.IsDrazinInverse T T 0 :=
    InfoGeometry.Singular.Drazin.IsDrazinInverse.mk (by simp [T]) rfl (by simp [T])
  have ha : AscentStabilized T 0 := ascentStabilized_of_isDrazinInverse hD
  have hd : DescentStabilized T 0 := descentStabilized_of_isDrazinInverse hD
  have hB : (1 : ℝ) * 1 * 1 = 1 := by norm_num
  have h_left : (1 : ℝ) * 1 * X₀ = X₀ := by ring
  have h_right : X₀ * 1 * 1 = X₀ := by ring
  have h_contr : ‖(1 : ℝ) * 1 - 1 * X₀‖ < 1 := by
    dsimp [X₀]
    norm_num
  have h_nonterm : ∀ m : ℕ, (1 : ℝ) * (1 * 1 - 1 * X₀) ^ (2 ^ m) ≠ 0 := by
    intro m
    have hval : (1 : ℝ) * (1 * 1 - 1 * X₀) ^ (2 ^ m) = (1 / 2 : ℝ) ^ (2 ^ m) := by
      dsimp [X₀]
      norm_num
    rw [hval]
    positivity
  have hsep := algebraic_colimit_finite_vs_metric_nonterminating
    ha hd hB h_left h_right h_contr h_nonterm
  refine ⟨⟨hsep.1.1, fun m => hsep.1.2.1 m (Nat.zero_le m)⟩, hsep.2⟩

end AlgebraicVsMetricSeparation

end InfoGeometry.Singular.DrazinFittingLawvereSchulzBridge
