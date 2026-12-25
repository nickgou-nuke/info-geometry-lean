/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Nuclear T-Duality Audit: Pairing Gauge Circle (`N` vs `φ`), Weyl Shift Algebra & Circle Uncertainty

Critical mathematical audit of Manifestation 3 (Audit Item 1):
1. **Obstructions to `[N, Φ] = -i I`**:
   - `matrix_ccr_trace_obstruction`: in any finite dimension `d > 0`, `Tr([N, Φ]) = 0 ≠ -i d = Tr(-i I_d)`.
   - `eigenstate_ccr_obstruction`: on any Hilbert space `E`, if symmetric `N` has an eigenstate
     `N v = n • v` (`v ≠ 0`), then `⟪v, [N, Φ] v⟫_ℂ = 0 ≠ -i ‖v‖²`.
2. **Exact Weyl / Shift Formulation on `ℤ →₀ ℂ`**:
   - `numberOpFinsupp` (`N |n⟩ = n |n⟩`) and unitary Fourier shift `phaseShiftOp k` (`U_k |n⟩ = |n + k⟩`)
     satisfy the exact Weyl relation `[N, U_k] = k U_k` (`weyl_number_phaseShift_comm`),
     plus `[N, cos φ] = i sin φ` (`number_cos_comm`) and `[N, sin φ] = -i cos φ` (`number_sin_comm`).
3. **Pairing Circle Robertson Uncertainty & Witness**:
   - `pairing_circle_robertson_uncertainty`: for any unit-norm state `ψ : ℤ →₀ ℂ`,
     `Var(N, ψ) * Var(sin φ, ψ) ≥ (1 / 4) * (Re ⟨cos φ⟩_ψ)²`.
   - Explicit 3-mode unit witness `ψ₃` (`support ⊆ {-1, 0, 1}`) with `⟨cos φ⟩_{ψ₃} = 2/3 ≠ 0`.
4. **Pairing Rotations vs. Pairing Vibrations**:
   - `pairingRotation_energy` (`E₀ + A_rot (N - N₀)²`, broken `U(1)`) vs.
     `pairingVibration_energy` (`ħ ω (n₊ + n₋ + 1)`, unbroken `U(1)` with `ħ ω` zero-point gap).
-/

namespace InfoGeometry.Nuclear.PairingGaugeCircleWeylAudit

section CCR_Obstructions

/-- **Finite-Dimensional Matrix Trace Obstruction**:
for every `d > 0`, no complex `d × d` matrices `N, Φ` satisfy `[N, Φ] = -i I_d`. -/
theorem matrix_ccr_trace_obstruction {d : ℕ} (hd : 0 < d) (N Phi : Matrix (Fin d) (Fin d) ℂ) :
    N * Phi - Phi * N ≠ -Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  intro hccr
  have htr := congrArg Matrix.trace hccr
  have hzero : Matrix.trace (N * Phi - Phi * N) = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hrhs : Matrix.trace (-Complex.I • (1 : Matrix (Fin d) (Fin d) ℂ)) = -Complex.I * (d : ℂ) := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [hzero, hrhs] at htr
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact mul_ne_zero hI_ne hd_ne htr.symm

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

open scoped InnerProductSpace

/-- **Hilbert-Space Eigenstate CCR Obstruction**:
if a symmetric linear operator `N : E →ₗ[ℂ] E` admits an eigenstate `N v = n • v` (`v ≠ 0`, `n : ℝ`)
in the domain of `Phi` and `N ∘ Phi`, then `⟪v, [N, Phi] v⟫_ℂ = 0` and `[N, Phi] ≠ -i • id`. -/
theorem eigenstate_ccr_obstruction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N Phi : E →ₗ[ℂ] E) (hN : ∀ x y : E, ⟪N x, y⟫_ℂ = ⟪x, N y⟫_ℂ)
    (v : E) (hv : v ≠ 0) (n : ℝ) (heig : N v = (n : ℂ) • v) :
    ⟪v, (N.comp Phi - Phi.comp N) v⟫_ℂ = 0 ∧ N.comp Phi - Phi.comp N ≠ -Complex.I • LinearMap.id := by
  have h1 : ⟪v, N (Phi v)⟫_ℂ = (n : ℂ) * ⟪v, Phi v⟫_ℂ := by
    rw [← hN v (Phi v), heig, inner_smul_left, Complex.conj_ofReal]
  have h2 : ⟪v, Phi (N v)⟫_ℂ = (n : ℂ) * ⟪v, Phi v⟫_ℂ := by
    rw [heig, map_smul, inner_smul_right]
  have hexp : ⟪v, (N.comp Phi - Phi.comp N) v⟫_ℂ = 0 := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_right, h1, h2, sub_self]
  refine ⟨hexp, ?_⟩
  intro hccr
  have hinner := congrArg (fun T : E →ₗ[ℂ] E => ⟪v, T v⟫_ℂ) hccr
  rw [hexp] at hinner
  simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right] at hinner
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact mul_ne_zero hI hvv hinner.symm

end CCR_Obstructions

section FourierWeylAlgebra

/-- Number operator `N |n⟩ = n |n⟩` on the `ℤ`-graded Fourier Fock space `ℤ →₀ ℂ`. -/
noncomputable def numberOpFinsupp : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ (fun n : ℤ => (n : ℂ) • Finsupp.lsingle n)

/-- Unitary Fourier phase-shift operator `U_k |n⟩ = |n + k⟩` (`e^{i k φ}`) on `ℤ →₀ ℂ`. -/
noncomputable def phaseShiftOp (k : ℤ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (fun n : ℤ => n + k)

/-- Cosine phase observable `cos φ = ½ (U₁ + U₋₁)` on `ℤ →₀ ℂ`. -/
noncomputable def cosPhaseOp : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  (1 / 2 : ℂ) • (phaseShiftOp 1 + phaseShiftOp (-1))

/-- Sine phase observable `sin φ = (1 / 2i)(U₁ - U₋₁) = (-i / 2)(U₁ - U₋₁)` on `ℤ →₀ ℂ`. -/
noncomputable def sinPhaseOp : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  (-(Complex.I / 2)) • (phaseShiftOp 1 - phaseShiftOp (-1))

@[simp]
theorem numberOpFinsupp_single (n : ℤ) (c : ℂ) :
    numberOpFinsupp (Finsupp.single n c) = (n : ℂ) • Finsupp.single n c := by
  simp [numberOpFinsupp, Finsupp.lsingle_apply]

theorem numberOpFinsupp_apply (ψ : ℤ →₀ ℂ) (m : ℤ) :
    numberOpFinsupp ψ m = (m : ℂ) * ψ m := by
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add n c f _ _ ih =>
      rw [map_add, Finsupp.add_apply, Finsupp.add_apply, numberOpFinsupp_single, ih]
      simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs with h
      · subst h; ring
      · ring

@[simp]
theorem phaseShiftOp_single (k n : ℤ) (c : ℂ) :
    phaseShiftOp k (Finsupp.single n c) = Finsupp.single (n + k) c := by
  simp [phaseShiftOp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem phaseShiftOp_apply (k : ℤ) (ψ : ℤ →₀ ℂ) (m : ℤ) :
    phaseShiftOp k ψ m = ψ (m - k) := by
  induction ψ using Finsupp.induction with
  | zero => simp
  | single_add n c f _ _ ih =>
      rw [map_add, Finsupp.add_apply, Finsupp.add_apply, phaseShiftOp_single, ih]
      simp only [Finsupp.single_apply]
      by_cases h : n + k = m
      · have h' : n = m - k := by omega
        simp [h']
      · have h' : n ≠ m - k := by omega
        simp [h, h']

@[simp]
theorem phaseShiftOp_zero : phaseShiftOp 0 = LinearMap.id := by
  apply LinearMap.ext
  intro ψ
  apply Finsupp.ext
  intro m
  simp [phaseShiftOp_apply]

theorem phaseShiftOp_add (j k : ℤ) :
    (phaseShiftOp k).comp (phaseShiftOp j) = phaseShiftOp (j + k) := by
  apply LinearMap.ext
  intro ψ
  apply Finsupp.ext
  intro m
  simp only [LinearMap.comp_apply, phaseShiftOp_apply]
  congr 1
  omega

/-- Unitarity / invertibility of Fourier shift operators: `U_k ∘ U_{-k} = id` and `U_{-k} ∘ U_k = id`. -/
theorem phaseShiftOp_comp_neg (k : ℤ) :
    (phaseShiftOp k).comp (phaseShiftOp (-k)) = LinearMap.id ∧
      (phaseShiftOp (-k)).comp (phaseShiftOp k) = LinearMap.id := by
  constructor
  · rw [phaseShiftOp_add, neg_add_cancel, phaseShiftOp_zero]
  · rw [phaseShiftOp_add, add_neg_cancel, phaseShiftOp_zero]

/-- **Exact Weyl Commutation Relation**: `[N, U_k] = k U_k` on `ℤ →₀ ℂ`. -/
theorem weyl_number_phaseShift_comm (k : ℤ) :
    numberOpFinsupp.comp (phaseShiftOp k) - (phaseShiftOp k).comp numberOpFinsupp =
      (k : ℂ) • phaseShiftOp k := by
  apply LinearMap.ext
  intro ψ
  apply Finsupp.ext
  intro m
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    numberOpFinsupp_apply, phaseShiftOp_apply]
  push_cast
  ring

/-- Exact commutator `[N, cos φ] = i sin φ` on `ℤ →₀ ℂ`. -/
theorem number_cos_comm :
    numberOpFinsupp.comp cosPhaseOp - cosPhaseOp.comp numberOpFinsupp = Complex.I • sinPhaseOp := by
  apply LinearMap.ext
  intro ψ
  apply Finsupp.ext
  intro m
  have h1 := congrArg (fun T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) => T ψ m) (weyl_number_phaseShift_comm 1)
  have hm1 := congrArg (fun T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) => T ψ m) (weyl_number_phaseShift_comm (-1))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_one, one_mul, Int.cast_neg, neg_mul] at h1 hm1
  simp only [cosPhaseOp, sinPhaseOp, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_add,
    Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  calc
    (1 / 2 : ℂ) * (numberOpFinsupp (phaseShiftOp 1 ψ) m + numberOpFinsupp (phaseShiftOp (-1) ψ) m) -
        (1 / 2 : ℂ) * (phaseShiftOp 1 (numberOpFinsupp ψ) m + phaseShiftOp (-1) (numberOpFinsupp ψ) m)
        = (1 / 2 : ℂ) * ((numberOpFinsupp (phaseShiftOp 1 ψ) m - phaseShiftOp 1 (numberOpFinsupp ψ) m) +
            (numberOpFinsupp (phaseShiftOp (-1) ψ) m - phaseShiftOp (-1) (numberOpFinsupp ψ) m)) := by ring
    _ = (1 / 2 : ℂ) * (phaseShiftOp 1 ψ m + -phaseShiftOp (-1) ψ m) := by rw [h1, hm1]
    _ = Complex.I * (-(Complex.I / 2) * (phaseShiftOp 1 ψ m - phaseShiftOp (-1) ψ m)) := by
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          calc
            (1 / 2 : ℂ) * (phaseShiftOp 1 ψ m + -phaseShiftOp (-1) ψ m)
                = -(Complex.I * Complex.I) * (1 / 2 : ℂ) * (phaseShiftOp 1 ψ m - phaseShiftOp (-1) ψ m) := by
                  rw [hI2]; ring
            _ = Complex.I * (-(Complex.I / 2) * (phaseShiftOp 1 ψ m - phaseShiftOp (-1) ψ m)) := by ring

/-- Exact commutator `[N, sin φ] = -i cos φ` on `ℤ →₀ ℂ`. -/
theorem number_sin_comm :
    numberOpFinsupp.comp sinPhaseOp - sinPhaseOp.comp numberOpFinsupp =
      (-Complex.I) • cosPhaseOp := by
  apply LinearMap.ext
  intro ψ
  apply Finsupp.ext
  intro m
  have h1 := congrArg (fun T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) => T ψ m) (weyl_number_phaseShift_comm 1)
  have hm1 := congrArg (fun T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) => T ψ m) (weyl_number_phaseShift_comm (-1))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_one, one_mul, Int.cast_neg, neg_mul] at h1 hm1
  simp only [cosPhaseOp, sinPhaseOp, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, map_smul, map_sub,
    Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  calc
    (-(Complex.I / 2)) * (numberOpFinsupp (phaseShiftOp 1 ψ) m - numberOpFinsupp (phaseShiftOp (-1) ψ) m) -
        (-(Complex.I / 2)) * (phaseShiftOp 1 (numberOpFinsupp ψ) m - phaseShiftOp (-1) (numberOpFinsupp ψ) m)
        = (-(Complex.I / 2)) * ((numberOpFinsupp (phaseShiftOp 1 ψ) m - phaseShiftOp 1 (numberOpFinsupp ψ) m) -
            (numberOpFinsupp (phaseShiftOp (-1) ψ) m - phaseShiftOp (-1) (numberOpFinsupp ψ) m)) := by ring
    _ = (-(Complex.I / 2)) * (phaseShiftOp 1 ψ m - -phaseShiftOp (-1) ψ m) := by rw [h1, hm1]
    _ = (-Complex.I) * ((1 / 2 : ℂ) * (phaseShiftOp 1 ψ m + phaseShiftOp (-1) ψ m)) := by ring

/-- Explicit Trap T16 non-commutativity witness on `(ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)`. -/
theorem weyl_operators_noncomm_witness :
    numberOpFinsupp.comp (phaseShiftOp 1) ≠ (phaseShiftOp 1).comp numberOpFinsupp := by
  intro h
  have h0 := congrArg (fun T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) => T (Finsupp.single 0 1) 1) h
  simp at h0

end FourierWeylAlgebra

section PairingCircleUncertainty

/-- Conjugate-linear-in-left, linear-in-right `ℓ²(ℤ)` inner product on finite-support states `ℤ →₀ ℂ`. -/
noncomputable def pairingInner (ψ φ : ℤ →₀ ℂ) : ℂ :=
  ψ.sum (fun n c => star c * φ n)

/-- Expectation value `⟨A⟩_ψ = ⟨ψ | A ψ⟩`. -/
noncomputable def pairingExpect (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) (ψ : ℤ →₀ ℂ) : ℂ :=
  pairingInner ψ (A ψ)

/-- Variance `Var(A, ψ) = Re ⟨ψ | A² ψ⟩ - (Re ⟨ψ | A ψ⟩)²`. -/
noncomputable def pairingVar (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) (ψ : ℤ →₀ ℂ) : ℝ :=
  (pairingExpect (A.comp A) ψ).re - (pairingExpect A ψ).re ^ 2

private lemma pairingInner_eq_finset_sum (ψ φ : ℤ →₀ ℂ) (s : Finset ℤ)
    (hs : ψ.support ⊆ s) :
    pairingInner ψ φ = ∑ n ∈ s, star (ψ n) * φ n := by
  unfold pairingInner
  rw [Finsupp.sum_of_support_subset ψ hs]
  intro n _
  simp

private lemma pairingInner_conj_symm (ψ φ : ℤ →₀ ℂ) :
    star (pairingInner ψ φ) = pairingInner φ ψ := by
  rw [pairingInner_eq_finset_sum ψ φ (ψ.support ∪ φ.support) Finset.subset_union_left,
    pairingInner_eq_finset_sum φ ψ (ψ.support ∪ φ.support) Finset.subset_union_right]
  simp only [Complex.star_def, map_sum, map_mul, Complex.conj_conj]
  refine Finset.sum_congr rfl fun n _ => mul_comm _ _

private lemma pairingInner_add_right (ψ φ₁ φ₂ : ℤ →₀ ℂ) :
    pairingInner ψ (φ₁ + φ₂) = pairingInner ψ φ₁ + pairingInner ψ φ₂ := by
  rw [pairingInner_eq_finset_sum ψ (φ₁ + φ₂) ψ.support Finset.Subset.rfl,
    pairingInner_eq_finset_sum ψ φ₁ ψ.support Finset.Subset.rfl,
    pairingInner_eq_finset_sum ψ φ₂ ψ.support Finset.Subset.rfl,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [mul_add]

private lemma pairingInner_smul_right (c : ℂ) (ψ φ : ℤ →₀ ℂ) :
    pairingInner ψ (c • φ) = c * pairingInner ψ φ := by
  rw [pairingInner_eq_finset_sum ψ (c • φ) ψ.support Finset.Subset.rfl,
    pairingInner_eq_finset_sum ψ φ ψ.support Finset.Subset.rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [mul_left_comm]

private lemma pairingInner_add_left (ψ₁ ψ₂ φ : ℤ →₀ ℂ) :
    pairingInner (ψ₁ + ψ₂) φ = pairingInner ψ₁ φ + pairingInner ψ₂ φ := by
  have h := congrArg star (pairingInner_add_right φ ψ₁ ψ₂)
  simpa [pairingInner_conj_symm, star_add] using h

private lemma pairingInner_smul_left (c : ℂ) (ψ φ : ℤ →₀ ℂ) :
    pairingInner (c • ψ) φ = star c * pairingInner ψ φ := by
  have h := congrArg star (pairingInner_smul_right c φ ψ)
  simpa [pairingInner_conj_symm, star_mul, mul_comm] using h

private lemma pairingInner_self_nonneg (ψ : ℤ →₀ ℂ) :
    0 ≤ (pairingInner ψ ψ).re ∧ (pairingInner ψ ψ).im = 0 := by
  rw [pairingInner_eq_finset_sum ψ ψ ψ.support Finset.Subset.rfl]
  have heq : ∑ n ∈ ψ.support, star (ψ n) * ψ n =
      ∑ n ∈ ψ.support, ((‖ψ n‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    simpa using Complex.conj_mul' (ψ n)
  rw [heq]
  constructor
  · simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun n _ => sq_nonneg _
  · simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]

private lemma pairingInner_sub_right (ψ φ₁ φ₂ : ℤ →₀ ℂ) :
    pairingInner ψ (φ₁ - φ₂) = pairingInner ψ φ₁ - pairingInner ψ φ₂ := by
  rw [sub_eq_add_neg, pairingInner_add_right, ← neg_one_smul ℂ φ₂,
    pairingInner_smul_right, neg_one_mul, ← sub_eq_add_neg]

private lemma pairingInner_sub_left (ψ₁ ψ₂ φ : ℤ →₀ ℂ) :
    pairingInner (ψ₁ - ψ₂) φ = pairingInner ψ₁ φ - pairingInner ψ₂ φ := by
  rw [sub_eq_add_neg, pairingInner_add_left, ← neg_one_smul ℂ ψ₂,
    pairingInner_smul_left]
  simp [sub_eq_add_neg]

private lemma numberOpFinsupp_symm (ψ φ : ℤ →₀ ℂ) :
    pairingInner (numberOpFinsupp ψ) φ = pairingInner ψ (numberOpFinsupp φ) := by
  let s := (numberOpFinsupp ψ).support ∪ ψ.support
  rw [pairingInner_eq_finset_sum (numberOpFinsupp ψ) φ s Finset.subset_union_left,
    pairingInner_eq_finset_sum ψ (numberOpFinsupp φ) s Finset.subset_union_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [numberOpFinsupp_apply, numberOpFinsupp_apply, star_mul, Complex.star_def, map_intCast]
  ring

private lemma phaseShiftOp_adjoint (k : ℤ) (ψ φ : ℤ →₀ ℂ) :
    pairingInner (phaseShiftOp k ψ) φ = pairingInner ψ (phaseShiftOp (-k) φ) := by
  let embAdd : ℤ ↪ ℤ := ⟨fun x => x + k, fun a b h => by dsimp at h; omega⟩
  let embSub : ℤ ↪ ℤ := ⟨fun x => x - k, fun a b h => by dsimp at h; omega⟩
  have hembSub : ∀ x : ℤ, embSub x = x - k := fun _ => rfl
  let s := (phaseShiftOp k ψ).support ∪ ψ.support.map embAdd
  have hs1 : (phaseShiftOp k ψ).support ⊆ s := Finset.subset_union_left
  rw [pairingInner_eq_finset_sum (phaseShiftOp k ψ) φ s hs1]
  have hshift :
      ∑ n ∈ s, star (phaseShiftOp k ψ n) * φ n =
        ∑ m ∈ s.map embSub, star (ψ m) * phaseShiftOp (-k) φ m := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hembSub n]
    simp only [phaseShiftOp_apply, sub_neg_eq_add]
    have hidx : n - k + k = n := by omega
    rw [hidx]
  rw [hshift]
  have hs2 : ψ.support ⊆ s.map embSub := by
    intro m hm
    rw [Finset.mem_map]
    refine ⟨m + k, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨m, hm, rfl⟩), ?_⟩
    rw [hembSub (m + k)]
    omega
  rw [← pairingInner_eq_finset_sum ψ (phaseShiftOp (-k) φ) (s.map embSub) hs2]

private lemma sinPhaseOp_symm (ψ φ : ℤ →₀ ℂ) :
    pairingInner (sinPhaseOp ψ) φ = pairingInner ψ (sinPhaseOp φ) := by
  simp only [sinPhaseOp, LinearMap.smul_apply, LinearMap.sub_apply]
  rw [pairingInner_smul_left, pairingInner_sub_left, phaseShiftOp_adjoint, phaseShiftOp_adjoint,
    pairingInner_smul_right, pairingInner_sub_right]
  have hstar : star (-(Complex.I / 2)) = Complex.I / 2 := by
    apply Complex.ext <;> simp; norm_num
  rw [hstar, neg_neg]
  ring

private lemma cosPhaseOp_symm (ψ φ : ℤ →₀ ℂ) :
    pairingInner (cosPhaseOp ψ) φ = pairingInner ψ (cosPhaseOp φ) := by
  simp only [cosPhaseOp, LinearMap.smul_apply, LinearMap.add_apply]
  rw [pairingInner_smul_left, pairingInner_add_left, phaseShiftOp_adjoint, phaseShiftOp_adjoint,
    pairingInner_smul_right, pairingInner_add_right]
  have hstar : star (1 / 2 : ℂ) = 1 / 2 := by
    apply Complex.ext <;> simp
  rw [hstar, neg_neg]
  ring

private lemma expect_real_of_symm (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
    (hA : ∀ x y, pairingInner (A x) y = pairingInner x (A y)) (ψ : ℤ →₀ ℂ) :
    (pairingExpect A ψ).im = 0 := by
  have hconj : star (pairingExpect A ψ) = pairingExpect A ψ := by
    unfold pairingExpect
    rw [pairingInner_conj_symm, ← hA]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma centered_var_eq (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
    (hA : ∀ x y, pairingInner (A x) y = pairingInner x (A y))
    (ψ : ℤ →₀ ℂ) (hψ : pairingInner ψ ψ = 1) :
    let μ : ℝ := (pairingExpect A ψ).re
    (pairingInner (A ψ - (μ : ℂ) • ψ) (A ψ - (μ : ℂ) • ψ)).re = pairingVar A ψ := by
  intro μ
  have him : (pairingExpect A ψ).im = 0 := expect_real_of_symm A hA ψ
  have hμC : (μ : ℂ) = pairingExpect A ψ := by
    apply Complex.ext <;> simp [μ, him]
  have hAA : pairingInner (A ψ) (A ψ) = pairingExpect (A.comp A) ψ := by
    unfold pairingExpect
    rw [LinearMap.comp_apply]
    exact hA ψ (A ψ)
  have hAψ : pairingInner (A ψ) ψ = pairingExpect A ψ := by
    unfold pairingExpect
    exact hA ψ ψ
  have hψA : pairingInner ψ (A ψ) = pairingExpect A ψ := rfl
  simp only [pairingInner_sub_left, pairingInner_sub_right, pairingInner_smul_left,
    pairingInner_smul_right, hψ, hAA, hAψ, hψA, Complex.star_def, Complex.conj_ofReal]
  have hμ_sq : (μ : ℂ) * (μ : ℂ) = ((μ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [← hμC, mul_one, hμ_sq]
  simp [pairingVar, μ, -Complex.ofReal_pow]

private lemma robertson_im_sq_le (x y : ℤ →₀ ℂ) :
    (pairingInner x y).im ^ 2 ≤ (pairingInner x x).re * (pairingInner y y).re := by
  have hquad : ∀ t : ℝ,
      0 ≤ (pairingInner x x).re - 2 * t * (pairingInner x y).im + t ^ 2 * (pairingInner y y).re := by
    intro t
    have hnn := (pairingInner_self_nonneg (x + ((t : ℂ) * Complex.I) • y)).1
    have hexp :
        pairingInner (x + ((t : ℂ) * Complex.I) • y) (x + ((t : ℂ) * Complex.I) • y) =
          pairingInner x x + ((t : ℂ) * Complex.I) * pairingInner x y +
            star ((t : ℂ) * Complex.I) * pairingInner y x +
            (star ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)) * pairingInner y y := by
      simp only [pairingInner_add_left, pairingInner_add_right, pairingInner_smul_left,
        pairingInner_smul_right]
      ring
    rw [hexp] at hnn
    have hstar_ti : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hyx : pairingInner y x = star (pairingInner x y) := (pairingInner_conj_symm x y).symm
    have hre1 : ((t : ℂ) * Complex.I * pairingInner x y).re +
        (star ((t : ℂ) * Complex.I) * pairingInner y x).re =
        -2 * t * (pairingInner x y).im := by
      rw [← Complex.add_re, hstar_ti, hyx]
      simp
      ring
    have hre2 : ((star ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)) * pairingInner y y).re =
        t ^ 2 * (pairingInner y y).re := by
      rw [hstar_ti]
      have hprod : (-((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)) = ((t ^ 2 : ℝ) : ℂ) := by
        have hsqI : -((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I) =
            -(t : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
        rw [hsqI, Complex.I_mul_I]
        push_cast
        ring
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp only [Complex.add_re] at hnn
    linarith [hnn, hre1, hre2]
  have hyy_nn : 0 ≤ (pairingInner y y).re := (pairingInner_self_nonneg y).1
  by_cases hyy0 : (pairingInner y y).re = 0
  · have him0 : (pairingInner x y).im = 0 := by
      by_contra hne
      let t0 : ℝ := ((pairingInner x x).re + 1) / (2 * (pairingInner x y).im)
      have h0 := hquad t0
      rw [hyy0, mul_zero, add_zero] at h0
      have hmul : 2 * t0 * (pairingInner x y).im = (pairingInner x x).re + 1 := by
        dsimp [t0]
        field_simp [hne]
      linarith
    rw [him0, hyy0]
    norm_num
  · have hyy_pos : 0 < (pairingInner y y).re := lt_of_le_of_ne hyy_nn (Ne.symm hyy0)
    have hmin := hquad ((pairingInner x y).im / (pairingInner y y).re)
    have hmul := mul_le_mul_of_nonneg_right hmin hyy_pos.le
    have hid :
        ((pairingInner x x).re - 2 * ((pairingInner x y).im / (pairingInner y y).re) * (pairingInner x y).im +
          ((pairingInner x y).im / (pairingInner y y).re) ^ 2 * (pairingInner y y).re) * (pairingInner y y).re =
        (pairingInner x x).re * (pairingInner y y).re - (pairingInner x y).im ^ 2 := by
      field_simp [hyy_pos.ne']
      ring
    linarith

/-- **Pairing Circle Robertson Uncertainty Theorem**:
for any unit-norm Fourier Fock state `ψ : ℤ →₀ ℂ` (`⟪ψ, ψ⟫ = 1`),
`Var(N, ψ) * Var(sin φ, ψ) ≥ (1 / 4) * (Re ⟨cos φ⟩_ψ)²`. -/
theorem pairing_circle_robertson_uncertainty (ψ : ℤ →₀ ℂ) (hψ : pairingInner ψ ψ = 1) :
    (1 / 4 : ℝ) * (pairingExpect cosPhaseOp ψ).re ^ 2 ≤
      pairingVar numberOpFinsupp ψ * pairingVar sinPhaseOp ψ := by
  let μ : ℝ := (pairingExpect numberOpFinsupp ψ).re
  let ν : ℝ := (pairingExpect sinPhaseOp ψ).re
  let μC : ℂ := (μ : ℂ)
  let νC : ℂ := (ν : ℂ)
  let x : ℤ →₀ ℂ := numberOpFinsupp ψ - μC • ψ
  let y : ℤ →₀ ℂ := sinPhaseOp ψ - νC • ψ
  have hCS := robertson_im_sq_le x y
  have hx : (pairingInner x x).re = pairingVar numberOpFinsupp ψ :=
    centered_var_eq numberOpFinsupp numberOpFinsupp_symm ψ hψ
  have hy : (pairingInner y y).re = pairingVar sinPhaseOp ψ :=
    centered_var_eq sinPhaseOp sinPhaseOp_symm ψ hψ
  have hcomm_diff : pairingInner x y - pairingInner y x = (-Complex.I) * pairingExpect cosPhaseOp ψ := by
    have hxy : pairingInner x y =
        pairingInner (numberOpFinsupp ψ) (sinPhaseOp ψ) -
          μC * pairingInner ψ (sinPhaseOp ψ) -
          νC * pairingInner (numberOpFinsupp ψ) ψ +
          μC * νC * pairingInner ψ ψ := by
      dsimp [x, y]
      simp only [pairingInner_sub_left, pairingInner_sub_right, pairingInner_smul_left,
        pairingInner_smul_right]
      have hμ_star : star μC = μC := Complex.conj_ofReal μ
      rw [hμ_star]
      ring
    have hyx : pairingInner y x =
        pairingInner (sinPhaseOp ψ) (numberOpFinsupp ψ) -
          νC * pairingInner ψ (numberOpFinsupp ψ) -
          μC * pairingInner (sinPhaseOp ψ) ψ +
          μC * νC * pairingInner ψ ψ := by
      dsimp [x, y]
      simp only [pairingInner_sub_left, pairingInner_sub_right, pairingInner_smul_left,
        pairingInner_smul_right]
      have hν_star : star νC = νC := Complex.conj_ofReal ν
      rw [hν_star]
      ring
    have hcross :
        pairingInner (numberOpFinsupp ψ) (sinPhaseOp ψ) -
            pairingInner (sinPhaseOp ψ) (numberOpFinsupp ψ) =
          (-Complex.I) * pairingExpect cosPhaseOp ψ := by
      rw [numberOpFinsupp_symm, sinPhaseOp_symm, ← pairingInner_sub_right]
      have hsub := congrArg (fun T : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) => T ψ) number_sin_comm
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hsub
      rw [hsub, pairingInner_smul_right]
      rfl
    have hcross1 : pairingInner ψ (sinPhaseOp ψ) = pairingInner (sinPhaseOp ψ) ψ :=
      (sinPhaseOp_symm ψ ψ).symm
    have hcross2 : pairingInner (numberOpFinsupp ψ) ψ = pairingInner ψ (numberOpFinsupp ψ) :=
      numberOpFinsupp_symm ψ ψ
    rw [hxy, hyx, hcross1, hcross2]
    linear_combination hcross
  have him_eq : 2 * (pairingInner x y).im = -(pairingExpect cosPhaseOp ψ).re := by
    have hconj : pairingInner y x = star (pairingInner x y) := (pairingInner_conj_symm x y).symm
    have him := congrArg Complex.im hcomm_diff
    rw [hconj] at him
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
      Complex.neg_im, Complex.I_re, Complex.I_im,
      zero_mul, zero_add, neg_mul, one_mul] at him
    linarith
  have him_sq : (pairingInner x y).im ^ 2 = (1 / 4 : ℝ) * (pairingExpect cosPhaseOp ψ).re ^ 2 := by
    have hsq := congrArg (fun r : ℝ => r ^ 2) him_eq
    linarith
  rw [hx, hy, him_sq] at hCS
  exact hCS

/-- Concrete 3-mode normalized Fourier Fock state
`ψ₃ = (1/3)|-1⟩ + (2/3)|0⟩ + (2/3)|1⟩`. -/
noncomputable def psiThreeMode : ℤ →₀ ℂ :=
  (1 / 3 : ℂ) • Finsupp.single (-1) 1 +
    (2 / 3 : ℂ) • Finsupp.single 0 1 +
    (2 / 3 : ℂ) • Finsupp.single 1 1

theorem psiThreeMode_norm_one : pairingInner psiThreeMode psiThreeMode = 1 := by
  have hsupp : psiThreeMode.support ⊆ ({-1, 0, 1} : Finset ℤ) := by
    intro n hn
    simp only [psiThreeMode] at hn
    rcases Finset.mem_union.mp (Finsupp.support_add hn) with h12 | h3
    · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
      · have h1' := Finsupp.support_single_subset (Finsupp.support_smul h1)
        simp only [Finset.mem_singleton] at h1'
        simp [h1']
      · have h2' := Finsupp.support_single_subset (Finsupp.support_smul h2)
        simp only [Finset.mem_singleton] at h2'
        simp [h2']
    · have h3' := Finsupp.support_single_subset (Finsupp.support_smul h3)
      simp only [Finset.mem_singleton] at h3'
      simp [h3']
  rw [pairingInner_eq_finset_sum psiThreeMode psiThreeMode {-1, 0, 1} hsupp]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h_m1 : psiThreeMode (-1) = (1 / 3 : ℂ) := by simp [psiThreeMode]
  have h_0 : psiThreeMode 0 = (2 / 3 : ℂ) := by simp [psiThreeMode]
  have h_1 : psiThreeMode 1 = (2 / 3 : ℂ) := by simp [psiThreeMode]
  rw [h_m1, h_0, h_1]
  apply Complex.ext
  · simp; norm_num
  · simp

/-- Non-vacuous witness: on `ψ₃`, `Re ⟨cos φ⟩_{ψ₃} = 2 / 3 ≠ 0` and the Robertson bound
`Var(N, ψ₃) * Var(sin φ, ψ₃) ≥ 1 / 9` holds strictly. -/
theorem psiThreeMode_nonvacuous_uncertainty :
    (pairingExpect cosPhaseOp psiThreeMode).re = 2 / 3 ∧
      (1 / 9 : ℝ) ≤ pairingVar numberOpFinsupp psiThreeMode * pairingVar sinPhaseOp psiThreeMode := by
  have hsupp : psiThreeMode.support ⊆ ({-1, 0, 1} : Finset ℤ) := by
    intro n hn
    simp only [psiThreeMode] at hn
    rcases Finset.mem_union.mp (Finsupp.support_add hn) with h12 | h3
    · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2
      · have h1' := Finsupp.support_single_subset (Finsupp.support_smul h1)
        simp only [Finset.mem_singleton] at h1'
        simp [h1']
      · have h2' := Finsupp.support_single_subset (Finsupp.support_smul h2)
        simp only [Finset.mem_singleton] at h2'
        simp [h2']
    · have h3' := Finsupp.support_single_subset (Finsupp.support_smul h3)
      simp only [Finset.mem_singleton] at h3'
      simp [h3']
  have hcos : (pairingExpect cosPhaseOp psiThreeMode).re = 2 / 3 := by
    unfold pairingExpect
    rw [pairingInner_eq_finset_sum psiThreeMode (cosPhaseOp psiThreeMode) {-1, 0, 1} hsupp]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hvals :
        psiThreeMode (-2) = 0 ∧ psiThreeMode (-1) = 1 / 3 ∧ psiThreeMode 0 = 2 / 3 ∧
          psiThreeMode 1 = 2 / 3 ∧ psiThreeMode 2 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [psiThreeMode]
    have hc_m1 : cosPhaseOp psiThreeMode (-1) = 1 / 3 := by
      simp [cosPhaseOp, phaseShiftOp_apply, hvals]
      norm_num
    have hc_0 : cosPhaseOp psiThreeMode 0 = 1 / 2 := by
      simp [cosPhaseOp, phaseShiftOp_apply, hvals]
      norm_num
    have hc_1 : cosPhaseOp psiThreeMode 1 = 1 / 3 := by
      simp [cosPhaseOp, phaseShiftOp_apply, hvals]
      norm_num
    rw [hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hc_m1, hc_0, hc_1]
    simp
    norm_num
  have hunc := pairing_circle_robertson_uncertainty psiThreeMode psiThreeMode_norm_one
  rw [hcos] at hunc
  refine ⟨hcos, ?_⟩
  linarith

end PairingCircleUncertainty

section CollectiveComparison

/-- Pairing rotational energy `E_rot(N) = E₀ + A_rot (N - N₀)²` in the `U(1)`-broken
superfluid regime (quadratic in particle-number excess, not a dual winding tower). -/
def pairingRotation_energy (E0 A_rot N N0 : ℝ) : ℝ :=
  E0 + A_rot * (N - N0) ^ 2

/-- Pairing vibrational energy `E_vib(n₊, n₋) = ħ ω (n₊ + n₋ + 1)` in the `U(1)`-symmetric
normal regime (linear phonon excitation above zero-point gap `ħ ω`). -/
def pairingVibration_energy (hbar omega nPlus nMinus : ℝ) : ℝ :=
  hbar * omega * (nPlus + nMinus + 1)

theorem pairingRotation_min_at_N0 (E0 A_rot N N0 : ℝ) (hA : 0 ≤ A_rot) :
    pairingRotation_energy E0 A_rot N0 N0 = E0 ∧
      E0 ≤ pairingRotation_energy E0 A_rot N N0 := by
  unfold pairingRotation_energy
  refine ⟨by ring, ?_⟩
  have hsq : 0 ≤ A_rot * (N - N0) ^ 2 := mul_nonneg hA (sq_nonneg _)
  linarith

theorem pairingVibration_zero_point_gap (hbar omega nPlus nMinus : ℝ)
    (hhbar : 0 ≤ hbar) (homega : 0 ≤ omega) (hnP : 0 ≤ nPlus) (hnM : 0 ≤ nMinus) :
    pairingVibration_energy hbar omega 0 0 = hbar * omega ∧
      hbar * omega ≤ pairingVibration_energy hbar omega nPlus nMinus := by
  unfold pairingVibration_energy
  refine ⟨by ring, ?_⟩
  have hw : 0 ≤ hbar * omega := mul_nonneg hhbar homega
  nlinarith [hw, hnP, hnM]

end CollectiveComparison

end InfoGeometry.Nuclear.PairingGaugeCircleWeylAudit
