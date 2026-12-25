/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.Order12OperatorCalculusAbstract
import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
import InfoGeometry.PureMath.OperatorSiegelLogCocycle
import InfoGeometry.Synthesis.OperatorModularLogDetCocycle
import InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge
import InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
import InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
import InfoGeometry.Analysis.QuantumInfoFrechetCalculus
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Concrete Matrix Order 1–2 Operator Calculus over `ℝ` and `ℂ`

Finite-dimensional `Matrix (Fin n) (Fin n) ℝ` and `Matrix (Fin n) (Fin n) ℂ`
formalization of all five Order 1–2 operator calculus topics, complementing
`InfoGeometry.PureMath.Order12OperatorCalculusAbstract` and reusing
`ErlangenLogPotentialOrder01`, `ErlangenMetricAndKahlersOrder2`,
`OperatorSiegelLogCocycle`, `OperatorModularLogDetCocycle`, and `ComplexMatrixLogDetCalculus`:

1. **Full-Cone Fréchet `Log` and Kubo–Mori–Bogoliubov `ℒ_ρ⁻¹` on `M_n(ℂ)`:**
   - Openness of Hermitian `PosDef` (`isOpen_herm_posDef_ball`) and non-symmetric
     Siegel upper half-space `(opIm Z).PosDef` (`isOpen_opIm_posDef_ball`).
   - Full-cone `HasFDerivWithinAt` of `Y ↦ -CFC.log Y` on `{Y | Y.IsHermitian}`
     at every `IsStrictlyPositive ρ` via positive scalar rescaling (`[NeZero n]`).
   - Complex Kubo–Mori forward integral `kuboMoriLComplex` and two-sided inverse
     `complex_kubo_mori_two_sided_inv`, plus strict positivity and `U(n)`-invariance
     of `complexBkmMetric`.
2. **Complex Maurer–Cartan Soldering Form:**
   - `mcSolderComplex`, `mcSolderBKMComplex`, `GL(n,ℂ)` / `U(n)` equivariance,
     Hermitian Gram pullback `X = g * gᴴ`, and trace recovery against `negLogDet`.
3. **Para-Kähler Cotangent Lifts `T*(GL(n,ℝ)/O(n))` and `T*(GL(n,ℂ)/U(n))`:**
   - Explicit reductive splittings `M_n(ℝ) = 𝔰𝔬(n) ⊕ Sym(n)` and
     `M_n(ℂ) = 𝔲(n) ⊕ Herm(n)` (`Order12OperatorCalculusAbstract.HomogeneousSplitting`),
     `O(n)` and `U(n)` cotangent lifts preserving Dikin / BKM Para-Kähler triads
     `(g_Para, K, ω)`, bi-Lagrangian isotropic subspaces, and KKS momentum maps.
4. **Tube-Domain Kähler Hessian `∂∂̄Ψ` and Cayley Pullback:**
   - Genuine Fréchet mixed second derivative `∂_V ∂̄_W (-Real.log ((opIm Z).det.re))`
     on general non-symmetric `Z ∈ ℍ(M_n(ℂ))` (`(opIm Z).PosDef`, not assuming `Zᵀ = Z`),
     explicitly separating the `ℂ`-sesquilinear Levi form `(1/4) Tr(Y⁻¹ V Y⁻¹ Wᴴ)`,
     real Riemannian Kähler metric `(1/4) Re Tr(Y⁻¹ V Y⁻¹ Wᴴ)`, and imaginary
     Kähler 2-form `(1/4) Im Tr(Y⁻¹ V Y⁻¹ Wᴴ)`.
   - `Sp₂(M_n(ℂ))`-invariance via pluriharmonicity `∂_V ∂̄_W log |det(c Z + d)| = 0`,
     realified `2n × 2n` `ℝ` block matrix representation, and Type-I Cartan domain
     Cayley Bergman pullback.
5. **Tomita–Takesaki Modular Flow `σₜ`:**
   - Concrete `HasDerivAt` infinitesimal generators at `t = 0` for
     `modularAutomorphismComplex ρ t A` (`i • [CFC.log ρ, A]`) and
     `modularFlowReal ρ t A` (`[CFC.log ρ, A]`), KMS boundary identity
     `Tr(ρ A B) = Tr(ρ B Δ_ρ(A))`, and invariance of `complexBkmMetric`, `dikinMetric`,
     and `bkmMetricResolvent` under modular flows.
6. **Trap T16 Noncommutativity Witnesses:**
   - Explicit noncommutativity witnesses over `ℝ` and `ℂ`, plus a non-symmetric
     element of `ℍ(M₂(ℂ))` (`(opIm Z).PosDef` with `Zᵀ ≠ Z`).

## Epistemic Audit Policy (Bucket 1/2 vs. Bucket 3 Quarantine)
- Bucket 1 (textbook matrix analysis, Wirtinger Fréchet calculus, Para-Kähler
  cotangent geometry, Tomita–Takesaki generators) and Bucket 2 (Drazin index-2
  perturbation, Schur–Sylvester/Ozaki-II, dual-number quasi-modular derivation)
  are kept strictly literal and kernel-checked.
- Bucket 3 overstated analogies are quarantined and NOT claimed.
-/

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Filter
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology Interval InfoGeometryJordan

open InfoGeometry.Jordan
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
open InfoGeometry.PureMath.Order12OperatorCalculusAbstract
open InfoGeometry.PureMath.OperatorSiegelLogCocycle
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.OperatorAlgebra.OperatorSiegelHomogeneousSpace
open InfoGeometry.Analysis
open InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
open InfoGeometry.Analysis.QuantumInfoFrechetCalculus
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus

namespace InfoGeometry.PureMath.Order12OperatorCalculusMatrix

section Topic1ComplexFullConeLogAndBKM

variable {n : ℕ}

private lemma real_smul_eq_complex_smul (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ) :
    r • M = (r : ℂ) • M := by
  ext i j
  simp [Complex.real_smul]

/-- Lower eigenvalue bound for a positive-definite complex matrix:
if `ρ.PosDef` and `[NeZero n]`, then `∃ ε > 0, algebraMap ℝ _ ε ≤ ρ`. -/
theorem posDef_complex_lower_bound [NeZero n] {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ε ≤ ρ := by
  let eig : Fin n → ℝ := hρ.isHermitian.eigenvalues
  let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty eig
  have hε_pos : 0 < ε := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hρ.eigenvalues_pos i
  have hε_le : ∀ i : Fin n, ε ≤ eig i := fun i =>
    Finset.inf'_le eig (Finset.mem_univ i)
  let U : Matrix (Fin n) (Fin n) ℂ := hρ.isHermitian.eigenvectorUnitary
  let Ddiff : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i : Fin n => ((eig i - ε : ℝ) : ℂ))
  have hD_psd : Ddiff.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i => ?_
    have hnn : (0 : ℝ) ≤ eig i - ε := sub_nonneg.mpr (hε_le i)
    rw [Complex.le_def]
    exact ⟨by simpa using hnn, by simp⟩
  have hU_psd : (U * Ddiff * Uᴴ).PosSemidef :=
    hD_psd.mul_mul_conjTranspose_same U
  have hspec : ρ = U * Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ eig) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ.isHermitian.spectral_theorem
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hdiff_eq : ρ - algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ε = U * Ddiff * Uᴴ := by
    have hI : algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ε =
        U * Matrix.diagonal (fun _ : Fin n => (ε : ℂ)) * Uᴴ := by
      rw [Algebra.algebraMap_eq_smul_one]
      have hdiag : Matrix.diagonal (fun _ : Fin n => (ε : ℂ)) =
          (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
      rfl
    have hD_eq : Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ eig) -
        Matrix.diagonal (fun _ : Fin n => (ε : ℂ)) = Ddiff := by
      ext i j; by_cases hij : i = j <;> simp [Ddiff, hij]
    rw [hspec, hI, ← Matrix.sub_mul, ← Matrix.mul_sub, hD_eq, mul_assoc]
  refine ⟨ε, hε_pos, ?_⟩
  rw [← sub_nonneg, hdiff_eq]
  exact hU_psd.nonneg

/-- Norm-openness of `PosDef` inside Hermitian matrices `{Y : Matrix (Fin n) (Fin n) ℂ | Y.IsHermitian}`. -/
theorem isOpen_herm_posDef_ball [NeZero n] {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef) :
    ∃ r : ℝ, 0 < r ∧ ∀ Y : Matrix (Fin n) (Fin n) ℂ, Y.IsHermitian → ‖Y - ρ‖ < r → Y.PosDef := by
  obtain ⟨ε, hε_pos, hε_le⟩ := posDef_complex_lower_bound hρ
  refine ⟨ε, hε_pos, fun Y hY hnorm => ?_⟩
  have hSA : IsSelfAdjoint (ρ - Y) := hρ.isHermitian.sub hY
  have hnorm_sub : ‖ρ - Y‖ < ε := by
    simpa [norm_sub_rev] using hnorm
  have hle_norm : ρ - Y ≤ algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ‖ρ - Y‖ :=
    hSA.le_algebraMap_norm_self
  have h_eps_sub : algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (ε - ‖ρ - Y‖) ≤ Y := by
    have hsum : algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (ε - ‖ρ - Y‖) + (ρ - Y) ≤
        algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (ε - ‖ρ - Y‖) +
          algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) ‖ρ - Y‖ :=
      add_le_add_right hle_norm _
    rw [← map_add, sub_add_cancel] at hsum
    have htrans := hsum.trans hε_le
    have hsub : algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (ε - ‖ρ - Y‖) ≤ ρ - (ρ - Y) :=
      le_sub_iff_add_le.mpr htrans
    simpa using hsub
  have hstrict : IsStrictlyPositive Y :=
    (isStrictlyPositive_algebraMap (sub_pos.mpr hnorm_sub)).of_le h_eps_sub
  exact Matrix.isStrictlyPositive_iff_posDef.mp hstrict

/-- Norm-openness of `(opIm Z).PosDef` on `Matrix (Fin n) (Fin n) ℂ` (without symmetry `Zᵀ = Z`). -/
theorem isOpen_opIm_posDef_ball [NeZero n] {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : (opIm Z).PosDef) :
    ∃ r : ℝ, 0 < r ∧ ∀ Z' : Matrix (Fin n) (Fin n) ℂ, ‖Z' - Z‖ < r → (opIm Z').PosDef := by
  obtain ⟨r, hr_pos, hr_ball⟩ := isOpen_herm_posDef_ball hZ
  refine ⟨r, hr_pos, fun Z' hdist => ?_⟩
  have hHerm : (opIm Z').IsHermitian := isSelfAdjoint_opIm Z'
  have hnorm_im : ‖opIm Z' - opIm Z‖ < r := by
    have hsub : opIm Z' - opIm Z = opIm (Z' - Z) := by
      ext i j
      simp only [opIm, opKernel, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.star_apply, Complex.star_def, smul_eq_mul, map_sub]
      ring
    calc
      ‖opIm Z' - opIm Z‖ = ‖opIm (Z' - Z)‖ := by rw [hsub]
      _ ≤ ‖Z' - Z‖ := norm_opIm_le (Z' - Z)
      _ < r := hdist
  exact hr_ball (opIm Z') hHerm hnorm_im

/-- For any `IsStrictlyPositive ρ` (`[NeZero n]`), `c = ‖ρ‖ > 0` rescales `ρ` into the
unit ball around `1`: `‖c⁻¹ • ρ - 1‖ < 1`. -/
theorem exists_pos_scale_norm_lt_one_complex [NeZero n] {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) :
    ∃ c : ℝ, 0 < c ∧ ‖c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)‖ < 1 := by
  have hpd : ρ.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  have hρne : ρ ≠ 0 := by
    intro h0
    have hx := hpd.dotProduct_mulVec_pos (x := Pi.single 0 1) (by
      intro hz
      have h00 := congrFun hz 0
      simp at h00)
    simp [h0] at hx
  let c : ℝ := ‖ρ‖
  have hc : 0 < c := norm_pos_iff.mpr hρne
  refine ⟨c, hc, ?_⟩
  let U := hpd.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  have hρ_norm_ge : ∀ i : Fin n, hpd.isHermitian.eigenvalues i ≤ c := by
    intro i
    have hspec : ρ = φ (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues)) :=
      hpd.isHermitian.spectral_theorem
    have hdiag_norm :
        ‖Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues)‖ = c := by
      have hUsU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
        Unitary.coe_star_mul_self U
      have h1 : Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues) =
          ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * ρ *
            (U : Matrix (Fin n) (Fin n) ℂ) := by
        conv_rhs => rw [hspec]
        simp only [φ, Unitary.conjStarAlgAut_apply, Unitary.coe_star]
        rw [mul_assoc (star (U : Matrix (Fin n) (Fin n) ℂ)),
            mul_assoc ((U : Matrix (Fin n) (Fin n) ℂ) * _), hUsU, mul_one,
            ← mul_assoc (star (U : Matrix (Fin n) (Fin n) ℂ)), hUsU, one_mul]
      rw [h1]
      change ‖((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        ρ * (U : Matrix (Fin n) (Fin n) ℂ)‖ = c
      rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    rw [Matrix.l2_opNorm_diagonal] at hdiag_norm
    have hle := norm_le_pi_norm ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues) i
    rw [hdiag_norm] at hle
    simpa [abs_of_pos (hpd.eigenvalues_pos i)] using hle
  have hsub : c⁻¹ • ρ - 1 =
      φ (Matrix.diagonal (fun i => ((c⁻¹ * hpd.isHermitian.eigenvalues i - 1 : ℝ) : ℂ))) := by
    have hspec : ρ = φ (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues)) :=
      hpd.isHermitian.spectral_theorem
    conv_lhs => rw [hspec]
    have hsmul : c⁻¹ • φ (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues)) =
        φ ((c⁻¹ : ℂ) • Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues)) := by
      rw [real_smul_eq_complex_smul, Complex.ofReal_inv, ← map_smul]
    rw [hsmul, ← map_one φ, ← map_sub]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hsub]
  simp only [φ, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  rw [pi_norm_lt_iff zero_lt_one]
  intro i
  have hi_pos : 0 < c⁻¹ * hpd.isHermitian.eigenvalues i :=
    mul_pos (inv_pos.mpr hc) (hpd.eigenvalues_pos i)
  have hi_le : c⁻¹ * hpd.isHermitian.eigenvalues i ≤ 1 := by
    rw [inv_mul_le_one₀ hc]
    exact hρ_norm_ge i
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_lt_iff]
  constructor <;> linarith

private lemma normed_log_eq_cfc_log_of_pos_def_ball_complex [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) (hball : ‖A - 1‖ < 1) :
    NormedSpace.log A = CFC.log A := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) ℂ)
  let U := hA.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) U
  let φCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ)
      (U : Matrix (Fin n) (Fin n) ℂ) (star (U : Matrix (Fin n) (Fin n) ℂ))).restrictScalars ℝ
  have hφ_apply (M : Matrix (Fin n) (Fin n) ℂ) : φCLM M = φ M := rfl
  have hUsU : star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hA_spec : A = φ (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.isHermitian.eigenvalues)) :=
    hA.isHermitian.spectral_theorem
  have hdiag_sub :
      Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.isHermitian.eigenvalues) -
          (1 : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (fun i : Fin n => ((hA.isHermitian.eigenvalues i - 1 : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_norm :
      ‖Matrix.diagonal (fun i : Fin n => ((hA.isHermitian.eigenvalues i - 1 : ℝ) : ℂ))‖ < 1 := by
    have heq : Matrix.diagonal (fun i : Fin n => ((hA.isHermitian.eigenvalues i - 1 : ℝ) : ℂ)) =
        ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * (A - 1) *
          (U : Matrix (Fin n) (Fin n) ℂ) := by
      conv_rhs => rw [hA_spec]
      rw [← map_one φ, ← map_sub φ, hdiag_sub]
      simp only [φ, Unitary.conjStarAlgAut_apply, Unitary.coe_star]
      rw [mul_assoc (star (U : Matrix (Fin n) (Fin n) ℂ)),
          mul_assoc ((U : Matrix (Fin n) (Fin n) ℂ) * _), hUsU, mul_one,
          ← mul_assoc (star (U : Matrix (Fin n) (Fin n) ℂ)), hUsU, one_mul]
    rw [heq]
    change ‖((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (A - 1) * (U : Matrix (Fin n) (Fin n) ℂ)‖ < 1
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
    exact hball
  have hdiag_summable :
      Summable fun k : ℕ =>
        ((-1) ^ (k + 1) / k : ℝ) •
          (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.isHermitian.eigenvalues) -
            (1 : Matrix (Fin n) (Fin n) ℂ)) ^ k := by
    have hpow_le : ∀ k : ℕ,
        ‖((-1) ^ (k + 1) / k : ℝ) •
            (Matrix.diagonal (fun i : Fin n => ((hA.isHermitian.eigenvalues i - 1 : ℝ) : ℂ))) ^ k‖ ≤
          if k = 0 then 0 else
            ‖Matrix.diagonal (fun i : Fin n => ((hA.isHermitian.eigenvalues i - 1 : ℝ) : ℂ))‖ ^ (k - 1) := by
      intro k
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos hm]
        calc
          (1 / ((m + 1 : ℕ) : ℝ)) *
              ‖Matrix.diagonal (fun i : Fin n => ((hA.isHermitian.eigenvalues i - 1 : ℝ) : ℂ)) ^ (m + 1)‖
              ≤ 1 * ‖Matrix.diagonal (fun i : Fin n => ((hA.isHermitian.eigenvalues i - 1 : ℝ) : ℂ))‖ ^ (m + 1) := by
                gcongr
                · exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
                · exact norm_pow_le _ _
          _ ≤ ‖Matrix.diagonal (fun i : Fin n => ((hA.isHermitian.eigenvalues i - 1 : ℝ) : ℂ))‖ ^ m := by
                rw [one_mul, pow_succ]
                exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hdiag_norm.le
    rw [hdiag_sub]
    have hu : Summable fun k : ℕ =>
        if k = 0 then (0 : ℝ) else
          ‖Matrix.diagonal (fun i : Fin n => ((hA.isHermitian.eigenvalues i - 1 : ℝ) : ℂ))‖ ^ (k - 1) := by
      rw [← summable_nat_add_iff 1]
      simpa using summable_geometric_of_lt_one (norm_nonneg _) hdiag_norm
    exact Summable.of_norm_bounded hu hpow_le
  have hlog_comm :
      NormedSpace.log A =
        φ (NormedSpace.log (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.isHermitian.eigenvalues))) := by
    conv_lhs => rw [NormedSpace.log_eq_tsum ℝ]; dsimp only; rw [hA_spec, ← map_one φ, ← map_sub φ]
    conv_rhs => rw [NormedSpace.log_eq_tsum ℝ]; dsimp only
    have hmap :
        (fun k : ℕ =>
          ((-1) ^ (k + 1) / k : ℝ) •
            (φ (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.isHermitian.eigenvalues) - 1)) ^ k) =
          fun k : ℕ =>
            φCLM (((-1) ^ (k + 1) / k : ℝ) •
              (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.isHermitian.eigenvalues) - 1) ^ k) := by
      funext k
      rw [hφ_apply, ← map_pow φ, real_smul_eq_complex_smul, ← map_smul φ, ← real_smul_eq_complex_smul]
    rw [hmap, ← φCLM.map_tsum hdiag_summable, hφ_apply]
  have hlog_diag :
      NormedSpace.log (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.isHermitian.eigenvalues)) =
        Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ Real.log ∘ hA.isHermitian.eigenvalues) := by
    ext i j
    let series : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k =>
      ((-1) ^ (k + 1) / k : ℝ) •
        (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.isHermitian.eigenvalues) - 1) ^ k
    have hseries : Summable series := by simpa [series] using hdiag_summable
    let heval : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    have hentry := heval.map_tsum hseries
    have hlog_lhs := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
      (congrFun (NormedSpace.log_eq_tsum ℝ (𝔸 := Matrix (Fin n) (Fin n) ℂ))
        (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hA.isHermitian.eigenvalues)))
    rw [hlog_lhs]
    have hentry' : (∑' k : ℕ, series k) i j = ∑' k : ℕ, series k i j := by
      change heval (∑' k : ℕ, series k) = ∑' k : ℕ, heval (series k)
      exact hentry
    have hpow_entry : ∀ k : ℕ,
        (series k) i j =
          if i = j then
            ((((-1) ^ (k + 1) / k : ℝ) * (hA.isHermitian.eigenvalues i - 1) ^ k : ℝ) : ℂ)
          else 0 := by
      intro k
      dsimp only [series]
      rw [hdiag_sub, Matrix.diagonal_pow]
      by_cases hij : i = j
      · subst hij; simp [Complex.real_smul]
      · simp [hij]
    rw [hentry']
    simp_rw [hpow_entry]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.diagonal_apply_eq, Function.comp_apply]
      have hi_norm : ‖hA.isHermitian.eigenvalues i - 1‖ < 1 := by
        rw [Matrix.l2_opNorm_diagonal] at hdiag_norm
        have hlt := lt_of_le_of_lt
          (norm_le_pi_norm (fun k => ((hA.isHermitian.eigenvalues k - 1 : ℝ) : ℂ)) i)
          hdiag_norm
        rwa [Complex.norm_real] at hlt
      have hexp_real : Real.exp (NormedSpace.log (hA.isHermitian.eigenvalues i)) =
          hA.isHermitian.eigenvalues i := by
        rw [Real.exp_eq_exp_ℝ]
        have h1 := InfoGeometry.Topology.NoncommBanachExpComponent.exp_log_one_add hi_norm
        simpa [add_sub_cancel] using h1
      have hlog_eq : NormedSpace.log (hA.isHermitian.eigenvalues i) =
          Real.log (hA.isHermitian.eigenvalues i) := by
        conv_rhs => rw [← hexp_real, Real.log_exp]
      rw [← hlog_eq, NormedSpace.log_eq_tsum ℝ]
      have hsum_real : Summable fun k : ℕ =>
          ((-1) ^ (k + 1) / k : ℝ) • (hA.isHermitian.eigenvalues i - 1) ^ k := by
        have hpow_le : ∀ k : ℕ,
            ‖((-1) ^ (k + 1) / k : ℝ) • (hA.isHermitian.eigenvalues i - 1) ^ k‖ ≤
              if k = 0 then 0 else ‖hA.isHermitian.eigenvalues i - 1‖ ^ (k - 1) := by
          intro k; cases k with
          | zero => simp
          | succ m =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
                abs_of_pos hm]
            calc
              (1 / ((m + 1 : ℕ) : ℝ)) * ‖(hA.isHermitian.eigenvalues i - 1) ^ (m + 1)‖
                  ≤ 1 * ‖hA.isHermitian.eigenvalues i - 1‖ ^ (m + 1) := by
                    gcongr
                    · exact div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
                    · exact norm_pow_le _ _
              _ ≤ ‖hA.isHermitian.eigenvalues i - 1‖ ^ m := by
                    rw [one_mul, pow_succ]
                    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hi_norm.le
        have hu : Summable fun k : ℕ =>
            if k = 0 then (0 : ℝ) else ‖hA.isHermitian.eigenvalues i - 1‖ ^ (k - 1) := by
          rw [← summable_nat_add_iff 1]
          simpa using summable_geometric_of_lt_one (norm_nonneg _) hi_norm
        exact Summable.of_norm_bounded hu hpow_le
      have hofReal : Complex.ofRealCLM (∑' k : ℕ,
          ((-1) ^ (k + 1) / k : ℝ) • (hA.isHermitian.eigenvalues i - 1) ^ k) =
          ∑' k : ℕ, Complex.ofRealCLM
            (((-1) ^ (k + 1) / k : ℝ) • (hA.isHermitian.eigenvalues i - 1) ^ k) :=
        Complex.ofRealCLM.map_tsum hsum_real
      simpa [smul_eq_mul] using hofReal.symm
    · simp [hij]
  rw [hlog_comm, hlog_diag]
  unfold CFC.log
  exact (hA.isHermitian.cfc_eq Real.log).symm

/-- Continuous `ℝ`-linear map `complexResolventInvL ρ` for `IsStrictlyPositive ρ`. -/
def complexResolventInvLCLM (ρ : Matrix (Fin n) (Fin n) ℂ) (hρ : IsStrictlyPositive ρ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := complexResolventInvL ρ
      map_add' := fun V W => by
        unfold complexResolventInvL
        have hV := integrable_on_complex_resolvent_inv_integrand hρ V
        have hW := integrable_on_complex_resolvent_inv_integrand hρ W
        rw [← MeasureTheory.integral_add hV hW]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        rw [mul_add, add_mul]
      map_smul' := fun r V => by
        unfold complexResolventInvL
        simp only [RingHom.id_apply, ← MeasureTheory.integral_smul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul] }

@[simp]
lemma complex_resolvent_inv_l_clm_apply (ρ : Matrix (Fin n) (Fin n) ℂ) (hρ : IsStrictlyPositive ρ)
    (V : Matrix (Fin n) (Fin n) ℂ) :
    complexResolventInvLCLM ρ hρ V = complexResolventInvL ρ V := rfl

private lemma complex_pos_def_add_smul_one_local {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  have hsymm : (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
    refine hρ.isHermitian.add ?_
    change ((s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
  have h1 : 0 < x† ⬝ᵥ (ρ *ᵥ x) := hρ.dotProduct_mulVec_pos hx
  have hxx : 0 ≤ x† ⬝ᵥ x := dotProduct_star_self_nonneg x
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have h2 : 0 ≤ (s : ℂ) * (x† ⬝ᵥ x) := by
    have hs_c : (0 : ℂ) ≤ (s : ℂ) := by exact_mod_cast hs
    exact mul_nonneg hs_c hxx
  exact add_pos_of_pos_of_nonneg h1 h2

private lemma complex_matrix_eq_sum_single_local (M : Matrix (Fin n) (Fin n) ℂ) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply, smul_eq_mul, ite_and]

private lemma integral_ball_log_pair_complex {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ t in (0 : ℝ)..1, (1 + t * (p - 1))⁻¹ * (1 + t * (q - 1))⁻¹) =
      logDividedDifference p q := by
  have hpos_line (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      0 < 1 + t * (r - 1) := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hrewrite : 1 + t * (r - 1) = (1 - t) + t * r := by ring
    rw [hrewrite]
    by_cases ht1 : t = 1
    · subst ht1; simpa using hr
    · have ht_lt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
      have htr : 0 ≤ t * r := mul_nonneg ht.1 hr.le
      linarith
  by_cases hpq : p = q
  · subst hpq
    by_cases hp1 : p = 1
    · subst hp1
      simp [logDividedDifference_self]
    · have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => -(p - 1)⁻¹ * (1 + s * (p - 1))⁻¹)
            ((1 + t * (p - 1))⁻¹ * (1 + t * (p - 1))⁻¹) t := by
        intro t ht
        have hne : 1 + t * (p - 1) ≠ 0 := (hpos_line p hp ht).ne'
        have h1 : HasDerivAt (fun s : ℝ => 1 + s * (p - 1)) (p - 1) t := by
          simpa using ((hasDerivAt_id t).mul_const (p - 1)).const_add 1
        have h2 := (h1.inv hne).const_mul (-(p - 1)⁻¹)
        convert h2 using 1
        field_simp [hp1', hne]
      have hcont : ContinuousOn
          (fun t : ℝ => (1 + t * (p - 1))⁻¹ * (1 + t * (p - 1))⁻¹) (Set.uIcc (0 : ℝ) 1) := by
        intro t ht
        have hne : 1 + t * (p - 1) ≠ 0 := (hpos_line p hp ht).ne'
        exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hne |>.mul
          ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hne)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
          logDividedDifference_self]
      simp only [one_mul, zero_mul, add_sub_cancel, add_zero, inv_one]
      field_simp [hp.ne', hp1']
      ring
  · have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ =>
            (Real.log (1 + s * (p - 1)) - Real.log (1 + s * (q - 1))) / (p - q))
          ((1 + t * (p - 1))⁻¹ * (1 + t * (q - 1))⁻¹) t := by
      intro t ht
      have hnp : 1 + t * (p - 1) ≠ 0 := (hpos_line p hp ht).ne'
      have hnq : 1 + t * (q - 1) ≠ 0 := (hpos_line q hq ht).ne'
      have hp_d : HasDerivAt (fun s : ℝ => Real.log (1 + s * (p - 1)))
          ((p - 1) / (1 + t * (p - 1))) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + s * (p - 1)) (p - 1) t := by
          simpa using ((hasDerivAt_id t).mul_const (p - 1)).const_add 1
        simpa [div_eq_mul_inv] using h1.log hnp
      have hq_d : HasDerivAt (fun s : ℝ => Real.log (1 + s * (q - 1)))
          ((q - 1) / (1 + t * (q - 1))) t := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + s * (q - 1)) (q - 1) t := by
          simpa using ((hasDerivAt_id t).mul_const (q - 1)).const_add 1
        simpa [div_eq_mul_inv] using h1.log hnq
      have hd := (hp_d.sub hq_d).div_const (p - q)
      convert hd using 1
      field_simp [hpq', hnp, hnq]
      ring
    have hcont : ContinuousOn
        (fun t : ℝ => (1 + t * (p - 1))⁻¹ * (1 + t * (q - 1))⁻¹) (Set.uIcc (0 : ℝ) 1) := by
      intro t ht
      have hnp : 1 + t * (p - 1) ≠ 0 := (hpos_line p hp ht).ne'
      have hnq : 1 + t * (q - 1) ≠ 0 := (hpos_line q hq ht).ne'
      exact ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hnp |>.mul
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hnq)).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        logDividedDifference, ite_eq_right hpq]
    simp

private lemma log_divided_difference_scale_complex {c p q : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hq : 0 < q) :
    c⁻¹ * logDividedDifference (c⁻¹ * p) (c⁻¹ * q) = logDividedDifference p q := by
  by_cases hpq : p = q
  · subst hpq
    simp only [logDividedDifference_self]
    field_simp [hc.ne', hp.ne']
  · have hne : c⁻¹ * p ≠ c⁻¹ * q := fun h => hpq (mul_left_cancel₀ (inv_ne_zero hc.ne') h)
    rw [logDividedDifference, ite_eq_right hne, logDividedDifference, ite_eq_right hpq,
        Real.log_mul (inv_pos.mpr hc).ne' hp.ne', Real.log_mul (inv_pos.mpr hc).ne' hq.ne']
    field_simp [hc.ne', sub_ne_zero.mpr hpq]
    ring

/-- Rescaled `logFDeriv` equals `complexResolventInvLCLM` for all `IsStrictlyPositive ρ`. -/
theorem smul_inv_log_fderiv_eq_complex_resolvent_inv_l [NeZero n]
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsStrictlyPositive ρ) {c : ℝ} (hc : 0 < c)
    (hball : ‖c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)‖ < 1) :
    c⁻¹ • logFDeriv (c⁻¹ • ρ) = complexResolventInvLCLM ρ hρ := by
  have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  let U : Matrix (Fin n) (Fin n) ℂ := hpd.isHermitian.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hpd.isHermitian.eigenvectorUnitary
  let conjSymmCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) (star U) U).restrictScalars ℝ
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hpd.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hpd.isHermitian.eigenvectorUnitary
  ext1 V
  let Vt : Matrix (Fin n) (Fin n) ℂ := star U * V * U
  have hV_eq : V = U * Vt * star U := by
    dsimp [Vt]
    calc
      V = (U * star U) * V * (U * star U) := by rw [hUU, one_mul, mul_one]
      _ = U * (star U * V * U) * star U := by simp only [mul_assoc]
  have hpos_eig_line (i : Fin n) {t : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      0 < 1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hr : 0 < c⁻¹ * hpd.isHermitian.eigenvalues i :=
      mul_pos (inv_pos.mpr hc) (hpd.eigenvalues_pos i)
    have hpos : 0 < (1 - t) + t * (c⁻¹ * hpd.isHermitian.eigenvalues i) := by
      by_cases h : t = 1
      · subst h; simpa using hr
      · have ht_lt : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 h)
        have htr : 0 ≤ t * (c⁻¹ * hpd.isHermitian.eigenvalues i) := mul_nonneg ht.1 hr.le
        exact add_pos_of_pos_of_nonneg ht_lt htr
    rw [show 1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) =
        (1 - t) + t * (c⁻¹ * hpd.isHermitian.eigenvalues i) by
          rw [mul_sub, mul_one]; abel]
    exact hpos
  have hline_inv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      Ring.inverse (1 + t • (c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ))) =
        φ (Matrix.diagonal (fun i =>
          ((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) : ℝ) : ℂ)⁻¹)) := by
    have hline_diag : 1 + t • (c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)) =
        φ (Matrix.diagonal (fun i =>
          ((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) : ℝ) : ℂ))) := by
      conv_lhs => rw [hpd.isHermitian.spectral_theorem]
      have hs1 : c⁻¹ • φ (Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues)) =
          φ ((c⁻¹ : ℂ) • Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues)) := by
        rw [real_smul_eq_complex_smul, Complex.ofReal_inv, ← map_smul]
      rw [hs1, ← map_one φ, ← map_sub φ]
      have hs2 : t • φ ((c⁻¹ : ℂ) • Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues) - 1) =
          φ ((t : ℂ) • ((c⁻¹ : ℂ) • Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues) - 1)) := by
        rw [real_smul_eq_complex_smul, ← map_smul]
      rw [hs2, ← map_add φ]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij]
    let D := Matrix.diagonal (fun i =>
      ((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) : ℝ) : ℂ))
    let Dinv := Matrix.diagonal (fun i =>
      ((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) : ℝ) : ℂ)⁻¹)
    have hD_R : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos_eig_line i ht).ne')
      · simp [hij]
    have hD_L : Dinv * D = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hpos_eig_line i ht).ne')
      · simp [hij]
    let u : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
      ⟨φ D, φ Dinv, by rw [← map_mul, hD_R, map_one], by rw [← map_mul, hD_L, map_one]⟩
    have hu : (u : Matrix (Fin n) (Fin n) ℂ) =
        1 + t • (c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)) := hline_diag.symm
    rw [← hu, Ring.inverse_unit]
    rfl
  have hcont_inv : ContinuousOn
      (fun t : ℝ => Ring.inverse (1 + t • (c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ))))
      (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    have ht_norm : ‖t • (c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ))‖ < 1 := by
      rw [Set.uIcc_of_le zero_le_one] at ht
      calc
        ‖t • (c⁻¹ • ρ - 1)‖ = |t| * ‖c⁻¹ • ρ - 1‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * ‖c⁻¹ • ρ - 1‖ := mul_le_mul_of_nonneg_right
            (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) (norm_nonneg _)
        _ < 1 := by simpa using hball
    have hContInv : ContinuousAt Ring.inverse
        (1 + t • (c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ))) := by
      simpa [coe_unitOneAdd] using NormedRing.inverse_continuousAt (unitOneAdd ht_norm)
    have hContLine : ContinuousAt
        (fun s : ℝ => 1 + s • (c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ))) t :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact (ContinuousAt.comp (g := Ring.inverse)
      (f := fun s : ℝ => 1 + s • (c⁻¹ • ρ - 1)) hContInv hContLine).continuousWithinAt
  have hint_seg : IntervalIntegrable
      (fun t : ℝ =>
        ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℂ)
          (Ring.inverse (1 + t • (c⁻¹ • ρ - 1))) (Ring.inverse (1 + t • (c⁻¹ • ρ - 1))))
      volume 0 1 :=
    ((ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℂ)).continuous.comp_continuousOn
      hcont_inv |>.clm_apply hcont_inv).intervalIntegrable
  have hint_apply : IntervalIntegrable
      (fun t : ℝ =>
        Ring.inverse (1 + t • (c⁻¹ • ρ - 1)) * V * Ring.inverse (1 + t • (c⁻¹ • ρ - 1)))
      volume 0 1 :=
    ((hcont_inv.mul continuousOn_const).mul hcont_inv).intervalIntegrable
  have hconj_eq :
      star U * ((c⁻¹ • logFDeriv (c⁻¹ • ρ)) V) * U =
        star U * (complexResolventInvL ρ V) * U := by
    change conjSymmCLM (c⁻¹ • logFDeriv (c⁻¹ • ρ) V) = star U * complexResolventInvL ρ V * U
    rw [map_smul, logFDeriv, ContinuousLinearMap.intervalIntegral_apply hint_seg V]
    simp only [ContinuousLinearMap.mulLeftRight_apply]
    rw [← conjSymmCLM.intervalIntegral_comp_comm hint_apply]
    have hpt : Set.EqOn
        (fun t : ℝ =>
          conjSymmCLM (Ring.inverse (1 + t • (c⁻¹ • ρ - 1)) * V *
            Ring.inverse (1 + t • (c⁻¹ • ρ - 1))))
        (fun t : ℝ =>
          ∑ i : Fin n, ∑ j : Fin n,
            (((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1))⁻¹ *
              (1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues j - 1))⁻¹) • Vt i j) •
              Matrix.single i j (1 : ℂ))
        (Set.uIcc (0 : ℝ) 1) := by
      intro t ht
      dsimp only
      rw [hline_inv t ht, hV_eq]
      change star U * ((U * Matrix.diagonal (fun i =>
          ((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) : ℝ) : ℂ)⁻¹) * star U) *
          (U * Vt * star U) *
          (U * Matrix.diagonal (fun i =>
          ((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) : ℝ) : ℂ)⁻¹) * star U)) * U = _
      have hconj_cancel (M : Matrix (Fin n) (Fin n) ℂ) : star U * (U * M * star U) * U = M := by
        rw [mul_assoc (star U) (U * M * star U) U, mul_assoc (U * M) (star U) U, hUsU, mul_one,
            ← mul_assoc (star U) U M, hUsU, one_mul]
      have hconj_mul (X1 X2 : Matrix (Fin n) (Fin n) ℂ) :
          (U * X1 * star U) * (U * X2 * star U) = U * (X1 * X2) * star U := by
        rw [mul_assoc (U * X1) (star U) (U * X2 * star U),
            ← mul_assoc (star U) (U * X2) (star U), ← mul_assoc (star U) U X2, hUsU, one_mul,
            ← mul_assoc (U * X1) X2 (star U), mul_assoc U X1 X2]
      rw [hconj_mul, hconj_mul, hconj_cancel]
      have hmat := complex_matrix_eq_sum_single_local
        (Matrix.diagonal (fun i =>
          ((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) : ℝ) : ℂ)⁻¹) * Vt *
          Matrix.diagonal (fun i =>
          ((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) : ℝ) : ℂ)⁻¹))
      conv_lhs => rw [hmat]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.real_smul]
      push_cast
      ring
    rw [intervalIntegral.integral_congr hpt]
    have hcont_ij (i j : Fin n) : ContinuousOn
        (fun t : ℝ =>
          ((1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1))⁻¹ *
            (1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues j - 1))⁻¹) • Vt i j)
        (Set.uIcc (0 : ℝ) 1) := by
      intro t ht
      have hpi : 1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues i - 1) ≠ 0 :=
        (hpos_eig_line i ht).ne'
      have hpj : 1 + t * (c⁻¹ * hpd.isHermitian.eigenvalues j - 1) ≠ 0 :=
        (hpos_eig_line j ht).ne'
      exact (((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hpi |>.mul
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀ hpj)).smul
        continuousAt_const).continuousWithinAt
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)]
    · rw [Finset.smul_sum, complex_resolvent_inv_l_eigenbasis hρ V]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (s := Finset.univ)]
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
            integral_ball_log_pair_complex (mul_pos (inv_pos.mpr hc) (hpd.eigenvalues_pos i))
              (mul_pos (inv_pos.mpr hc) (hpd.eigenvalues_pos j))]
        have hcoeff : ∀ (r₁ r₂ : ℝ) (w : ℂ) (S : Matrix (Fin n) (Fin n) ℂ),
            r₁ • ((r₂ • w) • S) = ((r₁ * r₂ : ℝ) • w) • S := by
          intro r₁ r₂ w S
          ext a b
          simp [Complex.real_smul, mul_assoc]
        rw [hcoeff, log_divided_difference_scale_complex hc
          (hpd.eigenvalues_pos i) (hpd.eigenvalues_pos j)]
      · intro j _
        exact ((hcont_ij i j).smul continuousOn_const).intervalIntegrable
    · intro i _
      exact (continuousOn_finsetSum _ fun j _ => (hcont_ij i j).smul continuousOn_const).intervalIntegrable
  calc
    (c⁻¹ • logFDeriv (c⁻¹ • ρ)) V
        = (U * star U) * ((c⁻¹ • logFDeriv (c⁻¹ • ρ)) V) * (U * star U) := by
          rw [hUU, one_mul, mul_one]
    _ = U * (star U * ((c⁻¹ • logFDeriv (c⁻¹ • ρ)) V) * U) * star U := by
          simp only [mul_assoc]
    _ = U * (star U * complexResolventInvL ρ V * U) * star U := by rw [hconj_eq]
    _ = (U * star U) * complexResolventInvL ρ V * (U * star U) := by simp only [mul_assoc]
    _ = complexResolventInvLCLM ρ hρ V := by rw [hUU, one_mul, mul_one]; rfl

/-- Rescaled negative operator logarithm on `Matrix (Fin n) (Fin n) ℂ`:
`-(Real.log c • 1 + NormedSpace.log (c⁻¹ • Y))`. -/
def rescaledNegLogComplex (c : ℝ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  -(Real.log c • (1 : Matrix (Fin n) (Fin n) ℂ) + NormedSpace.log (c⁻¹ • Y))

/-- Agreement of `rescaledNegLogComplex c` with `-CFC.log` on `Y.PosDef` with `‖c⁻¹ • Y - 1‖ < 1`. -/
theorem rescaled_neg_log_eq_neg_cfc_log_complex [NeZero n]
    {Y : Matrix (Fin n) (Fin n) ℂ} (hY : Y.PosDef) {c : ℝ} (hc : 0 < c)
    (hball : ‖c⁻¹ • Y - (1 : Matrix (Fin n) (Fin n) ℂ)‖ < 1) :
    rescaledNegLogComplex c Y = -CFC.log Y := by
  have hY_strict : IsStrictlyPositive Y := Matrix.isStrictlyPositive_iff_posDef.mpr hY
  have hYc_pd : (c⁻¹ • Y).PosDef := by
    have hsm : (c⁻¹ • Y) = ((c⁻¹ : ℝ) : ℂ) • Y := real_smul_eq_complex_smul c⁻¹ Y
    have hsymm : (c⁻¹ • Y).IsHermitian := by
      rw [hsm]
      change (((c⁻¹ : ℝ) : ℂ) • Y)ᴴ = ((c⁻¹ : ℝ) : ℂ) • Y
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hY.isHermitian.eq]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
    have h1 : 0 < x† ⬝ᵥ (Y *ᵥ x) := hY.dotProduct_mulVec_pos hx
    rw [hsm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hc_pos : (0 : ℂ) < ((c⁻¹ : ℝ) : ℂ) := by exact_mod_cast inv_pos.mpr hc
    exact mul_pos hc_pos h1
  have hYc_strict : IsStrictlyPositive (c⁻¹ • Y) :=
    Matrix.isStrictlyPositive_iff_posDef.mpr hYc_pd
  unfold rescaledNegLogComplex
  rw [normed_log_eq_cfc_log_of_pos_def_ball_complex hYc_pd hball]
  have hsmul : Y = c • (c⁻¹ • Y) := by
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  conv_rhs => rw [hsmul]
  rw [CFC.log_smul' (c⁻¹ • Y) hc hYc_strict, Algebra.algebraMap_eq_smul_one]

/-- **Full-Cone Fréchet Derivative of `-CFC.log` Within Hermitian `M_n(ℂ)`:**
Valid at **every** `IsStrictlyPositive ρ` (`[NeZero n]`) with derivative `-complexResolventInvL ρ`. -/
theorem has_fderiv_within_at_neg_cfc_log_complex [NeZero n]
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsStrictlyPositive ρ) :
    HasFDerivWithinAt (fun Y : Matrix (Fin n) (Fin n) ℂ => -CFC.log Y)
      (-complexResolventInvLCLM ρ hρ)
      {Y : Matrix (Fin n) (Fin n) ℂ | Y.IsHermitian} ρ := by
  have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  obtain ⟨c, hc, hball⟩ := exists_pos_scale_norm_lt_one_complex hρ
  have hscale : HasFDerivAt (fun Y : Matrix (Fin n) (Fin n) ℂ => c⁻¹ • Y)
      (c⁻¹ • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ)) ρ :=
    (hasFDerivAt_id ρ).const_smul c⁻¹
  have hlog : HasFDerivAt (fun Y : Matrix (Fin n) (Fin n) ℂ => NormedSpace.log (c⁻¹ • Y))
      ((logFDeriv (c⁻¹ • ρ)).comp
        (c⁻¹ • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ))) ρ :=
    (hasFDerivAt_log_ball hball).comp ρ hscale
  have hadd := (hlog.const_add (Real.log c • (1 : Matrix (Fin n) (Fin n) ℂ))).neg
  have hderiv :
      -((logFDeriv (c⁻¹ • ρ)).comp
          (c⁻¹ • ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ))) =
        -complexResolventInvLCLM ρ hρ := by
    rw [← smul_inv_log_fderiv_eq_complex_resolvent_inv_l hρ hc hball]
    ext1 V
    simp
  rw [hderiv] at hadd
  have hfull := hadd.hasFDerivWithinAt
    (s := {Y : Matrix (Fin n) (Fin n) ℂ | Y.IsHermitian})
  obtain ⟨r₁, hr₁, hball₁⟩ := isOpen_herm_posDef_ball hpd
  let r₂ : ℝ := c * (1 - ‖c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)‖)
  have hr₂ : 0 < r₂ := mul_pos hc (sub_pos.mpr hball)
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  refine hfull.congr_of_eventuallyEq ?_ (rescaled_neg_log_eq_neg_cfc_log_complex hpd hc hball).symm
  change ∀ᶠ Y in 𝓝[{Y : Matrix (Fin n) (Fin n) ℂ | Y.IsHermitian}] ρ,
    -CFC.log Y = rescaledNegLogComplex c Y
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds ρ hr] with Y hY hY_herm
  rw [Metric.mem_ball, dist_eq_norm] at hY
  have hY_pd : Y.PosDef := hball₁ Y hY_herm (lt_of_lt_of_le hY (min_le_left _ _))
  have hY_ball : ‖c⁻¹ • Y - (1 : Matrix (Fin n) (Fin n) ℂ)‖ < 1 := by
    have hdist : ‖Y - ρ‖ < r₂ := lt_of_lt_of_le hY (min_le_right _ _)
    have hdiff : c⁻¹ • Y - (1 : Matrix (Fin n) (Fin n) ℂ) =
        c⁻¹ • (Y - ρ) + (c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [smul_sub, sub_add_sub_cancel]
    rw [hdiff]
    have h1 : ‖c⁻¹ • (Y - ρ)‖ < 1 - ‖c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      calc
        c⁻¹ * ‖Y - ρ‖ < c⁻¹ * r₂ := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hc)
        _ = 1 - ‖c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
              dsimp [r₂]
              field_simp [hc.ne']
    calc
      ‖c⁻¹ • (Y - ρ) + (c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ))‖
          ≤ ‖c⁻¹ • (Y - ρ)‖ + ‖c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)‖ := norm_add_le _ _
      _ < (1 - ‖c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)‖) +
            ‖c⁻¹ • ρ - (1 : Matrix (Fin n) (Fin n) ℂ)‖ := add_lt_add_of_lt_of_le h1 le_rfl
      _ = 1 := sub_add_cancel _ _
  exact (rescaled_neg_log_eq_neg_cfc_log_complex hY_pd hc hY_ball).symm

/-- Complex Kubo–Mori forward integral operator `ℒ_ρ(A) = ∫₀¹ ρ^u A ρ^{1-u} du`. -/
def kuboMoriLComplex (ρ A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∫ u in (0 : ℝ)..1, CFC.rpow ρ u * A * CFC.rpow ρ (1 - u)

private lemma rpow_eq_conj_diagonal_complex {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosDef)
    (u : ℝ) :
    CFC.rpow ρ u =
      (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i : Fin n => ((hρ.isHermitian.eigenvalues i ^ u : ℝ) : ℂ)) *
        star (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg,
      hρ.isHermitian.cfc_eq (fun x : ℝ => x ^ u)]
  rfl

private lemma complex_sum_single_entry (c : Fin n → Fin n → ℂ) (i j : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, c a b • Matrix.single a b (1 : ℂ)) i j = c i j := by
  classical
  simp [Matrix.sum_apply, Matrix.single_apply, smul_eq_mul, ite_and]

private lemma complex_trace_diag_mul_sum_single (d : Fin n → ℂ) (c : Fin n → Fin n → ℂ) :
    Matrix.trace (Matrix.diagonal d *
        ∑ i : Fin n, ∑ j : Fin n, c i j • Matrix.single i j (1 : ℂ)) =
      ∑ i : Fin n, d i * c i i := by
  classical
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.sum_apply, Matrix.single_apply,
    smul_eq_mul, ite_and]

private lemma integral_rpow_pair_complex {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ u in (0 : ℝ)..1, ((p ^ u * q ^ (1 - u) : ℝ) : ℂ)) =
      ((logDividedDifference p q)⁻¹ : ℂ) := by
  have hreal : (∫ u in (0 : ℝ)..1, p ^ u * q ^ (1 - u)) = (logDividedDifference p q)⁻¹ := by
    by_cases hpq : p = q
    · subst hpq
      have hfun : (fun u : ℝ => p ^ u * p ^ (1 - u)) = fun _ => p := by
        funext u
        rw [← Real.rpow_add hp, add_sub_cancel, Real.rpow_one]
      rw [hfun, intervalIntegral.integral_const, sub_zero, one_smul, logDividedDifference_self,
          inv_inv]
    · have hd : Real.log p - Real.log q ≠ 0 := by
        intro h0
        exact hpq (Real.log_injOn_pos hp hq (sub_eq_zero.mp h0))
      have hfun : (fun u : ℝ => p ^ u * q ^ (1 - u)) =
          fun u => q * Real.exp (u * (Real.log p - Real.log q)) := by
        funext u
        rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq]
        conv_rhs => rw [← Real.exp_log hq, ← Real.exp_add]
        rw [← Real.exp_add, Real.log_exp]
        congr 1
        ring
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (q / (Real.log p - Real.log q)) *
              Real.exp (t * (Real.log p - Real.log q)))
            (q * Real.exp (u * (Real.log p - Real.log q))) u := by
        intro u _
        have h1 : HasDerivAt (fun t : ℝ => t * (Real.log p - Real.log q))
            (Real.log p - Real.log q) u := by
          simpa using (hasDerivAt_id u).mul_const (Real.log p - Real.log q)
        have h2 := h1.exp.const_mul (q / (Real.log p - Real.log q))
        convert h2 using 1
        field_simp [hd]
      have hcont : Continuous (fun u : ℝ => q * Real.exp (u * (Real.log p - Real.log q))) := by
        fun_prop
      rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      have hexp_d : Real.exp (Real.log p - Real.log q) = p / q := by
        rw [Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
      simp only [one_mul, zero_mul, Real.exp_zero, hexp_d]
      rw [logDividedDifference, ite_eq_right hpq, inv_div]
      field_simp [hq.ne', hd]
  have hp_c : Continuous fun u : ℝ => p ^ u :=
    Continuous.rpow continuous_const continuous_id fun _ => Or.inl hp.ne'
  have hq_c : Continuous fun u : ℝ => q ^ (1 - u) :=
    Continuous.rpow continuous_const (continuous_const.sub continuous_id) fun _ => Or.inl hq.ne'
  have hint_pq : IntervalIntegrable (fun u : ℝ => p ^ u * q ^ (1 - u)) volume 0 1 :=
    (hp_c.mul hq_c).intervalIntegrable (μ := volume) 0 1
  have hofReal := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume) hint_pq
  simp only [Complex.ofRealCLM_apply] at hofReal
  rw [hofReal, hreal, Complex.ofReal_inv]

/-- Spectral eigenbasis formula for `kuboMoriLComplex ρ A` valid on all `IsStrictlyPositive ρ`. -/
theorem kubo_mori_l_complex_eigenbasis {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (A : Matrix (Fin n) (Fin n) ℂ) :
    let hpd : ρ.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hρ
    star (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        kuboMoriLComplex ρ A *
        (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
      ∑ i : Fin n, ∑ j : Fin n,
        (((logDividedDifference (hpd.isHermitian.eigenvalues i) (hpd.isHermitian.eigenvalues j))⁻¹ : ℂ) *
          (star (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * A *
            (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) i j) •
          Matrix.single i j (1 : ℂ) := by
  intro hpd
  let U : Matrix (Fin n) (Fin n) ℂ := hpd.isHermitian.eigenvectorUnitary
  let At : Matrix (Fin n) (Fin n) ℂ := star U * A * U
  let conjSymmCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) (star U) U).restrictScalars ℝ
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hpd.isHermitian.eigenvectorUnitary
  have hUsU : star U * U = 1 := Unitary.coe_star_mul_self hpd.isHermitian.eigenvectorUnitary
  have hA_eq : A = U * At * star U := by
    dsimp [At]
    calc
      A = (U * star U) * A * (U * star U) := by rw [hUU, one_mul, mul_one]
      _ = U * (star U * A * U) * star U := by simp only [mul_assoc]
  have hcont_entry (i j : Fin n) :
      Continuous fun u : ℝ =>
        ((hpd.isHermitian.eigenvalues i ^ u * hpd.isHermitian.eigenvalues j ^ (1 - u) : ℝ) : ℂ) *
          At i j := by
    have hp : Continuous fun u : ℝ => hpd.isHermitian.eigenvalues i ^ u :=
      Continuous.rpow continuous_const continuous_id fun _ =>
        Or.inl (hpd.eigenvalues_pos i).ne'
    have hq : Continuous fun u : ℝ => hpd.isHermitian.eigenvalues j ^ (1 - u) :=
      Continuous.rpow continuous_const (continuous_const.sub continuous_id) fun _ =>
        Or.inl (hpd.eigenvalues_pos j).ne'
    exact (Complex.continuous_ofReal.comp (hp.mul hq)).mul continuous_const
  have hconj_cancel (M : Matrix (Fin n) (Fin n) ℂ) : star U * (U * M * star U) * U = M := by
    rw [mul_assoc (star U) (U * M * star U) U, mul_assoc (U * M) (star U) U, hUsU, mul_one,
        ← mul_assoc (star U) U M, hUsU, one_mul]
  have hconj_mul (X1 X2 : Matrix (Fin n) (Fin n) ℂ) :
      (U * X1 * star U) * (U * X2 * star U) = U * (X1 * X2) * star U := by
    rw [mul_assoc (U * X1) (star U) (U * X2 * star U),
        ← mul_assoc (star U) (U * X2) (star U), ← mul_assoc (star U) U X2, hUsU, one_mul,
        ← mul_assoc (U * X1) X2 (star U), mul_assoc U X1 X2]
  have hpt (u : ℝ) :
      conjSymmCLM (CFC.rpow ρ u * A * CFC.rpow ρ (1 - u)) =
        ∑ i : Fin n, ∑ j : Fin n,
          (((hpd.isHermitian.eigenvalues i ^ u * hpd.isHermitian.eigenvalues j ^ (1 - u) : ℝ) : ℂ) *
            At i j) • Matrix.single i j (1 : ℂ) := by
    rw [rpow_eq_conj_diagonal_complex hpd u, rpow_eq_conj_diagonal_complex hpd (1 - u), hA_eq]
    have hmul :
        conjSymmCLM ((U * Matrix.diagonal (fun i => ((hpd.isHermitian.eigenvalues i ^ u : ℝ) : ℂ)) *
              star U) * (U * At * star U) *
            (U * Matrix.diagonal (fun i => ((hpd.isHermitian.eigenvalues i ^ (1 - u) : ℝ) : ℂ)) *
              star U)) =
          Matrix.diagonal (fun i => ((hpd.isHermitian.eigenvalues i ^ u : ℝ) : ℂ)) * At *
            Matrix.diagonal (fun i => ((hpd.isHermitian.eigenvalues i ^ (1 - u) : ℝ) : ℂ)) := by
      simp only [conjSymmCLM, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.mulLeftRight_apply]
      rw [hconj_mul, hconj_mul, hconj_cancel, mul_assoc]
    have hmat := complex_matrix_eq_sum_single_local
      (Matrix.diagonal (fun i => ((hpd.isHermitian.eigenvalues i ^ u : ℝ) : ℂ)) * At *
        Matrix.diagonal (fun i => ((hpd.isHermitian.eigenvalues i ^ (1 - u) : ℝ) : ℂ)))
    rw [hmul]
    conv_lhs => rw [hmat]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast
    ring
  have hint_orig : IntervalIntegrable
      (fun u : ℝ => CFC.rpow ρ u * A * CFC.rpow ρ (1 - u)) volume 0 1 := by
    let conjCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) U (star U)).restrictScalars ℝ
    have hfun : (fun u : ℝ => CFC.rpow ρ u * A * CFC.rpow ρ (1 - u)) =
        fun u => conjCLM (∑ i : Fin n, ∑ j : Fin n,
          (((hpd.isHermitian.eigenvalues i ^ u * hpd.isHermitian.eigenvalues j ^ (1 - u) : ℝ) : ℂ) *
            At i j) • Matrix.single i j (1 : ℂ)) := by
      funext u
      have hu := hpt u
      have hu' := congrArg (fun M => U * M * star U) hu
      simp only [conjSymmCLM, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.mulLeftRight_apply] at hu'
      have hL : U * (star U * (CFC.rpow ρ u * A * CFC.rpow ρ (1 - u)) * U) * star U =
          CFC.rpow ρ u * A * CFC.rpow ρ (1 - u) := by
        calc
          U * (star U * (CFC.rpow ρ u * A * CFC.rpow ρ (1 - u)) * U) * star U
              = (U * star U) * (CFC.rpow ρ u * A * CFC.rpow ρ (1 - u)) * (U * star U) := by
                simp only [mul_assoc]
          _ = CFC.rpow ρ u * A * CFC.rpow ρ (1 - u) := by rw [hUU, one_mul, mul_one]
      rw [hL] at hu'
      exact hu'
    rw [hfun]
    have hcont : Continuous (fun u : ℝ => conjCLM (∑ i : Fin n, ∑ j : Fin n,
        (((hpd.isHermitian.eigenvalues i ^ u * hpd.isHermitian.eigenvalues j ^ (1 - u) : ℝ) : ℂ) *
          At i j) • Matrix.single i j (1 : ℂ))) := by
      refine conjCLM.continuous.comp (continuous_finsetSum _ fun i _ =>
        continuous_finsetSum _ fun j _ => (hcont_entry i j).smul continuous_const)
    exact hcont.intervalIntegrable 0 1
  rw [kuboMoriLComplex]
  change conjSymmCLM (∫ u in (0 : ℝ)..1, _) = _
  rw [← conjSymmCLM.intervalIntegral_comp_comm hint_orig]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_smul_const (μ := volume)]
      have hmul_int :
          (∫ x in (0 : ℝ)..1,
              ((hpd.isHermitian.eigenvalues i ^ x *
                  hpd.isHermitian.eigenvalues j ^ (1 - x) : ℝ) : ℂ) * At i j) =
            (∫ x in (0 : ℝ)..1,
              ((hpd.isHermitian.eigenvalues i ^ x *
                  hpd.isHermitian.eigenvalues j ^ (1 - x) : ℝ) : ℂ)) * At i j := by
        simp
      rw [hmul_int, integral_rpow_pair_complex (hpd.eigenvalues_pos i) (hpd.eigenvalues_pos j)]
    · intro j _
      exact ((hcont_entry i j).smul continuous_const).intervalIntegrable (μ := volume) 0 1
  · intro i _
    exact (continuous_finsetSum _ fun j _ => (hcont_entry i j).smul continuous_const).intervalIntegrable
      (μ := volume) 0 1

private lemma complex_sum_single_inv_cancel_left
    (eig : Fin n → ℝ) (heig_pos : ∀ i, 0 < eig i) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : X = ∑ i : Fin n, ∑ j : Fin n,
      (((logDividedDifference (eig i) (eig j))⁻¹ : ℂ) * Y i j) • Matrix.single i j (1 : ℂ))
    (Y0 : Matrix (Fin n) (Fin n) ℂ)
    (hY : ∀ i j : Fin n, Y i j = (logDividedDifference (eig i) (eig j) : ℂ) * Y0 i j) :
    X = Y0 := by
  rw [hX]
  conv_rhs => rw [complex_matrix_eq_sum_single_local Y0]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [hY i j]
  have hpos : (logDividedDifference (eig i) (eig j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (logDividedDifference_pos (heig_pos i) (heig_pos j)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

private lemma complex_sum_single_inv_cancel_right
    (eig : Fin n → ℝ) (heig_pos : ∀ i, 0 < eig i) (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : X = ∑ i : Fin n, ∑ j : Fin n,
      (logDividedDifference (eig i) (eig j) • Y i j) • Matrix.single i j (1 : ℂ))
    (Y0 : Matrix (Fin n) (Fin n) ℂ)
    (hY : ∀ i j : Fin n, Y i j = ((logDividedDifference (eig i) (eig j) : ℂ)⁻¹) * Y0 i j) :
    X = Y0 := by
  rw [hX]
  conv_rhs => rw [complex_matrix_eq_sum_single_local Y0]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Complex.real_smul, hY i j]
  have hpos : (logDividedDifference (eig i) (eig j) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (logDividedDifference_pos (heig_pos i) (heig_pos j)).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

/-- **Complex Full-Cone Two-Sided Inverse Theorem:**
`kuboMoriLComplex ρ (complexResolventInvL ρ V) = V` and
`complexResolventInvL ρ (kuboMoriLComplex ρ A) = A` for all `IsStrictlyPositive ρ`. -/
theorem complex_kubo_mori_two_sided_inv {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (V A : Matrix (Fin n) (Fin n) ℂ) :
    kuboMoriLComplex ρ (complexResolventInvL ρ V) = V ∧
    complexResolventInvL ρ (kuboMoriLComplex ρ A) = A := by
  have hpd : ρ.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  have hUU : (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      star (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_mul_star_self hpd.isHermitian.eigenvectorUnitary
  constructor
  · have hk := kubo_mori_l_complex_eigenbasis hρ (complexResolventInvL ρ V)
    have hr := complex_resolvent_inv_l_eigenbasis hρ V
    have heig_pos : ∀ i : Fin n, 0 < hpd.isHermitian.eigenvalues i := hpd.eigenvalues_pos
    dsimp only at hk hr
    generalize (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = U at hUU hk hr
    generalize hpd.isHermitian.eigenvalues = eig at hk hr heig_pos
    have heig : ∀ i j : Fin n,
        (star U * complexResolventInvL ρ V * U) i j =
          (logDividedDifference (eig i) (eig j) : ℂ) * (star U * V * U) i j := by
      intro i j
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hr
      rw [complex_sum_single_entry] at hij
      simpa [Complex.real_smul] using hij
    have hconj : star U * kuboMoriLComplex ρ (complexResolventInvL ρ V) * U = star U * V * U :=
      complex_sum_single_inv_cancel_left eig heig_pos
        (star U * kuboMoriLComplex ρ (complexResolventInvL ρ V) * U)
        (star U * complexResolventInvL ρ V * U) hk (star U * V * U) heig
    calc
      kuboMoriLComplex ρ (complexResolventInvL ρ V)
          = (U * star U) * kuboMoriLComplex ρ (complexResolventInvL ρ V) * (U * star U) := by
            rw [hUU, one_mul, mul_one]
      _ = U * (star U * kuboMoriLComplex ρ (complexResolventInvL ρ V) * U) * star U := by
            simp only [mul_assoc]
      _ = U * (star U * V * U) * star U := by rw [hconj]
      _ = (U * star U) * V * (U * star U) := by simp only [mul_assoc]
      _ = V := by rw [hUU, one_mul, mul_one]
  · have hr := complex_resolvent_inv_l_eigenbasis hρ (kuboMoriLComplex ρ A)
    have hk := kubo_mori_l_complex_eigenbasis hρ A
    have heig_pos : ∀ i : Fin n, 0 < hpd.isHermitian.eigenvalues i := hpd.eigenvalues_pos
    dsimp only at hr hk
    generalize (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = U at hUU hk hr
    generalize hpd.isHermitian.eigenvalues = eig at hk hr heig_pos
    have heig : ∀ i j : Fin n,
        (star U * kuboMoriLComplex ρ A * U) i j =
          ((logDividedDifference (eig i) (eig j) : ℂ)⁻¹) * (star U * A * U) i j := by
      intro i j
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hk
      rw [complex_sum_single_entry] at hij
      simpa using hij
    have hconj : star U * complexResolventInvL ρ (kuboMoriLComplex ρ A) * U = star U * A * U :=
      complex_sum_single_inv_cancel_right eig heig_pos
        (star U * complexResolventInvL ρ (kuboMoriLComplex ρ A) * U)
        (star U * kuboMoriLComplex ρ A * U) hr (star U * A * U) heig
    calc
      complexResolventInvL ρ (kuboMoriLComplex ρ A)
          = (U * star U) * complexResolventInvL ρ (kuboMoriLComplex ρ A) * (U * star U) := by
            rw [hUU, one_mul, mul_one]
      _ = U * (star U * complexResolventInvL ρ (kuboMoriLComplex ρ A) * U) * star U := by
            simp only [mul_assoc]
      _ = U * (star U * A * U) * star U := by rw [hconj]
      _ = (U * star U) * A * (U * star U) := by simp only [mul_assoc]
      _ = A := by rw [hUU, one_mul, mul_one]

/-- Strict positivity, symmetry, and `U(n)`-invariance of `complexBkmMetric` on all
`IsStrictlyPositive ρ`. -/
theorem complex_bkm_metric_strict_pos_and_unitary_invariant
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsStrictlyPositive ρ)
    (u : Matrix.unitaryGroup (Fin n) ℂ) (V W : Matrix (Fin n) (Fin n) ℂ) :
    (V ≠ 0 → 0 < complexBkmMetric ρ V V) ∧
    complexBkmMetric ρ V W = complexBkmMetric ρ W V ∧
    complexBkmMetric (u.1 * ρ * u.1ᴴ) (u.1 * V * u.1ᴴ) (u.1 * W * u.1ᴴ) =
      complexBkmMetric ρ V W := by
  refine ⟨fun hV => complex_bkm_metric_pos hρ hV, complex_bkm_metric_symm hρ V W, ?_⟩
  have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  have huR : u.1 * u.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self u
  have huL : u.1ᴴ * u.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self u
  have huρ_pd : (u.1 * ρ * u.1ᴴ).PosDef := by
    have hmul : u.1 * ρ * u.1ᴴ = (u.1ᴴ)ᴴ * ρ * u.1ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hmul]
    exact hpd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit ⟨⟨u.1ᴴ, u.1, huL, huR⟩, rfl⟩)
  have huρ_strict : IsStrictlyPositive (u.1 * ρ * u.1ᴴ) :=
    Matrix.isStrictlyPositive_iff_posDef.mpr huρ_pd
  let conjU : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) u.1 u.1ᴴ).restrictScalars ℝ
  have hint := integrable_on_complex_resolvent_inv_integrand hρ W
  have hres : complexResolventInvL (u.1 * ρ * u.1ᴴ) (u.1 * W * u.1ᴴ) =
      u.1 * complexResolventInvL ρ W * u.1ᴴ := by
    unfold complexResolventInvL
    change _ = conjU (∫ s in Set.Ioi (0 : ℝ), _)
    rw [← conjU.integral_comp_comm hint]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hsum : u.1 * ρ * u.1ᴴ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        u.1 * (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * u.1ᴴ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, huR]
    have hDet1 : IsUnit (u.1 * ρ * u.1ᴴ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (complex_pos_def_add_smul_one_local huρ_pd (le_of_lt hs)).isUnit
    have hDet2 : IsUnit (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (complex_pos_def_add_smul_one_local hpd (le_of_lt hs)).isUnit
    have hR : (u.1 * ρ * u.1ᴴ + (s : ℂ) • 1) *
        (u.1 * (ρ + (s : ℂ) • 1)⁻¹ * u.1ᴴ) = 1 := by
      rw [hsum]
      calc
        (u.1 * (ρ + (s : ℂ) • 1) * u.1ᴴ) * (u.1 * (ρ + (s : ℂ) • 1)⁻¹ * u.1ᴴ)
            = u.1 * (ρ + (s : ℂ) • 1) * (u.1ᴴ * u.1) * (ρ + (s : ℂ) • 1)⁻¹ * u.1ᴴ := by
              simp only [mul_assoc]
        _ = u.1 * ((ρ + (s : ℂ) • 1) * (ρ + (s : ℂ) • 1)⁻¹) * u.1ᴴ := by
              rw [huL, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hDet2, mul_one, huR]
    have hinv_s : (u.1 * ρ * u.1ᴴ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
        u.1 * (ρ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * u.1ᴴ := by
      calc
        (u.1 * ρ * u.1ᴴ + (s : ℂ) • 1)⁻¹
            = (u.1 * ρ * u.1ᴴ + (s : ℂ) • 1)⁻¹ * ((u.1 * ρ * u.1ᴴ + (s : ℂ) • 1) *
                (u.1 * (ρ + (s : ℂ) • 1)⁻¹ * u.1ᴴ)) := by rw [hR, mul_one]
        _ = ((u.1 * ρ * u.1ᴴ + (s : ℂ) • 1)⁻¹ * (u.1 * ρ * u.1ᴴ + (s : ℂ) • 1)) *
              (u.1 * (ρ + (s : ℂ) • 1)⁻¹ * u.1ᴴ) := by simp only [mul_assoc]
        _ = u.1 * (ρ + (s : ℂ) • 1)⁻¹ * u.1ᴴ := by
              rw [Matrix.nonsing_inv_mul _ hDet1, one_mul]
    rw [hinv_s]
    simp only [conjU, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.mulLeftRight_apply]
    calc
      (u.1 * (ρ + (s : ℂ) • 1)⁻¹ * u.1ᴴ) * (u.1 * W * u.1ᴴ) *
          (u.1 * (ρ + (s : ℂ) • 1)⁻¹ * u.1ᴴ)
          = u.1 * (ρ + (s : ℂ) • 1)⁻¹ * (u.1ᴴ * u.1) * W * (u.1ᴴ * u.1) *
              (ρ + (s : ℂ) • 1)⁻¹ * u.1ᴴ := by simp only [mul_assoc]
      _ = u.1 * ((ρ + (s : ℂ) • 1)⁻¹ * W * (ρ + (s : ℂ) • 1)⁻¹) * u.1ᴴ := by
            rw [huL]; simp only [mul_one, mul_assoc]
  unfold complexBkmMetric
  rw [hres, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hprod :
      (u.1 * Vᴴ * u.1ᴴ) * (u.1 * complexResolventInvL ρ W * u.1ᴴ) =
        u.1 * (Vᴴ * complexResolventInvL ρ W) * u.1ᴴ := by
    calc
      (u.1 * Vᴴ * u.1ᴴ) * (u.1 * complexResolventInvL ρ W * u.1ᴴ)
          = u.1 * Vᴴ * (u.1ᴴ * u.1) * complexResolventInvL ρ W * u.1ᴴ := by
            simp only [mul_assoc]
      _ = u.1 * (Vᴴ * complexResolventInvL ρ W) * u.1ᴴ := by
            rw [huL, mul_one]; simp only [mul_assoc]
  rw [← mul_assoc u.1 Vᴴ u.1ᴴ, hprod, Matrix.trace_mul_cycle, huL, Matrix.one_mul]

end Topic1ComplexFullConeLogAndBKM

section Topic2ComplexMaurerCartan

variable {n : ℕ}

/-- Complex Maurer–Cartan soldering 1-form `Ω_X(V) = X⁻¹ V` on `Matrix (Fin n) (Fin n) ℂ`. -/
def mcSolderComplex (X V : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  X⁻¹ * V

/-- Complex BKM Maurer–Cartan soldering 1-form `Ω_X^{BKM}(V) = ℒ_X⁻¹(V)` on `M_n(ℂ)`. -/
def mcSolderBKMComplex (X V : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  complexResolventInvL X V

/-- `GL (Fin n) ℂ` congruence equivariance of `mcSolderComplex` under `X ↦ g X gᴴ`. -/
theorem mc_solder_complex_gl_equivariant (g : GL (Fin n) ℂ)
    (X V : Matrix (Fin n) (Fin n) ℂ) (hX : IsUnit X) :
    mcSolderComplex (g.val * X * g.valᴴ) (g.val * V * g.valᴴ) =
      g.invᴴ * mcSolderComplex X V * g.valᴴ := by
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hHR : g.valᴴ * g.invᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, g.inv_val, Matrix.conjTranspose_one]
  have hinv_congr : (g.val * X * g.valᴴ)⁻¹ = g.invᴴ * X⁻¹ * g.inv := by
    have hR : (g.val * X * g.valᴴ) * (g.invᴴ * X⁻¹ * g.inv) = 1 := by
      calc
        (g.val * X * g.valᴴ) * (g.invᴴ * X⁻¹ * g.inv)
            = g.val * X * (g.valᴴ * g.invᴴ) * X⁻¹ * g.inv := by simp only [mul_assoc]
        _ = g.val * (X * X⁻¹) * g.inv := by rw [hHR, mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv X hXdet, mul_one, g.val_inv]
    have hDet : IsUnit (g.val * X * g.valᴴ).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
      have hgdet : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
      exact (hgdet.mul hXdet).mul hgdet.star
    calc
      (g.val * X * g.valᴴ)⁻¹
          = (g.val * X * g.valᴴ)⁻¹ * ((g.val * X * g.valᴴ) * (g.invᴴ * X⁻¹ * g.inv)) := by
            rw [hR, mul_one]
      _ = ((g.val * X * g.valᴴ)⁻¹ * (g.val * X * g.valᴴ)) * (g.invᴴ * X⁻¹ * g.inv) := by
            simp only [mul_assoc]
      _ = g.invᴴ * X⁻¹ * g.inv := by rw [Matrix.nonsing_inv_mul _ hDet, one_mul]
  unfold mcSolderComplex
  rw [hinv_congr]
  calc
    (g.invᴴ * X⁻¹ * g.inv) * (g.val * V * g.valᴴ)
        = g.invᴴ * X⁻¹ * (g.inv * g.val) * V * g.valᴴ := by simp only [mul_assoc]
    _ = g.invᴴ * (X⁻¹ * V) * g.valᴴ := by rw [g.inv_val, mul_one]; simp only [mul_assoc]

/-- Unitary `U(n)`-equivariance of `mcSolderBKMComplex` on all `IsStrictlyPositive X`. -/
theorem mc_solder_bkm_complex_unitary_equivariant (u : Matrix.unitaryGroup (Fin n) ℂ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : IsStrictlyPositive X)
    (V : Matrix (Fin n) (Fin n) ℂ) :
    mcSolderBKMComplex (u.1 * X * u.1ᴴ) (u.1 * V * u.1ᴴ) =
      u.1 * mcSolderBKMComplex X V * u.1ᴴ := by
  have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hX
  have huR : u.1 * u.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self u
  have huL : u.1ᴴ * u.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self u
  have huX_pd : (u.1 * X * u.1ᴴ).PosDef := by
    have hmul : u.1 * X * u.1ᴴ = (u.1ᴴ)ᴴ * X * u.1ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [hmul]
    exact hpd.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit ⟨⟨u.1ᴴ, u.1, huL, huR⟩, rfl⟩)
  let conjU : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (ContinuousLinearMap.mulLeftRight ℂ (Matrix (Fin n) (Fin n) ℂ) u.1 u.1ᴴ).restrictScalars ℝ
  have hint := integrable_on_complex_resolvent_inv_integrand hX V
  unfold mcSolderBKMComplex complexResolventInvL
  change _ = conjU (∫ s in Set.Ioi (0 : ℝ), _)
  rw [← conjU.integral_comp_comm hint]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hsum : u.1 * X * u.1ᴴ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      u.1 * (X + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * u.1ᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, huR]
  have hDet1 : IsUnit (u.1 * X * u.1ᴴ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (complex_pos_def_add_smul_one_local huX_pd (le_of_lt hs)).isUnit
  have hDet2 : IsUnit (X + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (complex_pos_def_add_smul_one_local hpd (le_of_lt hs)).isUnit
  have hR : (u.1 * X * u.1ᴴ + (s : ℂ) • 1) *
      (u.1 * (X + (s : ℂ) • 1)⁻¹ * u.1ᴴ) = 1 := by
    rw [hsum]
    calc
      (u.1 * (X + (s : ℂ) • 1) * u.1ᴴ) * (u.1 * (X + (s : ℂ) • 1)⁻¹ * u.1ᴴ)
          = u.1 * (X + (s : ℂ) • 1) * (u.1ᴴ * u.1) * (X + (s : ℂ) • 1)⁻¹ * u.1ᴴ := by
            simp only [mul_assoc]
      _ = u.1 * ((X + (s : ℂ) • 1) * (X + (s : ℂ) • 1)⁻¹) * u.1ᴴ := by
            rw [huL, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hDet2, mul_one, huR]
  have hinv_s : (u.1 * X * u.1ᴴ + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      u.1 * (X + (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * u.1ᴴ := by
    calc
      (u.1 * X * u.1ᴴ + (s : ℂ) • 1)⁻¹
          = (u.1 * X * u.1ᴴ + (s : ℂ) • 1)⁻¹ * ((u.1 * X * u.1ᴴ + (s : ℂ) • 1) *
              (u.1 * (X + (s : ℂ) • 1)⁻¹ * u.1ᴴ)) := by rw [hR, mul_one]
      _ = ((u.1 * X * u.1ᴴ + (s : ℂ) • 1)⁻¹ * (u.1 * X * u.1ᴴ + (s : ℂ) • 1)) *
            (u.1 * (X + (s : ℂ) • 1)⁻¹ * u.1ᴴ) := by simp only [mul_assoc]
      _ = u.1 * (X + (s : ℂ) • 1)⁻¹ * u.1ᴴ := by
            rw [Matrix.nonsing_inv_mul _ hDet1, one_mul]
  rw [hinv_s]
  simp only [conjU, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.mulLeftRight_apply]
  calc
    (u.1 * (X + (s : ℂ) • 1)⁻¹ * u.1ᴴ) * (u.1 * V * u.1ᴴ) *
        (u.1 * (X + (s : ℂ) • 1)⁻¹ * u.1ᴴ)
        = u.1 * (X + (s : ℂ) • 1)⁻¹ * (u.1ᴴ * u.1) * V * (u.1ᴴ * u.1) *
            (X + (s : ℂ) • 1)⁻¹ * u.1ᴴ := by simp only [mul_assoc]
    _ = u.1 * ((X + (s : ℂ) • 1)⁻¹ * V * (X + (s : ℂ) • 1)⁻¹) * u.1ᴴ := by
          rw [huL]; simp only [mul_one, mul_assoc]

/-- Exact Hermitian Gram pullback of `mcSolderComplex` at `X = g * gᴴ`:
`X⁻¹ (dg gᴴ + g dgᴴ) = (gᴴ)⁻¹ (g⁻¹ dg + (g⁻¹ dg)ᴴ) gᴴ`. -/
theorem mc_solder_complex_gram_pullback (g : GL (Fin n) ℂ) (dg : Matrix (Fin n) (Fin n) ℂ) :
    mcSolderComplex (g.val * g.valᴴ) (dg * g.valᴴ + g.val * dgᴴ) =
      g.invᴴ * (g.inv * dg + (g.inv * dg)ᴴ) * g.valᴴ := by
  have hHL : g.invᴴ * g.valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, g.val_inv, Matrix.conjTranspose_one]
  have hHR : g.valᴴ * g.invᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, g.inv_val, Matrix.conjTranspose_one]
  have hG_det : IsUnit (g.val * g.valᴴ).det := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose]
    have hgdet : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit
    exact hgdet.mul hgdet.star
  have hG_inv : (g.val * g.valᴴ)⁻¹ = g.invᴴ * g.inv := by
    have hR : (g.val * g.valᴴ) * (g.invᴴ * g.inv) = 1 := by
      calc
        (g.val * g.valᴴ) * (g.invᴴ * g.inv)
            = g.val * (g.valᴴ * g.invᴴ) * g.inv := by simp only [mul_assoc]
        _ = 1 := by rw [hHR, mul_one, g.val_inv]
    calc
      (g.val * g.valᴴ)⁻¹ = (g.val * g.valᴴ)⁻¹ * ((g.val * g.valᴴ) * (g.invᴴ * g.inv)) := by
            rw [hR, mul_one]
      _ = ((g.val * g.valᴴ)⁻¹ * (g.val * g.valᴴ)) * (g.invᴴ * g.inv) := by simp only [mul_assoc]
      _ = g.invᴴ * g.inv := by rw [Matrix.nonsing_inv_mul _ hG_det, one_mul]
  unfold mcSolderComplex
  rw [hG_inv, Matrix.conjTranspose_mul]
  calc
    (g.invᴴ * g.inv) * (dg * g.valᴴ + g.val * dgᴴ)
        = g.invᴴ * (g.inv * dg) * g.valᴴ + g.invᴴ * ((g.inv * g.val) * dgᴴ) := by
          rw [mul_add]; simp only [mul_assoc]
    _ = g.invᴴ * (g.inv * dg) * g.valᴴ + g.invᴴ * (dgᴴ * (g.invᴴ * g.valᴴ)) := by
          rw [g.inv_val, one_mul, hHL, mul_one]
    _ = g.invᴴ * (g.inv * dg + dgᴴ * g.invᴴ) * g.valᴴ := by
          simp only [mul_add, add_mul, mul_assoc]

/-- Trace of the complex Hermitian Gram pullback equals `2 Re Tr(g⁻¹ dg)`. -/
theorem mc_solder_complex_gram_pullback_trace (g : GL (Fin n) ℂ)
    (dg : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.trace (mcSolderComplex (g.val * g.valᴴ) (dg * g.valᴴ + g.val * dgᴴ))).re =
      2 * (Matrix.trace (g.inv * dg)).re := by
  have hHR : g.valᴴ * g.invᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, g.inv_val, Matrix.conjTranspose_one]
  rw [mc_solder_complex_gram_pullback, Matrix.trace_mul_cycle, hHR, Matrix.one_mul,
      Matrix.trace_add, Matrix.trace_conjTranspose, Complex.add_re, Complex.star_def,
      Complex.conj_re, two_mul]

/-- Trace recovery on the complex resolvent inverse: `Tr(ℒ_X⁻¹(V)) = Tr(X⁻¹ V)` for all
`IsStrictlyPositive X`. -/
theorem trace_complex_resolvent_inv_l_eq {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsStrictlyPositive X) (V : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (complexResolventInvL X V) = Matrix.trace (X⁻¹ * V) := by
  have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hX
  have hUU : (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      star (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_mul_star_self hpd.isHermitian.eigenvectorUnitary
  have hUsU : star (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 :=
    Unitary.coe_star_mul_self hpd.isHermitian.eigenvectorUnitary
  have hXspec : X = (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ hpd.isHermitian.eigenvalues) *
      star (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) :=
    hpd.isHermitian.spectral_theorem
  have hres_e := complex_resolvent_inv_l_eigenbasis hX V
  have heig_pos : ∀ i : Fin n, 0 < hpd.isHermitian.eigenvalues i := hpd.eigenvalues_pos
  have hXdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  dsimp only at hres_e
  generalize (hpd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = U at hUU hUsU hXspec hres_e
  generalize hpd.isHermitian.eigenvalues = eig at hXspec hres_e heig_pos
  have htr_res : Matrix.trace (complexResolventInvL X V) =
      Matrix.trace (star U * complexResolventInvL X V * U) := by
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ eig)
  let Dinv : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => ((eig i : ℝ) : ℂ)⁻¹)
  have hD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [D, Dinv, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (heig_pos i).ne')
    · simp [hij]
  have hR : X * (U * Dinv * star U) = 1 := by
    nth_rw 1 [hXspec]
    calc
      (U * D * star U) * (U * Dinv * star U)
          = U * D * (star U * U) * Dinv * star U := by simp only [mul_assoc]
      _ = U * (D * Dinv) * star U := by rw [hUsU, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hD, mul_one, hUU]
  have hXinv : X⁻¹ = U * Dinv * star U := by
    calc
      X⁻¹ = X⁻¹ * (X * (U * Dinv * star U)) := by rw [hR, mul_one]
      _ = (X⁻¹ * X) * (U * Dinv * star U) := by simp only [mul_assoc]
      _ = U * Dinv * star U := by rw [Matrix.nonsing_inv_mul _ hXdet, one_mul]
  have htr_inv : Matrix.trace (X⁻¹ * V) = Matrix.trace ((star U * X⁻¹ * U) * (star U * V * U)) := by
    have h1 : (star U * X⁻¹ * U) * (star U * V * U) = star U * (X⁻¹ * V) * U := by
      calc
        (star U * X⁻¹ * U) * (star U * V * U)
            = star U * X⁻¹ * (U * star U) * V * U := by simp only [mul_assoc]
        _ = star U * (X⁻¹ * V) * U := by rw [hUU, mul_one]; simp only [mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  have hXinv_diag : star U * X⁻¹ * U = Dinv := by
    rw [hXinv]
    rw [mul_assoc (star U) (U * Dinv * star U) U, mul_assoc (U * Dinv) (star U) U, hUsU, mul_one,
        ← mul_assoc (star U) U Dinv, hUsU, one_mul]
  have hdiag : ∀ i : Fin n,
      (star U * complexResolventInvL X V * U) i i =
        ((eig i : ℂ)⁻¹) * (star U * V * U) i i := by
    intro i
    have hi := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hres_e
    rw [complex_sum_single_entry] at hi
    simpa [Complex.real_smul, logDividedDifference_self] using hi
  rw [htr_res, htr_inv, hXinv_diag]
  change (∑ i : Fin n, (star U * complexResolventInvL X V * U) i i) =
    ∑ i : Fin n, (Dinv * (star U * V * U)) i i
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hdiag i]
  exact (Matrix.diagonal_mul (fun k => (eig k : ℂ)⁻¹) (star U * V * U) i i).symm

/-- Trace recovery against `ComplexMatrixLogDetCalculus.negLogDet` for both
`mcSolderComplex` and `mcSolderBKMComplex`. -/
theorem mc_solder_complex_trace_recovery {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsStrictlyPositive X) (V : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.trace (mcSolderComplex X V)).re = -(fderiv ℝ negLogDet X V) ∧
    (Matrix.trace (mcSolderBKMComplex X V)).re = -(fderiv ℝ negLogDet X V) := by
  rw [fderiv_negLogDet_apply X V hX.isUnit, neg_neg]
  refine ⟨rfl, ?_⟩
  rw [mcSolderBKMComplex, trace_complex_resolvent_inv_l_eq hX V]

end Topic2ComplexMaurerCartan

section Topic3ConcreteParaKahlerCotangentLifts

variable {n : ℕ}

/-- Submodule of real skew-symmetric matrices `𝔰𝔬(n) = {A ∈ M_n(ℝ) | Aᵀ = -A}`. -/
def skewSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp [Matrix.transpose_zero]
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Matrix.transpose_add, ha, hb, neg_add]
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [Matrix.transpose_smul, ha]

/-- Real skew-symmetric matrices `𝔰𝔬(n) = {A ∈ M_n(ℝ) | Aᵀ = -A}`. -/
abbrev SkewMat (n : ℕ) : Type _ := skewSubmodule n

/-- Real symmetric matrices `Sym(n)`. -/
abbrev SymmMatSub (n : ℕ) := SymmMat n

/-- Skew-symmetric part `(1/2)(X - Xᵀ)` in `𝔰𝔬(n)`. -/
def skewPartReal (X : Matrix (Fin n) (Fin n) ℝ) : SkewMat n :=
  ⟨(1 / 2 : ℝ) • (X - Xᵀ), by
    change ((1 / 2 : ℝ) • (X - Xᵀ))ᵀ = -((1 / 2 : ℝ) • (X - Xᵀ))
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg,
        neg_sub]⟩

/-- Symmetric part `(1/2)(X + Xᵀ)` in `SymmMat n`. -/
def symmPartReal (X : Matrix (Fin n) (Fin n) ℝ) : SymmMat n :=
  ⟨(1 / 2 : ℝ) • (X + Xᵀ), by
    change ((1 / 2 : ℝ) • (X + Xᵀ))ᵀ = _
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩

/-- Concrete reductive homogeneous splitting `M_n(ℝ) = 𝔰𝔬(n) ⊕ Sym(n)`. -/
def reductiveSplitReal (n : ℕ) :
    HomogeneousSplitting ℝ (Matrix (Fin n) (Fin n) ℝ) (SkewMat n) (SymmMat n) where
  inclH :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  inclM :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  projH :=
    { toFun := skewPartReal
      map_add' := fun X Y => by
        apply Subtype.ext; ext i j; simp [skewPartReal, Matrix.transpose_add]; ring
      map_smul' := fun r X => by
        apply Subtype.ext; ext i j; simp [skewPartReal, Matrix.transpose_smul]; ring }
  projM :=
    { toFun := symmPartReal
      map_add' := fun X Y => by
        apply SymmMat.ext; ext i j
        change (symmPartReal (X + Y)).1 i j = (symmPartReal X).1 i j + (symmPartReal Y).1 i j
        simp [symmPartReal, Matrix.transpose_add]; ring
      map_smul' := fun r X => by
        apply SymmMat.ext; ext i j
        change (symmPartReal (r • X)).1 i j = r * (symmPartReal X).1 i j
        simp [symmPartReal, Matrix.transpose_smul]; ring }
  projH_inclH ξ := by
    apply Subtype.ext; ext i j
    have hξ : ξ.1ᵀ i j = -ξ.1 i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) ξ.2
    change ((1 / 2 : ℝ) • (ξ.1 - ξ.1ᵀ)) i j = ξ.1 i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hξ]
    ring
  projM_inclM v := by
    apply Subtype.ext; ext i j
    have hv : v.1ᵀ i j = v.1 i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) v.2
    change ((1 / 2 : ℝ) • (v.1 + v.1ᵀ)) i j = v.1 i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hv]
    ring
  projH_inclM v := by
    apply Subtype.ext; ext i j
    have hv : v.1ᵀ i j = v.1 i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) v.2
    change ((1 / 2 : ℝ) • (v.1 - v.1ᵀ)) i j = 0
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hv]
    ring
  projM_inclH ξ := by
    apply Subtype.ext; ext i j
    have hξ : ξ.1ᵀ i j = -ξ.1 i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) ξ.2
    change ((1 / 2 : ℝ) • (ξ.1 + ξ.1ᵀ)) i j = 0
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hξ]
    ring
  split_eq X := by
    ext i j
    change (skewPartReal X).1 i j + (symmPartReal X).1 i j = X i j
    simp [skewPartReal, symmPartReal]
    ring

/-- Trace orthogonality `Tr(A S) = 0` and reductive Lie closure `[𝔰𝔬(n), Sym(n)] ⊆ Sym(n)`
and `[Sym(n), Sym(n)] ⊆ 𝔰𝔬(n)` for `T*(GL(n,ℝ)/O(n))`. -/
theorem reductive_split_real_lie_and_orthog (A : SkewMat n) (S₁ S₂ : SymmMat n) :
    Matrix.trace (A.1 * S₁.1) = 0 ∧
    (A.1 * S₁.1 - S₁.1 * A.1)ᵀ = A.1 * S₁.1 - S₁.1 * A.1 ∧
    (S₁.1 * S₂.1 - S₂.1 * S₁.1)ᵀ = -(S₁.1 * S₂.1 - S₂.1 * S₁.1) := by
  refine ⟨?_, ?_, ?_⟩
  · have htr : Matrix.trace (A.1 * S₁.1) = -Matrix.trace (A.1 * S₁.1) := by
      calc
        Matrix.trace (A.1 * S₁.1) = Matrix.trace ((A.1 * S₁.1)ᵀ) := (Matrix.trace_transpose _).symm
        _ = Matrix.trace (S₁.1ᵀ * A.1ᵀ) := by rw [Matrix.transpose_mul]
        _ = Matrix.trace (S₁.1 * (-A.1)) := by rw [S₁.2, A.2]
        _ = -Matrix.trace (S₁.1 * A.1) := by rw [Matrix.mul_neg, Matrix.trace_neg]
        _ = -Matrix.trace (A.1 * S₁.1) := by rw [Matrix.trace_mul_comm]
    linarith
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, S₁.2, A.2]
    noncomm_ring
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, S₁.2, S₂.2]
    noncomm_ring

/-- Isotropy `O(n)` representation on `SymmMat n` via congruence `k • V = k V kᵀ`. -/
def orthogSymRep (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →* (SymmMat n ≃ₗ[ℝ] SymmMat n) where
  toFun k :=
    { toFun := fun V => ⟨k.1 * V.1 * k.1ᵀ, congruenceAction_transpose k.1 V.1 V.2⟩
      invFun := fun V => ⟨k.1ᵀ * V.1 * k.1, by
        change (k.1ᵀ * V.1 * k.1)ᵀ = k.1ᵀ * V.1 * k.1
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, V.2, mul_assoc]⟩
      left_inv := fun V => by
        ext1
        have hkL : k.1ᵀ * k.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp k.2
        change k.1ᵀ * (k.1 * V.1 * k.1ᵀ) * k.1 = V.1
        calc
          k.1ᵀ * (k.1 * V.1 * k.1ᵀ) * k.1
              = (k.1ᵀ * k.1) * V.1 * (k.1ᵀ * k.1) := by simp only [mul_assoc]
          _ = V.1 := by rw [hkL, one_mul, mul_one]
      right_inv := fun V => by
        ext1
        have hkR : k.1 * k.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp k.2
        change k.1 * (k.1ᵀ * V.1 * k.1) * k.1ᵀ = V.1
        calc
          k.1 * (k.1ᵀ * V.1 * k.1) * k.1ᵀ
              = (k.1 * k.1ᵀ) * V.1 * (k.1 * k.1ᵀ) := by simp only [mul_assoc]
          _ = V.1 := by rw [hkR, one_mul, mul_one]
      map_add' := fun V W => by
        apply SymmMat.ext
        change k.1 * (V.1 + W.1) * k.1ᵀ = k.1 * V.1 * k.1ᵀ + k.1 * W.1 * k.1ᵀ
        simp [mul_add, add_mul]
      map_smul' := fun r V => by
        apply SymmMat.ext
        change k.1 * (r • V.1) * k.1ᵀ = r • (k.1 * V.1 * k.1ᵀ)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  map_one' := by
    apply LinearEquiv.ext; intro V; apply SymmMat.ext
    change (1 : Matrix.orthogonalGroup (Fin n) ℝ).1 * V.1 *
      (1 : Matrix.orthogonalGroup (Fin n) ℝ).1ᵀ = V.1
    simp
  map_mul' k₁ k₂ := by
    apply LinearEquiv.ext; intro V; apply SymmMat.ext
    change (k₁ * k₂).1 * V.1 * (k₁ * k₂).1ᵀ = k₁.1 * (k₂.1 * V.1 * k₂.1ᵀ) * k₁.1ᵀ
    simp [Matrix.transpose_mul, mul_assoc]

private lemma orthogSymRep_val (k : Matrix.orthogonalGroup (Fin n) ℝ) (V : SymmMat n) :
    (orthogSymRep n k V).1 = k.1 * V.1 * k.1ᵀ := rfl

/-- Doubled-tangent `O(n)` cotangent lift on `SymmMat n × SymmMat n` (trace-paired `T*(GL(n,ℝ)/O(n))`). -/
def orthogDoubleLift (k : Matrix.orthogonalGroup (Fin n) ℝ)
    (ξ : SymmMat n × SymmMat n) : SymmMat n × SymmMat n :=
  (orthogSymRep n k ξ.1, orthogSymRep n k ξ.2)

/-- Real `O(n)` KKS momentum map `μ(V, W) = [V, W] ∈ 𝔰𝔬(n)`. -/
def realKKSMoment (ξ : SymmMat n × SymmMat n) : SkewMat n :=
  ⟨ξ.1.1 * ξ.2.1 - ξ.2.1 * ξ.1.1, (reductive_split_real_lie_and_orthog ⟨0, by simp⟩ ξ.1 ξ.2).2.2⟩

/-- **Concrete `T*(GL(n,ℝ)/O(n))` Para-Kähler Cotangent Lift Theorem:**
`orthogSymRep` induces an `O(n)`-cotangent lift on `CotangentCarrier ℝ (SymmMat n)`
preserving `ω_can`, `g_Para`, `K² = +1`, and on `SymmMat n × SymmMat n` preserving
`coneDarbouxSymp`, `coneParaMetric`, `coneParaK`, `dikinParaMetric` & `dikinSymp`
equivariantly (`X ↦ k • X`), and making `realKKSMoment` `O(n)`-equivariant and
compatible with `kksCoadjointForm`. -/
theorem orthog_cotangent_lift_preserves_paraKahler_and_kks
    (k : Matrix.orthogonalGroup (Fin n) ℝ) (X : SPD n)
    (z w : CotangentCarrier ℝ (SymmMat n)) (ξ η : SymmMat n × SymmMat n)
    (A : SkewMat n) :
    (omegaCan (cotangentLiftH (orthogSymRep n) k z) (cotangentLiftH (orthogSymRep n) k w) = omegaCan z w ∧
     gPara (cotangentLiftH (orthogSymRep n) k z) (cotangentLiftH (orthogSymRep n) k w) = gPara z w ∧
     cotangentLiftH (orthogSymRep n) k (paraInvolution ℝ (SymmMat n) z) =
       paraInvolution ℝ (SymmMat n) (cotangentLiftH (orthogSymRep n) k z)) ∧
    (coneDarbouxSymp (orthogDoubleLift k ξ) (orthogDoubleLift k η) = coneDarbouxSymp ξ η ∧
     coneParaMetric (orthogDoubleLift k ξ) (orthogDoubleLift k η) = coneParaMetric ξ η ∧
     orthogDoubleLift k (coneParaK n ξ) = coneParaK n (orthogDoubleLift k ξ)) ∧
    (let gk : GL (Fin n) ℝ := ⟨k.1, k.1ᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp k.2,
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp k.2⟩
     dikinParaMetric (gk • X) (orthogDoubleLift k ξ) (orthogDoubleLift k η) = dikinParaMetric X ξ η ∧
     dikinSymp (gk • X) (orthogDoubleLift k ξ) (orthogDoubleLift k η) = dikinSymp X ξ η) ∧
    (realKKSMoment (orthogDoubleLift k ξ)).1 = k.1 * (realKKSMoment ξ).1 * k.1ᵀ ∧
    kksCoadjointForm A.1 ξ.1.1 ξ.2.1 = Matrix.trace (A.1 * (realKKSMoment ξ).1) := by
  have hkR : k.1 * k.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp k.2
  have hkL : k.1ᵀ * k.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp k.2
  refine ⟨cotangentLiftH_preserves_paraKahler (orthogSymRep n) k z w, ⟨?_, ?_, ?_⟩, ?_, ?_, rfl⟩
  · unfold coneDarbouxSymp orthogDoubleLift orthogSymRep
    change Matrix.trace ((k.1 * ξ.1.1 * k.1ᵀ) * (k.1 * η.2.1 * k.1ᵀ) -
        (k.1 * η.1.1 * k.1ᵀ) * (k.1 * ξ.2.1 * k.1ᵀ)) =
      Matrix.trace (ξ.1.1 * η.2.1 - η.1.1 * ξ.2.1)
    have h1 : (k.1 * ξ.1.1 * k.1ᵀ) * (k.1 * η.2.1 * k.1ᵀ) -
        (k.1 * η.1.1 * k.1ᵀ) * (k.1 * ξ.2.1 * k.1ᵀ) =
        k.1 * (ξ.1.1 * η.2.1 - η.1.1 * ξ.2.1) * k.1ᵀ := by
      calc
        (k.1 * ξ.1.1 * k.1ᵀ) * (k.1 * η.2.1 * k.1ᵀ) -
            (k.1 * η.1.1 * k.1ᵀ) * (k.1 * ξ.2.1 * k.1ᵀ)
            = k.1 * ξ.1.1 * (k.1ᵀ * k.1) * η.2.1 * k.1ᵀ -
              k.1 * η.1.1 * (k.1ᵀ * k.1) * ξ.2.1 * k.1ᵀ := by simp only [mul_assoc]
        _ = k.1 * (ξ.1.1 * η.2.1 - η.1.1 * ξ.2.1) * k.1ᵀ := by
              rw [hkL]; noncomm_ring
    rw [h1, Matrix.trace_mul_cycle, hkL, Matrix.one_mul]
  · unfold coneParaMetric orthogDoubleLift orthogSymRep
    change Matrix.trace ((k.1 * ξ.1.1 * k.1ᵀ) * (k.1 * η.2.1 * k.1ᵀ) +
        (k.1 * η.1.1 * k.1ᵀ) * (k.1 * ξ.2.1 * k.1ᵀ)) =
      Matrix.trace (ξ.1.1 * η.2.1 + η.1.1 * ξ.2.1)
    have h1 : (k.1 * ξ.1.1 * k.1ᵀ) * (k.1 * η.2.1 * k.1ᵀ) +
        (k.1 * η.1.1 * k.1ᵀ) * (k.1 * ξ.2.1 * k.1ᵀ) =
        k.1 * (ξ.1.1 * η.2.1 + η.1.1 * ξ.2.1) * k.1ᵀ := by
      calc
        (k.1 * ξ.1.1 * k.1ᵀ) * (k.1 * η.2.1 * k.1ᵀ) +
            (k.1 * η.1.1 * k.1ᵀ) * (k.1 * ξ.2.1 * k.1ᵀ)
            = k.1 * ξ.1.1 * (k.1ᵀ * k.1) * η.2.1 * k.1ᵀ +
              k.1 * η.1.1 * (k.1ᵀ * k.1) * ξ.2.1 * k.1ᵀ := by simp only [mul_assoc]
        _ = k.1 * (ξ.1.1 * η.2.1 + η.1.1 * ξ.2.1) * k.1ᵀ := by
              rw [hkL]; noncomm_ring
    rw [h1, Matrix.trace_mul_cycle, hkL, Matrix.one_mul]
  · refine Prod.ext (SymmMat.ext rfl) (SymmMat.ext ?_)
    change (orthogSymRep n k (-ξ.2)).1 = -(orthogSymRep n k ξ.2).1
    rw [orthogSymRep_val, orthogSymRep_val]
    change k.1 * (-ξ.2.1) * k.1ᵀ = -(k.1 * ξ.2.1 * k.1ᵀ)
    rw [Matrix.mul_neg, Matrix.neg_mul]
  · intro gk
    have hinv₁ := dikin_metric_gl_congr_invariant gk X ξ.1.1 η.2.1
    have hinv₂ := dikin_metric_gl_congr_invariant gk X η.1.1 ξ.2.1
    refine ⟨?_, ?_⟩
    · unfold dikinParaMetric orthogDoubleLift
      simp_rw [orthogSymRep_val]
      simpa [congruenceAction] using congrArg₂ (· + ·) hinv₁ hinv₂
    · unfold dikinSymp orthogDoubleLift
      simp_rw [orthogSymRep_val]
      simpa [congruenceAction] using congrArg₂ (· - ·) hinv₁ hinv₂
  · unfold realKKSMoment orthogDoubleLift orthogSymRep
    change (k.1 * ξ.1.1 * k.1ᵀ) * (k.1 * ξ.2.1 * k.1ᵀ) -
        (k.1 * ξ.2.1 * k.1ᵀ) * (k.1 * ξ.1.1 * k.1ᵀ) =
      k.1 * (ξ.1.1 * ξ.2.1 - ξ.2.1 * ξ.1.1) * k.1ᵀ
    calc
      (k.1 * ξ.1.1 * k.1ᵀ) * (k.1 * ξ.2.1 * k.1ᵀ) -
          (k.1 * ξ.2.1 * k.1ᵀ) * (k.1 * ξ.1.1 * k.1ᵀ)
          = k.1 * ξ.1.1 * (k.1ᵀ * k.1) * ξ.2.1 * k.1ᵀ -
            k.1 * ξ.2.1 * (k.1ᵀ * k.1) * ξ.1.1 * k.1ᵀ := by simp only [mul_assoc]
      _ = k.1 * (ξ.1.1 * ξ.2.1 - ξ.2.1 * ξ.1.1) * k.1ᵀ := by
            rw [hkL]; noncomm_ring

/-- Submodule of complex skew-Hermitian matrices `𝔲(n) = {A ∈ M_n(ℂ) | Aᴴ = -A}`. -/
def skewHermSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | Aᴴ = -A}
  zero_mem' := by simp [Matrix.conjTranspose_zero]
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Matrix.conjTranspose_add, ha, hb, neg_add]
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change ((r : ℂ) • a)ᴴ = -((r : ℂ) • a)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ha, smul_neg]

/-- Submodule of complex Hermitian matrices `Herm(n) = {A ∈ M_n(ℂ) | Aᴴ = A}`. -/
def hermSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | Aᴴ = A}
  zero_mem' := by simp [Matrix.conjTranspose_zero]
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [Matrix.conjTranspose_add, ha, hb]
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change ((r : ℂ) • a)ᴴ = (r : ℂ) • a
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ha]

/-- Complex skew-Hermitian matrices `𝔲(n) = {A ∈ M_n(ℂ) | Aᴴ = -A}`. -/
abbrev SkewHermMat (n : ℕ) : Type _ := skewHermSubmodule n

/-- Complex Hermitian matrices `Herm(n) = {A ∈ M_n(ℂ) | Aᴴ = A}`. -/
abbrev HermMat (n : ℕ) : Type _ := hermSubmodule n

/-- Skew-Hermitian part `(1/2)(X - Xᴴ)` in `𝔲(n)`. -/
def skewHermPart (X : Matrix (Fin n) (Fin n) ℂ) : SkewHermMat n :=
  ⟨(1 / 2 : ℝ) • (X - Xᴴ), by
    change ((1 / 2 : ℝ) • (X - Xᴴ))ᴴ = -((1 / 2 : ℝ) • (X - Xᴴ))
    rw [real_smul_eq_complex_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, ← smul_neg,
        neg_sub]⟩

/-- Hermitian part `(1/2)(X + Xᴴ)` in `Herm(n)`. -/
def hermPart (X : Matrix (Fin n) (Fin n) ℂ) : HermMat n :=
  ⟨(1 / 2 : ℝ) • (X + Xᴴ), by
    change ((1 / 2 : ℝ) • (X + Xᴴ))ᴴ = (1 / 2 : ℝ) • (X + Xᴴ)
    rw [real_smul_eq_complex_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal, add_comm]⟩

/-- Concrete reductive homogeneous splitting `M_n(ℂ) = 𝔲(n) ⊕ Herm(n)` over `ℝ`. -/
def reductiveSplitComplex (n : ℕ) :
    HomogeneousSplitting ℝ (Matrix (Fin n) (Fin n) ℂ) (SkewHermMat n) (HermMat n) where
  inclH :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  inclM :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  projH :=
    { toFun := skewHermPart
      map_add' := fun X Y => by
        apply Subtype.ext; ext i j
        simp [skewHermPart, Matrix.conjTranspose_add, Complex.real_smul]; ring
      map_smul' := fun r X => by
        apply Subtype.ext; ext i j
        simp [skewHermPart, Matrix.conjTranspose_smul, Complex.real_smul]; ring }
  projM :=
    { toFun := hermPart
      map_add' := fun X Y => by
        apply Subtype.ext; ext i j
        simp [hermPart, Matrix.conjTranspose_add, Complex.real_smul]; ring
      map_smul' := fun r X => by
        apply Subtype.ext; ext i j
        simp [hermPart, Matrix.conjTranspose_smul, Complex.real_smul]; ring }
  projH_inclH ξ := by
    apply Subtype.ext; ext i j
    have hξ : ξ.1ᴴ i j = -ξ.1 i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) ξ.2
    change ((1 / 2 : ℝ) • (ξ.1 - ξ.1ᴴ)) i j = ξ.1 i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, hξ]
    push_cast; ring
  projM_inclM v := by
    apply Subtype.ext; ext i j
    have hv : v.1ᴴ i j = v.1 i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) v.2
    change ((1 / 2 : ℝ) • (v.1 + v.1ᴴ)) i j = v.1 i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, hv]
    push_cast; ring
  projH_inclM v := by
    apply Subtype.ext; ext i j
    have hv : v.1ᴴ i j = v.1 i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) v.2
    change ((1 / 2 : ℝ) • (v.1 - v.1ᴴ)) i j = 0
    simp only [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, hv]
    ring
  projM_inclH ξ := by
    apply Subtype.ext; ext i j
    have hξ : ξ.1ᴴ i j = -ξ.1 i j := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) ξ.2
    change ((1 / 2 : ℝ) • (ξ.1 + ξ.1ᴴ)) i j = 0
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, hξ]
    ring
  split_eq X := by
    ext i j
    change (skewHermPart X).1 i j + (hermPart X).1 i j = X i j
    simp [skewHermPart, hermPart, Complex.real_smul]
    ring

/-- Real-trace orthogonality `Re Tr(A H) = 0` and Lie closure `[𝔲(n), Herm(n)] ⊆ Herm(n)`
and `[Herm(n), Herm(n)] ⊆ 𝔲(n)` for `T*(GL(n,ℂ)/U(n))`. -/
theorem reductive_split_complex_lie_and_orthog (A : SkewHermMat n) (H₁ H₂ : HermMat n) :
    (Matrix.trace (A.1 * H₁.1)).re = 0 ∧
    (A.1 * H₁.1 - H₁.1 * A.1)ᴴ = A.1 * H₁.1 - H₁.1 * A.1 ∧
    (H₁.1 * H₂.1 - H₂.1 * H₁.1)ᴴ = -(H₁.1 * H₂.1 - H₂.1 * H₁.1) := by
  refine ⟨?_, ?_, ?_⟩
  · have htr : (Matrix.trace (A.1 * H₁.1)).re = -(Matrix.trace (A.1 * H₁.1)).re := by
      calc
        (Matrix.trace (A.1 * H₁.1)).re
            = ((Matrix.trace ((A.1 * H₁.1)ᴴ)).re) := by
              rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
        _ = (Matrix.trace (H₁.1ᴴ * A.1ᴴ)).re := by rw [Matrix.conjTranspose_mul]
        _ = (Matrix.trace (H₁.1 * (-A.1))).re := by rw [H₁.2, A.2]
        _ = -(Matrix.trace (H₁.1 * A.1)).re := by rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
        _ = -(Matrix.trace (A.1 * H₁.1)).re := by rw [Matrix.trace_mul_comm]
    linarith
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, H₁.2, A.2]
    noncomm_ring
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, H₁.2, H₂.2]
    noncomm_ring

/-- Isotropy `U(n)` representation on `HermMat n` via `u • V = u V uᴴ`. -/
def unitaryHermRep (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* (HermMat n ≃ₗ[ℝ] HermMat n) where
  toFun u :=
    { toFun := fun V => ⟨u.1 * V.1 * u.1ᴴ, by
        change (u.1 * V.1 * u.1ᴴ)ᴴ = u.1 * V.1 * u.1ᴴ
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          V.2, mul_assoc]⟩
      invFun := fun V => ⟨u.1ᴴ * V.1 * u.1, by
        change (u.1ᴴ * V.1 * u.1)ᴴ = u.1ᴴ * V.1 * u.1
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          V.2, mul_assoc]⟩
      left_inv := fun V => by
        ext1
        have huL : u.1ᴴ * u.1 = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self u
        change u.1ᴴ * (u.1 * V.1 * u.1ᴴ) * u.1 = V.1
        calc
          u.1ᴴ * (u.1 * V.1 * u.1ᴴ) * u.1
              = (u.1ᴴ * u.1) * V.1 * (u.1ᴴ * u.1) := by simp only [mul_assoc]
          _ = V.1 := by rw [huL, one_mul, mul_one]
      right_inv := fun V => by
        ext1
        have huR : u.1 * u.1ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self u
        change u.1 * (u.1ᴴ * V.1 * u.1) * u.1ᴴ = V.1
        calc
          u.1 * (u.1ᴴ * V.1 * u.1) * u.1ᴴ
              = (u.1 * u.1ᴴ) * V.1 * (u.1 * u.1ᴴ) := by simp only [mul_assoc]
          _ = V.1 := by rw [huR, one_mul, mul_one]
      map_add' := fun V W => by apply Subtype.ext; simp [mul_add, add_mul]
      map_smul' := fun r V => by
        apply Subtype.ext
        change u.1 * ((r : ℂ) • V.1) * u.1ᴴ = (r : ℂ) • (u.1 * V.1 * u.1ᴴ)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  map_one' := by
    apply LinearEquiv.ext; intro V; apply Subtype.ext
    change (1 : Matrix.unitaryGroup (Fin n) ℂ).1 * V.1 *
      (1 : Matrix.unitaryGroup (Fin n) ℂ).1ᴴ = V.1
    simp
  map_mul' u₁ u₂ := by
    apply LinearEquiv.ext; intro V; apply Subtype.ext
    change (u₁ * u₂).1 * V.1 * (u₁ * u₂).1ᴴ = u₁.1 * (u₂.1 * V.1 * u₂.1ᴴ) * u₁.1ᴴ
    simp [Matrix.conjTranspose_mul, mul_assoc]

private lemma unitaryHermRep_val (u : Matrix.unitaryGroup (Fin n) ℂ) (V : HermMat n) :
    (unitaryHermRep n u V).1 = u.1 * V.1 * u.1ᴴ := rfl

/-- Doubled-tangent `U(n)` cotangent lift on `HermMat n × HermMat n`. -/
def unitaryDoubleLift (u : Matrix.unitaryGroup (Fin n) ℂ)
    (ξ : HermMat n × HermMat n) : HermMat n × HermMat n :=
  (unitaryHermRep n u ξ.1, unitaryHermRep n u ξ.2)

/-- Complex Para-Kähler involution `K(V, W) = (V, -W)` on `HermMat n × HermMat n`. -/
def complexConeParaK (n : ℕ) : HermMat n × HermMat n →ₗ[ℝ] HermMat n × HermMat n where
  toFun ξ := (ξ.1, -ξ.2)
  map_add' ξ η := Prod.ext rfl (neg_add ξ.2 η.2)
  map_smul' r ξ := Prod.ext rfl (smul_neg r ξ.2).symm

theorem complex_cone_para_k_sq (ξ : HermMat n × HermMat n) :
    complexConeParaK n (complexConeParaK n ξ) = ξ :=
  Prod.ext rfl (neg_neg ξ.2)

/-- Complex BKM-weighted Para-Kähler neutral metric on `HermMat n × HermMat n`. -/
def complexBkmParaMetric (ρ : Matrix (Fin n) (Fin n) ℂ) (ξ η : HermMat n × HermMat n) : ℝ :=
  complexBkmMetric ρ ξ.1.1 η.2.1 + complexBkmMetric ρ η.1.1 ξ.2.1

/-- Complex BKM-weighted KKS / Darboux symplectic 2-form on `HermMat n × HermMat n`. -/
def complexBkmSymp (ρ : Matrix (Fin n) (Fin n) ℂ) (ξ η : HermMat n × HermMat n) : ℝ :=
  complexBkmMetric ρ ξ.1.1 η.2.1 - complexBkmMetric ρ η.1.1 ξ.2.1

/-- Complex `U(n)` KKS momentum map `μ_ℂ(V, W) = [V, W] ∈ 𝔲(n)`. -/
def complexKKSMoment (ξ : HermMat n × HermMat n) : SkewHermMat n :=
  ⟨ξ.1.1 * ξ.2.1 - ξ.2.1 * ξ.1.1,
    (reductive_split_complex_lie_and_orthog ⟨0, by simp⟩ ξ.1 ξ.2).2.2⟩

private lemma complex_bkm_metric_neg_right (ρ A B : Matrix (Fin n) (Fin n) ℂ) :
    complexBkmMetric ρ A (-B) = -complexBkmMetric ρ A B := by
  have hneg_int : complexResolventInvL ρ (-B) = -complexResolventInvL ρ B := by
    unfold complexResolventInvL
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [Matrix.mul_neg, Matrix.neg_mul]
  unfold complexBkmMetric
  rw [hneg_int, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

private lemma complexBkmParaMetric_unitary (u : Matrix.unitaryGroup (Fin n) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (ξ η : HermMat n × HermMat n) :
    complexBkmParaMetric (u.1 * ρ * u.1ᴴ) (unitaryDoubleLift u ξ) (unitaryDoubleLift u η) =
      complexBkmMetric (u.1 * ρ * u.1ᴴ) (u.1 * ξ.1.1 * u.1ᴴ) (u.1 * η.2.1 * u.1ᴴ) +
        complexBkmMetric (u.1 * ρ * u.1ᴴ) (u.1 * η.1.1 * u.1ᴴ) (u.1 * ξ.2.1 * u.1ᴴ) := rfl

private lemma complexBkmSymp_unitary (u : Matrix.unitaryGroup (Fin n) ℂ)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (ξ η : HermMat n × HermMat n) :
    complexBkmSymp (u.1 * ρ * u.1ᴴ) (unitaryDoubleLift u ξ) (unitaryDoubleLift u η) =
      complexBkmMetric (u.1 * ρ * u.1ᴴ) (u.1 * ξ.1.1 * u.1ᴴ) (u.1 * η.2.1 * u.1ᴴ) -
        complexBkmMetric (u.1 * ρ * u.1ᴴ) (u.1 * η.1.1 * u.1ᴴ) (u.1 * ξ.2.1 * u.1ᴴ) := rfl

/-- **Concrete `T*(GL(n,ℂ)/U(n))` Para-Kähler Cotangent Lift Theorem:**
`unitaryHermRep` preserves `ω_can`, `g_Para`, `K² = +1` on `CotangentCarrier ℝ (HermMat n)`,
preserves the BKM Para-Kähler triad `(complexBkmParaMetric, complexConeParaK, complexBkmSymp)`
equivariantly under `ρ ↦ u ρ uᴴ` for all `IsStrictlyPositive ρ`, and makes
`complexKKSMoment` `U(n)`-equivariant. -/
theorem unitary_cotangent_lift_preserves_paraKahler_and_kks
    (u : Matrix.unitaryGroup (Fin n) ℂ) {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ)
    (z w : CotangentCarrier ℝ (HermMat n)) (ξ η : HermMat n × HermMat n) :
    (omegaCan (cotangentLiftH (unitaryHermRep n) u z) (cotangentLiftH (unitaryHermRep n) u w) = omegaCan z w ∧
     gPara (cotangentLiftH (unitaryHermRep n) u z) (cotangentLiftH (unitaryHermRep n) u w) = gPara z w ∧
     cotangentLiftH (unitaryHermRep n) u (paraInvolution ℝ (HermMat n) z) =
       paraInvolution ℝ (HermMat n) (cotangentLiftH (unitaryHermRep n) u z)) ∧
    (complexBkmSymp ρ ξ η = -complexBkmSymp ρ η ξ ∧
     complexBkmParaMetric ρ (complexConeParaK n ξ) η = complexBkmSymp ρ ξ η ∧
     complexBkmParaMetric ρ (complexConeParaK n ξ) η +
       complexBkmParaMetric ρ ξ (complexConeParaK n η) = 0 ∧
     complexBkmSymp ρ (complexConeParaK n ξ) (complexConeParaK n η) = -complexBkmSymp ρ ξ η) ∧
    (complexBkmParaMetric (u.1 * ρ * u.1ᴴ) (unitaryDoubleLift u ξ) (unitaryDoubleLift u η) =
       complexBkmParaMetric ρ ξ η ∧
     complexBkmSymp (u.1 * ρ * u.1ᴴ) (unitaryDoubleLift u ξ) (unitaryDoubleLift u η) =
       complexBkmSymp ρ ξ η ∧
     unitaryDoubleLift u (complexConeParaK n ξ) = complexConeParaK n (unitaryDoubleLift u ξ)) ∧
    (complexKKSMoment (unitaryDoubleLift u ξ)).1 = u.1 * (complexKKSMoment ξ).1 * u.1ᴴ := by
  have huL : u.1ᴴ * u.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self u
  refine ⟨cotangentLiftH_preserves_paraKahler (unitaryHermRep n) u z w, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold complexBkmSymp; abel
  · unfold complexBkmParaMetric complexBkmSymp
    change complexBkmMetric ρ ξ.1.1 η.2.1 + complexBkmMetric ρ η.1.1 (-ξ.2.1) = _
    rw [complex_bkm_metric_neg_right]; abel
  · unfold complexBkmParaMetric
    change (complexBkmMetric ρ ξ.1.1 η.2.1 + complexBkmMetric ρ η.1.1 (-ξ.2.1)) +
      (complexBkmMetric ρ ξ.1.1 (-η.2.1) + complexBkmMetric ρ η.1.1 ξ.2.1) = 0
    rw [complex_bkm_metric_neg_right, complex_bkm_metric_neg_right]; abel
  · unfold complexBkmSymp
    change complexBkmMetric ρ ξ.1.1 (-η.2.1) - complexBkmMetric ρ η.1.1 (-ξ.2.1) =
      -(complexBkmMetric ρ ξ.1.1 η.2.1 - complexBkmMetric ρ η.1.1 ξ.2.1)
    rw [complex_bkm_metric_neg_right, complex_bkm_metric_neg_right]; abel
  · have h1 := (complex_bkm_metric_strict_pos_and_unitary_invariant hρ u ξ.1.1 η.2.1).2.2
    have h2 := (complex_bkm_metric_strict_pos_and_unitary_invariant hρ u η.1.1 ξ.2.1).2.2
    exact (complexBkmParaMetric_unitary u ρ ξ η).trans (congrArg₂ (· + ·) h1 h2)
  · have h1 := (complex_bkm_metric_strict_pos_and_unitary_invariant hρ u ξ.1.1 η.2.1).2.2
    have h2 := (complex_bkm_metric_strict_pos_and_unitary_invariant hρ u η.1.1 ξ.2.1).2.2
    exact (complexBkmSymp_unitary u ρ ξ η).trans (congrArg₂ (· - ·) h1 h2)
  · refine Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)
    change u.1 * (-ξ.2.1) * u.1ᴴ = -(u.1 * ξ.2.1 * u.1ᴴ)
    rw [Matrix.mul_neg, Matrix.neg_mul]
  · change (u.1 * ξ.1.1 * u.1ᴴ) * (u.1 * ξ.2.1 * u.1ᴴ) -
        (u.1 * ξ.2.1 * u.1ᴴ) * (u.1 * ξ.1.1 * u.1ᴴ) =
      u.1 * (ξ.1.1 * ξ.2.1 - ξ.2.1 * ξ.1.1) * u.1ᴴ
    calc
      (u.1 * ξ.1.1 * u.1ᴴ) * (u.1 * ξ.2.1 * u.1ᴴ) -
          (u.1 * ξ.2.1 * u.1ᴴ) * (u.1 * ξ.1.1 * u.1ᴴ)
          = u.1 * ξ.1.1 * (u.1ᴴ * u.1) * ξ.2.1 * u.1ᴴ -
            u.1 * ξ.2.1 * (u.1ᴴ * u.1) * ξ.1.1 * u.1ᴴ := by simp only [mul_assoc]
      _ = u.1 * (ξ.1.1 * ξ.2.1 - ξ.2.1 * ξ.1.1) * u.1ᴴ := by
            rw [huL]; noncomm_ring

end Topic3ConcreteParaKahlerCotangentLifts

section Topic4TubeDomainKahlerHessianAndPluriharmonicity

variable {n : ℕ}

private abbrev MatC (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Tube-domain Kähler potential `Ψ(Z) = -Real.log ((opIm Z).det.re)` on `Matrix (Fin n) (Fin n) ℂ`. -/
def tubeLogDetPotential (Z : MatC n) : ℝ :=
  -Real.log ((opIm Z).det.re)

/-- On `(opIm Z).PosDef`, `tubeLogDetPotential Z = negLogDet (opIm Z)`. -/
theorem tube_log_det_potential_eq_neg_log_det (Z : MatC n) (hZ : (opIm Z).PosDef) :
    tubeLogDetPotential Z = negLogDet (opIm Z) := by
  have hdet := pos_def_det_re_pos_im_zero (opIm Z) hZ
  have hnorm : ‖(opIm Z).det‖ = (opIm Z).det.re := by
    have heq : (opIm Z).det = ((opIm Z).det.re : ℂ) := by
      apply Complex.ext
      · exact (Complex.ofReal_re ((opIm Z).det.re)).symm
      · exact hdet.2.trans (Complex.ofReal_im ((opIm Z).det.re)).symm
    nth_rw 1 [heq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdet.1]
  unfold tubeLogDetPotential negLogDet
  rw [hnorm]

/-- Real Fréchet Wirtinger operator `∂_V F(Z) = (1/2) (D_V F(Z) - i D_{i V} F(Z))`
for `F : MatC n → ℝ`. -/
def wirtingerDelReal (F : MatC n → ℝ) (Z V : MatC n) : ℂ :=
  (1 / 2 : ℂ) * ((fderiv ℝ F Z V : ℂ) - Complex.I * (fderiv ℝ F Z (Complex.I • V) : ℂ))

/-- Real Fréchet Wirtinger operator `∂̄_W F(Z) = (1/2) (D_W F(Z) + i D_{i W} F(Z))`
for `F : MatC n → ℝ`. -/
def wirtingerDelBarReal (F : MatC n → ℝ) (Z W : MatC n) : ℂ :=
  (1 / 2 : ℂ) * ((fderiv ℝ F Z W : ℂ) + Complex.I * (fderiv ℝ F Z (Complex.I • W) : ℂ))

/-- Complex-valued Fréchet Wirtinger operator `∂_V G(Z) = (1/2) (D_V G(Z) - i D_{i V} G(Z))`
for `G : MatC n → ℂ`. -/
def wirtingerDelComplex (G : MatC n → ℂ) (Z V : MatC n) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ G Z V - Complex.I * fderiv ℝ G Z (Complex.I • V))

/-- Genuine Fréchet mixed second derivative `∂_V ∂̄_W F(Z)`. -/
def wirtingerMixedSecondFDeriv (F : MatC n → ℝ) (Z V W : MatC n) : ℂ :=
  wirtingerDelComplex (fun Z' => wirtingerDelBarReal F Z' W) Z V

/-- `ℂ`-sesquilinear tube Levi form `(1/4) Tr(Y⁻¹ V Y⁻¹ Wᴴ)` (`Y = opIm Z`). -/
def tubeLeviForm (Z V W : MatC n) : ℂ :=
  (1 / 4 : ℂ) * Matrix.trace ((opIm Z)⁻¹ * V * (opIm Z)⁻¹ * Wᴴ)

/-- Real Riemannian tube Kähler metric `(1/4) Re Tr(Y⁻¹ V Y⁻¹ Wᴴ)`. -/
def tubeKahlerMetric (Z V W : MatC n) : ℝ :=
  (tubeLeviForm Z V W).re

/-- Imaginary tube Kähler 2-form `(1/4) Im Tr(Y⁻¹ V Y⁻¹ Wᴴ)`. -/
def tubeKahlerForm (Z V W : MatC n) : ℝ :=
  (tubeLeviForm Z V W).im

lemma opIm_apply_I_smul (W : MatC n) :
    opIm (Complex.I • W) = (1 / 2 : ℂ) • (W + Wᴴ) := by
  unfold opIm opKernel
  have hs : star (Complex.I • W) = (-Complex.I) • Wᴴ := by
    rw [star_smul, Complex.star_def, Complex.conj_I]
    rfl
  rw [hs, smul_sub, smul_smul, smul_smul]
  have h1 : -(Complex.I / 2 : ℂ) * Complex.I = (1 / 2 : ℂ) := by
    calc
      -(Complex.I / 2 : ℂ) * Complex.I = -(Complex.I * Complex.I) / 2 := by ring
      _ = -(-1 : ℂ) / 2 := by rw [Complex.I_mul_I]
      _ = (1 / 2 : ℂ) := by ring
  have h2 : -(Complex.I / 2 : ℂ) * (-Complex.I) = -(1 / 2 : ℂ) := by
    calc
      -(Complex.I / 2 : ℂ) * (-Complex.I) = (Complex.I * Complex.I) / 2 := by ring
      _ = (-1 : ℂ) / 2 := by rw [Complex.I_mul_I]
      _ = -(1 / 2 : ℂ) := by ring
  rw [h1, h2, neg_smul, sub_neg_eq_add, smul_add]

private lemma opIm_apply_local (M : MatC n) (i j : Fin n) :
    opIm M i j = -(Complex.I / 2 : ℂ) * (M i j - starRingEnd ℂ (M j i)) := rfl

lemma wirtinger_opIm_del_combo (V : MatC n) :
    (1 / 2 : ℂ) • (opIm V - Complex.I • opIm (Complex.I • V)) = -(Complex.I / 2 : ℂ) • V := by
  ext i j
  change (1 / 2 : ℂ) * (opIm V i j - Complex.I * opIm (Complex.I • V) i j) =
    -(Complex.I / 2 : ℂ) * V i j
  rw [opIm_apply_local V i j, opIm_apply_local (Complex.I • V) i j]
  change (1 / 2 : ℂ) * (-(Complex.I / 2 : ℂ) * (V i j - starRingEnd ℂ (V j i)) -
    Complex.I * (-(Complex.I / 2 : ℂ) * (Complex.I * V i j - starRingEnd ℂ (Complex.I * V j i)))) =
    -(Complex.I / 2 : ℂ) * V i j
  rw [map_mul, Complex.conj_I]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  rw [hI3]
  ring

lemma wirtinger_opIm_delBar_combo (W : MatC n) :
    (1 / 2 : ℂ) • (opIm W + Complex.I • opIm (Complex.I • W)) = (Complex.I / 2 : ℂ) • Wᴴ := by
  ext i j
  change (1 / 2 : ℂ) * (opIm W i j + Complex.I * opIm (Complex.I • W) i j) =
    (Complex.I / 2 : ℂ) * starRingEnd ℂ (W j i)
  rw [opIm_apply_local W i j, opIm_apply_local (Complex.I • W) i j]
  change (1 / 2 : ℂ) * (-(Complex.I / 2 : ℂ) * (W i j - starRingEnd ℂ (W j i)) +
    Complex.I * (-(Complex.I / 2 : ℂ) * (Complex.I * W i j - starRingEnd ℂ (Complex.I * W j i)))) =
    (Complex.I / 2 : ℂ) * starRingEnd ℂ (W j i)
  rw [map_mul, Complex.conj_I]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ring_nf
  rw [hI3]
  ring

private lemma trace_herm_mul_im_zero {A B : MatC n} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.trace (A * B)).im = 0 := by
  have hconj : star (Matrix.trace (A * B)) = Matrix.trace (A * B) := by
    calc
      star (Matrix.trace (A * B)) = Matrix.trace ((A * B)ᴴ) := (Matrix.trace_conjTranspose _).symm
      _ = Matrix.trace (Bᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = Matrix.trace (B * A) := by rw [hB.eq, hA.eq]
      _ = Matrix.trace (A * B) := Matrix.trace_mul_comm B A
  exact Complex.conj_eq_iff_im.mp hconj

theorem wirtingerDelBarReal_tubeLogDetPotential [NeZero n] {Z : MatC n}
    (hZ : (opIm Z).PosDef) (W : MatC n) :
    wirtingerDelBarReal tubeLogDetPotential Z W =
      -(Complex.I / 2 : ℂ) * Matrix.trace ((opIm Z)⁻¹ * Wᴴ) := by
  obtain ⟨r, hr, hball⟩ := isOpen_opIm_posDef_ball hZ
  have hEq : (fun Z' : MatC n => tubeLogDetPotential Z') =ᶠ[𝓝 Z]
      fun Z' => negLogDet (opIm Z') := by
    filter_upwards [Metric.ball_mem_nhds Z hr] with Z' hZ'
    rw [Metric.mem_ball, dist_eq_norm] at hZ'
    exact tube_log_det_potential_eq_neg_log_det Z' (hball Z' hZ')
  have hfd : HasFDerivAt (tubeLogDetPotential (n := n))
      ((logDetDifferential (opIm Z)).comp opImCLM) Z :=
    (has_fderiv_at_siegel_log_det Z hZ).congr_of_eventuallyEq hEq
  have hf_apply (H : MatC n) :
      fderiv ℝ tubeLogDetPotential Z H = -(Matrix.trace ((opIm Z)⁻¹ * opIm H)).re := by
    rw [hfd.fderiv]
    rfl
  have h_im0 (H : MatC n) : (Matrix.trace ((opIm Z)⁻¹ * opIm H)).im = 0 :=
    trace_herm_mul_im_zero hZ.inv.isHermitian (isSelfAdjoint_opIm H)
  have h_real (H : MatC n) :
      ((fderiv ℝ tubeLogDetPotential Z H : ℝ) : ℂ) = -Matrix.trace ((opIm Z)⁻¹ * opIm H) := by
    rw [hf_apply]
    apply Complex.ext
    · simp
    · simp [h_im0 H]
  unfold wirtingerDelBarReal
  rw [h_real W, h_real (Complex.I • W)]
  calc
    (1 / 2 : ℂ) * (-Matrix.trace ((opIm Z)⁻¹ * opIm W) +
        Complex.I * -Matrix.trace ((opIm Z)⁻¹ * opIm (Complex.I • W)))
        = -Matrix.trace ((opIm Z)⁻¹ *
            ((1 / 2 : ℂ) • (opIm W + Complex.I • opIm (Complex.I • W)))) := by
          rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul,
            Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
          ring
    _ = -Matrix.trace ((opIm Z)⁻¹ * ((Complex.I / 2 : ℂ) • Wᴴ)) := by
          rw [wirtinger_opIm_delBar_combo W]
    _ = -(Complex.I / 2 : ℂ) * Matrix.trace ((opIm Z)⁻¹ * Wᴴ) := by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

/-- **Genuine Fréchet Mixed Second Derivative Theorem (`∂_V ∂̄_W Ψ(Z) = (1/4) Tr(Y⁻¹ V Y⁻¹ Wᴴ)`):**
Valid for **all** `Z ∈ ℍ(M_n(ℂ))` (`(opIm Z).PosDef`, without assuming `Zᵀ = Z`). -/
theorem wirtingerMixedSecondFDeriv_tubeLogDetPotential [NeZero n] {Z : MatC n}
    (hZ : (opIm Z).PosDef) (V W : MatC n) :
    wirtingerMixedSecondFDeriv tubeLogDetPotential Z V W = tubeLeviForm Z V W := by
  obtain ⟨r, hr, hball⟩ := isOpen_opIm_posDef_ball hZ
  have hEv : (fun Z' : MatC n => wirtingerDelBarReal tubeLogDetPotential Z' W) =ᶠ[𝓝 Z]
      fun Z' => -(Complex.I / 2 : ℂ) * Matrix.trace ((opIm Z')⁻¹ * Wᴴ) := by
    filter_upwards [Metric.ball_mem_nhds Z hr] with Z' hZ'
    rw [Metric.mem_ball, dist_eq_norm] at hZ'
    exact wirtingerDelBarReal_tubeLogDetPotential (hball Z' hZ') W
  let traceC : MatC n →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  let RmulW : MatC n →L[ℝ] MatC n :=
    ((ContinuousLinearMap.mul ℂ (MatC n)).flip Wᴴ).restrictScalars ℝ
  let cMul : ℂ →L[ℝ] ℂ := (-(Complex.I / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hOpImInv : HasFDerivAt (fun Z' : MatC n => (opIm Z')⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (MatC n) (opIm Z)⁻¹ (opIm Z)⁻¹).comp opImCLM) Z :=
    (hasFDerivAt_matrix_inv (opIm Z) hZ.isUnit).comp Z opImCLM.hasFDerivAt
  have hG : HasFDerivAt (fun Z' : MatC n => -(Complex.I / 2 : ℂ) * Matrix.trace ((opIm Z')⁻¹ * Wᴴ))
      (cMul.comp (traceC.comp (RmulW.comp
        ((-ContinuousLinearMap.mulLeftRight ℝ (MatC n) (opIm Z)⁻¹ (opIm Z)⁻¹).comp opImCLM)))) Z :=
    (cMul.hasFDerivAt.comp _ (traceC.hasFDerivAt.comp _ (RmulW.hasFDerivAt.comp _ hOpImInv)))
  have hG' := hG.congr_of_eventuallyEq hEv
  have hfd_apply (H : MatC n) :
      fderiv ℝ (fun Z' => wirtingerDelBarReal tubeLogDetPotential Z' W) Z H =
        (Complex.I / 2 : ℂ) * Matrix.trace ((opIm Z)⁻¹ * opIm H * (opIm Z)⁻¹ * Wᴴ) := by
    rw [hG'.fderiv]
    simp only [cMul, traceC, RmulW, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_restrictScalars', Function.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.traceLinearMap_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      smul_eq_mul, Matrix.neg_mul, Matrix.trace_neg]
    rw [show opImCLM H = opIm H from rfl]
    simp only [mul_neg, neg_mul, neg_neg]
  unfold wirtingerMixedSecondFDeriv wirtingerDelComplex tubeLeviForm
  rw [hfd_apply V, hfd_apply (Complex.I • V)]
  calc
    (1 / 2 : ℂ) * ((Complex.I / 2 : ℂ) * Matrix.trace ((opIm Z)⁻¹ * opIm V * (opIm Z)⁻¹ * Wᴴ) -
        Complex.I * ((Complex.I / 2 : ℂ) *
          Matrix.trace ((opIm Z)⁻¹ * opIm (Complex.I • V) * (opIm Z)⁻¹ * Wᴴ)))
        = (Complex.I / 2 : ℂ) * Matrix.trace ((opIm Z)⁻¹ *
            ((1 / 2 : ℂ) • (opIm V - Complex.I • opIm (Complex.I • V))) * (opIm Z)⁻¹ * Wᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
          have hsc : ∀ a b : ℂ,
              (1 / 2 : ℂ) * ((Complex.I / 2 : ℂ) * a - Complex.I * ((Complex.I / 2 : ℂ) * b)) =
                (Complex.I / 2 : ℂ) * ((1 / 2 : ℂ) * (a - Complex.I * b)) := fun a b => by
            simp only [mul_sub]; ac_rfl
          exact hsc _ _
    _ = (Complex.I / 2 : ℂ) *
          Matrix.trace ((opIm Z)⁻¹ * (-(Complex.I / 2 : ℂ) • V) * (opIm Z)⁻¹ * Wᴴ) := by
          rw [wirtinger_opIm_del_combo V]
    _ = (1 / 4 : ℂ) * Matrix.trace ((opIm Z)⁻¹ * V * (opIm Z)⁻¹ * Wᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
          calc
            (Complex.I / 2 : ℂ) * (-(Complex.I / 2 : ℂ) *
                Matrix.trace ((opIm Z)⁻¹ * V * (opIm Z)⁻¹ * Wᴴ))
                = (-(Complex.I * Complex.I) / 4 : ℂ) *
                    Matrix.trace ((opIm Z)⁻¹ * V * (opIm Z)⁻¹ * Wᴴ) := by
                  have hsc : (Complex.I / 2 : ℂ) * -(Complex.I / 2 : ℂ) =
                      -(Complex.I * Complex.I) / 4 := by
                    simp only [mul_neg, div_mul_div_comm, neg_div]
                    norm_num
                  rw [← mul_assoc, hsc]
            _ = (1 / 4 : ℂ) * Matrix.trace ((opIm Z)⁻¹ * V * (opIm Z)⁻¹ * Wᴴ) := by
                  rw [Complex.I_mul_I]
                  norm_num

private lemma trace_mul_conjTranspose_re_pos_local {A : MatC n} (hA : A ≠ 0) :
    0 < (Matrix.trace (A * Aᴴ)).re := by
  have hnorm : Matrix.trace (A * Aᴴ) = ∑ i : Fin n, ∑ j : Fin n, (Complex.normSq (A i j) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj]
  have hre : (Matrix.trace (A * Aᴴ)).re = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A i j) := by
    rw [hnorm, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
  rw [hre]
  have hex : ∃ i j : Fin n, A i j ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hA (Matrix.ext hall)
  rcases hex with ⟨i₀, j₀, hij₀⟩
  have hterm : 0 < Complex.normSq (A i₀ j₀) := Complex.normSq_pos.mpr hij₀
  have hle : Complex.normSq (A i₀ j₀) ≤ ∑ j : Fin n, Complex.normSq (A i₀ j) :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (A i₀ j)) (Finset.mem_univ j₀)
  have hle2 : ∑ j : Fin n, Complex.normSq (A i₀ j) ≤
      ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A i j) :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
      (Finset.mem_univ i₀)
  linarith

private lemma tubeLeviForm_smul_left {Z : MatC n} (c : ℂ) (V W : MatC n) :
    tubeLeviForm Z (c • V) W = c * tubeLeviForm Z V W := by
  unfold tubeLeviForm
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  exact mul_left_comm _ _ _

private lemma tubeLeviForm_smul_right {Z : MatC n} (c : ℂ) (V W : MatC n) :
    tubeLeviForm Z V (c • W) = star c * tubeLeviForm Z V W := by
  unfold tubeLeviForm
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  exact mul_left_comm _ _ _

/-- Properties of the Levi form, Kähler metric, and Kähler 2-form on `(opIm Z).PosDef`:
`ℂ`-sesquilinearity, Hermiticity, strict positivity `0 < tubeKahlerMetric Z V V`,
and Kähler compatibilities `g(J V, W) = -ω(V, W)` and `g(V, J W) = ω(V, W)`. -/
private lemma trace_sq_mul_conjTranspose_eq_local (S V : MatC n) (hSH : Sᴴ = S) :
    Matrix.trace ((S * S) * V * (S * S) * Vᴴ) = Matrix.trace ((S * V * S) * (S * V * S)ᴴ) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSH]
  have h1 : (S * S) * V * (S * S) * Vᴴ = S * (S * V * S * (S * Vᴴ)) := by simp only [mul_assoc]
  rw [h1, Matrix.trace_mul_comm S]
  simp only [mul_assoc]

private lemma tube_kahler_metric_pos_local {Z : MatC n} (hZ : (opIm Z).PosDef)
    {V : MatC n} (hV : V ≠ 0) :
    0 < tubeKahlerMetric Z V V := by
  have hS_pos : (opIm Z)⁻¹.PosDef := hZ.inv
  have hS_sq : CFC.sqrt (opIm Z)⁻¹ * CFC.sqrt (opIm Z)⁻¹ = (opIm Z)⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hS_pos.posSemidef.nonneg
  have hSH : (CFC.sqrt (opIm Z)⁻¹)ᴴ = CFC.sqrt (opIm Z)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (opIm Z)⁻¹)).isHermitian.eq
  have hSunit : IsUnit (CFC.sqrt (opIm Z)⁻¹) :=
    (CFC.isUnit_sqrt_iff _ hS_pos.posSemidef.nonneg).2 hS_pos.isUnit
  have hSdet : IsUnit (CFC.sqrt (opIm Z)⁻¹).det := (Matrix.isUnit_iff_isUnit_det _).mp hSunit
  generalize CFC.sqrt (opIm Z)⁻¹ = S at hS_sq hSH hSdet
  let A : MatC n := S * V * S
  have hA_ne : A ≠ 0 := by
    intro h0
    apply hV
    calc
      V = (S⁻¹ * S) * V * (S * S⁻¹) := by
            rw [Matrix.nonsing_inv_mul S hSdet, Matrix.mul_nonsing_inv S hSdet, one_mul, mul_one]
      _ = S⁻¹ * A * S⁻¹ := by dsimp [A]; simp only [mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have htr : Matrix.trace ((opIm Z)⁻¹ * V * (opIm Z)⁻¹ * Vᴴ) = Matrix.trace (A * Aᴴ) := by
    rw [← hS_sq]
    exact trace_sq_mul_conjTranspose_eq_local S V hSH
  have hpos_tr : 0 < (Matrix.trace (A * Aᴴ)).re :=
    trace_mul_conjTranspose_re_pos_local hA_ne
  unfold tubeKahlerMetric tubeLeviForm
  rw [htr]
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
    Complex.one_im, zero_div, zero_mul, sub_zero]
  exact mul_pos (by norm_num) hpos_tr

/-- Properties of the Levi form, Kähler metric, and Kähler 2-form on `(opIm Z).PosDef`:
`ℂ`-sesquilinearity, Hermiticity, strict positivity `0 < tubeKahlerMetric Z V V`,
and Kähler compatibilities `g(J V, W) = -ω(V, W)` and `g(V, J W) = ω(V, W)`. -/
theorem tube_levi_kahler_triad {Z : MatC n} (hZ : (opIm Z).PosDef)
    (c : ℂ) (V W : MatC n) :
    tubeLeviForm Z (c • V) W = c * tubeLeviForm Z V W ∧
    tubeLeviForm Z V (c • W) = star c * tubeLeviForm Z V W ∧
    star (tubeLeviForm Z V W) = tubeLeviForm Z W V ∧
    (V ≠ 0 → 0 < tubeKahlerMetric Z V V) ∧
    tubeKahlerMetric Z (Complex.I • V) W = -tubeKahlerForm Z V W ∧
    tubeKahlerMetric Z V (Complex.I • W) = tubeKahlerForm Z V W := by
  have hYinv : (opIm Z)⁻¹ᴴ = (opIm Z)⁻¹ := hZ.inv.isHermitian.eq
  refine ⟨tubeLeviForm_smul_left c V W, tubeLeviForm_smul_right c V W, ?_,
    fun hV => tube_kahler_metric_pos_local hZ hV, ?_, ?_⟩
  · unfold tubeLeviForm
    rw [star_mul, show star (1 / 4 : ℂ) = (1 / 4 : ℂ) by simp, mul_comm,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hYinv]
    congr 1
    simp only [← mul_assoc]
    rw [Matrix.trace_mul_comm (W * (opIm Z)⁻¹ * Vᴴ) (opIm Z)⁻¹]
    simp only [← mul_assoc]
  · unfold tubeKahlerMetric tubeKahlerForm
    rw [tubeLeviForm_smul_left Complex.I V W, Complex.mul_re, Complex.I_re, Complex.I_im]
    simp
  · unfold tubeKahlerMetric tubeKahlerForm
    rw [tubeLeviForm_smul_right Complex.I V W, Complex.star_def, Complex.conj_I, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    simp

/-- Smoothness and complex differentiability of `Matrix.det : MatC n → ℂ`. -/
theorem contDiff_complex_det :
    ContDiff ℂ ⊤ (Matrix.det : MatC n → ℂ) := by
  classical
  have heval (i j : Fin n) : ContDiff ℂ ⊤ (fun A : MatC n => A i j) :=
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.contDiff
  have hprod (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
      ContDiff ℂ ⊤ (fun A : MatC n => ∏ i ∈ s, A (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simp [contDiff_const]
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (heval (σ a) a).mul ih
  change ContDiff ℂ ⊤ (fun A : MatC n => A.det)
  simp_rw [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (hprod σ Finset.univ)

theorem differentiable_complex_det :
    Differentiable ℂ (Matrix.det : MatC n → ℂ) :=
  contDiff_complex_det.differentiable (by decide)

/-- **Pluriharmonicity of `log ‖f Z‖` for Any `C²` Holomorphic `f` (`f Z ≠ 0`):**
`wirtingerMixedSecondFDeriv (fun Z' => Real.log ‖f Z'‖) Z V W = 0`. -/
theorem wirtingerMixedSecondFDeriv_log_norm_holomorphic {f : MatC n → ℂ} {Z : MatC n}
    (hf : ContDiffAt ℂ 2 f Z) (hf0 : f Z ≠ 0) (V W : MatC n) :
    wirtingerMixedSecondFDeriv (fun Z' => Real.log ‖f Z'‖) Z V W = 0 := by
  have hf_diffAt : DifferentiableAt ℂ f Z := hf.differentiableAt (by decide)
  have hf_ev_c2 : ∀ᶠ Z' in 𝓝 Z, ContDiffAt ℂ 2 f Z' := hf.eventually (by decide)
  have hf_ev_diff : ∀ᶠ Z' in 𝓝 Z, DifferentiableAt ℂ f Z' :=
    hf_ev_c2.mono fun _ h => h.differentiableAt (by decide)
  have hcont : ContinuousAt f Z := hf_diffAt.continuousAt
  have hne : ∀ᶠ Z' in 𝓝 Z, f Z' ≠ 0 := hcont.eventually_ne hf0
  have hEv : (fun Z' : MatC n => wirtingerDelBarReal (fun Z'' => Real.log ‖f Z''‖) Z' W) =ᶠ[𝓝 Z]
      fun Z' => (1 / 2 : ℂ) * star (fderiv ℂ f Z' W / f Z') := by
    filter_upwards [hf_ev_diff, hne] with Z' hf' hne'
    have hfd_C : HasFDerivAt f (fderiv ℂ f Z') Z' := hf'.hasFDerivAt
    have hfd_R : HasFDerivAt f ((fderiv ℂ f Z').restrictScalars ℝ) Z' :=
      hfd_C.restrictScalars ℝ
    let reDivCLM : ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun u : ℂ => (u / f Z').re
        map_add' := fun u v => by simp [add_div]
        map_smul' := fun r u => by
          simp only [RingHom.id_apply, Complex.real_smul, mul_div_assoc]
          exact Complex.re_ofReal_mul r (u / f Z') }
    have hfd_log : HasFDerivAt (fun Z'' => Real.log ‖f Z''‖)
        (reDivCLM.comp ((fderiv ℂ f Z').restrictScalars ℝ)) Z' := by
      have hline : ∀ H : MatC n,
          HasDerivAt (fun t : ℝ => Real.log ‖f (Z' + t • H)‖)
            (((fderiv ℂ f Z' H) / f Z').re) 0 := by
        intro H
        have hl : HasDerivAt (fun t : ℝ => Z' + t • H) H 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add Z'
        have hfd_R0 : HasFDerivAt f ((fderiv ℂ f Z').restrictScalars ℝ) (Z' + (0 : ℝ) • H) := by
          simpa using hfd_R
        have hcomp : HasDerivAt (fun t : ℝ => f (Z' + t • H)) (fderiv ℂ f Z' H) 0 := by
          simpa [Function.comp_def] using hfd_R0.comp_hasDerivAt 0 hl
        have hnorm_sq : HasDerivAt (fun t : ℝ => ‖f (Z' + t • H)‖ ^ 2)
            (2 * inner ℝ (f Z') (fderiv ℂ f Z' H)) 0 := by
          simpa using hcomp.norm_sq
        have hlog : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (‖f (Z' + y • H)‖ ^ 2))
            ((1 / 2 : ℝ) * (2 * inner ℝ (f Z') (fderiv ℂ f Z' H) / ‖f Z'‖ ^ 2)) 0 := by
          have := (hnorm_sq.log (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hne'))).const_mul (1 / 2 : ℝ)
          simpa using this
        have hinner : inner ℝ (f Z') (fderiv ℂ f Z' H) =
            ‖f Z'‖ ^ 2 * ((fderiv ℂ f Z' H) / f Z').re := by
          rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.div_re, Complex.normSq_apply]
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          have hns : (f Z').re * (f Z').re + (f Z').im * (f Z').im ≠ 0 :=
            (Complex.normSq_pos.mpr hne').ne'
          have hsq : (f Z').re ^ 2 + (f Z').im ^ 2 =
              (f Z').re * (f Z').re + (f Z').im * (f Z').im := by
            rw [sq, sq]
          rw [← hsq]
          have hns' : (f Z').re ^ 2 + (f Z').im ^ 2 ≠ 0 := by rw [hsq]; exact hns
          field_simp [hns']
          rw [sub_neg_eq_add]
        rw [hinner] at hlog
        convert hlog using 1
        · ext t; rw [Real.log_pow]; ring
        · field_simp [norm_ne_zero_iff.mpr hne']
      have hdiff_log : DifferentiableAt ℝ (fun Z'' => Real.log ‖f Z''‖) Z' :=
        (hfd_R.differentiableAt.norm ℝ hne').log (norm_ne_zero_iff.mpr hne')
      have hfderiv_eq : fderiv ℝ (fun Z'' => Real.log ‖f Z''‖) Z' =
          reDivCLM.comp ((fderiv ℂ f Z').restrictScalars ℝ) := by
        ext H
        have hl : HasDerivAt (fun t : ℝ => Z' + t • H) H 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add Z'
        have hdl : HasFDerivAt (fun Z'' => Real.log ‖f Z''‖)
            (fderiv ℝ (fun Z'' => Real.log ‖f Z''‖) Z') (Z' + (0 : ℝ) • H) := by
          simpa using hdiff_log.hasFDerivAt
        have hc := hdl.comp_hasDerivAt (0 : ℝ) hl
        simpa [Function.comp_def, reDivCLM] using hc.unique (hline H)
      rw [← hfderiv_eq]
      exact hdiff_log.hasFDerivAt
    have hf_apply (H : MatC n) :
        fderiv ℝ (fun Z'' => Real.log ‖f Z''‖) Z' H = ((fderiv ℂ f Z' H) / f Z').re := by
      rw [hfd_log.fderiv]
      rfl
    unfold wirtingerDelBarReal
    rw [hf_apply W, hf_apply (Complex.I • W), map_smul, smul_eq_mul, mul_div_assoc]
    let u := fderiv ℂ f Z' W / f Z'
    change (1 / 2 : ℂ) * ((u.re : ℂ) + Complex.I * ((Complex.I * u).re : ℂ)) =
      (1 / 2 : ℂ) * star u
    congr 1
    apply Complex.ext <;> simp [Complex.star_def]
  have hDiff_fderiv : DifferentiableAt ℂ (fun Z' => fderiv ℂ f Z' W / f Z') Z := by
    have hfderiv_diff : DifferentiableAt ℂ (fun Z' => fderiv ℂ f Z') Z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
    have hW_const : DifferentiableAt ℂ (fun _ : MatC n => W) Z := differentiableAt_const W
    have hnum_diff : DifferentiableAt ℂ (fun Z' => fderiv ℂ f Z' W) Z :=
      hfderiv_diff.clm_apply hW_const
    change DifferentiableAt ℂ (fun Z' => fderiv ℂ f Z' W * (f Z')⁻¹) Z
    exact hnum_diff.mul (hf_diffAt.inv hf0)
  let φ : MatC n → ℂ := fun Z' => fderiv ℂ f Z' W / f Z'
  let halfCLM : ℂ →L[ℝ] ℂ := ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hφ_fd : HasFDerivAt (fun Z' => (1 / 2 : ℂ) * star (φ Z'))
      (halfCLM.comp (Complex.conjCLE.toContinuousLinearMap.comp
        ((fderiv ℂ φ Z).restrictScalars ℝ))) Z :=
    halfCLM.hasFDerivAt.comp Z
      (Complex.conjCLE.hasFDerivAt.comp Z (hDiff_fderiv.hasFDerivAt.restrictScalars ℝ))
  have hEv_fd := hφ_fd.congr_of_eventuallyEq hEv
  have h_apply (H : MatC n) :
      fderiv ℝ (fun Z' => wirtingerDelBarReal (fun Z'' => Real.log ‖f Z''‖) Z' W) Z H =
        (1 / 2 : ℂ) * star (fderiv ℂ φ Z H) := by
    rw [hEv_fd.fderiv]
    rfl
  unfold wirtingerMixedSecondFDeriv wirtingerDelComplex
  rw [h_apply V, h_apply (Complex.I • V), map_smul, smul_eq_mul, star_mul, Complex.star_def,
    Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Pluriharmonicity of `log |det(c Z + d)|` on `ℍ(M_n(ℂ))` (without `Zᵀ = Z`):**
For every `g : Sp2 (MatC n)` and every `Z` with `IsUnit (Sp2.j g Z)`,
`wirtingerMixedSecondFDeriv (fun Z' => Real.log ‖(Sp2.j g Z').det‖) Z V W = 0`. -/
theorem pluriharmonic_log_abs_det_sp2 (g : Sp2 (MatC n)) {Z : MatC n}
    (hUnit : IsUnit (Sp2.j g Z)) (V W : MatC n) :
    wirtingerMixedSecondFDeriv (fun Z' => Real.log ‖(Sp2.j g Z').det‖) Z V W = 0 := by
  have hj_contDiff : ContDiff ℂ ⊤ (fun Z' : MatC n => (Sp2.j g Z').det) := by
    refine contDiff_complex_det.comp ?_
    unfold Sp2.j
    exact (contDiff_const.mul contDiff_id).add contDiff_const
  have hdet0 : (Sp2.j g Z).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  exact wirtingerMixedSecondFDeriv_log_norm_holomorphic
    (hj_contDiff.contDiffAt.of_le (by norm_num)) hdet0 V W

/-- Holomorphic Fréchet derivative of `sp2MobiusFun g` at `Z` (`IsUnit (Sp2.j g Z)`):
`d(g · Z)[V] = (g.a - sp2MobiusFun g Z * g.c) * V * Ring.inverse (Sp2.j g Z)`. -/
def sp2MobiusDerivCLM (g : Sp2 (MatC n)) (Z : MatC n) : MatC n →L[ℂ] MatC n :=
  ContinuousLinearMap.mulLeftRight ℂ (MatC n)
    (g.a - sp2MobiusFun g Z * g.c) (Ring.inverse (Sp2.j g Z))

theorem hasFDerivAt_sp2MobiusFun_complex (g : Sp2 (MatC n)) {Z : MatC n}
    (hUnit : IsUnit (Sp2.j g Z)) :
    HasFDerivAt (sp2MobiusFun g) (sp2MobiusDerivCLM g Z) Z := by
  let u := hUnit.unit
  have hNum : HasFDerivAt (fun Z' : MatC n => g.a * Z' + g.b)
      (ContinuousLinearMap.mul ℂ (MatC n) g.a) Z := by
    simpa using ((ContinuousLinearMap.mul ℂ (MatC n) g.a).hasFDerivAt).add_const g.b
  have hDen : HasFDerivAt (Sp2.j g) (ContinuousLinearMap.mul ℂ (MatC n) g.c) Z := by
    unfold Sp2.j
    simpa using ((ContinuousLinearMap.mul ℂ (MatC n) g.c).hasFDerivAt).add_const g.d
  have hInv : HasFDerivAt (fun Z' : MatC n => Ring.inverse (Sp2.j g Z'))
      ((-ContinuousLinearMap.mulLeftRight ℂ (MatC n) (Ring.inverse (Sp2.j g Z))
        (Ring.inverse (Sp2.j g Z))).comp (ContinuousLinearMap.mul ℂ (MatC n) g.c)) Z := by
    have hri := hasFDerivAt_ringInverse (𝕜 := ℂ) u
    have hcomp : HasFDerivAt (Ring.inverse ∘ Sp2.j g)
        ((-ContinuousLinearMap.mulLeftRight ℂ (MatC n) ↑u⁻¹ ↑u⁻¹).comp
          (ContinuousLinearMap.mul ℂ (MatC n) g.c)) Z :=
      hri.comp Z hDen
    have hinv_eq : Ring.inverse (Sp2.j g Z) = ↑u⁻¹ := by
      change Ring.inverse (u : MatC n) = ↑u⁻¹
      exact Ring.inverse_unit u
    rw [hinv_eq]
    exact hcomp
  have hProd := hNum.mul' hInv
  refine hProd.congr_fderiv ?_
  ext V
  simp [sp2MobiusDerivCLM, sp2MobiusFun]
  noncomm_ring

/-- **`Sp₂(M_n(ℂ))`-Invariance via Pluriharmonicity (General Non-Symmetric `Z ∈ ℍ(M_n(ℂ))`):**
Using `negLogDet_opIm_mobius` and `pluriharmonic_log_abs_det_sp2` (`∂_V ∂̄_W log |det(cZ+d)| = 0`),
the Fréchet derivative `dMobius := sp2MobiusDerivCLM g Z` preserves `tubeLeviForm`,
`tubeKahlerMetric`, and `tubeKahlerForm` without assuming `Zᵀ = Z`. -/
private lemma tube_sp2_cocycle_eventually [NeZero n] (g : Sp2 (MatC n))
    {Z : MatC n} (hZ : (opIm Z).PosDef) (hUnit : IsUnit (Sp2.j g Z)) :
    (opIm (sp2MobiusFun g Z)).PosDef ∧
      (∀ᶠ Z' in 𝓝 Z, IsUnit (Sp2.j g Z')) ∧
      (∀ᶠ Z' in 𝓝 Z, (opIm (sp2MobiusFun g Z')).PosDef) ∧
      ((fun Z' : MatC n => tubeLogDetPotential (sp2MobiusFun g Z')) =ᶠ[𝓝 Z]
        fun Z' => tubeLogDetPotential Z' + 2 * Real.log ‖(Sp2.j g Z').det‖) := by
  have hMob_pd : (opIm (sp2MobiusFun g Z)).PosDef := by
    rw [sp2MobiusFun_eq_mobius g Z hUnit.unit rfl, im_mobius_eq g Z hUnit.unit rfl]
    change ((↑hUnit.unit⁻¹ : MatC n)ᴴ * opIm Z * (↑hUnit.unit⁻¹ : MatC n)).PosDef
    exact hZ.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (Units.isUnit hUnit.unit⁻¹))
  obtain ⟨r₁, hr₁, hball₁⟩ := isOpen_opIm_posDef_ball hZ
  have hopen_u : ∀ᶠ Z' in 𝓝 Z, IsUnit (Sp2.j g Z') := by
    have hj_cont : Continuous (Sp2.j g) := by
      unfold Sp2.j; exact (continuous_const.mul continuous_id).add continuous_const
    exact hj_cont.continuousAt.eventually (Units.isOpen.mem_nhds hUnit)
  have hopen_mob : ∀ᶠ Z' in 𝓝 Z, (opIm (sp2MobiusFun g Z')).PosDef := by
    obtain ⟨r₂, hr₂, hball₂⟩ := isOpen_opIm_posDef_ball hMob_pd
    have hcont_m := (hasFDerivAt_sp2MobiusFun_complex g hUnit).continuousAt
    have hc_norm : ContinuousAt (fun Z' : MatC n => ‖sp2MobiusFun g Z' - sp2MobiusFun g Z‖) Z :=
      (hcont_m.sub continuousAt_const).norm
    have hnorm_ev : ∀ᶠ Z' in 𝓝 Z, ‖sp2MobiusFun g Z' - sp2MobiusFun g Z‖ < r₂ :=
      hc_norm.eventually (isOpen_Iio.mem_nhds (by simpa using hr₂))
    filter_upwards [hnorm_ev] with Z' hZ'
    exact hball₂ (sp2MobiusFun g Z') hZ'
  have hCocycle_ev :
      (fun Z' : MatC n => tubeLogDetPotential (sp2MobiusFun g Z')) =ᶠ[𝓝 Z]
        fun Z' => tubeLogDetPotential Z' + 2 * Real.log ‖(Sp2.j g Z').det‖ := by
    filter_upwards [Metric.ball_mem_nhds Z hr₁, hopen_u, hopen_mob] with Z' hZ' hU' hMob'
    rw [Metric.mem_ball, dist_eq_norm] at hZ'
    have hZ'_pd := hball₁ Z' hZ'
    rw [tube_log_det_potential_eq_neg_log_det _ hMob',
        tube_log_det_potential_eq_neg_log_det _ hZ'_pd,
        sp2MobiusFun_eq_mobius g Z' hU'.unit rfl,
        InfoGeometry.Synthesis.OperatorModularLogDetCocycle.negLogDet_opIm_mobius
          g Z' hU'.unit rfl hZ'_pd.det_pos.ne']
  exact ⟨hMob_pd, hopen_u, hopen_mob, hCocycle_ev⟩

private lemma tube_sp2_add_mixed_second_fderiv [NeZero n] (g : Sp2 (MatC n))
    {Z : MatC n} (hZ : (opIm Z).PosDef) (hUnit : IsUnit (Sp2.j g Z)) (V W : MatC n) :
    wirtingerMixedSecondFDeriv (fun Z' => tubeLogDetPotential Z' + 2 * Real.log ‖(Sp2.j g Z').det‖)
        Z V W =
      wirtingerMixedSecondFDeriv tubeLogDetPotential Z V W +
        2 * wirtingerMixedSecondFDeriv (fun Z' => Real.log ‖(Sp2.j g Z').det‖) Z V W := by
  obtain ⟨r₁, hr₁, hball₁⟩ := isOpen_opIm_posDef_ball hZ
  have hopen_u : ∀ᶠ Z' in 𝓝 Z, IsUnit (Sp2.j g Z') := by
    have hj_cont : Continuous (Sp2.j g) := by
      unfold Sp2.j; exact (continuous_const.mul continuous_id).add continuous_const
    exact hj_cont.continuousAt.eventually (Units.isOpen.mem_nhds hUnit)
  have hdelBar_ev :
      (fun Z' : MatC n =>
          wirtingerDelBarReal (fun Z'' => tubeLogDetPotential Z'' + 2 * Real.log ‖(Sp2.j g Z'').det‖) Z' W) =ᶠ[𝓝 Z]
        fun Z' => wirtingerDelBarReal tubeLogDetPotential Z' W +
          (2 : ℂ) * wirtingerDelBarReal (fun Z'' => Real.log ‖(Sp2.j g Z'').det‖) Z' W := by
    filter_upwards [Metric.ball_mem_nhds Z hr₁, hopen_u] with Z' hZ' hU'
    rw [Metric.mem_ball, dist_eq_norm] at hZ'
    have hZ'_pd := hball₁ Z' hZ'
    have hd1 : DifferentiableAt ℝ (tubeLogDetPotential (n := n)) Z' := by
      have hEv1 : (tubeLogDetPotential (n := n)) =ᶠ[𝓝 Z'] fun Z'' => negLogDet (opIm Z'') := by
        obtain ⟨r', hr', hb'⟩ := isOpen_opIm_posDef_ball hZ'_pd
        filter_upwards [Metric.ball_mem_nhds Z' hr'] with Z'' hZ''
        rw [Metric.mem_ball, dist_eq_norm] at hZ''
        exact tube_log_det_potential_eq_neg_log_det Z'' (hb' Z'' hZ'')
      exact (has_fderiv_at_siegel_log_det Z' hZ'_pd).differentiableAt.congr_of_eventuallyEq hEv1
    have hd2 : DifferentiableAt ℝ (fun Z'' : MatC n => Real.log ‖(Sp2.j g Z'').det‖) Z' := by
      have hdet0 : (Sp2.j g Z').det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp hU').ne_zero
      have hj_diffR : DifferentiableAt ℝ (fun Z'' : MatC n => (Sp2.j g Z'').det) Z' :=
        (ComplexMatrixJacobi.differentiable_det _).comp Z'
          ((differentiable_const g.c |>.mul differentiable_id).add (differentiable_const g.d) Z')
      exact (hj_diffR.norm ℝ hdet0).log (norm_ne_zero_iff.mpr hdet0)
    have hSum_fd : HasFDerivAt
        (fun Z'' : MatC n => tubeLogDetPotential Z'' + 2 * Real.log ‖(Sp2.j g Z'').det‖)
        (fderiv ℝ (tubeLogDetPotential (n := n)) Z' +
          (2 : ℝ) • fderiv ℝ (fun Z'' : MatC n => Real.log ‖(Sp2.j g Z'').det‖) Z') Z' :=
      hd1.hasFDerivAt.add (hd2.hasFDerivAt.const_mul 2)
    unfold wirtingerDelBarReal
    rw [hSum_fd.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hdiffG1 : DifferentiableAt ℝ (fun Z' => wirtingerDelBarReal tubeLogDetPotential Z' W) Z := by
    have hEvG1 : (fun Z' : MatC n => wirtingerDelBarReal tubeLogDetPotential Z' W) =ᶠ[𝓝 Z]
        fun Z' => -(Complex.I / 2 : ℂ) * Matrix.trace ((opIm Z')⁻¹ * Wᴴ) := by
      filter_upwards [Metric.ball_mem_nhds Z hr₁] with Z' hZ'
      rw [Metric.mem_ball, dist_eq_norm] at hZ'
      exact wirtingerDelBarReal_tubeLogDetPotential (hball₁ Z' hZ') W
    let traceC : MatC n →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
    let RmulW : MatC n →L[ℝ] MatC n :=
      ((ContinuousLinearMap.mul ℂ (MatC n)).flip Wᴴ).restrictScalars ℝ
    let cMul : ℂ →L[ℝ] ℂ := (-(Complex.I / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    have hOpImInv := (hasFDerivAt_matrix_inv (opIm Z) hZ.isUnit).comp Z opImCLM.hasFDerivAt
    exact (cMul.hasFDerivAt.comp _ (traceC.hasFDerivAt.comp _
      (RmulW.hasFDerivAt.comp _ hOpImInv))).differentiableAt.congr_of_eventuallyEq hEvG1
  have hdiffG2 : DifferentiableAt ℝ
      (fun Z' => wirtingerDelBarReal (fun Z'' => Real.log ‖(Sp2.j g Z'').det‖) Z' W) Z := by
    have hj_contDiff : ContDiff ℂ ⊤ (fun Z' : MatC n => (Sp2.j g Z').det) := by
      refine contDiff_complex_det.comp ?_
      unfold Sp2.j
      exact (contDiff_const.mul contDiff_id).add contDiff_const
    have hj_diff : Differentiable ℂ (fun Z' : MatC n => (Sp2.j g Z').det) :=
      hj_contDiff.differentiable (by decide)
    have hdet0 : (Sp2.j g Z).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero
    have hEvG2 :
        (fun Z' : MatC n => wirtingerDelBarReal (fun Z'' => Real.log ‖(Sp2.j g Z'').det‖) Z' W) =ᶠ[𝓝 Z]
          fun Z' => (1 / 2 : ℂ) * star (fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' W / (Sp2.j g Z').det) := by
      filter_upwards [hopen_u] with Z' hU'
      have hdet' : (Sp2.j g Z').det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hU').ne_zero
      have hfd_R := (hj_diff Z').hasFDerivAt.restrictScalars ℝ
      have hdiff_log : DifferentiableAt ℝ (fun Z'' => Real.log ‖(Sp2.j g Z'').det‖) Z' :=
        (hfd_R.differentiableAt.norm ℝ hdet').log (norm_ne_zero_iff.mpr hdet')
      have hf_apply (H : MatC n) :
          fderiv ℝ (fun Z'' => Real.log ‖(Sp2.j g Z'').det‖) Z' H =
            ((fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' H) / (Sp2.j g Z').det).re := by
        have hl : HasDerivAt (fun t : ℝ => Z' + t • H) H 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add Z'
        have hdl : HasFDerivAt (fun Z'' => Real.log ‖(Sp2.j g Z'').det‖)
            (fderiv ℝ (fun Z'' => Real.log ‖(Sp2.j g Z'').det‖) Z') (Z' + (0 : ℝ) • H) := by
          simpa using hdiff_log.hasFDerivAt
        have hc := hdl.comp_hasDerivAt (0 : ℝ) hl
        have hcomp : HasDerivAt (fun t : ℝ => (Sp2.j g (Z' + t • H)).det)
            (fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' H) 0 := by
          have hfd_R0 : HasFDerivAt (fun Z'' => (Sp2.j g Z'').det)
              ((fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z').restrictScalars ℝ)
              (Z' + (0 : ℝ) • H) := by simpa using hfd_R
          exact hfd_R0.comp_hasDerivAt 0 hl
        have hnorm_sq : HasDerivAt (fun t : ℝ => ‖(Sp2.j g (Z' + t • H)).det‖ ^ 2)
            (2 * inner ℝ (Sp2.j g Z').det (fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' H)) 0 := by
          simpa using hcomp.norm_sq
        have hlog : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (‖(Sp2.j g (Z' + y • H)).det‖ ^ 2))
            ((1 / 2 : ℝ) * (2 * inner ℝ (Sp2.j g Z').det
              (fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' H) / ‖(Sp2.j g Z').det‖ ^ 2)) 0 := by
          have := (hnorm_sq.log (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hdet'))).const_mul (1 / 2 : ℝ)
          simpa using this
        have hinner : inner ℝ (Sp2.j g Z').det (fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' H) =
            ‖(Sp2.j g Z').det‖ ^ 2 *
              ((fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' H) / (Sp2.j g Z').det).re := by
          rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.div_re, Complex.normSq_apply]
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          have hns : ((Sp2.j g Z').det).re * ((Sp2.j g Z').det).re +
              ((Sp2.j g Z').det).im * ((Sp2.j g Z').det).im ≠ 0 :=
            (Complex.normSq_pos.mpr hdet').ne'
          have hsq : ((Sp2.j g Z').det).re ^ 2 + ((Sp2.j g Z').det).im ^ 2 =
              ((Sp2.j g Z').det).re * ((Sp2.j g Z').det).re +
              ((Sp2.j g Z').det).im * ((Sp2.j g Z').det).im := by ring
          rw [← hsq]
          have hns' : ((Sp2.j g Z').det).re ^ 2 + ((Sp2.j g Z').det).im ^ 2 ≠ 0 := by
            rw [hsq]; exact hns
          field_simp [hns']; ring
        rw [hinner] at hlog
        have hlog' : HasDerivAt (fun t : ℝ => Real.log ‖(Sp2.j g (Z' + t • H)).det‖)
            (((fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' H) / (Sp2.j g Z').det).re) 0 := by
          convert hlog using 1
          · ext t; rw [Real.log_pow]; ring
          · field_simp [norm_ne_zero_iff.mpr hdet']
        simpa [Function.comp_def] using hc.unique hlog'
      unfold wirtingerDelBarReal
      rw [hf_apply W, hf_apply (Complex.I • W), map_smul, smul_eq_mul, mul_div_assoc]
      let u := fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' W / (Sp2.j g Z').det
      change (1 / 2 : ℂ) * ((u.re : ℂ) + Complex.I * ((Complex.I * u).re : ℂ)) =
        (1 / 2 : ℂ) * star u
      congr 1
      apply Complex.ext <;> simp [Complex.star_def]
    have hZ_diff : ContDiffAt ℂ 2 (fun Z' : MatC n => (Sp2.j g Z').det) Z :=
      hj_contDiff.contDiffAt.of_le (by norm_num)
    have hfderiv_diff : DifferentiableAt ℂ
        (fun Z' => fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z') Z :=
      (hZ_diff.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
    have hW_const : DifferentiableAt ℂ (fun _ : MatC n => W) Z := differentiableAt_const W
    have hnum_diff : DifferentiableAt ℂ
        (fun Z' => fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' W) Z :=
      hfderiv_diff.clm_apply hW_const
    have hDiff_quot : DifferentiableAt ℂ
        (fun Z' => fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' W / (Sp2.j g Z').det) Z := by
      change DifferentiableAt ℂ
        (fun Z' => fderiv ℂ (fun Z'' => (Sp2.j g Z'').det) Z' W * ((Sp2.j g Z').det)⁻¹) Z
      exact hnum_diff.mul ((hj_diff Z).inv hdet0)
    let halfCLM : ℂ →L[ℝ] ℂ := ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    exact (halfCLM.hasFDerivAt.comp Z (Complex.conjCLE.hasFDerivAt.comp Z
      (hDiff_quot.hasFDerivAt.restrictScalars ℝ))).differentiableAt.congr_of_eventuallyEq hEvG2
  have hSumG_fd : HasFDerivAt
      (fun Z' => wirtingerDelBarReal tubeLogDetPotential Z' W +
        (2 : ℂ) * wirtingerDelBarReal (fun Z'' => Real.log ‖(Sp2.j g Z'').det‖) Z' W)
      (fderiv ℝ (fun Z' => wirtingerDelBarReal tubeLogDetPotential Z' W) Z +
        (2 : ℂ) • fderiv ℝ (fun Z' => wirtingerDelBarReal (fun Z'' => Real.log ‖(Sp2.j g Z'').det‖) Z' W) Z) Z :=
    hdiffG1.hasFDerivAt.add (hdiffG2.hasFDerivAt.const_mul (2 : ℂ))
  unfold wirtingerMixedSecondFDeriv wirtingerDelComplex
  rw [hdelBar_ev.fderiv_eq, hSumG_fd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma tube_sp2_chain_mob [NeZero n] (g : Sp2 (MatC n))
    {Z : MatC n} (hZ : (opIm Z).PosDef) (hUnit : IsUnit (Sp2.j g Z)) (V W : MatC n) :
    wirtingerMixedSecondFDeriv (fun Z' => tubeLogDetPotential (sp2MobiusFun g Z')) Z V W =
      tubeLeviForm (sp2MobiusFun g Z) (sp2MobiusDerivCLM g Z V) (sp2MobiusDerivCLM g Z W) := by
  obtain ⟨hMob_pd, hopen_u, hopen_mob, _⟩ := tube_sp2_cocycle_eventually g hZ hUnit
  have hEv_delBar :
      (fun Z' : MatC n => wirtingerDelBarReal (fun Z'' => tubeLogDetPotential (sp2MobiusFun g Z'')) Z' W) =ᶠ[𝓝 Z]
        fun Z' => -(Complex.I / 2 : ℂ) *
          Matrix.trace ((opIm (sp2MobiusFun g Z'))⁻¹ * (sp2MobiusDerivCLM g Z' W)ᴴ) := by
    filter_upwards [hopen_u, hopen_mob] with Z' hU' hMob'
    have hMob_fd := (hasFDerivAt_sp2MobiusFun_complex g hU').restrictScalars ℝ
    obtain ⟨r', hr', hb'⟩ := isOpen_opIm_posDef_ball hMob'
    have hEv_pot : (tubeLogDetPotential (n := n)) =ᶠ[𝓝 (sp2MobiusFun g Z')]
        fun Y => negLogDet (opIm Y) := by
      filter_upwards [Metric.ball_mem_nhds _ hr'] with Y hY
      rw [Metric.mem_ball, dist_eq_norm] at hY
      exact tube_log_det_potential_eq_neg_log_det Y (hb' Y hY)
    have hfd_pot : HasFDerivAt (tubeLogDetPotential (n := n))
        ((logDetDifferential (opIm (sp2MobiusFun g Z'))).comp opImCLM)
        (sp2MobiusFun g Z') :=
      (has_fderiv_at_siegel_log_det (sp2MobiusFun g Z') hMob').congr_of_eventuallyEq hEv_pot
    have hfd_comp := hfd_pot.comp Z' hMob_fd
    have hf_apply (H : MatC n) :
        fderiv ℝ (fun Z'' => tubeLogDetPotential (sp2MobiusFun g Z'')) Z' H =
          -(Matrix.trace ((opIm (sp2MobiusFun g Z'))⁻¹ *
            opIm (sp2MobiusDerivCLM g Z' H))).re := by
      change (fderiv ℝ (tubeLogDetPotential ∘ sp2MobiusFun g) Z') H = _
      rw [hfd_comp.fderiv]
      rfl
    have h_im0 (H : MatC n) :
        (Matrix.trace ((opIm (sp2MobiusFun g Z'))⁻¹ * opIm H)).im = 0 :=
      trace_herm_mul_im_zero hMob'.inv.isHermitian (isSelfAdjoint_opIm H)
    have h_real (H : MatC n) :
        ((fderiv ℝ (fun Z'' => tubeLogDetPotential (sp2MobiusFun g Z'')) Z' H : ℝ) : ℂ) =
          -Matrix.trace ((opIm (sp2MobiusFun g Z'))⁻¹ * opIm (sp2MobiusDerivCLM g Z' H)) := by
      rw [hf_apply]
      apply Complex.ext
      · simp
      · simp [h_im0 _]
    unfold wirtingerDelBarReal
    rw [h_real W, h_real (Complex.I • W), map_smul]
    calc
      (1 / 2 : ℂ) * (-Matrix.trace ((opIm (sp2MobiusFun g Z'))⁻¹ *
          opIm (sp2MobiusDerivCLM g Z' W)) +
          Complex.I * -Matrix.trace ((opIm (sp2MobiusFun g Z'))⁻¹ *
            opIm (Complex.I • sp2MobiusDerivCLM g Z' W)))
          = -Matrix.trace ((opIm (sp2MobiusFun g Z'))⁻¹ *
              ((1 / 2 : ℂ) • (opIm (sp2MobiusDerivCLM g Z' W) +
                Complex.I • opIm (Complex.I • sp2MobiusDerivCLM g Z' W)))) := by
            rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul,
              Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
            ring
      _ = -Matrix.trace ((opIm (sp2MobiusFun g Z'))⁻¹ *
            ((Complex.I / 2 : ℂ) • (sp2MobiusDerivCLM g Z' W)ᴴ)) := by
            rw [wirtinger_opIm_delBar_combo]
      _ = -(Complex.I / 2 : ℂ) *
            Matrix.trace ((opIm (sp2MobiusFun g Z'))⁻¹ * (sp2MobiusDerivCLM g Z' W)ᴴ) := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  let traceC : MatC n →L[ℝ] ℂ := (Matrix.traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap
  let cMul : ℂ →L[ℝ] ℂ := (-(Complex.I / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hMob_fdC := hasFDerivAt_sp2MobiusFun_complex g hUnit
  have hMob_fdR := hMob_fdC.restrictScalars ℝ
  have hOpImMob :=
    ((hasFDerivAt_matrix_inv (opIm (sp2MobiusFun g Z)) hMob_pd.isUnit).comp
      (sp2MobiusFun g Z) opImCLM.hasFDerivAt).comp Z hMob_fdR
  have hDW_C : DifferentiableAt ℂ (fun Z' : MatC n => sp2MobiusDerivCLM g Z' W) Z := by
    have hDen : HasFDerivAt (Sp2.j g) (ContinuousLinearMap.mul ℂ (MatC n) g.c) Z := by
      unfold Sp2.j; simpa using ((ContinuousLinearMap.mul ℂ (MatC n) g.c).hasFDerivAt).add_const g.d
    have hInv_fd : HasFDerivAt (fun Z' : MatC n => Ring.inverse (Sp2.j g Z'))
        ((-ContinuousLinearMap.mulLeftRight ℂ (MatC n) (Ring.inverse (Sp2.j g Z))
          (Ring.inverse (Sp2.j g Z))).comp (ContinuousLinearMap.mul ℂ (MatC n) g.c)) Z := by
      have hri := hasFDerivAt_ringInverse (𝕜 := ℂ) hUnit.unit
      have hcomp := hri.comp Z hDen
      have hinv_eq : Ring.inverse (Sp2.j g Z) = ↑hUnit.unit⁻¹ := by
        change Ring.inverse (hUnit.unit : MatC n) = ↑hUnit.unit⁻¹
        exact Ring.inverse_unit hUnit.unit
      rw [hinv_eq]
      exact hcomp
    have hInv_diff : DifferentiableAt ℂ (fun Z' : MatC n => Ring.inverse (Sp2.j g Z')) Z :=
      hInv_fd.differentiableAt
    have hLeft_diff : DifferentiableAt ℂ (fun Z' : MatC n => g.a - sp2MobiusFun g Z' * g.c) Z :=
      (differentiableAt_const g.a).sub (hMob_fdC.differentiableAt.mul (differentiableAt_const g.c))
    change DifferentiableAt ℂ (fun Z' => (g.a - sp2MobiusFun g Z' * g.c) * W * Ring.inverse (Sp2.j g Z')) Z
    exact (hLeft_diff.mul (differentiableAt_const W)).mul hInv_diff
  let starCLM : MatC n →L[ℝ] MatC n :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by
        change (r • M)ᴴ = r • Mᴴ
        rw [Matrix.conjTranspose_smul, star_trivial]
      cont := continuous_star }
  have hDW_star : HasFDerivAt (fun Z' : MatC n => (sp2MobiusDerivCLM g Z' W)ᴴ)
      (starCLM.comp ((fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z).restrictScalars ℝ)) Z :=
    starCLM.hasFDerivAt.comp Z (hDW_C.hasFDerivAt.restrictScalars ℝ)
  have hProd_fd := hOpImMob.mul' hDW_star
  have hFull_fd := (cMul.hasFDerivAt.comp _ (traceC.hasFDerivAt.comp _ hProd_fd)).congr_of_eventuallyEq
    hEv_delBar
  have h_apply (H : MatC n) :
      fderiv ℝ (fun Z' => wirtingerDelBarReal (fun Z'' => tubeLogDetPotential (sp2MobiusFun g Z'')) Z' W) Z H =
        (Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          opIm (sp2MobiusDerivCLM g Z H) * (opIm (sp2MobiusFun g Z))⁻¹ *
          (sp2MobiusDerivCLM g Z W)ᴴ) -
        (Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z H)ᴴ) := by
    rw [hFull_fd.fderiv]
    simp [cMul, traceC, starCLM, Matrix.mul_assoc]
    rw [show opImCLM (sp2MobiusDerivCLM g Z H) = opIm (sp2MobiusDerivCLM g Z H) from rfl]
    ring
  unfold wirtingerMixedSecondFDeriv wirtingerDelComplex tubeLeviForm
  rw [h_apply V, h_apply (Complex.I • V)]
  have hanti_cancel :
      ((fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z V)ᴴ -
        Complex.I • (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z (Complex.I • V))ᴴ) = 0 := by
    rw [map_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      neg_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    abel
  have hanti_tr :
      (Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z V)ᴴ) -
        Complex.I * ((Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z (Complex.I • V))ᴴ)) = 0 := by
    have h1 :
        Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
            (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z V)ᴴ) -
          Complex.I * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
            (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z (Complex.I • V))ᴴ) =
          Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
            ((fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z V)ᴴ -
              Complex.I • (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z (Complex.I • V))ᴴ)) := by
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [show (Complex.I / 2 : ℂ) * _ - Complex.I * ((Complex.I / 2 : ℂ) * _) =
        (Complex.I / 2 : ℂ) * (Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z V)ᴴ) -
        Complex.I * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z (Complex.I • V))ᴴ)) by ring]
    rw [h1, hanti_cancel, Matrix.mul_zero, Matrix.trace_zero, mul_zero]
  have hfirst :
      (1 / 2 : ℂ) * (((Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          opIm (sp2MobiusDerivCLM g Z V) * (opIm (sp2MobiusFun g Z))⁻¹ *
          (sp2MobiusDerivCLM g Z W)ᴴ) -
        (Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z V)ᴴ)) -
        Complex.I * ((Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          opIm (sp2MobiusDerivCLM g Z (Complex.I • V)) * (opIm (sp2MobiusFun g Z))⁻¹ *
          (sp2MobiusDerivCLM g Z W)ᴴ) -
        (Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          (fderiv ℂ (fun Z' => sp2MobiusDerivCLM g Z' W) Z (Complex.I • V))ᴴ))) =
        (1 / 2 : ℂ) * ((Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
            opIm (sp2MobiusDerivCLM g Z V) * (opIm (sp2MobiusFun g Z))⁻¹ *
            (sp2MobiusDerivCLM g Z W)ᴴ) -
          Complex.I * ((Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
            opIm (sp2MobiusDerivCLM g Z (Complex.I • V)) * (opIm (sp2MobiusFun g Z))⁻¹ *
            (sp2MobiusDerivCLM g Z W)ᴴ))) := by
    have hz := congrArg (fun x => (1 / 2 : ℂ) * x) hanti_tr
    linear_combination -hz
  rw [hfirst, map_smul]
  calc
    (1 / 2 : ℂ) * ((Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
        opIm (sp2MobiusDerivCLM g Z V) * (opIm (sp2MobiusFun g Z))⁻¹ *
        (sp2MobiusDerivCLM g Z W)ᴴ) -
        Complex.I * ((Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          opIm (Complex.I • sp2MobiusDerivCLM g Z V) * (opIm (sp2MobiusFun g Z))⁻¹ *
          (sp2MobiusDerivCLM g Z W)ᴴ)))
        = (Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
            ((1 / 2 : ℂ) • (opIm (sp2MobiusDerivCLM g Z V) -
              Complex.I • opIm (Complex.I • sp2MobiusDerivCLM g Z V))) *
            (opIm (sp2MobiusFun g Z))⁻¹ * (sp2MobiusDerivCLM g Z W)ᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
          ring
    _ = (Complex.I / 2 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          (-(Complex.I / 2 : ℂ) • sp2MobiusDerivCLM g Z V) * (opIm (sp2MobiusFun g Z))⁻¹ *
          (sp2MobiusDerivCLM g Z W)ᴴ) := by
          rw [wirtinger_opIm_del_combo]
    _ = (1 / 4 : ℂ) * Matrix.trace ((opIm (sp2MobiusFun g Z))⁻¹ *
          sp2MobiusDerivCLM g Z V * (opIm (sp2MobiusFun g Z))⁻¹ *
          (sp2MobiusDerivCLM g Z W)ᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            ← mul_assoc]
          congr 1
          calc
            (Complex.I / 2 : ℂ) * -(Complex.I / 2 : ℂ) = -(Complex.I * Complex.I) / 4 := by ring
            _ = (1 / 4 : ℂ) := by rw [Complex.I_mul_I]; ring

theorem tube_sp2_invariance_via_pluriharmonicity [NeZero n] (g : Sp2 (MatC n))
    {Z : MatC n} (hZ : (opIm Z).PosDef) (hUnit : IsUnit (Sp2.j g Z)) (V W : MatC n) :
    tubeLeviForm (sp2MobiusFun g Z) (sp2MobiusDerivCLM g Z V) (sp2MobiusDerivCLM g Z W) =
      tubeLeviForm Z V W ∧
    tubeKahlerMetric (sp2MobiusFun g Z) (sp2MobiusDerivCLM g Z V) (sp2MobiusDerivCLM g Z W) =
      tubeKahlerMetric Z V W ∧
    tubeKahlerForm (sp2MobiusFun g Z) (sp2MobiusDerivCLM g Z V) (sp2MobiusDerivCLM g Z W) =
      tubeKahlerForm Z V W := by
  obtain ⟨_, _, _, hCocycle_ev⟩ := tube_sp2_cocycle_eventually g hZ hUnit
  have hAdd_deriv := tube_sp2_add_mixed_second_fderiv g hZ hUnit V W
  have hChain_mob := tube_sp2_chain_mob g hZ hUnit V W
  have hLevi :
      tubeLeviForm (sp2MobiusFun g Z) (sp2MobiusDerivCLM g Z V) (sp2MobiusDerivCLM g Z W) =
        tubeLeviForm Z V W := by
    have heq_fderiv :
        wirtingerMixedSecondFDeriv (fun Z' => tubeLogDetPotential (sp2MobiusFun g Z')) Z V W =
          wirtingerMixedSecondFDeriv
            (fun Z' => tubeLogDetPotential Z' + 2 * Real.log ‖(Sp2.j g Z').det‖) Z V W := by
      unfold wirtingerMixedSecondFDeriv wirtingerDelComplex
      have hEv_delBar :
          (fun Z' => wirtingerDelBarReal (fun Z'' => tubeLogDetPotential (sp2MobiusFun g Z'')) Z' W) =ᶠ[𝓝 Z]
            fun Z' => wirtingerDelBarReal
              (fun Z'' => tubeLogDetPotential Z'' + 2 * Real.log ‖(Sp2.j g Z'').det‖) Z' W := by
        obtain ⟨r₀, hr₀, hball₀⟩ := Metric.eventually_nhds_iff.mp hCocycle_ev
        filter_upwards [Metric.ball_mem_nhds Z hr₀] with Z' hZ'
        have hEv_Z' : (fun Z'' => tubeLogDetPotential (sp2MobiusFun g Z'')) =ᶠ[𝓝 Z']
            fun Z'' => tubeLogDetPotential Z'' + 2 * Real.log ‖(Sp2.j g Z'').det‖ :=
          eventually_of_mem (Metric.isOpen_ball.mem_nhds hZ') fun Z'' hZ'' =>
            hball₀ (Metric.mem_ball.mp hZ'')
        unfold wirtingerDelBarReal
        rw [hEv_Z'.fderiv_eq]
      rw [hEv_delBar.fderiv_eq]
    rw [← hChain_mob, heq_fderiv, hAdd_deriv,
      wirtingerMixedSecondFDeriv_tubeLogDetPotential hZ V W,
      pluriharmonic_log_abs_det_sp2 g hUnit V W, mul_zero, add_zero]
  refine ⟨hLevi, ?_, ?_⟩
  · unfold tubeKahlerMetric; rw [hLevi]
  · unfold tubeKahlerForm; rw [hLevi]

/-- Realification `M_n(ℂ) → M_{2n}(ℝ)` sending `X + i Y ↦ [[X, -Y], [Y, X]]`. -/
def realifyMatrix (Z : MatC n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
  | Sum.inl i, Sum.inl j => (Z i j).re
  | Sum.inl i, Sum.inr j => -(Z i j).im
  | Sum.inr i, Sum.inl j => (Z i j).im
  | Sum.inr i, Sum.inr j => (Z i j).re

theorem realifyMatrix_trace (Z : MatC n) :
    Matrix.trace (realifyMatrix Z) = 2 * (Matrix.trace Z).re := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, realifyMatrix, Complex.re_sum]
  ring

theorem realifyMatrix_mul (A B : MatC n) :
    realifyMatrix (A * B) = realifyMatrix A * realifyMatrix B := by
  ext (i | i) (j | j)
  · simp only [realifyMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Complex.re_sum,
      Complex.mul_re, neg_mul, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  · simp only [realifyMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Complex.im_sum,
      Complex.mul_im, neg_add_rev, mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  · simp only [realifyMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Complex.im_sum,
      Complex.mul_im, Finset.sum_add_distrib]
    ring
  · simp only [realifyMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Complex.re_sum,
      Complex.mul_re, neg_mul, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      mul_neg]
    rw [add_comm]

/-- Realified `2n × 2n` `ℝ` representation of `tubeKahlerMetric` and `opIm`/`opRe` coordinate split
(reducing to `(1/4) dikinMetric` on real symmetric slices). -/
theorem tubeKahlerMetric_realified_and_dikin_bridge (Z V W : MatC n) :
    tubeKahlerMetric Z V W =
      (1 / 8 : ℝ) * Matrix.trace (realifyMatrix ((opIm Z)⁻¹ * V * (opIm Z)⁻¹ * Wᴴ)) := by
  unfold tubeKahlerMetric tubeLeviForm
  rw [realifyMatrix_trace]
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
    Complex.one_im, zero_div, zero_mul, sub_zero]
  ring

theorem tubeKahlerMetric_ofReal_eq (Y : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) :
    tubeKahlerMetric (Complex.I • ofRealMat Y.mat) (ofRealMat V) (ofRealMat W) =
      (1 / 4 : ℝ) * Matrix.trace (Y.mat⁻¹ * V * Y.mat⁻¹ * Wᵀ) := by
  have hIm : opIm (Complex.I • ofRealMat Y.mat) = ofRealMat Y.mat := by
    ext i j
    have hY : Y.mat j i = Y.mat i j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) Y.symm.eq
    rw [opIm_apply_local]
    change -(Complex.I / 2 : ℂ) * (Complex.I * (Y.mat i j : ℂ) -
        starRingEnd ℂ (Complex.I * (Y.mat j i : ℂ))) = (Y.mat i j : ℂ)
    rw [hY, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hYinv : (ofRealMat Y.mat)⁻¹ = ofRealMat Y.mat⁻¹ := by
    have hXdet : IsUnit Y.mat.det := isUnit_iff_ne_zero.mpr Y.det_ne_zero
    have hPos : (ofRealMat Y.mat).PosDef := of_real_mat_pos_def Y
    have hCdet : IsUnit (ofRealMat Y.mat).det := (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
    have hmul : ofRealMat Y.mat * ofRealMat Y.mat⁻¹ = 1 := by
      have hm : ofRealMat (Y.mat * Y.mat⁻¹) = ofRealMat 1 :=
        congrArg ofRealMat (Matrix.mul_nonsing_inv Y.mat hXdet)
      have hmap : ofRealMat (Y.mat * Y.mat⁻¹) = ofRealMat Y.mat * ofRealMat Y.mat⁻¹ := by
        change (Complex.ofRealHom).mapMatrix (Y.mat * Y.mat⁻¹) =
          (Complex.ofRealHom).mapMatrix Y.mat * (Complex.ofRealHom).mapMatrix Y.mat⁻¹
        exact Matrix.map_mul
      rw [← hmap, hm]
      ext i j; by_cases hij : i = j <;> simp [ofRealMat, Matrix.one_apply, hij]
    calc
      (ofRealMat Y.mat)⁻¹ = (ofRealMat Y.mat)⁻¹ * (ofRealMat Y.mat * ofRealMat Y.mat⁻¹) := by
            rw [hmul, mul_one]
      _ = ((ofRealMat Y.mat)⁻¹ * ofRealMat Y.mat) * ofRealMat Y.mat⁻¹ := by rw [mul_assoc]
      _ = ofRealMat Y.mat⁻¹ := by rw [Matrix.nonsing_inv_mul _ hCdet, one_mul]
  have hWH : (ofRealMat W)ᴴ = ofRealMat Wᵀ := by
    ext i j; simp [ofRealMat, Complex.conj_ofReal]
  have hprod :
      ofRealMat Y.mat⁻¹ * ofRealMat V * ofRealMat Y.mat⁻¹ * ofRealMat Wᵀ =
        ofRealMat (Y.mat⁻¹ * V * Y.mat⁻¹ * Wᵀ) := by
    change (Complex.ofRealHom).mapMatrix Y.mat⁻¹ * (Complex.ofRealHom).mapMatrix V *
        (Complex.ofRealHom).mapMatrix Y.mat⁻¹ * (Complex.ofRealHom).mapMatrix Wᵀ =
      (Complex.ofRealHom).mapMatrix (Y.mat⁻¹ * V * Y.mat⁻¹ * Wᵀ)
    simp [Matrix.map_mul]
  unfold tubeKahlerMetric tubeLeviForm
  rw [hIm, hYinv, hWH, hprod]
  have htr : (Matrix.trace (ofRealMat (Y.mat⁻¹ * V * Y.mat⁻¹ * Wᵀ))).re =
      Matrix.trace (Y.mat⁻¹ * V * Y.mat⁻¹ * Wᵀ) := by
    simp [Matrix.trace, Matrix.diag, ofRealMat]
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im,
    Complex.one_im, zero_div, zero_mul, sub_zero, htr]

theorem tubeKahlerMetric_ofReal_eq_quarter_dikin (Y : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ)
    (hW : W.IsSymm) :
    tubeKahlerMetric (Complex.I • ofRealMat Y.mat) (ofRealMat V) (ofRealMat W) =
      (1 / 4 : ℝ) * dikinMetric Y V W := by
  rw [tubeKahlerMetric_ofReal_eq, hW.eq]
  rfl

private lemma dotProduct_conjTranspose_mulVec_local (Z : MatC n) (v : Fin n → ℂ) :
    star v ⬝ᵥ (Zᴴ *ᵥ v) = star (star v ⬝ᵥ (Z *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [star_star]
  ac_rfl

/-- Invertibility of `Z + i I` whenever `(opIm Z).PosDef` (future tube → Cartan domain). -/
theorem opIm_posDef_add_I_isUnit {Z : MatC n} (hZ : (opIm Z).PosDef) :
    IsUnit (Z + Complex.I • (1 : MatC n)) := by
  have hZero : ∀ v : Fin n → ℂ, (Z + Complex.I • (1 : MatC n)) *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra hv0
    have hQuad : 0 < (star v ⬝ᵥ ((opIm Z) *ᵥ v)).re := by
      have hc : (0 : ℂ) < v† ⬝ᵥ ((opIm Z) *ᵥ v) := hZ.dotProduct_mulVec_pos hv0
      exact (Complex.lt_def.mp hc).1
    have hOp : star v ⬝ᵥ ((opIm Z) *ᵥ v) =
        (-(Complex.I / 2 : ℂ)) * (star v ⬝ᵥ (Z *ᵥ v) - star (star v ⬝ᵥ (Z *ᵥ v))) := by
      have hsub : opIm Z = (-(Complex.I / 2 : ℂ)) • (Z - Zᴴ) := rfl
      rw [hsub, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul, dotProduct_conjTranspose_mulVec_local]
    have hOp_re : (star v ⬝ᵥ ((opIm Z) *ᵥ v)).re = (star v ⬝ᵥ (Z *ᵥ v)).im := by
      rw [hOp]
      generalize star v ⬝ᵥ (Z *ᵥ v) = z
      simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
      ring
    have hIm_eq :
        ((star v ⬝ᵥ ((Z + Complex.I • (1 : MatC n)) *ᵥ v))).im =
          (star v ⬝ᵥ ((opIm Z) *ᵥ v)).re + (star v ⬝ᵥ v).re := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, hOp_re]
      ring
    have hvv : 0 < (star v ⬝ᵥ v).re := by
      have hv_ex : ∃ i : Fin n, v i ≠ 0 := by
        by_contra h
        push Not at h
        exact hv0 (funext h)
      rcases hv_ex with ⟨i₀, hi₀⟩
      have hsum : (star v ⬝ᵥ v).re = ∑ i : Fin n, Complex.normSq (v i) := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      rw [hsum]
      have hterm : 0 < Complex.normSq (v i₀) := Complex.normSq_pos.mpr hi₀
      have hle : Complex.normSq (v i₀) ≤ ∑ i : Fin n, Complex.normSq (v i) :=
        Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (v i)) (Finset.mem_univ i₀)
      linarith
    have h0 : ((star v ⬝ᵥ ((Z + Complex.I • (1 : MatC n)) *ᵥ v))).im = 0 := by
      rw [hv, dotProduct_zero, Complex.zero_im]
    linarith
  have hInj : Function.Injective (Z + Complex.I • (1 : MatC n)).mulVec := by
    intro v₁ v₂ hv
    have hsub : (Z + Complex.I • (1 : MatC n)) *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    exact sub_eq_zero.mp (hZero (v₁ - v₂) hsub)
  exact (Matrix.mulVec_injective_iff_isUnit.mp hInj)

/-- Concrete Cayley Cartan-domain map `W = (Z - i I)(Z + i I)⁻¹` on `MatC n`. -/
def matrixCayley (Z : MatC n) : MatC n :=
  (Z - Complex.I • (1 : MatC n)) * (Z + Complex.I • (1 : MatC n))⁻¹

/-- **Concrete Cartan-Domain Bergman Pullback Theorem:**
For any `Z : MatC n` with `(opIm Z).PosDef`, `A := Z + i I` is a unit,
`W := matrixCayley Z` lies in the Type-I Cartan domain (`B₁ := 1 - Wᴴ W` and `B₂ := 1 - W Wᴴ`
are `PosDef`), and with `dW := (2i) • (A⁻¹ V A⁻¹)` and `dW' := (2i) • (A⁻¹ V' A⁻¹)`:
`Tr(B₂⁻¹ dW B₁⁻¹ (dW')ᴴ) = tubeLeviForm Z V V'` (and same for `tubeKahlerMetric` / `tubeKahlerForm`). -/
theorem cartan_domain_bergman_pullback {Z : MatC n} (hZ : (opIm Z).PosDef) (V V' : MatC n) :
    let A := Z + Complex.I • (1 : MatC n)
    let W := matrixCayley Z
    let B₁ := (1 : MatC n) - Wᴴ * W
    let B₂ := (1 : MatC n) - W * Wᴴ
    let dW := (2 * Complex.I : ℂ) • (A⁻¹ * V * A⁻¹)
    let dW' := (2 * Complex.I : ℂ) • (A⁻¹ * V' * A⁻¹)
    B₁.PosDef ∧ B₂.PosDef ∧
      Matrix.trace (B₂⁻¹ * dW * B₁⁻¹ * dW'ᴴ) = tubeLeviForm Z V V' ∧
      (Matrix.trace (B₂⁻¹ * dW * B₁⁻¹ * dW'ᴴ)).re = tubeKahlerMetric Z V V' ∧
      (Matrix.trace (B₂⁻¹ * dW * B₁⁻¹ * dW'ᴴ)).im = tubeKahlerForm Z V V' := by
  intro A W B₁ B₂ dW dW'
  have hA_unit : IsUnit A := opIm_posDef_add_I_isUnit hZ
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hAR : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
  have hAL : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
  have hYR : opIm Z * (opIm Z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (opIm Z) ((Matrix.isUnit_iff_isUnit_det _).mp hZ.isUnit)
  have hYL : (opIm Z)⁻¹ * opIm Z = 1 :=
    Matrix.nonsing_inv_mul (opIm Z) ((Matrix.isUnit_iff_isUnit_det _).mp hZ.isUnit)
  have hAbs := alg_cayley_second_var_pullback Z A⁻¹ (opIm Z)⁻¹ V V' hAR hAL hYR hYL
  have hW_eq : W = (Z - Complex.I • (1 : MatC n)) * A⁻¹ := rfl
  have hB₁_eq : B₁ = (4 : ℂ) • ((A⁻¹)ᴴ * opIm Z * A⁻¹) := by
    simpa [B₁, W, hW_eq, Matrix.star_eq_conjTranspose] using
      cayley_one_sub_star_mul_eq Z A⁻¹ hAR
  have hB₁_pd : B₁.PosDef := by
    have h4 : ((4 : ℂ) • ((A⁻¹)ᴴ * opIm Z * A⁻¹)).PosDef := by
      have hconj : ((A⁻¹)ᴴ * opIm Z * A⁻¹).PosDef :=
        hZ.conjTranspose_mul_mul_same
          (Matrix.mulVec_injective_of_isUnit ⟨⟨A⁻¹, A, hAL, hAR⟩, rfl⟩)
      have hsymm : ((4 : ℂ) • ((A⁻¹)ᴴ * opIm Z * A⁻¹)).IsHermitian := by
        change ((4 : ℂ) • ((A⁻¹)ᴴ * opIm Z * A⁻¹))ᴴ = _
        rw [Matrix.conjTranspose_smul, show star (4 : ℂ) = (4 : ℂ) by norm_num,
          hconj.isHermitian.eq]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by norm_num) (hconj.dotProduct_mulVec_pos hx)
    simpa [hB₁_eq] using h4
  have hB₁inv_eq : B₁⁻¹ = (1 / 4 : ℂ) • (A * (opIm Z)⁻¹ * Aᴴ) := by
    have hdet1 : IsUnit B₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hB₁_pd.isUnit
    have hL : ((1 / 4 : ℂ) • (A * (opIm Z)⁻¹ * Aᴴ)) * B₁ = 1 := hAbs.1
    calc
      B₁⁻¹ = 1 * B₁⁻¹ := (one_mul _).symm
      _ = (((1 / 4 : ℂ) • (A * (opIm Z)⁻¹ * Aᴴ)) * B₁) * B₁⁻¹ := by rw [hL]
      _ = (1 / 4 : ℂ) • (A * (opIm Z)⁻¹ * Aᴴ) := by
            rw [mul_assoc, Matrix.mul_nonsing_inv _ hdet1, mul_one]
  have hsAR : (A⁻¹)ᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hAR, Matrix.conjTranspose_one]
  have hsAL : Aᴴ * (A⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hAL, Matrix.conjTranspose_one]
  have hB₂_eq : B₂ = (4 : ℂ) • (A⁻¹ * opIm Z * (A⁻¹)ᴴ) := by
    have hR2 : B₂ * ((1 / 4 : ℂ) • (Aᴴ * (opIm Z)⁻¹ * A)) = 1 := hAbs.2.2.2.1
    have hProdL : ((1 / 4 : ℂ) • (Aᴴ * (opIm Z)⁻¹ * A)) *
        ((4 : ℂ) • (A⁻¹ * opIm Z * (A⁻¹)ᴴ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (1 / 4 : ℂ) * 4 = 1 by norm_num,
        one_smul]
      calc
        (Aᴴ * (opIm Z)⁻¹ * A) * (A⁻¹ * opIm Z * (A⁻¹)ᴴ)
            = Aᴴ * (opIm Z)⁻¹ * (A * A⁻¹) * opIm Z * (A⁻¹)ᴴ := by simp only [mul_assoc]
        _ = Aᴴ * ((opIm Z)⁻¹ * opIm Z) * (A⁻¹)ᴴ := by rw [hAR]; simp only [mul_assoc, mul_one]
        _ = Aᴴ * (A⁻¹)ᴴ := by rw [hYL, mul_one]
        _ = 1 := hsAL
    calc
      B₂ = B₂ * 1 := (mul_one B₂).symm
      _ = B₂ * (((1 / 4 : ℂ) • (Aᴴ * (opIm Z)⁻¹ * A)) *
            ((4 : ℂ) • (A⁻¹ * opIm Z * (A⁻¹)ᴴ))) := by rw [hProdL]
      _ = (B₂ * ((1 / 4 : ℂ) • (Aᴴ * (opIm Z)⁻¹ * A))) *
            ((4 : ℂ) • (A⁻¹ * opIm Z * (A⁻¹)ᴴ)) := by simp only [mul_assoc]
      _ = (4 : ℂ) • (A⁻¹ * opIm Z * (A⁻¹)ᴴ) := by rw [hR2, one_mul]
  have hB₂_pd : B₂.PosDef := by
    have hconj : ((A⁻¹)ᴴᴴ * opIm Z * (A⁻¹)ᴴ).PosDef :=
      hZ.conjTranspose_mul_mul_same
        (Matrix.mulVec_injective_of_isUnit ⟨⟨(A⁻¹)ᴴ, Aᴴ, hsAR, hsAL⟩, rfl⟩)
    rw [Matrix.conjTranspose_conjTranspose] at hconj
    have hsymm : ((4 : ℂ) • (A⁻¹ * opIm Z * (A⁻¹)ᴴ)).IsHermitian := by
      change ((4 : ℂ) • (A⁻¹ * opIm Z * (A⁻¹)ᴴ))ᴴ = _
      rw [Matrix.conjTranspose_smul, show star (4 : ℂ) = (4 : ℂ) by norm_num,
        hconj.isHermitian.eq]
    have h4 : ((4 : ℂ) • (A⁻¹ * opIm Z * (A⁻¹)ᴴ)).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (by norm_num) (hconj.dotProduct_mulVec_pos hx)
    simpa [hB₂_eq] using h4
  have hB₂inv_eq : B₂⁻¹ = (1 / 4 : ℂ) • (Aᴴ * (opIm Z)⁻¹ * A) := by
    have hdet2 : IsUnit B₂.det := (Matrix.isUnit_iff_isUnit_det _).mp hB₂_pd.isUnit
    have hL2 : ((1 / 4 : ℂ) • (Aᴴ * (opIm Z)⁻¹ * A)) * B₂ = 1 := hAbs.2.2.1
    calc
      B₂⁻¹ = 1 * B₂⁻¹ := (one_mul _).symm
      _ = (((1 / 4 : ℂ) • (Aᴴ * (opIm Z)⁻¹ * A)) * B₂) * B₂⁻¹ := by rw [hL2]
      _ = (1 / 4 : ℂ) • (Aᴴ * (opIm Z)⁻¹ * A) := by
            rw [mul_assoc, Matrix.mul_nonsing_inv _ hdet2, mul_one]
  have hPull :
      Matrix.trace (B₂⁻¹ * dW * B₁⁻¹ * dW'ᴴ) = tubeLeviForm Z V V' := by
    have hAlg := hAbs.2.2.2.2
    rw [alg_wirtinger_second_var_eq] at hAlg
    change (A⁻¹)ᴴ * (((1 / 4 : ℂ) • (Aᴴ * (opIm Z)⁻¹ * A)) * dW *
        ((1 / 4 : ℂ) • (A * (opIm Z)⁻¹ * Aᴴ)) * dW'ᴴ) * Aᴴ =
      (1 / 4 : ℂ) • ((opIm Z)⁻¹ * V * (opIm Z)⁻¹ * V'ᴴ) at hAlg
    rw [← hB₂inv_eq, ← hB₁inv_eq] at hAlg
    have htr := congrArg Matrix.trace hAlg
    rw [Matrix.trace_mul_cycle, hsAL, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul] at htr
    exact htr
  refine ⟨hB₁_pd, hB₂_pd, hPull, ?_, ?_⟩
  · unfold tubeKahlerMetric; rw [hPull]
  · unfold tubeKahlerForm; rw [hPull]

end Topic4TubeDomainKahlerHessianAndPluriharmonicity

section Topic5TomitaTakesakiGeneratorsAndInvariance

variable {n : ℕ}

/-- **Infinitesimal Generator of `modularAutomorphismComplex` (`σ_t`) at `t = 0`:**
`HasDerivAt (fun t : ℝ => modularAutomorphismComplex ρ t A) (i • (CFC.log ρ * A - A * CFC.log ρ)) 0`. -/
theorem hasDerivAt_modularAutomorphismComplex_zero (ρ A : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => modularAutomorphismComplex ρ t A)
      (Complex.I • (CFC.log ρ * A - A * CFC.log ρ)) 0 := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) ℂ)
  let K : Matrix (Fin n) (Fin n) ℂ := Complex.I • CFC.log ρ
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ))
      K 0 := by
    have heq : (fun t : ℝ => NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ)) =
        fun t : ℝ => NormedSpace.exp (t • K) := by
      funext t
      dsimp [K]
      rw [real_smul_eq_complex_smul, smul_smul, mul_comm (t : ℂ) Complex.I]
    rw [heq]
    simpa [NormedSpace.exp_zero, one_mul] using
      (hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) K 0).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ))
      (-K) 0 := by
    have heq : (fun t : ℝ => NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ)) =
        fun t : ℝ => NormedSpace.exp (t • (-K)) := by
      funext t
      dsimp [K]
      rw [smul_neg, real_smul_eq_complex_smul, smul_smul, mul_comm (t : ℂ) Complex.I, neg_smul]
    rw [heq]
    simpa [NormedSpace.exp_zero, one_mul] using
      (hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) (-K) 0).hasDerivAt
  have hprod := (h1.mul_const A).mul h2
  have h01 : NormedSpace.exp ((Complex.I * ((0 : ℝ) : ℂ)) • CFC.log ρ) = 1 := by simp
  have h02 : NormedSpace.exp (-(Complex.I * ((0 : ℝ) : ℂ)) • CFC.log ρ) = 1 := by simp
  refine hprod.congr_deriv ?_
  rw [h01, h02, one_mul, mul_one]
  dsimp [K]
  rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, ← smul_add, sub_eq_add_neg]

/-- **Infinitesimal Generator of `modularFlowReal` (`ρ^t A ρ^{-t}`) at `t = 0` for `ρ.PosDef`:**
`HasDerivAt (fun t : ℝ => modularFlowReal ρ t A) (CFC.log ρ * A - A * CFC.log ρ) 0`. -/
theorem hasDerivAt_modularFlowReal_zero {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => modularFlowReal ρ t A) (CFC.log ρ * A - A * CFC.log ρ) 0 := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)
  have hstrict : IsStrictlyPositive ρ := Matrix.isStrictlyPositive_iff_posDef.mpr hρ
  have hexp_log : NormedSpace.exp (CFC.log ρ) = ρ := CFC.exp_log ρ hstrict
  have hrpow_eq_exp (t : ℝ) : CFC.rpow ρ t = NormedSpace.exp (t • CFC.log ρ) := by
    let U := hρ.isHermitian.eigenvectorUnitary
    let φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
    have hlog_diag : CFC.log ρ = φ (Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘
        hρ.isHermitian.eigenvalues)) := by
      unfold CFC.log
      exact hρ.isHermitian.cfc_eq Real.log
    have hrpow_diag : CFC.rpow ρ t =
        φ (Matrix.diagonal (fun i : Fin n => hρ.isHermitian.eigenvalues i ^ t)) := by
      rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hρ.posSemidef.nonneg,
        hρ.isHermitian.cfc_eq (fun x : ℝ => x ^ t)]
      rfl
    have hexp_diag :
        NormedSpace.exp (t • Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘
            hρ.isHermitian.eigenvalues)) =
          Matrix.diagonal (fun i : Fin n => hρ.isHermitian.eigenvalues i ^ t) := by
      have hdiag : t • Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘ hρ.isHermitian.eigenvalues) =
          Matrix.diagonal (fun i : Fin n => t * Real.log (hρ.isHermitian.eigenvalues i)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.exp_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        have hpi := (NormedSpace.map_exp (f := Pi.evalAlgHom ℝ (fun _ : Fin n => ℝ) i)
          (continuous_apply i) (fun k : Fin n => t * Real.log (hρ.isHermitian.eigenvalues k))).symm
        change (Pi.evalAlgHom ℝ (fun _ : Fin n => ℝ) i)
          (NormedSpace.exp (fun k : Fin n => t * Real.log (hρ.isHermitian.eigenvalues k))) = _
        rw [← hpi]
        change NormedSpace.exp (t * Real.log (hρ.isHermitian.eigenvalues i)) = _
        rw [← Real.exp_eq_exp_ℝ, Real.rpow_def_of_pos (hρ.eigenvalues_pos i), mul_comm]
      · simp [hij]
    have hφ_exp :
        NormedSpace.exp (t • CFC.log ρ) =
          φ (NormedSpace.exp (t • Matrix.diagonal (RCLike.ofReal ∘ Real.log ∘
            hρ.isHermitian.eigenvalues))) := by
      rw [hlog_diag, ← map_smul φ]
      let φAlg : Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
        (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U).toAlgEquiv.toAlgHom
      have hcont : Continuous φAlg := by
        change Continuous (fun M : Matrix (Fin n) (Fin n) ℝ =>
          (U : Matrix (Fin n) (Fin n) ℝ) * M * star (U : Matrix (Fin n) (Fin n) ℝ))
        exact (continuous_const.mul continuous_id).mul continuous_const
      exact (NormedSpace.map_exp (f := φAlg) hcont _).symm
    rw [hrpow_diag, hφ_exp, hexp_diag]
  have hfun : (fun t : ℝ => modularFlowReal ρ t A) =
      fun t : ℝ => NormedSpace.exp (t • CFC.log ρ) * A * NormedSpace.exp (t • (-CFC.log ρ)) := by
    funext t
    unfold modularFlowReal
    rw [hrpow_eq_exp t, hrpow_eq_exp (-t), neg_smul, ← smul_neg]
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • CFC.log ρ)) (CFC.log ρ) 0 := by
    simpa [NormedSpace.exp_zero, one_mul] using
      (hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) (CFC.log ρ) 0).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (-CFC.log ρ))) (-CFC.log ρ) 0 := by
    simpa [NormedSpace.exp_zero, one_mul] using
      (hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) (-CFC.log ρ) 0).hasDerivAt
  have hprod := (h1.mul_const A).mul h2
  refine hprod.congr_deriv ?_
  simp [one_mul, mul_one, ← sub_eq_add_neg]

/-- Concrete real and complex Tomita–Takesaki KMS boundary identities:
`Tr(ρ A B) = Tr(ρ B Δ_ρ(A))`. -/
theorem kms_trace_real {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (ρ * A * B) = Matrix.trace (ρ * B * tomitaDeltaReal ρ A) := by
  have hρdet : IsUnit ρ.det := isUnit_iff_ne_zero.mpr hρ.det_pos.ne'
  let M : AbstractModularTriple (Matrix (Fin n) (Fin n) ℝ) ℝ :=
    { rho := ρ
      rhoInv := ρ⁻¹
      rho_star := hρ.isHermitian.eq
      rhoInv_star := hρ.inv.isHermitian.eq
      rho_mul_inv := Matrix.mul_nonsing_inv ρ hρdet
      inv_mul_rho := Matrix.nonsing_inv_mul ρ hρdet
      tau := (Matrix.traceLinearMap (Fin n) ℝ ℝ).toAddMonoidHom
      tau_cyclic := Matrix.trace_mul_comm }
  exact M.kms_identity A B

theorem kms_trace_complex {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsStrictlyPositive ρ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (ρ * A * B) = Matrix.trace (ρ * B * tomitaDeltaComplex ρ A) := by
  have hpd := Matrix.isStrictlyPositive_iff_posDef.mp hρ
  have hρdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  let M : AbstractModularTriple (Matrix (Fin n) (Fin n) ℂ) ℂ :=
    { rho := ρ
      rhoInv := ρ⁻¹
      rho_star := hpd.isHermitian.eq
      rhoInv_star := hpd.inv.isHermitian.eq
      rho_mul_inv := Matrix.mul_nonsing_inv ρ hρdet
      inv_mul_rho := Matrix.nonsing_inv_mul ρ hρdet
      tau := (Matrix.traceLinearMap (Fin n) ℂ ℂ).toAddMonoidHom
      tau_cyclic := Matrix.trace_mul_comm }
  exact M.kms_identity A B

/-- **Modular Invariance of `complexBkmMetric` under `σ_t = modularAutomorphismComplex ρ t`:**
`complexBkmMetric ρ (σ_t V) (σ_t W) = complexBkmMetric ρ V W` for all `IsStrictlyPositive ρ`. -/
theorem complex_bkm_metric_modular_invariant {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsStrictlyPositive ρ) (t : ℝ) (V W : Matrix (Fin n) (Fin n) ℂ) :
    complexBkmMetric ρ (modularAutomorphismComplex ρ t V) (modularAutomorphismComplex ρ t W) =
      complexBkmMetric ρ V W := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) ℂ)
  let Ut : Matrix (Fin n) (Fin n) ℂ := NormedSpace.exp ((Complex.I * (t : ℂ)) • CFC.log ρ)
  have hlog_sa : star (CFC.log ρ) = CFC.log ρ := IsSelfAdjoint.log
  have hcomm_smul (a b : ℂ) : Commute (a • CFC.log ρ) (b • CFC.log ρ) :=
    ((Commute.refl (CFC.log ρ)).smul_left a).smul_right b
  have hexp_add (a b : ℂ) :
      NormedSpace.exp (a • CFC.log ρ) * NormedSpace.exp (b • CFC.log ρ) =
        NormedSpace.exp ((a + b) • CFC.log ρ) := by
    rw [← NormedSpace.exp_add_of_commute (hcomm_smul a b), ← add_smul]
  have hUt_star : Utᴴ = NormedSpace.exp (-(Complex.I * (t : ℂ)) • CFC.log ρ) := by
    dsimp [Ut]
    rw [← Matrix.star_eq_conjTranspose, NormedSpace.star_exp, star_smul, hlog_sa]
    congr 1
    simp [mul_comm]
  have hUt_mem : Ut ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change Ut * Utᴴ = 1
    rw [hUt_star]
    dsimp [Ut]
    rw [hexp_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  let u : Matrix.unitaryGroup (Fin n) ℂ := ⟨Ut, hUt_mem⟩
  have hρ_eq : ρ = NormedSpace.exp (CFC.log ρ) := (CFC.exp_log ρ hρ).symm
  have hcomm_ρ : Commute ρ Ut := by
    nth_rw 1 [hρ_eq]
    exact (((Commute.refl (CFC.log ρ)).smul_right (Complex.I * (t : ℂ))).exp_left).exp_right
  have huR : u.1 * u.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self u
  have hρ_conj : u.1 * ρ * u.1ᴴ = ρ := by
    change Ut * ρ * Utᴴ = ρ
    rw [← hcomm_ρ.eq, mul_assoc, huR, mul_one]
  have hinv := (complex_bkm_metric_strict_pos_and_unitary_invariant hρ u V W).2.2
  rw [hρ_conj] at hinv
  simpa [modularAutomorphismComplex, u, Ut, hUt_star] using hinv

/-- **Modular Invariance of `dikinMetric` under `modularFlowReal`:**
`dikinMetric X (modularFlowReal X.mat t V) (modularFlowReal X.mat t W) = dikinMetric X V W`. -/
theorem dikin_metric_modularFlowReal_invariant (X : SPD n) (t : ℝ)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric X (modularFlowReal X.mat t V) (modularFlowReal X.mat t W) =
      dikinMetric X V W := by
  have hunit : IsUnit X.mat := X.pos.isUnit
  have hXdet : IsUnit X.mat.det := isUnit_iff_ne_zero.mpr X.det_ne_zero
  have hmul (u v : ℝ) : CFC.rpow X.mat u * CFC.rpow X.mat v = CFC.rpow X.mat (u + v) :=
    (CFC.rpow_add hunit (x := u) (y := v)).symm
  have hid : CFC.rpow X.mat (-t) * CFC.rpow X.mat t = 1 := by
    rw [hmul (-t) t, neg_add_cancel, CFC.rpow_eq_pow,
      CFC.rpow_zero (a := X.mat) (Matrix.PosDef.posSemidef X.pos).nonneg]
  have hX_nn : 0 ≤ X.mat := (Matrix.PosDef.posSemidef X.pos).nonneg
  have hcomm_rpow (u : ℝ) : Commute X.mat (CFC.rpow X.mat u) := by
    have h1 : X.mat = CFC.rpow X.mat 1 := (CFC.rpow_one (a := X.mat) hX_nn).symm
    change X.mat * CFC.rpow X.mat u = CFC.rpow X.mat u * X.mat
    calc
      X.mat * CFC.rpow X.mat u = CFC.rpow X.mat 1 * CFC.rpow X.mat u := by nth_rw 1 [h1]
      _ = CFC.rpow X.mat (1 + u) := hmul 1 u
      _ = CFC.rpow X.mat (u + 1) := by rw [add_comm]
      _ = CFC.rpow X.mat u * CFC.rpow X.mat 1 := (hmul u 1).symm
      _ = CFC.rpow X.mat u * X.mat := by rw [← h1]
  have hcomm_inv (u : ℝ) : Commute X.mat⁻¹ (CFC.rpow X.mat u) := by
    have hL := Matrix.nonsing_inv_mul X.mat hXdet
    have hR := Matrix.mul_nonsing_inv X.mat hXdet
    change X.mat⁻¹ * CFC.rpow X.mat u = CFC.rpow X.mat u * X.mat⁻¹
    calc
      X.mat⁻¹ * CFC.rpow X.mat u
          = X.mat⁻¹ * CFC.rpow X.mat u * (X.mat * X.mat⁻¹) := by rw [hR, mul_one]
      _ = X.mat⁻¹ * (CFC.rpow X.mat u * X.mat) * X.mat⁻¹ := by simp only [mul_assoc]
      _ = X.mat⁻¹ * (X.mat * CFC.rpow X.mat u) * X.mat⁻¹ := by rw [(hcomm_rpow u).eq]
      _ = (X.mat⁻¹ * X.mat) * CFC.rpow X.mat u * X.mat⁻¹ := by simp only [mul_assoc]
      _ = CFC.rpow X.mat u * X.mat⁻¹ := by rw [hL, one_mul]
  unfold dikinMetric modularFlowReal
  calc
    Matrix.trace (X.mat⁻¹ * (CFC.rpow X.mat t * V * CFC.rpow X.mat (-t)) * X.mat⁻¹ *
        (CFC.rpow X.mat t * W * CFC.rpow X.mat (-t)))
        = Matrix.trace ((X.mat⁻¹ * CFC.rpow X.mat t) * V *
            (CFC.rpow X.mat (-t) * X.mat⁻¹ * CFC.rpow X.mat t) * W * CFC.rpow X.mat (-t)) := by
          simp only [mul_assoc]
    _ = Matrix.trace ((CFC.rpow X.mat t * X.mat⁻¹) * V *
          (X.mat⁻¹ * (CFC.rpow X.mat (-t) * CFC.rpow X.mat t)) * W * CFC.rpow X.mat (-t)) := by
          rw [(hcomm_inv t).eq, ← (hcomm_inv (-t)).eq]; simp only [mul_assoc]
    _ = Matrix.trace (CFC.rpow X.mat t * (X.mat⁻¹ * V * X.mat⁻¹ * W) * CFC.rpow X.mat (-t)) := by
          rw [hid, mul_one]; simp only [mul_assoc]
    _ = Matrix.trace (X.mat⁻¹ * V * X.mat⁻¹ * W) := by
          rw [Matrix.trace_mul_cycle, hid, Matrix.one_mul]

/-- **Adjoint Isometric Invariance of `bkmMetricResolvent` under Real Modular Flow:**
`bkmMetricResolvent ρ (modularFlowReal ρ (-t) V) (modularFlowReal ρ t W) = bkmMetricResolvent ρ V W`. -/
theorem bkm_metric_resolvent_modularFlowReal_adjoint_invariant
    {ρ : Matrix (Fin n) (Fin n) ℝ} (hρ : ρ.PosDef) (t : ℝ)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    bkmMetricResolvent ρ (modularFlowReal ρ (-t) V) (modularFlowReal ρ t W) =
      bkmMetricResolvent ρ V W := by
  have hunit : IsUnit ρ := hρ.isUnit
  have hmul (u v : ℝ) : CFC.rpow ρ u * CFC.rpow ρ v = CFC.rpow ρ (u + v) :=
    (CFC.rpow_add hunit (x := u) (y := v)).symm
  have hid : CFC.rpow ρ (-t) * CFC.rpow ρ t = 1 := by
    rw [hmul (-t) t, neg_add_cancel, CFC.rpow_eq_pow, CFC.rpow_zero (a := ρ) hρ.posSemidef.nonneg]
  have hid2 : CFC.rpow ρ t * CFC.rpow ρ (-t) = 1 := by
    rw [hmul t (-t), add_neg_cancel, CFC.rpow_eq_pow, CFC.rpow_zero (a := ρ) hρ.posSemidef.nonneg]
  have hcomm_res (s : ℝ) (hs : 0 ≤ s) (u : ℝ) :
      Commute (CFC.rpow ρ u) ((ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹) := by
    have h1 : Commute ρ (CFC.rpow ρ u) := by
      have hone : ρ = CFC.rpow ρ 1 := (CFC.rpow_one ρ).symm
      change ρ * CFC.rpow ρ u = CFC.rpow ρ u * ρ
      calc
        ρ * CFC.rpow ρ u = CFC.rpow ρ 1 * CFC.rpow ρ u := by nth_rw 1 [hone]
        _ = CFC.rpow ρ (1 + u) := hmul 1 u
        _ = CFC.rpow ρ (u + 1) := by rw [add_comm]
        _ = CFC.rpow ρ u * CFC.rpow ρ 1 := (hmul u 1).symm
        _ = CFC.rpow ρ u * ρ := by rw [← hone]
    have h2 : Commute (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)) (CFC.rpow ρ u) :=
      h1.add_left ((Commute.one_left _).smul_left s)
    have hDet : IsUnit (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
      have hpd : (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
        have hsymm : (ρ + s • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
          hρ.isHermitian.add (Matrix.isHermitian_one.smul (IsSelfAdjoint.all s))
        refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx => ?_
        have ha : 0 < x† ⬝ᵥ (ρ *ᵥ x) := hρ.dotProduct_mulVec_pos hx
        have hb : 0 ≤ s * (x† ⬝ᵥ x) := mul_nonneg hs (dotProduct_self_star_nonneg x)
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
        exact add_pos_of_pos_of_nonneg ha hb
      exact isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
    have hL := Matrix.nonsing_inv_mul _ hDet
    have hR := Matrix.mul_nonsing_inv _ hDet
    change CFC.rpow ρ u * (ρ + s • 1)⁻¹ = (ρ + s • 1)⁻¹ * CFC.rpow ρ u
    calc
      CFC.rpow ρ u * (ρ + s • 1)⁻¹
          = ((ρ + s • 1)⁻¹ * (ρ + s • 1)) * CFC.rpow ρ u * (ρ + s • 1)⁻¹ := by rw [hL, one_mul]
      _ = (ρ + s • 1)⁻¹ * ((ρ + s • 1) * CFC.rpow ρ u) * (ρ + s • 1)⁻¹ := by simp only [mul_assoc]
      _ = (ρ + s • 1)⁻¹ * (CFC.rpow ρ u * (ρ + s • 1)) * (ρ + s • 1)⁻¹ := by rw [h2.eq]
      _ = (ρ + s • 1)⁻¹ * CFC.rpow ρ u * ((ρ + s • 1) * (ρ + s • 1)⁻¹) := by simp only [mul_assoc]
      _ = (ρ + s • 1)⁻¹ * CFC.rpow ρ u := by rw [hR, mul_one]
  let conjFlow : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ)
      (CFC.rpow ρ t) (CFC.rpow ρ (-t))
  have hint := integrable_on_resolvent_inv_integrand hρ W
  have hres : resolventInvL ρ (modularFlowReal ρ t W) =
      CFC.rpow ρ t * resolventInvL ρ W * CFC.rpow ρ (-t) := by
    unfold resolventInvL modularFlowReal
    change _ = conjFlow (∫ s in Set.Ioi (0 : ℝ), _)
    rw [← conjFlow.integral_comp_comm hint]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [conjFlow, ContinuousLinearMap.mulLeftRight_apply]
    calc
      (ρ + s • 1)⁻¹ * (CFC.rpow ρ t * W * CFC.rpow ρ (-t)) * (ρ + s • 1)⁻¹
          = ((ρ + s • 1)⁻¹ * CFC.rpow ρ t) * W * (CFC.rpow ρ (-t) * (ρ + s • 1)⁻¹) := by
            simp only [mul_assoc]
      _ = (CFC.rpow ρ t * (ρ + s • 1)⁻¹) * W * ((ρ + s • 1)⁻¹ * CFC.rpow ρ (-t)) := by
            rw [← (hcomm_res s (le_of_lt hs) t).eq, (hcomm_res s (le_of_lt hs) (-t)).eq]
      _ = CFC.rpow ρ t * ((ρ + s • 1)⁻¹ * W * (ρ + s • 1)⁻¹) * CFC.rpow ρ (-t) := by
            simp only [mul_assoc]
  have hsa (r : ℝ) : (CFC.rpow ρ r)ᵀ = CFC.rpow ρ r :=
    Matrix.isHermitian_iff_isSymm.mp (IsSelfAdjoint.of_nonneg CFC.rpow_nonneg)
  unfold bkmMetricResolvent
  rw [hres]
  have hVT : (modularFlowReal ρ (-t) V)ᵀ = CFC.rpow ρ t * Vᵀ * CFC.rpow ρ (-t) := by
    unfold modularFlowReal
    simp only [neg_neg]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hsa (-t), hsa t, mul_assoc]
  rw [hVT]
  calc
    Matrix.trace ((CFC.rpow ρ t * Vᵀ * CFC.rpow ρ (-t)) *
        (CFC.rpow ρ t * resolventInvL ρ W * CFC.rpow ρ (-t)))
        = Matrix.trace (CFC.rpow ρ t * Vᵀ * (CFC.rpow ρ (-t) * CFC.rpow ρ t) *
            resolventInvL ρ W * CFC.rpow ρ (-t)) := by simp only [mul_assoc]
    _ = Matrix.trace (CFC.rpow ρ t * (Vᵀ * resolventInvL ρ W) * CFC.rpow ρ (-t)) := by
          rw [hid, mul_one]; simp only [mul_assoc]
    _ = Matrix.trace (Vᵀ * resolventInvL ρ W) := by
          rw [Matrix.trace_mul_cycle, hid, Matrix.one_mul]

end Topic5TomitaTakesakiGeneratorsAndInvariance

section TrapT16NoncommutativityAndNonSymmetricSiegelWitnesses

/-- Trap T16 noncommutativity witness over `ℝ` (`2 × 2` and `(n + 2) × (n + 2)`). -/
theorem matrix_real_noncomm_witness (n : ℕ) :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A) :=
  ⟨ErlangenLogPotentialOrder01.mat2_real_noncomm_witness,
    ErlangenLogPotentialOrder01.mat_n_plus_two_real_noncomm_witness n⟩

/-- Trap T16 noncommutativity witness over `ℂ` (`2 × 2` and `(n + 2) × (n + 2)`). -/
theorem matrix_complex_noncomm_witness (n : ℕ) :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ, A * B ≠ B * A) :=
  ⟨mat2_complex_noncomm_witness, mat_n_plus_two_complex_noncomm_witness n⟩

/-- Explicit non-symmetric `Z ∈ ℍ(M₂(ℂ))` witness (`(opIm Z).PosDef ∧ Zᵀ ≠ Z`),
confirming Topic 4 pluriharmonicity and `Sp₂` invariance apply without `Zᵀ = Z`. -/
theorem nonsymmetric_siegel_upper_half_witness :
    ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, (opIm Z).PosDef ∧ Zᵀ ≠ Z := by
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 1; 0, Complex.I]
  refine ⟨Z, ?_, ?_⟩
  · have hIm : opIm Z = !![1, -(Complex.I / 2); Complex.I / 2, 1] := by
      unfold opIm opKernel
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Z, Matrix.conjTranspose_apply, Complex.star_def] <;>
        ring_nf <;> simp only [Complex.I_sq, pow_succ, pow_zero, one_mul] <;> ring
    have hHerm : (opIm Z).IsHermitian := isSelfAdjoint_opIm Z
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv => ?_
    have hsum :
        v† ⬝ᵥ (opIm Z *ᵥ v) =
          (((1 / 2 : ℝ) * (Complex.normSq (v 0) + Complex.normSq (v 1) +
            Complex.normSq (v 0 - Complex.I * v 1)) : ℝ) : ℂ) := by
      rw [hIm]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Pi.star_apply, Complex.star_def]
      apply Complex.ext <;> simp [Complex.normSq] <;> ring
    rw [hsum]
    have hpos_re : 0 < (1 / 2 : ℝ) * (Complex.normSq (v 0) + Complex.normSq (v 1) +
        Complex.normSq (v 0 - Complex.I * v 1)) := by
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h0
        push_neg at h0
        apply hv
        ext i; fin_cases i <;> [exact h0.1; exact h0.2]
      rcases hne with h0 | h1
      · have hp := Complex.normSq_pos.mpr h0
        have hn1 := Complex.normSq_nonneg (v 1)
        have hn2 := Complex.normSq_nonneg (v 0 - Complex.I * v 1)
        linarith
      · have hp := Complex.normSq_pos.mpr h1
        have hn0 := Complex.normSq_nonneg (v 0)
        have hn2 := Complex.normSq_nonneg (v 0 - Complex.I * v 1)
        linarith
    exact_mod_cast hpos_re
  · intro hT
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hT
    norm_num [Z] at h10

end TrapT16NoncommutativityAndNonSymmetricSiegelWitnesses

end InfoGeometry.PureMath.Order12OperatorCalculusMatrix

end
