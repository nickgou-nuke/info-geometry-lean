/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import InfoGeometry.Canonical.RelativisticFMD5Graded

set_option autoImplicit false

/-!
# Upper Forward-Tube Wavepackets & Real-Rotor `M₂(ℝ[J])` Lightcone–Circular Twisted Tubes

This module locks down two core geometric repairs from the Relativistic FMD audit:

1. **Upper Forward Tube `𝒯₊ = ℝ^{1,3} + i V₊` vs. Lower-Tube Divergence:**
   * In `(+---)` signature on the future mass shell `H_m⁺` (`p² = m² > 0, p₀ > 0`) and future
     lightcone `V₊` (`y² > 0, y₀ > 0`), `m √(y²) ≤ p · y`. Hence `exp(i p · z)` decays strictly
     on the upper tube `z = x + i y ∈ 𝒯₊` (`‖exp(i p · z)‖ = exp(-(p · y)) ≤ exp(-m √(y²))`),
     while exploding without bound along `H_m⁺` on the naive lower tube `x - i y`.
   * Proves convexity `V₊ + V₊ ⊆ V₊` and diagonal overlap timelike positivity
     `-(z* - z)² = 4 y² > 0`.
2. **Pure Real-Rotor `M₂(ℝ[J])` Chiral Lightcone & Twisted-Tube Algebra:**
   * Realizes `ℝ[J]` (`J² = -1, rev J = -J`) as a purely real commutative rotor ring without
     scalar `ℂ`;
   * Reduces the circular lightcone basis `{P₊, P₋, E₊, E₋}` to integer Peirce/nilpotent units
     in `M₂(ℝ[J])`, recovering the exact `(1,3)` Lorentzian determinant `x⁺ x⁻ - (x¹)² - (x²)²`;
   * Proves that complexifying into forward/backward tubes `ℤ_± = 𝕏(x) ± J 𝕏(y)` changes
     clockwise/anticlockwise corner intensity by `±4 (x¹ y² - x² y¹)`; an upper/lower
     parabolic shear occurs only on the separately stated phase-locked transverse sublocus,
     and is not used as a definition of tube membership or Robinson handedness;
   * Separates spatial parity `ε₂ Zᵀ (-ε₂)` (preserving `𝒯₊, 𝒯₋`) from tube conjugation
     `Z^‡` (exchanging `𝒯₊ ↔ 𝒯₋`), exposing the exact `2 x²` defect of `ε₂ Z^‡ (-ε₂)`.
-/

noncomputable section

namespace InfoGeometry.Canonical.ForwardTubeCoherentPacket

open Matrix
open InfoGeometry.Canonical.RelativisticFMD5Graded

/-! ## 1. Upper Forward Tube `𝒯₊` Convergence vs. Lower-Tube Divergence -/

/-- Open future lightcone `V₊ = { y ∈ ℝ^{1,3} | y₀ > 0 ∧ η(y,y) > 0 }`. -/
def InFutureLightCone (y : Fin 4 → ℝ) : Prop :=
  0 < y 0 ∧ 0 < minkEta y y

/-- Positive-energy mass shell `H_m⁺ = { p ∈ ℝ^{1,3} | m > 0 ∧ p₀ > 0 ∧ η(p,p) = m² }`. -/
def OnFutureMassShell (m : ℝ) (p : Fin 4 → ℝ) : Prop :=
  0 < m ∧ 0 < p 0 ∧ minkEta p p = m ^ 2

/-- Pair `(x, y)` representing a tube coordinate in `ℂ⁴`. -/
def TubePoint : Type := (Fin 4 → ℝ) × (Fin 4 → ℝ)

def TubePoint.x (z : TubePoint) : Fin 4 → ℝ := Prod.fst z
def TubePoint.y (z : TubePoint) : Fin 4 → ℝ := Prod.snd z

instance : Inhabited TubePoint :=
  inferInstanceAs (Inhabited ((Fin 4 → ℝ) × (Fin 4 → ℝ)))

/-- Upper forward-tube coordinate `z = x + i y`. -/
def upperTubeZ (z : TubePoint) : Fin 4 → ℂ :=
  fun μ => (z.x μ : ℂ) + Complex.I * (z.y μ : ℂ)

/-- Naive lower-tube coordinate `z = x - i y`. -/
def lowerTubeZ (z : TubePoint) : Fin 4 → ℂ :=
  fun μ => (z.x μ : ℂ) - Complex.I * (z.y μ : ℂ)

/-- Reverse Cauchy–Schwarz on `H_m⁺ × V₊`: `m √(η(y,y)) ≤ η(p, y)`. -/
theorem upperTube_pairing_ge {p y : Fin 4 → ℝ} {m : ℝ}
    (hp : OnFutureMassShell m p) (hy : InFutureLightCone y) :
    m * Real.sqrt (minkEta y y) ≤ minkEta p y := by
  rcases hp with ⟨hm, hp0, hpp⟩
  rcases hy with ⟨hy0, hyy⟩
  set σ : ℝ := Real.sqrt (minkEta y y)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hyy
  let u : Fin 4 → ℝ := σ⁻¹ • y
  have hu0 : 0 < u 0 := mul_pos (inv_pos.mpr hσ) hy0
  have hu : minkEta u u = 1 := by
    dsimp [u, minkEta]
    have hsq : σ ^ 2 = minkEta y y := Real.sq_sqrt (le_of_lt hyy)
    have hne : σ ≠ 0 := ne_of_gt hσ
    calc
      (σ⁻¹ * y 0) * (σ⁻¹ * y 0) - (σ⁻¹ * y 1) * (σ⁻¹ * y 1) -
          (σ⁻¹ * y 2) * (σ⁻¹ * y 2) - (σ⁻¹ * y 3) * (σ⁻¹ * y 3)
          = (σ ^ 2)⁻¹ * minkEta y y := by dsimp [minkEta]; ring
      _ = 1 := by rw [hsq, inv_mul_cancel₀ (ne_of_gt hyy)]
  have hbound := forwardTube_massShell_pairing_ge hm hσ hp0 hpp hu0 hu
  have hσu : σ • u = y := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hσ), one_smul]
  simpa [σ, hσu] using hbound.1

private lemma minkEtaC_real_tube_re (p : Fin 4 → ℝ) (z : TubePoint) :
    (Complex.I * minkEtaC (fun μ => (p μ : ℂ)) (upperTubeZ z)).re = -minkEta p z.y := by
  dsimp [minkEtaC, upperTubeZ, minkEta]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.add_re, zero_add]
  ring

private lemma minkEtaC_real_lowerTube_re (p : Fin 4 → ℝ) (z : TubePoint) :
    (Complex.I * minkEtaC (fun μ => (p μ : ℂ)) (lowerTubeZ z)).re = minkEta p z.y := by
  dsimp [minkEtaC, lowerTubeZ, minkEta]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    zero_add]
  ring

/-- Exact wavepacket modulus in the upper tube `𝒯₊`: `‖exp(i p · (x + i y))‖ = exp(-p · y)`. -/
theorem upperTube_phase_modulus_eq (p : Fin 4 → ℝ) (z : TubePoint) :
    ‖Complex.exp (Complex.I * minkEtaC (fun μ => (p μ : ℂ)) (upperTubeZ z))‖ =
      Real.exp (-minkEta p z.y) := by
  rw [Complex.norm_exp, minkEtaC_real_tube_re]

/-- Exponential damping bound across the upper tube `𝒯₊`. -/
theorem upperTube_phase_decay_bound {p : Fin 4 → ℝ} {m : ℝ} (z : TubePoint)
    (hp : OnFutureMassShell m p) (hy : InFutureLightCone z.y) :
    ‖Complex.exp (Complex.I * minkEtaC (fun μ => (p μ : ℂ)) (upperTubeZ z))‖ ≤
      Real.exp (-(m * Real.sqrt (minkEta z.y z.y))) := by
  rw [upperTube_phase_modulus_eq]
  exact Real.exp_le_exp.mpr (neg_le_neg (upperTube_pairing_ge hp hy))

/-- Exact wavepacket modulus in the naive lower tube `x - i y`: `‖exp(i p · (x - i y))‖ = exp(+p · y)`. -/
theorem lowerTube_phase_modulus_eq (p : Fin 4 → ℝ) (z : TubePoint) :
    ‖Complex.exp (Complex.I * minkEtaC (fun μ => (p μ : ℂ)) (lowerTubeZ z))‖ =
      Real.exp (minkEta p z.y) := by
  rw [Complex.norm_exp, minkEtaC_real_lowerTube_re]

/-- With the wrong sign `x - i y`, `exp(i p · (x - i y))` is unbounded along every mass shell `H_m⁺`. -/
theorem lowerTube_phase_unbounded {m : ℝ} (hm : 0 < m) (z : TubePoint)
    (hy : InFutureLightCone z.y) (B : ℝ) :
    ∃ p : Fin 4 → ℝ, OnFutureMassShell m p ∧
      B < ‖Complex.exp (Complex.I * minkEtaC (fun μ => (p μ : ℂ)) (lowerTubeZ z))‖ := by
  rcases hy with ⟨hy0, hyy⟩
  have h1lt : z.y 1 ^ 2 < z.y 0 ^ 2 := by
    dsimp [minkEta] at hyy
    nlinarith [sq_nonneg (z.y 2), sq_nonneg (z.y 3)]
  have hy1lt : z.y 1 < z.y 0 := by
    nlinarith [hy0, h1lt, sq_nonneg (z.y 0 - z.y 1)]
  have hdiffPos : 0 < z.y 0 - z.y 1 := sub_pos.mpr hy1lt
  set t : ℝ := max 0 (B / (z.y 0 - z.y 1))
  have ht0 : 0 ≤ t := le_max_left 0 _
  let p : Fin 4 → ℝ := ![Real.sqrt (m ^ 2 + t ^ 2), t, 0, 0]
  refine ⟨p, ⟨hm, ?_, ?_⟩, ?_⟩
  · refine Real.sqrt_pos.mpr ?_
    nlinarith [sq_pos_of_pos hm, sq_nonneg t]
  · dsimp [p, minkEta]
    have hnonneg : 0 ≤ m ^ 2 + t ^ 2 := by positivity
    rw [← sq, Real.sq_sqrt hnonneg]
    ring
  · rw [lowerTube_phase_modulus_eq]
    have hsqrt_ge : t ≤ Real.sqrt (m ^ 2 + t ^ 2) := by
      have hsq : t ^ 2 ≤ m ^ 2 + t ^ 2 := by nlinarith [sq_nonneg m]
      calc
        t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht0).symm
        _ ≤ Real.sqrt (m ^ 2 + t ^ 2) := Real.sqrt_le_sqrt hsq
    have hpair : B ≤ minkEta p z.y := by
      dsimp [p, minkEta]
      have hmul := mul_le_mul_of_nonneg_right hsqrt_ge (le_of_lt hy0)
      have hsub : t * (z.y 0 - z.y 1) ≤
          Real.sqrt (m ^ 2 + t ^ 2) * z.y 0 - t * z.y 1 := by
        calc
          t * (z.y 0 - z.y 1) = t * z.y 0 - t * z.y 1 := by ring
          _ ≤ Real.sqrt (m ^ 2 + t ^ 2) * z.y 0 - t * z.y 1 :=
            sub_le_sub_right hmul (t * z.y 1)
      have hdiv : B ≤ t * (z.y 0 - z.y 1) := by
        calc
          B = (B / (z.y 0 - z.y 1)) * (z.y 0 - z.y 1) := by
            field_simp [ne_of_gt hdiffPos]
          _ ≤ t * (z.y 0 - z.y 1) := by
            exact mul_le_mul_of_nonneg_right (le_max_right 0 _) (le_of_lt hdiffPos)
      linarith [hsub, hdiv]
    have hexp_gt : minkEta p z.y < Real.exp (minkEta p z.y) := by
      linarith [Real.add_one_le_exp (minkEta p z.y)]
    linarith [hpair, hexp_gt]

/-- Convexity of the open future lightcone: `V₊ + V₊ ⊆ V₊`. -/
theorem inFutureLightCone_add {y₁ y₂ : Fin 4 → ℝ}
    (h₁ : InFutureLightCone y₁) (h₂ : InFutureLightCone y₂) :
    InFutureLightCone (y₁ + y₂) := by
  rcases h₁ with ⟨h10, h11⟩
  rcases h₂ with ⟨h20, h22⟩
  refine ⟨add_pos h10 h20, ?_⟩
  set m := Real.sqrt (minkEta y₂ y₂)
  have hm : 0 < m := Real.sqrt_pos.mpr h22
  have h2sq : minkEta y₂ y₂ = m ^ 2 := (Real.sq_sqrt (le_of_lt h22)).symm
  have hpair := upperTube_pairing_ge (p := y₂) (y := y₁) ⟨hm, h20, h2sq⟩ ⟨h10, h11⟩
  have hm1 : 0 < m * Real.sqrt (minkEta y₁ y₁) := mul_pos hm (Real.sqrt_pos.mpr h11)
  have h12 : 0 < minkEta y₁ y₂ := by
    have hsym : minkEta y₁ y₂ = minkEta y₂ y₁ := by dsimp [minkEta]; ring
    linarith [hpair, hm1, hsym]
  have hexpand : minkEta (y₁ + y₂) (y₁ + y₂) =
      minkEta y₁ y₁ + 2 * minkEta y₁ y₂ + minkEta y₂ y₂ := by
    dsimp [minkEta]
    ring
  linarith [h11, h22, h12, hexpand]

/-- Diagonal two-point overlap invariant in the upper tube `-(z* - z)² = 4 y² > 0`. -/
theorem upperTube_diagonal_overlap_arg (z : TubePoint) (hy : InFutureLightCone z.y) :
    -(minkEtaC (fun μ => star (upperTubeZ z μ) - upperTubeZ z μ)
        (fun μ => star (upperTubeZ z μ) - upperTubeZ z μ)) =
      ((4 * minkEta z.y z.y : ℝ) : ℂ) ∧ 0 < 4 * minkEta z.y z.y := by
  constructor
  · rw [minkEtaC]
    have hcomponent (μ : Fin 4) :
        star (upperTubeZ z μ) - upperTubeZ z μ =
          -2 * Complex.I * (z.y μ : ℂ) := by
      simp [upperTubeZ]
      ring
    have hsq (a : ℂ) : (-2 * Complex.I * a) * (-2 * Complex.I * a) = -4 * a * a := by
      linear_combination 4 * a * a * Complex.I_sq
    simp_rw [hcomponent, hsq]
    dsimp [minkEta]
    push_cast
    ring
  · linarith [hy.2]

/-! ## 2. Real-Bivector `M₂(ℝ[J])` Lightcone–Circular Twisted-Tube Algebra -/

/-- Pure real commutative rotor ring `ℝ[J]` (`J² = -1`) realizing transverse circular phases
and causal tube shifts without scalar `ℂ`. -/
@[ext]
structure RealRotor : Type where
  re : ℝ
  im : ℝ

@[simp] theorem RealRotor.mk_re (a b : ℝ) : (⟨a, b⟩ : RealRotor).re = a := rfl
@[simp] theorem RealRotor.mk_im (a b : ℝ) : (⟨a, b⟩ : RealRotor).im = b := rfl

namespace RealRotor

instance : Zero RealRotor := ⟨⟨0, 0⟩⟩
instance : One RealRotor := ⟨⟨1, 0⟩⟩
instance : Add RealRotor := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Sub RealRotor := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Neg RealRotor := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Mul RealRotor := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast RealRotor := ⟨fun n => ⟨(n : ℝ), 0⟩⟩
instance : IntCast RealRotor := ⟨fun n => ⟨(n : ℝ), 0⟩⟩

@[simp] lemma zero_re : (0 : RealRotor).re = 0 := rfl
@[simp] lemma zero_im : (0 : RealRotor).im = 0 := rfl
@[simp] lemma one_re : (1 : RealRotor).re = 1 := rfl
@[simp] lemma one_im : (1 : RealRotor).im = 0 := rfl
@[simp] lemma add_re (a b : RealRotor) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : RealRotor) : (a + b).im = a.im + b.im := rfl
@[simp] lemma sub_re (a b : RealRotor) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : RealRotor) : (a - b).im = a.im - b.im := rfl
@[simp] lemma neg_re (a : RealRotor) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : RealRotor) : (-a).im = -a.im := rfl
@[simp] lemma mul_re (a b : RealRotor) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma mul_im (a b : RealRotor) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : ((n : RealRotor)).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : ((n : RealRotor)).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : ((n : RealRotor)).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : ((n : RealRotor)).im = 0 := rfl

instance : CommRing RealRotor where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast n := ⟨(n : ℝ), 0⟩
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast n := ⟨(n : ℝ), 0⟩
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

/-- Geometric rotor generator `J` (`J² = -1`). -/
def rotorJ : RealRotor := ⟨0, 1⟩

/-- Clifford reversal on `ℝ[J]`: `(a + b J)~ = a - b J`. -/
def rev (z : RealRotor) : RealRotor := ⟨z.re, -z.im⟩

/-- Rotor squared modulus `a² + b²`. -/
def normSq (z : RealRotor) : ℝ := z.re ^ 2 + z.im ^ 2

@[simp] theorem rotorJ_sq : rotorJ * rotorJ = (-1 : RealRotor) := by
  ext <;> simp [rotorJ]

@[simp] theorem rev_rotorJ : rotorJ.rev = -rotorJ := by
  ext <;> simp [rotorJ, rev]

@[simp] theorem mul_rev (z : RealRotor) : z * z.rev = ⟨z.normSq, 0⟩ := by
  ext <;> simp [rev, normSq] <;> ring

end RealRotor

open RealRotor

@[reducible] def M2R := Matrix (Fin 2) (Fin 2) RealRotor

/-- Lightcone idempotent projectors `P₊, P₋` and circular nilpotent ladders `E₊, E₋`. -/
def Pplus : M2R := !![1, 0; 0, 0]
def Pminus : M2R := !![0, 0; 0, 1]
def Eplus : M2R := !![0, 1; 0, 0]
def Eminus : M2R := !![0, 0; 1, 0]

theorem circular_ladder_relations :
    Eplus * Eplus = 0 ∧
    Eminus * Eminus = 0 ∧
    Eplus * Eminus = Pplus ∧
    Eminus * Eplus = Pminus ∧
    Eplus * Eminus ≠ Eminus * Eplus := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j <;> fin_cases i <;> fin_cases j <;> simp [Eplus, Matrix.mul_apply]
  · ext i j <;> fin_cases i <;> fin_cases j <;> simp [Eminus, Matrix.mul_apply]
  · ext i j <;> fin_cases i <;> fin_cases j <;> simp [Eplus, Eminus, Pplus, Matrix.mul_apply]
  · ext i j <;> fin_cases i <;> fin_cases j <;> simp [Eplus, Eminus, Pminus, Matrix.mul_apply]
  · intro h
    have h00 := congrArg (fun M : M2R => (M 0 0).re) h
    simp [Eplus, Eminus, Matrix.mul_apply] at h00

/-- Real-rotor Pauli `2 × 2` representation of a Minkowski 4-vector `x = (x⁰, x¹, x², x³)`. -/
def pauliRotor4Vec (x : Fin 4 → ℝ) : M2R :=
  !![⟨x 0 + x 3, 0⟩, ⟨x 1, -x 2⟩;
     ⟨x 1, x 2⟩, ⟨x 0 - x 3, 0⟩]

/-- Determinant over `ℝ[J]` for `2 × 2` matrices. -/
def detRotor (M : M2R) : RealRotor :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

/-- Reversal-Hermitian adjoint `M^‡ = rev(Mᵀ)`. -/
def revDag (M : M2R) : M2R :=
  Matrix.of fun i j => (M j i).rev

theorem detRotor_pauliRotor4Vec (x : Fin 4 → ℝ) :
    detRotor (pauliRotor4Vec x) = ⟨minkEta x x, 0⟩ := by
  ext <;> simp [detRotor, pauliRotor4Vec, minkEta] <;> ring

theorem revDag_pauliRotor4Vec (x : Fin 4 → ℝ) :
    revDag (pauliRotor4Vec x) = pauliRotor4Vec x := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [revDag, pauliRotor4Vec, rev]

/-- Forward (`ℤ₊`) and backward (`ℤ₋`) tube matrices in `M₂(ℝ[J])`. -/
def tubePlus (x y : Fin 4 → ℝ) : M2R :=
  pauliRotor4Vec x + rotorJ • pauliRotor4Vec y

def tubeMinus (x y : Fin 4 → ℝ) : M2R :=
  pauliRotor4Vec x - rotorJ • pauliRotor4Vec y

theorem revDag_tubePlus (x y : Fin 4 → ℝ) :
    revDag (tubePlus x y) = tubeMinus x y := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [revDag, tubePlus, tubeMinus, pauliRotor4Vec, rotorJ, rev] <;> ring

/-- Entering the forward/backward tube splits clockwise vs. anticlockwise corner intensity
by `±4 (x¹ y² - x² y¹)`. -/
theorem tubePlus_transverse_corner_intensity_difference (x y : Fin 4 → ℝ) :
    (tubePlus x y 0 1).normSq - (tubePlus x y 1 0).normSq =
      4 * (x 1 * y 2 - x 2 * y 1) := by
  simp [tubePlus, pauliRotor4Vec, rotorJ, normSq]
  ring

theorem tubeMinus_transverse_corner_intensity_difference (x y : Fin 4 → ℝ) :
    (tubeMinus x y 0 1).normSq - (tubeMinus x y 1 0).normSq =
      -(4 * (x 1 * y 2 - x 2 * y 1)) := by
  simp [tubeMinus, pauliRotor4Vec, rotorJ, normSq]
  ring

/-- Circular transverse phase-locking (`y¹ = -x², y² = x¹`) makes the
`tubePlus` matrix upper triangular by forcing its lower-left corner to zero. -/
theorem tubePlus_upper_triangular_shear_on_phase_lock {x y : Fin 4 → ℝ}
    (hy1 : y 1 = -x 2) (hy2 : y 2 = x 1) :
    tubePlus x y 1 0 = 0 := by
  ext <;> simp [tubePlus, pauliRotor4Vec, rotorJ, hy1, hy2]

/-- The same phase-locking condition makes the `tubeMinus` matrix lower
triangular by forcing its upper-right corner to zero. -/
theorem tubeMinus_lower_triangular_shear_on_phase_lock {x y : Fin 4 → ℝ}
    (hy1 : y 1 = -x 2) (hy2 : y 2 = x 1) :
    tubeMinus x y 0 1 = 0 := by
  ext <;> simp [tubeMinus, pauliRotor4Vec, rotorJ, hy1, hy2]

/-- The vanishing upper-tube corner is exactly the transverse phase-lock condition.
Thus this triangular shear is a constrained sublocus, independent of the causal
future-tube inequality. -/
theorem tubePlus_upper_shear_iff_phase_lock (x y : Fin 4 → ℝ) :
    tubePlus x y 1 0 = 0 ↔ y 1 = -x 2 ∧ y 2 = x 1 := by
  change (⟨x 1, x 2⟩ + rotorJ * ⟨y 1, y 2⟩ : RealRotor) = 0 ↔
    y 1 = -x 2 ∧ y 2 = x 1
  constructor
  · intro h
    have hre := congrArg RealRotor.re h
    have him := congrArg RealRotor.im h
    simp [rotorJ] at hre him
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    ext <;> simp [rotorJ, h1, h2]

/-- The vanishing lower-tube corner is exactly the same transverse phase-lock
condition; in this convention the complementary corner is the only one not
forced to vanish by that condition. -/
theorem tubeMinus_lower_shear_iff_phase_lock (x y : Fin 4 → ℝ) :
    tubeMinus x y 0 1 = 0 ↔ y 1 = -x 2 ∧ y 2 = x 1 := by
  change (⟨x 1, -x 2⟩ - rotorJ * ⟨y 1, -y 2⟩ : RealRotor) = 0 ↔
    y 1 = -x 2 ∧ y 2 = x 1
  constructor
  · intro h
    have hre := congrArg RealRotor.re h
    have him := congrArg RealRotor.im h
    simp [rotorJ] at hre him
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    ext <;> simp [rotorJ, h1, h2]

/-- Symplectic `2 × 2` spinor metric `ε₂`. -/
def eps2 : M2R := !![0, -1; 1, 0]

private theorem eps2_mul_neg_eps2 (M : M2R) :
    eps2 * M * (-eps2) = !![M 1 1, -M 1 0; -M 0 1, M 0 0] := by
  have h1 : eps2 * M = !![-M 1 0, -M 1 1; M 0 0, M 0 1] := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [eps2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h1]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [eps2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Unreversed matrix transpose `ε₂ Xᵀ (-ε₂)` executes exact spatial parity `(t, -x, -y, -z)`,
whereas reversal-dagger `ε₂ X^‡ (-ε₂)` leaves `+y` invariant (`2 x²` defect). -/
theorem parity_transpose_vs_revDag_split (x : Fin 4 → ℝ) :
    eps2 * (pauliRotor4Vec x)ᵀ * (-eps2) = pauliRotor4Vec ![x 0, -x 1, -x 2, -x 3] ∧
    eps2 * revDag (pauliRotor4Vec x) * (-eps2) = pauliRotor4Vec ![x 0, -x 1, x 2, -x 3] := by
  rw [eps2_mul_neg_eps2, revDag_pauliRotor4Vec, eps2_mul_neg_eps2]
  constructor <;>
    · ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [pauliRotor4Vec, sub_eq_add_neg]

/-- Exact lightcone-circular characterization of the open future tube cone `V₊`. -/
theorem inFutureLightCone_iff_lightcone_tube (y : Fin 4 → ℝ) :
    InFutureLightCone y ↔
      0 < y 0 + y 3 ∧ 0 < (y 0 + y 3) * (y 0 - y 3) - (y 1 ^ 2 + y 2 ^ 2) := by
  constructor
  · rintro ⟨hy0, hyy⟩
    dsimp [minkEta] at hyy
    have h3 : y 3 ^ 2 < y 0 ^ 2 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    have hplus : 0 < y 0 + y 3 := by nlinarith [hy0, h3, sq_nonneg (y 0 + y 3)]
    have hdet : 0 < (y 0 + y 3) * (y 0 - y 3) - (y 1 ^ 2 + y 2 ^ 2) := by linarith
    exact ⟨hplus, hdet⟩
  · rintro ⟨hplus, hdet⟩
    have hminus : 0 < y 0 - y 3 := by
      have hprod : 0 < (y 0 + y 3) * (y 0 - y 3) := by
        nlinarith [hdet, sq_nonneg (y 1), sq_nonneg (y 2)]
      nlinarith [hplus, hprod]
    have hy0 : 0 < y 0 := by linarith
    have hyy : 0 < minkEta y y := by
      dsimp [minkEta]
      linarith
    exact ⟨hy0, hyy⟩

end InfoGeometry.Canonical.ForwardTubeCoherentPacket
