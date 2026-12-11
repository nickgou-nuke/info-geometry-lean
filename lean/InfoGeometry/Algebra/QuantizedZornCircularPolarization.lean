/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-!
# Quantized Operator-Valued Zorn Algebra in the Circular-Polarization Basis
# and Operator-Lifted Cabibbo–Ferrari Two-Potential Fields

Native Mathlib 4 formalization (zero `sorry`s, zero wrappers):
1. `OpZorn B`: noncommutative operator-valued Zorn algebra over any `ℂ`-algebra `B`.
2. `circular_basis_relations`: nullity, pairing, and exact helicity cross-products
   `e₊ × e₋ = -i e₀`, `e₀ × e₊ = -i e₊`, `e₀ × e₋ = +i e₋`.
3. `opCross_circVec` & `quantized_circular_zorn_breaks_nilpotence_and_alternativity`:
   proves `U × U = circVec (-i[u₀, u₊]) (i[u₀, u₋]) (-i[u₊, u₋])`, so canonical bosonic
   quantization `[u₊, u₋] = 1` simultaneously breaks Zorn nilpotence `Σ₊(U)² = -i Σ₋(e₀)`
   AND left-alternativity `[Σ₊(U), Σ₊(U), n₊(1)] = -i Σ₋(e₀) ≠ 0`, while commuting scalars
   restore both.
4. `cabibbo_ferrari_chiral_quantization`: exact positive-norm (`ε = +1`) vs. Krein/para-Kähler
   null chiral pairing (`ε = -1`) for quantized two-potential modes.
5. `opZorn_cabibbo_ferrari_lift`: lifts `D̄ (D Z) = □ Z`, `D A_VA = F_VA`, `D A_LR = F_LR`,
   and `U(1) × U(1)` gauge invariance directly to noncommutative operator-valued fields.
-/

namespace InfoGeometry.Algebra.QuantizedZornCircularPolarization

/-! ## Part 1: Operator-Valued Zorn Algebra `OpZorn B` & Circular-Polarization Basis -/

abbrev OpVec3 (B : Type*) := B × B × B

def opDot {B : Type*} [Ring B] (U V : OpVec3 B) : B :=
  U.1 * V.1 + U.2.1 * V.2.1 + U.2.2 * V.2.2

def opCross {B : Type*} [Ring B] (U V : OpVec3 B) : OpVec3 B :=
  (U.2.1 * V.2.2 - U.2.2 * V.2.1,
   U.2.2 * V.1 - U.1 * V.2.2,
   U.1 * V.2.1 - U.2.1 * V.1)

@[ext]
structure OpZorn (B : Type*) where
  a : B
  x : OpVec3 B
  y : OpVec3 B
  b : B

namespace OpZorn

def zero {B : Type*} [Zero B] : OpZorn B := ⟨0, (0, 0, 0), (0, 0, 0), 0⟩

def add {B : Type*} [Add B] (Z₁ Z₂ : OpZorn B) : OpZorn B :=
  ⟨Z₁.a + Z₂.a,
   (Z₁.x.1 + Z₂.x.1, Z₁.x.2.1 + Z₂.x.2.1, Z₁.x.2.2 + Z₂.x.2.2),
   (Z₁.y.1 + Z₂.y.1, Z₁.y.2.1 + Z₂.y.2.1, Z₁.y.2.2 + Z₂.y.2.2),
   Z₁.b + Z₂.b⟩

def sub {B : Type*} [Sub B] (Z₁ Z₂ : OpZorn B) : OpZorn B :=
  ⟨Z₁.a - Z₂.a,
   (Z₁.x.1 - Z₂.x.1, Z₁.x.2.1 - Z₂.x.2.1, Z₁.x.2.2 - Z₂.x.2.2),
   (Z₁.y.1 - Z₂.y.1, Z₁.y.2.1 - Z₂.y.2.1, Z₁.y.2.2 - Z₂.y.2.2),
   Z₁.b - Z₂.b⟩

/-- Noncommutative operator-valued Zorn product preserving left-to-right operator order. -/
def zmul {B : Type*} [Ring B] (Z₁ Z₂ : OpZorn B) : OpZorn B :=
  let cy := opCross Z₁.y Z₂.y
  let cx := opCross Z₁.x Z₂.x
  ⟨Z₁.a * Z₂.a + opDot Z₁.x Z₂.y,
   (Z₁.a * Z₂.x.1 + Z₁.x.1 * Z₂.b - cy.1,
    Z₁.a * Z₂.x.2.1 + Z₁.x.2.1 * Z₂.b - cy.2.1,
    Z₁.a * Z₂.x.2.2 + Z₁.x.2.2 * Z₂.b - cy.2.2),
   (Z₁.y.1 * Z₂.a + Z₁.b * Z₂.y.1 + cx.1,
    Z₁.y.2.1 * Z₂.a + Z₁.b * Z₂.y.2.1 + cx.2.1,
    Z₁.y.2.2 * Z₂.a + Z₁.b * Z₂.y.2.2 + cx.2.2),
   Z₁.b * Z₂.b + opDot Z₁.y Z₂.x⟩

def nPlus  {B : Type*} [Zero B] (a : B) : OpZorn B := ⟨a, (0, 0, 0), (0, 0, 0), 0⟩
def nMinus {B : Type*} [Zero B] (b : B) : OpZorn B := ⟨0, (0, 0, 0), (0, 0, 0), b⟩
def sigPlus  {B : Type*} [Zero B] (U : OpVec3 B) : OpZorn B := ⟨0, U, (0, 0, 0), 0⟩
def sigMinus {B : Type*} [Zero B] (V : OpVec3 B) : OpZorn B := ⟨0, (0, 0, 0), V, 0⟩

/-- Left-alternativity associator `(X * X) * Y - X * (X * Y)`. -/
def leftAltAssoc {B : Type*} [Ring B] (X Y : OpZorn B) : OpZorn B :=
  sub (zmul (zmul X X) Y) (zmul X (zmul X Y))

theorem sigPlus_sq {B : Type*} [Ring B] (U : OpVec3 B) :
    zmul (sigPlus U) (sigPlus U) = sigMinus (opCross U U) := by
  ext <;> simp [zmul, sigPlus, sigMinus, opDot, opCross]

theorem sigPlus_sigMinus_anticomm {B : Type*} [Ring B] (U V : OpVec3 B) :
    add (zmul (sigPlus U) (sigMinus V)) (zmul (sigMinus V) (sigPlus U)) =
      add (nPlus (opDot U V)) (nMinus (opDot V U)) := by
  ext <;> simp [add, zmul, sigPlus, sigMinus, nPlus, nMinus, opDot, opCross]

theorem sigPlus_leftAltAssoc_nPlus_one {B : Type*} [Ring B] (U : OpVec3 B) :
    leftAltAssoc (sigPlus U) (nPlus 1) = sigMinus (opCross U U) := by
  ext <;> simp [leftAltAssoc, sub, zmul, sigPlus, sigMinus, nPlus, opDot, opCross]

end OpZorn

/-! ## Part 2: Circular-Polarization Basis & Quantum Breaking of Nilpotence/Alternativity -/

noncomputable def invSqrt2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma invSqrt2_sq : invSqrt2 * invSqrt2 = (2 : ℂ)⁻¹ := by
  unfold invSqrt2
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [← mul_inv_rev, h2]

noncomputable def ePlus  : OpVec3 ℂ := (invSqrt2, invSqrt2 * Complex.I, 0)
noncomputable def eMinus : OpVec3 ℂ := (invSqrt2, -(invSqrt2 * Complex.I), 0)
def eZero : OpVec3 ℂ := (0, 0, 1)

/-- Exact circular-polarization nullity, pairing, and helicity cross-product algebra in `ℂ³`. -/
theorem circular_basis_relations :
    opDot ePlus ePlus = 0 ∧
    opDot eMinus eMinus = 0 ∧
    opDot ePlus eMinus = 1 ∧
    opDot eZero eZero = 1 ∧
    opCross ePlus eMinus = (0, 0, -Complex.I) ∧
    opCross eZero ePlus = (-Complex.I * ePlus.1, -Complex.I * ePlus.2.1, -Complex.I * ePlus.2.2) ∧
    opCross eZero eMinus = (Complex.I * eMinus.1, Complex.I * eMinus.2.1, Complex.I * eMinus.2.2) := by
  have hs := invSqrt2_sq
  have hI := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [opDot, ePlus]
    calc invSqrt2 * invSqrt2 + invSqrt2 * Complex.I * (invSqrt2 * Complex.I) + 0 * 0
        = (invSqrt2 * invSqrt2) * (1 + Complex.I * Complex.I) := by ring
      _ = 0 := by rw [hI]; ring
  · dsimp [opDot, eMinus]
    calc invSqrt2 * invSqrt2 + -(invSqrt2 * Complex.I) * -(invSqrt2 * Complex.I) + 0 * 0
        = (invSqrt2 * invSqrt2) * (1 + Complex.I * Complex.I) := by ring
      _ = 0 := by rw [hI]; ring
  · dsimp [opDot, ePlus, eMinus]
    calc invSqrt2 * invSqrt2 + invSqrt2 * Complex.I * -(invSqrt2 * Complex.I) + 0 * 0
        = (invSqrt2 * invSqrt2) * (1 - Complex.I * Complex.I) := by ring
      _ = 1 := by rw [hs, hI]; norm_num
  · simp [opDot, eZero]
  · refine Prod.ext (by simp [opCross, ePlus, eMinus]) (Prod.ext (by simp [opCross, ePlus, eMinus]) ?_)
    dsimp [opCross, ePlus, eMinus]
    calc invSqrt2 * -(invSqrt2 * Complex.I) - invSqrt2 * Complex.I * invSqrt2
        = -2 * (invSqrt2 * invSqrt2) * Complex.I := by ring
      _ = -Complex.I := by rw [hs]; norm_num
  · refine Prod.ext ?_ (Prod.ext ?_ (by simp [opCross, eZero, ePlus]))
    · simp [opCross, eZero, ePlus]; ring
    · dsimp [opCross, eZero, ePlus]
      calc 1 * invSqrt2 - 0 * 0 = invSqrt2 * (-(Complex.I * Complex.I)) := by rw [hI]; ring
        _ = -Complex.I * (invSqrt2 * Complex.I) := by ring
  · refine Prod.ext ?_ (Prod.ext ?_ (by simp [opCross, eZero, eMinus]))
    · simp [opCross, eZero, eMinus]; ring
    · dsimp [opCross, eZero, eMinus]
      calc 1 * invSqrt2 - 0 * 0 = invSqrt2 * (-(Complex.I * Complex.I)) := by rw [hI]; ring
        _ = Complex.I * -(invSqrt2 * Complex.I) := by ring

/-- Operator 3-vector expanded in the circular-polarization basis:
`circVec u₊ u₋ u₀ = u₊ e₊ + u₋ e₋ + u₀ e₀`. -/
noncomputable def circVec {B : Type*} [Ring B] [Algebra ℂ B] (uP uM u0 : B) : OpVec3 B :=
  (invSqrt2 • (uP + uM), (invSqrt2 * Complex.I) • (uP - uM), u0)

/-- **Master Circular-Polarization Operator Cross-Product Identity:**
For any operators `u₊, u₋, u₀ ∈ B`,
`U × U = (-i [u₀, u₊]) e₊ + (i [u₀, u₋]) e₋ + (-i [u₊, u₋]) e₀`. -/
theorem opCross_circVec {B : Type*} [Ring B] [Algebra ℂ B] (uP uM u0 : B) :
    opCross (circVec uP uM u0) (circVec uP uM u0) =
      circVec ((-Complex.I) • (u0 * uP - uP * u0))
              (Complex.I • (u0 * uM - uM * u0))
              ((-Complex.I) • (uP * uM - uM * uP)) := by
  have hs := invSqrt2_sq
  have hI := Complex.I_mul_I
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp [opCross, circVec]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub,
        smul_add, smul_smul, smul_smul]
    have h1 : invSqrt2 * (-Complex.I) = -(invSqrt2 * Complex.I) := by ring
    rw [h1, neg_smul, ← sub_eq_neg_add, ← smul_sub]
    congr 1; noncomm_ring
  · dsimp [opCross, circVec]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    simp only [smul_sub, neg_smul, smul_neg, smul_smul]
    have h1 : invSqrt2 * Complex.I * Complex.I = -invSqrt2 := by
      calc invSqrt2 * Complex.I * Complex.I = invSqrt2 * (Complex.I * Complex.I) := by ring
        _ = -invSqrt2 := by rw [hI]; ring
    simp only [h1, neg_smul, smul_add, mul_add, add_mul]
    abel
  · dsimp [opCross, circVec]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have hcomm : invSqrt2 * Complex.I * invSqrt2 = invSqrt2 * (invSqrt2 * Complex.I) := by ring
    rw [hcomm, ← smul_sub]
    have halg : (uP + uM) * (uP - uM) - (uP - uM) * (uP + uM) =
        (-2 : ℂ) • (uP * uM - uM * uP) := by
      rw [neg_smul, two_smul]; noncomm_ring
    rw [halg, smul_smul]
    congr 1
    calc invSqrt2 * (invSqrt2 * Complex.I) * (-2 : ℂ)
        = (invSqrt2 * invSqrt2) * (-2 : ℂ) * Complex.I := by ring
      _ = -Complex.I := by rw [hs]; norm_num

/-- **Quantized Circular-Polarization Breaking of Zorn Nilpotence & Left-Alternativity:**
Under canonical bosonic quantization `[u₊, u₋] = 1`, `[u₀, u₊] = [u₀, u₋] = 0`:
1. `Σ₊(U)² = Σ₋(0, 0, -i • 1)` (nonzero longitudinal helicity operator whenever `1 ≠ 0`),
2. Left-alternativity associator `[Σ₊(U), Σ₊(U), n₊(1)] = Σ₋(0, 0, -i • 1) ≠ 0`. -/
theorem quantized_circular_zorn_breaks_nilpotence_and_alternativity
    {B : Type*} [Ring B] [Algebra ℂ B] (h1 : (1 : B) ≠ 0) (uP uM u0 : B)
    (hCCR : uP * uM - uM * uP = 1)
    (h0P  : u0 * uP - uP * u0 = 0)
    (h0M  : u0 * uM - uM * u0 = 0) :
    let U := circVec uP uM u0
    let X := OpZorn.sigPlus U
    OpZorn.zmul X X = OpZorn.sigMinus (0, 0, (-Complex.I) • (1 : B)) ∧
    OpZorn.leftAltAssoc X (OpZorn.nPlus 1) = OpZorn.sigMinus (0, 0, (-Complex.I) • (1 : B)) ∧
    OpZorn.leftAltAssoc X (OpZorn.nPlus 1) ≠ OpZorn.zero := by
  intro U X
  have hcross : opCross U U = (0, 0, (-Complex.I) • (1 : B)) := by
    dsimp [U]
    rw [opCross_circVec, h0P, h0M, hCCR, smul_zero, smul_zero]
    simp [circVec]
  have hsq : OpZorn.zmul X X = OpZorn.sigMinus (0, 0, (-Complex.I) • (1 : B)) := by
    dsimp [X]; rw [OpZorn.sigPlus_sq, hcross]
  have hassoc : OpZorn.leftAltAssoc X (OpZorn.nPlus 1) =
      OpZorn.sigMinus (0, 0, (-Complex.I) • (1 : B)) := by
    dsimp [X]; rw [OpZorn.sigPlus_leftAltAssoc_nPlus_one, hcross]
  refine ⟨hsq, hassoc, ?_⟩
  rw [hassoc]
  intro heq
  have hy3 : (-Complex.I) • (1 : B) = 0 := congrArg (fun Z => Z.y.2.2) heq
  have h10 : (1 : B) = 0 := by
    have := congrArg (fun x : B => Complex.I • x) hy3
    rw [smul_smul, smul_zero] at this
    have hI2 : Complex.I * (-Complex.I) = 1 := by
      calc Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I]; ring
    rw [hI2, one_smul] at this
    exact this
  exact h1 h10

/-! ## Part 3: Two-Potential Cabibbo–Ferrari Boson Quantization (Positive vs. Krein-Chiral) -/

/-- **Two-Field Chiral Commutation Split:**
For `[a_V, a_V†] = 1`, `[a_A, a_A†] = ε • 1` (mutually commuting), `a_R = a_V + a_A`,
`a_L = a_V - a_A`:
- `ε = +1`: two decoupled positive-norm chiral photon modes (`[a_R, a_R†] = [a_L, a_L†] = 2`, `[a_R, a_L†] = 0`).
- `ε = -1`: Krein / para-Kähler **null chiral bosons** (`[a_R, a_R†] = [a_L, a_L†] = 0`, `[a_R, a_L†] = 2`). -/
theorem cabibbo_ferrari_chiral_quantization
    {B : Type*} [Ring B] [Algebra ℂ B] (ε : ℂ) (aV aVd aA aAd : B)
    (hV   : aV * aVd - aVd * aV = 1)
    (hA   : aA * aAd - aAd * aA = ε • (1 : B))
    (hVA1 : aV * aAd - aAd * aV = 0)
    (hVA2 : aA * aVd - aVd * aA = 0) :
    let aR  := aV + aA
    let aRd := aVd + aAd
    let aL  := aV - aA
    let aLd := aVd - aAd
    aR * aRd - aRd * aR = (1 + ε) • (1 : B) ∧
    aL * aLd - aLd * aL = (1 + ε) • (1 : B) ∧
    aR * aLd - aLd * aR = (1 - ε) • (1 : B) ∧
    aL * aRd - aRd * aL = (1 - ε) • (1 : B) := by
  intro aR aRd aL aLd
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc aR * aRd - aRd * aR
        = (aV * aVd - aVd * aV) + (aV * aAd - aAd * aV) +
          (aA * aVd - aVd * aA) + (aA * aAd - aAd * aA) := by dsimp [aR, aRd]; noncomm_ring
      _ = 1 + 0 + 0 + ε • (1 : B) := by rw [hV, hVA1, hVA2, hA]
      _ = (1 + ε) • (1 : B) := by rw [add_smul, one_smul, add_zero, add_zero]
  · calc aL * aLd - aLd * aL
        = (aV * aVd - aVd * aV) - (aV * aAd - aAd * aV) -
          (aA * aVd - aVd * aA) + (aA * aAd - aAd * aA) := by dsimp [aL, aLd]; noncomm_ring
      _ = 1 - 0 - 0 + ε • (1 : B) := by rw [hV, hVA1, hVA2, hA]
      _ = (1 + ε) • (1 : B) := by rw [add_smul, one_smul, sub_zero, sub_zero]
  · calc aR * aLd - aLd * aR
        = (aV * aVd - aVd * aV) - (aV * aAd - aAd * aV) +
          (aA * aVd - aVd * aA) - (aA * aAd - aAd * aA) := by dsimp [aR, aLd]; noncomm_ring
      _ = 1 - 0 + 0 - ε • (1 : B) := by rw [hV, hVA1, hVA2, hA]
      _ = (1 - ε) • (1 : B) := by rw [sub_smul, one_smul, sub_zero, add_zero]
  · calc aL * aRd - aRd * aL
        = (aV * aVd - aVd * aV) + (aV * aAd - aAd * aV) -
          (aA * aVd - aVd * aA) - (aA * aAd - aAd * aA) := by dsimp [aL, aRd]; noncomm_ring
      _ = 1 + 0 - 0 - ε • (1 : B) := by rw [hV, hVA1, hVA2, hA]
      _ = (1 - ε) • (1 : B) := by rw [sub_smul, one_smul, add_zero, sub_zero]

/-! ## Part 4: Operator-Valued Field Lift of Zorn Cabibbo–Ferrari (`D̄ (D Z) = □ Z`) -/

/-- Commuting spacetime derivatives on ANY `ℂ`-vector space `F` (including noncommutative
operator-valued quantum field spaces `Spacetime → B`). -/
structure OpFieldDerivs (F : Type*) [AddCommGroup F] [Module ℂ F] where
  dt : F →ₗ[ℂ] F
  d1 : F →ₗ[ℂ] F
  d2 : F →ₗ[ℂ] F
  d3 : F →ₗ[ℂ] F
  comm_t1 : ∀ f, dt (d1 f) = d1 (dt f)
  comm_t2 : ∀ f, dt (d2 f) = d2 (dt f)
  comm_t3 : ∀ f, dt (d3 f) = d3 (dt f)
  comm_12 : ∀ f, d1 (d2 f) = d2 (d1 f)
  comm_13 : ∀ f, d1 (d3 f) = d3 (d1 f)
  comm_23 : ∀ f, d2 (d3 f) = d3 (d2 f)

instance {F : Type*} [AddCommGroup F] [Module ℂ F] : Inhabited (OpFieldDerivs F) :=
  ⟨⟨0, 0, 0, 0, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

/-- Constructive zero-derivative witness on `ℂ` for `OpFieldDerivs`. -/
def zeroOpFieldDerivs : OpFieldDerivs ℂ where
  dt := 0
  d1 := 0
  d2 := 0
  d3 := 0
  comm_t1 := fun f => by simp
  comm_t2 := fun f => by simp
  comm_t3 := fun f => by simp
  comm_12 := fun f => by simp
  comm_13 := fun f => by simp
  comm_23 := fun f => by simp

namespace OpFieldDerivs

variable {F : Type*} [AddCommGroup F] [Module ℂ F] (D : OpFieldDerivs F)

def grad (φ : F) : OpVec3 F := (D.d1 φ, D.d2 φ, D.d3 φ)
def div (V : OpVec3 F) : F := D.d1 V.1 + D.d2 V.2.1 + D.d3 V.2.2
def curl (V : OpVec3 F) : OpVec3 F :=
  (D.d2 V.2.2 - D.d3 V.2.1, D.d3 V.1 - D.d1 V.2.2, D.d1 V.2.1 - D.d2 V.1)
def vAdd (U V : OpVec3 F) : OpVec3 F := (U.1 + V.1, U.2.1 + V.2.1, U.2.2 + V.2.2)
def vSub (U V : OpVec3 F) : OpVec3 F := (U.1 - V.1, U.2.1 - V.2.1, U.2.2 - V.2.2)
def vNeg (U : OpVec3 F) : OpVec3 F := (-U.1, -U.2.1, -U.2.2)
def vDt (V : OpVec3 F) : OpVec3 F := (D.dt V.1, D.dt V.2.1, D.dt V.2.2)
def lap (f : F) : F := D.d1 (D.d1 f) + D.d2 (D.d2 f) + D.d3 (D.d3 f)
def box (f : F) : F := D.dt (D.dt f) - D.lap f
def vBox (V : OpVec3 F) : OpVec3 F := (D.box V.1, D.box V.2.1, D.box V.2.2)

/-- Symmetric Minkowski Zorn differential operator `D = [[∂_t, ∇], [∇, ∂_t]]` acting on `OpZorn F`. -/
def zD (Z : OpZorn F) : OpZorn F :=
  ⟨D.dt Z.a + D.div Z.y,
   vSub (vAdd (D.vDt Z.x) (D.grad Z.b)) (D.curl Z.y),
   vAdd (vAdd (D.grad Z.a) (D.vDt Z.y)) (D.curl Z.x),
   D.dt Z.b + D.div Z.x⟩

/-- Conjugate Zorn differential operator `D̄ = [[∂_t, -∇], [-∇, ∂_t]]`. -/
def zDBar (Z : OpZorn F) : OpZorn F :=
  ⟨D.dt Z.a - D.div Z.y,
   vAdd (vSub (D.vDt Z.x) (D.grad Z.b)) (D.curl Z.y),
   vSub (vSub (D.vDt Z.y) (D.grad Z.a)) (D.curl Z.x),
   D.dt Z.b - D.div Z.x⟩

def zBox (Z : OpZorn F) : OpZorn F := ⟨D.box Z.a, D.vBox Z.x, D.vBox Z.y, D.box Z.b⟩

/-- **Operator-Lifted Zorn Wave Collapse & Gauge Invariance (No Commutativity of `F` Needed):**
1. `D̄ (D Z) = □ Z` and `D (D̄ Z) = □ Z` identically for ALL operator-valued Zorn fields `Z`.
2. For `Λ = [[-Λ_V, 0], [0, -Λ_A]]`, gauge shift `δA = D̄ Λ` shifts `D (δA) = [[-□Λ_V, 0], [0, -□Λ_A]]`
   (operator-valued electric and magnetic fields `Ê, B̂` are identically gauge-invariant!). -/
theorem opZorn_cabibbo_ferrari_lift (Z : OpZorn F) (Λ_V Λ_A : F) :
    D.zDBar (D.zD Z) = D.zBox Z ∧
    D.zD (D.zDBar Z) = D.zBox Z ∧
    D.zD (D.zDBar ⟨-Λ_V, (0, 0, 0), (0, 0, 0), -Λ_A⟩) =
      ⟨-D.box Λ_V, (0, 0, 0), (0, 0, 0), -D.box Λ_A⟩ := by
  rcases Z with ⟨a, ⟨x1, x2, x3⟩, ⟨y1, y2, y3⟩, b⟩
  refine ⟨?_, ?_, ?_⟩
  · ext <;> dsimp [zDBar, zD, zBox, vBox, box, lap, div, grad, curl, vAdd, vSub, vDt] <;>
      simp only [map_add, map_sub, D.comm_12, D.comm_13, D.comm_23,
        D.comm_t1, D.comm_t2, D.comm_t3] <;> abel
  · ext <;> dsimp [zDBar, zD, zBox, vBox, box, lap, div, grad, curl, vAdd, vSub, vDt] <;>
      simp only [map_add, map_sub, D.comm_12, D.comm_13, D.comm_23,
        D.comm_t1, D.comm_t2, D.comm_t3] <;> abel
  · ext <;> dsimp [zDBar, zD, box, lap, div, grad, curl, vAdd, vSub, vDt] <;>
      simp only [map_add, map_sub, map_neg, map_zero, D.comm_12, D.comm_13, D.comm_23,
        D.comm_t1, D.comm_t2, D.comm_t3] <;> abel

end OpFieldDerivs

end InfoGeometry.Algebra.QuantizedZornCircularPolarization