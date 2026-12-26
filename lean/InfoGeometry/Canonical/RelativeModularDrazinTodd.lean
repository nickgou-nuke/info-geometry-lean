/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularBernoulliTodd
import InfoGeometry.Canonical.GradedModularKuboCurvature

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.RelativeModularDrazinTodd
open ModularLogarithmicMean ModularBernoulliTodd FaithfulModularDrazin
open GradedSpectralResolvent DrazinPeirceSpectralResolvent
open KleinEquivariantMaurerCartan KleinPinSpectralEquivariance
open GradedModularKuboCurvature Matrix
open scoped BigOperators

section Algebra
variable {R : Type*} [Ring R]

/-- Abstract ring identity `Td(G) - dexp⁻¹(G) = G`, valid without commutativity
or index-one semisimplicity whenever `G * E = Δ - 1` and `E * B = 1`. -/
theorem abstract_todd_sub_dexpInv (G Δ E B : R)
    (hGE : G * E = Δ - 1) (hEB : E * B = 1) :
    Δ * B - B = G := by
  calc
    Δ * B - B = (Δ - 1) * B := (sub_one_mul Δ B).symm
    _ = G * (E * B) := by rw [← hGE, mul_assoc]
    _ = G := by rw [hEB, mul_one]

/-- Shared-radical Drazin reciprocity: in any ring, two commuting index-one-radical
operators with the same zero-frequency projector yield mutually inverse regularized
ratio operators `(A^D B + Q)` and `(A B^D + Q)`. -/
theorem drazin_shared_radical_inv {A B : R}
    (DA : DrazinWitness A) (DB : DrazinWitness B)
    (hQ : DA.radical = DB.radical)
    (hAQ : A * DA.radical = 0) (hBQ : B * DB.radical = 0)
    (hAB : B * A = A * B) (hinv : DB.inverse * DA.inverse = DA.inverse * DB.inverse) :
    (DA.inverse * B + DA.radical) * (A * DB.inverse + DA.radical) = 1 ∧
      (A * DB.inverse + DA.radical) * (DA.inverse * B + DA.radical) = 1 := by
  have hP : DA.stable = DB.stable := by
    have h1 := DA.stable_add_radical
    have h2 := DB.stable_add_radical
    rw [hQ] at h1
    exact add_right_cancel (h1.trans h2.symm)
  have hQA : DA.radical * A = 0 := by rw [← DA.radical_commutes.eq, hAQ]
  have hBQ' : B * DA.radical = 0 := by rw [hQ, hBQ]
  have hBinvQ : DB.inverse * DA.radical = 0 := by
    rw [hQ, ← DB.inverse_support_right, mul_assoc, DB.stable_radical_zero, mul_zero]
  have hQAinv : DA.radical * DA.inverse = 0 := by
    rw [← DA.inverse_support_left, ← mul_assoc, DA.radical_stable_zero, zero_mul]
  constructor
  · rw [add_mul, mul_add, mul_add]
    have ht1 : (DA.inverse * B) * (A * DB.inverse) = DA.stable := by
      calc
        (DA.inverse * B) * (A * DB.inverse) = DA.inverse * (B * A) * DB.inverse := by
          simp only [mul_assoc]
        _ = (DA.inverse * A) * (B * DB.inverse) := by
          rw [hAB]; simp only [mul_assoc]
        _ = DA.stable * DB.stable := by
          rw [← DA.commute]; rfl
        _ = DA.stable := by
          rw [← hP, DA.stable_idempotent]
    have ht2 : (DA.inverse * B) * DA.radical = 0 := by rw [mul_assoc, hBQ', mul_zero]
    have ht3 : DA.radical * (A * DB.inverse) = 0 := by rw [← mul_assoc, hQA, zero_mul]
    rw [ht1, ht2, ht3, DA.radical_idempotent, add_zero, zero_add, DA.stable_add_radical]
  · rw [add_mul, mul_add, mul_add]
    have hs1 : (A * DB.inverse) * (DA.inverse * B) = DA.stable := by
      calc
        (A * DB.inverse) * (DA.inverse * B) = A * (DB.inverse * DA.inverse) * B := by
          simp only [mul_assoc]
        _ = (A * DA.inverse) * (DB.inverse * B) := by
          rw [hinv]; simp only [mul_assoc]
        _ = DA.stable * DB.stable := by
          rw [← DB.commute]; rfl
        _ = DA.stable := by
          rw [← hP, DA.stable_idempotent]
    have hs2 : (A * DB.inverse) * DA.radical = 0 := by rw [mul_assoc, hBinvQ, mul_zero]
    have hs3 : DA.radical * (DA.inverse * B) = 0 := by rw [← mul_assoc, hQAinv, zero_mul]
    rw [hs1, hs2, hs3, DA.radical_idempotent, add_zero, zero_add, DA.stable_add_radical]

end Algebra

/-- Relative logarithmic modular gap `g_{ij} = log p_i - log q_j` on `Mode ι = ι × ι`. -/
def relGap {ι : Type*} (p q : ι → ℝ) (i : Mode ι) : ℝ :=
  Real.log (p i.1) - Real.log (q i.2)

private theorem exp_sub_one_eq_zero_iff (x : ℝ) : Real.exp x - 1 = 0 ↔ x = 0 := by
  rw [sub_eq_zero, ← Real.exp_zero, Real.exp_eq_exp]

private theorem one_sub_exp_neg_eq_zero_iff (x : ℝ) : 1 - Real.exp (-x) = 0 ↔ x = 0 := by
  rw [sub_eq_zero, eq_comm, ← Real.exp_zero, Real.exp_eq_exp, neg_eq_zero]

section DiagonalDefs
variable {ι : Type*} [DecidableEq ι]

def relGenerator (p q : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (relGap p q)

def relDelta (p q : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => Real.exp (relGap p q i))

def invRelDelta (p q : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => Real.exp (-relGap p q i))

def leftWeight (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => p i.1)

def leftWeightInv (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => (p i.1)⁻¹)

def rightWeightInv (q : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => (q i.2)⁻¹)

def relExprelOperator (p q : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => exprel (relGap p q i))

def dexpInvOperator (p q : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => dexpInv (relGap p q i))

def toddOperator (p q : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => todd (relGap p q i))

def relKuboMatrix (p q : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => logMean (p i.1) (q i.2))

def relZeroProjector (p q : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => if relGap p q i = 0 then 1 else 0)

theorem relGenerator_self (p : ι → ℝ) : relGenerator p p = generator p := rfl
theorem relDelta_self (p : ι → ℝ) : relDelta p p = delta p := rfl
theorem relExprelOperator_self (p : ι → ℝ) : relExprelOperator p p = logMeanOperator p := rfl
theorem relKuboMatrix_self (p : ι → ℝ) : relKuboMatrix p p = kuboMatrix p := rfl
theorem relZeroProjector_self (p : ι → ℝ) : relZeroProjector p p = zeroProjector p := rfl

theorem relDelta_ratio (p q : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    relDelta p q = diagonal (fun i : Mode ι => p i.1 / q i.2) := by
  unfold relDelta
  congr 1
  funext i
  rw [relGap, Real.exp_sub, Real.exp_log (hp i.1), Real.exp_log (hq i.2)]

theorem relDelta_sub_one (p q : ι → ℝ) :
    relDelta p q - 1 = diagonal (fun i => Real.exp (relGap p q i) - 1) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [relDelta]
  · simp only [relDelta, Matrix.sub_apply, Matrix.one_apply_ne h,
      Matrix.diagonal_apply_ne _ h, sub_zero]

theorem one_sub_invRelDelta (p q : ι → ℝ) :
    1 - invRelDelta p q = diagonal (fun i => 1 - Real.exp (-relGap p q i)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [invRelDelta]
  · simp only [invRelDelta, Matrix.sub_apply, Matrix.one_apply_ne h,
      Matrix.diagonal_apply_ne _ h, sub_zero]

theorem toddOperator_sub_dexpInvOperator (p q : ι → ℝ) :
    toddOperator p q - dexpInvOperator p q = relGenerator p q := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [toddOperator, dexpInvOperator, relGenerator, todd_sub_dexpInv]
  · simp only [toddOperator, dexpInvOperator, relGenerator, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ h, sub_zero]

theorem relKubo_posDef (p q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    (relKuboMatrix p q).PosDef := by
  rw [relKuboMatrix, Matrix.posDef_diagonal_iff]
  intro i
  exact logMean_pos (hq i.2)

end DiagonalDefs

section MatrixAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem relDelta_invRelDelta (p q : ι → ℝ) :
    relDelta p q * invRelDelta p q = 1 := by
  unfold relDelta invRelDelta
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Relative modular operator factorization `Δ_{p|q} = L_p R_q⁻¹`. -/
theorem relDelta_eq_left_mul_rightInv (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    relDelta p q = leftWeight p * rightWeightInv q := by
  rw [relDelta_ratio p q hp hq]
  unfold leftWeight rightWeightInv
  rw [Matrix.diagonal_mul_diagonal]
  rfl

def relGeneratorDrazin (p q : ι → ℝ) : DrazinWitness (relGenerator p q) where
  inverse := diagonal (fun i => (relGap p q i)⁻¹)
  index := 1
  commute := by
    unfold relGenerator
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  reflexive := by
    unfold relGenerator
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : relGap p q i = 0
    · simp [h]
    · simp [inv_mul_cancel₀ h]
  power := by
    unfold relGenerator
    rw [show (1 : ℕ) + 1 = 2 by decide, pow_two, pow_one,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : relGap p q i = 0
    · simp [h]
    · rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

def deltaSubOneDrazin (p q : ι → ℝ) : DrazinWitness (relDelta p q - 1) where
  inverse := diagonal (fun i => (Real.exp (relGap p q i) - 1)⁻¹)
  index := 1
  commute := by
    rw [relDelta_sub_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  reflexive := by
    rw [relDelta_sub_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : Real.exp (relGap p q i) - 1 = 0
    · simp [h]
    · simp [inv_mul_cancel₀ h]
  power := by
    rw [relDelta_sub_one, show (1 : ℕ) + 1 = 2 by decide, pow_two, pow_one,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : Real.exp (relGap p q i) - 1 = 0
    · simp [h]
    · rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

def oneSubInvDeltaDrazin (p q : ι → ℝ) : DrazinWitness (1 - invRelDelta p q) where
  inverse := diagonal (fun i => (1 - Real.exp (-relGap p q i))⁻¹)
  index := 1
  commute := by
    rw [one_sub_invRelDelta, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  reflexive := by
    rw [one_sub_invRelDelta, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : 1 - Real.exp (-relGap p q i) = 0
    · simp [h]
    · simp [inv_mul_cancel₀ h]
  power := by
    rw [one_sub_invRelDelta, show (1 : ℕ) + 1 = 2 by decide, pow_two, pow_one,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : 1 - Real.exp (-relGap p q i) = 0
    · simp [h]
    · rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem relGenerator_radical (p q : ι → ℝ) :
    (relGeneratorDrazin p q).radical = relZeroProjector p q := by
  unfold DrazinWitness.radical DrazinWitness.stable relGeneratorDrazin relGenerator relZeroProjector
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    by_cases h : relGap p q i = 0
    · simp [h]
    · rw [mul_inv_cancel₀ h]
      simp [h]
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, sub_zero]

theorem deltaSubOne_radical (p q : ι → ℝ) :
    (deltaSubOneDrazin p q).radical = relZeroProjector p q := by
  unfold DrazinWitness.radical DrazinWitness.stable relZeroProjector
  dsimp only [deltaSubOneDrazin]
  rw [relDelta_sub_one, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    by_cases h : relGap p q i = 0
    · simp [h]
    · have he : Real.exp (relGap p q i) - 1 ≠ 0 :=
        mt (exp_sub_one_eq_zero_iff _).mp h
      rw [mul_inv_cancel₀ he]
      simp [h]
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, sub_zero]

theorem oneSubInvDelta_radical (p q : ι → ℝ) :
    (oneSubInvDeltaDrazin p q).radical = relZeroProjector p q := by
  unfold DrazinWitness.radical DrazinWitness.stable relZeroProjector
  dsimp only [oneSubInvDeltaDrazin]
  rw [one_sub_invRelDelta, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    by_cases h : relGap p q i = 0
    · simp [h]
    · have he : 1 - Real.exp (-relGap p q i) ≠ 0 :=
        mt (one_sub_exp_neg_eq_zero_iff _).mp h
      rw [mul_inv_cancel₀ he]
      simp [h]
  · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij, sub_zero]

/-- All three modular operators `G`, `e^G - I`, and `I - e^{-G}` share the exact same
zero-frequency Drazin radical projector. -/
theorem shared_zero_radical (p q : ι → ℝ) :
    (relGeneratorDrazin p q).radical = relZeroProjector p q ∧
      (deltaSubOneDrazin p q).radical = relZeroProjector p q ∧
      (oneSubInvDeltaDrazin p q).radical = relZeroProjector p q :=
  ⟨relGenerator_radical p q, deltaSubOne_radical p q, oneSubInvDelta_radical p q⟩

/-- Direct Drazin decomposition `exprel(G) = G^D (e^G - I) + Q`. -/
theorem relExprel_drazin (p q : ι → ℝ) :
    relExprelOperator p q =
      (relGeneratorDrazin p q).inverse * (relDelta p q - 1) + relZeroProjector p q := by
  unfold relExprelOperator relGeneratorDrazin relZeroProjector
  rw [relDelta_sub_one, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    by_cases h : relGap p q i = 0
    · simp [h]
    · have hi : (if relGap p q i = 0 then (1 : ℝ) else 0) = 0 := by simp [h]
      rw [hi, add_zero, exprel_ne_zero_formula h, div_eq_mul_inv, mul_comm]
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]

/-- Bernoulli (`dexp⁻¹`) Drazin decomposition `exprel(G)⁻¹ = G (e^G - I)^D + Q`. -/
theorem dexpInvOperator_drazin (p q : ι → ℝ) :
    dexpInvOperator p q =
      relGenerator p q * (deltaSubOneDrazin p q).inverse + relZeroProjector p q := by
  unfold dexpInvOperator relGenerator deltaSubOneDrazin relZeroProjector
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    by_cases h : relGap p q i = 0
    · simp [h]
    · have hi : (if relGap p q i = 0 then (1 : ℝ) else 0) = 0 := by simp [h]
      rw [hi, add_zero, dexpInv_ne_zero_formula h, div_eq_mul_inv]
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]

/-- Todd Drazin decomposition `Td(G) = G (I - e^{-G})^D + Q`. -/
theorem toddOperator_drazin (p q : ι → ℝ) :
    toddOperator p q =
      relGenerator p q * (oneSubInvDeltaDrazin p q).inverse + relZeroProjector p q := by
  unfold toddOperator relGenerator oneSubInvDeltaDrazin relZeroProjector
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    by_cases h : relGap p q i = 0
    · simp [h]
    · have hi : (if relGap p q i = 0 then (1 : ℝ) else 0) = 0 := by simp [h]
      rw [hi, add_zero, todd_ne_zero_formula h, div_eq_mul_inv]
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]

/-- Operator characteristic identity `Td(G) = e^G * exprel(G)⁻¹`. -/
theorem toddOperator_eq_delta_mul_dexpInv (p q : ι → ℝ) :
    toddOperator p q = relDelta p q * dexpInvOperator p q := by
  unfold toddOperator relDelta dexpInvOperator
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact todd_eq_exp_mul_dexpInv (relGap p q i)

theorem toddOperator_drazin_delta (p q : ι → ℝ) :
    toddOperator p q =
      relDelta p q * relGenerator p q * (deltaSubOneDrazin p q).inverse +
        relZeroProjector p q := by
  have hQ : relDelta p q * relZeroProjector p q = relZeroProjector p q := by
    unfold relDelta relZeroProjector
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : relGap p q i = 0 <;> simp [h]
  rw [toddOperator_eq_delta_mul_dexpInv, dexpInvOperator_drazin, Matrix.mul_add,
    hQ, ← mul_assoc]

/-- Bilateral inverse certificate for `exprel(G)`, witnessed directly by `dexpInvOperator`. -/
def relExprelCertificate (p q : ι → ℝ) :
    InverseCertificate (relExprelOperator p q) where
  inverse := dexpInvOperator p q
  left := by
    unfold dexpInvOperator relExprelOperator
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact dexpInv_mul_exprel (relGap p q i)
  right := by
    unfold dexpInvOperator relExprelOperator
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact exprel_mul_dexpInv (relGap p q i)

/-- Bilateral inverse certificate for `Td(G)`, witnessed by `e^{-G} exprel(G) = exprel(-G)`. -/
def toddCertificate (p q : ι → ℝ) :
    InverseCertificate (toddOperator p q) where
  inverse := invRelDelta p q * relExprelOperator p q
  left := by
    unfold toddOperator invRelDelta relExprelOperator
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← exprel_neg, todd, mul_inv_cancel₀ (exprel_pos _).ne']
  right := by
    unfold toddOperator invRelDelta relExprelOperator
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← exprel_neg, todd, inv_mul_cancel₀ (exprel_pos _).ne']

/-- Right-referenced relative Kubo–Mori factorization `K_{p|q} = R_q exprel(G_{p|q})`. -/
theorem relKubo_right_factorization (p q : ι → ℝ) :
    relKuboMatrix p q = rightWeight q * relExprelOperator p q := by
  unfold relKuboMatrix rightWeight relExprelOperator
  rw [Matrix.diagonal_mul_diagonal]
  rfl

/-- Left-referenced relative Kubo–Mori factorization `K_{p|q} = L_p exprel(-G_{p|q})`. -/
theorem relKubo_left_factorization (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    relKuboMatrix p q = leftWeight p * (invRelDelta p q * relExprelOperator p q) := by
  unfold relKuboMatrix leftWeight invRelDelta relExprelOperator
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← exprel_neg, logMean_left_exprel (hp i.1) (hq i.2)]
  have hneg : -(relGap p q i) = Real.log (q i.2) - Real.log (p i.1) := by
    unfold relGap; ring
  rw [hneg]

theorem relKubo_det_pos (p q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    0 < (relKuboMatrix p q).det := by
  rw [relKuboMatrix, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => logMean_pos (hq i.2)

/-- Certified bilateral inverse of the relative Kubo–Mori operator (entropy Hessian). -/
def relKuboCertificate (p q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    InverseCertificate (relKuboMatrix p q) where
  inverse := diagonal (fun i => (logMean (p i.1) (q i.2))⁻¹)
  left := by
    unfold relKuboMatrix
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [inv_mul_cancel₀ (logMean_pos (hq i.2)).ne']
    · simp only [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  right := by
    unfold relKuboMatrix
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp [mul_inv_cancel₀ (logMean_pos (hq i.2)).ne']
    · simp only [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Right-referenced Bernoulli factorization `K_{p|q}⁻¹ = exprel(G_{p|q})⁻¹ R_q⁻¹`. -/
theorem relKubo_inverse_right_bernoulli (p q : ι → ℝ) (hq : ∀ i, 0 < q i) :
    (relKuboCertificate p q hq).inverse = dexpInvOperator p q * rightWeightInv q := by
  change diagonal (fun i : Mode ι => (logMean (p i.1) (q i.2))⁻¹) = _
  unfold dexpInvOperator rightWeightInv
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact logMean_inv_right

/-- Left-referenced Todd factorization `K_{p|q}⁻¹ = Td(G_{p|q}) L_p⁻¹`. -/
theorem relKubo_inverse_left_todd (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    (relKuboCertificate p q hq).inverse = toddOperator p q * leftWeightInv p := by
  change diagonal (fun i : Mode ι => (logMean (p i.1) (q i.2))⁻¹) = _
  unfold toddOperator leftWeightInv
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact logMean_inv_left (hp i.1) (hq i.2)

/-- **Modular Exponential Regularization–Drazin–Bernoulli–Todd Correspondence Theorem.** -/
theorem modular_drazin_bernoulli_todd_correspondence
    (p q : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    relExprelOperator p q =
      (relGeneratorDrazin p q).inverse * (relDelta p q - 1) +
        (relGeneratorDrazin p q).radical ∧
    dexpInvOperator p q =
      relGenerator p q * (deltaSubOneDrazin p q).inverse +
        (relGeneratorDrazin p q).radical ∧
    toddOperator p q =
      relDelta p q * dexpInvOperator p q ∧
    toddOperator p q - dexpInvOperator p q = relGenerator p q ∧
    (relKuboCertificate p q hq).inverse =
      dexpInvOperator p q * rightWeightInv q ∧
    (relKuboCertificate p q hq).inverse =
      toddOperator p q * leftWeightInv p := by
  rw [relGenerator_radical]
  exact ⟨relExprel_drazin p q,
    dexpInvOperator_drazin p q,
    toddOperator_eq_delta_mul_dexpInv p q,
    toddOperator_sub_dexpInvOperator p q,
    relKubo_inverse_right_bernoulli p q hq,
    relKubo_inverse_left_todd p q hp hq⟩

end MatrixAlgebra
end InfoGeometry.Canonical.RelativeModularDrazinTodd
