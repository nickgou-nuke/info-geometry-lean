/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.GradedPeirceModularIndex
import InfoGeometry.Canonical.KleinPinProjectiveLift
import InfoGeometry.Canonical.KleinGlobalBerezinianDescent

noncomputable section
namespace InfoGeometry.Canonical.KleinPinSpectralEquivariance
open Matrix GradedSpectralResolvent
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinPinProjectiveLift
open InfoGeometry.Canonical.KleinEquivariantMaurerCartan
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem transport_pencil (U : (Matrix ι ι ℝ)ˣ) (H : Matrix ι ι ℝ) (z : ℝ) :
    pencil (transport U H) z = transport U (pencil H z) := by
  unfold pencil transport
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Units.inv_mul]

theorem transport_product (U : (Matrix ι ι ℝ)ˣ) (A B : Matrix ι ι ℝ) :
    transport U A * transport U B = transport U (A*B) := by
  simp [transport, mul_assoc]

theorem transport_identity (U : (Matrix ι ι ℝ)ˣ) :
    transport U (1 : Matrix ι ι ℝ) = 1 := by simp [transport]

def transportCertificate (U : (Matrix ι ι ℝ)ˣ) (H : Matrix ι ι ℝ) (z : ℝ)
    (C : InverseCertificate (pencil H z)) :
    InverseCertificate (pencil (transport U H) z) where
  inverse := transport U C.inverse
  left := by rw [transport_pencil, transport_product, C.left, transport_identity]
  right := by rw [transport_pencil, transport_product, C.right, transport_identity]

theorem spectralDet_transport (U : (Matrix ι ι ℝ)ˣ) (H : Matrix ι ι ℝ) (z : ℝ) :
    spectralDet (transport U H) z = spectralDet H z := by
  rw [spectralDet, transport_pencil]
  exact Matrix.det_units_conj' U (pencil H z)

theorem supertrace_transport (U : (Matrix ι ι ℝ)ˣ) (V : (Matrix κ κ ℝ)ˣ)
    (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ) :
    supertrace (transport U E) (transport V O) = supertrace E O := by
  unfold supertrace transport
  rw [Matrix.trace_units_conj', Matrix.trace_units_conj']

theorem spectralBer_transport (U : (Matrix ι ι ℝ)ˣ) (V : (Matrix κ κ ℝ)ˣ)
    (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ) (z : ℝ) :
    spectralBerezinian (transport U E) (transport V O) z = spectralBerezinian E O z := by
  unfold spectralBerezinian
  rw [spectralDet_transport, spectralDet_transport]

/-- On the regular set the actual graded resolvent supertrace transforms
invariantly, independently of central-projective lift phases. -/
theorem certified_supertrace_transport (U : (Matrix ι ι ℝ)ˣ) (V : (Matrix κ κ ℝ)ˣ)
    (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ) (z : ℝ)
    (CE : InverseCertificate (pencil E z)) (CO : InverseCertificate (pencil O z)) :
    supertrace (transportCertificate U E z CE).inverse (transportCertificate V O z CO).inverse =
      supertrace CE.inverse CO.inverse :=
  supertrace_transport U V CE.inverse CO.inverse

theorem grade_logDeriv_reversal (E : Matrix ι ι ℝ) (O : Matrix κ κ ℝ) (z : ℝ)
    (CE : InverseCertificate (pencil E z)) (CO : InverseCertificate (pencil O z)) :
    deriv (spectralBerezinian O E) z / spectralBerezinian O E z =
      -(deriv (spectralBerezinian E O) z / spectralBerezinian E O z) := by
  rw [spectral_log_derivative _ _ z CO CE, spectral_log_derivative _ _ z CE CO, supertrace_swap]

/-- The projective Maurer--Cartan trace obeys the additive connection law. -/
theorem trace_projective_MC (D : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)
    (hD : Leibniz D) (P : ProjectiveLift (Matrix ι ι ℝ)ˣ)
    (hc : ∀ t, D ↑(P.z t) = 0) (g h : KleinGroup) :
    (theta D (P.U (g*h))).trace = (theta D (P.U g)).trace + (theta D (P.U h)).trace := by
  rw [projective_theta D hD P.U P.z P.c hc P.mul_rule, Matrix.trace_add]
  unfold transport
  rw [Matrix.trace_units_conj']

/-- Dimension weighting of the binary multiplier is essential: a scalar
central sign acts on the determinant by its dimension-th power. -/
def dimensionMultiplier (n : ℕ) (u : Multiplier) : Multiplier where
  c g h := (n:F₂) * u.c g h
  left_one g := by rw [u.left_one, mul_zero]
  right_one g := by rw [u.right_one, mul_zero]
  law g h j := by rw [← mul_add, ← mul_add, u.law]

theorem dimension_defect (n : ℕ) (u : Multiplier) :
    defect (dimensionMultiplier n u) = (n:F₂) * defect u := by
  unfold defect dimensionMultiplier
  ring

theorem sign_dimension (n : ℕ) (t : F₂) :
    sign ((n:F₂)*t) = (sign t)^n := by
  induction n with
  | zero => simp [sign]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sign_add, ih, pow_succ]

variable {X : Type*} [MulAction KleinGroup X]

/-- Native determinant factors constructed from actual matrix projective lifts.
The sign representation is an explicit hypothesis, not a new Pin lift existence claim. -/
def determinantFactor (P : ProjectiveLift (Matrix ι ι ℝ)ˣ)
    (hz : ∀ t, (↑(P.z t) : Matrix ι ι ℝ) = sign t • 1) :
    ProjectiveFactor X (dimensionMultiplier (Fintype.card ι) P.multiplier) where
  factor g _ := (↑(P.U g) : Matrix ι ι ℝ).det
  nonzero g _ := (Matrix.isUnits_det_units (P.U g)).ne_zero
  identity _ := by rw [P.U_one, Units.val_one, Matrix.det_one]
  product g h _ := by
    change (↑(P.U g) : Matrix ι ι ℝ).det * (↑(P.U h) : Matrix ι ι ℝ).det =
      sign ((Fintype.card ι : F₂)*P.c g h) * (↑(P.U (g*h)) : Matrix ι ι ℝ).det
    rw [← Matrix.det_mul, ← Units.val_mul, P.mul_rule, Units.val_mul, hz,
      Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, sign_dimension]

/-- Exact arithmetic anomaly criterion for determinant/Berezinian factors
of genuine projective matrix data, not merely supplied line factors. -/
theorem matrix_ber_rephase_iff [Nonempty X]
    (E : ProjectiveLift (Matrix ι ι ℝ)ˣ) (O : ProjectiveLift (Matrix κ κ ℝ)ˣ)
    (hE : ∀ t, (↑(E.z t) : Matrix ι ι ℝ) = sign t • 1)
    (hO : ∀ t, (↑(O.z t) : Matrix κ κ ℝ) = sign t • 1) :
    (∃ f : KleinGroup → F₂, ∀ g h (x : X),
      corrected (berFactor (determinantFactor E hE) (determinantFactor O hO)) f g (h • x) *
        corrected (berFactor (determinantFactor E hE) (determinantFactor O hO)) f h x =
      corrected (berFactor (determinantFactor E hE) (determinantFactor O hO)) f (g*h) x) ↔
      (Fintype.card ι : F₂)*defect E.multiplier = (Fintype.card κ : F₂)*defect O.multiplier := by
  rw [ber_rephase_iff, dimension_defect, dimension_defect]

/-- The actual native H² class of the graded determinant multiplier. -/
theorem matrix_ber_pin_class
    (E : ProjectiveLift (Matrix ι ι ℝ)ˣ) (O : ProjectiveLift (Matrix κ κ ℝ)ˣ) :
    groupCohomology.H2π Coeff (nativeCocycle
      (subtract (dimensionMultiplier (Fintype.card ι) E.multiplier)
        (dimensionMultiplier (Fintype.card κ) O.multiplier))) =
      kleinClass ((Fintype.card ι:F₂)*defect E.multiplier -
        (Fintype.card κ:F₂)*defect O.multiplier) := by
  rw [comparison_class, defect_subtract, dimension_defect, dimension_defect]

/-- A supplied equivariant family induces a globally defined spectral function
on the actual Klein orbit quotient; no freeness assumption is required for scalars. -/
def descendedSpectralBer
    (E : X → Matrix ι ι ℝ) (O : X → Matrix κ κ ℝ)
    (U : KleinGroup → (Matrix ι ι ℝ)ˣ) (V : KleinGroup → (Matrix κ κ ℝ)ˣ)
    (hE : ∀ g x, E (g • x) = transport (U g) (E x))
    (hO : ∀ g x, O (g • x) = transport (V g) (O x)) :
    StrictFactor.BaseQuot (X := X) → ℝ → ℝ :=
  Quotient.lift (fun x z => spectralBerezinian (E x) (O x) z) (by
    intro x y h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
    funext z
    rw [← hg, hE, hO, spectralBer_transport])

private lemma scalar_f2_index (m n d : F₂) :
    (1 + m) * d - (1 + n) * d = (m - n) * d := by ring

/-- Equal Pin defects on the two modular active-mode sectors yield exactly
the mod-two Fredholm index times their common defect. -/
theorem modular_ber_pin_index (m n : ℕ) (H : ℝ)
    (E : ProjectiveLift (Matrix (GradedPeirceModularIndex.Mode m)
      (GradedPeirceModularIndex.Mode m) ℝ)ˣ)
    (O : ProjectiveLift (Matrix (GradedPeirceModularIndex.Mode n)
      (GradedPeirceModularIndex.Mode n) ℝ)ˣ)
    (hc : defect E.multiplier = defect O.multiplier) :
    groupCohomology.H2π Coeff (nativeCocycle
      (subtract (dimensionMultiplier (Fintype.card (GradedPeirceModularIndex.Mode m)) E.multiplier)
        (dimensionMultiplier (Fintype.card (GradedPeirceModularIndex.Mode n)) O.multiplier))) =
      kleinClass (((InfoGeometry.Canonical.ArithmeticModularFredholmFamily.modularCLM m n H).index : F₂) *
        defect E.multiplier) := by
  rw [matrix_ber_pin_class, ← hc,
    InfoGeometry.Canonical.ArithmeticModularFredholmFamily.modular_clm_index]
  congr 1
  simp only [GradedPeirceModularIndex.Mode, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_natCast]
  exact scalar_f2_index _ _ _

end InfoGeometry.Canonical.KleinPinSpectralEquivariance
