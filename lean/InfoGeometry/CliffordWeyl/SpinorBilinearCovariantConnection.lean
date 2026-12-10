/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CliffordWeyl.DiracSolderOperatorAction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-!
# Spinor soldering and the induced matrix connection

This focused owner contains the algebraic connection law for the existing
spinor-bilinear soldering operator.  It has no Fréchet-form dependency: a
metric-compatible connection on the two spinor slots induces its commutator
connection on their soldering matrix.
-/

namespace InfoGeometry.CliffordWeyl.SpinorBilinearSoldering

open Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]

/-- Column-spinor covariant derivative for a matrix-valued connection. -/
def spinorCovariantDerivative (Ω : Matrix n n R) (dψ ψ : n → R) : n → R :=
  dψ + Ω *ᵥ ψ

/-- Metric compatibility moves the connection through the Dirac row with the
sign required by the induced endomorphism commutator. -/
theorem diracRow_connection_eq_neg_rightMul
    (η Ω : Matrix n n R) (hΩ : Ω.conjTranspose * η = -(η * Ω)) (ψ : n → R) :
    diracRow η (Ω *ᵥ ψ) = -(diracRow η ψ ᵥ* Ω) := by
  simp only [diracRow, star_mulVec, vecMul_vecMul]
  rw [hΩ]
  simp [vecMul_neg]

/-- Right action of a metric-compatible connection on the second soldering
slot is right multiplication by the negative connection operator. -/
theorem solder_right_connection_action
    (η Ω : Matrix n n R) (hΩ : Ω.conjTranspose * η = -(η * Ω))
    (l r : n → R) :
    solder η l (Ω *ᵥ r) = -(solder η l r * Ω) := by
  unfold solder
  rw [diracRow_connection_eq_neg_rightMul η Ω hΩ r]
  simp only [vecMulVec_neg]
  rw [← vecMulVec_mul]

/-- Without metric compatibility, the connection in the second spinor slot
acts by changing the metric argument from `η` to `Ωᴴ η`. -/
theorem solder_right_general_action (η Ω : Matrix n n R) (l r : n → R) :
    solder η l (Ω *ᵥ r) = solder (Ω.conjTranspose * η) l r := by
  unfold solder diracRow
  rw [star_mulVec, vecMul_vecMul]

/-- Right multiplication of a soldering matrix changes the metric argument
from `η` to `η Ω`. -/
theorem solder_mul_right_eq_metric (η Ω : Matrix n n R) (l r : n → R) :
    solder η l r * Ω = solder (η * Ω) l r := by
  unfold solder diracRow
  rw [vecMulVec_mul, vecMul_vecMul]

theorem solder_add_metric (η₁ η₂ : Matrix n n R) (l r : n → R) :
    solder (η₁ + η₂) l r = solder η₁ l r + solder η₂ l r := by
  unfold solder diracRow
  rw [vecMul_add, vecMulVec_add]

theorem solder_sub_metric (η₁ η₂ : Matrix n n R) (l r : n → R) :
    solder (η₁ - η₂) l r = solder η₁ l r - solder η₂ l r := by
  calc
    solder (η₁ - η₂) l r = solder (η₁ + -η₂) l r := by rw [sub_eq_add_neg]
    _ = solder η₁ l r + solder (-η₂) l r := solder_add_metric η₁ (-η₂) l r
    _ = solder η₁ l r - solder η₂ l r := by
      congr 1
      unfold solder diracRow
      simp only [vecMul_neg, vecMulVec_neg, sub_eq_add_neg]

/-- Expand both differentiated spinor legs once. This shared identity keeps
the constant-metric and metric-variation product laws on the same derivation. -/
lemma solder_covariant_split (η Ω : Matrix n n R) (dl l dr r : n → R) :
    solder η (spinorCovariantDerivative Ω dl l) r +
        solder η l (spinorCovariantDerivative Ω dr r) =
      solder η dl r + solder η (Ω *ᵥ l) r +
        solder η l dr + solder η l (Ω *ᵥ r) := by
  unfold spinorCovariantDerivative
  change vecMulVec (dl + Ω *ᵥ l) (diracRow η r) +
      vecMulVec l (diracRow η (dr + Ω *ᵥ r)) =
    vecMulVec dl (diracRow η r) + vecMulVec (Ω *ᵥ l) (diracRow η r) +
      vecMulVec l (diracRow η dr) + vecMulVec l (diracRow η (Ω *ᵥ r))
  rw [add_vecMulVec]
  simp only [diracRow, star_add, add_vecMul]
  rw [vecMulVec_add]
  simp [add_assoc]

/-- A column-sector projection transports to the corresponding Dirac-row
projection when the two projections are adjoint relative to `η`. -/
theorem diracRow_proj_of_metric_intertwine
    (q q' η : Matrix n n R) (r : n → R)
    (hint : q'.conjTranspose * η = η * q) (hr : q' *ᵥ r = r) :
    diracRow η r ᵥ* q = diracRow η r := by
  unfold diracRow
  calc
    (star r ᵥ* η) ᵥ* q = star r ᵥ* (η * q) := vecMul_vecMul _ _ _
    _ = star r ᵥ* (q'.conjTranspose * η) := by rw [← hint]
    _ = (star r ᵥ* q'.conjTranspose) ᵥ* η := (vecMul_vecMul _ _ _).symm
    _ = star (q' *ᵥ r) ᵥ* η := by rw [← star_mulVec]
    _ = star r ᵥ* η := by rw [hr]

/-- A soldering operator whose spinors lie in specified left and right
projection sectors belongs to the corresponding operator corner. -/
theorem solder_supported_in_corner
    (p q η : Matrix n n R) (l r : n → R)
    (hl : p *ᵥ l = l)
    (hr : diracRow η r ᵥ* q = diracRow η r) :
    p * solder η l r * q = solder η l r := by
  calc
    p * solder η l r * q = solder η (p *ᵥ l) r * q := by
      rw [← solder_left_operator_action η p l r]
    _ = solder η l r * q := by rw [hl]
    _ = vecMulVec l (diracRow η r ᵥ* q) := by
      unfold solder
      exact vecMulVec_mul l (diracRow η r) q
    _ = solder η l r := by rw [hr]; rfl

/-- The commutator covariant derivative preserves an operator corner when its
connection commutes with the two corner projections. -/
theorem commutatorConnection_preserves_corner
    (p q Ω S : Matrix n n R)
    (hS : p * S * q = S)
    (hp : Commute p Ω) (hq : Commute q Ω) :
    p * (Ω * S - S * Ω) * q = Ω * S - S * Ω := by
  calc
    p * (Ω * S - S * Ω) * q = p * Ω * S * q - p * S * Ω * q := by
      noncomm_ring
    _ = Ω * (p * S * q) - (p * S * q) * Ω := by
      have hleft : p * Ω * S * q = Ω * (p * S * q) := by
        rw [hp.eq]
        noncomm_ring
      have hright : p * S * Ω * q = (p * S * q) * Ω := by
        calc
          p * S * Ω * q = p * S * (Ω * q) := by noncomm_ring
          _ = p * S * (q * Ω) := by rw [← hq.eq]
          _ = (p * S * q) * Ω := by noncomm_ring
      rw [hleft, hright]
    _ = Ω * S - S * Ω := by rw [hS]

/-- Exact corner leakage of the commutator action. For idempotents, leakage
depends only on the two off-corner blocks `(1-p) Ω p` and `q Ω (1-q)`. -/
theorem commutatorConnection_corner_leakage
    (p q Ω S : Matrix n n R)
    (hp2 : p * p = p) (hq2 : q * q = q) (hS : p * S * q = S) :
    p * (Ω * S - S * Ω) * q - (Ω * S - S * Ω) =
      -((1 - p) * Ω * p) * S + S * (q * Ω * (1 - q)) := by
  have hpS : p * S = S := by
    calc
      p * S = p * (p * S * q) := by rw [hS]
      _ = (p * p) * S * q := by noncomm_ring
      _ = S := by rw [hp2, hS]
  have hSq : S * q = S := by
    calc
      S * q = (p * S * q) * q := by rw [hS]
      _ = p * S * (q * q) := by noncomm_ring
      _ = S := by rw [hq2, hS]
  have hcorner : p * (Ω * S - S * Ω) * q = p * Ω * S - S * Ω * q := by
    rw [mul_sub, sub_mul]
    calc
      p * (Ω * S) * q - p * (S * Ω) * q = p * Ω * (S * q) - (p * S) * Ω * q := by noncomm_ring
      _ = p * Ω * S - S * Ω * q := by rw [hSq, hpS]
  calc
    p * (Ω * S - S * Ω) * q - (Ω * S - S * Ω) =
        p * Ω * S - S * Ω * q - (Ω * S - S * Ω) := by rw [hcorner]
    _ = -((1 - p) * Ω * p) * S + S * (q * Ω * (1 - q)) := by
      have hfirst : p * Ω * S - Ω * S = -((1 - p) * Ω * p) * S := by
        calc
          p * Ω * S - Ω * S = p * Ω * (p * S) - Ω * (p * S) := by rw [hpS]
          _ = -((1 - p) * Ω * p) * S := by noncomm_ring
      have hsecond : S * (q * Ω * (1 - q)) = -S * Ω * q + S * Ω := by
        calc
          S * (q * Ω * (1 - q)) = (S * q) * Ω * (1 - q) := by noncomm_ring
          _ = S * Ω * (1 - q) := by rw [hSq]
          _ = -S * Ω * q + S * Ω := by noncomm_ring
      have hsplit : p * Ω * S - S * Ω * q - (Ω * S - S * Ω) =
          (p * Ω * S - Ω * S) + (-S * Ω * q + S * Ω) := by noncomm_ring
      rw [hsplit, hfirst, ← hsecond]

/-- Block invariance is sufficient for the commutator to preserve an
idempotent corner; it requires only the two leakage blocks to vanish. -/
theorem commutatorConnection_preserves_corner_of_block_invariant
    (p q Ω S : Matrix n n R)
    (hp2 : p * p = p) (hq2 : q * q = q) (hS : p * S * q = S)
    (hL : (1 - p) * Ω * p = 0) (hR : q * Ω * (1 - q) = 0) :
    p * (Ω * S - S * Ω) * q = Ω * S - S * Ω := by
  have hleak := commutatorConnection_corner_leakage p q Ω S hp2 hq2 hS
  rw [hL, hR] at hleak
  simp only [neg_zero, zero_mul, mul_zero, add_zero] at hleak
  exact sub_eq_zero.mp hleak

/-- Full commutation with the left projector is not necessary: the concrete
`M₂(ℤ)` upper matrix unit preserves the `(E₀₀,E₁₁)` corner despite not
commuting with `E₀₀`. -/
theorem commute_not_necessary_for_corner_preservation :
    let p : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
    let q : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 0, 1]
    let Ω : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
    ¬ Commute p Ω ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℤ, p * S * q = S →
        p * (Ω * S - S * Ω) * q = Ω * S - S * Ω := by
  intro p q Ω
  have hp2 : p * p = p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, Matrix.mul_apply, Fin.sum_univ_two]
  have hq2 : q * q = q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q, Matrix.mul_apply, Fin.sum_univ_two]
  have hL : (1 - p) * Ω * p = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p, Ω, Matrix.mul_apply, Fin.sum_univ_two]
  have hR : q * Ω * (1 - q) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q, Ω, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, fun S hS =>
    commutatorConnection_preserves_corner_of_block_invariant p q Ω S hp2 hq2 hS hL hR⟩
  intro hc
  have h01 := congrFun (congrFun hc.eq 0) 1
  simp [p, Ω, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-! ### Invariant and reducing cuts -/

/-- A subspace cut is invariant exactly when its outward Peirce block vanishes.
This ring identity itself does not require the cut to be idempotent. -/
theorem invariant_cut_iff_outward_block_zero (p T : Matrix n n R) :
    (1 - p) * T * p = 0 ↔ T * p = p * T * p := by
  rw [show (1 - p) * T * p = T * p - p * T * p by noncomm_ring]
  exact sub_eq_zero

/-- Both off-diagonal blocks vanish exactly when an idempotent cut commutes
with the operator. Idempotence is needed for the converse. -/
theorem reducing_cut_iff_two_way_leakage_zero
    (p T : Matrix n n R) (hp : p * p = p) :
    ((1 - p) * T * p = 0 ∧ p * T * (1 - p) = 0) ↔ p * T = T * p := by
  constructor
  · rintro ⟨hleft, hright⟩
    have hTP : T * p = p * T * p :=
      (invariant_cut_iff_outward_block_zero p T).mp hleft
    have hPT : p * T = p * T * p := by
      rw [mul_sub, mul_one] at hright
      exact sub_eq_zero.mp hright
    exact hPT.trans hTP.symm
  · intro hcomm
    have hleft : (1 - p) * T * p = 0 := by
      calc
        (1 - p) * T * p = (1 - p) * (p * T) := by
          rw [mul_assoc, ← hcomm]
        _ = ((1 - p) * p) * T := by noncomm_ring
        _ = 0 := by
          have hpp : (1 - p) * p = 0 := by
            rw [sub_mul, one_mul, hp, sub_self]
          rw [hpp, zero_mul]
    have hright : p * T * (1 - p) = 0 := by
      calc
        p * T * (1 - p) = T * p * (1 - p) := by rw [hcomm]
        _ = T * (p * (1 - p)) := by noncomm_ring
        _ = 0 := by
          have hpq : p * (1 - p) = 0 := by
            rw [mul_sub, mul_one, hp, sub_self]
          rw [hpq, mul_zero]
    exact ⟨hleft, hright⟩

/-- On an invariant idempotent cut, compression commutes with every positive
power: `p T^(k+1) p = (p T p)^(k+1)`. -/
theorem invariant_cut_compression_pow
    (p T : Matrix n n R) (hp : p * p = p)
    (hleft : (1 - p) * T * p = 0) (k : ℕ) :
    p * T ^ (k + 1) * p = (p * T * p) ^ (k + 1) := by
  have hTP : T * p = p * T * p :=
    (invariant_cut_iff_outward_block_zero p T).mp hleft
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        p * T ^ (k + 2) * p = p * T ^ (k + 1) * (T * p) := by
          rw [pow_succ]
          noncomm_ring
        _ = p * T ^ (k + 1) * (p * T * p) := by rw [hTP]
        _ = (p * T ^ (k + 1) * p) * (p * T * p) := by
          calc
            p * T ^ (k + 1) * (p * T * p) =
                p * T ^ (k + 1) * ((p * p) * T * p) := by rw [hp]
            _ = (p * T ^ (k + 1) * p) * (p * T * p) := by noncomm_ring
        _ = (p * T * p) ^ (k + 1) * (p * T * p) := by rw [ih]
        _ = (p * T * p) ^ (k + 2) := (pow_succ _ _).symm

/-- For self-adjoint matrices, an invariant orthogonal cut is reducing. -/
theorem selfAdjoint_invariant_cut_iff_reducing
    (p T : Matrix n n R) (hp : p * p = p)
    (hpStar : star p = p) (hTStar : star T = T) :
    (1 - p) * T * p = 0 ↔ p * T = T * p := by
  constructor
  · intro hleft
    have hright : p * T * (1 - p) = 0 := by
      have hstar := congrArg star hleft
      simpa [star_mul, hpStar, hTStar, mul_assoc] using hstar
    exact (reducing_cut_iff_two_way_leakage_zero p T hp).mp ⟨hleft, hright⟩
  · intro hcomm
    exact (reducing_cut_iff_two_way_leakage_zero p T hp).mpr hcomm |>.1

/-- If an operator annihilates a projector's range, that range is invariant:
the outward Peirce block vanishes. -/
theorem kernel_projector_outward_block_zero
    (T p₀ : Matrix n n R) (hTp₀ : T * p₀ = 0) :
    (1 - p₀) * T * p₀ = 0 := by
  rw [mul_assoc, hTp₀, mul_zero]

/-! ### Projector centralizers and horizon leakage

Unlike preservation of one fixed off-diagonal corner, preservation of the
whole centralizer of an idempotent detects both directions of leakage. -/

/-- A commutator derivation preserves the centralizer of an idempotent
projector exactly when its connection has no off-diagonal blocks across that
projector. -/
theorem commutatorConnection_preserves_projector_centralizer_iff
    (p Ω : Matrix n n R) (hp : p * p = p) :
    (∀ S : Matrix n n R, Commute p S →
      Commute p (Ω * S - S * Ω)) ↔ Commute p Ω := by
  constructor
  · intro h
    let K : Matrix n n R := Ω * p - p * Ω
    have hcomm := h p (Commute.refl p)
    have hqp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
    have hpq : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
    have hKleft : (1 - p) * (Ω * p - p * Ω) * p = 0 := by
      calc
        (1 - p) * K * p = (1 - p) * (K * p) := by noncomm_ring
        _ = (1 - p) * (p * K) := by rw [hcomm.eq]
        _ = ((1 - p) * p) * K := by noncomm_ring
        _ = 0 := by rw [hqp]; simp
    have hKright : p * (Ω * p - p * Ω) * (1 - p) = 0 := by
      calc
        p * K * (1 - p) = (K * p) * (1 - p) := by rw [hcomm.eq]
        _ = K * (p * (1 - p)) := by noncomm_ring
        _ = 0 := by rw [hpq]; simp
    have hleft : (1 - p) * Ω * p = 0 := by
      have hkle : (1 - p) * K * p = (1 - p) * Ω * p := by
        calc
          (1 - p) * K * p = (1 - p) * Ω * p * p - (1 - p) * p * Ω * p := by
            dsimp [K]
            noncomm_ring
          _ = (1 - p) * Ω * p := by
            have hA : (1 - p) * Ω * p * p = (1 - p) * Ω * p := by
              calc
                (1 - p) * Ω * p * p = (1 - p) * Ω * (p * p) := by noncomm_ring
                _ = _ := by rw [hp]
            have hB : (1 - p) * p * Ω * p = 0 := by
              calc
                (1 - p) * p * Ω * p = ((1 - p) * p) * Ω * p := by noncomm_ring
                _ = 0 := by rw [hqp]; simp
            rw [hA, hB, sub_zero]
      exact hkle.symm.trans hKleft
    have hright : p * Ω * (1 - p) = 0 := by
      have hkr : p * K * (1 - p) = -(p * Ω * (1 - p)) := by
        calc
          p * K * (1 - p) = p * Ω * p * (1 - p) - p * p * Ω * (1 - p) := by
            dsimp [K]
            noncomm_ring
          _ = -(p * Ω * (1 - p)) := by
            have hA : p * Ω * p * (1 - p) = 0 := by
              calc
                p * Ω * p * (1 - p) = p * Ω * (p * (1 - p)) := by noncomm_ring
                _ = 0 := by rw [hpq]; simp
            rw [hA, hp]
            noncomm_ring
      have : -(p * Ω * (1 - p)) = 0 := by rw [← hkr, hKright]
      exact neg_eq_zero.mp this
    have hc : p * Ω = Ω * p := by
      have hsum : p + (1 - p) = (1 : Matrix n n R) := by noncomm_ring
      have hdecompLeft : p * Ω = p * Ω * p + p * Ω * (1 - p) := by
        calc
          p * Ω = p * Ω * (1 : Matrix n n R) := by rw [mul_one]
          _ = p * Ω * (p + (1 - p)) := by rw [hsum]
          _ = p * Ω * p + p * Ω * (1 - p) := by rw [mul_add]
      have hdecompRight : Ω * p = p * Ω * p + (1 - p) * Ω * p := by
        calc
          Ω * p = (1 : Matrix n n R) * Ω * p := by rw [one_mul]
          _ = (p + (1 - p)) * Ω * p := by rw [hsum]
          _ = p * Ω * p + (1 - p) * Ω * p := by noncomm_ring
      calc
        p * Ω = p * Ω * p + p * Ω * (1 - p) := hdecompLeft
        _ = p * Ω * p := by rw [hright, add_zero]
        _ = p * Ω * p + (1 - p) * Ω * p := by rw [hleft, add_zero]
        _ = Ω * p := hdecompRight.symm
    exact hc
  · intro h S hS
    change p * (Ω * S - S * Ω) = (Ω * S - S * Ω) * p
    calc
      p * (Ω * S - S * Ω) = p * Ω * S - p * S * Ω := by noncomm_ring
      _ = Ω * S * p - S * Ω * p := by
        have hleft : p * Ω * S = Ω * S * p := by
          calc
            p * Ω * S = Ω * p * S := by rw [h.eq]
            _ = Ω * (p * S) := by noncomm_ring
            _ = Ω * (S * p) := by rw [hS.eq]
            _ = Ω * S * p := by noncomm_ring
        have hright : p * S * Ω = S * Ω * p := by
          calc
            p * S * Ω = S * p * Ω := by rw [hS.eq]
            _ = S * (p * Ω) := by noncomm_ring
            _ = S * (Ω * p) := by rw [h.eq]
            _ = S * Ω * p := by noncomm_ring
        rw [hleft, hright]
      _ = (Ω * S - S * Ω) * p := by rw [sub_mul]

/-- Differentiating both spinor legs of the soldering matrix produces the
ordinary derivative terms together with the left action of `Ω` and the
inverse-metric adjoint action on the right.  This is the induced connection
law before imposing metric compatibility; it applies to general frame changes
and does not identify the right action with `-Ω`. -/
theorem solder_covariantDerivative_product_rule_general
    (η ξ Ω : Matrix n n R) (hηξ : η * ξ = 1)
    (dl l dr r : n → R) :
    solder η (spinorCovariantDerivative Ω dl l) r +
        solder η l (spinorCovariantDerivative Ω dr r) =
      solder η dl r + solder η l dr +
        (Ω * solder η l r +
          solder η l r * (ξ * Ω.conjTranspose * η)) := by
  rw [solder_covariant_split, solder_left_operator_action η Ω l r,
    solder_right_operator_action η ξ Ω hηξ l r]
  noncomm_ring

/-- Differentiating both spinor slots of a soldering operator is the ordinary
derivative plus the commutator action of the compatible connection. -/
theorem solder_covariantDerivative_product_rule
    (η Ω : Matrix n n R)
    (hΩ : Ω.conjTranspose * η = -(η * Ω))
    (dl l dr r : n → R) :
    solder η (spinorCovariantDerivative Ω dl l) r +
        solder η l (spinorCovariantDerivative Ω dr r) =
      solder η dl r + solder η l dr +
        (Ω * solder η l r - solder η l r * Ω) := by
  rw [solder_covariant_split, solder_left_operator_action η Ω l r,
    solder_right_connection_action η Ω hΩ l r]
  noncomm_ring

/-- Exact metric-variation defect law. It requires no inverse or
nondegeneracy assumption on `η`: the discrepancy from a pure commutator is
precisely the soldering of `dη - Ωᴴη - ηΩ`. -/
theorem solder_covariantDerivative_metric_defect
    (η dη Ω : Matrix n n R) (dl l dr r : n → R) :
    (solder η dl r + solder η l dr + solder dη l r +
        (Ω * solder η l r - solder η l r * Ω)) -
      (solder η (spinorCovariantDerivative Ω dl l) r +
        solder η l (spinorCovariantDerivative Ω dr r)) =
      solder (dη - Ω.conjTranspose * η - η * Ω) l r := by
  rw [solder_covariant_split, solder_left_operator_action η Ω l r,
    solder_right_general_action η Ω l r,
    solder_mul_right_eq_metric η Ω l r,
    solder_sub_metric, solder_sub_metric]
  noncomm_ring

/-- Dropping metric compatibility makes the commutator product rule false
even for the identity metric on the concrete carrier `M₂(ℤ)`. -/
theorem noncompatible_connection_breaks_commutator_law :
    let η : Matrix (Fin 2) (Fin 2) ℤ := 1
    let Ω : Matrix (Fin 2) (Fin 2) ℤ := 1
    let u : Fin 2 → ℤ := ![1, 0]
    solder η (spinorCovariantDerivative Ω 0 u) u +
      solder η u (spinorCovariantDerivative Ω 0 u) ≠
        solder η 0 u + solder η u 0 +
          (Ω * solder η u u - solder η u u * Ω) := by
  intro η Ω u h
  have h00 := congrFun (congrFun h 0) 0
  simp [η, Ω, u, solder, diracRow, spinorCovariantDerivative,
    vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit non-commutativity witness on `M₂(ℤ)` showing matrix multiplication
does not collapse to a commutative scalar proxy. -/
theorem concrete_matrix_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end InfoGeometry.CliffordWeyl.SpinorBilinearSoldering
