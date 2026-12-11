/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Core.PeirceCompressionDefect

set_option autoImplicit false

/-!
# Independent Algebraic Identities on Explicit Carriers
This module contains separate results about ring compressions, isometric
compressions, nested projections, and scalar max/ReLU operations. The shared
notation does not supply maps or theorems identifying these different settings.

1. **Peirce cut:** Kadison–Schwarz variance `P X² P - (P X P)² = star (B X) * B X ≥ 0`,
   compression product defect `P (X Y) P - (P X P)(P Y P) = C X * B Y`, and a
   conditional Schur-block right-inverse identity (the block equations are hypotheses).
2. **Isometry:** multiplicative `pushforward` (`V X star V`), compression defect
   `star V * X * q * Y * V` (`q = 1 - V star V`), Kadison–Schwarz aliasing, bandlimited zero-aliasing.
3. **Nested projections:** Mallat detail bands `W₀ = P₁ - P₀`, `W₁ = P₂ - P₁`.
4. **Max/ReLU:** elementary identities for `max` and addition on `ℝ`; this is
   not a construction of an idempotent semiring or a bridge to the ring results.
-/

namespace InfoGeometry.Canonical.UnifiedBridges

open InfoGeometry.Core.PeirceDecomposition

/-! ## Algebraic obstruction to mapping idempotent addition into a ring -/

/-- An additive map from an additively idempotent monoid into a ring has zero image.

This gives a precise obstruction to interpreting characteristic-one addition inside
a nontrivial ring by an injective additive map. -/
theorem add_idempotent_additive_map_eq_zero
    {S R : Type*} [AddMonoid S] [Ring R] (f : S →+ R)
    (hidem : ∀ a : S, a + a = a) (a : S) :
    f a = 0 := by
  apply add_left_cancel
  calc
    f a + f a = f (a + a) := (map_add f a a).symm
    _ = f a := congrArg f (hidem a)
    _ = f a + 0 := by simp

/-- If an additively idempotent monoid maps injectively and additively into a ring,
then the source is subsingleton. -/
theorem subsingleton_of_injective_add_idempotent_map
    {S R : Type*} [AddMonoid S] [Ring R] (f : S →+ R)
    (hidem : ∀ a : S, a + a = a) (hinj : Function.Injective f) :
    Subsingleton S := by
  refine ⟨fun a b => hinj ?_⟩
  rw [add_idempotent_additive_map_eq_zero f hidem a,
    add_idempotent_additive_map_eq_zero f hidem b]

/-- No injective additive map sends a nontrivial additively idempotent semiring
into a ring. The obstruction is additive: every image is zero, so injectivity
would force `1 = 0` in the source. This rules out an additive embedding of the
max-plus/min-plus semiring into any nontrivial ring; it says nothing about
non-additive encodings or embeddings that forget addition. -/
theorem no_injective_additive_map_of_nontrivial_idempotent_semiring
    {S R : Type*} [Semiring S] [Nontrivial S] [Ring R] (f : S →+ R)
    (hidem : ∀ a : S, a + a = a) : ¬ Function.Injective f := by
  intro hinj
  have hsub : Subsingleton S :=
    subsingleton_of_injective_add_idempotent_map f hidem hinj
  have h10 : (1 : S) = 0 := hsub.elim _ _
  exact one_ne_zero h10

/-! ## Part 1: Conditional Schur complement in canonical Peirce components -/

section Peirce

variable {R : Type*} [Ring R]

/-- **Conditional Schur-block identity:** elements satisfying the displayed
block equations yield a right inverse on the `P` corner. This algebraic lemma
does not assert existence of analytic resolvents. -/
theorem schur_block_solution_is_right_inverse (P X z R_D R_eff : R) (hidem : P * P = P)
    (hRD_Q : complementIdempotent P * R_D = R_D)
    (hReff_P : P * R_eff = R_eff)
    (hRD : (z - component00 P X) * R_D = complementIdempotent P)
    (hReff : (z - component11 P X - component10 P X * R_D * component01 P X) * R_eff = P) :
    (z - X) * (R_eff + R_D * component01 P X * R_eff) = P := by
  have hQReff : complementIdempotent P * R_eff = 0 := by
    rw [← hReff_P, ← mul_assoc, complement_mul_idempotent P hidem, zero_mul]
  have hPRD : P * R_D = 0 := by
    rw [← hRD_Q, ← mul_assoc, idempotent_mul_complement P hidem, zero_mul]
  have hC_eff : component10 P X * R_eff = 0 := by
    change (P * X * complementIdempotent P) * R_eff = 0
    rw [mul_assoc, hQReff, mul_zero]
  have hD_eff : component00 P X * R_eff = 0 := by
    change (complementIdempotent P * X * complementIdempotent P) * R_eff = 0
    calc
      (complementIdempotent P * X * complementIdempotent P) * R_eff =
          complementIdempotent P * X * (complementIdempotent P * R_eff) := by noncomm_ring
      _ = 0 := by rw [hQReff, mul_zero]
  have hA_RD : component11 P X * R_D = 0 := by
    change (P * X * P) * R_D = 0
    rw [mul_assoc, hPRD, mul_zero]
  have hB_RD : component01 P X * R_D = 0 := by
    change (complementIdempotent P * X * P) * R_D = 0
    calc
      (complementIdempotent P * X * P) * R_D = complementIdempotent P * X * (P * R_D) := by
        noncomm_ring
      _ = 0 := by rw [hPRD, mul_zero]
  have hQB : complementIdempotent P * component01 P X = component01 P X := by
    change complementIdempotent P * (complementIdempotent P * X * P) =
      complementIdempotent P * X * P
    calc
      complementIdempotent P * (complementIdempotent P * X * P) =
          (complementIdempotent P * complementIdempotent P) * X * P := by noncomm_ring
      _ = complementIdempotent P * X * P := by
        rw [complementIdempotent_sq P hidem]
  have hXdecomp : X = component11 P X + component10 P X + component01 P X + component00 P X :=
    peirce_decomposition P X
  calc (z - X) * (R_eff + R_D * component01 P X * R_eff)
      = (z - (component11 P X + component10 P X + component01 P X + component00 P X)) *
          (R_eff + R_D * component01 P X * R_eff) := by
          rw [← hXdecomp]
    _ = (z - component11 P X - component10 P X * R_D * component01 P X) * R_eff
          - component01 P X * R_eff - component10 P X * R_eff - component00 P X * R_eff
          + ((z - component00 P X) * R_D) * component01 P X * R_eff
          - (component11 P X * R_D) * component01 P X * R_eff
          - (component01 P X * R_D) * component01 P X * R_eff := by noncomm_ring
    _ = P - component01 P X * R_eff - 0 - 0 +
          complementIdempotent P * component01 P X * R_eff
          - 0 * component01 P X * R_eff - 0 * component01 P X * R_eff := by
          rw [hReff, hC_eff, hD_eff, hRD, hA_RD, hB_RD]
    _ = P := by rw [hQB]; noncomm_ring

end Peirce

/-! ## Part 2: Algebraic identities for an isometric compression -/

section Isom

variable {R : Type*} [Ring R] [StarRing R]

/-- Range projection `p = V * star V`. -/
def rangeProj (V : R) : R := V * star V

/-- Defect projection `q = 1 - V * star V`. -/
def defectProj (V : R) : R := 1 - V * star V

lemma rangeProj_idem (V : R) (hisom : star V * V = 1) :
    rangeProj V * rangeProj V = rangeProj V := by
  unfold rangeProj
  calc (V * star V) * (V * star V)
      = V * (star V * V) * star V := by noncomm_ring
    _ = V * 1 * star V := by rw [hisom]
    _ = V * star V := by rw [mul_one]

lemma rangeProj_selfAdjoint (V : R) : IsSelfAdjoint (rangeProj V) := by
  unfold IsSelfAdjoint rangeProj
  rw [star_mul, star_star]

lemma defectProj_idem (V : R) (hisom : star V * V = 1) :
    defectProj V * defectProj V = defectProj V := by
  unfold defectProj
  calc (1 - rangeProj V) * (1 - rangeProj V)
      = (1 - rangeProj V) - (rangeProj V - rangeProj V * rangeProj V) := by noncomm_ring
    _ = 1 - rangeProj V := by rw [rangeProj_idem V hisom, sub_self, sub_zero]

lemma defectProj_selfAdjoint (V : R) : IsSelfAdjoint (defectProj V) := by
  simp only [IsSelfAdjoint, defectProj, star_sub, star_one, star_mul, star_star]

/-- Conjugation `Ad_V(X) = V X star V`. -/
def pushforward (V X : R) : R := V * X * star V

/-- Compression `Φ_V(X) = star V X V`. -/
def compression (V X : R) : R := star V * X * V

/-- `Ad_V` is strictly multiplicative. -/
theorem pushforward_mul (V X Y : R) (hisom : star V * V = 1) :
    pushforward V (X * Y) = pushforward V X * pushforward V Y := by
  unfold pushforward
  calc V * (X * Y) * star V
      = V * X * 1 * Y * star V := by noncomm_ring
    _ = V * X * (star V * V) * Y * star V := by rw [hisom]
    _ = (V * X * star V) * (V * Y * star V) := by noncomm_ring

theorem compression_one (V : R) (hisom : star V * V = 1) :
    compression V 1 = 1 := by
  unfold compression
  rw [mul_one, hisom]

/-- **Exact Kadison–Schwarz Aliasing Variance.** -/
theorem compression_kadison_schwarz (V X : R) (hisom : star V * V = 1) (hX : IsSelfAdjoint X) :
    compression V (X * X) - compression V X * compression V X =
      star (defectProj V * X * V) * (defectProj V * X * V) := by
  change star V * (X * X) * V - (star V * X * V) * (star V * X * V) = _
  rw [InfoGeometry.Core.PeirceCompressionDefect.operator_compression_mul_defect]
  have hstar : star (defectProj V * X * V) = star V * X * defectProj V := by
    rw [star_mul, star_mul, hX.star_eq, (defectProj_selfAdjoint V).star_eq, ← mul_assoc]
  rw [hstar]
  calc star V * X * defectProj V * X * V
      = star V * X * (defectProj V * defectProj V) * X * V := by rw [defectProj_idem V hisom]
    _ = (star V * X * defectProj V) * (defectProj V * X * V) := by noncomm_ring

theorem compression_kadison_schwarz_nonneg [PartialOrder R] [StarOrderedRing R]
    (V X : R) (hisom : star V * V = 1) (hX : IsSelfAdjoint X) :
    0 ≤ compression V (X * X) - compression V X * compression V X := by
  rw [compression_kadison_schwarz V X hisom hX]
  exact star_mul_self_nonneg (defectProj V * X * V)

/-- Under the stated vanishing cross-block hypothesis, compression preserves
this particular product. The theorem does not construct a sampling system. -/
theorem compression_mul_eq_of_bandlimited (V X Y : R) (hband : defectProj V * Y * V = 0) :
    compression V (X * Y) = compression V X * compression V Y := by
  have h := InfoGeometry.Core.PeirceCompressionDefect.operator_compression_mul_defect V X Y
  change star V * (X * Y) * V - (star V * X * V) * (star V * Y * V) =
    star V * X * (1 - V * star V) * Y * V at h
  have hzero : star V * X * defectProj V * Y * V = 0 := by
    calc star V * X * defectProj V * Y * V
        = star V * X * (defectProj V * Y * V) := by noncomm_ring
      _ = star V * X * 0 := by rw [hband]
      _ = 0 := by noncomm_ring
  have hzero' : star V * X * (1 - V * star V) * Y * V = 0 := by
    simpa [defectProj, rangeProj] using hzero
  rw [hzero'] at h
  change star V * (X * Y) * V = (star V * X * V) * (star V * Y * V)
  exact sub_eq_zero.mp h

/-- Exact pointwise boundary for multiplicativity of the compression.
Unlike `compression_mul_iff_bandlimited`, this fixed-`X` characterization
requires no positivity assumption on the ambient star ring. -/
theorem compression_mul_iff_defect_zero (V X Y : R) :
    compression V (X * Y) = compression V X * compression V Y ↔
      star V * X * defectProj V * Y * V = 0 := by
  change (star V * (X * Y) * V = (star V * X * V) * (star V * Y * V)) ↔ _
  rw [← sub_eq_zero,
    InfoGeometry.Core.PeirceCompressionDefect.operator_compression_mul_defect]
  simp only [defectProj]

/-- The compression defect vanishes exactly when the defect channel annihilates `Y V`.
The converse uses positive definiteness of the ambient star ring. -/
theorem compression_mul_iff_bandlimited
    (hpos : ∀ a : R, star a * a = 0 → a = 0)
    {V : R} (hisom : star V * V = 1) (Y : R) :
    (∀ X : R, compression V (X * Y) = compression V X * compression V Y) ↔
      defectProj V * Y * V = 0 := by
  constructor
  · intro hm
    let E : R := defectProj V * Y * V
    have hdef := InfoGeometry.Core.PeirceCompressionDefect.operator_compression_mul_defect
      V (V * star E) Y
    have hzero : star V * (V * star E) * defectProj V * Y * V = 0 := by
      have heq := hm (V * star E)
      change star V * ((V * star E) * Y) * V =
        (star V * (V * star E) * V) * (star V * Y * V) at heq
      rw [← sub_eq_zero, InfoGeometry.Core.PeirceCompressionDefect.operator_compression_mul_defect]
        at heq
      simpa [rangeProj, defectProj] using heq
    have hEE : star E * E = 0 := by
      calc star E * E = (star V * V) * (star E * E) := by rw [hisom, one_mul]
        _ = star V * (V * star E) * defectProj V * Y * V := by
          dsimp [E]
          unfold defectProj
          noncomm_ring
        _ = 0 := hzero
    exact hpos E hEE
  · intro hband X
    exact compression_mul_eq_of_bandlimited V X Y (by simpa [defectProj, rangeProj] using hband)

end Isom

/-! ## Directed three-channel compression -/

section DirectedCompression

variable {R : Type*} [Ring R]

/-- Incoming channel vanishing propagates to every power. The decomposition is algebraic;
no topology or semigroup continuity is part of this statement. -/
theorem incoming_channel_pow_zero {Pm PK Pp X : R}
    (hparts : Pm + PK + Pp = 1) (hPmK : Pm * PK = 0)
    (hPmXK : Pm * X * PK = 0) (hPmXPp : Pm * X * Pp = 0) :
    ∀ n : ℕ, Pm * X ^ n * PK = 0 := by
  intro n
  induction n with
  | zero => simpa using hPmK
  | succ n ih =>
      rw [pow_succ']
      calc Pm * (X * X ^ n) * PK
          = Pm * X * 1 * X ^ n * PK := by noncomm_ring
        _ = Pm * X * (Pm + PK + Pp) * X ^ n * PK := by rw [hparts]
        _ = (Pm * X) * (Pm * X ^ n * PK) +
            (Pm * X * PK) * (X ^ n * PK) +
            (Pm * X * Pp) * (X ^ n * PK) := by noncomm_ring
        _ = 0 := by rw [ih, hPmXK, hPmXPp]; noncomm_ring

/-- One-sided channel invariance gives exact compressed powers. `PK` must be idempotent;
the displayed hypotheses alone do not imply this projection law. -/
theorem directed_compression_pow {Pm PK Pp X : R}
    (hparts : Pm + PK + Pp = 1) (hPK : PK * PK = PK)
    (hPmK : Pm * PK = 0) (hKXPp : PK * X * Pp = 0)
    (hPmXK : Pm * X * PK = 0) (hPmXPp : Pm * X * Pp = 0) :
    ∀ n : ℕ, PK * X ^ (n + 1) * PK = (PK * X * PK) ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hinc := incoming_channel_pow_zero hparts hPmK hPmXK hPmXPp (n + 1)
      rw [pow_succ'] at ih ⊢
      calc PK * (X * X ^ (n + 1)) * PK
          = PK * X * 1 * X ^ (n + 1) * PK := by noncomm_ring
        _ = PK * X * (Pm + PK + Pp) * X ^ (n + 1) * PK := by rw [hparts]
        _ = (PK * X) * (Pm * X ^ (n + 1) * PK) +
            PK * X * PK * X ^ (n + 1) * PK +
            (PK * X * Pp) * (X ^ (n + 1) * PK) := by noncomm_ring
        _ = PK * X * (PK * PK) * X ^ (n + 1) * PK := by
          rw [hinc, hKXPp, hPK]
          noncomm_ring
        _ = (PK * X * PK) * (PK * X ^ (n + 1) * PK) := by noncomm_ring
        _ = (PK * X * PK) ^ (n + 2) := by simpa [pow_succ'] using congrArg (fun z => (PK * X * PK) * z) ih

end DirectedCompression

/-- Three coordinate projections and a one-way shift: `D₋ → K_c → D₊`. -/
def directedPm3 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
def directedPK3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 1, 0; 0, 0, 0]
def directedPp3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
def directedShift3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 1, 0, 0; 0, 1, 0]

/-- A finite-dimensional witness to the separation between exact compressed powers and
nonzero outgoing channel mass. The power identity follows from the algebraic theorem above;
the remaining matrix identities are checked at the actual `3 × 3` matrix carrier. -/
theorem directed_shift_separates_markovianity_and_dissipation :
    (∀ n : ℕ, directedPK3 * directedShift3 ^ (n + 1) * directedPK3 =
      (directedPK3 * directedShift3 * directedPK3) ^ (n + 1)) ∧
    (directedPK3 * directedShift3 * (1 - directedPK3)) *
      ((1 - directedPK3) * directedShift3 * directedPK3) = 0 ∧
    ((1 - directedPK3) * directedShift3 * directedPK3).transpose *
      ((1 - directedPK3) * directedShift3 * directedPK3) = directedPK3 ∧
    directedPK3 ≠ 0 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro n
  exact directed_compression_pow (Pm := directedPm3) (PK := directedPK3)
    (Pp := directedPp3) (X := directedShift3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) n

/-- **Sharpness of the `PK * X * Pp = 0` hypothesis:** on the two-coordinate
`K ⊕ P₊` cut, the flip returns from `P₊` to `K`. All the other hypotheses of
`directed_compression_pow` hold, but the first compressed square is `PK` while
the square of the one-step compression is zero. -/
def returnPm2 : Matrix (Fin 2) (Fin 2) ℤ := 0
def returnPK2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
def returnPp2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 0, 1]
def returnFlip2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem directed_compression_requires_no_return_channel :
    returnPm2 + returnPK2 + returnPp2 = 1 ∧
    returnPK2 * returnPK2 = returnPK2 ∧
    returnPm2 * returnPK2 = 0 ∧
    returnPm2 * returnFlip2 * returnPK2 = 0 ∧
    returnPm2 * returnFlip2 * returnPp2 = 0 ∧
    returnPK2 * returnFlip2 * returnPp2 ≠ 0 ∧
    returnPK2 * returnFlip2 ^ 2 * returnPK2 ≠
      (returnPK2 * returnFlip2 * returnPK2) ^ 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Part 3: Differences of nested projections -/

section Nested

variable {R : Type*} [Ring R]

/-- Difference of two nested projections `P₁ - P₀`. -/
def W₀ (P₀ P₁ : R) : R := P₁ - P₀

/-- Difference of two nested projections `P₂ - P₁`. -/
def W₁ (P₁ P₂ : R) : R := P₂ - P₁

lemma nest₀₁_rev [StarRing R] (P₀ P₁ : R)
    (hsa₀ : IsSelfAdjoint P₀) (hsa₁ : IsSelfAdjoint P₁)
    (hnest : P₀ * P₁ = P₀) : P₁ * P₀ = P₀ := by
  have h := congrArg star hnest
  rw [star_mul, hsa₀.star_eq, hsa₁.star_eq] at h
  exact h

lemma nest₁₂_rev [StarRing R] (P₁ P₂ : R)
    (hsa₁ : IsSelfAdjoint P₁) (hsa₂ : IsSelfAdjoint P₂)
    (hnest : P₁ * P₂ = P₁) : P₂ * P₁ = P₁ := by
  have h := congrArg star hnest
  rw [star_mul, hsa₁.star_eq, hsa₂.star_eq] at h
  exact h

lemma nest₀₂ (P₀ P₁ P₂ : R) (hnest₀₁ : P₀ * P₁ = P₀) (hnest₁₂ : P₁ * P₂ = P₁) :
    P₀ * P₂ = P₀ := by
  calc P₀ * P₂ = (P₀ * P₁) * P₂ := by rw [hnest₀₁]
    _ = P₀ * (P₁ * P₂) := by rw [mul_assoc]
    _ = P₀ * P₁ := by rw [hnest₁₂]
    _ = P₀ := hnest₀₁

lemma nest₀₂_rev [StarRing R] (P₀ P₁ P₂ : R)
    (hsa₀ : IsSelfAdjoint P₀) (hsa₂ : IsSelfAdjoint P₂)
    (hnest₀₁ : P₀ * P₁ = P₀) (hnest₁₂ : P₁ * P₂ = P₁) : P₂ * P₀ = P₀ := by
  have h := congrArg star (nest₀₂ P₀ P₁ P₂ hnest₀₁ hnest₁₂)
  rw [star_mul, hsa₀.star_eq, hsa₂.star_eq] at h
  exact h

theorem W₀_idem [StarRing R] (P₀ P₁ : R)
    (hidem₀ : P₀ * P₀ = P₀) (hidem₁ : P₁ * P₁ = P₁)
    (hsa₀ : IsSelfAdjoint P₀) (hsa₁ : IsSelfAdjoint P₁) (hnest₀₁ : P₀ * P₁ = P₀) :
    W₀ P₀ P₁ * W₀ P₀ P₁ = W₀ P₀ P₁ := by
  unfold W₀
  calc (P₁ - P₀) * (P₁ - P₀)
      = P₁ * P₁ - P₁ * P₀ - P₀ * P₁ + P₀ * P₀ := by noncomm_ring
    _ = P₁ - P₀ - P₀ + P₀ := by
        rw [hidem₁, nest₀₁_rev P₀ P₁ hsa₀ hsa₁ hnest₀₁, hnest₀₁, hidem₀]
    _ = P₁ - P₀ := by noncomm_ring

theorem W₁_idem [StarRing R] (P₁ P₂ : R)
    (hidem₁ : P₁ * P₁ = P₁) (hidem₂ : P₂ * P₂ = P₂)
    (hsa₁ : IsSelfAdjoint P₁) (hsa₂ : IsSelfAdjoint P₂) (hnest₁₂ : P₁ * P₂ = P₁) :
    W₁ P₁ P₂ * W₁ P₁ P₂ = W₁ P₁ P₂ := by
  unfold W₁
  calc (P₂ - P₁) * (P₂ - P₁)
      = P₂ * P₂ - P₂ * P₁ - P₁ * P₂ + P₁ * P₁ := by noncomm_ring
    _ = P₂ - P₁ - P₁ + P₁ := by
        rw [hidem₂, nest₁₂_rev P₁ P₂ hsa₁ hsa₂ hnest₁₂, hnest₁₂, hidem₁]
    _ = P₂ - P₁ := by noncomm_ring

theorem W₀_selfAdjoint [StarRing R] (P₀ P₁ : R)
    (hsa₀ : IsSelfAdjoint P₀) (hsa₁ : IsSelfAdjoint P₁) :
    IsSelfAdjoint (W₀ P₀ P₁) := by
  unfold IsSelfAdjoint W₀
  rw [star_sub, hsa₁.star_eq, hsa₀.star_eq]

theorem W₁_selfAdjoint [StarRing R] (P₁ P₂ : R)
    (hsa₁ : IsSelfAdjoint P₁) (hsa₂ : IsSelfAdjoint P₂) :
    IsSelfAdjoint (W₁ P₁ P₂) := by
  unfold IsSelfAdjoint W₁
  rw [star_sub, hsa₂.star_eq, hsa₁.star_eq]

/-- **Inter-Scale Orthogonality** `W₀ W₁ = 0`. -/
theorem W₀_W₁_orth (P₀ P₁ P₂ : R) (hidem₁ : P₁ * P₁ = P₁)
    (hnest₀₁ : P₀ * P₁ = P₀) (hnest₁₂ : P₁ * P₂ = P₁) :
    W₀ P₀ P₁ * W₁ P₁ P₂ = 0 := by
  unfold W₀ W₁
  calc (P₁ - P₀) * (P₂ - P₁)
      = P₁ * P₂ - P₁ * P₁ - P₀ * P₂ + P₀ * P₁ := by noncomm_ring
    _ = P₁ - P₁ - P₀ + P₀ := by
        rw [hnest₁₂, hidem₁, nest₀₂ P₀ P₁ P₂ hnest₀₁ hnest₁₂, hnest₀₁]
    _ = 0 := by noncomm_ring

/-- **Inter-Scale Orthogonality** `W₁ W₀ = 0`. -/
theorem W₁_W₀_orth [StarRing R] (P₀ P₁ P₂ : R)
    (hidem₁ : P₁ * P₁ = P₁)
    (hsa₀ : IsSelfAdjoint P₀) (hsa₁ : IsSelfAdjoint P₁) (hsa₂ : IsSelfAdjoint P₂)
    (hnest₀₁ : P₀ * P₁ = P₀) (hnest₁₂ : P₁ * P₂ = P₁) :
    W₁ P₁ P₂ * W₀ P₀ P₁ = 0 := by
  unfold W₀ W₁
  calc (P₂ - P₁) * (P₁ - P₀)
      = P₂ * P₁ - P₂ * P₀ - P₁ * P₁ + P₁ * P₀ := by noncomm_ring
    _ = P₁ - P₀ - P₁ + P₀ := by
        rw [nest₁₂_rev P₁ P₂ hsa₁ hsa₂ hnest₁₂, nest₀₂_rev P₀ P₁ P₂ hsa₀ hsa₂ hnest₀₁ hnest₁₂,
          hidem₁, nest₀₁_rev P₀ P₁ hsa₀ hsa₁ hnest₀₁]
    _ = 0 := by noncomm_ring

/-- **Telescoping Multiresolution Reconstruction** `W₀ + W₁ = P₂ - P₀`. -/
theorem reconstruct (P₀ P₁ P₂ : R) :
    W₀ P₀ P₁ + W₁ P₁ P₂ = P₂ - P₀ := by
  unfold W₀ W₁
  noncomm_ring

end Nested

/-! ## Part 4: Scalar max/ReLU identities on `ℝ` -/

namespace ScalarMaxReLU

/-- Translation distributes over scalar maximum on `ℝ`. This is a max-plus
semimodule identity, not a homomorphism into the ring-theoretic Peirce owner. -/
theorem add_max (a b c : ℝ) :
    a + max b c = max (a + b) (a + c) := by
  simp only [max_def]
  split_ifs <;> linarith

/-- The scalar rectified linear unit on `ℝ`. -/
def relu (x : ℝ) : ℝ := max x 0

/-- Exact signed reconstruction from the two scalar ReLU values. -/
theorem relu_sub_neg (x : ℝ) : relu x - relu (-x) = x := by
  simp only [relu, max_def]
  split_ifs <;> linarith

/-- The sum of the two scalar ReLU values is the absolute value. -/
theorem relu_add_neg (x : ℝ) : relu x + relu (-x) = |x| := by
  simp only [relu, abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- Positive homogeneity of scalar ReLU. -/
theorem relu_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    relu (c * x) = c * relu x := by
  unfold relu
  by_cases hx : 0 ≤ x
  · rw [max_eq_left (mul_nonneg hc hx), max_eq_left hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx'), max_eq_right hx', mul_zero]

end ScalarMaxReLU

private def ubMatA : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def ubMatB : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem ubMat_noncomm : ubMatA * ubMatB ≠ ubMatB * ubMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  have hlhs : (ubMatA * ubMatB) 0 1 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [ubMatA, ubMatB]
  have hrhs : (ubMatB * ubMatA) 0 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp [ubMatA, ubMatB]
  rw [hlhs, hrhs] at h01
  exact one_ne_zero h01

theorem ubMat2_noncomm :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℤ, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  have hlhs :
      ((Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℤ) else 0) *
        (Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : ℤ) else 0)) 0 1 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp
  have hrhs :
      ((Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 1 then (1 : ℤ) else 0) *
        (Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℤ) else 0)) 0 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp
  rw [hlhs, hrhs] at h01
  exact one_ne_zero h01

end InfoGeometry.Canonical.UnifiedBridges
