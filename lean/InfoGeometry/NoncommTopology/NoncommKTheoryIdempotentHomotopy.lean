/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Idempotent Equivalence, Nearby Similarity, Banach Norm Separation, and Whitehead Factorization

All theorems in this module hold over arbitrary noncommutative rings `A` (`[Ring A]`,
`[StarRing A]`, `[NormedRing A] [CompleteSpace A]`) without commutativity, scalar reductions,
or diagonal representations:

1. **Murray–von Neumann Equivalence & Similarity (`[Ring A]`):**
   * Equivalence relation `IdemEquiv` on idempotents (`P * P = P`) and similarity `IdemSim` via
     `Aˣ` conjugation, with `IdemSim.to_idemEquiv`.
   * Kato's two-idempotent intertwiner `katoZ P Q := P * Q + (1 - P) * (1 - Q)`:
     `katoZ_intertwine`, `katoZ_mul_rev`, `rev_mul_katoZ`, and
     `idemSim_of_isUnit_one_sub_sq` (`IsUnit (1 - (P - Q)²) → IdemSim P Q`).
2. **Noncommutative Banach-Algebra Topology (`[NormedRing A] [CompleteSpace A]`):**
   * `idemSim_of_norm_sub_lt_one`: nearby idempotents (`‖P - Q‖ < 1`) are conjugate in `Aˣ`.
   * Norm separation for these equivalence relations: `¬ IdemSim P Q → 1 ≤ ‖P - Q‖` and
     `¬ IdemEquiv P Q → 1 ≤ ‖P - Q‖`.
3. **Star-Projection Unitary Equivalence (`[StarRing A]`):**
   * `star_katoZ`, normality `katoZ_normal`, and polar unitary intertwiner `unitary_intertwine_of_sqrt`.
4. **Whitehead's Lemma over Arbitrary Noncommutative `[Ring A]` (`Matrix (Fin 2) (Fin 2) A`):**
   * Explicit factorization `diag(u, u⁻¹) = E₁₂(u) E₂₁(-u⁻¹) E₁₂(u) E₁₂(-1) E₂₁(1) E₁₂(-1)` for
     every `u : Aˣ`.

This module does not define continuous idempotent homotopy, stabilized `GL∞`, or the Grothendieck
group `K₀(A)`. The norm bounds concern only the explicitly defined `IdemSim` and `IdemEquiv`.
-/

namespace InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy

section AlgebraicMurrayVonNeumann

variable {A : Type*} [Ring A]

/-- Murray–von Neumann equivalence of idempotents in an arbitrary noncommutative ring `A`. -/
def IdemEquiv (P Q : A) : Prop :=
  ∃ u v : A, u * v = P ∧ v * u = Q ∧ P * u * Q = u ∧ Q * v * P = v

theorem idemEquiv_refl {P : A} (hP : P * P = P) : IdemEquiv P P :=
  ⟨P, P, hP, hP, by rw [hP, hP], by rw [hP, hP]⟩

theorem idemEquiv_symm {P Q : A} (h : IdemEquiv P Q) : IdemEquiv Q P := by
  rcases h with ⟨u, v, huv, hvu, hu, hv⟩
  exact ⟨v, u, hvu, huv, hv, hu⟩

theorem idemEquiv_trans {P Q R : A} (hQ : Q * Q = Q)
    (hPQ : IdemEquiv P Q) (hQR : IdemEquiv Q R) : IdemEquiv P R := by
  rcases hPQ with ⟨u₁, v₁, hu1v1, hv1u1, hu1, hv1⟩
  rcases hQR with ⟨u₂, v₂, hu2v2, hv2u2, hu2, hv2⟩
  have hP : P * P = P := by
    calc P * P = (u₁ * v₁) * (u₁ * v₁) := by rw [hu1v1]
      _ = u₁ * (v₁ * u₁) * v₁ := by noncomm_ring
      _ = u₁ * Q * v₁ := by rw [hv1u1]
      _ = (P * u₁ * Q) * Q * v₁ := by rw [hu1]
      _ = P * u₁ * (Q * Q) * v₁ := by noncomm_ring
      _ = (P * u₁ * Q) * v₁ := by rw [hQ]
      _ = u₁ * v₁ := by rw [hu1]
      _ = P := hu1v1
  have hR : R * R = R := by
    calc R * R = (v₂ * u₂) * (v₂ * u₂) := by rw [hv2u2]
      _ = v₂ * (u₂ * v₂) * u₂ := by noncomm_ring
      _ = v₂ * Q * u₂ := by rw [hu2v2]
      _ = (R * v₂ * Q) * Q * u₂ := by rw [hv2]
      _ = R * v₂ * (Q * Q) * u₂ := by noncomm_ring
      _ = (R * v₂ * Q) * u₂ := by rw [hQ]
      _ = v₂ * u₂ := by rw [hv2]
      _ = R := hv2u2
  have hPu1 : P * u₁ = u₁ := by
    calc P * u₁ = P * (P * u₁ * Q) := by rw [hu1]
      _ = (P * P) * u₁ * Q := by noncomm_ring
      _ = P * u₁ * Q := by rw [hP]
      _ = u₁ := hu1
  have hu2R : u₂ * R = u₂ := by
    calc u₂ * R = (Q * u₂ * R) * R := by rw [hu2]
      _ = Q * u₂ * (R * R) := by noncomm_ring
      _ = Q * u₂ * R := by rw [hR]
      _ = u₂ := hu2
  have hRv2 : R * v₂ = v₂ := by
    calc R * v₂ = R * (R * v₂ * Q) := by rw [hv2]
      _ = (R * R) * v₂ * Q := by noncomm_ring
      _ = R * v₂ * Q := by rw [hR]
      _ = v₂ := hv2
  have hv1P : v₁ * P = v₁ := by
    calc v₁ * P = (Q * v₁ * P) * P := by rw [hv1]
      _ = Q * v₁ * (P * P) := by noncomm_ring
      _ = Q * v₁ * P := by rw [hP]
      _ = v₁ := hv1
  refine ⟨u₁ * u₂, v₂ * v₁, ?_, ?_, ?_, ?_⟩
  · calc (u₁ * u₂) * (v₂ * v₁) = u₁ * (u₂ * v₂) * v₁ := by noncomm_ring
      _ = (u₁ * Q) * v₁ := by rw [hu2v2]
      _ = (P * u₁ * Q) * v₁ := by rw [hPu1]
      _ = u₁ * v₁ := by rw [hu1]
      _ = P := hu1v1
  · calc (v₂ * v₁) * (u₁ * u₂) = v₂ * (v₁ * u₁) * u₂ := by noncomm_ring
      _ = (v₂ * Q) * u₂ := by rw [hv1u1]
      _ = (R * v₂ * Q) * u₂ := by rw [hRv2]
      _ = v₂ * u₂ := by rw [hv2]
      _ = R := hv2u2
  · calc P * (u₁ * u₂) * R = (P * u₁) * (u₂ * R) := by noncomm_ring
      _ = u₁ * u₂ := by rw [hPu1, hu2R]
  · calc R * (v₂ * v₁) * P = (R * v₂) * (v₁ * P) := by noncomm_ring
      _ = v₂ * v₁ := by rw [hRv2, hv1P]

/-- Similarity (conjugation by a unit `g : Aˣ`) between idempotents in `A`. -/
def IdemSim (P Q : A) : Prop :=
  ∃ g : Aˣ, (g : A) * Q * ((g⁻¹ : Aˣ) : A) = P

theorem idemSim_refl (P : A) : IdemSim P P :=
  ⟨1, by simp⟩

theorem idemSim_symm {P Q : A} (h : IdemSim P Q) : IdemSim Q P := by
  rcases h with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  calc ((g⁻¹ : Aˣ) : A) * P * (((g⁻¹)⁻¹ : Aˣ) : A)
      = ((g⁻¹ : Aˣ) : A) * ((g : A) * Q * ((g⁻¹ : Aˣ) : A)) * (g : A) := by
          rw [← hg, inv_inv]
    _ = (((g⁻¹ : Aˣ) : A) * (g : A)) * Q * (((g⁻¹ : Aˣ) : A) * (g : A)) := by noncomm_ring
    _ = Q := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one]

theorem idemSim_trans {P Q R : A} (hPQ : IdemSim P Q) (hQR : IdemSim Q R) : IdemSim P R := by
  rcases hPQ with ⟨g₁, hg1⟩
  rcases hQR with ⟨g₂, hg2⟩
  refine ⟨g₁ * g₂, ?_⟩
  calc ((g₁ * g₂ : Aˣ) : A) * R * (((g₁ * g₂)⁻¹ : Aˣ) : A)
      = (g₁ : A) * ((g₂ : A) * R * ((g₂⁻¹ : Aˣ) : A)) * ((g₁⁻¹ : Aˣ) : A) := by
          rw [mul_inv_rev, Units.val_mul, Units.val_mul]; noncomm_ring
    _ = (g₁ : A) * Q * ((g₁⁻¹ : Aˣ) : A) := by rw [hg2]
    _ = P := hg1

theorem IdemSim.to_idemEquiv {P Q : A} (hQ : Q * Q = Q) (h : IdemSim P Q) : IdemEquiv P Q := by
  rcases h with ⟨g, hg⟩
  have hgL : ((g⁻¹ : Aˣ) : A) * (g : A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hP : P * P = P := by
    calc P * P = ((g : A) * Q * ((g⁻¹ : Aˣ) : A)) * ((g : A) * Q * ((g⁻¹ : Aˣ) : A)) := by
          rw [hg]
      _ = (g : A) * Q * (((g⁻¹ : Aˣ) : A) * (g : A)) * Q * ((g⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = (g : A) * (Q * Q) * ((g⁻¹ : Aˣ) : A) := by rw [hgL]; noncomm_ring
      _ = P := by rw [hQ, hg]
  refine ⟨(g : A) * Q, Q * ((g⁻¹ : Aˣ) : A), ?_, ?_, ?_, ?_⟩
  · calc ((g : A) * Q) * (Q * ((g⁻¹ : Aˣ) : A))
        = (g : A) * (Q * Q) * ((g⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = P := by rw [hQ, hg]
  · calc (Q * ((g⁻¹ : Aˣ) : A)) * ((g : A) * Q)
        = Q * (((g⁻¹ : Aˣ) : A) * (g : A)) * Q := by noncomm_ring
      _ = Q := by rw [hgL, mul_one, hQ]
  · calc P * ((g : A) * Q) * Q
        = ((g : A) * Q * ((g⁻¹ : Aˣ) : A)) * ((g : A) * Q) * Q := by rw [hg]
      _ = (g : A) * Q * (((g⁻¹ : Aˣ) : A) * (g : A)) * (Q * Q) := by noncomm_ring
      _ = (g : A) * (Q * (Q * Q)) := by rw [hgL, mul_one, mul_assoc]
      _ = (g : A) * Q := by rw [hQ, hQ]
  · calc Q * (Q * ((g⁻¹ : Aˣ) : A)) * P
        = (Q * Q) * ((g⁻¹ : Aˣ) : A) * ((g : A) * Q * ((g⁻¹ : Aˣ) : A)) := by rw [hg]; noncomm_ring
      _ = Q * (((g⁻¹ : Aˣ) : A) * (g : A)) * Q * ((g⁻¹ : Aˣ) : A) := by rw [hQ]; noncomm_ring
      _ = (Q * Q) * ((g⁻¹ : Aˣ) : A) := by rw [hgL, mul_one]
      _ = Q * ((g⁻¹ : Aˣ) : A) := by rw [hQ]

/-- Kato's two-idempotent intertwiner `Z(P, Q) := P Q + (1 - P)(1 - Q)`. -/
def katoZ (P Q : A) : A := P * Q + (1 - P) * (1 - Q)

theorem katoZ_intertwine {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoZ P Q * Q = P * katoZ P Q := by
  unfold katoZ
  calc (P * Q + (1 - P) * (1 - Q)) * Q
      = P * (Q * Q) + (1 - P) * (Q - Q * Q) := by noncomm_ring
    _ = P * Q := by rw [hQ]; noncomm_ring
    _ = (P * P) * Q + (P - P * P) * (1 - Q) := by rw [hP]; noncomm_ring
    _ = P * (P * Q + (1 - P) * (1 - Q)) := by noncomm_ring

theorem katoZ_mul_rev {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoZ P Q * katoZ Q P = 1 - (P - Q) * (P - Q) := by
  unfold katoZ
  have hL : P * Q * (Q * P + (1 - Q) * (1 - P)) = P * Q * P := by
    calc P * Q * (Q * P + (1 - Q) * (1 - P))
        = P * (Q * Q) * P + P * (Q - Q * Q) * (1 - P) := by noncomm_ring
      _ = P * Q * P := by rw [hQ]; noncomm_ring
  have hR : (1 - P) * (1 - Q) * (Q * P + (1 - Q) * (1 - P)) = (1 - P) * (1 - Q) * (1 - P) := by
    calc (1 - P) * (1 - Q) * (Q * P + (1 - Q) * (1 - P))
        = (1 - P) * (Q - Q * Q) * P + (1 - P) * (1 - 2 * Q + Q * Q) * (1 - P) := by noncomm_ring
      _ = (1 - P) * (1 - Q) * (1 - P) := by rw [hQ]; noncomm_ring
  calc (P * Q + (1 - P) * (1 - Q)) * (Q * P + (1 - Q) * (1 - P))
      = P * Q * (Q * P + (1 - Q) * (1 - P)) +
          (1 - P) * (1 - Q) * (Q * P + (1 - Q) * (1 - P)) := by noncomm_ring
    _ = P * Q * P + (1 - P) * (1 - Q) * (1 - P) := by rw [hL, hR]
    _ = 1 - (P - Q) * (P - Q) + 2 * (P * P - P) + (Q * Q - Q) := by noncomm_ring
    _ = 1 - (P - Q) * (P - Q) := by rw [hP, hQ]; noncomm_ring

theorem rev_mul_katoZ {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    katoZ Q P * katoZ P Q = 1 - (P - Q) * (P - Q) := by
  have hsq : (Q - P) * (Q - P) = (P - Q) * (P - Q) := by noncomm_ring
  rw [katoZ_mul_rev hQ hP, hsq]

/-- **Algebraic Homotopy Equivalence:** Whenever `1 - (P - Q)²` is a unit in `A`,
`katoZ P Q` is a two-sided unit conjugating `Q` to `P`. -/
theorem idemSim_of_isUnit_one_sub_sq {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hu : IsUnit (1 - (P - Q) * (P - Q))) : IdemSim P Q := by
  rcases hu with ⟨u, hu_eq⟩
  have hR_inv : katoZ P Q * (katoZ Q P * ((u⁻¹ : Aˣ) : A)) = 1 := by
    calc katoZ P Q * (katoZ Q P * ((u⁻¹ : Aˣ) : A))
        = (katoZ P Q * katoZ Q P) * ((u⁻¹ : Aˣ) : A) := by noncomm_ring
      _ = (u : A) * ((u⁻¹ : Aˣ) : A) := by rw [katoZ_mul_rev hP hQ, ← hu_eq]
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hL_inv : (((u⁻¹ : Aˣ) : A) * katoZ Q P) * katoZ P Q = 1 := by
    calc (((u⁻¹ : Aˣ) : A) * katoZ Q P) * katoZ P Q
        = ((u⁻¹ : Aˣ) : A) * (katoZ Q P * katoZ P Q) := by noncomm_ring
      _ = ((u⁻¹ : Aˣ) : A) * (u : A) := by rw [rev_mul_katoZ hP hQ, ← hu_eq]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hrl : ((u⁻¹ : Aˣ) : A) * katoZ Q P = katoZ Q P * ((u⁻¹ : Aˣ) : A) := by
    calc ((u⁻¹ : Aˣ) : A) * katoZ Q P
        = (((u⁻¹ : Aˣ) : A) * katoZ Q P) * (katoZ P Q * (katoZ Q P * ((u⁻¹ : Aˣ) : A))) := by
          rw [hR_inv, mul_one]
      _ = ((((u⁻¹ : Aˣ) : A) * katoZ Q P) * katoZ P Q) * (katoZ Q P * ((u⁻¹ : Aˣ) : A)) := by
          noncomm_ring
      _ = katoZ Q P * ((u⁻¹ : Aˣ) : A) := by rw [hL_inv, one_mul]
  let g : Aˣ := ⟨katoZ P Q, katoZ Q P * ((u⁻¹ : Aˣ) : A), hR_inv, by rw [← hrl]; exact hL_inv⟩
  refine ⟨g, ?_⟩
  change katoZ P Q * Q * ((g⁻¹ : Aˣ) : A) = P
  rw [katoZ_intertwine hP hQ]
  calc P * katoZ P Q * ((g⁻¹ : Aˣ) : A)
      = P * ((g : A) * ((g⁻¹ : Aˣ) : A)) := by noncomm_ring
    _ = P := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

end AlgebraicMurrayVonNeumann

section BanachTopologyOfIdempotents

variable {A : Type*} [NormedRing A] [CompleteSpace A]

/-- **Banach Idempotent Homotopy Theorem:** In any complete noncommutative normed ring `A`,
two idempotents with `‖P - Q‖ < 1` lie in the same conjugacy class (`IdemSim P Q`). -/
theorem idemSim_of_norm_sub_lt_one {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hlt : ‖P - Q‖ < 1) : IdemSim P Q := by
  have hsq_lt : ‖(P - Q) * (P - Q)‖ < 1 := by
    have hmul : ‖(P - Q) * (P - Q)‖ ≤ ‖P - Q‖ * ‖P - Q‖ := norm_mul_le _ _
    have h1 : ‖P - Q‖ * ‖P - Q‖ < 1 := by
      have hnn := norm_nonneg (P - Q)
      nlinarith
    exact lt_of_le_of_lt hmul h1
  exact idemSim_of_isUnit_one_sub_sq hP hQ (Units.oneSub ((P - Q) * (P - Q)) hsq_lt).isUnit

/-- **Norm separation of similarity classes:** `¬ IdemSim P Q → 1 ≤ ‖P - Q‖`. -/
theorem one_le_norm_sub_of_not_idemSim {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hneq : ¬ IdemSim P Q) : 1 ≤ ‖P - Q‖ := by
  by_contra hlt
  exact hneq (idemSim_of_norm_sub_lt_one hP hQ (not_le.mp hlt))

/-- **Norm separation of idempotent equivalence classes:** `¬ IdemEquiv P Q → 1 ≤ ‖P - Q‖`. -/
theorem one_le_norm_sub_of_not_idemEquiv {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hneq : ¬ IdemEquiv P Q) : 1 ≤ ‖P - Q‖ :=
  one_le_norm_sub_of_not_idemSim hP hQ fun hsim => hneq (hsim.to_idemEquiv hQ)

end BanachTopologyOfIdempotents

section StarProjectionUnitary

variable {A : Type*} [Ring A] [StarRing A]

theorem star_katoZ {P Q : A} (hPstar : star P = P) (hQstar : star Q = Q) :
    star (katoZ P Q) = katoZ Q P := by
  unfold katoZ
  simp only [star_add, star_mul, star_sub, star_one, hPstar, hQstar]

theorem katoZ_normal {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPstar : star P = P) (hQstar : star Q = Q) :
    star (katoZ P Q) * katoZ P Q = katoZ P Q * star (katoZ P Q) := by
  rw [star_katoZ hPstar hQstar, rev_mul_katoZ hP hQ, katoZ_mul_rev hP hQ]

/-- Polar unitary intertwiner `u = katoZ P Q * r` from a commuting self-adjoint square root
`r` of `(1 - (P - Q)²)⁻¹`. -/
theorem unitary_intertwine_of_sqrt {P Q r : A}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPstar : star P = P) (hQstar : star Q = Q)
    (hr_star : star r = r)
    (hr_sqL : r * r * (1 - (P - Q) * (P - Q)) = 1)
    (hr_commZ : r * katoZ P Q = katoZ P Q * r)
    (hr_commQ : r * Q = Q * r) :
    let u := katoZ P Q * r
    star u * u = 1 ∧ u * star u = 1 ∧ u * Q * star u = P := by
  intro u
  have hstar_u : star u = r * katoZ Q P := by
    simp only [u, star_mul, hr_star, star_katoZ hPstar hQstar]
  have hcomm_rev : katoZ Q P * r = r * katoZ Q P := by
    have h := congrArg star hr_commZ
    simpa [star_mul, hr_star, star_katoZ hPstar hQstar] using h
  have huL : star u * u = 1 := by
    rw [hstar_u]
    calc (r * katoZ Q P) * (katoZ P Q * r)
        = r * katoZ Q P * (r * katoZ P Q) := by rw [← hr_commZ]
      _ = r * (katoZ Q P * r) * katoZ P Q := by noncomm_ring
      _ = r * (r * katoZ Q P) * katoZ P Q := by rw [hcomm_rev]
      _ = (r * r) * (katoZ Q P * katoZ P Q) := by noncomm_ring
      _ = r * r * (1 - (P - Q) * (P - Q)) := by rw [rev_mul_katoZ hP hQ]
      _ = 1 := hr_sqL
  have huR : u * star u = 1 := by
    rw [hstar_u]
    calc (katoZ P Q * r) * (r * katoZ Q P)
        = (r * katoZ P Q) * (katoZ Q P * r) := by rw [hr_commZ, hcomm_rev]
      _ = r * (katoZ P Q * katoZ Q P) * r := by noncomm_ring
      _ = r * (katoZ Q P * katoZ P Q) * r := by rw [katoZ_mul_rev hP hQ, rev_mul_katoZ hP hQ]
      _ = (r * katoZ Q P) * (katoZ P Q * r) := by noncomm_ring
      _ = star u * u := by rw [hstar_u]
      _ = 1 := huL
  have hconj : u * Q * star u = P := by
    calc (katoZ P Q * r) * Q * star u
        = katoZ P Q * (r * Q) * star u := by noncomm_ring
      _ = katoZ P Q * (Q * r) * star u := by rw [hr_commQ]
      _ = (katoZ P Q * Q) * r * (r * katoZ Q P) := by rw [hstar_u]; noncomm_ring
      _ = (P * katoZ P Q) * r * (r * katoZ Q P) := by rw [katoZ_intertwine hP hQ]
      _ = P * ((katoZ P Q * r) * (r * katoZ Q P)) := by noncomm_ring
      _ = P * (u * star u) := by rw [hstar_u]
      _ = P := by rw [huR, mul_one]
  exact ⟨huL, huR, hconj⟩

end StarProjectionUnitary

section WhiteheadMatrix2

variable {A : Type*} [Ring A]

/-- Upper-triangular elementary transvection `E₁₂(x) = [[1, x], [0, 1]]` over `[Ring A]`. -/
def elem12 (x : A) : Matrix (Fin 2) (Fin 2) A := !![1, x; 0, 1]

/-- Lower-triangular elementary transvection `E₂₁(x) = [[1, 0], [x, 1]]` over `[Ring A]`. -/
def elem21 (x : A) : Matrix (Fin 2) (Fin 2) A := !![1, 0; x, 1]

/-- **Whitehead's Lemma over an Arbitrary Noncommutative Ring `A`:**
`diag(u, u⁻¹) = E₁₂(u) E₂₁(-u⁻¹) E₁₂(u) E₁₂(-1) E₂₁(1) E₁₂(-1)`. -/
theorem whitehead_diag_factor (u : Aˣ) :
    Matrix.diagonal ![(u : A), ((u⁻¹ : Aˣ) : A)] =
      elem12 (u : A) * elem21 (-((u⁻¹ : Aˣ) : A)) * elem12 (u : A) *
        elem12 (-1) * elem21 1 * elem12 (-1) := by
  have huR : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have huL : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elem12, elem21, Matrix.mul_apply, Matrix.diagonal, huR, huL]

end WhiteheadMatrix2

end InfoGeometry.NoncommTopology.NoncommKTheoryIdempotentHomotopy
