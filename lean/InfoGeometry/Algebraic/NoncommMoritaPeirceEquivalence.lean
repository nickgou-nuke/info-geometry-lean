/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

/-!
# Noncommutative Morita Contexts, Peirce Corner Rings, and Idempotent K₀-Equivalence

Formalizes genuine noncommutative Morita theory and algebraic/Murray–von Neumann equivalence
over arbitrary noncommutative rings `[Ring A]`, `[Ring B]` (without commutativity, scalar,
or diagonal assumptions):

1. **Idempotent Algebraic Equivalence (`AlgEquivIdem`) and Similarity (`SimilarIdem`):**
   - Normalization `u' = e * u * f`, `v' = f * v * e` and full equivalence-relation closure.
   - `SimilarIdem e f → AlgEquivIdem e f`.
   - **Whitehead `GL₂(A)` Lift (`whiteheadMatrix`, `whiteheadMatrix_conj`):** any algebraic
     equivalence `u * v = e`, `v * u = f` lifts explicitly to an invertible `2 × 2` matrix
     `W ∈ M₂(A)ˣ` conjugating `diag(f, 0)` to `diag(e, 0)`.
2. **Murray–von Neumann Projection Equivalence (`StarEquivProj`) over `[Ring A] [StarRing A]`:**
   - Normalization, equivalence relation, implication to `AlgEquivIdem`, and explicit
     unitary `2 × 2` matrix `U ∈ M₂(A)` conjugating `diag(q, 0)` to `diag(p, 0)`.
3. **Peirce Corner Rings `e A e` (`CornerRing`) and Noncommutative Ring Isomorphism:**
   - Full noncommutative `Ring (CornerRing e he)` instance.
   - Explicit `RingEquiv` (`CornerRing e he ≃+* CornerRing f hf`) induced by `AlgEquivIdem e f`.
4. **General Noncommutative Morita Contexts (`MoritaContext A B`) and Peirce Realization:**
   - Bimodule pairings `μ : P → Q → A` and `ν : Q → P → B` satisfying associative Morita laws,
     instantiated canonically by `(A e, e A)` connecting `A` and `CornerRing e he` with
     surjective pairing `ν ⟨e, _⟩ ⟨e, _⟩ = 1`.
-/

namespace InfoGeometry.Algebraic.NoncommMoritaPeirce

open scoped Matrix

section IdempotentEquivalence

variable {A : Type*} [Ring A]

/-- Two elements `e f : A` are algebraically (von Neumann) equivalent idempotents if both
are idempotent and there exist `u, v : A` with `u * v = e`, `v * u = f`, `e * u * f = u`,
and `f * v * e = v`. -/
def AlgEquivIdem (e f : A) : Prop :=
  e * e = e ∧ f * f = f ∧
    ∃ u v : A, u * v = e ∧ v * u = f ∧ e * u * f = u ∧ f * v * e = v

/-- Any `u, v` with `u * v = e` and `v * u = f` between idempotents normalize to an
`AlgEquivIdem` witness via `e * u * f` and `f * v * e`. -/
theorem algEquivIdem_of_uv {e f u v : A} (he : e * e = e) (hf : f * f = f)
    (huv : u * v = e) (hvu : v * u = f) : AlgEquivIdem e f := by
  refine ⟨he, hf, e * u * f, f * v * e, ?_, ?_, ?_, ?_⟩
  · calc (e * u * f) * (f * v * e)
        = e * u * (f * f) * v * e := by noncomm_ring
      _ = e * (u * f * v) * e := by rw [hf]; noncomm_ring
      _ = e * (u * (v * u) * v) * e := by rw [hvu]
      _ = e * ((u * v) * (u * v)) * e := by noncomm_ring
      _ = (e * e) * (e * e) := by rw [huv]; noncomm_ring
      _ = e := by rw [he, he]
  · calc (f * v * e) * (e * u * f)
        = f * v * (e * e) * u * f := by noncomm_ring
      _ = f * (v * e * u) * f := by rw [he]; noncomm_ring
      _ = f * (v * (u * v) * u) * f := by rw [huv]
      _ = f * ((v * u) * (v * u)) * f := by noncomm_ring
      _ = (f * f) * (f * f) := by rw [hvu]; noncomm_ring
      _ = f := by rw [hf, hf]
  · calc e * (e * u * f) * f = (e * e) * u * (f * f) := by noncomm_ring
      _ = e * u * f := by rw [he, hf]
  · calc f * (f * v * e) * e = (f * f) * v * (e * e) := by noncomm_ring
      _ = f * v * e := by rw [he, hf]

theorem algEquivIdem_refl {e : A} (he : e * e = e) : AlgEquivIdem e e :=
  ⟨he, he, e, e, he, he, by rw [he, he], by rw [he, he]⟩

theorem algEquivIdem_symm {e f : A} (h : AlgEquivIdem e f) : AlgEquivIdem f e := by
  rcases h with ⟨he, hf, u, v, huv, hvu, heuf, hfve⟩
  exact ⟨hf, he, v, u, hvu, huv, hfve, heuf⟩

theorem algEquivIdem_trans {e f g : A} (hef : AlgEquivIdem e f) (hfg : AlgEquivIdem f g) :
    AlgEquivIdem e g := by
  rcases hef with ⟨he, hf, u₁, v₁, huv₁, hvu₁, heu₁, hfv₁⟩
  rcases hfg with ⟨_, hg, u₂, v₂, huv₂, hvu₂, hfu₂, hgv₂⟩
  have hu₁f : u₁ * f = u₁ := by
    calc u₁ * f = (e * u₁ * f) * f := by rw [heu₁]
      _ = e * u₁ * (f * f) := by noncomm_ring
      _ = u₁ := by rw [hf, heu₁]
  have heu₁' : e * u₁ = u₁ := by
    calc e * u₁ = e * (e * u₁ * f) := by rw [heu₁]
      _ = (e * e) * u₁ * f := by noncomm_ring
      _ = u₁ := by rw [he, heu₁]
  have hgv₂' : g * v₂ = v₂ := by
    calc g * v₂ = g * (g * v₂ * f) := by rw [hgv₂]
      _ = (g * g) * v₂ * f := by noncomm_ring
      _ = v₂ := by rw [hg, hgv₂]
  have hv₂f : v₂ * f = v₂ := by
    calc v₂ * f = (g * v₂ * f) * f := by rw [hgv₂]
      _ = g * v₂ * (f * f) := by noncomm_ring
      _ = v₂ := by rw [hf, hgv₂]
  have hfu₂' : f * u₂ = u₂ := by
    calc f * u₂ = f * (f * u₂ * g) := by rw [hfu₂]
      _ = (f * f) * u₂ * g := by noncomm_ring
      _ = u₂ := by rw [hf, hfu₂]
  have hu₂g : u₂ * g = u₂ := by
    calc u₂ * g = (f * u₂ * g) * g := by rw [hfu₂]
      _ = f * u₂ * (g * g) := by noncomm_ring
      _ = u₂ := by rw [hg, hfu₂]
  have hfv₁' : f * v₁ = v₁ := by
    calc f * v₁ = f * (f * v₁ * e) := by rw [hfv₁]
      _ = (f * f) * v₁ * e := by noncomm_ring
      _ = v₁ := by rw [hf, hfv₁]
  have hv₁e : v₁ * e = v₁ := by
    calc v₁ * e = (f * v₁ * e) * e := by rw [hfv₁]
      _ = f * v₁ * (e * e) := by noncomm_ring
      _ = v₁ := by rw [he, hfv₁]
  refine ⟨he, hg, u₁ * u₂, v₂ * v₁, ?_, ?_, ?_, ?_⟩
  · calc (u₁ * u₂) * (v₂ * v₁) = u₁ * (u₂ * v₂) * v₁ := by noncomm_ring
      _ = (u₁ * f) * v₁ := by rw [huv₂]
      _ = u₁ * v₁ := by rw [hu₁f]
      _ = e := huv₁
  · calc (v₂ * v₁) * (u₁ * u₂) = v₂ * (v₁ * u₁) * u₂ := by noncomm_ring
      _ = (v₂ * f) * u₂ := by rw [hvu₁]
      _ = v₂ * u₂ := by rw [hv₂f]
      _ = g := hvu₂
  · calc e * (u₁ * u₂) * g = (e * u₁) * (u₂ * g) := by noncomm_ring
      _ = u₁ * u₂ := by rw [heu₁', hu₂g]
  · calc g * (v₂ * v₁) * e = (g * v₂) * (v₁ * e) := by noncomm_ring
      _ = v₂ * v₁ := by rw [hgv₂', hv₁e]

/-- Two elements `e f : A` are conjugate-similar if `u * f * u⁻¹ = e` for a unit `u : Aˣ`. -/
def SimilarIdem (e f : A) : Prop :=
  ∃ u : Aˣ, (u : A) * f * ((u⁻¹ : Aˣ) : A) = e

theorem similarIdem_refl (e : A) : SimilarIdem e e :=
  ⟨1, by simp⟩

theorem similarIdem_symm {e f : A} (h : SimilarIdem e f) : SimilarIdem f e := by
  rcases h with ⟨u, hu⟩
  refine ⟨u⁻¹, ?_⟩
  calc ((u⁻¹ : Aˣ) : A) * e * (((u⁻¹)⁻¹ : Aˣ) : A)
      = ((u⁻¹ : Aˣ) : A) * ((u : A) * f * ((u⁻¹ : Aˣ) : A)) * (u : A) := by rw [hu, inv_inv]
    _ = (((u⁻¹ : Aˣ) : A) * (u : A)) * f * (((u⁻¹ : Aˣ) : A) * (u : A)) := by noncomm_ring
    _ = f := by simp

theorem similarIdem_trans {e f g : A} (hef : SimilarIdem e f) (hfg : SimilarIdem f g) :
    SimilarIdem e g := by
  rcases hef with ⟨u₁, hu₁⟩
  rcases hfg with ⟨u₂, hu₂⟩
  refine ⟨u₁ * u₂, ?_⟩
  calc ((u₁ * u₂ : Aˣ) : A) * g * (((u₁ * u₂)⁻¹ : Aˣ) : A)
      = (u₁ : A) * ((u₂ : A) * g * ((u₂⁻¹ : Aˣ) : A)) * ((u₁⁻¹ : Aˣ) : A) := by
          simp only [Units.val_mul, mul_inv_rev]; noncomm_ring
    _ = (u₁ : A) * f * ((u₁⁻¹ : Aˣ) : A) := by rw [hu₂]
    _ = e := hu₁

theorem algEquivIdem_of_similar {e f : A} (he : e * e = e) (hf : f * f = f)
    (h : SimilarIdem e f) : AlgEquivIdem e f := by
  rcases h with ⟨u, hu⟩
  refine algEquivIdem_of_uv (u := (u : A) * f) (v := ((u⁻¹ : Aˣ) : A) * e) he hf ?_ ?_
  · calc ((u : A) * f) * (((u⁻¹ : Aˣ) : A) * e)
        = ((u : A) * f * ((u⁻¹ : Aˣ) : A)) * e := by noncomm_ring
      _ = e * e := by rw [hu]
      _ = e := he
  · calc (((u⁻¹ : Aˣ) : A) * e) * ((u : A) * f)
        = (((u⁻¹ : Aˣ) : A) * ((u : A) * f * ((u⁻¹ : Aˣ) : A))) * ((u : A) * f) := by rw [hu]
      _ = ((((u⁻¹ : Aˣ) : A) * (u : A)) * f) * ((((u⁻¹ : Aˣ) : A) * (u : A)) * f) := by
            noncomm_ring
      _ = f * f := by simp
      _ = f := hf

/-- Explicit Whitehead `GL₂(A)` unit lifting an algebraic equivalence `(u, v)` between
idempotents `e, f : A`. -/
def whiteheadMatrix {e f u v : A}
    (he : e * e = e) (hf : f * f = f)
    (huv : u * v = e) (hvu : v * u = f)
    (heuf : e * u * f = u) (hfve : f * v * e = v) :
    (Matrix (Fin 2) (Fin 2) A)ˣ where
  val := !![u, 1 - e; 1 - f, v]
  inv := !![v, 1 - f; 1 - e, u]
  val_inv := by
    have huf : u * f = u := by
      calc u * f = (e * u * f) * f := by rw [heuf]
        _ = e * u * (f * f) := by noncomm_ring
        _ = u := by rw [hf, heuf]
    have heu : e * u = u := by
      calc e * u = e * (e * u * f) := by rw [heuf]
        _ = (e * e) * u * f := by noncomm_ring
        _ = u := by rw [he, heuf]
    have hfv : f * v = v := by
      calc f * v = f * (f * v * e) := by rw [hfve]
        _ = (f * f) * v * e := by noncomm_ring
        _ = v := by rw [hf, hfve]
    have hve : v * e = v := by
      calc v * e = (f * v * e) * e := by rw [hfve]
        _ = f * v * (e * e) := by noncomm_ring
        _ = v := by rw [he, hfve]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · calc u * v + (1 - e) * (1 - e)
          = e + (1 - e - e + e * e) := by rw [huv]; noncomm_ring
        _ = 1 := by rw [he]; noncomm_ring
    · calc u * (1 - f) + (1 - e) * u
          = (u - u * f) + (u - e * u) := by noncomm_ring
        _ = 0 := by rw [huf, heu]; noncomm_ring
    · calc (1 - f) * v + v * (1 - e)
          = (v - f * v) + (v - v * e) := by noncomm_ring
        _ = 0 := by rw [hfv, hve]; noncomm_ring
    · calc (1 - f) * (1 - f) + v * u
          = (1 - f - f + f * f) + f := by rw [hvu]; noncomm_ring
        _ = 1 := by rw [hf]; noncomm_ring
  inv_val := by
    have huf : u * f = u := by
      calc u * f = (e * u * f) * f := by rw [heuf]
        _ = e * u * (f * f) := by noncomm_ring
        _ = u := by rw [hf, heuf]
    have heu : e * u = u := by
      calc e * u = e * (e * u * f) := by rw [heuf]
        _ = (e * e) * u * f := by noncomm_ring
        _ = u := by rw [he, heuf]
    have hfv : f * v = v := by
      calc f * v = f * (f * v * e) := by rw [hfve]
        _ = (f * f) * v * e := by noncomm_ring
        _ = v := by rw [hf, hfve]
    have hve : v * e = v := by
      calc v * e = (f * v * e) * e := by rw [hfve]
        _ = f * v * (e * e) := by noncomm_ring
        _ = v := by rw [he, hfve]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · calc v * u + (1 - f) * (1 - f)
          = f + (1 - f - f + f * f) := by rw [hvu]; noncomm_ring
        _ = 1 := by rw [hf]; noncomm_ring
    · calc v * (1 - e) + (1 - f) * v
          = (v - v * e) + (v - f * v) := by noncomm_ring
        _ = 0 := by rw [hve, hfv]; noncomm_ring
    · calc (1 - e) * u + u * (1 - f)
          = (u - e * u) + (u - u * f) := by noncomm_ring
        _ = 0 := by rw [heu, huf]; noncomm_ring
    · calc (1 - e) * (1 - e) + u * v
          = (1 - e - e + e * e) + e := by rw [huv]; noncomm_ring
        _ = 1 := by rw [he]; noncomm_ring

/-- Whitehead conjugation theorem: `W * diag(f, 0) * W⁻¹ = diag(e, 0)` in `M₂(A)`. -/
theorem whiteheadMatrix_conj {e f u v : A}
    (he : e * e = e) (hf : f * f = f)
    (huv : u * v = e) (hvu : v * u = f)
    (heuf : e * u * f = u) (hfve : f * v * e = v) :
    (whiteheadMatrix he hf huv hvu heuf hfve : Matrix (Fin 2) (Fin 2) A) *
        !![f, 0; 0, 0] *
        ((whiteheadMatrix he hf huv hvu heuf hfve)⁻¹ : (Matrix (Fin 2) (Fin 2) A)ˣ).val =
      !![e, 0; 0, 0] := by
  have huf : u * f = u := by
    calc u * f = (e * u * f) * f := by rw [heuf]
      _ = e * u * (f * f) := by noncomm_ring
      _ = u := by rw [hf, heuf]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [whiteheadMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · calc (u * f) * v = u * v := by rw [huf]
      _ = e := huv
  · calc (u * f) * (1 - f) = u * f - u * (f * f) := by noncomm_ring
      _ = 0 := by rw [hf, sub_self]
  · calc ((1 - f) * f) * v = (f - f * f) * v := by noncomm_ring
      _ = 0 := by rw [hf, sub_self, zero_mul]
  · calc ((1 - f) * f) * (1 - f) = (f - f * f) * (1 - f) := by noncomm_ring
      _ = 0 := by rw [hf, sub_self, zero_mul]

/-- Any algebraically equivalent idempotents `e, f : A` become conjugate in `M₂(A)`. -/
theorem similarIdem_matrix2_of_algEquivIdem {e f : A} (h : AlgEquivIdem e f) :
    SimilarIdem (!![e, 0; 0, 0] : Matrix (Fin 2) (Fin 2) A) !![f, 0; 0, 0] := by
  rcases h with ⟨he, hf, u, v, huv, hvu, heuf, hfve⟩
  exact ⟨whiteheadMatrix he hf huv hvu heuf hfve,
    whiteheadMatrix_conj he hf huv hvu heuf hfve⟩

end IdempotentEquivalence

section StarProjectionEquivalence

variable {A : Type*} [Ring A] [StarRing A]

/-- Murray–von Neumann star-equivalence of projections over any noncommutative `StarRing A`. -/
def StarEquivProj (p q : A) : Prop :=
  p * p = p ∧ q * q = q ∧ star p = p ∧ star q = q ∧
    ∃ u : A, u * star u = p ∧ star u * u = q ∧ p * u * q = u

theorem starEquivProj_of_partialIsometry {p q u : A}
    (hp : p * p = p) (hq : q * q = q)
    (hp_sa : star p = p) (hq_sa : star q = q)
    (huu : u * star u = p) (huu' : star u * u = q) :
    StarEquivProj p q := by
  refine ⟨hp, hq, hp_sa, hq_sa, p * u * q, ?_, ?_, ?_⟩
  · have hus : star (p * u * q) = star q * star u * star p := by
      simp only [star_mul]; noncomm_ring
    calc (p * u * q) * star (p * u * q)
        = (p * u * q) * (star q * star u * star p) := by rw [hus]
      _ = p * u * (q * q) * star u * p := by rw [hq_sa, hp_sa]; noncomm_ring
      _ = p * u * q * star u * p := by rw [hq]
      _ = p * (u * (star u * u) * star u) * p := by rw [← huu']; noncomm_ring
      _ = p * ((u * star u) * (u * star u)) * p := by noncomm_ring
      _ = (p * p) * (p * p) := by rw [huu]; noncomm_ring
      _ = p := by rw [hp, hp]
  · have hus : star (p * u * q) = star q * star u * star p := by
      simp only [star_mul]; noncomm_ring
    calc star (p * u * q) * (p * u * q)
        = (star q * star u * star p) * (p * u * q) := by rw [hus]
      _ = q * star u * (p * p) * u * q := by rw [hq_sa, hp_sa]; noncomm_ring
      _ = q * star u * p * u * q := by rw [hp]
      _ = q * (star u * (u * star u) * u) * q := by rw [← huu]; noncomm_ring
      _ = q * ((star u * u) * (star u * u)) * q := by noncomm_ring
      _ = (q * q) * (q * q) := by rw [huu']; noncomm_ring
      _ = q := by rw [hq, hq]
  · calc p * (p * u * q) * q = (p * p) * u * (q * q) := by noncomm_ring
      _ = p * u * q := by rw [hp, hq]

theorem starEquivProj_refl {p : A} (hp : p * p = p) (hp_star : star p = p) :
    StarEquivProj p p :=
  ⟨hp, hp, hp_star, hp_star, p, by rw [hp_star, hp], by rw [hp_star, hp], by rw [hp, hp]⟩

theorem starEquivProj_symm {p q : A} (h : StarEquivProj p q) : StarEquivProj q p := by
  rcases h with ⟨hp, hq, hp_sa, hq_sa, u, huu, huu', hpuq⟩
  refine ⟨hq, hp, hq_sa, hp_sa, star u, by rw [star_star]; exact huu',
    by rw [star_star]; exact huu, ?_⟩
  have hs := congrArg star hpuq
  simp only [star_mul, hq_sa, hp_sa] at hs
  calc q * star u * p = q * (star u * p) := by noncomm_ring
    _ = star u := by simpa [mul_assoc] using hs

theorem starEquivProj_trans {p q r : A} (hpq : StarEquivProj p q) (hqr : StarEquivProj q r) :
    StarEquivProj p r := by
  rcases hpq with ⟨hp, hq, hp_sa, hq_sa, u₁, hu₁, hv₁, hpuq₁⟩
  rcases hqr with ⟨_, hr, _, hr_sa, u₂, hu₂, hv₂, hqur₂⟩
  have uq : u₁ * q = u₁ := by
    calc u₁ * q = (p * u₁ * q) * q := by rw [hpuq₁]
      _ = p * u₁ * (q * q) := by noncomm_ring
      _ = u₁ := by rw [hq, hpuq₁]
  have pu₁ : p * u₁ = u₁ := by
    calc p * u₁ = p * (p * u₁ * q) := by rw [hpuq₁]
      _ = (p * p) * u₁ * q := by noncomm_ring
      _ = u₁ := by rw [hp, hpuq₁]
  have qv : q * u₂ = u₂ := by
    calc q * u₂ = q * (q * u₂ * r) := by rw [hqur₂]
      _ = (q * q) * u₂ * r := by noncomm_ring
      _ = u₂ := by rw [hq, hqur₂]
  have u₂r : u₂ * r = u₂ := by
    calc u₂ * r = (q * u₂ * r) * r := by rw [hqur₂]
      _ = q * u₂ * (r * r) := by noncomm_ring
      _ = u₂ := by rw [hr, hqur₂]
  refine ⟨hp, hr, hp_sa, hr_sa, u₁ * u₂, ?_, ?_, ?_⟩
  · calc (u₁ * u₂) * star (u₁ * u₂)
        = u₁ * (u₂ * star u₂) * star u₁ := by simp only [star_mul]; noncomm_ring
      _ = (u₁ * q) * star u₁ := by rw [hu₂]
      _ = p := by rw [uq, hu₁]
  · calc star (u₁ * u₂) * (u₁ * u₂)
        = star u₂ * (star u₁ * u₁) * u₂ := by simp only [star_mul]; noncomm_ring
      _ = star u₂ * (q * u₂) := by rw [hv₁]; noncomm_ring
      _ = r := by rw [qv, hv₂]
  · calc p * (u₁ * u₂) * r = (p * u₁) * (u₂ * r) := by noncomm_ring
      _ = u₁ * u₂ := by rw [pu₁, u₂r]

theorem algEquivIdem_of_starEquivProj {p q : A} (h : StarEquivProj p q) : AlgEquivIdem p q := by
  rcases h with ⟨hp, hq, hp_sa, hq_sa, u, huu, huu', hpuq⟩
  have hqvp : q * star u * p = star u := by
    have hs := congrArg star hpuq
    simp only [star_mul, hp_sa, hq_sa] at hs
    calc q * star u * p = q * (star u * p) := by noncomm_ring
      _ = star u := by simpa [mul_assoc] using hs
  exact ⟨hp, hq, u, star u, huu, huu', hpuq, hqvp⟩

/-- Explicit unitary `2 × 2` dilation matrix realizing `StarEquivProj p q` inside `M₂(A)`. -/
def unitaryProjectionMatrix (p q u : A) : Matrix (Fin 2) (Fin 2) A :=
  !![u, 1 - p; 1 - q, star u]

theorem unitaryProjectionMatrix_mul_conjTranspose {p q u : A}
    (hp : p * p = p) (hq : q * q = q)
    (hp_sa : star p = p) (hq_sa : star q = q)
    (huu : u * star u = p) (huu' : star u * u = q)
    (hpuq : p * u * q = u) :
    unitaryProjectionMatrix p q u * (unitaryProjectionMatrix p q u)ᴴ = 1 := by
  have huq : u * q = u := by
    calc u * q = (p * u * q) * q := by rw [hpuq]
      _ = p * u * (q * q) := by noncomm_ring
      _ = u := by rw [hq, hpuq]
  have hpu : p * u = u := by
    calc p * u = p * (p * u * q) := by rw [hpuq]
      _ = (p * p) * u * q := by noncomm_ring
      _ = u := by rw [hp, hpuq]
  have hqs : q * star u = star u := by
    have hs := congrArg star huq
    simpa [star_mul, hq_sa] using hs
  have hsp : star u * p = star u := by
    have hs := congrArg star hpu
    simpa [star_mul, hp_sa] using hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryProjectionMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hp_sa, hq_sa]
  · calc u * star u + (1 - p) * (1 - p) = p + (1 - p - p + p * p) := by rw [huu]; noncomm_ring
      _ = 1 := by rw [hp]; noncomm_ring
  · calc u * (1 - q) + (1 - p) * u = (u - u * q) + (u - p * u) := by noncomm_ring
      _ = 0 := by rw [huq, hpu]; noncomm_ring
  · calc (1 - q) * star u + star u * (1 - p)
        = (star u - q * star u) + (star u - star u * p) := by noncomm_ring
      _ = 0 := by rw [hqs, hsp]; noncomm_ring
  · calc (1 - q) * (1 - q) + star u * u = (1 - q - q + q * q) + q := by rw [huu']; noncomm_ring
      _ = 1 := by rw [hq]; noncomm_ring

theorem unitaryProjectionMatrix_conjTranspose_mul {p q u : A}
    (hp : p * p = p) (hq : q * q = q)
    (hp_sa : star p = p) (hq_sa : star q = q)
    (huu : u * star u = p) (huu' : star u * u = q)
    (hpuq : p * u * q = u) :
    (unitaryProjectionMatrix p q u)ᴴ * unitaryProjectionMatrix p q u = 1 := by
  have huq : u * q = u := by
    calc u * q = (p * u * q) * q := by rw [hpuq]
      _ = p * u * (q * q) := by noncomm_ring
      _ = u := by rw [hq, hpuq]
  have hpu : p * u = u := by
    calc p * u = p * (p * u * q) := by rw [hpuq]
      _ = (p * p) * u * q := by noncomm_ring
      _ = u := by rw [hp, hpuq]
  have hqs : q * star u = star u := by
    have hs := congrArg star huq
    simpa [star_mul, hq_sa] using hs
  have hsp : star u * p = star u := by
    have hs := congrArg star hpu
    simpa [star_mul, hp_sa] using hs
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryProjectionMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hp_sa, hq_sa]
  · calc star u * u + (1 - q) * (1 - q) = q + (1 - q - q + q * q) := by rw [huu']; noncomm_ring
      _ = 1 := by rw [hq]; noncomm_ring
  · calc star u * (1 - p) + (1 - q) * star u
        = (star u - star u * p) + (star u - q * star u) := by noncomm_ring
      _ = 0 := by rw [hsp, hqs]; noncomm_ring
  · calc (1 - p) * u + u * (1 - q) = (u - p * u) + (u - u * q) := by noncomm_ring
      _ = 0 := by rw [hpu, huq]; noncomm_ring
  · calc (1 - p) * (1 - p) + u * star u = (1 - p - p + p * p) + p := by rw [huu]; noncomm_ring
      _ = 1 := by rw [hp]; noncomm_ring

theorem unitaryProjectionMatrix_conj {p q u : A}
    (hq : q * q = q) (hp_sa : star p = p) (hq_sa : star q = q)
    (huu : u * star u = p) (hpuq : p * u * q = u) :
    unitaryProjectionMatrix p q u * !![q, 0; 0, 0] * (unitaryProjectionMatrix p q u)ᴴ =
      !![p, 0; 0, 0] := by
  have huq : u * q = u := by
    calc u * q = (p * u * q) * q := by rw [hpuq]
      _ = p * u * (q * q) := by noncomm_ring
      _ = u := by rw [hq, hpuq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unitaryProjectionMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hp_sa, hq_sa]
  · calc (u * q) * star u = u * star u := by rw [huq]
      _ = p := huu
  · calc (u * q) * (1 - q) = u * q - u * (q * q) := by noncomm_ring
      _ = 0 := by rw [hq, sub_self]
  · calc ((1 - q) * q) * star u = (q - q * q) * star u := by noncomm_ring
      _ = 0 := by rw [hq, sub_self, zero_mul]
  · calc ((1 - q) * q) * (1 - q) = (q - q * q) * (1 - q) := by noncomm_ring
      _ = 0 := by rw [hq, sub_self, zero_mul]

end StarProjectionEquivalence

section PeirceCornerRing

/-- Peirce corner subring `e A e` of an arbitrary noncommutative ring `A` at idempotent `e`. -/
@[ext]
structure CornerRing {A : Type*} [Ring A] (e : A) (he : e * e = e) where
  val : A
  mem : e * val * e = val

namespace CornerRing

variable {A : Type*} [Ring A] {e : A} {he : e * e = e}

lemma left_idem (x : CornerRing e he) : e * x.val = x.val := by
  calc e * x.val = e * (e * x.val * e) := by rw [x.mem]
    _ = (e * e) * x.val * e := by noncomm_ring
    _ = x.val := by rw [he, x.mem]

lemma right_idem (x : CornerRing e he) : x.val * e = x.val := by
  calc x.val * e = (e * x.val * e) * e := by rw [x.mem]
    _ = e * x.val * (e * e) := by noncomm_ring
    _ = x.val := by rw [he, x.mem]

instance : Zero (CornerRing e he) where
  zero := ⟨0, by simp⟩

instance : One (CornerRing e he) where
  one := ⟨e, by rw [he, he]⟩

instance : Add (CornerRing e he) where
  add x y := ⟨x.val + y.val, by
    calc e * (x.val + y.val) * e = e * x.val * e + e * y.val * e := by noncomm_ring
      _ = x.val + y.val := by rw [x.mem, y.mem]⟩

instance : Neg (CornerRing e he) where
  neg x := ⟨-x.val, by
    calc e * (-x.val) * e = -(e * x.val * e) := by noncomm_ring
      _ = -x.val := by rw [x.mem]⟩

instance : Sub (CornerRing e he) where
  sub x y := ⟨x.val - y.val, by
    calc e * (x.val - y.val) * e = e * x.val * e - e * y.val * e := by noncomm_ring
      _ = x.val - y.val := by rw [x.mem, y.mem]⟩

instance : Mul (CornerRing e he) where
  mul x y := ⟨x.val * y.val, by
    calc e * (x.val * y.val) * e = (e * x.val) * (y.val * e) := by noncomm_ring
      _ = x.val * y.val := by rw [x.left_idem, y.right_idem]⟩

private lemma one_val : ((1 : CornerRing e he)).val = e := rfl
private lemma zero_val : ((0 : CornerRing e he)).val = 0 := rfl
private lemma add_val (x y : CornerRing e he) : (x + y).val = x.val + y.val := rfl
private lemma neg_val (x : CornerRing e he) : (-x).val = -x.val := rfl
private lemma sub_val (x y : CornerRing e he) : (x - y).val = x.val - y.val := rfl
private lemma mul_val (x y : CornerRing e he) : (x * y).val = x.val * y.val := rfl

instance : Ring (CornerRing e he) where
  add_assoc a b c := by ext; simp [add_val, add_assoc]
  zero_add a := by ext; simp [add_val, zero_val]
  add_zero a := by ext; simp [add_val, zero_val]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; simp [add_val, neg_val, zero_val]
  add_comm a b := by ext; simp [add_val, add_comm]
  left_distrib a b c := by ext; simp [mul_val, add_val, mul_add]
  right_distrib a b c := by ext; simp [mul_val, add_val, add_mul]
  zero_mul a := by ext; simp [mul_val, zero_val]
  mul_zero a := by ext; simp [mul_val, zero_val]
  mul_assoc a b c := by ext; simp [mul_val, mul_assoc]
  one_mul a := by ext; exact a.left_idem
  mul_one a := by ext; exact a.right_idem
  sub_eq_add_neg a b := by ext; simp [sub_val, add_val, neg_val, sub_eq_add_neg]
  natCast n := ⟨(n : A) * e, by
    calc e * ((n : A) * e) * e = (e * (n : A)) * (e * e) := by noncomm_ring
      _ = ((n : A) * e) * e := by rw [(Nat.cast_commute n e).eq, he]
      _ = (n : A) * (e * e) := by noncomm_ring
      _ = (n : A) * e := by rw [he]⟩
  natCast_zero := by ext; simp [zero_val]
  natCast_succ n := by ext; simp [add_val, one_val, add_mul]
  intCast z := ⟨(z : A) * e, by
    calc e * ((z : A) * e) * e = (e * (z : A)) * (e * e) := by noncomm_ring
      _ = ((z : A) * e) * e := by rw [(Int.cast_commute z e).eq, he]
      _ = (z : A) * (e * e) := by noncomm_ring
      _ = (z : A) * e := by rw [he]⟩
  intCast_ofNat n := by
    ext
    change ((n : ℤ) : A) * e = ((n : A) * e)
    rw [Int.cast_natCast]
  intCast_negSucc n := by
    ext
    change ((Int.negSucc n : ℤ) : A) * e = -(((n + 1 : ℕ) : A) * e)
    rw [Int.cast_negSucc]
    push_cast
    noncomm_ring

/-- Explicit noncommutative ring isomorphism `e A e ≃+* f A f` induced by an
`AlgEquivIdem` witness `(u, v)`. -/
def cornerRingEquivOfUV {f : A} (hf : f * f = f) {u v : A}
    (huv : u * v = e) (hvu : v * u = f)
    (heuf : e * u * f = u) (hfve : f * v * e = v) :
    CornerRing e he ≃+* CornerRing f hf where
  toFun x := ⟨v * x.val * u, by
    calc f * (v * x.val * u) * f = (f * v) * x.val * (u * f) := by noncomm_ring
      _ = (f * (f * v * e)) * x.val * ((e * u * f) * f) := by rw [hfve, heuf]
      _ = ((f * f) * v * e) * x.val * (e * u * (f * f)) := by noncomm_ring
      _ = v * x.val * u := by rw [hf, hfve, heuf]⟩
  invFun y := ⟨u * y.val * v, by
    calc e * (u * y.val * v) * e = (e * u) * y.val * (v * e) := by noncomm_ring
      _ = (e * (e * u * f)) * y.val * ((f * v * e) * e) := by rw [heuf, hfve]
      _ = ((e * e) * u * f) * y.val * (f * v * (e * e)) := by noncomm_ring
      _ = u * y.val * v := by rw [he, heuf, hfve]⟩
  left_inv x := by
    ext
    dsimp only
    calc u * (v * x.val * u) * v = (u * v) * x.val * (u * v) := by noncomm_ring
      _ = e * x.val * e := by rw [huv]
      _ = x.val := x.mem
  right_inv y := by
    ext
    dsimp only
    calc v * (u * y.val * v) * u = (v * u) * y.val * (v * u) := by noncomm_ring
      _ = f * y.val * f := by rw [hvu]
      _ = y.val := y.mem
  map_mul' x₁ x₂ := by
    ext
    dsimp only [mul_val]
    calc v * (x₁.val * x₂.val) * u
        = v * (x₁.val * e * x₂.val) * u := by rw [x₁.right_idem]
      _ = v * (x₁.val * (u * v) * x₂.val) * u := by rw [huv]
      _ = (v * x₁.val * u) * (v * x₂.val * u) := by noncomm_ring
  map_add' x₁ x₂ := by
    ext
    dsimp only [add_val]
    noncomm_ring

theorem cornerRingEquiv_nonempty_of_algEquivIdem {f : A} (hf : f * f = f)
    (h : AlgEquivIdem e f) : Nonempty (CornerRing e he ≃+* CornerRing f hf) := by
  rcases h with ⟨_, _, u, v, huv, hvu, heuf, hfve⟩
  exact ⟨cornerRingEquivOfUV hf huv hvu heuf hfve⟩

end CornerRing

end PeirceCornerRing

section MoritaContextSection

/-- A general noncommutative Morita context `(A, B, P, Q, μ, ν)` relating arbitrary
noncommutative rings `A` and `B` via bimodules `P` (`A`-`B`) and `Q` (`B`-`A`) and
associative Morita pairings `μ : P → Q → A`, `ν : Q → P → B`. -/
structure MoritaContext (A B : Type*) [Ring A] [Ring B] where
  P : Type*
  Q : Type*
  [P_add : AddCommGroup P]
  [Q_add : AddCommGroup Q]
  lsmulA : A → P → P
  rsmulB : P → B → P
  lsmulB : B → Q → Q
  rsmulA : Q → A → Q
  μ : P → Q → A
  ν : Q → P → B
  lsmulA_one : ∀ p : P, lsmulA 1 p = p
  lsmulA_mul : ∀ a₁ a₂ : A, ∀ p : P, lsmulA (a₁ * a₂) p = lsmulA a₁ (lsmulA a₂ p)
  lsmulA_add_left : ∀ a₁ a₂ : A, ∀ p : P, lsmulA (a₁ + a₂) p = lsmulA a₁ p + lsmulA a₂ p
  lsmulA_add_right : ∀ a : A, ∀ p₁ p₂ : P, lsmulA a (p₁ + p₂) = lsmulA a p₁ + lsmulA a p₂
  rsmulB_one : ∀ p : P, rsmulB p 1 = p
  rsmulB_mul : ∀ p : P, ∀ b₁ b₂ : B, rsmulB p (b₁ * b₂) = rsmulB (rsmulB p b₁) b₂
  bimodP_assoc : ∀ a : A, ∀ p : P, ∀ b : B, rsmulB (lsmulA a p) b = lsmulA a (rsmulB p b)
  lsmulB_one : ∀ q : Q, lsmulB 1 q = q
  lsmulB_mul : ∀ b₁ b₂ : B, ∀ q : Q, lsmulB (b₁ * b₂) q = lsmulB b₁ (lsmulB b₂ q)
  rsmulA_one : ∀ q : Q, rsmulA q 1 = q
  rsmulA_mul : ∀ q : Q, ∀ a₁ a₂ : A, rsmulA q (a₁ * a₂) = rsmulA (rsmulA q a₁) a₂
  bimodQ_assoc : ∀ b : B, ∀ q : Q, ∀ a : A, rsmulA (lsmulB b q) a = lsmulB b (rsmulA q a)
  μ_add_left : ∀ p₁ p₂ : P, ∀ q : Q, μ (p₁ + p₂) q = μ p₁ q + μ p₂ q
  μ_add_right : ∀ p : P, ∀ q₁ q₂ : Q, μ p (q₁ + q₂) = μ p q₁ + μ p q₂
  μ_lsmulA : ∀ a : A, ∀ p : P, ∀ q : Q, μ (lsmulA a p) q = a * μ p q
  μ_rsmulB : ∀ p : P, ∀ b : B, ∀ q : Q, μ (rsmulB p b) q = μ p (lsmulB b q)
  μ_rsmulA : ∀ p : P, ∀ q : Q, ∀ a : A, μ p (rsmulA q a) = μ p q * a
  ν_add_left : ∀ q₁ q₂ : Q, ∀ p : P, ν (q₁ + q₂) p = ν q₁ p + ν q₂ p
  ν_add_right : ∀ q : Q, ∀ p₁ p₂ : P, ν q (p₁ + p₂) = ν q p₁ + ν q p₂
  ν_lsmulB : ∀ b : B, ∀ q : Q, ∀ p : P, ν (lsmulB b q) p = b * ν q p
  ν_rsmulA : ∀ q : Q, ∀ a : A, ∀ p : P, ν (rsmulA q a) p = ν q (lsmulA a p)
  ν_rsmulB : ∀ q : Q, ∀ p : P, ∀ b : B, ν q (rsmulB p b) = ν q p * b
  assoc_P : ∀ p : P, ∀ q : Q, ∀ p' : P, lsmulA (μ p q) p' = rsmulB p (ν q p')
  assoc_Q : ∀ q : Q, ∀ p : P, ∀ q' : Q, lsmulB (ν q p) q' = rsmulA q (μ p q')

attribute [instance] MoritaContext.P_add MoritaContext.Q_add

/-- Peirce left bimodule `A e`. -/
@[ext]
structure LeftPeirceMod {A : Type*} [Ring A] (e : A) where
  val : A
  mem : val * e = val

/-- Peirce right bimodule `e A`. -/
@[ext]
structure RightPeirceMod {A : Type*} [Ring A] (e : A) where
  val : A
  mem : e * val = val

section PeirceModInstances

variable {A : Type*} [Ring A] {e : A}

instance : Zero (LeftPeirceMod e) := ⟨⟨0, by simp⟩⟩
instance : Add (LeftPeirceMod e) := ⟨fun x y => ⟨x.val + y.val, by simp [add_mul, x.mem, y.mem]⟩⟩
instance : Neg (LeftPeirceMod e) := ⟨fun x => ⟨-x.val, by simp [neg_mul, x.mem]⟩⟩
instance : Sub (LeftPeirceMod e) := ⟨fun x y => ⟨x.val - y.val, by simp [sub_mul, x.mem, y.mem]⟩⟩

instance : AddCommGroup (LeftPeirceMod e) where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  add_comm a b := by ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val

instance : Zero (RightPeirceMod e) := ⟨⟨0, by simp⟩⟩
instance : Add (RightPeirceMod e) := ⟨fun x y => ⟨x.val + y.val, by simp [mul_add, x.mem, y.mem]⟩⟩
instance : Neg (RightPeirceMod e) := ⟨fun x => ⟨-x.val, by simp [mul_neg, x.mem]⟩⟩
instance : Sub (RightPeirceMod e) := ⟨fun x y => ⟨x.val - y.val, by simp [mul_sub, x.mem, y.mem]⟩⟩

instance : AddCommGroup (RightPeirceMod e) where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  add_comm a b := by ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val

end PeirceModInstances

/-- Canonical noncommutative Peirce Morita context connecting `A` and its corner ring `e A e`. -/
def peirceMoritaContext {A : Type*} [Ring A] (e : A) (he : e * e = e) :
    MoritaContext A (CornerRing e he) where
  P := LeftPeirceMod e
  Q := RightPeirceMod e
  lsmulA a p := ⟨a * p.val, by simp [mul_assoc, p.mem]⟩
  rsmulB p b := ⟨p.val * b.val, by
    calc (p.val * b.val) * e = p.val * (b.val * e) := by noncomm_ring
      _ = p.val * b.val := by rw [b.right_idem]⟩
  lsmulB b q := ⟨b.val * q.val, by
    calc e * (b.val * q.val) = (e * b.val) * q.val := by noncomm_ring
      _ = b.val * q.val := by rw [b.left_idem]⟩
  rsmulA q a := ⟨q.val * a, by simp [← mul_assoc, q.mem]⟩
  μ p q := p.val * q.val
  ν q p := ⟨q.val * p.val, by
    calc e * (q.val * p.val) * e = (e * q.val) * (p.val * e) := by noncomm_ring
      _ = q.val * p.val := by rw [q.mem, p.mem]⟩
  lsmulA_one p := by ext; exact one_mul p.val
  lsmulA_mul a₁ a₂ p := by ext; exact mul_assoc a₁ a₂ p.val
  lsmulA_add_left a₁ a₂ p := by ext; exact add_mul a₁ a₂ p.val
  lsmulA_add_right a p₁ p₂ := by ext; exact mul_add a p₁.val p₂.val
  rsmulB_one p := by ext; exact p.mem
  rsmulB_mul p b₁ b₂ := by ext; exact (mul_assoc p.val b₁.val b₂.val).symm
  bimodP_assoc a p b := by ext; exact mul_assoc a p.val b.val
  lsmulB_one q := by ext; exact q.mem
  lsmulB_mul b₁ b₂ q := by ext; exact mul_assoc b₁.val b₂.val q.val
  rsmulA_one q := by ext; exact mul_one q.val
  rsmulA_mul q a₁ a₂ := by ext; exact (mul_assoc q.val a₁ a₂).symm
  bimodQ_assoc b q a := by ext; exact mul_assoc b.val q.val a
  μ_add_left p₁ p₂ q := add_mul p₁.val p₂.val q.val
  μ_add_right p q₁ q₂ := mul_add p.val q₁.val q₂.val
  μ_lsmulA a p q := mul_assoc a p.val q.val
  μ_rsmulB p b q := mul_assoc p.val b.val q.val
  μ_rsmulA p q a := (mul_assoc p.val q.val a).symm
  ν_add_left q₁ q₂ p := by ext; exact add_mul q₁.val q₂.val p.val
  ν_add_right q p₁ p₂ := by ext; exact mul_add q.val p₁.val p₂.val
  ν_lsmulB b q p := by ext; exact mul_assoc b.val q.val p.val
  ν_rsmulA q a p := by ext; exact mul_assoc q.val a p.val
  ν_rsmulB q p b := by ext; exact (mul_assoc q.val p.val b.val).symm
  assoc_P p q p' := by ext; exact mul_assoc p.val q.val p'.val
  assoc_Q q p q' := by ext; exact mul_assoc q.val p.val q'.val

theorem peirceMoritaContext_nu_one {A : Type*} [Ring A] (e : A) (he : e * e = e) :
    (peirceMoritaContext e he).ν ⟨e, he⟩ ⟨e, he⟩ = 1 := by
  ext
  exact he

/-- Every element of `CornerRing e he` is in the image of `ν` (corner-side Morita surjectivity). -/
theorem peirceMoritaContext_nu_surjective {A : Type*} [Ring A] (e : A) (he : e * e = e)
    (b : CornerRing e he) :
    ∃ (q : (peirceMoritaContext e he).Q) (p : (peirceMoritaContext e he).P),
      (peirceMoritaContext e he).ν q p = b := by
  refine ⟨⟨b.val, b.left_idem⟩, ⟨e, he⟩, ?_⟩
  ext
  exact b.right_idem

/-- A two-sided idempotent generating `A` makes `μ` surjective as well (`Full` Morita equivalence). -/
theorem peirceMoritaContext_mu_of_unit_decomp {A : Type*} [Ring A] (e : A) (he : e * e = e)
    (hfull : ∃ x y : A, x * e * y = 1) :
    ∀ a : A, ∃ (p : (peirceMoritaContext e he).P) (q : (peirceMoritaContext e he).Q),
      (peirceMoritaContext e he).μ p q = a := by
  rcases hfull with ⟨x, y, hxy⟩
  intro a
  refine ⟨⟨a * x * e, by calc (a * x * e) * e = a * x * (e * e) := by noncomm_ring
    _ = a * x * e := by rw [he]⟩,
    ⟨e * y, by calc e * (e * y) = (e * e) * y := by noncomm_ring
      _ = e * y := by rw [he]⟩, ?_⟩
  dsimp [peirceMoritaContext]
  calc (a * x * e) * (e * y) = a * (x * (e * e) * y) := by noncomm_ring
    _ = a * (x * e * y) := by rw [he]
    _ = a := by rw [hxy, mul_one]

end MoritaContextSection

end InfoGeometry.Algebraic.NoncommMoritaPeirce
