/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle

/--
Characteristic-free algebraic Schatten-Peirce triple `(P, I₂, I₁, τ)` over any `[Ring A]`:
- `I₂` (Hilbert–Schmidt analog) and `I₁` (trace-class analog) are two-sided additive ideals
  satisfying `I₂ · I₂ ⊆ I₁`;
- `τ : A →+ R` satisfies trace cyclicity `τ (a * k) = τ (k * a)` **only** for `k ∈ I₁`
  (allowing `P ∉ I₁` as in infinite-dimensional `Gr_res(H)`!).
-/
structure SchattenPeirceData (A R : Type*) [Ring A] [AddCommGroup R] where
  P : A
  idem : P * P = P
  I1 : AddSubgroup A
  I2 : AddSubgroup A
  I1_mul_left : ∀ (a : A) {k : A}, k ∈ I1 → a * k ∈ I1
  I1_mul_right : ∀ {k : A} (a : A), k ∈ I1 → k * a ∈ I1
  I2_mul_left : ∀ (a : A) {u : A}, u ∈ I2 → a * u ∈ I2
  I2_mul_right : ∀ {u : A} (a : A), u ∈ I2 → u * a ∈ I2
  I2_mul_I2 : ∀ {u v : A}, u ∈ I2 → v ∈ I2 → u * v ∈ I1
  τ : A →+ R
  τ_comm_I1 : ∀ (a : A) {k : A}, k ∈ I1 → τ (a * k) = τ (k * a)

namespace SchattenPeirceData

variable {A R : Type*} [Ring A] [AddCommGroup R] (S : SchattenPeirceData A R)

/-- Complementary projection `Q := 1 - P`. -/
def Q : A := 1 - S.P

lemma Q_idem : S.Q * S.Q = S.Q := by
  unfold Q
  calc (1 - S.P) * (1 - S.P) = 1 - S.P - S.P + S.P * S.P := by noncomm_ring
    _ = 1 - S.P := by rw [S.idem]; noncomm_ring

lemma P_sq_add_Q_sq : S.P * S.P + S.Q * S.Q = 1 := by
  rw [S.idem, S.Q_idem]; unfold Q; noncomm_ring

/-- Restricted Lie algebra predicate `g_res(P, I₂) := {x ∈ A | [P, x] ∈ I₂}`. -/
def inGRes (x : A) : Prop := S.P * x - x * S.P ∈ S.I2

/-- **1. Lie-Subring Closure:** `g_res(P, I₂)` is closed under `[x, y] = x*y - y*x`. -/
theorem inGRes_lie {x y : A} (hx : S.inGRes x) (hy : S.inGRes y) :
    S.inGRes (x * y - y * x) := by
  unfold inGRes at *
  have hid : S.P * (x * y - y * x) - (x * y - y * x) * S.P =
      ((S.P * x - x * S.P) * y - y * (S.P * x - x * S.P)) +
      (x * (S.P * y - y * S.P) - (S.P * y - y * S.P) * x) := by noncomm_ring
  rw [hid]
  exact S.I2.add_mem
    (S.I2.sub_mem (S.I2_mul_right y hx) (S.I2_mul_left y hx))
    (S.I2.sub_mem (S.I2_mul_left x hy) (S.I2_mul_right x hy))

lemma pxq_mem_I2 {x : A} (hx : S.inGRes x) : S.P * x * S.Q ∈ S.I2 := by
  have heq : S.P * x * S.Q = S.P * (S.P * x - x * S.P) := by
    unfold Q
    calc S.P * x * (1 - S.P) = (S.P * S.P) * x - S.P * x * S.P := by rw [S.idem]; noncomm_ring
      _ = S.P * (S.P * x - x * S.P) := by noncomm_ring
  rw [heq]; exact S.I2_mul_left S.P hx

lemma qxp_mem_I2 {x : A} (hx : S.inGRes x) : S.Q * x * S.P ∈ S.I2 := by
  have heq : S.Q * x * S.P = -((S.P * x - x * S.P) * S.P) := by
    unfold Q
    calc (1 - S.P) * x * S.P = x * (S.P * S.P) - S.P * x * S.P := by rw [S.idem]; noncomm_ring
      _ = -((S.P * x - x * S.P) * S.P) := by noncomm_ring
  rw [heq]; exact S.I2.neg_mem (S.I2_mul_right S.P hx)

/--
**Characteristic-Free Japanese / Segal–Wilson Schwinger 2-Cocycle:**
`ω_P(x, y) := τ((P x Q)(Q y P)) - τ((P y Q)(Q x P))` (requires **zero `1/2`**, valid in char 2!).
-/
def schwingerCocycle (x y : A) : R :=
  S.τ ((S.P * x * S.Q) * (S.Q * y * S.P)) - S.τ ((S.P * y * S.Q) * (S.Q * x * S.P))

theorem schwingerCocycle_self (x : A) : S.schwingerCocycle x x = 0 := sub_self _

theorem schwingerCocycle_skew (x y : A) :
    S.schwingerCocycle x y = -S.schwingerCocycle y x := by
  unfold schwingerCocycle; abel

/-- Equivalence with the `Z_P`-graded commutator trace `-τ((2 P - 1) [P, x] [P, y])`
whenever `τ` is cyclic on `I₂ × I₂`. -/
theorem schwingerCocycle_eq_neg_Z_comm
    (hτ2 : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τ (u * v) = S.τ (v * u))
    {x y : A} (hx : S.inGRes x) (hy : S.inGRes y) :
    S.schwingerCocycle x y =
      S.τ (-((2 * S.P - 1) * (S.P * x - x * S.P) * (S.P * y - y * S.P))) := by
  have hPQ : S.P * S.Q = 0 := by
    unfold Q; calc S.P * (1 - S.P) = S.P - S.P * S.P := by noncomm_ring
      _ = 0 := by rw [S.idem, sub_self]
  have hQP : S.Q * S.P = 0 := by
    unfold Q; calc (1 - S.P) * S.P = S.P - S.P * S.P := by noncomm_ring
      _ = 0 := by rw [S.idem, sub_self]
  have hcomm : ∀ z : A, S.P * z - z * S.P = S.P * z * S.Q - S.Q * z * S.P := by
    intro z; unfold Q; noncomm_ring
  have hprod : -((2 * S.P - 1) * (S.P * x - x * S.P) * (S.P * y - y * S.P)) =
      (S.P * x * S.Q) * (S.Q * y * S.P) - (S.Q * x * S.P) * (S.P * y * S.Q) := by
    rw [hcomm x, hcomm y, two_mul S.P]
    calc
      -((S.P + S.P - 1) * (S.P * x * S.Q - S.Q * x * S.P) * (S.P * y * S.Q - S.Q * y * S.P))
          = (S.P - S.Q) * ((S.P * x * S.Q) * (S.Q * y * S.P) +
              (S.Q * x * S.P) * (S.P * y * S.Q) -
              (S.P * x * S.Q) * (S.P * y * S.Q) -
              (S.Q * x * S.P) * (S.Q * y * S.P)) := by
                unfold Q; noncomm_ring
      _ = ((S.P * S.P) * x * S.Q * (S.Q * y * S.P) -
              (S.Q * S.P) * x * S.Q * (S.Q * y * S.P)) +
            ((S.P * S.Q) * x * S.P * (S.P * y * S.Q) -
              (S.Q * S.Q) * x * S.P * (S.P * y * S.Q)) -
            (S.P - S.Q) * (S.P * x * (S.Q * S.P) * y * S.Q) -
            (S.P - S.Q) * (S.Q * x * (S.P * S.Q) * y * S.P) := by noncomm_ring
      _ = (S.P * x * S.Q) * (S.Q * y * S.P) - (S.Q * x * S.P) * (S.P * y * S.Q) := by
            rw [S.idem, S.Q_idem, hPQ, hQP]; noncomm_ring
  rw [hprod, map_sub, hτ2 (S.qxp_mem_I2 hx) (S.pxq_mem_I2 hy)]
  rfl

private lemma expand_term {x y z : A} (hy : S.inGRes y) (hz : S.inGRes z)
    (hx : S.inGRes x) :
    S.schwingerCocycle (x * y - y * x) z =
      S.τ (((S.P * y * S.Q) * (S.Q * z * S.P)) * (S.P * x * S.P)) +
      S.τ ((S.P * x * S.Q) * ((S.Q * y * S.Q) * (S.Q * z * S.P))) -
      S.τ (((S.P * x * S.Q) * (S.Q * z * S.P)) * (S.P * y * S.P)) -
      S.τ ((S.P * y * S.Q) * ((S.Q * x * S.Q) * (S.Q * z * S.P))) -
      S.τ ((S.P * z * S.Q) * ((S.Q * x * S.P) * (S.P * y * S.P))) -
      S.τ ((S.P * z * S.Q) * ((S.Q * x * S.Q) * (S.Q * y * S.P))) +
      S.τ ((S.P * z * S.Q) * ((S.Q * y * S.P) * (S.P * x * S.P))) +
      S.τ ((S.P * z * S.Q) * ((S.Q * y * S.Q) * (S.Q * x * S.P))) := by
  have h1 := S.P_sq_add_Q_sq
  have hL : (S.P * (x * y - y * x) * S.Q) * (S.Q * z * S.P) =
      (S.P * x * S.P) * ((S.P * y * S.Q) * (S.Q * z * S.P)) +
      (S.P * x * S.Q) * ((S.Q * y * S.Q) * (S.Q * z * S.P)) -
      (S.P * y * S.P) * ((S.P * x * S.Q) * (S.Q * z * S.P)) -
      (S.P * y * S.Q) * ((S.Q * x * S.Q) * (S.Q * z * S.P)) := by
    calc (S.P * (x * y - y * x) * S.Q) * (S.Q * z * S.P)
        = (S.P * (x * 1 * y - y * 1 * x) * S.Q) * (S.Q * z * S.P) := by noncomm_ring
      _ = (S.P * (x * (S.P * S.P + S.Q * S.Q) * y -
            y * (S.P * S.P + S.Q * S.Q) * x) * S.Q) * (S.Q * z * S.P) := by rw [h1]
      _ = (S.P * x * S.P) * ((S.P * y * S.Q) * (S.Q * z * S.P)) +
          (S.P * x * S.Q) * ((S.Q * y * S.Q) * (S.Q * z * S.P)) -
          (S.P * y * S.P) * ((S.P * x * S.Q) * (S.Q * z * S.P)) -
          (S.P * y * S.Q) * ((S.Q * x * S.Q) * (S.Q * z * S.P)) := by noncomm_ring
  have hR : (S.P * z * S.Q) * (S.Q * (x * y - y * x) * S.P) =
      (S.P * z * S.Q) * ((S.Q * x * S.P) * (S.P * y * S.P)) +
      (S.P * z * S.Q) * ((S.Q * x * S.Q) * (S.Q * y * S.P)) -
      (S.P * z * S.Q) * ((S.Q * y * S.P) * (S.P * x * S.P)) -
      (S.P * z * S.Q) * ((S.Q * y * S.Q) * (S.Q * x * S.P)) := by
    calc (S.P * z * S.Q) * (S.Q * (x * y - y * x) * S.P)
        = (S.P * z * S.Q) * (S.Q * (x * 1 * y - y * 1 * x) * S.P) := by noncomm_ring
      _ = (S.P * z * S.Q) * (S.Q * (x * (S.P * S.P + S.Q * S.Q) * y -
            y * (S.P * S.P + S.Q * S.Q) * x) * S.P) := by rw [h1]
      _ = (S.P * z * S.Q) * ((S.Q * x * S.P) * (S.P * y * S.P)) +
          (S.P * z * S.Q) * ((S.Q * x * S.Q) * (S.Q * y * S.P)) -
          (S.P * z * S.Q) * ((S.Q * y * S.P) * (S.P * x * S.P)) -
          (S.P * z * S.Q) * ((S.Q * y * S.Q) * (S.Q * x * S.P)) := by noncomm_ring
  unfold schwingerCocycle
  rw [hL, hR, map_sub, map_sub, map_add, map_sub, map_sub, map_add]
  have hyz1 : (S.P * y * S.Q) * (S.Q * z * S.P) ∈ S.I1 :=
    S.I2_mul_I2 (S.pxq_mem_I2 hy) (S.qxp_mem_I2 hz)
  have hxz1 : (S.P * x * S.Q) * (S.Q * z * S.P) ∈ S.I1 :=
    S.I2_mul_I2 (S.pxq_mem_I2 hx) (S.qxp_mem_I2 hz)
  rw [S.τ_comm_I1 (S.P * x * S.P) hyz1, S.τ_comm_I1 (S.P * y * S.P) hxz1]
  abel

/-- **2. Chevalley–Eilenberg Jacobi 2-Cocycle Theorem on `g_res(P, I₂)`:** -/
theorem schwingerCocycle_jacobi {x y z : A}
    (hx : S.inGRes x) (hy : S.inGRes y) (hz : S.inGRes z) :
    S.schwingerCocycle (x * y - y * x) z +
      S.schwingerCocycle (y * z - z * y) x +
      S.schwingerCocycle (z * x - x * z) y = 0 := by
  rw [S.expand_term hy hz hx, S.expand_term hz hx hy, S.expand_term hx hy hz]
  simp only [mul_assoc]
  abel

/-- **3. Finite-Rank Coboundary Collapse (`P ∈ I₁ ⟹ ω_P(x,y) = τ(P [x,y])`):** -/
theorem schwingerCocycle_eq_coboundary_of_P_mem_I1 (hP1 : S.P ∈ S.I1) (x y : A) :
    S.schwingerCocycle x y = S.τ (S.P * (x * y - y * x)) := by
  have hPxP_y : S.τ ((S.P * x * S.P) * (S.P * y * S.P)) =
      S.τ ((S.P * y * S.P) * (S.P * x * S.P)) :=
    S.τ_comm_I1 (S.P * x * S.P) (S.I1_mul_right S.P (S.I1_mul_right y hP1))
  have hterm : ∀ u v : A, S.P * (u * v) =
      (S.P * u * S.P) * (S.P * v * S.P) + (S.P * u * S.Q) * (S.Q * v * S.P) +
        S.P * (u * v) * S.Q := by
    intro u v
    have hPQ_add : S.P + S.Q = 1 := by unfold Q; abel
    calc S.P * (u * v)
        = S.P * (u * v) * 1 := by noncomm_ring
      _ = S.P * (u * v) * (S.P + S.Q) := by rw [hPQ_add]
      _ = S.P * (u * 1 * v) * S.P + S.P * (u * v) * S.Q := by noncomm_ring
      _ = S.P * (u * (S.P + S.Q) * v) * S.P + S.P * (u * v) * S.Q := by rw [hPQ_add]
      _ = S.P * u * (S.P * S.P) * v * S.P + S.P * u * (S.Q * S.Q) * v * S.P +
            S.P * (u * v) * S.Q := by
            rw [S.idem, S.Q_idem]; noncomm_ring
      _ = (S.P * u * S.P) * (S.P * v * S.P) + (S.P * u * S.Q) * (S.Q * v * S.P) +
            S.P * (u * v) * S.Q := by noncomm_ring
  have hsplit : S.P * (x * y - y * x) =
      ((S.P * x * S.P) * (S.P * y * S.P) + (S.P * x * S.Q) * (S.Q * y * S.P) +
        S.P * (x * y) * S.Q) -
      ((S.P * y * S.P) * (S.P * x * S.P) + (S.P * y * S.Q) * (S.Q * x * S.P) +
        S.P * (y * x) * S.Q) := by
    calc S.P * (x * y - y * x)
        = S.P * (x * y) - S.P * (y * x) := by noncomm_ring
      _ = ((S.P * x * S.P) * (S.P * y * S.P) + (S.P * x * S.Q) * (S.Q * y * S.P) +
            S.P * (x * y) * S.Q) -
          ((S.P * y * S.P) * (S.P * x * S.P) + (S.P * y * S.Q) * (S.Q * x * S.P) +
            S.P * (y * x) * S.Q) := by conv_lhs => rw [hterm x y, hterm y x]
  have hkill : ∀ w : A, S.τ (S.P * w * S.Q) = 0 := by
    intro w
    have hQP : S.Q * S.P = 0 := by
      unfold Q; calc (1 - S.P) * S.P = S.P - S.P * S.P := by noncomm_ring
        _ = 0 := by rw [S.idem, sub_self]
    have hk : S.P * w ∈ S.I1 := S.I1_mul_right w hP1
    have hcomm := S.τ_comm_I1 S.Q hk
    have hmul : (S.P * w) * S.Q = S.P * w * S.Q := rfl
    rw [← hmul, ← hcomm, ← mul_assoc, hQP, zero_mul, map_zero]
  rw [hsplit, map_sub, map_add, map_add, map_add, map_add, hkill (x * y), hkill (y * x),
      hPxP_y]
  unfold schwingerCocycle; abel

/-- **4. Infinite-Dimensional Non-Cobounding Theorem (`[u, v] = 0 ∧ ω_P(u, v) ≠ 0 ⟹ [ω_P] ≠ 0`):** -/
theorem schwingerCocycle_not_coboundary_of_commute {u v : A}
    (hu : S.inGRes u) (hv : S.inGRes v)
    (hcomm : u * v = v * u) (hne : S.schwingerCocycle u v ≠ 0) :
    ¬ ∃ f : A →+ R, ∀ x y : A, S.inGRes x → S.inGRes y →
      S.schwingerCocycle x y = -f (x * y - y * x) := by
  rintro ⟨f, hf⟩
  have hval := hf u v hu hv
  have hsub : u * v - v * u = 0 := sub_eq_zero.mpr hcomm
  rw [hsub, map_zero, neg_zero] at hval
  exact hne hval

section CentralExtensionBracket

/-- Restricted Lie algebra carrier `g_res(P, I₂)` bundled as a subtype. -/
abbrev GRes := {x : A // S.inGRes x}

/-- Central-extension Lie bracket on `g_res(P, I₂) × R` twisted by `ω_P`:
`[(x, α), (y, β)] := ([x, y], ω_P(x, y))`. -/
def glResBracket (a b : S.GRes × R) : S.GRes × R :=
  (⟨a.1.1 * b.1.1 - b.1.1 * a.1.1, S.inGRes_lie a.1.2 b.1.2⟩,
    S.schwingerCocycle a.1.1 b.1.1)

theorem glResBracket_self (a : S.GRes × R) : S.glResBracket a a = (⟨0, by
    simpa only [sub_self] using S.inGRes_lie a.1.2 a.1.2⟩, 0) := by
  ext
  · simp only [glResBracket, sub_self]
  · simp only [glResBracket, schwingerCocycle_self]

theorem glResBracket_skew (a b : S.GRes × R) :
    (S.glResBracket a b).1.1 = -(S.glResBracket b a).1.1 ∧
      (S.glResBracket a b).2 = -(S.glResBracket b a).2 := by
  refine ⟨?_, S.schwingerCocycle_skew a.1.1 b.1.1⟩
  dsimp only [glResBracket]
  abel

theorem glResBracket_jacobi (a b c : S.GRes × R) :
    ((S.glResBracket (S.glResBracket a b) c).1.1 +
        (S.glResBracket (S.glResBracket b c) a).1.1 +
        (S.glResBracket (S.glResBracket c a) b).1.1 = 0) ∧
      ((S.glResBracket (S.glResBracket a b) c).2 +
        (S.glResBracket (S.glResBracket b c) a).2 +
        (S.glResBracket (S.glResBracket c a) b).2 = 0) := by
  constructor
  · dsimp only [glResBracket]
    noncomm_ring
  · exact S.schwingerCocycle_jacobi a.1.2 b.1.2 c.1.2

end CentralExtensionBracket

end SchattenPeirceData

section FiniteMatrixInstance

/-- Finite-dimensional `M_n(k)` instantiation of `SchattenPeirceData` with total ideals
`I₁ = I₂ = ⊤` and `τ = Matrix.trace`, collapsing `ω_P` to PR #532's KKS coboundary `tr(P [A, B])`. -/
def matrixSchattenPeirceData {n : Type*} [Fintype n] [DecidableEq n]
    {k : Type*} [CommRing k] (P : Matrix n n k) (hP : P * P = P) :
    SchattenPeirceData (Matrix n n k) k where
  P := P
  idem := hP
  I1 := ⊤
  I2 := ⊤
  I1_mul_left _ := fun _ => AddSubgroup.mem_top _
  I1_mul_right _ := fun _ => AddSubgroup.mem_top _
  I2_mul_left _ := fun _ => AddSubgroup.mem_top _
  I2_mul_right _ := fun _ => AddSubgroup.mem_top _
  I2_mul_I2 := fun _ _ => AddSubgroup.mem_top _
  τ := Matrix.traceAddMonoidHom n k
  τ_comm_I1 a t _ := Matrix.trace_mul_comm a t

theorem matrix_schwinger_eq_kks_coboundary {n : Type*} [Fintype n] [DecidableEq n]
    {k : Type*} [CommRing k] (P : Matrix n n k) (hP : P * P = P)
    (A B : Matrix n n k) :
    (matrixSchattenPeirceData P hP).schwingerCocycle A B = Matrix.trace (P * (A * B - B * A)) :=
  (matrixSchattenPeirceData P hP).schwingerCocycle_eq_coboundary_of_P_mem_I1
    (AddSubgroup.mem_top P) A B

end FiniteMatrixInstance

end InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle

end
