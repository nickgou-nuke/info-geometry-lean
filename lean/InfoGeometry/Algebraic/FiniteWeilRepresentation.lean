/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.FiniteAbelianFourierTransform
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Weil Representation of `SL(2, ℤ)` over `FiniteAbelianFourierTransform`

Constructs the projective finite Weil representation of `SL(2, ℤ)` on `G → ℂ` for any
finite abelian group `G` equipped with a nondegenerate quadratic refinement `(q, B)`:

1. **`QuadraticModule G`**: quadratic character `q : G → ℂ` with `q (x + y) = q x * q y * B x y`,
   `q 0 = 1`, `q (-x) = q x`, `star (q x) * q x = 1`, symmetric bicharacter `B`,
   `star (B x y) = B (-x) y`, and nondegeneracy `∑ y, B x y = δ_{x,0} |G|`.
2. **Bridge to `FiniteAbelianFourierTransform`**:
   `weilS_eq_fourierTransform : weilS M c f x = c * fourierTransform f (M.bichar x)`.
3. **Exact `SL(2, ℤ)` Generator Relations**:
   - `weilS_sq_eq_weilC` (`S² = C`)
   - `weilC_sq` (`C² = 1`)
   - `weilS_pow_four` (`S⁴ = 1`)
   - `weilT_comm_weilC` (`T C = C T`)
   - `weil_ST_cube` (`(S T)³ = γ • C`, where `γ = c * ∑ y, q y` is the normalized Gauss sum)
4. **Unitarity** w.r.t. `FiniteAbelianFourier.l2Inner`:
   - `weilT_unitary`
   - `weilS_unitary`
5. **Constructive `ZMod 2` Witness**: `zmod2QuadraticModule` (`q 0 = 1`, `q 1 = i`,
   `B x y = (-1)^(x * y)`) with non-commutativity check `weilS * weilT ≠ weilT * weilS`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebraic.FiniteWeilRepresentation

open scoped BigOperators
open InfoGeometry.Algebraic.FiniteAbelianFourier

/-- Finite abelian quadratic module `(G, q, B)` with unit-modulus quadratic character `q`
    and nondegenerate symmetric bicharacter `B`. -/
structure QuadraticModule (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] where
  q : G → ℂ
  B : G → G → ℂ
  q_zero : q 0 = 1
  q_neg : ∀ x : G, q (-x) = q x
  q_unit : ∀ x : G, star (q x) * q x = 1
  B_symm : ∀ x y : G, B x y = B y x
  B_add_left : ∀ x y z : G, B (x + y) z = B x z * B y z
  B_star : ∀ x y : G, star (B x y) = B (-x) y
  polarize : ∀ x y : G, q (x + y) = q x * q y * B x y
  B_nondeg : ∀ x : G, ∑ y : G, B x y = if x = 0 then (Fintype.card G : ℂ) else 0

namespace QuadraticModule

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (M : QuadraticModule G)

lemma B_add_right (x y z : G) : M.B x (y + z) = M.B x y * M.B x z := by
  rw [M.B_symm x (y + z), M.B_add_left, M.B_symm y x, M.B_symm z x]

lemma B_zero_left (y : G) : M.B 0 y = 1 := by
  have h := M.polarize 0 y
  rw [zero_add, M.q_zero, one_mul] at h
  have hu := M.q_unit y
  calc M.B 0 y = (star (M.q y) * M.q y) * M.B 0 y := by rw [hu, one_mul]
    _ = star (M.q y) * (M.q y * M.B 0 y) := by ring
    _ = star (M.q y) * M.q y := by rw [← h]
    _ = 1 := hu

lemma B_zero_right (x : G) : M.B x 0 = 1 := by
  rw [M.B_symm, M.B_zero_left]

lemma B_neg_left (x y : G) : M.B (-x) y = M.B x (-y) := by
  have h1 : M.q (y + (-x)) = M.q y * M.q x * M.B (-x) y := by
    rw [M.polarize y (-x), M.q_neg, M.B_symm y (-x)]
  have h2 : M.q (x + (-y)) = M.q x * M.q y * M.B x (-y) := by
    rw [M.polarize x (-y), M.q_neg]
  have hneg : y + (-x) = -(x + (-y)) := by abel
  rw [hneg, M.q_neg] at h1
  have hmul : M.q x * M.q y * M.B (-x) y = M.q x * M.q y * M.B x (-y) := by
    calc M.q x * M.q y * M.B (-x) y = M.q y * M.q x * M.B (-x) y := by ring
      _ = M.q (x + -y) := h1.symm
      _ = M.q x * M.q y * M.B x (-y) := h2
  have hx := M.q_unit x
  have hy := M.q_unit y
  calc M.B (-x) y
      = (star (M.q y) * M.q y) * ((star (M.q x) * M.q x) * M.B (-x) y) := by
          rw [hx, hy, one_mul, one_mul]
    _ = star (M.q y) * star (M.q x) * (M.q x * M.q y * M.B (-x) y) := by ring
    _ = star (M.q y) * star (M.q x) * (M.q x * M.q y * M.B x (-y)) := by rw [hmul]
    _ = (star (M.q y) * M.q y) * ((star (M.q x) * M.q x) * M.B x (-y)) := by ring
    _ = M.B x (-y) := by rw [hx, hy, one_mul, one_mul]

lemma B_neg_neg (x y : G) : M.B (-x) (-y) = M.B x y := by
  have h1 : M.q (-(x + y)) = M.q x * M.q y * M.B x y := by rw [M.q_neg, M.polarize]
  have h2 : M.q (-(x + y)) = M.q x * M.q y * M.B (-x) (-y) := by
    rw [show -(x + y) = (-x) + (-y) by abel, M.polarize, M.q_neg, M.q_neg]
  have hx := M.q_unit x
  have hy := M.q_unit y
  have heq : M.q x * M.q y * M.B (-x) (-y) = M.q x * M.q y * M.B x y := h2.symm.trans h1
  calc M.B (-x) (-y)
      = (star (M.q y) * M.q y) * ((star (M.q x) * M.q x) * M.B (-x) (-y)) := by
          rw [hx, hy, one_mul, one_mul]
    _ = star (M.q y) * star (M.q x) * (M.q x * M.q y * M.B (-x) (-y)) := by ring
    _ = star (M.q y) * star (M.q x) * (M.q x * M.q y * M.B x y) := by rw [heq]
    _ = (star (M.q y) * M.q y) * ((star (M.q x) * M.q x) * M.B x y) := by ring
    _ = M.B x y := by rw [hx, hy, one_mul, one_mul]

/-- The additive character `y ↦ B x y` associated to `x : G`. -/
def bichar (x : G) : AddChar G ℂ where
  toFun y := M.B x y
  map_zero_eq_one' := M.B_zero_right x
  map_add_eq_mul' y z := M.B_add_right x y z

/-- Unnormalized Gauss sum `G(q) = ∑ y : G, q y`. -/
def gaussSum : ℂ := ∑ y : G, M.q y

/-- Key Milgram–Weil shift identity: `∑ u, B z u * q u = star (q z) * G(q)`. -/
lemma sum_bichar_mul_q (z : G) :
    ∑ u : G, M.B z u * M.q u = star (M.q z) * M.gaussSum := by
  unfold gaussSum
  have hterm : ∀ u : G, M.B z u * M.q u = star (M.q z) * M.q (z + u) := fun u => by
    rw [M.polarize z u]
    calc M.B z u * M.q u
        = (star (M.q z) * M.q z) * (M.B z u * M.q u) := by rw [M.q_unit z, one_mul]
      _ = star (M.q z) * (M.q z * M.q u * M.B z u) := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft z) M.q

/-- Weil `T`-generator (quadratic chirp): `(T f)(x) = q(x) f(x)`. -/
def weilT (f : G → ℂ) (x : G) : ℂ := M.q x * f x

/-- Weil `S`-generator (normalized Fourier transform): `(S f)(x) = c ∑ y, star(B x y) f(y)`. -/
def weilS (c : ℂ) (f : G → ℂ) (x : G) : ℂ := c * ∑ y : G, star (M.B x y) * f y

/-- Central charge-conjugation operator: `(C f)(x) = f(-x)`. -/
def weilC (f : G → ℂ) (x : G) : ℂ := f (-x)

/-- Exact bridge to `FiniteAbelianFourier.fourierTransform`. -/
theorem weilS_eq_fourierTransform (c : ℂ) (f : G → ℂ) (x : G) :
    M.weilS c f x = c * fourierTransform f (M.bichar x) := by
  unfold weilS fourierTransform bichar
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  exact mul_comm _ _

omit [Fintype G] [DecidableEq G] in
/-- `C² = 1`. -/
theorem weilC_sq (f : G → ℂ) : weilC (weilC f) = f := by
  funext x; simp [weilC]

/-- `T C = C T` (follows from `q (-x) = q x`). -/
theorem weilT_comm_weilC (f : G → ℂ) : M.weilT (weilC f) = weilC (M.weilT f) := by
  funext x; simp [weilT, weilC, M.q_neg]

/-- `S² = C` whenever `c² * |G| = 1`. -/
theorem weilS_sq_eq_weilC (c : ℂ) (hc : c ^ 2 * (Fintype.card G : ℂ) = 1) (f : G → ℂ) :
    M.weilS c (M.weilS c f) = weilC f := by
  funext z
  unfold weilS weilC
  have h1 :
      c * ∑ x : G, star (M.B z x) * (c * ∑ y : G, star (M.B x y) * f y) =
      c ^ 2 * ∑ y : G, (∑ x : G, M.B (-(z + y)) x) * f y := by
    calc c * ∑ x : G, star (M.B z x) * (c * ∑ y : G, star (M.B x y) * f y)
        = c ^ 2 * ∑ x : G, ∑ y : G, star (M.B z x) * star (M.B x y) * f y := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            refine Finset.sum_congr rfl fun y _ => ?_
            ring
      _ = c ^ 2 * ∑ y : G, ∑ x : G, (M.B (-(z + y)) x) * f y := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [M.B_star z x, M.B_symm x y, M.B_star y x, ← M.B_add_left (-z) (-y) x,
                show (-z) + (-y) = -(z + y) by abel]
      _ = c ^ 2 * ∑ y : G, (∑ x : G, M.B (-(z + y)) x) * f y := by
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]
  rw [h1]
  simp_rw [M.B_nondeg]
  have hsum :
      ∑ y : G, (if -(z + y) = 0 then (Fintype.card G : ℂ) else 0) * f y =
      (Fintype.card G : ℂ) * f (-z) := by
    have hiff : ∀ y : G, (-(z + y) = 0) ↔ y = -z := fun y => by
      constructor
      · intro h
        have hzy : z + y = 0 := neg_eq_zero.mp h
        exact eq_neg_of_add_eq_zero_right hzy
      · intro hy; subst hy; simp
    simp_rw [hiff, ite_mul, zero_mul]
    simp
  rw [hsum, ← mul_assoc, hc, one_mul]

/-- `S⁴ = 1` whenever `c² * |G| = 1`. -/
theorem weilS_pow_four (c : ℂ) (hc : c ^ 2 * (Fintype.card G : ℂ) = 1) (f : G → ℂ) :
    M.weilS c (M.weilS c (M.weilS c (M.weilS c f))) = f := by
  rw [M.weilS_sq_eq_weilC c hc, M.weilS_sq_eq_weilC c hc, weilC_sq]

/-- **Projective Weil Modular Relation `(S T)³ = γ • C`**,
    where `γ = c * ∑ y, q y` is the normalized Gauss sum. -/
theorem weil_ST_cube (c : ℂ) (hc : c ^ 2 * (Fintype.card G : ℂ) = 1) (f : G → ℂ) :
    M.weilS c (M.weilT (M.weilS c (M.weilT (M.weilS c (M.weilT f))))) =
      fun x => (c * M.gaussSum) * weilC f x := by
  have hmid :
      M.weilT (M.weilS c (M.weilT (M.weilS c (M.weilT f)))) =
      fun z => (c * M.gaussSum) * M.weilS c f z := by
    funext z
    have hTST : ∀ x : G, M.weilT (M.weilS c (M.weilT f)) x =
        c * ∑ y : G, M.q (y - x) * f y := fun x => by
      unfold weilT weilS
      calc M.q x * (c * ∑ y : G, star (M.B x y) * (M.q y * f y))
          = c * ∑ y : G, (M.q x * M.q y * M.B (-x) y) * f y := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [M.B_star x y]; ring
        _ = c * ∑ y : G, M.q (y - x) * f y := by
              congr 1
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [sub_eq_add_neg, M.polarize y (-x), M.q_neg, M.B_symm y (-x)]
              ring
    have hSTST : M.weilS c (M.weilT (M.weilS c (M.weilT f))) z =
        (c * M.gaussSum) * star (M.q z) * M.weilS c f z := by
      change c * ∑ x : G, star (M.B z x) * M.weilT (M.weilS c (M.weilT f)) x =
        (c * M.gaussSum) * star (M.q z) * M.weilS c f z
      simp_rw [hTST]
      unfold weilS
      calc c * ∑ x : G, star (M.B z x) * (c * ∑ y : G, M.q (y - x) * f y)
          = c ^ 2 * ∑ y : G, (∑ x : G, M.B (-z) x * M.q (y - x)) * f y := by
              rw [Finset.mul_sum]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [M.B_star z x]; ring
        _ = c ^ 2 * ∑ y : G, (M.B (-z) y * (∑ u : G, M.B z u * M.q u)) * f y := by
              congr 1
              refine Finset.sum_congr rfl fun y _ => ?_
              congr 1
              rw [Finset.mul_sum]
              have hre : ∑ x : G, M.B (-z) x * M.q (y - x) =
                  ∑ u : G, M.B (-z) (y - u) * M.q u := by
                refine (Equiv.sum_comp (Equiv.subLeft y)
                  (fun x => M.B (-z) x * M.q (y - x))).symm.trans ?_
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Equiv.subLeft_apply, sub_sub_cancel]
              rw [hre]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [sub_eq_add_neg, M.B_add_right (-z) y (-u), M.B_neg_neg z u]
              ring
        _ = c ^ 2 * ∑ y : G, (M.B (-z) y * (star (M.q z) * M.gaussSum)) * f y := by
              simp_rw [M.sum_bichar_mul_q z]
        _ = (c * M.gaussSum) * star (M.q z) * (c * ∑ y : G, star (M.B z y) * f y) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [M.B_star z y]; ring
    change M.q z * M.weilS c (M.weilT (M.weilS c (M.weilT f))) z =
      (c * M.gaussSum) * M.weilS c f z
    rw [hSTST]
    calc M.q z * ((c * M.gaussSum) * star (M.q z) * M.weilS c f z)
        = (c * M.gaussSum) * (star (M.q z) * M.q z) * M.weilS c f z := by ring
      _ = (c * M.gaussSum) * M.weilS c f z := by rw [M.q_unit z, mul_one]
  rw [hmid]
  funext w
  have hlin : M.weilS c (fun z => (c * M.gaussSum) * M.weilS c f z) w =
      (c * M.gaussSum) * M.weilS c (M.weilS c f) w := by
    unfold weilS
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlin, M.weilS_sq_eq_weilC c hc f]

/-- Unitarity of `T` on `ℓ²(G)`. -/
theorem weilT_unitary (f h : G → ℂ) :
    l2Inner (M.weilT f) (M.weilT h) = l2Inner f h := by
  unfold l2Inner weilT
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul]
  calc (star (f x) * star (M.q x)) * (M.q x * h x)
      = (star (M.q x) * M.q x) * (star (f x) * h x) := by ring
    _ = star (f x) * h x := by rw [M.q_unit x, one_mul]

/-- Unitarity of `S` on `ℓ²(G)` whenever `star c * c * |G| = 1`. -/
theorem weilS_unitary (c : ℂ) (hc : star c * c * (Fintype.card G : ℂ) = 1) (f h : G → ℂ) :
    l2Inner (M.weilS c f) (M.weilS c h) = l2Inner f h := by
  unfold l2Inner weilS
  calc ∑ x : G, star (c * ∑ y : G, star (M.B x y) * f y) * (c * ∑ z : G, star (M.B x z) * h z)
      = (star c * c) * ∑ y : G, ∑ z : G,
          (∑ x : G, M.B (y - z) x) * (star (f y) * h z) := by
          have hst : ∀ x : G, star (c * ∑ y : G, star (M.B x y) * f y) =
              (∑ y : G, star (f y) * M.B x y) * star c := fun x => by
            rw [star_mul, star_sum]
            congr 1
            refine Finset.sum_congr rfl fun y _ => by rw [star_mul, star_star]
          simp_rw [hst]
          have h1 : ∀ x : G,
              (∑ y : G, star (f y) * M.B x y) * star c * (c * ∑ z : G, star (M.B x z) * h z) =
              ∑ y : G, ∑ z : G, (star c * c) * (M.B (y - z) x * (star (f y) * h z)) := fun x => by
            rw [Finset.sum_mul, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [M.B_star x z, M.B_symm x y, M.B_symm (-x) z,
                sub_eq_add_neg, M.B_add_left y (-z) x, M.B_neg_left z x]
            ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
    _ = (star c * c) * ((Fintype.card G : ℂ) * ∑ y : G, star (f y) * h y) := by
          congr 1
          simp_rw [M.B_nondeg, ite_mul, zero_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hiff : ∀ z : G, (y - z = 0) ↔ z = y := fun z =>
            ⟨fun h => (sub_eq_zero.mp h).symm, fun h => by subst h; simp⟩
          simp_rw [hiff]
          simp
    _ = ∑ y : G, star (f y) * h y := by rw [← mul_assoc, hc, one_mul]

/-- **Unimodularity of the Normalized Gauss Sum** (`|γ|² = 1`):
    Whenever `star c * c * |G| = 1`, `γ = c * ∑ y, q y` lies on the unit circle `U(1)`,
    so `(ST)³ = γ • C` is a genuinely unitary projective `SL(2, ℤ)` relation. -/
theorem gaussSum_mul_star : star M.gaussSum * M.gaussSum = (Fintype.card G : ℂ) := by
  unfold gaussSum
  rw [star_sum]
  calc (∑ x : G, star (M.q x)) * ∑ y : G, M.q y
      = ∑ x : G, ∑ u : G, star (M.q x) * M.q (x + u) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          have hre := Equiv.sum_comp (Equiv.addLeft x) (fun y => star (M.q x) * M.q y)
          exact hre.symm
    _ = ∑ u : G, M.q u * ∑ x : G, M.B u x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [M.polarize x u, M.B_symm x u]
          calc star (M.q x) * (M.q x * M.q u * M.B u x)
              = (star (M.q x) * M.q x) * (M.q u * M.B u x) := by ring
            _ = M.q u * M.B u x := by rw [M.q_unit x, one_mul]
    _ = ∑ u : G, M.q u * (if u = 0 then (Fintype.card G : ℂ) else 0) := by
          simp_rw [M.B_nondeg]
    _ = (Fintype.card G : ℂ) := by
          simp [M.q_zero]

theorem normalizedGaussSum_unit (c : ℂ) (hc : star c * c * (Fintype.card G : ℂ) = 1) :
    star (c * M.gaussSum) * (c * M.gaussSum) = 1 := by
  rw [star_mul]
  calc (star M.gaussSum * star c) * (c * M.gaussSum)
      = (star c * c) * (star M.gaussSum * M.gaussSum) := by ring
    _ = (star c * c) * (Fintype.card G : ℂ) := by rw [M.gaussSum_mul_star]
    _ = 1 := hc

/-- Direct product of two finite abelian quadratic modules (`G₁ × G₂`). -/
def prod {G₂ : Type*} [AddCommGroup G₂] [Fintype G₂] [DecidableEq G₂]
    (M₂ : QuadraticModule G₂) : QuadraticModule (G × G₂) where
  q p := M.q p.1 * M₂.q p.2
  B p₁ p₂ := M.B p₁.1 p₂.1 * M₂.B p₁.2 p₂.2
  q_zero := by simp [M.q_zero, M₂.q_zero]
  q_neg p := by simp [M.q_neg, M₂.q_neg]
  q_unit p := by
    rw [star_mul]
    calc (star (M₂.q p.2) * star (M.q p.1)) * (M.q p.1 * M₂.q p.2)
        = (star (M.q p.1) * M.q p.1) * (star (M₂.q p.2) * M₂.q p.2) := by ring
      _ = 1 := by rw [M.q_unit, M₂.q_unit, mul_one]
  B_symm p₁ p₂ := by rw [M.B_symm, M₂.B_symm]
  B_add_left p₁ p₂ p₃ := by
    change M.B (p₁.1 + p₂.1) p₃.1 * M₂.B (p₁.2 + p₂.2) p₃.2 = _
    rw [M.B_add_left, M₂.B_add_left]; ring
  B_star p₁ p₂ := by
    rw [star_mul, M.B_star, M₂.B_star, mul_comm]; rfl
  polarize p₁ p₂ := by
    change M.q (p₁.1 + p₂.1) * M₂.q (p₁.2 + p₂.2) = _
    rw [M.polarize, M₂.polarize]; ring
  B_nondeg p := by
    rw [Fintype.sum_prod_type]
    have hsum : ∑ x : G, ∑ y : G₂, M.B p.1 x * M₂.B p.2 y =
        (∑ x : G, M.B p.1 x) * (∑ y : G₂, M₂.B p.2 y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum ..).symm
    rw [hsum, M.B_nondeg, M₂.B_nondeg, Fintype.card_prod, Nat.cast_mul]
    by_cases h1 : p.1 = 0 <;> by_cases h2 : p.2 = 0 <;>
      simp [h1, h2, Prod.ext_iff]

end QuadraticModule

-- ============================================================================
-- Section 2: Constructive Witnesses (`ZMod 2`, Pauli `ZMod 2 × ZMod 2`, Milgram)
-- ============================================================================

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := x.val_lt
  have hv : x.val = 0 ∨ x.val = 1 := by omega
  rcases hv with hv | hv
  · left; exact (ZMod.val_eq_zero x).mp hv
  · right
    have := ZMod.natCast_zmod_val x
    rw [hv] at this
    simpa using this.symm

/-- Constructive quadratic module on `ZMod 2`: `q(0) = 1`, `q(1) = i`, `B(x, y) = (-1)^{xy}`. -/
def zmod2QuadraticModule : QuadraticModule (ZMod 2) where
  q x := if x.val = 0 then 1 else Complex.I
  B x y := if (x * y).val = 0 then 1 else -1
  q_zero := by simp
  q_neg x := by
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · simp
    · rw [show -(1 : ZMod 2) = 1 by decide]
  q_unit x := by
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · norm_num [show (0 : ZMod 2).val = 0 by decide]
    · simp [show (1 : ZMod 2).val = 1 by decide]
  B_symm x y := by
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
      simp [mul_comm]
  B_add_left x y z := by
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
      simp [show ((1 : ZMod 2) + 1) = 0 by decide]
  B_star x y := by
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
      simp [show (-(1 : ZMod 2)) = 1 by decide]
  polarize x y := by
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;>
      simp [show (1 : ZMod 2).val = 1 by decide,
            show ((1 : ZMod 2) + 1) = 0 by decide]
  B_nondeg x := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv]
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · simp
    · simp

/-- Exact Milgram 8th-root law for `zmod2QuadraticModule`:
    `G(q) = 1 + i` satisfies `(c * G(q))⁸ = 1` for every `c` with `c² * 2 = 1`. -/
theorem zmod2_milgram_pow_eight (c : ℂ) (hc : c ^ 2 * 2 = 1) :
    (c * zmod2QuadraticModule.gaussSum) ^ 8 = 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hG : zmod2QuadraticModule.gaussSum = 1 + Complex.I := by
    unfold QuadraticModule.gaussSum zmod2QuadraticModule
    rw [huniv]
    simp
  rw [hG]
  have hI8 : (1 + Complex.I) ^ 8 = (16 : ℂ) := by
    have h2 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
      ring_nf; simp [Complex.I_sq]
    have h4 : (1 + Complex.I) ^ 4 = (-4 : ℂ) := by
      calc (1 + Complex.I) ^ 4 = ((1 + Complex.I) ^ 2) ^ 2 := by ring
        _ = (2 * Complex.I) ^ 2 := by rw [h2]
        _ = -4 := by ring_nf; simp [Complex.I_sq]
    calc (1 + Complex.I) ^ 8 = ((1 + Complex.I) ^ 4) ^ 2 := by ring
      _ = (-4 : ℂ) ^ 2 := by rw [h4]
      _ = 16 := by norm_num
  have hc2 : c ^ 2 = (1 / 2 : ℂ) := by
    calc c ^ 2 = (c ^ 2 * 2) * (1 / 2) := by ring
      _ = 1 * (1 / 2) := by rw [hc]
      _ = 1 / 2 := one_mul _
  calc (c * (1 + Complex.I)) ^ 8
      = (c ^ 2) ^ 4 * (1 + Complex.I) ^ 8 := by ring
    _ = (1 / 2 : ℂ) ^ 4 * 16 := by rw [hc2, hI8]
    _ = 1 := by norm_num

/-- Constructive 1-qubit **binary Pauli / symplectic quadratic module**
    on `ZMod 2 × ZMod 2`: `q(a, b) = (-1)^{ab}` and `B((a₁, b₁), (a₂, b₂)) = (-1)^{a₁b₂ + a₂b₁}`. -/
def pauli1QuadraticModule : QuadraticModule (ZMod 2 × ZMod 2) where
  q p := if (p.1 * p.2).val = 0 then 1 else -1
  B p₁ p₂ := if (p₁.1 * p₂.2 + p₂.1 * p₁.2).val = 0 then 1 else -1
  q_zero := by simp
  q_neg p := by
    rcases zmod2_eq_zero_or_one p.1 with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one p.2 with h2 | h2 <;>
      simp [h1, h2, show -(1 : ZMod 2) = 1 by decide]
  q_unit p := by
    rcases zmod2_eq_zero_or_one p.1 with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one p.2 with h2 | h2 <;>
      simp [h1, h2]
  B_symm p₁ p₂ := by
    congr 2; ring
  B_add_left p₁ p₂ p₃ := by
    rcases zmod2_eq_zero_or_one p₁.1 with h1a | h1a <;>
    rcases zmod2_eq_zero_or_one p₁.2 with h1b | h1b <;>
    rcases zmod2_eq_zero_or_one p₂.1 with h2a | h2a <;>
    rcases zmod2_eq_zero_or_one p₂.2 with h2b | h2b <;>
    rcases zmod2_eq_zero_or_one p₃.1 with h3a | h3a <;>
    rcases zmod2_eq_zero_or_one p₃.2 with h3b | h3b <;>
      simp [h1a, h1b, h2a, h2b, h3a, h3b,
            show ((1 : ZMod 2) + 1) = 0 by decide]
  B_star p₁ p₂ := by
    rcases zmod2_eq_zero_or_one p₁.1 with h1a | h1a <;>
    rcases zmod2_eq_zero_or_one p₁.2 with h1b | h1b <;>
    rcases zmod2_eq_zero_or_one p₂.1 with h2a | h2a <;>
    rcases zmod2_eq_zero_or_one p₂.2 with h2b | h2b <;>
      simp [h1a, h1b, h2a, h2b,
            show -(1 : ZMod 2) = 1 by decide,
            show ((1 : ZMod 2) + 1) = 0 by decide]
  polarize p₁ p₂ := by
    rcases zmod2_eq_zero_or_one p₁.1 with h1a | h1a <;>
    rcases zmod2_eq_zero_or_one p₁.2 with h1b | h1b <;>
    rcases zmod2_eq_zero_or_one p₂.1 with h2a | h2a <;>
    rcases zmod2_eq_zero_or_one p₂.2 with h2b | h2b <;>
      simp [h1a, h1b, h2a, h2b,
            show ((1 : ZMod 2) + 1) = 0 by decide]
  B_nondeg p := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [Fintype.sum_prod_type, huniv]
    rcases zmod2_eq_zero_or_one p.1 with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one p.2 with h2 | h2
    · have hp : p = (0, 0) := Prod.ext h1 h2
      rw [hp]; simp; norm_num
    · have hp : p = (0, 1) := Prod.ext h1 h2
      rw [hp]; simp
    · have hp : p = (1, 0) := Prod.ext h1 h2
      rw [hp]; simp
    · have hp : p = (1, 1) := Prod.ext h1 h2
      rw [hp]; simp [show ((1 : ZMod 2) + 1) = 0 by decide]

/-- For the 1-qubit Pauli quadratic module, `G(q) = 2` so `(1/2) * G(q) = 1`:
    its Weil representation satisfies the **strict** (non-projective!) `(ST)³ = 1` law. -/
theorem pauli1_weil_ST_cube_strict (f : ZMod 2 × ZMod 2 → ℂ) :
    let M := pauli1QuadraticModule
    M.weilS (1 / 2) (M.weilT (M.weilS (1 / 2) (M.weilT (M.weilS (1 / 2) (M.weilT f))))) = f := by
  intro M
  have hc : (1 / 2 : ℂ) ^ 2 * (Fintype.card (ZMod 2 × ZMod 2) : ℂ) = 1 := by
    norm_num [Fintype.card_prod]
  have hG : M.gaussSum = 2 := by
    unfold QuadraticModule.gaussSum M pauli1QuadraticModule
    rw [Fintype.sum_prod_type]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv]
    simp
    norm_num
  have hneg : ∀ p : ZMod 2 × ZMod 2, -p = p := fun p => by
    apply Prod.ext
    · rcases zmod2_eq_zero_or_one p.1 with h | h <;> simp [h, show -(1 : ZMod 2) = 1 by decide]
    · rcases zmod2_eq_zero_or_one p.2 with h | h <;> simp [h, show -(1 : ZMod 2) = 1 by decide]
  rw [M.weil_ST_cube (1 / 2) hc f, hG]
  funext p
  simp [QuadraticModule.weilC, hneg p]

/-- Non-commutativity witness: `S` and `T` do not commute on `ZMod 2` (`S T ≠ T S`). -/
theorem zmod2_weilS_weilT_ne :
    let M := zmod2QuadraticModule
    let δ0 : ZMod 2 → ℂ := fun x => if x.val = 0 then 1 else 0
    M.weilS 1 (M.weilT δ0) ≠ M.weilT (M.weilS 1 δ0) := by
  intro M δ0 h
  have h1 := congrArg (fun f => f 1) h
  dsimp [M, δ0, QuadraticModule.weilS, QuadraticModule.weilT, zmod2QuadraticModule] at h1
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv] at h1
  simp at h1
  have him := congrArg Complex.im h1
  norm_num at him

-- ============================================================================
-- Section 3: Axiom Footprint Verification
-- ============================================================================

#print axioms QuadraticModule.weilS_eq_fourierTransform
#print axioms QuadraticModule.weilS_sq_eq_weilC
#print axioms QuadraticModule.weilS_pow_four
#print axioms QuadraticModule.weil_ST_cube
#print axioms QuadraticModule.weilT_unitary
#print axioms QuadraticModule.weilS_unitary
#print axioms QuadraticModule.gaussSum_mul_star
#print axioms QuadraticModule.normalizedGaussSum_unit
#print axioms QuadraticModule.prod
#print axioms zmod2QuadraticModule
#print axioms zmod2_milgram_pow_eight
#print axioms pauli1QuadraticModule
#print axioms pauli1_weil_ST_cube_strict
#print axioms zmod2_weilS_weilT_ne

end InfoGeometry.Algebraic.FiniteWeilRepresentation
