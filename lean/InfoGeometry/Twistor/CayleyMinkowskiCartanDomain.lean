/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.CayleyPenroseCompactification
import InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Abstract Cayley Transform, Proper *-Ring Obstruction, and Krein-Unitary Translations

Extends `InfoGeometry.Twistor.CayleyPenroseCompactification` and
`InfoGeometry.Synthesis.CayleyFutureTubeBergmanBridge` to an arbitrary `[Ring A] [StarRing A]`:

1. `CentralImaginaryUnit`: `cayley_domain_metric_identity`, `cayley_shilov_boundary_hermitian`,
   and `cayley_inverse_cross_relation`.
2. `IsProperStarRing`: `unitary_nilpotent_is_zero`, `unitary_nilpotent_index4_is_zero`, and the
   concrete instantiation `matrixComplex_isProperStarRing` from `conjTranspose_mul_self_eq_zero`.
3. `Block2`: `trans_generator_nilpotent` and `trans_krein_unitary` realizing 2-nilpotent
   translations as Krein-unitary transformations preserving `J_split`.
-/

namespace InfoGeometry.Twistor.CayleyMinkowskiCartanDomain

section CayleyMetricIdentity

variable {A : Type*} [Ring A] [StarRing A]

structure CentralImaginaryUnit (A : Type*) [Ring A] [StarRing A] where
  I : A
  sq : I * I = -1
  star_eq : star I = -I
  comm : ∀ x : A, I * x = x * I

namespace CentralImaginaryUnit

variable (u : CentralImaginaryUnit A)

lemma star_comm (x : A) : star x * u.I = u.I * star x := by
  have h := congrArg star (u.comm x)
  rw [star_mul, star_mul, u.star_eq] at h
  calc star x * u.I = -(star x * (-u.I)) := by noncomm_ring
    _ = -((-u.I) * star x) := by rw [h]
    _ = u.I * star x := by noncomm_ring

theorem cayley_domain_metric_identity
    (Z W ZpI_inv : A)
    (hL : ZpI_inv * (Z + u.I) = 1)
    (hW : W = (Z - u.I) * ZpI_inv) :
    star (Z + u.I) * (1 - star W * W) * (Z + u.I) =
      2 * (-u.I) * (Z - star Z) := by
  have hCW : W * (Z + u.I) = Z - u.I := by
    rw [hW, mul_assoc, hL, mul_one]
  have hstar_CW : star (Z + u.I) * star W = star (Z - u.I) := by
    have h := congrArg star hCW
    rw [star_mul] at h
    exact h
  have hstar_plus : star (Z + u.I) = star Z - u.I := by
    rw [star_add, u.star_eq, sub_eq_add_neg]
  have hstar_minus : star (Z - u.I) = star Z + u.I := by
    rw [star_sub, u.star_eq, sub_neg_eq_add]
  have hplus : star (Z + u.I) * (Z + u.I) = star Z * Z + u.I * (star Z - Z) + 1 := by
    rw [hstar_plus]
    calc (star Z - u.I) * (Z + u.I)
        = star Z * Z + star Z * u.I - u.I * Z - u.I * u.I := by noncomm_ring
      _ = star Z * Z + u.I * star Z - u.I * Z - (-1) := by
          rw [u.star_comm Z, u.sq]
      _ = star Z * Z + u.I * (star Z - Z) + 1 := by noncomm_ring
  have hminus : star (Z - u.I) * (Z - u.I) = star Z * Z - u.I * (star Z - Z) + 1 := by
    rw [hstar_minus]
    calc (star Z + u.I) * (Z - u.I)
        = star Z * Z - star Z * u.I + u.I * Z - u.I * u.I := by noncomm_ring
      _ = star Z * Z - u.I * star Z + u.I * Z - (-1) := by
          rw [u.star_comm Z, u.sq]
      _ = star Z * Z - u.I * (star Z - Z) + 1 := by noncomm_ring
  calc star (Z + u.I) * (1 - star W * W) * (Z + u.I)
      = star (Z + u.I) * (Z + u.I) - (star (Z + u.I) * star W) * (W * (Z + u.I)) := by noncomm_ring
    _ = star (Z + u.I) * (Z + u.I) - star (Z - u.I) * (Z - u.I) := by rw [hstar_CW, hCW]
    _ = (star Z * Z + u.I * (star Z - Z) + 1) - (star Z * Z - u.I * (star Z - Z) + 1) := by
        rw [hplus, hminus]
    _ = 2 * u.I * (star Z - Z) := by noncomm_ring
    _ = 2 * (-u.I) * (Z - star Z) := by noncomm_ring

theorem cayley_shilov_boundary_hermitian
    (Z W ZpI_inv : A)
    (hHerm : star Z = Z)
    (hL : ZpI_inv * (Z + u.I) = 1)
    (hW : W = (Z - u.I) * ZpI_inv) :
    star (Z + u.I) * (1 - star W * W) * (Z + u.I) = 0 := by
  rw [cayley_domain_metric_identity u Z W ZpI_inv hL hW, hHerm, sub_self, mul_zero]

theorem cayley_inverse_cross_relation
    (Z W ZpI_inv : A)
    (hL : ZpI_inv * (Z + u.I) = 1)
    (hW : W = (Z - u.I) * ZpI_inv) :
    (1 - W) * (Z + u.I) = 2 * u.I ∧
    u.I * (1 + W) * (Z + u.I) = 2 * u.I * Z := by
  have hCW : W * (Z + u.I) = Z - u.I := by
    rw [hW, mul_assoc, hL, mul_one]
  constructor
  · calc (1 - W) * (Z + u.I) = (Z + u.I) - W * (Z + u.I) := by noncomm_ring
      _ = (Z + u.I) - (Z - u.I) := by rw [hCW]
      _ = 2 * u.I := by noncomm_ring
  · calc u.I * (1 + W) * (Z + u.I) = u.I * ((Z + u.I) + W * (Z + u.I)) := by noncomm_ring
      _ = u.I * ((Z + u.I) + (Z - u.I)) := by rw [hCW]
      _ = u.I * (2 * Z) := by noncomm_ring
      _ = 2 * u.I * Z := by
          have h2 : u.I * (2 * Z) = 2 * (u.I * Z) := by noncomm_ring
          rw [h2, mul_assoc]

def complexImaginaryUnit : CentralImaginaryUnit ℂ where
  I := Complex.I
  sq := Complex.I_mul_I
  star_eq := Complex.conj_I
  comm x := mul_comm Complex.I x

end CentralImaginaryUnit

end CayleyMetricIdentity

section NilpotentObstruction

variable {A : Type*} [Ring A] [StarRing A]

def IsProperStarRing (A : Type*) [Ring A] [StarRing A] : Prop :=
  ∀ x : A, star x * x = 0 → x = 0

theorem unitary_nilpotent_is_zero
    (hprop : IsProperStarRing A)
    (P : A) (hskew : star P = -P) (hnilp : P * P = 0) : P = 0 := by
  have hzero : star P * P = 0 := by
    calc star P * P = (-P) * P := by rw [hskew]
      _ = -(P * P) := by noncomm_ring
      _ = -0 := by rw [hnilp]
      _ = 0 := neg_zero
  exact hprop P hzero

theorem unitary_nilpotent_index4_is_zero
    (hprop : IsProperStarRing A)
    (P : A) (hskew : star P = -P) (hnilp4 : P * P * P * P = 0) : P = 0 := by
  have hP2_sq : star (P * P) * (P * P) = 0 := by
    calc star (P * P) * (P * P) = (star P * star P) * (P * P) := by rw [star_mul]
      _ = ((-P) * (-P)) * (P * P) := by rw [hskew]
      _ = (P * P) * (P * P) := by noncomm_ring
      _ = P * P * P * P := by noncomm_ring
      _ = 0 := hnilp4
  exact unitary_nilpotent_is_zero hprop P hskew (hprop (P * P) hP2_sq)

theorem matrixComplex_isProperStarRing (n : ℕ) :
    IsProperStarRing (Matrix (Fin n) (Fin n) ℂ) := by
  intro x hx
  exact InfoGeometry.Twistor.CayleyPenroseCompactification.conjTranspose_mul_self_eq_zero hx

end NilpotentObstruction

section KreinNilpotentRealization

@[ext]
structure Block2 (A : Type*) where
  b11 : A
  b12 : A
  b21 : A
  b22 : A

namespace Block2

variable {A : Type*} [Ring A] [StarRing A]

def mul (X Y : Block2 A) : Block2 A :=
  ⟨X.b11 * Y.b11 + X.b12 * Y.b21,
   X.b11 * Y.b12 + X.b12 * Y.b22,
   X.b21 * Y.b11 + X.b22 * Y.b21,
   X.b21 * Y.b12 + X.b22 * Y.b22⟩

def adj (X : Block2 A) : Block2 A :=
  ⟨star X.b11, star X.b21, star X.b12, star X.b22⟩

instance : Mul (Block2 A) := ⟨mul⟩
instance : Star (Block2 A) := ⟨adj⟩
instance [Inhabited A] : Inhabited (Block2 A) := ⟨⟨default, default, default, default⟩⟩

private lemma mul_def (X Y : Block2 A) : X * Y = Block2.mul X Y := rfl
private lemma star_def (X : Block2 A) : star X = Block2.adj X := rfl

def J_split : Block2 A := ⟨0, -1, 1, 0⟩
def transMat (X : A) : Block2 A := ⟨1, X, 0, 1⟩
def idMat : Block2 A := ⟨1, 0, 0, 1⟩

theorem trans_generator_nilpotent (X : A) :
    let N : Block2 A := ⟨0, X, 0, 0⟩
    N * N = ⟨0, 0, 0, 0⟩ := by
  intro N
  ext <;> simp [N, mul_def, Block2.mul]

theorem trans_krein_unitary (X : A) (hX : star X = X) :
    star (transMat X) * J_split * transMat X = J_split (A := A) := by
  ext <;> simp [transMat, J_split, mul_def, star_def, Block2.mul, Block2.adj, hX]

theorem block2_noncommutative_witness [Nontrivial A] :
    (transMat (1 : A) * J_split : Block2 A) ≠ J_split * transMat (1 : A) := by
  intro h
  have h11 := congrArg Block2.b11 h
  simp [transMat, J_split, mul_def, Block2.mul] at h11

end Block2

end KreinNilpotentRealization

section UnifiedKahlerParaKahlerCayley

/-- Central signed imaginary unit `I` with `I² = ε • 1` (`ε ∈ {-1, 1}`) and `star I = -I`.
    `ε = -1` gives Kähler (`ℂ`), `ε = +1` gives para-Kähler (`ℝ[j]/(j² - 1)`). -/
structure SignedImaginaryUnit (A : Type*) [Ring A] [StarRing A] where
  eps : ℤ
  eps_sq : eps * eps = 1
  I : A
  sq : I * I = eps • (1 : A)
  star_eq : star I = -I
  comm : ∀ x : A, I * x = x * I

namespace SignedImaginaryUnit

variable {A : Type*} [Ring A] [StarRing A] (u : SignedImaginaryUnit A)

lemma star_comm (x : A) : star x * u.I = u.I * star x := by
  have h := congrArg star (u.comm x)
  rw [star_mul, star_mul, u.star_eq] at h
  calc star x * u.I = -(star x * (-u.I)) := by noncomm_ring
    _ = -((-u.I) * star x) := by rw [h]
    _ = u.I * star x := by noncomm_ring

/-- **Unified Kähler / Para-Kähler Cayley Defect Identity:**
    For `Z = X + I β` (`X⋆ = X`, `β⋆ = β`) and `W = (Z - I) ZpI_inv` with `(Z + I) ZpI_inv = 1`:
    `1 - W⋆ W = (-4 * ε) • (ZpI_inv⋆ β ZpI_inv)`. -/
theorem unified_cayley_defect_identity
    (X β W ZpI_inv : A)
    (hX : star X = X) (hβ : star β = β)
    (hL : ZpI_inv * ((X + u.I * β) + u.I) = 1)
    (hR : ((X + u.I * β) + u.I) * ZpI_inv = 1)
    (hW : W = ((X + u.I * β) - u.I) * ZpI_inv) :
    (1 : A) - star W * W = (-4 * u.eps) • (star ZpI_inv * β * ZpI_inv) := by
  let Z : A := X + u.I * β
  have hZct : star Z = X - u.I * β := by
    dsimp [Z]
    rw [star_add, star_mul, hX, hβ, u.star_eq, u.comm β]
    noncomm_ring
  have hCW : W * (Z + u.I) = Z - u.I := by
    dsimp [Z] at hL ⊢
    rw [hW, mul_assoc, hL, mul_one]
  have hstar_CW : star (Z + u.I) * star W = star (Z - u.I) := by
    have h := congrArg star hCW
    rw [star_mul] at h
    exact h
  have hstar_plus : star (Z + u.I) = star Z - u.I := by
    rw [star_add, u.star_eq, sub_eq_add_neg]
  have hstar_minus : star (Z - u.I) = star Z + u.I := by
    rw [star_sub, u.star_eq, sub_neg_eq_add]
  have hplus : star (Z + u.I) * (Z + u.I) =
      star Z * Z + u.I * (star Z - Z) - u.I * u.I := by
    rw [hstar_plus]
    calc (star Z - u.I) * (Z + u.I)
        = star Z * Z + star Z * u.I - u.I * Z - u.I * u.I := by noncomm_ring
      _ = star Z * Z + u.I * (star Z - Z) - u.I * u.I := by
          rw [u.star_comm Z]; noncomm_ring
  have hminus : star (Z - u.I) * (Z - u.I) =
      star Z * Z - u.I * (star Z - Z) - u.I * u.I := by
    rw [hstar_minus]
    calc (star Z + u.I) * (Z - u.I)
        = star Z * Z - star Z * u.I + u.I * Z - u.I * u.I := by noncomm_ring
      _ = star Z * Z - u.I * (star Z - Z) - u.I * u.I := by
          rw [u.star_comm Z]; noncomm_ring
  have hdiff : star (Z + u.I) * (1 - star W * W) * (Z + u.I) = (-4 * u.eps) • β := by
    have h1 : star (Z + u.I) * (1 - star W * W) * (Z + u.I) =
        2 * u.I * (star Z - Z) := by
      calc star (Z + u.I) * (1 - star W * W) * (Z + u.I)
          = star (Z + u.I) * (Z + u.I) -
              (star (Z + u.I) * star W) * (W * (Z + u.I)) := by noncomm_ring
        _ = star (Z + u.I) * (Z + u.I) - star (Z - u.I) * (Z - u.I) := by
            rw [hstar_CW, hCW]
        _ = 2 * u.I * (star Z - Z) := by
            rw [hplus, hminus]; noncomm_ring
    have h2 : star Z - Z = -(2 * (u.I * β)) := by
      rw [hZct]
      dsimp [Z]
      noncomm_ring
    have hsq : u.I * u.I = (u.eps : A) := by
      rw [u.sq, zsmul_eq_mul, mul_one]
    rw [h1, h2]
    calc (2 : A) * u.I * (-(2 * (u.I * β)))
        = -((4 : A) * (u.I * u.I) * β) := by noncomm_ring
      _ = -((4 : A) * (u.eps : A) * β) := by rw [hsq]
      _ = ((-4 * u.eps : ℤ) : A) * β := by push_cast; noncomm_ring
      _ = (-4 * u.eps) • β := (zsmul_eq_mul _ _).symm
  have hRct : star ZpI_inv * star (Z + u.I) = 1 := by
    have h := congrArg star hR
    rw [star_mul, star_one] at h
    exact h
  calc (1 : A) - star W * W
      = (star ZpI_inv * star (Z + u.I)) * (1 - star W * W) * ((Z + u.I) * ZpI_inv) := by
          rw [hRct, hR, one_mul, mul_one]
    _ = star ZpI_inv * (star (Z + u.I) * (1 - star W * W) * (Z + u.I)) * ZpI_inv := by
          noncomm_ring
    _ = star ZpI_inv * ((-4 * u.eps) • β) * ZpI_inv := by rw [hdiff]
    _ = star ZpI_inv * (((-4 * u.eps : ℤ) : A) * β) * ZpI_inv := by rw [zsmul_eq_mul]
    _ = ((-4 * u.eps : ℤ) : A) * (star ZpI_inv * β * ZpI_inv) := by
          rw [← mul_assoc, ← Int.cast_comm (-4 * u.eps) (star ZpI_inv)]; noncomm_ring
    _ = (-4 * u.eps) • (star ZpI_inv * β * ZpI_inv) := (zsmul_eq_mul _ _).symm

/-- Kähler specialization (`ε = -1`): `1 - W⋆ W = 4 • (ZpI_inv⋆ β ZpI_inv)`. -/
theorem unified_cayley_kahler_case (heps : u.eps = -1)
    (X β W ZpI_inv : A)
    (hX : star X = X) (hβ : star β = β)
    (hL : ZpI_inv * ((X + u.I * β) + u.I) = 1)
    (hR : ((X + u.I * β) + u.I) * ZpI_inv = 1)
    (hW : W = ((X + u.I * β) - u.I) * ZpI_inv) :
    (1 : A) - star W * W = (4 : ℤ) • (star ZpI_inv * β * ZpI_inv) := by
  have h := unified_cayley_defect_identity u X β W ZpI_inv hX hβ hL hR hW
  rw [heps] at h
  simpa using h

/-- Para-Kähler specialization (`ε = +1`): `W⋆ W - 1 = 4 • (ZpI_inv⋆ β ZpI_inv)`. -/
theorem unified_cayley_parakahler_case (heps : u.eps = 1)
    (X β W ZpI_inv : A)
    (hX : star X = X) (hβ : star β = β)
    (hL : ZpI_inv * ((X + u.I * β) + u.I) = 1)
    (hR : ((X + u.I * β) + u.I) * ZpI_inv = 1)
    (hW : W = ((X + u.I * β) - u.I) * ZpI_inv) :
    star W * W - (1 : A) = (4 : ℤ) • (star ZpI_inv * β * ZpI_inv) := by
  have h := unified_cayley_defect_identity u X β W ZpI_inv hX hβ hL hR hW
  rw [heps] at h
  have hneg := congrArg Neg.neg h
  simpa [neg_sub, neg_zsmul] using hneg

end SignedImaginaryUnit

/-- Kähler signed imaginary unit on `ℂ` (`ε = -1`). -/
def complexSignedUnit : SignedImaginaryUnit ℂ where
  eps := -1
  eps_sq := by norm_num
  I := Complex.I
  sq := by simp [Complex.I_mul_I]
  star_eq := Complex.conj_I
  comm x := mul_comm Complex.I x

/-- Split-complex numbers `R[j]/(j² - 1)` for the para-Kähler (`ε = +1`) Cayley transform. -/
@[ext]
structure SplitComplex (R : Type*) where
  re : R
  im : R

namespace SplitComplex

section Ring

variable {R : Type*} [CommRing R]

def add (x y : SplitComplex R) : SplitComplex R := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : SplitComplex R) : SplitComplex R := ⟨-x.re, -x.im⟩
def mul (x y : SplitComplex R) : SplitComplex R :=
  ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : SplitComplex R) : SplitComplex R := ⟨x.re, -x.im⟩

instance : Zero (SplitComplex R) := ⟨⟨0, 0⟩⟩
instance : One (SplitComplex R) := ⟨⟨1, 0⟩⟩
instance : Add (SplitComplex R) := ⟨add⟩
instance : Neg (SplitComplex R) := ⟨neg⟩
instance : Sub (SplitComplex R) := ⟨fun x y => add x (neg y)⟩
instance : Mul (SplitComplex R) := ⟨mul⟩
instance : SMul ℕ (SplitComplex R) := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
instance : SMul ℤ (SplitComplex R) := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
instance : NatCast (SplitComplex R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (SplitComplex R) := ⟨fun n => ⟨n, 0⟩⟩
instance : Inhabited (SplitComplex R) := ⟨0⟩

private lemma zero_def : (0 : SplitComplex R) = ⟨0, 0⟩ := rfl
private lemma one_def : (1 : SplitComplex R) = ⟨1, 0⟩ := rfl
private lemma add_def (x y : SplitComplex R) : x + y = SplitComplex.add x y := rfl
private lemma neg_def (x : SplitComplex R) : -x = SplitComplex.neg x := rfl
private lemma mul_def (x y : SplitComplex R) : x * y = SplitComplex.mul x y := rfl
private lemma nsmul_def (n : ℕ) (x : SplitComplex R) : n • x = ⟨n * x.re, n * x.im⟩ := rfl
private lemma zsmul_def (n : ℤ) (x : SplitComplex R) : n • x = ⟨n * x.re, n * x.im⟩ := rfl
private lemma natCast_def (n : ℕ) : (n : SplitComplex R) = ⟨n, 0⟩ := rfl
private lemma intCast_def (n : ℤ) : (n : SplitComplex R) = ⟨n, 0⟩ := rfl

instance : CommRing (SplitComplex R) where
  add_assoc a b c := by ext <;> simp only [add_def, SplitComplex.add] <;> ring
  zero_add a := by ext <;> simp only [add_def, zero_def, SplitComplex.add] <;> ring
  add_zero a := by ext <;> simp only [add_def, zero_def, SplitComplex.add] <;> ring
  neg_add_cancel a := by
    ext <;> simp only [add_def, neg_def, zero_def, SplitComplex.add, SplitComplex.neg] <;> ring
  add_comm a b := by ext <;> simp only [add_def, SplitComplex.add] <;> ring
  nsmul n x := n • x
  nsmul_zero x := by ext <;> simp [nsmul_def, zero_def]
  nsmul_succ n x := by
    ext <;> simp only [nsmul_def, add_def, SplitComplex.add] <;> push_cast <;> ring
  zsmul n x := n • x
  zsmul_zero' x := by ext <;> simp [zsmul_def, zero_def]
  zsmul_succ' n x := by
    ext <;> simp only [zsmul_def, add_def, SplitComplex.add] <;> push_cast <;> ring
  zsmul_neg' n x := by
    ext <;> simp only [zsmul_def, neg_def, SplitComplex.neg] <;> push_cast <;> ring
  sub_eq_add_neg a b := rfl
  mul_assoc a b c := by ext <;> simp only [mul_def, SplitComplex.mul] <;> ring
  one_mul a := by ext <;> simp only [mul_def, one_def, SplitComplex.mul] <;> ring
  mul_one a := by ext <;> simp only [mul_def, one_def, SplitComplex.mul] <;> ring
  left_distrib a b c := by
    ext <;> simp only [mul_def, add_def, SplitComplex.mul, SplitComplex.add] <;> ring
  right_distrib a b c := by
    ext <;> simp only [mul_def, add_def, SplitComplex.mul, SplitComplex.add] <;> ring
  zero_mul a := by ext <;> simp only [mul_def, zero_def, SplitComplex.mul] <;> ring
  mul_zero a := by ext <;> simp only [mul_def, zero_def, SplitComplex.mul] <;> ring
  mul_comm a b := by ext <;> simp only [mul_def, SplitComplex.mul] <;> ring
  natCast_zero := by ext <;> simp [natCast_def, zero_def]
  natCast_succ n := by
    ext <;> simp only [natCast_def, add_def, one_def, SplitComplex.add] <;> push_cast <;> ring
  intCast_ofNat n := by ext <;> simp [intCast_def, natCast_def]
  intCast_negSucc n := by
    ext <;> simp only [intCast_def, neg_def, natCast_def, SplitComplex.neg] <;> push_cast <;> ring

instance : StarRing (SplitComplex R) where
  star := conj
  star_involutive x := by ext <;> simp [conj]
  star_mul x y := by ext <;> simp only [conj, mul_def, SplitComplex.mul] <;> ring
  star_add x y := by ext <;> simp only [conj, add_def, SplitComplex.add] <;> ring

/-- Para-Kähler signed imaginary unit on `SplitComplex R` (`ε = +1`, `j² = 1`, `star j = -j`). -/
def splitSignedUnit : SignedImaginaryUnit (SplitComplex R) where
  eps := 1
  eps_sq := by norm_num
  I := ⟨0, 1⟩
  sq := by ext <;> simp [mul_def, SplitComplex.mul, one_def, one_zsmul]
  star_eq := by ext <;> simp [Star.star, conj, neg_def, SplitComplex.neg]
  comm x := mul_comm ⟨0, 1⟩ x

end Ring

end SplitComplex

end UnifiedKahlerParaKahlerCayley

#print axioms SignedImaginaryUnit.unified_cayley_defect_identity
#print axioms SignedImaginaryUnit.unified_cayley_kahler_case
#print axioms SignedImaginaryUnit.unified_cayley_parakahler_case

section DiracKreinCPTUnitarity

variable {A : Type*} [Ring A] [StarRing A]

/-- Dirac / Krein adjoint relative to the parity involution `γ₀` (`γ₀² = 1`, `γ₀* = γ₀`):
    `X^{#_{γ₀}} = γ₀ X* γ₀`. -/
def diracAdjoint (γ₀ X : A) : A :=
  γ₀ * star X * γ₀

theorem diracAdjoint_involutive {γ₀ : A} (hsq : γ₀ * γ₀ = 1) (hsa : star γ₀ = γ₀) (X : A) :
    diracAdjoint γ₀ (diracAdjoint γ₀ X) = X := by
  unfold diracAdjoint
  simp only [star_mul, star_star, hsa]
  calc γ₀ * (γ₀ * (X * γ₀)) * γ₀
      = (γ₀ * γ₀) * X * (γ₀ * γ₀) := by noncomm_ring
    _ = 1 * X * 1 := by rw [hsq]
    _ = X := by noncomm_ring

theorem diracAdjoint_mul {γ₀ : A} (hsq : γ₀ * γ₀ = 1) (X Y : A) :
    diracAdjoint γ₀ (X * Y) = diracAdjoint γ₀ Y * diracAdjoint γ₀ X := by
  unfold diracAdjoint
  simp only [star_mul]
  calc γ₀ * (star Y * star X) * γ₀
      = γ₀ * star Y * (γ₀ * γ₀) * star X * γ₀ := by rw [hsq]; noncomm_ring
    _ = (γ₀ * star Y * γ₀) * (γ₀ * star X * γ₀) := by noncomm_ring

/-- **Dirac Conjugation = Krein Unitarity Theorem:**
    A Lorentz spinor transformation `S` preserves the Dirac–Krein inner product `γ₀`
    (`S* γ₀ S = γ₀`) if and only if `S^{#_{γ₀}} S = 1`. -/
theorem isDiracKreinUnitary_iff {γ₀ : A} (hsq : γ₀ * γ₀ = 1) (S : A) :
    diracAdjoint γ₀ S * S = 1 ↔ star S * γ₀ * S = γ₀ := by
  unfold diracAdjoint
  constructor
  · intro h
    calc star S * γ₀ * S
        = (γ₀ * γ₀) * (star S * γ₀ * S) := by rw [hsq, one_mul]
      _ = γ₀ * ((γ₀ * star S * γ₀) * S) := by noncomm_ring
      _ = γ₀ * 1 := by rw [h]
      _ = γ₀ := mul_one γ₀
  · intro h
    calc (γ₀ * star S * γ₀) * S
        = γ₀ * (star S * γ₀ * S) := by noncomm_ring
      _ = γ₀ * γ₀ := by rw [h]
      _ = 1 := hsq

omit [StarRing A] in
/-- **CPT Chirality Commutation with Lorentz Bivectors:**
    If `γ₅` anticommutes with `γ_μ` and `γ_ν`, then `γ₅` commutes with the Lorentz
    bivector generator `γ_μ γ_ν - γ_ν γ_μ`. -/
theorem cpt_commutes_lorentz_bivector (γ₅ γμ γν : A)
    (hμ : γ₅ * γμ = -(γμ * γ₅)) (hν : γ₅ * γν = -(γν * γ₅)) :
    γ₅ * (γμ * γν - γν * γμ) = (γμ * γν - γν * γμ) * γ₅ := by
  calc γ₅ * (γμ * γν - γν * γμ)
      = (γ₅ * γμ) * γν - (γ₅ * γν) * γμ := by noncomm_ring
    _ = (-(γμ * γ₅)) * γν - (-(γν * γ₅)) * γμ := by rw [hμ, hν]
    _ = -(γμ * (γ₅ * γν)) + γν * (γ₅ * γμ) := by noncomm_ring
    _ = -(γμ * (-(γν * γ₅))) + γν * (-(γμ * γ₅)) := by rw [hμ, hν]
    _ = (γμ * γν - γν * γμ) * γ₅ := by noncomm_ring

end DiracKreinCPTUnitarity

#print axioms diracAdjoint_involutive
#print axioms diracAdjoint_mul
#print axioms isDiracKreinUnitary_iff
#print axioms cpt_commutes_lorentz_bivector

end InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
