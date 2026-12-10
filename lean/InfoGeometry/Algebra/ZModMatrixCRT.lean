/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
set_option autoImplicit false

open scoped Function

/-!
# CRT for matrix rings over `ZMod` (Core B.1, ring-theoretic form)

Corrected statement of the "Ozaki II CRT" claim, translated from prose to math:

For pairwise coprime moduli `a i` (in general prime powers `p_s ^ e_s`, not
only distinct primes — the isomorphism `ZMod M ≃+* ∏ ZMod (p_s ^ e_s)` holds
exactly when the moduli are pairwise coprime), the entrywise projection

  `Φ : Mₙ(ZMod (∏ i, a i)) → ∏ i, Mₙ(ZMod (a i))`

is a **ring isomorphism**, hence preserves the *non-commutative* matrix product:
`Φ (A * B) i = Φ A i * Φ B i` in each residue component. This holds because
matrix ring operations are entrywise and each `ZMod (a i)` is a commutative
ring — never because matrices are diagonalized by Fourier characters.

The scalar product CRT is Mathlib's `ZMod.prodEquivPi`; the binary version is
`ZMod.chineseRemainder`. The matrix lift uses `RingEquiv.mapMatrix` and the
entrywise product split `Matrix.piRingEquiv` (plus the two-factor
`matrixProdRingEquiv` below). This is pure commutative ring arithmetic — no
Galois traces, Dirichlet characters, or Weil representations are involved.
-/

namespace InfoGeometry.Algebra.ZModMatrixCRT

variable {n : Type*} [Fintype n] [DecidableEq n]

def matrixProdToFun (R S : Type*) [Semiring R] [Semiring S] (M : Matrix n n (R × S)) :
    Matrix n n R × Matrix n n S :=
  ((RingHom.fst R S).mapMatrix M, (RingHom.snd R S).mapMatrix M)

def matrixProdInvFun (R S : Type*) [Semiring R] [Semiring S]
    (p : Matrix n n R × Matrix n n S) : Matrix n n (R × S) :=
  Matrix.of fun i j => (p.1 i j, p.2 i j)

/-- Matrix rings over a product split entrywise:
`Mₙ(R × S) ≃+* Mₙ(R) × Mₙ(S)`. -/
def matrixProdRingEquiv (R S : Type*) [Semiring R] [Semiring S] :
    Matrix n n (R × S) ≃+* Matrix n n R × Matrix n n S where
  toFun := matrixProdToFun R S
  invFun := matrixProdInvFun R S
  left_inv M := by
    ext i j
    · simp [matrixProdToFun, matrixProdInvFun, RingHom.mapMatrix_apply, RingHom.coe_fst,
        Matrix.map_apply, Matrix.of_apply]
    · simp [matrixProdToFun, matrixProdInvFun, RingHom.mapMatrix_apply, RingHom.coe_snd,
        Matrix.map_apply, Matrix.of_apply]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · ext i j
      simp [matrixProdToFun, matrixProdInvFun, RingHom.mapMatrix_apply, RingHom.coe_fst,
        Matrix.map_apply, Matrix.of_apply]
    · ext i j
      simp [matrixProdToFun, matrixProdInvFun, RingHom.mapMatrix_apply, RingHom.coe_snd,
        Matrix.map_apply, Matrix.of_apply]
  map_mul' M N :=
    Prod.ext ((RingHom.fst R S).mapMatrix.map_mul M N) ((RingHom.snd R S).mapMatrix.map_mul M N)
  map_add' M N :=
    Prod.ext ((RingHom.fst R S).mapMatrix.map_add M N) ((RingHom.snd R S).mapMatrix.map_add M N)

/-- Two-coprime-moduli CRT for matrix rings: the entrywise projection
`Mₙ(ZMod (m*q)) → Mₙ(ZMod m) × Mₙ(ZMod q)` is a ring isomorphism, so the
(non-commutative) matrix product is computed exactly in each residue component. -/
def zmodMatrixCRT {m q : ℕ} (h : m.Coprime q) :
    Matrix n n (ZMod (m * q)) ≃+* Matrix n n (ZMod m) × Matrix n n (ZMod q) :=
  (ZMod.chineseRemainder h).mapMatrix.trans (matrixProdRingEquiv (ZMod m) (ZMod q))

theorem zmodMatrixCRT_mul {m q : ℕ} (h : m.Coprime q)
    (A B : Matrix n n (ZMod (m * q))) :
    zmodMatrixCRT h (A * B) = zmodMatrixCRT h A * zmodMatrixCRT h B :=
  map_mul _ _ _

/-- Finite-product CRT for matrix rings over `ZMod`. -/
noncomputable def zmodMatrixPiCRT {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) :
    Matrix n n (ZMod (∏ i, a i)) ≃+* ∀ i, Matrix n n (ZMod (a i)) :=
  (ZMod.prodEquivPi a h).mapMatrix.trans Matrix.piRingEquiv

theorem zmodMatrixPiCRT_mul {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (h : Pairwise (Nat.Coprime on a)) (A B : Matrix n n (ZMod (∏ i, a i))) (i : ι) :
    zmodMatrixPiCRT a h (A * B) i = zmodMatrixPiCRT a h A i * zmodMatrixPiCRT a h B i := by
  rw [map_mul]
  rfl

end InfoGeometry.Algebra.ZModMatrixCRT

#print axioms InfoGeometry.Algebra.ZModMatrixCRT.matrixProdRingEquiv
#print axioms InfoGeometry.Algebra.ZModMatrixCRT.zmodMatrixCRT
#print axioms InfoGeometry.Algebra.ZModMatrixCRT.zmodMatrixCRT_mul
#print axioms InfoGeometry.Algebra.ZModMatrixCRT.zmodMatrixPiCRT
#print axioms InfoGeometry.Algebra.ZModMatrixCRT.zmodMatrixPiCRT_mul
