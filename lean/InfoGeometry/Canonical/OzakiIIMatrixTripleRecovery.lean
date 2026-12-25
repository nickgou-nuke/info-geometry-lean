/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import InfoGeometry.Canonical.OzakiIICRTExactness

/-!
# Exact Garner recovery for triple matrix products

This file composes per-modulus congruence of three finite integer matrix
factors with the canonical Garner reconstruction theorem. The result is exact
entrywise recovery of the triple product from arbitrary residue representatives
whose product computation is correct modulo each positive pairwise-coprime
modulus. It does not assume a particular quantizer or hardware implementation.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.OzakiIIMatrixTripleRecovery

open scoped BigOperators Matrix
open InfoGeometry.Canonical.OzakiIICRTExactness

/-- Exact centered Garner recovery of a rectangular triple matrix product.

For each modulus, the three residue matrices represent the corresponding
integer matrices, and `D_res` represents their product modulo that modulus.
If each exact target entry lies in the unique symmetric range for the product
of the moduli, Garner reconstruction followed by canonical symmetric centering
recovers that entry exactly. -/
theorem ozaki_ii_garner_matrix_triple_exact_recovery
    {p q r w : ℕ}
    (ms : List ℕ)
    (hpos : ∀ m ∈ ms, 0 < m)
    (hpair : ms.Pairwise Nat.Coprime)
    (A : Matrix (Fin p) (Fin q) ℤ)
    (B : Matrix (Fin q) (Fin r) ℤ)
    (C : Matrix (Fin r) (Fin w) ℤ)
    (A_res : ℕ → Matrix (Fin p) (Fin q) ℤ)
    (B_res : ℕ → Matrix (Fin q) (Fin r) ℤ)
    (C_res : ℕ → Matrix (Fin r) (Fin w) ℤ)
    (D_res : ℕ → Matrix (Fin p) (Fin w) ℤ)
    (hA : ∀ m ∈ ms, ∀ i j, A_res m i j ≡ A i j [ZMOD (m : ℤ)])
    (hB : ∀ m ∈ ms, ∀ i j, B_res m i j ≡ B i j [ZMOD (m : ℤ)])
    (hC : ∀ m ∈ ms, ∀ i j, C_res m i j ≡ C i j [ZMOD (m : ℤ)])
    (hD : ∀ m ∈ ms, ∀ i l,
      D_res m i l ≡ (A_res m * B_res m * C_res m) i l [ZMOD (m : ℤ)])
    (hbound : ∀ i l, 2 * |(A * B * C) i l| < (ms.prod : ℤ)) :
    ∀ i l,
      symmetricCenter ms.prod
        (garnerReconstruct ms
          (ms.map fun m => D_res m i l % (m : ℤ))) = (A * B * C) i l := by
  intro i l
  apply ozaki_ii_garner_exact_recovery_of_residue_congruence
    ms hpos hpair ((A * B * C) i l) (hbound i l) (fun m => D_res m i l)
  intro m hm
  have hAB : ∀ j, (A_res m * B_res m) i j ≡ (A * B) i j [ZMOD (m : ℤ)] := by
    intro j
    simp only [Matrix.mul_apply]
    apply Int.ModEq.sum
    intro k _
    exact (hA m hm i k).mul (hB m hm k j)
  have hABC : (A_res m * B_res m * C_res m) i l ≡
      (A * B * C) i l [ZMOD (m : ℤ)] := by
    simp only [Matrix.mul_apply]
    apply Int.ModEq.sum
    intro j _
    exact (hAB j).mul (hC m hm j l)
  exact (hD m hm i l).trans hABC

end InfoGeometry.Canonical.OzakiIIMatrixTripleRecovery
