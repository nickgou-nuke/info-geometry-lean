/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib

set_option autoImplicit false

/-!
# Elementary arithmetic of the fixed fourth-power modulus

These are finite integer-arithmetic consequences of the residue class used in
the GRH proof source. They establish the residue conditions supplied to the
analytic criterion. They do not identify quadratic residue symbols or prove
that primes split in a number field.
-/

namespace InfoGeometry.Arithmetic.PrimeErrorNonvanishing

/-- The modulus factors as the prime powers and odd primes used in the
admissibility condition. -/
theorem admissible_modulus_factorization :
    18480 = 2 ^ 4 * 3 * 5 * 7 * 11 := by norm_num

/-- The residue `9239 mod 18480` implies the required `7 mod 8` condition. -/
theorem admissible_residue_mod_eight (d : ℕ)
    (hd : d % 18480 = 9239) : d % 8 = 7 := by
  rw [← Nat.mod_mod_of_dvd d (by decide : 8 ∣ 18480), hd]

/-- Every natural number in the residue class `9239 mod 18480` is coprime to
the modulus. -/
theorem admissible_residue_coprime (d : ℕ)
    (hd : d % 18480 = 9239) : Nat.Coprime d 18480 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hd]
  norm_num

end InfoGeometry.Arithmetic.PrimeErrorNonvanishing
