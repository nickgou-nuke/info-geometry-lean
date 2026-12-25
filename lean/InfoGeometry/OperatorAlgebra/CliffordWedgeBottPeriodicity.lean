/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.SplitCliffordPinParity
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Active `O(5,5)/Pin(5,5)` Peirce Wedge Factorization and Real Bott Periodicity

Purely noncommutative, representation-free formalization over arbitrary associative rings
`[Ring A]` and `*`-rings `[Ring A] [StarRing A]`:

1. **Active–Bath Peirce Wedge & Stabilizer Subalgebra (`O(k,k) × O(N-k,N-k) ↪ O(N,N)`)**:
   Given any Krein-self-adjoint active projector `P` (`P² = P`) and bath complement
   `Q = 1 - P`, elements commuting with `P` form the closed stabilizer subalgebra
   splitting cleanly into `P X P ⊕ Q X Q` (active wedge `⊕` bath complement).
2. **Exact Graded-to-Ungraded Clifford Untwisting & Bott Periodicity**:
   For any parity volume involution `ω` (`ω² = 1`) anticommuting with the active
   Clifford generators (`ω a = -a ω`) and commuting with the bath generators (`ω b = b ω`),
   the Bott untwisting map `bottUntwist ω b = ω * b` turns graded Clifford tensor
   products `Cl(k, k) ⊗̂ Cl(N-k, N-k)` (and `Cl(8, 0) ⊗̂ Cl(p, q)` for Bott 8-periodicity)
   into commuting ungraded algebra factors while preserving all quadratic signatures
   `(ω b)² = b²` and mutual anticommutation.
3. **Milnor Bott-Clock Commutant Hierarchy**:
   Algebraic steps moving around the real Bott clock:
   - Quaternionic / symplectic step (`J₁² = -1, J₂² = -1, J₁ J₂ + J₂ J₁ = 0 ⇒ J₃ = J₁ J₂`
     with `J₃² = -1`, encoding `O(2N)/U(N) → U(2N)/Sp(N)` commutant reduction).
   - Split-quaternionic / para-Kähler step (`η² = 1, J² = -1, η J + J η = 0 ⇒ K = η J`
     with `K² = +1`, encoding the Krein para-Kähler polarization).
-/

namespace InfoGeometry.OperatorAlgebra.CliffordWedgeBottPeriodicity

/-! ## Part 1: Active–Bath Peirce Wedge and Stabilizer Subalgebra -/

section ActiveBathWedge

variable {A : Type*} [Ring A]

/-- Bath complement projector `Q = 1 - P` of an active Peirce projector `P`. -/
def bathProj (P : A) : A := 1 - P

theorem bathProj_idem {P : A} (hP : P * P = P) :
    bathProj P * bathProj P = bathProj P := by
  dsimp only [bathProj]
  calc
    (1 - P) * (1 - P) = 1 - 2 * P + P * P := by noncomm_ring
    _ = 1 - 2 * P + P := by rw [hP]
    _ = 1 - P := by noncomm_ring

theorem active_mul_bath {P : A} (hP : P * P = P) : P * bathProj P = 0 := by
  dsimp only [bathProj]
  calc
    P * (1 - P) = P - P * P := by noncomm_ring
    _ = 0 := by rw [hP, sub_self]

theorem bath_mul_active {P : A} (hP : P * P = P) : bathProj P * P = 0 := by
  dsimp only [bathProj]
  calc
    (1 - P) * P = P - P * P := by noncomm_ring
    _ = 0 := by rw [hP, sub_self]

theorem active_add_bath (P : A) : P + bathProj P = 1 := by
  dsimp only [bathProj]
  abel

theorem kreinAdj_bathProj [StarRing A] {η P : A} (hη : η * η = 1)
    (hPsa : RecursivePeirceTowerFiveGrading.kreinAdj η P = P) :
    RecursivePeirceTowerFiveGrading.kreinAdj η (bathProj P) = bathProj P := by
  dsimp only [bathProj]
  rw [RecursivePeirceTowerFiveGrading.kreinAdj_sub,
    RecursivePeirceTowerFiveGrading.kreinAdj_one hη, hPsa]

/-- Active–bath stabilizer subalgebra `O(k,k) × O(N-k,N-k)` closure under multiplication. -/
theorem stabilizer_mul_closed {P X Y : A}
    (hX : P * X = X * P) (hY : P * Y = Y * P) :
    P * (X * Y) = (X * Y) * P := by
  rw [← mul_assoc, hX, mul_assoc, hY, ← mul_assoc]

theorem stabilizer_comm_bath {P X : A} (hX : P * X = X * P) :
    bathProj P * X = X * bathProj P := by
  dsimp only [bathProj]
  calc
    (1 - P) * X = X - P * X := by noncomm_ring
    _ = X - X * P := by rw [hX]
    _ = X * (1 - P) := by noncomm_ring

/-- Every stabilizer element splits cleanly into active-wedge + bath-complement blocks. -/
theorem stabilizer_block_decomp {P X : A} (hP : P * P = P) (hX : P * X = X * P) :
    P * X * P + bathProj P * X * bathProj P = X := by
  have h1 : P * X * P = P * X := by rw [hX, mul_assoc, hP, ← hX]
  have h2 : bathProj P * X * bathProj P = bathProj P * X := by
    rw [stabilizer_comm_bath hX, mul_assoc, bathProj_idem hP, ← stabilizer_comm_bath hX]
  rw [h1, h2, ← add_mul, active_add_bath, one_mul]

/-- Active and bath sectors multiply orthogonally inside the stabilizer subalgebra. -/
theorem stabilizer_active_mul_bath {P X Y : A} (hP : P * P = P)
    (hX : P * X = X * P) :
    (P * X * P) * (bathProj P * Y * bathProj P) = 0 := by
  calc
    (P * X * P) * (bathProj P * Y * bathProj P)
        = P * X * (P * bathProj P) * Y * bathProj P := by noncomm_ring
    _ = 0 := by rw [active_mul_bath hP]; simp

theorem stabilizer_kreinAdj_closed [StarRing A] {η P X : A}
    (hη : η * η = 1) (hPsa : RecursivePeirceTowerFiveGrading.kreinAdj η P = P)
    (hX : P * X = X * P) :
    P * RecursivePeirceTowerFiveGrading.kreinAdj η X =
      RecursivePeirceTowerFiveGrading.kreinAdj η X * P := by
  calc
    P * RecursivePeirceTowerFiveGrading.kreinAdj η X
        = RecursivePeirceTowerFiveGrading.kreinAdj η P *
            RecursivePeirceTowerFiveGrading.kreinAdj η X := by rw [hPsa]
    _ = RecursivePeirceTowerFiveGrading.kreinAdj η (X * P) := by
          rw [← RecursivePeirceTowerFiveGrading.kreinAdj_mul hη]
    _ = RecursivePeirceTowerFiveGrading.kreinAdj η (P * X) := by rw [hX]
    _ = RecursivePeirceTowerFiveGrading.kreinAdj η X *
          RecursivePeirceTowerFiveGrading.kreinAdj η P := by
          rw [RecursivePeirceTowerFiveGrading.kreinAdj_mul hη]
    _ = RecursivePeirceTowerFiveGrading.kreinAdj η X * P := by rw [hPsa]

end ActiveBathWedge

/-! ## Part 2: Exact Graded-to-Ungraded Clifford Untwisting & Bott Periodicity -/

section CliffordUntwistingBott

variable {A : Type*} [Ring A]

/-- Total Fock parity `Γ_tot = Γ_act * Γ_bath` squares to `1` whenever active and bath
parities commute and square to `1`. -/
theorem totalParity_sq {Γ₁ Γ₂ : A}
    (h₁ : Γ₁ * Γ₁ = 1) (h₂ : Γ₂ * Γ₂ = 1) (hcomm : Γ₁ * Γ₂ = Γ₂ * Γ₁) :
    (Γ₁ * Γ₂) * (Γ₁ * Γ₂) = 1 := by
  calc
    (Γ₁ * Γ₂) * (Γ₁ * Γ₂) = Γ₁ * (Γ₂ * Γ₁) * Γ₂ := by noncomm_ring
    _ = Γ₁ * (Γ₁ * Γ₂) * Γ₂ := by rw [hcomm]
    _ = (Γ₁ * Γ₁) * (Γ₂ * Γ₂) := by noncomm_ring
    _ = 1 := by rw [h₁, h₂, mul_one]

/-- Total parity anticommutes with odd elements of the active factor (assuming bath parity
commutes with the active factor). -/
theorem totalParity_anticomm_active {Γ₁ Γ₂ a : A}
    (hodd : Γ₁ * a = -a * Γ₁) (hcomm : Γ₂ * a = a * Γ₂) :
    (Γ₁ * Γ₂) * a = -a * (Γ₁ * Γ₂) := by
  calc
    (Γ₁ * Γ₂) * a = Γ₁ * (Γ₂ * a) := by rw [mul_assoc]
    _ = Γ₁ * (a * Γ₂) := by rw [hcomm]
    _ = (Γ₁ * a) * Γ₂ := by rw [← mul_assoc]
    _ = (-a * Γ₁) * Γ₂ := by rw [hodd]
    _ = -a * (Γ₁ * Γ₂) := by noncomm_ring

/-- Total parity anticommutes with odd elements of the bath factor. -/
theorem totalParity_anticomm_bath {Γ₁ Γ₂ b : A}
    (hodd : Γ₂ * b = -b * Γ₂) (hcomm : Γ₁ * b = b * Γ₁) :
    (Γ₁ * Γ₂) * b = -b * (Γ₁ * Γ₂) := by
  calc
    (Γ₁ * Γ₂) * b = Γ₁ * (Γ₂ * b) := by rw [mul_assoc]
    _ = Γ₁ * (-b * Γ₂) := by rw [hodd]
    _ = -(Γ₁ * b) * Γ₂ := by noncomm_ring
    _ = -(b * Γ₁) * Γ₂ := by rw [hcomm]
    _ = -b * (Γ₁ * Γ₂) := by noncomm_ring

/-- Bott untwisting map `b ↦ ω * b` converting a graded Clifford tensor product
`Cl_act ⊗̂ Cl_bath` (or `Cl(8,0) ⊗̂ Cl(p,q)` in Bott 8-periodicity) into a commuting
ungraded tensor product `Cl_act ⊗ Cl_bath`. -/
def bottUntwist (ω b : A) : A := ω * b

/-- Untwisted bath generators commute with every anticommuting active generator `a`. -/
theorem bottUntwist_comm_active {ω a b : A}
    (hωa : ω * a = -a * ω) (hab : a * b + b * a = 0) :
    a * bottUntwist ω b = bottUntwist ω b * a := by
  have haω : a * ω = -(ω * a) := by
    calc
      a * ω = -(-a * ω) := by simp
      _ = -(ω * a) := by rw [← hωa]
  have hba : a * b = -(b * a) := eq_neg_of_add_eq_zero_left hab
  dsimp only [bottUntwist]
  calc
    a * (ω * b) = (a * ω) * b := by rw [← mul_assoc]
    _ = (-(ω * a)) * b := by rw [haω]
    _ = -(ω * (a * b)) := by noncomm_ring
    _ = -(ω * (-(b * a))) := by rw [hba]
    _ = (ω * b) * a := by noncomm_ring

/-- Untwisting preserves every Clifford quadratic form `(ω b)² = b²`. -/
theorem bottUntwist_sq {ω b : A} (hωsq : ω * ω = 1) (hωb : ω * b = b * ω) :
    bottUntwist ω b * bottUntwist ω b = b * b := by
  dsimp only [bottUntwist]
  calc
    (ω * b) * (ω * b) = ω * (b * ω) * b := by noncomm_ring
    _ = ω * (ω * b) * b := by rw [hωb]
    _ = (ω * ω) * (b * b) := by noncomm_ring
    _ = b * b := by rw [hωsq, one_mul]

/-- Untwisting preserves mutual Clifford anticommutation inside the bath / `Cl(p, q)` factor. -/
theorem bottUntwist_anticomm {ω b₁ b₂ : A} (hωsq : ω * ω = 1)
    (hωb₁ : ω * b₁ = b₁ * ω) (hωb₂ : ω * b₂ = b₂ * ω)
    (hanti : b₁ * b₂ + b₂ * b₁ = 0) :
    bottUntwist ω b₁ * bottUntwist ω b₂ + bottUntwist ω b₂ * bottUntwist ω b₁ = 0 := by
  dsimp only [bottUntwist]
  calc
    (ω * b₁) * (ω * b₂) + (ω * b₂) * (ω * b₁)
        = ω * (b₁ * ω) * b₂ + ω * (b₂ * ω) * b₁ := by noncomm_ring
    _ = ω * (ω * b₁) * b₂ + ω * (ω * b₂) * b₁ := by rw [hωb₁, hωb₂]
    _ = (ω * ω) * (b₁ * b₂ + b₂ * b₁) := by noncomm_ring
    _ = 0 := by rw [hωsq, one_mul, hanti]

end CliffordUntwistingBott

/-! ## Part 3: Milnor Bott-Clock Commutant Hierarchy -/

section BottClockHierarchy

variable {A : Type*} [Ring A]

/-- **Quaternionic / Symplectic Bott-Clock Step (`O/U → U/Sp`)**:
Two anticommuting complex structures `J₁, J₂` generate a third complex structure
`J₃ = J₁ * J₂` satisfying `J₃² = -1` and anticommuting with both `J₁` and `J₂`. -/
theorem bottClock_quat_sq {J₁ J₂ : A}
    (h₁ : J₁ * J₁ = -1) (h₂ : J₂ * J₂ = -1) (hanti : J₁ * J₂ + J₂ * J₁ = 0) :
    (J₁ * J₂) * (J₁ * J₂) = -1 := by
  have h₂₁ : J₂ * J₁ = -(J₁ * J₂) := eq_neg_of_add_eq_zero_right hanti
  calc
    (J₁ * J₂) * (J₁ * J₂) = J₁ * (J₂ * J₁) * J₂ := by noncomm_ring
    _ = J₁ * (-(J₁ * J₂)) * J₂ := by rw [h₂₁]
    _ = -((J₁ * J₁) * (J₂ * J₂)) := by noncomm_ring
    _ = -((-1) * (-1)) := by rw [h₁, h₂]
    _ = -1 := by simp

theorem bottClock_quat_anticomm_left {J₁ J₂ : A}
    (h₁ : J₁ * J₁ = -1) (hanti : J₁ * J₂ + J₂ * J₁ = 0) :
    J₁ * (J₁ * J₂) + (J₁ * J₂) * J₁ = 0 := by
  have h₂₁ : J₂ * J₁ = -(J₁ * J₂) := eq_neg_of_add_eq_zero_right hanti
  calc
    J₁ * (J₁ * J₂) + (J₁ * J₂) * J₁ = (J₁ * J₁) * J₂ + J₁ * (J₂ * J₁) := by noncomm_ring
    _ = (-1) * J₂ + J₁ * (-(J₁ * J₂)) := by rw [h₁, h₂₁]
    _ = -J₂ - (J₁ * J₁) * J₂ := by noncomm_ring
    _ = -J₂ - (-1) * J₂ := by rw [h₁]
    _ = 0 := by noncomm_ring

theorem bottClock_quat_anticomm_right {J₁ J₂ : A}
    (h₂ : J₂ * J₂ = -1) (hanti : J₁ * J₂ + J₂ * J₁ = 0) :
    J₂ * (J₁ * J₂) + (J₁ * J₂) * J₂ = 0 := by
  have h₂₁ : J₂ * J₁ = -(J₁ * J₂) := eq_neg_of_add_eq_zero_right hanti
  calc
    J₂ * (J₁ * J₂) + (J₁ * J₂) * J₂ = (J₂ * J₁) * J₂ + J₁ * (J₂ * J₂) := by noncomm_ring
    _ = (-(J₁ * J₂)) * J₂ + J₁ * (-1) := by rw [h₂₁, h₂]
    _ = -(J₁ * (J₂ * J₂)) - J₁ := by noncomm_ring
    _ = -(J₁ * (-1)) - J₁ := by rw [h₂]
    _ = 0 := by noncomm_ring

theorem comm_quatThird_of_comm {J₁ J₂ X : A}
    (hX₁ : J₁ * X = X * J₁) (hX₂ : J₂ * X = X * J₂) :
    (J₁ * J₂) * X = X * (J₁ * J₂) := by
  rw [mul_assoc, hX₂, ← mul_assoc, hX₁, mul_assoc]

/-- **Split-Quaternion / Para-Kähler Bott Step**:
An involution `η² = 1` anticommuting with a complex structure `J² = -1` generates the
paracomplex / split-quaternionic reflection `K = η * J` with `K² = +1`. -/
theorem bottClock_splitQuat_sq {η J : A}
    (hη : η * η = 1) (hJ : J * J = -1) (hanti : η * J + J * η = 0) :
    (η * J) * (η * J) = 1 := by
  have hJη : J * η = -(η * J) := eq_neg_of_add_eq_zero_right hanti
  calc
    (η * J) * (η * J) = η * (J * η) * J := by noncomm_ring
    _ = η * (-(η * J)) * J := by rw [hJη]
    _ = -((η * η) * (J * J)) := by noncomm_ring
    _ = -(1 * (-1)) := by rw [hη, hJ]
    _ = 1 := by simp

theorem bottClock_splitQuat_anticomm_eta {η J : A}
    (hη : η * η = 1) (hanti : η * J + J * η = 0) :
    η * (η * J) + (η * J) * η = 0 := by
  have hJη : J * η = -(η * J) := eq_neg_of_add_eq_zero_right hanti
  calc
    η * (η * J) + (η * J) * η = (η * η) * J + η * (J * η) := by noncomm_ring
    _ = 1 * J + η * (-(η * J)) := by rw [hη, hJη]
    _ = J - (η * η) * J := by noncomm_ring
    _ = J - 1 * J := by rw [hη]
    _ = 0 := by noncomm_ring

theorem bottClock_splitQuat_anticomm_J {η J : A}
    (hJ : J * J = -1) (hanti : η * J + J * η = 0) :
    J * (η * J) + (η * J) * J = 0 := by
  have hJη : J * η = -(η * J) := eq_neg_of_add_eq_zero_right hanti
  calc
    J * (η * J) + (η * J) * J = (J * η) * J + η * (J * J) := by noncomm_ring
    _ = (-(η * J)) * J + η * (-1) := by rw [hJη, hJ]
    _ = -(η * (J * J)) - η := by noncomm_ring
    _ = -(η * (-1)) - η := by rw [hJ]
    _ = 0 := by noncomm_ring

end BottClockHierarchy

end InfoGeometry.OperatorAlgebra.CliffordWedgeBottPeriodicity
