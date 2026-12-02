import Mathlib.Data.Bool.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Finite C/P/T bookkeeping group

This file formalizes only the finite algebraic bookkeeping behind three
commuting involutive labels:

* charge conjugation `C`;
* parity `P`;
* time reversal `T`.

The carrier is `Fin 3 → Bool`, with composition given by bitwise XOR, realizing
the discrete `Z₂ × Z₂ × Z₂` C/P/T group, together with the complex-Hilbert
antiunitary operator interface (`AntiunitaryOperator`), the unconditional
Kramers' orthogonality theorem `kramers_orthogonal_of_sq_neg_one` for any
fermionic `T² = -1` antiunitary time-reversal operator, and its concrete
spin-1/2 realization `fermionicTimeReversal` on `EuclideanSpace ℂ (Fin 2)`.
Physical interaction-specific conservation/violation laws remain external.
-/

namespace InfoGeometry.Canonical.DiscreteCPTGroup

/-! ## Mathlib-native `Z₂³` carrier -/

/--
The canonical abstract finite C/P/T bookkeeping group, written additively as
the three-dimensional vector space over `ZMod 2`.
-/
abbrev CPTZ2 : Type :=
  Fin 3 → ZMod 2

/-- Elementary `Z₂³` generator at one coordinate. -/
def z2Generator (i : Fin 3) : CPTZ2 :=
  fun j => if j = i then 1 else 0

/-- Charge-conjugation coordinate in the abstract `Z₂³` bookkeeping group. -/
def z2C : CPTZ2 :=
  z2Generator 0

/-- Parity coordinate in the abstract `Z₂³` bookkeeping group. -/
def z2P : CPTZ2 :=
  z2Generator 1

/-- Time-reversal coordinate in the abstract `Z₂³` bookkeeping group. -/
def z2T : CPTZ2 :=
  z2Generator 2

/-- Every elementary coordinate has order two. -/
@[simp]
theorem z2Generator_add_self (i : Fin 3) :
    z2Generator i + z2Generator i = 0 := by
  funext j
  by_cases h : j = i
  · simp [z2Generator, h, CharTwo.add_self_eq_zero]
  · simp [z2Generator, h]

@[simp]
theorem z2C_add_self :
    z2C + z2C = 0 := by
  simp [z2C]

@[simp]
theorem z2P_add_self :
    z2P + z2P = 0 := by
  simp [z2P]

@[simp]
theorem z2T_add_self :
    z2T + z2T = 0 := by
  simp [z2T]

theorem z2C_add_z2P_comm :
    z2C + z2P = z2P + z2C := by
  ext i
  simp [add_comm]

theorem z2C_add_z2T_comm :
    z2C + z2T = z2T + z2C := by
  ext i
  simp [add_comm]

theorem z2P_add_z2T_comm :
    z2P + z2T = z2T + z2P := by
  ext i
  simp [add_comm]

/-- The native abstract C/P/T bookkeeping carrier has eight elements. -/
theorem card_CPTZ2 :
    Fintype.card CPTZ2 = 8 := by
  simp [CPTZ2, ZMod.card]

/--
Every abstract C/P/T bookkeeping element decomposes uniquely by its three
`ZMod 2` coordinates.
-/
theorem z2_decompose (g : CPTZ2) :
    g = g 0 • z2C + g 1 • z2P + g 2 • z2T := by
  funext i
  fin_cases i <;> simp [z2C, z2P, z2T, z2Generator]

/-! ## Labels and elements -/

/-- The three elementary discrete-symmetry labels. -/
inductive CPTLabel where
  | C
  | P
  | T
  deriving DecidableEq, Repr

/-- Convert a label to its bit coordinate. -/
def CPTLabel.toFin3 : CPTLabel → Fin 3
  | .C => 0
  | .P => 1
  | .T => 2

/-- A finite C/P/T group element is a three-bit address. -/
abbrev CPTElement : Type :=
  Fin 3 → Bool

/-- Identity element: no C/P/T flip is active. -/
def E : CPTElement :=
  fun _ => false

/-- Bitwise XOR composition. -/
def cptMul (g h : CPTElement) : CPTElement :=
  fun i => Bool.xor (g i) (h i)

/-- Elementary generator at one coordinate. -/
def generator (label : CPTLabel) : CPTElement :=
  fun i => i = label.toFin3

/-- Charge conjugation bit. -/
def C : CPTElement :=
  generator .C

/-- Parity bit. -/
def P : CPTElement :=
  generator .P

/-- Time-reversal bit. -/
def T : CPTElement :=
  generator .T

/-- Combined `CP`. -/
def CP : CPTElement :=
  cptMul C P

/-- Combined `CT`. -/
def CT : CPTElement :=
  cptMul C T

/-- Combined `PT`. -/
def PT : CPTElement :=
  cptMul P T

/-- Combined `CPT`. -/
def CPT : CPTElement :=
  cptMul (cptMul C P) T

/-! ## Finite group laws -/

@[simp]
theorem cptMul_apply (g h : CPTElement) (i : Fin 3) :
    cptMul g h i = Bool.xor (g i) (h i) :=
  rfl

@[simp]
theorem cptMul_E_left (g : CPTElement) :
    cptMul E g = g := by
  funext i
  simp [cptMul, E]

@[simp]
theorem cptMul_E_right (g : CPTElement) :
    cptMul g E = g := by
  funext i
  cases hgi : g i <;> simp [cptMul, E, hgi]

theorem cptMul_assoc (g h k : CPTElement) :
    cptMul (cptMul g h) k = cptMul g (cptMul h k) := by
  funext i
  cases g i <;> cases h i <;> cases k i <;> simp [cptMul]

theorem cptMul_comm (g h : CPTElement) :
    cptMul g h = cptMul h g := by
  funext i
  cases hg : g i <;> cases hh : h i <;> simp [cptMul, hg, hh]

/-- Every element is its own inverse. -/
@[simp]
theorem cptMul_self (g : CPTElement) :
    cptMul g g = E := by
  funext i
  cases g i <;> simp [cptMul, E]

/-- The finite C/P/T bookkeeping forms an elementary abelian two-group. -/
theorem elementary_abelian_two_group_laws (g h k : CPTElement) :
    cptMul E g = g
      ∧ cptMul g E = g
      ∧ cptMul (cptMul g h) k = cptMul g (cptMul h k)
      ∧ cptMul g h = cptMul h g
      ∧ cptMul g g = E := by
  exact ⟨cptMul_E_left g, cptMul_E_right g, cptMul_assoc g h k,
    cptMul_comm g h, cptMul_self g⟩

/-! ## C, P, T readbacks -/

@[simp]
theorem C_sq :
    cptMul C C = E :=
  cptMul_self C

@[simp]
theorem P_sq :
    cptMul P P = E :=
  cptMul_self P

@[simp]
theorem T_sq :
    cptMul T T = E :=
  cptMul_self T

theorem C_comm_P :
    cptMul C P = cptMul P C :=
  cptMul_comm C P

theorem C_comm_T :
    cptMul C T = cptMul T C :=
  cptMul_comm C T

theorem P_comm_T :
    cptMul P T = cptMul T P :=
  cptMul_comm P T

@[simp]
theorem CPT_sq :
    cptMul CPT CPT = E :=
  cptMul_self CPT

/--
The eight named C/P/T combinations exhaust the three-bit finite carrier.
-/
theorem cases_eq_named
    (g : CPTElement) :
    g = E ∨ g = C ∨ g = P ∨ g = T ∨ g = CP ∨ g = CT ∨ g = PT ∨ g = CPT := by
  cases h0 : g 0 <;> cases h1 : g 1 <;> cases h2 : g 2
  · left
    funext i
    fin_cases i <;> simp [E, h0, h1, h2]
  · right; right; right; left
    funext i
    fin_cases i <;> simp [T, generator, CPTLabel.toFin3, h0, h1, h2]
  · right; right; left
    funext i
    fin_cases i <;> simp [P, generator, CPTLabel.toFin3, h0, h1, h2]
  · right; right; right; right; right; right; left
    funext i
    fin_cases i <;> simp [PT, P, T, generator, CPTLabel.toFin3, cptMul, h0, h1, h2]
  · right; left
    funext i
    fin_cases i <;> simp [C, generator, CPTLabel.toFin3, h0, h1, h2]
  · right; right; right; right; right; left
    funext i
    fin_cases i <;> simp [CT, C, T, generator, CPTLabel.toFin3, cptMul, h0, h1, h2]
  · right; right; right; right; left
    funext i
    fin_cases i <;> simp [CP, C, P, generator, CPTLabel.toFin3, cptMul, h0, h1, h2]
  · right; right; right; right; right; right; right
    funext i
    fin_cases i <;> simp [CPT, C, P, T, generator, CPTLabel.toFin3, cptMul, h0, h1, h2]

/-! ## Antiunitary Time Reversal and Fermionic `T² = -1` Kramers Orthogonality -/

section AntiunitaryTimeReversal

/-- An antiunitary operator on a complex inner-product space: additive,
conjugate-homogeneous, and conjugate-preserving on the inner product. -/
structure AntiunitaryOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  toFun : H → H
  map_add' : ∀ x y : H, toFun (x + y) = toFun x + toFun y
  map_smul_conj' : ∀ (c : ℂ) (x : H), toFun (c • x) = star c • toFun x
  inner_map_map' : ∀ x y : H, inner ℂ (toFun x) (toFun y) = star (inner ℂ x y)

instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    CoeFun (AntiunitaryOperator H) (fun _ => H → H) :=
  ⟨AntiunitaryOperator.toFun⟩

/-- **Kramers' Orthogonality Theorem**:
Any antiunitary operator `Θ` satisfying `Θ (Θ v) = -v` forces every state `v`
to be strictly orthogonal to its time-reversed partner `Θ v`. -/
theorem kramers_orthogonal_of_sq_neg_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Θ : AntiunitaryOperator H) (hsq : ∀ v : H, Θ (Θ v) = -v) (v : H) :
    inner ℂ v (Θ v) = 0 := by
  have h1 : inner ℂ (Θ v) (Θ (Θ v)) = star (inner ℂ v (Θ v)) :=
    Θ.inner_map_map' v (Θ v)
  have h2 : inner ℂ (Θ v) (Θ (Θ v)) = -inner ℂ (Θ v) v := by
    rw [hsq v, inner_neg_right]
  have h3 : inner ℂ (Θ v) v = star (inner ℂ v (Θ v)) :=
    (inner_conj_symm (Θ v) v).symm
  have hEq : star (inner ℂ v (Θ v)) = -star (inner ℂ v (Θ v)) := by
    calc
      star (inner ℂ v (Θ v)) = inner ℂ (Θ v) (Θ (Θ v)) := h1.symm
      _ = -inner ℂ (Θ v) v := h2
      _ = -star (inner ℂ v (Θ v)) := by rw [h3]
  have h2star : (2 : ℂ) * star (inner ℂ v (Θ v)) = 0 := by
    calc
      (2 : ℂ) * star (inner ℂ v (Θ v))
          = star (inner ℂ v (Θ v)) + star (inner ℂ v (Θ v)) := by ring
      _ = star (inner ℂ v (Θ v)) + -star (inner ℂ v (Θ v)) := by
          conv_rhs => rw [← hEq]
      _ = 0 := add_neg_cancel _
  have hstar0 : star (inner ℂ v (Θ v)) = 0 :=
    (mul_eq_zero.mp h2star).resolve_left (by norm_num)
  simpa using congrArg star hstar0

/-- Concrete fermionic (spin-1/2) time-reversal operator `Θ = i σ_y K` on `ℂ²`,
mapping `(z₀, z₁) ↦ (-star z₁, star z₀)`. -/
def fermionicTimeReversal : AntiunitaryOperator (EuclideanSpace ℂ (Fin 2)) where
  toFun v := WithLp.toLp 2 (fun i : Fin 2 => match i with | 0 => -star (v 1) | 1 => star (v 0))
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_comm]
  map_smul_conj' c x := by
    ext i
    fin_cases i <;> simp
  inner_map_map' x y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_two, dotProduct, Pi.star_apply, star_neg, star_star, star_add,
      star_mul']
    dsimp [WithLp.toLp]
    ring

/-- The fermionic time-reversal operator satisfies `T² = -1`. -/
theorem fermionicTimeReversal_sq_neg_one (v : EuclideanSpace ℂ (Fin 2)) :
    fermionicTimeReversal (fermionicTimeReversal v) = -v := by
  ext i
  fin_cases i <;> simp [fermionicTimeReversal]

/-- Concrete spin-1/2 Kramers orthogonality: `⟪v, Θ v⟫ = 0` for all `v ∈ ℂ²`. -/
theorem fermionicTimeReversal_kramers_orthogonal (v : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ v (fermionicTimeReversal v) = 0 :=
  kramers_orthogonal_of_sq_neg_one fermionicTimeReversal fermionicTimeReversal_sq_neg_one v

end AntiunitaryTimeReversal

end InfoGeometry.Canonical.DiscreteCPTGroup
