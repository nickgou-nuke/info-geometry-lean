/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace InfoGeometry.Canonical

open Matrix

noncomputable section

section EquivariantJetTower

/-- **Equivariant Jet Bundle Fibration Tower `J^k E → ... → J^0 E → M`:**
Models a `G`-equivariant tower of jet bundles `J : ℕ → Type*` over a thermodynamic base `M`,
equipped with connecting projections `stepProj k : J (k + 1) → J k`. -/
structure EquivariantJetFibration (G M : Type*) [Group G] [MulAction G M] where
  /-- Total space of the `k`-th jet bundle `J^k E`. -/
  J : ℕ → Type*
  /-- Base projection `π₀ : J⁰ E → M`. -/
  baseProj : J 0 → M
  /-- Stepwise jet truncation `π^{k+1}_k : J^{k+1} E → J^k E`. -/
  stepProj : ∀ k : ℕ, J (k + 1) → J k
  /-- Prolonged group action `G` on each jet level `J^k E`. -/
  instAction : ∀ k : ℕ, MulAction G (J k)
  /-- Base projection is `G`-equivariant: `π₀(g • e) = g • π₀(e)`. -/
  baseProj_equivariant : ∀ (g : G) (e : J 0), baseProj (g • e) = g • baseProj e
  /-- Every truncation map `π^{k+1}_k` is `G`-equivariant. -/
  stepProj_equivariant : ∀ (k : ℕ) (g : G) (ξ : J (k + 1)),
    stepProj k (g • ξ) = g • stepProj k ξ

attribute [instance] EquivariantJetFibration.instAction

namespace EquivariantJetFibration

variable {G M : Type*} [Group G] [MulAction G M] (F : EquivariantJetFibration G M)

/-- **Iterated Jet Truncation `π^k_0 : J^k E → J⁰ E`:**
Projects an order-`k` jet down to the underlying bundle `J⁰ E`. -/
def projToZero : ∀ k : ℕ, F.J k → F.J 0
  | 0, e => e
  | k + 1, ξ => projToZero k (F.stepProj k ξ)

/-- Composite base projection `π^k_M : J^k E → M`. -/
def projToBase (k : ℕ) (ξ : F.J k) : M :=
  F.baseProj (projToZero F k ξ)

/-- **Theorem 1 (Equivariance of the Full Jet Tower):**
For every order `k`, `π^k_0` and `π^k_M` intertwine the prolonged `G`-action with the base action. -/
theorem projToZero_equivariant : ∀ (k : ℕ) (g : G) (ξ : F.J k),
    projToZero F k (g • ξ) = g • projToZero F k ξ
  | 0, _, _ => rfl
  | k + 1, g, ξ => by
    simp only [projToZero, F.stepProj_equivariant k g ξ, projToZero_equivariant k g]

theorem projToBase_equivariant (k : ℕ) (g : G) (ξ : F.J k) :
    F.projToBase k (g • ξ) = g • F.projToBase k ξ := by
  unfold projToBase
  rw [projToZero_equivariant F k g ξ, F.baseProj_equivariant g]

/-- **Holonomic Section Prolongation (`j^k s`):**
A compatible family of jet lifts `s_k : M → J^k E` satisfying `π^{k+1}_k ∘ s_{k+1} = s_k`
and `π₀ ∘ s₀ = id_M`. -/
structure HolonomicJetSection where
  lift : ∀ k : ℕ, M → F.J k
  base_sec : ∀ x : M, F.baseProj (lift 0 x) = x
  compat : ∀ (k : ℕ) (x : M), F.stepProj k (lift (k + 1) x) = lift k x

/-- **Theorem 2 (`G`-Transformed Holonomic Sections Remain Holonomic):**
For any `g ∈ G`, `(g • s)_k(x) := g • s_k(g⁻¹ • x)` defines a valid holonomic section
of the jet fibration. -/
def actHolonomic (g : G) (s : F.HolonomicJetSection) : F.HolonomicJetSection where
  lift k x := g • s.lift k (g⁻¹ • x)
  base_sec x := by
    rw [F.baseProj_equivariant, s.base_sec, smul_inv_smul]
  compat k x := by
    rw [F.stepProj_equivariant, s.compat]

end EquivariantJetFibration

end EquivariantJetTower

section TrivialInhabitants

/-- Constructive trivial inhabitant of `EquivariantJetFibration Unit Unit` (Trap T17). -/
def trivialEquivariantJetFibration : EquivariantJetFibration Unit Unit where
  J _ := Unit
  baseProj x := x
  stepProj _ x := x
  instAction _ := inferInstance
  baseProj_equivariant _ _ := rfl
  stepProj_equivariant _ _ _ := rfl

instance : Inhabited (EquivariantJetFibration Unit Unit) :=
  ⟨trivialEquivariantJetFibration⟩

namespace EquivariantJetFibration

instance : Inhabited (HolonomicJetSection trivialEquivariantJetFibration) :=
  ⟨{ lift := fun _ _ => ()
     base_sec := fun _ => rfl
     compat := fun _ _ => rfl }⟩

end EquivariantJetFibration

end TrivialInhabitants

section AlgebraicJetBundleRealization

/-- **Algebraic Jet Fiber at `x ∈ M` (`J^k_x = 𝕜[t]/(t^k)` truncated polynomials):**
Represents the `k`-jet fiber of a chiral curvature seed `W(x)` with nilpotent radical `N(x)`. -/
def AlgebraicJetFiber (k : ℕ) (𝕜 : Type*) : Type _ :=
  Fin k → 𝕜

instance (k : ℕ) (𝕜 : Type*) [Zero 𝕜] : Zero (AlgebraicJetFiber k 𝕜) :=
  ⟨fun _ => 0⟩

@[ext]
theorem AlgebraicJetFiber.ext {k : ℕ} {𝕜 : Type*} {u v : AlgebraicJetFiber k 𝕜}
    (h : ∀ i : Fin k, u i = v i) : u = v :=
  funext h

/-- Truncation map `J^{k+1}_x → J^k_x` forgetting the top `t^k` coefficient. -/
def algJetStepProj (k : ℕ) {𝕜 : Type*} (v : AlgebraicJetFiber (k + 1) 𝕜) : AlgebraicJetFiber k 𝕜 :=
  fun i => v i.castSucc

variable {𝕜 n : Type*} [CommRing 𝕜] [Fintype n]

/-- **Vertical Orbit Tangent vs. Horizontal BKM Splitting:**
In the state bundle over `M`, a vertical unitary orbit variation `V_vert = [H, ρ]`
and a horizontal BKM gradient `V_horiz = K_ρ(L)` are orthogonal under the trace pairing
`Tr(A * B)` whenever `[K_ρ(L), ρ] = 0` (commuting modular susceptibility). -/
theorem vertical_orbit_orthogonal_horizontal_bkm
    (ρ H K_L : Matrix n n 𝕜)
    (hcomm : K_L * ρ = ρ * K_L) :
    Matrix.trace ((H * ρ - ρ * H) * K_L) = 0 := by
  rw [sub_mul, Matrix.trace_sub]
  have hcyc : Matrix.trace ((H * ρ) * K_L) = Matrix.trace ((ρ * H) * K_L) := by
    calc
      Matrix.trace ((H * ρ) * K_L)
          = Matrix.trace (H * (ρ * K_L)) := by rw [mul_assoc]
      _ = Matrix.trace (H * (K_L * ρ)) := by rw [hcomm]
      _ = Matrix.trace ((H * K_L) * ρ) := by rw [mul_assoc]
      _ = Matrix.trace (ρ * (H * K_L)) := by rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((ρ * H) * K_L) := by rw [mul_assoc]
  rw [hcyc, sub_self]

/-- Explicit non-commutativity witness for `2 × 2` matrices over nontrivial `𝕜`. -/
theorem jet_fibration_noncomm_witness [Nontrivial 𝕜] :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Closed `2 × 2` non-commutativity witness over `ℝ`. -/
theorem jet_fibration_noncomm_witness_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  jet_fibration_noncomm_witness

end AlgebraicJetBundleRealization

section KleinPinJetFibration

/-- `Multiplicative (ZMod 2)` conjugation action on matrices by a chiral involution `Γ` (`Γ * Γ = 1`).
The identity element acts trivially, while `Multiplicative.ofAdd 1` acts by `X ↦ Γ * X * Γ`. -/
def kleinPinMatrixAct {n : Type*} [Fintype n] [DecidableEq n]
    (Γ : Matrix n n ℝ) (g : Multiplicative (ZMod 2)) (X : Matrix n n ℝ) : Matrix n n ℝ :=
  if g.toAdd = 0 then X else Γ * X * Γ

theorem kleinPinMatrixAct_one {n : Type*} [Fintype n] [DecidableEq n]
    (Γ : Matrix n n ℝ) (X : Matrix n n ℝ) :
    kleinPinMatrixAct Γ 1 X = X := by
  simp [kleinPinMatrixAct]

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

theorem kleinPinMatrixAct_mul {n : Type*} [Fintype n] [DecidableEq n]
    (Γ : Matrix n n ℝ) (hΓ : Γ * Γ = 1)
    (g₁ g₂ : Multiplicative (ZMod 2)) (X : Matrix n n ℝ) :
    kleinPinMatrixAct Γ (g₁ * g₂) X = kleinPinMatrixAct Γ g₁ (kleinPinMatrixAct Γ g₂ X) := by
  unfold kleinPinMatrixAct
  change (if g₁.toAdd + g₂.toAdd = 0 then X else Γ * X * Γ) =
    if g₁.toAdd = 0 then (if g₂.toAdd = 0 then X else Γ * X * Γ)
    else Γ * (if g₂.toAdd = 0 then X else Γ * X * Γ) * Γ
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one g₁.toAdd with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one g₂.toAdd with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2, h10]
  · simp [h1, h2, h10]
  · have h11 : ((1 : ZMod 2) + 1) = 0 := rfl
    rw [h1, h2, h11]
    simp only [↓reduceIte, h10]
    calc
      X = 1 * X * 1 := by simp
      _ = (Γ * Γ) * X * (Γ * Γ) := by rw [hΓ]
      _ = Γ * (Γ * X * Γ) * Γ := by simp only [Matrix.mul_assoc]

/-- `Multiplicative (ZMod 2)` parity-flip action (`t ↦ -t`) on `AlgebraicJetFiber k ℝ`:
the generator `Multiplicative.ofAdd 1` sends `v i ↦ (-1) ^ i * v i`. -/
def kleinPinJetAct (k : ℕ) (g : Multiplicative (ZMod 2)) (v : AlgebraicJetFiber k ℝ) :
    AlgebraicJetFiber k ℝ :=
  fun i => if g.toAdd = 0 then v i else (-1 : ℝ) ^ (i : ℕ) * v i

theorem kleinPinJetAct_one (k : ℕ) (v : AlgebraicJetFiber k ℝ) :
    kleinPinJetAct k 1 v = v := by
  ext i
  simp [kleinPinJetAct]

theorem kleinPinJetAct_mul (k : ℕ) (g₁ g₂ : Multiplicative (ZMod 2)) (v : AlgebraicJetFiber k ℝ) :
    kleinPinJetAct k (g₁ * g₂) v = kleinPinJetAct k g₁ (kleinPinJetAct k g₂ v) := by
  ext i
  change (if g₁.toAdd + g₂.toAdd = 0 then v i else (-1 : ℝ) ^ (i : ℕ) * v i) =
    if g₁.toAdd = 0 then (if g₂.toAdd = 0 then v i else (-1 : ℝ) ^ (i : ℕ) * v i)
    else (-1 : ℝ) ^ (i : ℕ) * (if g₂.toAdd = 0 then v i else (-1 : ℝ) ^ (i : ℕ) * v i)
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one g₁.toAdd with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one g₂.toAdd with h2 | h2
  · simp [h1, h2]
  · simp [h1, h2, h10]
  · simp [h1, h2, h10]
  · have h11 : ((1 : ZMod 2) + 1) = 0 := rfl
    rw [h1, h2, h11]
    simp only [↓reduceIte, h10]
    rw [← mul_assoc, ← mul_pow]
    norm_num

theorem algJetStepProj_kleinPinJetAct (k : ℕ) (g : Multiplicative (ZMod 2))
    (v : AlgebraicJetFiber (k + 1) ℝ) :
    algJetStepProj k (kleinPinJetAct (k + 1) g v) = kleinPinJetAct k g (algJetStepProj k v) := by
  ext i
  simp [algJetStepProj, kleinPinJetAct]

/-- Prolonged `Multiplicative (ZMod 2)` action on `M × Matrix n n ℝ × AlgebraicJetFiber k ℝ`:
acts via the base action on `M`, `Γ`-conjugation `X ↦ Γ * X * Γ` on matrix coordinates,
and the `t ↦ -t` parity flip `v i ↦ (-1) ^ i * v i` on jet coefficients. -/
@[instance_reducible]
def kleinPinFiberAction (M : Type*) {n : Type*} [Fintype n] [DecidableEq n]
    [MulAction (Multiplicative (ZMod 2)) M]
    (Γ : Matrix n n ℝ) (hΓ : Γ * Γ = 1) (k : ℕ) :
    MulAction (Multiplicative (ZMod 2)) (M × Matrix n n ℝ × AlgebraicJetFiber k ℝ) where
  smul g p := (g • p.1, kleinPinMatrixAct Γ g p.2.1, kleinPinJetAct k g p.2.2)
  one_smul p := by
    rcases p with ⟨x, X, v⟩
    exact Prod.ext (_root_.one_smul (Multiplicative (ZMod 2)) x)
      (Prod.ext (kleinPinMatrixAct_one Γ X) (kleinPinJetAct_one k v))
  mul_smul g₁ g₂ p := by
    rcases p with ⟨x, X, v⟩
    exact Prod.ext (SemigroupAction.mul_smul g₁ g₂ x)
      (Prod.ext (kleinPinMatrixAct_mul Γ hΓ g₁ g₂ X) (kleinPinJetAct_mul k g₁ g₂ v))

/-- **Klein–Pin Twisted Matrix / Jet Bundle Fibration:**
Instantiates `EquivariantJetFibration (Multiplicative (ZMod 2)) M` with fiber
`M × Matrix n n ℝ × AlgebraicJetFiber k ℝ`, where `Multiplicative.ofAdd 1` acts on `M`
by the base `Multiplicative (ZMod 2)`-action, on matrix coordinates by `Γ`-conjugation
`X ↦ Γ * X * Γ`, and on jet coordinates by `t ↦ -t`. -/
def kleinPinJetFibration (M : Type*) {n : Type*} [Fintype n] [DecidableEq n]
    [MulAction (Multiplicative (ZMod 2)) M]
    (Γ : Matrix n n ℝ) (hΓ : Γ * Γ = 1) :
    EquivariantJetFibration (Multiplicative (ZMod 2)) M where
  J k := M × Matrix n n ℝ × AlgebraicJetFiber k ℝ
  baseProj p := p.1
  stepProj k p := (p.1, p.2.1, algJetStepProj k p.2.2)
  instAction k := kleinPinFiberAction M Γ hΓ k
  baseProj_equivariant _ _ := rfl
  stepProj_equivariant k g p := by
    rcases p with ⟨x, X, v⟩
    change (g • x, kleinPinMatrixAct Γ g X, algJetStepProj k (kleinPinJetAct (k + 1) g v)) =
      (g • x, kleinPinMatrixAct Γ g X, kleinPinJetAct k g (algJetStepProj k v))
    rw [algJetStepProj_kleinPinJetAct]

/-- Explicit action formula for the Pin flip `Multiplicative.ofAdd (1 : ZMod 2)`
on the total space `(kleinPinJetFibration M Γ hΓ).J k`. -/
theorem kleinPinJetFibration_flip_apply (M : Type*) {n : Type*} [Fintype n] [DecidableEq n]
    [MulAction (Multiplicative (ZMod 2)) M]
    (Γ : Matrix n n ℝ) (hΓ : Γ * Γ = 1) (k : ℕ)
    (x : M) (X : Matrix n n ℝ) (v : AlgebraicJetFiber k ℝ) :
    ((kleinPinJetFibration M Γ hΓ).instAction k).smul
        (Multiplicative.ofAdd (1 : ZMod 2)) (x, X, v) =
      (Multiplicative.ofAdd (1 : ZMod 2) • x, Γ * X * Γ,
        (fun i : Fin k => (-1 : ℝ) ^ (i : ℕ) * v i : AlgebraicJetFiber k ℝ)) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  change (Multiplicative.ofAdd (1 : ZMod 2) • x,
    kleinPinMatrixAct Γ (Multiplicative.ofAdd 1) X,
    kleinPinJetAct k (Multiplicative.ofAdd 1) v) = _
  simp only [kleinPinMatrixAct, toAdd_ofAdd, h10, ↓reduceIte]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext i
  simp only [kleinPinJetAct, toAdd_ofAdd, h10, ↓reduceIte]

end KleinPinJetFibration

section CartanContactForm

/-- **Discrete Cartan Contact Form on `AlgebraicJetFiber`:**
Measures the holonomic defect `(π^{k+1}_k ∘ s_{k+1})(x) - s_k(x)` at order `k`. -/
def algCartanContactForm {M : Type*} (k : ℕ) (s : ∀ m, M → AlgebraicJetFiber m ℝ) (x : M) :
    AlgebraicJetFiber k ℝ :=
  fun i => s (k + 1) x i.castSucc - s k x i

/-- Vanishing of the discrete Cartan contact form at `(k, x)` characterizes the
holonomic compatibility relation `π^{k+1}_k (s_{k+1}(x)) = s_k(x)`. -/
theorem algCartanContactForm_eq_zero_iff {M : Type*} (k : ℕ)
    (s : ∀ m, M → AlgebraicJetFiber m ℝ) (x : M) :
    algCartanContactForm k s x = 0 ↔ algJetStepProj k (s (k + 1) x) = s k x := by
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    change s (k + 1) x i.castSucc - s k x i = 0 at hi
    exact sub_eq_zero.mp hi
  · intro h
    ext i
    have hi := congr_fun h i
    change s (k + 1) x i.castSucc = s k x i at hi
    exact sub_eq_zero.mpr hi

/-- Any holonomic section of `kleinPinJetFibration` has vanishing discrete Cartan contact form
on its `AlgebraicJetFiber` component. -/
theorem kleinPin_holonomic_algCartanContactForm_eq_zero
    {M n : Type*} [Fintype n] [DecidableEq n]
    [MulAction (Multiplicative (ZMod 2)) M]
    {Γ : Matrix n n ℝ} (hΓ : Γ * Γ = 1)
    (sec : (kleinPinJetFibration M Γ hΓ).HolonomicJetSection)
    (k : ℕ) (x : M) :
    algCartanContactForm k (fun m y => (sec.lift m y).2.2) x = 0 := by
  rw [algCartanContactForm_eq_zero_iff]
  exact congr_arg (fun p => p.2.2) (sec.compat k x)

/-- Conversely, vanishing discrete Cartan contact forms assemble into a `HolonomicJetSection`
of `kleinPinJetFibration`. -/
def kleinPin_holonomic_of_algCartanContactForm_zero
    {M n : Type*} [Fintype n] [DecidableEq n]
    [MulAction (Multiplicative (ZMod 2)) M]
    (Γ : Matrix n n ℝ) (hΓ : Γ * Γ = 1)
    (sM : M → Matrix n n ℝ)
    (sJ : ∀ m, M → AlgebraicJetFiber m ℝ)
    (hθ : ∀ k x, algCartanContactForm k sJ x = 0) :
    (kleinPinJetFibration M Γ hΓ).HolonomicJetSection where
  lift m x := (x, sM x, sJ m x)
  base_sec _ := rfl
  compat k x := by
    have hc := (algCartanContactForm_eq_zero_iff k sJ x).mp (hθ k x)
    exact Prod.ext rfl (Prod.ext rfl hc)

/-- **1-Jet Differential Cartan Contact 1-Form (`θ₁ = dq - q₁ dt`):**
Evaluated on a 1-jet curve `(s₀, s₁)` with `s₀ : ℝ → ℝ` and `s₁ : ℝ → AlgebraicJetFiber 2 ℝ`. -/
def cartanContact1Form (s₀ : ℝ → ℝ) (s₁ : ℝ → AlgebraicJetFiber 2 ℝ) (t : ℝ) : ℝ :=
  s₁ t 1 - deriv s₀ t

/-- Vanishing of `cartanContact1Form` characterizes holonomic 1-jet prolongation `s₁(t)_1 = s₀'(t)`. -/
theorem cartanContact1Form_eq_zero_iff (s₀ : ℝ → ℝ) (s₁ : ℝ → AlgebraicJetFiber 2 ℝ) (t : ℝ) :
    cartanContact1Form s₀ s₁ t = 0 ↔ s₁ t 1 = deriv s₀ t :=
  sub_eq_zero

/-- The canonical 1-jet prolongation `t ↦ ![s₀ t, deriv s₀ t]` annihilates `cartanContact1Form`. -/
theorem cartanContact1Form_prolongation_eq_zero (s₀ : ℝ → ℝ) (t : ℝ) :
    cartanContact1Form s₀ (fun u => ![s₀ u, deriv s₀ u]) t = 0 := by
  simp [cartanContact1Form]

end CartanContactForm

end

end InfoGeometry.Canonical
