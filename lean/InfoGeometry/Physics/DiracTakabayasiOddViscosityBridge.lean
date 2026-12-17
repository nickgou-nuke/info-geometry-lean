module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Dirac Elliptic Square Root, Gordon–Takabayasi Spin Vorticity, Madelung–Fisher & Odd Viscosity Bridge

Authors: InfoGeometry Engine Contributors

Formalizes four algebraic and geometric identities unifying Dirac–Takabayasi quantum
hydrodynamics, Madelung–Fisher information geometry, and dissipationless odd/Hall viscosity:

1. **Dirac Elliptic Square Root (`DiracEllipticSquareRoot`)**:
   - `diracFreeBlock_sq` over `[Ring A]`: squaring `!![m, sp; sp, -m]` yields diagonal
     `m^2 + sp^2` when `m` commutes with `sp`.
   - `pauliDot_sq` & `diracSpatial_sq_eq_laplacian_add_mass_sq`: `pauliDot px py pz` squares to
     `(px^2 + py^2 + pz^2) • 1`, so the block Dirac operator squares to
     `(m^2 + px^2 + py^2 + pz^2) • 1`.
   - `weitzenbock_lichnerowicz_pair` & `lichnerowicz_bochner_curvature_split`: splits the
     Dirac-squared product into symmetric Bochner Hessian (`{γ_i, γ_j}` × `{∇_i, ∇_j}`) plus
     antisymmetric spin-curvature (`[γ_i, γ_j]` × `[∇_i, ∇_j]`).
2. **Gordon Spin-Vorticity Decomposition (`GordonSpinVorticity`)**:
   - `gordon_current_algebraic_split` over `[Ring A]`: separates the symmetric Madelung
     convective piece from the antisymmetric spin-vorticity piece.
   - `spin_current_divergence_zero`: proves that any commuting-derivative divergence of an
     antisymmetric tensor `S i j = -S j i` vanishes identically.
3. **Madelung–Fisher–Fubini–Study Identity (`MadelungFisherMetric`)**:
   - `fisher_rao_sqrt_linearization` & `madelung_fubini_study_eq_fisher_add_kinetic`: proves
     `‖(dξ + i ξ dS) u‖² = dρ² / (4 ρ) + ρ dS²` for `ξ² = ρ > 0`, `dρ = 2 ξ dξ`, `‖u‖² = 1`.
4. **Dissipationless Odd / Cross-Twin Viscosity (`OddViscositySplit`)**:
   - `symPart_add_skewPart`, `odd_viscosity_zero_dissipation`, `response_dissipation_eq_symPart`,
     and `crossTwinOp_diag_quad_zero` showing that skew-adjoint / odd-viscosity / cross-twin
     components produce strictly zero quadratic dissipation.
-/

noncomputable section

namespace InfoGeometry.Physics.DiracTakabayasiOddViscosityBridge

open scoped Matrix BigOperators

/-! ## Section 1: Dirac Elliptic Square Root & Weitzenbock–Lichnerowicz Split -/

section DiracEllipticSquareRoot

/-- Block Dirac operator `!![m, sp; sp, -m]` over an associative ring `[Ring A]`. -/
def diracFreeBlock {A : Type*} [Ring A] (m sp : A) : Matrix (Fin 2) (Fin 2) A :=
  !![m, sp; sp, -m]

theorem diracFreeBlock_sq {A : Type*} [Ring A] {m sp : A} (hcomm : m * sp = sp * m) :
    diracFreeBlock m sp * diracFreeBlock m sp = !![m * m + sp * sp, 0; 0, m * m + sp * sp] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracFreeBlock, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hcomm, add_neg_cancel]
  · rw [hcomm, add_neg_cancel]
  · exact add_comm _ _

/-- Pauli momentum contraction `σ · p = px σ₁ + py σ₂ + pz σ₃`. -/
def pauliDot (px py pz : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![pz, px - Complex.I * py; px + Complex.I * py, -pz]

theorem pauliDot_sq (px py pz : ℂ) :
    pauliDot px py pz * pauliDot px py pz =
      !![px ^ 2 + py ^ 2 + pz ^ 2, 0; 0, px ^ 2 + py ^ 2 + pz ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliDot, Matrix.mul_apply, Fin.sum_univ_two]
  · ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]; ring

theorem pauliDot_sq_smul (px py pz : ℂ) :
    pauliDot px py pz * pauliDot px py pz =
      (px ^ 2 + py ^ 2 + pz ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauliDot_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Full 4×4 spatial Dirac Hamiltonian written as 2×2 blocks of 2×2 Pauli matrices. -/
def diracSpatial (m px py pz : ℂ) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) :=
  diracFreeBlock (m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (pauliDot px py pz)

theorem diracSpatial_sq_eq_laplacian_add_mass_sq (m px py pz : ℂ) :
    diracSpatial m px py pz * diracSpatial m px py pz =
      !![(m ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ), 0;
         0, (m ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)] := by
  dsimp [diracSpatial]
  have hcomm :
      (m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * pauliDot px py pz =
        pauliDot px py pz * (m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  rw [diracFreeBlock_sq hcomm]
  have hdiag :
      (m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
          pauliDot px py pz * pauliDot px py pz =
        (m ^ 2 + px ^ 2 + py ^ 2 + pz ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← sq, pauliDot_sq_smul, ← add_smul]
    congr 1
    ring
  rw [hdiag]

/-- Pairwise Weitzenböck–Lichnerowicz identity separating symmetric metric / Bochner terms
from antisymmetric Clifford spin / curvature terms over any `[Ring A]`. -/
theorem weitzenbock_lichnerowicz_pair {A : Type*} [Ring A] (g1 g2 d1 d2 : A) :
    2 * (g1 * g2 * d1 * d2 + g2 * g1 * d2 * d1) =
      (g1 * g2 + g2 * g1) * (d1 * d2 + d2 * d1) +
        (g1 * g2 - g2 * g1) * (d1 * d2 - d2 * d1) := by
  simp only [two_mul]
  noncomm_ring

/-- Summed finite-dimensional Weitzenböck–Lichnerowicz decomposition over `Fin n × Fin n`. -/
theorem lichnerowicz_bochner_curvature_split {A : Type*} [Ring A] {n : ℕ}
    (g d : Fin n → A) :
    (∑ i : Fin n, ∑ j : Fin n,
        2 * (g i * g j * d i * d j + g j * g i * d j * d i)) =
      (∑ i : Fin n, ∑ j : Fin n, (g i * g j + g j * g i) * (d i * d j + d j * d i)) +
        (∑ i : Fin n, ∑ j : Fin n, (g i * g j - g j * g i) * (d i * d j - d j * d i)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact weitzenbock_lichnerowicz_pair (g i) (g j) (d i) (d j)

end DiracEllipticSquareRoot

/-! ## Section 2: Gordon Spin-Vorticity Decomposition & Divergence-Free Spin Current -/

section GordonSpinVorticity

/-- Clifford symmetric/antisymmetric product split `2 (g1 g2) = {g1, g2} + [g1, g2]`. -/
theorem clifford_metric_spin_split {A : Type*} [Ring A] (g1 g2 : A) :
    2 * (g1 * g2) = (g1 * g2 + g2 * g1) + (g1 * g2 - g2 * g1) := by
  simp only [two_mul]
  noncomm_ring

/-- Exact algebraic Gordon current identity separating symmetric convective transport (`pR + pL`)
from antisymmetric Clifford spin transport (`[g_mu, g_nu] * (pR - pL)`). -/
theorem gordon_current_algebraic_split {A : Type*} [Ring A] (gMu gNu pR pL : A) :
    2 * (gMu * gNu * pR + gNu * gMu * pL) =
      (gMu * gNu + gNu * gMu) * (pR + pL) +
        (gMu * gNu - gNu * gMu) * (pR - pL) := by
  simp only [two_mul]
  noncomm_ring

/-- Any commuting-derivative divergence `∑_i ∂_i ∑_j ∂_j S_{ij}` of an antisymmetric spin
tensor `S_{ij} = -S_{ji}` vanishes identically. -/
theorem spin_current_divergence_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (d : Fin n → E →+ E)
    (hcomm : ∀ i j x, d i (d j x) = d j (d i x))
    (S : Fin n → Fin n → E)
    (hsym : ∀ i j, S i j = -S j i) :
    (∑ i : Fin n, d i (∑ j : Fin n, d j (S i j))) = 0 := by
  have hexpand :
      (∑ i : Fin n, d i (∑ j : Fin n, d j (S i j))) =
        ∑ i : Fin n, ∑ j : Fin n, d i (d j (S i j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact map_sum (d i) (fun j => d j (S i j)) Finset.univ
  rw [hexpand]
  let T : E := ∑ i : Fin n, ∑ j : Fin n, d i (d j (S i j))
  have hneg : T = -T := by
    dsimp [T]
    calc
      (∑ i : Fin n, ∑ j : Fin n, d i (d j (S i j)))
          = ∑ j : Fin n, ∑ i : Fin n, d i (d j (S i j)) := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin n, d j (d i (S i j)) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          exact hcomm i j (S i j)
      _ = ∑ j : Fin n, ∑ i : Fin n, -(d j (d i (S j i))) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hsym i j, map_neg, map_neg]
      _ = -(∑ j : Fin n, ∑ i : Fin n, d j (d i (S j i))) := by
          simp only [Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • T = 0 := by
    rw [two_smul]
    calc
      T + T = T + (-T) := by nth_rw 2 [hneg]
      _ = 0 := add_neg_cancel T
  have h1 := congrArg (fun z : E => (1 / 2 : ℝ) • z) h2
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_zero] at h1
  exact h1

end GordonSpinVorticity

/-! ## Section 3: Madelung–Fisher–Fubini–Study Metric Equivalence -/

section MadelungFisherMetric

/-- Fisher–Rao metric `dρ² / (4 ρ)` is linearized to Euclidean `dξ²` by `ξ = √ρ`. -/
theorem fisher_rao_sqrt_linearization {ρ ξ dρ dξ : ℝ}
    (hρ : 0 < ρ) (hsq : ξ ^ 2 = ρ) (hd : dρ = 2 * ξ * dξ) :
    dρ ^ 2 / (4 * ρ) = dξ ^ 2 := by
  have hξ : ξ ≠ 0 := by
    intro h
    rw [h] at hsq
    simp at hsq
    linarith
  rw [hd, ← hsq]
  field_simp [hξ]
  ring

/-- Polar-phase Fubini–Study tangent norm: `‖(dξ + i ξ dS) u‖² = dξ² + ξ² dS²` for `‖u‖² = 1`. -/
theorem madelung_fubini_study_split {ξ dξ dS : ℝ} {u : ℂ} (hu : Complex.normSq u = 1) :
    Complex.normSq (((dξ : ℂ) + Complex.I * (ξ : ℂ) * (dS : ℂ)) * u) =
      dξ ^ 2 + ξ ^ 2 * dS ^ 2 := by
  rw [Complex.normSq_mul, hu, mul_one]
  simp [Complex.normSq_apply]
  ring

/-- Exact finite-dimensional Madelung–Khesin–Modin metric pushforward:
Fubini–Study = Fisher–Rao + kinetic `L²`. -/
theorem madelung_fubini_study_eq_fisher_add_kinetic {ρ ξ dρ dξ dS : ℝ} {u : ℂ}
    (hρ : 0 < ρ) (hsq : ξ ^ 2 = ρ) (hd : dρ = 2 * ξ * dξ) (hu : Complex.normSq u = 1) :
    Complex.normSq (((dξ : ℂ) + Complex.I * (ξ : ℂ) * (dS : ℂ)) * u) =
      dρ ^ 2 / (4 * ρ) + ρ * dS ^ 2 := by
  rw [madelung_fubini_study_split hu, fisher_rao_sqrt_linearization hρ hsq hd, hsq]

end MadelungFisherMetric

/-! ## Section 4: Dissipationless Odd / Hall Viscosity & Cross-Twin Block `B` -/

section OddViscositySplit

/-- Symmetric (dissipative shear) part of a linear response operator: `(L + L*) / 2`. -/
def symPart {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] (L : A) : A :=
  (1 / 2 : ℝ) • (L + star L)

/-- Skew-adjoint (dissipationless odd / Hall) part of a linear response operator: `(L - L*) / 2`. -/
def skewPart {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] (L : A) : A :=
  (1 / 2 : ℝ) • (L - star L)

theorem symPart_add_skewPart {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] (L : A) :
    symPart L + skewPart L = L := by
  dsimp [symPart, skewPart]
  rw [← smul_add, show (L + star L) + (L - star L) = (2 : ℝ) • L by
    rw [two_smul]; abel]
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

private lemma star_half_smul {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] (x : A) :
    star ((1 / 2 : ℝ) • x) = (1 / 2 : ℝ) • star x := by
  have h1 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
    rw [← two_smul ℝ, smul_smul]; norm_num
  have h2 : star ((1 / 2 : ℝ) • x) + star ((1 / 2 : ℝ) • x) = star x := by
    rw [← star_add, h1]
  have h3 : (1 / 2 : ℝ) • star x + (1 / 2 : ℝ) • star x = star x := by
    rw [← two_smul ℝ, smul_smul]; norm_num
  have h4 : (2 : ℝ) • star ((1 / 2 : ℝ) • x) = (2 : ℝ) • ((1 / 2 : ℝ) • star x) := by
    rw [two_smul, two_smul, h2, h3]
  have h5 := congrArg (fun z : A => (1 / 2 : ℝ) • z) h4
  simpa [smul_smul] using h5

theorem star_symPart {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] (L : A) :
    star (symPart L) = symPart L := by
  dsimp [symPart]
  rw [star_half_smul, star_add, star_star, add_comm]

theorem star_skewPart {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] (L : A) :
    star (skewPart L) = -skewPart L := by
  dsimp [skewPart]
  rw [star_half_smul, star_sub, star_star, ← smul_neg, neg_sub]

/-- Real trace functional invariant under `star`. -/
structure StarInvTrace (A : Type*) [Ring A] [StarRing A] where
  toFun : A → ℝ
  map_add' : ∀ a b : A, toFun (a + b) = toFun a + toFun b
  map_neg' : ∀ a : A, toFun (-a) = -toFun a
  map_star' : ∀ a : A, toFun (star a) = toFun a

/-- Any skew-adjoint (`odd`) response operator `L_odd* = -L_odd` yields strictly zero
quadratic entropy/energy dissipation `τ (X L_odd X) = 0` on self-adjoint strain `X* = X`. -/
theorem odd_viscosity_zero_dissipation {A : Type*} [Ring A] [StarRing A]
    (τ : StarInvTrace A) {L_odd X : A}
    (hodd : star L_odd = -L_odd) (hX : star X = X) :
    τ.toFun (X * L_odd * X) = 0 := by
  have hst : star (X * L_odd * X) = -(X * L_odd * X) := by
    rw [star_mul, star_mul, hX, hodd]
    noncomm_ring
  have h1 : τ.toFun (X * L_odd * X) = -τ.toFun (X * L_odd * X) := by
    calc
      τ.toFun (X * L_odd * X) = τ.toFun (star (X * L_odd * X)) := (τ.map_star' _).symm
      _ = τ.toFun (-(X * L_odd * X)) := by rw [hst]
      _ = -τ.toFun (X * L_odd * X) := τ.map_neg' _
  linarith

/-- Total quadratic dissipation equals the symmetric shear dissipation alone:
the odd / Hall component drops out identically. -/
theorem response_dissipation_eq_symPart {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]
    (τ : StarInvTrace A) (L : A) {X : A} (hX : star X = X) :
    τ.toFun (X * L * X) = τ.toFun (X * symPart L * X) := by
  have hdecomp : X * L * X = X * symPart L * X + X * skewPart L * X := by
    conv_lhs => rw [← symPart_add_skewPart L]
    noncomm_ring
  rw [hdecomp, τ.map_add', odd_viscosity_zero_dissipation τ (star_skewPart L) hX, add_zero]

/-- Doubled-real cross-twin operator `!![0, -B; B, 0]` representing chiral twin coupling. -/
def crossTwinOp {A : Type*} [Ring A] (B : A) : Matrix (Fin 2) (Fin 2) A :=
  !![0, -B; B, 0]

/-- Diagonal twin quadratic form evaluates to zero on `crossTwinOp B`, proving cross-twin
coherence is purely transverse/dissipationless between sheets. -/
theorem crossTwinOp_diag_quad_zero {A : Type*} [Ring A] (B v : A) :
    v * (crossTwinOp B 0 1) * v + v * (crossTwinOp B 1 0) * v = 0 := by
  simp [crossTwinOp]

end OddViscositySplit

end InfoGeometry.Physics.DiracTakabayasiOddViscosityBridge
