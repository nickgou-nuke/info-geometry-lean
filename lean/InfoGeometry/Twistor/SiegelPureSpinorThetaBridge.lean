/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.GrandUnification.RiemannThetaSiegel
import InfoGeometry.Twistor.Pin55PureSpinorAnnihilatorEquivariance

/-!
# Skew-Orthogonal Pure Spinors and Symplectic Siegel Heisenberg–Weil Theta Vacua

Formalizes the structural duality between:

1. **Skew-symmetric (`Bᵀ = -B`) orthogonal pure-spinor graphs** in split Clifford
   exterior spinor space (`SplitClifford55ExteriorSpinor` / `Pin55PureSpinorAnnihilatorEquivariance`):
   a graph `{(v, B v)}` is isotropic for `neutralSymmetricForm` iff `Bᵀ = -B`, and its
   exterior-contraction operators `neutralAction (v, dualVec5 (B v))` anticommute to `0`
   on `ExteriorAlgebra ℝ V5` iff `Bᵀ = -B`. Only `M = 0` lies in the intersection of
   neutral-orthogonal (`Bᵀ = -B`) and Siegel-symplectic (`Ωᵀ = Ω`) Lagrangian graphs.
2. **Symmetric (`Ωᵀ = Ω`) Siegel Lagrangian Heisenberg–Weil algebra and theta vacua**:
   on `ThetaWave g = (Fin g → ℂ) → ℂ`, defines lattice translations `weilTranslate a` and
   Siegel-period magnetic modulations `weilModulate Ω b`; proves exact additivity
   `weilModulate Ω b ∘ weilModulate Ω b' = weilModulate Ω (b + b')` (forced by `Ωᵀ = Ω`),
   the discrete Weyl commutation law
   `weilTranslate a ∘ weilModulate Ω b = exp(2πi b ⋅ a) • weilModulate Ω b ∘ weilTranslate a`,
   simultaneous eigenvector / theta-vacuum laws for `riemannTheta α β · Ω` under `ℤ^g × ℤ^g`,
   and explicit non-commutativity witnesses for both `ThetaWave 1` and `SpinorEnd`.
-/

noncomputable section

namespace InfoGeometry.Twistor.SiegelPureSpinorThetaBridge

open scoped BigOperators Matrix
open Matrix
open InfoGeometry.GrandUnification
open InfoGeometry.GrandUnification.RiemannThetaSiegel
open InfoGeometry.Clifford.SplitClifford55ExteriorSpinor
open InfoGeometry.Twistor.Pin55PureSpinorAnnihilatorEquivariance

section OrthogonalVsSymplecticGraphs

/-- Neutral-symmetric isotropy of a complex graph `{(v, B v)}` holds iff `B` is skew-symmetric
(`Bᵀ = -B`), contrasting directly with `siegelSymplectic_isotropic_iff_isSymm` (`Ωᵀ = Ω`). -/
theorem neutralSymmetric_isotropic_iff_skewSymm {g : ℕ} (B : Matrix (Fin g) (Fin g) ℂ) :
    (∀ v w : Fin g → ℂ, neutralSymmetricForm (siegelGraph B v) (siegelGraph B w) = 0) ↔
      Bᵀ = -B := by
  constructor
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    simp only [neutralSymmetricForm, siegelGraph, dotProduct_single, mulVec_single] at hij
    have hsum : B j i + B i j = 0 := by simpa [add_comm] using hij
    exact eq_neg_iff_add_eq_zero.mpr (by simpa [Matrix.transpose_apply] using hsum)
  · intro hSkew v w
    dsimp [neutralSymmetricForm, siegelGraph]
    have hswap : (B *ᵥ w) ⬝ᵥ v = -((B *ᵥ v) ⬝ᵥ w) := by
      calc
        (B *ᵥ w) ⬝ᵥ v = v ⬝ᵥ (B *ᵥ w) := dotProduct_comm _ _
        _ = (Bᵀ *ᵥ v) ⬝ᵥ w := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = -((B *ᵥ v) ⬝ᵥ w) := by
          rw [hSkew, Matrix.neg_mulVec, neg_dotProduct]
    rw [hswap]
    ring

/-- The only matrix whose graph is both neutral-symmetric isotropic (`Mᵀ = -M`) and
Siegel-symplectic isotropic (`Mᵀ = M`) is `M = 0` (`CharZero ℂ`). -/
theorem orthogonal_and_symplectic_isotropic_eq_zero {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ)
    (hOrth : ∀ v w : Fin g → ℂ, neutralSymmetricForm (siegelGraph M v) (siegelGraph M w) = 0)
    (hSymp : ∀ v w : Fin g → ℂ, symplecticForm (siegelGraph M v) (siegelGraph M w) = 0) :
    M = 0 := by
  have hSkew : Mᵀ = -M := (neutralSymmetric_isotropic_iff_skewSymm M).mp hOrth
  have hSymm : M.IsSymm := (siegelSymplectic_isotropic_iff_isSymm M).mp hSymp
  have hneg : (-M : Matrix (Fin g) (Fin g) ℂ) = M := hSkew.symm.trans hSymm.eq
  ext i j
  have hij := congrArg (fun A : Matrix (Fin g) (Fin g) ℂ => A i j) hneg
  simp only [Matrix.neg_apply] at hij
  have h2 : (2 : ℂ) * M i j = 0 := by linear_combination -hij
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Canonical dual linear form associated to a vector `y : V5` via standard dot product. -/
def dualVec5 (y : V5) : Module.Dual ℝ V5 where
  toFun x := y ⬝ᵥ x
  map_add' a b := dotProduct_add y a b
  map_smul' c a := by simp [dotProduct_smul]

@[simp]
theorem dualVec5_apply (y x : V5) : dualVec5 y x = y ⬝ᵥ x :=
  rfl

/-- Real Clifford neutral-space graph `(v, dualVec5 (B *ᵥ v)) : NeutralSpace` of a `5 × 5`
real matrix `B`. -/
def neutralGraphVec (B : Matrix (Fin 5) (Fin 5) ℝ) (v : V5) : NeutralSpace :=
  (v, dualVec5 (B *ᵥ v))

theorem neutralPairing_graph_eq_zero_iff (B : Matrix (Fin 5) (Fin 5) ℝ) :
    (∀ v w : V5, neutralPairing (neutralGraphVec B v) (neutralGraphVec B w) = 0) ↔
      Bᵀ = -B := by
  constructor
  · intro h
    ext i j
    have hij := h (Pi.single i 1) (Pi.single j 1)
    have hentry : ∀ a b : Fin 5, (B *ᵥ Pi.single a (1 : ℝ)) ⬝ᵥ Pi.single b 1 = B b a := by
      intro a b
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    simp only [neutralPairing, neutralGraphVec, dualVec5_apply, hentry] at hij
    have hsum : B j i + B i j = 0 := by linarith
    exact eq_neg_iff_add_eq_zero.mpr (by simpa [Matrix.transpose_apply] using hsum)
  · intro hSkew v w
    dsimp [neutralPairing, neutralGraphVec, dualVec5_apply]
    have hswap : (B *ᵥ v) ⬝ᵥ w = -((B *ᵥ w) ⬝ᵥ v) := by
      calc
        (B *ᵥ v) ⬝ᵥ w = w ⬝ᵥ (B *ᵥ v) := dotProduct_comm _ _
        _ = (Bᵀ *ᵥ w) ⬝ᵥ v := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = -((B *ᵥ w) ⬝ᵥ v) := by
          rw [hSkew, Matrix.neg_mulVec, neg_dotProduct]
    rw [hswap]
    ring

/-- **Clifford Exterior Pure-Spinor Characterization (`Bᵀ = -B`):**
The neutral Clifford operators `neutralAction (v, dualVec5 (B v))` span a totally
anticommuting (isotropic exterior) subalgebra of `SpinorEnd` if and only if `Bᵀ = -B`. -/
theorem neutralAction_skewGraph_anticomm_zero_iff (B : Matrix (Fin 5) (Fin 5) ℝ) :
    (∀ v w : V5,
        neutralAction (neutralGraphVec B v) * neutralAction (neutralGraphVec B w) +
          neutralAction (neutralGraphVec B w) * neutralAction (neutralGraphVec B v) = 0) ↔
      Bᵀ = -B := by
  rw [← neutralPairing_graph_eq_zero_iff B]
  constructor
  · intro h v w
    have hact := h v w
    rw [neutralAction_anticommutator] at hact
    have hv := congrArg (fun T : SpinorEnd => T (1 : Spinor)) hact
    change (2 * neutralPairing (neutralGraphVec B v) (neutralGraphVec B w)) • (1 : Spinor) = 0 at hv
    have hdeg := congrArg (ExteriorAlgebra.lift ℝ
      ⟨(0 : V5 →ₗ[ℝ] ℝ), fun _ => by simp⟩) hv
    simp only [map_smul, map_one, map_zero, smul_eq_mul, mul_one] at hdeg
    exact (mul_eq_zero.mp hdeg).resolve_left (by norm_num)
  · intro h v w
    rw [neutralAction_anticommutator, h v w, mul_zero, zero_smul]

/-- Explicit non-commutativity witness in `Matrix (Fin 5) (Fin 5) ℝ`. -/
theorem exists_noncomm_mat5 :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  let E01 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨E01, E10, fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 0 0) h
  simp only [E01, E10, Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply] at h00
  norm_num at h00

/-- The exterior vacuum `1 : Spinor` is a pure spinor (`IsPureSpinor 1`), with `5`-dimensional
isotropic annihilator spanned by the dual vacuum covectors (`B = 0`). -/
theorem pureSpinor_vacuum_bridge :
    IsPureSpinor (1 : Spinor) := by
  refine ⟨?_, ?_⟩
  · intro h1
    have hdeg := congrArg (ExteriorAlgebra.lift ℝ
      ⟨(0 : V5 →ₗ[ℝ] ℝ), fun _ => by simp⟩) h1
    simp at hdeg
  · rw [vacuum_neutralAnnihilator_eq_dualVacuumEmbedding_range, dualVacuumEmbedding_range_finrank]

/-- Explicit non-commutativity witness in `SpinorEnd = Module.End ℝ Spinor`. -/
theorem exists_noncomm_neutralSpinorEnd :
    ∃ A B : SpinorEnd, A * B ≠ B * A := by
  refine ⟨gammaPlus 0, gammaPlus 1, fun h => ?_⟩
  have hanti := gammaPlus_anticommutator 0 1
  simp only [show (0 : Fin 5) ≠ 1 by decide, ↓reduceIte, zero_smul] at hanti
  have h2 : gammaPlus 0 * gammaPlus 1 + gammaPlus 0 * gammaPlus 1 = 0 := by
    calc
      gammaPlus 0 * gammaPlus 1 + gammaPlus 0 * gammaPlus 1 =
          gammaPlus 0 * gammaPlus 1 + gammaPlus 1 * gammaPlus 0 := by rw [← h]
      _ = 0 := hanti
  have hz : (2 : ℝ) • (gammaPlus 0 * gammaPlus 1) = 0 := by simpa [two_smul] using h2
  have hprod : gammaPlus 0 * gammaPlus 1 = 0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hsq : gammaPlus 0 * (gammaPlus 0 * gammaPlus 1) = gammaPlus 1 := by
    rw [← mul_assoc, gammaPlus_sq, smul_mul_assoc, one_smul, one_mul]
  have hg1 : gammaPlus 1 = 0 := by
    rw [← hsq, hprod, mul_zero]
  have hg1sq := congrArg (fun T : SpinorEnd => (T * T) (1 : Spinor)) hg1
  simp only [gammaPlus_sq, one_smul, Module.End.mul_apply, LinearMap.zero_apply,
    Module.End.one_apply] at hg1sq
  have hdeg := congrArg (ExteriorAlgebra.lift ℝ
    ⟨(0 : V5 →ₗ[ℝ] ℝ), fun _ => by simp⟩) hg1sq.symm
  simp at hdeg

end OrthogonalVsSymplecticGraphs

section DiscreteHeisenbergWeilThetaVacua

/-- Carrier of holomorphic / complex wavefunctions on `ℂ^g`. -/
abbrev ThetaWave (g : ℕ) := (Fin g → ℂ) → ℂ

/-- Lattice translation operator `(weilTranslate a f)(z) = f(z + a)` along `a : ℝ^g ⊂ ℂ^g`. -/
def weilTranslate {g : ℕ} (a : Fin g → ℝ) : ThetaWave g →ₗ[ℂ] ThetaWave g where
  toFun f z := f (z + fun j => (a j : ℂ))
  map_add' f₁ f₂ := by ext z; rfl
  map_smul' c f := by ext z; rfl

/-- Siegel-period magnetic modulation-and-shift operator
`(weilModulate Ω b f)(z) = exp(iπ bᵀ Ω b + 2πi bᵀ z) * f(z + Ω b)`. -/
def weilModulate {g : ℕ} (Ω : SiegelUpperHalfSpace g) (b : Fin g → ℝ) :
    ThetaWave g →ₗ[ℂ] ThetaWave g where
  toFun f z :=
    let bc : Fin g → ℂ := fun j => (b j : ℂ)
    Complex.exp (Complex.I * Real.pi * (bc ⬝ᵥ (Ω.val *ᵥ bc)) +
        2 * Real.pi * Complex.I * (bc ⬝ᵥ z)) *
      f (z + Ω.val *ᵥ bc)
  map_add' f₁ f₂ := by
    ext z
    simp [mul_add]
  map_smul' c f := by
    ext z
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

@[simp]
theorem weilTranslate_apply {g : ℕ} (a : Fin g → ℝ) (f : ThetaWave g) (z : Fin g → ℂ) :
    weilTranslate a f z = f (z + fun j => (a j : ℂ)) :=
  rfl

@[simp]
theorem weilModulate_apply {g : ℕ} (Ω : SiegelUpperHalfSpace g) (b : Fin g → ℝ)
    (f : ThetaWave g) (z : Fin g → ℂ) :
    weilModulate Ω b f z =
      Complex.exp (Complex.I * Real.pi * ((fun j => (b j : ℂ)) ⬝ᵥ
            (Ω.val *ᵥ fun j => (b j : ℂ))) +
          2 * Real.pi * Complex.I * ((fun j => (b j : ℂ)) ⬝ᵥ z)) *
        f (z + Ω.val *ᵥ fun j => (b j : ℂ)) :=
  rfl

theorem weilTranslate_add {g : ℕ} (a a' : Fin g → ℝ) :
    (weilTranslate a).comp (weilTranslate a') = weilTranslate (a + a') := by
  refine LinearMap.ext fun f => funext fun z => ?_
  simp only [LinearMap.comp_apply, weilTranslate_apply, Pi.add_apply, Complex.ofReal_add]
  exact congrArg f (funext fun j => by simp [Pi.add_apply]; ring)

/-- **Abelian Siegel-Lagrangian Additivity (`Ωᵀ = Ω`):**
Along the symmetric Siegel period subspace `Ω ℝ^g`, two `weilModulate` operators compose with
trivial cocycle because `bᵀ Ω b' = b'ᵀ Ω b`. -/
theorem weilModulate_add {g : ℕ} (Ω : SiegelUpperHalfSpace g) (b b' : Fin g → ℝ) :
    (weilModulate Ω b).comp (weilModulate Ω b') = weilModulate Ω (b + b') := by
  refine LinearMap.ext fun f => funext fun z => ?_
  simp only [LinearMap.comp_apply, weilModulate_apply, Pi.add_apply, Complex.ofReal_add]
  set bc : Fin g → ℂ := fun j => (b j : ℂ)
  set bc' : Fin g → ℂ := fun j => (b' j : ℂ)
  have hsum_v : (fun j : Fin g => (b j : ℂ) + (b' j : ℂ)) = bc + bc' := by
    ext j; rfl
  have harg : z + Ω.val *ᵥ bc + Ω.val *ᵥ bc' = z + Ω.val *ᵥ (bc + bc') := by
    rw [Matrix.mulVec_add, add_assoc]
  have hsym : bc' ⬝ᵥ (Ω.val *ᵥ bc) = bc ⬝ᵥ (Ω.val *ᵥ bc') := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Ω.isSymm.eq, dotProduct_comm]
  rw [hsum_v, ← harg, mul_left_comm (Complex.exp _) (Complex.exp _) _]
  rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
  congr 2
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]
  ring

/-- **Discrete Heisenberg–Weil Commutation Relation:**
`weilTranslate a ∘ weilModulate Ω b = exp(2πi b ⋅ a) • (weilModulate Ω b ∘ weilTranslate a)`. -/
theorem weilTranslate_weilModulate_comm {g : ℕ} (Ω : SiegelUpperHalfSpace g)
    (a b : Fin g → ℝ) :
    (weilTranslate a).comp (weilModulate Ω b) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin g, ((b j * a j : ℝ) : ℂ)) •
        ((weilModulate Ω b).comp (weilTranslate a)) := by
  refine LinearMap.ext fun f => funext fun z => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    weilTranslate_apply, weilModulate_apply]
  set ac : Fin g → ℂ := fun j => (a j : ℂ)
  set bc : Fin g → ℂ := fun j => (b j : ℂ)
  have harg : z + ac + Ω.val *ᵥ bc = z + Ω.val *ᵥ bc + ac := by
    rw [add_assoc, add_comm ac (Ω.val *ᵥ bc), ← add_assoc]
  have hdot : bc ⬝ᵥ (z + ac) = bc ⬝ᵥ z + ∑ j : Fin g, ((b j * a j : ℝ) : ℂ) := by
    rw [dotProduct_add]
    congr 1
    simp [dotProduct, bc, ac]
  rw [harg, hdot,
    show Complex.I * Real.pi * (bc ⬝ᵥ (Ω.val *ᵥ bc)) +
        2 * Real.pi * Complex.I * (bc ⬝ᵥ z + ∑ j : Fin g, ((b j * a j : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I * ∑ j : Fin g, ((b j * a j : ℝ) : ℂ)) +
        (Complex.I * Real.pi * (bc ⬝ᵥ (Ω.val *ᵥ bc)) +
          2 * Real.pi * Complex.I * (bc ⬝ᵥ z)) by ring,
    Complex.exp_add, mul_assoc]

/-- On the full integer lattice `ℤ^g × ℤ^g`, translations and Siegel modulations commute strictly. -/
theorem weilTranslate_weilModulate_int_commute {g : ℕ} (Ω : SiegelUpperHalfSpace g)
    (m n : Fin g → ℤ) :
    (weilTranslate (fun j => (m j : ℝ))).comp (weilModulate Ω (fun j => (n j : ℝ))) =
      (weilModulate Ω (fun j => (n j : ℝ))).comp (weilTranslate (fun j => (m j : ℝ))) := by
  rw [weilTranslate_weilModulate_comm]
  have hdot :
      Complex.exp (2 * Real.pi * Complex.I *
          ∑ j : Fin g, (((n j : ℝ) * (m j : ℝ) : ℝ) : ℂ)) = 1 := by
    have hsum : (∑ j : Fin g, (((n j : ℝ) * (m j : ℝ) : ℝ) : ℂ)) =
        ((∑ j : Fin g, n j * m j : ℤ) : ℂ) := by
      push_cast
      rfl
    rw [hsum, show (2 * Real.pi * Complex.I * ((∑ j : Fin g, n j * m j : ℤ) : ℂ)) =
        (∑ j : Fin g, n j * m j : ℤ) * (2 * Real.pi * Complex.I) by ring]
    simpa [mul_comm] using Complex.exp_int_mul_two_pi_mul_I (∑ j : Fin g, n j * m j)
  rw [hdot, one_smul]

/-- **Integer Translation Eigenstate Law:** every genus-`g` Riemann theta series `ϑ[α, β](· | Ω)`
is an exact eigenfunction of `weilTranslate m` (`m : Fin g → ℤ`). -/
theorem riemannTheta_weilTranslate_eigen {g : ℕ} (α β : Fin g → ℝ)
    (Ω : SiegelUpperHalfSpace g) (m : Fin g → ℤ) (z : Fin g → ℂ) :
    weilTranslate (fun j => (m j : ℝ)) (fun w => riemannTheta α β w Ω) z =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin g, ((α j * (m j : ℝ) : ℝ) : ℂ)) *
        riemannTheta α β z Ω := by
  simpa [weilTranslate_apply] using riemannTheta_add_int α β z Ω m

/-- **Integer Period-Modulation Eigenstate Law:** cancelling the quadratic Siegel factor shows
`ϑ[α, β](· | Ω)` is a simultaneous eigenfunction of `weilModulate Ω n` with eigenvalue
`exp (-2πi n ⋅ β)`. -/
theorem riemannTheta_weilModulate_eigen {g : ℕ} (α β : Fin g → ℝ)
    (Ω : SiegelUpperHalfSpace g) (n : Fin g → ℤ) (z : Fin g → ℂ) :
    weilModulate Ω (fun j => (n j : ℝ)) (fun w => riemannTheta α β w Ω) z =
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin g, (((n j : ℝ) * β j : ℝ) : ℂ)) *
        riemannTheta α β z Ω := by
  dsimp [weilModulate_apply]
  have h := riemannTheta_add_omega_int α β z Ω n
  dsimp only at h
  simp only [Complex.ofReal_intCast] at h ⊢
  rw [h, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hβ : ((fun j : Fin g => (n j : ℂ)) ⬝ᵥ fun j : Fin g => z j + (β j : ℂ)) =
      ((fun j : Fin g => (n j : ℂ)) ⬝ᵥ z) + ∑ j : Fin g, ((n j : ℂ) * (β j : ℂ)) := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib]
  rw [hβ]
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
  ring

/-- Canonical `ϑ[0, 0](· | Ω)` is invariant under BOTH `weilTranslate m` and `weilModulate Ω n`,
forming the unique `ℤ^g × ℤ^g` Heisenberg–Weil vacuum state. -/
theorem riemannTheta_zero_char_invariant {g : ℕ} (Ω : SiegelUpperHalfSpace g)
    (m n : Fin g → ℤ) (z : Fin g → ℂ) :
    weilTranslate (fun j => (m j : ℝ)) (fun w => riemannTheta 0 0 w Ω) z =
        riemannTheta 0 0 z Ω ∧
      weilModulate Ω (fun j => (n j : ℝ)) (fun w => riemannTheta 0 0 w Ω) z =
        riemannTheta 0 0 z Ω := by
  refine ⟨?_, ?_⟩
  · simpa using riemannTheta_weilTranslate_eigen (0 : Fin g → ℝ) 0 Ω m z
  · simpa using riemannTheta_weilModulate_eigen (0 : Fin g → ℝ) 0 Ω n z

/-- Canonical `1 × 1` Siegel upper half-space point `Ω = i`. -/
def iSiegelOne : SiegelUpperHalfSpace 1 :=
  ⟨Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ), by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i; fin_cases j; simp
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
      · ext i j
        fin_cases i; fin_cases j; simp
      · have hv0 : v 0 ≠ 0 := by
          intro h0
          apply hv
          ext i
          fin_cases i
          exact h0
        have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr hv0
        simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_one] using hsq⟩

/-- Explicit non-commutativity witness in the fractional discrete Heisenberg–Weil algebra
(`a = 1/2`, `b = 1` gives `T_{1/2} S_1 = - S_1 T_{1/2} ≠ S_1 T_{1/2}`). -/
theorem exists_noncomm_weilHeisenberg :
    ∃ A B : ThetaWave 1 →ₗ[ℂ] ThetaWave 1, A.comp B ≠ B.comp A := by
  let a : Fin 1 → ℝ := fun _ => (1 / 2 : ℝ)
  let b : Fin 1 → ℝ := fun _ => (1 : ℝ)
  refine ⟨weilTranslate a, weilModulate iSiegelOne b, fun h => ?_⟩
  rw [weilTranslate_weilModulate_comm iSiegelOne a b] at h
  have hphase :
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin 1, ((b j * a j : ℝ) : ℂ)) = -1 := by
    have harg : (2 * Real.pi * Complex.I * ∑ j : Fin 1, ((b j * a j : ℝ) : ℂ)) =
        Real.pi * Complex.I := by
      simp only [Fin.sum_univ_one, a, b]
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [hphase] at h
  have h1 :
      ((-1 : ℂ) • ((weilModulate iSiegelOne b).comp (weilTranslate a))) (fun _ => (1 : ℂ)) 0 =
        ((weilModulate iSiegelOne b).comp (weilTranslate a)) (fun _ => (1 : ℂ)) 0 :=
    congrArg (fun T : ThetaWave 1 →ₗ[ℂ] ThetaWave 1 => T (fun _ => (1 : ℂ)) 0) h
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul,
    weilModulate_apply, weilTranslate_apply, mul_one] at h1
  set E := Complex.exp (Complex.I * Real.pi * ((fun j : Fin 1 => (b j : ℂ)) ⬝ᵥ
      (iSiegelOne.val *ᵥ fun j : Fin 1 => (b j : ℂ))) +
      2 * Real.pi * Complex.I * ((fun j : Fin 1 => (b j : ℂ)) ⬝ᵥ (0 : Fin 1 → ℂ)))
  have h2 : (2 : ℂ) * E = 0 := by linear_combination -h1
  exact Complex.exp_ne_zero _ ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end DiscreteHeisenbergWeilThetaVacua

end InfoGeometry.Twistor.SiegelPureSpinorThetaBridge
