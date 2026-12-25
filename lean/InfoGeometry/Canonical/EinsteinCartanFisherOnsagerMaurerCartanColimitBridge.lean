/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EinsteinCartanBianchiBridge
import InfoGeometry.Thermo.OnsagerDifferentialFormsBridge
import InfoGeometry.Canonical.FisherKreinVielbeinEinsteinBridge
import InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit
import InfoGeometry.Modular.ColimitFlowDerivation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic

/-!
# Colimit Unification: Einstein–Cartan Gravity, Fisher–Onsager Forms, and Maurer–Cartan Transport

Unifies three structural layers of `InfoGeometry` through inductive colimit towers:

1. **Einstein–Cartan Exterior Gravity along Inductive Module Towers**:
   Pushes `TetradVector`, `SpinConnectionMatrix`, `spinConnectionWedgeTetrad`, `torsionForm`,
   and `riemannCurvatureForm` from `InfoGeometry.Canonical.EinsteinCartanBianchiBridge` along
   `ExteriorAlgebra.map`, iterated bonding maps `linSeq`, and cocone maps `psi_lin` into a
   colimit module `V_inf`, proving exact compatibility and preservation of flat spin
   connections (`riemannCurvatureForm = 0`).
2. **Maurer–Cartan Operator Forms & Curvature along `StarAlgHom` Towers**:
   Connects left/right logarithmic Maurer–Cartan discrepancies (`u⁻¹ du`, `du u⁻¹`, commutator
   obstruction `[du, u⁻¹]`), curvature `dω + ω₁ ω₂ - ω₂ ω₁`, and the divisibility-colimit
   Euler approximant `opEuler k` along the `iota_seq` / `psi` tower from
   `InfoGeometry.Modular.ColimitFlowDerivation` and
   `InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit`.
3. **Onsager–Casimir & Fisher–BKM Operator 1-Forms along `ℝ`-Algebra Towers**:
   Pushes `Op1Form ℝ V A` along `ℝ`-algebra homomorphisms intertwining `OnsagerCasimirSystem`,
   iterated bonding maps `algSeq`, and cocone maps `psi_alg` into `A_inf`, proving exact stage
   invariance of `dissipative1Form`, `reversible1Form`, and `totalGenerator1Form`.
4. **Master Colimit Synthesis**:
   Combines the finite `4 × 4` Fisher–Krein soldering calibration
   (`FisherKreinVielbeinEinsteinBridge.neg_unit_tetrad_inducedMetric_eq_fisherKreinLorentz4`)
   with Einstein–Cartan, Maurer–Cartan, divisibility-Euler, and Onsager–Casimir colimit
   compatibilities alongside explicit noncommutative `2 × 2` and `4 × 4` matrix witnesses.
-/

noncomputable section

namespace InfoGeometry.Canonical.EinsteinCartanFisherOnsagerMaurerCartanColimitBridge

open scoped BigOperators
open InfoGeometry.Canonical
open InfoGeometry.OperatorAlgebra.ExteriorAlgebra
open InfoGeometry.Thermo.OnsagerClosure
open InfoGeometry.Thermo.OnsagerFormsBridge
open InfoGeometry.Canonical.FisherKreinVielbeinEinsteinBridge
open InfoGeometry.Analysis.NoncommutativeDivisibilityExpLogColimit
open InfoGeometry.Modular.ColimitFlowDerivation

/-! ## Section 1: Inductive Colimit Transport of Einstein–Cartan Torsion & Curvature -/

section EinsteinCartanColimit

/-- Pushforward of a tetrad vector `e : Fin d_dim → Λ(V)` along a linear map `f : V →ₗ[R] W`. -/
def mapTetrad {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {d_dim : ℕ}
    (f : V →ₗ[R] W) (e : TetradVector d_dim R V) : TetradVector d_dim R W :=
  fun a => ExteriorAlgebra.map f (e a)

/-- Pushforward of a spin connection matrix `ω : M_{d_dim}(Λ(V))` along `f : V →ₗ[R] W`. -/
def mapSpinConnection {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {d_dim : ℕ}
    (f : V →ₗ[R] W) (omega : SpinConnectionMatrix d_dim R V) : SpinConnectionMatrix d_dim R W :=
  fun i j => ExteriorAlgebra.map f (omega i j)

@[simp]
theorem mapTetrad_id {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {d_dim : ℕ} (e : TetradVector d_dim R V) :
    mapTetrad (LinearMap.id : V →ₗ[R] V) e = e := by
  funext a
  simp [mapTetrad]

@[simp]
theorem mapSpinConnection_id {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {d_dim : ℕ} (omega : SpinConnectionMatrix d_dim R V) :
    mapSpinConnection (LinearMap.id : V →ₗ[R] V) omega = omega := by
  funext i j
  simp [mapSpinConnection]

private theorem exteriorAlgebra_map_comp {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (g : V →ₗ[R] W) (f : U →ₗ[R] V) :
    ExteriorAlgebra.map (g.comp f) = (ExteriorAlgebra.map g).comp (ExteriorAlgebra.map f) := by
  apply ExteriorAlgebra.hom_ext
  ext u
  simp

theorem mapTetrad_comp {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {d_dim : ℕ} (g : V →ₗ[R] W) (f : U →ₗ[R] V) (e : TetradVector d_dim R U) :
    mapTetrad (g.comp f) e = mapTetrad g (mapTetrad f e) := by
  funext a
  simp only [mapTetrad, exteriorAlgebra_map_comp, AlgHom.comp_apply]

theorem mapSpinConnection_comp {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {d_dim : ℕ} (g : V →ₗ[R] W) (f : U →ₗ[R] V) (omega : SpinConnectionMatrix d_dim R U) :
    mapSpinConnection (g.comp f) omega = mapSpinConnection g (mapSpinConnection f omega) := by
  funext i j
  simp only [mapSpinConnection, exteriorAlgebra_map_comp, AlgHom.comp_apply]

/-- `ExteriorAlgebra.map f` intertwines `spinConnectionWedgeTetrad`. -/
theorem map_spinConnectionWedgeTetrad {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {d_dim : ℕ}
    (f : V →ₗ[R] W) (omega : SpinConnectionMatrix d_dim R V) (e : TetradVector d_dim R V) :
    mapTetrad f (spinConnectionWedgeTetrad omega e) =
      spinConnectionWedgeTetrad (mapSpinConnection f omega) (mapTetrad f e) := by
  funext a
  simp only [mapTetrad, mapSpinConnection, spinConnectionWedgeTetrad, map_sum, map_mul]

/-- Under exterior-differential compatibility `map f ∘ d_V = d_W ∘ map f`, pushforward commutes
with Cartan torsion `T = de + ω ∧ e`. -/
theorem map_torsionForm {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {d_dim : ℕ}
    (f : V →ₗ[R] W)
    (dV : Module.End R (ExteriorAlgebra R V))
    (dW : Module.End R (ExteriorAlgebra R W))
    (hd : ∀ x, ExteriorAlgebra.map f (dV x) = dW (ExteriorAlgebra.map f x))
    (omega : SpinConnectionMatrix d_dim R V) (e : TetradVector d_dim R V) :
    mapTetrad f (torsionForm dV omega e) =
      torsionForm dW (mapSpinConnection f omega) (mapTetrad f e) := by
  funext a
  dsimp [mapTetrad, mapSpinConnection, torsionForm, spinConnectionWedgeTetrad]
  rw [map_add, hd (e a), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul]

/-- Under exterior-differential compatibility, pushforward commutes with Riemann curvature
`R = dω + ω ∧ ω`. -/
theorem map_riemannCurvatureForm {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {d_dim : ℕ}
    (f : V →ₗ[R] W)
    (dV : Module.End R (ExteriorAlgebra R V))
    (dW : Module.End R (ExteriorAlgebra R W))
    (hd : ∀ x, ExteriorAlgebra.map f (dV x) = dW (ExteriorAlgebra.map f x))
    (omega : SpinConnectionMatrix d_dim R V) :
    mapSpinConnection f (riemannCurvatureForm dV omega) =
      riemannCurvatureForm dW (mapSpinConnection f omega) := by
  funext i j
  dsimp [mapSpinConnection, riemannCurvatureForm, matrixExteriorDerivative]
  rw [map_add, hd (omega i j), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]

/-- Iterated linear bonding maps along an inductive tower `V : ℕ → Type*` of `R`-modules. -/
def linSeq {R : Type*} [CommRing R] (V : ℕ → Type*)
    [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    (bond : ∀ n, V n →ₗ[R] V (n + 1)) (n : ℕ) : (m : ℕ) → V n →ₗ[R] V (n + m)
  | 0 => LinearMap.id
  | m + 1 => (bond (n + m)).comp (linSeq V bond n m)

/-- Cocone compatibility along iterated module tower bonding maps `linSeq`. -/
theorem psi_comp_linSeq {R : Type*} [CommRing R]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    (bond : ∀ n, V n →ₗ[R] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module R V_inf]
    (psi : ∀ n, V n →ₗ[R] V_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n) :
    ∀ n m, (psi (n + m)).comp (linSeq V bond n m) = psi n
  | n, 0 => by simp [linSeq]
  | n, m + 1 => by
    change (psi (n + m + 1)).comp ((bond (n + m)).comp (linSeq V bond n m)) = psi n
    rw [← LinearMap.comp_assoc, psi_comm (n + m), psi_comp_linSeq V bond V_inf psi psi_comm n m]

/-- Inductive colimit transport of Cartan torsion `torsionForm` from any finite stage `V n`
through `linSeq V bond n m` into `V_inf`. -/
theorem colimit_tower_torsionForm_compat {R : Type*} [CommRing R]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    (bond : ∀ n, V n →ₗ[R] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module R V_inf]
    (psi : ∀ n, V n →ₗ[R] V_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n)
    (dStage : ∀ n, Module.End R (ExteriorAlgebra R (V n)))
    (dInf : Module.End R (ExteriorAlgebra R V_inf))
    (hd : ∀ n x, ExteriorAlgebra.map (psi n) (dStage n x) = dInf (ExteriorAlgebra.map (psi n) x))
    {d_dim : ℕ} (n m : ℕ)
    (omega : SpinConnectionMatrix d_dim R (V n)) (e : TetradVector d_dim R (V n)) :
    torsionForm dInf (mapSpinConnection (psi (n + m)) (mapSpinConnection (linSeq V bond n m) omega))
        (mapTetrad (psi (n + m)) (mapTetrad (linSeq V bond n m) e)) =
      mapTetrad (psi n) (torsionForm (dStage n) omega e) := by
  rw [← mapSpinConnection_comp, ← mapTetrad_comp,
    psi_comp_linSeq V bond V_inf psi psi_comm n m,
    ← map_torsionForm (psi n) (dStage n) dInf (hd n) omega e]

/-- Inductive colimit transport of Riemann curvature `riemannCurvatureForm` from any stage `V n`
through `linSeq V bond n m` into `V_inf`. -/
theorem colimit_tower_riemannCurvatureForm_compat {R : Type*} [CommRing R]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    (bond : ∀ n, V n →ₗ[R] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module R V_inf]
    (psi : ∀ n, V n →ₗ[R] V_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n)
    (dStage : ∀ n, Module.End R (ExteriorAlgebra R (V n)))
    (dInf : Module.End R (ExteriorAlgebra R V_inf))
    (hd : ∀ n x, ExteriorAlgebra.map (psi n) (dStage n x) = dInf (ExteriorAlgebra.map (psi n) x))
    {d_dim : ℕ} (n m : ℕ) (omega : SpinConnectionMatrix d_dim R (V n)) :
    riemannCurvatureForm dInf
        (mapSpinConnection (psi (n + m)) (mapSpinConnection (linSeq V bond n m) omega)) =
      mapSpinConnection (psi n) (riemannCurvatureForm (dStage n) omega) := by
  rw [← mapSpinConnection_comp,
    psi_comp_linSeq V bond V_inf psi psi_comm n m,
    ← map_riemannCurvatureForm (psi n) (dStage n) dInf (hd n) omega]

/-- A flat spin connection (`riemannCurvatureForm (dStage n) omega i j = 0`) at any finite stage `V n`
remains flat after pushing forward into the colimit `V_inf`. -/
theorem colimit_tower_flat_spinConnection {R : Type*} [CommRing R]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    (bond : ∀ n, V n →ₗ[R] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module R V_inf]
    (psi : ∀ n, V n →ₗ[R] V_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n)
    (dStage : ∀ n, Module.End R (ExteriorAlgebra R (V n)))
    (dInf : Module.End R (ExteriorAlgebra R V_inf))
    (hd : ∀ n x, ExteriorAlgebra.map (psi n) (dStage n x) = dInf (ExteriorAlgebra.map (psi n) x))
    {d_dim : ℕ} (n m : ℕ) (omega : SpinConnectionMatrix d_dim R (V n))
    (hflat : ∀ i j, riemannCurvatureForm (dStage n) omega i j = 0) :
    ∀ i j, riemannCurvatureForm dInf
      (mapSpinConnection (psi (n + m)) (mapSpinConnection (linSeq V bond n m) omega)) i j = 0 := by
  intro i j
  have hcompat := congrFun (congrFun
    (colimit_tower_riemannCurvatureForm_compat V bond V_inf psi psi_comm dStage dInf hd n m omega) i) j
  rw [hcompat]
  dsimp [mapSpinConnection]
  rw [hflat i j, map_zero]

end EinsteinCartanColimit

/-! ## Section 2: Inductive Colimit Transport of Maurer–Cartan Forms & Curvature -/

section MaurerCartanColimit

/-- Left logarithmic Maurer–Cartan discrepancy `dx - u⁻¹ * du` in any associative ring. -/
def mcLeft {B : Type*} [Ring B] (dx du uinv : B) : B :=
  dx - uinv * du

/-- Right logarithmic Maurer–Cartan discrepancy `dx - du * u⁻¹` in any associative ring. -/
def mcRight {B : Type*} [Ring B] (dx du uinv : B) : B :=
  dx - du * uinv

/-- Noncommutative 2-form curvature bracket `dω + ω₁ * ω₂ - ω₂ * ω₁`. -/
def mcCurv {B : Type*} [Ring B] (dω ω₁ ω₂ : B) : B :=
  dω + (ω₁ * ω₂ - ω₂ * ω₁)

/-- Any `StarAlgHom` preserves the left Maurer–Cartan discrepancy `mcLeft`. -/
theorem starAlgHom_mcLeft {B₁ B₂ : Type*}
    [Ring B₁] [Algebra ℂ B₁] [StarRing B₁]
    [Ring B₂] [Algebra ℂ B₂] [StarRing B₂]
    (φ : B₁ →⋆ₐ[ℂ] B₂) (dx du uinv : B₁) :
    φ (mcLeft dx du uinv) = mcLeft (φ dx) (φ du) (φ uinv) := by
  simp only [mcLeft, map_sub, map_mul]

/-- Any `StarAlgHom` preserves the right Maurer–Cartan discrepancy `mcRight`. -/
theorem starAlgHom_mcRight {B₁ B₂ : Type*}
    [Ring B₁] [Algebra ℂ B₁] [StarRing B₁]
    [Ring B₂] [Algebra ℂ B₂] [StarRing B₂]
    (φ : B₁ →⋆ₐ[ℂ] B₂) (dx du uinv : B₁) :
    φ (mcRight dx du uinv) = mcRight (φ dx) (φ du) (φ uinv) := by
  simp only [mcRight, map_sub, map_mul]

/-- Exact commutator discrepancy `mcLeft - mcRight = [du, uinv]`. -/
theorem mcLeft_sub_mcRight {B : Type*} [Ring B] (dx du uinv : B) :
    mcLeft dx du uinv - mcRight dx du uinv = du * uinv - uinv * du := by
  simp only [mcLeft, mcRight]
  abel

/-- Any `StarAlgHom` preserves the Maurer–Cartan curvature bracket `dω + [ω₁, ω₂]`. -/
theorem starAlgHom_mcCurv {B₁ B₂ : Type*}
    [Ring B₁] [Algebra ℂ B₁] [StarRing B₁]
    [Ring B₂] [Algebra ℂ B₂] [StarRing B₂]
    (φ : B₁ →⋆ₐ[ℂ] B₂) (dω ω₁ ω₂ : B₁) :
    φ (mcCurv dω ω₁ ω₂) = mcCurv (φ dω) (φ ω₁) (φ ω₂) := by
  simp only [mcCurv, map_add, map_sub, map_mul]

/-- Inductive colimit transport of `mcLeft` along `iota_seq` and `psi` into `A_inf`. -/
theorem colimit_tower_mcLeft_compat
    (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, StarRing (A n)] [∀ n, StarModule ℂ (A n)]
    (iota : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (A_inf : Type*) [Ring A_inf] [Algebra ℂ A_inf]
    [StarRing A_inf] [StarModule ℂ A_inf]
    (psi : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (iota n) = psi n)
    (n m : ℕ) (dx du uinv : A n) :
    psi (n + m) (mcLeft (iota_seq A iota n m dx) (iota_seq A iota n m du)
        (iota_seq A iota n m uinv)) =
      mcLeft (psi n dx) (psi n du) (psi n uinv) := by
  simp only [starAlgHom_mcLeft, ← StarAlgHom.comp_apply, psi_comp_iota_seq A iota A_inf psi psi_comm n m]

/-- Inductive colimit transport of `mcRight` along `iota_seq` and `psi` into `A_inf`. -/
theorem colimit_tower_mcRight_compat
    (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, StarRing (A n)] [∀ n, StarModule ℂ (A n)]
    (iota : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (A_inf : Type*) [Ring A_inf] [Algebra ℂ A_inf]
    [StarRing A_inf] [StarModule ℂ A_inf]
    (psi : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (iota n) = psi n)
    (n m : ℕ) (dx du uinv : A n) :
    psi (n + m) (mcRight (iota_seq A iota n m dx) (iota_seq A iota n m du)
        (iota_seq A iota n m uinv)) =
      mcRight (psi n dx) (psi n du) (psi n uinv) := by
  simp only [starAlgHom_mcRight, ← StarAlgHom.comp_apply, psi_comp_iota_seq A iota A_inf psi psi_comm n m]

/-- Inductive colimit transport of the left/right Maurer–Cartan commutator `[du, uinv]`. -/
theorem colimit_tower_mcLeft_sub_mcRight_compat
    (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, StarRing (A n)] [∀ n, StarModule ℂ (A n)]
    (iota : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (A_inf : Type*) [Ring A_inf] [Algebra ℂ A_inf]
    [StarRing A_inf] [StarModule ℂ A_inf]
    (psi : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (iota n) = psi n)
    (n m : ℕ) (dx du uinv : A n) :
    mcLeft (psi (n + m) (iota_seq A iota n m dx))
        (psi (n + m) (iota_seq A iota n m du))
        (psi (n + m) (iota_seq A iota n m uinv)) -
      mcRight (psi (n + m) (iota_seq A iota n m dx))
        (psi (n + m) (iota_seq A iota n m du))
        (psi (n + m) (iota_seq A iota n m uinv)) =
      psi n du * psi n uinv - psi n uinv * psi n du := by
  simp only [← StarAlgHom.comp_apply, psi_comp_iota_seq A iota A_inf psi psi_comm n m,
    mcLeft_sub_mcRight]

/-- Inductive colimit transport of Maurer–Cartan curvature `dω + [ω₁, ω₂]`. -/
theorem colimit_tower_mcCurv_compat
    (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℂ (A n)]
    [∀ n, StarRing (A n)] [∀ n, StarModule ℂ (A n)]
    (iota : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (A_inf : Type*) [Ring A_inf] [Algebra ℂ A_inf]
    [StarRing A_inf] [StarModule ℂ A_inf]
    (psi : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (iota n) = psi n)
    (n m : ℕ) (dω ω₁ ω₂ : A n) :
    psi (n + m) (mcCurv (iota_seq A iota n m dω) (iota_seq A iota n m ω₁)
        (iota_seq A iota n m ω₂)) =
      mcCurv (psi n dω) (psi n ω₁) (psi n ω₂) := by
  simp only [starAlgHom_mcCurv, ← StarAlgHom.comp_apply, psi_comp_iota_seq A iota A_inf psi psi_comm n m]

end MaurerCartanColimit

/-! ## Section 3: Inductive Colimit Transport of Onsager–Casimir & Fisher 1-Forms -/

section OnsagerColimit

/-- Pushforward of an operator-valued 1-form `α : Op1Form ℝ V A₁` along `φ : A₁ →ₐ[ℝ] A₂`. -/
def pushOp1Form {V A₁ A₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [Ring A₁] [Algebra ℝ A₁] [Ring A₂] [Algebra ℝ A₂]
    (φ : A₁ →ₐ[ℝ] A₂) (α : Op1Form ℝ V A₁) : Op1Form ℝ V A₂ :=
  φ.toLinearMap.comp α

@[simp]
theorem pushOp1Form_apply {V A₁ A₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [Ring A₁] [Algebra ℝ A₁] [Ring A₂] [Algebra ℝ A₂]
    (φ : A₁ →ₐ[ℝ] A₂) (α : Op1Form ℝ V A₁) (u : V) :
    pushOp1Form φ α u = φ (α u) :=
  rfl

theorem pushOp1Form_comp {V A₁ A₂ A₃ : Type*} [AddCommGroup V] [Module ℝ V]
    [Ring A₁] [Algebra ℝ A₁] [Ring A₂] [Algebra ℝ A₂] [Ring A₃] [Algebra ℝ A₃]
    (ψ : A₂ →ₐ[ℝ] A₃) (φ : A₁ →ₐ[ℝ] A₂) (α : Op1Form ℝ V A₁) :
    pushOp1Form (ψ.comp φ) α = pushOp1Form ψ (pushOp1Form φ α) := by
  ext u
  rfl

/-- Functorial transport of `dissipative1Form` when `φ : A₁ →ₐ[ℝ] A₂` intertwines the
Onsager dissipative metrics on `S₁` and `S₂`. -/
theorem algHom_dissipative1Form {V A₁ A₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [Ring A₁] [Algebra ℝ A₁] [Ring A₂] [Algebra ℝ A₂]
    (S₁ : OnsagerCasimirSystem A₁) (S₂ : OnsagerCasimirSystem A₂)
    (φ : A₁ →ₐ[ℝ] A₂)
    (hL : ∀ x y : A₁, S₂.dissipative (φ x) (φ y) = S₁.dissipative x y)
    (α β : Op1Form ℝ V A₁) (u v : V) :
    dissipative1Form S₂ (pushOp1Form φ α) (pushOp1Form φ β) u v =
      dissipative1Form S₁ α β u v :=
  hL (α u) (β v)

/-- Functorial transport of `reversible1Form` when `φ : A₁ →ₐ[ℝ] A₂` intertwines the
Onsager reversible brackets on `S₁` and `S₂`. -/
theorem algHom_reversible1Form {V A₁ A₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [Ring A₁] [Algebra ℝ A₁] [Ring A₂] [Algebra ℝ A₂]
    (S₁ : OnsagerCasimirSystem A₁) (S₂ : OnsagerCasimirSystem A₂)
    (φ : A₁ →ₐ[ℝ] A₂)
    (hΩ : ∀ x y : A₁, S₂.reversible (φ x) (φ y) = S₁.reversible x y)
    (α β : Op1Form ℝ V A₁) (u v : V) :
    reversible1Form S₂ (pushOp1Form φ α) (pushOp1Form φ β) u v =
      reversible1Form S₁ α β u v :=
  hΩ (α u) (β v)

/-- Functorial transport of `totalGenerator1Form` when `φ` intertwines both dissipative and
reversible bilinear forms. -/
theorem algHom_totalGenerator1Form {V A₁ A₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [Ring A₁] [Algebra ℝ A₁] [Ring A₂] [Algebra ℝ A₂]
    (S₁ : OnsagerCasimirSystem A₁) (S₂ : OnsagerCasimirSystem A₂)
    (φ : A₁ →ₐ[ℝ] A₂)
    (hL : ∀ x y : A₁, S₂.dissipative (φ x) (φ y) = S₁.dissipative x y)
    (hΩ : ∀ x y : A₁, S₂.reversible (φ x) (φ y) = S₁.reversible x y)
    (α β : Op1Form ℝ V A₁) (u v : V) :
    totalGenerator1Form S₂ (pushOp1Form φ α) (pushOp1Form φ β) u v =
      totalGenerator1Form S₁ α β u v := by
  dsimp [totalGenerator1Form, OnsagerCasimirSystem.totalGenerator]
  rw [hL (α u) (β v), hΩ (α u) (β v)]

/-- Iterated bonding maps along an inductive tower `A : ℕ → Type*` of `ℝ`-algebras. -/
def algSeq (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℝ (A n)]
    (bond : ∀ n, A n →ₐ[ℝ] A (n + 1)) (n : ℕ) : (m : ℕ) → A n →ₐ[ℝ] A (n + m)
  | 0 => AlgHom.id ℝ (A n)
  | m + 1 => (bond (n + m)).comp (algSeq A bond n m)

/-- Cocone compatibility along iterated `ℝ`-algebra bonding maps `algSeq`. -/
theorem psi_comp_algSeq (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℝ (A n)]
    (bond : ∀ n, A n →ₐ[ℝ] A (n + 1))
    (A_inf : Type*) [Ring A_inf] [Algebra ℝ A_inf]
    (psi : ∀ n, A n →ₐ[ℝ] A_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n) :
    ∀ n m, (psi (n + m)).comp (algSeq A bond n m) = psi n
  | n, 0 => by simp [algSeq]
  | n, m + 1 => by
    change (psi (n + m + 1)).comp ((bond (n + m)).comp (algSeq A bond n m)) = psi n
    rw [← AlgHom.comp_assoc, psi_comm (n + m), psi_comp_algSeq A bond A_inf psi psi_comm n m]

/-- Inductive colimit invariance of Onsager–Casimir dissipative, reversible, and total
1-form pairings (`dissipative1Form`, `reversible1Form`, `totalGenerator1Form`) into `A_inf`. -/
theorem colimit_tower_onsager1Form_compat
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℝ (A n)]
    (bond : ∀ n, A n →ₐ[ℝ] A (n + 1))
    (A_inf : Type*) [Ring A_inf] [Algebra ℝ A_inf]
    (psi : ∀ n, A n →ₐ[ℝ] A_inf)
    (psi_comm : ∀ n, (psi (n + 1)).comp (bond n) = psi n)
    (S_stage : ∀ n, OnsagerCasimirSystem (A n))
    (S_inf : OnsagerCasimirSystem A_inf)
    (hL : ∀ n (x y : A n), S_inf.dissipative (psi n x) (psi n y) = (S_stage n).dissipative x y)
    (hΩ : ∀ n (x y : A n), S_inf.reversible (psi n x) (psi n y) = (S_stage n).reversible x y)
    (n m : ℕ) (α β : Op1Form ℝ V (A n)) (u v : V) :
    dissipative1Form S_inf (pushOp1Form (psi (n + m)) (pushOp1Form (algSeq A bond n m) α))
        (pushOp1Form (psi (n + m)) (pushOp1Form (algSeq A bond n m) β)) u v =
      dissipative1Form (S_stage n) α β u v ∧
    reversible1Form S_inf (pushOp1Form (psi (n + m)) (pushOp1Form (algSeq A bond n m) α))
        (pushOp1Form (psi (n + m)) (pushOp1Form (algSeq A bond n m) β)) u v =
      reversible1Form (S_stage n) α β u v ∧
    totalGenerator1Form S_inf (pushOp1Form (psi (n + m)) (pushOp1Form (algSeq A bond n m) α))
        (pushOp1Form (psi (n + m)) (pushOp1Form (algSeq A bond n m) β)) u v =
      totalGenerator1Form (S_stage n) α β u v := by
  rw [← pushOp1Form_comp, ← pushOp1Form_comp, psi_comp_algSeq A bond A_inf psi psi_comm n m]
  exact ⟨algHom_dissipative1Form (S_stage n) S_inf (psi n) (hL n) α β u v,
    algHom_reversible1Form (S_stage n) S_inf (psi n) (hΩ n) α β u v,
    algHom_totalGenerator1Form (S_stage n) S_inf (psi n) (hL n) (hΩ n) α β u v⟩

end OnsagerColimit

/-! ## Section 4: Noncommutative Witnesses, Fisher–Krein Calibration & Master Colimit Synthesis -/

section MasterSynthesis

/-- Explicit noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 1, 0], ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

/-- Explicit noncommutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 0 1, Matrix.single 0 1 1, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.single] at h01
  norm_num at h01

/-- Master colimit synthesis linking:
1. Calibrated `4 × 4` Fisher–Krein Lorentz readout with the soldering unit tetrad metric;
2. Inductive colimit invariance of Einstein–Cartan torsion and Riemann curvature (preserving flatness);
3. Inductive colimit transport of Maurer–Cartan discrepancies, curvature brackets, and divisibility-Euler operators;
4. Inductive colimit invariance of Onsager–Casimir dissipative, reversible, and total operator 1-form pairings. -/
theorem einsteinCartan_fisher_onsager_maurerCartan_colimit_synthesis
    {R V_src : Type*} [CommRing R] [AddCommGroup V_src] [Module ℝ V_src]
    (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)]
    (bondV : ∀ n, V n →ₗ[R] V (n + 1))
    (V_inf : Type*) [AddCommGroup V_inf] [Module R V_inf]
    (psiV : ∀ n, V n →ₗ[R] V_inf)
    (psiV_comm : ∀ n, (psiV (n + 1)).comp (bondV n) = psiV n)
    (dStage : ∀ n, Module.End R (ExteriorAlgebra R (V n)))
    (dInf : Module.End R (ExteriorAlgebra R V_inf))
    (hdV : ∀ n x, ExteriorAlgebra.map (psiV n) (dStage n x) = dInf (ExteriorAlgebra.map (psiV n) x))
    (C : ℕ → Type*) [∀ n, Ring (C n)] [∀ n, Algebra ℂ (C n)]
    [∀ n, StarRing (C n)] [∀ n, StarModule ℂ (C n)]
    [∀ n, Algebra ℝ (C n)] [∀ n, IsScalarTower ℝ ℂ (C n)]
    (iotaC : ∀ n, C n →⋆ₐ[ℂ] C (n + 1))
    (C_inf : Type*) [Ring C_inf] [Algebra ℂ C_inf]
    [StarRing C_inf] [StarModule ℂ C_inf]
    [Algebra ℝ C_inf] [IsScalarTower ℝ ℂ C_inf]
    (psiC : ∀ n, C n →⋆ₐ[ℂ] C_inf)
    (psiC_comm : ∀ n, (psiC (n + 1)).comp (iotaC n) = psiC n)
    (A : ℕ → Type*) [∀ n, Ring (A n)] [∀ n, Algebra ℝ (A n)]
    (bondA : ∀ n, A n →ₐ[ℝ] A (n + 1))
    (A_inf : Type*) [Ring A_inf] [Algebra ℝ A_inf]
    (psiA : ∀ n, A n →ₐ[ℝ] A_inf)
    (psiA_comm : ∀ n, (psiA (n + 1)).comp (bondA n) = psiA n)
    (S_stage : ∀ n, OnsagerCasimirSystem (A n))
    (S_inf : OnsagerCasimirSystem A_inf)
    (hL : ∀ n (x y : A n), S_inf.dissipative (psiA n x) (psiA n y) = (S_stage n).dissipative x y)
    (hΩ : ∀ n (x y : A n), S_inf.reversible (psiA n x) (psiA n y) = (S_stage n).reversible x y)
    {d_dim : ℕ} (n m : ℕ)
    (omega : SpinConnectionMatrix d_dim R (V n)) (e : TetradVector d_dim R (V n))
    (k : PNatDiv) (dx du uinv dω ω₁ ω₂ X : C n)
    (α β : Op1Form ℝ V_src (A n)) (u v : V_src) :
    (-InfoGeometry.Physics.SolderingSpinConnectionBogoliubov.inducedMetric
        (InfoGeometry.Physics.SolderingSpinConnectionBogoliubov.tetradDiag 1 1 1 1) =
      (Matrix.of InfoGeometry.Physics.FisherKreinLorentz.fisherKreinLorentz4 :
        Matrix (Fin 4) (Fin 4) ℝ)) ∧
    (torsionForm dInf (mapSpinConnection (psiV (n + m)) (mapSpinConnection (linSeq V bondV n m) omega))
        (mapTetrad (psiV (n + m)) (mapTetrad (linSeq V bondV n m) e)) =
      mapTetrad (psiV n) (torsionForm (dStage n) omega e)) ∧
    (riemannCurvatureForm dInf
        (mapSpinConnection (psiV (n + m)) (mapSpinConnection (linSeq V bondV n m) omega)) =
      mapSpinConnection (psiV n) (riemannCurvatureForm (dStage n) omega)) ∧
    (psiC (n + m) (mcLeft (iota_seq C iotaC n m dx) (iota_seq C iotaC n m du)
        (iota_seq C iotaC n m uinv)) =
      mcLeft (psiC n dx) (psiC n du) (psiC n uinv)) ∧
    (psiC (n + m) (mcCurv (iota_seq C iotaC n m dω) (iota_seq C iotaC n m ω₁)
        (iota_seq C iotaC n m ω₂)) =
      mcCurv (psiC n dω) (psiC n ω₁) (psiC n ω₂)) ∧
    (psiC (n + m) (opEuler k (iota_seq C iotaC n m X)) = opEuler k (psiC n X)) ∧
    (dissipative1Form S_inf (pushOp1Form (psiA (n + m)) (pushOp1Form (algSeq A bondA n m) α))
        (pushOp1Form (psiA (n + m)) (pushOp1Form (algSeq A bondA n m) β)) u v =
      dissipative1Form (S_stage n) α β u v ∧
    reversible1Form S_inf (pushOp1Form (psiA (n + m)) (pushOp1Form (algSeq A bondA n m) α))
        (pushOp1Form (psiA (n + m)) (pushOp1Form (algSeq A bondA n m) β)) u v =
      reversible1Form (S_stage n) α β u v) := by
  refine ⟨neg_unit_tetrad_inducedMetric_eq_fisherKreinLorentz4,
    colimit_tower_torsionForm_compat V bondV V_inf psiV psiV_comm dStage dInf hdV n m omega e,
    colimit_tower_riemannCurvatureForm_compat V bondV V_inf psiV psiV_comm dStage dInf hdV n m omega,
    colimit_tower_mcLeft_compat C iotaC C_inf psiC psiC_comm n m dx du uinv,
    colimit_tower_mcCurv_compat C iotaC C_inf psiC psiC_comm n m dω ω₁ ω₂,
    colimit_tower_opEuler_compat C iotaC C_inf psiC psiC_comm k n m X,
    ?_, ?_⟩
  · exact (colimit_tower_onsager1Form_compat A bondA A_inf psiA psiA_comm S_stage S_inf hL hΩ
      n m α β u v).1
  · exact (colimit_tower_onsager1Form_compat A bondA A_inf psiA psiA_comm S_stage S_inf hL hΩ
      n m α β u v).2.1

end MasterSynthesis

end InfoGeometry.Canonical.EinsteinCartanFisherOnsagerMaurerCartanColimitBridge
