/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.End
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.BostConnesClassFieldTheoryBridge
import InfoGeometry.Algebra.BostConnesGeneratorsBridge
import InfoGeometry.Algebra.BostConnesModularAutomorphismBridge
import InfoGeometry.Algebra.CliffordBraidingInterfaces
import InfoGeometry.Algebra.MajoranaClockReencoding
import InfoGeometry.Algebra.MajoranaQuartic
import InfoGeometry.Algebraic.FrobeniusGolayPerfection
import InfoGeometry.Arithmetic.PrimeCyclotomicFieldMaps
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Canonical.MajoranaStellarMultipoleBridge
import InfoGeometry.Combinatorics.BinaryGolayCyclotomicCosets
import InfoGeometry.Nuclear.ChiralDrazinBridge
import InfoGeometry.Nuclear.EmergentCollectiveMetricBridge
import InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock
import InfoGeometry.PureMath.ColimitLimitLatticeBridge
import InfoGeometry.PureMath.DyadicColimitProfiniteLimit
import InfoGeometry.PureMath.FilteredColimitProjectiveLimit
import InfoGeometry.PureMath.FiniteFieldCoveringGalois
import InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
import InfoGeometry.PureMath.MajoranaPolynomialGalois
import InfoGeometry.PureMath.OperatorMobiusLoxodromic
import InfoGeometry.PureMath.OzakiLimitDuality
import InfoGeometry.Quantum.MajoranaQuarticFour
import InfoGeometry.Topology.KleinBrillouinBase
import InfoGeometry.Topology.KleinBottleOrbitQuotient
import InfoGeometry.Topology.KleinRealOperatorDescent

/-!
Four Galois Faces Synthesis: Cyclotomic, Drazin Picard–Vessiot, Majorana, and Frobenius Covers

This module synthesizes concrete algebraic, differential, polynomial, and
covering-space Galois bridges by reusing the repository's existing owner modules:

* **Section 0 (Starting Kernel):** unipotent `G_a` representations of
  square-zero nilpotents, cyclotomic CRT unit projections, and finite-permutation
  sum invariants (`finite_permutation_sum_invariant` / `majorana_galois_power_sum_invariant`).
* **Section 1 (Face 1 — Abelian / Cyclotomic Galois & Bost–Connes Duality):**
  finite cyclotomic Galois groups over `ℚ`, diamond-free restriction maps, CRT,
  and the projective limit `CyclotomicGalProjLimit ≃* ZHatUnits` acting on
  `DivModColimit` / `ℚ/ℤ`, equivariantly with `BostConnesHeckeAlgebra` and
  `OzakiLimitDuality` Pontryagin duality. (This owner does not identify
  `ZHatUnits` with automorphisms of an external maximal abelian closure via
  Kronecker–Weber.)
* **Section 2 (Face 2 — Drazin One-Parameter Dynamics):** parabolic (`G_a`),
  elliptic (`U(1)`), hyperbolic (`G_m`), and loxodromic (`G_m × U(1)`)
  Krein–Langer matrix modes, core–radical and `NormedSpace.exp` splits, a
  `Derivation` constant-ratio lemma, and concrete bridges to
  `ChiralDrazinBridge.tacWitnessSystem` and `EmergentCollectiveMetricBridge.witnessECM`.
  (These do not classify general Picard–Vessiot differential Galois groups.)
* **Section 3 (Face 3 — Classical Galois Theory of the Majorana Polynomial):**
  `MajoranaPolynomialGalois` and `MajoranaSpinCoherentVietaBridge` bridges for
  `Gal(p) ↪ S_{2J}`, Newton–Girard identities, Vieta's theorem, Abel–Ruffini
  insolvability, `S_{2J}`-invariant spherical-design multipoles (`T_1..T_4`),
  and `A_4`-invariant / `S_4`-sign-equivariant Majorana quartic operators.
* **Section 4 (Face 4 — Finite-Field Frobenius & Covering Galois Theory):**
  `FrobeniusGolayPerfection` / `FiniteFieldCoveringGalois` bridges for the
  `1 + 11 + 11` mod-`23` Golay Frobenius orbits, `Gal(𝔽₄/𝔽₂) ≅ ℤ/2ℤ` and Conway's
  `[6, 3, 4]` Hexacode, the degree-2 Klein bottle cover `T² → K²` (with explicit
  `2π`-equivalence between `Torus2` and `BrillouinTorus`), and the pro-2 odometer
  on `{0, 1}^ℕ` intertwining `odometerStepTwoAdic` and `odometerStepProfinite`.
* **Section 5:** explicit Trap T16 noncommutativity witnesses for every matrix
  and operator carrier appearing in Sections 0–4.
-/

set_option autoImplicit false

namespace MathArchetypes.GaloisDrazinPicardVessiot

open scoped BigOperators Matrix

/-! ## Section 0: Unipotent Representations, CRT Units, and Permutation Sums -/

section SquareZeroUnipotentRepresentation

variable {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A]

def unipotentGa (N : A) (t : 𝕜) : A := 1 + t • N

theorem unipotentGa_zero (N : A) : unipotentGa N (0 : 𝕜) = 1 := by simp [unipotentGa]

theorem unipotentGa_add (N : A) (hN : N * N = 0) (t₁ t₂ : 𝕜) :
    unipotentGa N (t₁ + t₂) = unipotentGa N t₁ * unipotentGa N t₂ := by
  dsimp [unipotentGa]
  let a : A := t₁ • N
  let b : A := t₂ • N
  have hab : a * b = 0 := by
    dsimp [a, b]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hN, smul_zero, smul_zero]
  have hrhs : (1 + a) * (1 + b) = 1 + a + b + a * b := by noncomm_ring
  change 1 + (t₁ + t₂) • N = (1 + a) * (1 + b)
  rw [hrhs, hab, add_zero]
  dsimp [a, b]
  rw [add_smul]
  abel

theorem unipotentGa_inv (N : A) (hN : N * N = 0) (t : 𝕜) :
    unipotentGa N t * unipotentGa N (-t) = 1 := by
  rw [← unipotentGa_add N hN t (-t), add_neg_cancel, unipotentGa_zero]

theorem unipotentGa_comm (M N : A) (hMN : M * N = N * M) (t : 𝕜) :
    M * unipotentGa N t = unipotentGa N t * M := by
  dsimp [unipotentGa]
  rw [mul_add, add_mul, mul_one, one_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hMN]

/-- Additive-to-unit group homomorphism `Multiplicative 𝕜 →* Aˣ` generated by `N` (`N² = 0`). -/
def unipotentGaHom (N : A) (hN : N * N = 0) : Multiplicative 𝕜 →* Aˣ where
  toFun t :=
    { val := unipotentGa N t.toAdd
      inv := unipotentGa N (-t.toAdd)
      val_inv := unipotentGa_inv N hN t.toAdd
      inv_val := by
        have h := unipotentGa_inv N hN (-t.toAdd)
        simpa only [neg_neg] using h }
  map_one' := by
    apply Units.ext
    exact unipotentGa_zero N
  map_mul' t₁ t₂ := by
    apply Units.ext
    exact unipotentGa_add N hN t₁.toAdd t₂.toAdd

abbrev unipotentGaUnit (N : A) (hN : N * N = 0) : Multiplicative 𝕜 →* Aˣ :=
  unipotentGaHom N hN

@[simp]
theorem unipotentGaHom_val (N : A) (hN : N * N = 0) (t : Multiplicative 𝕜) :
    ((unipotentGaHom N hN t : Aˣ) : A) = unipotentGa N t.toAdd := rfl

theorem unipotentGaHom_comm (M N : A) (hN : N * N = 0) (hMN : Commute M N)
    (t : Multiplicative 𝕜) :
    Commute M ((unipotentGaHom N hN t : Aˣ) : A) := by
  change M * unipotentGa N t.toAdd = unipotentGa N t.toAdd * M
  exact unipotentGa_comm M N hMN t.toAdd

theorem unipotentGaHom_injective (N : A) (hN : N * N = 0)
    (hFaithful : ∀ t : 𝕜, t • N = 0 → t = 0) :
    Function.Injective (unipotentGaHom (𝕜 := 𝕜) N hN) := by
  intro t₁ t₂ h
  have hv : (unipotentGaHom (𝕜 := 𝕜) N hN t₁ : A) =
      (unipotentGaHom (𝕜 := 𝕜) N hN t₂ : A) :=
    congrArg Units.val h
  dsimp [unipotentGaHom, unipotentGa] at hv
  have hsub : (t₁.toAdd - t₂.toAdd) • N = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel hv
  have heq : t₁.toAdd - t₂.toAdd = 0 := hFaithful _ hsub
  exact Multiplicative.toAdd.injective (sub_eq_zero.mp heq)

theorem unipotentGaHom_injective_of_field {F : Type*} [Field F] {B : Type*} [Ring B]
    [Algebra F B] (N : B) (hN : N * N = 0) (hNe : N ≠ 0) :
    Function.Injective (unipotentGaHom (𝕜 := F) N hN) := by
  refine unipotentGaHom_injective (𝕜 := F) N hN fun t ht => ?_
  exact (smul_eq_zero.mp ht).resolve_right hNe

/-- Conjugating a square-zero unipotent flow conjugates its generator. -/
theorem unipotentGa_conj (L : Aˣ) (N : A) (t : 𝕜) :
    (L : A) * unipotentGa N t * ((L⁻¹ : Aˣ) : A) =
      unipotentGa ((L : A) * N * ((L⁻¹ : Aˣ) : A)) t := by
  dsimp [unipotentGa]
  rw [mul_add, add_mul, mul_one, Units.mul_inv]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

end SquareZeroUnipotentRepresentation

section CyclotomicCRTUnits

def cyclotomicUnitProj {m n : ℕ} (h : m ∣ n) : (ZMod n)ˣ →* (ZMod m)ˣ :=
  Units.map (ZMod.castHom h (ZMod m)).toMonoidHom

theorem cyclotomicUnitProj_comp {k m n : ℕ} (h₁ : k ∣ m) (h₂ : m ∣ n) :
    (cyclotomicUnitProj h₁).comp (cyclotomicUnitProj h₂) =
      cyclotomicUnitProj (Nat.dvd_trans h₁ h₂) :=
  ZMod.unitsMap_comp h₁ h₂

theorem cyclotomicUnit_crt_injective (m₁ m₂ : ℕ) (hcop : Nat.Coprime m₁ m₂)
    (u v : (ZMod (m₁ * m₂))ˣ)
    (h1 : cyclotomicUnitProj (dvd_mul_right m₁ m₂) u = cyclotomicUnitProj (dvd_mul_right m₁ m₂) v)
    (h2 : cyclotomicUnitProj (dvd_mul_left m₂ m₁) u = cyclotomicUnitProj (dvd_mul_left m₂ m₁) v) :
    u = v := by
  ext
  have hu1 : ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (u : ZMod (m₁ * m₂)) =
      ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (v : ZMod (m₁ * m₂)) := congrArg Units.val h1
  have hu2 : ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) (u : ZMod (m₁ * m₂)) =
      ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) (v : ZMod (m₁ * m₂)) := congrArg Units.val h2
  have hinj := RingEquiv.injective (ZMod.chineseRemainder hcop)
  apply hinj
  ext
  · simpa [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.fst_zmod_cast] using hu1
  · simpa [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.snd_zmod_cast] using hu2

theorem cyclotomicUnitProj_eq_unitsMap {m n : ℕ} (h : m ∣ n) :
    cyclotomicUnitProj h = ZMod.unitsMap h := rfl

/-- Two-channel CRT unit isomorphism `(ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ`. -/
def cyclotomicUnitCRTEquiv {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂) :
    (ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

@[simp]
theorem cyclotomicUnitCRTEquiv_fst {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (u : (ZMod (m₁ * m₂))ˣ) :
    (cyclotomicUnitCRTEquiv hcop u).1 = cyclotomicUnitProj (dvd_mul_right m₁ m₂) u := by
  ext1
  change (ZMod.castHom (show m₁.lcm m₂ ∣ m₁ * m₂ by simp [Nat.lcm_dvd_iff])
    (ZMod m₁ × ZMod m₂) (u : ZMod (m₁ * m₂))).1 =
    ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (u : ZMod (m₁ * m₂))
  rw [ZMod.castHom_apply, ZMod.castHom_apply, Prod.fst_zmod_cast]

@[simp]
theorem cyclotomicUnitCRTEquiv_snd {m₁ m₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (u : (ZMod (m₁ * m₂))ˣ) :
    (cyclotomicUnitCRTEquiv hcop u).2 = cyclotomicUnitProj (dvd_mul_left m₂ m₁) u := by
  ext1
  change (ZMod.castHom (show m₁.lcm m₂ ∣ m₁ * m₂ by simp [Nat.lcm_dvd_iff])
    (ZMod m₁ × ZMod m₂) (u : ZMod (m₁ * m₂))).2 =
    ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) (u : ZMod (m₁ * m₂))
  rw [ZMod.castHom_apply, ZMod.castHom_apply, Prod.snd_zmod_cast]

theorem cyclotomicUnitCRTEquiv_card (m₁ m₂ : ℕ) (hcop : Nat.Coprime m₁ m₂) :
    Nat.card (ZMod (m₁ * m₂))ˣ = Nat.card (ZMod m₁)ˣ * Nat.card (ZMod m₂)ˣ := by
  rw [Nat.card_congr (cyclotomicUnitCRTEquiv hcop).toEquiv, Nat.card_prod]

/-- Multi-channel CRT unit projection from `(ZMod ms.prod)ˣ` to `∀ i, (ZMod (ms.get i))ˣ`. -/
def cyclotomicUnitListCRT (ms : List ℕ) :
    (ZMod ms.prod)ˣ →* ∀ i : Fin ms.length, (ZMod (ms.get i))ˣ where
  toFun u i := cyclotomicUnitProj (List.dvd_prod (List.get_mem ms i)) u
  map_one' := by
    funext i
    exact map_one _
  map_mul' u v := by
    funext i
    exact map_mul _ u v

theorem cyclotomicUnit_list_bijective (ms : List ℕ) (hpair : ms.Pairwise Nat.Coprime) :
    Function.Bijective (cyclotomicUnitListCRT ms) := by
  induction ms with
  | nil =>
      have : Subsingleton (ZMod ([].prod : ℕ))ˣ := by
        rw [List.prod_nil]
        infer_instance
      refine ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨1, funext fun i => i.elim0⟩⟩
  | cons m ms ih =>
      rw [List.pairwise_cons] at hpair
      rcases hpair with ⟨hm_cop, hms_pair⟩
      have hcop_prod : Nat.Coprime m ms.prod :=
        Nat.coprime_list_prod_right_iff.mpr hm_cop
      have ih_bij := ih hms_pair
      constructor
      · intro u v huv
        have h1 : cyclotomicUnitProj (dvd_mul_right m ms.prod) u =
            cyclotomicUnitProj (dvd_mul_right m ms.prod) v := by
          have h0 := congrFun huv ⟨0, Nat.zero_lt_succ ms.length⟩
          exact h0
        have h2 : cyclotomicUnitProj (dvd_mul_left ms.prod m) u =
            cyclotomicUnitProj (dvd_mul_left ms.prod m) v := by
          apply ih_bij.injective
          funext i
          have hi := congrFun huv i.succ
          dsimp [cyclotomicUnitListCRT] at hi ⊢
          have hcomp1 : cyclotomicUnitProj (List.dvd_prod (List.get_mem ms i))
              (cyclotomicUnitProj (dvd_mul_left ms.prod m) u) =
              cyclotomicUnitProj (List.dvd_prod (List.get_mem (m :: ms) i.succ)) u := by
            exact congrArg (fun f : (ZMod (m :: ms).prod)ˣ →* (ZMod (ms.get i))ˣ => f u)
              (cyclotomicUnitProj_comp (List.dvd_prod (List.get_mem ms i))
                (dvd_mul_left ms.prod m))
          have hcomp2 : cyclotomicUnitProj (List.dvd_prod (List.get_mem ms i))
              (cyclotomicUnitProj (dvd_mul_left ms.prod m) v) =
              cyclotomicUnitProj (List.dvd_prod (List.get_mem (m :: ms) i.succ)) v := by
            exact congrArg (fun f : (ZMod (m :: ms).prod)ˣ →* (ZMod (ms.get i))ˣ => f v)
              (cyclotomicUnitProj_comp (List.dvd_prod (List.get_mem ms i))
                (dvd_mul_left ms.prod m))
          rw [hcomp1, hcomp2]
          exact hi
        exact cyclotomicUnit_crt_injective m ms.prod hcop_prod u v h1 h2
      · intro y
        obtain ⟨u_tail, hu_tail⟩ := ih_bij.surjective (fun i : Fin ms.length => y i.succ)
        let u := (cyclotomicUnitCRTEquiv hcop_prod).symm (y 0, u_tail)
        refine ⟨u, funext fun i => ?_⟩
        rcases i with ⟨_ | j, hj⟩
        · have hf := congrArg Prod.fst
              ((cyclotomicUnitCRTEquiv hcop_prod).apply_symm_apply (y 0, u_tail))
          rw [cyclotomicUnitCRTEquiv_fst] at hf
          exact hf
        · have hs := congrArg Prod.snd
              ((cyclotomicUnitCRTEquiv hcop_prod).apply_symm_apply (y 0, u_tail))
          rw [cyclotomicUnitCRTEquiv_snd] at hs
          have hj_eq := congrFun hu_tail ⟨j, Nat.lt_of_succ_lt_succ hj⟩
          have hcomp : cyclotomicUnitProj
              (List.dvd_prod (List.get_mem (m :: ms) ⟨j + 1, hj⟩)) u =
              cyclotomicUnitProj
                (List.dvd_prod (List.get_mem ms ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
                (cyclotomicUnitProj (dvd_mul_left ms.prod m) u) := by
            exact (congrArg (fun f : (ZMod (m :: ms).prod)ˣ →*
                (ZMod (ms.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩))ˣ => f u)
              (cyclotomicUnitProj_comp
                (List.dvd_prod (List.get_mem ms ⟨j, Nat.lt_of_succ_lt_succ hj⟩))
                (dvd_mul_left ms.prod m))).symm
          change cyclotomicUnitProj (List.dvd_prod (List.get_mem (m :: ms) ⟨j + 1, hj⟩)) u =
            y ⟨j + 1, hj⟩
          rw [hcomp, hs]
          exact hj_eq

end CyclotomicCRTUnits

section FinitePermutationInvariants

theorem finite_permutation_sum_invariant {n : ℕ} {α M : Type*} [AddCommMonoid M]
    (σ : Equiv.Perm (Fin n)) (z : Fin n → α) (f : α → M) :
    (∑ a : Fin n, f (z (σ a))) = ∑ a : Fin n, f (z a) :=
  Fintype.sum_equiv σ (fun a => f (z (σ a))) (fun a => f (z a)) fun _ => rfl

/-- Preserved kernel name for finite-permutation invariance of root/stellar sums. -/
theorem majorana_galois_power_sum_invariant {n : ℕ} {α M : Type*} [AddCommMonoid M]
    (σ : Equiv.Perm (Fin n)) (z : Fin n → α) (f : α → M) :
    (∑ a : Fin n, f (z (σ a))) = ∑ a : Fin n, f (z a) :=
  finite_permutation_sum_invariant σ z f

end FinitePermutationInvariants

/-! ## Section 1: Face 1 — Abelian / Cyclotomic Galois Theory & Bost–Connes Duality -/

section Face1CyclotomicBostConnes

noncomputable section

open InfoGeometry.PureMath.DyadicColimitProfiniteLimit
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.OzakiLimitDuality
open InfoGeometry.Algebra.BostConnesGenerators
open InfoGeometry.Algebra.BostConnesModularAutomorphism
open InfoGeometry.Algebra.BostConnesClassFieldTheory
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge

local instance (N : ℕ+) : NeZero (N : ℕ) := ⟨N.pos.ne'⟩

local instance (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

local instance (n : ℕ) [NeZero n] :
    NumberField (CyclotomicField n ℚ) :=
  IsCyclotomicExtension.numberField {n} ℚ (CyclotomicField n ℚ)

/-- Native Mathlib isomorphism `Gal(K/ℚ) ≃* (ZMod n)ˣ` for any `n`-th cyclotomic extension `K/ℚ`. -/
def ratCyclotomicGalEquiv (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] : (K ≃ₐ[ℚ] K) ≃* (ZMod n)ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod n K

/-- Commutativity of `Gal(K/ℚ)` for any `n`-th cyclotomic extension `K/ℚ`. -/
theorem ratCyclotomicGal_comm (n : ℕ) [NeZero n] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {n} ℚ K] (σ τ : K ≃ₐ[ℚ] K) :
    σ * τ = τ * σ := by
  apply (ratCyclotomicGalEquiv n K).injective
  rw [map_mul, map_mul, mul_comm]

/-- Native Mathlib isomorphism `Gal(ℚ(ζ_n)/ℚ) ≃* (ZMod n)ˣ`. -/
def cyclotomicGalEquivZMod (n : ℕ) [NeZero n] :
    Gal(CyclotomicField n ℚ / ℚ) ≃* (ZMod n)ˣ :=
  ratCyclotomicGalEquiv n (CyclotomicField n ℚ)

/-- Galois action on the canonical primitive `n`-th root `ζ_n` in `CyclotomicField n ℚ`. -/
theorem cyclotomicGal_zeta_action (n : ℕ) [NeZero n]
    (σ : Gal(CyclotomicField n ℚ / ℚ)) :
    σ (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) =
      (IsCyclotomicExtension.zeta n ℚ (CyclotomicField n ℚ)) ^
        (cyclotomicGalEquivZMod n σ).val.val :=
  IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq n (CyclotomicField n ℚ) σ
    (IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)).pow_eq_one

/-- Diamond-free Galois restriction `Gal(ℚ(ζ_n)/ℚ) →* Gal(ℚ(ζ_m)/ℚ)` for `m ∣ n`,
installing local `Algebra` and `IsScalarTower` instances only inside the definition body. -/
def cyclotomicRestrict {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) :
    Gal(CyclotomicField n ℚ / ℚ) →* Gal(CyclotomicField m ℚ / ℚ) := by
  let emb := InfoGeometry.Arithmetic.cyclotomicFieldEmbedding (NeZero.pos m) (NeZero.pos n) h
  letI : Algebra (CyclotomicField m ℚ) (CyclotomicField n ℚ) := emb.toRingHom.toAlgebra
  letI : IsScalarTower ℚ (CyclotomicField m ℚ) (CyclotomicField n ℚ) :=
    IsScalarTower.of_algebraMap_eq (fun x => (emb.commutes x).symm)
  letI : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  exact AlgEquiv.restrictNormalHom (CyclotomicField m ℚ)

/-- Restriction compatibility between `cyclotomicRestrict` and `cyclotomicUnitProj`. -/
theorem cyclotomicGal_restrict_compat {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (σ : Gal(CyclotomicField n ℚ / ℚ)) :
    cyclotomicGalEquivZMod m (cyclotomicRestrict h σ) =
      cyclotomicUnitProj h (cyclotomicGalEquivZMod n σ) := by
  let emb := InfoGeometry.Arithmetic.cyclotomicFieldEmbedding (NeZero.pos m) (NeZero.pos n) h
  let _ : Algebra (CyclotomicField m ℚ) (CyclotomicField n ℚ) := emb.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ (CyclotomicField m ℚ) (CyclotomicField n ℚ) :=
    IsScalarTower.of_algebraMap_eq (fun x => (emb.commutes x).symm)
  let _ : IsGalois ℚ (CyclotomicField m ℚ) :=
    IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  change IsCyclotomicExtension.Rat.galEquivZMod m (CyclotomicField m ℚ)
      (σ.restrictNormal (CyclotomicField m ℚ)) =
    ZMod.unitsMap h (IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ) σ)
  exact IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply n (CyclotomicField n ℚ)
    (CyclotomicField m ℚ) h σ

theorem cyclotomicRestrict_self (n : ℕ) [NeZero n] :
    cyclotomicRestrict (dvd_refl n) = MonoidHom.id (Gal(CyclotomicField n ℚ / ℚ)) := by
  refine MonoidHom.ext fun σ => ?_
  apply (cyclotomicGalEquivZMod n).injective
  rw [cyclotomicGal_restrict_compat (dvd_refl n) σ, cyclotomicUnitProj_eq_unitsMap,
    ZMod.unitsMap_self]
  rfl

theorem cyclotomicRestrict_comp {k m n : ℕ} [NeZero k] [NeZero m] [NeZero n]
    (h₁ : k ∣ m) (h₂ : m ∣ n) :
    (cyclotomicRestrict h₁).comp (cyclotomicRestrict h₂) =
      cyclotomicRestrict (dvd_trans h₁ h₂) := by
  refine MonoidHom.ext fun σ => ?_
  apply (cyclotomicGalEquivZMod k).injective
  simp only [MonoidHom.comp_apply]
  rw [cyclotomicGal_restrict_compat h₁, cyclotomicGal_restrict_compat h₂,
    cyclotomicGal_restrict_compat (dvd_trans h₁ h₂)]
  exact congrArg (fun f : (ZMod n)ˣ →* (ZMod k)ˣ => f (cyclotomicGalEquivZMod n σ))
    (cyclotomicUnitProj_comp h₁ h₂)

/-- CRT decomposition of finite cyclotomic Galois groups for coprime conductors. -/
def cyclotomicGalCRTEquiv {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : Nat.Coprime m₁ m₂) :
    Gal(CyclotomicField (m₁ * m₂) ℚ / ℚ) ≃*
      Gal(CyclotomicField m₁ ℚ / ℚ) × Gal(CyclotomicField m₂ ℚ / ℚ) :=
  let e₁ := (cyclotomicGalEquivZMod m₁).symm
  let e₂ := (cyclotomicGalEquivZMod m₂).symm
  let prodEquiv : (ZMod m₁)ˣ × (ZMod m₂)ˣ ≃*
      Gal(CyclotomicField m₁ ℚ / ℚ) × Gal(CyclotomicField m₂ ℚ / ℚ) :=
    { toFun := fun p => (e₁ p.1, e₂ p.2)
      invFun := fun q => (e₁.symm q.1, e₂.symm q.2)
      left_inv := fun p => Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
      right_inv := fun q => Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
      map_mul' := fun p q => Prod.ext (e₁.map_mul p.1 q.1) (e₂.map_mul p.2 q.2) }
  (cyclotomicGalEquivZMod (m₁ * m₂)).trans ((cyclotomicUnitCRTEquiv hcop).trans prodEquiv)

theorem cyclotomicGalCRTEquiv_compat {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : Nat.Coprime m₁ m₂) (σ : Gal(CyclotomicField (m₁ * m₂) ℚ / ℚ)) :
    (cyclotomicGalEquivZMod m₁ (cyclotomicGalCRTEquiv hcop σ).1,
      cyclotomicGalEquivZMod m₂ (cyclotomicGalCRTEquiv hcop σ).2) =
      cyclotomicUnitCRTEquiv hcop (cyclotomicGalEquivZMod (m₁ * m₂) σ) ∧
    (cyclotomicGalCRTEquiv hcop σ).1 = cyclotomicRestrict (dvd_mul_right m₁ m₂) σ ∧
    (cyclotomicGalCRTEquiv hcop σ).2 = cyclotomicRestrict (dvd_mul_left m₂ m₁) σ := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [cyclotomicGalCRTEquiv]
  · apply (cyclotomicGalEquivZMod m₁).injective
    simp [cyclotomicGalCRTEquiv, cyclotomicGal_restrict_compat]
  · apply (cyclotomicGalEquivZMod m₂).injective
    simp [cyclotomicGalCRTEquiv, cyclotomicGal_restrict_compat]

/-- Stage-`n` projection from `FilteredColimitProjectiveLimit.ZHatUnits` to `(ZMod n)ˣ`. -/
def zHatUnitsProj (n : ℕ+) : ZHatUnits →* (ZMod (n : ℕ))ˣ where
  toFun u := u.val n
  map_one' := rfl
  map_mul' _ _ := rfl

theorem zHatUnitsProj_compat {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) (u : ZHatUnits) :
    cyclotomicUnitProj h (zHatUnitsProj n u) = zHatUnitsProj m u := by
  rw [cyclotomicUnitProj_eq_unitsMap]
  exact u.compat h

theorem zHatUnits_comm (u v : ZHatUnits) : u * v = v * u := by
  ext N
  exact mul_comm _ _

/-- Group homomorphism packaging `FilteredColimitProjectiveLimit.zModUnitAddAut`. -/
def unitsActZMod (n : ℕ) : (ZMod n)ˣ →* Multiplicative (AddAut (ZMod n)) where
  toFun u := Multiplicative.ofAdd (zModUnitAddAut u)
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    change (1 : (ZMod n)ˣ).1 * x = x
    simp
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro x
    change ((u * v : (ZMod n)ˣ) : ZMod n) * x = (u : ZMod n) * ((v : ZMod n) * x)
    simp [mul_assoc]

/-- Inverse-limit profinite cyclotomic Galois group `varprojlim_N Gal(ℚ(ζ_N)/ℚ)`. -/
@[ext]
structure CyclotomicGalProjLimit where
  val : ∀ N : ℕ+, Gal(CyclotomicField (N : ℕ) ℚ / ℚ)
  compat : ∀ {M N : ℕ+} (h : (M : ℕ) ∣ (N : ℕ)), cyclotomicRestrict h (val N) = val M

instance : Group CyclotomicGalProjLimit where
  mul σ τ :=
    { val := fun N => σ.val N * τ.val N
      compat := fun h => by rw [map_mul, σ.compat h, τ.compat h] }
  one :=
    { val := fun _ => 1
      compat := fun _ => map_one _ }
  inv σ :=
    { val := fun N => (σ.val N)⁻¹
      compat := fun h => by rw [map_inv, σ.compat h] }
  mul_assoc a b c := CyclotomicGalProjLimit.ext (funext fun N => mul_assoc (a.val N) (b.val N) (c.val N))
  one_mul a := CyclotomicGalProjLimit.ext (funext fun N => one_mul (a.val N))
  mul_one a := CyclotomicGalProjLimit.ext (funext fun N => mul_one (a.val N))
  inv_mul_cancel a := CyclotomicGalProjLimit.ext (funext fun N => inv_mul_cancel (a.val N))

/-- Closed constructive inhabitant for `CyclotomicGalProjLimit` (Gate 2.5 / Trap T17). -/
instance : Inhabited CyclotomicGalProjLimit := ⟨1⟩

/-- Group isomorphism `varprojlim_N Gal(ℚ(ζ_N)/ℚ) ≃* ZHatUnits`. -/
def cyclotomicGalProjLimitEquivZHatUnits : CyclotomicGalProjLimit ≃* ZHatUnits where
  toFun σ :=
    { val := fun N => cyclotomicGalEquivZMod (N : ℕ) (σ.val N)
      compat := fun {M N} h => by
        rw [← cyclotomicUnitProj_eq_unitsMap h, ← cyclotomicGal_restrict_compat h, σ.compat h] }
  invFun u :=
    { val := fun N => (cyclotomicGalEquivZMod (N : ℕ)).symm (u.val N)
      compat := fun {M N} h => by
        apply (cyclotomicGalEquivZMod (M : ℕ)).injective
        rw [cyclotomicGal_restrict_compat h, cyclotomicUnitProj_eq_unitsMap h,
          MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, u.compat h] }
  left_inv σ := CyclotomicGalProjLimit.ext (funext fun N =>
    (cyclotomicGalEquivZMod (N : ℕ)).symm_apply_apply (σ.val N))
  right_inv u := ZHatUnits.ext (funext fun N =>
    (cyclotomicGalEquivZMod (N : ℕ)).apply_symm_apply (u.val N))
  map_mul' σ τ := ZHatUnits.ext (funext fun N =>
    map_mul (cyclotomicGalEquivZMod (N : ℕ)) (σ.val N) (τ.val N))

/-- Group isomorphism `varprojlim_N Gal(ℚ(ζ_N)/ℚ) ≃* ZHatˣ`. -/
def cyclotomicGalProjLimitEquivZHatUnitGroup : CyclotomicGalProjLimit ≃* ZHatˣ :=
  cyclotomicGalProjLimitEquivZHatUnits.trans zHatUnitsEquivZHatUnits

/-- Action of `u : ZHatUnits` on `DivModColimit` lifted via `RatModInt`. -/
private def zHatUnitsActionDivModToRatModInt (u : ZHatUnits) : DivModColimit →+ RatModInt :=
  AddCommGroup.DirectLimit.lift divModSys (fun _ _ h => divModTrans h) RatModInt
    (fun N => (divModStageToRatModInt N).comp (zModUnitAddAut (u.val N.val)).toAddMonoidHom)
    (fun N M h x => by
      dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [← zmod_unit_add_aut_compat h u x]
      exact div_mod_stage_to_rat_mod_int_compat N M h (zModUnitAddAut (u.val N.val) x))

/-- Action of `u : ZHatUnits` on the `DivIndex`-directed colimit `DivModColimit`. -/
def zHatUnitsActionOnDivMod (u : ZHatUnits) : DivModColimit →+ DivModColimit :=
  divModColimitEquivRatModInt.symm.toAddMonoidHom.comp (zHatUnitsActionDivModToRatModInt u)

@[simp]
theorem zHatUnitsActionOnDivMod_of (u : ZHatUnits) (N : DivIndex) (x : ZMod (N.val : ℕ)) :
    zHatUnitsActionOnDivMod u
      (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x) =
      AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N
        (zModUnitAddAut (u.val N.val) x) := by
  unfold zHatUnitsActionOnDivMod zHatUnitsActionDivModToRatModInt
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddCommGroup.DirectLimit.lift_of]
  rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  have hof : divModStageToRatModInt N (zModUnitAddAut (u.val N.val) x) =
      divModColimitEquivRatModInt
        (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N
          (zModUnitAddAut (u.val N.val) x)) :=
    (div_mod_colimit_to_rat_mod_int_of N (zModUnitAddAut (u.val N.val) x)).symm
  rw [hof, divModColimitEquivRatModInt.symm_apply_apply]

/-- `ZHatUnits` Galois action on `RatModInt = ℚ/ℤ` transported across `divModColimitEquivRatModInt`. -/
def zHatUnitsRatModIntGaloisAction : GaloisGroupAction ZHatUnits RatModInt where
  act u :=
    (divModColimitEquivRatModInt.toAddMonoidHom.comp (zHatUnitsActionOnDivMod u)).comp
      divModColimitEquivRatModInt.symm.toAddMonoidHom
  act_one γ := by
    obtain ⟨z, rfl⟩ := divModColimitEquivRatModInt.surjective γ
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    congr 1
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih N x =>
        rw [zHatUnitsActionOnDivMod_of]
        simp [zModUnitAddAut, show (1 : ZHatUnits).val N.val = 1 from rfl]
  act_mul u v γ := by
    obtain ⟨z, rfl⟩ := divModColimitEquivRatModInt.surjective γ
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    congr 1
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih N x =>
        rw [zHatUnitsActionOnDivMod_of, zHatUnitsActionOnDivMod_of, zHatUnitsActionOnDivMod_of]
        simp [zModUnitAddAut, show (u * v).val N.val = u.val N.val * v.val N.val from rfl,
          mul_assoc]
  act_smul_comm u n γ := by
    obtain ⟨z, rfl⟩ := divModColimitEquivRatModInt.surjective γ
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [map_nsmul divModColimitEquivRatModInt.symm,
      divModColimitEquivRatModInt.symm_apply_apply,
      map_nsmul (zHatUnitsActionOnDivMod u),
      ← map_nsmul divModColimitEquivRatModInt]

/-- Canonical projection from a `BostConnesStructure` over `ℚ/ℤ` to `BostConnesHeckeAlgebra`. -/
def toBostConnesHeckeAlgebra {A : Type*} [Ring A] [StarRing A]
    (B : BostConnesStructure A RatModInt) : BostConnesHeckeAlgebra A where
  e r := B.e (QuotientAddGroup.mk r)
  mu := B.μ
  e_zero := B.e_zero
  e_add r s := by
    change B.e (QuotientAddGroup.mk r + QuotientAddGroup.mk s) = _
    exact B.e_add _ _
  e_star r := by
    change star (B.e (QuotientAddGroup.mk r)) = B.e (-QuotientAddGroup.mk r)
    exact B.e_star _
  mu_isometry := B.μ_isometry
  mu_mul := B.μ_mul
  crossed_intertwining n r := by
    rw [B.covar_left]
    congr 2

theorem heckeRangeProj_toBostConnesHeckeAlgebra {A : Type*} [Ring A] [StarRing A]
    (B : BostConnesStructure A RatModInt) (n : ℕ+) :
    heckeRangeProj (toBostConnesHeckeAlgebra B) n = B.P n := rfl

private lemma diagCharOp_period_int (r : ℚ) (z : ℤ) :
    PNatShiftOp.diagCharOp (r + (z : ℚ)) = PNatShiftOp.diagCharOp r := by
  ext i j
  simp only [PNatShiftOp.diag_char_op_apply]
  split_ifs with h
  · have harg : 2 * ↑Real.pi * Complex.I * ((r + (z : ℚ) : ℚ) : ℂ) * (i : ℂ) =
        2 * ↑Real.pi * Complex.I * (r : ℂ) * (i : ℂ) + ((z * (i : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rfl

private lemma diagCharOp_ratModInt_well_defined (r₁ r₂ : ℚ)
    (h : (QuotientAddGroup.mk r₁ : RatModInt) = QuotientAddGroup.mk r₂) :
    PNatShiftOp.diagCharOp r₁ = PNatShiftOp.diagCharOp r₂ := by
  rw [QuotientAddGroup.eq] at h
  rcases h with ⟨z, hz⟩
  have hr2 : r₂ = r₁ + (z : ℚ) := by
    have hz' : (z : ℚ) = -r₁ + r₂ := hz
    linarith
  rw [hr2, diagCharOp_period_int]

private def diagCharOpModInt (γ : RatModInt) : PNatShiftOp :=
  Quotient.liftOn' γ PNatShiftOp.diagCharOp fun r₁ r₂ h =>
    diagCharOp_ratModInt_well_defined r₁ r₂ (Quotient.sound h)

@[simp]
private lemma diagCharOpModInt_mk (r : ℚ) :
    diagCharOpModInt (QuotientAddGroup.mk r) = PNatShiftOp.diagCharOp r := rfl

/-- Lift of `bostConnesHeckeWitness` (`PNatShiftOp`) to `BostConnesStructure PNatShiftOp RatModInt`. -/
def bostConnesStructureWitness : BostConnesStructure PNatShiftOp RatModInt where
  e := diagCharOpModInt
  e_zero := bostConnesHeckeWitness.e_zero
  e_add g₁ g₂ := by
    induction g₁ using QuotientAddGroup.induction_on with
    | H r₁ =>
      induction g₂ using QuotientAddGroup.induction_on with
      | H r₂ =>
        change diagCharOpModInt (QuotientAddGroup.mk (r₁ + r₂)) =
          diagCharOpModInt (QuotientAddGroup.mk r₁) * diagCharOpModInt (QuotientAddGroup.mk r₂)
        rw [diagCharOpModInt_mk, diagCharOpModInt_mk, diagCharOpModInt_mk]
        exact bostConnesHeckeWitness.e_add r₁ r₂
  e_star g := by
    induction g using QuotientAddGroup.induction_on with
    | H r =>
      change star (diagCharOpModInt (QuotientAddGroup.mk r)) =
        diagCharOpModInt (QuotientAddGroup.mk (-r))
      rw [diagCharOpModInt_mk, diagCharOpModInt_mk]
      exact bostConnesHeckeWitness.e_star r
  μ := PNatShiftOp.shiftIsomOp
  μ_one := by
    ext i j
    simp [PNatShiftOp.shift_isom_op_apply, PNatShiftOp.one_apply]
  μ_mul := bostConnesHeckeWitness.mu_mul
  μ_isometry := bostConnesHeckeWitness.mu_isometry
  covar_right n g := by
    induction g using QuotientAddGroup.induction_on with
    | H r =>
      have hleft := bostConnesHeckeWitness.crossed_intertwining n (-r)
      have hstar := congrArg star hleft
      simp only [star_mul] at hstar
      have hes1 : star (bostConnesHeckeWitness.e (-r)) = bostConnesHeckeWitness.e r := by
        rw [bostConnesHeckeWitness.e_star, neg_neg]
      have hes2 : star (bostConnesHeckeWitness.e ((n : ℚ) * (-r))) =
          bostConnesHeckeWitness.e ((n : ℚ) * r) := by
        rw [bostConnesHeckeWitness.e_star, mul_neg, neg_neg]
      rw [hes1, hes2] at hstar
      have hsmul : (n : ℕ) • (QuotientAddGroup.mk r : RatModInt) =
          QuotientAddGroup.mk ((n : ℚ) * r) := by
        change (n : ℕ) • QuotientAddGroup.mk' (Int.castAddHom ℚ).range r =
          QuotientAddGroup.mk' (Int.castAddHom ℚ).range ((n : ℚ) * r)
        rw [← map_nsmul (QuotientAddGroup.mk' (Int.castAddHom ℚ).range), nsmul_eq_mul]
      rw [hsmul]
      exact hstar
  hecke_coprime m n hcop := by
    ext i j
    simp only [PNatShiftOp.mul_apply, PNatShiftOp.star_apply, PNatShiftOp.shift_isom_op_apply,
      apply_ite star, star_one, star_zero]
    have hL : (∑' k : ℕ+, (if k = m * i then (1 : ℂ) else 0) * (if k = n * j then 1 else 0)) =
        if m * i = n * j then 1 else 0 := by
      rw [tsum_eq_single (m * i)]
      · simp
      · intro k hk
        have h0 : (if k = m * i then (1 : ℂ) else 0) = 0 := by simp [hk]
        rw [h0, zero_mul]
    rw [hL]
    by_cases h : m * i = n * j
    · simp only [h, ↓reduceIte]
      have hnat : (m : ℕ) * (i : ℕ) = (n : ℕ) * (j : ℕ) := congrArg PNat.val h
      have hmdvd : (m : ℕ) ∣ (j : ℕ) := by
        refine hcop.dvd_of_dvd_mul_left ?_
        exact ⟨(i : ℕ), hnat.symm⟩
      rcases hmdvd with ⟨k_nat, hk_nat⟩
      have hk_pos : 0 < k_nat := by
        by_contra hk0
        have hk_eq0 : k_nat = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hk_eq0, mul_zero] at hk_nat
        exact j.pos.ne' hk_nat
      let k : ℕ+ := ⟨k_nat, hk_pos⟩
      have hjk : j = m * k := PNat.eq hk_nat
      have hik : i = n * k := by
        apply PNat.eq
        have hmul : (m : ℕ) * (i : ℕ) = (m : ℕ) * ((n : ℕ) * k_nat) := by
          calc (m : ℕ) * (i : ℕ) = (n : ℕ) * (j : ℕ) := hnat
            _ = (n : ℕ) * ((m : ℕ) * k_nat) := by rw [hk_nat]
            _ = (m : ℕ) * ((n : ℕ) * k_nat) := by ring
        exact mul_left_cancel₀ m.pos.ne' hmul
      rw [tsum_eq_single k]
      · simp [hik, hjk]
      · intro k' hk'
        have h0 : (if j = m * k' then (1 : ℂ) else 0) = 0 := by
          have hne : j ≠ m * k' := by
            intro h'
            rw [hjk] at h'
            exact hk' (mul_left_cancel h').symm
          simp [hne]
        rw [h0, mul_zero]
    · simp only [h, ↓reduceIte]
      have hfun : (fun k : ℕ+ => (if i = n * k then (1 : ℂ) else 0) *
          (if j = m * k then 1 else 0)) = fun _ => 0 := by
        funext k
        by_cases hi : i = n * k
        · have hj : j ≠ m * k := by
            intro hj
            apply h
            rw [hi, hj]
            ring
          simp [hj]
        · simp [hi]
      rw [hfun, tsum_zero]

theorem toBostConnesHeckeAlgebra_bostConnesStructureWitness_mu (n : ℕ+) :
    (toBostConnesHeckeAlgebra bostConnesStructureWitness).mu n = bostConnesHeckeWitness.mu n := rfl

private lemma zhat_eq_nsmul_of_proj_eq_zero (N : ℕ+) (w : ZHat)
    (hw : ZHat.proj N w = 0) :
    ∃ w' : ZHat, w = (N : ℕ) • w' := by
  have hdvd : ∀ M : ℕ+, (N : ℕ) ∣ (ZHat.proj (N * M) w).val := by
    intro M
    have hNM_dvd : (N : ℕ) ∣ ((N * M : ℕ+) : ℕ) := by
      rw [PNat.mul_coe]
      exact dvd_mul_right (N : ℕ) (M : ℕ)
    have hc : ZMod.castHom hNM_dvd (ZMod (N : ℕ))
        (ZHat.proj (N * M) w) = ZHat.proj N w :=
      ZHat.proj_compat (M := N) (N := N * M) hNM_dvd w
    rw [hw] at hc
    have hval : ((ZHat.proj (N * M) w).val : ZMod ((N * M : ℕ+) : ℕ)) = ZHat.proj (N * M) w :=
      ZMod.natCast_zmod_val (ZHat.proj (N * M) w)
    have hcast : ((ZHat.proj (N * M) w).val : ZMod (N : ℕ)) = 0 := by
      rw [← map_natCast (ZMod.castHom hNM_dvd (ZMod (N : ℕ))), hval]
      exact hc
    exact (ZMod.natCast_eq_zero_iff _ (N : ℕ)).mp hcast
  let w' : ZHat :=
    ⟨fun M => (((ZHat.proj (N * M) w).val / (N : ℕ) : ℕ) : ZMod (M : ℕ)), by
      intro M₁ M₂ hM
      have hNM : ((N * M₁ : ℕ+) : ℕ) ∣ ((N * M₂ : ℕ+) : ℕ) := mul_dvd_mul_left (N : ℕ) hM
      have hc := ZHat.proj_compat (M := N * M₁) (N := N * M₂) hNM w
      have hval1 : ((ZHat.proj (N * M₁) w).val : ZMod ((N * M₁ : ℕ+) : ℕ)) =
          ZHat.proj (N * M₁) w :=
        ZMod.natCast_zmod_val (ZHat.proj (N * M₁) w)
      have hval2 : ((ZHat.proj (N * M₂) w).val : ZMod ((N * M₂ : ℕ+) : ℕ)) =
          ZHat.proj (N * M₂) w :=
        ZMod.natCast_zmod_val (ZHat.proj (N * M₂) w)
      have hc_int : ((ZHat.proj (N * M₂) w).val : ZMod ((N * M₁ : ℕ+) : ℕ)) =
          ((ZHat.proj (N * M₁) w).val : ZMod ((N * M₁ : ℕ+) : ℕ)) := by
        rw [← map_natCast (ZMod.castHom hNM (ZMod ((N * M₁ : ℕ+) : ℕ))), hval2, hval1]
        exact hc
      have hdvd_diff : (((N * M₁ : ℕ+) : ℕ) : ℤ) ∣
          ((ZHat.proj (N * M₂) w).val : ℤ) - ((ZHat.proj (N * M₁) w).val : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ ((N * M₁ : ℕ+) : ℕ)).mp (by
          rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hc_int, sub_self])
      rcases hdvd M₁ with ⟨q₁, hq₁⟩
      rcases hdvd M₂ with ⟨q₂, hq₂⟩
      have hq₁' : (ZHat.proj (N * M₁) w).val / (N : ℕ) = q₁ := by
        rw [hq₁, Nat.mul_div_right q₁ N.pos]
      have hq₂' : (ZHat.proj (N * M₂) w).val / (N : ℕ) = q₂ := by
        rw [hq₂, Nat.mul_div_right q₂ N.pos]
      have hdvd_q : (M₁ : ℤ) ∣ (q₂ : ℤ) - (q₁ : ℤ) := by
        rcases hdvd_diff with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hN_ne : ((N : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr N.pos.ne'
        have hmul : ((N : ℕ) : ℤ) * ((q₂ : ℤ) - (q₁ : ℤ)) = ((N : ℕ) : ℤ) * ((M₁ : ℤ) * k) := by
          have h1 : ((ZHat.proj (N * M₁) w).val : ℤ) = ((N : ℕ) : ℤ) * (q₁ : ℤ) := by
            exact_mod_cast hq₁
          have h2 : ((ZHat.proj (N * M₂) w).val : ℤ) = ((N : ℕ) : ℤ) * (q₂ : ℤ) := by
            exact_mod_cast hq₂
          have hNM_coe : (((N * M₁ : ℕ+) : ℕ) : ℤ) = ((N : ℕ) : ℤ) * (M₁ : ℤ) := by
            rw [PNat.mul_coe, Nat.cast_mul]
          rw [hNM_coe] at hk
          linarith
        exact mul_left_cancel₀ hN_ne hmul
      have hq_zmod : (q₂ : ZMod (M₁ : ℕ)) = (q₁ : ZMod (M₁ : ℕ)) := by
        rw [← sub_eq_zero]
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((q₂ : ℤ) - (q₁ : ℤ)) (M₁ : ℕ)).mpr hdvd_q
        simpa [Int.cast_sub, Int.cast_natCast] using h0
      dsimp only
      rw [hq₂', hq₁', map_natCast]
      exact hq_zmod⟩
  refine ⟨w', ZHat.ext fun M => ?_⟩
  change ZHat.proj M w = ((N : ℕ) • w'.1 M)
  rw [nsmul_eq_mul]
  rcases hdvd M with ⟨q, hq⟩
  have hq' : (ZHat.proj (N * M) w).val / (N : ℕ) = q := by
    rw [hq, Nat.mul_div_right q N.pos]
  change ZHat.proj M w =
    (N : ZMod (M : ℕ)) * (((ZHat.proj (N * M) w).val / (N : ℕ) : ℕ) : ZMod (M : ℕ))
  rw [hq', ← Nat.cast_mul, ← hq]
  have hMN_dvd : (M : ℕ) ∣ ((N * M : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]
    exact dvd_mul_left (M : ℕ) (N : ℕ)
  have hc := ZHat.proj_compat (M := M) (N := N * M) hMN_dvd w
  have hval : ((ZHat.proj (N * M) w).val : ZMod ((N * M : ℕ+) : ℕ)) = ZHat.proj (N * M) w :=
    ZMod.natCast_zmod_val (ZHat.proj (N * M) w)
  rw [← hc, ← map_natCast (ZMod.castHom hMN_dvd (ZMod (M : ℕ))), hval]

private lemma profiniteToRatModIntDual_nsmul_eval
    (m : ℕ) (w : ZHat) (g : RatModInt) :
    (profiniteToRatModIntDual (m • w)).toMul (Multiplicative.ofAdd g) =
      (profiniteToRatModIntDual w).toMul (Multiplicative.ofAdd (m • g)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [succ_nsmul, map_add, toMul_add, succ_nsmul, ofAdd_add, map_mul]
      change ((profiniteToRatModIntDual (m • w)).toMul (Multiplicative.ofAdd g)) *
          ((profiniteToRatModIntDual w).toMul (Multiplicative.ofAdd g)) = _
      rw [ih]

theorem zHatUnits_bostConnes_equivariance
    {A : Type*} [Ring A] [StarRing A]
    (B : BostConnesStructure A RatModInt) (MF : ModularPhaseFlow A)
    (u v : ZHatUnits) (t : ℝ) (n : ℕ+) (γ : RatModInt) (z : ProfiniteIntegers)
    (R : Type) [CommRing R] :
    ((zHatUnitsRatModIntGaloisAction.galois_structure B u).P n = B.P n ∧
      heckeRangeProj (toBostConnesHeckeAlgebra (zHatUnitsRatModIntGaloisAction.galois_structure B u)) n =
        heckeRangeProj (toBostConnesHeckeAlgebra B) n) ∧
    ((MF.sigma_structure (zHatUnitsRatModIntGaloisAction.galois_structure B u) t).e γ =
      (zHatUnitsRatModIntGaloisAction.galois_structure (MF.sigma_structure B t) u).e γ ∧
      (MF.sigma_structure (zHatUnitsRatModIntGaloisAction.galois_structure B u) t).P n =
        (zHatUnitsRatModIntGaloisAction.galois_structure (MF.sigma_structure B t) u).P n) ∧
    ((profiniteToRatModIntDual ((zHatUnitsEquivZHatUnits u : ZHat) * z)).toMul
        (Multiplicative.ofAdd γ) =
      (profiniteToRatModIntDual z).toMul
        (Multiplicative.ofAdd (zHatUnitsRatModIntGaloisAction.act u γ)) ∧
      ratModIntDualEquivProfinite (profiniteToRatModIntDual
        ((zHatUnitsEquivZHatUnits u : ZHat) * z)) =
        (zHatUnitsEquivZHatUnits u : ZHat) * z) ∧
    (zHatUnitsColimitAut R (u * v) =
      zHatUnitsColimitAut R u * zHatUnitsColimitAut R v) := by
  refine ⟨⟨zHatUnitsRatModIntGaloisAction.galois_P_invariance B u n, ?_⟩,
    ⟨zHatUnitsRatModIntGaloisAction.galois_modular_comm_e B MF u t γ,
     zHatUnitsRatModIntGaloisAction.galois_modular_comm_P B MF u t n⟩,
    ⟨?_, ?_⟩, map_mul (zHatUnitsColimitAut R) u v⟩
  · rw [heckeRangeProj_toBostConnesHeckeAlgebra, heckeRangeProj_toBostConnesHeckeAlgebra,
      zHatUnitsRatModIntGaloisAction.galois_P_invariance B u n]
  · obtain ⟨w₀, rfl⟩ := divModColimitEquivRatModInt.surjective γ
    induction w₀ using AddCommGroup.DirectLimit.induction_on with
    | ih N x =>
      let _ : NeZero (N.val : ℕ) := ⟨N.val.pos.ne'⟩
      let γ₀ : RatModInt := divModColimitEquivRatModInt
        (AddCommGroup.DirectLimit.of divModSys (fun _ _ h => divModTrans h) N x)
      let k : ℕ := (u.val N.val : ZMod (N.val : ℕ)).val
      let diff : ZHat := ((zHatUnitsEquivZHatUnits u : ZHat) - (k : ZHat)) * z
      have hdiff_proj : ZHat.proj N.val diff = 0 := by
        change ZHat.proj N.val (((zHatUnitsEquivZHatUnits u : ZHat) - (k : ZHat)) * z) = 0
        rw [map_mul, map_sub, map_natCast]
        have huN : ZHat.proj N.val (zHatUnitsEquivZHatUnits u : ZHat) =
            (u.val N.val : ZMod (N.val : ℕ)) := rfl
        have hkN : (k : ZMod (N.val : ℕ)) = (u.val N.val : ZMod (N.val : ℕ)) :=
          ZMod.natCast_zmod_val _
        rw [huN, hkN, sub_self, zero_mul]
      obtain ⟨w', hw'⟩ := zhat_eq_nsmul_of_proj_eq_zero N.val diff hdiff_proj
      have hNγ : (N.val : ℕ) • γ₀ = 0 := by
        dsimp [γ₀]
        rw [← map_nsmul divModColimitEquivRatModInt, ← map_nsmul]
        have hNx : (N.val : ℕ) • x = 0 := by
          rw [nsmul_eq_mul]
          have h0 : ((N.val : ℕ) : ZMod (N.val : ℕ)) = 0 := by simp
          rw [h0, zero_mul]
        rw [hNx, map_zero, map_zero]
      have hdiff_eval : (profiniteToRatModIntDual diff).toMul (Multiplicative.ofAdd γ₀) = 1 := by
        rw [hw', profiniteToRatModIntDual_nsmul_eval, hNγ]
        exact map_one _
      have hdecomp : (zHatUnitsEquivZHatUnits u : ZHat) * z = (k : ℕ) • z + diff := by
        dsimp [diff]
        rw [nsmul_eq_mul]
        ring
      have hact : zHatUnitsRatModIntGaloisAction.act u γ₀ = k • γ₀ := by
        dsimp [γ₀]
        simp only [zHatUnitsRatModIntGaloisAction, AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, zHatUnitsActionOnDivMod_of]
        rw [← map_nsmul divModColimitEquivRatModInt, ← map_nsmul]
        congr 2
        change (u.val N.val : ZMod (N.val : ℕ)) * x = k • x
        rw [nsmul_eq_mul]
        have hkN : (k : ZMod (N.val : ℕ)) = (u.val N.val : ZMod (N.val : ℕ)) :=
          ZMod.natCast_zmod_val _
        rw [hkN]
      rw [hdecomp, map_add]
      change ((profiniteToRatModIntDual ((k : ℕ) • z)).toMul (Multiplicative.ofAdd γ₀)) *
          ((profiniteToRatModIntDual diff).toMul (Multiplicative.ofAdd γ₀)) = _
      rw [hdiff_eval, mul_one, profiniteToRatModIntDual_nsmul_eval, hact]
  · rw [profinite_to_rat_mod_int_dual_eq_symm, AddEquiv.apply_symm_apply]

end

end Face1CyclotomicBostConnes

/-! ## Section 2: Drazin One-Parameter Dynamics -/

section DrazinOneParameterDynamics

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Nuclear.EmergentCollectiveMetricBridge
open InfoGeometry.Nuclear.ChiralDrazinBridge
open InfoGeometry.PureMath.OperatorMobiusLoxodromic
open InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock

/-- Labels for the four one-parameter mode models developed below.
This enumeration alone asserts no spectral classification or differential-Galois result. -/
inductive KreinLangerMode
  | parabolic
  | elliptic
  | hyperbolic
  | loxodromic
  deriving DecidableEq, Repr

instance : Inhabited KreinLangerMode := ⟨.parabolic⟩

section ParabolicMode

variable {R : Type*} [Field R] {V : Type*} [AddCommGroup V] [Module R V]

private theorem drazinData_P_core_idempotent (D : DrazinData R V) :
    D.P_core * D.P_core = D.P_core := by
  dsimp [DrazinData.P_core]
  calc
    D.M * D.M_D * (D.M * D.M_D) = D.M * (D.M_D * D.M * D.M_D) := by noncomm_ring
    _ = D.M * D.M_D := by rw [D.h_drazin.idempotent]

/-- The Drazin radical `N_rad = M * (1 - P_core)` of any index-2 `DrazinData` satisfies `N_rad² = 0`. -/
theorem drazinData_n_rad_sq_zero (D : DrazinData R V) :
    D.N_rad * D.N_rad = 0 := by
  have hQ_sq : D.Q_rad * D.Q_rad = D.Q_rad := by
    dsimp [DrazinData.Q_rad]
    rw [mul_sub, sub_mul, one_mul, mul_one, sub_mul, one_mul,
      drazinData_P_core_idempotent D, sub_self, sub_zero]
  have hM3 : D.M * D.M * D.M * D.M_D = D.M * D.M := by
    simpa [pow_two, pow_three, mul_assoc] using D.h_drazin.power
  calc
    D.N_rad * D.N_rad
        = (D.M * D.Q_rad) * (D.M * D.Q_rad) := rfl
    _ = D.M * (D.Q_rad * D.M) * D.Q_rad := by noncomm_ring
    _ = D.M * (D.M * D.Q_rad) * D.Q_rad := by rw [← D.N_rad_eq_Q_rad_mul_M]; rfl
    _ = (D.M * D.M) * (D.Q_rad * D.Q_rad) := by noncomm_ring
    _ = (D.M * D.M) * D.Q_rad := by rw [hQ_sq]
    _ = (D.M * D.M) * (1 - D.M * D.M_D) := rfl
    _ = D.M * D.M - (D.M * D.M * D.M * D.M_D) := by noncomm_ring
    _ = 0 := by rw [hM3, sub_self]

/-- Parabolic unipotent `G_a` flow `Φ(t) = 1 + t • N_rad` on `Module.End R V`. -/
def drazinParabolicFlow (D : DrazinData R V) : Multiplicative R →* (Module.End R V)ˣ :=
  unipotentGaHom D.N_rad (drazinData_n_rad_sq_zero D)

theorem drazinParabolicFlow_fixes_core (D : DrazinData R V) (t : R) :
    (drazinParabolicFlow D (Multiplicative.ofAdd t) : Module.End R V) * D.P_core = D.P_core := by
  have hQP : D.Q_rad * D.P_core = 0 := by
    dsimp [DrazinData.Q_rad]
    rw [sub_mul, one_mul, drazinData_P_core_idempotent D, sub_self]
  have hNP : D.N_rad * D.P_core = 0 := by
    dsimp [DrazinData.N_rad]
    rw [mul_assoc, hQP, mul_zero]
  change (1 + t • D.N_rad) * D.P_core = D.P_core
  rw [add_mul, one_mul, Algebra.smul_mul_assoc, hNP, smul_zero, add_zero]

theorem drazinParabolicFlow_goldstone_shear (D : DrazinData R V) (t : R) (q u : V)
    (hq : D.M q = 0) (hu : D.M u = q) :
    (drazinParabolicFlow D (Multiplicative.ofAdd t) : Module.End R V) u = u + t • q ∧
      (drazinParabolicFlow D (Multiplicative.ofAdd t) : Module.End R V) q = q := by
  change (1 + t • D.N_rad) u = u + t • q ∧ (1 + t • D.N_rad) q = q
  simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply]
  rw [D.N_rad_conjugate_eq_goldstone q u hq hu, D.N_rad_goldstone_zero q hq, smul_zero, add_zero]
  exact ⟨rfl, rfl⟩

end ParabolicMode

section EllipticMode

/-- 1-parameter elliptic `U(1)` character `t ↦ exp(i ω t) ∈ Circle`. -/
noncomputable def ellipticModeHom (ω : ℝ) : Multiplicative ℝ →* Circle where
  toFun t := Circle.exp (ω * Multiplicative.toAdd t)
  map_one' := by simp [Circle.exp_zero]
  map_mul' t₁ t₂ := by
    change Circle.exp (ω * (t₁.toAdd + t₂.toAdd)) =
      Circle.exp (ω * t₁.toAdd) * Circle.exp (ω * t₂.toAdd)
    rw [mul_add, Circle.exp_add]

/-- Standard 2D elliptic rotation `SO(2) ≃ U(1)` matrix. -/
noncomputable def ellipticRot2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem ellipticRot2D_zero : ellipticRot2D 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ellipticRot2D]

theorem ellipticRot2D_add (θ₁ θ₂ : ℝ) :
    ellipticRot2D (θ₁ + θ₂) = ellipticRot2D θ₁ * ellipticRot2D θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipticRot2D, Real.cos_add, Real.sin_add, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

theorem ellipticRot2D_orthog (θ : ℝ) :
    (ellipticRot2D θ)ᵀ * ellipticRot2D θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellipticRot2D, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq θ

theorem ellipticRot2D_det (θ : ℝ) :
    (ellipticRot2D θ).det = 1 := by
  simp [ellipticRot2D, Matrix.det_fin_two]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Elliptic `U(1)` one-parameter subgroup `Multiplicative ℝ →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ`. -/
noncomputable def ellipticU1Hom : Multiplicative ℝ →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  toFun θ :=
    { val := ellipticRot2D θ.toAdd
      inv := ellipticRot2D (-θ.toAdd)
      val_inv := by rw [← ellipticRot2D_add, add_neg_cancel, ellipticRot2D_zero]
      inv_val := by rw [← ellipticRot2D_add, neg_add_cancel, ellipticRot2D_zero] }
  map_one' := by
    apply Units.ext
    exact ellipticRot2D_zero
  map_mul' θ₁ θ₂ := by
    apply Units.ext
    exact ellipticRot2D_add θ₁.toAdd θ₂.toAdd

/-- Complex trace-squared witness placing nontrivial elliptic rotations in `MobiusClass.elliptic`. -/
noncomputable def ellipticRot2D_mobius_elliptic (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    MobiusClass ((((ellipticRot2D θ).map Complex.ofRealHom).trace) ^ 2) := by
  refine MobiusClass.elliptic ⟨?_, ?_, ?_⟩
  · have htr : ((ellipticRot2D θ).map Complex.ofRealHom).trace = ((2 * Real.cos θ : ℝ) : ℂ) := by
      simp [ellipticRot2D, Matrix.trace, Fin.sum_univ_two]
      ring
    rw [htr, ← Complex.ofReal_pow, Complex.ofReal_im]
  · have htr : ((ellipticRot2D θ).map Complex.ofRealHom).trace = ((2 * Real.cos θ : ℝ) : ℂ) := by
      simp [ellipticRot2D, Matrix.trace, Fin.sum_univ_two]
      ring
    rw [htr, ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  · have htr : ((ellipticRot2D θ).map Complex.ofRealHom).trace = ((2 * Real.cos θ : ℝ) : ℂ) := by
      simp [ellipticRot2D, Matrix.trace, Fin.sum_univ_two]
      ring
    rw [htr, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hcos_lt : (Real.cos θ) ^ 2 < 1 := by
      have hsq : 0 < (Real.sin θ) ^ 2 := sq_pos_of_ne_zero hsin
      linarith [Real.cos_sq_add_sin_sq θ]
    nlinarith

/-- Link between `ellipticRot2D` and `BicomplexLoxodromicKreinBlock.iOsc`:
`cos θ • I₄ + sin θ • iOsc` is the block-diagonal doubling of `ellipticRot2D θ`. -/
theorem ellipticRot2D_eq_iOsc_block (θ : ℝ) :
    Real.cos θ • (1 : M4) + Real.sin θ • iOsc =
      Matrix.reindex ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv)
        ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv)
        (Matrix.blockDiagonal (fun _ : Fin 2 => ellipticRot2D θ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [iOsc, ellipticRot2D, Matrix.blockDiagonal_apply, finProdFinEquiv,
      Fin.divNat, Fin.modNat]

end EllipticMode

section HyperbolicMode

/-- 1-parameter hyperbolic `G_m` character `t ↦ exp(γ t) ∈ ℝˣ`. -/
noncomputable def hyperbolicModeHom (γ : ℝ) : Multiplicative ℝ →* ℝˣ where
  toFun t := Units.mk0 (Real.exp (γ * Multiplicative.toAdd t)) (Real.exp_pos _).ne'
  map_one' := by
    apply Units.ext
    simp
  map_mul' t₁ t₂ := by
    apply Units.ext
    change Real.exp (γ * (t₁.toAdd + t₂.toAdd)) =
      Real.exp (γ * t₁.toAdd) * Real.exp (γ * t₂.toAdd)
    rw [mul_add, Real.exp_add]

/-- Split `(1, 1)` Witt Krein metric `η₂ = [[0, 1], [1, 0]]`. -/
def eta2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Hyperbolic `G_m` scaling matrix `diag(s, s⁻¹)`. -/
noncomputable def hyperbolicDiag2D (s : ℝˣ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(s : ℝ), 0; 0, ((s⁻¹ : ℝˣ) : ℝ)]

/-- Hyperbolic `G_m` group homomorphism `ℝˣ →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ`. -/
noncomputable def hyperbolicGmHom : ℝˣ →* (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  toFun s :=
    { val := hyperbolicDiag2D s
      inv := hyperbolicDiag2D s⁻¹
      val_inv := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hyperbolicDiag2D, Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [hyperbolicDiag2D, Matrix.mul_apply, Fin.sum_univ_two] }
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hyperbolicDiag2D]
  map_mul' s₁ s₂ := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hyperbolicDiag2D, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem hyperbolicDiag2D_preserves_eta2 (s : ℝˣ) :
    (hyperbolicDiag2D s)ᵀ * eta2 * hyperbolicDiag2D s = eta2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hyperbolicDiag2D, eta2, Matrix.mul_apply, Fin.sum_univ_two]

theorem hyperbolicDiag2D_det (s : ℝˣ) : (hyperbolicDiag2D s).det = 1 := by
  simp [hyperbolicDiag2D, Matrix.det_fin_two]

/-- Nontrivial hyperbolic scaling (`s ≠ ±1`) lies in `MobiusClass.hyperbolic`. -/
noncomputable def hyperbolicDiag2D_mobius_hyperbolic (s : ℝˣ) (h1 : (s : ℝ) ≠ 1)
    (hm1 : (s : ℝ) ≠ -1) :
    MobiusClass ((((hyperbolicDiag2D s).map Complex.ofRealHom).trace) ^ 2) := by
  have htr : ((hyperbolicDiag2D s).map Complex.ofRealHom).trace =
      (((s : ℝ) + ((s⁻¹ : ℝˣ) : ℝ) : ℝ) : ℂ) := by
    simp [hyperbolicDiag2D, Matrix.trace, Fin.sum_univ_two]
  refine MobiusClass.hyperbolic ⟨?_, ?_⟩
  · rw [htr, ← Complex.ofReal_pow, Complex.ofReal_im]
  · rw [htr, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hdiff : ((s : ℝ) - ((s⁻¹ : ℝˣ) : ℝ)) ≠ 0 := by
      intro hd
      have hsq : (s : ℝ) * (s : ℝ) = 1 := by
        have heq : (s : ℝ) = (s : ℝ)⁻¹ := by
          simpa [Units.val_inv_eq_inv_val] using sub_eq_zero.mp hd
        calc (s : ℝ) * (s : ℝ) = (s : ℝ) * (s : ℝ)⁻¹ := by nth_rw 2 [heq]
          _ = 1 := mul_inv_cancel₀ s.ne_zero
      have hfac : ((s : ℝ) - 1) * ((s : ℝ) + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hs1 | hsm1
      · exact h1 (sub_eq_zero.mp hs1)
      · exact hm1 (eq_neg_of_add_eq_zero_left hsm1)
    have hsq_pos : 0 < ((s : ℝ) - ((s⁻¹ : ℝˣ) : ℝ)) ^ 2 := sq_pos_of_ne_zero hdiff
    have hid : ((s : ℝ) + ((s⁻¹ : ℝˣ) : ℝ)) ^ 2 =
        ((s : ℝ) - ((s⁻¹ : ℝˣ) : ℝ)) ^ 2 + 4 := by
      calc ((s : ℝ) + ((s⁻¹ : ℝˣ) : ℝ)) ^ 2
          = ((s : ℝ) - ((s⁻¹ : ℝˣ) : ℝ)) ^ 2 + 4 * ((s : ℝ) * ((s⁻¹ : ℝˣ) : ℝ)) := by ring
        _ = ((s : ℝ) - ((s⁻¹ : ℝˣ) : ℝ)) ^ 2 + 4 := by rw [Units.mul_inv s, mul_one]
    linarith [hsq_pos, hid]

end HyperbolicMode

section LoxodromicMode

/-- 1-parameter loxodromic `G_m × U(1)` character `t ↦ exp((γ + iω) t) ∈ ℂˣ`. -/
noncomputable def loxodromicModeHom (γ ω : ℝ) : Multiplicative ℝ →* ℂˣ where
  toFun t := Units.mk0 (Complex.exp ((γ + ω * Complex.I) * Multiplicative.toAdd t))
    (Complex.exp_ne_zero _)
  map_one' := by
    apply Units.ext
    simp
  map_mul' t₁ t₂ := by
    apply Units.ext
    change Complex.exp ((γ + ω * Complex.I) * (t₁.toAdd + t₂.toAdd : ℝ)) =
      Complex.exp ((γ + ω * Complex.I) * t₁.toAdd) *
        Complex.exp ((γ + ω * Complex.I) * t₂.toAdd)
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Factorization of the loxodromic flow into hyperbolic scaling times elliptic phase. -/
theorem loxodromic_eq_hyperbolic_mul_elliptic (γ ω : ℝ) (t : Multiplicative ℝ) :
    ((loxodromicModeHom γ ω t : ℂˣ) : ℂ) =
      ((hyperbolicModeHom γ t : ℝˣ) : ℝ) * ((ellipticModeHom ω t : Circle) : ℂ) := by
  change Complex.exp ((γ + ω * Complex.I) * t.toAdd) =
    (Real.exp (γ * t.toAdd) : ℂ) * Complex.exp ((ω * t.toAdd : ℝ) * Complex.I)
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Hyperbolic dilation on `M4` in the `(pPlus, pMinus)` split sheets of `jPara`. -/
noncomputable def loxodromicHyperbolicM4 (s : ℝˣ) : M4 :=
  (s : ℝ) • pPlus + ((s⁻¹ : ℝˣ) : ℝ) • pMinus

/-- Elliptic rotation on `M4` generated by `iOsc`. -/
noncomputable def loxodromicEllipticM4 (θ : ℝ) : M4 :=
  Real.cos θ • (1 : M4) + Real.sin θ • iOsc

/-- Combined loxodromic operator `G_m × U(1) → M4`. -/
noncomputable def loxodromicM4 (s : ℝˣ) (θ : ℝ) : M4 :=
  loxodromicHyperbolicM4 s * loxodromicEllipticM4 θ

private lemma loxodromicHyperbolicM4_mul (s₁ s₂ : ℝˣ) :
    loxodromicHyperbolicM4 (s₁ * s₂) =
      loxodromicHyperbolicM4 s₁ * loxodromicHyperbolicM4 s₂ := by
  have hp := p_idempotents
  have hmp : pMinus * pPlus = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pPlus, pMinus, jPara, Matrix.mul_apply, Fin.sum_univ_four]
  dsimp [loxodromicHyperbolicM4]
  rw [mul_add, add_mul, add_mul]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    hp.1, hp.2.1, hp.2.2.1, hmp, smul_zero, add_zero, zero_add]
  simp [mul_comm]

private lemma loxodromicHyperbolicM4_one : loxodromicHyperbolicM4 1 = 1 := by
  dsimp [loxodromicHyperbolicM4]
  simp [p_idempotents.2.2.2]

private lemma loxodromicEllipticM4_add (θ₁ θ₂ : ℝ) :
    loxodromicEllipticM4 (θ₁ + θ₂) =
      loxodromicEllipticM4 θ₁ * loxodromicEllipticM4 θ₂ := by
  dsimp [loxodromicEllipticM4]
  rw [Real.cos_add, Real.sin_add, mul_add, add_mul, add_mul]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    mul_one, one_mul, i_osc_sq, smul_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma loxodromicEllipticM4_zero : loxodromicEllipticM4 0 = 1 := by
  simp [loxodromicEllipticM4]

private lemma loxodromicHyperbolic_comm_elliptic (s : ℝˣ) (θ : ℝ) :
    loxodromicHyperbolicM4 s * loxodromicEllipticM4 θ =
      loxodromicEllipticM4 θ * loxodromicHyperbolicM4 s := by
  have hc := p_comm_i_osc
  dsimp [loxodromicHyperbolicM4, loxodromicEllipticM4]
  rw [mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul,
    hc.1, hc.2, smul_smul, mul_comm]
  abel

/-- Loxodromic group homomorphism `(ℝˣ × Multiplicative ℝ) →* (Matrix (Fin 4) (Fin 4) ℝ)ˣ`. -/
noncomputable def loxodromicGroupHom : (ℝˣ × Multiplicative ℝ) →* (Matrix (Fin 4) (Fin 4) ℝ)ˣ where
  toFun p :=
    { val := loxodromicM4 p.1 p.2.toAdd
      inv := loxodromicM4 p.1⁻¹ (-p.2.toAdd)
      val_inv := by
        dsimp [loxodromicM4]
        calc loxodromicHyperbolicM4 p.1 * loxodromicEllipticM4 p.2.toAdd *
              (loxodromicHyperbolicM4 p.1⁻¹ * loxodromicEllipticM4 (-p.2.toAdd))
            = loxodromicHyperbolicM4 p.1 *
                (loxodromicEllipticM4 p.2.toAdd * loxodromicHyperbolicM4 p.1⁻¹) *
                loxodromicEllipticM4 (-p.2.toAdd) := by simp only [Matrix.mul_assoc]
          _ = loxodromicHyperbolicM4 p.1 *
                (loxodromicHyperbolicM4 p.1⁻¹ * loxodromicEllipticM4 p.2.toAdd) *
                loxodromicEllipticM4 (-p.2.toAdd) := by rw [loxodromicHyperbolic_comm_elliptic]
          _ = (loxodromicHyperbolicM4 p.1 * loxodromicHyperbolicM4 p.1⁻¹) *
                (loxodromicEllipticM4 p.2.toAdd * loxodromicEllipticM4 (-p.2.toAdd)) := by
              simp only [Matrix.mul_assoc]
          _ = loxodromicHyperbolicM4 (p.1 * p.1⁻¹) *
                loxodromicEllipticM4 (p.2.toAdd + -p.2.toAdd) := by
              rw [← loxodromicHyperbolicM4_mul, ← loxodromicEllipticM4_add]
          _ = 1 := by
              rw [mul_inv_cancel, add_neg_cancel, loxodromicHyperbolicM4_one,
                loxodromicEllipticM4_zero, mul_one]
      inv_val := by
        dsimp [loxodromicM4]
        calc loxodromicHyperbolicM4 p.1⁻¹ * loxodromicEllipticM4 (-p.2.toAdd) *
              (loxodromicHyperbolicM4 p.1 * loxodromicEllipticM4 p.2.toAdd)
            = loxodromicHyperbolicM4 p.1⁻¹ *
                (loxodromicEllipticM4 (-p.2.toAdd) * loxodromicHyperbolicM4 p.1) *
                loxodromicEllipticM4 p.2.toAdd := by simp only [Matrix.mul_assoc]
          _ = loxodromicHyperbolicM4 p.1⁻¹ *
                (loxodromicHyperbolicM4 p.1 * loxodromicEllipticM4 (-p.2.toAdd)) *
                loxodromicEllipticM4 p.2.toAdd := by rw [loxodromicHyperbolic_comm_elliptic]
          _ = (loxodromicHyperbolicM4 p.1⁻¹ * loxodromicHyperbolicM4 p.1) *
                (loxodromicEllipticM4 (-p.2.toAdd) * loxodromicEllipticM4 p.2.toAdd) := by
              simp only [Matrix.mul_assoc]
          _ = loxodromicHyperbolicM4 (p.1⁻¹ * p.1) *
                loxodromicEllipticM4 (-p.2.toAdd + p.2.toAdd) := by
              rw [← loxodromicHyperbolicM4_mul, ← loxodromicEllipticM4_add]
          _ = 1 := by
              rw [inv_mul_cancel, neg_add_cancel, loxodromicHyperbolicM4_one,
                loxodromicEllipticM4_zero, mul_one] }
  map_one' := by
    apply Units.ext
    change loxodromicM4 1 0 = 1
    rw [loxodromicM4, loxodromicHyperbolicM4_one, loxodromicEllipticM4_zero, mul_one]
  map_mul' p q := by
    apply Units.ext
    change loxodromicM4 (p.1 * q.1) (p.2.toAdd + q.2.toAdd) =
      loxodromicM4 p.1 p.2.toAdd * loxodromicM4 q.1 q.2.toAdd
    dsimp [loxodromicM4]
    rw [loxodromicHyperbolicM4_mul, loxodromicEllipticM4_add]
    calc loxodromicHyperbolicM4 p.1 * loxodromicHyperbolicM4 q.1 *
          (loxodromicEllipticM4 p.2.toAdd * loxodromicEllipticM4 q.2.toAdd)
        = loxodromicHyperbolicM4 p.1 *
            (loxodromicHyperbolicM4 q.1 * loxodromicEllipticM4 p.2.toAdd) *
            loxodromicEllipticM4 q.2.toAdd := by simp only [Matrix.mul_assoc]
      _ = loxodromicHyperbolicM4 p.1 *
            (loxodromicEllipticM4 p.2.toAdd * loxodromicHyperbolicM4 q.1) *
            loxodromicEllipticM4 q.2.toAdd := by rw [loxodromicHyperbolic_comm_elliptic]
      _ = loxodromicHyperbolicM4 p.1 * loxodromicEllipticM4 p.2.toAdd *
            (loxodromicHyperbolicM4 q.1 * loxodromicEllipticM4 q.2.toAdd) := by
          simp only [Matrix.mul_assoc]

theorem loxodromicM4_preserves_eta4 (s : ℝˣ) (θ : ℝ) :
    (loxodromicM4 s θ)ᵀ * eta4 * loxodromicM4 s θ = eta4 := by
  have hH : (loxodromicHyperbolicM4 s)ᵀ * eta4 * loxodromicHyperbolicM4 s = eta4 := by
    have hs2 : (s : ℝ) * (s : ℝ)⁻¹ = 1 := mul_inv_cancel₀ s.ne_zero
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [loxodromicHyperbolicM4, pPlus, pMinus, jPara, eta4, Matrix.mul_apply,
        Fin.sum_univ_four]
    all_goals linear_combination hs2
  have hE : (loxodromicEllipticM4 θ)ᵀ * eta4 * loxodromicEllipticM4 θ = eta4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [loxodromicEllipticM4, iOsc, eta4, Matrix.mul_apply, Fin.sum_univ_four]
    all_goals nlinarith [Real.cos_sq_add_sin_sq θ]
  dsimp [loxodromicM4]
  rw [Matrix.transpose_mul]
  calc (loxodromicEllipticM4 θ)ᵀ * (loxodromicHyperbolicM4 s)ᵀ * eta4 *
        (loxodromicHyperbolicM4 s * loxodromicEllipticM4 θ)
      = (loxodromicEllipticM4 θ)ᵀ * ((loxodromicHyperbolicM4 s)ᵀ * eta4 *
          loxodromicHyperbolicM4 s) * loxodromicEllipticM4 θ := by
        simp only [Matrix.mul_assoc]
    _ = (loxodromicEllipticM4 θ)ᵀ * eta4 * loxodromicEllipticM4 θ := by rw [hH]
    _ = eta4 := hE

/-- Re-export of Krein–Langer loxodromic generator laws from `BicomplexLoxodromicKreinBlock`. -/
theorem loxodromic_generator_krein_laws (γ ω : ℝ) :
    eta4 * (aLox γ ω)ᵀ * eta4 = -(aLox γ ω) ∧
      aLox γ ω * aLox γ ω = (γ ^ 2 - ω ^ 2) • (1 : M4) + (2 * γ * ω) • kMix ∧
      -(aLox γ ω * aLox γ ω) = (ω ^ 2 - γ ^ 2) • (1 : M4) + (-2 * γ * ω) • kMix :=
  ⟨a_lox_krein_skew γ ω, a_lox_sq γ ω, neg_a_lox_sq γ ω⟩

/-- Concrete `SL(2, ℂ)` matrix with trace `i` (`tr² = -1`), instantiating `MobiusClass.loxodromic`. -/
def loxodromicTraceIC2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 1; -1, 0]

theorem loxodromicTraceIC2_det : loxodromicTraceIC2.det = 1 := by
  simp [loxodromicTraceIC2, Matrix.det_fin_two]

theorem loxodromicTraceIC2_trace : loxodromicTraceIC2.trace = Complex.I := by
  simp [loxodromicTraceIC2, Matrix.trace, Fin.sum_univ_two]

noncomputable def loxodromicTraceIC2_mobius_loxodromic :
    MobiusClass (loxodromicTraceIC2.trace ^ 2) := by
  rw [loxodromicTraceIC2_trace]
  exact tr_i_mobius_class

end LoxodromicMode

section CoreRadicalSplit

variable {R : Type*} [Field R] {V : Type*} [AddCommGroup V] [Module R V]

/-- Core part `M_core = M * P_core` of an index-2 `DrazinData`. -/
def drazinCorePart (D : DrazinData R V) : Module.End R V := D.M * D.P_core

/-- Fitting core–radical split for index-2 `DrazinData`. -/
theorem drazin_core_radical_split (D : DrazinData R V) :
    D.M = drazinCorePart D + D.N_rad ∧
      drazinCorePart D * D.N_rad = 0 ∧
      D.N_rad * drazinCorePart D = 0 ∧
      D.N_rad * D.N_rad = 0 := by
  have hQP : D.Q_rad * D.P_core = 0 := by
    dsimp [DrazinData.Q_rad]
    rw [sub_mul, one_mul, drazinData_P_core_idempotent D, sub_self]
  have hPQ : D.P_core * D.Q_rad = 0 := by
    dsimp [DrazinData.Q_rad]
    rw [mul_sub, mul_one, drazinData_P_core_idempotent D, sub_self]
  have hPM : D.P_core * D.M = D.M * D.P_core := by
    dsimp [DrazinData.P_core]
    calc (D.M * D.M_D) * D.M = D.M * (D.M_D * D.M) := by noncomm_ring
      _ = D.M * (D.M * D.M_D) := by rw [D.h_drazin.comm]
  refine ⟨?_, ?_, ?_, drazinData_n_rad_sq_zero D⟩
  · dsimp [drazinCorePart, DrazinData.N_rad, DrazinData.Q_rad]
    noncomm_ring
  · dsimp [drazinCorePart]
    rw [D.N_rad_eq_Q_rad_mul_M]
    calc (D.M * D.P_core) * (D.Q_rad * D.M)
        = D.M * (D.P_core * D.Q_rad) * D.M := by noncomm_ring
      _ = 0 := by rw [hPQ, mul_zero, zero_mul]
  · dsimp [drazinCorePart]
    calc (D.M * D.Q_rad) * (D.M * D.P_core)
        = D.M * D.Q_rad * (D.P_core * D.M) := by rw [hPM]
      _ = D.M * (D.Q_rad * D.P_core) * D.M := by noncomm_ring
      _ = 0 := by rw [hQP, mul_zero, zero_mul]

/-- A core-preserving conjugation transports the square-zero radical generator,
its unipotent one-parameter flow, and the core-annihilation relations. -/
theorem drazinRadical_conjugationCompatibility (D : DrazinData R V) (L : (Module.End R V)ˣ)
    (hL : (L : Module.End R V) * D.P_core = D.P_core * (L : Module.End R V)) (t : R) :
    ((L : Module.End R V) * unipotentGa D.N_rad t * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) =
        unipotentGa ((L : Module.End R V) * D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) t) ∧
      (((L : Module.End R V) * D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) ^ 2 = 0) ∧
      (((L : Module.End R V) * D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) * D.P_core = 0 ∧
        D.P_core * ((L : Module.End R V) * D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) = 0) ∧
      (((L : Module.End R V) * unipotentGa D.N_rad t * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) * D.P_core =
        D.P_core) := by
  have hQP : D.Q_rad * D.P_core = 0 := by
    dsimp [DrazinData.Q_rad]
    rw [sub_mul, one_mul, drazinData_P_core_idempotent D, sub_self]
  have hNP : D.N_rad * D.P_core = 0 := by
    dsimp [DrazinData.N_rad]
    rw [mul_assoc, hQP, mul_zero]
  have hPN : D.P_core * D.N_rad = 0 := by
    rw [D.N_rad_eq_Q_rad_mul_M]
    dsimp [DrazinData.Q_rad]
    have hPQ : D.P_core * (1 - D.P_core) = 0 := by
      rw [mul_sub, mul_one, drazinData_P_core_idempotent D, sub_self]
    rw [← mul_assoc, hPQ, zero_mul]
  have hLinvP : ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) * D.P_core =
      D.P_core * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) := by
    calc ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) * D.P_core
        = ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) *
            (D.P_core * ((L : Module.End R V) * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V))) := by
          rw [Units.mul_inv, mul_one]
      _ = ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) *
            ((D.P_core * (L : Module.End R V)) * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) := by
          rw [mul_assoc]
      _ = ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) *
            (((L : Module.End R V) * D.P_core) * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) := by
          rw [← hL]
      _ = (((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) * (L : Module.End R V)) *
            D.P_core * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) := by
          noncomm_ring
      _ = D.P_core * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) := by
          rw [Units.inv_mul, one_mul]
  have hconj := unipotentGa_conj L D.N_rad t
  have hnil : ((L : Module.End R V) * D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) ^ 2 = 0 := by
    rw [pow_two]
    calc ((L : Module.End R V) * D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) *
          ((L : Module.End R V) * D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V))
        = (L : Module.End R V) * D.N_rad *
            (((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) * (L : Module.End R V)) *
            D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) := by noncomm_ring
      _ = (L : Module.End R V) * (D.N_rad * D.N_rad) *
            ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) := by
            rw [Units.inv_mul, mul_one]
            noncomm_ring
      _ = 0 := by rw [drazinData_n_rad_sq_zero D, mul_zero, zero_mul]
  have hconj_NP : ((L : Module.End R V) * D.N_rad *
      ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) * D.P_core = 0 := by
    calc (L : Module.End R V) * D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) * D.P_core
        = (L : Module.End R V) * D.N_rad *
            (((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) * D.P_core) := by noncomm_ring
      _ = (L : Module.End R V) * D.N_rad *
            (D.P_core * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) := by rw [hLinvP]
      _ = (L : Module.End R V) * (D.N_rad * D.P_core) *
            ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) := by noncomm_ring
      _ = 0 := by rw [hNP, mul_zero, zero_mul]
  have hconj_PN : D.P_core * ((L : Module.End R V) * D.N_rad *
      ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V)) = 0 := by
    calc D.P_core * ((L : Module.End R V) * D.N_rad * ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V))
        = (D.P_core * (L : Module.End R V)) * D.N_rad *
            ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) := by noncomm_ring
      _ = ((L : Module.End R V) * D.P_core) * D.N_rad *
            ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) := by rw [← hL]
      _ = (L : Module.End R V) * (D.P_core * D.N_rad) *
            ((L⁻¹ : (Module.End R V)ˣ) : Module.End R V) := by noncomm_ring
      _ = 0 := by rw [hPN, mul_zero, zero_mul]
  refine ⟨hconj, hnil, ⟨hconj_NP, hconj_PN⟩, ?_⟩
  rw [hconj]
  dsimp [unipotentGa]
  rw [add_mul, one_mul, Algebra.smul_mul_assoc, hconj_NP, smul_zero, add_zero]

/-- Exponential core–radical splitting `exp(C + N) = exp(C) * exp(N)` for commuting operators. -/
theorem core_radical_exp_split {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]
    {C N : 𝔸} (hCN : Commute C N) :
    NormedSpace.exp (C + N) = NormedSpace.exp C * NormedSpace.exp N :=
  NormedSpace.exp_add_of_commute hCN

/-- 1-parameter exponential core–radical splitting `exp(t • (C + N)) = exp(t • C) * exp(t • N)`. -/
theorem core_radical_exp_smul_split {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {C N : 𝔸} (hCN : Commute C N) (t : ℝ) :
    NormedSpace.exp (t • (C + N)) = NormedSpace.exp (t • C) * NormedSpace.exp (t • N) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [smul_add]
  exact NormedSpace.exp_add_of_commute ((hCN.smul_left t).smul_right t)

/-- Instantiation of `core_radical_exp_smul_split` on any finite-dimensional real `DrazinData`. -/
theorem drazinData_core_radical_exp_smul_split {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (D : DrazinData ℝ W) (t : ℝ) :
    let toCLM := (LinearMap.toContinuousLinearMap : Module.End ℝ W ≃ₗ[ℝ] (W →L[ℝ] W))
    NormedSpace.exp (t • toCLM D.M) =
      NormedSpace.exp (t • toCLM (drazinCorePart D)) *
        NormedSpace.exp (t • toCLM D.N_rad) := by
  intro toCLM
  have hsplit := drazin_core_radical_split D
  have hcomm : Commute (toCLM (drazinCorePart D)) (toCLM D.N_rad) := by
    change toCLM (drazinCorePart D) * toCLM D.N_rad = toCLM D.N_rad * toCLM (drazinCorePart D)
    have hmul : ∀ A B : Module.End ℝ W, toCLM A * toCLM B = toCLM (A * B) := fun _ _ => rfl
    rw [hmul, hmul, hsplit.2.1, hsplit.2.2.1]
  have hM : toCLM D.M = toCLM (drazinCorePart D) + toCLM D.N_rad := by
    rw [← map_add, hsplit.1]
  rw [hM]
  exact core_radical_exp_smul_split hcomm t

end CoreRadicalSplit

section DifferentialConstantRatio

variable {𝕜 : Type*} [CommRing 𝕜] {A : Type*} [CommRing A] [Algebra 𝕜 A]

/-- Subring of differential constants `ker δ = {c ∈ A | δ c = 0}`. -/
def diffConstSubring (δ : Derivation 𝕜 A A) : Subring A where
  carrier := {c : A | δ c = 0}
  zero_mem' := map_zero δ
  one_mem' := δ.map_one_eq_zero
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb, add_zero]
  neg_mem' ha := by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [map_neg, ha, neg_zero]
  mul_mem' ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [δ.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

@[simp]
theorem mem_diffConstSubring_iff (δ : Derivation 𝕜 A A) (c : A) :
    c ∈ diffConstSubring δ ↔ δ c = 0 := Iff.rfl

/-- Logarithmic derivative `δ(Φ) * Φ⁻¹` of a unit `Φ : Aˣ`. -/
def logDeriv (δ : Derivation 𝕜 A A) (Φ : Aˣ) : A :=
  δ (Φ : A) * ((Φ⁻¹ : Aˣ) : A)

theorem logDeriv_mul_const (δ : Derivation 𝕜 A A) (Φ C : Aˣ)
    (hC : δ (C : A) = 0) :
    logDeriv δ (Φ * C) = logDeriv δ Φ := by
  dsimp [logDeriv]
  rw [δ.leibniz, hC, smul_zero, zero_add, smul_eq_mul, mul_inv, Units.val_mul]
  calc ((C : A) * δ (Φ : A)) * (((Φ⁻¹ : Aˣ) : A) * ((C⁻¹ : Aˣ) : A))
      = ((C : A) * ((C⁻¹ : Aˣ) : A)) * (δ (Φ : A) * ((Φ⁻¹ : Aˣ) : A)) := by ring
    _ = 1 * (δ (Φ : A) * ((Φ⁻¹ : Aˣ) : A)) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    _ = δ (Φ : A) * ((Φ⁻¹ : Aˣ) : A) := one_mul _

/-- If a differential-algebra automorphism fixes the logarithmic derivative of a
unit `Φ`, the ratio `Φ⁻¹ * σ(Φ)` is a differential constant. This algebraic
identity alone does not construct or classify a Picard–Vessiot extension. -/
theorem differential_constant_ratio (δ : Derivation 𝕜 A A) (σ : A ≃ₐ[𝕜] A)
    (hσδ : ∀ a : A, δ (σ a) = σ (δ a)) (Φ : Aˣ)
    (hconn : σ (logDeriv δ Φ) = logDeriv δ Φ) :
    δ (((Φ⁻¹ : Aˣ) : A) * σ (Φ : A)) = 0 := by
  have hΦinv : δ ((Φ⁻¹ : Aˣ) : A) = -logDeriv δ Φ * ((Φ⁻¹ : Aˣ) : A) := by
    have h1 : δ ((Φ : A) * ((Φ⁻¹ : Aˣ) : A)) = 0 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, δ.map_one_eq_zero]
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have hmul := congrArg (fun x => ((Φ⁻¹ : Aˣ) : A) * x) h1
    rw [mul_zero, mul_add] at hmul
    have hcancel : ((Φ⁻¹ : Aˣ) : A) * ((Φ : A) * δ ((Φ⁻¹ : Aˣ) : A)) = δ ((Φ⁻¹ : Aˣ) : A) := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [hcancel] at hmul
    have heq := eq_neg_of_add_eq_zero_left hmul
    unfold logDeriv
    linear_combination heq
  have hσΦ : δ (σ (Φ : A)) = logDeriv δ Φ * σ (Φ : A) := by
    rw [hσδ]
    have hΦ : δ (Φ : A) = logDeriv δ Φ * (Φ : A) := by
      unfold logDeriv
      calc δ (Φ : A) = δ (Φ : A) * (((Φ⁻¹ : Aˣ) : A) * (Φ : A)) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = (δ (Φ : A) * ((Φ⁻¹ : Aˣ) : A)) * (Φ : A) := by ring
    conv_lhs => rw [hΦ]
    rw [map_mul, hconn]
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, hσΦ, hΦinv]
  ring

end DifferentialConstantRatio

section ConcreteDrazinBridges

local instance : LieRing (Matrix (Fin 2) (Fin 2) ℂ) := LieRing.ofAssociativeRing
local instance : LieAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := LieAlgebra.ofAssociativeAlgebra

/-- Concrete `ChiralCrankedSystem` core–radical split and unipotent `G_a` flow on `tacWitnessSystem`. -/
theorem tacWitness_core_radical_bridge (t : ℝ) (ω : LinearMap.BilinForm ℝ (Fin 8 → ℝ)) :
    (∀ v ∈ LinearMap.range tacWitnessSystem.drazin.P_core, v ≠ 0 → tacWitnessSystem.M_tac v ≠ 0) ∧
      (tacWitnessSystem.drazin.M =
        drazinCorePart tacWitnessSystem.drazin + tacWitnessSystem.drazin.N_rad) ∧
      ((drazinParabolicFlow tacWitnessSystem.drazin (Multiplicative.ofAdd t) :
          Module.End ℝ (Fin 8 → ℝ)) * tacWitnessSystem.drazin.P_core =
        tacWitnessSystem.drazin.P_core) ∧
      (InertiaTensor tacWitnessSystem.drazin ω tacWitnessSystem.u_x tacWitnessSystem.u_x =
        ω tacWitnessSystem.q_x tacWitnessSystem.u_x) :=
  ⟨(chiral_inertia_resolution tacWitnessSystem ω).1,
   (drazin_core_radical_split tacWitnessSystem.drazin).1,
   drazinParabolicFlow_fixes_core tacWitnessSystem.drazin t,
   (chiral_inertia_resolution tacWitnessSystem ω).2.2.1⟩

/-- Concrete `EmergentCollectiveMetric` core–radical split and Goldstone parabolic shear on `witnessECM`. -/
theorem witnessECM_core_radical_bridge (t : ℂ) :
    (witnessECM.drazin.M =
        drazinCorePart witnessECM.drazin + witnessECM.drazin.N_rad) ∧
      ((drazinParabolicFlow witnessECM.drazin (Multiplicative.ofAdd t) :
          Module.End ℂ (Fin 2 → ℂ)) witnessU = witnessU + t • witnessQ) ∧
      (witnessECM.totalMetric 0 witnessU witnessU = 1) := by
  have hq : witnessECM.drazin.M witnessQ = 0 := by
    simpa [witnessECM, witnessDrazinData] using witness_conjugate_inertia_nonzero.1
  have hu : witnessECM.drazin.M witnessU = witnessQ := by
    simpa [witnessECM, witnessDrazinData] using witness_conjugate_inertia_nonzero.2.1
  exact ⟨(drazin_core_radical_split witnessECM.drazin).1,
    (drazinParabolicFlow_goldstone_shear witnessECM.drazin t witnessQ witnessU hq hu).1,
    witnessECM_inertia_isolated⟩

end ConcreteDrazinBridges

end DrazinOneParameterDynamics

/-! ## Section 3: Face 3 — Classical Galois Theory of the Majorana Polynomial -/

section Face3MajoranaGalois

noncomputable section

open scoped Polynomial Matrix
open InfoGeometry.Algebra
open InfoGeometry.Algebra.MajoranaClockReencoding
open InfoGeometry.Algebra.MajoranaQuartic
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
open InfoGeometry.Canonical.MajoranaStellarMultipoleBridge
open InfoGeometry.PureMath.MajoranaPolynomialGalois
open InfoGeometry.Quantum.MajoranaQuarticFour

local instance splittingFieldSplitsFact {F : Type*} [Field F] (p : F[X]) :
    Fact ((p.map (algebraMap F p.SplittingField)).Splits) :=
  ⟨Polynomial.SplittingField.splits p⟩

/-- Explicit Majorana stellar polynomial `p_ψ(z) = ∑_{k=0}^n (-1)^k √(C(n,k)) ψ_k z^{n-k}` in `ℂ[X]`. -/
def majoranaPolynomial (n : ℕ) (ψ : Fin (n + 1) → ℂ) : ℂ[X] :=
  ∑ k : Fin (n + 1),
    Polynomial.C ((-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * ψ k) *
      Polynomial.X ^ (n - k.val)

theorem majoranaPolynomial_eval (n : ℕ) (ψ : Fin (n + 1) → ℂ) (z : ℂ) :
    Polynomial.eval z (majoranaPolynomial n ψ) = majoranaPoly n ψ z := by
  unfold majoranaPolynomial majoranaPoly
  change (Polynomial.evalRingHom z)
      (∑ k : Fin (n + 1),
        Polynomial.C ((-1 : ℂ) ^ k.val * (Real.sqrt (Nat.choose n k.val) : ℂ) * ψ k) *
          Polynomial.X ^ (n - k.val)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

theorem majoranaPolynomial_vietaKet_eq_majoranaPolyOfRoots (J : ℕ) (r : Fin (2 * J) → ℂ) (z : ℂ) :
    Polynomial.eval z (majoranaPolynomial (2 * J) (vietaKet (2 * J) r)) =
      (majoranaPolyOfRoots J r).eval z := by
  rw [majoranaPolynomial_eval, majorana_poly_of_roots_complex_eq_majorana_poly]

/-- Faithfulness of the Galois root-permutation action `Polynomial.Gal.galActionHom p E`. -/
theorem polynomial_gal_faithful {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : F[X]) [Fact (Polynomial.map (algebraMap F E) p).Splits] :
    Function.Injective (Polynomial.Gal.galActionHom p E) :=
  Polynomial.Gal.galActionHom_injective p E

/-- Galois root-permutation homomorphism `p.Gal →* Perm (p.rootSet p.SplittingField)`. -/
def majoranaGalToRootPerm {F : Type*} [Field F] (p : F[X]) :
    p.Gal →* Equiv.Perm (p.rootSet p.SplittingField) :=
  Polynomial.Gal.galActionHom p p.SplittingField

theorem majoranaGalToRootPerm_injective {F : Type*} [Field F] (p : F[X]) :
    Function.Injective (majoranaGalToRootPerm p) :=
  polynomial_gal_faithful p

/-- Galois embedding `p.Gal →* S_n` induced by an enumeration `e : p.rootSet p.SplittingField ≃ Fin n`. -/
def majoranaGalEmbedPerm {F : Type*} [Field F] (p : F[X]) (n : ℕ)
    (e : p.rootSet p.SplittingField ≃ Fin n) :
    p.Gal →* Equiv.Perm (Fin n) :=
  (permCongrMulEquiv e).toMonoidHom.comp (majoranaGalToRootPerm p)

theorem majoranaGalEmbedPerm_injective {F : Type*} [Field F] (p : F[X]) (n : ℕ)
    (e : p.rootSet p.SplittingField ≃ Fin n) :
    Function.Injective (majoranaGalEmbedPerm p n e) := by
  unfold majoranaGalEmbedPerm
  exact (permCongrMulEquiv e).injective.comp (majoranaGalToRootPerm_injective p)

theorem majoranaGalEmbedPerm_equivariant {F : Type*} [Field F] (p : F[X]) (J : ℕ)
    (r : Fin (2 * J) ↪ p.SplittingField)
    (hr : Set.range r = (p.rootSet p.SplittingField : Set p.SplittingField))
    (σ : p.Gal) (i : Fin (2 * J)) :
    r (majoranaGalSplittingToFinPerm p J r hr σ i) = σ (r i) :=
  majorana_gal_to_fin_perm_splitting_equivariant p J r hr σ i

/-- Abel–Ruffini insolvability: an irreducible polynomial of degree at least `5` with full
symmetric Galois group has no root in `solvableByRad F E`. -/
theorem not_root_in_solvableByRad_of_gal_bijective
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : F[X]) [Fact (Polynomial.map (algebraMap F E) p).Splits]
    (hp_irr : Irreducible p)
    (hbij : Function.Bijective (Polynomial.Gal.galActionHom p E))
    (hcard : 5 ≤ Cardinal.mk (p.rootSet E))
    (x : solvableByRad F E) (hx : Polynomial.aeval x p = 0) : False := by
  have hx_eval : Polynomial.aeval (x : E) p = 0 := by
    simpa using congrArg ((↑) : solvableByRad F E → E) hx
  have hsolv : Group.IsSolvable p.Gal :=
    isSolvable_gal_of_irreducible x.2 hp_irr hx_eval
  have hperm : Group.IsSolvable (Equiv.Perm (p.rootSet E)) :=
    Group.isSolvable_of_surjective hbij.2
  exact Equiv.Perm.not_isSolvable (p.rootSet E) hcard hperm

/-- Newton `k`-th root power sum `p_k(r) = ∑ i, (r i) ^ k` (reusing `majoranaPowerSum`). -/
abbrev rootPowerSum {R : Type*} [CommRing R] (n k : ℕ) (r : Fin n → R) : R :=
  majoranaPowerSum n k r

theorem powerSum_perm_invariant {n : ℕ} {R : Type*} [CommRing R]
    (σ : Equiv.Perm (Fin n)) (z : Fin n → R) (k : ℕ) :
    rootPowerSum n k (z ∘ σ) = rootPowerSum n k z :=
  majorana_galois_power_sum_invariant σ z (fun a => a ^ k)

theorem rootPowerSum_eq_aeval_psum {R : Type*} [CommRing R] (n k : ℕ) (r : Fin n → R) :
    rootPowerSum n k r = MvPolynomial.aeval r (MvPolynomial.psum (Fin n) R k) :=
  majorana_power_sum_eq_aeval_psum n k r

theorem mv_psum_isSymmetric (n k : ℕ) (R : Type*) [CommSemiring R] :
    (MvPolynomial.psum (Fin n) R k).IsSymmetric :=
  MvPolynomial.psum_isSymmetric (Fin n) R k

theorem mv_esymm_isSymmetric (n k : ℕ) (R : Type*) [CommSemiring R] :
    (MvPolynomial.esymm (Fin n) R k).IsSymmetric :=
  MvPolynomial.esymm_isSymmetric (Fin n) R k

theorem newton_girard_recurrence (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    (k : MvPolynomial (Fin n) R) * MvPolynomial.esymm (Fin n) R k =
      (-1) ^ (k + 1) * ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * MvPolynomial.esymm (Fin n) R a.1 * MvPolynomial.psum (Fin n) R a.2 :=
  MvPolynomial.mul_esymm_eq_sum (Fin n) R k

theorem newton_girard_top (n : ℕ) (R : Type*) [CommRing R] :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n,
      (-1) ^ a.1 * MvPolynomial.esymm (Fin n) R a.1 * MvPolynomial.psum (Fin n) R a.2 = 0 := by
  simpa using MvPolynomial.sum_antidiagonal_card_esymm_psum_eq_zero (Fin n) R

theorem vieta_coeff_eq_esymm_roots {F : Type*} [Field F] {p : F[X]}
    (hsplit : p.Splits) {k : ℕ} (hk : k ≤ p.natDegree) :
    p.coeff k = p.leadingCoeff * (-1) ^ (p.natDegree - k) * p.roots.esymm (p.natDegree - k) :=
  Polynomial.coeff_eq_esymm_roots_of_splits hsplit hk

theorem majorana_galois_power_sum_roots_invariant {K : Type*} [Field K]
    (p : K[X]) (J k : ℕ) (r : Fin (2 * J) ↪ p.SplittingField)
    (hr : Set.range r = (p.rootSet p.SplittingField : Set p.SplittingField))
    (σ : p.Gal) (τ : Equiv.Perm (Fin (2 * J))) (z : Fin (2 * J) → ℂ) :
    σ (rootPowerSum (2 * J) k r) = rootPowerSum (2 * J) k r ∧
      σ (majoranaElemSymm (2 * J) k r) = majoranaElemSymm (2 * J) k r ∧
      elemSym (2 * J) k (z ∘ τ) = elemSym (2 * J) k z :=
  ⟨(majorana_gal_splitting_fixes_esymm_and_psum p J k r hr σ).2,
   (majorana_gal_splitting_fixes_esymm_and_psum p J k r hr σ).1,
   elemSym_perm (2 * J) k τ z⟩

/-- Spherical-design tensor invariants `T_ℓ` are strictly invariant under permuting the stars. -/
theorem multipoleT_perm_invariant {n : ℕ} (σ : Equiv.Perm (Fin n))
    (stars : Fin n → ℝ × ℝ × ℝ) (P : ℝ → ℝ) :
    multipoleT (stars ∘ σ) P = multipoleT stars P := by
  unfold multipoleT
  congr 1
  refine Fintype.sum_equiv σ _ _ fun a => ?_
  exact Fintype.sum_equiv σ _ _ fun b => rfl

/-- `S_{2J}` Galois permutation invariance of the Legendre multipoles `T₁..T₄` on stereographic stars. -/
theorem multipoleT_legendre_gal_invariant {K : Type*} [Field K]
    (p : K[X]) (J : ℕ) (e : p.rootSet p.SplittingField ≃ Fin (2 * J))
    (r : Fin (2 * J) → ℂ) (σ : p.Gal) :
    let τ := majoranaGalEmbedPerm p (2 * J) e σ
    multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ (r ∘ τ))
        legendreP1 =
      multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ r)
        legendreP1 ∧
      multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ (r ∘ τ))
        legendreP2 =
      multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ r)
        legendreP2 ∧
      multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ (r ∘ τ))
        legendreP3 =
      multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ r)
        legendreP3 ∧
      multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ (r ∘ τ))
        legendreP4 =
      multipoleT (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ r)
        legendreP4 := by
  intro τ
  refine ⟨multipoleT_perm_invariant τ
      (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ r) legendreP1,
    multipoleT_perm_invariant τ
      (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ r) legendreP2,
    multipoleT_perm_invariant τ
      (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ r) legendreP3,
    multipoleT_perm_invariant τ
      (InfoGeometry.Canonical.MajoranaStellarMultipoleBridge.stereoS2 ∘ r) legendreP4⟩

/-- Platonic spherical-design invariants under root permutations. -/
theorem platonic_multipoles_perm_invariant
    (τ₄ : Equiv.Perm (Fin 4)) (τ₆ : Equiv.Perm (Fin 6)) :
    (multipoleT (equatorialSquareStars ∘ τ₄) legendreP1 = 0 ∧
      multipoleT (equatorialSquareStars ∘ τ₄) legendreP2 = 1 / 4 ∧
      multipoleT (equatorialSquareStars ∘ τ₄) legendreP3 = 0 ∧
      multipoleT (equatorialSquareStars ∘ τ₄) legendreP4 = 11 / 16) ∧
    (multipoleT (regularTetrahedronStars ∘ τ₄) legendreP1 = 0 ∧
      multipoleT (regularTetrahedronStars ∘ τ₄) legendreP2 = 0 ∧
      multipoleT (regularTetrahedronStars ∘ τ₄) legendreP3 = 5 / 9 ∧
      multipoleT (regularTetrahedronStars ∘ τ₄) legendreP4 = 7 / 27) ∧
    (multipoleT (regularOctahedronStars ∘ τ₆) legendreP1 = 0 ∧
      multipoleT (regularOctahedronStars ∘ τ₆) legendreP2 = 0 ∧
      multipoleT (regularOctahedronStars ∘ τ₆) legendreP3 = 0 ∧
      multipoleT (regularOctahedronStars ∘ τ₆) legendreP4 = 7 / 12) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [multipoleT_perm_invariant] using equatorialSquare_multipoles
  · simpa [multipoleT_perm_invariant] using regularTetrahedron_multipoles
  · simpa [multipoleT_perm_invariant] using regularOctahedron_multipoles

/-- Permuted four-Majorana quartic product `(γ_{σ 0} γ_{σ 1})(γ_{σ 2} γ_{σ 3})`. -/
def permutedQuartet {A : Type*} [Ring A] (s : MajoranaSystem 4 A)
    (σ : Equiv.Perm (Fin 4)) : A :=
  (s.gamma (σ 0) * s.gamma (σ 1)) * (s.gamma (σ 2) * s.gamma (σ 3))

private lemma fin4_eq_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma anticomm_four_swap {A : Type*} [Ring A]
    (s : MajoranaSystem 4 A) (g : Fin 4 → Fin 4) (hg : Function.Injective g)
    (x y : Fin 4) (hxy : x ≠ y) :
    ((s.gamma (g (Equiv.swap x y 0)) * s.gamma (g (Equiv.swap x y 1))) *
        (s.gamma (g (Equiv.swap x y 2)) * s.gamma (g (Equiv.swap x y 3)))) =
      -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
  have hac : ∀ i j : Fin 4, i ≠ j →
      s.gamma (g i) * s.gamma (g j) = -(s.gamma (g j) * s.gamma (g i)) :=
    fun i j hij => s.anti_comm (g i) (g j) (hg.ne hij)
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h10 : (1 : Fin 4) ≠ 0 := h01.symm
  have h20 : (2 : Fin 4) ≠ 0 := h02.symm
  have h30 : (3 : Fin 4) ≠ 0 := h03.symm
  have h21 : (2 : Fin 4) ≠ 1 := h12.symm
  have h31 : (3 : Fin 4) ≠ 1 := h13.symm
  have h32 : (3 : Fin 4) ≠ 2 := h23.symm
  rcases fin4_eq_cases x with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_cases y with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h20 h21, Equiv.swap_apply_of_ne_of_ne h30 h31]
    rw [hac 1 0 h10, neg_mul]
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h10 h12,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h30 h32]
    calc
      (s.gamma (g 2) * s.gamma (g 1)) * (s.gamma (g 0) * s.gamma (g 3))
          = (-(s.gamma (g 1) * s.gamma (g 2))) * (s.gamma (g 0) * s.gamma (g 3)) := by
            rw [hac 2 1 h21]
      _ = -(s.gamma (g 1) * (s.gamma (g 2) * s.gamma (g 0)) * s.gamma (g 3)) := by
            simp only [neg_mul, mul_assoc]
      _ = -(s.gamma (g 1) * (-(s.gamma (g 0) * s.gamma (g 2))) * s.gamma (g 3)) := by
            rw [hac 2 0 h20]
      _ = ((s.gamma (g 1) * s.gamma (g 0)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            rw [hac 1 0 h10, neg_mul]
  · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h10 h13,
      Equiv.swap_apply_of_ne_of_ne h20 h23, Equiv.swap_apply_right]
    calc
      (s.gamma (g 3) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 0))
          = (s.gamma (g 3) * (s.gamma (g 1) * s.gamma (g 2))) * s.gamma (g 0) := by
            simp only [mul_assoc]
      _ = (s.gamma (g 3) * (-(s.gamma (g 2) * s.gamma (g 1)))) * s.gamma (g 0) := by
            rw [hac 1 2 h12]
      _ = -(s.gamma (g 3) * s.gamma (g 2) * (s.gamma (g 1) * s.gamma (g 0))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-(s.gamma (g 2) * s.gamma (g 3))) * (-(s.gamma (g 0) * s.gamma (g 1)))) := by
            rw [hac 3 2 h32, hac 1 0 h10]
      _ = -((s.gamma (g 2) * s.gamma (g 3)) * (s.gamma (g 0) * s.gamma (g 1))) := by
            simp only [neg_mul_neg]
      _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            have h0c2 : s.gamma (g 0) * s.gamma (g 2) = -(s.gamma (g 2) * s.gamma (g 0)) := hac 0 2 h02
            have h0c3 : s.gamma (g 0) * s.gamma (g 3) = -(s.gamma (g 3) * s.gamma (g 0)) := hac 0 3 h03
            have h1c2 : s.gamma (g 1) * s.gamma (g 2) = -(s.gamma (g 2) * s.gamma (g 1)) := hac 1 2 h12
            have h1c3 : s.gamma (g 1) * s.gamma (g 3) = -(s.gamma (g 3) * s.gamma (g 1)) := hac 1 3 h13
            calc
              -((s.gamma (g 2) * s.gamma (g 3)) * (s.gamma (g 0) * s.gamma (g 1)))
                  = -(s.gamma (g 2) * (s.gamma (g 3) * s.gamma (g 0)) * s.gamma (g 1)) := by
                    simp only [mul_assoc]
              _ = -(s.gamma (g 2) * (-(s.gamma (g 0) * s.gamma (g 3))) * s.gamma (g 1)) := by
                    rw [hac 3 0 h30]
              _ = (s.gamma (g 2) * s.gamma (g 0)) * (s.gamma (g 3) * s.gamma (g 1)) := by
                    simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
              _ = (-(s.gamma (g 0) * s.gamma (g 2))) * (-(s.gamma (g 1) * s.gamma (g 3))) := by
                    rw [hac 2 0 h20, hac 3 1 h31]
              _ = s.gamma (g 0) * (s.gamma (g 2) * s.gamma (g 1)) * s.gamma (g 3) := by
                    simp only [neg_mul_neg, mul_assoc]
              _ = s.gamma (g 0) * (-(s.gamma (g 1) * s.gamma (g 2))) * s.gamma (g 3) := by
                    rw [hac 2 1 h21]
              _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
                    simp only [mul_neg, neg_mul, mul_assoc]
  · simp only [Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h21 h20, Equiv.swap_apply_of_ne_of_ne h31 h30]
    rw [hac 1 0 h10, neg_mul]
  · exact absurd rfl hxy
  · simp only [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h31 h32]
    calc
      (s.gamma (g 0) * s.gamma (g 2)) * (s.gamma (g 1) * s.gamma (g 3))
          = s.gamma (g 0) * (s.gamma (g 2) * s.gamma (g 1)) * s.gamma (g 3) := by
            simp only [mul_assoc]
      _ = s.gamma (g 0) * (-(s.gamma (g 1) * s.gamma (g 2))) * s.gamma (g 3) := by
            rw [hac 2 1 h21]
      _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
  · simp only [Equiv.swap_apply_of_ne_of_ne h01 h03, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h21 h23, Equiv.swap_apply_right]
    calc
      (s.gamma (g 0) * s.gamma (g 3)) * (s.gamma (g 2) * s.gamma (g 1))
          = (s.gamma (g 0) * (s.gamma (g 3) * s.gamma (g 2))) * s.gamma (g 1) := by
            simp only [mul_assoc]
      _ = (s.gamma (g 0) * (-(s.gamma (g 2) * s.gamma (g 3)))) * s.gamma (g 1) := by
            rw [hac 3 2 h32]
      _ = -(s.gamma (g 0) * s.gamma (g 2) * (s.gamma (g 3) * s.gamma (g 1))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((s.gamma (g 0) * s.gamma (g 2)) * (-(s.gamma (g 1) * s.gamma (g 3)))) := by
            rw [hac 3 1 h31]
      _ = s.gamma (g 0) * (s.gamma (g 2) * s.gamma (g 1)) * s.gamma (g 3) := by
            simp only [mul_neg, neg_neg, mul_assoc]
      _ = s.gamma (g 0) * (-(s.gamma (g 1) * s.gamma (g 2))) * s.gamma (g 3) := by
            rw [hac 2 1 h21]
      _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
  · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h12 h10,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h32 h30]
    calc
      (s.gamma (g 2) * s.gamma (g 1)) * (s.gamma (g 0) * s.gamma (g 3))
          = (-(s.gamma (g 1) * s.gamma (g 2))) * (s.gamma (g 0) * s.gamma (g 3)) := by
            rw [hac 2 1 h21]
      _ = -(s.gamma (g 1) * (s.gamma (g 2) * s.gamma (g 0)) * s.gamma (g 3)) := by
            simp only [neg_mul, mul_assoc]
      _ = -(s.gamma (g 1) * (-(s.gamma (g 0) * s.gamma (g 2))) * s.gamma (g 3)) := by
            rw [hac 2 0 h20]
      _ = ((s.gamma (g 1) * s.gamma (g 0)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            rw [hac 1 0 h10, neg_mul]
  · simp only [Equiv.swap_apply_of_ne_of_ne h02 h01, Equiv.swap_apply_right,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h32 h31]
    calc
      (s.gamma (g 0) * s.gamma (g 2)) * (s.gamma (g 1) * s.gamma (g 3))
          = s.gamma (g 0) * (s.gamma (g 2) * s.gamma (g 1)) * s.gamma (g 3) := by
            simp only [mul_assoc]
      _ = s.gamma (g 0) * (-(s.gamma (g 1) * s.gamma (g 2))) * s.gamma (g 3) := by
            rw [hac 2 1 h21]
      _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
  · exact absurd rfl hxy
  · simp only [Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_of_ne_of_ne h12 h13,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [hac 3 2 h32, mul_neg]
  · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h13 h10,
      Equiv.swap_apply_of_ne_of_ne h23 h20, Equiv.swap_apply_left]
    calc
      (s.gamma (g 3) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 0))
          = (s.gamma (g 3) * (s.gamma (g 1) * s.gamma (g 2))) * s.gamma (g 0) := by
            simp only [mul_assoc]
      _ = (s.gamma (g 3) * (-(s.gamma (g 2) * s.gamma (g 1)))) * s.gamma (g 0) := by
            rw [hac 1 2 h12]
      _ = -(s.gamma (g 3) * s.gamma (g 2) * (s.gamma (g 1) * s.gamma (g 0))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-(s.gamma (g 2) * s.gamma (g 3))) * (-(s.gamma (g 0) * s.gamma (g 1)))) := by
            rw [hac 3 2 h32, hac 1 0 h10]
      _ = -((s.gamma (g 2) * s.gamma (g 3)) * (s.gamma (g 0) * s.gamma (g 1))) := by
            simp only [neg_mul_neg]
      _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            calc
              -((s.gamma (g 2) * s.gamma (g 3)) * (s.gamma (g 0) * s.gamma (g 1)))
                  = -(s.gamma (g 2) * (s.gamma (g 3) * s.gamma (g 0)) * s.gamma (g 1)) := by
                    simp only [mul_assoc]
              _ = -(s.gamma (g 2) * (-(s.gamma (g 0) * s.gamma (g 3))) * s.gamma (g 1)) := by
                    rw [hac 3 0 h30]
              _ = (s.gamma (g 2) * s.gamma (g 0)) * (s.gamma (g 3) * s.gamma (g 1)) := by
                    simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
              _ = (-(s.gamma (g 0) * s.gamma (g 2))) * (-(s.gamma (g 1) * s.gamma (g 3))) := by
                    rw [hac 2 0 h20, hac 3 1 h31]
              _ = s.gamma (g 0) * (s.gamma (g 2) * s.gamma (g 1)) * s.gamma (g 3) := by
                    simp only [neg_mul_neg, mul_assoc]
              _ = s.gamma (g 0) * (-(s.gamma (g 1) * s.gamma (g 2))) * s.gamma (g 3) := by
                    rw [hac 2 1 h21]
              _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
                    simp only [mul_neg, neg_mul, mul_assoc]
  · simp only [Equiv.swap_apply_of_ne_of_ne h03 h01, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h23 h21, Equiv.swap_apply_left]
    calc
      (s.gamma (g 0) * s.gamma (g 3)) * (s.gamma (g 2) * s.gamma (g 1))
          = (s.gamma (g 0) * (s.gamma (g 3) * s.gamma (g 2))) * s.gamma (g 1) := by
            simp only [mul_assoc]
      _ = (s.gamma (g 0) * (-(s.gamma (g 2) * s.gamma (g 3)))) * s.gamma (g 1) := by
            rw [hac 3 2 h32]
      _ = -(s.gamma (g 0) * s.gamma (g 2) * (s.gamma (g 3) * s.gamma (g 1))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((s.gamma (g 0) * s.gamma (g 2)) * (-(s.gamma (g 1) * s.gamma (g 3)))) := by
            rw [hac 3 1 h31]
      _ = s.gamma (g 0) * (s.gamma (g 2) * s.gamma (g 1)) * s.gamma (g 3) := by
            simp only [mul_neg, neg_neg, mul_assoc]
      _ = s.gamma (g 0) * (-(s.gamma (g 1) * s.gamma (g 2))) * s.gamma (g 3) := by
            rw [hac 2 1 h21]
      _ = -((s.gamma (g 0) * s.gamma (g 1)) * (s.gamma (g 2) * s.gamma (g 3))) := by
            simp only [mul_neg, neg_mul, mul_assoc]
  · simp only [Equiv.swap_apply_of_ne_of_ne h03 h02, Equiv.swap_apply_of_ne_of_ne h13 h12,
      Equiv.swap_apply_right, Equiv.swap_apply_left]
    rw [hac 3 2 h32, mul_neg]
  · exact absurd rfl hxy

/-- Every permutation `σ ∈ S₄` acts on `quartet s` via the alternating sign character `Equiv.Perm.sign σ`. -/
theorem permutedQuartet_eq_sign_smul {A : Type*} [Ring A] (s : MajoranaSystem 4 A)
    (σ : Equiv.Perm (Fin 4)) :
    permutedQuartet s σ = Equiv.Perm.sign σ • quartet s := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
      simp [permutedQuartet, quartet]
  | swap_mul σ x y hxy ih =>
      have hij : σ⁻¹ x ≠ σ⁻¹ y := fun h => hxy (σ⁻¹.injective h)
      have hcomp : ∀ k : Fin 4, (Equiv.swap x y * σ) k = σ (Equiv.swap (σ⁻¹ x) (σ⁻¹ y) k) := by
        intro k
        change Equiv.swap x y (σ k) = σ (Equiv.swap (σ⁻¹ x) (σ⁻¹ y) k)
        by_cases hk1 : k = σ⁻¹ x
        · subst hk1
          simp
        · by_cases hk2 : k = σ⁻¹ y
          · subst hk2
            simp
          · have hsk1 : σ k ≠ x := fun h => hk1 (by rw [← h]; exact (σ.symm_apply_apply k).symm)
            have hsk2 : σ k ≠ y := fun h => hk2 (by rw [← h]; exact (σ.symm_apply_apply k).symm)
            rw [Equiv.swap_apply_of_ne_of_ne hsk1 hsk2, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
      have hstep : permutedQuartet s (Equiv.swap x y * σ) = -permutedQuartet s σ := by
        unfold permutedQuartet
        rw [hcomp 0, hcomp 1, hcomp 2, hcomp 3]
        exact anticomm_four_swap s σ σ.injective (σ⁻¹ x) (σ⁻¹ y) hij
      rw [hstep, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, mul_smul]
      change -(Equiv.Perm.sign σ • quartet s) =
        ((-1 : ℤˣ) : ℤ) • (Equiv.Perm.sign σ • quartet s)
      simp

theorem permutedQuartet_a4_invariant {A : Type*} [Ring A] (s : MajoranaSystem 4 A)
    {σ : Equiv.Perm (Fin 4)} (hσ : Equiv.Perm.sign σ = 1) :
    permutedQuartet s σ = quartet s := by
  rw [permutedQuartet_eq_sign_smul, hσ, one_smul]

/-- Bridge to `MajoranaQuarticFour.hamiltonian_charpoly`: `A₄`-permuted quartets preserve the
characteristic polynomial `(X - g)^2 * (X + g)^2` whose Galois group over `ℂ` is trivial. -/
theorem majoranaQuartic_hamiltonian_charpoly_perm (g : ℂ) (σ : Equiv.Perm (Fin 4))
    (hσ : Equiv.Perm.sign σ = 1) :
    Matrix.charpoly (-g • permutedQuartet majoranaSystem σ) =
      (Polynomial.X - Polynomial.C g) ^ 2 * (Polynomial.X + Polynomial.C g) ^ 2 ∧
      Nonempty (Unique ((Matrix.charpoly (hamiltonian majoranaSystem g)).Gal)) := by
  refine ⟨?_, ?_⟩
  · rw [permutedQuartet_a4_invariant majoranaSystem hσ]
    exact hamiltonian_charpoly g
  · let p : ℂ[X] := Matrix.charpoly (hamiltonian majoranaSystem g)
    have hp_splits : p.Splits := by
      change (Matrix.charpoly (hamiltonian majoranaSystem g)).Splits
      rw [hamiltonian_charpoly g]
      refine Polynomial.Splits.mul
        (Polynomial.Splits.pow (Polynomial.Splits.X_sub_C g) 2)
        (Polynomial.Splits.pow ?_ 2)
      rw [show Polynomial.X + Polynomial.C g = Polynomial.X - Polynomial.C (-g) by simp]
      exact Polynomial.Splits.X_sub_C (-g)
    exact ⟨Polynomial.Gal.uniqueGalOfSplits p hp_splits⟩

end

end Face3MajoranaGalois

/-! ## Section 4: Face 4 — Finite-Field Frobenius & Covering Galois Theory -/

section Face4FrobeniusCoveringGalois

noncomputable section

open scoped Polynomial
open InfoGeometry.Algebraic.FrobeniusGolayPerfection
open InfoGeometry.Combinatorics.BinaryGolayCyclotomicCosets
open InfoGeometry.PureMath.FiniteFieldCoveringGalois
open InfoGeometry.PureMath.ColimitLimitLatticeBridge
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.PureMath.OzakiLimitDuality
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open KleinBrillouinBase
open KleinBottleOrbitQuotient
open InfoGeometry.Topology.KleinRealOperatorDescent

section GolayMod23Frobenius

/-- The multiplicative order of `2` modulo `23` is `11`, proved directly from
`FrobeniusGolayPerfection.frobenius_two_pow_11_mod_23` and `frobenius_two_order_11_mod_23`. -/
theorem orderOf_two_mod_23 :
    orderOf (ZMod.unitOfCoprime (2 ^ 1) (by decide : Nat.Coprime (2 ^ 1) 23)) = 11 := by
  let u : (ZMod 23)ˣ := ZMod.unitOfCoprime (2 ^ 1) (by decide : Nat.Coprime (2 ^ 1) 23)
  have hpow : u ^ 11 = 1 := by
    apply Units.ext
    simpa [u] using frobenius_two_pow_11_mod_23
  have hdvd : orderOf u ∣ 11 := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hdvd with h1 | h11
  · exfalso
    have hu1 : u = 1 := orderOf_eq_one_iff.mp h1
    have h2 : (2 : ZMod 23) ^ 1 = 1 := by
      simpa [u] using congrArg (fun x : (ZMod 23)ˣ => (x : ZMod 23)) hu1
    exact frobenius_two_order_11_mod_23 ⟨1, by decide⟩ (by decide) h2
  · exact h11

/-- Every irreducible factor of `Φ₂₃` over `𝔽₂` has degree `11`. -/
theorem golay_cyclotomic23_factor_degree (P : (ZMod 2)[X])
    (hP : P ∣ Polynomial.cyclotomic 23 (ZMod 2)) (hPirr : Irreducible P) :
    P.natDegree = 11 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hdeg := Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible
    (K := ZMod 2) (p := 2) (f := 1) (n := 23)
    (by simp) (by decide) hP hPirr
  exact hdeg.trans orderOf_two_mod_23

theorem golay_frobenius_subgroup_card :
    Nat.card (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 23))) = 11 := by
  rw [Nat.card_zpowers]
  exact orderOf_two_mod_23

theorem golay_frobenius_subgroup_index :
    (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 23))).index = 2 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hmul := Subgroup.index_mul_card
    (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 23)))
  rw [golay_frobenius_subgroup_card, Nat.card_eq_fintype_card, ZMod.card_units 23] at hmul
  omega

theorem golayPoly_natDegree : golayPoly.natDegree = 11 := by
  have hle10 : (10 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle6 : (6 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle5 : (5 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle4 : (4 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle2 : (2 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hle0 : (0 : WithBot ℕ) ≤ (11 : ℕ) := WithBot.coe_le_coe.mpr (by decide)
  have hdeg_le : golayPoly.degree ≤ (11 : ℕ) := by
    unfold golayPoly
    refine (Polynomial.degree_add_le _ _).trans (max_le ?_ (Polynomial.degree_one_le.trans hle0))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 2).trans hle2))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 4).trans hle4))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 5).trans hle5))
    refine (Polynomial.degree_add_le _ _).trans
      (max_le ?_ ((Polynomial.degree_X_pow_le 6).trans hle6))
    exact (Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.degree_X_pow_le 11) ((Polynomial.degree_X_pow_le 10).trans hle10))
  have hcoeff11 : golayPoly.coeff 11 = 1 := by
    simp [golayPoly, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hdeg : golayPoly.degree = (11 : ℕ) :=
    le_antisymm hdeg_le (Polynomial.le_degree_of_ne_zero (by rw [hcoeff11]; exact one_ne_zero))
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

/-- Frobenius `x ↦ x^2` preserves evaluation and roots of `golayPoly` in characteristic `2`. -/
theorem golayPoly_frobenius_sq {K : Type*} [CommRing K] [CharP K 2] [Algebra (ZMod 2) K]
    (x : K) :
    Polynomial.aeval (x ^ 2) golayPoly = (Polynomial.aeval x golayPoly) ^ 2 := by
  have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hsq : ∀ a b : K, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc
      (a + b) ^ 2 = a ^ 2 + (2 : K) * (a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]
  unfold golayPoly
  simp only [map_add, map_pow, map_one, Polynomial.aeval_X, hsq]
  ring

/-- Quadratic-residue Frobenius orbit `1, 2, 4, ..., 12` inside `ZMod 23`. -/
def zmod23QROrbit : Finset (ZMod 23) :=
  quadraticResidueCoset.image (Nat.cast : ℕ → ZMod 23)

/-- Non-residue Frobenius orbit `5, 10, 20, ..., 14` inside `ZMod 23`. -/
def zmod23NQROrbit : Finset (ZMod 23) :=
  nonResidueCoset.image (Nat.cast : ℕ → ZMod 23)

/-- Exact 3-orbit partition `23 = 1 + 11 + 11` of `ZMod 23` under `x ↦ 2 * x`,
reusing `BinaryGolayCyclotomicCosets` and `FiniteFieldCoveringGalois.golay_two_eleven_orbits_and_code`. -/
theorem zmod23_frobenius_three_orbits :
    ({(0 : ZMod 23)} : Finset (ZMod 23)).card = 1 ∧
      zmod23QROrbit.card = 11 ∧
      zmod23NQROrbit.card = 11 ∧
      Disjoint {(0 : ZMod 23)} zmod23QROrbit ∧
      Disjoint {(0 : ZMod 23)} zmod23NQROrbit ∧
      Disjoint zmod23QROrbit zmod23NQROrbit ∧
      ({(0 : ZMod 23)} ∪ zmod23QROrbit ∪ zmod23NQROrbit = (Finset.univ : Finset (ZMod 23))) ∧
      zmod23QROrbit.image (fun x : ZMod 23 => 2 * x) = zmod23QROrbit ∧
      zmod23NQROrbit.image (fun x : ZMod 23 => 2 * x) = zmod23NQROrbit := by
  have hinj_icc : Set.InjOn (Nat.cast : ℕ → ZMod 23) (Finset.Icc 1 22 : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < 23 := by
      have hmem := Finset.mem_Icc.mp ha
      omega
    have hb' : b < 23 := by
      have hmem := Finset.mem_Icc.mp hb
      omega
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval
  have hsub1 : (quadraticResidueCoset : Set ℕ) ⊆ (Finset.Icc 1 22 : Set ℕ) := by
    intro x hx
    rw [← cosets_cover_nonzero_mod_23]
    exact Finset.mem_union_left _ hx
  have hsub2 : (nonResidueCoset : Set ℕ) ⊆ (Finset.Icc 1 22 : Set ℕ) := by
    intro x hx
    rw [← cosets_cover_nonzero_mod_23]
    exact Finset.mem_union_right _ hx
  have hqr_card : zmod23QROrbit.card = 11 := by
    unfold zmod23QROrbit
    rw [Finset.card_image_of_injOn (hinj_icc.mono hsub1), quadraticResidueCoset_card]
  have hnqr_card : zmod23NQROrbit.card = 11 := by
    unfold zmod23NQROrbit
    rw [Finset.card_image_of_injOn (hinj_icc.mono hsub2), nonResidueCoset_card]
  have h0_not_icc : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ (Finset.Icc 1 22 : Set ℕ) →
      (0 : ZMod 23) ∉ S.image (Nat.cast : ℕ → ZMod 23) := by
    intro S hS hmem
    rcases Finset.mem_image.mp hmem with ⟨a, ha, ha0⟩
    have ha_icc := Finset.mem_Icc.mp (hS ha)
    have hval := congrArg ZMod.val ha0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have hd01 : Disjoint {(0 : ZMod 23)} zmod23QROrbit :=
    Finset.disjoint_singleton_left.mpr (h0_not_icc quadraticResidueCoset hsub1)
  have hd02 : Disjoint {(0 : ZMod 23)} zmod23NQROrbit :=
    Finset.disjoint_singleton_left.mpr (h0_not_icc nonResidueCoset hsub2)
  have hd12 : Disjoint zmod23QROrbit zmod23NQROrbit := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, hb, hba⟩
    have hab : a = b := hinj_icc (hsub1 ha) (hsub2 hb) hba.symm
    exact Finset.disjoint_left.mp cosets_disjoint ha (hab ▸ hb)
  have hunion_card : ({(0 : ZMod 23)} ∪ zmod23QROrbit ∪ zmod23NQROrbit).card = 23 := by
    have hd012 : Disjoint ({(0 : ZMod 23)} ∪ zmod23QROrbit) zmod23NQROrbit :=
      Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
      Finset.card_singleton, hqr_card, hnqr_card]
  have huniv : ({(0 : ZMod 23)} ∪ zmod23QROrbit ∪ zmod23NQROrbit) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hunion_card, ZMod.card 23])
  have hcast_double : ∀ S : Finset ℕ,
      (S.image (Nat.cast : ℕ → ZMod 23)).image (fun x : ZMod 23 => 2 * x) =
        (S.image doubleMod23).image (Nat.cast : ℕ → ZMod 23) := by
    intro S
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr (fun k _ => ?_)
    change ((2 : ℕ) : ZMod 23) * (k : ZMod 23) = ((2 * k % 23 : ℕ) : ZMod 23)
    rw [← Nat.cast_mul, ZMod.natCast_mod]
  refine ⟨Finset.card_singleton 0, hqr_card, hnqr_card, hd01, hd02, hd12, huniv, ?_, ?_⟩
  · unfold zmod23QROrbit
    rw [hcast_double, quadraticResidueCoset_double_closed]
  · unfold zmod23NQROrbit
    rw [hcast_double, nonResidueCoset_double_closed]

end GolayMod23Frobenius

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

section F4HexacodeBridge

open Classical in
noncomputable local instance : DecidableEq F4 := Classical.decEq F4

/-- Frobenius algebra automorphism `x ↦ x ^ 2` on any `4`-element field `K` over `ZMod 2`. -/
def f4_frobenius_algEquiv (K : Type*) [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] (hK : Fintype.card K = 4) : K ≃ₐ[ZMod 2] K where
  toFun x := x ^ 2
  invFun x := x ^ 2
  left_inv x := by
    have h4 : x ^ 4 = x := by simpa [hK] using FiniteField.pow_card x
    calc
      (x ^ 2) ^ 2 = x ^ 4 := by ring
      _ = x := h4
  right_inv x := by
    have h4 : x ^ 4 = x := by simpa [hK] using FiniteField.pow_card x
    calc
      (x ^ 2) ^ 2 = x ^ 4 := by ring
      _ = x := h4
  map_mul' x y := mul_pow x y 2
  map_add' x y := add_pow_char x y 2
  commutes' c := by
    rcases zmod2_eq_zero_or_one' c with rfl | rfl <;> simp

theorem f4_frobenius_involutive (K : Type*) [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] (hK : Fintype.card K = 4) (x : K) :
    f4_frobenius_algEquiv K hK (f4_frobenius_algEquiv K hK x) = x :=
  (f4_frobenius_algEquiv K hK).left_inv x

theorem f4_frobenius_nontrivial (K : Type*) [Field K] [Fintype K] [CharP K 2]
    [Algebra (ZMod 2) K] (hK : Fintype.card K = 4) :
    ∃ x : K, f4_frobenius_algEquiv K hK x ≠ x := by
  classical
  by_contra h
  push Not at h
  have hp0 : ((Polynomial.X ^ 2 - Polynomial.X : Polynomial K)) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff 2) h0
    simp [Polynomial.coeff_X] at hcoeff
  have hsub : (Finset.univ : Finset K) ⊆
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.toFinset := by
    intro x _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
    simp only [f4_frobenius_algEquiv, AlgEquiv.coe_mk, Equiv.coe_fn_mk] at h
    simp [h x]
  have h1 : Fintype.card K ≤
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.toFinset.card :=
    Finset.card_le_card hsub
  have h2 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.toFinset.card ≤
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.card :=
    Multiset.toFinset_card_le _
  have h3 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).roots.card ≤
      (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).natDegree :=
    Polynomial.card_roots' _
  have h4 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial K).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  omega

/-- Identification of `f4_frobenius_algEquiv` on `F4 = GaloisField 2 2` with
`FiniteFieldCoveringGalois.f4FrobeniusAut` (`FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F4`). -/
theorem f4_frobenius_algEquiv_eq_f4FrobeniusAut
    (instF : Fintype F4) :
    @f4_frobenius_algEquiv F4 _ instF _ _ (by
      rw [Fintype.card_eq_nat_card, f4_card]) = f4FrobeniusAut := by
  ext x
  simp [f4_frobenius_algEquiv, f4_frobenius_apply]

/-- Linear `F4`-submodule realization of Conway's `[6, 3, 4]` Hexacode generated by the three
standard rows via `FiniteFieldCoveringGalois.hexacodeEncode hexOmega`. -/
def Hexacode : Submodule F4 (Fin 6 → F4) where
  carrier := {v | ∃ c : Fin 3 → F4, hexacodeEncode hexOmega c = v}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro a b ⟨ca, rfl⟩ ⟨cb, rfl⟩
    exact ⟨ca + cb, map_add _ ca cb⟩
  smul_mem' := by
    rintro s a ⟨ca, rfl⟩
    refine ⟨fun j => s * ca j, ?_⟩
    ext i
    fin_cases i <;>
      simp [hexacodeEncode] <;> ring

theorem hexacode_min_weight_four {v : Fin 6 → F4} (hv : v ∈ Hexacode) (hne : v ≠ 0) :
    4 ≤ (Finset.univ.filter fun i : Fin 6 => v i ≠ 0).card := by
  rcases hv with ⟨c, rfl⟩
  have hc : c ≠ 0 := by
    intro h0
    apply hne
    rw [h0, map_zero]
  exact InfoGeometry.PureMath.FiniteFieldCoveringGalois.hexacode_min_weight_four
    hexOmega hex_omega_minimal_poly hc

/-- Conway's Hexacode is closed under componentwise `Gal(𝔽₄/𝔽₂)` Frobenius composed with
the parity-pair swap `Equiv.swap (4 : Fin 6) 5`. -/
theorem hexacode_frobenius_swap_invariant {v : Fin 6 → F4} (hv : v ∈ Hexacode) :
    (fun i => FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F4
      (v (Equiv.swap (4 : Fin 6) 5 i))) ∈ Hexacode := by
  rcases hv with ⟨c, rfl⟩
  refine ⟨fun j => f4FrobeniusAut (c j), ?_⟩
  have hsym := (hexacode_frobenius_sheet_symmetry hexOmega hex_omega_minimal_poly c).2.2
  ext i
  have hi := congrFun hsym (Equiv.swap (4 : Fin 6) 5 i)
  rw [Function.comp_apply, Equiv.swap_apply_self] at hi
  exact hi.symm

end F4HexacodeBridge

section KleinCoverBridge

/-- `Multiplicative (ZMod 2)` deck action on `BrillouinTorus` via `kleinDeckMap`. -/
instance instMulActionZMod2BrillouinTorus : MulAction (Multiplicative (ZMod 2)) BrillouinTorus where
  smul g k := (kleinDeckMap g).toHomeomorph k
  one_smul k := by
    change (kleinDeckMap 1).toHomeomorph k = k
    rw [map_one]
    rfl
  mul_smul g₁ g₂ k := by
    change (kleinDeckMap (g₁ * g₂)).toHomeomorph k =
      (kleinDeckMap g₁).toHomeomorph ((kleinDeckMap g₂).toHomeomorph k)
    rw [map_mul]
    rfl

theorem kleinCover_free_action (g : Multiplicative (ZMod 2)) (k : BrillouinTorus)
    (h : g • k = k) : g = 1 := by
  by_contra hg1
  have hne : kleinDeckMap g ≠ 1 := by
    intro heq
    apply hg1
    apply galTorusKleinEquivZMod2.symm.injective
    exact heq
  exact klein_deck_free_action (kleinDeckMap g) hne k h

theorem kleinCover_fiber_eq_pair (k k' : BrillouinTorus) :
    (quotientMap k' = quotientMap k ↔ k' = k ∨ k' = torusGlide k) ∧ k ≠ torusGlide k :=
  ⟨eq_comm.trans (quotientMap_eq_iff k k'), fun h => torusGlide_ne_self k h.symm⟩

theorem mem_invariantFields_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : BrillouinTorus → V) :
    f ∈ invariantFields (V := V) ↔ glidePullback f = f := by
  constructor
  · intro hf
    exact funext hf
  · intro hf p
    exact congrFun hf p

/-- Standard unit-period 2-torus `ℝ/ℤ × ℝ/ℤ`. -/
abbrev Torus2 : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- Orientation-reversing glide reflection `(x, y) ↦ (x + 1/2, -y)` on `Torus2`. -/
def kleinGlide (p : Torus2) : Torus2 :=
  (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), -p.2)

theorem kleinGlide_involutive : Function.Involutive kleinGlide := by
  intro p
  apply Prod.ext
  · dsimp [kleinGlide]
    rw [add_assoc, ← AddCircle.coe_add]
    have h : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h, AddCircle.coe_period, add_zero]
  · dsimp [kleinGlide]
    exact neg_neg p.2

theorem kleinGlide_fixedPointFree (p : Torus2) : kleinGlide p ≠ p := by
  intro h
  have h1 : p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = p.1 := congrArg Prod.fst h
  have h0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    calc ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
        = (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) - p.1 := (add_sub_cancel_left _ _).symm
      _ = p.1 - p.1 := by rw [h1]
      _ = 0 := sub_self _
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 : ℝ) * (n : ℝ) = 1 := by linarith
  have h2z : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- Additive `ZMod 2`-action on `Torus2` generated by `kleinGlide`. -/
instance instAddActionZMod2Torus2 : AddAction (ZMod 2) Torus2 where
  vadd a p := if a = 0 then p else kleinGlide p
  zero_vadd p := by
    change (if (0 : ZMod 2) = 0 then p else kleinGlide p) = p
    simp
  add_vadd a b p := by
    change (if a + b = 0 then p else kleinGlide p) =
      (if a = 0 then (if b = 0 then p else kleinGlide p)
       else kleinGlide (if b = 0 then p else kleinGlide p))
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one' a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one' b with rfl | rfl
    · simp
    · simp [h10]
    · simp [h10]
    · simp [h10, h11, kleinGlide_involutive p]

theorem klein_action_free (a : ZMod 2) (p : Torus2) (h : a +ᵥ p = p) : a = 0 := by
  fin_cases a
  · rfl
  · exfalso
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change (if (1 : ZMod 2) = 0 then p else kleinGlide p) = p at h
    simp [h10] at h
    exact kleinGlide_fixedPointFree p h

/-- Orbit equivalence relation of the `ZMod 2` glide action on `Torus2`. -/
def kleinSetoid : Setoid Torus2 where
  r q p := ∃ a : ZMod 2, a +ᵥ p = q
  iseqv :=
    { refl := fun p => ⟨0, zero_vadd (ZMod 2) p⟩
      symm := fun {q p} ⟨a, ha⟩ => ⟨-a, by rw [← ha, ← add_vadd, neg_add_cancel, zero_vadd]⟩
      trans := fun {r q p} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [add_vadd, hb, ha]⟩ }

/-- Unit-period Klein bottle realized as `Torus2 / (ZMod 2)`. -/
def KleinBottle : Type := Quotient kleinSetoid

def kleinProj : Torus2 → KleinBottle := Quotient.mk kleinSetoid

instance : Inhabited KleinBottle := ⟨kleinProj (0, 0)⟩

theorem klein_fiber_bijective (p : Torus2) :
    Function.Bijective (fun a : ZMod 2 =>
      (⟨a +ᵥ p, Quotient.sound ⟨a, rfl⟩⟩ : {q : Torus2 // kleinProj q = kleinProj p})) := by
  constructor
  · intro a b hab
    have heq : a +ᵥ p = b +ᵥ p := congrArg Subtype.val hab
    have h0 : (-b + a) +ᵥ p = p := by
      rw [add_vadd, heq, ← add_vadd, neg_add_cancel, zero_vadd]
    have hba : -b + a = 0 := klein_action_free (-b + a) p h0
    calc
      a = b + (-b + a) := by ring
      _ = b + 0 := by rw [hba]
      _ = b := add_zero b
  · rintro ⟨q, hq⟩
    obtain ⟨a, ha⟩ := Quotient.exact hq
    exact ⟨a, Subtype.ext ha⟩

/-- Explicit `2π`-scaling isomorphism `AddCircle 1 ≃+ AddCircle (2 * π)`. -/
private def addCircleOneEquivTwoPi : AddCircle (1 : ℝ) ≃+ AddCircle (2 * Real.pi) :=
  { toFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ))
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))).comp
        (AddMonoidHom.mulLeft (2 * Real.pi)))
      (by
        rintro x ⟨n, rfl⟩
        change (((2 * Real.pi) * (n • (1 : ℝ)) : ℝ) : MomentumCircle) = 0
        rw [zsmul_eq_mul, mul_one, mul_comm (2 * Real.pi) (n : ℝ), ← zsmul_eq_mul]
        exact (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mpr ⟨n, rfl⟩)
    invFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (2 * Real.pi))
      ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
        (AddMonoidHom.mulLeft (2 * Real.pi)⁻¹))
      (by
        rintro y ⟨n, rfl⟩
        change (((2 * Real.pi)⁻¹ * (n • (2 * Real.pi)) : ℝ) : AddCircle (1 : ℝ)) = 0
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        rw [zsmul_eq_mul, show (2 * Real.pi)⁻¹ * ((n : ℝ) * (2 * Real.pi)) = (n : ℝ) by
          field_simp [hpi]]
        exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩)
    left_inv := fun x => by
      refine QuotientAddGroup.induction_on x fun r => ?_
      change (((2 * Real.pi)⁻¹ * ((2 * Real.pi) * r) : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      congr 1
      field_simp [hpi]
    right_inv := fun y => by
      refine QuotientAddGroup.induction_on y fun r => ?_
      change (((2 * Real.pi) * ((2 * Real.pi)⁻¹ * r) : ℝ) : MomentumCircle) = (r : MomentumCircle)
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      congr 1
      field_simp [hpi]
    map_add' := fun x y => map_add _ x y }

/-- Explicit `2π`-scaling equivalence `Torus2 ≃ BrillouinTorus` intertwining `kleinGlide` and `torusGlide`. -/
def torus2EquivBrillouinTorus : Torus2 ≃ BrillouinTorus :=
  Equiv.prodCongr addCircleOneEquivTwoPi.toEquiv addCircleOneEquivTwoPi.toEquiv

theorem torus2EquivBrillouinTorus_glide (p : Torus2) :
    torus2EquivBrillouinTorus (kleinGlide p) = torusGlide (torus2EquivBrillouinTorus p) := by
  apply Prod.ext
  · change addCircleOneEquivTwoPi (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) =
      addCircleOneEquivTwoPi p.1 + (Real.pi : MomentumCircle)
    rw [map_add]
    congr 1
    dsimp [addCircleOneEquivTwoPi]
    change (((2 * Real.pi) * (1 / 2 : ℝ) : ℝ) : MomentumCircle) = (Real.pi : MomentumCircle)
    congr 1
    ring
  · change addCircleOneEquivTwoPi (-p.2) = -(addCircleOneEquivTwoPi p.2)
    exact map_neg addCircleOneEquivTwoPi p.2

/-- Explicit equivalence `KleinBottle ≃ KleinBrillouinQuotient` induced by `2π`-scaling. -/
def kleinBottleEquivKleinBrillouinQuotient : KleinBottle ≃ KleinBrillouinQuotient where
  toFun := Quotient.lift (fun p => quotientMap (torus2EquivBrillouinTorus p)) (by
    rintro q p ⟨a, rfl⟩
    rcases zmod2_eq_zero_or_one' a with rfl | rfl
    · rw [zero_vadd]
    · change quotientMap (torus2EquivBrillouinTorus (kleinGlide p)) = _
      rw [torus2EquivBrillouinTorus_glide, quotientMap_glide])
  invFun := Quotient.lift (fun k => kleinProj (torus2EquivBrillouinTorus.symm k)) (by
    intro k₁ k₂ hk
    rcases hk with rfl | hk
    · rfl
    · rw [hk]
      apply Quotient.sound
      refine ⟨1, ?_⟩
      change kleinGlide (torus2EquivBrillouinTorus.symm (torusGlide k₁)) =
        torus2EquivBrillouinTorus.symm k₁
      apply torus2EquivBrillouinTorus.injective
      rw [torus2EquivBrillouinTorus_glide, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        torusGlide_involutive])
  left_inv := fun q => by
    refine Quotient.inductionOn q fun p => ?_
    change kleinProj (torus2EquivBrillouinTorus.symm (torus2EquivBrillouinTorus p)) = kleinProj p
    rw [Equiv.symm_apply_apply]
  right_inv := fun q => by
    refine Quotient.inductionOn q fun k => ?_
    change quotientMap (torus2EquivBrillouinTorus (torus2EquivBrillouinTorus.symm k)) =
      quotientMap k
    rw [Equiv.apply_symm_apply]

theorem kleinBottleEquiv_proj (p : Torus2) :
    kleinBottleEquivKleinBrillouinQuotient (kleinProj p) =
      quotientMap (torus2EquivBrillouinTorus p) := rfl

end KleinCoverBridge

section Pro2OdometerSection

open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.PureMath.DyadicColimitProfiniteLimit

/-- Pro-2 odometer space `{0, 1}^ℕ` realized as `ℕ → ZMod 2` with the product topology. -/
abbrev Pro2Odometer : Type := ℕ → ZMod 2

/-- Bit-carry successor `x ↦ x + 1` on `Pro2Odometer`. -/
def odometerSucc (x : Pro2Odometer) : Pro2Odometer :=
  fun k => if (∀ j : Fin k, x j = 1) then x k + 1 else x k

/-- Bit-borrow predecessor `x ↦ x - 1` on `Pro2Odometer`. -/
def odometerPred (x : Pro2Odometer) : Pro2Odometer :=
  fun k => if (∀ j : Fin k, x j = 0) then x k - 1 else x k

private lemma odometerSucc_all_zero_iff (x : Pro2Odometer) (k : ℕ) :
    (∀ j : Fin k, odometerSucc x j = 0) ↔ ∀ j : Fin k, x j = 1 := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      constructor
      · intro h
        have hprev : ∀ j : Fin k, x j = 1 := ih.mp fun j => h j.castSucc
        have hk0 : odometerSucc x k = 0 := h (Fin.last k)
        dsimp [odometerSucc] at hk0
        split_ifs at hk0
        have hk1 : x k = 1 := by
          rcases zmod2_eq_zero_or_one' (x k) with hx0 | hx1
          · exfalso
            rw [hx0, zero_add] at hk0
            exact (by decide : (1 : ZMod 2) ≠ 0) hk0
          · exact hx1
        intro j
        cases j using Fin.lastCases with
        | last => exact hk1
        | cast j => exact hprev j
      · intro h j
        have hj_prev : ∀ i : Fin j.val, x i = 1 := fun i => h ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩
        dsimp [odometerSucc]
        split_ifs
        rw [h j]
        decide

private lemma odometerPred_all_one_iff (x : Pro2Odometer) (k : ℕ) :
    (∀ j : Fin k, odometerPred x j = 1) ↔ ∀ j : Fin k, x j = 0 := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      constructor
      · intro h
        have hprev : ∀ j : Fin k, x j = 0 := ih.mp fun j => h j.castSucc
        have hk1 : odometerPred x k = 1 := h (Fin.last k)
        dsimp [odometerPred] at hk1
        split_ifs at hk1
        have hk0 : x k = 0 := by
          rcases zmod2_eq_zero_or_one' (x k) with hx0 | hx1
          · exact hx0
          · exfalso
            rw [hx1, sub_self] at hk1
            exact (by decide : (0 : ZMod 2) ≠ 1) hk1
        intro j
        cases j using Fin.lastCases with
        | last => exact hk0
        | cast j => exact hprev j
      · intro h j
        have hj_prev : ∀ i : Fin j.val, x i = 0 := fun i => h ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩
        dsimp [odometerPred]
        split_ifs
        rw [h j]
        decide

theorem odometerSucc_left_inv (x : Pro2Odometer) : odometerPred (odometerSucc x) = x := by
  ext k
  dsimp [odometerPred]
  split_ifs with h0
  · have h1 := (odometerSucc_all_zero_iff x k).mp h0
    dsimp [odometerSucc]
    split_ifs
    ring
  · have nh1 : ¬ ∀ j : Fin k, x j = 1 := fun h => h0 ((odometerSucc_all_zero_iff x k).mpr h)
    dsimp [odometerSucc]
    split_ifs
    rfl

theorem odometerSucc_right_inv (x : Pro2Odometer) : odometerSucc (odometerPred x) = x := by
  ext k
  dsimp [odometerSucc]
  split_ifs with h1
  · have h0 := (odometerPred_all_one_iff x k).mp h1
    dsimp [odometerPred]
    split_ifs
    ring
  · have nh0 : ¬ ∀ j : Fin k, x j = 0 := fun h => h1 ((odometerPred_all_one_iff x k).mpr h)
    dsimp [odometerPred]
    split_ifs
    rfl

theorem continuous_odometerSucc : Continuous odometerSucc := by
  refine continuous_pi fun k => ?_
  have hfactor :
      (fun x : Pro2Odometer => odometerSucc x k) =
        (fun w : Fin (k + 1) → ZMod 2 =>
          if (∀ j : Fin k, w j.castSucc = 1) then w (Fin.last k) + 1 else w (Fin.last k)) ∘
          (fun x (i : Fin (k + 1)) => x i.val) := rfl
  rw [hfactor]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply i.val)

theorem continuous_odometerPred : Continuous odometerPred := by
  refine continuous_pi fun k => ?_
  have hfactor :
      (fun x : Pro2Odometer => odometerPred x k) =
        (fun w : Fin (k + 1) → ZMod 2 =>
          if (∀ j : Fin k, w j.castSucc = 0) then w (Fin.last k) - 1 else w (Fin.last k)) ∘
          (fun x (i : Fin (k + 1)) => x i.val) := rfl
  rw [hfactor]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply i.val)

/-- Self-homeomorphism `x ↦ x + 1` of the pro-2 odometer `{0, 1}^ℕ`. -/
def odometerSuccHomeo : Pro2Odometer ≃ₜ Pro2Odometer where
  toFun := odometerSucc
  invFun := odometerPred
  left_inv := odometerSucc_left_inv
  right_inv := odometerSucc_right_inv
  continuous_toFun := continuous_odometerSucc
  continuous_invFun := continuous_odometerPred

/-- Homeomorphism identifying `Pro2Odometer = ℕ → ZMod 2` with `CantorBoundary = ℕ → Bool`. -/
def pro2OdometerHomeoCantorBoundary : Pro2Odometer ≃ₜ CantorBoundary where
  toFun x k := decide (x k = 1)
  invFun b k := if b k then 1 else 0
  left_inv x := by
    ext k
    rcases zmod2_eq_zero_or_one' (x k) with h0 | h1
    · simp [h0]
    · simp [h1]
  right_inv b := by
    ext k
    by_cases hb : b k <;> simp [hb]
  continuous_toFun := continuous_pi fun k => by
    let g : ZMod 2 → Bool := fun z => decide (z = 1)
    change Continuous (g ∘ fun x : Pro2Odometer => x k)
    exact continuous_of_discreteTopology.comp (continuous_apply k)
  continuous_invFun := continuous_pi fun k => by
    let f : Bool → ZMod 2 := fun b => if b then 1 else 0
    change Continuous (f ∘ fun p : CantorBoundary => p k)
    exact continuous_of_discreteTopology.comp (continuous_apply k)

/-- Homeomorphism `Pro2Odometer ≃ₜ TwoAdicSequence` (`varprojlim_b ℤ/2^bℤ`). -/
def pro2OdometerHomeoTwoAdicSequence : Pro2Odometer ≃ₜ TwoAdicSequence :=
  pro2OdometerHomeoCantorBoundary.trans cantorBoundaryHomeoTwoAdicSequence

/-- Stage-`b` finite-truncation projection `Pro2Odometer → ZMod (2 ^ b)`. -/
def pro2Trunc (b : ℕ) (x : Pro2Odometer) : ZMod (2 ^ b) :=
  (cantorPrefixNat b (pro2OdometerHomeoCantorBoundary x) : ZMod (2 ^ b))

private lemma pro2OdometerHomeoCantorBoundary_succ (x : Pro2Odometer) :
    pro2OdometerHomeoCantorBoundary (odometerSucc x) =
      cantorCarryOdometer (pro2OdometerHomeoCantorBoundary x) := by
  ext k
  have heq : (∀ j : Fin k, x j = 1) ↔
      (∀ j : Fin k, pro2OdometerHomeoCantorBoundary x j = true) := by
    constructor <;> intro h j
    · dsimp [pro2OdometerHomeoCantorBoundary]
      simp [h j]
    · have hj := h j
      dsimp [pro2OdometerHomeoCantorBoundary] at hj
      simpa using hj
  by_cases h1 : ∀ j : Fin k, x j = 1
  · have h2 : ∀ j : Fin k, pro2OdometerHomeoCantorBoundary x j = true := fun j => heq.mp h1 j
    have hlhs : odometerSucc x k = x k + 1 := by
      dsimp [odometerSucc]
      split_ifs
      rfl
    have hrhs : cantorCarryOdometer (pro2OdometerHomeoCantorBoundary x) k =
        !(pro2OdometerHomeoCantorBoundary x k) := by
      dsimp [cantorCarryOdometer]
      split_ifs
      rfl
    change decide (odometerSucc x k = 1) =
      cantorCarryOdometer (pro2OdometerHomeoCantorBoundary x) k
    rw [hrhs]
    simp only [hlhs, pro2OdometerHomeoCantorBoundary]
    rcases zmod2_eq_zero_or_one' (x k) with hx0 | hx1
    · simp [hx0]
    · simp [hx1]
  · have h2 : ¬ ∀ j : Fin k, pro2OdometerHomeoCantorBoundary x j = true := fun h => h1 (heq.mpr h)
    have hlhs : odometerSucc x k = x k := by
      dsimp [odometerSucc]
      split_ifs
      rfl
    have hrhs : cantorCarryOdometer (pro2OdometerHomeoCantorBoundary x) k =
        pro2OdometerHomeoCantorBoundary x k := by
      dsimp [cantorCarryOdometer]
      split_ifs
      rfl
    change decide (odometerSucc x k = 1) =
      cantorCarryOdometer (pro2OdometerHomeoCantorBoundary x) k
    rw [hrhs]
    simp only [hlhs, pro2OdometerHomeoCantorBoundary]
    rfl

/-- Stage-`b` compatibility of `odometerSucc` with `ColimitLimitLatticeBridge.odometerStep`,
`odometerStepTwoAdic`, and `odometerStepProfinite`. -/
theorem pro2Trunc_odometerSucc (b : ℕ) (x : Pro2Odometer) (z : ProfiniteIntegers) :
    pro2Trunc b (odometerSucc x) = odometerStep b (pro2Trunc b x) ∧
      pro2OdometerHomeoTwoAdicSequence (odometerSucc x) =
        odometerStepTwoAdic (pro2OdometerHomeoTwoAdicSequence x) ∧
      profiniteToTwoAdic (odometerStepProfinite z) =
        odometerStepTwoAdic (profiniteToTwoAdic z) := by
  have h2 := cantor_odometer_intertwines_two_adic (pro2OdometerHomeoCantorBoundary x)
  rw [← pro2OdometerHomeoCantorBoundary_succ] at h2
  have htrunc := congrArg (PrimePowerLimit.proj 2 b) h2
  rw [odometer_step_two_adic_proj] at htrunc
  exact ⟨htrunc, h2, odometer_step_two_adic_profinite_compat z⟩

end Pro2OdometerSection

end

end Face4FrobeniusCoveringGalois

/-! ## Section 5: Trap T16 Noncommutativity Witnesses -/

section TrapT16Witnesses

open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock
open InfoGeometry.PureMath.MajoranaPolynomialGalois
open InfoGeometry.Nuclear.ChiralDrazinBridge
open KleinBrillouinBase
open InfoGeometry.Topology.KleinRealOperatorDescent

theorem mat2_real_noncomm_t16 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℝ), 1; 0, 0], !![(0 : ℝ), 0; 1, 0], fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem mat2_complex_noncomm_t16 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℂ), 1; 0, 0], !![(0 : ℂ), 0; 1, 0], fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem mat2_zmod2_noncomm_t16 :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A * B ≠ B * A := by
  refine ⟨!![(0 : ZMod 2), 1; 0, 0], !![(0 : ZMod 2), 0; 1, 0], fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem mat3_real_noncomm_t16 :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  mat3_real_not_commute

theorem mat4_real_noncomm_t16 :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  mat4_real_noncomm

theorem mat4_complex_noncomm_t16 :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  refine ⟨Matrix.of (fun i j : Fin 4 => if i = 0 ∧ j = 1 then (1 : ℂ) else 0),
    Matrix.of (fun i j : Fin 4 => if i = 1 ∧ j = 0 then (1 : ℂ) else 0), fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_four] at h00

theorem mat8_real_noncomm_t16 :
    ∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A :=
  ⟨tacWitnessMat, tacWitnessSwap, tacWitnessMat_noncomm⟩

theorem pnatShiftOp_noncomm_t16 :
    ∃ A B : PNatShiftOp, A * B ≠ B * A :=
  ⟨bostConnesHeckeWitness.e (1 / 2), bostConnesHeckeWitness.mu 2,
    bost_connes_hecke_witness_noncomm⟩

theorem endV_noncomm_t16 :
    ∃ A B : Module.End ℝ (Fin 2 → ℝ), A * B ≠ B * A := by
  let A : Module.End ℝ (Fin 2 → ℝ) := Matrix.toLin' !![(0 : ℝ), 1; 0, 0]
  let B : Module.End ℝ (Fin 2 → ℝ) := Matrix.toLin' !![(0 : ℝ), 0; 1, 0]
  refine ⟨A, B, fun h => ?_⟩
  have h0 := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![1, 0] 0) h
  norm_num [A, B, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

theorem endBrillouin_noncomm_t16 :
    ∃ A B : Module.End ℝ (BrillouinTorus → ℝ), A * B ≠ B * A := by
  let mulZero : Module.End ℝ (BrillouinTorus → ℝ) :=
    { toFun := fun f k => if k = 0 then f 0 else 0
      map_add' := fun f g => by
        ext k
        by_cases hk : k = 0 <;> simp [hk]
      map_smul' := fun c f => by
        ext k
        by_cases hk : k = 0 <;> simp [hk] }
  refine ⟨glidePullback, mulZero, fun h => ?_⟩
  let constOne : BrillouinTorus → ℝ := fun _ => 1
  have hval := congrArg (fun T : Module.End ℝ (BrillouinTorus → ℝ) => T constOne 0) h
  change glidePullback (mulZero constOne) 0 = mulZero (glidePullback constOne) 0 at hval
  simp only [glidePullback, LinearMap.coe_mk, AddHom.coe_mk, mulZero, constOne,
    ↓reduceIte] at hval
  have hne : torusGlide (0 : BrillouinTorus) ≠ 0 := torusGlide_ne_self 0
  simp [hne] at hval

end TrapT16Witnesses

end MathArchetypes.GaloisDrazinPicardVessiot
