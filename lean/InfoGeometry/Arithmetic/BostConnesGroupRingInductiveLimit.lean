/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.PNat.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic
import InfoGeometry.Canonical.SouriauBostConnesKMSAndTraceIdeal
import InfoGeometry.Arithmetic.BostConnesEulerProductKMSClassification
import InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit
import InfoGeometry.Arithmetic.PrimeCyclotomicGaloisTower

/-!
# Bost–Connes Finite-Stage Group-Ring Inductive Limit, Galois Action, and KMS Phase Stratification

Establishes the finite-stage group-ring inductive limit underlying the Bost–Connes system and
connects it with the profinite cyclotomic Galois action and KMS equilibrium phase transitions:

1. **Divisibility-Directed Group Embeddings (`ZMod m →+ ZMod n` and `ZMod m →+ ℚ/ℤ`)**:
   - `zmodEmbed` (`[a]_m ↦ [(n / m) * a]_n`) with injectivity, identity, and composition laws.
   - `zmodToQModZ` (`[a]_m ↦ [a / m] ∈ ℚ/ℤ`) with injectivity and transition compatibility.
2. **Inductive Limit of Finite-Stage Group Rings**:
   - `BCGroupRingStage m := AddMonoidAlgebra ℂ (ZMod m)` over `DivisibilityIndex` (`IsDirectedOrder`),
     injective ring transitions `bcGroupRingEmbed`, `BCGroupRingColimit := Ring.DirectLimit ...`,
     injective stage inclusions `bcGroupRingStageIncl`, and explicit ring isomorphism
     `bcGroupRingColimitEquivQModZ : BCGroupRingColimit ≃+* AddMonoidAlgebra ℂ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))`.
3. **Profinite Galois Action & Arbitrary-Conductor Cyclotomic Compatibility**:
   - `profiniteUnitsActQModZ : ProfiniteUnits →* AddAut QModZ`, lifted group-ring automorphism
     `profiniteUnitsGroupRingAut : ProfiniteUnits →* RingAut (AddMonoidAlgebra ℂ QModZ)`,
     and compatibility with `IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ)` for all `n : ℕ+`.
4. **Group-Ring Hecke KMS Functionals & Phase Stratification (`β > 1`, `β = 1`, `β ≤ 1`)**:
   - `IsGroupRingHeckeKMS β φ` via rational representatives `r : ℚ` mapped through `QuotientAddGroup.mk`.
   - Constructive extremal functionals `bcKMSGroupRingFunctional β hβ χ` for `β > 1` satisfying
     `IsGroupRingHeckeKMS`, Galois equivariance, and strict separation of distinct `χ ∈ ProfiniteUnits`.
   - Critical `β = 1` primitive `p`-th root sum collapse (`kms_groupRing_critical_collapse`),
     symmetric `β = 1` witness (`bcHighTempGroupRingFunctional`), and `β ≤ 1` divergence.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.BostConnesGroupRingInductiveLimit

open scoped BigOperators
open InfoGeometry.Canonical.SouriauBostConnesTransition
open InfoGeometry.Canonical.SouriauBostConnesKMSAndTraceIdeal
open InfoGeometry.Arithmetic.BostConnesEulerProductKMSClassification
open InfoGeometry.Arithmetic.ProfiniteCyclotomicUnitLimit

/-! ## 1. Divisibility Embeddings `ZMod m ↪ ZMod n` and `ZMod m ↪ ℚ/ℤ` -/

/-- Additive torsion quotient `ℚ / ℤ`. -/
abbrev QModZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

local instance (m : ℕ+) : NeZero (m : ℕ) := ⟨m.ne_zero⟩

local instance (m : ℕ+) : NeZero ((m : ℕ) : ℚ) := ⟨by exact_mod_cast m.ne_zero⟩

local instance (n : ℕ+) : IsCyclotomicExtension {(n : ℕ)} ℚ (CyclotomicField (n : ℕ) ℚ) :=
  CyclotomicField.isCyclotomicExtension (n : ℕ) ℚ

private def ratDen (r : ℚ) : ℕ+ := ⟨r.den, r.den_pos⟩

private lemma ratDen_coe (r : ℚ) : ((ratDen r : ℕ+) : ℕ) = r.den := rfl

/-- Canonical injective additive embedding `ZMod m →+ ZMod n` sending `[a]_m ↦ [(n / m) * a]_n`
for `m ∣ n`. -/
def zmodEmbed {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) : ZMod m →+ ZMod n :=
  ZMod.lift (m : ℕ)
    ⟨(Int.castAddHom (ZMod n)).comp (AddMonoidHom.mulLeft (((n : ℕ) / (m : ℕ) : ℕ) : ℤ)), by
      have hm_mul : ((n : ℕ) / (m : ℕ)) * (m : ℕ) = (n : ℕ) := Nat.div_mul_cancel h
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
        Int.coe_castAddHom]
      norm_cast
      rw [hm_mul, ZMod.natCast_self]⟩

@[simp]
theorem zmodEmbed_coe {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) (a : ℤ) :
    zmodEmbed h (a : ZMod m) = ((((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * a : ZMod n) := by
  simp [zmodEmbed]

/-- `zmodEmbed` is injective for every `m ∣ n`. -/
theorem zmodEmbed_injective {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) :
    Function.Injective (zmodEmbed h) := by
  rw [zmodEmbed, ZMod.lift_injective]
  intro a ha
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mulLeft,
    Int.coe_castAddHom] at ha
  have hdvd_n : (n : ℤ) ∣ (((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (n : ℕ)).mp ha
  have hnm_pos : 0 < (n : ℕ) / (m : ℕ) := Nat.div_pos (Nat.le_of_dvd n.pos h) m.pos
  have hnm_ne : (((n : ℕ) / (m : ℕ) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hnm_pos.ne'
  have hm_mul : (((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * (m : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel h
  rw [← hm_mul] at hdvd_n
  have hdvd_m : (m : ℤ) ∣ a := (mul_dvd_mul_iff_left hnm_ne).mp hdvd_n
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (m : ℕ)).mpr hdvd_m

@[simp]
theorem zmodEmbed_self (m : ℕ+) :
    zmodEmbed (dvd_refl (m : ℕ)) = AddMonoidHom.id (ZMod m) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  simp [Nat.div_self m.pos]

theorem zmodEmbed_comp {m n k : ℕ+} (hmn : (m : ℕ) ∣ (n : ℕ)) (hnk : (n : ℕ) ∣ (k : ℕ)) :
    (zmodEmbed hnk).comp (zmodEmbed hmn) = zmodEmbed (dvd_trans hmn hnk) := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, zmodEmbed_coe]
  have hmul : ((k : ℕ) / (n : ℕ)) * ((n : ℕ) / (m : ℕ)) = (k : ℕ) / (m : ℕ) :=
    Nat.div_mul_div hnk hmn
  rw [← Int.cast_mul, zmodEmbed_coe, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    ← mul_assoc, ← Nat.cast_mul, hmul, Int.cast_natCast]

/-- Canonical embedding `ZMod m →+ ℚ/ℤ` sending `[a]_m ↦ [a / m]`. -/
def zmodToQModZ (m : ℕ+) : ZMod m →+ QModZ :=
  ZMod.lift (m : ℕ)
    ⟨{ toFun := fun a : ℤ => QuotientAddGroup.mk ((a : ℚ) / (m : ℚ))
       map_zero' := by simp
       map_add' := fun a b => by
         have hq : ((a + b : ℤ) : ℚ) / (m : ℚ) = (a : ℚ) / (m : ℚ) + (b : ℚ) / (m : ℚ) := by
           push_cast; ring
         rw [hq, QuotientAddGroup.mk_add] }, by
      have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
      change QuotientAddGroup.mk (((m : ℕ) : ℚ) / (m : ℚ)) = 0
      rw [div_self hm_ne]
      exact (QuotientAddGroup.eq_zero_iff (1 : ℚ)).mpr (AddSubgroup.mem_zmultiples (1 : ℚ))⟩

@[simp]
theorem zmodToQModZ_coe (m : ℕ+) (a : ℤ) :
    zmodToQModZ m (a : ZMod m) = QuotientAddGroup.mk ((a : ℚ) / (m : ℚ)) := by
  simp [zmodToQModZ]

/-- `zmodToQModZ` is injective for every `m : ℕ+`. -/
theorem zmodToQModZ_injective (m : ℕ+) : Function.Injective (zmodToQModZ m) := by
  rw [zmodToQModZ, ZMod.lift_injective]
  intro a ha
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at ha
  rw [QuotientAddGroup.eq_zero_iff] at ha
  rcases ha with ⟨t, ht⟩
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
  have h1 : (t : ℚ) * (m : ℚ) = (a : ℚ) := by
    have ht' : (t : ℚ) = (a : ℚ) / (m : ℚ) := by simpa using ht
    field_simp [hm_ne] at ht'
    linarith
  have h1_int : t * (m : ℤ) = a := by exact_mod_cast h1
  have hdvd : (m : ℤ) ∣ a := ⟨t, by linarith⟩
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (m : ℕ)).mpr hdvd

@[simp]
theorem zmodToQModZ_comp_zmodEmbed {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) :
    (zmodToQModZ n).comp (zmodEmbed h) = zmodToQModZ m := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hdiv : (((n : ℕ) / (m : ℕ) : ℕ) : ℚ) * (m : ℚ) = (n : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel h
  have hq : (((((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * a : ℤ) : ℚ) / (n : ℚ) = (a : ℚ) / (m : ℚ) := by
    rw [Int.cast_mul, Int.cast_natCast, div_eq_div_iff hn_ne hm_ne]
    calc
      (((n : ℕ) / (m : ℕ) : ℕ) : ℚ) * (a : ℚ) * (m : ℚ)
          = (a : ℚ) * ((((n : ℕ) / (m : ℕ) : ℕ) : ℚ) * (m : ℚ)) := by ring
      _ = (a : ℚ) * (n : ℚ) := by rw [hdiv]
  rw [AddMonoidHom.coe_comp, Function.comp_apply, zmodEmbed_coe, ← Int.cast_mul,
    zmodToQModZ_coe, zmodToQModZ_coe, hq]

theorem qModZ_eq_zmodToQModZ_rat (r : ℚ) :
    QuotientAddGroup.mk r = zmodToQModZ (ratDen r) (r.num : ZMod (ratDen r)) := by
  rw [zmodToQModZ_coe]
  congr 1
  rw [ratDen_coe]
  exact (Rat.num_div_den r).symm

/-! ## 2. Inductive Limit of Finite-Stage Group Rings `varinjlim ℂ[ℤ/nℤ] ≃+* ℂ[ℚ/ℤ]` -/

instance : IsDirected DivisibilityIndex (· ≤ ·) where
  directed a b :=
    ⟨⟨a.value * b.value⟩,
      ⟨(b.value : ℕ), by simp [PNat.mul_coe]⟩,
      ⟨(a.value : ℕ), by simp [PNat.mul_coe, mul_comm]⟩⟩

instance : Nonempty DivisibilityIndex := divisibilityIndex_nonempty

/-- Finite-stage group algebra `ℂ[ℤ/mℤ]`. -/
abbrev BCGroupRingStage (m : ℕ+) : Type := AddMonoidAlgebra ℂ (ZMod m)

/-- Injective transition ring homomorphism `ℂ[ℤ/mℤ] →+* ℂ[ℤ/nℤ]` induced by `zmodEmbed`. -/
def bcGroupRingEmbed {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) :
    BCGroupRingStage m →+* BCGroupRingStage n :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (zmodEmbed h)

@[simp]
theorem bcGroupRingEmbed_single {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) (a : ZMod m) (c : ℂ) :
    bcGroupRingEmbed h (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single (zmodEmbed h a) c := by
  simp [bcGroupRingEmbed]

theorem bcGroupRingEmbed_injective {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) :
    Function.Injective (bcGroupRingEmbed h) := by
  intro x y hxy
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.mapDomain_injective (zmodEmbed_injective h)
  exact congrArg AddMonoidAlgebra.coeff hxy

@[simp]
theorem bcGroupRingEmbed_self (m : ℕ+) :
    bcGroupRingEmbed (dvd_refl (m : ℕ)) = RingHom.id (BCGroupRingStage m) := by
  unfold bcGroupRingEmbed
  rw [zmodEmbed_self, AddMonoidAlgebra.mapDomainRingHom_id]

theorem bcGroupRingEmbed_comp {m n k : ℕ+}
    (hmn : (m : ℕ) ∣ (n : ℕ)) (hnk : (n : ℕ) ∣ (k : ℕ)) :
    (bcGroupRingEmbed hnk).comp (bcGroupRingEmbed hmn) =
      bcGroupRingEmbed (dvd_trans hmn hnk) := by
  unfold bcGroupRingEmbed
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp, zmodEmbed_comp]

instance bcGroupRingDirectedSystem :
    DirectedSystem (fun i : DivisibilityIndex => BCGroupRingStage i.value)
      (fun _ _ h => bcGroupRingEmbed h) where
  map_self i x := DFunLike.congr_fun (bcGroupRingEmbed_self i.value) x
  map_map {_ _ _} hij hjk x := DFunLike.congr_fun (bcGroupRingEmbed_comp hij hjk) x

/-- Inductive colimit `varinjlim_{n ∈ ℕ⁺} ℂ[ℤ/nℤ]`. -/
abbrev BCGroupRingColimit : Type :=
  Ring.DirectLimit (fun i : DivisibilityIndex => BCGroupRingStage i.value)
    (fun _ _ h => bcGroupRingEmbed h)

/-- Canonical stage inclusion `ℂ[ℤ/mℤ] →+* BCGroupRingColimit`. -/
def bcGroupRingStageIncl (m : ℕ+) : BCGroupRingStage m →+* BCGroupRingColimit :=
  Ring.DirectLimit.of (fun i : DivisibilityIndex => BCGroupRingStage i.value)
    (fun _ _ h => bcGroupRingEmbed h) ⟨m⟩

private lemma bcGroupRingStageIncl_embed {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ))
    (x : BCGroupRingStage m) :
    bcGroupRingStageIncl n (bcGroupRingEmbed h x) = bcGroupRingStageIncl m x :=
  @Ring.DirectLimit.of_f DivisibilityIndex _ (fun i => BCGroupRingStage i.value) _
    (fun _ _ hij => bcGroupRingEmbed hij) ⟨m⟩ ⟨n⟩ h x

private lemma bcGroupRingStageIncl_single_eq_of_zmodToQModZ_eq
    {m n : ℕ+} {a : ZMod m} {b : ZMod n}
    (hab : zmodToQModZ m a = zmodToQModZ n b) (c : ℂ) :
    bcGroupRingStageIncl m (AddMonoidAlgebra.single a c) =
      bcGroupRingStageIncl n (AddMonoidAlgebra.single b c) := by
  let k : ℕ+ := m * n
  have hmk : (m : ℕ) ∣ (k : ℕ) := ⟨(n : ℕ), by simp [k, PNat.mul_coe]⟩
  have hnk : (n : ℕ) ∣ (k : ℕ) := ⟨(m : ℕ), by simp [k, PNat.mul_coe, mul_comm]⟩
  have hab_k : zmodToQModZ k (zmodEmbed hmk a) = zmodToQModZ k (zmodEmbed hnk b) := by
    calc
      zmodToQModZ k (zmodEmbed hmk a) = zmodToQModZ m a := by
        rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed]
      _ = zmodToQModZ n b := hab
      _ = zmodToQModZ k (zmodEmbed hnk b) := by
        rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed]
  have heq_k : zmodEmbed hmk a = zmodEmbed hnk b := zmodToQModZ_injective k hab_k
  have hm_eq :
      bcGroupRingStageIncl m (AddMonoidAlgebra.single a c) =
        bcGroupRingStageIncl k (AddMonoidAlgebra.single (zmodEmbed hmk a) c) := by
    rw [← bcGroupRingStageIncl_embed hmk, bcGroupRingEmbed_single]
  have hn_eq :
      bcGroupRingStageIncl n (AddMonoidAlgebra.single b c) =
        bcGroupRingStageIncl k (AddMonoidAlgebra.single (zmodEmbed hnk b) c) := by
    rw [← bcGroupRingStageIncl_embed hnk, bcGroupRingEmbed_single]
  rw [hm_eq, hn_eq, heq_k]

private def qModZHomToColimit : Multiplicative QModZ →* BCGroupRingColimit where
  toFun x :=
    let r := Quotient.out (Multiplicative.toAdd x)
    bcGroupRingStageIncl (ratDen r) (AddMonoidAlgebra.single (r.num : ZMod (ratDen r)) 1)
  map_one' := by
    let r := Quotient.out (0 : QModZ)
    have hr : zmodToQModZ (ratDen r) (r.num : ZMod (ratDen r)) = zmodToQModZ (1 : ℕ+) (0 : ZMod (1 : ℕ+)) := by
      rw [← qModZ_eq_zmodToQModZ_rat r, map_zero]
      exact Quotient.out_eq (0 : QModZ)
    change bcGroupRingStageIncl (ratDen r)
      (AddMonoidAlgebra.single (r.num : ZMod (ratDen r)) 1) = 1
    rw [bcGroupRingStageIncl_single_eq_of_zmodToQModZ_eq hr (1 : ℂ)]
    change bcGroupRingStageIncl 1 (1 : BCGroupRingStage 1) = 1
    exact map_one _
  map_mul' x y := by
    let rx := Quotient.out (Multiplicative.toAdd x)
    let ry := Quotient.out (Multiplicative.toAdd y)
    let rxy := Quotient.out (Multiplicative.toAdd (x * y))
    let dx : ℕ+ := ratDen rx
    let dy : ℕ+ := ratDen ry
    let dxy : ℕ+ := ratDen rxy
    let m : ℕ+ := dx * dy
    have hx_m : (dx : ℕ) ∣ (m : ℕ) := ⟨(dy : ℕ), by simp [m, PNat.mul_coe]⟩
    have hy_m : (dy : ℕ) ∣ (m : ℕ) := ⟨(dx : ℕ), by simp [m, PNat.mul_coe, mul_comm]⟩
    let ax : ZMod m := zmodEmbed hx_m (rx.num : ZMod dx)
    let ay : ZMod m := zmodEmbed hy_m (ry.num : ZMod dy)
    have hsum_qmodz : zmodToQModZ dxy (rxy.num : ZMod dxy) = zmodToQModZ m (ax + ay) := by
      have h1 : zmodToQModZ dxy (rxy.num : ZMod dxy) =
          Multiplicative.toAdd x + Multiplicative.toAdd y := by
        rw [← qModZ_eq_zmodToQModZ_rat rxy]
        exact Quotient.out_eq (Multiplicative.toAdd (x * y))
      have hx_eq : zmodToQModZ m ax = Multiplicative.toAdd x := by
        change zmodToQModZ m (zmodEmbed hx_m (rx.num : ZMod dx)) = _
        rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed, ← qModZ_eq_zmodToQModZ_rat rx]
        exact Quotient.out_eq (Multiplicative.toAdd x)
      have hy_eq : zmodToQModZ m ay = Multiplicative.toAdd y := by
        change zmodToQModZ m (zmodEmbed hy_m (ry.num : ZMod dy)) = _
        rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed, ← qModZ_eq_zmodToQModZ_rat ry]
        exact Quotient.out_eq (Multiplicative.toAdd y)
      rw [h1, map_add, hx_eq, hy_eq]
    have h_lhs :
        bcGroupRingStageIncl dxy (AddMonoidAlgebra.single (rxy.num : ZMod dxy) 1) =
          bcGroupRingStageIncl m (AddMonoidAlgebra.single (ax + ay) 1) :=
      bcGroupRingStageIncl_single_eq_of_zmodToQModZ_eq hsum_qmodz 1
    have h_x :
        bcGroupRingStageIncl dx (AddMonoidAlgebra.single (rx.num : ZMod dx) 1) =
          bcGroupRingStageIncl m (AddMonoidAlgebra.single ax 1) := by
      rw [← bcGroupRingStageIncl_embed hx_m, bcGroupRingEmbed_single]
    have h_y :
        bcGroupRingStageIncl dy (AddMonoidAlgebra.single (ry.num : ZMod dy) 1) =
          bcGroupRingStageIncl m (AddMonoidAlgebra.single ay 1) := by
      rw [← bcGroupRingStageIncl_embed hy_m, bcGroupRingEmbed_single]
    change bcGroupRingStageIncl dxy (AddMonoidAlgebra.single (rxy.num : ZMod dxy) 1) =
      bcGroupRingStageIncl dx (AddMonoidAlgebra.single (rx.num : ZMod dx) 1) *
        bcGroupRingStageIncl dy (AddMonoidAlgebra.single (ry.num : ZMod dy) 1)
    rw [h_lhs, h_x, h_y, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]

private lemma qModZHomToColimit_zmodToQModZ (m : ℕ+) (a : ZMod m) :
    qModZHomToColimit (Multiplicative.ofAdd (zmodToQModZ m a)) =
      bcGroupRingStageIncl m (AddMonoidAlgebra.single a 1) := by
  let r := Quotient.out (zmodToQModZ m a)
  have hr : zmodToQModZ (ratDen r) (r.num : ZMod (ratDen r)) = zmodToQModZ m a := by
    rw [← qModZ_eq_zmodToQModZ_rat r]
    exact Quotient.out_eq (zmodToQModZ m a)
  exact bcGroupRingStageIncl_single_eq_of_zmodToQModZ_eq hr 1

private def colimitToQModZ : BCGroupRingColimit →+* AddMonoidAlgebra ℂ QModZ :=
  Ring.DirectLimit.lift (fun i : DivisibilityIndex => BCGroupRingStage i.value)
    (fun _ _ h => bcGroupRingEmbed h) (AddMonoidAlgebra ℂ QModZ)
    (fun i => AddMonoidAlgebra.mapDomainRingHom ℂ (zmodToQModZ i.value))
    (fun i j hij x => by
      change AddMonoidAlgebra.mapDomainRingHom ℂ (zmodToQModZ j.value)
          (bcGroupRingEmbed hij x) =
        AddMonoidAlgebra.mapDomainRingHom ℂ (zmodToQModZ i.value) x
      unfold bcGroupRingEmbed
      rw [← RingHom.comp_apply, ← AddMonoidAlgebra.mapDomainRingHom_comp,
        zmodToQModZ_comp_zmodEmbed])

private def qModZToColimit : AddMonoidAlgebra ℂ QModZ →+* BCGroupRingColimit :=
  AddMonoidAlgebra.liftNCRingHom
    ((bcGroupRingStageIncl 1).comp (AddMonoidAlgebra.singleZeroRingHom : ℂ →+* BCGroupRingStage 1))
    qModZHomToColimit
    (fun _ _ => Commute.all _ _)

private lemma qModZToColimit_single (γ : QModZ) (c : ℂ) :
    qModZToColimit (AddMonoidAlgebra.single γ c) =
      bcGroupRingStageIncl 1 (AddMonoidAlgebra.single 0 c) *
        qModZHomToColimit (Multiplicative.ofAdd γ) :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ γ c

/-- Explicit ring isomorphism `varinjlim_{n ∈ ℕ⁺} ℂ[ℤ/nℤ] ≃+* ℂ[ℚ/ℤ]`. -/
def bcGroupRingColimitEquivQModZ :
    BCGroupRingColimit ≃+* AddMonoidAlgebra ℂ QModZ :=
  RingEquiv.ofRingHom colimitToQModZ qModZToColimit
    (by
      apply AddMonoidAlgebra.ringHom_ext
      · intro c
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
        rw [qModZToColimit_single, ofAdd_zero, map_one, mul_one]
        change colimitToQModZ (bcGroupRingStageIncl 1 (AddMonoidAlgebra.single 0 c)) =
          AddMonoidAlgebra.single 0 c
        unfold colimitToQModZ bcGroupRingStageIncl
        rw [Ring.DirectLimit.lift_of, AddMonoidAlgebra.mapDomainRingHom_apply,
          AddMonoidAlgebra.mapDomain_single, map_zero]
      · intro γ
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
        rw [qModZToColimit_single]
        have hone : bcGroupRingStageIncl 1 (AddMonoidAlgebra.single 0 (1 : ℂ)) = 1 := map_one _
        rw [hone, one_mul]
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective γ
        rw [qModZ_eq_zmodToQModZ_rat r, qModZHomToColimit_zmodToQModZ]
        unfold colimitToQModZ bcGroupRingStageIncl
        rw [Ring.DirectLimit.lift_of]
        simp)
    (by
      apply Ring.DirectLimit.hom_ext
      intro i
      apply AddMonoidAlgebra.ringHom_ext
      · intro c
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, colimitToQModZ]
        rw [Ring.DirectLimit.lift_of]
        simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
          map_zero]
        rw [qModZToColimit_single, ofAdd_zero, map_one, mul_one]
        have h1 : ((1 : ℕ+) : ℕ) ∣ (i.value : ℕ) := one_dvd _
        change bcGroupRingStageIncl 1 (AddMonoidAlgebra.single 0 c) =
          Ring.DirectLimit.of _ _ i (AddMonoidAlgebra.single 0 c)
        rw [← bcGroupRingStageIncl_embed h1, bcGroupRingEmbed_single, map_zero]
        cases i
        rfl
      · intro a
        simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, colimitToQModZ]
        rw [Ring.DirectLimit.lift_of]
        simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
        rw [qModZToColimit_single]
        have hone : bcGroupRingStageIncl 1 (AddMonoidAlgebra.single 0 (1 : ℂ)) = 1 := map_one _
        rw [hone, one_mul, qModZHomToColimit_zmodToQModZ]
        rfl)

theorem bcGroupRingStageIncl_injective (m : ℕ+) :
    Function.Injective (bcGroupRingStageIncl m) := by
  intro x y hxy
  have h1 := congrArg colimitToQModZ hxy
  have hcol : ∀ z : BCGroupRingStage m,
      colimitToQModZ (bcGroupRingStageIncl m z) =
        AddMonoidAlgebra.mapDomainRingHom ℂ (zmodToQModZ m) z := by
    intro z
    unfold colimitToQModZ bcGroupRingStageIncl
    rw [Ring.DirectLimit.lift_of]
  rw [hcol x, hcol y] at h1
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.mapDomain_injective (zmodToQModZ_injective m)
  exact congrArg AddMonoidAlgebra.coeff h1

@[simp]
theorem bcGroupRingColimitEquivQModZ_stage_single (m : ℕ+) (a : ZMod m) (c : ℂ) :
    bcGroupRingColimitEquivQModZ (bcGroupRingStageIncl m (AddMonoidAlgebra.single a c)) =
      AddMonoidAlgebra.single (zmodToQModZ m a) c := by
  change colimitToQModZ (bcGroupRingStageIncl m (AddMonoidAlgebra.single a c)) = _
  unfold colimitToQModZ bcGroupRingStageIncl
  rw [Ring.DirectLimit.lift_of]
  simp

@[simp]
theorem bcGroupRingColimitEquivQModZ_symm_single (m : ℕ+) (a : ZMod m) (c : ℂ) :
    bcGroupRingColimitEquivQModZ.symm (AddMonoidAlgebra.single (zmodToQModZ m a) c) =
      bcGroupRingStageIncl m (AddMonoidAlgebra.single a c) := by
  apply bcGroupRingColimitEquivQModZ.injective
  rw [RingEquiv.apply_symm_apply, bcGroupRingColimitEquivQModZ_stage_single]

/-! ## 3. `ProfiniteUnits` Action & Cyclotomic Galois Compatibility (`∀ n : ℕ+`) -/

private lemma zmodEmbed_mul_profinite (χ : ProfiniteUnits) {m n : ℕ+}
    (h : (m : ℕ) ∣ (n : ℕ)) (x : ZMod m) :
    zmodEmbed h ((χ.component m : ZMod m) * x) =
      (χ.component n : ZMod n) * zmodEmbed h x := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  have hcast :
      (((χ.component n : ZMod n).val : ℕ) : ZMod m) = (χ.component m : ZMod m) := by
    calc
      (((χ.component n : ZMod n).val : ℕ) : ZMod m)
          = ZMod.castHom h (ZMod m) ((χ.component n : ZMod n).val : ZMod n) := by simp
      _ = ZMod.castHom h (ZMod m) (χ.component n : ZMod n) := by rw [ZMod.natCast_zmod_val]
      _ = (χ.component m : ZMod m) := χ.compat h
  have hdvd_m : (m : ℤ) ∣ (((χ.component n : ZMod n).val : ℤ) - ((χ.component m : ZMod m).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcast, ZMod.natCast_zmod_val, sub_self]
  rcases hdvd_m with ⟨t, ht⟩
  have hval_n : ((χ.component n : ZMod n).val : ℤ) =
      ((χ.component m : ZMod m).val : ℤ) + (m : ℤ) * t := by linarith
  have hm_mul : (((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * (m : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel h
  have hmul_m : (χ.component m : ZMod m) * (a : ZMod m) =
      ((((χ.component m : ZMod m).val : ℤ) * a : ℤ) : ZMod m) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hx_n : (χ.component n : ZMod n) = (((χ.component n : ZMod n).val : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hlhs :
      zmodEmbed h ((χ.component m : ZMod m) * (a : ZMod m)) =
        (((((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * (((χ.component m : ZMod m).val : ℤ) * a) : ℤ) : ZMod n) := by
    rw [hmul_m, zmodEmbed_coe, ← Int.cast_mul]
  have hrhs :
      (χ.component n : ZMod n) * zmodEmbed h (a : ZMod m) =
        ((((χ.component n : ZMod n).val : ℤ) * ((((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * a) : ℤ) : ZMod n) := by
    conv_lhs => rw [zmodEmbed_coe, hx_n, ← Int.cast_mul, ← Int.cast_mul]
  rw [hlhs, hrhs, ZMod.intCast_eq_intCast_iff]
  refine Int.modEq_iff_dvd.mpr ⟨t * a, ?_⟩
  calc
    ((χ.component n : ZMod n).val : ℤ) * ((((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * a) -
        (((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * (((χ.component m : ZMod m).val : ℤ) * a)
        = (((n : ℕ) / (m : ℕ) : ℕ) : ℤ) *
            (((χ.component n : ZMod n).val : ℤ) - ((χ.component m : ZMod m).val : ℤ)) * a := by ring
    _ = (((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * ((m : ℤ) * t) * a := by rw [hval_n]; ring
    _ = ((((n : ℕ) / (m : ℕ) : ℕ) : ℤ) * (m : ℤ)) * t * a := by ring
    _ = (n : ℤ) * (t * a) := by rw [hm_mul]; ring

private def qModZActRaw (χ : ProfiniteUnits) (γ : QModZ) : QModZ :=
  let r := Quotient.out γ
  let d := ratDen r
  zmodToQModZ d ((χ.component d : ZMod d) * (r.num : ZMod d))

private lemma qModZActRaw_zmodToQModZ (χ : ProfiniteUnits) (m : ℕ+) (a : ZMod m) :
    qModZActRaw χ (zmodToQModZ m a) = zmodToQModZ m ((χ.component m : ZMod m) * a) := by
  let r := Quotient.out (zmodToQModZ m a)
  let d : ℕ+ := ratDen r
  have hrd : zmodToQModZ d (r.num : ZMod d) = zmodToQModZ m a := by
    rw [← qModZ_eq_zmodToQModZ_rat r]
    exact Quotient.out_eq (zmodToQModZ m a)
  let k : ℕ+ := d * m
  have hdk : (d : ℕ) ∣ (k : ℕ) := ⟨(m : ℕ), by simp [k, PNat.mul_coe]⟩
  have hmk : (m : ℕ) ∣ (k : ℕ) := ⟨(d : ℕ), by simp [k, PNat.mul_coe, mul_comm]⟩
  have hk_eq : zmodEmbed hdk (r.num : ZMod d) = zmodEmbed hmk a := by
    apply zmodToQModZ_injective k
    rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed]
    rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed]
    exact hrd
  change zmodToQModZ d ((χ.component d : ZMod d) * (r.num : ZMod d)) =
    zmodToQModZ m ((χ.component m : ZMod m) * a)
  calc
    zmodToQModZ d ((χ.component d : ZMod d) * (r.num : ZMod d))
        = zmodToQModZ k (zmodEmbed hdk ((χ.component d : ZMod d) * (r.num : ZMod d))) := by
            rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed]
    _ = zmodToQModZ k ((χ.component k : ZMod k) * zmodEmbed hdk (r.num : ZMod d)) := by
          rw [zmodEmbed_mul_profinite]
    _ = zmodToQModZ k ((χ.component k : ZMod k) * zmodEmbed hmk a) := by
          rw [hk_eq]
    _ = zmodToQModZ k (zmodEmbed hmk ((χ.component m : ZMod m) * a)) := by
          rw [← zmodEmbed_mul_profinite]
    _ = zmodToQModZ m ((χ.component m : ZMod m) * a) := by
          rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed]

private def qModZActHom (χ : ProfiniteUnits) : QModZ →+ QModZ where
  toFun := qModZActRaw χ
  map_zero' := by
    have h0 : (0 : QModZ) = zmodToQModZ 1 (0 : ZMod (1 : ℕ+)) := (map_zero (zmodToQModZ 1)).symm
    rw [h0, qModZActRaw_zmodToQModZ, mul_zero, map_zero]
  map_add' x y := by
    let rx := Quotient.out x
    let ry := Quotient.out y
    let dx : ℕ+ := ratDen rx
    let dy : ℕ+ := ratDen ry
    let m : ℕ+ := dx * dy
    have hdx : (dx : ℕ) ∣ (m : ℕ) := ⟨(dy : ℕ), by simp [m, PNat.mul_coe]⟩
    have hdy : (dy : ℕ) ∣ (m : ℕ) := ⟨(dx : ℕ), by simp [m, PNat.mul_coe, mul_comm]⟩
    let ax : ZMod m := zmodEmbed hdx (rx.num : ZMod dx)
    let ay : ZMod m := zmodEmbed hdy (ry.num : ZMod dy)
    have hx : x = zmodToQModZ m ax := by
      change x = zmodToQModZ m (zmodEmbed hdx (rx.num : ZMod dx))
      rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed, ← qModZ_eq_zmodToQModZ_rat rx]
      exact (Quotient.out_eq x).symm
    have hy : y = zmodToQModZ m ay := by
      change y = zmodToQModZ m (zmodEmbed hdy (ry.num : ZMod dy))
      rw [← AddMonoidHom.comp_apply, zmodToQModZ_comp_zmodEmbed, ← qModZ_eq_zmodToQModZ_rat ry]
      exact (Quotient.out_eq y).symm
    rw [hx, hy, ← map_add, qModZActRaw_zmodToQModZ, qModZActRaw_zmodToQModZ,
      qModZActRaw_zmodToQModZ, mul_add, map_add]

/-- Action of `ProfiniteUnits` as additive automorphisms of `ℚ/ℤ`. -/
def profiniteUnitsActQModZ : ProfiniteUnits →* Multiplicative (AddAut QModZ) where
  toFun χ := Multiplicative.ofAdd
    { toFun := qModZActHom χ
      invFun := qModZActHom χ⁻¹
      left_inv := fun γ => by
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective γ
        rw [qModZ_eq_zmodToQModZ_rat r]
        change qModZActRaw χ⁻¹ (qModZActRaw χ (zmodToQModZ _ _)) = _
        rw [qModZActRaw_zmodToQModZ, qModZActRaw_zmodToQModZ, ← mul_assoc,
          ProfiniteUnits.inv_component, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun γ => by
        obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective γ
        rw [qModZ_eq_zmodToQModZ_rat r]
        change qModZActRaw χ (qModZActRaw χ⁻¹ (zmodToQModZ _ _)) = _
        rw [qModZActRaw_zmodToQModZ, qModZActRaw_zmodToQModZ, ← mul_assoc,
          ProfiniteUnits.inv_component, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_add' := (qModZActHom χ).map_add' }
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext γ
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective γ
    rw [qModZ_eq_zmodToQModZ_rat r]
    change qModZActRaw 1 (zmodToQModZ _ _) = _
    rw [qModZActRaw_zmodToQModZ, ProfiniteUnits.one_component, Units.val_one, one_mul]
    rfl
  map_mul' χ ψ := by
    apply Multiplicative.toAdd.injective
    ext γ
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective γ
    rw [qModZ_eq_zmodToQModZ_rat r]
    change qModZActRaw (χ * ψ) (zmodToQModZ _ _) =
      qModZActRaw χ (qModZActRaw ψ (zmodToQModZ _ _))
    rw [qModZActRaw_zmodToQModZ, qModZActRaw_zmodToQModZ, qModZActRaw_zmodToQModZ,
      ProfiniteUnits.mul_component, Units.val_mul, mul_assoc]

@[simp]
theorem profiniteUnitsActQModZ_zmodToQModZ (χ : ProfiniteUnits) (m : ℕ+) (a : ZMod m) :
    (profiniteUnitsActQModZ χ).toAdd (zmodToQModZ m a) =
      zmodToQModZ m ((χ.component m : ZMod m) * a) :=
  qModZActRaw_zmodToQModZ χ m a

theorem profiniteUnitsActQModZ_smul_comm (χ : ProfiniteUnits) (n : ℕ+) (γ : QModZ) :
    (profiniteUnitsActQModZ χ).toAdd ((n : ℕ) • γ) =
      (n : ℕ) • (profiniteUnitsActQModZ χ).toAdd γ :=
  ((profiniteUnitsActQModZ χ).toAdd : QModZ →+ QModZ).map_nsmul (n : ℕ) γ

/-- Galois automorphism of `CyclotomicField n ℚ / ℚ` induced by `χ : ProfiniteUnits` via
`IsCyclotomicExtension.Rat.galEquivZMod n (CyclotomicField n ℚ)` for arbitrary `n : ℕ+`. -/
def galOfProfinite (n : ℕ+) : ProfiniteUnits →* Gal(CyclotomicField (n : ℕ) ℚ / ℚ) :=
  ((IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ)).symm.toMonoidHom).comp
    (ProfiniteUnits.proj n)

@[simp]
theorem galEquivZMod_galOfProfinite (n : ℕ+) (χ : ProfiniteUnits) :
    IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ)
        (galOfProfinite n χ) = χ.component n := by
  change (IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ))
      ((IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ)).symm
        (χ.component n)) = χ.component n
  exact (IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ)).apply_symm_apply _

/-- Compatibility of `galOfProfinite` across arbitrary divisibility stages `m ∣ n` via
`ZMod.unitsMap h`. -/
theorem galOfProfinite_compat {m n : ℕ+} (h : (m : ℕ) ∣ (n : ℕ)) (χ : ProfiniteUnits) :
    ZMod.unitsMap h
        (IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ)
          (galOfProfinite n χ)) =
      IsCyclotomicExtension.Rat.galEquivZMod (m : ℕ) (CyclotomicField (m : ℕ) ℚ)
        (galOfProfinite m χ) := by
  rw [galEquivZMod_galOfProfinite, galEquivZMod_galOfProfinite]
  ext1
  exact χ.compat h

/-- `galOfProfinite n χ` acts on the canonical `n`-th root of unity `stageZeta n` via the
`ZMod n` unit corresponding to `χ.component n`. -/
theorem galOfProfinite_zeta_pow (n : ℕ+) (χ : ProfiniteUnits) (a : ZMod n) :
    galOfProfinite n χ (stageZeta n ^ a.val) =
      stageZeta n ^ ((IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ)
        (galOfProfinite n χ) : ZMod n) * a).val := by
  have hζ := IsCyclotomicExtension.zeta_spec (n : ℕ) ℚ (CyclotomicField (n : ℕ) ℚ)
  unfold stageZeta
  have hpow : (IsCyclotomicExtension.zeta (n : ℕ) ℚ (CyclotomicField (n : ℕ) ℚ) ^ a.val) ^ (n : ℕ) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq (n : ℕ) (CyclotomicField (n : ℕ) ℚ)
    (galOfProfinite n χ) hpow]
  rw [← pow_mul]
  have hord : orderOf (IsCyclotomicExtension.zeta (n : ℕ) ℚ (CyclotomicField (n : ℕ) ℚ)) = (n : ℕ) :=
    hζ.eq_orderOf.symm
  rw [(hζ.isOfFinOrder n.ne_zero).pow_inj_mod]
  have hmod :
      a.val * (IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ)
          (galOfProfinite n χ)).val.val ≡
        ((IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ)
          (galOfProfinite n χ) : ZMod n) * a).val [MOD (n : ℕ)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    simp [mul_comm]
  simpa [Nat.ModEq, hord] using hmod

/-- Compatibility between `profiniteUnitsActQModZ` on `ℚ/ℤ` and `IsCyclotomicExtension.Rat.galEquivZMod n`
for arbitrary `n : ℕ+`. -/
theorem profiniteUnitsActQModZ_eq_galEquivZMod (n : ℕ+) (χ : ProfiniteUnits) (a : ZMod n) :
    (profiniteUnitsActQModZ χ).toAdd (zmodToQModZ n a) =
      zmodToQModZ n
        ((IsCyclotomicExtension.Rat.galEquivZMod (n : ℕ) (CyclotomicField (n : ℕ) ℚ)
          (galOfProfinite n χ) : ZMod n) * a) := by
  rw [profiniteUnitsActQModZ_zmodToQModZ, galEquivZMod_galOfProfinite]

/-- Lifted Galois action `ProfiniteUnits →* RingAut (AddMonoidAlgebra ℂ QModZ)`. -/
def profiniteUnitsGroupRingAut :
    ProfiniteUnits →* RingAut (AddMonoidAlgebra ℂ QModZ) where
  toFun χ := AddMonoidAlgebra.mapDomainRingEquiv ℂ ((profiniteUnitsActQModZ χ).toAdd)
  map_one' := by
    apply RingEquiv.toRingHom_injective
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      simp [AddMonoidAlgebra.mapDomainRingEquiv]
    · intro γ
      simp [AddMonoidAlgebra.mapDomainRingEquiv]
  map_mul' χ ψ := by
    apply RingEquiv.toRingHom_injective
    apply AddMonoidAlgebra.ringHom_ext
    · intro c
      simp [AddMonoidAlgebra.mapDomainRingEquiv]
    · intro γ
      simp [AddMonoidAlgebra.mapDomainRingEquiv]

@[simp]
theorem profiniteUnitsGroupRingAut_single (χ : ProfiniteUnits) (γ : QModZ) (c : ℂ) :
    profiniteUnitsGroupRingAut χ (AddMonoidAlgebra.single γ c) =
      AddMonoidAlgebra.single ((profiniteUnitsActQModZ χ).toAdd γ) c := by
  change AddMonoidAlgebra.mapDomainRingEquiv ℂ (profiniteUnitsActQModZ χ).toAdd
    (AddMonoidAlgebra.single γ c) = _
  simp [AddMonoidAlgebra.mapDomainRingEquiv_single]

theorem profiniteUnitsGroupRingAut_smul (χ : ProfiniteUnits) (c : ℂ) (x : AddMonoidAlgebra ℂ QModZ) :
    profiniteUnitsGroupRingAut χ (c • x) = c • profiniteUnitsGroupRingAut χ x := by
  have hsmul : c • x = algebraMap ℂ (AddMonoidAlgebra ℂ QModZ) c * x :=
    Algebra.smul_def c x
  have hsmul2 :
      c • profiniteUnitsGroupRingAut χ x =
        algebraMap ℂ (AddMonoidAlgebra ℂ QModZ) c * profiniteUnitsGroupRingAut χ x :=
    Algebra.smul_def c _
  rw [hsmul, map_mul, hsmul2]
  congr 1
  change profiniteUnitsGroupRingAut χ (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 c
  rw [profiniteUnitsGroupRingAut_single, map_zero]

/-! ## 4. Group-Ring Hecke KMS Functionals & Phase Stratification (`β > 1`, `β = 1`, `β ≤ 1`) -/

/-- KMS condition for a `ℂ`-linear functional `φ : ℂ[ℚ/ℤ] →ₗ[ℂ] ℂ` at inverse temperature `β`
expressed via the Hecke averaging recurrence on rational representatives `r : ℚ`. -/
structure IsGroupRingHeckeKMS (β : ℝ) (φ : AddMonoidAlgebra ℂ QModZ →ₗ[ℂ] ℂ) : Prop where
  map_one : φ 1 = 1
  hecke_avg :
    ∀ (n : ℕ+) (r : ℚ),
      ((n : ℂ)⁻¹) * ∑ k : Fin n, φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((r + k.1) / n)) 1) =
        ((n : ℂ) ^ (-(β : ℂ))) * φ (AddMonoidAlgebra.single (QuotientAddGroup.mk r) 1)

/-- Rational-representative KMS evaluation `bcKMSPhaseState` on `r : ℚ`. -/
def bcKMSOnRat (β : ℝ) (hβ : 1 < β) (χ : ProfiniteUnits) (r : ℚ) : ℂ :=
  bcKMSPhaseState β hβ χ r.num (ratDen r)

private lemma bcPhaseChar_eq_of_common_mul (χ : ProfiniteUnits)
    {b₁ b₂ t : ℤ} (m12 : ℕ+)
    (hmul : b₁ = b₂ + t * (m12 : ℤ)) (n : ℕ) :
    bcPhaseChar χ b₁ m12 n = bcPhaseChar χ b₂ m12 n := by
  let u12 : ℤ := ((χ.component m12 : ZMod m12).val : ℤ)
  have hm12_ne : (m12 : ℝ) ≠ 0 := by exact_mod_cast m12.ne_zero
  have h_real :
      2 * Real.pi * (((b₁ * (n : ℤ) * u12 : ℤ) : ℝ) / (m12 : ℝ)) =
        2 * Real.pi * (((b₂ * (n : ℤ) * u12 : ℤ) : ℝ) / (m12 : ℝ)) +
          ((t * (n : ℤ) * u12 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hmul]
    push_cast
    field_simp [hm12_ne]
  unfold bcPhaseChar
  have hu_eq : ((χ.component m12 : ZMod m12).val : ℤ) = u12 := rfl
  rw [hu_eq, h_real, Complex.ofReal_add, add_mul, Complex.exp_add]
  have h2pi :
      (((((t * (n : ℤ) * u12 : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        ((t * (n : ℤ) * u12 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma bcPhaseChar_eq_of_rat_equiv (χ : ProfiniteUnits)
    {a₁ a₂ : ℤ} {m₁ m₂ : ℕ+}
    (hdiff : (a₁ : ℚ) / (m₁ : ℚ) - (a₂ : ℚ) / (m₂ : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ))
    (n : ℕ) :
    bcPhaseChar χ a₁ m₁ n = bcPhaseChar χ a₂ m₂ n := by
  rcases hdiff with ⟨t, ht⟩
  have ht' : (a₁ : ℚ) / (m₁ : ℚ) - (a₂ : ℚ) / (m₂ : ℚ) = (t : ℚ) := by simpa using ht.symm
  have hm₁_ne : (m₁ : ℚ) ≠ 0 := by exact_mod_cast m₁.ne_zero
  have hm₂_ne : (m₂ : ℚ) ≠ 0 := by exact_mod_cast m₂.ne_zero
  have hq : (a₁ : ℚ) * (m₂ : ℚ) = (a₂ : ℚ) * (m₁ : ℚ) + (t : ℚ) * ((m₁ : ℚ) * (m₂ : ℚ)) := by
    field_simp [hm₁_ne, hm₂_ne] at ht'
    linarith
  have hmul : (m₂ : ℤ) * a₁ = (m₁ : ℤ) * a₂ + t * ((m₁ * m₂ : ℕ+) : ℤ) := by
    have hcoe : ((m₁ * m₂ : ℕ+) : ℤ) = (m₁ : ℤ) * (m₂ : ℤ) := by
      exact_mod_cast PNat.mul_coe m₁ m₂
    have hq_z : a₁ * (m₂ : ℤ) = a₂ * (m₁ : ℤ) + t * ((m₁ : ℤ) * (m₂ : ℤ)) := by
      exact_mod_cast hq
    rw [hcoe]
    linarith
  have hswap :
      bcPhaseChar χ ((m₂ : ℤ) * a₁) (m₂ * m₁) n =
        bcPhaseChar χ ((m₂ : ℤ) * a₁) (m₁ * m₂) n :=
    congrArg (fun k : ℕ+ => bcPhaseChar χ ((m₂ : ℤ) * a₁) k n) (mul_comm m₂ m₁)
  rw [← bcPhaseChar_scale χ a₁ m₁ m₂ n, ← bcPhaseChar_scale χ a₂ m₂ m₁ n, hswap]
  exact bcPhaseChar_eq_of_common_mul χ (m₁ * m₂) hmul n

private lemma bcKMSPhaseState_eq_of_rat_equiv {β : ℝ} (hβ : 1 < β) (χ : ProfiniteUnits)
    {a₁ a₂ : ℤ} {m₁ m₂ : ℕ+}
    (hdiff : (a₁ : ℚ) / (m₁ : ℚ) - (a₂ : ℚ) / (m₂ : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ)) :
    bcKMSPhaseState β hβ χ a₁ m₁ = bcKMSPhaseState β hβ χ a₂ m₂ := by
  have htsum :
      (∑' n : ℕ, if n = 0 then (0 : ℂ) else Complex.ofReal ((n : ℝ) ^ (-β)) * bcPhaseChar χ a₁ m₁ n) =
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else Complex.ofReal ((n : ℝ) ^ (-β)) * bcPhaseChar χ a₂ m₂ n := by
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, bcPhaseChar_eq_of_rat_equiv χ hdiff n]
  unfold bcKMSPhaseState
  rw [htsum]

private lemma bcKMSOnRat_eq_of_sub_mem {β : ℝ} (hβ : 1 < β) (χ : ProfiniteUnits)
    {r₁ r₂ : ℚ} (h : r₁ - r₂ ∈ AddSubgroup.zmultiples (1 : ℚ)) :
    bcKMSOnRat β hβ χ r₁ = bcKMSOnRat β hβ χ r₂ := by
  unfold bcKMSOnRat
  apply bcKMSPhaseState_eq_of_rat_equiv hβ χ
  rw [ratDen_coe r₁, ratDen_coe r₂, Rat.num_div_den r₁, Rat.num_div_den r₂]
  exact h

/-- Well-defined `bcKMSPhaseState` evaluation on `QModZ`. -/
def bcKMSOnQModZ (β : ℝ) (hβ : 1 < β) (χ : ProfiniteUnits) : QModZ → ℂ :=
  Quotient.lift (bcKMSOnRat β hβ χ) fun a b h =>
    bcKMSOnRat_eq_of_sub_mem hβ χ (by
      have h' : -a + b ∈ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.leftRel_apply.mp h
      simpa [sub_eq_add_neg, add_comm] using neg_mem h')

@[simp]
theorem bcKMSOnQModZ_mk (β : ℝ) (hβ : 1 < β) (χ : ProfiniteUnits) (r : ℚ) :
    bcKMSOnQModZ β hβ χ (QuotientAddGroup.mk r) = bcKMSOnRat β hβ χ r := rfl

theorem bcKMSOnQModZ_mk_div (β : ℝ) (hβ : 1 < β) (χ : ProfiniteUnits) (a : ℤ) (m : ℕ+) :
    bcKMSOnQModZ β hβ χ (QuotientAddGroup.mk ((a : ℚ) / (m : ℚ))) =
      bcKMSPhaseState β hβ χ a m := by
  rw [bcKMSOnQModZ_mk]
  unfold bcKMSOnRat
  apply bcKMSPhaseState_eq_of_rat_equiv hβ χ
  rw [ratDen_coe, Rat.num_div_den, sub_self]
  exact zero_mem _

/-- Constructive extremal Bost–Connes `KMS_β` linear functional on `ℂ[ℚ/ℤ]` for `β > 1`. -/
def bcKMSGroupRingFunctional (β : ℝ) (hβ : 1 < β) (χ : ProfiniteUnits) :
    AddMonoidAlgebra ℂ QModZ →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (bcKMSOnQModZ β hβ χ)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp]
theorem bcKMSGroupRingFunctional_single (β : ℝ) (hβ : 1 < β) (χ : ProfiniteUnits)
    (γ : QModZ) (c : ℂ) :
    bcKMSGroupRingFunctional β hβ χ (AddMonoidAlgebra.single γ c) =
      c * bcKMSOnQModZ β hβ χ γ := by
  simp [bcKMSGroupRingFunctional, Finsupp.linearCombination_single]

private lemma finite_root_of_unity_sum_int (n : ℕ+) (z : ℤ) :
    ∑ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (z : ℂ) / (n : ℂ)) =
      if (n : ℤ) ∣ z then (n : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (n : ℂ))
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hterm :
      (∑ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (z : ℂ) / (n : ℂ))) =
        ∑ k ∈ Finset.range n, w ^ k := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z : ℂ) / (n : ℂ)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hterm]
  by_cases hdvd : (n : ℤ) ∣ z
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨d, rfl⟩
    have hw1 : w = 1 := by
      dsimp [w]
      have harg :
          2 * Real.pi * Complex.I * (((n : ℤ) * d : ℤ) : ℂ) / (n : ℂ) =
            d * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hn_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    simp [hw1]
  · simp only [hdvd, ↓reduceIte]
    have hwn : w ^ (n : ℕ) = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have harg :
          ((n : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (z : ℂ) / (n : ℂ)) =
            z * (2 * Real.pi * Complex.I) := by
        field_simp [hn_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I z
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      dsimp [w] at hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨q, hq⟩
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq' : (z : ℂ) / (n : ℂ) = (q : ℂ) := by
        apply mul_left_cancel₀ h2pi_ne
        calc
          (2 * Real.pi * Complex.I) * ((z : ℂ) / (n : ℂ))
              = 2 * Real.pi * Complex.I * (z : ℂ) / (n : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
          _ = (2 * Real.pi * Complex.I) * (q : ℂ) := by ring
      have hmul_c : (z : ℂ) = (q : ℂ) * (n : ℂ) := (div_eq_iff hn_ne).mp hq'
      have hmul_z : z = q * (n : ℤ) := by exact_mod_cast hmul_c
      exact hdvd ⟨q, by linarith⟩
    have hgeom := geom_sum_mul w n
    rw [hwn, sub_self] at hgeom
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero (sub_ne_zero.mpr hw_ne1) hgeom

private lemma tsum_ite_dvd_nat_eq_tsum_mul (n : ℕ+) (f : ℕ → ℂ) :
    (∑' t : ℕ, if (n : ℕ) ∣ t then f t else 0) = ∑' d : ℕ, f ((n : ℕ) * d) := by
  let g : ℕ → ℕ := fun d => (n : ℕ) * d
  have hg : Function.Injective g := mul_right_injective₀ n.ne_zero
  have hsupp : Function.support (fun t : ℕ => if (n : ℕ) ∣ t then f t else 0) ⊆ Set.range g := by
    intro t ht
    rw [Function.mem_support] at ht
    by_cases hdvd : (n : ℕ) ∣ t
    · rcases hdvd with ⟨d, rfl⟩
      exact ⟨d, rfl⟩
    · have h0 : (if (n : ℕ) ∣ t then f t else 0) = 0 := by simp [hdvd]
      exact absurd h0 ht
  rw [← hg.tsum_eq hsupp]
  refine tsum_congr fun d => ?_
  split_ifs with h
  · rfl
  · exact absurd ⟨d, rfl⟩ h

/-- Every `bcKMSGroupRingFunctional β hβ χ` (`β > 1`) satisfies `IsGroupRingHeckeKMS β`. -/
theorem bcKMSGroupRingFunctional_isGroupRingHeckeKMS {β : ℝ} (hβ : 1 < β) (χ : ProfiniteUnits) :
    IsGroupRingHeckeKMS β (bcKMSGroupRingFunctional β hβ χ) where
  map_one := by
    change bcKMSGroupRingFunctional β hβ χ (AddMonoidAlgebra.single 0 1) = 1
    rw [bcKMSGroupRingFunctional_single, one_mul]
    have h0 : (0 : QModZ) = QuotientAddGroup.mk (((0 : ℤ) : ℚ) / ((1 : ℕ+) : ℚ)) := by
      rw [Int.cast_zero, zero_div]
      rfl
    rw [h0, bcKMSOnQModZ_mk_div, bcKMSPhaseState_zero]
  hecke_avg n r := by
    let a : ℤ := r.num
    let m : ℕ+ := ratDen r
    let nm : ℕ+ := n * m
    have hr : r = (a : ℚ) / (m : ℚ) := (Rat.num_div_den r).symm
    have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast m.ne_zero
    have hn_ne_q : (n : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hn_ne_r : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
    have h_lhs_terms :
        ∀ k : Fin n,
          bcKMSGroupRingFunctional β hβ χ
              (AddMonoidAlgebra.single (QuotientAddGroup.mk ((r + k.1) / n)) 1) =
            bcKMSPhaseState β hβ χ (a + (k.1 : ℤ) * (m : ℤ)) nm := by
      intro k
      rw [bcKMSGroupRingFunctional_single, one_mul]
      have harg : (r + k.1) / n = ((a + (k.1 : ℤ) * (m : ℤ) : ℤ) : ℚ) / (nm : ℚ) := by
        rw [hr]
        have hnm_q : (nm : ℚ) = (n : ℚ) * (m : ℚ) := by exact_mod_cast PNat.mul_coe n m
        rw [hnm_q]
        push_cast
        field_simp [hm_ne, hn_ne_q]
      rw [harg, bcKMSOnQModZ_mk_div]
    have h_rhs_val :
        bcKMSGroupRingFunctional β hβ χ (AddMonoidAlgebra.single (QuotientAddGroup.mk r) 1) =
          bcKMSPhaseState β hβ χ a m := by
      rw [bcKMSGroupRingFunctional_single, one_mul, hr, bcKMSOnQModZ_mk_div]
    simp_rw [h_lhs_terms, h_rhs_val]
    let termK (k : Fin n) (t : ℕ) : ℂ :=
      if t = 0 then 0
      else Complex.ofReal ((t : ℝ) ^ (-β)) * bcPhaseChar χ (a + (k.1 : ℤ) * (m : ℤ)) nm t
    have hsumK : ∀ k : Fin n, Summable (termK k) := fun k =>
      bcKMSPhaseState_summable hβ χ (a + (k.1 : ℤ) * (m : ℤ)) nm
    have hswap :
        ∑ k : Fin n, (∑' t : ℕ, termK k t) = ∑' t : ℕ, ∑ k : Fin n, termK k t :=
      (Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin n)))
        (fun k _ => hsumK k)).symm
    let u : ℕ := (χ.component nm : ZMod nm).val
    have hcop_nm : Nat.Coprime u (nm : ℕ) := by
      have hu : IsUnit (u : ZMod (nm : ℕ)) := by
        dsimp [u]
        rw [ZMod.natCast_zmod_val]
        exact (χ.component nm).isUnit
      exact (ZMod.isUnit_iff_coprime u (nm : ℕ)).mp hu
    have hcop_n : Nat.Coprime u (n : ℕ) :=
      hcop_nm.coprime_dvd_right ⟨(m : ℕ), PNat.mul_coe n m⟩
    have hinner :
        ∀ t : ℕ, (∑ k : Fin n, termK k t) =
          if (n : ℕ) ∣ t then
            (n : ℂ) * (if t = 0 then 0 else Complex.ofReal ((t : ℝ) ^ (-β)) * bcPhaseChar χ a nm t)
          else 0 := by
      intro t
      by_cases ht : t = 0
      · subst ht
        simp [termK]
      · have hsplit :
            ∀ k : Fin n,
              termK k t =
                (Complex.ofReal ((t : ℝ) ^ (-β)) * bcPhaseChar χ a nm t) *
                  Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((t * u : ℤ) : ℂ) / (n : ℂ)) := by
          intro k
          dsimp [termK]
          simp only [ht, ↓reduceIte]
          unfold bcPhaseChar
          have hnm_ne_r : (nm : ℝ) ≠ 0 := by exact_mod_cast nm.ne_zero
          have hnm_r : (nm : ℝ) = (n : ℝ) * (m : ℝ) := by exact_mod_cast PNat.mul_coe n m
          have harg :
              (((2 * Real.pi *
                ((((a + (k.1 : ℤ) * (m : ℤ)) * (t : ℤ) * (u : ℤ) : ℤ) : ℝ) / (nm : ℝ)) : ℝ) : ℂ) *
                Complex.I) =
              (((2 * Real.pi *
                (((a * (t : ℤ) * (u : ℤ) : ℤ) : ℝ) / (nm : ℝ)) : ℝ) : ℂ) * Complex.I) +
                2 * Real.pi * Complex.I * (k.1 : ℂ) * ((t * u : ℤ) : ℂ) / (n : ℂ) := by
            rw [hnm_r]
            push_cast
            field_simp [hn_ne, hnm_ne_r]
          change Complex.ofReal ((t : ℝ) ^ (-β)) *
              Complex.exp
                (((2 * Real.pi *
                  ((((a + (k.1 : ℤ) * (m : ℤ)) * (t : ℤ) * (u : ℤ) : ℤ) : ℝ) / (nm : ℝ)) : ℝ) : ℂ) *
                  Complex.I) = _
          rw [harg, Complex.exp_add]
          ring
        simp_rw [hsplit, ← Finset.mul_sum, finite_root_of_unity_sum_int n (t * u : ℤ)]
        have hdvd_iff : (n : ℤ) ∣ ((t : ℤ) * (u : ℤ)) ↔ (n : ℕ) ∣ t := by
          have hnat : (n : ℤ) ∣ ((t * u : ℕ) : ℤ) ↔ (n : ℕ) ∣ (t * u) := Int.natCast_dvd_natCast
          have hcop_iff : (n : ℕ) ∣ (t * u) ↔ (n : ℕ) ∣ t := hcop_n.symm.dvd_mul_right
          simpa [Nat.cast_mul] using hnat.trans hcop_iff
        rw [if_congr hdvd_iff rfl rfl]
        split_ifs with hd
        · simp [mul_comm]
        · simp
    have htsum_inner :
        (∑' t : ℕ, ∑ k : Fin n, termK k t) =
          ∑' t : ℕ,
            if (n : ℕ) ∣ t then
              (n : ℂ) * (if t = 0 then 0 else Complex.ofReal ((t : ℝ) ^ (-β)) * bcPhaseChar χ a nm t)
            else 0 :=
      tsum_congr hinner
    have hdvd_tsum :=
      tsum_ite_dvd_nat_eq_tsum_mul n
        (fun t => (n : ℂ) *
          (if t = 0 then 0 else Complex.ofReal ((t : ℝ) ^ (-β)) * bcPhaseChar χ a nm t))
    have hterm_scale :
        ∀ d : ℕ,
          (n : ℂ) *
              (if (n : ℕ) * d = 0 then 0
               else Complex.ofReal ((((n : ℕ) * d : ℕ) : ℝ) ^ (-β)) *
                 bcPhaseChar χ a nm ((n : ℕ) * d)) =
            (n : ℂ) * ((n : ℂ) ^ (-(β : ℂ)) *
              (if d = 0 then 0 else Complex.ofReal ((d : ℝ) ^ (-β)) * bcPhaseChar χ a m d)) := by
      intro d
      by_cases hd0 : d = 0
      · subst hd0
        simp
      · have hnd0 : (n : ℕ) * d ≠ 0 := mul_ne_zero n.ne_zero hd0
        simp only [hnd0, hd0, ↓reduceIte]
        have hrpow : ((((n : ℕ) * d : ℕ) : ℝ) ^ (-β)) = (n : ℝ) ^ (-β) * (d : ℝ) ^ (-β) := by
          rw [Nat.cast_mul]
          exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hcpow : Complex.ofReal ((n : ℝ) ^ (-β)) = (n : ℂ) ^ (-(β : ℂ)) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _)]
          simp
        have hchar : bcPhaseChar χ a nm ((n : ℕ) * d) = bcPhaseChar χ a m d := by
          have hdiv_m : (m : ℕ) ∣ (nm : ℕ) := ⟨(n : ℕ), by simp [nm, PNat.mul_coe, mul_comm]⟩
          have hcast :
              ((u : ℕ) : ZMod m) = (((χ.component m : ZMod m).val : ℕ) : ZMod m) := by
            calc
              ((u : ℕ) : ZMod m)
                  = ZMod.castHom hdiv_m (ZMod m) (u : ZMod nm) := by simp
              _ = ZMod.castHom hdiv_m (ZMod m) (χ.component nm : ZMod nm) := by
                    dsimp [u]; rw [ZMod.natCast_zmod_val]
              _ = (χ.component m : ZMod m) := χ.compat hdiv_m
              _ = (((χ.component m : ZMod m).val : ℕ) : ZMod m) := by
                    rw [ZMod.natCast_zmod_val]
          have hdvd_m : (m : ℤ) ∣ ((u : ℤ) - ((χ.component m : ZMod m).val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcast, sub_self]
          rcases hdvd_m with ⟨t, ht⟩
          have hval : (u : ℤ) = ((χ.component m : ZMod m).val : ℤ) + (m : ℤ) * t := by linarith
          have hm_ne_r : (m : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
          have hnm_r : (nm : ℝ) = (n : ℝ) * (m : ℝ) := by exact_mod_cast PNat.mul_coe n m
          have h_real :
              2 * Real.pi * ((((a * (((n : ℕ) * d : ℕ) : ℤ) * (u : ℤ) : ℤ) : ℝ) / (nm : ℝ))) =
                2 * Real.pi * ((((a * (d : ℤ) * ((χ.component m : ZMod m).val : ℤ) : ℤ) : ℝ) / (m : ℝ))) +
                  ((a * (d : ℤ) * t : ℤ) : ℝ) * (2 * Real.pi) := by
            rw [hnm_r, hval]
            push_cast
            field_simp [hn_ne_r, hm_ne_r]
          unfold bcPhaseChar
          have hu_eq : ((χ.component nm : ZMod nm).val : ℤ) = (u : ℤ) := rfl
          rw [hu_eq, h_real, Complex.ofReal_add, add_mul, Complex.exp_add]
          have h2pi :
              ((((a * (d : ℤ) * t : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
                ((a * (d : ℤ) * t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast
            ring
          rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hrpow, Complex.ofReal_mul, hcpow, hchar]
        ring
    simp_rw [bcKMSPhaseState]
    change (n : ℂ)⁻¹ * ∑ k : Fin n, (dirichletSeriesBC β hβ : ℂ)⁻¹ * ∑' t : ℕ, termK k t =
      (n : ℂ) ^ (-(β : ℂ)) * ((dirichletSeriesBC β hβ : ℂ)⁻¹ *
        ∑' d : ℕ, if d = 0 then (0 : ℂ) else Complex.ofReal ((d : ℝ) ^ (-β)) * bcPhaseChar χ a m d)
    rw [← Finset.mul_sum, hswap, htsum_inner, hdvd_tsum, tsum_congr hterm_scale,
      tsum_mul_left, tsum_mul_left]
    field_simp [hn_ne]

/-- Galois equivariance of `bcKMSGroupRingFunctional` under `profiniteUnitsGroupRingAut`. -/
theorem bcKMSGroupRingFunctional_galois_equivariance {β : ℝ} (hβ : 1 < β)
    (χ ψ : ProfiniteUnits) (x : AddMonoidAlgebra ℂ QModZ) :
    bcKMSGroupRingFunctional β hβ χ (profiniteUnitsGroupRingAut ψ x) =
      bcKMSGroupRingFunctional β hβ (χ * ψ) x := by
  induction x using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add γ c f _ _ ih =>
      rw [map_add, map_add, map_add, ih, profiniteUnitsGroupRingAut_single,
        bcKMSGroupRingFunctional_single, bcKMSGroupRingFunctional_single]
      congr 1
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective γ
      let a : ℤ := r.num
      let m : ℕ+ := ratDen r
      have hr : QuotientAddGroup.mk r = zmodToQModZ m (a : ZMod m) :=
        qModZ_eq_zmodToQModZ_rat r
      rw [hr, profiniteUnitsActQModZ_zmodToQModZ]
      have hcast :
          ((ψ.component m : ZMod m) * (a : ZMod m)) =
            (((a * ((ψ.component m : ZMod m).val : ℤ) : ℤ)) : ZMod m) := by
        push_cast
        rw [ZMod.natCast_zmod_val, mul_comm]
      rw [hcast, zmodToQModZ_coe, zmodToQModZ_coe, bcKMSOnQModZ_mk_div, bcKMSOnQModZ_mk_div,
        bcKMSPhaseState_galois_action]

private lemma finite_fourier_orthogonality_mod (m : ℕ+) (c : ℤ) :
    ∑ a : Fin m, Complex.exp (((2 * Real.pi * (((a.1 : ℤ) * c : ℤ) : ℝ) / (m : ℝ)) : ℝ) * Complex.I) =
      if (m : ℤ) ∣ c then (m : ℂ) else 0 := by
  have heq :
      (∑ a : Fin m,
        Complex.exp (((2 * Real.pi * (((a.1 : ℤ) * c : ℤ) : ℝ) / (m : ℝ)) : ℝ) * Complex.I)) =
        ∑ a : Fin m, Complex.exp (2 * Real.pi * Complex.I * (a.1 : ℂ) * (c : ℂ) / (m : ℂ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    push_cast
    ring
  rw [heq]
  exact finite_root_of_unity_sum_int m c

/-- Strict separation of distinct `χ ≠ ψ ∈ ProfiniteUnits` by `bcKMSGroupRingFunctional β hβ` for ALL `β > 1`. -/
theorem bcKMSGroupRingFunctional_separates {β : ℝ} (hβ : 1 < β)
    {χ ψ : ProfiniteUnits} (hneq : χ ≠ ψ) :
    bcKMSGroupRingFunctional β hβ χ ≠ bcKMSGroupRingFunctional β hβ ψ := by
  have hm_ex : ∃ m : ℕ+, χ.component m ≠ ψ.component m := by
    by_contra hall
    push Not at hall
    exact hneq (ProfiniteUnits.ext (funext hall))
  rcases hm_ex with ⟨m, hm⟩
  have hm_gt1 : 1 < (m : ℕ) := by
    by_contra hm1
    have hmeq : (m : ℕ) = 1 := by have := m.pos; omega
    have hsub_z : Subsingleton (ZMod (m : ℕ)) := by rw [hmeq]; infer_instance
    apply hm
    ext1
    exact Subsingleton.elim _ _
  let u : (ZMod (m : ℕ))ˣ := χ.component m * (ψ.component m)⁻¹
  have hu_ne1 : u ≠ 1 := by
    intro h1
    apply hm
    calc
      χ.component m = u * ψ.component m := by simp [u]
      _ = ψ.component m := by rw [h1, one_mul]
  let r₀ : ℕ := (u : ZMod (m : ℕ)).val
  have hr₀_lt : r₀ < (m : ℕ) := ZMod.val_lt _
  have hr₀_ne0 : r₀ ≠ 0 := by
    intro hr0
    have hu0 : (u : ZMod (m : ℕ)) = 0 := by
      calc
        (u : ZMod (m : ℕ)) = (r₀ : ZMod (m : ℕ)) := (ZMod.natCast_zmod_val _).symm
        _ = 0 := by simp [hr0]
    have h01 : (0 : ZMod (m : ℕ)) = 1 := by
      have hunit : IsUnit (0 : ZMod (m : ℕ)) := hu0 ▸ u.isUnit
      exact isUnit_zero_iff.mp hunit
    have h01_nat : (0 : ℕ) ≡ 1 [MOD (m : ℕ)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using h01
    have hdvd1 : (m : ℕ) ∣ 1 := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h01_nat.symm)
    have : (m : ℕ) ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd1
    omega
  have hr₀_ne1 : r₀ ≠ 1 := by
    intro hr1
    apply hu_ne1
    ext1
    calc
      (u : ZMod (m : ℕ)) = (r₀ : ZMod (m : ℕ)) := (ZMod.natCast_zmod_val _).symm
      _ = (1 : ZMod (m : ℕ)) := by simp [hr1]
  have hr₀_gt1 : 1 < r₀ := by omega
  let x : AddMonoidAlgebra ℂ QModZ :=
    ∑ a : Fin m,
      Complex.exp (((-2 * Real.pi * (((a.1 : ℤ) * ((χ.component m : ZMod m).val : ℤ) : ℤ) : ℝ) /
        (m : ℝ)) : ℝ) * Complex.I) •
        AddMonoidAlgebra.single (QuotientAddGroup.mk ((a.1 : ℚ) / (m : ℚ))) (1 : ℂ)
  intro heq_fun
  have hfx := congrArg (fun f : AddMonoidAlgebra ℂ QModZ →ₗ[ℂ] ℂ => f x) heq_fun
  have eval_proj (η : ProfiniteUnits) :
      bcKMSGroupRingFunctional β hβ η x =
        (dirichletSeriesBC β hβ : ℂ)⁻¹ * (m : ℂ) *
          ∑' n : ℕ,
            if n = 0 then (0 : ℂ)
            else if (n : ZMod (m : ℕ)) * (η.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ)) then
              Complex.ofReal ((n : ℝ) ^ (-β))
            else 0 := by
    dsimp [x]
    rw [map_sum]
    have hterm :
        ∀ a : Fin m,
          bcKMSGroupRingFunctional β hβ η
              (Complex.exp (((-2 * Real.pi * (((a.1 : ℤ) * ((χ.component m : ZMod m).val : ℤ) : ℤ) : ℝ) /
                  (m : ℝ)) : ℝ) * Complex.I) •
                AddMonoidAlgebra.single (QuotientAddGroup.mk ((a.1 : ℚ) / (m : ℚ))) 1) =
            (dirichletSeriesBC β hβ : ℂ)⁻¹ *
              ∑' n : ℕ,
                if n = 0 then (0 : ℂ)
                else Complex.ofReal ((n : ℝ) ^ (-β)) *
                  Complex.exp (((2 * Real.pi *
                    (((a.1 : ℤ) * ((n : ℤ) * ((η.component m : ZMod m).val : ℤ) -
                      ((χ.component m : ZMod m).val : ℤ)) : ℤ) : ℝ) / (m : ℝ)) : ℝ) * Complex.I) := by
      intro a
      rw [map_smul, smul_eq_mul, bcKMSGroupRingFunctional_single, one_mul]
      rw [show ((a.1 : ℚ) / (m : ℚ)) = (((a.1 : ℤ) : ℚ) / (m : ℚ)) by simp, bcKMSOnQModZ_mk_div]
      unfold bcKMSPhaseState
      rw [mul_left_comm]
      congr 1
      have hpull := (bcKMSPhaseState_summable hβ η (a.1 : ℤ) m).tsum_mul_left
        (Complex.exp (((-2 * Real.pi * (((a.1 : ℤ) * ((χ.component m : ZMod m).val : ℤ) : ℤ) : ℝ) /
          (m : ℝ)) : ℝ) * Complex.I))
      rw [← hpull]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        unfold bcPhaseChar
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
        push_cast
        ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [mul_assoc]
    congr 1
    let g (a : Fin m) (n : ℕ) : ℂ :=
      if n = 0 then 0
      else Complex.ofReal ((n : ℝ) ^ (-β)) *
        Complex.exp (((2 * Real.pi *
          (((a.1 : ℤ) * ((n : ℤ) * ((η.component m : ZMod m).val : ℤ) -
            ((χ.component m : ZMod m).val : ℤ)) : ℤ) : ℝ) / (m : ℝ)) : ℝ) * Complex.I)
    have hsum_g : ∀ a : Fin m, Summable (g a) := by
      intro a
      have h_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-β)) :=
        Real.summable_nat_rpow.mpr (by linarith [hβ])
      refine h_rpow.of_norm_bounded fun n => ?_
      by_cases hn : n = 0
      · subst hn
        simp only [g, ↓reduceIte, norm_zero, Nat.cast_zero]
        exact Real.rpow_nonneg (le_refl (0 : ℝ)) (-β)
      · simp only [g, hn, ↓reduceIte, norm_mul, Complex.norm_real,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact le_of_eq (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    have hswap :=
      (Summable.tsum_finsetSum (s := (Finset.univ : Finset (Fin m)))
        (fun a _ => hsum_g a)).symm
    change ∑ a : Fin m, ∑' n : ℕ, g a n = _
    rw [hswap]
    have hinner :
        ∀ n : ℕ, (∑ a : Fin m, g a n) =
          (m : ℂ) *
            (if n = 0 then 0
             else if (n : ZMod (m : ℕ)) * (η.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
             then Complex.ofReal ((n : ℝ) ^ (-β)) else 0) := by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp [g]
      · simp only [g, hn, ↓reduceIte, ← Finset.mul_sum]
        rw [finite_fourier_orthogonality_mod m
          ((n : ℤ) * ((η.component m : ZMod m).val : ℤ) - ((χ.component m : ZMod m).val : ℤ))]
        have hdvd_iff :
            (m : ℤ) ∣ ((n : ℤ) * ((η.component m : ZMod m).val : ℤ) -
              ((χ.component m : ZMod m).val : ℤ)) ↔
            (n : ZMod (m : ℕ)) * (η.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero]
        rw [if_congr hdvd_iff rfl rfl]
        split_ifs <;> ring
    rw [tsum_congr hinner, tsum_mul_left]
  rw [eval_proj χ, eval_proj ψ] at hfx
  have hZpos : 0 < dirichletSeriesBC β hβ := dirichletSeriesBC_pos β hβ
  have hZne : (dirichletSeriesBC β hβ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hZpos)
  have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast m.ne_zero
  have hmul_ne : (dirichletSeriesBC β hβ : ℂ)⁻¹ * (m : ℂ) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hZne) hm_ne
  have hsum_eq := mul_left_cancel₀ hmul_ne hfx
  have h_real_eq := congrArg Complex.re hsum_eq
  have h_re_sum :
      ∀ (η : ProfiniteUnits),
        Complex.re (∑' n : ℕ,
          if n = 0 then (0 : ℂ)
          else if (n : ZMod (m : ℕ)) * (η.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
          then Complex.ofReal ((n : ℝ) ^ (-β)) else 0) =
        ∑' n : ℕ,
          if n = 0 then (0 : ℝ)
          else if (n : ZMod (m : ℕ)) * (η.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
          then (n : ℝ) ^ (-β) else 0 := by
    intro η
    have h_summ : Summable (fun n : ℕ =>
        if n = 0 then (0 : ℝ)
        else if (n : ZMod (m : ℕ)) * (η.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
        then (n : ℝ) ^ (-β) else 0) := by
      have h_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-β)) :=
        Real.summable_nat_rpow.mpr (by linarith [hβ])
      refine h_rpow.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      · split_ifs
        · exact le_refl 0
        · exact Real.rpow_nonneg (Nat.cast_nonneg n) (-β)
        · exact le_refl 0
      · split_ifs
        · exact Real.rpow_nonneg (Nat.cast_nonneg n) (-β)
        · exact le_refl _
        · exact Real.rpow_nonneg (Nat.cast_nonneg n) (-β)
    have h_ofReal :
        (fun n : ℕ =>
          if n = 0 then (0 : ℂ)
          else if (n : ZMod (m : ℕ)) * (η.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
          then Complex.ofReal ((n : ℝ) ^ (-β)) else 0) =
        fun n : ℕ => Complex.ofReal
          (if n = 0 then (0 : ℝ)
           else if (n : ZMod (m : ℕ)) * (η.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
           then (n : ℝ) ^ (-β) else 0) := by
      funext n
      split_ifs <;> simp
    rw [h_ofReal]
    have hs := Complex.reCLM.map_tsum (h_summ.map Complex.ofRealCLM Complex.continuous_ofReal)
    simpa [Complex.reCLM_apply, Complex.ofRealCLM_apply] using hs
  rw [h_re_sum χ, h_re_sum ψ] at h_real_eq
  let fχ : ℕ → ℝ := fun j => (((m : ℕ) * j + 1 : ℕ) : ℝ) ^ (-β)
  let fψ : ℕ → ℝ := fun j => (((m : ℕ) * j + r₀ : ℕ) : ℝ) ^ (-β)
  have hsum_fχ : Summable fχ := by
    have h_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-β)) :=
      Real.summable_nat_rpow.mpr (by linarith [hβ])
    let g : ℕ → ℕ := fun j => (m : ℕ) * j + 1
    have hg : Function.Injective g := fun a b hab => by
      have hdiv := congrArg (· / (m : ℕ)) hab
      dsimp [g] at hdiv
      rwa [Nat.mul_add_div m.pos, Nat.mul_add_div m.pos, Nat.div_eq_of_lt hm_gt1,
        add_zero, add_zero] at hdiv
    exact h_rpow.comp_injective hg
  have hsum_fψ : Summable fψ := by
    have h_rpow : Summable (fun n : ℕ => (n : ℝ) ^ (-β)) :=
      Real.summable_nat_rpow.mpr (by linarith [hβ])
    let g : ℕ → ℕ := fun j => (m : ℕ) * j + r₀
    have hg : Function.Injective g := fun a b hab => by
      have hdiv := congrArg (· / (m : ℕ)) hab
      dsimp [g] at hdiv
      rwa [Nat.mul_add_div m.pos, Nat.mul_add_div m.pos, Nat.div_eq_of_lt hr₀_lt,
        add_zero, add_zero] at hdiv
    exact h_rpow.comp_injective hg
  have h_χ_eq :
      (∑' n : ℕ,
        if n = 0 then (0 : ℝ)
        else if (n : ZMod (m : ℕ)) * (χ.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
        then (n : ℝ) ^ (-β) else 0) = ∑' j : ℕ, fχ j := by
    let g : ℕ → ℕ := fun j => (m : ℕ) * j + 1
    have hg : Function.Injective g := fun a b hab => by
      have hdiv := congrArg (· / (m : ℕ)) hab
      dsimp [g] at hdiv
      rwa [Nat.mul_add_div m.pos, Nat.mul_add_div m.pos, Nat.div_eq_of_lt hm_gt1,
        add_zero, add_zero] at hdiv
    have hsupp :
        Function.support (fun n : ℕ =>
          if n = 0 then (0 : ℝ)
          else if (n : ZMod (m : ℕ)) * (χ.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
          then (n : ℝ) ^ (-β) else 0) ⊆ Set.range g := by
      intro n hn
      rw [Function.mem_support] at hn
      by_cases hn0 : n = 0
      · simp [hn0] at hn
      · have heq_z : (n : ZMod (m : ℕ)) * (χ.component m : ZMod (m : ℕ)) =
            (χ.component m : ZMod (m : ℕ)) := by
          by_contra hc
          simp [hn0, hc] at hn
        have hn1 : (n : ZMod (m : ℕ)) = 1 := by
          have := congrArg (· * ((χ.component m)⁻¹ : ZMod (m : ℕ))) heq_z
          simpa [mul_assoc] using this
        have hmod : n % (m : ℕ) = 1 % (m : ℕ) := by
          have := (ZMod.natCast_eq_natCast_iff n 1 (m : ℕ)).mp (by simpa using hn1)
          exact this
        rw [Nat.mod_eq_of_lt hm_gt1] at hmod
        refine ⟨n / (m : ℕ), ?_⟩
        dsimp [g]
        have hdm := Nat.div_add_mod n (m : ℕ)
        omega
    rw [← hg.tsum_eq hsupp]
    refine tsum_congr fun j => ?_
    have hne0 : g j ≠ 0 := by dsimp [g]; omega
    have hmod : ((g j : ℕ) : ZMod (m : ℕ)) = 1 := by
      dsimp [g]
      push_cast
      simp
    simp [hmod, fχ, g]
  have h_ψ_eq :
      (∑' n : ℕ,
        if n = 0 then (0 : ℝ)
        else if (n : ZMod (m : ℕ)) * (ψ.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
        then (n : ℝ) ^ (-β) else 0) = ∑' j : ℕ, fψ j := by
    let g : ℕ → ℕ := fun j => (m : ℕ) * j + r₀
    have hg : Function.Injective g := fun a b hab => by
      have hdiv := congrArg (· / (m : ℕ)) hab
      dsimp [g] at hdiv
      rwa [Nat.mul_add_div m.pos, Nat.mul_add_div m.pos, Nat.div_eq_of_lt hr₀_lt,
        add_zero, add_zero] at hdiv
    have hsupp :
        Function.support (fun n : ℕ =>
          if n = 0 then (0 : ℝ)
          else if (n : ZMod (m : ℕ)) * (ψ.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
          then (n : ℝ) ^ (-β) else 0) ⊆ Set.range g := by
      intro n hn
      rw [Function.mem_support] at hn
      by_cases hn0 : n = 0
      · simp [hn0] at hn
      · have heq_z : (n : ZMod (m : ℕ)) * (ψ.component m : ZMod (m : ℕ)) =
            (χ.component m : ZMod (m : ℕ)) := by
          by_contra hc
          simp [hn0, hc] at hn
        have hnu : (n : ZMod (m : ℕ)) = (r₀ : ZMod (m : ℕ)) := by
          let v : ZMod (m : ℕ) := ((ψ.component m)⁻¹ : (ZMod (m : ℕ))ˣ)
          have h_inv : (ψ.component m : ZMod (m : ℕ)) * v = 1 := by
            dsimp [v]
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          calc
            (n : ZMod (m : ℕ))
                = (n : ZMod (m : ℕ)) * ((ψ.component m : ZMod (m : ℕ)) * v) := by
                  rw [h_inv, mul_one]
            _ = ((n : ZMod (m : ℕ)) * (ψ.component m : ZMod (m : ℕ))) * v := by ring
            _ = (χ.component m : ZMod (m : ℕ)) * v := by rw [heq_z]
            _ = (u : ZMod (m : ℕ)) := by dsimp [u, v]
            _ = (r₀ : ZMod (m : ℕ)) := (ZMod.natCast_zmod_val _).symm
        have hmod : n % (m : ℕ) = r₀ % (m : ℕ) :=
          (ZMod.natCast_eq_natCast_iff n r₀ (m : ℕ)).mp hnu
        rw [Nat.mod_eq_of_lt hr₀_lt] at hmod
        refine ⟨n / (m : ℕ), ?_⟩
        dsimp [g]
        have hdm := Nat.div_add_mod n (m : ℕ)
        omega
    rw [← hg.tsum_eq hsupp]
    refine tsum_congr fun j => ?_
    have hne0 : g j ≠ 0 := by dsimp [g]; omega
    have hmod : ((g j : ℕ) : ZMod (m : ℕ)) * (ψ.component m : ZMod (m : ℕ)) =
        (χ.component m : ZMod (m : ℕ)) := by
      have hg_eq : ((g j : ℕ) : ZMod (m : ℕ)) = (u : ZMod (m : ℕ)) := by
        dsimp [g]
        push_cast
        simp [r₀]
      rw [hg_eq]
      change ((χ.component m * (ψ.component m)⁻¹ : (ZMod (m : ℕ))ˣ) : ZMod (m : ℕ)) *
          (ψ.component m : ZMod (m : ℕ)) = (χ.component m : ZMod (m : ℕ))
      rw [Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    dsimp [fψ, g] at hne0 hmod ⊢
    split_ifs
    · rfl
  rw [h_χ_eq, h_ψ_eq] at h_real_eq
  have hle : ∀ j : ℕ, fψ j ≤ fχ j := by
    intro j
    apply Real.rpow_le_rpow_of_nonpos
    · positivity
    · exact Nat.cast_le.mpr (by omega)
    · linarith [hβ]
  have hlt0 : fψ 0 < fχ 0 := by
    dsimp [fψ, fχ]
    simp only [zero_add, Nat.cast_one, Real.one_rpow]
    rw [Real.rpow_neg (Nat.cast_nonneg r₀)]
    have hr0_gt1_r : (1 : ℝ) < (r₀ : ℝ) := by exact_mod_cast hr₀_gt1
    have hpow_gt1 : (1 : ℝ) < (r₀ : ℝ) ^ β := Real.one_lt_rpow hr0_gt1_r (by linarith [hβ])
    exact inv_lt_one_of_one_lt₀ hpow_gt1
  have hlt_tsum : (∑' j : ℕ, fψ j) < (∑' j : ℕ, fχ j) :=
    hsum_fψ.tsum_lt_tsum hle hlt0 hsum_fχ
  linarith

/-- Exact primitive `p`-th root sum identity forced by `IsGroupRingHeckeKMS β φ` at every prime `p`. -/
theorem kms_groupRing_prime_primitive_avg {β : ℝ} {φ : AddMonoidAlgebra ℂ QModZ →ₗ[ℂ] ℂ}
    (hφ : IsGroupRingHeckeKMS β φ) (p : ℕ) (hp : Nat.Prime p) :
    ∑ k ∈ Finset.Ico 1 p, φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((k : ℚ) / p)) 1) =
      (p : ℂ) ^ (1 - (β : ℂ)) - 1 := by
  let pPos : ℕ+ := ⟨p, hp.pos⟩
  have hrec := hφ.hecke_avg pPos 0
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he0 : φ (AddMonoidAlgebra.single (QuotientAddGroup.mk 0) 1) = 1 := by
    change φ (AddMonoidAlgebra.single 0 1) = 1
    exact hφ.map_one
  have hmul := congrArg (fun z : ℂ => (p : ℂ) * z) hrec
  have hlhs :
      (p : ℂ) * (((pPos : ℂ)⁻¹) *
        ∑ k : Fin pPos, φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((0 + k.1) / pPos)) 1)) =
        ∑ k ∈ Finset.range p, φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((k : ℚ) / p)) 1) := by
    have hpcoe : (pPos : ℂ) = (p : ℂ) := rfl
    rw [hpcoe, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((0 + (k : ℚ)) / pPos)) 1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [pPos]
  have hsplit :
      ∑ k ∈ Finset.range p, φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((k : ℚ) / p)) 1) =
        1 + ∑ k ∈ Finset.Ico 1 p, φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((k : ℚ) / p)) 1) := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    have hs := Finset.add_sum_erase (Finset.range p)
      (fun k => φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((k : ℚ) / p)) 1)) h0
    have herase : (Finset.range p).erase 0 = Finset.Ico 1 p := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [herase] at hs
    have hzero_arg : (((0 : ℕ) : ℚ) / (p : ℚ)) = 0 := by simp
    rw [hzero_arg, he0] at hs
    exact hs.symm
  have hrhs :
      (p : ℂ) * (((pPos : ℂ) ^ (-(β : ℂ))) *
        φ (AddMonoidAlgebra.single (QuotientAddGroup.mk 0) 1)) = (p : ℂ) ^ (1 - (β : ℂ)) := by
    have hcp : (p : ℂ) ^ (1 : ℂ) * (p : ℂ) ^ (-(β : ℂ)) = (p : ℂ) ^ (1 - (β : ℂ)) := by
      rw [← Complex.cpow_add 1 (-(β : ℂ)) hp_ne, sub_eq_add_neg]
    rw [Complex.cpow_one] at hcp
    have hpcoe : (pPos : ℂ) = (p : ℂ) := rfl
    rw [hpcoe, he0, mul_one, hcp]
  rw [hlhs, hsplit, hrhs] at hmul
  exact eq_sub_of_add_eq' hmul

/-- Critical `β = 1` collapse: for any `φ` satisfying `IsGroupRingHeckeKMS 1 φ`, the sum over
primitive `p`-th roots vanishes identically at every prime `p`. -/
theorem kms_groupRing_critical_collapse {φ : AddMonoidAlgebra ℂ QModZ →ₗ[ℂ] ℂ}
    (hφ : IsGroupRingHeckeKMS 1 φ) (p : ℕ) (hp : Nat.Prime p) :
    ∑ k ∈ Finset.Ico 1 p, φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((k : ℚ) / p)) 1) = 0 := by
  rw [kms_groupRing_prime_primitive_avg hφ p hp]
  simp

/-- Any Galois-invariant `IsGroupRingHeckeKMS β φ` state on `p`-th roots of unity is uniquely
pinned to `(p^{1-β} - 1) / (p - 1)`. -/
theorem kms_groupRing_prime_symmetric_unique {β : ℝ} {φ : AddMonoidAlgebra ℂ QModZ →ₗ[ℂ] ℂ}
    (hφ : IsGroupRingHeckeKMS β φ) (p : ℕ) (hp : Nat.Prime p) (c : ℂ)
    (hgal : ∀ k ∈ Finset.Ico 1 p,
      φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((k : ℚ) / p)) 1) = c) :
    c = ((p : ℂ) ^ (1 - (β : ℂ)) - 1) / ((p : ℂ) - 1) := by
  have hsum := kms_groupRing_prime_primitive_avg hφ p hp
  have hcongr :
      ∑ k ∈ Finset.Ico 1 p, φ (AddMonoidAlgebra.single (QuotientAddGroup.mk ((k : ℚ) / p)) 1) =
        (p - 1 : ℕ) * c := by
    rw [Finset.sum_congr rfl hgal, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hcongr] at hsum
  have hp1 : 1 ≤ p := hp.one_le
  have hpm1_ne : ((p : ℂ) - 1) ≠ 0 := by
    intro h0
    have hpeq : (p : ℂ) = 1 := sub_eq_zero.mp h0
    have hp_nat : p = 1 := by exact_mod_cast hpeq
    exact hp.ne_one hp_nat
  have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [hcast] at hsum
  exact eq_div_of_mul_eq hpm1_ne (by rw [mul_comm, hsum])

/-- Constructive symmetric group-ring functional (`1` at `0 ∈ ℚ/ℤ`, `0` elsewhere), realizing
the unique Galois-invariant `β = 1` Hecke KMS state. -/
def bcHighTempGroupRingFunctional : AddMonoidAlgebra ℂ QModZ →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun γ : QModZ => if γ = 0 then (1 : ℂ) else 0)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp]
theorem bcHighTempGroupRingFunctional_single (γ : QModZ) (c : ℂ) :
    bcHighTempGroupRingFunctional (AddMonoidAlgebra.single γ c) =
      if γ = 0 then c else 0 := by
  simp [bcHighTempGroupRingFunctional, Finsupp.linearCombination_single]

/-- `bcHighTempGroupRingFunctional` is invariant under the entire `ProfiniteUnits` Galois action. -/
theorem bcHighTempGroupRingFunctional_galois_invariant (χ : ProfiniteUnits)
    (x : AddMonoidAlgebra ℂ QModZ) :
    bcHighTempGroupRingFunctional (profiniteUnitsGroupRingAut χ x) =
      bcHighTempGroupRingFunctional x := by
  induction x using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add γ c f _ _ ih =>
      rw [map_add, map_add, map_add, ih, profiniteUnitsGroupRingAut_single,
        bcHighTempGroupRingFunctional_single, bcHighTempGroupRingFunctional_single]
      have h0 : (profiniteUnitsActQModZ χ).toAdd γ = 0 ↔ γ = 0 :=
        (profiniteUnitsActQModZ χ).toAdd.map_eq_zero_iff
      simp [h0]

/-- `bcHighTempGroupRingFunctional` constructively satisfies `IsGroupRingHeckeKMS 1`. -/
theorem bcHighTempGroupRingFunctional_isGroupRingHeckeKMS_one :
    IsGroupRingHeckeKMS 1 bcHighTempGroupRingFunctional where
  map_one := by
    change bcHighTempGroupRingFunctional (AddMonoidAlgebra.single 0 1) = 1
    simp
  hecke_avg n r := by
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
    have hn_pos : 0 < (n : ℕ) := n.pos
    have hpow : (n : ℂ) ^ (-(1 : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
      simp [Complex.cpow_neg_one]
    rw [hpow]
    simp only [bcHighTempGroupRingFunctional_single]
    by_cases hr0 : QuotientAddGroup.mk r = (0 : QModZ)
    · simp only [hr0, ↓reduceIte, mul_one]
      have hr_int : r ∈ AddSubgroup.zmultiples (1 : ℚ) := (QuotientAddGroup.eq_zero_iff r).mp hr0
      rcases hr_int with ⟨t, ht⟩
      have htr : (t : ℚ) = r := by simpa using ht
      have hsum1 :
          ∑ k : Fin n,
            (if (QuotientAddGroup.mk ((r + k.1) / n) : QModZ) = 0 then (1 : ℂ) else 0) = 1 := by
        let k0 : Fin n := ⟨((-t).emod (n : ℤ)).toNat, by
          have hn_z : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn_pos
          have hmod_lt : (-t).emod (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos (-t) hn_z
          have hmod_nn : 0 ≤ (-t).emod (n : ℤ) := Int.emod_nonneg (-t) (by omega)
          omega⟩
        have hk0_mem : (QuotientAddGroup.mk ((r + k0.1) / n) : QModZ) = 0 := by
          rw [QuotientAddGroup.eq_zero_iff]
          have hmod_nn : 0 ≤ (-t).emod (n : ℤ) := Int.emod_nonneg (-t) (by omega)
          have hk0_z : (k0.1 : ℤ) = (-t).emod (n : ℤ) := Int.toNat_of_nonneg hmod_nn
          have hdvd : (n : ℤ) ∣ (t + k0.1) := by
            rw [hk0_z]
            refine Int.dvd_of_emod_eq_zero ?_
            change (t + (-t) % (n : ℤ)) % (n : ℤ) = 0
            rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
            simp
          rcases hdvd with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have hn_ne_q : (n : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
          have hq_q : (t : ℚ) + (k0.1 : ℚ) = (n : ℚ) * (q : ℚ) := by exact_mod_cast hq
          calc
            q • (1 : ℚ) = (q : ℚ) := by simp
            _ = (r + k0.1) / n := by
                  rw [← htr]
                  field_simp [hn_ne_q]
                  linarith
        have h_unique : ∀ k : Fin n,
            (QuotientAddGroup.mk ((r + k.1) / n) : QModZ) = 0 ↔ k = k0 := by
          intro k
          constructor
          · intro hk
            rw [QuotientAddGroup.eq_zero_iff] at hk
            rcases hk with ⟨q, hq⟩
            have hq' : (r + k.1) / n = (q : ℚ) := by simpa using hq.symm
            have hn_ne_q : (n : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
            have hq_q : (t : ℚ) + (k.1 : ℚ) = (q : ℚ) * (n : ℚ) := by
              rw [htr]
              field_simp [hn_ne_q] at hq'
              linarith
            have hq_z : t + (k.1 : ℤ) = q * (n : ℤ) := by exact_mod_cast hq_q
            have hk_mod : (k.1 : ℤ) = (-t).emod (n : ℤ) := by
              have hk_lt : (k.1 : ℤ) < (n : ℤ) := by exact_mod_cast k.isLt
              have hk_nn : (0 : ℤ) ≤ (k.1 : ℤ) := Int.natCast_nonneg _
              have heq_mod : (k.1 : ℤ) = q * (n : ℤ) + (-t) := by omega
              have h_neg_mod : (-t).emod (n : ℤ) = (k.1 : ℤ) := by
                have hk_m : (k.1 : ℤ) % (n : ℤ) = (k.1 : ℤ) := Int.emod_eq_of_lt hk_nn hk_lt
                change (-t) % (n : ℤ) = (k.1 : ℤ)
                rw [← hk_m, heq_mod, Int.add_emod, Int.mul_emod_left, zero_add, Int.emod_emod]
              exact h_neg_mod.symm
            ext
            have hmod_nn : 0 ≤ (-t).emod (n : ℤ) := Int.emod_nonneg (-t) (by omega)
            have hk0_z : (k0.1 : ℤ) = (-t).emod (n : ℤ) := Int.toNat_of_nonneg hmod_nn
            omega
          · intro hk
            subst hk
            exact hk0_mem
        have hs :
            ∑ k : Fin n,
              (if (QuotientAddGroup.mk ((r + k.1) / n) : QModZ) = 0 then (1 : ℂ) else 0) =
              ∑ k : Fin n, if k = k0 then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [if_congr (h_unique k) rfl rfl]
        rw [hs, Finset.sum_ite_eq']
        simp
      rw [hsum1, mul_one]
    · simp only [hr0, ↓reduceIte, mul_zero]
      have hzero :
          ∀ k : Fin n, (QuotientAddGroup.mk ((r + k.1) / n) : QModZ) ≠ 0 := by
        intro k hk
        apply hr0
        rw [QuotientAddGroup.eq_zero_iff] at hk ⊢
        rcases hk with ⟨q, hq⟩
        have hq' : (r + k.1) / n = (q : ℚ) := by simpa using hq.symm
        have hn_ne_q : (n : ℚ) ≠ 0 := by exact_mod_cast n.ne_zero
        have hq_q : r + (k.1 : ℚ) = (q : ℚ) * (n : ℚ) := by
          field_simp [hn_ne_q] at hq'
          linarith
        refine ⟨q * (n : ℤ) - (k.1 : ℤ), ?_⟩
        dsimp only
        rw [zsmul_eq_mul, mul_one]
        push_cast
        linarith
      have hsum0 :
          ∑ k : Fin n,
            (if (QuotientAddGroup.mk ((r + k.1) / n) : QModZ) = 0 then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hzero k]
      rw [hsum0, mul_zero]

/-- High-temperature divergence (`β ≤ 1`): the harmonic/Dirichlet weight sum `∑ n^{-β}` diverges. -/
theorem bc_groupRing_le_one_not_summable {β : ℝ} (hβ : β ≤ 1) :
    ¬ Summable (fun n : ℕ => (n : ℝ) ^ (-β)) :=
  not_summable_rpow_neg_of_le_one hβ

end InfoGeometry.Arithmetic.BostConnesGroupRingInductiveLimit
