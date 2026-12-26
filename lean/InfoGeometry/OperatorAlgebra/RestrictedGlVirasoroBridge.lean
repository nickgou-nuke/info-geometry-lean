/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle
import InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension
import InfoGeometry.OperatorAlgebra.PeirceTangentTraceForm
import InfoGeometry.External.Virasoro.IsCentralExtension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# VirasoroProject Bridge for `gl_res(A, P, I₂)` and the Pressley–Segal / Schwinger 2-Cocycle

Connects the characteristic-free ring formalization
(`InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle`), the Peirce supergrading
(`InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension`), the PR #532 KKS form
(`InfoGeometry.OperatorAlgebra.PeirceTangentTraceForm`), and `VirasoroProject.CentralExtension`:

1. `SchattenLinearData 𝕜 A 𝓪` packages a `𝕜`-linear trace functional `τₗ : A →ₗ[𝕜] 𝓪`
   with `τ_comm_I1` restricted strictly to `I1` (so `P` need not lie in `I1`).
2. `GRes S` carries `[LieRing (GRes S)]` and `[LieAlgebra 𝕜 (GRes S)]`.
3. `schwingerLieTwoCocycle S : VirasoroProject.LieTwoCocycle 𝕜 (GRes S) 𝓪` plugs
   directly into `VirasoroProject.LieTwoCocycle.CentralExtension` and
   `VirasoroProject.LieAlgebra.IsCentralExtension`.
4. `schwingerCocycle_eq_peirceOdd_trace` and `schwingerCocycle_eq_neg_kks` establish the
   exact sign match `ω_P(x, y) = ω_PS(x, y) = -τ ((2 P - 1) [x, P] [y, P])` with PR #532.
5. `schwingerLieTwoCocycle_mem_coboundary_of_P_mem_I1` and
   `schwingerLieTwoCocycle_not_mem_coboundary_of_commute` classify triviality vs.
   nontriviality in `VirasoroProject.LieTwoCohomology`.
-/

namespace InfoGeometry.OperatorAlgebra.RestrictedGlVirasoroBridge

open InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle
open InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension
open InfoGeometry.OperatorAlgebra.PeirceTangentTraceForm

universe u

/-- Linearized Schatten-Peirce ideal triple over a commutative base ring `𝕜`, with `A` an
associative `𝕜`-algebra and `𝓪` a `𝕜`-module (`𝕜, A, 𝓪 : Type u` matching `VirasoroProject`).
Trace cyclicity is assumed **only** on `I1`. -/
structure SchattenLinearData (𝕜 A 𝓪 : Type u)
    [CommRing 𝕜] [Ring A] [Algebra 𝕜 A] [AddCommGroup 𝓪] [Module 𝕜 𝓪] where
  P : A
  idem : P * P = P
  I1 : AddSubgroup A
  I2 : AddSubgroup A
  I1_mul_left : ∀ (a : A) {k : A}, k ∈ I1 → a * k ∈ I1
  I1_mul_right : ∀ {k : A} (a : A), k ∈ I1 → k * a ∈ I1
  I2_mul_left : ∀ (a : A) {u : A}, u ∈ I2 → a * u ∈ I2
  I2_mul_right : ∀ {u : A} (a : A), u ∈ I2 → u * a ∈ I2
  I2_mul_I2 : ∀ {u v : A}, u ∈ I2 → v ∈ I2 → u * v ∈ I1
  τₗ : A →ₗ[𝕜] 𝓪
  τ_comm_I1 : ∀ (a : A) {k : A}, k ∈ I1 → τₗ (a * k) = τₗ (k * a)

namespace SchattenLinearData

variable {𝕜 A 𝓪 : Type u}
variable [CommRing 𝕜] [Ring A] [Algebra 𝕜 A] [AddCommGroup 𝓪] [Module 𝕜 𝓪]
variable (S : SchattenLinearData 𝕜 A 𝓪)

/-- Forgetful view as a characteristic-free `SchattenPeirceData`. -/
def toPeirce : SchattenPeirceData A 𝓪 where
  P := S.P
  idem := S.idem
  I1 := S.I1
  I2 := S.I2
  I1_mul_left := S.I1_mul_left
  I1_mul_right := S.I1_mul_right
  I2_mul_left := S.I2_mul_left
  I2_mul_right := S.I2_mul_right
  I2_mul_I2 := S.I2_mul_I2
  τ := S.τₗ.toAddMonoidHom
  τ_comm_I1 := S.τ_comm_I1

/-- Bridge from `SchattenLinearData` to `SchattenIdealPair` in
`RestrictedGlCentralExtension`, given Hilbert–Schmidt cyclicity on `I2 × I2`. -/
def toIdealPair
    (hHS_cyc : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τₗ (u * v) = S.τₗ (v * u)) :
    SchattenIdealPair A 𝓪 where
  InHS u := u ∈ S.I2
  InTC t := t ∈ S.I1
  zero_HS := S.I2.zero_mem
  add_HS := S.I2.add_mem
  neg_HS := S.I2.neg_mem
  mul_left_HS := fun a _ hu => S.I2_mul_left a hu
  mul_right_HS := fun a hu => S.I2_mul_right a hu
  zero_TC := S.I1.zero_mem
  add_TC := S.I1.add_mem
  neg_TC := S.I1.neg_mem
  mul_left_TC := fun a _ ht => S.I1_mul_left a ht
  mul_right_TC := fun a ht => S.I1_mul_right a ht
  mul_HS_mem_TC := fun hu hv => S.I2_mul_I2 hu hv
  tr := S.τₗ
  tr_add := fun _ _ => S.τₗ.map_add _ _
  tr_neg := fun _ => S.τₗ.map_neg _
  tr_cyclic_HS := fun hu hv => hHS_cyc hu hv
  tr_cyclic_TC := fun a _ ht => S.τ_comm_I1 a ht

theorem inGRes_zero : S.toPeirce.inGRes 0 := by
  change S.P * 0 - 0 * S.P ∈ S.I2
  rw [mul_zero, zero_mul, sub_self]
  exact S.I2.zero_mem

theorem inGRes_add {x y : A} (hx : S.toPeirce.inGRes x) (hy : S.toPeirce.inGRes y) :
    S.toPeirce.inGRes (x + y) := by
  change S.P * (x + y) - (x + y) * S.P ∈ S.I2
  have hid : S.P * (x + y) - (x + y) * S.P =
      (S.P * x - x * S.P) + (S.P * y - y * S.P) := by noncomm_ring
  rw [hid]
  exact S.I2.add_mem hx hy

theorem inGRes_neg {x : A} (hx : S.toPeirce.inGRes x) :
    S.toPeirce.inGRes (-x) := by
  change S.P * (-x) - (-x) * S.P ∈ S.I2
  have hid : S.P * (-x) - (-x) * S.P = -(S.P * x - x * S.P) := by noncomm_ring
  rw [hid]
  exact S.I2.neg_mem hx

theorem inGRes_smul (c : 𝕜) {x : A} (hx : S.toPeirce.inGRes x) :
    S.toPeirce.inGRes (c • x) := by
  change S.P * (c • x) - (c • x) * S.P ∈ S.I2
  have hcomm : S.P * (c • x) - (c • x) * S.P =
      algebraMap 𝕜 A c * (S.P * x - x * S.P) := by
    rw [Algebra.smul_def]
    calc S.P * (algebraMap 𝕜 A c * x) - (algebraMap 𝕜 A c * x) * S.P
        = (S.P * algebraMap 𝕜 A c) * x - algebraMap 𝕜 A c * (x * S.P) := by noncomm_ring
      _ = (algebraMap 𝕜 A c * S.P) * x - algebraMap 𝕜 A c * (x * S.P) := by
            rw [← Algebra.commutes c S.P]
      _ = algebraMap 𝕜 A c * (S.P * x - x * S.P) := by noncomm_ring
  rw [hcomm]
  exact S.I2_mul_left (algebraMap 𝕜 A c) hx

theorem inGRes_iff_inGlRes
    (hHS_cyc : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τₗ (u * v) = S.τₗ (v * u)) (x : A) :
    S.toPeirce.inGRes x ↔ InGlRes (S.toIdealPair hHS_cyc) S.P x := by
  dsimp [SchattenPeirceData.inGRes, InGlRes, toPeirce, toIdealPair, peirceOdd]
  constructor
  · intro hx
    have hpxq := S.toPeirce.pxq_mem_I2 hx
    have hqxp := S.toPeirce.qxp_mem_I2 hx
    change S.P * x * S.toPeirce.Q ∈ S.I2 at hpxq
    change S.toPeirce.Q * x * S.P ∈ S.I2 at hqxp
    dsimp [SchattenPeirceData.Q, toPeirce] at hpxq hqxp
    exact S.I2.add_mem hpxq hqxp
  · intro hx
    have hcom : S.P * x - x * S.P =
        S.P * (S.P * x * (1 - S.P) + (1 - S.P) * x * S.P) -
          (S.P * x * (1 - S.P) + (1 - S.P) * x * S.P) * S.P := by
      have hid := S.idem
      have hPQ : S.P * (1 - S.P) = 0 := by
        calc S.P * (1 - S.P) = S.P - S.P * S.P := by noncomm_ring
          _ = 0 := by rw [hid, sub_self]
      have hQP : (1 - S.P) * S.P = 0 := by
        calc (1 - S.P) * S.P = S.P - S.P * S.P := by noncomm_ring
          _ = 0 := by rw [hid, sub_self]
      have hA1 : S.P * (S.P * x * (1 - S.P) + (1 - S.P) * x * S.P) = S.P * x * (1 - S.P) := by
        calc S.P * (S.P * x * (1 - S.P) + (1 - S.P) * x * S.P)
            = (S.P * S.P) * x * (1 - S.P) + (S.P * (1 - S.P)) * (x * S.P) := by noncomm_ring
          _ = S.P * x * (1 - S.P) := by rw [hid, hPQ]; noncomm_ring
      have hA2 : (S.P * x * (1 - S.P) + (1 - S.P) * x * S.P) * S.P = (1 - S.P) * x * S.P := by
        calc (S.P * x * (1 - S.P) + (1 - S.P) * x * S.P) * S.P
            = S.P * x * ((1 - S.P) * S.P) + (1 - S.P) * x * (S.P * S.P) := by noncomm_ring
          _ = (1 - S.P) * x * S.P := by rw [hQP, hid]; noncomm_ring
      rw [hA1, hA2]
      noncomm_ring
    rw [hcom]
    exact S.I2.sub_mem (S.I2_mul_left S.P hx) (S.I2_mul_right S.P hx)

end SchattenLinearData

/-- Carrier of the restricted Lie algebra `g_res(P, I₂)` attached to `S`. -/
@[ext]
structure GRes {𝕜 A 𝓪 : Type u}
    [CommRing 𝕜] [Ring A] [Algebra 𝕜 A] [AddCommGroup 𝓪] [Module 𝕜 𝓪]
    (S : SchattenLinearData 𝕜 A 𝓪) where
  val : A
  mem : S.toPeirce.inGRes val

namespace GRes

variable {𝕜 A 𝓪 : Type u}
variable [CommRing 𝕜] [Ring A] [Algebra 𝕜 A] [AddCommGroup 𝓪] [Module 𝕜 𝓪]
variable {S : SchattenLinearData 𝕜 A 𝓪}

instance : Zero (GRes S) := ⟨⟨0, S.inGRes_zero⟩⟩
instance : Add (GRes S) := ⟨fun x y => ⟨x.val + y.val, S.inGRes_add x.mem y.mem⟩⟩
instance : Neg (GRes S) := ⟨fun x => ⟨-x.val, S.inGRes_neg x.mem⟩⟩
instance : Sub (GRes S) := ⟨fun x y => ⟨x.val - y.val,
  by rw [sub_eq_add_neg]; exact S.inGRes_add x.mem (S.inGRes_neg y.mem)⟩⟩
instance : SMul 𝕜 (GRes S) := ⟨fun c x => ⟨c • x.val, S.inGRes_smul c x.mem⟩⟩

@[simp] lemma zero_val : (0 : GRes S).val = 0 := rfl
@[simp] lemma add_val (x y : GRes S) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val (x : GRes S) : (-x).val = -x.val := rfl
@[simp] lemma sub_val (x y : GRes S) : (x - y).val = x.val - y.val := rfl
@[simp] lemma smul_val (c : 𝕜) (x : GRes S) : (c • x).val = c • x.val := rfl

instance : AddCommGroup (GRes S) where
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _

instance : Module 𝕜 (GRes S) where
  one_smul x := by ext; exact one_smul _ _
  mul_smul a b x := by ext; exact mul_smul _ _ _
  smul_zero a := by ext; exact smul_zero _
  smul_add a x y := by ext; exact smul_add _ _ _
  add_smul a b x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

instance : Bracket (GRes S) (GRes S) :=
  ⟨fun x y => ⟨x.val * y.val - y.val * x.val, S.toPeirce.inGRes_lie x.mem y.mem⟩⟩

@[simp] lemma lie_val (x y : GRes S) : ⁅x, y⁆.val = x.val * y.val - y.val * x.val := rfl

instance : LieRing (GRes S) where
  add_lie x y z := by ext; simp [lie_val]; noncomm_ring
  lie_add x y z := by ext; simp [lie_val]; noncomm_ring
  lie_self x := by ext; simp [lie_val]
  leibniz_lie x y z := by ext; simp [lie_val]; noncomm_ring

instance : LieAlgebra 𝕜 (GRes S) where
  lie_smul c x y := by
    ext
    simp only [lie_val, smul_val]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

end GRes

section CocycleAndVirasoro

variable {𝕜 A 𝓪 : Type u}
variable [CommRing 𝕜] [Ring A] [Algebra 𝕜 A] [AddCommGroup 𝓪] [Module 𝕜 𝓪]
variable (S : SchattenLinearData 𝕜 A 𝓪)

/-- Exact equality between the characteristic-free Schwinger 2-cocycle and the
Peirce-odd Pressley–Segal trace formula `ω_PS(x, y) = τ((2 P - 1) * x₁ * y₁)` under
Hilbert–Schmidt cyclicity on `I2 × I2`. -/
theorem schwingerCocycle_eq_peirceOdd_trace
    (hHS_cyc : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τₗ (u * v) = S.τₗ (v * u))
    {x y : A} (hx : S.toPeirce.inGRes x) (hy : S.toPeirce.inGRes y) :
    S.toPeirce.schwingerCocycle x y =
      omegaPS (S.toIdealPair hHS_cyc) S.P x y := by
  have hSleft : cartanS S.P * peirceOdd S.P x =
      S.P * x * (1 - S.P) - (1 - S.P) * x * S.P := by
    dsimp [cartanS, peirceOdd]
    have hPQ : S.P * (1 - S.P) = 0 := by
      calc S.P * (1 - S.P) = S.P - S.P * S.P := by noncomm_ring
        _ = 0 := by rw [S.idem, sub_self]
    have hSL_P : (2 * S.P - 1) * S.P = S.P := by
      calc (2 * S.P - 1) * S.P = (S.P + S.P - 1) * S.P := by rw [two_mul]
        _ = S.P * S.P + S.P * S.P - S.P := by noncomm_ring
        _ = S.P := by rw [S.idem]; abel
    have hSL_Q : (2 * S.P - 1) * (1 - S.P) = -(1 - S.P) := by
      calc (2 * S.P - 1) * (1 - S.P) = (S.P + S.P - 1) * (1 - S.P) := by rw [two_mul]
        _ = S.P * (1 - S.P) + S.P * (1 - S.P) - (1 - S.P) := by noncomm_ring
        _ = -(1 - S.P) := by rw [hPQ]; abel
    calc (2 * S.P - 1) * (S.P * x * (1 - S.P) + (1 - S.P) * x * S.P)
        = ((2 * S.P - 1) * S.P) * (x * (1 - S.P)) +
            ((2 * S.P - 1) * (1 - S.P)) * (x * S.P) := by noncomm_ring
      _ = S.P * (x * (1 - S.P)) + (-(1 - S.P)) * (x * S.P) := by rw [hSL_P, hSL_Q]
      _ = S.P * x * (1 - S.P) - (1 - S.P) * x * S.P := by noncomm_ring
  have hQ : (1 - S.P) * (1 - S.P) = 1 - S.P := by
    calc (1 - S.P) * (1 - S.P) = 1 - S.P - S.P + S.P * S.P := by noncomm_ring
      _ = 1 - S.P := by rw [S.idem]; abel
  have hPQ : S.P * (1 - S.P) = 0 := by
    calc S.P * (1 - S.P) = S.P - S.P * S.P := by noncomm_ring
      _ = 0 := by rw [S.idem, sub_self]
  have hQP : (1 - S.P) * S.P = 0 := by
    calc (1 - S.P) * S.P = S.P - S.P * S.P := by noncomm_ring
      _ = 0 := by rw [S.idem, sub_self]
  have hSxy : cartanS S.P * peirceOdd S.P x * peirceOdd S.P y =
      (S.P * x * (1 - S.P)) * ((1 - S.P) * y * S.P) -
        ((1 - S.P) * x * S.P) * (S.P * y * (1 - S.P)) := by
    rw [hSleft]
    dsimp [peirceOdd]
    calc (S.P * x * (1 - S.P) - (1 - S.P) * x * S.P) *
            (S.P * y * (1 - S.P) + (1 - S.P) * y * S.P)
        = S.P * x * ((1 - S.P) * S.P) * y * (1 - S.P) +
            S.P * x * ((1 - S.P) * (1 - S.P)) * y * S.P -
            (1 - S.P) * x * (S.P * S.P) * y * (1 - S.P) -
            (1 - S.P) * x * (S.P * (1 - S.P)) * y * S.P := by noncomm_ring
      _ = 0 + S.P * x * (1 - S.P) * y * S.P - (1 - S.P) * x * S.P * y * (1 - S.P) - 0 := by
            rw [hQP, hQ, S.idem, hPQ]; noncomm_ring
      _ = (S.P * x * (1 - S.P)) * ((1 - S.P) * y * S.P) -
            ((1 - S.P) * x * S.P) * (S.P * y * (1 - S.P)) := by
            have ha : S.P * x * (1 - S.P) * y * S.P =
                (S.P * x * (1 - S.P)) * ((1 - S.P) * y * S.P) := by
              calc S.P * x * (1 - S.P) * y * S.P
                  = S.P * x * ((1 - S.P) * (1 - S.P)) * y * S.P := by rw [hQ]
                _ = (S.P * x * (1 - S.P)) * ((1 - S.P) * y * S.P) := by noncomm_ring
            have hb : (1 - S.P) * x * S.P * y * (1 - S.P) =
                ((1 - S.P) * x * S.P) * (S.P * y * (1 - S.P)) := by
              calc (1 - S.P) * x * S.P * y * (1 - S.P)
                  = (1 - S.P) * x * (S.P * S.P) * y * (1 - S.P) := by rw [S.idem]
                _ = ((1 - S.P) * x * S.P) * (S.P * y * (1 - S.P)) := by noncomm_ring
            rw [ha, hb]
            abel
  dsimp [omegaPS, SchattenLinearData.toIdealPair]
  rw [hSxy, map_sub]
  have hqxp : (1 - S.P) * x * S.P ∈ S.I2 := S.toPeirce.qxp_mem_I2 hx
  have hpyq : S.P * y * (1 - S.P) ∈ S.I2 := S.toPeirce.pxq_mem_I2 hy
  have hcyc : S.τₗ (((1 - S.P) * x * S.P) * (S.P * y * (1 - S.P))) =
      S.τₗ ((S.P * y * (1 - S.P)) * ((1 - S.P) * x * S.P)) :=
    hHS_cyc hqxp hpyq
  rw [hcyc]
  rfl

/-- Exact sign agreement with PR #532's KKS orientation:
`ω_P(x, y) = -τ ((2 P - 1) * [x, P] * [y, P])` on `g_res(P, I₂)`. -/
theorem schwingerCocycle_eq_neg_kks
    (hHS_cyc : ∀ {u v : A}, u ∈ S.I2 → v ∈ S.I2 → S.τₗ (u * v) = S.τₗ (v * u))
    {x y : A} (hx : S.toPeirce.inGRes x) (hy : S.toPeirce.inGRes y) :
    S.toPeirce.schwingerCocycle x y =
      -S.τₗ (cartanS S.P * (x * S.P - S.P * x) * (y * S.P - S.P * y)) := by
  have hPQ : S.P * (1 - S.P) = 0 := by
    calc S.P * (1 - S.P) = S.P - S.P * S.P := by noncomm_ring
      _ = 0 := by rw [S.idem, sub_self]
  have hQP : (1 - S.P) * S.P = 0 := by
    calc (1 - S.P) * S.P = S.P - S.P * S.P := by noncomm_ring
      _ = 0 := by rw [S.idem, sub_self]
  have hQ : (1 - S.P) * (1 - S.P) = 1 - S.P := by
    calc (1 - S.P) * (1 - S.P) = 1 - S.P - S.P + S.P * S.P := by noncomm_ring
      _ = 1 - S.P := by rw [S.idem]; abel
  have hSL_P : (2 * S.P - 1) * S.P = S.P := by
    calc (2 * S.P - 1) * S.P = (S.P + S.P - 1) * S.P := by rw [two_mul]
      _ = S.P * S.P + S.P * S.P - S.P := by noncomm_ring
      _ = S.P := by rw [S.idem]; abel
  have hSL_Q : (2 * S.P - 1) * (1 - S.P) = -(1 - S.P) := by
    calc (2 * S.P - 1) * (1 - S.P) = (S.P + S.P - 1) * (1 - S.P) := by rw [two_mul]
      _ = S.P * (1 - S.P) + S.P * (1 - S.P) - (1 - S.P) := by noncomm_ring
      _ = -(1 - S.P) := by rw [hPQ]; abel
  have hcomm_decomp : ∀ w : A, w * S.P - S.P * w =
      (1 - S.P) * w * S.P - S.P * w * (1 - S.P) := by
    intro w; noncomm_ring
  have hprod : cartanS S.P * (x * S.P - S.P * x) * (y * S.P - S.P * y) =
      -(cartanS S.P * peirceOdd S.P x * peirceOdd S.P y) := by
    rw [hcomm_decomp x, hcomm_decomp y]
    have hL1 : cartanS S.P * ((1 - S.P) * x * S.P - S.P * x * (1 - S.P)) =
        -(1 - S.P) * x * S.P - S.P * x * (1 - S.P) := by
      dsimp [cartanS]
      calc (2 * S.P - 1) * ((1 - S.P) * x * S.P - S.P * x * (1 - S.P))
          = ((2 * S.P - 1) * (1 - S.P)) * (x * S.P) -
              ((2 * S.P - 1) * S.P) * (x * (1 - S.P)) := by noncomm_ring
        _ = (-(1 - S.P)) * (x * S.P) - S.P * (x * (1 - S.P)) := by rw [hSL_Q, hSL_P]
        _ = -(1 - S.P) * x * S.P - S.P * x * (1 - S.P) := by noncomm_ring
    have hL2 : cartanS S.P * peirceOdd S.P x =
        S.P * x * (1 - S.P) - (1 - S.P) * x * S.P := by
      dsimp [cartanS, peirceOdd]
      calc (2 * S.P - 1) * (S.P * x * (1 - S.P) + (1 - S.P) * x * S.P)
          = ((2 * S.P - 1) * S.P) * (x * (1 - S.P)) +
              ((2 * S.P - 1) * (1 - S.P)) * (x * S.P) := by noncomm_ring
        _ = S.P * (x * (1 - S.P)) + (-(1 - S.P)) * (x * S.P) := by rw [hSL_P, hSL_Q]
        _ = S.P * x * (1 - S.P) - (1 - S.P) * x * S.P := by noncomm_ring
    rw [hL1, hL2]
    dsimp [peirceOdd]
    calc (-(1 - S.P) * x * S.P - S.P * x * (1 - S.P)) *
            ((1 - S.P) * y * S.P - S.P * y * (1 - S.P))
        = -((1 - S.P) * x * (S.P * (1 - S.P)) * y * S.P) +
            (1 - S.P) * x * (S.P * S.P) * y * (1 - S.P) -
            S.P * x * ((1 - S.P) * (1 - S.P)) * y * S.P +
            S.P * x * ((1 - S.P) * S.P) * y * (1 - S.P) := by noncomm_ring
      _ = (1 - S.P) * x * S.P * y * (1 - S.P) - S.P * x * (1 - S.P) * y * S.P := by
            rw [hPQ, S.idem, hQ, hQP]; noncomm_ring
      _ = -(S.P * x * ((1 - S.P) * S.P) * y * (1 - S.P) +
              S.P * x * ((1 - S.P) * (1 - S.P)) * y * S.P -
              (1 - S.P) * x * (S.P * S.P) * y * (1 - S.P) -
              (1 - S.P) * x * (S.P * (1 - S.P)) * y * S.P) := by
            rw [hQP, hQ, S.idem, hPQ]; noncomm_ring
      _ = -((S.P * x * (1 - S.P) - (1 - S.P) * x * S.P) *
              (S.P * y * (1 - S.P) + (1 - S.P) * y * S.P)) := by noncomm_ring
  rw [schwingerCocycle_eq_peirceOdd_trace S hHS_cyc hx hy]
  dsimp [omegaPS, SchattenLinearData.toIdealPair]
  rw [hprod, S.τₗ.map_neg, neg_neg]

/-- Package `S.toPeirce.schwingerCocycle` as a genuine `VirasoroProject.LieTwoCocycle` on
the restricted Lie algebra `GRes S`. -/
def schwingerLieTwoCocycle : VirasoroProject.LieTwoCocycle 𝕜 (GRes S) 𝓪 where
  toBilin :=
    { toFun := fun x =>
        { toFun := fun y => S.toPeirce.schwingerCocycle x.val y.val
          map_add' := fun y₁ y₂ => by
            dsimp only [SchattenPeirceData.schwingerCocycle]
            have hadd1 : S.toPeirce.P * x.val * S.toPeirce.Q *
                  (S.toPeirce.Q * (y₁.val + y₂.val) * S.toPeirce.P) =
                S.toPeirce.P * x.val * S.toPeirce.Q * (S.toPeirce.Q * y₁.val * S.toPeirce.P) +
                S.toPeirce.P * x.val * S.toPeirce.Q *
                  (S.toPeirce.Q * y₂.val * S.toPeirce.P) := by noncomm_ring
            have hadd2 : S.toPeirce.P * (y₁.val + y₂.val) * S.toPeirce.Q *
                  (S.toPeirce.Q * x.val * S.toPeirce.P) =
                S.toPeirce.P * y₁.val * S.toPeirce.Q * (S.toPeirce.Q * x.val * S.toPeirce.P) +
                S.toPeirce.P * y₂.val * S.toPeirce.Q *
                  (S.toPeirce.Q * x.val * S.toPeirce.P) := by noncomm_ring
            rw [GRes.add_val, hadd1, hadd2, map_add, map_add]
            abel
          map_smul' := fun c y => by
            dsimp only [SchattenPeirceData.schwingerCocycle]
            have hsmul1 : S.toPeirce.P * x.val * S.toPeirce.Q *
                  (S.toPeirce.Q * (c • y.val) * S.toPeirce.P) =
                c • (S.toPeirce.P * x.val * S.toPeirce.Q *
                  (S.toPeirce.Q * y.val * S.toPeirce.P)) := by
              calc S.toPeirce.P * x.val * S.toPeirce.Q *
                    (S.toPeirce.Q * (c • y.val) * S.toPeirce.P)
                  = S.toPeirce.P * x.val * S.toPeirce.Q *
                      (c • (S.toPeirce.Q * y.val) * S.toPeirce.P) := by rw [Algebra.mul_smul_comm]
                _ = S.toPeirce.P * x.val * S.toPeirce.Q *
                      (c • (S.toPeirce.Q * y.val * S.toPeirce.P)) := by rw [Algebra.smul_mul_assoc]
                _ = c • (S.toPeirce.P * x.val * S.toPeirce.Q *
                      (S.toPeirce.Q * y.val * S.toPeirce.P)) := by rw [Algebra.mul_smul_comm]
            have hsmul2 : S.toPeirce.P * (c • y.val) * S.toPeirce.Q *
                  (S.toPeirce.Q * x.val * S.toPeirce.P) =
                c • (S.toPeirce.P * y.val * S.toPeirce.Q *
                  (S.toPeirce.Q * x.val * S.toPeirce.P)) := by
              calc S.toPeirce.P * (c • y.val) * S.toPeirce.Q *
                    (S.toPeirce.Q * x.val * S.toPeirce.P)
                  = (c • (S.toPeirce.P * y.val)) * S.toPeirce.Q *
                      (S.toPeirce.Q * x.val * S.toPeirce.P) := by rw [Algebra.mul_smul_comm]
                _ = c • (S.toPeirce.P * y.val * S.toPeirce.Q *
                      (S.toPeirce.Q * x.val * S.toPeirce.P)) := by
                      rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
            have hτ_smul : ∀ a : A, S.toPeirce.τ (c • a) = c • S.toPeirce.τ a := fun a =>
              S.τₗ.map_smul c a
            rw [GRes.smul_val, hsmul1, hsmul2, hτ_smul, hτ_smul, smul_sub]
            rfl }
      map_add' := fun x₁ x₂ => by
        ext y
        change S.toPeirce.schwingerCocycle (x₁ + x₂).val y.val =
          S.toPeirce.schwingerCocycle x₁.val y.val + S.toPeirce.schwingerCocycle x₂.val y.val
        dsimp only [SchattenPeirceData.schwingerCocycle]
        have hadd1 : S.toPeirce.P * (x₁.val + x₂.val) * S.toPeirce.Q *
              (S.toPeirce.Q * y.val * S.toPeirce.P) =
            S.toPeirce.P * x₁.val * S.toPeirce.Q * (S.toPeirce.Q * y.val * S.toPeirce.P) +
            S.toPeirce.P * x₂.val * S.toPeirce.Q *
              (S.toPeirce.Q * y.val * S.toPeirce.P) := by noncomm_ring
        have hadd2 : S.toPeirce.P * y.val * S.toPeirce.Q *
              (S.toPeirce.Q * (x₁.val + x₂.val) * S.toPeirce.P) =
            S.toPeirce.P * y.val * S.toPeirce.Q * (S.toPeirce.Q * x₁.val * S.toPeirce.P) +
            S.toPeirce.P * y.val * S.toPeirce.Q *
              (S.toPeirce.Q * x₂.val * S.toPeirce.P) := by noncomm_ring
        rw [GRes.add_val, hadd1, hadd2, map_add, map_add]
        abel
      map_smul' := fun c x => by
        ext y
        change S.toPeirce.schwingerCocycle (c • x).val y.val =
          c • S.toPeirce.schwingerCocycle x.val y.val
        dsimp only [SchattenPeirceData.schwingerCocycle]
        have hsmul1 : S.toPeirce.P * (c • x.val) * S.toPeirce.Q *
              (S.toPeirce.Q * y.val * S.toPeirce.P) =
            c • (S.toPeirce.P * x.val * S.toPeirce.Q *
              (S.toPeirce.Q * y.val * S.toPeirce.P)) := by
          calc S.toPeirce.P * (c • x.val) * S.toPeirce.Q *
                (S.toPeirce.Q * y.val * S.toPeirce.P)
              = (c • (S.toPeirce.P * x.val)) * S.toPeirce.Q *
                  (S.toPeirce.Q * y.val * S.toPeirce.P) := by rw [Algebra.mul_smul_comm]
            _ = c • (S.toPeirce.P * x.val * S.toPeirce.Q *
                  (S.toPeirce.Q * y.val * S.toPeirce.P)) := by
                  rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
        have hsmul2 : S.toPeirce.P * y.val * S.toPeirce.Q *
              (S.toPeirce.Q * (c • x.val) * S.toPeirce.P) =
            c • (S.toPeirce.P * y.val * S.toPeirce.Q *
              (S.toPeirce.Q * x.val * S.toPeirce.P)) := by
          calc S.toPeirce.P * y.val * S.toPeirce.Q *
                (S.toPeirce.Q * (c • x.val) * S.toPeirce.P)
              = S.toPeirce.P * y.val * S.toPeirce.Q *
                  (c • (S.toPeirce.Q * x.val) * S.toPeirce.P) := by rw [Algebra.mul_smul_comm]
            _ = S.toPeirce.P * y.val * S.toPeirce.Q *
                  (c • (S.toPeirce.Q * x.val * S.toPeirce.P)) := by rw [Algebra.smul_mul_assoc]
            _ = c • (S.toPeirce.P * y.val * S.toPeirce.Q *
                  (S.toPeirce.Q * x.val * S.toPeirce.P)) := by rw [Algebra.mul_smul_comm]
        have hτ_smul : ∀ a : A, S.toPeirce.τ (c • a) = c • S.toPeirce.τ a := fun a =>
          S.τₗ.map_smul c a
        rw [GRes.smul_val, hsmul1, hsmul2, hτ_smul, hτ_smul, smul_sub] }
  self' x := S.toPeirce.schwingerCocycle_self x.val
  leibniz' x y z := by
    have hjac := S.toPeirce.schwingerCocycle_jacobi x.mem y.mem z.mem
    have hx_yz : S.toPeirce.schwingerCocycle x.val (y.val * z.val - z.val * y.val) =
        -S.toPeirce.schwingerCocycle (y.val * z.val - z.val * y.val) x.val :=
      S.toPeirce.schwingerCocycle_skew x.val _
    have hneg_l : ∀ a b : A,
        S.toPeirce.schwingerCocycle (-a) b = -S.toPeirce.schwingerCocycle a b := by
      intro a b
      dsimp only [SchattenPeirceData.schwingerCocycle]
      have hn1 : S.toPeirce.P * (-a) * S.toPeirce.Q * (S.toPeirce.Q * b * S.toPeirce.P) =
          -(S.toPeirce.P * a * S.toPeirce.Q * (S.toPeirce.Q * b * S.toPeirce.P)) := by noncomm_ring
      have hn2 : S.toPeirce.P * b * S.toPeirce.Q * (S.toPeirce.Q * (-a) * S.toPeirce.P) =
          -(S.toPeirce.P * b * S.toPeirce.Q * (S.toPeirce.Q * a * S.toPeirce.P)) := by noncomm_ring
      rw [hn1, hn2, map_neg, map_neg]
      abel
    have hy_xz : S.toPeirce.schwingerCocycle y.val (x.val * z.val - z.val * x.val) =
        S.toPeirce.schwingerCocycle (z.val * x.val - x.val * z.val) y.val := by
      calc S.toPeirce.schwingerCocycle y.val (x.val * z.val - z.val * x.val)
          = -S.toPeirce.schwingerCocycle (x.val * z.val - z.val * x.val) y.val :=
              S.toPeirce.schwingerCocycle_skew _ _
        _ = -S.toPeirce.schwingerCocycle (-(z.val * x.val - x.val * z.val)) y.val := by
              congr 2; noncomm_ring
        _ = S.toPeirce.schwingerCocycle (z.val * x.val - x.val * z.val) y.val := by
              rw [hneg_l, neg_neg]
    change S.toPeirce.schwingerCocycle x.val (y.val * z.val - z.val * y.val) =
      S.toPeirce.schwingerCocycle (x.val * y.val - y.val * x.val) z.val +
        S.toPeirce.schwingerCocycle y.val (x.val * z.val - z.val * x.val)
    rw [hx_yz, hy_xz]
    calc -S.toPeirce.schwingerCocycle (y.val * z.val - z.val * y.val) x.val
        = S.toPeirce.schwingerCocycle (x.val * y.val - y.val * x.val) z.val +
            S.toPeirce.schwingerCocycle (z.val * x.val - x.val * z.val) y.val -
            (S.toPeirce.schwingerCocycle (x.val * y.val - y.val * x.val) z.val +
              S.toPeirce.schwingerCocycle (y.val * z.val - z.val * y.val) x.val +
              S.toPeirce.schwingerCocycle (z.val * x.val - x.val * z.val) y.val) := by abel
      _ = S.toPeirce.schwingerCocycle (x.val * y.val - y.val * x.val) z.val +
            S.toPeirce.schwingerCocycle (z.val * x.val - x.val * z.val) y.val := by
            rw [hjac, sub_zero]

/-- The canonical central extension of `GRes S` by `𝓪` determined by `ω_P`. -/
abbrev schwingerCentralExtension :=
  (schwingerLieTwoCocycle S).CentralExtension

/-- **Coboundary Collapse in `VirasoroProject`**:
When `P ∈ I1` (e.g., finite-dimensional total trace), `schwingerLieTwoCocycle S` is a
2-coboundary with explicit 1-cochain `x ↦ τ(P * x)`. -/
theorem schwingerLieTwoCocycle_mem_coboundary_of_P_mem_I1 (hP1 : S.P ∈ S.I1) :
    schwingerLieTwoCocycle S ∈ VirasoroProject.LieTwoCoboundary 𝕜 (GRes S) 𝓪 := by
  let β : VirasoroProject.LieOneCochain 𝕜 (GRes S) 𝓪 :=
    { toLinearMap :=
        { toFun := fun x => S.τₗ (S.P * x.val)
          map_add' := fun x y => by
            change S.τₗ (S.P * (x.val + y.val)) = S.τₗ (S.P * x.val) + S.τₗ (S.P * y.val)
            rw [mul_add, S.τₗ.map_add]
          map_smul' := fun c x => by
            change S.τₗ (S.P * (c • x.val)) = c • S.τₗ (S.P * x.val)
            rw [Algebra.mul_smul_comm, S.τₗ.map_smul] } }
  refine ⟨β, ?_⟩
  ext x y
  dsimp [VirasoroProject.LieOneCochain_bdryHom, VirasoroProject.LieOneCochain.bdry,
    VirasoroProject.LieOneCochain.bdryHom', VirasoroProject.LieOneCochain.bdry',
    schwingerLieTwoCocycle, β]
  exact (S.toPeirce.schwingerCocycle_eq_coboundary_of_P_mem_I1 hP1 x.val y.val).symm

/-- **Non-Triviality in `VirasoroProject` Cohomology**:
Any commuting pair `u, v ∈ GRes S` with `ω_P(u, v) ≠ 0` witnesses a non-trivial class
in `H²(GRes S, 𝓪)`. -/
theorem schwingerLieTwoCocycle_not_mem_coboundary_of_commute {u v : GRes S}
    (hcomm : ⁅u, v⁆ = 0) (hne : schwingerLieTwoCocycle S u v ≠ 0) :
    schwingerLieTwoCocycle S ∉ VirasoroProject.LieTwoCoboundary 𝕜 (GRes S) 𝓪 := by
  rintro ⟨β, hβ⟩
  have hval := congrArg (fun γ => γ u v) hβ
  have hbdry : VirasoroProject.LieOneCochain_bdryHom 𝕜 (GRes S) 𝓪 β u v = β ⁅u, v⁆ := rfl
  rw [hbdry, hcomm, map_zero] at hval
  exact hne hval.symm

end CocycleAndVirasoro

section AbelianTarget

/-- The canonical central extension satisfies Kytölä's abstract `IsCentralExtension` predicate
whenever the target `𝓪` is an abelian Lie algebra over `𝕜`. -/
theorem schwingerCentralExtension_isCentralExtension
    {𝕜 A 𝓪 : Type u} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    [LieRing 𝓪] [LieAlgebra 𝕜 𝓪] [IsLieAbelian 𝓪]
    (S : SchattenLinearData 𝕜 A 𝓪) :
    VirasoroProject.LieAlgebra.IsCentralExtension
      (VirasoroProject.LieTwoCocycle.CentralExtension.emb (schwingerLieTwoCocycle S))
      (VirasoroProject.LieTwoCocycle.CentralExtension.proj (schwingerLieTwoCocycle S)) :=
  VirasoroProject.LieTwoCocycle.CentralExtension.isCentralExtension (schwingerLieTwoCocycle S)

end AbelianTarget

end InfoGeometry.OperatorAlgebra.RestrictedGlVirasoroBridge
